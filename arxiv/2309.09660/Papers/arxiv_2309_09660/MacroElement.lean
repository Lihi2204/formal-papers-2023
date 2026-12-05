module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Hsieh–Clough–Tocher Macro-Triangle Geometry, Local VEM Spaces, and Local Projection
Formalization of the local Hsieh–Clough–Tocher (HCT) macro-triangle 3-split, boundary trace space
$\mathbb{B}_k(\partial K)$, local virtual-element space $\mathbb{V}_k(K)$, barycentric center-hat
multiplier lemma, and local $H^1$-projection $\Pi^\nabla_K$ from Sections 1–2 of Xu–Zhang
(`arXiv:2309.09660`).
## Main declarations
* **Polynomial helpers**: `polyFun_const_mem`, `polyFun_mul_mem`, `polyFun_pow_mem`,
  `polyFun_affineMap_mem`, `polyFun_polynomial_comp_affine_mem`, `polyFun_sq_mem`.
* **HCT 3-split**: `hctSubTriangle`, `hctMesh`, `hctRefinedMesh`,
  `barycentricCoord_hctSubTriangle_self`, `barycentricCoord_hctSubTriangle_of_ne`,
  `iUnion_hctSubTriangle_closedInterior`, `disjoint_interior_hctSubTriangle`,
  `isConformingMesh_hctRefinedMesh`, `isConformingMesh_hctMesh`, `exists_isConformingMesh_hctMesh`.
* **Boundary polynomial space $\mathbb{B}_k(\partial K)$**: `boundaryPolySpace`, `edgeParam`,
  `edgeUnivariatePoly`, `mem_boundaryPolySpace_iff_univPoly`,
  `instFiniteDimensionalBoundaryPolySpace`, `boundaryPolyOfPolyFun`.
* **Local HCT spaces**: `hctOpen`, `hctLocalSpace`, `hctLocalZeroSpace`, `mkHctLocal`,
  `polyToHctLocal`, `hctBoundaryTrace`, `liftBoundaryPoly`, `hctBoundaryTrace_liftBoundaryPoly`,
  `hctLocalToW1p`, `hctLocalToW1p_injective`, `hctLocalZeroToW1p0`,
  `pressureGradNormSq_eq_zero_iff_of_mem_hctLocalZeroSpace`.
* **Barycentric center hat & multiplier lemma**: `hctBarycenterHat`, `hctBarycenterHatFE`,
  `hctBarycenterMul`, `eq_zero_of_setIntegral_sq_mul_hctBarycenterHat_eq_zero`,
  `eq_zero_of_setIntegral_mul_hctBarycenterMul_eq_zero`.
* **Local HCT projection $\Pi^\nabla_K$**: `localHctGradInterpFun`,
  `existsUnique_localHctGradInterpFun`, `localHctGradInterp`, `existsUnique_localHctGradInterp`,
  `localHctGradInterp_self`, `localHctGradInterp_polyFun`,
  `norm_gradient_sub_localHctGradInterp_le`.
* **Witnesses**: `isConformingMesh_hctMesh_refTriangle2D`, `hctBarycenterHat_refTriangle2D_center`,
  `not_mem_range_polyToHctLocal_hctBarycenterHatFE`,
  `localHctGradInterp_refTriangle2D_polyFun_witness`.
## Source correspondence
`main.tex` (`arXiv:2309.09660`): `\label{t-V-h}`
(`boundaryPolySpace`), `\label{V-k}` (`hctSubTriangle`, `hctLocalSpace`, `liftBoundaryPoly`),
`\label{l-e}`, `\label{p-p}` (`localHctGradInterp`), and `\label{w-h}`, `\label{lambda}`
(`hctBarycenterHat`, `hctBarycenterMul`).
-/

public section
namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff ENNReal Gradient Polynomial RealInnerProductSpace Topology
local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### 1. Polynomial Submodule Helpers on `Vec2` -/

section PolyHelpers
private lemma fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma fin3_ne_add_two (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide
private lemma fin3_add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide
private lemma fin3_eq_cases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide
private lemma fin3_add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
private lemma fin3_sum_split {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j : Fin 3, f j = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> abel
/-- Constant functions on `Vec2` belong to `Module.polyFunSubmodule Vec2 k` for every `k`. -/
theorem polyFun_const_mem (k : ℕ) (c : ℝ) :
    (fun _ : Vec2 ↦ c) ∈ Module.polyFunSubmodule Vec2 k :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c, by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]; exact Nat.zero_le k,
    fun _ ↦ by simp⟩
/-- Pointwise products preserve `Module.polyFunSubmodule Vec2` with summed degree bounds. -/
theorem polyFun_mul_mem {d₁ d₂ : ℕ} {f g : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 d₁) (hg : g ∈ Module.polyFunSubmodule Vec2 d₂) :
    (fun x ↦ f x * g x) ∈ Module.polyFunSubmodule Vec2 (d₁ + d₂) := by
  obtain ⟨pf, hpf, hfe⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  obtain ⟨pg, hpg, hge⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hg
  rw [MvPolynomial.mem_restrictTotalDegree] at hpf hpg
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨pf * pg, ?_, fun x ↦ by simp [hfe x, hge x]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_mul pf pg).trans (Nat.add_le_add hpf hpg)
/-- Powers of degree-`≤ 1` polynomials on `Vec2` have degree at most the exponent. -/
theorem polyFun_pow_mem {f : Vec2 → ℝ} (hf : f ∈ Module.polyFunSubmodule Vec2 1) (m : ℕ) :
    (fun x ↦ f x ^ m) ∈ Module.polyFunSubmodule Vec2 m := by
  induction m with
  | zero => simpa using polyFun_const_mem 0 1
  | succ m ih => simpa [pow_succ] using polyFun_mul_mem ih hf
/-- Every affine map `Vec2 →ᵃ[ℝ] ℝ` lies in `Module.polyFunSubmodule Vec2 1`. -/
theorem polyFun_affineMap_mem (α : Vec2 →ᵃ[ℝ] ℝ) :
    (α : Vec2 → ℝ) ∈ Module.polyFunSubmodule Vec2 1 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (α 0) +
    MvPolynomial.C (α.linear (EuclideanSpace.single 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (α.linear (EuclideanSpace.single 1 1)) * MvPolynomial.X 1
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have hX : ∀ c : Fin 2, (MvPolynomial.C (α.linear (EuclideanSpace.single c 1)) *
        MvPolynomial.X c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun c ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X c).le)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) (hX 0))) (hX 1))
  · have hx_decomp : x = x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        x.ofLp 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext c; fin_cases c <;> simp
    have hv := α.map_vadd (0 : Vec2) x; rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    rw [hv, add_comm]; conv_lhs => rw [hx_decomp, map_add, map_smul, map_smul]
    simp only [P, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
/-- Composing a univariate polynomial `P : ℝ[X]` of degree `≤ d₁` with an affine map on `Vec2`
yields a function in `Module.polyFunSubmodule Vec2 d₁`. -/
theorem polyFun_polynomial_comp_affine_mem {d₁ : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ d₁)
    (α : Vec2 →ᵃ[ℝ] ℝ) : (fun x ↦ P.eval (α x)) ∈ Module.polyFunSubmodule Vec2 d₁ := by
  rw [show (fun x ↦ P.eval (α x)) = ∑ i ∈ Finset.range (d₁ + 1), P.coeff i • fun x ↦ (α x) ^ i by
    ext x; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp [Finset.sum_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Module.polyFunSubmodule_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (polyFun_pow_mem (polyFun_affineMap_mem α) i))
/-- Squaring a polynomial in `Module.polyFunSubmodule Vec2 k` lands in degree `≤ 2 * k`. -/
theorem polyFun_sq_mem {k : ℕ} {f : Vec2 → ℝ} (hf : f ∈ Module.polyFunSubmodule Vec2 k) :
    (fun x ↦ (f x) ^ 2) ∈ Module.polyFunSubmodule Vec2 (2 * k) := by
  simpa [sq, two_mul] using polyFun_mul_mem hf hf
end PolyHelpers
/-! ### 2. HCT Macro-Triangle 3-Split and Conforming Mesh Preservation -/
section HctSplit
private lemma affineMap_combo_two (f : Vec2 →ᵃ[ℝ] ℝ) (p q : Vec2) (t : ℝ) :
    f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q := by
  have hfq := congrArg f (show q = (q - p) +ᵥ p by rw [vadd_eq_add, sub_add_cancel])
  rw [f.map_vadd, vadd_eq_add] at hfq
  rw [show (1 - t) • p + t • q = t • (q - p) +ᵥ p by rw [vadd_eq_add]; module,
    f.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, show f.linear (q - p) = f q - f p by linarith]
  ring
private lemma affineMap_apply_eq_barycentricSum (T : Tri2) (f : Vec2 →ᵃ[ℝ] ℝ) (x : Vec2) :
    f x = ∑ m : Fin 3, barycentricCoord T m x * f (T.points m) := by
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun m ↦ (simplexAffineBasis T).coord m x) hw f
  rw [(simplexAffineBasis T).affineCombination_coord_eq_self x,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at hf
  simpa [barycentricCoord_def] using hf
/-- Vertex triple of the `i`-th HCT subtriangle `K_i`. -/
@[expose] noncomputable def hctSubTrianglePoints (K : Tri2) (i : Fin 3) : Fin 3 → Vec2 :=
  fun j ↦ if j = i then simplexBarycenter K else K.points j
theorem hctSubTrianglePoints_def (K : Tri2) (i j : Fin 3) :
    hctSubTrianglePoints K i j = if j = i then simplexBarycenter K else K.points j := rfl
@[simp, grind =] theorem hctSubTrianglePoints_self (K : Tri2) (i : Fin 3) :
    hctSubTrianglePoints K i i = simplexBarycenter K := by simp [hctSubTrianglePoints_def]
@[simp, grind =] theorem hctSubTrianglePoints_of_ne (K : Tri2) {i j : Fin 3} (hij : j ≠ i) :
    hctSubTrianglePoints K i j = K.points j := by simp [hctSubTrianglePoints_def, hij]
private lemma barycentric_linear_sub_barycenter (K : Tri2) (r k : Fin 3) :
    (barycentricCoord K r).linear (K.points k - simplexBarycenter K) =
      (if r = k then 1 else 0) - 1 / 3 := by
  have hv := (barycentricCoord K r).map_vadd (simplexBarycenter K)
    (K.points k - simplexBarycenter K)
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at hv
  rw [show (barycentricCoord K r).linear (K.points k - simplexBarycenter K) =
      barycentricCoord K r (K.points k) - barycentricCoord K r (simplexBarycenter K) by linarith,
    barycentricCoord_apply_vertex, barycentricCoord_apply_simplexBarycenter]; norm_num
/-- The `i`-th HCT subtriangle `K_i` of `K` (`i : Fin 3`). -/
@[expose] noncomputable def hctSubTriangle (K : Tri2) (i : Fin 3) : Tri2 where
  points := hctSubTrianglePoints K i
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (hctSubTrianglePoints K i) i,
      Fintype.linearIndependent_iff]; intro c hc ⟨j, hj⟩
    have hmap := congrArg (barycentricCoord K i).linear hc
    have hmap_j := congrArg (barycentricCoord K j).linear hc
    rw [map_sum, map_zero] at hmap hmap_j
    have hci : ∀ m : {x : Fin 3 // x ≠ i}, (barycentricCoord K i).linear
        (c m • (hctSubTrianglePoints K i m.1 -ᵥ hctSubTrianglePoints K i i)) = -(c m / 3) :=
      fun m ↦ by rw [map_smul, vsub_eq_sub, hctSubTrianglePoints_self,
        hctSubTrianglePoints_of_ne K m.2, barycentric_linear_sub_barycenter,
        ite_eq_right_iff.mpr fun h ↦ (m.2 h.symm).elim, smul_eq_mul]; ring
    have hcj : ∀ m : {x : Fin 3 // x ≠ i}, (barycentricCoord K j).linear
        (c m • (hctSubTrianglePoints K i m.1 -ᵥ hctSubTrianglePoints K i i)) =
        if m.1 = j then c m * (2 / 3) else -(c m / 3) := fun m ↦ by
      rw [map_smul, vsub_eq_sub, hctSubTrianglePoints_self, hctSubTrianglePoints_of_ne K m.2,
        barycentric_linear_sub_barycenter, smul_eq_mul]
      by_cases hmj : m.1 = j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmj h,
          ite_eq_left_iff.mpr fun h ↦ absurd hmj.symm h]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmj]; ring
    simp_rw [hci] at hmap; simp_rw [hcj] at hmap_j
    have hm : (⟨j, hj⟩ : {x : Fin 3 // x ≠ i}) ∈ Finset.univ := Finset.mem_univ _
    have hsplit : (∑ m : {x : Fin 3 // x ≠ i}, if m.1 = j then c m * (2 / 3) else -(c m / 3)) =
        c ⟨j, hj⟩ + ∑ m : {x : Fin 3 // x ≠ i}, -(c m / 3) := by
      rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_congr rfl fun m h ↦
          ite_eq_right_iff.mpr fun heq ↦ ((Finset.mem_erase.mp h).1 (Subtype.ext heq)).elim]; ring
    rw [hsplit, ← hmap] at hmap_j; linarith
@[simp, grind =] theorem hctSubTriangle_points_self (K : Tri2) (i : Fin 3) :
    (hctSubTriangle K i).points i = simplexBarycenter K := hctSubTrianglePoints_self K i
@[simp, grind =] theorem hctSubTriangle_points_of_ne (K : Tri2) {i j : Fin 3} (hij : j ≠ i) :
    (hctSubTriangle K i).points j = K.points j := hctSubTrianglePoints_of_ne K hij
/-- The center barycentric coordinate on `hctSubTriangle K i` equals `3 * barycentricCoord K i`. -/
@[simp, grind =] theorem barycentricCoord_hctSubTriangle_self (K : Tri2) (i : Fin 3) (x : Vec2) :
    barycentricCoord (hctSubTriangle K i) i x = 3 * barycentricCoord K i x := by
  have h := affineMap_apply_eq_barycentricSum (hctSubTriangle K i) (barycentricCoord K i) x
  rw [fin3_sum_split i] at h
  simp only [hctSubTriangle_points_self, hctSubTriangle_points_of_ne K (fin3_ne_add_one i).symm,
    hctSubTriangle_points_of_ne K (fin3_ne_add_two i).symm,
    barycentricCoord_apply_simplexBarycenter, barycentricCoord_apply_vertex,
    ite_eq_right_iff.mpr fun heq ↦ (fin3_ne_add_one i heq).elim,
    ite_eq_right_iff.mpr fun heq ↦ (fin3_ne_add_two i heq).elim] at h; linarith
/-- Each outer barycentric coordinate `j ≠ i` on `hctSubTriangle K i` equals
`barycentricCoord K j - barycentricCoord K i`. -/
@[simp, grind =] theorem barycentricCoord_hctSubTriangle_of_ne (K : Tri2) {i j : Fin 3}
    (hij : j ≠ i) (x : Vec2) : barycentricCoord (hctSubTriangle K i) j x =
      barycentricCoord K j x - barycentricCoord K i x := by
  have h := affineMap_apply_eq_barycentricSum (hctSubTriangle K i) (barycentricCoord K j) x
  have hb := barycentricCoord_hctSubTriangle_self K i x; rw [fin3_sum_split i] at h
  simp only [hctSubTriangle_points_self, hctSubTriangle_points_of_ne K (fin3_ne_add_one i).symm,
    hctSubTriangle_points_of_ne K (fin3_ne_add_two i).symm,
    barycentricCoord_apply_simplexBarycenter, barycentricCoord_apply_vertex] at h
  rcases fin3_eq_cases i j with rfl | rfl | rfl
  · exact absurd rfl hij
  · simp [fin3_add_one_ne_add_two i] at h; linarith
  · simp [(fin3_add_one_ne_add_two i).symm] at h; linarith
private lemma affineGrad_hctSubTriangle_self (K : Tri2) (i : Fin 3) :
    affineGrad (barycentricCoord (hctSubTriangle K i) i) =
      (3 : ℝ) • affineGrad (barycentricCoord K i) := by
  apply ext_inner_right ℝ; intro v
  have h1 := inner_affineGrad_sub (barycentricCoord (hctSubTriangle K i) i) 0 v
  have h2 := inner_affineGrad_sub (barycentricCoord K i) 0 v
  rw [sub_zero] at h1 h2; rw [real_inner_smul_left, h1, h2]
  simp_rw [barycentricCoord_hctSubTriangle_self]; ring
private lemma affineGrad_hctSubTriangle_of_ne (K : Tri2) {i j : Fin 3} (hji : j ≠ i) :
    affineGrad (barycentricCoord (hctSubTriangle K i) j) =
      affineGrad (barycentricCoord K j) - affineGrad (barycentricCoord K i) := by
  apply ext_inner_right ℝ; intro v
  have h1 := inner_affineGrad_sub (barycentricCoord (hctSubTriangle K i) j) 0 v
  have h2 := inner_affineGrad_sub (barycentricCoord K j) 0 v
  have h3 := inner_affineGrad_sub (barycentricCoord K i) 0 v
  rw [sub_zero] at h1 h2 h3; rw [inner_sub_left, h1, h2, h3]
  simp_rw [barycentricCoord_hctSubTriangle_of_ne K hji]; ring
/-- Characterization of `interior T.closedInterior` by strict positivity of all barycentric
coordinates on any nondegenerate `d`-simplex (`[NeZero d]`). -/
theorem mem_interior_closedInterior_iff {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior T.closedInterior ↔ ∀ i : Fin (d + 1), 0 < barycentricCoord T i x := by
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i ↦ ?_; rw [barycentricCoord_apply_eq_norm_mul_sub,
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)), sub_pos]
/-- Characterization of `(hctSubTriangle K i).closedInterior` inside `K`. -/
theorem mem_closedInterior_hctSubTriangle_iff (K : Tri2) (i : Fin 3) (x : Vec2) :
    x ∈ (hctSubTriangle K i).closedInterior ↔ 0 ≤ barycentricCoord K i x ∧
      ∀ j : Fin 3, barycentricCoord K i x ≤ barycentricCoord K j x := by
  rw [mem_closedInterior_iff_barycentricCoord_nonneg]
  refine ⟨fun h ↦ ⟨by have h0 := h i; rw [barycentricCoord_hctSubTriangle_self] at h0; linarith,
    fun j ↦ ?_⟩, fun ⟨hi0, hle⟩ j ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; exact le_rfl
    · have hj := h j; rw [barycentricCoord_hctSubTriangle_of_ne K hji] at hj; linarith
  · by_cases hji : j = i
    · subst hji; rw [barycentricCoord_hctSubTriangle_self]; linarith
    · rw [barycentricCoord_hctSubTriangle_of_ne K hji]; linarith [hle j]
/-- Characterization of `interior (hctSubTriangle K i).closedInterior`. -/
theorem mem_interior_closedInterior_hctSubTriangle_iff (K : Tri2) (i : Fin 3) (x : Vec2) :
    x ∈ interior (hctSubTriangle K i).closedInterior ↔ 0 < barycentricCoord K i x ∧
      ∀ j : Fin 3, j ≠ i → barycentricCoord K i x < barycentricCoord K j x := by
  rw [mem_interior_closedInterior_iff]
  refine ⟨fun h ↦ ⟨by have h0 := h i; rw [barycentricCoord_hctSubTriangle_self] at h0; linarith,
    fun j hji ↦ ?_⟩, fun ⟨hi0, hlt⟩ j ↦ ?_⟩
  · have hj := h j; rw [barycentricCoord_hctSubTriangle_of_ne K hji] at hj; linarith
  · by_cases hji : j = i
    · subst hji; rw [barycentricCoord_hctSubTriangle_self]; linarith
    · rw [barycentricCoord_hctSubTriangle_of_ne K hji]; linarith [hlt j hji]
/-- Every HCT subtriangle `(hctSubTriangle K i).closedInterior` lies in `K.closedInterior`. -/
theorem hctSubTriangle_closedInterior_subset (K : Tri2) (i : Fin 3) :
    (hctSubTriangle K i).closedInterior ⊆ K.closedInterior := fun x hx ↦ by
  obtain ⟨hi0, hle⟩ := (mem_closedInterior_hctSubTriangle_iff K i x).mp hx
  exact (mem_closedInterior_iff_barycentricCoord_nonneg K x).mpr fun j ↦ hi0.trans (hle j)
/-- The three HCT subtriangles partition/cover `K.closedInterior`. -/
theorem iUnion_hctSubTriangle_closedInterior (K : Tri2) :
    (⋃ i : Fin 3, (hctSubTriangle K i).closedInterior) = K.closedInterior := by
  refine Subset.antisymm (iUnion_subset fun i ↦ hctSubTriangle_closedInterior_subset K i)
    fun x hx ↦ ?_
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 3 ↦
    barycentricCoord K j x) ⟨0, Finset.mem_univ 0⟩
  exact mem_iUnion.mpr ⟨i, (mem_closedInterior_hctSubTriangle_iff K i x).mpr
    ⟨hnn i, fun j ↦ hi_min j (Finset.mem_univ j)⟩⟩
/-- Distinct HCT subtriangles of `K` have disjoint open interiors. -/
theorem disjoint_interior_hctSubTriangle (K : Tri2) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (hctSubTriangle K i).closedInterior)
      (interior (hctSubTriangle K j).closedInterior) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  linarith [((mem_interior_closedInterior_hctSubTriangle_iff K i x).mp hxi).2 j hij.symm,
    ((mem_interior_closedInterior_hctSubTriangle_iff K j x).mp hxj).2 i hij]
/-- The 3-split indexing `i ↦ hctSubTriangle K i` is injective. -/
theorem hctSubTriangle_injective (K : Tri2) : Function.Injective (hctSubTriangle K) := by
  intro i j hij; by_contra hne
  have hpt := congrArg (fun T : Tri2 ↦ barycentricCoord K i (T.points i)) hij
  rw [hctSubTriangle_points_self, hctSubTriangle_points_of_ne K hne,
    barycentricCoord_apply_simplexBarycenter, barycentricCoord_apply_vertex] at hpt; simp at hpt
/-- The outer closed face `simplexFace (hctSubTriangle K i) i` coincides with `simplexFace K i`. -/
theorem simplexFace_hctSubTriangle_self (K : Tri2) (i : Fin 3) :
    simplexFace (hctSubTriangle K i) i = simplexFace K i := by
  ext x; simp only [mem_simplexFace_iff, barycentricCoord_hctSubTriangle_self, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]
  exact ⟨fun ⟨hx, hx0⟩ ↦ ⟨hctSubTriangle_closedInterior_subset K i hx, hx0⟩, fun ⟨hx, hx0⟩ ↦
    ⟨(mem_closedInterior_hctSubTriangle_iff K i x).mpr ⟨hx0.ge, fun j ↦
      hx0 ▸ (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx j⟩, hx0⟩⟩
/-- The outer open face `openSimplexFace (hctSubTriangle K i) i` equals `openSimplexFace K i`. -/
theorem openSimplexFace_hctSubTriangle_self (K : Tri2) (i : Fin 3) :
    openSimplexFace (hctSubTriangle K i) i = openSimplexFace K i := by
  ext x; simp only [mem_openSimplexFace_iff, barycentricCoord_hctSubTriangle_self, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]
  refine ⟨fun ⟨hi0, hpos⟩ ↦ ⟨hi0, fun j hji ↦ ?_⟩, fun ⟨hi0, hpos⟩ ↦ ⟨hi0, fun j hji ↦ ?_⟩⟩
  · have hj := hpos j hji; rwa [barycentricCoord_hctSubTriangle_of_ne K hji, hi0, sub_zero] at hj
  · rw [barycentricCoord_hctSubTriangle_of_ne K hji, hi0, sub_zero]; exact hpos j hji
/-- The outward normal on outer face `i` of `hctSubTriangle K i` equals `simplexOutwardNormal K i`.
-/
theorem simplexOutwardNormal_hctSubTriangle_self (K : Tri2) (i : Fin 3) :
    simplexOutwardNormal (hctSubTriangle K i) i = simplexOutwardNormal K i := by
  have hgrad := affineGrad_hctSubTriangle_self K i
  have hnorm : ‖affineGrad (barycentricCoord (hctSubTriangle K i) i)‖ =
      3 * ‖affineGrad (barycentricCoord K i)‖ := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [simplexOutwardNormal_def, simplexOutwardNormal_def, simplexAltitude_def,
    simplexAltitude_def, hnorm, hgrad, mul_inv]
  simp only [neg_mul, neg_smul, smul_smul]; congr 2; field_simp
/-- Two HCT subtriangles `K_i` and `K_j` (`j ≠ i`) share the closed interior segment. -/
theorem simplexFace_hctSubTriangle_of_ne (K : Tri2) {i j : Fin 3} (hij : j ≠ i) :
    simplexFace (hctSubTriangle K i) j = simplexFace (hctSubTriangle K j) i := by
  ext x; simp only [mem_simplexFace_iff, mem_closedInterior_hctSubTriangle_iff,
    barycentricCoord_hctSubTriangle_of_ne K hij, barycentricCoord_hctSubTriangle_of_ne K hij.symm,
    sub_eq_zero]
  exact ⟨fun ⟨⟨hi0, hle⟩, hji⟩ ↦ ⟨⟨by linarith, fun m ↦ hji ▸ hle m⟩, hji.symm⟩,
    fun ⟨⟨hj0, hle⟩, hij'⟩ ↦ ⟨⟨by linarith, fun m ↦ hij' ▸ hle m⟩, hij'.symm⟩⟩
/-- Every interior open edge `openSimplexFace (hctSubTriangle K i) j` (`j ≠ i`) lies strictly inside
`interior K.closedInterior`. -/
theorem openSimplexFace_hctSubTriangle_of_ne_subset_interior (K : Tri2) {i j : Fin 3}
    (hij : j ≠ i) : openSimplexFace (hctSubTriangle K i) j ⊆ interior K.closedInterior := by
  intro x hx; obtain ⟨h0, hpos⟩ := mem_openSimplexFace_iff.mp hx
  rw [barycentricCoord_hctSubTriangle_of_ne K hij, sub_eq_zero] at h0
  have hi_pos : 0 < barycentricCoord K i x := by
    have h := hpos i hij.symm; rw [barycentricCoord_hctSubTriangle_self] at h; linarith
  rw [mem_interior_closedInterior_iff]; intro m
  by_cases hmi : m = i
  · subst hmi; exact hi_pos
  · by_cases hmj : m = j
    · subst hmj; rw [h0]; exact hi_pos
    · have h := hpos m hmj; rw [barycentricCoord_hctSubTriangle_of_ne K hmi] at h; linarith
/-- Ciarlet inradius bound: `simplexInradius K ≤ 5 * simplexInradius (hctSubTriangle K i)`. -/
theorem simplexInradius_le_five_mul_hctSubTriangle (K : Tri2) (i : Fin 3) :
    simplexInradius K ≤ 5 * simplexInradius (hctSubTriangle K i) := by
  have hnorm_self : ‖affineGrad (barycentricCoord (hctSubTriangle K i) i)‖ =
      3 * ‖affineGrad (barycentricCoord K i)‖ := by
    rw [affineGrad_hctSubTriangle_self, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hnorm_ne : ∀ {j : Fin 3}, j ≠ i → ‖affineGrad (barycentricCoord (hctSubTriangle K i) j)‖ ≤
        ‖affineGrad (barycentricCoord K j)‖ + ‖affineGrad (barycentricCoord K i)‖ := fun hji ↦ by
    rw [affineGrad_hctSubTriangle_of_ne K hji]; exact norm_sub_le _ _
  have hsum_le : ∑ m : Fin 3, ‖affineGrad (barycentricCoord (hctSubTriangle K i) m)‖ ≤
      5 * ∑ m : Fin 3, ‖affineGrad (barycentricCoord K m)‖ := by
    rw [fin3_sum_split i, fin3_sum_split i, hnorm_self]
    linarith [hnorm_ne (fin3_ne_add_one i).symm, hnorm_ne (fin3_ne_add_two i).symm,
      norm_nonneg (affineGrad (barycentricCoord K (i + 1))),
      norm_nonneg (affineGrad (barycentricCoord K (i + 2)))]
  rw [simplexInradius_def, simplexInradius_def, show (∑ m : Fin 3,
      ‖affineGrad (barycentricCoord K m)‖)⁻¹ =
    5 * (5 * ∑ m : Fin 3, ‖affineGrad (barycentricCoord K m)‖)⁻¹ by rw [mul_inv]; field_simp]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (inv_pos.mp (simplexInradius_pos (hctSubTriangle K i))) hsum_le) (by norm_num)
/-- Every HCT subtriangle of a `σ`-shape-regular triangle is `(5 * σ)`-shape-regular. -/
theorem isShapeRegularSimplex_hctSubTriangle {K : Tri2} {σ : ℝ} (hK : IsShapeRegularSimplex K σ)
    (i : Fin 3) : IsShapeRegularSimplex (hctSubTriangle K i) (5 * σ) := by
  rw [isShapeRegularSimplex_iff]
  have hσ0 : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hK]
  exact ((Metric.diam_mono (hctSubTriangle_closedInterior_subset K i)
    (isBounded_closedInterior K)).trans hK).trans (by
      linarith [mul_le_mul_of_nonneg_left (simplexInradius_le_five_mul_hctSubTriangle K i) hσ0])
/-- Diameter bound `diam(K) ≤ (5 * σ / 2) * diam(K_i)` for a `σ`-shape-regular triangle `K`. -/
theorem diam_closedInterior_le_mul_hctSubTriangle {K : Tri2} {σ : ℝ}
    (hK : IsShapeRegularSimplex K σ) (i : Fin 3) : Metric.diam K.closedInterior ≤
      (5 * σ / 2) * Metric.diam (hctSubTriangle K i).closedInterior := by
  have hσ0 : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hK]
  have h1 := hK.trans
    (mul_le_mul_of_nonneg_left (simplexInradius_le_five_mul_hctSubTriangle K i) hσ0)
  have h2 := mul_le_mul_of_nonneg_left (two_mul_simplexInradius_le_diam (hctSubTriangle K i))
    (by positivity : 0 ≤ 5 * σ / 2)
  linarith
/-- The 3-triangle HCT mesh `{K_0, K_1, K_2}` subdividing a triangle `K`. -/
@[expose] noncomputable def hctMesh (K : Tri2) : Finset Tri2 :=
  @Finset.image _ _ (Classical.decEq Tri2) (hctSubTriangle K) Finset.univ
@[simp, grind =] theorem mem_hctMesh_iff {K T : Tri2} :
    T ∈ hctMesh K ↔ ∃ i : Fin 3, hctSubTriangle K i = T := by simp [hctMesh]
theorem hctMesh_nonempty (K : Tri2) : (hctMesh K).Nonempty :=
  ⟨hctSubTriangle K 0, mem_hctMesh_iff.mpr ⟨0, rfl⟩⟩
@[simp] theorem card_hctMesh (K : Tri2) : (hctMesh K).card = 3 := by
  classical
  rw [hctMesh, Finset.card_image_of_injective Finset.univ (hctSubTriangle_injective K)]; simp
/-- Global HCT 3-split refinement of a triangular mesh `mesh`. -/
@[expose] noncomputable def hctRefinedMesh (mesh : Finset Tri2) : Finset Tri2 :=
  @Finset.biUnion _ _ (Classical.decEq Tri2) mesh hctMesh
@[simp, grind =] theorem mem_hctRefinedMesh_iff {mesh : Finset Tri2} {T : Tri2} :
    T ∈ hctRefinedMesh mesh ↔ ∃ K ∈ mesh, ∃ i : Fin 3, hctSubTriangle K i = T := by
  simp [hctRefinedMesh]
theorem hctMesh_eq_hctRefinedMesh_singleton (K : Tri2) :
    hctMesh K = hctRefinedMesh {K} := by ext T; simp
/-- The HCT refinement does not increase the mesh diameter `simplexMeshDiam`. -/
theorem simplexMeshDiam_hctRefinedMesh_le (mesh : Finset Tri2) :
    simplexMeshDiam (hctRefinedMesh mesh) ≤ simplexMeshDiam mesh := by
  by_cases hm : mesh.Nonempty
  · have href : (hctRefinedMesh mesh).Nonempty :=
      let ⟨K, hK⟩ := hm; ⟨hctSubTriangle K 0, mem_hctRefinedMesh_iff.mpr ⟨K, hK, 0, rfl⟩⟩
    rw [simplexMeshDiam_le_iff href]; intro T hT
    obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
    exact (Metric.diam_mono (hctSubTriangle_closedInterior_subset K i)
      (isBounded_closedInterior K)).trans (le_simplexMeshDiam hK)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hm,
      show hctRefinedMesh (∅ : Finset Tri2) = ∅ by ext T; simp, simplexMeshDiam_empty]
/-- **Conforming-mesh preservation under HCT 3-split**: any `(σ, Q)`-conforming triangular mesh on
`Ω ⊆ ℝ²` refines to a `(5 * σ, 5 * σ * Q / 2)`-conforming triangular mesh `hctRefinedMesh mesh` on
`Ω`. -/
theorem isConformingMesh_hctRefinedMesh {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    IsConformingMesh Ω (hctRefinedMesh mesh) (5 * σ) (5 * σ * Q / 2) where
  isOpen := hmesh.isOpen
  nonempty := let ⟨K, hK⟩ := hmesh.nonempty
    ⟨hctSubTriangle K 0, mem_hctRefinedMesh_iff.mpr ⟨K, hK, 0, rfl⟩⟩
  one_le_Q := by have := hmesh.two_le_σ; have := hmesh.one_le_Q; nlinarith
  iUnion_closedInterior := by
    rw [← hmesh.iUnion_closedInterior]; ext x
    simp only [mem_iUnion, exists_prop, mem_hctRefinedMesh_iff]
    refine ⟨fun ⟨_, ⟨K, hK, i, rfl⟩, hx⟩ ↦ ⟨K, hK, hctSubTriangle_closedInterior_subset K i hx⟩,
      fun ⟨K, hK, hx⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (iUnion_hctSubTriangle_closedInterior K ▸ hx)
    exact ⟨hctSubTriangle K i, ⟨K, hK, i, rfl⟩, hi⟩
  interior_subset := @fun T hT ↦ by
    obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
    exact (interior_mono (hctSubTriangle_closedInterior_subset K i)).trans
      (hmesh.interior_subset hK)
  interior_closure := hmesh.interior_closure
  disjoint_interior := @fun T₁ h₁ T₂ h₂ hne ↦ by
    obtain ⟨K₁, hK₁, i₁, rfl⟩ := mem_hctRefinedMesh_iff.mp h₁
    obtain ⟨K₂, hK₂, i₂, rfl⟩ := mem_hctRefinedMesh_iff.mp h₂
    by_cases hKeq : K₁ = K₂
    · subst hKeq; exact disjoint_interior_hctSubTriangle K₁ fun hi ↦ hne (by subst hi; rfl)
    · exact (hmesh.disjoint_interior hK₁ hK₂ hKeq).mono
        (interior_mono (hctSubTriangle_closedInterior_subset K₁ i₁))
        (interior_mono (hctSubTriangle_closedInterior_subset K₂ i₂))
  isShapeRegularSimplex := @fun T hT ↦ by
    obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
    exact isShapeRegularSimplex_hctSubTriangle (hmesh.isShapeRegularSimplex hK) i
  simplexMeshDiam_le_mul_diam := @fun T hT ↦ by
    obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
    calc simplexMeshDiam (hctRefinedMesh mesh) ≤ simplexMeshDiam mesh :=
          simplexMeshDiam_hctRefinedMesh_le mesh
      _ ≤ Q * Metric.diam K.closedInterior := hmesh.simplexMeshDiam_le_mul_diam hK
      _ ≤ Q * ((5 * σ / 2) * Metric.diam (hctSubTriangle K i).closedInterior) :=
          mul_le_mul_of_nonneg_left (diam_closedInterior_le_mul_hctSubTriangle
            (hmesh.isShapeRegularSimplex hK) i) hmesh.Q_pos.le
      _ = (5 * σ * Q / 2) * Metric.diam (hctSubTriangle K i).closedInterior := by ring
  frontier_eq := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [hmesh.frontier_eq] at hx
      rcases mem_iUnion₂.mp hx with ⟨K, hK, h⟩; rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
      refine mem_iUnion₂.mpr ⟨hctSubTriangle K i, mem_hctRefinedMesh_iff.mpr ⟨K, hK, i, rfl⟩,
        mem_iUnion₂.mpr ⟨i, ?_, ?_⟩⟩ <;> rwa [simplexFace_hctSubTriangle_self]
    · rcases mem_iUnion₂.mp hx with ⟨T, _, h⟩; rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
      exact hsub hxF
  facet_dichotomy := @fun T hT m ↦ by
    obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
    by_cases hmi : m = i
    · subst hmi; rw [simplexFace_hctSubTriangle_self, openSimplexFace_hctSubTriangle_self]
      rcases hmesh.facet_dichotomy hK m with hfront | ⟨hopen, K', hK', k', hface, hnorm⟩
      · exact Or.inl hfront
      · refine Or.inr ⟨hopen, hctSubTriangle K' k',
          mem_hctRefinedMesh_iff.mpr ⟨K', hK', k', rfl⟩, k',
          simplexFace_hctSubTriangle_self K' k' ▸ hface, ?_⟩
        rw [simplexOutwardNormal_hctSubTriangle_self, simplexOutwardNormal_hctSubTriangle_self,
          hnorm]
    · exact Or.inr ⟨(openSimplexFace_hctSubTriangle_of_ne_subset_interior K hmi).trans
          (hmesh.interior_subset hK), hctSubTriangle K m,
          mem_hctRefinedMesh_iff.mpr ⟨K, hK, m, rfl⟩, i, simplexFace_hctSubTriangle_of_ne K hmi,
          simplexOutwardNormal_eq_neg_of_simplexFace_eq
            (disjoint_interior_hctSubTriangle K hmi) (simplexFace_hctSubTriangle_of_ne K hmi).symm⟩
/-- Canonical shape-regularity parameter `5 * (diam(K) / ρ_K)` for `hctMesh K`. -/
@[expose] noncomputable def hctShapeReg (K : Tri2) : ℝ :=
  5 * (Metric.diam K.closedInterior / simplexInradius K)
/-- Canonical quasi-uniformity parameter `hctShapeReg K / 2` for `hctMesh K`. -/
@[expose] noncomputable def hctQuasiUniform (K : Tri2) : ℝ := hctShapeReg K / 2
theorem two_le_hctShapeReg (K : Tri2) : 2 ≤ hctShapeReg K := by
  have h2 := two_le_of_isShapeRegularSimplex
    ((isConformingMesh_singleton K).isShapeRegularSimplex (Finset.mem_singleton_self K))
  rw [hctShapeReg]; linarith
theorem one_le_hctQuasiUniform (K : Tri2) : 1 ≤ hctQuasiUniform K := by
  rw [hctQuasiUniform]; linarith [two_le_hctShapeReg K]
/-- Every nondegenerate triangle `K` induces a conforming mesh `hctMesh K` on
`interior K.closedInterior`. -/
theorem isConformingMesh_hctMesh (K : Tri2) : IsConformingMesh (interior K.closedInterior)
    (hctMesh K) (hctShapeReg K) (hctQuasiUniform K) := by
  have h := isConformingMesh_hctRefinedMesh (isConformingMesh_singleton K)
  rw [← hctMesh_eq_hctRefinedMesh_singleton] at h
  simpa only [hctShapeReg, hctQuasiUniform, mul_one] using h
/-- Existential conforming-mesh preservation on a single triangle `K`. -/
theorem exists_isConformingMesh_hctMesh (K : Tri2) :
    ∃ σ_K ≥ 2, ∃ Q_K ≥ 1, IsConformingMesh (interior K.closedInterior) (hctMesh K) σ_K Q_K :=
  ⟨hctShapeReg K, two_le_hctShapeReg K, hctQuasiUniform K, one_le_hctQuasiUniform K,
    isConformingMesh_hctMesh K⟩
/-- Shape-regular single-triangle HCT mesh conformity with parameters `(5 * σ, 5 * σ / 2)`. -/
theorem isConformingMesh_hctMesh_of_isShapeRegular {K : Tri2} {σ : ℝ}
    (hK : IsShapeRegularSimplex K σ) :
    IsConformingMesh (interior K.closedInterior) (hctMesh K) (5 * σ) (5 * σ / 2) := by
  have hsing := isConformingMesh_singleton K
  have h := isConformingMesh_hctRefinedMesh
    { hsing with isShapeRegularSimplex := fun hT ↦ (Finset.mem_singleton.mp hT) ▸ hK }
  rw [← hctMesh_eq_hctRefinedMesh_singleton] at h; simpa only [mul_one] using h
end HctSplit

/-! ### 3. Boundary Polynomial Space `B_k(∂K)` and Edge Parameterization -/

section BoundaryPolySpace
/-- Affine parameterization of edge `i` of `K` for `t ∈ [0, 1]`. -/
@[expose] noncomputable def edgeParam (K : Tri2) (i : Fin 3) (t : ℝ) : Vec2 :=
  (1 - t) • K.points (i + 1) + t • K.points (i + 2)
theorem edgeParam_def (K : Tri2) (i : Fin 3) (t : ℝ) :
    edgeParam K i t = (1 - t) • K.points (i + 1) + t • K.points (i + 2) := rfl
@[simp, grind =] theorem edgeParam_zero (K : Tri2) (i : Fin 3) :
    edgeParam K i 0 = K.points (i + 1) := by simp [edgeParam]
@[simp, grind =] theorem edgeParam_one (K : Tri2) (i : Fin 3) :
    edgeParam K i 1 = K.points (i + 2) := by simp [edgeParam]
theorem barycentricCoord_edgeParam_self (K : Tri2) (i : Fin 3) (t : ℝ) :
    barycentricCoord K i (edgeParam K i t) = 0 := by
  rw [edgeParam, affineMap_combo_two, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
  simp [fin3_ne_add_one i, fin3_ne_add_two i]
theorem barycentricCoord_edgeParam_add_one (K : Tri2) (i : Fin 3) (t : ℝ) :
    barycentricCoord K (i + 1) (edgeParam K i t) = 1 - t := by
  rw [edgeParam, affineMap_combo_two, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
  simp [fin3_add_one_ne_add_two i]
theorem barycentricCoord_edgeParam_add_two (K : Tri2) (i : Fin 3) (t : ℝ) :
    barycentricCoord K (i + 2) (edgeParam K i t) = t := by
  rw [edgeParam, affineMap_combo_two, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
  simp [(fin3_add_one_ne_add_two i).symm]
theorem edgeParam_mem_simplexFace (K : Tri2) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeParam K i t ∈ simplexFace K i := by
  refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg K _).mpr fun m ↦ ?_,
    barycentricCoord_edgeParam_self K i t⟩
  rcases fin3_eq_cases i m with rfl | rfl | rfl
  · rw [barycentricCoord_edgeParam_self]
  · rw [barycentricCoord_edgeParam_add_one]; linarith [ht.2]
  · rw [barycentricCoord_edgeParam_add_two]; exact ht.1
theorem frontier_closedInterior_eq_frontier_interior (K : Tri2) :
    frontier (interior K.closedInterior) = frontier K.closedInterior := by
  rw [frontier, frontier, closure_interior_closedInterior K, interior_interior,
    (isClosed_closedInterior K).closure_eq]
theorem edgeParam_mem_frontier (K : Tri2) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeParam K i t ∈ frontier K.closedInterior :=
  frontier_closedInterior_eq_iUnion_simplexFace K ▸
    mem_iUnion.mpr ⟨i, edgeParam_mem_simplexFace K i ht⟩
theorem vertex_mem_frontier (K : Tri2) (m : Fin 3) : K.points m ∈ frontier K.closedInterior := by
  rw [show K.points m = edgeParam K (m + 2) 0 by rw [edgeParam_zero, fin3_add_two_add_one]]
  exact edgeParam_mem_frontier K (m + 2) ⟨le_rfl, zero_le_one⟩
theorem mem_simplexFace_iff_exists_edgeParam (K : Tri2) (i : Fin 3) (x : Vec2) :
    x ∈ simplexFace K i ↔ ∃ t ∈ Icc (0 : ℝ) 1, x = edgeParam K i t := by
  refine ⟨fun ⟨hx_cl, hx0⟩ ↦ ?_, fun ⟨t, ht, hxt⟩ ↦ hxt ▸ edgeParam_mem_simplexFace K i ht⟩
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx_cl
  have hsum := sum_barycentricCoord K x; rw [fin3_sum_split i, hx0, zero_add] at hsum
  refine ⟨barycentricCoord K (i + 2) x, ⟨hnn (i + 2), by linarith [hnn (i + 1)]⟩, ?_⟩
  have hrep := (simplexAffineBasis K).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis K).sum_coord_apply_eq_one x), fin3_sum_split i] at hrep
  change barycentricCoord K i x • K.points i + barycentricCoord K (i + 1) x • K.points (i + 1) +
      barycentricCoord K (i + 2) x • K.points (i + 2) = x at hrep
  rw [hx0, zero_smul, zero_add] at hrep
  rw [edgeParam, show 1 - barycentricCoord K (i + 2) x = barycentricCoord K (i + 1) x by linarith]
  exact hrep.symm
/-- Continuous piecewise degree-`≤ k` boundary polynomial space $\mathbb{B}_k(\partial K)$ on
`frontier K.closedInterior`. -/
@[expose] def boundaryPolySpace (K : Tri2) (k : ℕ) :
    Submodule ℝ C(frontier K.closedInterior, ℝ) where
  carrier := {g | ∀ i : Fin 3, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
    ∀ x : frontier K.closedInterior, x.1 ∈ simplexFace K i → g x = p x.1}
  zero_mem' i := ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {g₁ g₂} h₁ h₂ i := by
    obtain ⟨p₁, hp₁, hg₁⟩ := h₁ i; obtain ⟨p₂, hp₂, hg₂⟩ := h₂ i
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx ↦ by simp [hg₁ x hx, hg₂ x hx]⟩
  smul_mem' c {g} hg i := by
    obtain ⟨p, hp, hgp⟩ := hg i
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [hgp x hx]⟩
@[simp, grind =] theorem mem_boundaryPolySpace_iff {K : Tri2} {k : ℕ}
    {g : C(frontier K.closedInterior, ℝ)} : g ∈ boundaryPolySpace K k ↔
      ∀ i : Fin 3, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
        ∀ x : frontier K.closedInterior, x.1 ∈ simplexFace K i → g x = p x.1 := Iff.rfl
private lemma mvPoly_eval_edgeParam_poly (K : Tri2) (i : Fin 3) {k : ℕ}
    (r : MvPolynomial (Fin 2) ℝ) (hr : r ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧
      ∀ t : ℝ, P.eval t = MvPolynomial.eval (edgeParam K i t).ofLp r := by
  let L : Fin 2 → ℝ[X] := fun c ↦ Polynomial.C ((K.points (i + 1)).ofLp c) +
    Polynomial.C (((K.points (i + 2)).ofLp c) - ((K.points (i + 1)).ofLp c)) * Polynomial.X
  refine ⟨MvPolynomial.aeval L r, ?_, fun t ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hr
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Polynomial.algebraMap_eq]
    have hL : ∀ c : Fin 2, (L c).natDegree ≤ 1 := fun c ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) (Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
    have hterm : (Polynomial.C (r.coeff d) * ∏ c : Fin 2, L c ^ d c).natDegree ≤
        (L 0 ^ d 0).natDegree + (L 1 ^ d 1).natDegree := by
      rw [Fin.prod_univ_two]; exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_mul_le)
    have hsum : d 0 + d 1 ≤ k := by
      have := (MvPolynomial.le_totalDegree hd).trans hr
      rwa [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_two] at this
    have hp0 := (Polynomial.natDegree_pow_le).trans
      (by simpa using Nat.mul_le_mul_left (d 0) (hL 0))
    have hp1 := (Polynomial.natDegree_pow_le).trans
      (by simpa using Nat.mul_le_mul_left (d 1) (hL 1))
    omega
  · have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval L).toRingHom =
        MvPolynomial.eval (edgeParam K i t).ofLp := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro c; simp [L, edgeParam]; ring
    exact congrArg (fun φ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ φ r) hcomp
/-- Equivalence between `boundaryPolySpace K k` and having degree-`≤ k` univariate polynomial
restrictions on each of the three edges of `K`. -/
theorem mem_boundaryPolySpace_iff_univPoly {K : Tri2} {k : ℕ}
    {g : C(frontier K.closedInterior, ℝ)} : g ∈ boundaryPolySpace K k ↔
      ∀ i : Fin 3, ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
          g ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩ = P.eval t := by
  refine ⟨fun hg i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨p, hp, hgp⟩ := hg i
    obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
    obtain ⟨P, hP_deg, hP_eval⟩ := mvPoly_eval_edgeParam_poly K i r hr
    exact ⟨P, hP_deg, fun t ht ↦ by
      rw [hgp ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩ (edgeParam_mem_simplexFace K i ht),
        hpr _, ← hP_eval t]⟩
  · obtain ⟨P, hP_deg, hP_eval⟩ := h i
    refine ⟨fun x ↦ P.eval (barycentricCoord K (i + 2) x),
      polyFun_polynomial_comp_affine_mem P hP_deg (barycentricCoord K (i + 2)), fun x hx ↦ ?_⟩
    obtain ⟨t, ht, hxt⟩ := (mem_simplexFace_iff_exists_edgeParam K i x.1).mp hx
    dsimp only; rw [hxt, barycentricCoord_edgeParam_add_two, ← hP_eval t ht]
    exact congrArg (fun y ↦ g y) (Subtype.ext hxt)
theorem existsUnique_edgeUnivariatePoly (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) : ∃! P : ℝ[X], P.natDegree ≤ k ∧ ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        P.eval t = g.1 ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩ := by
  obtain ⟨P, hP_deg, hP_eval⟩ := (mem_boundaryPolySpace_iff_univPoly.mp g.2) i
  refine ⟨P, ⟨hP_deg, fun t ht ↦ (hP_eval t ht).symm⟩, fun Q ⟨_, hQ_eval⟩ ↦ ?_⟩
  rw [← sub_eq_zero]; refine Polynomial.eq_zero_of_infinite_isRoot (Q - P)
    ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun t ht ↦ ?_)
  simp [Polynomial.IsRoot.def, hQ_eval t ht, hP_eval t ht]
/-- Bundled linear map extracting the unique degree-`≤ k` univariate polynomial on edge `i`. -/
noncomputable def edgeUnivariatePoly (K : Tri2) (k : ℕ) (i : Fin 3) :
    boundaryPolySpace K k →ₗ[ℝ] ℝ[X] where
  toFun g := (existsUnique_edgeUnivariatePoly K k i g).choose
  map_add' g₁ g₂ := by
    let P₁ := (existsUnique_edgeUnivariatePoly K k i g₁).choose
    let P₂ := (existsUnique_edgeUnivariatePoly K k i g₂).choose
    have h₁ := (existsUnique_edgeUnivariatePoly K k i g₁).choose_spec.1
    have h₂ := (existsUnique_edgeUnivariatePoly K k i g₂).choose_spec.1
    refine ((existsUnique_edgeUnivariatePoly K k i (g₁ + g₂)).choose_spec.2 (P₁ + P₂)
      ⟨(Polynomial.natDegree_add_le P₁ P₂).trans (max_le h₁.1 h₂.1), fun t ht ↦ ?_⟩).symm
    change (P₁ + P₂).eval t = g₁.1 _ + g₂.1 _; rw [Polynomial.eval_add, h₁.2 t ht, h₂.2 t ht]
  map_smul' c g := by
    let P := (existsUnique_edgeUnivariatePoly K k i g).choose
    have h := (existsUnique_edgeUnivariatePoly K k i g).choose_spec.1
    refine ((existsUnique_edgeUnivariatePoly K k i (c • g)).choose_spec.2 (c • P)
      ⟨by rw [Polynomial.smul_eq_C_mul]
          exact (Polynomial.natDegree_C_mul_le (a := c) (f := P)).trans h.1, fun t ht ↦ ?_⟩).symm
    change (c • P).eval t = c * g.1 _; rw [Polynomial.eval_smul, smul_eq_mul, h.2 t ht]
theorem natDegree_edgeUnivariatePoly_le (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) : (edgeUnivariatePoly K k i g).natDegree ≤ k :=
  (existsUnique_edgeUnivariatePoly K k i g).choose_spec.1.1
theorem eval_edgeUnivariatePoly (K : Tri2) (k : ℕ) (i : Fin 3) (g : boundaryPolySpace K k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (edgeUnivariatePoly K k i g).eval t =
      g.1 ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩ :=
  (existsUnique_edgeUnivariatePoly K k i g).choose_spec.1.2 t ht
instance instFiniteDimensionalBoundaryPolySpace (K : Tri2) (k : ℕ) :
    FiniteDimensional ℝ (boundaryPolySpace K k) := by
  let eval1D : (boundaryPolySpace K k) →ₗ[ℝ] (Fin 3 → Module.polyFunSubmodule ℝ k) :=
    LinearMap.pi fun i ↦
      { toFun := fun g ↦ ⟨fun t ↦ (edgeUnivariatePoly K k i g).eval t,
          Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨edgeUnivariatePoly K k i g,
            Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp
              (natDegree_edgeUnivariatePoly_le K k i g)), fun _ ↦ rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext t; simp [map_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by ext t; simp [map_smul]) }
  refine FiniteDimensional.of_injective eval1D ?_
  rw [injective_iff_map_eq_zero]; intro g hg; ext ⟨x, hx⟩
  have hx' := hx; rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx'
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx'
  obtain ⟨t, ht, hxt⟩ := (mem_simplexFace_iff_exists_edgeParam K i x).mp hxi
  have hfi : (eval1D g i).1 t = 0 := by have h0 := congrFun hg i; rw [h0]; rfl
  change g.1 ⟨x, hx⟩ = 0
  rw [show (⟨x, hx⟩ : frontier K.closedInterior) = ⟨edgeParam K i t,
    edgeParam_mem_frontier K i ht⟩ from Subtype.ext hxt, ← eval_edgeUnivariatePoly K k i g ht]
  exact hfi
/-- Restriction of a global polynomial `p ∈ Module.polyFunSubmodule Vec2 k` to
`boundaryPolySpace K k`. -/
@[expose] noncomputable def boundaryPolyOfPolyFun (K : Tri2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] boundaryPolySpace K k where
  toFun p := ⟨⟨fun x ↦ p.1 x.1, (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      p.2).1.continuous.comp continuous_subtype_val⟩, fun _ ↦ ⟨p.1, p.2, fun _ _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem boundaryPolyOfPolyFun_apply (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) (x : frontier K.closedInterior) :
    (boundaryPolyOfPolyFun K k p : C(frontier K.closedInterior, ℝ)) x = p.1 x.1 := rfl
end BoundaryPolySpace

/-! ### 4. Local HCT Spaces, Boundary Lifting, and Sobolev Embeddings -/

section LocalHctSpace
/-- Open interior `interior K.closedInterior` packaged as `TopologicalSpace.Opens Vec2`. -/
@[expose] noncomputable def hctOpen (K : Tri2) : Opens Vec2 :=
  ⟨interior K.closedInterior, isOpen_interior⟩
@[simp, grind =] theorem coe_hctOpen (K : Tri2) :
    (hctOpen K : Set Vec2) = interior K.closedInterior := rfl
theorem closure_hctOpen (K : Tri2) : closure (hctOpen K : Set Vec2) = K.closedInterior :=
  closure_interior_closedInterior K
theorem frontier_hctOpen (K : Tri2) : frontier (hctOpen K : Set Vec2) = frontier K.closedInterior :=
  frontier_closedInterior_eq_frontier_interior K
theorem isPreconnected_hctOpen (K : Tri2) : IsPreconnected (hctOpen K : Set Vec2) :=
  ((K.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).interior).isPreconnected
/-- Local Hsieh–Clough–Tocher finite element space $\mathbb{V}_k(K)$ on `hctMesh K`. -/
abbrev hctLocalSpace (K : Tri2) (k : ℕ) :=
  FiniteElement.ConformingScalarFE (isConformingMesh_hctMesh K) k
/-- Construct an element of `hctLocalSpace K k` from a function `v` continuous on
`K.closedInterior` and polynomial on each subtriangle `(hctSubTriangle K i).closedInterior`. -/
@[expose] noncomputable def mkHctLocal (K : Tri2) (k : ℕ) (v : Vec2 → ℝ)
    (hcont : ContinuousOn v K.closedInterior) (hpoly : ∀ i : Fin 3,
      ∃ p ∈ Module.polyFunSubmodule Vec2 k, EqOn v p (hctSubTriangle K i).closedInterior) :
    hctLocalSpace K k where
  toFun := K.closedInterior.indicator v
  mem_submodule' := by
    rw [mem_lagrangeSimplexSubmodule_iff, closure_interior_closedInterior K]
    refine ⟨hcont.congr fun x hx ↦ Set.indicator_of_mem hx v, fun T hT ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_hctMesh_iff.mp hT; obtain ⟨p, hp, hvp⟩ := hpoly i
    exact ⟨p, hp, fun x hx ↦ by
      rw [Set.indicator_of_mem (hctSubTriangle_closedInterior_subset K i hx), hvp hx]⟩
  eq_zero_of_notMem' x hx := by
    rw [closure_interior_closedInterior K] at hx; exact Set.indicator_of_notMem hx v
@[simp, grind =] theorem mkHctLocal_apply (K : Tri2) (k : ℕ) (v : Vec2 → ℝ)
    (hcont : ContinuousOn v K.closedInterior) (hpoly : ∀ i : Fin 3,
      ∃ p ∈ Module.polyFunSubmodule Vec2 k, EqOn v p (hctSubTriangle K i).closedInterior)
    {x : Vec2} (hx : x ∈ K.closedInterior) : mkHctLocal K k v hcont hpoly x = v x :=
  Set.indicator_of_mem hx v
/-- Canonical linear inclusion `P_k(K) →ₗ[ℝ] hctLocalSpace K k`. -/
@[expose] noncomputable def polyToHctLocal (K : Tri2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] hctLocalSpace K k where
  toFun p := mkHctLocal K k p.1 (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    p.2).1.continuous.continuousOn fun _ ↦ ⟨p.1, p.2, fun _ _ ↦ rfl⟩
  map_add' p₁ p₂ := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx; simp [mkHctLocal_apply _ _ _ _ _ hx]
  map_smul' c p := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx; simp [mkHctLocal_apply _ _ _ _ _ hx]
@[simp, grind =] theorem polyToHctLocal_apply (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) {x : Vec2} (hx : x ∈ K.closedInterior) :
    polyToHctLocal K k p x = p.1 x := Set.indicator_of_mem hx p.1
theorem polyToHctLocal_injective (K : Tri2) (k : ℕ) : Function.Injective (polyToHctLocal K k) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  refine Subtype.ext (polyFunSubmodule_eq_zero_of_eqOn_zero (nonempty_interior_closedInterior K)
    p.2 fun x hx ↦ ?_)
  have h0 := DFunLike.congr_fun hp x
  rwa [polyToHctLocal_apply K k p hx, ConformingFE.coe_zero, Pi.zero_apply] at h0
/-- Homogeneous-Dirichlet local HCT subspace $\mathbb{V}_k(K) \cap H^1_0(K)$. -/
@[expose] noncomputable def hctLocalZeroSpace (K : Tri2) (k : ℕ) :
    Submodule ℝ (hctLocalSpace K k) where
  carrier := {v | ∀ x ∈ frontier K.closedInterior, v x = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  smul_mem' c _ h x hx := by simp [h x hx]
@[simp, grind =] theorem mem_hctLocalZeroSpace_iff {K : Tri2} {k : ℕ} {v : hctLocalSpace K k} :
    v ∈ hctLocalZeroSpace K k ↔ ∀ x ∈ frontier K.closedInterior, v x = 0 := Iff.rfl
/-- `hctLocalZeroSpace K k` coincides with `FiniteElement.zeroOnFacetsScalarSubmodule` over all
boundary facets of `hctMesh K`. -/
theorem hctLocalZeroSpace_eq_zeroOnFacets (K : Tri2) (k : ℕ) : hctLocalZeroSpace K k =
    FiniteElement.zeroOnFacetsScalarSubmodule (isConformingMesh_hctMesh K) k
      (FiniteElement.boundaryMeshFacets (interior K.closedInterior) (hctMesh K)) := by
  ext v; rw [mem_hctLocalZeroSpace_iff, mem_zeroOnFacetsScalarSubmodule_iff]
  refine ⟨fun hv b hb x hx ↦ hv x ?_, fun hv x hx ↦ ?_⟩
  · rw [← frontier_closedInterior_eq_frontier_interior K]
    exact (mem_boundaryMeshFacets_iff.mp hb).2 hx
  · rw [← frontier_closedInterior_eq_frontier_interior K, (isConformingMesh_hctMesh K).frontier_eq]
      at hx
    rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩; rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
    exact hv (T, i) (mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF
/-- Boundary trace map `hctLocalSpace K k →ₗ[ℝ] boundaryPolySpace K k`. -/
@[expose] noncomputable def hctBoundaryTrace (K : Tri2) (k : ℕ) :
    hctLocalSpace K k →ₗ[ℝ] boundaryPolySpace K k where
  toFun v := ⟨⟨fun x ↦ v x.1, v.continuousOn_closure.comp_continuous continuous_subtype_val fun x ↦
      by
        have hxcl : x.1 ∈ K.closedInterior := by
          have h := frontier_subset_closure x.2; rwa [(isClosed_closedInterior K).closure_eq] at h
        rwa [closure_interior_closedInterior K]⟩,
    fun i ↦ by
      have hTi : hctSubTriangle K i ∈ hctMesh K := mem_hctMesh_iff.mpr ⟨i, rfl⟩
      let p := localPolyRep hTi (ConformingFE.toSubmoduleLM v)
      refine ⟨p.1, p.2, fun x hx ↦ ?_⟩
      have hx' : x.1 ∈ simplexFace (hctSubTriangle K i) i := by
        rwa [simplexFace_hctSubTriangle_self]
      exact eqOn_localPolyRep hTi (ConformingFE.toSubmoduleLM v) hx'.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem hctBoundaryTrace_apply (K : Tri2) (k : ℕ) (v : hctLocalSpace K k)
    (x : frontier K.closedInterior) :
    (hctBoundaryTrace K k v : C(frontier K.closedInterior, ℝ)) x = v x.1 := rfl
@[simp] theorem ker_hctBoundaryTrace (K : Tri2) (k : ℕ) :
    LinearMap.ker (hctBoundaryTrace K k) = hctLocalZeroSpace K k := by
  ext v; rw [LinearMap.mem_ker, mem_hctLocalZeroSpace_iff]
  refine ⟨fun hv x hx ↦ ?_, fun hv ↦ Subtype.ext (ContinuousMap.ext fun x ↦ hv x.1 x.2)⟩
  simpa using congrArg (fun g : boundaryPolySpace K k ↦ g.1 ⟨x, hx⟩) hv
@[simp] theorem hctBoundaryTrace_polyToHctLocal (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    hctBoundaryTrace K k (polyToHctLocal K k p) = boundaryPolyOfPolyFun K k p := by
  ext x; have hcl : x.1 ∈ K.closedInterior := by
    have h := frontier_subset_closure x.2; rwa [(isClosed_closedInterior K).closure_eq] at h
  simp [polyToHctLocal_apply K k p hcl]
private lemma continuousOn_closed_fin3 {f : Vec2 → ℝ} (S : Fin 3 → Set Vec2)
    (hS : ∀ i : Fin 3, IsClosed (S i)) (hf : ∀ i : Fin 3, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i : Fin 3, S i) := by
  rw [show (⋃ i : Fin 3, S i) = (S 0 ∪ S 1) ∪ S 2 by
    ext x; simp only [mem_iUnion, mem_union]; refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto, ?_⟩
    rintro ((h0 | h1) | h2); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]]
  exact ((hf 0).union_of_isClosed (hf 1) (hS 0) (hS 1)).union_of_isClosed (hf 2)
    ((hS 0).union (hS 1)) (hS 2)
private noncomputable def edgeBubblePolyFun (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) (x : Vec2) : ℝ :=
  let a := barycentricCoord K (i + 1) x - barycentricCoord K i x
  let b := barycentricCoord K (i + 2) x - barycentricCoord K i x
  ∑ m ∈ Finset.Icc 1 k, (edgeUnivariatePoly K k i g).coeff m * (b ^ m - b * (a + b) ^ (m - 1))
private lemma edgeBubblePolyFun_mem_polyFunSubmodule (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) : edgeBubblePolyFun K k i g ∈ Module.polyFunSubmodule Vec2 k := by
  have hb := polyFun_affineMap_mem (barycentricCoord K (i + 2) - barycentricCoord K i)
  have hab := polyFun_affineMap_mem ((barycentricCoord K (i + 1) - barycentricCoord K i) +
    (barycentricCoord K (i + 2) - barycentricCoord K i))
  rw [show edgeBubblePolyFun K k i g = ∑ m ∈ Finset.Icc 1 k, (edgeUnivariatePoly K k i g).coeff m •
      fun x ↦ (barycentricCoord K (i + 2) x - barycentricCoord K i x) ^ m -
        (barycentricCoord K (i + 2) x - barycentricCoord K i x) *
          ((barycentricCoord K (i + 1) x - barycentricCoord K i x) +
            (barycentricCoord K (i + 2) x - barycentricCoord K i x)) ^ (m - 1) by
    ext x; simp [edgeBubblePolyFun, Finset.sum_apply, smul_eq_mul]]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
  have hprod := polyFun_mul_mem hb (polyFun_pow_mem hab (m - 1))
  rw [show 1 + (m - 1) = m by omega] at hprod
  exact Submodule.sub_mem _ (Module.polyFunSubmodule_mono hmk (polyFun_pow_mem hb m))
    (Module.polyFunSubmodule_mono hmk hprod)
private noncomputable def edgeBubbleFun (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) (x : Vec2) : ℝ :=
  (hctSubTriangle K i).closedInterior.indicator (edgeBubblePolyFun K k i g) x
private lemma edgeBubbleFun_add (K : Tri2) (k : ℕ) (i : Fin 3) (g₁ g₂ : boundaryPolySpace K k)
    (x : Vec2) :
    edgeBubbleFun K k i (g₁ + g₂) x = edgeBubbleFun K k i g₁ x + edgeBubbleFun K k i g₂ x := by
  dsimp only [edgeBubbleFun]; by_cases hxi : x ∈ (hctSubTriangle K i).closedInterior
  · simp only [Set.indicator_of_mem hxi, edgeBubblePolyFun, map_add, Polynomial.coeff_add,
      add_mul, Finset.sum_add_distrib]
  · simp [Set.indicator_of_notMem hxi]
private lemma edgeBubbleFun_smul (K : Tri2) (k : ℕ) (i : Fin 3) (c : ℝ)
    (g : boundaryPolySpace K k) (x : Vec2) :
    edgeBubbleFun K k i (c • g) x = c * edgeBubbleFun K k i g x := by
  dsimp only [edgeBubbleFun]; by_cases hxi : x ∈ (hctSubTriangle K i).closedInterior
  · simp only [Set.indicator_of_mem hxi, edgeBubblePolyFun, map_smul,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  · simp [Set.indicator_of_notMem hxi]
private lemma edgeBubbleFun_eq_zero_on_ne (K : Tri2) (k : ℕ) {i m : Fin 3} (hmi : m ≠ i)
    (g : boundaryPolySpace K k) {x : Vec2} (hx : x ∈ (hctSubTriangle K m).closedInterior) :
    edgeBubbleFun K k i g x = 0 := by
  by_cases hxi : x ∈ (hctSubTriangle K i).closedInterior
  · rw [edgeBubbleFun, Set.indicator_of_mem hxi]
    have heq : barycentricCoord K m x = barycentricCoord K i x :=
      le_antisymm (((mem_closedInterior_hctSubTriangle_iff K m x).mp hx).2 i)
        (((mem_closedInterior_hctSubTriangle_iff K i x).mp hxi).2 m)
    refine Finset.sum_eq_zero fun n hn ↦ ?_; have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rcases fin3_eq_cases i m with rfl | rfl | rfl
    · exact absurd rfl hmi
    · rw [sub_eq_zero.mpr heq, zero_add, ← pow_succ' _ (n - 1), show n - 1 + 1 = n by omega,
        sub_self, mul_zero]
    · rw [sub_eq_zero.mpr heq, zero_pow (by omega), zero_mul, sub_self, mul_zero]
  · rw [edgeBubbleFun, Set.indicator_of_notMem hxi]
private lemma edgeBubbleFun_continuousOn (K : Tri2) (k : ℕ) (i : Fin 3)
    (g : boundaryPolySpace K k) : ContinuousOn (edgeBubbleFun K k i g) K.closedInterior := by
  rw [← iUnion_hctSubTriangle_closedInterior K]
  refine continuousOn_closed_fin3 (fun m ↦ (hctSubTriangle K m).closedInterior)
    (fun m ↦ isClosed_closedInterior (hctSubTriangle K m)) fun m ↦ ?_
  by_cases hmi : m = i
  · subst hmi; exact ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (edgeBubblePolyFun_mem_polyFunSubmodule K k m g)).1.continuous.continuousOn).congr
      fun _ hx ↦ Set.indicator_of_mem hx _
  · exact continuousOn_const.congr fun _ hx ↦ edgeBubbleFun_eq_zero_on_ne K k hmi g hx
private lemma liftVertexLinear_mem_polyFun (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k) :
    (fun x ↦ ∑ m : Fin 3, g.1 ⟨K.points m, vertex_mem_frontier K m⟩ *
        barycentricCoord K m x) ∈ Module.polyFunSubmodule Vec2 k := by
  by_cases hk : k = 0
  · subst hk
    have hconst : ∀ i : Fin 3, g.1 ⟨K.points (i + 1), vertex_mem_frontier K (i + 1)⟩ =
        g.1 ⟨K.points (i + 2), vertex_mem_frontier K (i + 2)⟩ := fun i ↦ by
      obtain ⟨p, hp, hgp⟩ := g.2 i
      obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
      rw [MvPolynomial.mem_restrictTotalDegree] at hr
      have hc : ∀ y : Vec2, p y = p 0 := fun y ↦ by
        rw [hpr y, hpr 0]; refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hsum : d 0 + d 1 ≤ 0 := by
          have := (MvPolynomial.le_totalDegree hd).trans hr
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
        rw [show d = 0 from Finsupp.ext fun c ↦ by fin_cases c <;> simp <;> omega]; simp
      have hp1 : K.points (i + 1) ∈ simplexFace K i := by
        rw [← edgeParam_zero K i]; exact edgeParam_mem_simplexFace K i ⟨le_rfl, zero_le_one⟩
      have hp2 : K.points (i + 2) ∈ simplexFace K i := by
        rw [← edgeParam_one K i]; exact edgeParam_mem_simplexFace K i ⟨zero_le_one, le_rfl⟩
      rw [hgp ⟨K.points (i + 1), vertex_mem_frontier K (i + 1)⟩ hp1,
        hgp ⟨K.points (i + 2), vertex_mem_frontier K (i + 2)⟩ hp2,
        hc (K.points (i + 1)), hc (K.points (i + 2))]
    have h01 : g.1 ⟨K.points 1, vertex_mem_frontier K 1⟩ =
        g.1 ⟨K.points 0, vertex_mem_frontier K 0⟩ := (hconst 2).symm
    have h21 : g.1 ⟨K.points 2, vertex_mem_frontier K 2⟩ =
        g.1 ⟨K.points 1, vertex_mem_frontier K 1⟩ := (hconst 0).symm
    have heq : (fun x ↦ ∑ m : Fin 3,
          g.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x) =
        fun _ ↦ g.1 ⟨K.points 0, vertex_mem_frontier K 0⟩ := by
      ext x; rw [Fin.sum_univ_three, h21, h01]
      have hs := sum_barycentricCoord K x; rw [Fin.sum_univ_three] at hs
      calc g.1 ⟨K.points 0, _⟩ * barycentricCoord K 0 x +
            g.1 ⟨K.points 0, _⟩ * barycentricCoord K 1 x +
            g.1 ⟨K.points 0, _⟩ * barycentricCoord K 2 x
          = g.1 ⟨K.points 0, _⟩ * (barycentricCoord K 0 x + barycentricCoord K 1 x +
              barycentricCoord K 2 x) := by ring
        _ = g.1 ⟨K.points 0, _⟩ := by rw [hs, mul_one]
    rw [heq]; exact polyFun_const_mem 0 _
  · have hsum : (fun x ↦ ∑ m : Fin 3,
          g.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x) =
        ∑ m : Fin 3, g.1 ⟨K.points m, vertex_mem_frontier K m⟩ •
          (barycentricCoord K m : Vec2 → ℝ) := by ext x; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum]; exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
      (Module.polyFunSubmodule_mono (Nat.pos_of_ne_zero hk)
        (polyFun_affineMap_mem (barycentricCoord K m)))
/-- Linear boundary lifting `boundaryPolySpace K k →ₗ[ℝ] hctLocalSpace K k`. -/
noncomputable def liftBoundaryPoly (K : Tri2) (k : ℕ) :
    boundaryPolySpace K k →ₗ[ℝ] hctLocalSpace K k where
  toFun g :=
    let v : Vec2 → ℝ := fun x ↦ (∑ m : Fin 3,
        g.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x) +
      ∑ i : Fin 3, edgeBubbleFun K k i g x
    have hv_cont : ContinuousOn v K.closedInterior := by
      refine ContinuousOn.add ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (liftVertexLinear_mem_polyFun K k g)).1.continuous.continuousOn) ?_
      have hsum : (fun x ↦ ∑ i : Fin 3, edgeBubbleFun K k i g x) = fun x ↦
          edgeBubbleFun K k 0 g x + edgeBubbleFun K k 1 g x + edgeBubbleFun K k 2 g x := by
        ext x; rw [Fin.sum_univ_three]
      rw [hsum]; exact ((edgeBubbleFun_continuousOn K k 0 g).add
        (edgeBubbleFun_continuousOn K k 1 g)).add (edgeBubbleFun_continuousOn K k 2 g)
    have hv_poly : ∀ m : Fin 3, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
        EqOn v p (hctSubTriangle K m).closedInterior := fun m ↦ by
      refine ⟨(fun x ↦ (∑ j : Fin 3, g.1 ⟨K.points j, vertex_mem_frontier K j⟩ *
            barycentricCoord K j x) + edgeBubblePolyFun K k m g x), Submodule.add_mem _
          (liftVertexLinear_mem_polyFun K k g) (edgeBubblePolyFun_mem_polyFunSubmodule K k m g),
        fun x hx ↦ ?_⟩
      dsimp only [v]; congr 1; rw [Finset.sum_eq_single m]
      · exact Set.indicator_of_mem hx _
      · intro i _ him; exact edgeBubbleFun_eq_zero_on_ne K k him.symm g hx
      · intro hnot; exact (hnot (Finset.mem_univ m)).elim
    mkHctLocal K k v hv_cont hv_poly
  map_add' g₁ g₂ := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx
    simp only [ConformingFE.coe_add, Pi.add_apply, mkHctLocal_apply _ _ _ _ _ hx,
      edgeBubbleFun_add, Finset.sum_add_distrib]
    rw [show (∑ m : Fin 3, (g₁ + g₂).1 ⟨K.points m, vertex_mem_frontier K m⟩ *
          barycentricCoord K m x) =
        (∑ m : Fin 3, g₁.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x) +
        ∑ m : Fin 3, g₂.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x by
      simp [add_mul, Finset.sum_add_distrib]]; ring
  map_smul' c g := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx
    simp only [RingHom.id_apply, ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul,
      mkHctLocal_apply _ _ _ _ _ hx, edgeBubbleFun_smul, ← Finset.mul_sum]
    rw [show (∑ m : Fin 3, (c • g).1 ⟨K.points m, vertex_mem_frontier K m⟩ *
          barycentricCoord K m x) =
        c * ∑ m : Fin 3, g.1 ⟨K.points m, vertex_mem_frontier K m⟩ * barycentricCoord K m x by
      simp [Finset.mul_sum, mul_assoc]]; ring
/-- `liftBoundaryPoly K k` is a right-inverse to `hctBoundaryTrace K k` on `boundaryPolySpace K k`.
-/
@[simp] theorem hctBoundaryTrace_liftBoundaryPoly (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k) :
    hctBoundaryTrace K k (liftBoundaryPoly K k g) = g := by
  ext ⟨x, hx⟩; have hx' := hx; rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx'
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx'
  obtain ⟨t, ht, hxt⟩ := (mem_simplexFace_iff_exists_edgeParam K m x).mp hm
  have hm_sub : x ∈ (hctSubTriangle K m).closedInterior := (mem_closedInterior_hctSubTriangle_iff
    K m x).mpr
    ⟨hm.2.ge, fun j ↦ hm.2 ▸ (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hm.1 j⟩
  rw [hctBoundaryTrace_apply]; dsimp only [liftBoundaryPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mkHctLocal_apply K k _ _ _ hm.1]
  have hsum_bub : ∑ i : Fin 3, edgeBubbleFun K k i g x = edgeBubblePolyFun K k m g x := by
    rw [Finset.sum_eq_single m]
    · exact Set.indicator_of_mem hm_sub _
    · intro i _ him; exact edgeBubbleFun_eq_zero_on_ne K k him.symm g hm_sub
    · intro hnot; exact (hnot (Finset.mem_univ m)).elim
  rw [hsum_bub, fin3_sum_split m]
  have hb0 : barycentricCoord K m x = 0 := hm.2
  have hb1 : barycentricCoord K (m + 1) x = 1 - t := hxt ▸ barycentricCoord_edgeParam_add_one K m t
  have hb2 : barycentricCoord K (m + 2) x = t := hxt ▸ barycentricCoord_edgeParam_add_two K m t
  let P := edgeUnivariatePoly K k m g
  have hbub_val : edgeBubblePolyFun K k m g x =
      P.eval t - (P.eval 0 * (1 - t) + P.eval 1 * t) := by
    dsimp only [edgeBubblePolyFun, P]
    rw [hb0, hb1, hb2, sub_zero, sub_zero, show (1 - t) + t = 1 by ring]
    have heval : ∀ s : ℝ, P.eval s = P.coeff 0 + ∑ n ∈ Finset.Icc 1 k, P.coeff n * s ^ n :=
      fun s ↦ by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_edgeUnivariatePoly_le K k m
          g)), Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]; simp; rfl
    have hP0 : P.eval 0 = P.coeff 0 := by
      rw [heval 0, Finset.sum_eq_zero fun n hn ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)], add_zero]
    have hsum_eq : (∑ n ∈ Finset.Icc 1 k, P.coeff n * (t ^ n - t * 1 ^ (n - 1))) =
        (∑ n ∈ Finset.Icc 1 k, P.coeff n * t ^ n) - t * ∑ n ∈ Finset.Icc 1 k, P.coeff n := by
      simp_rw [one_pow, mul_one, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsum_eq, heval t, show P.eval 1 = P.coeff 0 + ∑ n ∈ Finset.Icc 1 k, P.coeff n by
      simpa using heval 1, hP0]; ring
  have hev0 : P.eval 0 = g.1 ⟨K.points (m + 1), vertex_mem_frontier K (m + 1)⟩ := by
    dsimp only [P]; rw [eval_edgeUnivariatePoly K k m g ⟨le_rfl, zero_le_one⟩]
    exact congrArg g.1 (Subtype.ext (edgeParam_zero K m))
  have hev1 : P.eval 1 = g.1 ⟨K.points (m + 2), vertex_mem_frontier K (m + 2)⟩ := by
    dsimp only [P]; rw [eval_edgeUnivariatePoly K k m g ⟨zero_le_one, le_rfl⟩]
    exact congrArg g.1 (Subtype.ext (edgeParam_one K m))
  have hgt : P.eval t = g.1 ⟨x, hx⟩ := by
    dsimp only [P]; rw [eval_edgeUnivariatePoly K k m g ht]
    exact congrArg g.1 (Subtype.ext hxt.symm)
  rw [hb0, hb1, hb2, mul_zero, zero_add, hbub_val, hev0, hev1, hgt]; ring
/-- `hctBoundaryTrace K k` is surjective onto `boundaryPolySpace K k`. -/
theorem hctBoundaryTrace_surjective (K : Tri2) (k : ℕ) :
    Function.Surjective (hctBoundaryTrace K k) :=
  fun g ↦ ⟨liftBoundaryPoly K k g, hctBoundaryTrace_liftBoundaryPoly K k g⟩
/-- Canonical linear embedding `hctLocalSpace K k →ₗ[ℝ] W^{1,2}(interior K)`. -/
@[expose] noncomputable def hctLocalToW1p (K : Tri2) (k : ℕ) :
    hctLocalSpace K k →ₗ[ℝ] TauCeti.W1p volume (hctOpen K) 2 :=
  FiniteElement.scalarFEToW1p (isConformingMesh_hctMesh K)
theorem value_hctLocalToW1p_ae (K : Tri2) (k : ℕ) (v : hctLocalSpace K k) :
    (TauCeti.W1p.value (hctLocalToW1p K k v) : Vec2 → ℝ) =ᵐ[volume.restrict (hctOpen K)] v :=
  value_scalarFEToW1p_ae (isConformingMesh_hctMesh K) v
theorem gradient_hctLocalToW1p_ae (K : Tri2) (k : ℕ) (v : hctLocalSpace K k) :
    (TauCeti.W1p.gradient (hctLocalToW1p K k v) : Vec2 → Vec2) =ᵐ[volume.restrict (hctOpen K)]
      v.grad := gradient_scalarFEToW1p_ae (isConformingMesh_hctMesh K) v
/-- `hctLocalToW1p K k` is injective. -/
theorem hctLocalToW1p_injective (K : Tri2) (k : ℕ) : Function.Injective (hctLocalToW1p K k) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hval : (v : Vec2 → ℝ) =ᵐ[volume.restrict (interior K.closedInterior)] 0 :=
    (value_hctLocalToW1p_ae K k v).symm.trans (by
      rw [show TauCeti.W1p.value (hctLocalToW1p K k v) = 0 from by
        rw [hv, ← TauCeti.W1p.valueL_apply, map_zero]]; exact Lp.coeFn_zero ℝ 2 _)
  have hcont : ContinuousOn (v : Vec2 → ℝ) (interior K.closedInterior) :=
    v.continuousOn_closure.mono (by rw [closure_interior_closedInterior K]; exact interior_subset)
  exact ConformingFE.ext_iff_eqOn_domain.mpr fun x hx ↦
    Measure.eqOn_open_of_ae_eq hval isOpen_interior hcont continuousOn_const hx
/-- Functions in `hctLocalZeroSpace K k` map into `W^{1,2}_0(interior K)`. -/
theorem hctLocalToW1p_mem_w1p0Submodule (K : Tri2) (k : ℕ) {v : hctLocalSpace K k}
    (hv : v ∈ hctLocalZeroSpace K k) :
    hctLocalToW1p K k v ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2 :=
  scalarFEToW1p_mem_w1p0Submodule (isConformingMesh_hctMesh K) fun x hx ↦
    hv x (frontier_closedInterior_eq_frontier_interior K ▸ hx)
/-- Canonical injective linear embedding `hctLocalZeroSpace K k →ₗ[ℝ] W^{1,2}_0(interior K)`. -/
@[expose] noncomputable def hctLocalZeroToW1p0 (K : Tri2) (k : ℕ) :
    hctLocalZeroSpace K k →ₗ[ℝ] TauCeti.W1p0 volume (hctOpen K) 2 where
  toFun v := ⟨hctLocalToW1p K k v.1, hctLocalToW1p_mem_w1p0Submodule K k v.2⟩
  map_add' v₁ v₂ := Subtype.ext (map_add (hctLocalToW1p K k) v₁.1 v₂.1)
  map_smul' c v := Subtype.ext (map_smul (hctLocalToW1p K k) c v.1)
theorem coe_hctLocalZeroToW1p0 (K : Tri2) (k : ℕ) (v : hctLocalZeroSpace K k) :
    ((hctLocalZeroToW1p0 K k v : TauCeti.W1p0 volume (hctOpen K) 2) :
      TauCeti.W1p volume (hctOpen K) 2) = hctLocalToW1p K k v.1 := rfl
theorem hctLocalZeroToW1p0_injective (K : Tri2) (k : ℕ) :
    Function.Injective (hctLocalZeroToW1p0 K k) := fun _ _ h ↦
  Subtype.ext (hctLocalToW1p_injective K k (congrArg Subtype.val h))
/-- Exact `L^2(interior K)` gradient inner product identity under `hctLocalToW1p K k`. -/
theorem inner_gradient_hctLocalToW1p (K : Tri2) (k : ℕ) (u v : hctLocalSpace K k) :
    ⟪TauCeti.W1p.gradient (hctLocalToW1p K k u), TauCeti.W1p.gradient (hctLocalToW1p K k v)⟫ =
      pressureGradInner (isConformingMesh_hctMesh K) k u v := by
  rw [L2.inner_def, pressureGradInner_def]; refine integral_congr_ae ?_
  filter_upwards [gradient_hctLocalToW1p_ae K k u, gradient_hctLocalToW1p_ae K k v] with x hu hv
  rw [hu, hv]
/-- `pressureGradNormSq` is strictly positive definite on `hctLocalZeroSpace K k`. -/
theorem pressureGradNormSq_eq_zero_iff_of_mem_hctLocalZeroSpace (K : Tri2) (k : ℕ)
    {w : hctLocalSpace K k} (hw : w ∈ hctLocalZeroSpace K k) :
    pressureGradNormSq (isConformingMesh_hctMesh K) k w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, pressureGradNormSq_zero]⟩
  obtain ⟨c, hc⟩ := (pressureGradNormSq_eq_zero_iff_const (isConformingMesh_hctMesh K)
    (isPreconnected_hctOpen K) w).mp h0
  rw [closure_interior_closedInterior K] at hc
  have hc0 : c = 0 := by
    rw [← hc (K.points 0) (K.point_mem_closedInterior 0)]
    exact hw (K.points 0) (vertex_mem_frontier K 0)
  exact ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx; rw [hc x hx, hc0]; rfl
end LocalHctSpace

/-! ### 5. Barycentric Center Hat Function and Degree-`(k - 2)` Multiplier Lemma -/

section BarycenterHat
/-- The $P_1$ barycentric hat function $\phi_{\mathbf{x}_0}$ on the HCT 3-split of `K`. -/
@[expose] noncomputable def hctBarycenterHat (K : Tri2) (x : Vec2) : ℝ :=
  K.closedInterior.indicator (fun y ↦ 3 * min (barycentricCoord K 0 y)
    (min (barycentricCoord K 1 y) (barycentricCoord K 2 y))) x
theorem hctBarycenterHat_eq_on_closedInterior (K : Tri2) {x : Vec2} (hx : x ∈ K.closedInterior) :
    hctBarycenterHat K x = 3 * min (barycentricCoord K 0 x)
      (min (barycentricCoord K 1 x) (barycentricCoord K 2 x)) := Set.indicator_of_mem hx _
theorem hctBarycenterHat_eq_zero_of_notMem (K : Tri2) {x : Vec2} (hx : x ∉ K.closedInterior) :
    hctBarycenterHat K x = 0 := Set.indicator_of_notMem hx _
theorem hctBarycenterHat_nonneg (K : Tri2) (x : Vec2) : 0 ≤ hctBarycenterHat K x := by
  by_cases hx : x ∈ K.closedInterior
  · rw [hctBarycenterHat_eq_on_closedInterior K hx]
    have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
    exact mul_nonneg (by norm_num) (le_min (hnn 0) (le_min (hnn 1) (hnn 2)))
  · rw [hctBarycenterHat_eq_zero_of_notMem K hx]
@[simp, grind =] theorem hctBarycenterHat_barycenter (K : Tri2) :
    hctBarycenterHat K (simplexBarycenter K) = 1 := by
  have hmem : simplexBarycenter K ∈ K.closedInterior :=
    (mem_closedInterior_iff_barycentricCoord_nonneg K _).mpr fun i ↦ by
      rw [barycentricCoord_apply_simplexBarycenter]; positivity
  rw [hctBarycenterHat_eq_on_closedInterior K hmem, barycentricCoord_apply_simplexBarycenter,
    barycentricCoord_apply_simplexBarycenter, barycentricCoord_apply_simplexBarycenter]; norm_num
theorem hctBarycenterHat_pos_interior (K : Tri2) {x : Vec2} (hx : x ∈ interior K.closedInterior) :
    0 < hctBarycenterHat K x := by
  rw [hctBarycenterHat_eq_on_closedInterior K (interior_subset hx)]
  have hpos := (mem_interior_closedInterior_iff K x).mp hx
  exact mul_pos (by norm_num) (lt_min (hpos 0) (lt_min (hpos 1) (hpos 2)))
theorem hctBarycenterHat_frontier (K : Tri2) {x : Vec2} (hx : x ∈ frontier K.closedInterior) :
    hctBarycenterHat K x = 0 := by
  rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [hctBarycenterHat_eq_on_closedInterior K hi.1]
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hi.1
  have hmin : min (barycentricCoord K 0 x)
      (min (barycentricCoord K 1 x) (barycentricCoord K 2 x)) = 0 := by
    refine le_antisymm ?_ (le_min (hnn 0) (le_min (hnn 1) (hnn 2)))
    fin_cases i <;> [exact (min_le_left _ _).trans hi.2.le;
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hi.2.le);
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hi.2.le)]
  rw [hmin, mul_zero]
theorem hctBarycenterHat_eq_barycentricCoord (K : Tri2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ (hctSubTriangle K i).closedInterior) :
    hctBarycenterHat K x = barycentricCoord (hctSubTriangle K i) i x := by
  rw [hctBarycenterHat_eq_on_closedInterior K (hctSubTriangle_closedInterior_subset K i hx),
    barycentricCoord_hctSubTriangle_self]
  obtain ⟨_, hle⟩ := (mem_closedInterior_hctSubTriangle_iff K i x).mp hx
  have hmin : min (barycentricCoord K 0 x)
      (min (barycentricCoord K 1 x) (barycentricCoord K 2 x)) = barycentricCoord K i x := by
    refine le_antisymm ?_ (le_min (hle 0) (le_min (hle 1) (hle 2)))
    fin_cases i <;> [exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _);
      exact (min_le_right _ _).trans (min_le_right _ _)]
  rw [hmin]
theorem hctBarycenterHat_continuousOn (K : Tri2) :
    ContinuousOn (hctBarycenterHat K) K.closedInterior :=
  (continuous_const.mul ((barycentricCoord K 0).continuous_of_finiteDimensional.min
    ((barycentricCoord K 1).continuous_of_finiteDimensional.min
      (barycentricCoord K 2).continuous_of_finiteDimensional))).continuousOn.congr
    fun _ hx ↦ hctBarycenterHat_eq_on_closedInterior K hx
/-- The barycentric center hat $\phi_{\mathbf{x}_0}$ as an element of `hctLocalSpace K 1`. -/
@[expose] noncomputable def hctBarycenterHatFE (K : Tri2) : hctLocalSpace K 1 :=
  mkHctLocal K 1 (hctBarycenterHat K) (hctBarycenterHat_continuousOn K) fun i ↦
    ⟨barycentricCoord (hctSubTriangle K i) i, polyFun_affineMap_mem _, fun _ hx ↦
      hctBarycenterHat_eq_barycentricCoord K i hx⟩
@[simp, grind =] theorem hctBarycenterHatFE_apply (K : Tri2) (x : Vec2) :
    hctBarycenterHatFE K x = hctBarycenterHat K x := by
  by_cases hx : x ∈ K.closedInterior
  · exact mkHctLocal_apply K 1 _ _ _ hx
  · rw [(hctBarycenterHatFE K).apply_eq_zero_of_notMem_closure
        (by rwa [closure_interior_closedInterior K]), hctBarycenterHat_eq_zero_of_notMem K hx]
theorem hctBarycenterHatFE_mem_hctLocalZeroSpace (K : Tri2) :
    hctBarycenterHatFE K ∈ hctLocalZeroSpace K 1 := fun x hx ↦ by
  rw [hctBarycenterHatFE_apply]; exact hctBarycenterHat_frontier K hx
theorem hctBarycenterHatFE_ne_zero (K : Tri2) : hctBarycenterHatFE K ≠ 0 := fun h0 ↦ by
  simpa [hctBarycenterHat_barycenter] using DFunLike.congr_fun h0 (simplexBarycenter K)
/-- For `k ≥ 2`, multiplying a polynomial `p ∈ Module.polyFunSubmodule Vec2 (k - 2)` by the
barycentric center hat $\phi_{\mathbf{x}_0}$ yields an element of `hctLocalZeroSpace K k`. -/
@[expose] noncomputable def hctBarycenterMul (K : Tri2) (k : ℕ) (hk : 2 ≤ k) :
    Module.polyFunSubmodule Vec2 (k - 2) →ₗ[ℝ] hctLocalZeroSpace K k where
  toFun p :=
    ⟨mkHctLocal K k (fun x ↦ p.1 x * hctBarycenterHat K x)
        (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            p.2).1.continuous.continuousOn).mul (hctBarycenterHat_continuousOn K))
        fun i ↦ ⟨fun x ↦ p.1 x * barycentricCoord (hctSubTriangle K i) i x,
          Module.polyFunSubmodule_mono (by omega)
            (polyFun_mul_mem p.2 (polyFun_affineMap_mem (barycentricCoord (hctSubTriangle K i) i))),
          fun x hx ↦ by dsimp only; rw [hctBarycenterHat_eq_barycentricCoord K i hx]⟩,
      fun x hx ↦ by
        have hxcl : x ∈ K.closedInterior := by
          have h := frontier_subset_closure hx; rwa [(isClosed_closedInterior K).closure_eq] at h
        rw [mkHctLocal_apply K k _ _ _ hxcl, hctBarycenterHat_frontier K hx, mul_zero]⟩
  map_add' p₁ p₂ := Subtype.ext <| ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx; simp [mkHctLocal_apply _ _ _ _ _ hx, add_mul]
  map_smul' c p := Subtype.ext <| ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx; simp [mkHctLocal_apply _ _ _ _ _ hx, mul_assoc]
@[simp, grind =] theorem hctBarycenterMul_apply (K : Tri2) (k : ℕ) (hk : 2 ≤ k)
    (p : Module.polyFunSubmodule Vec2 (k - 2)) (x : Vec2) :
    ((hctBarycenterMul K k hk p : hctLocalZeroSpace K k) : hctLocalSpace K k) x =
      p.1 x * hctBarycenterHat K x := by
  by_cases hx : x ∈ K.closedInterior
  · dsimp only [hctBarycenterMul, LinearMap.coe_mk, AddHom.coe_mk]
    exact mkHctLocal_apply K k _ _ _ hx
  · rw [((hctBarycenterMul K k hk p : hctLocalZeroSpace K k) :
        hctLocalSpace K k).apply_eq_zero_of_notMem_closure
        (by rwa [closure_interior_closedInterior K]),
      hctBarycenterHat_eq_zero_of_notMem K hx, mul_zero]
/-- **Positivity-based polynomial annihilation**: if `p ∈ Module.polyFunSubmodule Vec2 m` satisfies
`∫ x in interior K.closedInterior, (p x) ^ 2 * hctBarycenterHat K x = 0`, then `p = 0`. -/
theorem eq_zero_of_setIntegral_sq_mul_hctBarycenterHat_eq_zero (K : Tri2) {m : ℕ}
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 m)
    (hint0 : ∫ x in interior K.closedInterior, (p x) ^ 2 * hctBarycenterHat K x = 0) : p = 0 := by
  have hf_cont : ContinuousOn (fun x ↦ (p x) ^ 2 * hctBarycenterHat K x) K.closedInterior :=
    (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous.pow
      2).continuousOn).mul (hctBarycenterHat_continuousOn K)
  have hf_int : IntegrableOn (fun x ↦ (p x) ^ 2 * hctBarycenterHat K x)
      (interior K.closedInterior) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedInterior K)).mono_set interior_subset
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (sq_nonneg _) (hctBarycenterHat_nonneg K x)) hf_int).mp hint0
  have heq_open := Measure.eqOn_open_of_ae_eq hae isOpen_interior
    (hf_cont.mono interior_subset) continuousOn_const
  have hInt : (interior (interior K.closedInterior)).Nonempty := by
    rw [interior_interior (s := K.closedInterior)]; exact nonempty_interior_closedInterior K
  exact polyFunSubmodule_eq_zero_of_eqOn_zero hInt hp fun x hx ↦ sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (heq_open hx)).resolve_right (hctBarycenterHat_pos_interior K hx).ne')
/-- Bundled `hctBarycenterMul` version of `eq_zero_of_setIntegral_sq_mul_hctBarycenterHat_eq_zero`.
-/
theorem eq_zero_of_setIntegral_mul_hctBarycenterMul_eq_zero (K : Tri2) (k : ℕ) (hk : 2 ≤ k)
    (p : Module.polyFunSubmodule Vec2 (k - 2)) (hint0 : ∫ x in interior K.closedInterior, p.1 x *
      ((hctBarycenterMul K k hk p : hctLocalZeroSpace K k) : hctLocalSpace K k) x = 0) : p = 0 := by
  rw [show (fun x ↦ p.1 x * ((hctBarycenterMul K k hk p : hctLocalZeroSpace K k) :
      hctLocalSpace K k) x) = fun x ↦ (p.1 x) ^ 2 * hctBarycenterHat K x by
    ext x; rw [hctBarycenterMul_apply]; ring] at hint0
  exact Subtype.ext (eq_zero_of_setIntegral_sq_mul_hctBarycenterHat_eq_zero K p.2 hint0)
end BarycenterHat
/-! ### 6. Local HCT Gradient Interpolation Operator (`localHctGradInterp`) -/
section LocalHctGradInterp
private noncomputable def localHctZeroBilinear (K : Tri2) (k : ℕ) :
    hctLocalZeroSpace K k →ₗ[ℝ] hctLocalZeroSpace K k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ pressureGradInner (isConformingMesh_hctMesh K) k u.1 v.1
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  map_add' _ _ := by ext v; simp [map_add]
  map_smul' _ _ := by ext v; simp [map_smul]
private lemma localHctZeroBilinear_definite (K : Tri2) (k : ℕ) :
    ∀ u : hctLocalZeroSpace K k, u ≠ 0 → localHctZeroBilinear K k u u ≠ 0 := fun u hu heq ↦
  hu (Subtype.ext ((pressureGradNormSq_eq_zero_iff_of_mem_hctLocalZeroSpace K k u.2).mp heq))
private noncomputable def localHctZeroSolve (K : Tri2) (k : ℕ) :
    (hctLocalZeroSpace K k →ₗ[ℝ] ℝ) →ₗ[ℝ] hctLocalZeroSpace K k :=
  let hex : ∀ ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ,
      ∃! u : hctLocalZeroSpace K k, ∀ v, localHctZeroBilinear K k u v = ℓ v :=
    fun ℓ ↦ existsUnique_bilinear_eq_of_definite (localHctZeroBilinear K k)
      (localHctZeroBilinear_definite K k) ℓ
  { toFun := fun ℓ ↦ (hex ℓ).choose
    map_add' := fun ℓ₁ ℓ₂ ↦ ((hex (ℓ₁ + ℓ₂)).choose_spec.2
      ((hex ℓ₁).choose + (hex ℓ₂).choose) fun v ↦ by
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, (hex ℓ₁).choose_spec.1 v,
          (hex ℓ₂).choose_spec.1 v]).symm
    map_smul' := fun c ℓ ↦ ((hex (c • ℓ)).choose_spec.2 (c • (hex ℓ).choose) fun v ↦ by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        (hex ℓ).choose_spec.1 v]).symm }
private lemma localHctZeroSolve_spec (K : Tri2) (k : ℕ) (ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ)
    (v : hctLocalZeroSpace K k) :
    pressureGradInner (isConformingMesh_hctMesh K) k (localHctZeroSolve K k ℓ).1 v.1 = ℓ v :=
  (existsUnique_bilinear_eq_of_definite (localHctZeroBilinear K k)
    (localHctZeroBilinear_definite K k) ℓ).choose_spec.1 v
private noncomputable def remFunctional (K : Tri2) (k : ℕ)
    (g : boundaryPolySpace K k) (ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ) :
    hctLocalZeroSpace K k →ₗ[ℝ] ℝ where
  toFun w := ℓ w - pressureGradInner (isConformingMesh_hctMesh K) k (liftBoundaryPoly K k g) w.1
  map_add' _ _ := by simp only [map_add, Submodule.coe_add]; ring
  map_smul' _ _ := by simp only [map_smul, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]; ring
/-- General functional form of the local HCT gradient interpolation operator on `K`. -/
noncomputable def localHctGradInterpFun (K : Tri2) (k : ℕ) :
    boundaryPolySpace K k × (hctLocalZeroSpace K k →ₗ[ℝ] ℝ) →ₗ[ℝ] hctLocalSpace K k where
  toFun p := liftBoundaryPoly K k p.1 + (localHctZeroSolve K k (remFunctional K k p.1 p.2)).1
  map_add' p₁ p₂ := by
    have hrem : remFunctional K k (p₁.1 + p₂.1) (p₁.2 + p₂.2) =
        remFunctional K k p₁.1 p₁.2 + remFunctional K k p₂.1 p₂.2 := by
      ext w; simp [remFunctional, map_add]; ring
    change liftBoundaryPoly K k (p₁.1 + p₂.1) +
        (localHctZeroSolve K k (remFunctional K k (p₁.1 + p₂.1) (p₁.2 + p₂.2))).1 = _
    rw [map_add, hrem, map_add, Submodule.coe_add]; abel
  map_smul' c p := by
    have hrem : remFunctional K k (c • p.1) (c • p.2) = c • remFunctional K k p.1 p.2 := by
      ext w; simp [remFunctional, map_smul, smul_eq_mul]; ring
    change liftBoundaryPoly K k (c • p.1) +
        (localHctZeroSolve K k (remFunctional K k (c • p.1) (c • p.2))).1 = _
    rw [RingHom.id_apply, map_smul, hrem, map_smul, SetLike.val_smul, smul_add]
theorem localHctGradInterpFun_boundaryTrace (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ) :
    hctBoundaryTrace K k (localHctGradInterpFun K k (g, ℓ)) = g := by
  dsimp only [localHctGradInterpFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, hctBoundaryTrace_liftBoundaryPoly, LinearMap.mem_ker.mp
    ((ker_hctBoundaryTrace K k).symm ▸ (localHctZeroSolve K k _).2), add_zero]
theorem localHctGradInterpFun_grad_eq (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ) (w : hctLocalZeroSpace K k) :
    pressureGradInner (isConformingMesh_hctMesh K) k
      (localHctGradInterpFun K k (g, ℓ)) w.1 = ℓ w := by
  dsimp only [localHctGradInterpFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, LinearMap.add_apply, localHctZeroSolve_spec]
  dsimp only [remFunctional, LinearMap.coe_mk, AddHom.coe_mk]; ring
/-- Existence and uniqueness for the general functional form `localHctGradInterpFun`. -/
theorem existsUnique_localHctGradInterpFun (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (ℓ : hctLocalZeroSpace K k →ₗ[ℝ] ℝ) :
    ∃! v : hctLocalSpace K k, hctBoundaryTrace K k v = g ∧ ∀ w : hctLocalZeroSpace K k,
      pressureGradInner (isConformingMesh_hctMesh K) k v w.1 = ℓ w := by
  refine ⟨localHctGradInterpFun K k (g, ℓ),
    ⟨localHctGradInterpFun_boundaryTrace K k g ℓ, localHctGradInterpFun_grad_eq K k g ℓ⟩, ?_⟩
  rintro v' ⟨hv'_bdry, hv'_grad⟩; set v₀ := localHctGradInterpFun K k (g, ℓ)
  have hz : v' - v₀ ∈ hctLocalZeroSpace K k := fun x hx ↦ by
    have h1 := congrArg (fun q : boundaryPolySpace K k ↦ q.1 ⟨x, hx⟩) hv'_bdry
    have h2 := congrArg (fun q : boundaryPolySpace K k ↦ q.1 ⟨x, hx⟩)
      (localHctGradInterpFun_boundaryTrace K k g ℓ)
    rw [hctBoundaryTrace_apply] at h1 h2; simp only [ConformingFE.coe_sub, Pi.sub_apply]; linarith
  refine sub_eq_zero.mp ((pressureGradNormSq_eq_zero_iff_of_mem_hctLocalZeroSpace K k hz).mp ?_)
  rw [pressureGradNormSq_def, LinearMap.map_sub (pressureGradInner (isConformingMesh_hctMesh K) k)
      v' v₀, LinearMap.sub_apply, hv'_grad ⟨v' - v₀, hz⟩,
    localHctGradInterpFun_grad_eq K k g ℓ ⟨v' - v₀, hz⟩, sub_self]
private lemma w1p_gradient_smul (K : Tri2) (c : ℝ) (u : TauCeti.W1p volume (hctOpen K) 2) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
/-- Linear Sobolev gradient pairing `u ↦ (w ↦ ⟪∇u, ∇w⟫_{L²(K)})` on `W^{1,2}(interior K)`. -/
noncomputable def hctGradFunctional (K : Tri2) (k : ℕ) :
    TauCeti.W1p volume (hctOpen K) 2 →ₗ[ℝ] (hctLocalZeroSpace K k →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun w ↦ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫
      map_add' := fun w₁ w₂ ↦ by
        rw [Submodule.coe_add, map_add, TauCeti.W1p.gradient_add, inner_add_right]
      map_smul' := fun c w ↦ by
        rw [SetLike.val_smul, map_smul, w1p_gradient_smul, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro w
    change ⟪TauCeti.W1p.gradient (u₁ + u₂), TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ =
      ⟪TauCeti.W1p.gradient u₁, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ +
        ⟪TauCeti.W1p.gradient u₂, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫
    rw [TauCeti.W1p.gradient_add, inner_add_left]
  map_smul' c u := by
    apply LinearMap.ext; intro w
    change ⟪TauCeti.W1p.gradient (c • u), TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ =
      (RingHom.id ℝ) c • ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫
    rw [w1p_gradient_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
/-- **Local HCT gradient interpolation operator** $\Pi^\nabla_K$. -/
noncomputable def localHctGradInterp (K : Tri2) (k : ℕ) :
    boundaryPolySpace K k × TauCeti.W1p volume (hctOpen K) 2 →ₗ[ℝ] hctLocalSpace K k :=
  localHctGradInterpFun K k ∘ₗ LinearMap.prodMap LinearMap.id (hctGradFunctional K k)
theorem localHctGradInterp_boundaryTrace (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctBoundaryTrace K k (localHctGradInterp K k (g, u)) = g :=
  localHctGradInterpFun_boundaryTrace K k g (hctGradFunctional K k u)
theorem localHctGradInterp_grad_eq (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (u : TauCeti.W1p volume (hctOpen K) 2) (w : hctLocalZeroSpace K k) :
    ⟪TauCeti.W1p.gradient (hctLocalToW1p K k (localHctGradInterp K k (g, u))),
        TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ := by
  rw [inner_gradient_hctLocalToW1p]; exact localHctGradInterpFun_grad_eq K k g _ w
/-- Existence and uniqueness specification of `localHctGradInterp`. -/
theorem existsUnique_localHctGradInterp (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (u : TauCeti.W1p volume (hctOpen K) 2) : ∃! v : hctLocalSpace K k,
      hctBoundaryTrace K k v = g ∧ ∀ w : hctLocalZeroSpace K k,
        ⟪TauCeti.W1p.gradient (hctLocalToW1p K k v),
          TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ =
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ := by
  refine ⟨localHctGradInterp K k (g, u),
    ⟨localHctGradInterp_boundaryTrace K k g u, localHctGradInterp_grad_eq K k g u⟩, ?_⟩
  rintro v ⟨hv_bdry, hv_grad⟩
  refine (existsUnique_localHctGradInterpFun K k g (hctGradFunctional K k u)).unique
    ⟨hv_bdry, fun w ↦ by rw [← inner_gradient_hctLocalToW1p]; exact hv_grad w⟩
    ⟨localHctGradInterp_boundaryTrace K k g u, fun w ↦ by
      rw [← inner_gradient_hctLocalToW1p]; exact localHctGradInterp_grad_eq K k g u w⟩
/-- `localHctGradInterp` reproduces every local HCT function `v ∈ hctLocalSpace K k`. -/
theorem localHctGradInterp_self (K : Tri2) (k : ℕ) (v : hctLocalSpace K k) :
    localHctGradInterp K k (hctBoundaryTrace K k v, hctLocalToW1p K k v) = v :=
  (existsUnique_localHctGradInterp K k (hctBoundaryTrace K k v) (hctLocalToW1p K k v)).unique
    ⟨localHctGradInterp_boundaryTrace K k _ _, localHctGradInterp_grad_eq K k _ _⟩
    ⟨rfl, fun _ ↦ rfl⟩
/-- **Polynomial preservation**: `localHctGradInterp` preserves `P_k(K)` identically. -/
theorem localHctGradInterp_polyFun (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    localHctGradInterp K k (boundaryPolyOfPolyFun K k p,
      hctLocalToW1p K k (polyToHctLocal K k p)) = polyToHctLocal K k p := by
  rw [← hctBoundaryTrace_polyToHctLocal K k p]; exact localHctGradInterp_self K k _
/-- Galerkin orthogonality of `localHctGradInterp`. -/
theorem localHctGradInterp_grad_orthog (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (u : TauCeti.W1p volume (hctOpen K) 2) (w : hctLocalZeroSpace K k) :
    ⟪TauCeti.W1p.gradient (u - hctLocalToW1p K k (localHctGradInterp K k (g, u))),
      TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ = 0 := by
  rw [TauCeti.W1p.gradient_sub, inner_sub_left, localHctGradInterp_grad_eq K k g u w, sub_self]
/-- **Best $H^1$-seminorm approximation**: among all `v ∈ hctLocalSpace K k` matching `g` on `∂K`,
`localHctGradInterp K k (g, u)` minimizes `‖∇(u - v)‖_{L²(K)}`. -/
theorem norm_gradient_sub_localHctGradInterp_le (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k)
    (u : TauCeti.W1p volume (hctOpen K) 2) {v : hctLocalSpace K k}
    (hv : hctBoundaryTrace K k v = g) :
    ‖TauCeti.W1p.gradient (u - hctLocalToW1p K k (localHctGradInterp K k (g, u)))‖ ≤
      ‖TauCeti.W1p.gradient (u - hctLocalToW1p K k v)‖ := by
  let vh := localHctGradInterp K k (g, u)
  have hdiff : vh - v ∈ hctLocalZeroSpace K k := by
    rw [← ker_hctBoundaryTrace K k, LinearMap.mem_ker, map_sub,
      localHctGradInterp_boundaryTrace, hv, sub_self]
  have horth := localHctGradInterp_grad_orthog K k g u ⟨vh - v, hdiff⟩
  have hsplit : TauCeti.W1p.gradient (u - hctLocalToW1p K k v) =
      TauCeti.W1p.gradient (u - hctLocalToW1p K k vh) +
        TauCeti.W1p.gradient (hctLocalToW1p K k (vh - v)) := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_sub, map_sub, TauCeti.W1p.gradient_sub]
    abel
  have hsq : ‖TauCeti.W1p.gradient (u - hctLocalToW1p K k vh)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (u - hctLocalToW1p K k v)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (hctLocalToW1p K k (vh - v))‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- $H^1$-seminorm stability at zero boundary trace: `‖∇(Π^∇_K(0, u))‖ ≤ ‖∇u‖`. -/
theorem norm_gradient_localHctGradInterp_zero_le (K : Tri2) (k : ℕ)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    ‖TauCeti.W1p.gradient (hctLocalToW1p K k (localHctGradInterp K k (0, u)))‖ ≤
      ‖TauCeti.W1p.gradient u‖ := by
  let vh := localHctGradInterp K k (0, u)
  have h0 : vh ∈ hctLocalZeroSpace K k := by
    rw [← ker_hctBoundaryTrace K k, LinearMap.mem_ker]
    exact localHctGradInterp_boundaryTrace K k 0 u
  have hcs := abs_real_inner_le_norm (TauCeti.W1p.gradient u)
    (TauCeti.W1p.gradient (hctLocalToW1p K k vh))
  rw [← localHctGradInterp_grad_eq K k 0 u ⟨vh, h0⟩, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at hcs
  by_cases hnz : ‖TauCeti.W1p.gradient (hctLocalToW1p K k vh)‖ = 0
  · rw [hnz]; exact norm_nonneg _
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz); nlinarith
end LocalHctGradInterp
/-! ### 7. Concrete Reference-Triangle Witnesses and Macro-Enrichment Separation -/
section Witnesses
/-- Concrete HCT conforming-mesh instantiation on `FiniteElement.refTriangle2D`. -/
theorem isConformingMesh_hctMesh_refTriangle2D :
    IsConformingMesh (interior refTriangle2D.closedInterior) (hctMesh refTriangle2D)
      (5 * (2 + 2 * Real.sqrt 2)) ((5 * (2 + 2 * Real.sqrt 2)) / 2) :=
  isConformingMesh_hctMesh_of_isShapeRegular isShapeRegularSimplex_refTriangle2D
/-- At `(1/3, 1/3)`, `hctBarycenterHat refTriangle2D` equals `1`. -/
theorem hctBarycenterHat_refTriangle2D_center :
    hctBarycenterHat refTriangle2D (WithLp.toLp 2 ![1 / 3, 1 / 3]) = 1 := by
  rw [← simplexBarycenter_refTriangle2D, hctBarycenterHat_barycenter]
/-- Strict enrichment witness: `hctBarycenterHatFE refTriangle2D` does not lie in `P_1(K)`. -/
theorem not_mem_range_polyToHctLocal_hctBarycenterHatFE :
    hctBarycenterHatFE refTriangle2D ∉ LinearMap.range (polyToHctLocal refTriangle2D 1) := by
  rintro ⟨p, hp⟩; obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp p.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have havg : p.1 (simplexBarycenter refTriangle2D) = (1 / 3 : ℝ) * (p.1 (refTriangle2D.points 0) +
      p.1 (refTriangle2D.points 1) + p.1 (refTriangle2D.points 2)) := by
    rw [hpr, hpr, hpr, hpr, simplexBarycenter_refTriangle2D, refTriangle2D_points_zero,
      refTriangle2D_points_one, refTriangle2D_points_two]
    simp only [MvPolynomial.eval_eq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsum : d 0 + d 1 ≤ 1 := by
      have := (MvPolynomial.le_totalDegree hd).trans hr
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
    have hprod : ∀ v : Fin 2 → ℝ, (∏ i ∈ d.support, v i ^ d i) = v 0 ^ d 0 * v 1 ^ d 1 :=
      fun v ↦ by rw [Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi], Fin.prod_univ_two]
    rw [hprod, hprod, hprod, hprod]
    rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1] <;> ring
  have hv : ∀ m : Fin 3, p.1 (refTriangle2D.points m) = 0 := fun m ↦ by
    have hval := DFunLike.congr_fun hp (refTriangle2D.points m)
    rw [polyToHctLocal_apply refTriangle2D 1 p (refTriangle2D.point_mem_closedInterior m),
      hctBarycenterHatFE_apply, hctBarycenterHat_frontier refTriangle2D
        (vertex_mem_frontier refTriangle2D m)] at hval
    exact hval
  have hbar := DFunLike.congr_fun hp (simplexBarycenter refTriangle2D)
  have hbar_cl : simplexBarycenter refTriangle2D ∈ refTriangle2D.closedInterior :=
    (mem_closedInterior_iff_barycentricCoord_nonneg refTriangle2D _).mpr fun i ↦ by
      rw [barycentricCoord_apply_simplexBarycenter]; positivity
  rw [polyToHctLocal_apply refTriangle2D 1 p hbar_cl, hctBarycenterHatFE_apply,
    hctBarycenterHat_barycenter] at hbar
  linarith [havg, hv 0, hv 1, hv 2]
/-- Concrete polynomial-preservation witness for `localHctGradInterp` on `refTriangle2D`. -/
theorem localHctGradInterp_refTriangle2D_polyFun_witness :
    let p : Module.polyFunSubmodule Vec2 1 := ⟨fun x ↦ x.ofLp 0 + 2 * x.ofLp 1,
      polyFun_affineMap_mem ⟨fun x ↦ x.ofLp 0 + 2 * x.ofLp 1,
        { toFun := fun v ↦ v.ofLp 0 + 2 * v.ofLp 1, map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }, fun _ _ ↦ by simp; ring⟩⟩
    localHctGradInterp refTriangle2D 1 (boundaryPolyOfPolyFun refTriangle2D 1 p,
      hctLocalToW1p refTriangle2D 1 (polyToHctLocal refTriangle2D 1 p)) =
      polyToHctLocal refTriangle2D 1 p :=
  localHctGradInterp_polyFun refTriangle2D 1 _
end Witnesses
end Papers.arxiv_2309_09660
end
