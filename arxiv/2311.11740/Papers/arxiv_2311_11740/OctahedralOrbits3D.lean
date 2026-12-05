module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.CubicalComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Vertex Neighborhoods, Octahedral Group $O_h$, and Orbit Separation via $f_{\mathrm{adj}}$

This module formalizes the 3D symmetry classification and Euclidean adjacency invariant from
Section 2.2 and Table 2 (`tab:3D_bitmap_contributions`) of Laky and Zavala (`arXiv:2311.11740`):

- The $2^8 = 256$ binary $2 \times 2 \times 2$ vertex neighborhoods (`Neighborhood3D`) and the
  full octahedral symmetry group $O_h$ (`OctahedralGroup`, order 48) acting by genuine Euclidean
  isometries on the unit cube `{0, 1}³ ⊂ EuclideanSpace ℝ (Fin 3)`.
- Equation (2.4) (`main.tex:385`): the pairwise Euclidean distance sum
  $f_{\mathrm{adj}}(\mathcal{V}) = \sum_{1 \le i < j \le |\mathcal{V}|} \|V_i - V_j\|_2$, its
  $O_h$-invariance, exact symbolic evaluation in $\mathbb{Z}[\sqrt{2}, \sqrt{3}] \subset \mathbb{R}$
  matching every row of Table 2, and strict separation inequalities across all classes.
- The 22 unique symmetry classes (`Pattern3D`), the bijection between $O_h$-orbits of
  `Neighborhood3D` and `Pattern3D`, and the complete-invariant theorem proving that active voxel
  count together with `effectiveFAdj` (using empty voxels for $|S| \ge 5$) completely separates
  all 22 $O_h$-orbits.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## 3D Vertex Neighborhoods and Cube Corner Indexing -/

/-- A $2 \times 2 \times 2$ binary neighborhood centered on a 3D grid vertex `(i, j, k)`.
Corner `x : Fin 3 → Fin 2` indexes voxel `(i - 1 + x 0, j - 1 + x 1, k - 1 + x 2)`. -/
@[ext]
structure Neighborhood3D where
  /-- Activity indicator for each of the 8 surrounding unit voxels. -/
  cell : (Fin 3 → Fin 2) → Bool
  deriving DecidableEq

/-- Equivalence between `Neighborhood3D` and `(Fin 3 → Fin 2) → Bool`. -/
def neighborhood3DEquiv : Neighborhood3D ≃ ((Fin 3 → Fin 2) → Bool) where
  toFun N := N.cell
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Neighborhood3D :=
  Fintype.ofEquiv ((Fin 3 → Fin 2) → Bool) neighborhood3DEquiv.symm

/-- There are $2^8 = 256$ positionally-different 3D vertex neighborhoods. -/
theorem card_neighborhood3D : Fintype.card Neighborhood3D = 256 := by
  rw [Fintype.card_congr neighborhood3DEquiv]
  simp

/-- Complement of a 3D neighborhood (swapping active and empty voxels). -/
@[expose] def Neighborhood3D.compl (N : Neighborhood3D) : Neighborhood3D where
  cell x := !N.cell x

/-- The $2 \times 2 \times 2$ binary neighborhood around 3D grid vertex `v` in `B`. -/
def vertexNeighborhood3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) : Neighborhood3D where
  cell x :=
    sampleField3D B ((v.1.val : ℤ) - 1 + (x 0).val) ((v.2.1.val : ℤ) - 1 + (x 1).val)
      ((v.2.2.val : ℤ) - 1 + (x 2).val)

/-- Equation lemma for `vertexNeighborhood3D`. -/
theorem vertexNeighborhood3D_cell {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) (x : Fin 3 → Fin 2) :
    (vertexNeighborhood3D B v).cell x =
      sampleField3D B ((v.1.val : ℤ) - 1 + (x 0).val) ((v.2.1.val : ℤ) - 1 + (x 1).val)
        ((v.2.2.val : ℤ) - 1 + (x 2).val) := by
  rfl

/-- Bijection `Fin 8 ≃ (Fin 3 → Fin 2)` matching Algorithm 4's binary encoding
`idx = b₀ + 2 b₁ + 4 b₂` (`alg:fill_data_3D`, `main.tex:947-970`). -/
@[expose] def cornerOfFin8 (k : Fin 8) : Fin 3 → Fin 2 :=
  fun i ↦ match i with
  | ⟨0, _⟩ => ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨(k.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨k.val / 4, by omega⟩

/-- Inverse map `(Fin 3 → Fin 2) → Fin 8` of `cornerOfFin8`. -/
@[expose] def fin8OfCorner (x : Fin 3 → Fin 2) : Fin 8 :=
  ⟨(x 0).val + 2 * (x 1).val + 4 * (x 2).val, by
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; omega⟩

/-- Equivalence between `Fin 8` and `Fin 3 → Fin 2`. -/
def fin8EquivCorner : Fin 8 ≃ (Fin 3 → Fin 2) where
  toFun := cornerOfFin8
  invFun := fin8OfCorner
  left_inv k := by fin_cases k <;> decide
  right_inv x := by
    funext i
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
    fin_cases i <;> dsimp [cornerOfFin8, fin8OfCorner] <;> ext <;> dsimp <;> omega

/-- Forward evaluation of `fin8EquivCorner`. -/
theorem fin8EquivCorner_apply (k : Fin 8) : fin8EquivCorner k = cornerOfFin8 k := by rfl

/-- Coordinate bit decomposition of `cornerOfFin8`. -/
theorem cornerOfFin8_val (k : Fin 8) :
    (cornerOfFin8 k 0).val = k.val % 2 ∧ (cornerOfFin8 k 1).val = (k.val / 2) % 2 ∧
      (cornerOfFin8 k 2).val = k.val / 4 := by
  fin_cases k <;> decide

/-- Inverse evaluation of `fin8EquivCorner`. -/
theorem fin8EquivCorner_symm_apply (x : Fin 3 → Fin 2) :
    fin8EquivCorner.symm x = fin8OfCorner x := by rfl

/-! ## Full Octahedral Symmetry Group $O_h$ Acting by Euclidean Isometries -/

/-- Flip a coordinate bit in `Fin 2` when `b = true`. -/
@[expose] def xorFin2 (b : Bool) (u : Fin 2) : Fin 2 :=
  if b then 1 - u else u

private theorem xorFin2_false (u : Fin 2) : xorFin2 false u = u := rfl

private theorem xorFin2_xor (b₁ b₂ : Bool) (u : Fin 2) :
    xorFin2 (xor b₁ b₂) u = xorFin2 b₁ (xorFin2 b₂ u) := by
  cases b₁ <;> cases b₂ <;> fin_cases u <;> decide

/-- The full octahedral symmetry group $O_h \cong (\mathbb{Z}/2\mathbb{Z})^3 \rtimes S_3$ of the
3-cube (order 48), consisting of coordinate flips and coordinate permutations. -/
@[ext]
structure OctahedralGroup where
  /-- Coordinate-reflection bits applied after permuting coordinates. -/
  flips : Fin 3 → Bool
  /-- Coordinate permutation in $S_3$. -/
  perm : Equiv.Perm (Fin 3)
  deriving DecidableEq

/-- Equivalence between `OctahedralGroup` and `(Fin 3 → Bool) × Equiv.Perm (Fin 3)`. -/
def octahedralGroupEquiv : OctahedralGroup ≃ (Fin 3 → Bool) × Equiv.Perm (Fin 3) where
  toFun g := (g.flips, g.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype OctahedralGroup :=
  Fintype.ofEquiv ((Fin 3 → Bool) × Equiv.Perm (Fin 3)) octahedralGroupEquiv.symm

/-- The full octahedral group $O_h$ has order $2^3 \cdot 3! = 48$. -/
theorem card_octahedralGroup : Fintype.card OctahedralGroup = 48 := by
  rw [Fintype.card_congr octahedralGroupEquiv]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_perm]
  decide

instance : Group OctahedralGroup where
  one := ⟨fun _ ↦ false, 1⟩
  mul g₁ g₂ := ⟨fun i ↦ xor (g₁.flips i) (g₂.flips (g₁.perm⁻¹ i)), g₁.perm * g₂.perm⟩
  inv g := ⟨fun i ↦ g.flips (g.perm i), g.perm⁻¹⟩
  mul_assoc g₁ g₂ g₃ := by
    apply OctahedralGroup.ext
    · funext i
      change xor (xor (g₁.flips i) (g₂.flips (g₁.perm⁻¹ i)))
          (g₃.flips ((g₁.perm * g₂.perm)⁻¹ i)) =
        xor (g₁.flips i) (xor (g₂.flips (g₁.perm⁻¹ i)) (g₃.flips (g₂.perm⁻¹ (g₁.perm⁻¹ i))))
      rw [mul_inv_rev]
      exact Bool.xor_assoc _ _ _
    · exact mul_assoc g₁.perm g₂.perm g₃.perm
  one_mul g := by
    apply OctahedralGroup.ext
    · funext i
      change xor false (g.flips ((1 : Equiv.Perm (Fin 3))⁻¹ i)) = g.flips i
      simp
    · exact one_mul g.perm
  mul_one g := by
    apply OctahedralGroup.ext
    · funext i
      change xor (g.flips i) false = g.flips i
      simp
    · exact mul_one g.perm
  inv_mul_cancel g := by
    apply OctahedralGroup.ext
    · funext i
      change xor (g.flips (g.perm i)) (g.flips (g.perm⁻¹⁻¹ i)) = false
      simp
    · exact inv_mul_cancel g.perm

/-- Left action of `OctahedralGroup` on the 8 vertices `Fin 3 → Fin 2` of the unit cube. -/
@[expose] def actCube (g : OctahedralGroup) (x : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  fun i ↦ xorFin2 (g.flips i) (x (g.perm⁻¹ i))

theorem actCube_one (x : Fin 3 → Fin 2) : actCube 1 x = x := by
  funext i
  change xorFin2 false (x ((1 : Equiv.Perm (Fin 3))⁻¹ i)) = x i
  simp [xorFin2_false]

theorem actCube_mul (g₁ g₂ : OctahedralGroup) (x : Fin 3 → Fin 2) :
    actCube (g₁ * g₂) x = actCube g₁ (actCube g₂ x) := by
  funext i
  change xorFin2 (xor (g₁.flips i) (g₂.flips (g₁.perm⁻¹ i)))
      (x ((g₁.perm * g₂.perm)⁻¹ i)) =
    xorFin2 (g₁.flips i) (xorFin2 (g₂.flips (g₁.perm⁻¹ i)) (x (g₂.perm⁻¹ (g₁.perm⁻¹ i))))
  rw [mul_inv_rev, xorFin2_xor]
  rfl

/-- Bijection induced by an octahedral symmetry `g` on the 8 corners of the unit cube. -/
def actCubeEquiv (g : OctahedralGroup) : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun := actCube g
  invFun := actCube g⁻¹
  left_inv x := by rw [← actCube_mul, inv_mul_cancel, actCube_one]
  right_inv x := by rw [← actCube_mul, mul_inv_cancel, actCube_one]

/-- Forward evaluation of `actCubeEquiv`. -/
theorem actCubeEquiv_apply (g : OctahedralGroup) (x : Fin 3 → Fin 2) :
    actCubeEquiv g x = actCube g x := by rfl

/-- Coordinate evaluation of `actCube`. -/
theorem actCube_apply (g : OctahedralGroup) (x : Fin 3 → Fin 2) (i : Fin 3) :
    actCube g x i = xorFin2 (g.flips i) (x (g.perm⁻¹ i)) := by rfl

instance : MulAction OctahedralGroup Neighborhood3D where
  smul g N := ⟨fun x ↦ N.cell (actCube g⁻¹ x)⟩
  one_smul N := by
    ext x
    change N.cell (actCube (1 : OctahedralGroup)⁻¹ x) = N.cell x
    rw [inv_one, actCube_one]
  mul_smul g₁ g₂ N := by
    ext x
    change N.cell (actCube (g₁ * g₂)⁻¹ x) = N.cell (actCube g₂⁻¹ (actCube g₁⁻¹ x))
    rw [mul_inv_rev, actCube_mul]

/-- Pointwise cell formula for the $O_h$-action on `Neighborhood3D`. -/
theorem smul_cell (g : OctahedralGroup) (N : Neighborhood3D) (x : Fin 3 → Fin 2) :
    (g • N).cell x = N.cell (actCube g⁻¹ x) := by
  rfl

/-- The $O_h$-action commutes with taking complements of 3D neighborhoods. -/
theorem smul_compl (g : OctahedralGroup) (N : Neighborhood3D) :
    g • N.compl = (g • N).compl := by
  ext x
  rfl

/-- Embed each cube corner `x : Fin 3 → Fin 2` into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cubePoint (x : Fin 3 → Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ ((x i).val : ℝ))

/-- Hamming distance between two corners of the unit 3-cube (takes values in `{0, 1, 2, 3}`). -/
@[expose] def hammingDist3 (x y : Fin 3 → Fin 2) : ℕ :=
  (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) + (if x 2 ≠ y 2 then 1 else 0)

private theorem xorFin2_ne_iff (b : Bool) (u v : Fin 2) :
    xorFin2 b u ≠ xorFin2 b v ↔ u ≠ v := by
  cases b <;> fin_cases u <;> fin_cases v <;> decide

/-- `hammingDist3` equals the sum over `Fin 3` of coordinate-inequality indicators. -/
private theorem hammingDist3_eq_sum (x y : Fin 3 → Fin 2) :
    hammingDist3 x y = ∑ i : Fin 3, if x i ≠ y i then 1 else 0 := by
  rw [Fin.sum_univ_three]
  rfl

/-- Every octahedral symmetry preserves Hamming distance on the 3-cube. -/
theorem hammingDist3_actCube (g : OctahedralGroup) (x y : Fin 3 → Fin 2) :
    hammingDist3 (actCube g x) (actCube g y) = hammingDist3 x y := by
  rw [hammingDist3_eq_sum, hammingDist3_eq_sum]
  have h1 :
      (∑ i : Fin 3, if actCube g x i ≠ actCube g y i then 1 else 0) =
      ∑ i : Fin 3, if x (g.perm⁻¹ i) ≠ y (g.perm⁻¹ i) then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [actCube, xorFin2_ne_iff]
  rw [h1]
  exact Equiv.sum_comp g.perm⁻¹ (fun j ↦ if x j ≠ y j then 1 else 0)

/-- Exact Euclidean distance between two cube corners equals `√(hammingDist3 x y)`. -/
theorem dist_cubePoint_eq_sqrt_hamming (x y : Fin 3 → Fin 2) :
    dist (cubePoint x) (cubePoint y) = Real.sqrt (hammingDist3 x y : ℝ) := by
  rw [EuclideanSpace.dist_eq, hammingDist3_eq_sum]
  congr 1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cubePoint, Real.dist_eq]
  generalize hx : x i = u
  generalize hy : y i = v
  fin_cases u <;> fin_cases v <;> norm_num

/-- Every element of `OctahedralGroup` acts as a genuine Euclidean isometry on the unit cube in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_cubePoint_actCube (g : OctahedralGroup) (x y : Fin 3 → Fin 2) :
    dist (cubePoint (actCube g x)) (cubePoint (actCube g y)) =
      dist (cubePoint x) (cubePoint y) := by
  rw [dist_cubePoint_eq_sqrt_hamming, dist_cubePoint_eq_sqrt_hamming, hammingDist3_actCube]

/-! ## Pairwise Euclidean Distance Sum $f_{\mathrm{adj}}$ (Equation (2.4)) -/

/-- The pairwise Euclidean distance sum $f_{\mathrm{adj}}(\mathcal{V})$ (Equation (2.4),
`main.tex:385`), defined as half the sum of Euclidean distances over all ordered pairs in `S`. -/
noncomputable def fAdj (S : Finset (Fin 3 → Fin 2)) : ℝ :=
  (∑ u ∈ S, ∑ v ∈ S, dist (cubePoint u) (cubePoint v)) / 2

/-- Equation (2.4) verbatim: for any enumeration `V : Fin m ↪ (Fin 3 → Fin 2)` of `S`,
`fAdj (Finset.univ.map V) = ∑_{i < j} ‖V i - V j‖₂`. -/
theorem fAdj_eq_sum_lt {m : ℕ} (V : Fin m ↪ Fin 3 → Fin 2) :
    fAdj (Finset.univ.map V) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        ‖cubePoint (V i) - cubePoint (V j)‖ := by
  rw [fAdj]
  have hmap :
      (∑ u ∈ Finset.univ.map V, ∑ v ∈ Finset.univ.map V, dist (cubePoint u) (cubePoint v)) =
      ∑ i : Fin m, ∑ j : Fin m, ‖cubePoint (V i) - cubePoint (V j)‖ := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_eq_norm]
  rw [hmap]
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin m, ‖cubePoint (V i) - cubePoint (V j)‖) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        ‖cubePoint (V i) - cubePoint (V j)‖) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
        ‖cubePoint (V i) - cubePoint (V j)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htri :
        (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter (fun j ↦ i < j)) ∪
          ((Finset.univ.filter (fun j ↦ j < i)) ∪ {i}) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin m ↦ i < j))
        ((Finset.univ.filter (fun j : Fin m ↦ j < i)) ∪ {i}) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hj1 hj2
      rcases hj2 with hj2 | rfl
      · exact lt_asymm hj1 hj2
      · exact lt_irrefl _ hj1
    have hd2 : Disjoint (Finset.univ.filter (fun j : Fin m ↦ j < i)) ({i} : Finset (Fin m)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj1 hj2
      subst hj2
      exact lt_irrefl _ hj1
    conv_lhs => rw [htri]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    simp
  have hsymm :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
        ‖cubePoint (V i) - cubePoint (V j)‖) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        ‖cubePoint (V i) - cubePoint (V j)‖ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]
  rw [hsplit, hsymm]
  ring

/-- `fAdj` is invariant under the full octahedral group $O_h$. -/
theorem fAdj_map_actCube (g : OctahedralGroup) (S : Finset (Fin 3 → Fin 2)) :
    fAdj (S.map (actCubeEquiv g).toEmbedding) = fAdj S := by
  rw [fAdj, fAdj]
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact dist_cubePoint_actCube g u v

/-- Number of unordered pairs of distinct corners in `S` at Hamming distance `d`. -/
def pairCount (S : Finset (Fin 3 → Fin 2)) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
    p.1 < p.2 ∧ cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
    hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d).card

/-- Ordered-pair identity: twice `pairCount S d` equals the number of ordered pairs in `S × S` at
Hamming distance `d` (for `d > 0`). -/
private theorem two_mul_pairCount (S : Finset (Fin 3 → Fin 2)) {d : ℕ} (hd : 0 < d) :
    2 * pairCount S d =
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
        cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
        hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d).card := by
  set P : Fin 8 × Fin 8 → Prop := fun p ↦
    cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
    hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d
  have hsym : ∀ p : Fin 8 × Fin 8, P (p.2, p.1) ↔ P p := by
    intro ⟨a, b⟩
    have hh : hammingDist3 (cornerOfFin8 b) (cornerOfFin8 a) =
        hammingDist3 (cornerOfFin8 a) (cornerOfFin8 b) := by
      simp only [hammingDist3, ne_comm]
    simp only [P, hh, and_left_comm, and_comm]
  have hne : ∀ p : Fin 8 × Fin 8, P p → p.1 ≠ p.2 := by
    rintro ⟨a, b⟩ hp hab
    dsimp [P] at hp hab
    subst hab
    have h0 : hammingDist3 (cornerOfFin8 a) (cornerOfFin8 a) = 0 := by simp [hammingDist3]
    omega
  have hunion :
      Finset.univ.filter P =
        (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ P p) ∪
        (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ P p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl ⟨h, hp⟩
      · exact absurd h (hne p hp)
      · exact Or.inr ⟨h, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ P p)
        (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ P p) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hcard_swap :
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ P p).card =
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ P p).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, (hsym p).mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp.1, (hsym p).mpr hp.2], rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_swap]
  change 2 * (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ P p).card = _
  omega

/-- `pairCount S d` is invariant under the full octahedral group $O_h$ (for `d > 0`). -/
theorem pairCount_map_actCube (g : OctahedralGroup) (S : Finset (Fin 3 → Fin 2))
    {d : ℕ} (hd : 0 < d) :
    pairCount (S.map (actCubeEquiv g).toEmbedding) d = pairCount S d := by
  have h2a := two_mul_pairCount (S.map (actCubeEquiv g).toEmbedding) hd
  have h2b := two_mul_pairCount S hd
  suffices h :
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
        cornerOfFin8 p.1 ∈ S.map (actCubeEquiv g).toEmbedding ∧
        cornerOfFin8 p.2 ∈ S.map (actCubeEquiv g).toEmbedding ∧
        hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d).card =
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
        cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
        hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d).card by
    omega
  let e : Fin 8 ≃ Fin 8 := (fin8EquivCorner.trans (actCubeEquiv g⁻¹)).trans fin8EquivCorner.symm
  have he_corner : ∀ k : Fin 8, cornerOfFin8 (e k) = actCube g⁻¹ (cornerOfFin8 k) := by
    intro k
    change fin8EquivCorner (e k) = actCube g⁻¹ (fin8EquivCorner k)
    simp [e, actCubeEquiv]
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hp ⊢
    rcases hp with ⟨⟨u, hu, hgu⟩, ⟨v, hv, hgv⟩, hdist⟩
    have hu' : cornerOfFin8 (e p.1) = u := by
      rw [he_corner, ← hgu]
      change actCube g⁻¹ (actCube g u) = u
      rw [← actCube_mul, inv_mul_cancel, actCube_one]
    have hv' : cornerOfFin8 (e p.2) = v := by
      rw [he_corner, ← hgv]
      change actCube g⁻¹ (actCube g v) = v
      rw [← actCube_mul, inv_mul_cancel, actCube_one]
    refine ⟨by rw [hu']; exact hu, by rw [hv']; exact hv, ?_⟩
    rw [he_corner, he_corner, hammingDist3_actCube, hdist]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    have h1 : cornerOfFin8 (e.symm p.1) = actCube g (cornerOfFin8 p.1) := by
      have := he_corner (e.symm p.1)
      rw [Equiv.apply_symm_apply] at this
      calc cornerOfFin8 (e.symm p.1)
          = actCube g (actCube g⁻¹ (cornerOfFin8 (e.symm p.1))) := by
              rw [← actCube_mul, mul_inv_cancel, actCube_one]
        _ = actCube g (cornerOfFin8 p.1) := by rw [← this]
    have h2 : cornerOfFin8 (e.symm p.2) = actCube g (cornerOfFin8 p.2) := by
      have := he_corner (e.symm p.2)
      rw [Equiv.apply_symm_apply] at this
      calc cornerOfFin8 (e.symm p.2)
          = actCube g (actCube g⁻¹ (cornerOfFin8 (e.symm p.2))) := by
              rw [← actCube_mul, mul_inv_cancel, actCube_one]
        _ = actCube g (cornerOfFin8 p.2) := by rw [← this]
    refine ⟨⟨cornerOfFin8 p.1, hp.1, h1.symm⟩, ⟨cornerOfFin8 p.2, hp.2.1, h2.symm⟩, ?_⟩
    rw [h1, h2, hammingDist3_actCube, hp.2.2]

/-- Exact symbolic decomposition of `fAdj S` in $\mathbb{Z}[\sqrt{2}, \sqrt{3}] \subset \mathbb{R}$:
`fAdj S = pairCount S 1 + pairCount S 2 * √2 + pairCount S 3 * √3`. -/
theorem fAdj_eq_pairCounts (S : Finset (Fin 3 → Fin 2)) :
    fAdj S =
      (pairCount S 1 : ℝ) + (pairCount S 2 : ℝ) * Real.sqrt 2 +
      (pairCount S 3 : ℝ) * Real.sqrt 3 := by
  have h1 := two_mul_pairCount S (by decide : 0 < 1)
  have h2 := two_mul_pairCount S (by decide : 0 < 2)
  have h3 := two_mul_pairCount S (by decide : 0 < 3)
  rw [fAdj]
  have hdouble :
      (∑ u ∈ S, ∑ v ∈ S, dist (cubePoint u) (cubePoint v)) =
      ∑ p : Fin 8 × Fin 8,
        if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S then
          dist (cubePoint (cornerOfFin8 p.1)) (cubePoint (cornerOfFin8 p.2))
        else 0 := by
    have hfin8 : ∀ f : (Fin 3 → Fin 2) → ℝ,
        (∑ u ∈ S, f u) = ∑ i : Fin 8, if cornerOfFin8 i ∈ S then f (cornerOfFin8 i) else 0 := by
      intro f
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ ↦ fin8EquivCorner.symm u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have happ : cornerOfFin8 (fin8EquivCorner.symm u) = u := fin8EquivCorner.apply_symm_apply u
        rw [happ]; exact hu
      · intro u₁ _ u₂ _ h; exact fin8EquivCorner.symm.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨cornerOfFin8 i, hi, fin8EquivCorner.symm_apply_apply i⟩
      · intro u _
        have happ : cornerOfFin8 (fin8EquivCorner.symm u) = u := fin8EquivCorner.apply_symm_apply u
        rw [happ]
    rw [Fintype.sum_prod_type]
    rw [hfin8]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : cornerOfFin8 i ∈ S
    · simp only [hi, ↓reduceIte, true_and]
      exact hfin8 _
    · simp [hi]
  rw [hdouble]
  have hpt : ∀ p : Fin 8 × Fin 8,
      (if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S then
        dist (cubePoint (cornerOfFin8 p.1)) (cubePoint (cornerOfFin8 p.2))
      else 0) =
      (if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
          hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1 then (1 : ℝ) else 0) +
      (if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
          hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 2 then Real.sqrt 2 else 0) +
      (if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
          hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 3 then Real.sqrt 3 else 0) := by
    intro p
    by_cases hmem : cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S
    · simp only [hmem, true_and, ↓reduceIte, dist_cubePoint_eq_sqrt_hamming]
      have hle : hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) ≤ 3 := by
        dsimp [hammingDist3]; split_ifs <;> omega
      rcases Nat.le_iff_lt_or_eq.mp hle with hlt | h3'
      · interval_cases h : hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) <;> norm_num
      · rw [h3']; norm_num
    · by_cases h1' : cornerOfFin8 p.1 ∈ S <;> by_cases h2' : cornerOfFin8 p.2 ∈ S <;>
        simp_all
  simp_rw [hpt, Finset.sum_add_distrib]
  have hsum1 :
      (∑ p : Fin 8 × Fin 8,
        if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
           hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1 then (1 : ℝ) else 0) =
      (2 * pairCount S 1 : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← h1]
    push_cast; rfl
  have hsum2 :
      (∑ p : Fin 8 × Fin 8,
        if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
           hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 2 then Real.sqrt 2 else 0) =
      (2 * pairCount S 2 : ℝ) * Real.sqrt 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← h2]
    push_cast; rfl
  have hsum3 :
      (∑ p : Fin 8 × Fin 8,
        if cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
           hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 3 then Real.sqrt 3 else 0) =
      (2 * pairCount S 3 : ℝ) * Real.sqrt 3 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← h3]
    push_cast; rfl
  rw [hsum1, hsum2, hsum3]
  ring

/-! ## The 22 Symmetry Classes (`Pattern3D`), Exact $f_{\mathrm{adj}}$ Separation, and Bijection -/

/-- The 22 unique 3D vertex contribution classes under $O_h$ symmetry, ordered identically to
Table 2 (`tab:3D_bitmap_contributions`, `main.tex:352-374`). -/
inductive Pattern3D where
  /-- 0 active voxels (Row 1). -/
  | q0
  /-- 1 active voxel (Row 2). -/
  | q1
  /-- 2 face-adjacent voxels, $f_{\mathrm{adj}} = 1$ (Row 3). -/
  | q2_0
  /-- 2 edge-adjacent voxels, $f_{\mathrm{adj}} = \sqrt{2}$ (Row 4). -/
  | q2_1
  /-- 2 vertex-adjacent (space-diagonal) voxels, $f_{\mathrm{adj}} = \sqrt{3}$ (Row 5). -/
  | q2_2
  /-- 3 voxels in an L-shape, $f_{\mathrm{adj}} = 2 + \sqrt{2}$ (Row 6). -/
  | q3_0
  /-- 3 voxels (adjacent pair + opposite corner), $f_{\mathrm{adj}} = 1 + \sqrt{2} + \sqrt{3}$
  (Row 7). -/
  | q3_1
  /-- 3 mutually face-diagonal voxels, $f_{\mathrm{adj}} = 3\sqrt{2}$ (Row 8). -/
  | q3_2
  /-- 4 coplanar voxels (one face), $f_{\mathrm{adj}} = 4 + 2\sqrt{2}$ (Row 9). -/
  | q4_0
  /-- 4 corner-star (claw) voxels, $f_{\mathrm{adj}} = 3 + 3\sqrt{2}$ (Row 10). -/
  | q4_1
  /-- 4 staircase (3-edge path) voxels, $f_{\mathrm{adj}} = 3 + 2\sqrt{2} + \sqrt{3}$ (Row 11). -/
  | q4_2
  /-- 4 L-shape + opposite voxel, $f_{\mathrm{adj}} = 2 + 3\sqrt{2} + \sqrt{3}$ (Row 12). -/
  | q4_3
  /-- 4 voxels forming two opposite parallel edges, $f_{\mathrm{adj}} = 2 + 2\sqrt{2} + 2\sqrt{3}$
  (Row 13). -/
  | q4_4
  /-- 4 regular-tetrahedron voxels, $f_{\mathrm{adj}} = 6\sqrt{2}$ (Row 14). -/
  | q4_5
  /-- 5 voxels, complement of `q3_0` (Row 15). -/
  | q5_0
  /-- 5 voxels, complement of `q3_1` (Row 16). -/
  | q5_1
  /-- 5 voxels, complement of `q3_2` (Row 17). -/
  | q5_2
  /-- 6 voxels, complement of `q2_0` (Row 18). -/
  | q6_0
  /-- 6 voxels, complement of `q2_1` (Row 19). -/
  | q6_1
  /-- 6 voxels, complement of `q2_2` (Row 20). -/
  | q6_2
  /-- 7 active voxels, complement of `q1` (Row 21). -/
  | q7
  /-- 8 active voxels, full $2 \times 2 \times 2$ block (Row 22). -/
  | q8
  deriving DecidableEq, Repr

/-- Equivalence between `Pattern3D` and `Fin 22`. -/
def pattern3DEquivFin : Pattern3D ≃ Fin 22 where
  toFun
    | .q0 => 0 | .q1 => 1 | .q2_0 => 2 | .q2_1 => 3 | .q2_2 => 4
    | .q3_0 => 5 | .q3_1 => 6 | .q3_2 => 7 | .q4_0 => 8 | .q4_1 => 9
    | .q4_2 => 10 | .q4_3 => 11 | .q4_4 => 12 | .q4_5 => 13 | .q5_0 => 14
    | .q5_1 => 15 | .q5_2 => 16 | .q6_0 => 17 | .q6_1 => 18 | .q6_2 => 19
    | .q7 => 20 | .q8 => 21
  invFun i :=
    match i.val with
    | 0 => .q0 | 1 => .q1 | 2 => .q2_0 | 3 => .q2_1
    | 4 => .q2_2 | 5 => .q3_0 | 6 => .q3_1 | 7 => .q3_2
    | 8 => .q4_0 | 9 => .q4_1 | 10 => .q4_2 | 11 => .q4_3
    | 12 => .q4_4 | 13 => .q4_5 | 14 => .q5_0 | 15 => .q5_1
    | 16 => .q5_2 | 17 => .q6_0 | 18 => .q6_1 | 19 => .q6_2
    | 20 => .q7 | _ => .q8
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Pattern3D := Fintype.ofEquiv (Fin 22) pattern3DEquivFin.symm

/-- Active voxel set of a 3D neighborhood. -/
def activeSet3D (N : Neighborhood3D) : Finset (Fin 3 → Fin 2) :=
  Finset.univ.filter fun x ↦ N.cell x = true

/-- Effective voxel set passed to $f_{\mathrm{adj}}$ in Table 2 and Algorithm 3: active voxels
when $|S| \le 4$, and empty voxels $S^c$ when $|S| \ge 5$ (`main.tex:376, 387`). -/
def effectiveSet3D (N : Neighborhood3D) : Finset (Fin 3 → Fin 2) :=
  if (activeSet3D N).card ≤ 4 then activeSet3D N else (activeSet3D N)ᶜ

/-- The effective adjacency value $f_{\mathrm{adj}}$ used to classify `N` (active voxels for
$|S| \le 4$, empty voxels for $|S| \ge 5$). -/
noncomputable def effectiveFAdj (N : Neighborhood3D) : ℝ :=
  fAdj (effectiveSet3D N)

/-- Fast computable active count over `Fin 8`. -/
private def activeCountFin8 (f : Fin 8 → Bool) : ℕ :=
  (List.finRange 8).foldl (fun acc k ↦ if f k then acc + 1 else acc) 0

/-- Fast computable Hamming pair count over `Fin 8` (ordered pairs `i < j`). -/
private def pairCountFin8 (f : Fin 8 → Bool) (d : ℕ) : ℕ :=
  (List.finRange 8).foldl (fun acc i ↦
    (List.finRange 8).foldl (fun acc2 j ↦
      if i < j ∧ f i = true ∧ f j = true ∧
          hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d then
        acc2 + 1
      else acc2) acc) 0

private theorem activeCountFin8_eq_card (N : Neighborhood3D) :
    activeCountFin8 (fun k ↦ N.cell (cornerOfFin8 k)) = (activeSet3D N).card := by
  have h1 :
      activeCountFin8 (fun k ↦ N.cell (cornerOfFin8 k)) =
      (Finset.univ.filter fun k : Fin 8 ↦ N.cell (cornerOfFin8 k) = true).card := by
    have hfold : ∀ (l : List (Fin 8)) (init : ℕ),
        l.foldl (fun acc k ↦ if N.cell (cornerOfFin8 k) then acc + 1 else acc) init =
        init + (l.filter fun k ↦ N.cell (cornerOfFin8 k)).length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.filter_cons]
        cases N.cell (cornerOfFin8 a) <;> simp [ih]; omega
    rw [activeCountFin8, hfold, zero_add]
    have hnd : (List.finRange 8).Nodup := List.nodup_finRange 8
    have htoFinset : (Finset.univ.filter fun k : Fin 8 ↦ N.cell (cornerOfFin8 k) = true) =
        ((List.finRange 8).filter fun k ↦ N.cell (cornerOfFin8 k)).toFinset := by
      ext k; simp
    rw [htoFinset, List.toFinset_card_of_nodup (hnd.filter _)]
  rw [h1, activeSet3D]
  refine Finset.card_bij (fun k _ ↦ cornerOfFin8 k) ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
  · intro k₁ _ k₂ _ h; exact fin8EquivCorner.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨fin8EquivCorner.symm x, ?_, fin8EquivCorner.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have happly : cornerOfFin8 (fin8EquivCorner.symm x) = x := fin8EquivCorner.apply_symm_apply x
    rw [happly]; exact hx

private theorem pairCountFin8_eq_pairCount (S : Finset (Fin 3 → Fin 2)) (d : ℕ) :
    pairCountFin8 (fun k ↦ decide (cornerOfFin8 k ∈ S)) d = pairCount S d := by
  have hfold_inner : ∀ (i : Fin 8) (l : List (Fin 8)) (init : ℕ),
      l.foldl (fun acc2 j ↦
        if i < j ∧ decide (cornerOfFin8 i ∈ S) = true ∧ decide (cornerOfFin8 j ∈ S) = true ∧
            hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d then
          acc2 + 1
        else acc2) init =
      init + (l.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
          hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)).length := by
    intro i l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      rw [List.foldl_cons, List.filter_cons]
      by_cases hcond : i < a ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 a ∈ S ∧
          hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d
      · have hcond' : i < a ∧ decide (cornerOfFin8 i ∈ S) = true ∧
            decide (cornerOfFin8 a ∈ S) = true ∧
            hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d := by
          simpa using hcond
        have hstep1 :
            (if i < a ∧ decide (cornerOfFin8 i ∈ S) = true ∧
                decide (cornerOfFin8 a ∈ S) = true ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d then
              init + 1
            else init) = init + 1 :=
          ite_eq_left_iff.mpr fun hn ↦ absurd hcond' hn
        have hstep2 :
            (if decide (i < a ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 a ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d) = true then
              a :: tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)
            else tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)) =
            a :: tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
              hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d) := by
          rw [decide_eq_true hcond]; rfl
        rw [hstep1, hstep2, List.length_cons, ih]
        omega
      · have hcond' : ¬(i < a ∧ decide (cornerOfFin8 i ∈ S) = true ∧
            decide (cornerOfFin8 a ∈ S) = true ∧
            hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d) := by
          simpa using hcond
        have hstep1 :
            (if i < a ∧ decide (cornerOfFin8 i ∈ S) = true ∧
                decide (cornerOfFin8 a ∈ S) = true ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d then
              init + 1
            else init) = init :=
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond'
        have hstep2 :
            (if decide (i < a ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 a ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 a) = d) = true then
              a :: tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)
            else tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
                hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)) =
            tl.filter fun j ↦ decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
              hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d) := by
          rw [decide_eq_false hcond]; rfl
        rw [hstep1, hstep2]
        exact ih init
  have hfold_outer : ∀ (l : List (Fin 8)) (init : ℕ),
      l.foldl (fun acc i ↦
        (List.finRange 8).foldl (fun acc2 j ↦
          if i < j ∧ decide (cornerOfFin8 i ∈ S) = true ∧ decide (cornerOfFin8 j ∈ S) = true ∧
              hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d then
            acc2 + 1
          else acc2) acc) init =
      init + (l.map fun i ↦ ((List.finRange 8).filter fun j ↦
        decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
          hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)).length).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      rw [List.foldl_cons, List.map_cons, List.sum_cons, hfold_inner, ih]
      omega
  rw [pairCountFin8, hfold_outer, zero_add, pairCount]
  have hcard :
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
        p.1 < p.2 ∧ cornerOfFin8 p.1 ∈ S ∧ cornerOfFin8 p.2 ∈ S ∧
        hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = d).card =
      ∑ i : Fin 8, (Finset.univ.filter fun j : Fin 8 ↦
        i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
        hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hcard]
  have hlist_sum : ∀ g : Fin 8 → ℕ, ((List.finRange 8).map g).sum = ∑ i : Fin 8, g i := by
    intro g
    have : (Finset.univ : Finset (Fin 8)) = (List.finRange 8).toFinset := by ext k; simp
    rw [this, List.sum_toFinset _ (List.nodup_finRange 8)]
  rw [hlist_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hto :
      (Finset.univ.filter fun j : Fin 8 ↦
        i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
        hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d) =
      ((List.finRange 8).filter fun j ↦
        decide (i < j ∧ cornerOfFin8 i ∈ S ∧ cornerOfFin8 j ∈ S ∧
          hammingDist3 (cornerOfFin8 i) (cornerOfFin8 j) = d)).toFinset := by
    ext j; simp
  rw [hto, List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]

/-- Classify a 3D neighborhood into one of the 22 symmetry classes from its active count and
Hamming pair-distance counts `(c₁, c₂)` on its effective voxel set. -/
def classify3DFromCounts (cnt c1 c2 : ℕ) : Pattern3D :=
  match cnt with
  | 0 => .q0
  | 1 => .q1
  | 2 => if c1 = 1 then .q2_0 else if c2 = 1 then .q2_1 else .q2_2
  | 3 => if c1 = 2 then .q3_0 else if c1 = 1 then .q3_1 else .q3_2
  | 4 =>
    if c1 = 4 then .q4_0
    else if c1 = 3 ∧ c2 = 3 then .q4_1
    else if c1 = 3 then .q4_2
    else if c1 = 2 ∧ c2 = 3 then .q4_3
    else if c1 = 2 then .q4_4
    else .q4_5
  | 5 => if c1 = 2 then .q5_0 else if c1 = 1 then .q5_1 else .q5_2
  | 6 => if c1 = 1 then .q6_0 else if c2 = 1 then .q6_1 else .q6_2
  | 7 => .q7
  | _ => .q8

/-- Classify any 3D binary neighborhood into one of the 22 symmetry classes (`Pattern3D`). -/
def classify3D (N : Neighborhood3D) : Pattern3D :=
  let f : Fin 8 → Bool := fun k ↦ N.cell (cornerOfFin8 k)
  let cnt := activeCountFin8 f
  let eff : Fin 8 → Bool := if cnt ≤ 4 then f else fun k ↦ !(f k)
  classify3DFromCounts cnt (pairCountFin8 eff 1) (pairCountFin8 eff 2)

/-- Express `classify3D` in terms of `activeSet3D`, `effectiveSet3D`, and `pairCount`. -/
theorem classify3D_eq_pairCounts (N : Neighborhood3D) :
    classify3D N =
      classify3DFromCounts (activeSet3D N).card
        (pairCount (effectiveSet3D N) 1)
        (pairCount (effectiveSet3D N) 2) := by
  dsimp only [classify3D]
  rw [activeCountFin8_eq_card]
  have heff :
      (if (activeSet3D N).card ≤ 4 then (fun k ↦ N.cell (cornerOfFin8 k))
       else fun k ↦ !(N.cell (cornerOfFin8 k))) =
      fun k ↦ decide (cornerOfFin8 k ∈ effectiveSet3D N) := by
    funext k
    by_cases hle : (activeSet3D N).card ≤ 4
    · rw [effectiveSet3D]
      simp only [hle, ↓reduceIte]
      simp [activeSet3D]
    · rw [effectiveSet3D]
      simp only [hle, ↓reduceIte]
      simp [activeSet3D]
  rw [heff, pairCountFin8_eq_pairCount, pairCountFin8_eq_pairCount]

/-- Exact $O_h$-invariance of `activeSet3D` cardinality and `effectiveSet3D`. -/
theorem activeSet3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    activeSet3D (g • N) = (activeSet3D N).map (actCubeEquiv g).toEmbedding := by
  ext x
  simp only [activeSet3D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hx
    refine ⟨actCube g⁻¹ x, hx, ?_⟩
    change actCube g (actCube g⁻¹ x) = x
    rw [← actCube_mul, mul_inv_cancel, actCube_one]
  · rintro ⟨u, hu, rfl⟩
    change N.cell (actCube g⁻¹ (actCube g u)) = true
    rw [← actCube_mul, inv_mul_cancel, actCube_one]
    exact hu

/-- `effectiveSet3D` is equivariant under $O_h$. -/
theorem effectiveSet3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    effectiveSet3D (g • N) = (effectiveSet3D N).map (actCubeEquiv g).toEmbedding := by
  rw [effectiveSet3D, effectiveSet3D, activeSet3D_smul, Finset.card_map]
  split_ifs with hle
  · rfl
  · ext x
    simp only [Finset.mem_compl, Finset.mem_map]
    constructor
    · intro hx
      refine ⟨actCube g⁻¹ x, ?_, ?_⟩
      · intro hmem
        apply hx
        exact ⟨actCube g⁻¹ x, hmem, by
          change actCube g (actCube g⁻¹ x) = x
          rw [← actCube_mul, mul_inv_cancel, actCube_one]⟩
      · change actCube g (actCube g⁻¹ x) = x
        rw [← actCube_mul, mul_inv_cancel, actCube_one]
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      have hvu : v = u := (actCubeEquiv g).injective huv
      exact hu (hvu ▸ hv)

/-- `effectiveFAdj` is invariant under the full octahedral group $O_h$. -/
theorem effectiveFAdj_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    effectiveFAdj (g • N) = effectiveFAdj N := by
  rw [effectiveFAdj, effectiveFAdj, effectiveSet3D_smul, fAdj_map_actCube]

/-- `classify3D` is invariant under the full octahedral group $O_h$. -/
theorem classify3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    classify3D (g • N) = classify3D N := by
  rw [classify3D_eq_pairCounts, classify3D_eq_pairCounts, activeSet3D_smul, Finset.card_map,
    effectiveSet3D_smul, pairCount_map_actCube g _ (by decide),
    pairCount_map_actCube g _ (by decide)]

/-- Construct a `Neighborhood3D` from a list of active `Fin 8` indices. -/
@[expose] def nbhdOfFin8List (L : List (Fin 8)) : Neighborhood3D where
  cell x := L.contains (fin8OfCorner x)

/-- Canonical representative for each of the 22 symmetry classes in Table 2. -/
@[expose] def Pattern3D.rep : Pattern3D → Neighborhood3D
  | .q0   => nbhdOfFin8List []
  | .q1   => nbhdOfFin8List [0]
  | .q2_0 => nbhdOfFin8List [0, 1]
  | .q2_1 => nbhdOfFin8List [0, 3]
  | .q2_2 => nbhdOfFin8List [0, 7]
  | .q3_0 => nbhdOfFin8List [0, 1, 2]
  | .q3_1 => nbhdOfFin8List [0, 1, 6]
  | .q3_2 => nbhdOfFin8List [0, 3, 5]
  | .q4_0 => nbhdOfFin8List [0, 1, 2, 3]
  | .q4_1 => nbhdOfFin8List [0, 1, 2, 4]
  | .q4_2 => nbhdOfFin8List [0, 1, 3, 7]
  | .q4_3 => nbhdOfFin8List [0, 1, 2, 7]
  | .q4_4 => nbhdOfFin8List [0, 1, 6, 7]
  | .q4_5 => nbhdOfFin8List [0, 3, 5, 6]
  | .q5_0 => (nbhdOfFin8List [0, 1, 2]).compl
  | .q5_1 => (nbhdOfFin8List [0, 1, 6]).compl
  | .q5_2 => (nbhdOfFin8List [0, 3, 5]).compl
  | .q6_0 => (nbhdOfFin8List [0, 1]).compl
  | .q6_1 => (nbhdOfFin8List [0, 3]).compl
  | .q6_2 => (nbhdOfFin8List [0, 7]).compl
  | .q7   => (nbhdOfFin8List [0]).compl
  | .q8   => (nbhdOfFin8List []).compl

/-- Every canonical representative classifies to its own `Pattern3D`. -/
theorem classify3D_rep (p : Pattern3D) : classify3D p.rep = p := by
  cases p <;> decide

/-- Exact symbolic $f_{\mathrm{adj}}$ value for each of the 22 symmetry classes (Table 2,
`tab:3D_bitmap_contributions`, `main.tex:352-374`). -/
@[expose] noncomputable def table2FAdj : Pattern3D → ℝ
  | .q0   => 0
  | .q1   => 0
  | .q2_0 => 1
  | .q2_1 => Real.sqrt 2
  | .q2_2 => Real.sqrt 3
  | .q3_0 => 2 + Real.sqrt 2
  | .q3_1 => 1 + Real.sqrt 2 + Real.sqrt 3
  | .q3_2 => 3 * Real.sqrt 2
  | .q4_0 => 4 + 2 * Real.sqrt 2
  | .q4_1 => 3 + 3 * Real.sqrt 2
  | .q4_2 => 3 + 2 * Real.sqrt 2 + Real.sqrt 3
  | .q4_3 => 2 + 3 * Real.sqrt 2 + Real.sqrt 3
  | .q4_4 => 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3
  | .q4_5 => 6 * Real.sqrt 2
  | .q5_0 => 2 + Real.sqrt 2
  | .q5_1 => 1 + Real.sqrt 2 + Real.sqrt 3
  | .q5_2 => 3 * Real.sqrt 2
  | .q6_0 => 1
  | .q6_1 => Real.sqrt 2
  | .q6_2 => Real.sqrt 3
  | .q7   => 0
  | .q8   => 0

/-- Active voxel count of each of the 22 symmetry classes. -/
@[expose] def Pattern3D.voxelCount : Pattern3D → ℕ
  | .q0 => 0 | .q1 => 1
  | .q2_0 | .q2_1 | .q2_2 => 2
  | .q3_0 | .q3_1 | .q3_2 => 3
  | .q4_0 | .q4_1 | .q4_2 | .q4_3 | .q4_4 | .q4_5 => 4
  | .q5_0 | .q5_1 | .q5_2 => 5
  | .q6_0 | .q6_1 | .q6_2 => 6
  | .q7 => 7 | .q8 => 8

/-- Exact pair-distance count triple `(c₁, c₂, c₃)` for each of the 22 symmetry classes. -/
private def table2PairTriple : Pattern3D → ℕ × ℕ × ℕ
  | .q0   => (0, 0, 0) | .q1   => (0, 0, 0)
  | .q2_0 => (1, 0, 0) | .q2_1 => (0, 1, 0) | .q2_2 => (0, 0, 1)
  | .q3_0 => (2, 1, 0) | .q3_1 => (1, 1, 1) | .q3_2 => (0, 3, 0)
  | .q4_0 => (4, 2, 0) | .q4_1 => (3, 3, 0) | .q4_2 => (3, 2, 1)
  | .q4_3 => (2, 3, 1) | .q4_4 => (2, 2, 2) | .q4_5 => (0, 6, 0)
  | .q5_0 => (2, 1, 0) | .q5_1 => (1, 1, 1) | .q5_2 => (0, 3, 0)
  | .q6_0 => (1, 0, 0) | .q6_1 => (0, 1, 0) | .q6_2 => (0, 0, 1)
  | .q7   => (0, 0, 0) | .q8   => (0, 0, 0)

private theorem rep_counts_eq (p : Pattern3D) :
    let f : Fin 8 → Bool := fun k ↦ p.rep.cell (cornerOfFin8 k)
    let cnt := activeCountFin8 f
    let eff : Fin 8 → Bool := if cnt ≤ 4 then f else fun k ↦ !(f k)
    cnt = p.voxelCount ∧
      (pairCountFin8 eff 1, pairCountFin8 eff 2, pairCountFin8 eff 3) = table2PairTriple p := by
  cases p <;> decide

/-- Exact symbolic evaluation of `effectiveFAdj` on every canonical representative (matching
Table 2's $f_{\mathrm{adj}}$ column). -/
theorem effectiveFAdj_rep (p : Pattern3D) : effectiveFAdj p.rep = table2FAdj p := by
  rw [effectiveFAdj, fAdj_eq_pairCounts]
  have hrc := rep_counts_eq p
  have hcnt : activeCountFin8 (fun k ↦ p.rep.cell (cornerOfFin8 k)) = (activeSet3D p.rep).card :=
    activeCountFin8_eq_card p.rep
  have heff :
      (if activeCountFin8 (fun k ↦ p.rep.cell (cornerOfFin8 k)) ≤ 4 then
        (fun k ↦ p.rep.cell (cornerOfFin8 k))
       else fun k ↦ !(p.rep.cell (cornerOfFin8 k))) =
      fun k ↦ decide (cornerOfFin8 k ∈ effectiveSet3D p.rep) := by
    funext k
    rw [hcnt]
    by_cases hle : (activeSet3D p.rep).card ≤ 4
    · rw [effectiveSet3D]
      simp only [hle, ↓reduceIte]
      simp [activeSet3D]
    · rw [effectiveSet3D]
      simp only [hle, ↓reduceIte]
      simp [activeSet3D]
  have htr := hrc.2
  rw [heff, pairCountFin8_eq_pairCount, pairCountFin8_eq_pairCount,
    pairCountFin8_eq_pairCount] at htr
  have h1 : pairCount (effectiveSet3D p.rep) 1 = (table2PairTriple p).1 := congrArg Prod.fst htr
  have h2 : pairCount (effectiveSet3D p.rep) 2 = (table2PairTriple p).2.1 :=
    congrArg (fun t ↦ t.2.1) htr
  have h3 : pairCount (effectiveSet3D p.rep) 3 = (table2PairTriple p).2.2 :=
    congrArg (fun t ↦ t.2.2) htr
  rw [h1, h2, h3]
  cases p <;> simp [table2PairTriple, table2FAdj]

/-- Strict separation inequalities among `table2FAdj` values within each cardinality class
($|S| = 2, 3, 4$, and symmetrically $5, 6$), justifying the threshold cascade in Table 2 and
Algorithm 3 (`main.tex:354-372, 383-387`). -/
theorem table2FAdj_strict_separation :
    (table2FAdj .q2_0 < table2FAdj .q2_1 ∧ table2FAdj .q2_1 < table2FAdj .q2_2) ∧
    (table2FAdj .q3_0 < table2FAdj .q3_1 ∧ table2FAdj .q3_1 < table2FAdj .q3_2) ∧
    (table2FAdj .q4_0 < table2FAdj .q4_1 ∧ table2FAdj .q4_1 < table2FAdj .q4_2 ∧
     table2FAdj .q4_2 < table2FAdj .q4_3 ∧ table2FAdj .q4_3 < table2FAdj .q4_4 ∧
     table2FAdj .q4_4 < table2FAdj .q4_5) := by
  have h1s2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2s3 : Real.sqrt 2 < Real.sqrt 3 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1s3_2s2 : 1 + Real.sqrt 3 < 2 * Real.sqrt 2 := by
    have hsq : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  simp only [table2FAdj]
  refine ⟨⟨h1s2, hs2s3⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- `(voxelCount, table2FAdj)` is injective across all 22 symmetry classes. -/
theorem table2FAdj_injective_on_voxelCount {p₁ p₂ : Pattern3D}
    (hcnt : p₁.voxelCount = p₂.voxelCount) (hf : table2FAdj p₁ = table2FAdj p₂) :
    p₁ = p₂ := by
  obtain ⟨⟨h201, h212⟩, ⟨h301, h312⟩, ⟨h401, h412, h423, h434, h445⟩⟩ :=
    table2FAdj_strict_separation
  cases p₁ <;> cases p₂ <;> simp only [Pattern3D.voxelCount] at hcnt
  all_goals first
    | rfl
    | contradiction
    | (simp only [table2FAdj] at hf h201 h212 h301 h312 h401 h412 h423 h434 h445; linarith)

/-! ## Complete 22-Orbit Bijection via Origin Reduction and Complement Duality -/

/-- Direct concrete construction of the 6 permutations of `Fin 3` without nested `Equiv.swap`
compositions, keeping kernel reduction shallow. -/
private def perm3OfFin6 (k : Fin 6) : Equiv.Perm (Fin 3) :=
  match k.val with
  | 0 => ⟨fun i ↦ i, fun i ↦ i, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | 1 => ⟨![1, 0, 2], ![1, 0, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | 2 => ⟨![2, 1, 0], ![2, 1, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | 3 => ⟨![0, 2, 1], ![0, 2, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | 4 => ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | _ => ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Explicit list of all 6 permutations of `Fin 3`. -/
private def allPerms3 : List (Equiv.Perm (Fin 3)) :=
  [perm3OfFin6 0, perm3OfFin6 1, perm3OfFin6 2, perm3OfFin6 3, perm3OfFin6 4, perm3OfFin6 5]

/-- Explicit list of all 8 flip vectors `Fin 3 → Bool`. -/
private def allFlips3 : List (Fin 3 → Bool) :=
  [fun _ ↦ false,
   ![true, false, false], ![false, true, false], ![true, true, false],
   ![false, false, true], ![true, false, true], ![false, true, true],
   fun _ ↦ true]

/-- Explicit list of all 48 elements of `OctahedralGroup`. -/
private def allOctahedralList : List OctahedralGroup :=
  allFlips3.flatMap fun fl ↦ allPerms3.map fun σ ↦ ⟨fl, σ⟩

/-- Computable equality check on `Neighborhood3D` over `Fin 8`. -/
private def nbhd3DEqBool (N₁ N₂ : Neighborhood3D) : Bool :=
  (N₁.cell (cornerOfFin8 0) == N₂.cell (cornerOfFin8 0)) &&
  (N₁.cell (cornerOfFin8 1) == N₂.cell (cornerOfFin8 1)) &&
  (N₁.cell (cornerOfFin8 2) == N₂.cell (cornerOfFin8 2)) &&
  (N₁.cell (cornerOfFin8 3) == N₂.cell (cornerOfFin8 3)) &&
  (N₁.cell (cornerOfFin8 4) == N₂.cell (cornerOfFin8 4)) &&
  (N₁.cell (cornerOfFin8 5) == N₂.cell (cornerOfFin8 5)) &&
  (N₁.cell (cornerOfFin8 6) == N₂.cell (cornerOfFin8 6)) &&
  (N₁.cell (cornerOfFin8 7) == N₂.cell (cornerOfFin8 7))

private theorem nbhd3DEqBool_eq_true_iff (N₁ N₂ : Neighborhood3D) :
    nbhd3DEqBool N₁ N₂ = true ↔ N₁ = N₂ := by
  simp only [nbhd3DEqBool, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    ext x
    have hx : x = cornerOfFin8 (fin8OfCorner x) := (fin8EquivCorner.apply_symm_apply x).symm
    rw [hx]
    generalize fin8OfCorner x = k
    fin_cases k <;> assumption
  · intro h
    subst h
    simp

/-- Build the `m`-th 3D neighborhood containing the origin `(0, 0, 0)` (`m : Fin 128`). -/
private def nbhdWithOrigin (m : Fin 128) : Neighborhood3D where
  cell x :=
    let k := (fin8OfCorner x).val
    if k = 0 then true else ((m.val / (2 ^ (k - 1))) % 2 == 1)

private def checkOriginChunk (base : ℕ) : Bool :=
  (List.finRange 16).all fun r ↦
    if h : base + r.val < 128 then
      let N := nbhdWithOrigin ⟨base + r.val, h⟩
      if activeCountFin8 (fun k ↦ N.cell (cornerOfFin8 k)) ≤ 4 then
        allOctahedralList.any (fun g ↦ nbhd3DEqBool (g • N) (classify3D N).rep)
      else true
    else true

private theorem checkOriginChunk_0 : checkOriginChunk 0 = true := by decide
private theorem checkOriginChunk_16 : checkOriginChunk 16 = true := by decide
private theorem checkOriginChunk_32 : checkOriginChunk 32 = true := by decide
private theorem checkOriginChunk_48 : checkOriginChunk 48 = true := by decide
private theorem checkOriginChunk_64 : checkOriginChunk 64 = true := by decide
private theorem checkOriginChunk_80 : checkOriginChunk 80 = true := by decide
private theorem checkOriginChunk_96 : checkOriginChunk 96 = true := by decide
private theorem checkOriginChunk_112 : checkOriginChunk 112 = true := by decide

/-- Every origin-containing neighborhood with `≤ 4` active voxels lies in the $O_h$-orbit of its
canonical representative. -/
private theorem hasOhWitness_origin_le_four (m : Fin 128)
    (hle : activeCountFin8 (fun k ↦ (nbhdWithOrigin m).cell (cornerOfFin8 k)) ≤ 4) :
    allOctahedralList.any (fun g ↦ nbhd3DEqBool (g • nbhdWithOrigin m)
      (classify3D (nbhdWithOrigin m)).rep) = true := by
  have hchunk : ∀ (base : ℕ), checkOriginChunk base = true →
      base ≤ m.val → m.val < base + 16 →
      allOctahedralList.any (fun g ↦ nbhd3DEqBool (g • nbhdWithOrigin m)
        (classify3D (nbhdWithOrigin m)).rep) = true := by
    intro base hchk hlo hhi
    rw [checkOriginChunk, List.all_eq_true] at hchk
    let r : Fin 16 := ⟨m.val - base, by omega⟩
    have hr := hchk r (List.mem_finRange r)
    have hlt : base + r.val < 128 := by dsimp [r]; omega
    have hmk : (⟨base + r.val, hlt⟩ : Fin 128) = m := by ext; dsimp [r]; omega
    simp only [hlt, ↓reduceDIte, hmk, hle, ↓reduceIte] at hr
    exact hr
  by_cases h1 : m.val < 16
  · exact hchunk 0 checkOriginChunk_0 (by omega) h1
  · by_cases h2 : m.val < 32
    · exact hchunk 16 checkOriginChunk_16 (by omega) h2
    · by_cases h3 : m.val < 48
      · exact hchunk 32 checkOriginChunk_32 (by omega) h3
      · by_cases h4 : m.val < 64
        · exact hchunk 48 checkOriginChunk_48 (by omega) h4
        · by_cases h5 : m.val < 80
          · exact hchunk 64 checkOriginChunk_64 (by omega) h5
          · by_cases h6 : m.val < 96
            · exact hchunk 80 checkOriginChunk_80 (by omega) h6
            · by_cases h7 : m.val < 112
              · exact hchunk 96 checkOriginChunk_96 (by omega) h7
              · exact hchunk 112 checkOriginChunk_112 (by omega) (by omega)

/-- Complement map on `Pattern3D` swapping `|S|` and `8 - |S|` classes. -/
def Pattern3D.compl : Pattern3D → Pattern3D
  | .q0 => .q8 | .q1 => .q7
  | .q2_0 => .q6_0 | .q2_1 => .q6_1 | .q2_2 => .q6_2
  | .q3_0 => .q5_0 | .q3_1 => .q5_1 | .q3_2 => .q5_2
  | .q4_0 => .q4_0 | .q4_1 => .q4_1 | .q4_2 => .q4_2
  | .q4_3 => .q4_3 | .q4_4 => .q4_4 | .q4_5 => .q4_5
  | .q5_0 => .q3_0 | .q5_1 => .q3_1 | .q5_2 => .q3_2
  | .q6_0 => .q2_0 | .q6_1 => .q2_1 | .q6_2 => .q2_2
  | .q7 => .q1 | .q8 => .q0

private theorem rep_compl_of_ge_five (p : Pattern3D) (hge : 5 ≤ p.voxelCount) :
    p.rep = p.compl.rep.compl := by
  cases p <;> simp [Pattern3D.voxelCount] at hge <;> rfl

private theorem activeSet3D_compl (N : Neighborhood3D) :
    activeSet3D N.compl = (activeSet3D N)ᶜ := by
  ext x
  simp [activeSet3D, Neighborhood3D.compl]

private theorem classify3D_compl_of_gt_four (N : Neighborhood3D)
    (hgt : 4 < (activeSet3D N).card) :
    classify3D N = (classify3D N.compl).compl := by
  have hcard_tot : (activeSet3D N).card + (activeSet3D N.compl).card = 8 := by
    rw [activeSet3D_compl, Finset.card_add_card_compl]
    simp
  have hle_c : (activeSet3D N.compl).card ≤ 4 := by omega
  have heff : effectiveSet3D N = effectiveSet3D N.compl := by
    rw [effectiveSet3D, effectiveSet3D]
    have hnot : ¬(activeSet3D N).card ≤ 4 := by omega
    simp only [hnot, hle_c, ↓reduceIte]
    exact (activeSet3D_compl N).symm
  rw [classify3D_eq_pairCounts N, classify3D_eq_pairCounts N.compl, heff]
  generalize hp1 : pairCount (effectiveSet3D N.compl) 1 = c1
  generalize hp2 : pairCount (effectiveSet3D N.compl) 2 = c2
  have hle8 : (activeSet3D N).card ≤ 8 := by omega
  interval_cases hc : (activeSet3D N).card
  · have hc' : (activeSet3D N.compl).card = 3 := by omega
    rw [hc']; simp only [classify3DFromCounts]; split_ifs <;> rfl
  · have hc' : (activeSet3D N.compl).card = 2 := by omega
    rw [hc']; simp only [classify3DFromCounts]; split_ifs <;> rfl
  · have hc' : (activeSet3D N.compl).card = 1 := by omega
    rw [hc']; rfl
  · have hc' : (activeSet3D N.compl).card = 0 := by omega
    rw [hc']; rfl

/-- Translation flip element sending corner `u` to the origin `(0, 0, 0)`. -/
private def flipToOrigin (u : Fin 3 → Fin 2) : OctahedralGroup where
  flips i := u i == 1
  perm := 1

private theorem actCube_flipToOrigin_self (u : Fin 3 → Fin 2) :
    actCube (flipToOrigin u)⁻¹ (fun _ ↦ 0) = u := by
  funext i
  change xorFin2 (u i == 1) 0 = u i
  generalize hu : u i = b
  fin_cases b <;> decide

/-- Helper: every 3D neighborhood with at most 4 active voxels lies in the $O_h$-orbit of its
canonical representative. -/
private theorem exists_smul_eq_rep3D_le_four (N : Neighborhood3D)
    (hle4 : (activeSet3D N).card ≤ 4) :
    ∃ g : OctahedralGroup, g • N = (classify3D N).rep := by
  by_cases hempty : ∀ x : Fin 3 → Fin 2, N.cell x = false
  · have hq0 : N = Pattern3D.q0.rep := by
      ext x
      rw [hempty x]
      rfl
    subst hq0
    exact ⟨1, by rw [one_smul, classify3D_rep]⟩
  · have ⟨u, hu⟩ : ∃ x : Fin 3 → Fin 2, N.cell x ≠ false := by
      by_contra h
      exact hempty fun x ↦ by
        by_contra hne
        exact h ⟨x, hne⟩
    have hu_true : N.cell u = true := by
      cases hval : N.cell u
      · exact absurd hval hu
      · rfl
    let g0 := flipToOrigin u
    have h0 : (g0 • N).cell (fun _ ↦ 0) = true := by
      change N.cell (actCube g0⁻¹ (fun _ ↦ 0)) = true
      rw [actCube_flipToOrigin_self]
      exact hu_true
    let bits (j : Fin 7) : ℕ :=
      if (g0 • N).cell (cornerOfFin8 ⟨j.val + 1, by omega⟩) then 2 ^ j.val else 0
    let mVal : ℕ := ∑ j : Fin 7, bits j
    have hmLt : mVal < 128 := by
      have hle : ∀ j : Fin 7, bits j ≤ 2 ^ j.val := by
        intro j; dsimp [bits]; split_ifs
        · exact le_refl _
        · exact Nat.zero_le _
      have hsum : mVal ≤ ∑ j : Fin 7, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ hle j
      have h127 : (∑ j : Fin 7, 2 ^ j.val) = 127 := by decide
      omega
    let m : Fin 128 := ⟨mVal, hmLt⟩
    have hEqOrigin : g0 • N = nbhdWithOrigin m := by
      ext x
      have hx : x = cornerOfFin8 (fin8OfCorner x) := (fin8EquivCorner.apply_symm_apply x).symm
      rw [hx]
      generalize hk : fin8OfCorner x = k
      have hfin : fin8OfCorner (cornerOfFin8 k) = k := fin8EquivCorner.symm_apply_apply k
      dsimp only [nbhdWithOrigin]
      rw [hfin]
      have hbit : ∀ j : Fin 7, ((mVal / 2 ^ j.val) % 2 == 1) =
          (g0 • N).cell (cornerOfFin8 ⟨j.val + 1, by omega⟩) := by
        intro j
        have hsum_val : mVal =
            (if (g0 • N).cell (cornerOfFin8 1) then 1 else 0) +
            (if (g0 • N).cell (cornerOfFin8 2) then 2 else 0) +
            (if (g0 • N).cell (cornerOfFin8 3) then 4 else 0) +
            (if (g0 • N).cell (cornerOfFin8 4) then 8 else 0) +
            (if (g0 • N).cell (cornerOfFin8 5) then 16 else 0) +
            (if (g0 • N).cell (cornerOfFin8 6) then 32 else 0) +
            (if (g0 • N).cell (cornerOfFin8 7) then 64 else 0) := by
          dsimp [mVal, bits]
          rw [Fin.sum_univ_seven]
          rfl
        rw [hsum_val]
        set c1 := (g0 • N).cell (cornerOfFin8 1)
        set c2 := (g0 • N).cell (cornerOfFin8 2)
        set c3 := (g0 • N).cell (cornerOfFin8 3)
        set c4 := (g0 • N).cell (cornerOfFin8 4)
        set c5 := (g0 • N).cell (cornerOfFin8 5)
        set c6 := (g0 • N).cell (cornerOfFin8 6)
        set c7 := (g0 • N).cell (cornerOfFin8 7)
        have hbn : ∀ (b : Bool), (if b = true then 1 else 0) ≤ 1 := by intro b; cases b <;> decide
        have h1 : (if c1 = true then 1 else 0) ≤ 1 := hbn c1
        have h2 : (if c2 = true then 2 else 0) = 2 * (if c2 = true then 1 else 0) := by
          cases c2 <;> rfl
        have h3 : (if c3 = true then 4 else 0) = 4 * (if c3 = true then 1 else 0) := by
          cases c3 <;> rfl
        have h4 : (if c4 = true then 8 else 0) = 8 * (if c4 = true then 1 else 0) := by
          cases c4 <;> rfl
        have h5 : (if c5 = true then 16 else 0) = 16 * (if c5 = true then 1 else 0) := by
          cases c5 <;> rfl
        have h6 : (if c6 = true then 32 else 0) = 32 * (if c6 = true then 1 else 0) := by
          cases c6 <;> rfl
        have h7 : (if c7 = true then 64 else 0) = 64 * (if c7 = true then 1 else 0) := by
          cases c7 <;> rfl
        have hb2 := hbn c2; have hb3 := hbn c3; have hb4 := hbn c4
        have hb5 := hbn c5; have hb6 := hbn c6; have hb7 := hbn c7
        rw [h2, h3, h4, h5, h6, h7]
        fin_cases j
        · change ((_ / 1) % 2 == 1) = c1; cases c1 <;> simp <;> omega
        · change ((_ / 2) % 2 == 1) = c2; cases c2 <;> simp <;> omega
        · change ((_ / 4) % 2 == 1) = c3; cases c3 <;> simp <;> omega
        · change ((_ / 8) % 2 == 1) = c4; cases c4 <;> simp <;> omega
        · change ((_ / 16) % 2 == 1) = c5; cases c5 <;> simp <;> omega
        · change ((_ / 32) % 2 == 1) = c6; cases c6 <;> simp <;> omega
        · change ((_ / 64) % 2 == 1) = c7; cases c7 <;> simp <;> omega
      fin_cases k
      · have hcz : cornerOfFin8 0 = fun _ ↦ 0 := by ext i; fin_cases i <;> decide
        simpa [hcz] using h0
      · exact (hbit 0).symm
      · exact (hbit 1).symm
      · exact (hbit 2).symm
      · exact (hbit 3).symm
      · exact (hbit 4).symm
      · exact (hbit 5).symm
      · exact (hbit 6).symm
    have hle_m : activeCountFin8 (fun k ↦ (nbhdWithOrigin m).cell (cornerOfFin8 k)) ≤ 4 := by
      rw [activeCountFin8_eq_card, ← hEqOrigin, activeSet3D_smul, Finset.card_map]
      exact hle4
    have hw := hasOhWitness_origin_le_four m hle_m
    rw [List.any_eq_true] at hw
    rcases hw with ⟨g1, _, hg1⟩
    rw [nbhd3DEqBool_eq_true_iff] at hg1
    refine ⟨g1 * g0, ?_⟩
    rw [mul_smul, hEqOrigin, hg1, ← hEqOrigin, classify3D_smul]

/-- Every 3D vertex neighborhood lies in the $O_h$-orbit of its canonical `Pattern3D.rep`. -/
theorem exists_smul_eq_rep3D (N : Neighborhood3D) :
    ∃ g : OctahedralGroup, g • N = (classify3D N).rep := by
  by_cases hle : (activeSet3D N).card ≤ 4
  · exact exists_smul_eq_rep3D_le_four N hle
  · have hgt : 4 < (activeSet3D N).card := by omega
    have hcard_tot : (activeSet3D N).card + (activeSet3D N.compl).card = 8 := by
      rw [activeSet3D_compl, Finset.card_add_card_compl]
      simp
    have hle_c : (activeSet3D N.compl).card ≤ 4 := by omega
    obtain ⟨g, hg⟩ := exists_smul_eq_rep3D_le_four N.compl hle_c
    refine ⟨g, ?_⟩
    have hcompl_invol : ∀ M : Neighborhood3D, M.compl.compl = M := fun M ↦ by
      ext x; simp [Neighborhood3D.compl]
    have hcls : classify3D N = (classify3D N.compl).compl := classify3D_compl_of_gt_four N hgt
    have hge5 : 5 ≤ (classify3D N).voxelCount := by
      rw [hcls]
      have hle3 : (activeSet3D N.compl).card ≤ 3 := by omega
      have hcnt_c : (classify3D N.compl).voxelCount = (activeSet3D N.compl).card := by
        have h1 : (activeSet3D (g • N.compl)).card = (activeSet3D N.compl).card := by
          rw [activeSet3D_smul, Finset.card_map]
        rw [← h1, hg, ← activeCountFin8_eq_card]
        exact (rep_counts_eq (classify3D N.compl)).1.symm
      cases hp : classify3D N.compl <;> rw [hp] at hcnt_c <;>
        simp [Pattern3D.voxelCount, Pattern3D.compl] at hcnt_c ⊢ <;> omega
    have hcomp_inv : (classify3D N).compl = classify3D N.compl := by
      rw [hcls]
      cases classify3D N.compl <;> rfl
    rw [rep_compl_of_ge_five (classify3D N) hge5, hcomp_inv, ← hg, smul_compl, hcompl_invol]

/-- `effectiveFAdj N` equals `table2FAdj (classify3D N)` for every 3D neighborhood `N`. -/
theorem effectiveFAdj_eq_table2 (N : Neighborhood3D) :
    effectiveFAdj N = table2FAdj (classify3D N) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  rw [← effectiveFAdj_smul g N, hg, effectiveFAdj_rep]

/-- Active voxel count of `N` equals `(classify3D N).voxelCount`. -/
theorem activeSet3D_card_eq_voxelCount (N : Neighborhood3D) :
    (activeSet3D N).card = (classify3D N).voxelCount := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  have h1 : (activeSet3D (g • N)).card = (activeSet3D N).card := by
    rw [activeSet3D_smul, Finset.card_map]
  rw [← h1, hg, ← activeCountFin8_eq_card]
  exact (rep_counts_eq (classify3D N)).1

/-- Two 3D neighborhoods lie in the same $O_h$-orbit iff they have the same `classify3D` class. -/
theorem same_orbit3D_iff_classify3D_eq (N₁ N₂ : Neighborhood3D) :
    (∃ g : OctahedralGroup, g • N₁ = N₂) ↔ classify3D N₁ = classify3D N₂ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (classify3D_smul g N₁).symm
  · intro h
    obtain ⟨g₁, hg₁⟩ := exists_smul_eq_rep3D N₁
    obtain ⟨g₂, hg₂⟩ := exists_smul_eq_rep3D N₂
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    rw [mul_smul, hg₁, h, ← hg₂, inv_smul_smul]

/-- Complete $f_{\mathrm{adj}}$ orbit-separation theorem (`main.tex:383-387`):
two 3D binary neighborhoods are equivalent under the full octahedral group $O_h$ if and only if
they have the same active voxel count and the same effective pairwise Euclidean distance sum
$f_{\mathrm{adj}}$. -/
theorem same_orbit3D_iff_card_and_fAdj_eq (N₁ N₂ : Neighborhood3D) :
    (∃ g : OctahedralGroup, g • N₁ = N₂) ↔
      (activeSet3D N₁).card = (activeSet3D N₂).card ∧ effectiveFAdj N₁ = effectiveFAdj N₂ := by
  rw [same_orbit3D_iff_classify3D_eq, activeSet3D_card_eq_voxelCount,
    activeSet3D_card_eq_voxelCount, effectiveFAdj_eq_table2, effectiveFAdj_eq_table2]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨hc, hf⟩; exact table2FAdj_injective_on_voxelCount hc hf

/-- Bijection between the $O_h$-orbits of `Neighborhood3D` and the 22 classes `Pattern3D`. -/
def orbit3DEquivPattern3D :
    MulAction.orbitRel.Quotient OctahedralGroup Neighborhood3D ≃ Pattern3D where
  toFun := Quotient.lift classify3D fun N₁ N₂ h ↦ by
    rcases h with ⟨g, hg⟩
    rw [← hg, classify3D_smul]
  invFun p := Quotient.mk (MulAction.orbitRel OctahedralGroup Neighborhood3D) p.rep
  left_inv q := by
    induction q using Quotient.ind with
    | _ N =>
      change Quotient.mk (MulAction.orbitRel OctahedralGroup Neighborhood3D) (classify3D N).rep =
        Quotient.mk (MulAction.orbitRel OctahedralGroup Neighborhood3D) N
      refine Quotient.sound ?_
      obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
      exact ⟨g, hg⟩
  right_inv p := classify3D_rep p

/-- Membership characterization for `activeSet3D`. -/
theorem mem_activeSet3D_iff (N : Neighborhood3D) (x : Fin 3 → Fin 2) :
    x ∈ activeSet3D N ↔ N.cell x = true := by
  simp [activeSet3D]

/-- For at most 4 active voxels, `effectiveFAdj N` is `fAdj (activeSet3D N)`. -/
theorem effectiveFAdj_of_le_four (N : Neighborhood3D) (h : (activeSet3D N).card ≤ 4) :
    effectiveFAdj N = fAdj (activeSet3D N) := by
  simp only [effectiveFAdj, effectiveSet3D, h, ↓reduceIte]

/-- For at least 5 active voxels, `effectiveFAdj N` is `fAdj (activeSet3D N)ᶜ`. -/
theorem effectiveFAdj_of_gt_four (N : Neighborhood3D) (h : 4 < (activeSet3D N).card) :
    effectiveFAdj N = fAdj (activeSet3D N)ᶜ := by
  have hnot : ¬(activeSet3D N).card ≤ 4 := by omega
  simp only [effectiveFAdj, effectiveSet3D, hnot, ↓reduceIte]

/-- Unique characterization of `classify3D N` from active voxel count and `effectiveFAdj N`. -/
theorem classify3D_eq_of_card_and_fAdj {N : Neighborhood3D} {p : Pattern3D}
    (hc : (activeSet3D N).card = p.voxelCount) (hf : effectiveFAdj N = table2FAdj p) :
    classify3D N = p := by
  apply table2FAdj_injective_on_voxelCount
  · rw [← activeSet3D_card_eq_voxelCount, hc]
  · rw [← effectiveFAdj_eq_table2, hf]

/-- Subject to $O_h$ symmetry, there are exactly 22 unique 3D vertex contribution types
(`main.tex:340`, Toriwaki–Yonekura 2002 / Laky–Zavala 2023). -/
theorem card_orbits3D :
    Nat.card (MulAction.orbitRel.Quotient OctahedralGroup Neighborhood3D) = 22 := by
  rw [Nat.card_congr orbit3DEquivPattern3D, Nat.card_eq_fintype_card,
    Fintype.card_congr pattern3DEquivFin, Fintype.card_fin]

end Papers.arxiv_2311_11740
