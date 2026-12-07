module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v2), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Five-Dimensional Polytope Certificates for `arXiv:2306.06159v2`

Computable five-tuple arithmetic, minor determinants, dual-polyhedron equivalences, origin
interiority, reflexivity certification, and active-facet extreme-point certification for
Appendix D of Berglund--He--Heyes--Hirst--Jejjala--Lukas (`arXiv:2306.06159v2`) under standard
Lean axioms.

## Main declarations

* `T5`, `I5`, `toT5`, `ofT5`, `dot5`, `dot5T`, `addT`, `smulT`, `sumT`, `linCombT`, `linComb5T`,
  `basisT5`, `listNodup`, `col5`, `colsT`, `sub2`, `sub3`, `sub4`, `sub5`, `d2T`, `d3T`, `d4T`,
  `d5T`, `evalDotLin`, `zero_mem_interior_primalPolytope_of_cert`, `reflexivity_of_certs`,
  `extremePoint_of_active_det5`.
-/

public section

open Set Toric.Examples
open TauCeti.Toric hiding isIntegralLattice_stdIncl stdIncl stdIncl_apply
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 1. Computable 5-Tuple Arithmetic and Column Certificates -/

/-- Decidable 5-tuple of integers representing a lattice vector in `ℤ⁵`. -/
abbrev T5 := ℤ × ℤ × ℤ × ℤ × ℤ
/-- Decidable 5-tuple of natural numbers representing an active-index certificate. -/
abbrev I5 := ℕ × ℕ × ℕ × ℕ × ℕ
/-- Converts `z : Fin 5 → ℤ` to a computable 5-tuple `T5`. -/
@[expose] def toT5 (z : Fin 5 → ℤ) : T5 := (z 0, z 1, z 2, z 3, z 4)
/-- Converts a computable 5-tuple `t : T5` to `Fin 5 → ℤ`. -/
@[expose] def ofT5 (t : T5) : Fin 5 → ℤ := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
/-- Left inverse `ofT5 (toT5 z) = z`. -/
theorem ofT5_toT5 (z : Fin 5 → ℤ) : ofT5 (toT5 z) = z := by ext j; fin_cases j <;> rfl
/-- Right inverse `toT5 (ofT5 t) = t`. -/
theorem toT5_ofT5 (t : T5) : toT5 (ofT5 t) = t := by rcases t with ⟨a, b, c, d, e⟩; rfl
/-- `toT5` is injective. -/
theorem toT5_injective : Function.Injective toT5 :=
  fun a b h ↦ by rw [← ofT5_toT5 a, ← ofT5_toT5 b, h]
/-- `ofT5` is injective. -/
theorem ofT5_injective : Function.Injective ofT5 :=
  fun a b h ↦ by rw [← toT5_ofT5 a, ← toT5_ofT5 b, h]
/-- Standard dot product on `Fin 5 → ℤ`. -/
@[expose] def dot5 (a b : Fin 5 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4
/-- Expresses `dot5 a b` as a `Finset` sum over `Fin 5`. -/
theorem dot5_eq_sum (a b : Fin 5 → ℤ) : dot5 a b = ∑ j : Fin 5, a j * b j := by
  simp [dot5, Fin.sum_univ_five]
/-- Computable dot product on `T5`. -/
@[expose] def dot5T (a b : T5) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 +
    a.2.2.2.1 * b.2.2.2.1 + a.2.2.2.2 * b.2.2.2.2
/-- Symmetry of `dot5T`. -/
theorem dot5T_comm (a b : T5) : dot5T a b = dot5T b a := by simp [dot5T]; ring
/-- Componentwise sum on `T5`. -/
@[expose] def addT (a b : T5) : T5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
/-- Scalar multiplication on `T5` by `c : ℤ`. -/
@[expose] def smulT (c : ℤ) (a : T5) : T5 :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2.1, c * a.2.2.2.2)
/-- Sum of a list of 5-tuples in `T5`. -/
@[expose] def sumT (l : List T5) : T5 := l.foldl addT (0, 0, 0, 0, 0)
/-- Computable integer linear combination of a list of `T5` vectors. -/
@[expose] def linCombT (cs : List ℤ) (vs : List T5) : T5 := sumT (List.zipWith smulT cs vs)
/-- Computable 5-term linear combination in `T5` with coefficients given by `lam : T5`. -/
@[expose] def linComb5T (lam u0 u1 u2 u3 u4 : T5) : T5 :=
  addT (smulT lam.1 u0) (addT (smulT lam.2.1 u1)
    (addT (smulT lam.2.2.1 u2) (addT (smulT lam.2.2.2.1 u3) (smulT lam.2.2.2.2 u4))))
/-- Agreement of `linComb5T` with the 5-term linear combination in `Fin 5 → ℤ`. -/
theorem linComb5T_eq (c u0 u1 u2 u3 u4 : Fin 5 → ℤ) :
    linComb5T (toT5 c) (toT5 u0) (toT5 u1) (toT5 u2) (toT5 u3) (toT5 u4) =
      toT5 (c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 + c 4 • u4) := by
  simp only [linComb5T, addT, smulT, toT5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
/-- Standard basis vector `k` scaled by `K` in `T5`. -/
@[expose] def basisT5 (k : ℕ) (K : ℤ) : T5 := match k with
  | 0 => (K, 0, 0, 0, 0) | 1 => (0, K, 0, 0, 0) | 2 => (0, 0, K, 0, 0)
  | 3 => (0, 0, 0, K, 0) | _ => (0, 0, 0, 0, K)
/-- Boolean duplicate check for lists with `BEq`. -/
@[expose] def listNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true | a :: t => !t.contains a && listNodup t
/-- `listNodup l = true` implies `l.Nodup`. -/
theorem nodup_of_listNodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, listNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: t, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_listNodup h.2⟩
/-- Column `a` of a `5 × m` integer matrix as `Fin 5 → ℤ`. -/
@[expose] def col5 {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m) : Fin 5 → ℤ :=
  fun i ↦ X i a
/-- Equality between `col5 X a` and `columnVec X a`. -/
theorem col5_eq_columnVec {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m) :
    col5 X a = columnVec X a := by ext i; simp [col5, columnVec_apply]
/-- List of columns of a `5 × m` integer matrix as `T5` tuples. -/
@[expose] def colsT {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) : List T5 :=
  (List.finRange m).map fun a ↦ (X 0 a, X 1 a, X 2 a, X 3 a, X 4 a)
/-- Membership in `colsT X` iff `t` is the `toT5` image of a column of `X`. -/
theorem mem_colsT_iff {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) (t : T5) :
    t ∈ colsT X ↔ ∃ a : Fin m, toT5 (col5 X a) = t := by simp [colsT, toT5, col5]
/-- Compatibility of `sumT` with `toT5` over `List.sum`. -/
theorem sumT_map_toT5 (l : List (Fin 5 → ℤ)) : sumT (l.map toT5) = toT5 l.sum := by
  have hfold (l : List (Fin 5 → ℤ)) (acc : Fin 5 → ℤ) :
      (l.map toT5).foldl addT (toT5 acc) = toT5 (acc + l.sum) := by
    induction l generalizing acc with
    | nil => simp [toT5]
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have ha : addT (toT5 acc) (toT5 x) = toT5 (acc + x) := rfl; rw [ha, ih, add_assoc]
  have h0 : toT5 0 = (0, 0, 0, 0, 0) := rfl; rw [sumT, ← h0]; simpa using hfold l 0
/-- Agreement of `linCombT` with the indexed `Finset` linear combination. -/
theorem linCombT_eq_sum {m : ℕ} (cs : List ℤ) (hs : cs.length = m) (g : Fin m → Fin 5 → ℤ) :
    linCombT cs ((List.finRange m).map (fun i ↦ toT5 (g i))) =
      toT5 (∑ i : Fin m, cs[i.1]'(hs ▸ i.2) • g i) := by
  have hzip : List.zipWith smulT cs ((List.finRange m).map (fun i ↦ toT5 (g i))) =
      ((List.finRange m).map (fun i ↦ cs[i.1]'(hs ▸ i.2) • g i)).map toT5 :=
    List.ext_getElem (by simp [hs]) fun _ _ _ ↦ by simp [smulT, toT5]
  rw [linCombT, hzip, sumT_map_toT5, Fin.sum_univ_def]

/-! ### 2. Dual Polyhedron and Interiority Certificates -/

/-- Dual linear functional on `Fin 5 → ℝ` paired with column `a` of `X`. -/
noncomputable def evalDotLin {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m) :
    Module.Dual ℝ (Fin 5 → ℝ) :=
  (stdDotEquiv 5 (stdIncl 5 (columnVec X a))).toLinearMap
/-- Evaluation formula for `evalDotLin X a`. -/
theorem evalDotLin_apply {m : ℕ} (X : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m)
    (y : Fin 5 → ℝ) : evalDotLin X a y = ∑ j : Fin 5, (X j a : ℝ) * y j := by
  change stdDotEquiv 5 (stdIncl 5 (columnVec X a)) y = _
  rw [stdDotEquiv_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Equivalence between `-1 ≤ ∑ (v j : ℝ) * (w j : ℝ)` and `-1 ≤ dot5 v w`. -/
theorem neg_one_le_dot5_iff {v w : Fin 5 → ℤ} :
    (-1 : ℝ) ≤ ∑ j : Fin 5, (v j : ℝ) * (w j : ℝ) ↔ -1 ≤ dot5 v w := by
  rw [dot5_eq_sum]; constructor <;> intro h
  · exact_mod_cast (by push_cast; exact h : (-1 : ℝ) ≤ ((∑ j : Fin 5, v j * w j : ℤ) : ℝ))
  · have h1 : (-1 : ℝ) ≤ ((∑ j : Fin 5, v j * w j : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h1; exact h1

/-- Identifies `dualPolar (polytopeOfMatrix V)` with the polyhedron defined by `evalDotLin V`. -/
theorem dualPolar_polytopeOfMatrix_eq_polyhedron {m : ℕ} (V : Matrix (Fin 5) (Fin m) ℤ) :
    dualPolar (polytopeOfMatrix V) = TauCeti.polyhedron (evalDotLin V) (fun _ ↦ -1) := by
  ext y; rw [TauCeti.mem_polyhedron, polytopeOfMatrix_eq_convexHull, dualPolar_convexHull,
    mem_dualPolar]
  refine ⟨fun h a ↦ ?_, fun h _ ⟨v, hv, hvx⟩ ↦ ?_⟩
  · have h1 := h (dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar (columnVec V a)))
      ⟨columnVec V a, Finset.mem_coe.mpr (mem_columnFinset.mpr ⟨a, rfl⟩), rfl⟩
    rw [← stdDotEquiv_stdIncl, stdDotEquiv_apply] at h1
    rw [evalDotLin_apply]; simpa [stdIncl_apply] using h1
  · subst hvx; obtain ⟨a, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    dsimp only; rw [← stdDotEquiv_stdIncl, stdDotEquiv_apply]
    simpa [stdIncl_apply, evalDotLin_apply] using h a

/-- Identifies reflexive `polytopeOfMatrix V` with the `stdDotEquiv 5` image of its dual. -/
theorem polytopeOfMatrix_eq_image_polyhedron {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V))
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q) :
    polytopeOfMatrix V = stdDotEquiv 5 '' TauCeti.polyhedron (evalDotLin Q) (fun _ ↦ -1) := by
  have hbip : polytopeOfMatrix V = primalPolar (primalPolytopeOfMatrix Q) := by
    rw [← hpol, hΔ.primalPolar_dualPolar]
  ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 5).surjective x
  rw [(stdDotEquiv 5).injective.mem_set_image, hbip, primalPolytopeOfMatrix_def,
    latticePolytope_def, primalPolar_convexHull, mem_primalPolar, TauCeti.mem_polyhedron]
  refine ⟨fun h b ↦ ?_, fun h _ ⟨v, hv, hvx⟩ ↦ ?_⟩
  · have h1 := h (stdIncl 5 (columnVec Q b))
      ⟨columnVec Q b, Finset.mem_coe.mpr (mem_columnFinset.mpr ⟨b, rfl⟩), rfl⟩
    rw [stdDotEquiv_apply] at h1; rw [evalDotLin_apply]; simpa [stdIncl_apply, mul_comm] using h1
  · subst hvx; obtain ⟨b, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    rw [stdDotEquiv_apply]; simpa [stdIncl_apply, evalDotLin_apply, mul_comm] using h b

/-- Membership of a lattice point in the primal polytope via dual-column `dot5` inequalities. -/
theorem mem_primalPolytopeOfMatrix_iff_forall_dual {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V))
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q) (z : Fin 5 → ℤ) :
    stdIncl 5 z ∈ primalPolytopeOfMatrix V ↔ ∀ b : Fin r, -1 ≤ dot5 (col5 Q b) z := by
  rw [← (stdDotEquiv 5).injective.mem_set_image, ← polytopeOfMatrix_def,
    polytopeOfMatrix_eq_image_polyhedron hΔ hpol, (stdDotEquiv 5).injective.mem_set_image,
    TauCeti.mem_polyhedron]
  exact forall_congr' fun b ↦ by
    simpa [evalDotLin_apply, stdIncl_apply, col5] using
      neg_one_le_dot5_iff (v := col5 Q b) (w := z)

/-- Membership of a lattice point in the dual polytope via primal-column `dot5` inequalities. -/
theorem mem_primalPolytopeOfMatrix_iff_forall_primal {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q) (y : Fin 5 → ℤ) :
    stdIncl 5 y ∈ primalPolytopeOfMatrix Q ↔ ∀ a : Fin m, -1 ≤ dot5 (col5 V a) y := by
  rw [← hpol, dualPolar_polytopeOfMatrix_eq_polyhedron, TauCeti.mem_polyhedron]
  exact forall_congr' fun a ↦ by
    simpa [evalDotLin_apply, stdIncl_apply, col5] using
      neg_one_le_dot5_iff (v := col5 V a) (w := y)

/-- Certifies `0 ∈ interior (primalPolytopeOfMatrix X)` from positive null and basis certs. -/
theorem zero_mem_interior_primalPolytope_of_cert {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin 5) (Fin m) ℤ) (c : Fin m → ℤ)
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_sum : ∑ i : Fin m, c i • columnVec X i = 0)
    (a : Fin 5 → Fin m → ℤ) (K : ℤ) (hK : 0 < K) (ha_sum0 : ∀ k : Fin 5, ∑ i : Fin m, a k i = 0)
    (ha_basis : ∀ k : Fin 5,
      ∑ i : Fin m, a k i • columnVec X i = K • fun j ↦ if j = k then 1 else 0) :
    (0 : Fin 5 → ℝ) ∈ interior (primalPolytopeOfMatrix X) := by
  let D : ℤ := ∑ i : Fin m, c i
  have hD_pos : 0 < D := lt_of_lt_of_le (hc_pos ⟨0, hm⟩)
    (Finset.single_le_sum (fun i _ ↦ (hc_pos i).le) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hD_real : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hK_real : (0 : ℝ) < K := by exact_mod_cast hK
  let M : ℝ := 1 + ∑ i : Fin m, ∑ k : Fin 5, |(a k i : ℝ)| / (K : ℝ)
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  let r : ℝ := ((D : ℝ) * M)⁻¹; have hr : 0 < r := by positivity
  rw [mem_interior]; refine ⟨Metric.ball 0 r, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy
  let w : Fin m → ℝ := fun i ↦ (c i : ℝ) / (D : ℝ) + ∑ k : Fin 5, y k * ((a k i : ℝ) / (K : ℝ))
  have hw_nn : ∀ i : Fin m, 0 ≤ w i := fun i ↦ by
    have hbase : (D : ℝ)⁻¹ ≤ (c i : ℝ) / (D : ℝ) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc_pos i) hD_real.le
    have hsum_le : ∑ k : Fin 5, |(a k i : ℝ)| / (K : ℝ) ≤ M :=
      le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun i' ↦ ∑ k : Fin 5, |(a k i' : ℝ)| / (K : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i))
    have habs : |∑ k : Fin 5, y k * ((a k i : ℝ) / (K : ℝ))| ≤ (D : ℝ)⁻¹ := by
      calc |∑ k : Fin 5, y k * ((a k i : ℝ) / (K : ℝ))|
          ≤ ∑ k : Fin 5, |y k * ((a k i : ℝ) / (K : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 5, r * (|(a k i : ℝ)| / (K : ℝ)) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_div, abs_of_pos hK_real, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hy k).le (by positivity)
        _ = r * ∑ k : Fin 5, |(a k i : ℝ)| / (K : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ r * M := mul_le_mul_of_nonneg_left hsum_le hr.le
        _ = (D : ℝ)⁻¹ := by
          dsimp [r]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one]
    have hlow := (abs_le.mp habs).1; dsimp [w]; linarith
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [show (∑ i : Fin m, (c i : ℝ)) / (D : ℝ) = 1 from by
      rw [show (∑ i : Fin m, (c i : ℝ)) = (D : ℝ) from by dsimp [D]; push_cast; rfl,
        div_self hD_real.ne'],
      show (∑ i : Fin m, ∑ k : Fin 5, y k * ((a k i : ℝ) / (K : ℝ))) = 0 from by
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun k _ ↦ by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          simp [show (∑ i : Fin m, (a k i : ℝ)) = 0 by exact_mod_cast ha_sum0 k], add_zero]
  have hy_eq : ∑ i : Fin m, w i • stdIncl 5 (columnVec X i) = y := by
    ext j; rw [Finset.sum_apply]; simp only [w, Pi.smul_apply, smul_eq_mul, stdIncl_apply,
      columnVec_apply, add_mul, Finset.sum_add_distrib]
    have hcZ : (∑ i : Fin m, c i * X j i) = 0 := by
      simpa [columnVec_apply] using congrFun hc_sum j
    have hcoord : (∑ i : Fin m, (c i : ℝ) * (X j i : ℝ)) = 0 := by exact_mod_cast hcZ
    have hc0 : (∑ i : Fin m, (c i : ℝ) / (D : ℝ) * (X j i : ℝ)) = 0 := by
      rw [show (∑ i : Fin m, (c i : ℝ) / (D : ℝ) * (X j i : ℝ)) =
        (D : ℝ)⁻¹ * ∑ i : Fin m, (c i : ℝ) * (X j i : ℝ) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hcoord, mul_zero]
    have hk_eq : (∑ i : Fin m, (∑ k : Fin 5, y k * ((a k i : ℝ) / (K : ℝ))) * (X j i : ℝ)) =
        y j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm (k : Fin 5) :
          (∑ i : Fin m, y k * ((a k i : ℝ) / (K : ℝ)) * (X j i : ℝ)) =
            if j = k then y j else 0 := by
        have hb := congrFun (ha_basis k) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, columnVec_apply, mul_ite,
          mul_one, mul_zero] at hb
        have hbR : (∑ i : Fin m, (a k i : ℝ) * (X j i : ℝ)) = if j = k then (K : ℝ) else 0 := by
          split_ifs at hb ⊢ <;> exact_mod_cast hb
        rw [show (∑ i : Fin m, y k * ((a k i : ℝ) / (K : ℝ)) * (X j i : ℝ)) =
          (y k / (K : ℝ)) * ∑ i : Fin m, (a k i : ℝ) * (X j i : ℝ) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hbR]
        split_ifs with hjk
        · subst hjk; simp [div_mul_cancel₀ _ hK_real.ne']
        · simp
      simp [hterm]
    rw [hc0, zero_add, hk_eq]
  rw [← hy_eq, primalPolytopeOfMatrix_def]
  exact (convex_latticePolytope _ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum fun i _ ↦
    mem_latticePolytope_of_mem (mem_columnFinset.mpr ⟨i, rfl⟩)

/-! ### 3. Ordered Sublists and Five-Dimensional Reflexivity Certificate -/

/-- Ordered pairs from a list. -/
@[expose] def sub2 {α : Type*} : List α → List (α × α)
  | [] => [] | a :: t => (t.map (a, ·)) ++ sub2 t
/-- Ordered triples from a list. -/
@[expose] def sub3 {α : Type*} : List α → List (α × α × α)
  | [] => [] | a :: t => (sub2 t).map (a, ·) ++ sub3 t
/-- Ordered 4-tuples from a list. -/
@[expose] def sub4 {α : Type*} : List α → List (α × α × α × α)
  | [] => [] | a :: t => (sub3 t).map (a, ·) ++ sub4 t
/-- Ordered 5-tuples from a list. -/
@[expose] def sub5 {α : Type*} : List α → List (α × α × α × α × α)
  | [] => [] | a :: t => (sub4 t).map (a, ·) ++ sub5 t
/-- Ordered pair `(l[i], l[j])` belongs to `sub2 l`. -/
theorem mem_sub2 {α : Type*} : ∀ {l : List α} {i j : ℕ} (hij : i < j) (hj : j < l.length),
    (l[i]'(by omega), l[j]) ∈ sub2 l
  | [], _, _, _, hj => by simp at hj
  | _ :: _, 0, _ + 1, _, _ =>
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
  | _ :: t, _ + 1, _ + 1, _, hj =>
    List.mem_append_right _ (mem_sub2 (l := t) (by omega) (by simpa using hj))
/-- Ordered triple `(l[i], l[j], l[k])` belongs to `sub3 l`. -/
theorem mem_sub3 {α : Type*} : ∀ {l : List α} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < l.length),
    (l[i]'(by omega), l[j]'(by omega), l[k]) ∈ sub3 l
  | [], _, _, _, _, _, hk => by simp at hk
  | _ :: t, 0, _ + 1, _ + 1, _, _, hk => List.mem_append_left _
    (List.mem_map.mpr ⟨_, mem_sub2 (l := t) (by omega) (by simpa using hk), rfl⟩)
  | _ :: t, _ + 1, _ + 1, _ + 1, _, _, hk =>
    List.mem_append_right _ (mem_sub3 (l := t) (by omega) (by omega) (by simpa using hk))
/-- Ordered 4-tuple `(l[i], l[j], l[k], l[p])` belongs to `sub4 l`. -/
theorem mem_sub4 {α : Type*} : ∀ {l : List α} {i j k p : ℕ}
    (hij : i < j) (hjk : j < k) (hkp : k < p) (hp : p < l.length),
    (l[i]'(by omega), l[j]'(by omega), l[k]'(by omega), l[p]) ∈ sub4 l
  | [], _, _, _, _, _, _, _, hp => by simp at hp
  | _ :: t, 0, _ + 1, _ + 1, _ + 1, _, _, _, hp => List.mem_append_left _
    (List.mem_map.mpr ⟨_, mem_sub3 (l := t) (by omega) (by omega) (by simpa using hp), rfl⟩)
  | _ :: t, _ + 1, _ + 1, _ + 1, _ + 1, _, _, _, hp => List.mem_append_right _
    (mem_sub4 (l := t) (by omega) (by omega) (by omega) (by simpa using hp))
/-- Ordered 5-tuple `(l[i], l[j], l[k], l[p], l[q])` belongs to `sub5 l`. -/
theorem mem_sub5 {α : Type*} : ∀ {l : List α} {i j k p q : ℕ}
    (hij : i < j) (hjk : j < k) (hkp : k < p) (hpq : p < q) (hq : q < l.length),
    (l[i]'(by omega), l[j]'(by omega), l[k]'(by omega), l[p]'(by omega), l[q]) ∈ sub5 l
  | [], _, _, _, _, _, _, _, _, _, hq => by simp at hq
  | _ :: t, 0, _ + 1, _ + 1, _ + 1, _ + 1, _, _, _, _, hq => List.mem_append_left _
    (List.mem_map.mpr
      ⟨_, mem_sub4 (l := t) (by omega) (by omega) (by omega) (by simpa using hq), rfl⟩)
  | _ :: t, _ + 1, _ + 1, _ + 1, _ + 1, _ + 1, _, _, _, _, hq => List.mem_append_right _
    (mem_sub5 (l := t) (by omega) (by omega) (by omega) (by omega) (by simpa using hq))

/-- Certifies reflexivity of `polytopeOfMatrix V`, its dual `Q`, and its extreme points. -/
theorem reflexivity_of_certs {m r : ℕ}
    (V : Matrix (Fin 5) (Fin m) ℤ) (Q : Matrix (Fin 5) (Fin r) ℤ)
    (h0V : (0 : Fin 5 → ℝ) ∈ interior (primalPolytopeOfMatrix V))
    (hpair : ∀ a : Fin m, ∀ b : Fin r, -1 ≤ dot5 (col5 V a) (col5 Q b))
    (hverts : ∀ g : Fin 5 → Fin m, StrictMono g →
      (∃ b : Fin r, ∀ k : Fin 5, dot5 (col5 V (g k)) (col5 Q b) = -1) ∨
      (∃ c : Fin 5 → ℤ, c ≠ 0 ∧ ∑ k : Fin 5, c k • col5 V (g k) = 0) ∨
      (∃ (a : Fin m) (d : ℤ) (lam : Fin 5 → ℤ),
        0 < d ∧ d < ∑ k : Fin 5, lam k ∧ (∑ k : Fin 5, lam k • col5 V (g k)) = d • col5 V a)) :
    IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V) ∧
      dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q ∧
      (dualPolar (polytopeOfMatrix V)).extremePoints ℝ ⊆
        stdIncl 5 '' (columnFinset Q : Set (Fin 5 → ℤ)) := by
  let Δ := polytopeOfMatrix V
  have h0Δ : (0 : StrongDual ℝ (Fin 5 → ℝ)) ∈ interior Δ := by
    have heq : (0 : StrongDual ℝ (Fin 5 → ℝ)) = stdDotEquiv 5 0 := by simp
    dsimp only [Δ]; rw [polytopeOfMatrix_def, heq]
    change (stdDotEquiv 5).toHomeomorph 0 ∈ interior ((stdDotEquiv 5).toHomeomorph '' _)
    rw [← (stdDotEquiv 5).toHomeomorph.image_interior]; exact ⟨0, h0V, rfl⟩
  have hpol_eq := dualPolar_polytopeOfMatrix_eq_polyhedron V
  have hext_sub : (dualPolar Δ).extremePoints ℝ ⊆
      stdIncl 5 '' (columnFinset Q : Set (Fin 5 → ℤ)) := by
    intro y hy; rw [hpol_eq] at hy
    obtain ⟨hy_mem, hker⟩ := TauCeti.mem_extremePoints_polyhedron_iff.mp hy
    let act := TauCeti.activeSet (evalDotLin V) (fun _ ↦ -1) y
    have hspan : Submodule.span ℝ ((fun a ↦ stdIncl 5 (columnVec V a)) '' act) = ⊤ := by
      by_contra hne
      obtain ⟨f, hf, hfW⟩ :=
        Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
      let w : Fin 5 → ℝ := fun j ↦ f (Pi.basisFun ℝ (Fin 5) j)
      have hw0 : w = 0 := hker w fun a ha ↦ by
        have hfa : f (stdIncl 5 (columnVec V a)) = 0 := (Submodule.mem_bot ℝ).mp
          (hfW ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, ha, rfl⟩))
        have hlin : stdIncl 5 (columnVec V a) =
            ∑ j : Fin 5, (V j a : ℝ) • Pi.basisFun ℝ (Fin 5) j := by
          ext k; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
        rw [hlin, map_sum] at hfa; simpa [evalDotLin_apply, w, smul_eq_mul] using hfa
      exact hf ((Pi.basisFun ℝ (Fin 5)).ext fun j ↦ congrFun hw0 j)
    obtain ⟨t, ht_sub, ht_span, hli_t⟩ :=
      exists_linearIndependent ℝ ((fun a ↦ stdIncl 5 (columnVec V a)) '' act)
    rw [hspan] at ht_span
    have : Finite t := hli_t.finite; let _ : Fintype t := Fintype.ofFinite t
    have ht_card : Fintype.card t = 5 := by
      simpa using (Module.finrank_eq_card_basis (Module.Basis.mk hli_t
        (by simpa using ht_span :
          Submodule.span ℝ (Set.range (Subtype.val : t → _)) = ⊤).ge)).symm
    let pick : t → Fin m := fun x ↦ (ht_sub x.2).choose
    have hpick_eq : ∀ x : t, stdIncl 5 (columnVec V (pick x)) = x.1 :=
      fun x ↦ (ht_sub x.2).choose_spec.2
    let s : Finset (Fin m) := Finset.univ.image pick
    have hs_card : s.card = 5 := by
      rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦
        Subtype.ext (by rw [← hpick_eq x₁, ← hpick_eq x₂, h]), Finset.card_univ, ht_card]
    let e : Fin 5 ≃o s := s.orderIsoOfFin hs_card
    let g : Fin 5 → Fin m := fun k ↦ (e k).1
    let q : Fin 5 → t := fun k ↦ (Finset.mem_image.mp (e k).2).choose
    have hq : ∀ k : Fin 5, pick (q k) = (e k).1 :=
      fun k ↦ (Finset.mem_image.mp (e k).2).choose_spec.2
    have hg_act : ∀ k : Fin 5, g k ∈ act :=
      fun k ↦ by dsimp [g]; rw [← hq k]; exact (ht_sub (q k).2).choose_spec.1
    have hg_li : LinearIndependent ℝ (fun k : Fin 5 ↦ stdIncl 5 (columnVec V (g k))) :=
      (funext fun k ↦ by dsimp [g]; rw [← hq k, hpick_eq] :
        (fun k : Fin 5 ↦ stdIncl 5 (columnVec V (g k))) = Subtype.val ∘ q) ▸
      hli_t.comp q fun k₁ k₂ h ↦ e.injective (Subtype.ext (by rw [← hq k₁, ← hq k₂, h]))
    let b_g := Module.Basis.mk hg_li (hg_li.span_eq_top_of_card_eq_finrank (by simp)).ge
    rcases hverts g (fun _ _ h ↦ e.strictMono h) with
      ⟨b, hb⟩ | ⟨c, hc_ne, hc_sum⟩ | ⟨a, d, lam, hd_pos, hd_lt, hlam⟩
    · refine ⟨columnVec Q b, mem_columnFinset.mpr ⟨b, rfl⟩, ?_⟩
      symm; rw [← sub_eq_zero]
      have hw : (stdDotEquiv 5 (y - stdIncl 5 (columnVec Q b))).toLinearMap = 0 := by
        refine b_g.ext fun k ↦ ?_
        have h1 : evalDotLin V (g k) y = -1 := TauCeti.mem_activeSet.mp (hg_act k)
        have h2' := hb k; rw [dot5_eq_sum] at h2'; simp only [col5] at h2'
        have h2 : (∑ j : Fin 5, (V j (g k) : ℝ) * (Q j b : ℝ)) = -1 := by exact_mod_cast h2'
        rw [evalDotLin_apply] at h1
        have hs1 : ∑ j : Fin 5, y j * (V j (g k) : ℝ) = -1 := by simpa [mul_comm] using h1
        have hs2 : ∑ j : Fin 5, (Q j b : ℝ) * (V j (g k) : ℝ) = -1 := by
          simpa [mul_comm] using h2
        simp only [ContinuousLinearMap.coe_coe, stdDotEquiv_apply, LinearMap.zero_apply,
          b_g, Module.Basis.mk_apply, Pi.sub_apply, stdIncl_apply, columnVec_apply]
        simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
      exact (stdDotEquiv 5).map_eq_zero_iff.mp (ContinuousLinearMap.ext fun v ↦
        LinearMap.congr_fun hw v)
    · exfalso
      have h0 : ∑ k : Fin 5, (c k : ℝ) • stdIncl 5 (columnVec V (g k)) = 0 := by
        ext j; have hj := congrFun hc_sum j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col5, Pi.zero_apply] at hj
        simpa [stdIncl_apply, columnVec_apply] using (by exact_mod_cast hj :
          (∑ k : Fin 5, (c k : ℝ) * (V j (g k) : ℝ)) = 0)
      exact hc_ne (funext fun k ↦ by exact_mod_cast
        (Fintype.linearIndependent_iff.mp hg_li) (fun k ↦ (c k : ℝ)) h0 k)
    · exfalso
      have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hy_a : -1 ≤ ∑ j : Fin 5, (V j a : ℝ) * y j := by
        simpa [evalDotLin_apply] using TauCeti.mem_polyhedron.mp hy_mem a
      have hy_gk : ∀ k : Fin 5, ∑ j : Fin 5, (V j (g k) : ℝ) * y j = -1 := fun k ↦ by
        simpa [evalDotLin_apply] using TauCeti.mem_activeSet.mp (hg_act k)
      have hcomb :
          (d : ℝ) * (∑ j : Fin 5, (V j a : ℝ) * y j) = -(∑ k : Fin 5, (lam k : ℝ)) := by
        rw [Finset.mul_sum, show (∑ x : Fin 5, (d : ℝ) * ((V x a : ℝ) * y x)) =
          ∑ j : Fin 5, (∑ k : Fin 5, (lam k : ℝ) * (V j (g k) : ℝ)) * y j from
          Finset.sum_congr rfl fun j _ ↦ by
            have hj := congrFun hlam j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col5] at hj
            rw [← mul_assoc]; congr 1; exact_mod_cast hj.symm]
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hy_gk, mul_neg_one, Finset.sum_neg_distrib]
      have hd_ltR : (d : ℝ) < ∑ k : Fin 5, (lam k : ℝ) := by exact_mod_cast hd_lt
      nlinarith
  have hQ_sub : primalPolytopeOfMatrix Q ⊆ dualPolar Δ := by
    rw [primalPolytopeOfMatrix_def, latticePolytope_def]
    refine convexHull_min ?_ (convex_dualPolar Δ)
    rintro _ ⟨v, hv, rfl⟩; obtain ⟨b, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    rw [hpol_eq, TauCeti.mem_polyhedron]; intro a
    simpa [evalDotLin_apply, stdIncl_apply, col5, columnVec_apply] using
      (neg_one_le_dot5_iff (v := col5 V a) (w := col5 Q b)).mpr (hpair a b)
  have hpol_sub : dualPolar Δ ⊆ primalPolytopeOfMatrix Q := by
    have hb := isBounded_of_zero_mem_interior_primalPolar
      (interior_mono (subset_primalPolar_dualPolar Δ) h0Δ)
    have heq := closure_convexHull_extremePoints
      (Metric.isCompact_of_isClosed_isBounded (isClosed_dualPolar Δ) hb) (convex_dualPolar Δ)
    have hfin : ((dualPolar Δ).extremePoints ℝ).Finite :=
      ((columnFinset Q).finite_toSet.image (stdIncl 5)).subset hext_sub
    rw [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at heq
    rw [← heq, primalPolytopeOfMatrix_def, latticePolytope_def]; exact convexHull_mono hext_sub
  have hpol_exact := Subset.antisymm hpol_sub hQ_sub
  refine ⟨⟨isLatticePolytope_polytopeOfMatrix V, h0Δ, ?_⟩, hpol_exact, hext_sub⟩
  rw [hpol_exact, primalPolytopeOfMatrix_def]; exact isLatticePolytope_latticePolytope _ _

/-! ### 4. Computable 2×2–5×5 Determinants and Active-Facet Extreme Points -/

/-- Computable `2 × 2` integer determinant. -/
@[expose] def d2T (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1
/-- Computable `3 × 3` integer determinant via first-row Laplace expansion. -/
@[expose] def d3T (a b c : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * d2T b.2 c.2 - a.2.1 * d2T (b.1, b.2.2) (c.1, c.2.2) +
    a.2.2 * d2T (b.1, b.2.1) (c.1, c.2.1)
/-- Computable `4 × 4` integer determinant via first-row Laplace expansion. -/
@[expose] def d4T (a b c d : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  a.1 * d3T b.2 c.2 d.2 - a.2.1 * d3T (b.1, b.2.2) (c.1, c.2.2) (d.1, d.2.2) +
    a.2.2.1 * d3T (b.1, b.2.1, b.2.2.2) (c.1, c.2.1, c.2.2.2) (d.1, d.2.1, d.2.2.2) -
    a.2.2.2 * d3T (b.1, b.2.1, b.2.2.1) (c.1, c.2.1, c.2.2.1) (d.1, d.2.1, d.2.2.1)
/-- Computable `5 × 5` integer determinant via first-row Laplace expansion. -/
@[expose] def d5T (a b c d e : T5) : ℤ :=
  a.1 * d4T b.2 c.2 d.2 e.2 -
    a.2.1 * d4T (b.1, b.2.2) (c.1, c.2.2) (d.1, d.2.2) (e.1, e.2.2) +
    a.2.2.1 * d4T (b.1, b.2.1, b.2.2.2) (c.1, c.2.1, c.2.2.2)
      (d.1, d.2.1, d.2.2.2) (e.1, e.2.1, e.2.2.2) -
    a.2.2.2.1 * d4T (b.1, b.2.1, b.2.2.1, b.2.2.2.2) (c.1, c.2.1, c.2.2.1, c.2.2.2.2)
      (d.1, d.2.1, d.2.2.1, d.2.2.2.2) (e.1, e.2.1, e.2.2.1, e.2.2.2.2) +
    a.2.2.2.2 * d4T (b.1, b.2.1, b.2.2.1, b.2.2.2.1) (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
      (d.1, d.2.1, d.2.2.1, d.2.2.2.1) (e.1, e.2.1, e.2.2.1, e.2.2.2.1)
/-- Agreement of `d2T` with `Matrix.det` for `2 × 2` integer matrices. -/
theorem d2T_eq_det (A : Matrix (Fin 2) (Fin 2) ℤ) :
    d2T (A 0 0, A 0 1) (A 1 0, A 1 1) = A.det := by rw [Matrix.det_fin_two]; rfl
/-- Agreement of `d3T` with `Matrix.det` for `3 × 3` integer matrices. -/
theorem d3T_eq_det (A : Matrix (Fin 3) (Fin 3) ℤ) :
    d3T (A 0 0, A 0 1, A 0 2) (A 1 0, A 1 1, A 1 2) (A 2 0, A 2 1, A 2 2) = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  have s0 := d2T_eq_det (A.submatrix Fin.succ (Fin.succAbove 0))
  have s1 := d2T_eq_det (A.submatrix Fin.succ (Fin.succAbove 1))
  have s2 := d2T_eq_det (A.submatrix Fin.succ (Fin.succAbove 2))
  simp only [Matrix.submatrix_apply] at s0 s1 s2
  change d2T (A 1 1, A 1 2) (A 2 1, A 2 2) = _ at s0
  change d2T (A 1 0, A 1 2) (A 2 0, A 2 2) = _ at s1
  change d2T (A 1 0, A 1 1) (A 2 0, A 2 1) = _ at s2
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, ← s0, ← s1, ← s2]; dsimp [d3T]; ring
/-- Agreement of `d4T` with `Matrix.det` for `4 × 4` integer matrices. -/
theorem d4T_eq_det (A : Matrix (Fin 4) (Fin 4) ℤ) :
    d4T (A 0 0, A 0 1, A 0 2, A 0 3) (A 1 0, A 1 1, A 1 2, A 1 3)
      (A 2 0, A 2 1, A 2 2, A 2 3) (A 3 0, A 3 1, A 3 2, A 3 3) = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have s0 := d3T_eq_det (A.submatrix Fin.succ (Fin.succAbove 0))
  have s1 := d3T_eq_det (A.submatrix Fin.succ (Fin.succAbove 1))
  have s2 := d3T_eq_det (A.submatrix Fin.succ (Fin.succAbove 2))
  have s3 := d3T_eq_det (A.submatrix Fin.succ (Fin.succAbove 3))
  simp only [Matrix.submatrix_apply] at s0 s1 s2 s3
  change d3T (A 1 1, A 1 2, A 1 3) (A 2 1, A 2 2, A 2 3) (A 3 1, A 3 2, A 3 3) = _ at s0
  change d3T (A 1 0, A 1 2, A 1 3) (A 2 0, A 2 2, A 2 3) (A 3 0, A 3 2, A 3 3) = _ at s1
  change d3T (A 1 0, A 1 1, A 1 3) (A 2 0, A 2 1, A 2 3) (A 3 0, A 3 1, A 3 3) = _ at s2
  change d3T (A 1 0, A 1 1, A 1 2) (A 2 0, A 2 1, A 2 2) (A 3 0, A 3 1, A 3 2) = _ at s3
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two, Even.neg_pow, one_pow, (by decide : ((-1 : ℤ) ^ (3 : Fin 4).1) = -1),
    ← s0, ← s1, ← s2, ← s3]; dsimp [d4T]; ring
/-- Agreement of `d5T` with `Matrix.det` for `5 × 5` integer matrices. -/
theorem d5T_eq_det (A : Matrix (Fin 5) (Fin 5) ℤ) :
    d5T (toT5 (A 0)) (toT5 (A 1)) (toT5 (A 2)) (toT5 (A 3)) (toT5 (A 4)) = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have s0 := d4T_eq_det (A.submatrix Fin.succ (Fin.succAbove 0))
  have s1 := d4T_eq_det (A.submatrix Fin.succ (Fin.succAbove 1))
  have s2 := d4T_eq_det (A.submatrix Fin.succ (Fin.succAbove 2))
  have s3 := d4T_eq_det (A.submatrix Fin.succ (Fin.succAbove 3))
  have s4 := d4T_eq_det (A.submatrix Fin.succ (Fin.succAbove 4))
  simp only [Matrix.submatrix_apply] at s0 s1 s2 s3 s4
  change d4T (A 1 1, A 1 2, A 1 3, A 1 4) (A 2 1, A 2 2, A 2 3, A 2 4)
    (A 3 1, A 3 2, A 3 3, A 3 4) (A 4 1, A 4 2, A 4 3, A 4 4) = _ at s0
  change d4T (A 1 0, A 1 2, A 1 3, A 1 4) (A 2 0, A 2 2, A 2 3, A 2 4)
    (A 3 0, A 3 2, A 3 3, A 3 4) (A 4 0, A 4 2, A 4 3, A 4 4) = _ at s1
  change d4T (A 1 0, A 1 1, A 1 3, A 1 4) (A 2 0, A 2 1, A 2 3, A 2 4)
    (A 3 0, A 3 1, A 3 3, A 3 4) (A 4 0, A 4 1, A 4 3, A 4 4) = _ at s2
  change d4T (A 1 0, A 1 1, A 1 2, A 1 4) (A 2 0, A 2 1, A 2 2, A 2 4)
    (A 3 0, A 3 1, A 3 2, A 3 4) (A 4 0, A 4 1, A 4 2, A 4 4) = _ at s3
  change d4T (A 1 0, A 1 1, A 1 2, A 1 3) (A 2 0, A 2 1, A 2 2, A 2 3)
    (A 3 0, A 3 1, A 3 2, A 3 3) (A 4 0, A 4 1, A 4 2, A 4 3) = _ at s4
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two, Even.neg_pow, one_pow, (by decide : ((-1 : ℤ) ^ (3 : Fin 5).1) = -1),
    (by decide : ((-1 : ℤ) ^ (4 : Fin 5).1) = 1), ← s0, ← s1, ← s2, ← s3, ← s4]
  dsimp [d5T, toT5]; ring

/-- Certifies `stdIncl 5 v` is an extreme point from 5 linearly independent active facets. -/
theorem extremePoint_of_active_det5 {r : ℕ}
    (Q : Matrix (Fin 5) (Fin r) ℤ) (v : Fin 5 → ℤ)
    (hmem : ∀ b : Fin r, -1 ≤ dot5 (col5 Q b) v)
    (comb : Fin 5 → Fin r) (hact : ∀ k : Fin 5, dot5 (col5 Q (comb k)) v = -1)
    (hdet : (Matrix.of fun k j ↦ Q j (comb k)).det ≠ 0) :
    stdIncl 5 v ∈ (TauCeti.polyhedron (evalDotLin Q) (fun _ ↦ -1)).extremePoints ℝ := by
  rw [TauCeti.mem_extremePoints_polyhedron_iff]
  refine ⟨TauCeti.mem_polyhedron.mpr fun b ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [evalDotLin_apply, stdIncl_apply, col5] using
      (neg_one_le_dot5_iff (v := col5 Q b) (w := v)).mpr (hmem b)
  · let A : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun k j ↦ Q j (comb k)
    let AR : Matrix (Fin 5) (Fin 5) ℝ := A.map Int.cast
    have hdetR : AR.det ≠ 0 := by
      have hd : AR.det = (A.det : ℝ) := by
        simpa [AR] using (RingHom.map_det (Int.castRingHom ℝ) A).symm
      rw [hd]; exact_mod_cast hdet
    have hmul0 : AR.mulVec w = 0 := by
      ext k
      have hk : comb k ∈ TauCeti.activeSet (evalDotLin Q) (fun _ ↦ -1) (stdIncl 5 v) := by
        rw [TauCeti.mem_activeSet, evalDotLin_apply]
        have h1 : ((dot5 (col5 Q (comb k)) v : ℤ) : ℝ) = -1 := by exact_mod_cast hact k
        rw [dot5_eq_sum] at h1; push_cast at h1; simpa [stdIncl_apply, col5] using h1
      simpa [AR, A, Matrix.mulVec, dotProduct, evalDotLin_apply] using hw (comb k) hk
    have hdw :=
      congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.mulVec w) (Matrix.adjugate_mul AR)
    rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hdw
    exact (smul_eq_zero.mp hdw.symm).resolve_left hdetR

end Papers.arxiv_2306_06159

end
