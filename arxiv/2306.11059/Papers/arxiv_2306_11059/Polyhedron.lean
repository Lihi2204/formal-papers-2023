module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.LowerBound
public import Papers.arxiv_2306_11059.UpperBound
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import PaperLib.Geometry.Metric.GromovHausdorff.InducedLength
public import PaperLib.Topology.Homotopy.SectionalCategory
public import PaperLib.AlgebraicTopology.Cohomology.Nilpotency
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Sphere.Puncture

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.ContinuousOn

/-!
# Regular Tetrahedron Surface in $\mathbb{R}^3$, $\sqrt{2}$-Similarity, and $\mathrm{TC}$

Constructs the boundary surface `regularTetrahedronSurface` of
`EuclideanGeometry.regularTetrahedron` equipped with its intrinsic induced length metric
`RegularTetrahedronSurface`, proves the exact $\sqrt{2}$-similarity
`tetraOrbifoldEquivSurface : TetraOrbifold ≃ RegularTetrahedronSurface` via the period-$4$
triangle wave `triWave4` and piecewise-affine map `tetraSurfaceLift`, constructs the radial
homeomorphism `RegularTetrahedronSurface ≃ₜ S²`, and proves
$\mathrm{TC}(T) = \mathrm{TC}(S^2) = 2$.

## Source correspondence

- `arXiv:2306.11059v1`, Section 1 (Introduction, `main.tex`).

## Formalization Notes

None.
-/

public section

open CategoryTheory Filter Limits Metric MonoidalCategory MulAction PaperLib Set Topology
open EuclideanGeometry (regularTetrahedron regularTetrahedronVertices)
open GromovHausdorff (WithInducedLength inducedLengthEDist)
open scoped unitInterval

namespace Papers.arxiv_2306_11059

private theorem vec2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption
private theorem vec3_mk_eq {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] := by subst ha hb hc; rfl
private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'

/-! ### Canonical 3D regular tetrahedron surface and face linear forms -/

/-- The surface of the canonical regular tetrahedron in $\mathbb{R}^3$, defined as the union of
the four triangular facets `faceSet ({k}ᶜ)` of `EuclideanGeometry.regularTetrahedron`. -/
noncomputable def regularTetrahedronSurface : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ k : Fin 4, regularTetrahedron.faceSet ({k}ᶜ)

/-- Definitional unfolding of `regularTetrahedronSurface`. -/
theorem regularTetrahedronSurface_def :
    regularTetrahedronSurface = ⋃ k : Fin 4, regularTetrahedron.faceSet ({k}ᶜ) := by
  rw [regularTetrahedronSurface]

/-- Membership characterization for `regularTetrahedronSurface`. -/
theorem mem_regularTetrahedronSurface_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ regularTetrahedronSurface ↔ ∃ k : Fin 4, x ∈ regularTetrahedron.faceSet ({k}ᶜ) := by
  rw [regularTetrahedronSurface_def, Set.mem_iUnion]

/-- The surface of the canonical regular tetrahedron equipped with its intrinsic induced length
metric. -/
abbrev RegularTetrahedronSurface := WithInducedLength regularTetrahedronSurface

private def tetraForm (k : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => x 0 + x 1 + x 2 | 1 => x 0 - x 1 - x 2
  | 2 => -x 0 + x 1 - x 2 | 3 => -x 0 - x 1 + x 2

private theorem tetraForm_smul (k : Fin 4) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tetraForm k (c • x) = c * tetraForm k x := by fin_cases k <;> simp [tetraForm] <;> ring

private theorem tetraForm_sum_eq_zero (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, tetraForm k x = 0 := by rw [Fin.sum_univ_four]; simp [tetraForm]; ring

private theorem tetraForm_linearCombination (w : Fin 4 → ℝ) (j : Fin 4) :
    tetraForm j (∑ k : Fin 4, w k • regularTetrahedronVertices k) =
      4 * w j - ∑ k : Fin 4, w k := by
  fin_cases j <;> rw [Fin.sum_univ_four, Fin.sum_univ_four] <;> simp [tetraForm] <;> ring

private theorem sum_tetraForm_weights_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 4, ((tetraForm k x + 1) / 4) • regularTetrahedronVertices k = x := by
  ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [tetraForm] <;> ring

private theorem mem_faceSet_compl_iff (k : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ regularTetrahedron.faceSet ({k}ᶜ) ↔
      (∀ j : Fin 4, -1 ≤ tetraForm j x) ∧ tetraForm k x = -1 := by
  rw [← regularTetrahedron.faceOpposite_closedSimplex k, Affine.Simplex.mem_closedSimplex_iff]
  constructor
  · rintro ⟨α, hα0, hα1, rfl⟩
    let α' : Fin 3 → ℝ := fun i ↦ α i; let w : Fin 4 → ℝ := k.insertNth (0 : ℝ) α'
    have hwk : w k = 0 := by dsimp [w]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) k 0 α'
    have hw_sum : ∑ j : Fin 4, w j = 1 := by
      rw [Fin.sum_univ_succAbove w k, hwk, zero_add]
      simpa [w, α', Fin.insertNth_apply_succAbove] using hα1
    have hx_eq : ∑ i : Fin (3 - 1 + 1), α i • (regularTetrahedron.faceOpposite k).points i =
        ∑ j : Fin 4, w j • regularTetrahedronVertices j := by
      rw [Fin.sum_univ_succAbove (fun j ↦ w j • regularTetrahedronVertices j) k, hwk, zero_smul,
        zero_add]
      change ∑ i : Fin 3, α' i • (regularTetrahedron.faceOpposite k).points i = _
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [w, α', Fin.insertNth_apply_succAbove,
          Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rw [hx_eq]; refine ⟨fun j ↦ ?_, by rw [tetraForm_linearCombination w k, hw_sum, hwk]; ring⟩
    rw [tetraForm_linearCombination w j, hw_sum]
    rcases eq_or_ne j k with rfl | hne
    · linarith
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      have := hα0 i; have hw : w (k.succAbove i) = α i := by
        simp [w, α', Fin.insertNth_apply_succAbove]
      linarith
  · rintro ⟨hge, hkeq⟩
    let w : Fin 4 → ℝ := fun j ↦ (tetraForm j x + 1) / 4
    have hwk : w k = 0 := by simp [w, hkeq]
    have hw_sum : ∑ j : Fin 4, w j = 1 := by
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, tetraForm_sum_eq_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    refine ⟨fun i ↦ w (k.succAbove i),
      fun i ↦ div_nonneg (by linarith [hge (k.succAbove i)]) (by norm_num), ?_, ?_⟩
    · have h := Fin.sum_univ_succAbove w k; rw [hwk, zero_add] at h; exact h.symm.trans hw_sum
    · have h := Fin.sum_univ_succAbove (fun j ↦ w j • regularTetrahedronVertices j) k
      simp_rw [hwk, zero_smul, zero_add] at h
      simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
        h.symm.trans (sum_tetraForm_weights_eq x)

private def tetraMinForm (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (tetraForm 0 x) (min (tetraForm 1 x) (min (tetraForm 2 x) (tetraForm 3 x)))

private theorem tetraMinForm_le (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    tetraMinForm x ≤ tetraForm j x := by
  fin_cases j <;> dsimp only [tetraMinForm]
  exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)]

private theorem mem_regularTetrahedronSurface_iff_tetraMinForm (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ regularTetrahedronSurface ↔ tetraMinForm x = -1 := by
  rw [mem_regularTetrahedronSurface_iff]; simp_rw [mem_faceSet_compl_iff]
  refine ⟨fun ⟨k, hj, hk⟩ ↦ le_antisymm ((tetraMinForm_le x k).trans_eq hk)
    (le_min (hj 0) (le_min (hj 1) (le_min (hj 2) (hj 3)))), fun h ↦ ?_⟩
  have hlt : ∃ k : Fin 4, tetraForm k x = tetraMinForm x := by
    by_contra! hne; have hl := fun j ↦ lt_of_le_of_ne (tetraMinForm_le x j) (hne j).symm
    exact lt_irrefl _ (lt_min (hl 0) (lt_min (hl 1) (lt_min (hl 2) (hl 3))))
  obtain ⟨k, hk⟩ := hlt; exact ⟨k, fun j ↦ h.symm.trans_le (tetraMinForm_le x j), hk.trans h⟩

private theorem tetraMinForm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin 3)) :
    tetraMinForm (c • x) = c * tetraMinForm x := by
  simp only [tetraMinForm, tetraForm_smul, mul_min_of_nonneg _ _ hc]

private theorem tetraMinForm_lt_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    tetraMinForm x < 0 := by
  by_contra! h0
  have hge := fun j ↦ h0.trans (tetraMinForm_le x j)
  have hsum := tetraForm_sum_eq_zero x; rw [Fin.sum_univ_four] at hsum
  have h00 := hge 0; have h01 := hge 1; have h02 := hge 2; have h03 := hge 3
  simp only [tetraForm] at h00 h01 h02 h03 hsum
  exact hx (by ext i; fin_cases i <;> simp <;> linarith)

/-! ### Period-$4$ triangle wave `triWave4` -/

/-- The period-$4$, $1$-Lipschitz triangle wave `t ↦ 1 - |t - 4 * round (t / 4)|`. -/
noncomputable def triWave4 (t : ℝ) : ℝ := 1 - |t - 4 * (round (t / 4) : ℝ)|

/-- Definitional unfolding of `triWave4`. -/
theorem triWave4_def (t : ℝ) : triWave4 t = 1 - |t - 4 * (round (t / 4) : ℝ)| := by rw [triWave4]

private theorem abs_sub_four_round_le (t : ℝ) (z : ℤ) :
    |t - 4 * (round (t / 4) : ℝ)| ≤ |t - 4 * (z : ℝ)| := by
  have h := mul_le_mul_of_nonneg_left (round_le (t / 4) z) (by norm_num : (0 : ℝ) ≤ 4)
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, ← abs_mul] at h
  simpa [mul_sub, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

/-- `triWave4` satisfies `|triWave4 s - triWave4 t| ≤ |s - t|` everywhere on `ℝ`. -/
theorem triWave4_abs_sub_le (s t : ℝ) : |triWave4 s - triWave4 t| ≤ |s - t| := by
  have hle (a b : ℝ) :
      |a - 4 * (round (a / 4) : ℝ)| - |b - 4 * (round (b / 4) : ℝ)| ≤ |a - b| := by
    have h1 := abs_sub_four_round_le a (round (b / 4))
    have h2 : |a - 4 * (round (b / 4) : ℝ)| ≤ |a - b| + |b - 4 * (round (b / 4) : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - 4 * (round (b / 4) : ℝ))
    linarith
  rw [triWave4_def, triWave4_def, show (1 - |s - 4 * (round (s / 4) : ℝ)|) -
      (1 - |t - 4 * (round (t / 4) : ℝ)|) =
      |t - 4 * (round (t / 4) : ℝ)| - |s - 4 * (round (s / 4) : ℝ)| by ring]
  exact abs_le.mpr ⟨by linarith [hle s t], by rw [abs_sub_comm s t]; exact hle t s⟩

/-- `triWave4` is `1`-Lipschitz. -/
theorem lipschitzWith_triWave4 : LipschitzWith 1 triWave4 :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by simpa [Real.dist_eq] using triWave4_abs_sub_le s t

/-- `triWave4` is continuous. -/
theorem continuous_triWave4 : Continuous triWave4 := lipschitzWith_triWave4.continuous

/-- `triWave4` is periodic with period `4`. -/
theorem triWave4_add_four_mul (t : ℝ) (k : ℤ) : triWave4 (t + 4 * (k : ℝ)) = triWave4 t := by
  rw [triWave4_def, triWave4_def]; refine congrArg (1 - ·) (le_antisymm ?_ ?_)
  · exact (abs_sub_four_round_le _ (round (t / 4) + k)).trans_eq (by congr 1; push_cast; ring)
  · exact (abs_sub_four_round_le _ (round ((t + 4 * k) / 4) - k)).trans_eq
      (by congr 1; push_cast; ring)

/-- `triWave4` is an even function. -/
theorem triWave4_neg (t : ℝ) : triWave4 (-t) = triWave4 t := by
  rw [triWave4_def, triWave4_def]; refine congrArg (1 - ·) (le_antisymm ?_ ?_)
  · exact (abs_sub_four_round_le (-t) (-round (t / 4))).trans_eq (by
      push_cast; rw [show -t - 4 * -(round (t / 4) : ℝ) =
        -(t - 4 * (round (t / 4) : ℝ)) by ring, abs_neg])
  · exact (abs_sub_four_round_le t (-round (-t / 4))).trans_eq (by
      push_cast; rw [show t - 4 * -(round (-t / 4) : ℝ) =
        -(-t - 4 * (round (-t / 4) : ℝ)) by ring, abs_neg])

private theorem triWave4_neg_add_four_mul (t : ℝ) (k : ℤ) :
    triWave4 (-t + 4 * (k : ℝ)) = triWave4 t := by rw [triWave4_add_four_mul, triWave4_neg]

/-- On `[-2, 2]`, `triWave4 t = 1 - |t|`. -/
theorem triWave4_eq_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) : triWave4 t = 1 - |t| := by
  rw [triWave4_def]; refine congrArg (1 - ·) (le_antisymm (by simpa using abs_sub_four_round_le t 0)
    (by by_cases hr : round (t / 4) = 0
        · simp [hr]
        · have hza : (1 : ℝ) ≤ |(round (t / 4) : ℝ)| := by exact_mod_cast Int.one_le_abs hr
          have hsub := abs_sub_abs_le_abs_sub (4 * (round (t / 4) : ℝ)) t
          rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsub; linarith))

private theorem tw_neg2 {a : ℝ} (h1 : -2 ≤ a) (h2 : a ≤ 0) : triWave4 a = 1 + a := by
  rw [triWave4_eq_of_abs_le_two (abs_le.mpr ⟨h1, by linarith⟩), abs_of_nonpos h2]; ring
private theorem tw_pos2 {a : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ 2) : triWave4 a = 1 - a := by
  rw [triWave4_eq_of_abs_le_two (abs_le.mpr ⟨by linarith, h2⟩), abs_of_nonneg h1]
private theorem tw_neg4 {a : ℝ} (h1 : -4 ≤ a) (h2 : a ≤ -2) : triWave4 a = -3 - a := by
  rw [← triWave4_add_four_mul a 1, tw_pos2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast; ring

/-! ### Planar realization `tetraSurfaceLift`, face triangles, and per-face inverses -/

/-- Explicit piecewise-affine $\sqrt{2}$-similarity lift from $\mathbb{R}^2$ onto
`regularTetrahedronSurface`. -/
noncomputable def tetraSurfaceLift (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[triWave4 (-z 0 + z 1 / Real.sqrt 3 - 1),
    triWave4 (z 0 + z 1 / Real.sqrt 3 - 1),
    triWave4 (2 * z 1 / Real.sqrt 3 - 2)]

/-- Definitional unfolding of `tetraSurfaceLift`. -/
theorem tetraSurfaceLift_def (z : EuclideanSpace ℝ (Fin 2)) :
    tetraSurfaceLift z = !₂[triWave4 (-z 0 + z 1 / Real.sqrt 3 - 1),
      triWave4 (z 0 + z 1 / Real.sqrt 3 - 1), triWave4 (2 * z 1 / Real.sqrt 3 - 2)] := by
  rw [tetraSurfaceLift]

/-- Continuity of `tetraSurfaceLift`. -/
theorem continuous_tetraSurfaceLift : Continuous tetraSurfaceLift :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_triWave4.comp (by fun_prop))

/-- `tetraSurfaceLift` is invariant under the action of `TetraGroup`. -/
@[simp]
theorem tetraSurfaceLift_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    tetraSurfaceLift (g • z) = tetraSurfaceLift z := by
  rw [tetraSurfaceLift_def, tetraSurfaceLift_def]
  cases hrot : g.rot <;>
    simp only [smul_def, hrot, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply,
      tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, vec2_zero, vec2_one] <;>
    apply vec3_mk_eq
  · rw [show -(z 0 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ))) + (z 1 + 2 * (g.q : ℝ) * Real.sqrt 3) /
        Real.sqrt 3 - 1 = (-z 0 + z 1 / Real.sqrt 3 - 1) + 4 * ((-g.p : ℤ) : ℝ) by
      field_simp [sqrt3_ne_zero]; push_cast; ring, triWave4_add_four_mul]
  · rw [show (z 0 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ))) + (z 1 + 2 * (g.q : ℝ) * Real.sqrt 3) /
        Real.sqrt 3 - 1 = (z 0 + z 1 / Real.sqrt 3 - 1) + 4 * ((g.p + g.q : ℤ) : ℝ) by
      field_simp [sqrt3_ne_zero]; push_cast; ring, triWave4_add_four_mul]
  · rw [show 2 * (z 1 + 2 * (g.q : ℝ) * Real.sqrt 3) / Real.sqrt 3 - 2 =
        (2 * z 1 / Real.sqrt 3 - 2) + 4 * (g.q : ℝ) by field_simp [sqrt3_ne_zero]; ring,
      triWave4_add_four_mul]
  · rw [show -(2 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ)) - z 0) +
        (0 + 2 * (g.q : ℝ) * Real.sqrt 3 - z 1) / Real.sqrt 3 - 1 =
        -(-z 0 + z 1 / Real.sqrt 3 - 1) + 4 * ((-g.p - 1 : ℤ) : ℝ) by
      field_simp [sqrt3_ne_zero]; push_cast; ring, triWave4_neg_add_four_mul]
  · rw [show (2 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ)) - z 0) +
        (0 + 2 * (g.q : ℝ) * Real.sqrt 3 - z 1) / Real.sqrt 3 - 1 =
        -(z 0 + z 1 / Real.sqrt 3 - 1) + 4 * ((g.p + g.q : ℤ) : ℝ) by
      field_simp [sqrt3_ne_zero]; push_cast; ring, triWave4_neg_add_four_mul]
  · rw [show 2 * (0 + 2 * (g.q : ℝ) * Real.sqrt 3 - z 1) / Real.sqrt 3 - 2 =
        -(2 * z 1 / Real.sqrt 3 - 2) + 4 * ((g.q - 1 : ℤ) : ℝ) by
      field_simp [sqrt3_ne_zero]; push_cast; ring, triWave4_neg_add_four_mul]

/-- `tetraSurfaceLift` sends `ptA` to `regularTetrahedronVertices 0`. -/
@[simp] theorem tetraSurfaceLift_ptA :
    tetraSurfaceLift ptA = regularTetrahedronVertices 0 := by
  ext i; fin_cases i <;> simp [tetraSurfaceLift_def, ptA_def] <;>
    norm_num [triWave4_eq_of_abs_le_two]

/-- `tetraSurfaceLift` sends `ptB` to `regularTetrahedronVertices 1`. -/
@[simp] theorem tetraSurfaceLift_ptB :
    tetraSurfaceLift ptB = regularTetrahedronVertices 1 := by
  ext i; fin_cases i <;> simp [tetraSurfaceLift_def, ptB_def] <;>
    norm_num [triWave4_eq_of_abs_le_two]

/-- `tetraSurfaceLift` sends `ptC` to `regularTetrahedronVertices 2`. -/
@[simp] theorem tetraSurfaceLift_ptC :
    tetraSurfaceLift ptC = regularTetrahedronVertices 2 := by
  ext i; fin_cases i <;> simp [tetraSurfaceLift_def, ptC_def] <;>
    norm_num [triWave4_eq_of_abs_le_two]

/-- `tetraSurfaceLift` sends `ptD` to `regularTetrahedronVertices 3`. -/
@[simp] theorem tetraSurfaceLift_ptD :
    tetraSurfaceLift ptD = regularTetrahedronVertices 3 := by
  ext i; fin_cases i
  · simp [tetraSurfaceLift_def, ptD_def, neg_div]
    norm_num [triWave4_eq_of_abs_le_two]
  · simp [tetraSurfaceLift_def, ptD_def, neg_div]
    norm_num [triWave4_eq_of_abs_le_two]
  · simp only [Fin.reduceFinMk, Fin.isValue, EuclideanGeometry.regularTetrahedronVertices_three,
      Matrix.cons_val, tetraSurfaceLift_def, ptD_def, neg_div, vec2_one, PiLp.toLp_apply,
      mul_neg, div_self sqrt3_ne_zero]
    rw [tw_neg4 (by norm_num) (by norm_num)]; norm_num

/-- Closed lower triangle `bcd` in `inBigTriangle`, corresponding to face `0` opposite `ptA`. -/
def inFaceBCD (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  -Real.sqrt 3 ≤ z 1 ∧ z 1 ≤ 0 ∧ |z 0| ≤ 1 + z 1 / Real.sqrt 3

/-- Definitional unfolding of `inFaceBCD`. -/
theorem inFaceBCD_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inFaceBCD z ↔ -Real.sqrt 3 ≤ z 1 ∧ z 1 ≤ 0 ∧ |z 0| ≤ 1 + z 1 / Real.sqrt 3 := by
  rw [inFaceBCD]

/-- Closed right triangle `acd_+` in `inBigTriangle`, corresponding to face `1` opposite `ptB`. -/
def inFaceACD (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ 1 - z 1 / Real.sqrt 3 ≤ z 0 ∧ z 0 ≤ 1 + z 1 / Real.sqrt 3

/-- Definitional unfolding of `inFaceACD`. -/
theorem inFaceACD_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inFaceACD z ↔
      0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ 1 - z 1 / Real.sqrt 3 ≤ z 0 ∧ z 0 ≤ 1 + z 1 / Real.sqrt 3 := by
  rw [inFaceACD]

/-- Closed left triangle `abd_-` in `inBigTriangle`, corresponding to face `2` opposite `ptC`. -/
def inFaceABD (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ -(1 + z 1 / Real.sqrt 3) ≤ z 0 ∧ z 0 ≤ z 1 / Real.sqrt 3 - 1

/-- Definitional unfolding of `inFaceABD`. -/
theorem inFaceABD_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inFaceABD z ↔ 0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧
      -(1 + z 1 / Real.sqrt 3) ≤ z 0 ∧ z 0 ≤ z 1 / Real.sqrt 3 - 1 := by
  rw [inFaceABD]

private def InTri (k : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  match k with | 0 => inFaceBCD z | 1 => inFaceACD z | 2 => inFaceABD z | 3 => inFaceABC z

private theorem y_bounds_of_le_sqrt3 {y : ℝ} (hlo : -Real.sqrt 3 ≤ y) (hhi : y ≤ Real.sqrt 3) :
    -1 ≤ y / Real.sqrt 3 ∧ y / Real.sqrt 3 ≤ 1 :=
  ⟨(le_div_iff₀ sqrt3_pos).mpr (by linarith), (div_le_iff₀ sqrt3_pos).mpr (by linarith)⟩

private theorem inBigTriangle_iff_exists_inTri {z : EuclideanSpace ℝ (Fin 2)} :
    inBigTriangle z ↔ ∃ k : Fin 4, InTri k z := by
  rw [inBigTriangle_iff]; constructor
  · rintro ⟨hy_lo, hy_hi, hx_abs⟩; by_cases hy0 : z 1 ≤ 0
    · exact ⟨0, (inFaceBCD_iff z).mpr ⟨hy_lo, hy0, hx_abs⟩⟩
    · push Not at hy0; by_cases hface : |z 0| ≤ 1 - z 1 / Real.sqrt 3
      · exact ⟨3, (inFaceABC_iff z).mpr ⟨hy0.le, hy_hi, hface⟩⟩
      · push Not at hface; rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
        rcases le_or_gt 0 (z 0) with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hface
          exact ⟨1, (inFaceACD_iff z).mpr ⟨hy0.le, hy_hi, hface.le, hx_hi⟩⟩
        · rw [abs_of_neg hx0] at hface
          exact ⟨2, (inFaceABD_iff z).mpr ⟨hy0.le, hy_hi, hx_lo, by linarith⟩⟩
  · rintro ⟨k, hk⟩; fin_cases k
    · rcases (inFaceBCD_iff z).mp hk with ⟨h1, h2, h3⟩; exact ⟨h1, h2.trans sqrt3_pos.le, h3⟩
    · rcases (inFaceACD_iff z).mp hk with ⟨_, h2, _, h4⟩
      have := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) h2).1
      exact ⟨by linarith [sqrt3_pos], h2, abs_le.mpr ⟨by linarith, h4⟩⟩
    · rcases (inFaceABD_iff z).mp hk with ⟨_, h2, h3, _⟩
      have := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) h2).1
      exact ⟨by linarith [sqrt3_pos], h2, abs_le.mpr ⟨h3, by linarith⟩⟩
    · exact (inBigTriangle_iff z).mp (inFaceABC_inBigTriangle hk)

private theorem tetraSurfaceLift_eq_on_inTri_zero {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inFaceBCD z) :
    tetraSurfaceLift z = !₂[-z 0 + z 1 / Real.sqrt 3, z 0 + z 1 / Real.sqrt 3,
      -2 * (z 1 / Real.sqrt 3) - 1] := by
  rcases (inFaceBCD_iff z).mp hz with ⟨hy_lo, hy0, hx_abs⟩; rcases abs_le.mp hx_abs with ⟨_, _⟩
  have hlo := (y_bounds_of_le_sqrt3 hy_lo (hy0.trans sqrt3_pos.le)).1
  have hhi : z 1 / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy0 sqrt3_pos.le
  have hy2 : 2 * z 1 / Real.sqrt 3 = 2 * (z 1 / Real.sqrt 3) := mul_div_assoc 2 _ _
  rw [tetraSurfaceLift_def]; exact vec3_mk_eq (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg4 (by rw [hy2]; linarith) (by rw [hy2]; linarith), hy2]; ring)

private theorem tetraSurfaceLift_eq_on_inTri_one {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inFaceACD z) :
    tetraSurfaceLift z = !₂[-z 0 + z 1 / Real.sqrt 3, -z 0 - z 1 / Real.sqrt 3 + 2,
      2 * (z 1 / Real.sqrt 3) - 1] := by
  rcases (inFaceACD_iff z).mp hz with ⟨hy0, hy_hi, _, _⟩
  have hlo : 0 ≤ z 1 / Real.sqrt 3 := div_nonneg hy0 sqrt3_pos.le
  have hhi := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) hy_hi).2
  have hy2 : 2 * z 1 / Real.sqrt 3 = 2 * (z 1 / Real.sqrt 3) := mul_div_assoc 2 _ _
  rw [tetraSurfaceLift_def]; exact vec3_mk_eq (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_pos2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by rw [hy2]; linarith) (by rw [hy2]; linarith), hy2]; ring)

private theorem tetraSurfaceLift_eq_on_inTri_two {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inFaceABD z) :
    tetraSurfaceLift z = !₂[z 0 - z 1 / Real.sqrt 3 + 2, z 0 + z 1 / Real.sqrt 3,
      2 * (z 1 / Real.sqrt 3) - 1] := by
  rcases (inFaceABD_iff z).mp hz with ⟨hy0, hy_hi, _, _⟩
  have hlo : 0 ≤ z 1 / Real.sqrt 3 := div_nonneg hy0 sqrt3_pos.le
  have hhi := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) hy_hi).2
  have hy2 : 2 * z 1 / Real.sqrt 3 = 2 * (z 1 / Real.sqrt 3) := mul_div_assoc 2 _ _
  rw [tetraSurfaceLift_def]; exact vec3_mk_eq (by rw [tw_pos2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by rw [hy2]; linarith) (by rw [hy2]; linarith), hy2]; ring)

private theorem tetraSurfaceLift_eq_on_inTri_three {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inFaceABC z) :
    tetraSurfaceLift z = !₂[-z 0 + z 1 / Real.sqrt 3, z 0 + z 1 / Real.sqrt 3,
      2 * (z 1 / Real.sqrt 3) - 1] := by
  rcases (inFaceABC_iff z).mp hz with ⟨hy0, hy_hi, hx_abs⟩; rcases abs_le.mp hx_abs with ⟨_, _⟩
  have hlo : 0 ≤ z 1 / Real.sqrt 3 := div_nonneg hy0 sqrt3_pos.le
  have hhi := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) hy_hi).2
  have hy2 : 2 * z 1 / Real.sqrt 3 = 2 * (z 1 / Real.sqrt 3) := mul_div_assoc 2 _ _
  rw [tetraSurfaceLift_def]; exact vec3_mk_eq (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by linarith) (by linarith)]; ring)
    (by rw [tw_neg2 (by rw [hy2]; linarith) (by rw [hy2]; linarith), hy2]; ring)

private theorem tetraSurfaceLift_mem_faceSet_of_inTri {k : Fin 4}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : InTri k z) :
    tetraSurfaceLift z ∈ regularTetrahedron.faceSet ({k}ᶜ) := by
  rw [mem_faceSet_compl_iff]; fin_cases k
  · rw [tetraSurfaceLift_eq_on_inTri_zero hz]; rcases (inFaceBCD_iff z).mp hz with ⟨_, hy0, ha⟩
    rcases abs_le.mp ha with ⟨_, _⟩; have := div_nonpos_of_nonpos_of_nonneg hy0 sqrt3_pos.le
    exact ⟨fun j ↦ by fin_cases j <;> simp [tetraForm] <;> linarith, by simp [tetraForm]; ring⟩
  · rw [tetraSurfaceLift_eq_on_inTri_one hz]; rcases (inFaceACD_iff z).mp hz with ⟨_, hy, _, _⟩
    have := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) hy).2
    exact ⟨fun j ↦ by fin_cases j <;> simp [tetraForm] <;> linarith, by simp [tetraForm]; ring⟩
  · rw [tetraSurfaceLift_eq_on_inTri_two hz]; rcases (inFaceABD_iff z).mp hz with ⟨_, hy, _, _⟩
    have := (y_bounds_of_le_sqrt3 (by linarith [sqrt3_pos]) hy).2
    exact ⟨fun j ↦ by fin_cases j <;> simp [tetraForm] <;> linarith, by simp [tetraForm]; ring⟩
  · rw [tetraSurfaceLift_eq_on_inTri_three hz]; rcases (inFaceABC_iff z).mp hz with ⟨hy0, _, ha⟩
    rcases abs_le.mp ha with ⟨_, _⟩; have := div_nonneg hy0 sqrt3_pos.le
    exact ⟨fun j ↦ by fin_cases j <;> simp [tetraForm] <;> linarith, by simp [tetraForm]; ring⟩

/-- Every point of $\mathbb{R}^2$ maps under `tetraSurfaceLift` into `regularTetrahedronSurface`. -/
theorem tetraSurfaceLift_mem (z : EuclideanSpace ℝ (Fin 2)) :
    tetraSurfaceLift z ∈ regularTetrahedronSurface := by
  obtain ⟨w, hw_big, hw_mk⟩ := exists_inBigTriangle_mk_eq (⟦z⟧ : TetraOrbifold)
  obtain ⟨g, hgz⟩ := Quotient.exact hw_mk
  obtain ⟨k, hk⟩ := inBigTriangle_iff_exists_inTri.mp hw_big
  have hmem : tetraSurfaceLift w ∈ regularTetrahedronSurface :=
    (mem_regularTetrahedronSurface_iff _).mpr ⟨k, tetraSurfaceLift_mem_faceSet_of_inTri hk⟩
  rwa [← hgz, tetraSurfaceLift_smul] at hmem

private theorem dist_sq_eucl3 (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp only [Real.dist_eq, sq_abs]

private theorem two_mul_dist_sq_eucl2 (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    2 * (z₁ 0 - z₂ 0) ^ 2 + 6 * (z₁ 1 / Real.sqrt 3 - z₂ 1 / Real.sqrt 3) ^ 2 =
      (Real.sqrt 2 * dist z₁ z₂) ^ 2 := by
  have hsq3 : (z₁ 1 / Real.sqrt 3 - z₂ 1 / Real.sqrt 3) ^ 2 = (z₁ 1 - z₂ 1) ^ 2 / 3 := by
    rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num)]
  rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]; rw [hsq3]; ring

/-- Global $\sqrt{2}$-Lipschitz bound for `tetraSurfaceLift`. -/
theorem dist_tetraSurfaceLift_le (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) ≤ Real.sqrt 2 * dist z₁ z₂ := by
  have hle (s t : ℝ) : (triWave4 s - triWave4 t) ^ 2 ≤ (s - t) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_abs] using triWave4_abs_sub_le s t)
  have hsq : dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) ^ 2 ≤
      (Real.sqrt 2 * dist z₁ z₂) ^ 2 := calc
    dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) ^ 2
        = (triWave4 (-z₁ 0 + z₁ 1 / Real.sqrt 3 - 1) -
              triWave4 (-z₂ 0 + z₂ 1 / Real.sqrt 3 - 1)) ^ 2 +
            (triWave4 (z₁ 0 + z₁ 1 / Real.sqrt 3 - 1) -
              triWave4 (z₂ 0 + z₂ 1 / Real.sqrt 3 - 1)) ^ 2 +
            (triWave4 (2 * z₁ 1 / Real.sqrt 3 - 2) -
              triWave4 (2 * z₂ 1 / Real.sqrt 3 - 2)) ^ 2 := by
          rw [dist_sq_eucl3, tetraSurfaceLift_def, tetraSurfaceLift_def]; rfl
    _ ≤ ((-z₁ 0 + z₁ 1 / Real.sqrt 3 - 1) - (-z₂ 0 + z₂ 1 / Real.sqrt 3 - 1)) ^ 2 +
          ((z₁ 0 + z₁ 1 / Real.sqrt 3 - 1) - (z₂ 0 + z₂ 1 / Real.sqrt 3 - 1)) ^ 2 +
          ((2 * z₁ 1 / Real.sqrt 3 - 2) - (2 * z₂ 1 / Real.sqrt 3 - 2)) ^ 2 :=
        add_le_add (add_le_add (hle _ _) (hle _ _)) (hle _ _)
    _ = (Real.sqrt 2 * dist z₁ z₂) ^ 2 := by rw [← two_mul_dist_sq_eucl2 z₁ z₂]; ring
  nlinarith [dist_nonneg (x := tetraSurfaceLift z₁) (y := tetraSurfaceLift z₂),
    mul_nonneg (Real.sqrt_nonneg 2) (dist_nonneg (x := z₁) (y := z₂))]

/-- `tetraSurfaceLift` is `√2`-Lipschitz on `ℝ²`. -/
theorem lipschitzWith_tetraSurfaceLift :
    LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ tetraSurfaceLift :=
  LipschitzWith.of_dist_le_mul dist_tetraSurfaceLift_le

private theorem tetraSurfaceLift_dist_eq_of_inTri {k : Fin 4} {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : InTri k z₁) (h₂ : InTri k z₂) :
    dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) = Real.sqrt 2 * dist z₁ z₂ := by
  have hsq : dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) ^ 2 =
      (Real.sqrt 2 * dist z₁ z₂) ^ 2 := by
    rw [← two_mul_dist_sq_eucl2 z₁ z₂, dist_sq_eucl3]; fin_cases k
    · rw [tetraSurfaceLift_eq_on_inTri_zero h₁, tetraSurfaceLift_eq_on_inTri_zero h₂]; dsimp; ring
    · rw [tetraSurfaceLift_eq_on_inTri_one h₁, tetraSurfaceLift_eq_on_inTri_one h₂]; dsimp; ring
    · rw [tetraSurfaceLift_eq_on_inTri_two h₁, tetraSurfaceLift_eq_on_inTri_two h₂]; dsimp; ring
    · rw [tetraSurfaceLift_eq_on_inTri_three h₁, tetraSurfaceLift_eq_on_inTri_three h₂]; dsimp; ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)).mp hsq

/-- On each of the four closed triangles of `inBigTriangle`, `tetraSurfaceLift` scales Euclidean
distances by exactly `√2`. -/
theorem tetraSurfaceLift_face_dist_eq (k : Fin 4) {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : match k with
      | 0 => inFaceBCD z₁ | 1 => inFaceACD z₁ | 2 => inFaceABD z₁ | 3 => inFaceABC z₁)
    (h₂ : match k with
      | 0 => inFaceBCD z₂ | 1 => inFaceACD z₂ | 2 => inFaceABD z₂ | 3 => inFaceABC z₂) :
    dist (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) = Real.sqrt 2 * dist z₁ z₂ := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  exacts [tetraSurfaceLift_dist_eq_of_inTri (k := 0) h₁ h₂,
    tetraSurfaceLift_dist_eq_of_inTri (k := 1) h₁ h₂,
    tetraSurfaceLift_dist_eq_of_inTri (k := 2) h₁ h₂,
    tetraSurfaceLift_dist_eq_of_inTri (k := 3) h₁ h₂, (by omega)]

private noncomputable def faceInv (k : Fin 4) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => vec2 ((w 1 - w 0) / 2) (-((w 2 + 1) / 2) * Real.sqrt 3)
  | 1 => vec2 (1 - (w 0 + w 1) / 2) (((w 2 + 1) / 2) * Real.sqrt 3)
  | 2 => vec2 ((w 0 + w 1) / 2 - 1) (((w 2 + 1) / 2) * Real.sqrt 3)
  | 3 => vec2 ((w 1 - w 0) / 2) (((w 2 + 1) / 2) * Real.sqrt 3)

private theorem faceInv_mem_inTri {k : Fin 4} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ regularTetrahedron.faceSet ({k}ᶜ)) : InTri k (faceInv k w) := by
  rcases (mem_faceSet_compl_iff k w).mp hw with ⟨hge, hkeq⟩
  have hf0 := hge 0; have hf1 := hge 1; have hf2 := hge 2; have hf3 := hge 3
  simp only [tetraForm] at hf0 hf1 hf2 hf3 hkeq
  have hs := sqrt3_pos; have hsn := sqrt3_ne_zero
  fin_cases k <;> simp only [InTri, inFaceBCD_iff, inFaceACD_iff, inFaceABD_iff, inFaceABC_iff,
    faceInv, vec2_zero, vec2_one]
  · refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      [nlinarith; nlinarith; (field_simp [hsn]; linarith); (field_simp [hsn]; linarith)]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [nlinarith; nlinarith; (field_simp [hsn]; linarith); (field_simp [hsn]; linarith)]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [nlinarith; nlinarith; (field_simp [hsn]; linarith); (field_simp [hsn]; linarith)]
  · refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      [nlinarith; nlinarith; (field_simp [hsn]; linarith); (field_simp [hsn]; linarith)]

private theorem tetraSurfaceLift_faceInv {k : Fin 4} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ regularTetrahedron.faceSet ({k}ᶜ)) : tetraSurfaceLift (faceInv k w) = w := by
  have htri := faceInv_mem_inTri hw
  have hkeq := ((mem_faceSet_compl_iff k w).mp hw).2
  simp only [tetraForm] at hkeq; have hsn := sqrt3_ne_zero; ext i; fin_cases k
  · rw [tetraSurfaceLift_eq_on_inTri_zero htri]; fin_cases i <;> simp [faceInv] <;>
      field_simp [hsn] <;> linarith
  · rw [tetraSurfaceLift_eq_on_inTri_one htri]; fin_cases i <;> simp [faceInv] <;>
      field_simp [hsn] <;> linarith
  · rw [tetraSurfaceLift_eq_on_inTri_two htri]; fin_cases i <;> simp [faceInv] <;>
      field_simp [hsn] <;> linarith
  · rw [tetraSurfaceLift_eq_on_inTri_three htri]; fin_cases i <;> simp [faceInv] <;>
      field_simp [hsn] <;> linarith

private theorem faceInv_tetraSurfaceLift {k : Fin 4} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : InTri k z) : faceInv k (tetraSurfaceLift z) = z := by
  fin_cases k <;> [rw [tetraSurfaceLift_eq_on_inTri_zero hz];
    rw [tetraSurfaceLift_eq_on_inTri_one hz]; rw [tetraSurfaceLift_eq_on_inTri_two hz];
    rw [tetraSurfaceLift_eq_on_inTri_three hz]] <;>
    apply vec2_ext <;> simp [faceInv] <;> field_simp [sqrt3_ne_zero] <;> ring

private theorem mk_faceInv_eq_lt {k₁ k₂ : Fin 4} (hlt : k₁ < k₂) {w : EuclideanSpace ℝ (Fin 3)}
    (h1 : w ∈ regularTetrahedron.faceSet ({k₁}ᶜ))
    (h2 : w ∈ regularTetrahedron.faceSet ({k₂}ᶜ)) :
    (⟦faceInv k₁ w⟧ : TetraOrbifold) = ⟦faceInv k₂ w⟧ := by
  have hk1 := ((mem_faceSet_compl_iff k₁ w).mp h1).2
  have hk2 := ((mem_faceSet_compl_iff k₂ w).mp h2).2
  have hht (p q : ℤ) (a b : Fin 4) (hg : halfTurn p q • faceInv a w = faceInv b w) :
      (⟦faceInv a w⟧ : TetraOrbifold) = ⟦faceInv b w⟧ := by
    rw [← hg]; exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm
  fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd hlt (by decide) |
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tetraForm] at hk1 hk2 ⊢
  · exact hht 0 0 0 1 (vec2_ext (by simp [faceInv]; linarith) (by simp [faceInv]))
  · exact hht (-1) 0 0 2 (vec2_ext (by simp [faceInv]; linarith) (by simp [faceInv]))
  · exact congrArg _ (vec2_ext (by simp [faceInv]) (by simp [faceInv, show w 2 = -1 by linarith]))
  · exact hht (-1) 1 1 2 (vec2_ext (by simp [faceInv]; linarith)
      (by simp [faceInv, show w 2 = 1 by linarith]; ring))
  · exact congrArg _ (vec2_ext (by simp [faceInv]; linarith) (by simp [faceInv]))
  · exact congrArg _ (vec2_ext (by simp [faceInv]; linarith) (by simp [faceInv]))

private theorem mk_faceInv_eq {k₁ k₂ : Fin 4} {w : EuclideanSpace ℝ (Fin 3)}
    (h1 : w ∈ regularTetrahedron.faceSet ({k₁}ᶜ))
    (h2 : w ∈ regularTetrahedron.faceSet ({k₂}ᶜ)) :
    (⟦faceInv k₁ w⟧ : TetraOrbifold) = ⟦faceInv k₂ w⟧ := by
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  exacts [mk_faceInv_eq_lt h h1 h2, rfl, (mk_faceInv_eq_lt h h2 h1).symm]

private theorem dist_faceInv_eq (k : Fin 4) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ regularTetrahedron.faceSet ({k}ᶜ))
    (hy : y ∈ regularTetrahedron.faceSet ({k}ᶜ)) :
    Real.sqrt 2 * dist (faceInv k x) (faceInv k y) = dist x y := by
  have h := tetraSurfaceLift_dist_eq_of_inTri (faceInv_mem_inTri hx) (faceInv_mem_inTri hy)
  rwa [tetraSurfaceLift_faceInv hx, tetraSurfaceLift_faceInv hy, eq_comm] at h

/-! ### Exact $\sqrt{2}$-similarity `TetraOrbifold ≃ RegularTetrahedronSurface` -/

private theorem tetraSurfaceLift_lineMap_edist_le (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    inducedLengthEDist regularTetrahedronSurface
      ⟨tetraSurfaceLift z₁, tetraSurfaceLift_mem z₁⟩
      ⟨tetraSurfaceLift z₂, tetraSurfaceLift_mem z₂⟩ ≤
      ENNReal.ofReal (Real.sqrt 2) * edist z₁ z₂ := by
  let η : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ tetraSurfaceLift (AffineMap.lineMap z₁ z₂ t)
  have hgeo := TauCeti.isGeodesicSegment_lineMap z₁ z₂
  have hjoin : TauCeti.IsCurveJoining η (tetraSurfaceLift z₁) (tetraSurfaceLift z₂) :=
    ⟨continuous_tetraSurfaceLift.continuousOn.comp hgeo.continuousOn (mapsTo_univ _ _),
      by simp [η], by simp [η]⟩
  have hvar := lipschitzWith_tetraSurfaceLift.lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ (fun t : ℝ ↦ AffineMap.lineMap z₁ z₂ t) (Icc 0 1))
  rw [hgeo.eVariationOn_eq, ENNReal.coe_nnreal_eq ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩] at hvar
  exact (iInf₂_le_of_le η hjoin (iInf_le _ fun _ _ ↦ tetraSurfaceLift_mem _)).trans hvar

/-- Every pair of points on `regularTetrahedronSurface` has finite induced length distance. -/
theorem inducedLengthEDist_regularTetrahedronSurface_ne_top
    (x y : regularTetrahedronSurface) :
    inducedLengthEDist regularTetrahedronSurface x y ≠ ⊤ := by
  obtain ⟨k₁, hk₁⟩ := (mem_regularTetrahedronSurface_iff x.1).mp x.2
  obtain ⟨k₂, hk₂⟩ := (mem_regularTetrahedronSurface_iff y.1).mp y.2
  have hle := tetraSurfaceLift_lineMap_edist_le (faceInv k₁ x.1) (faceInv k₂ y.1)
  have hx : (⟨tetraSurfaceLift (faceInv k₁ x.1), tetraSurfaceLift_mem _⟩ :
      regularTetrahedronSurface) = x := Subtype.ext (tetraSurfaceLift_faceInv hk₁)
  have hy : (⟨tetraSurfaceLift (faceInv k₂ y.1), tetraSurfaceLift_mem _⟩ :
      regularTetrahedronSurface) = y := Subtype.ext (tetraSurfaceLift_faceInv hk₂)
  rw [hx, hy] at hle
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (edist_lt_top _ _))).ne

noncomputable instance instFactInducedLengthEDistRegularTetrahedronSurface :
    Fact (∀ x y : regularTetrahedronSurface,
      inducedLengthEDist regularTetrahedronSurface x y ≠ ⊤) :=
  ⟨inducedLengthEDist_regularTetrahedronSurface_ne_top⟩

private noncomputable def ofSurface (w : RegularTetrahedronSurface) : TetraOrbifold :=
  let x := WithInducedLength.toSubtype regularTetrahedronSurface w
  Quotient.mk _ (faceInv ((mem_regularTetrahedronSurface_iff x.1).mp x.2).choose x.1)

private theorem ofSurface_eq_mk_faceInv {w : RegularTetrahedronSurface} {k : Fin 4}
    (hk : (WithInducedLength.toSubtype regularTetrahedronSurface w).1 ∈
      regularTetrahedron.faceSet ({k}ᶜ)) :
    ofSurface w = ⟦faceInv k (WithInducedLength.toSubtype regularTetrahedronSurface w).1⟧ :=
  mk_faceInv_eq ((mem_regularTetrahedronSurface_iff _).mp
    (WithInducedLength.toSubtype regularTetrahedronSurface w).2).choose_spec hk

/-- Explicit equivalence `TetraOrbifold ≃ RegularTetrahedronSurface` induced by
`tetraSurfaceLift`. -/
noncomputable def tetraOrbifoldEquivSurface : TetraOrbifold ≃ RegularTetrahedronSurface where
  toFun := Quotient.lift
    (fun z ↦ WithInducedLength.ofSubtype regularTetrahedronSurface
      ⟨tetraSurfaceLift z, tetraSurfaceLift_mem z⟩)
    fun _ _ ⟨g, h⟩ ↦ by congr 1; apply Subtype.ext; dsimp only; rw [← h, tetraSurfaceLift_smul]
  invFun := ofSurface
  left_inv q := Quotient.inductionOn q fun z ↦ by
    obtain ⟨w, hw_big, hw_mk⟩ := exists_inBigTriangle_mk_eq (⟦z⟧ : TetraOrbifold)
    obtain ⟨k, hk⟩ := inBigTriangle_iff_exists_inTri.mp hw_big
    have hlift : tetraSurfaceLift z = tetraSurfaceLift w := by
      obtain ⟨g, hgz⟩ := Quotient.exact hw_mk; rw [← hgz, tetraSurfaceLift_smul]
    have hmem : tetraSurfaceLift z ∈ regularTetrahedron.faceSet ({k}ᶜ) :=
      hlift ▸ tetraSurfaceLift_mem_faceSet_of_inTri hk
    have hpt : (⟨tetraSurfaceLift z, tetraSurfaceLift_mem z⟩ : regularTetrahedronSurface) =
        ⟨tetraSurfaceLift w, tetraSurfaceLift_mem w⟩ := Subtype.ext hlift
    change ofSurface (Quotient.lift _ _ ⟦z⟧) = ⟦z⟧
    rw [Quotient.lift_mk, ofSurface_eq_mk_faceInv (by simpa using hmem),
      WithInducedLength.toSubtype_ofSubtype, hpt]
    dsimp only; rw [faceInv_tetraSurfaceLift hk]; exact hw_mk
  right_inv y := by
    let x := WithInducedLength.toSubtype regularTetrahedronSurface y
    have hk := ((mem_regularTetrahedronSurface_iff x.1).mp x.2).choose_spec
    apply (WithInducedLength.toSubtype regularTetrahedronSurface).injective
    apply Subtype.ext; dsimp only [ofSurface]
    rw [Quotient.lift_mk, WithInducedLength.toSubtype_ofSubtype]
    exact tetraSurfaceLift_faceInv hk

/-- Evaluation of `tetraOrbifoldEquivSurface` on quotient classes. -/
@[simp]
theorem tetraOrbifoldEquivSurface_apply (z : EuclideanSpace ℝ (Fin 2)) :
    tetraOrbifoldEquivSurface ⟦z⟧ =
      WithInducedLength.ofSubtype regularTetrahedronSurface
        ⟨tetraSurfaceLift z, tetraSurfaceLift_mem z⟩ := by
  rw [tetraOrbifoldEquivSurface]; rfl

private theorem mem_biUnion_of_tendsto_within {K : Finset (Fin 4)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {U V : Set ℝ} {u : ℝ}
    (hγ : ContinuousWithinAt γ U u) (hVU : V ⊆ U) [hne : (𝓝[V] u).NeBot]
    (hV : ∀ t ∈ V, ∃ k ∈ K, γ t ∈ regularTetrahedron.faceSet ({k}ᶜ)) :
    ∃ k ∈ K, γ u ∈ regularTetrahedron.faceSet ({k}ᶜ) := by
  have hcl : IsClosed (⋃ k ∈ K, regularTetrahedron.faceSet ({k}ᶜ)) :=
    isClosed_biUnion_finset fun _ _ ↦ regularTetrahedron.isClosed_faceSet _
  simpa only [mem_iUnion, exists_prop] using
    hcl.mem_of_tendsto (hγ.mono_left (nhdsWithin_mono u hVU))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        Set.mem_iUnion₂.mpr (let ⟨k, hk, hf⟩ := hV t ht; ⟨k, hk, hf⟩))

private theorem eVariationOn_curve_lower_bound :
    ∀ (n : ℕ) (K : Finset (Fin 4)) (_ : K.card ≤ n) {a b : ℝ} (_ : a ≤ b)
      {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (_ : ContinuousOn γ (Icc a b))
      (_ : ∀ t ∈ Icc a b, ∃ k ∈ K, γ t ∈ regularTetrahedron.faceSet ({k}ᶜ))
      (ha : γ a ∈ regularTetrahedronSurface) (hb : γ b ∈ regularTetrahedronSurface),
      ENNReal.ofReal (Real.sqrt 2) *
        edist (tetraOrbifoldEquivSurface.symm (WithInducedLength.ofSubtype _ ⟨γ a, ha⟩))
          (tetraOrbifoldEquivSurface.symm (WithInducedLength.ofSubtype _ ⟨γ b, hb⟩)) ≤
        eVariationOn γ (Icc a b)
  | 0, K, hcard, a, b, hab, _, _, hK, _, _ => by
    obtain ⟨k, hk, _⟩ := hK a ⟨le_rfl, hab⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hk; exact (Finset.notMem_empty k hk).elim
  | n + 1, K, hcard, a, b, hab, γ, hγ, hK, ha, hb => by
    by_cases hKne : K = ∅
    · obtain ⟨k, hk, _⟩ := hK a ⟨le_rfl, hab⟩
      rw [hKne] at hk; exact (Finset.notMem_empty k hk).elim
    · obtain ⟨c, hcK⟩ := Finset.nonempty_iff_ne_empty.mpr hKne
      let S : Set ℝ := {t ∈ Icc a b | γ t ∈ regularTetrahedron.faceSet ({c}ᶜ)}
      rcases S.eq_empty_or_nonempty with hS | hSne
      · refine eVariationOn_curve_lower_bound n (K.erase c)
          (Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hcK).trans_le hcard)) hab hγ
          (fun t ht ↦ ?_) ha hb
        obtain ⟨k, hkK, hkf⟩ := hK t ht
        exact ⟨k, Finset.mem_erase.mpr ⟨fun hkc ↦ by
          have htS : t ∈ S := ⟨ht, hkc ▸ hkf⟩; rw [hS] at htS; exact htS, hkK⟩, hkf⟩
      · have hS_cl : IsClosed S := hγ.preimage_isClosed_of_isClosed isClosed_Icc
          (regularTetrahedron.isClosed_faceSet ({c}ᶜ))
        have hS_lo : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
        have hS_hi : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
        let t₁ := sInf S; let t₂ := sSup S
        have ht₁ := hS_cl.csInf_mem hSne hS_lo; have ht₂ := hS_cl.csSup_mem hSne hS_hi
        have hat₁ : a ≤ t₁ := ht₁.1.1; have ht₁t₂ : t₁ ≤ t₂ := le_csSup hS_hi ht₁
        have ht₂b : t₂ ≤ b := ht₂.1.2
        have hmem₁ : γ t₁ ∈ regularTetrahedronSurface :=
          (mem_regularTetrahedronSurface_iff _).mpr ⟨c, ht₁.2⟩
        have hmem₂ : γ t₂ ∈ regularTetrahedronSurface :=
          (mem_regularTetrahedronSurface_iff _).mpr ⟨c, ht₂.2⟩
        let lift : ∀ t, γ t ∈ regularTetrahedronSurface → TetraOrbifold := fun t ht ↦
          tetraOrbifoldEquivSurface.symm (WithInducedLength.ofSubtype _ ⟨γ t, ht⟩)
        have hcard' := Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hcK).trans_le hcard)
        have hleft : ENNReal.ofReal (Real.sqrt 2) * edist (lift a ha) (lift t₁ hmem₁) ≤
            eVariationOn γ (Icc a t₁) := by
          rcases eq_or_lt_of_le hat₁ with h_eq | hlt
          · have hpt : lift a ha = lift t₁ hmem₁ := by simp [lift, h_eq]
            rw [hpt, edist_self, mul_zero]; exact bot_le
          · have hIco : ∀ t ∈ Ico a t₁, ∃ k ∈ K.erase c,
                γ t ∈ regularTetrahedron.faceSet ({k}ᶜ) := fun t ht ↦ by
              obtain ⟨k, hkK, hkf⟩ := hK t ⟨ht.1, ht.2.le.trans ht₁.1.2⟩
              exact ⟨k, Finset.mem_erase.mpr ⟨fun hkc ↦ not_lt_of_ge (csInf_le hS_lo
                ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, hkc ▸ hkf⟩) ht.2, hkK⟩, hkf⟩
            have : (𝓝[Ico a t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ico hlt.ne]; exact ⟨hlt.le, le_rfl⟩)
            have ht₁' := mem_biUnion_of_tendsto_within (hγ t₁ ht₁.1)
              (fun _ (ht : _ ∈ Ico a t₁) ↦ ⟨ht.1, ht.2.le.trans ht₁.1.2⟩) hIco
            exact eVariationOn_curve_lower_bound n (K.erase c) hcard' hat₁
              (hγ.mono (Icc_subset_Icc_right ht₁.1.2))
              (fun t ht ↦ (eq_or_lt_of_le ht.2).elim (· ▸ ht₁') fun h ↦ hIco t ⟨ht.1, h⟩)
              ha hmem₁
        have hright : ENNReal.ofReal (Real.sqrt 2) * edist (lift t₂ hmem₂) (lift b hb) ≤
            eVariationOn γ (Icc t₂ b) := by
          rcases eq_or_lt_of_le ht₂b with h_eq | hlt
          · have hpt : lift t₂ hmem₂ = lift b hb := by simp [lift, h_eq]
            rw [hpt, edist_self, mul_zero]; exact bot_le
          · have hIoc : ∀ t ∈ Ioc t₂ b, ∃ k ∈ K.erase c,
                γ t ∈ regularTetrahedron.faceSet ({k}ᶜ) := fun t ht ↦ by
              obtain ⟨k, hkK, hkf⟩ := hK t ⟨ht₂.1.1.trans ht.1.le, ht.2⟩
              exact ⟨k, Finset.mem_erase.mpr ⟨fun hkc ↦ not_lt_of_ge (le_csSup hS_hi
                ⟨⟨ht₂.1.1.trans ht.1.le, ht.2⟩, hkc ▸ hkf⟩) ht.1, hkK⟩, hkf⟩
            have : (𝓝[Ioc t₂ b] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
            have ht₂' := mem_biUnion_of_tendsto_within (hγ t₂ ht₂.1)
              (fun _ (ht : _ ∈ Ioc t₂ b) ↦ ⟨ht₂.1.1.trans ht.1.le, ht.2⟩) hIoc
            exact eVariationOn_curve_lower_bound n (K.erase c) hcard' ht₂b
              (hγ.mono (Icc_subset_Icc_left ht₂.1.1))
              (fun t ht ↦ (eq_or_lt_of_le ht.1).elim (· ▸ ht₂') fun h ↦ hIoc t ⟨h, ht.2⟩)
              hmem₂ hb
        have hmid : ENNReal.ofReal (Real.sqrt 2) * edist (lift t₁ hmem₁) (lift t₂ hmem₂) ≤
            eVariationOn γ (Icc t₁ t₂) := by
          have hp₁ : lift t₁ hmem₁ = ⟦faceInv c (γ t₁)⟧ :=
            ofSurface_eq_mk_faceInv (by simpa using ht₁.2)
          have hp₂ : lift t₂ hmem₂ = ⟦faceInv c (γ t₂)⟧ :=
            ofSurface_eq_mk_faceInv (by simpa using ht₂.2)
          have hdist : Real.sqrt 2 * dist (lift t₁ hmem₁) (lift t₂ hmem₂) ≤ dist (γ t₁) (γ t₂) := by
            rw [hp₁, hp₂, tetraOrbifold_dist_eq_orbitDist]
            exact (mul_le_mul_of_nonneg_left (MulAction.orbitDist_mk_le_dist _ _)
              (Real.sqrt_nonneg 2)).trans_eq (dist_faceInv_eq c ht₁.2 ht₂.2)
          rw [edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
          exact (ENNReal.ofReal_le_ofReal hdist).trans
            (by rw [← edist_dist]; exact eVariationOn.edist_le γ ⟨le_rfl, ht₁t₂⟩ ⟨ht₁t₂, le_rfl⟩)
        have hvar_eq : eVariationOn γ (Icc a t₁) + eVariationOn γ (Icc t₁ t₂) +
            eVariationOn γ (Icc t₂ b) = eVariationOn γ (Icc a b) := by
          have h12 := eVariationOn.union γ (s := Icc a t₁) (t := Icc t₁ t₂)
            ⟨⟨hat₁, le_rfl⟩, fun _ h ↦ h.2⟩ ⟨⟨le_rfl, ht₁t₂⟩, fun _ h ↦ h.1⟩
          rw [Icc_union_Icc_eq_Icc hat₁ ht₁t₂] at h12
          have h23 := eVariationOn.union γ (s := Icc a t₂) (t := Icc t₂ b)
            ⟨⟨hat₁.trans ht₁t₂, le_rfl⟩, fun _ h ↦ h.2⟩ ⟨⟨le_rfl, ht₂b⟩, fun _ h ↦ h.1⟩
          rw [Icc_union_Icc_eq_Icc (hat₁.trans ht₁t₂) ht₂b, h12] at h23; exact h23.symm
        calc ENNReal.ofReal (Real.sqrt 2) * edist (lift a ha) (lift b hb)
            ≤ ENNReal.ofReal (Real.sqrt 2) * (edist (lift a ha) (lift t₁ hmem₁) +
                edist (lift t₁ hmem₁) (lift t₂ hmem₂) + edist (lift t₂ hmem₂) (lift b hb)) :=
              mul_le_mul_of_nonneg_left (edist_triangle4 _ _ _ _) bot_le
          _ = ENNReal.ofReal (Real.sqrt 2) * edist (lift a ha) (lift t₁ hmem₁) +
                ENNReal.ofReal (Real.sqrt 2) * edist (lift t₁ hmem₁) (lift t₂ hmem₂) +
                ENNReal.ofReal (Real.sqrt 2) * edist (lift t₂ hmem₂) (lift b hb) := by ring
          _ ≤ eVariationOn γ (Icc a t₁) + eVariationOn γ (Icc t₁ t₂) +
                eVariationOn γ (Icc t₂ b) := add_le_add (add_le_add hleft hmid) hright
          _ = eVariationOn γ (Icc a b) := hvar_eq

/-- `tetraOrbifoldEquivSurface` is an exact $\sqrt{2}$-similarity between `TetraOrbifold` and
`RegularTetrahedronSurface`. -/
theorem dist_tetraOrbifoldEquivSurface_eq (P Q : TetraOrbifold) :
    dist (tetraOrbifoldEquivSurface P) (tetraOrbifoldEquivSurface Q) = Real.sqrt 2 * dist P Q := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep P; obtain ⟨q, rfl⟩ := Quotient.exists_rep Q
    obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist p q; let p' := g • p
    have hp' : (⟦p'⟧ : TetraOrbifold) = ⟦p⟧ := MulAction.orbitRel.Quotient.quotient_smul_eq
    have hed : edist (tetraOrbifoldEquivSurface ⟦p⟧) (tetraOrbifoldEquivSurface ⟦q⟧) ≤
        ENNReal.ofReal (Real.sqrt 2 * dist (⟦p⟧ : TetraOrbifold) ⟦q⟧) := by
      nth_rw 1 [← hp']
      rw [WithInducedLength.edist_eq, tetraOrbifoldEquivSurface_apply,
        tetraOrbifoldEquivSurface_apply, WithInducedLength.toSubtype_ofSubtype,
        WithInducedLength.toSubtype_ofSubtype]
      refine (tetraSurfaceLift_lineMap_edist_le p' q).trans_eq ?_
      rw [edist_dist, tetraOrbifold_dist_eq_orbitDist, hg,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rwa [← dist_edist, ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)] at hto
  · have hed : ENNReal.ofReal (Real.sqrt 2) * edist P Q ≤
        edist (tetraOrbifoldEquivSurface P) (tetraOrbifoldEquivSurface Q) := by
      rw [WithInducedLength.edist_eq, GromovHausdorff.inducedLengthEDist_def]
      refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hm ↦ ?_
      have ha := hγ.source ▸ (WithInducedLength.toSubtype _ (tetraOrbifoldEquivSurface P)).2
      have hb := hγ.target ▸ (WithInducedLength.toSubtype _ (tetraOrbifoldEquivSurface Q)).2
      have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k ∈ (Finset.univ : Finset (Fin 4)),
          γ t ∈ regularTetrahedron.faceSet ({k}ᶜ) := fun t ht ↦ by
        obtain ⟨k, hk⟩ := (mem_regularTetrahedronSurface_iff _).mp (hm ht); exact ⟨k, by simp, hk⟩
      have hlb := eVariationOn_curve_lower_bound 4 Finset.univ (by simp) zero_le_one
        hγ.continuousOn hsub ha hb
      have h0 : WithInducedLength.ofSubtype regularTetrahedronSurface ⟨γ 0, ha⟩ =
          tetraOrbifoldEquivSurface P :=
        (WithInducedLength.toSubtype _).injective (Subtype.ext hγ.source)
      have h1 : WithInducedLength.ofSubtype regularTetrahedronSurface ⟨γ 1, hb⟩ =
          tetraOrbifoldEquivSurface Q :=
        (WithInducedLength.toSubtype _).injective (Subtype.ext hγ.target)
      rwa [h0, h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlb
    have hto := ENNReal.toReal_mono (edist_ne_top _ _) hed
    rwa [ENNReal.toReal_mul, ← dist_edist, ← dist_edist,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at hto

/-- Geodesic complexity is preserved under the $\sqrt{2}$-similarity between
`RegularTetrahedronSurface` and `TetraOrbifold`. -/
theorem geodesicComplexity_regularTetrahedronSurface_eq :
    Topology.geodesicComplexity RegularTetrahedronSurface =
      Topology.geodesicComplexity TetraOrbifold :=
  (Topology.geodesicComplexity_eq_of_dist_eq_mul tetraOrbifoldEquivSurface
    (Real.sqrt_pos.mpr (by norm_num)) dist_tetraOrbifoldEquivSurface_eq).symm

/-! ### Homeomorphism `RegularTetrahedronSurface ≃ₜ S²` and $\mathrm{TC}(S^2) = \mathrm{TC}(T) = 2$
-/

/-- `RegularTetrahedronSurface` is compact. -/
theorem compactSpace_regularTetrahedronSurface : CompactSpace RegularTetrahedronSurface := by
  have hcont : Continuous tetraOrbifoldEquivSurface :=
    (LipschitzWith.of_dist_le_mul fun P Q ↦ (dist_tetraOrbifoldEquivSurface_eq P Q).le :
      LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ tetraOrbifoldEquivSurface).continuous
  rw [← isCompact_univ_iff, ← tetraOrbifoldEquivSurface.surjective.range_eq]
  exact isCompact_range hcont

instance : CompactSpace RegularTetrahedronSurface := compactSpace_regularTetrahedronSurface

private theorem ne_zero_of_mem_regularTetrahedronSurface {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ regularTetrahedronSurface) : v ≠ 0 := fun h0 ↦ by
  have hm := (mem_regularTetrahedronSurface_iff_tetraMinForm v).mp hv
  have hm0 : tetraMinForm 0 = 0 := by simp [tetraMinForm, tetraForm]
  rw [h0, hm0] at hm; linarith

private noncomputable def radialEquivSphere :
    RegularTetrahedronSurface ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun x :=
    let v := (WithInducedLength.toSubtype regularTetrahedronSurface x).1
    ⟨‖v‖⁻¹ • v, by
      have hv0 := ne_zero_of_mem_regularTetrahedronSurface
        (WithInducedLength.toSubtype regularTetrahedronSurface x).2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
  invFun u := WithInducedLength.ofSubtype regularTetrahedronSurface
    ⟨((-1) / tetraMinForm u.1) • u.1, by
      have hu0 : u.1 ≠ 0 := fun h0 ↦ by
        have h := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at h; norm_num at h
      have hneg := tetraMinForm_lt_zero_of_ne_zero hu0
      rw [mem_regularTetrahedronSurface_iff_tetraMinForm,
        tetraMinForm_smul_of_nonneg (div_nonneg_of_nonpos (by norm_num) hneg.le),
        div_mul_cancel₀ _ hneg.ne]⟩
  left_inv x := by
    apply (WithInducedLength.toSubtype regularTetrahedronSurface).injective
    apply Subtype.ext; dsimp only; rw [WithInducedLength.toSubtype_ofSubtype]; dsimp only
    let v := (WithInducedLength.toSubtype regularTetrahedronSurface x).1
    have hv := (mem_regularTetrahedronSurface_iff_tetraMinForm v).mp
      (WithInducedLength.toSubtype regularTetrahedronSurface x).2
    have hn := norm_pos_iff.mpr (ne_zero_of_mem_regularTetrahedronSurface
      (WithInducedLength.toSubtype regularTetrahedronSurface x).2)
    have htm : tetraMinForm (‖v‖⁻¹ • v) = -‖v‖⁻¹ := by
      rw [tetraMinForm_smul_of_nonneg (inv_nonneg.mpr hn.le), hv, mul_neg_one]
    change ((-1) / tetraMinForm (‖v‖⁻¹ • v)) • (‖v‖⁻¹ • v) = v
    rw [htm, neg_div_neg_eq, one_div, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  right_inv u := by
    apply Subtype.ext; dsimp only; rw [WithInducedLength.toSubtype_ofSubtype]; dsimp only
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu0 : u.1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; norm_num at hu1
    have hc : 0 < (-1 : ℝ) / tetraMinForm u.1 :=
      div_pos_of_neg_of_neg (by norm_num) (tetraMinForm_lt_zero_of_ne_zero hu0)
    have hn : ‖((-1 : ℝ) / tetraMinForm u.1) • u.1‖ = (-1 : ℝ) / tetraMinForm u.1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, hu1, mul_one]
    rw [hn, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- Radial projection homeomorphism from `RegularTetrahedronSurface` to the Euclidean unit
$2$-sphere. -/
noncomputable def regularTetrahedronSurfaceHomeomorphSphere :
    RegularTetrahedronSurface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := radialEquivSphere) <| by
    refine Continuous.subtype_mk ?_ _
    have hval : Continuous (fun x : RegularTetrahedronSurface ↦
        (WithInducedLength.toSubtype regularTetrahedronSurface x).1) :=
      continuous_subtype_val.comp (WithInducedLength.toSubtype_continuous _)
    refine (Continuous.inv₀ hval.norm fun x ↦ norm_ne_zero_iff.mpr ?_).smul hval
    exact ne_zero_of_mem_regularTetrahedronSurface
      (WithInducedLength.toSubtype regularTetrahedronSurface x).2

/-- Evaluation of `regularTetrahedronSurfaceHomeomorphSphere`. -/
@[simp]
theorem regularTetrahedronSurfaceHomeomorphSphere_apply (x : RegularTetrahedronSurface) :
    (regularTetrahedronSurfaceHomeomorphSphere x : EuclideanSpace ℝ (Fin 3)) =
      ‖(WithInducedLength.toSubtype regularTetrahedronSurface x).1‖⁻¹ •
        (WithInducedLength.toSubtype regularTetrahedronSurface x).1 := by
  rw [regularTetrahedronSurfaceHomeomorphSphere]; rfl

/-- Explicit homeomorphism between `TetraOrbifold` and `RegularTetrahedronSurface`. -/
noncomputable def tetraOrbifoldHomeomorphSurface :
    TetraOrbifold ≃ₜ RegularTetrahedronSurface :=
  Continuous.homeoOfEquivCompactToT2 (f := tetraOrbifoldEquivSurface)
    (LipschitzWith.of_dist_le_mul fun P Q ↦ (dist_tetraOrbifoldEquivSurface_eq P Q).le :
      LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ tetraOrbifoldEquivSurface).continuous

private theorem segment_ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Metric.sphere (0 : E) 1} (hne : x ≠ -y) (t : I) :
    (1 - (t : ℝ)) • (x : E) + (t : ℝ) • (y : E) ≠ 0 := by
  intro h0
  have heq : (1 - (t : ℝ)) • (x : E) = -((t : ℝ) • (y : E)) := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp x.2,
    mem_sphere_zero_iff_norm.mp y.2, mul_one, mul_one] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h0
  have hsum : (1 / 2 : ℝ) • ((x : E) + (y : E)) = 0 := by
    rw [smul_add]; convert h0 using 2; norm_num
  have hxy : (x : E) + (y : E) = 0 :=
    smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa using hsum)
  exact hne (Subtype.ext (eq_neg_of_add_eq_zero_left hxy))

private theorem hasHomotopySectionOn_sphere_punctured_prod
    {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {p q : S}
    (hp : (ContinuousMap.mk (Subtype.val : ({p}ᶜ : Set S) → S)
      continuous_subtype_val).Nullhomotopic)
    (hq : (ContinuousMap.mk (Subtype.val : ({q}ᶜ : Set S) → S)
      continuous_subtype_val).Nullhomotopic) :
    (TauCeti.freePathEndpoints S).HasHomotopySectionOn (({p}ᶜ : Set S) ×ˢ ({q}ᶜ : Set S)) := by
  let U : Set (S × S) := ({p}ᶜ : Set S) ×ˢ ({q}ᶜ : Set S)
  let π₁ : C(U, ({p}ᶜ : Set S)) :=
    ⟨fun u ↦ ⟨u.1.1, u.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let π₂ : C(U, ({q}ᶜ : Set S)) :=
    ⟨fun u ↦ ⟨u.1.2, u.2.2⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨y₁, hy₁⟩ := hp.comp_left π₁; obtain ⟨y₂, hy₂⟩ := hq.comp_left π₂
  let γ : Path y₁ y₂ := PathConnectedSpace.somePath y₁ y₂
  have hc : ContinuousMap.Homotopic (ContinuousMap.const U y₁) (ContinuousMap.const U y₂) :=
    ⟨{ toFun := fun t ↦ γ t.1, continuous_toFun := γ.continuous.comp continuous_fst,
       map_zero_left := fun _ ↦ γ.source, map_one_left := fun _ ↦ γ.target }⟩
  obtain ⟨H⟩ := (hy₁.trans hc).trans hy₂.symm
  refine TauCeti.hasHomotopySectionOn_freePathEndpoints_iff.mpr
    ⟨(⟨fun p : U × I ↦ H (p.2, p.1),
      H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩ : C(U × I, S)).curry,
      fun u ↦ ⟨H.apply_zero u, H.apply_one u⟩⟩

private theorem topologicalComplexity_sphere_two_le :
    TauCeti.topologicalComplexity (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤ 2 := by
  let E := EuclideanSpace ℝ (Fin 3); let S := Metric.sphere (0 : E) 1
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  let p₀ : S := ⟨!₂[1, 0, 0], by
    change !₂[1, 0, 0] ∈ Metric.sphere (0 : E) 1
    rw [EuclideanSpace.sphere_zero_eq _ zero_le_one, mem_ofPred_eq, Fin.sum_univ_three]; norm_num⟩
  have hp₀_ne : p₀ ≠ -p₀ := fun h ↦ by
    have h0 := congrArg (fun v : S ↦ (v : E) 0) h
    rw [coe_neg_sphere, PiLp.neg_apply] at h0; dsimp only [p₀] at h0; norm_num at h0
  let U₀ : TopologicalSpace.Opens (S × S) := ⟨{q : S × S | (q.1 : E) ≠ -(q.2 : E)},
    isOpen_ne_fun (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd).neg⟩
  let U₁ : TopologicalSpace.Opens (S × S) := ⟨({p₀}ᶜ : Set S) ×ˢ ({-p₀}ᶜ : Set S),
    isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl⟩
  let U₂ : TopologicalSpace.Opens (S × S) := ⟨({-p₀}ᶜ : Set S) ×ˢ ({p₀}ᶜ : Set S),
    isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl⟩
  have hcov : (Set.univ : Set (S × S)) ⊆ ⋃ i : Fin 3, (![U₀, U₁, U₂] i : Set (S × S)) := by
    rintro ⟨x, y⟩ -; by_cases hxy : x ≠ -y
    · exact mem_iUnion.mpr ⟨0, fun h ↦ hxy (Subtype.ext h)⟩
    · rw [not_ne_iff] at hxy; by_cases hy : y = -p₀
      · exact mem_iUnion.mpr ⟨2,
          ⟨fun h ↦ hp₀_ne (by change x = -p₀ at h; rw [hxy, hy, neg_neg] at h; exact h),
           fun h ↦ hp₀_ne (by change y = p₀ at h; exact (hy.symm.trans h).symm)⟩⟩
      · exact mem_iUnion.mpr ⟨1,
          ⟨fun h ↦ hy (by
            change x = p₀ at h; rw [h] at hxy
            exact ((congrArg Neg.neg hxy).trans (neg_neg y)).symm),
           fun h ↦ hy h⟩⟩
  have hsec0 : (TauCeti.freePathEndpoints S).HasHomotopySectionOn (U₀ : Set (S × S)) := by
    rw [TauCeti.hasHomotopySectionOn_freePathEndpoints_iff]
    let f : U₀ × I → E := fun p ↦ (1 - (p.2 : ℝ)) • (p.1.1.1 : E) + (p.2 : ℝ) • (p.1.1.2 : E)
    have hf_cont : Continuous f := by fun_prop
    have hf_ne : ∀ p, f p ≠ 0 := fun p ↦
      segment_ne_zero_of_sphere (fun h ↦ p.1.2 (congrArg Subtype.val h)) p.2
    have hcont : Continuous fun p : U₀ × I ↦
        (⟨‖f p‖⁻¹ • f p, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf_ne p))])⟩ :
          S) :=
      ((hf_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hf_ne p)).smul hf_cont).subtype_mk _
    refine ⟨(ContinuousMap.mk _ hcont).curry, fun q ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩ <;>
      simp [f, mem_sphere_zero_iff_norm.mp q.1.1.2, mem_sphere_zero_iff_norm.mp q.1.2.2]
  have hsec1 := hasHomotopySectionOn_sphere_punctured_prod
    (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p₀)
    (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton (-p₀))
  have hsec2 := hasHomotopySectionOn_sphere_punctured_prod
    (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton (-p₀))
    (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p₀)
  have c : TauCeti.SectionalCover (TauCeti.freePathEndpoints S) Set.univ 3 :=
    ⟨![U₀, U₁, U₂], hcov, fun i ↦ by fin_cases i <;> [exact hsec0; exact hsec1; exact hsec2]⟩
  rw [TauCeti.topologicalComplexity_def, TauCeti.sectionalCategory_le_iff]
  exact c.sectionalCategoryCount_le

private theorem two_le_tc_topCatSphere_two_of_two_ne_zero (k : Type) [CommRing k]
    (h2 : (2 : k) ≠ 0) :
    (2 : ℕ∞) ≤ TauCeti.topologicalComplexity (TopCat.sphere.{0} 2) := by
  let S2 : TopCat.{0} := TopCat.sphere.{0} 2
  by_contra! hlt
  have hle1 : TauCeti.topologicalComplexity S2 ≤ 1 := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hm] at hlt ⊢; exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt : m < 2)
  rw [TauCeti.topologicalComplexity_def, TauCeti.sectionalCategory_le_iff] at hle1
  obtain ⟨c⟩ := TauCeti.nonempty_sectionalCover_iff.mpr (hle1 : _ ≤ ((2 : ℕ) : ℕ∞))
  let θ := TauCeti.singularCohomologyTopCatSphereGenerator k 1
  let γ := TauCeti.singularHomologyTopCatSphereGenerator k 1
  let pr₁ := CartesianMonoidalCategory.fst S2 S2; let pr₂ := CartesianMonoidalCategory.snd S2 S2
  let a := TopCat.singularCohomologyMap (k := k) pr₁ 2 θ
  let b := TopCat.singularCohomologyMap (k := k) pr₂ 2 θ
  let U : Fin 2 → Set ↑(S2 ⊗ S2) := fun i ↦ (c.opens i : Set (S2 × S2))
  have hU_zero : ∀ i : Fin 2,
      TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map 2 (a - b) = 0 := fun i ↦ by
    obtain ⟨s, hs⟩ := TauCeti.hasHomotopySectionOn_freePathEndpoints_iff.mp (c.hasHomotopySection i)
    let incl : (TopPair.ofSubset (U i)).snd ⟶ (S2 ⊗ S2) := (TopPair.ofSubset (U i)).map
    let q : C((TopPair.ofSubset (U i)).snd, c.opens i) :=
      ⟨fun x ↦ ⟨x.1, x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let H : TopCat.Homotopy (incl ≫ pr₁) (incl ≫ pr₂) :=
      { toFun := fun p ↦ s (q p.2) p.1
        continuous_toFun :=
          continuous_eval.comp (((s.comp q).continuous.comp continuous_snd).prodMk continuous_fst)
        map_zero_left := fun x ↦ (hs (q x)).1
        map_one_left := fun x ↦ (hs (q x)).2 }
    have hcongr := TopCat.Homotopy.congr_singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k)) H 2
    have ha' : TopCat.singularCohomologyMap incl 2 a =
        TopCat.singularCohomologyMap (incl ≫ pr₁) 2 θ := by
      dsimp only [a]; rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]
    have hb' : TopCat.singularCohomologyMap incl 2 b =
        TopCat.singularCohomologyMap (incl ≫ pr₂) 2 θ := by
      dsimp only [b]; rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]
    change (TopCat.singularCohomologyMap incl 2) (a - b) = 0
    rw [map_sub, ha', hb', hcongr, sub_self]
  have hpow0 := TopCat.singularCupPow_succ_eq_zero_of_open_cover_restrict_eq_zero (X := S2 ⊗ S2)
    (k := k) (fun i ↦ (c.opens i).isOpen) (Set.eq_univ_of_univ_subset c.subset_iUnion) hU_zero
  have hsq_sphere : S2.singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl θ θ = 0 :=
    @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_topCatSphere_of_ne k (𝟙_ (ModuleCat.{0} k)) 2 3
        (by omega))) _ 0
  have ha2 : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a a = 0 := by
    rw [TopCat.singularCup_naturality, hsq_sphere, map_zero]
  have hb2 : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl b b = 0 := by
    rw [TopCat.singularCup_naturality, hsq_sphere, map_zero]
  have hμ_comm : (β_ (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom = (λ_ (𝟙_ (ModuleCat.{0} k))).hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hcomm : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl b a =
      (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a b := by
    simpa using (S2 ⊗ S2).singularCup_gradedComm_tensorUnit k hμ_comm (h := (rfl : 2 + 2 = 4)) a b
  let ab := (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a b
  have hpow : (S2 ⊗ S2).singularCupPow k (a - b) 2 = -(ab + ab) := by
    have hstep : (S2 ⊗ S2).singularCupPow k (a - b) 2 =
        (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl (a - b) (a - b) := by
      rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_one]; rfl
    rw [hstep, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, ha2, hb2, sub_zero,
      zero_sub, hcomm]
    change -ab - ab = -(ab + ab); abel
  rw [hpow] at hpow0
  obtain ⟨z, hz⟩ := TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := k) S2 S2
    (p := 2) (q := 2) (n := 4) rfl θ θ γ γ
  rw [TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator, mul_one] at hz
  have hev := ConcreteCategory.congr_hom (congrArg ((S2 ⊗ S2).singularKronecker k 4) hpow0) z
  rw [map_neg, map_add, map_zero] at hev
  have hev' : -(ConcreteCategory.hom ((S2 ⊗ S2).singularKronecker k 4 ab) z +
      ConcreteCategory.hom ((S2 ⊗ S2).singularKronecker k 4 ab) z : k) = 0 := hev
  rw [hz, one_add_one_eq_two] at hev'; exact h2 (neg_eq_zero.mp hev')

/-- Farber's topological complexity of the Euclidean $2$-sphere is $\mathrm{TC}(S^2) = 2$. -/
theorem topologicalComplexity_sphere_two :
    TauCeti.topologicalComplexity (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  have heq : TauCeti.topologicalComplexity (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      TauCeti.topologicalComplexity (TopCat.sphere.{0} 2) :=
    (Homeomorph.ulift.{0}.symm : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      TopCat.sphere.{0} 2).toHomotopyEquiv.topologicalComplexity_eq
  refine le_antisymm topologicalComplexity_sphere_two_le ?_
  rw [heq]; exact two_le_tc_topCatSphere_two_of_two_ne_zero ℤ (by decide)

/-- Farber's topological complexity of `RegularTetrahedronSurface` is `2`. -/
theorem topologicalComplexity_regularTetrahedronSurface :
    TauCeti.topologicalComplexity RegularTetrahedronSurface = 2 :=
  regularTetrahedronSurfaceHomeomorphSphere.toHomotopyEquiv.topologicalComplexity_eq.trans
    topologicalComplexity_sphere_two

/-- Farber's topological complexity of `TetraOrbifold` is `2`. -/
theorem topologicalComplexity_tetraOrbifold :
    TauCeti.topologicalComplexity TetraOrbifold = 2 :=
  tetraOrbifoldHomeomorphSurface.toHomotopyEquiv.topologicalComplexity_eq.trans
    topologicalComplexity_regularTetrahedronSurface

/-! ### ENR Structure, Surface Partition Results, and Main Theorem 1.1 -/

/-- `TetraOrbifold` has at least two distinct points. -/
instance instNontrivialTetraOrbifold : Nontrivial TetraOrbifold :=
  ⟨applyV4 0 ⟦ptA⟧, applyV4 1 ⟦ptA⟧, fun h ↦ absurd (applyV4_ptA_injective h) (by decide)⟩

/-- `RegularTetrahedronSurface` has at least two distinct points. -/
instance instNontrivialRegularTetrahedronSurface : Nontrivial RegularTetrahedronSurface :=
  tetraOrbifoldEquivSurface.symm.nontrivial

private theorem isEuclideanNeighborhoodRetract_sphere_two :
    Topology.IsEuclideanNeighborhoodRetract (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  exists_retract := by
    let E := EuclideanSpace ℝ (Fin 3)
    let N : Set E := ({0} : Set E)ᶜ
    have hnorm : ∀ z : N, ‖‖z.1‖⁻¹ • z.1‖ = 1 := fun z ↦ by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp z.2))]
    have hcont : Continuous fun z : N ↦ ‖z.1‖⁻¹ • z.1 :=
      (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
        fun z ↦ norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp z.2)).smul
        continuous_subtype_val
    let r : C(N, Metric.sphere (0 : E) 1) :=
      ⟨fun z ↦ ⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.mpr (hnorm z)⟩, hcont.subtype_mk _⟩
    have hcl : IsClosed (Metric.sphere (0 : E) 1) := Metric.isClosed_sphere
    refine ⟨E, inferInstance, inferInstance, inferInstance, N, Subtype.val, r,
      isOpen_compl_singleton, hcl.isClosedEmbedding_subtypeVal, ?_⟩
    refine ⟨fun _ ⟨z, hz⟩ ↦ ?_, fun z ↦ Subtype.ext ?_⟩
    · rw [← hz, Set.mem_compl_singleton_iff]
      intro h0
      have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [h0, norm_zero] at h1; norm_num at h1
    · have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      change ‖z.1‖⁻¹ • z.1 = z.1
      rw [h1, inv_one, one_smul]

/-- `RegularTetrahedronSurface` is a Euclidean neighborhood retract (ENR). -/
instance instIsEuclideanNeighborhoodRetractRegularTetrahedronSurface :
    Topology.IsEuclideanNeighborhoodRetract RegularTetrahedronSurface :=
  @Topology.IsEuclideanNeighborhoodRetract.of_homeomorph _ _ _ _
    isEuclideanNeighborhoodRetract_sphere_two regularTetrahedronSurfaceHomeomorphSphere.symm

/-- `TetraOrbifold` is a Euclidean neighborhood retract (ENR). -/
instance instIsEuclideanNeighborhoodRetractTetraOrbifold :
    Topology.IsEuclideanNeighborhoodRetract TetraOrbifold :=
  Topology.IsEuclideanNeighborhoodRetract.of_homeomorph tetraOrbifoldHomeomorphSurface.symm

/-- `RegularTetrahedronSurface` admits a geodesic motion-planning partition into `5` pieces
(Theorem 3.1, transported via the $\sqrt{2}$-similarity). -/
theorem nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_five :
    Nonempty (Topology.GeodesicMotionPlanningPartition RegularTetrahedronSurface 5) :=
  (Topology.geodesicComplexity_le_natCast_iff (n := 4)).mp
    (geodesicComplexity_regularTetrahedronSurface_eq.trans_le
      geodesicComplexity_tetraOrbifold_le_four)

/-- `RegularTetrahedronSurface` admits no geodesic motion-planning partition of size `3`
(Theorem 4.1, transported via the $\sqrt{2}$-similarity). -/
theorem not_nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_three :
    ¬ Nonempty (Topology.GeodesicMotionPlanningPartition RegularTetrahedronSurface 3) := fun h ↦ by
  have hle : Topology.geodesicComplexity RegularTetrahedronSurface ≤ (2 : ℕ) :=
    (Topology.geodesicComplexity_le_natCast_iff (n := 2)).mpr h
  rw [geodesicComplexity_regularTetrahedronSurface_eq] at hle
  exact not_nonempty_geodesicMotionPlanningPartition_three
    ((Topology.geodesicComplexity_le_natCast_iff (n := 2)).mp hle)

/-- Normalized geodesic complexity upper bound $\mathrm{GC}(T) \le 4$ on
`RegularTetrahedronSurface`. -/
theorem geodesicComplexity_regularTetrahedronSurface_le_four :
    Topology.geodesicComplexity RegularTetrahedronSurface ≤ 4 :=
  geodesicComplexity_regularTetrahedronSurface_eq.trans_le geodesicComplexity_tetraOrbifold_le_four

/-- Normalized geodesic complexity lower bound $3 \le \mathrm{GC}(T)$ on
`RegularTetrahedronSurface`. -/
theorem three_le_geodesicComplexity_regularTetrahedronSurface :
    (3 : ℕ∞) ≤ Topology.geodesicComplexity RegularTetrahedronSurface :=
  three_le_geodesicComplexity_tetraOrbifold.trans_eq
    geodesicComplexity_regularTetrahedronSurface_eq.symm

/-- The regular tetrahedron surface witnesses a strict inequality between Farber's topological
complexity ($\mathrm{TC}(T) = 2$) and Recio-Mitter's geodesic complexity ($\mathrm{GC}(T) \ge 3$).
-/
theorem topologicalComplexity_lt_geodesicComplexity_regularTetrahedronSurface :
    TauCeti.topologicalComplexity RegularTetrahedronSurface <
      Topology.geodesicComplexity RegularTetrahedronSurface := by
  rw [topologicalComplexity_regularTetrahedronSurface]
  exact lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3)
    three_le_geodesicComplexity_regularTetrahedronSurface

/-- **Main Theorem 1.1** (`arXiv:2306.11059v1`, Section 1) on the flat folding orbifold model:
the normalized geodesic complexity of `TetraOrbifold` is `3` or `4`. -/
theorem geodesicComplexity_tetraOrbifold_eq_three_or_four :
    Topology.geodesicComplexity TetraOrbifold = 3 ∨
      Topology.geodesicComplexity TetraOrbifold = 4 := by
  have hlo := three_le_geodesicComplexity_tetraOrbifold
  have hhi := geodesicComplexity_tetraOrbifold_le_four
  cases hgc : Topology.geodesicComplexity TetraOrbifold with
  | top => rw [hgc] at hhi; exact absurd hhi (by simp)
  | coe k =>
    rw [hgc] at hlo hhi
    have hk3 : 3 ≤ k := by exact_mod_cast hlo
    have hk4 : k ≤ 4 := by exact_mod_cast hhi
    have hk : k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- **Main Theorem 1.1** (`arXiv:2306.11059v1`, Section 1): the normalized geodesic complexity of
the intrinsic regular tetrahedron surface `RegularTetrahedronSurface` is `3` or `4`. -/
theorem geodesicComplexity_regularTetrahedronSurface_eq_three_or_four :
    Topology.geodesicComplexity RegularTetrahedronSurface = 3 ∨
      Topology.geodesicComplexity RegularTetrahedronSurface = 4 := by
  rw [geodesicComplexity_regularTetrahedronSurface_eq]
  exact geodesicComplexity_tetraOrbifold_eq_three_or_four

end Papers.arxiv_2306_11059
