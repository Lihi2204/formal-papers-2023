module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Papers.arxiv_2301_13695.MinkowskiDefs

/-!
# Regular `2 * k`-gon Convex Bodies, Scaling/Rotation Reduction, and Half-Planes

Geometric setup for regular polygons with an even number of vertices whose convex hull is a
centered symmetric convex body in `EuclideanSpace ℝ (Fin 2)`:

* **Centroid and symmetry**: zero-centroid identity for regular polygons with at least two vertices
  (`regularCentroid_eq_center`, `regularCentroid_eq_zero`), centered symmetric convex body
  structure (`isCenteredSymmetricConvexBody_hull_regular`), and necessity of `2 ≤ k`
  (`two_le_of_isCenteredSymmetricConvexBody_hull`).
* **Scaling, rotation, and parameter recovery**: continuous linear equivalences
  `scaleRotateEquiv`, parameter recovery (`exists_regular_params_of_centroid_eq_zero`,
  `exists_regular_params_of_isRegular`), and affine reduction to the canonical regular
  `2 * k`-gon of circumradius `2` at angle `0` (`exists_linearEquiv_hull_regular_two_of_isRegular`).
* **Half-plane duality**: outer unit edge normals `regUnitNormal` and exact half-plane
  descriptions of the hull and its interior (`mem_hull_regular_iff`,
  `mem_interior_hull_regular_iff`).

## Main declarations

* `regularCentroid_eq_center`, `regularCentroid_eq_zero`,
  `isCenteredSymmetricConvexBody_hull_regular`, `two_le_of_isCenteredSymmetricConvexBody_hull`.
* `scaleRotateLinearEquiv`, `scaleRotateEquiv`, `regular_map_scaleRotateEquiv`,
  `hull_regular_eq_image_two`, `exists_regular_params_of_centroid_eq_zero`,
  `exists_regular_params_of_isRegular`, `exists_linearEquiv_hull_regular_two_of_isRegular`.
* `regUnitNormal`, `regUnitNormal_def`, `regUnitNormal_apply`, `norm_regUnitNormal`,
  `inner_regUnitNormal_eq`, `mem_hull_regular_iff`, `mem_interior_hull_regular_iff`.

## Source correspondence

* `szines.tex`: Section 1 (`arXiv:2301.13695v1`, affine
  invariance for regular `2k`-gons and Theorem 1 setup).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Centroid, Central Symmetry, and Nondegeneracy (`2 ≤ k`) -/

section CentroidAndSymmetry

private lemma sum_regular_unit_eq_zero {n : ℕ} (hn : 2 ≤ n) (θ₀ : ℝ) :
    ∑ j : Fin n,
      (!₂[Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n),
        Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  let ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ)) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have him := congrArg Complex.im hm
    have hmul : (m : ℝ) * (n : ℝ) = 1 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (2 * Real.pi / n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
        have hrhs : (↑m * (2 * ↑Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
          have : (↑m : ℂ) * (2 * ↑Real.pi * Complex.I) =
              (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im]
          simp
        have hlhs : ((↑(2 * Real.pi / ↑n) : ℂ) * Complex.I).im = 2 * Real.pi / ↑n := by
          rw [Complex.mul_im]
          simp
        linarith
      field_simp [hn0] at hdiv
      linarith
    have hmn_int : m * (n : ℤ) = 1 := by exact_mod_cast hmul
    have hdiv_n : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hn_le : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdiv_n
    omega
  have hζ_pow : ζ ^ n = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * ((2 * Real.pi / n : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hnC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hgeom : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
    have hmul : (∑ j ∈ Finset.range n, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hcomplex : ∑ j : Fin n,
      Complex.exp ((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) * Complex.I) = 0 := by
    have hterm : ∀ j : Fin n,
        Complex.exp ((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) * Complex.I) =
          Complex.exp (θ₀ * Complex.I) * ζ ^ (j : ℕ) := fun j ↦ by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) n, hgeom,
      mul_zero]
  ext i
  fin_cases i
  · have hre := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
    simpa [Finset.sum_apply] using hre
  · have him := congrArg Complex.im hcomplex
    simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at him
    simpa [Finset.sum_apply] using him

/-- For `2 ≤ n`, the vertex centroid of `Polygon.regular n c r θ₀` equals `c`. -/
theorem regularCentroid_eq_center {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : Finset.univ.centroid ℝ (regular n c r θ₀) = c := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [Finset.centroid_def ℝ, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne)]
  simp only [Finset.centroidWeights_apply, Finset.card_fin]
  have hdecomp : ∀ j : Fin n,
      regular n c r θ₀ j =
        c + r • !₂[Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n),
          Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n)] := fun j ↦ by
    ext i
    fin_cases i <;> simp [regular_apply]
  simp_rw [hdecomp, smul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ((n : ℝ) * (n : ℝ)⁻¹) • c = c := by
    rw [mul_inv_cancel₀ hn0, one_smul]
  rw [hc]
  have hsum0 : ∑ j : Fin n,
      (((n : ℝ)⁻¹ * r) • !₂[Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n),
        Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    simp_rw [← Finset.smul_sum, sum_regular_unit_eq_zero hn θ₀, smul_zero]
  rw [hsum0, add_zero]

/-- For `2 ≤ n`, the vertex centroid of `Polygon.regular n 0 r θ₀` equals `0`. -/
@[simp]
theorem regularCentroid_eq_zero {n : ℕ} (hn : 2 ≤ n) (r θ₀ : ℝ) :
    Finset.univ.centroid ℝ (regular n 0 r θ₀) = 0 :=
  regularCentroid_eq_center hn 0 r θ₀

private lemma neg_regular_zero_eq {k : ℕ} (hk : 1 ≤ k) (r θ₀ : ℝ) (j : Fin (2 * k)) :
    -regular (2 * k) 0 r θ₀ j =
      regular (2 * k) 0 r θ₀ ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  ext i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp only [PiLp.neg_apply, regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte]
    by_cases hj : (j : ℕ) < k
    · have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k := Nat.mod_eq_of_lt (by omega)
      have heq : θ₀ + 2 * Real.pi * (((j : ℕ) + k) % (2 * k) : ℕ) / (2 * k : ℕ) =
          (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * k : ℕ)) + Real.pi := by
        rw [hmod]
        push_cast
        field_simp [hk_pos.ne']
        ring
      rw [heq, Real.cos_add_pi, mul_neg]
    · have hlt : (j : ℕ) < 2 * k := j.isLt
      have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k - 2 * k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have heq : θ₀ + 2 * Real.pi * (((j : ℕ) + k) % (2 * k) : ℕ) / (2 * k : ℕ) =
          (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * k : ℕ)) - Real.pi := by
        rw [hmod, Nat.cast_sub (by omega)]
        push_cast
        field_simp [hk_pos.ne']
        ring
      rw [heq, Real.cos_sub_pi, mul_neg]
  · simp only [PiLp.neg_apply, regular_apply, PiLp.zero_apply, zero_add,
      Fin.reduceEq, ↓reduceIte]
    by_cases hj : (j : ℕ) < k
    · have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k := Nat.mod_eq_of_lt (by omega)
      have heq : θ₀ + 2 * Real.pi * (((j : ℕ) + k) % (2 * k) : ℕ) / (2 * k : ℕ) =
          (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * k : ℕ)) + Real.pi := by
        rw [hmod]
        push_cast
        field_simp [hk_pos.ne']
        ring
      rw [heq, Real.sin_add_pi, mul_neg]
    · have hlt : (j : ℕ) < 2 * k := j.isLt
      have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k - 2 * k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have heq : θ₀ + 2 * Real.pi * (((j : ℕ) + k) % (2 * k) : ℕ) / (2 * k : ℕ) =
          (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * k : ℕ)) - Real.pi := by
        rw [hmod, Nat.cast_sub (by omega)]
        push_cast
        field_simp [hk_pos.ne']
        ring
      rw [heq, Real.sin_sub_pi, mul_neg]

/-- For `2 ≤ k`, `0 < r`, and any `θ₀ : ℝ`, `(Polygon.regular (2 * k) 0 r θ₀).hull ℝ` is a
centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_hull_regular {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) : IsCenteredSymmetricConvexBody ((regular (2 * k) 0 r θ₀).hull ℝ) := by
  set poly := regular (2 * k) 0 r θ₀
  have hpoly : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_regular (by omega) 0 hr θ₀
  refine ⟨poly.convex_hull ℝ, poly.isCompact_hull.isClosed, poly.isBounded_hull, ?_, ?_⟩
  · rw [← regularCentroid_eq_zero (n := 2 * k) (by omega) r θ₀]
    exact hpoly.centroid_mem_interior_hull
  · intro x hx
    let negAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineMap
    have hneg_hull : -x ∈ (poly.map negAff).hull ℝ := by
      rw [hull_map]
      exact ⟨x, hx, rfl⟩
    have hsub : (poly.map negAff).hull ℝ ⊆ poly.hull ℝ := by
      rw [hull_def]
      refine convexHull_min ?_ (poly.convex_hull ℝ)
      rintro _ ⟨j, rfl⟩
      rw [map_apply]
      change -poly j ∈ poly.hull ℝ
      rw [neg_regular_zero_eq (by omega) r θ₀ j]
      exact poly.apply_mem_hull ℝ _
    exact hsub hneg_hull

/-- If the convex hull of a `(2 * k)`-gon in `EuclideanSpace ℝ (Fin 2)` is a centered symmetric
convex body, then `2 ≤ k` (neither `0`-gons nor `2`-gons have nonempty interior). -/
theorem two_le_of_isCenteredSymmetricConvexBody_hull {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hbody : IsCenteredSymmetricConvexBody (poly.hull ℝ)) : 2 ≤ k := by
  by_contra hlt
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · have hverts : poly.vertexSet = ∅ := by
      ext x
      simp only [mem_vertexSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
      intro j
      exact j.elim0
    have hhull : poly.hull ℝ = ∅ := by rw [hull_def, hverts, convexHull_empty]
    have h0 := hbody.zero_mem
    rw [hhull] at h0
    exact h0
  · classical
    let d : EuclideanSpace ℝ (Fin 2) := poly 1 - poly 0
    let u : EuclideanSpace ℝ (Fin 2) := if d = 0 then !₂[1, 0] else !₂[-d 1, d 0]
    have hu_ne : u ≠ 0 := by
      dsimp [u]
      split_ifs with hd
      · intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp at h0
      · intro h
        apply hd
        ext i
        fin_cases i
        · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
          simp only [Matrix.cons_val_zero, PiLp.zero_apply, neg_eq_zero] at h0
          exact h0
    have hu_orth : ⟪u, d⟫ = 0 := by
      dsimp [u]
      split_ifs with hd
      · simp [hd]
      · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        simp [d]
        ring
    have hu_eq : ⟪u, poly 1⟫ = ⟪u, poly 0⟫ := by
      have hsub : ⟪u, poly 1⟫ - ⟪u, poly 0⟫ = 0 := by
        rw [← inner_sub_right]
        exact hu_orth
      linarith
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫ = ⟪u, poly 0⟫} := by
      intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy, ← add_mul,
        hab, one_mul]
    have hsub : poly.hull ℝ ⊆ {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫ = ⟪u, poly 0⟫} := by
      rw [hull_def]
      refine convexHull_min ?_ hconv
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · rfl
      · exact hu_eq
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hbody.zero_mem_interior)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let t : ℝ := δ / (2 * ‖u‖)
    have ht_pos : 0 < t := div_pos hδ_pos (mul_pos two_pos hu_pos)
    have hmem_pos : t • u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp [t]
      have hmul : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp [hu_pos.ne']
      linarith
    have hmem_neg : -(t • u) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      dsimp [t]
      have hmul : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp [hu_pos.ne']
      linarith
    have hp := hsub (hball hmem_pos)
    have hn := hsub (hball hmem_neg)
    simp only [Set.mem_ofPred_eq, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hp hn
    have htu : t * ‖u‖ ^ 2 = 0 := by linarith
    exact (mul_pos ht_pos (sq_pos_of_pos hu_pos)).ne' htu

end CentroidAndSymmetry

/-! ### Scaling, Rotation, and Parameter Recovery -/

section ScalingAndRecovery

/-- Linear equivalence on `EuclideanSpace ℝ (Fin 2)` given by scaling by `s ≠ 0` and rotating
by angle `θ`. -/
noncomputable def scaleRotateLinearEquiv (s θ : ℝ) (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[s * (Real.cos θ * x 0 - Real.sin θ * x 1),
    s * (Real.sin θ * x 0 + Real.cos θ * x 1)]
  invFun y := !₂[s⁻¹ * (Real.cos θ * y 0 + Real.sin θ * y 1),
    s⁻¹ * (-Real.sin θ * y 0 + Real.cos θ * y 1)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs]
      linear_combination (x 0) * hcs
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs]
      linear_combination (x 1) * hcs
  right_inv y := by
    ext i
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs]
      linear_combination (y 0) * hcs
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs]
      linear_combination (y 1) * hcs

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin 2)` given by scaling by `s ≠ 0` and
rotating by angle `θ`. -/
noncomputable def scaleRotateEquiv (s θ : ℝ) (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := scaleRotateLinearEquiv s θ hs
  continuous_toFun :=
    (scaleRotateLinearEquiv s θ hs).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun :=
    (scaleRotateLinearEquiv s θ hs).symm.toLinearMap.continuous_of_finiteDimensional

/-- Coordinate evaluation of `scaleRotateEquiv`. -/
@[simp, grind =]
theorem scaleRotateEquiv_apply (s θ : ℝ) (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    scaleRotateEquiv s θ hs x i =
      if i = 0 then s * (Real.cos θ * x 0 - Real.sin θ * x 1)
      else s * (Real.sin θ * x 0 + Real.cos θ * x 1) := by
  fin_cases i <;> simp [scaleRotateEquiv, scaleRotateLinearEquiv]

/-- Inverse coordinate evaluation of `scaleRotateEquiv`. -/
@[simp, grind =]
theorem scaleRotateEquiv_symm_apply (s θ : ℝ) (hs : s ≠ 0) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    (scaleRotateEquiv s θ hs).symm y i =
      if i = 0 then s⁻¹ * (Real.cos θ * y 0 + Real.sin θ * y 1)
      else s⁻¹ * (-Real.sin θ * y 0 + Real.cos θ * y 1) := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> rfl

/-- Mapping `Polygon.regular n 0 r θ₁` by `scaleRotateEquiv s θ₂ hs` produces
`Polygon.regular n 0 (s * r) (θ₁ + θ₂)`. -/
theorem regular_map_scaleRotateEquiv (n : ℕ) (r s θ₁ θ₂ : ℝ) (hs : s ≠ 0) :
    (regular n 0 r θ₁).map (scaleRotateEquiv s θ₂ hs).toAffineMap =
      regular n 0 (s * r) (θ₁ + θ₂) := by
  ext j i
  rw [map_apply]
  change scaleRotateEquiv s θ₂ hs (regular n 0 r θ₁ j) i = regular n 0 (s * r) (θ₁ + θ₂) j i
  set α : ℝ := θ₁ + 2 * Real.pi * (j : ℕ) / n
  have hα : θ₁ + θ₂ + 2 * Real.pi * (j : ℕ) / n = θ₂ + α := by dsimp [α]; ring
  have hr0 : regular n 0 r θ₁ j 0 = r * Real.cos α := by simp [regular_apply, α]
  have hr1 : regular n 0 r θ₁ j 1 = r * Real.sin α := by simp [regular_apply, α]
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · rw [scaleRotateEquiv_apply, hr0, hr1, regular_apply, PiLp.zero_apply, zero_add]
    simp only [↓reduceIte, hα, Real.cos_add]
    ring
  · rw [scaleRotateEquiv_apply, hr0, hr1, regular_apply, PiLp.zero_apply, zero_add]
    simp only [Fin.reduceEq, ↓reduceIte, hα, Real.sin_add]
    ring

/-- The hull `(Polygon.regular n 0 r θ₀).hull ℝ` is the image of `(Polygon.regular n 0 2 0).hull ℝ`
under `scaleRotateEquiv (r / 2) θ₀`. -/
theorem hull_regular_eq_image_two (n : ℕ) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regular n 0 r θ₀).hull ℝ =
      scaleRotateEquiv (r / 2) θ₀ (by positivity) '' (regular n 0 2 0).hull ℝ := by
  have heq : regular n 0 r θ₀ =
      (regular n 0 2 0).map (scaleRotateEquiv (r / 2) θ₀ (by positivity)).toAffineMap := by
    rw [regular_map_scaleRotateEquiv, zero_add, show r / 2 * 2 = r by ring]
  conv_lhs => rw [heq, hull_map]
  rfl

private lemma centroid_reverse_eq {E : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (poly : Polygon E n) : Finset.univ.centroid ℝ poly.reverse = Finset.univ.centroid ℝ poly := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrev : poly.reverse = poly := Polygon.ext fun i ↦ i.elim0
    rw [hrev]
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [Finset.centroid_def ℝ, Finset.centroid_def ℝ,
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ hne),
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ hne)]
    have hrev_v : ∀ j : Fin n, poly.reverse j = poly (-j) := poly.reverse_apply
    simp_rw [hrev_v]
    exact Equiv.sum_comp (Equiv.neg (Fin n))
      (fun j ↦ (Finset.univ : Finset (Fin n)).centroidWeights ℝ j • poly j)

/-- Parameter recovery for regular `n`-gons (`2 ≤ n`) with centroid at `0` and positive perimeter:
`poly.hull ℝ` coincides with `(Polygon.regular n 0 r θ₀).hull ℝ` for some `r > 0` and `θ₀ : ℝ`. -/
theorem exists_regular_params_of_centroid_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hcent : Finset.univ.centroid ℝ poly = 0) (hperim : 0 < poly.perimeter) :
    ∃ r > 0, ∃ θ₀ : ℝ, poly.hull ℝ = (regular n 0 r θ₀).hull ℝ := by
  rw [isRegular_iff_exists_regular] at hreg
  rcases hreg with ⟨c, r, θ₀, hr, rfl⟩ | ⟨c, r, θ₀, hr, hrev⟩
  · have hc0 : c = 0 := by
      rw [← regularCentroid_eq_center hn c r θ₀, hcent]
    subst hc0
    have hr_pos : 0 < r := by
      refine hr.lt_of_ne' fun hr0 ↦ ?_
      subst hr0
      rw [perimeter_regular hn 0 le_rfl θ₀] at hperim
      simp at hperim
    exact ⟨r, hr_pos, θ₀, rfl⟩
  · have hhull : poly.hull ℝ = (regular n c r θ₀).hull ℝ := by
      rw [← hull_reverse, hrev]
    have hperim_eq : poly.perimeter = (regular n c r θ₀).perimeter := by
      rw [← perimeter_reverse, hrev]
    have hc0 : c = 0 := by
      rw [← regularCentroid_eq_center hn c r θ₀, ← hrev, centroid_reverse_eq, hcent]
    subst hc0
    have hr_pos : 0 < r := by
      refine hr.lt_of_ne' fun hr0 ↦ ?_
      subst hr0
      rw [perimeter_regular hn 0 le_rfl θ₀] at hperim_eq
      simp at hperim_eq
      linarith
    exact ⟨r, hr_pos, θ₀, hhull⟩

/-- Parameter recovery for regular `2 * k`-gons (`2 ≤ k`) whose convex hull is a centered
symmetric convex body: `poly.hull ℝ` coincides with `(Polygon.regular (2 * k) 0 r θ₀).hull ℝ` for
some `r > 0` and `θ₀ : ℝ`. -/
theorem exists_regular_params_of_isRegular {k : ℕ} (hk : 2 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hbody : IsCenteredSymmetricConvexBody (poly.hull ℝ)) :
    ∃ r > 0, ∃ θ₀ : ℝ, poly.hull ℝ = (regular (2 * k) 0 r θ₀).hull ℝ := by
  have hn : 3 ≤ 2 * k := by omega
  have recover_of_eq : ∀ {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ}
      {q : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)},
      0 ≤ r → q = regular (2 * k) c r θ₀ →
      IsCenteredSymmetricConvexBody (q.hull ℝ) →
      ∃ r' > 0, ∃ θ₀' : ℝ, q.hull ℝ = (regular (2 * k) 0 r' θ₀').hull ℝ := by
    intro c r θ₀ q hr hq hqbody
    subst hq
    have hr_pos : 0 < r := by
      refine hr.lt_of_ne' fun hr0 ↦ ?_
      subst hr0
      have hverts : (regular (2 * k) c 0 θ₀).vertexSet = {c} := by
        ext x
        simp only [mem_vertexSet_iff]
        refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by omega⟩, ?_⟩⟩
        · subst hj; ext i; simp [regular_apply]
        · rw [Set.mem_singleton_iff] at hx; subst hx; ext i; simp [regular_apply]
      have hhull_c : (regular (2 * k) c 0 θ₀).hull ℝ = {c} := by
        rw [hull_def, hverts, convexHull_singleton]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp hqbody.zero_mem_interior)
      have h1 : (!₂[δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
          ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, sq_abs, Real.sqrt_sq (by positivity : 0 ≤ δ / 2)]
        linarith
      have h2 : (!₂[-δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
          ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
        rw [abs_div, abs_neg, abs_of_pos hδ_pos, abs_of_pos two_pos]
        linarith
      have hc1 : (!₂[δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) = c := by
        simpa [hhull_c] using hball h1
      have hc2 : (!₂[-δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) = c := by
        simpa [hhull_c] using hball h2
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hc1.trans hc2.symm)
      simp at h0
      linarith
    let R := regular (2 * k) c r θ₀
    have hR : R.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
      isStrictlyPosConvex_regular hn c hr_pos θ₀
    have hR_inj : Function.Injective R := hR.injective
    have hR_neg_inj : Function.Injective (fun j ↦ -R j) := fun j₁ j₂ h ↦ hR_inj (neg_inj.mp h)
    have hneg_mem : ∀ j : Fin (2 * k), -R j ∈ R.vertexSet := fun j ↦ by
      rw [← hR.extremePoints_hull]
      exact hqbody.neg_mem_extremePoints_iff.mpr (hR.extremePoints_hull ▸ R.apply_mem_vertexSet j)
    let V : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image R
    let V' : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image (fun j ↦ -R j)
    have hV'_sub : V' ⊆ V := by
      intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨j, _, rfl⟩ := hx
      obtain ⟨j', hj'⟩ := hneg_mem j
      exact ⟨j', Finset.mem_univ j', hj'⟩
    have hcard : V.card ≤ V'.card := by
      rw [Finset.card_image_of_injective Finset.univ hR_inj,
        Finset.card_image_of_injective Finset.univ hR_neg_inj]
    have hVV' : V' = V := Finset.eq_of_subset_of_card_le hV'_sub hcard
    have hsum_eq : ∑ j : Fin (2 * k), R j = -∑ j : Fin (2 * k), R j := by
      have h1 : ∑ x ∈ V, x = ∑ j : Fin (2 * k), R j :=
        Finset.sum_image (fun j₁ _ j₂ _ h ↦ hR_inj h)
      have h2 : ∑ x ∈ V', x = ∑ j : Fin (2 * k), (-R j) :=
        Finset.sum_image (fun j₁ _ j₂ _ h ↦ hR_neg_inj h)
      calc ∑ j : Fin (2 * k), R j = ∑ x ∈ V, x := h1.symm
        _ = ∑ x ∈ V', x := by rw [hVV']
        _ = ∑ j : Fin (2 * k), (-R j) := h2
        _ = -∑ j : Fin (2 * k), R j := by rw [Finset.sum_neg_distrib]
    have hsum0 : ∑ j : Fin (2 * k), R j = 0 := by
      have h2 : (2 : ℝ) • (∑ j : Fin (2 * k), R j) = 0 := by
        rw [two_smul]
        nth_rw 2 [hsum_eq]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hc0 : c = 0 := by
      rw [← regularCentroid_eq_center (n := 2 * k) (by omega) c r θ₀]
      have hne : (Finset.univ : Finset (Fin (2 * k))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rw [Finset.centroid_def ℝ, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ hne)]
      simp only [Finset.centroidWeights_apply, Finset.card_fin, ← Finset.smul_sum]
      change ((2 * k : ℕ) : ℝ)⁻¹ • ∑ j : Fin (2 * k), R j = 0
      rw [hsum0, smul_zero]
    exact ⟨r, hr_pos, θ₀, by rw [hc0]⟩
  rw [isRegular_iff_exists_regular] at hreg
  rcases hreg with ⟨c, r, θ₀, hr, hpoly⟩ | ⟨c, r, θ₀, hr, hrev⟩
  · exact recover_of_eq hr hpoly hbody
  · have hrev_body : IsCenteredSymmetricConvexBody (poly.reverse.hull ℝ) := by
      rwa [hull_reverse]
    obtain ⟨r', hr', θ₀', hhull⟩ := recover_of_eq hr hrev hrev_body
    rw [hull_reverse] at hhull
    exact ⟨r', hr', θ₀', hhull⟩

/-- Linear-equivalence reduction of a centered symmetric regular `2 * k`-gon (`2 ≤ k`) to the
canonical regular `2 * k`-gon of circumradius `2` at angle `0`. -/
theorem exists_linearEquiv_hull_regular_two_of_isRegular {k : ℕ} (hk : 2 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hbody : IsCenteredSymmetricConvexBody (poly.hull ℝ)) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      poly.hull ℝ = e '' (regular (2 * k) 0 2 0).hull ℝ := by
  obtain ⟨r, hr_pos, θ₀, hhull⟩ := exists_regular_params_of_isRegular hk hreg hbody
  exact ⟨scaleRotateEquiv (r / 2) θ₀ (by positivity),
    hhull.trans (hull_regular_eq_image_two (2 * k) hr_pos θ₀)⟩

end ScalingAndRecovery

/-! ### Half-Plane Characterization of Canonical Regular `2 * k`-gons -/

section HalfPlaneCharacterization

/-- Outer unit normal vector to edge `j` of `Polygon.regular (2 * k) 0 r 0`, pointing at angle
`(2 * j + 1) * π / (2 * k)`. -/
noncomputable def regUnitNormal (k : ℕ) (j : Fin (2 * k)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * k)),
    Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * k))]

/-- Definitional unfolding of `regUnitNormal`. -/
theorem regUnitNormal_def (k : ℕ) (j : Fin (2 * k)) :
    regUnitNormal k j =
      !₂[Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * k)),
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * k))] := by rfl

/-- Coordinate evaluation of `regUnitNormal`. -/
@[simp, grind =]
theorem regUnitNormal_apply (k : ℕ) (j : Fin (2 * k)) (i : Fin 2) :
    regUnitNormal k j i =
      if i = 0 then Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * k))
      else Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * k)) := by
  fin_cases i <;> rfl

/-- Every `regUnitNormal k j` has Euclidean norm `1`. -/
@[simp]
theorem norm_regUnitNormal (k : ℕ) (j : Fin (2 * k)) : ‖regUnitNormal k j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, regUnitNormal_apply, regUnitNormal_apply]
  simp [Real.cos_sq_add_sin_sq]

/-- Inner product with `regUnitNormal k j` in coordinates. -/
theorem inner_regUnitNormal_eq (k : ℕ) (j : Fin (2 * k)) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪regUnitNormal k j, x⟫ =
      Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * k)) * x 0 +
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * k)) * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    regUnitNormal_apply, regUnitNormal_apply]
  simp [mul_comm]

private lemma regular_zero_finRotate_apply {k : ℕ} (hk : 1 ≤ k) (r : ℝ)
    (j : Fin (2 * k)) (i : Fin 2) :
    regular (2 * k) 0 r 0 (finRotate (2 * k) j) i =
      if i = 0 then r * Real.cos (2 * Real.pi * ((j : ℝ) + 1) / (2 * k))
      else r * Real.sin (2 * Real.pi * ((j : ℝ) + 1) / (2 * k)) := by
  rw [regular_apply, PiLp.zero_apply, zero_add, zero_add, Fin.coe_finRotate_eq_ite]
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp only [↓reduceIte]
    split_ifs with hj
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjn : (j : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hj
      have h2pi : 2 * Real.pi * ((j : ℝ) + 1) / (2 * k) = 2 * Real.pi := by
        rw [hjn]; field_simp [hk0]
      simp [h2pi]
    · simp [Nat.cast_add, Nat.cast_one]
  · simp only [Fin.reduceEq, ↓reduceIte]
    split_ifs with hj
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjn : (j : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hj
      have h2pi : 2 * Real.pi * ((j : ℝ) + 1) / (2 * k) = 2 * Real.pi := by
        rw [hjn]; field_simp [hk0]
      simp [h2pi]
    · simp [Nat.cast_add, Nat.cast_one]

private lemma areaForm_edgeVec_regular_zero {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    (j : Fin (2 * k)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm ((regular (2 * k) 0 r 0).edgeVec j)
        (x -ᵥ regular (2 * k) 0 r 0 j) =
      2 * r * Real.sin (Real.pi / (2 * k)) *
        (r * Real.cos (Real.pi / (2 * k)) - ⟪regUnitNormal k j, x⟫) := by
  set poly := regular (2 * k) 0 r 0
  set α : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * k)
  set δ : ℝ := Real.pi / (2 * k)
  have hα_sub : 0 + 2 * Real.pi * ((j : ℕ) : ℝ) / (2 * k) = α - δ := by
    dsimp [α, δ]; ring
  have hα_add : 2 * Real.pi * ((j : ℝ) + 1) / (2 * k) = α + δ := by
    dsimp [α, δ]; ring
  have h00 : poly j 0 = r * Real.cos (α - δ) := by
    simp [poly, regular_apply, hα_sub]
  have h01 : poly j 1 = r * Real.sin (α - δ) := by
    simp [poly, regular_apply, hα_sub]
  have h10 : poly (finRotate (2 * k) j) 0 = r * Real.cos (α + δ) := by
    simpa [poly, hα_add] using regular_zero_finRotate_apply (by omega) r j 0
  have h11 : poly (finRotate (2 * k) j) 1 = r * Real.sin (α + δ) := by
    simpa [poly, hα_add] using regular_zero_finRotate_apply (by omega) r j 1
  have he0 : poly.edgeVec j 0 = -2 * r * Real.sin α * Real.sin δ := by
    rw [edgeVec_def, vsub_eq_sub, PiLp.sub_apply, h10, h00, Real.cos_add, Real.cos_sub]
    ring
  have he1 : poly.edgeVec j 1 = 2 * r * Real.cos α * Real.sin δ := by
    rw [edgeVec_def, vsub_eq_sub, PiLp.sub_apply, h11, h01, Real.sin_add, Real.sin_sub]
    ring
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply,
    PiLp.sub_apply, he0, he1, h00, h01, inner_regUnitNormal_eq]
  change (-2 * r * Real.sin α * Real.sin δ) * (x 1 - r * Real.sin (α - δ)) -
      (2 * r * Real.cos α * Real.sin δ) * (x 0 - r * Real.cos (α - δ)) =
    2 * r * Real.sin δ * (r * Real.cos δ - (Real.cos α * x 0 + Real.sin α * x 1))
  have hcos_sub : Real.cos α * Real.cos (α - δ) + Real.sin α * Real.sin (α - δ) = Real.cos δ := by
    rw [← Real.cos_sub]
    ring_nf
  linear_combination 2 * r ^ 2 * Real.sin δ * hcos_sub

private lemma two_mul_sin_pi_div_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) :
    0 < 2 * r * Real.sin (Real.pi / (2 * k)) := by
  have hk_pos : (0 : ℝ) < 2 * k := by positivity
  have hlt : Real.pi / (2 * k) < Real.pi := by
    rw [div_lt_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi / (2 * k)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hk_pos) hlt
  positivity

/-- Half-plane characterization of `(Polygon.regular (2 * k) 0 r 0).hull ℝ` (`2 ≤ k`, `0 < r`). -/
theorem mem_hull_regular_iff {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (regular (2 * k) 0 r 0).hull ℝ ↔
      ∀ j : Fin (2 * k), ⟪regUnitNormal k j, x⟫ ≤ r * Real.cos (Real.pi / (2 * k)) := by
  have hstrict : (regular (2 * k) 0 r 0).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_regular (by omega) 0 hr 0
  rw [hstrict.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
  refine forall_congr' fun j ↦ ?_
  rw [mem_closedEdgeHalfPlane_iff, areaForm_edgeVec_regular_zero hk r j x,
    mul_nonneg_iff_of_pos_left (two_mul_sin_pi_div_pos hk hr), sub_nonneg]

/-- Half-plane characterization of `interior ((Polygon.regular (2 * k) 0 r 0).hull ℝ)`
(`2 ≤ k`, `0 < r`). -/
theorem mem_interior_hull_regular_iff {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ interior ((regular (2 * k) 0 r 0).hull ℝ) ↔
      ∀ j : Fin (2 * k), ⟪regUnitNormal k j, x⟫ < r * Real.cos (Real.pi / (2 * k)) := by
  have hstrict : (regular (2 * k) 0 r 0).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_regular (by omega) 0 hr 0
  rw [hstrict.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
  refine forall_congr' fun j ↦ ?_
  rw [mem_openEdgeHalfPlane_iff, areaForm_edgeVec_regular_zero hk r j x,
    mul_pos_iff_of_pos_left (two_mul_sin_pi_div_pos hk hr), sub_pos]

end HalfPlaneCharacterization

end Papers.arxiv_2301_13695
