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

public import Papers.arxiv_2301_13695.RegularPolygonSetup
public import Papers.arxiv_2301_13695.SzlamTheory

import Papers.arxiv_2301_13695.EighteenTwentyGon
import Papers.arxiv_2301_13695.FourGon
import Papers.arxiv_2301_13695.SixEightGon
import Papers.arxiv_2301_13695.SzlamCounterexamples
import Papers.arxiv_2301_13695.TenFourteenSixteenGon
import Papers.arxiv_2301_13695.TwelveGon
import Papers.arxiv_2301_13695.TwentyTwoGon

/-!
# Main Theorem, Asymmetric Ramsey Corollary, Affine Invariance, and Non-Vacuity

Synthesis of all ten even regular polygon cases (`k = 2, 3, ..., 11`, i.e., `4`-gon through
`22`-gon) with linear/affine invariance and Section 4 Ramsey theory to establish the headline
results of Panna Gehér, *Note on the chromatic number of Minkowski planes: the regular polygon
case* (`arXiv:2301.13695v1`):

* **Affine invariance of Minkowski planes**: any affine equivalence mapping a polygon onto a
  centered symmetric convex body reduces to a continuous linear equivalence on centered symmetric
  convex bodies (`affineEquiv_apply_zero_eq_zero`, `exists_linearEquiv_of_affineEquiv_body`,
  `exists_regularColoring_iff_of_affineEquiv`,
  `chromaticNumber_minkowskiNormedSpace_eq_of_affineEquiv`,
  `szlamNumber_minkowskiNormedSpace_eq_of_affineEquiv`).
* **Main Theorem (`theorem_one`)**: for any regular `2 * k`-gon (`k ≤ 11`) whose convex hull is a
  centered symmetric convex body in `EuclideanSpace ℝ (Fin 2)`, the Minkowski plane admits a
  regular proper `6`-coloring and has chromatic number at most `6` (plus canonical
  `Polygon.regular` form `theorem_one_regular` and general affine-image form `theorem_one_affine`).
* **Asymmetric Ramsey Corollary (`corollary_one`)**: for any regular `2 * k`-gon (`k ≤ 11`) whose
  convex hull is a centered symmetric convex body in `EuclideanSpace ℝ (Fin 2)`, there exist a
  `6`-point configuration `K` and a red-blue coloring `(R, Rᶜ)` such that `R` avoids unit
  `C`-distance and `Rᶜ` avoids all translates of `K`, whence `szlamNumber ≤ 5` (plus canonical
  form `corollary_one_regular` and affine-image form `corollary_one_affine`).
* **Non-triviality lower bounds and intended-domain non-vacuity**: `two_le_chromaticNumber_normed`,
  `one_le_szlamNumber_minkowski`, `nonvacuity_dodecagon`, and `nonvacuity_twenty_two_gon`.

## Main declarations

* `minkowski_isLeast_norm_nonneg_smul`
* `affineEquiv_apply_zero_eq_zero`, `exists_linearEquiv_of_affineEquiv_body`,
  `exists_regularColoring_iff_of_affineEquiv`,
  `chromaticNumber_minkowskiNormedSpace_eq_of_affineEquiv`,
  `szlamNumber_minkowskiNormedSpace_eq_of_affineEquiv`.
* `exists_regularColoring_canonical_regular`
* `theorem_one`, `theorem_one_regular`, `theorem_one_affine`
* `corollary_one`, `corollary_one_regular`, `corollary_one_affine`
* `two_le_chromaticNumber_normed`, `one_le_szlamNumber_minkowski`, `nonvacuity_dodecagon`,
  `nonvacuity_twenty_two_gon`

## Source correspondence

* `szines.tex` (`arXiv:2301.13695v1`):
  * Section 1, lines 165--172: Minkowski norm minimum formula and affine invariance for images of
    regular polygons.
  * Section 1, lines 234--236: Main Theorem on regular `6`-colorings and
    `χ(ℝ², C) ≤ 6` for regular `2k`-gons with `k ≤ 11`.
  * Section 4, lines 466--469: Unlabelled Corollary on `6`-point configurations and red-blue
    colorings for regular `2k`-gons with `k ≤ 11`.

## Formalization Notes

None in the statements of Theorem 1 or the Section 4 Corollary (see `SzlamTheory`,
`SzlamCounterexamples`, and `TwentyTwoGon` for the Section 4 and Appendix formalization notes).
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Nonnegative Gauge Minimum and General Affine Invariance -/

section AffineInvariance

/-- For every `x : MinkowskiNormedSpace K hK` (including `x = 0`), `‖x‖` is the least nonnegative
scalar `r ≥ 0` satisfying `x.ofMinkowski ∈ r • K`. -/
theorem minkowski_isLeast_norm_nonneg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {hK : IsCenteredSymmetricConvexBody K} (x : MinkowskiNormedSpace K hK) :
    IsLeast {r : ℝ | 0 ≤ r ∧ x.ofMinkowski ∈ r • K} ‖x‖ :=
  ⟨⟨norm_nonneg x, minkowski_mem_norm_smul x⟩,
    fun _ ⟨hr, hmem⟩ ↦ minkowski_norm_le_of_mem_smul hr hmem⟩

private lemma affineEquiv_apply_eq_linear_add_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ᵃ[ℝ] F) (x : E) :
    f x = f.linear x + f 0 := by
  simpa [vadd_eq_add] using f.map_vadd 0 x

/-- Any affine equivalence mapping a centered symmetric convex body `K₁` onto a centered symmetric
convex body `K₂` fixes the origin (`f 0 = 0`). -/
theorem affineEquiv_apply_zero_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E ≃ᵃ[ℝ] F)
    {K₁ : Set E} (hK₁ : IsCenteredSymmetricConvexBody K₁)
    {K₂ : Set F} (hK₂ : IsCenteredSymmetricConvexBody K₂) (hK : K₂ = f '' K₁) :
    f 0 = 0 := by
  set c : F := f 0
  have hstep : ∀ y ∈ K₂, y + (2 : ℝ) • c ∈ K₂ := by
    intro y hy
    have hneg_y : -y ∈ K₂ := hK₂.neg_mem hy
    rw [hK] at hneg_y
    obtain ⟨x, hx, hfx⟩ := hneg_y
    have hfx_eq : f.linear x + c = -y := by
      rwa [affineEquiv_apply_eq_linear_add_zero f x] at hfx
    have hfnx_mem : f (-x) ∈ K₂ := by
      rw [hK]
      exact ⟨-x, hK₁.neg_mem hx, rfl⟩
    have hfnx_eq : f (-x) = y + (2 : ℝ) • c := by
      rw [affineEquiv_apply_eq_linear_add_zero f (-x), map_neg, two_smul,
        eq_sub_of_add_eq hfx_eq]
      abel
    rwa [← hfnx_eq]
  have hiter : ∀ m : ℕ, (m : ℝ) • ((2 : ℝ) • c) ∈ K₂ := by
    intro m
    induction m with
    | zero => simpa using hK₂.zero_mem
    | succ m ih =>
      have hnext := hstep _ ih
      rwa [Nat.cast_succ, add_smul, one_smul]
  by_contra hc_ne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : F)).mp hK₂.isBounded
  have h2c_pos : 0 < ‖(2 : ℝ) • c‖ :=
    norm_pos_iff.mpr (smul_ne_zero two_ne_zero hc_ne)
  obtain ⟨m, hm⟩ := exists_nat_gt (max R 0 / ‖(2 : ℝ) • c‖)
  have hm_mem : ‖(m : ℝ) • ((2 : ℝ) • c)‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR (hiter m)
  have hm_gt : R < ‖(m : ℝ) • ((2 : ℝ) • c)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
    have hdiv : max R 0 < (m : ℝ) * ‖(2 : ℝ) • c‖ := (div_lt_iff₀ h2c_pos).mp hm
    exact (le_max_left R 0).trans_lt hdiv
  exact hm_gt.not_ge hm_mem

/-- On finite-dimensional real normed spaces, any affine equivalence mapping a centered symmetric
convex body `K₁` onto a centered symmetric convex body `K₂` agrees with a continuous linear
equivalence mapping `K₁` onto `K₂`. -/
theorem exists_linearEquiv_of_affineEquiv_body {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E ≃ᵃ[ℝ] F)
    {K₁ : Set E} (hK₁ : IsCenteredSymmetricConvexBody K₁)
    {K₂ : Set F} (hK₂ : IsCenteredSymmetricConvexBody K₂) (hK : K₂ = f '' K₁) :
    ∃ e : E ≃L[ℝ] F, (∀ x : E, e x = f x) ∧ K₂ = e '' K₁ := by
  have hf0 : f 0 = 0 := affineEquiv_apply_zero_eq_zero f hK₁ hK₂ hK
  let e : E ≃L[ℝ] F :=
    { toLinearEquiv := f.linear
      continuous_toFun := f.linear.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := f.linear.symm.toLinearMap.continuous_of_finiteDimensional }
  have he_eq : ∀ x : E, e x = f x := fun x ↦ by
    rw [affineEquiv_apply_eq_linear_add_zero f x, hf0, add_zero]
    rfl
  refine ⟨e, he_eq, ?_⟩
  rw [hK]
  ext y
  simp [he_eq]

/-- Affine equivalences between finite-dimensional centered symmetric convex bodies preserve
existence of regular proper `m`-colorings. -/
theorem exists_regularColoring_iff_of_affineEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E ≃ᵃ[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = f '' K₁) (m : ℕ) :
    (∃ c : (unitDistGraph (MinkowskiNormedSpace K₁ hK₁)).Coloring (Fin m),
        IsRegularColoring (c : MinkowskiNormedSpace K₁ hK₁ → Fin m)) ↔
      (∃ c : (unitDistGraph (MinkowskiNormedSpace K₂ hK₂)).Coloring (Fin m),
        IsRegularColoring (c : MinkowskiNormedSpace K₂ hK₂ → Fin m)) := by
  obtain ⟨e, -, heK⟩ := exists_linearEquiv_of_affineEquiv_body f hK₁ hK₂ hK
  exact exists_regularColoring_iff_of_linearEquiv e heK m

/-- Affine equivalences between finite-dimensional centered symmetric convex bodies preserve the
chromatic number of the Minkowski unit-distance graph. -/
theorem chromaticNumber_minkowskiNormedSpace_eq_of_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E ≃ᵃ[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = f '' K₁) :
    (unitDistGraph (MinkowskiNormedSpace K₁ hK₁)).chromaticNumber =
      (unitDistGraph (MinkowskiNormedSpace K₂ hK₂)).chromaticNumber := by
  obtain ⟨e, -, heK⟩ := exists_linearEquiv_of_affineEquiv_body f hK₁ hK₂ hK
  exact chromaticNumber_minkowskiNormedSpace_eq_of_linearEquiv e heK

/-- Affine equivalences between finite-dimensional centered symmetric convex bodies preserve the
Szlam number of the Minkowski space. -/
theorem szlamNumber_minkowskiNormedSpace_eq_of_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E ≃ᵃ[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = f '' K₁) :
    szlamNumber (MinkowskiNormedSpace K₁ hK₁) = szlamNumber (MinkowskiNormedSpace K₂ hK₂) := by
  obtain ⟨e, -, heK⟩ := exists_linearEquiv_of_affineEquiv_body f hK₁ hK₂ hK
  exact szlamNumber_eq_of_addIsometryEquiv
    (isometryEquivOfLinearEquiv (hK₁ := hK₁) (hK₂ := hK₂) e heK)
    (isometryEquivOfLinearEquiv_map_add e heK)

end AffineInvariance

/-! ### Canonical Regular `2 * k`-gon Dispatch (`2 ≤ k ≤ 11`) and Main Theorem -/

section MainTheorem

/-- Unified canonical-case dispatch: for every `k` with `2 ≤ k` and `k ≤ 11`, the Minkowski plane
whose unit ball is `(Polygon.regular (2 * k) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_canonical_regular {k : ℕ} (hk₂ : 2 ≤ k) (hk₁₁ : k ≤ 11) :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular hk₂ two_pos 0))).Coloring (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk₂ two_pos 0) → Fin 6) := by
  have hk_cases :
      k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_regularColoring_four_gon
  · exact exists_regularColoring_six_gon
  · exact exists_regularColoring_eight_gon
  · exact exists_regularColoring_ten_gon
  · exact exists_regularColoring_twelve_gon
  · exact exists_regularColoring_fourteen_gon
  · exact exists_regularColoring_sixteen_gon
  · exact exists_regularColoring_eighteen_gon
  · exact exists_regularColoring_twenty_gon
  · exact exists_regularColoring_twenty_two_gon

/-- **Main Theorem**: Let `poly` be a regular `(2 * k)`-gon in `EuclideanSpace ℝ (Fin 2)` with
`k ≤ 11` (at most `22` vertices) whose convex hull `poly.hull ℝ` is a centered symmetric convex
body. Then the Minkowski plane `MinkowskiNormedSpace (poly.hull ℝ) hC` admits a regular proper
`6`-coloring such that no two points at unit Minkowski distance share a color, and its unit-distance
chromatic number satisfies `χ ≤ 6`. -/
theorem theorem_one {k : ℕ} (hk : k ≤ 11)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hC : IsCenteredSymmetricConvexBody (poly.hull ℝ)) :
    (∃ c : (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).Coloring (Fin 6),
        IsRegularColoring (c : MinkowskiNormedSpace (poly.hull ℝ) hC → Fin 6)) ∧
      (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).chromaticNumber ≤ 6 := by
  have hk₂ : 2 ≤ k := two_le_of_isCenteredSymmetricConvexBody_hull hC
  obtain ⟨e, he⟩ := exists_linearEquiv_hull_regular_two_of_isRegular hk₂ hreg hC
  obtain ⟨c, hc⟩ :=
    (exists_regularColoring_iff_of_linearEquiv
      (hK₁ := isCenteredSymmetricConvexBody_hull_regular hk₂ two_pos 0)
      (hK₂ := hC) e he 6).mp (exists_regularColoring_canonical_regular hk₂ hk)
  exact ⟨⟨c, hc⟩, Colorable.chromaticNumber_le ⟨c⟩⟩

/-- Explicit parameterized form of the Main Theorem for `Polygon.regular (2 * k) 0 r θ₀` (`2 ≤ k`,
`k ≤ 11`, `0 < r`, `θ₀ : ℝ`). -/
theorem theorem_one_regular {k : ℕ} (hk₂ : 2 ≤ k) (hk₁₁ : k ≤ 11) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    (∃ c : (unitDistGraph
          (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀))).Coloring (Fin 6),
        IsRegularColoring
          (c : MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
              (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀) → Fin 6)) ∧
      (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀))).chromaticNumber ≤ 6 :=
  theorem_one hk₁₁ (isRegular_regular (2 * k) 0 hr.le θ₀)
    (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀)

private lemma exists_affineImage_regular_two {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCenteredSymmetricConvexBody C)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hCf : C = f '' poly.hull ℝ) :
    2 ≤ k ∧ ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      C = g '' (regular (2 * k) 0 2 0).hull ℝ := by
  have hC_map : C = (poly.map f.toAffineMap).hull ℝ := by
    rw [hCf, hull_map]
    rfl
  have hk₂ : 2 ≤ k := two_le_of_isCenteredSymmetricConvexBody_hull (hC_map ▸ hC)
  have recover_shift : ∀ {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ},
      0 ≤ r → poly.hull ℝ = (regular (2 * k) c r θ₀).hull ℝ →
      ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        C = g '' (regular (2 * k) 0 2 0).hull ℝ := by
    intro c r θ₀ hr hhull
    have hr_pos : 0 < r := by
      refine hr.lt_of_ne' fun hr0 ↦ ?_
      subst hr0
      have hverts : (regular (2 * k) c 0 θ₀).vertexSet = {c} := by
        ext x
        simp only [mem_vertexSet_iff]
        refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by omega⟩, ?_⟩⟩
        · subst hj; ext i; simp [regular_apply]
        · rw [Set.mem_singleton_iff] at hx; subst hx; ext i; simp [regular_apply]
      have hsingle : C = {f c} := by
        rw [hCf, hhull, hull_def, hverts, convexHull_singleton, Set.image_singleton]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp hC.zero_mem_interior)
      have hp : (!₂[δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
          ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, sq_abs, Real.sqrt_sq (by positivity : 0 ≤ δ / 2)]
        linarith
      have hn : (!₂[-δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
          ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
        rw [abs_div, abs_neg, abs_of_pos hδ_pos, abs_of_pos two_pos]
        linarith
      have hc1 : (!₂[δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) = f c := by
        simpa [hsingle] using hball hp
      have hc2 : (!₂[-δ / 2, 0] : EuclideanSpace ℝ (Fin 2)) = f c := by
        simpa [hsingle] using hball hn
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hc1.trans hc2.symm)
      simp at h0
      linarith
    let τ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      AffineEquiv.vaddConst ℝ c
    have hshift : regular (2 * k) c r θ₀ = (regular (2 * k) 0 r θ₀).map τ.toAffineMap := by
      ext j i
      simp [τ, regular_apply, vadd_eq_add, add_comm]
    let sr : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (scaleRotateEquiv (r / 2) θ₀ (by positivity)).toLinearEquiv.toAffineEquiv
    refine ⟨(sr.trans τ).trans f, ?_⟩
    rw [hCf, hhull, hshift, hull_map, show ⇑τ.toAffineMap = ⇑τ from rfl,
      hull_regular_eq_image_two (2 * k) hr_pos θ₀]
    ext y
    simp [sr]
  rw [isRegular_iff_exists_regular] at hreg
  rcases hreg with ⟨c, r, θ₀, hr, rfl⟩ | ⟨c, r, θ₀, hr, hrev⟩
  · exact ⟨hk₂, recover_shift hr rfl⟩
  · exact ⟨hk₂, recover_shift hr (by rw [← hull_reverse, hrev])⟩

/-- **Affine-Invariant Main Theorem**: If a centered symmetric convex body
`C : Set (EuclideanSpace ℝ (Fin 2))` is the image under an affine equivalence
`f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)` of the convex hull of a regular
`(2 * k)`-gon with `k ≤ 11` (not necessarily centered at `0`), then `MinkowskiNormedSpace C hC`
admits a regular proper `6`-coloring and satisfies `χ ≤ 6`. -/
theorem theorem_one_affine {k : ℕ} (hk : k ≤ 11)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCenteredSymmetricConvexBody C)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hCf : C = f '' poly.hull ℝ) :
    (∃ c : (unitDistGraph (MinkowskiNormedSpace C hC)).Coloring (Fin 6),
        IsRegularColoring (c : MinkowskiNormedSpace C hC → Fin 6)) ∧
      (unitDistGraph (MinkowskiNormedSpace C hC)).chromaticNumber ≤ 6 := by
  obtain ⟨hk₂, g, hCg⟩ := exists_affineImage_regular_two hreg hC f hCf
  obtain ⟨c, hc⟩ :=
    (exists_regularColoring_iff_of_affineEquiv
      (hK₁ := isCenteredSymmetricConvexBody_hull_regular hk₂ two_pos 0)
      (hK₂ := hC) g hCg 6).mp (exists_regularColoring_canonical_regular hk₂ hk)
  exact ⟨⟨c, hc⟩, Colorable.chromaticNumber_le ⟨c⟩⟩

end MainTheorem

/-! ### Asymmetric Ramsey Corollary (Section 4) -/

section RamseyCorollary

/-- **Asymmetric Ramsey Corollary**: Let `poly` be a regular `(2 * k)`-gon in
`EuclideanSpace ℝ (Fin 2)` with `k ≤ 11` whose convex hull `poly.hull ℝ` is a centered symmetric
convex body. Then there exist a `6`-point configuration `K` and a red-blue coloring `(R, Rᶜ)` of the
Minkowski plane `MinkowskiNormedSpace (poly.hull ℝ) hC` such that no two points of `R` lie at unit
Minkowski distance and `Rᶜ` avoids all translates of `K`; consequently its Szlam number is at most
`5`. -/
theorem corollary_one {k : ℕ} (hk : k ≤ 11)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hC : IsCenteredSymmetricConvexBody (poly.hull ℝ)) :
    (∃ (K : Finset (MinkowskiNormedSpace (poly.hull ℝ) hC))
        (R : Set (MinkowskiNormedSpace (poly.hull ℝ) hC)),
        K.card = 6 ∧ AvoidsUnitDist R ∧
          AvoidsAllTranslates Rᶜ (K : Set (MinkowskiNormedSpace (poly.hull ℝ) hC))) ∧
      szlamNumber (MinkowskiNormedSpace (poly.hull ℝ) hC) ≤ 5 := by
  obtain ⟨⟨c, hc⟩, -⟩ := theorem_one hk hreg hC
  obtain ⟨hKR, hlt⟩ := szlam_two_exists c hc
  exact ⟨hKR, Nat.lt_succ_iff.mp hlt⟩

/-- Explicit parameterized form of the Asymmetric Ramsey Corollary for
`Polygon.regular (2 * k) 0 r θ₀` (`2 ≤ k`, `k ≤ 11`, `0 < r`, `θ₀ : ℝ`). -/
theorem corollary_one_regular {k : ℕ} (hk₂ : 2 ≤ k) (hk₁₁ : k ≤ 11) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    (∃ (K : Finset (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀)))
        (R : Set (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀))),
        K.card = 6 ∧ AvoidsUnitDist R ∧
          AvoidsAllTranslates Rᶜ
            (K : Set (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
              (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀)))) ∧
      szlamNumber (MinkowskiNormedSpace ((regular (2 * k) 0 r θ₀).hull ℝ)
        (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀)) ≤ 5 :=
  corollary_one hk₁₁ (isRegular_regular (2 * k) 0 hr.le θ₀)
    (isCenteredSymmetricConvexBody_hull_regular hk₂ hr θ₀)

/-- Affine-invariant form of the Asymmetric Ramsey Corollary for any centered symmetric convex body
`C = f '' poly.hull ℝ` that is an affine image of a regular `(2 * k)`-gon with `k ≤ 11`. -/
theorem corollary_one_affine {k : ℕ} (hk : k ≤ 11)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCenteredSymmetricConvexBody C)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hCf : C = f '' poly.hull ℝ) :
    (∃ (K : Finset (MinkowskiNormedSpace C hC)) (R : Set (MinkowskiNormedSpace C hC)),
        K.card = 6 ∧ AvoidsUnitDist R ∧
          AvoidsAllTranslates Rᶜ (K : Set (MinkowskiNormedSpace C hC))) ∧
      szlamNumber (MinkowskiNormedSpace C hC) ≤ 5 := by
  obtain ⟨⟨c, hc⟩, -⟩ := theorem_one_affine hk hreg hC f hCf
  obtain ⟨hKR, hlt⟩ := szlam_two_exists c hc
  exact ⟨hKR, Nat.lt_succ_iff.mp hlt⟩

end RamseyCorollary

/-! ### Nontriviality Lower Bounds and Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma exists_norm_eq_one_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
    inv_mul_cancel₀ hv_pos.ne']⟩

/-- Every nontrivial real normed space contains two points at unit distance and therefore has
unit-distance chromatic number at least `2`. -/
theorem two_le_chromaticNumber_normed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : 2 ≤ (unitDistGraph E).chromaticNumber := by
  obtain ⟨u, hu⟩ := exists_norm_eq_one_of_nontrivial (E := E)
  have hadj : (unitDistGraph E).Adj u 0 := by
    rw [unitDistGraph_adj, dist_zero_right]
    exact hu
  have hnot1 : ¬ (unitDistGraph E).Colorable 1 := by
    rintro ⟨c⟩
    exact c.valid hadj (Subsingleton.elim (c u) (c 0))
  by_contra hlt
  push Not at hlt
  have hlt' : (unitDistGraph E).chromaticNumber < ((1 : ℕ) : ℕ∞) + 1 := hlt
  have hle1 : (unitDistGraph E).chromaticNumber ≤ 1 := by
    simpa using ENat.lt_natCast_add_one_iff.mp hlt'
  exact hnot1 ((SimpleGraph.chromaticNumber_le_iff_colorable (n := 1)).mp hle1)

/-- Every finite-dimensional Minkowski space `MinkowskiNormedSpace K hK` in dimension `1 ≤ n` has
`1 ≤ szlamNumber`. -/
theorem one_le_szlamNumber_minkowski {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCenteredSymmetricConvexBody K) :
    1 ≤ szlamNumber (MinkowskiNormedSpace K hK) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h
    simp at h0
  obtain ⟨u, hu⟩ := exists_norm_eq_one_of_nontrivial (E := MinkowskiNormedSpace K hK)
  have hram1 : RamseyTranslateProperty (MinkowskiNormedSpace K hK) 1 := by
    rw [ramseyTranslateProperty_iff]
    intro S hS R
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
    · right
      rw [avoidsAllTranslates_iff]
      intro hAv
      exact hAv 0 (by simp)
    · have hS_eq : S = {a} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ ?_⟩
        by_contra hba
        have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨b, hb, a, ha, hba⟩
        omega
      subst hS_eq
      by_cases hAv : AvoidsAllTranslates Rᶜ ({a} : Set (MinkowskiNormedSpace K hK))
      · left
        rw [avoidsUnitDist_iff]
        intro hR
        have hall : ∀ x : MinkowskiNormedSpace K hK, x ∈ R := fun x ↦ by
          have hnot := (avoidsAllTranslates_iff _ _).mp hAv (x - a)
          rw [Set.subset_def] at hnot
          push Not at hnot
          obtain ⟨_, ⟨y, hy, rfl⟩, hyR⟩ := hnot
          rw [Set.mem_singleton_iff] at hy
          subst hy
          simpa using hyR
        exact hR u (hall u) 0 (hall 0) (by rwa [dist_zero_right])
      · exact Or.inr (by simpa using hAv)
  exact (isGreatest_szlamNumber_minkowski K hK).2 hram1

/-- Intended-domain joint non-vacuity witness on the regular dodecagon (`2 * 6 = 12`): verifies
jointly that `(Polygon.regular (2 * 6) 0 2 0)` is regular, its hull is a centered symmetric convex
body, its Minkowski plane admits a regular proper `6`-coloring with `2 ≤ χ ≤ 6`, and its Szlam
number satisfies `1 ≤ szlamNumber ≤ 5`. -/
theorem nonvacuity_dodecagon :
    let poly := regular (2 * 6) 0 2 0
    let hC := isCenteredSymmetricConvexBody_hull_regular (k := 6) (by decide) two_pos 0
    poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      (∃ c : (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).Coloring (Fin 6),
        IsRegularColoring (c : MinkowskiNormedSpace (poly.hull ℝ) hC → Fin 6)) ∧
      2 ≤ (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).chromaticNumber ∧
      (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).chromaticNumber ≤ 6 ∧
      1 ≤ szlamNumber (MinkowskiNormedSpace (poly.hull ℝ) hC) ∧
      szlamNumber (MinkowskiNormedSpace (poly.hull ℝ) hC) ≤ 5 := by
  dsimp only
  have hreg := isRegular_regular (2 * 6) 0 zero_le_two 0
  have hC := isCenteredSymmetricConvexBody_hull_regular (k := 6) (by decide) two_pos 0
  obtain ⟨hcol, hchi_le⟩ := theorem_one (k := 6) (by decide) hreg hC
  obtain ⟨-, hsz_le⟩ := corollary_one (k := 6) (by decide) hreg hC
  exact ⟨hreg, hcol, two_le_chromaticNumber_normed _, hchi_le,
    one_le_szlamNumber_minkowski (by decide) _ hC, hsz_le⟩

/-- Intended-domain joint non-vacuity witness on the extremal regular `22`-gon (`2 * 11 = 22`):
verifies jointly that `(Polygon.regular (2 * 11) 0 2 0)` is regular, its hull is a centered
symmetric convex body, its Minkowski plane admits a regular proper `6`-coloring with `2 ≤ χ ≤ 6`,
and its Szlam number satisfies `1 ≤ szlamNumber ≤ 5`. -/
theorem nonvacuity_twenty_two_gon :
    let poly := regular (2 * 11) 0 2 0
    let hC := isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0
    poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      (∃ c : (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).Coloring (Fin 6),
        IsRegularColoring (c : MinkowskiNormedSpace (poly.hull ℝ) hC → Fin 6)) ∧
      2 ≤ (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).chromaticNumber ∧
      (unitDistGraph (MinkowskiNormedSpace (poly.hull ℝ) hC)).chromaticNumber ≤ 6 ∧
      1 ≤ szlamNumber (MinkowskiNormedSpace (poly.hull ℝ) hC) ∧
      szlamNumber (MinkowskiNormedSpace (poly.hull ℝ) hC) ≤ 5 := by
  dsimp only
  have hreg := isRegular_regular (2 * 11) 0 zero_le_two 0
  have hC := isCenteredSymmetricConvexBody_hull_regular (k := 11) (by decide) two_pos 0
  obtain ⟨hcol, hchi_le⟩ := theorem_one (k := 11) (by decide) hreg hC
  obtain ⟨-, hsz_le⟩ := corollary_one (k := 11) (by decide) hreg hC
  exact ⟨hreg, hcol, two_le_chromaticNumber_normed _, hchi_le,
    one_le_szlamNumber_minkowski (by decide) _ hC, hsz_le⟩

end NonVacuity

end Papers.arxiv_2301_13695
