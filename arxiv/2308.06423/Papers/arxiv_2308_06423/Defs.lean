module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusong Deng, Iwan Praton, "Equidissections
   of darts", arXiv:2308.06423, https://arxiv.org/abs/2308.06423. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Equidissection

import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Foundational Definitions, Region Characterizations, and Affine Equivalence for Darts and Kites

Foundational geometric definitions, Jordan enclosed region characterizations, affine equivalence,
area-proportional dissection refinement, and positive even equidissection spectrum results for
darts $D(a)$ and kites / nonconvex kites $Q(a)$ (with boundary cyclic order
$(0, 0), (1, 0), (a, a), (0, 1)$, and $0 < a' < 1/2$ for the affine image of $D(a)$) in
`EuclideanSpace ℝ (Fin 2)` from Yusong Deng and Iwan Praton, *Equidissections of darts*
(`main.tex`, `arXiv:2308.06423`).

## Main declarations

* **The dart $D(a)$**:
  `Papers.arxiv_2308_06423.Polygon.dart`, `dart_def`, `dart_zero`, `dart_one`, `dart_two`,
  `dart_three`, `signedArea_dart`, `isSimple_dart`,
  `isPositivelyOriented_map_planeToComplexL2_dart`, `measureReal_enclosedRegion_dart`,
  `dartRegion`, `dartRegion_def`, `mem_dartRegion_iff`, `dartTopTri`, `dartTopTri_def`,
  `dartTopTri_zero`, `dartTopTri_one`, `dartTopTri_two`, `dartTopTri_volume`, `dartBotTri`,
  `dartBotTri_def`, `dartBotTri_zero`, `dartBotTri_one`, `dartBotTri_two`, `dartBotTri_volume`,
  `enclosedRegion_dart_eq_union`, `enclosedRegion_dart`,
  `closedInterior_subset_dartRegion_of_top`, `closedInterior_subset_dartRegion_of_bot`,
  `closedInterior_subset_dartRegion_of_affine_cut`, `one_notMem_equidissectionSpectrum_dart`,
  `two_mem_equidissectionSpectrum_dart`, `even_mem_equidissectionSpectrum_dart`.
* **The kite / nonconvex kite $Q(a)$**:
  `Papers.arxiv_2308_06423.Polygon.kiteDart`, `kiteDart_def`, `kiteDart_zero`, `kiteDart_one`,
  `kiteDart_two`, `kiteDart_three`, `signedArea_kiteDart`, `isSimple_kiteDart`,
  `isPositivelyOriented_map_planeToComplexL2_kiteDart`, `measureReal_enclosedRegion_kiteDart`,
  `kiteBotTri`, `kiteBotTri_def`, `kiteBotTri_zero`, `kiteBotTri_one`, `kiteBotTri_two`,
  `kiteBotTri_volume`, `kiteTopTri`, `kiteTopTri_def`, `kiteTopTri_zero`, `kiteTopTri_one`,
  `kiteTopTri_two`, `kiteTopTri_volume`, `kiteDartNonconvexRegion`,
  `kiteDartNonconvexRegion_def`, `mem_kiteDartNonconvexRegion_iff`, `kiteDartConvexRegion`,
  `kiteDartConvexRegion_def`, `mem_kiteDartConvexRegion_iff`, `enclosedRegion_kiteDart_eq_union`,
  `enclosedRegion_kiteDart_of_lt_half`, `enclosedRegion_kiteDart_of_half_lt`,
  `closedInterior_subset_kiteDart_of_bot_half`, `closedInterior_subset_kiteDart_of_top_tri`,
  `closedInterior_subset_kiteDart_of_bot_tri`, `closedInterior_subset_kiteDart_of_convex`,
  `enclosedRegion_kiteDart_mono`, `two_mem_equidissectionSpectrum_kiteDart`,
  `even_mem_equidissectionSpectrum_kiteDart`,
  `one_notMem_equidissectionSpectrum_kiteDart_of_lt_half`.
* **Affine equivalence between $D(a)$ and $Q(a')$**:
  `Papers.arxiv_2308_06423.Polygon.dartToKiteDartAffine`, `dartToKiteDartAffine_def`,
  `dartToKiteDartAffine_apply`, `dartToKiteDartAffine_apply_zero`,
  `dartToKiteDartAffine_apply_one`, `dartToKiteDartAffine_symm_apply`,
  `dart_map_dartToKiteDartAffine`, `lt_half_of_one_lt`,
  `equidissectionSpectrum_dart_eq_kiteDart`.
* **Area-proportional equidissection refinement (Lemma 1)**:
  `Papers.arxiv_2308_06423.Polygon.lemma_one_equidissection`,
  `Papers.arxiv_2308_06423.Polygon.lemma_one_of_sum_volume_eq`.

## Source correspondence

* `main.tex` (`arXiv:2308.06423`):
  - Abstract and Section 1 (Introduction, $D(a)$, $Q(a)$, $S(K)$, even integers in the spectrum):
    `Polygon.dart`, `Polygon.kiteDart`, `Polygon.dartRegion`, `Polygon.kiteDartNonconvexRegion`,
    `Polygon.kiteDartConvexRegion`, `Polygon.two_mem_equidissectionSpectrum_dart`,
    `Polygon.even_mem_equidissectionSpectrum_dart`,
    `Polygon.one_notMem_equidissectionSpectrum_dart`,
    `Polygon.two_mem_equidissectionSpectrum_kiteDart`,
    `Polygon.even_mem_equidissectionSpectrum_kiteDart`.
  - Section 2 (Results, Lemma 1): `Polygon.lemma_one_equidissection`,
    `Polygon.lemma_one_of_sum_volume_eq`.
  - Section 2 (Affine transformation between $D(a)$ and $Q(a')$):
    `Polygon.dartToKiteDartAffine`, `Polygon.dart_map_dartToKiteDartAffine`,
    `Polygon.lt_half_of_one_lt`, `Polygon.equidissectionSpectrum_dart_eq_kiteDart`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_06423

open MeasureTheory Module Set _root_.Polygon
open scoped EuclideanGeometry

namespace Polygon

private noncomputable def planeAff (c₀ c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (c₀ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0 +
    c₁ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c₂

@[simp] private lemma planeAff_apply (c₀ c₁ c₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeAff c₀ c₁ c₂ p = c₀ * p 0 + c₁ * p 1 + c₂ := by simp [planeAff]

private lemma convex_planeAff_nonneg (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ L p} :=
  (convex_Ici (0 : ℝ)).affine_preimage L

private lemma convex_halfSpace (c₀ c₁ c₂ : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ c₀ * p 0 + c₁ * p 1 + c₂} := by
  simpa only [planeAff_apply] using convex_planeAff_nonneg (planeAff c₀ c₁ c₂)

private lemma convex_three_halfSpace (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ L p ∧ 0 ≤ a₁ * p 0 + b₁ * p 1 + c₁ ∧ 0 ≤ a₂ * p 0 + b₂ * p 1 + c₂} := by
  have hEq : {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ L p ∧ 0 ≤ a₁ * p 0 + b₁ * p 1 + c₁ ∧ 0 ≤ a₂ * p 0 + b₂ * p 1 + c₂} =
      {p | 0 ≤ L p} ∩ {p | 0 ≤ a₁ * p 0 + b₁ * p 1 + c₁} ∩
        {p | 0 ≤ a₂ * p 0 + b₂ * p 1 + c₂} := by
    ext p; simp [and_assoc]
  rw [hEq]
  exact ((convex_planeAff_nonneg L).inter (convex_halfSpace a₁ b₁ c₁)).inter
    (convex_halfSpace a₂ b₂ c₂)

private noncomputable def swapAff : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 1, p 0]
  invFun p := !₂[p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ !₂[v 1, v 0]
      invFun := fun v ↦ !₂[v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp [vadd_eq_add]

@[simp] private lemma swapAff_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swapAff p = !₂[p 1, p 0] := rfl

private noncomputable def swapHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := swapAff
  invFun := swapAff
  left_inv := swapAff.left_inv
  right_inv := swapAff.right_inv
  continuous_toFun := swapAff.linear.toContinuousLinearEquiv.continuous
  continuous_invFun := swapAff.linear.toContinuousLinearEquiv.continuous

private lemma swapAff_swapAff (p : EuclideanSpace ℝ (Fin 2)) :
    swapAff (swapAff p) = p := by ext i; fin_cases i <;> simp

@[simp] private lemma swapHomeo_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swapHomeo p = swapAff p := rfl

private lemma isPositivelyOriented_of_isSimple_of_signedArea_pos {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (harea : 0 < poly.signedArea EuclideanGeometry.stdPlaneOrientation) :
    (poly.map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented := by
  rcases hS.map_planeToComplexL2.isPositivelyOriented_or_reverse with hpos | hrev
  · exact hpos
  · have hrev' : (poly.reverse.map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented := by
      rwa [show poly.reverse.map EuclideanGeometry.planeToComplexL2 =
          (poly.map EuclideanGeometry.planeToComplexL2).reverse by ext i; simp]
    have hpos_rev := hS.reverse.signedArea_pos_of_isPositivelyOriented hrev'
    rw [signedArea_reverse] at hpos_rev
    linarith

private lemma closure_interior_closedInterior_eq
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    closure (interior t.closedInterior) = t.closedInterior := by
  rw [← t.convexHull_eq_closedInterior]
  exact (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    t.nonempty_interior_convexHull |>.trans
      (t.convexHull_eq_closedInterior ▸ t.isClosed_closedInterior.closure_eq)

private lemma triangle_image_eq_of_perm {t₁ t₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ i : Fin 3, e (t₁.points i) ∈ range t₂.points)
    (hpts' : ∀ j : Fin 3, t₂.points j ∈ e.toAffineMap '' range t₁.points) :
    e '' t₁.closedInterior = t₂.closedInterior := by
  have hrange : e.toAffineMap '' range t₁.points = range t₂.points := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact hpts i
    · rintro ⟨j, rfl⟩; exact hpts' j
  rw [← t₁.convexHull_eq_closedInterior, ← t₂.convexHull_eq_closedInterior, ← hrange,
    ← e.toAffineMap.image_convexHull]
  rfl

private lemma triangle_volume_eq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.volume = 2⁻¹ *
      |(t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
        (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)| := by
  rw [← t.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation,
    signedArea_three, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  simp only [vsub_eq_sub, PiLp.sub_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  rfl

private lemma two_mem_spectrum_of_pair {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (t₁ t₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdisj : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior))
    (hcov : t₁.closedInterior ∪ t₂.closedInterior = poly.enclosedRegion)
    {A : ℝ} (hv₁ : t₁.volume = A) (hv₂ : t₂.volume = A) :
    2 ∈ poly.equidissectionSpectrum := by
  classical
  have hne : t₁ ≠ t₂ := fun heq ↦ by
    rw [heq, disjoint_self, ← t₂.convexHull_eq_closedInterior] at hdisj
    exact t₂.nonempty_interior_convexHull.ne_empty hdisj
  let T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := {t₁, t₂}
  have hpair : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior) := fun u hu v hv huv ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      T] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [(huv rfl).elim, hdisj, hdisj.symm, (huv rfl).elim]
  have hT_cov : (⋃ t ∈ T, t.closedInterior) = poly.enclosedRegion := by
    rw [← hcov]
    ext x; simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      mem_union, T]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ht.elim (fun e ↦ Or.inl (e ▸ hx)) (fun e ↦ Or.inr (e ▸ hx)),
      fun h ↦ h.elim (fun hx ↦ ⟨_, Or.inl rfl, hx⟩) (fun hx ↦ ⟨_, Or.inr rfl, hx⟩)⟩
  rw [mem_equidissectionSpectrum_iff]
  refine ⟨T, ⟨⟨hpair, hT_cov⟩, A, fun t ht ↦ ?_⟩, Finset.card_pair hne⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, T] at ht
  rcases ht with rfl | rfl; exacts [hv₁, hv₂]

/-! ### Section 1: The Dart `D(a)` and Its Jordan Enclosed Region -/

/-- The nonconvex dart quadrilateral `D(a)` with vertices `(0, 1), (1, 1), (1, 0), (a, a)` in
counterclockwise order. -/
noncomputable def dart (a : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 1], !₂[1, 1], !₂[1, 0], !₂[a, a]]⟩

/-- Definitional unfolding of `Polygon.dart`. -/
theorem dart_def (a : ℝ) : dart a = ⟨![!₂[0, 1], !₂[1, 1], !₂[1, 0], !₂[a, a]]⟩ := rfl

/-- Vertex `0` of `Polygon.dart a` is `(0, 1)`. -/
@[simp, grind =] theorem dart_zero (a : ℝ) : dart a 0 = !₂[0, 1] := rfl
/-- Vertex `1` of `Polygon.dart a` is `(1, 1)`. -/
@[simp, grind =] theorem dart_one (a : ℝ) : dart a 1 = !₂[1, 1] := rfl
/-- Vertex `2` of `Polygon.dart a` is `(1, 0)`. -/
@[simp, grind =] theorem dart_two (a : ℝ) : dart a 2 = !₂[1, 0] := rfl
/-- Vertex `3` of `Polygon.dart a` is `(a, a)`. -/
@[simp, grind =] theorem dart_three (a : ℝ) : dart a 3 = !₂[a, a] := rfl

/-- The signed area of `Polygon.dart a` is `a - 1`. -/
@[simp, grind =] theorem signedArea_dart (a : ℝ) :
    (dart a).signedArea EuclideanGeometry.stdPlaneOrientation = a - 1 := by
  rw [signedArea_four_eq_diag]; simp; ring

/-- For `1 < a`, `Polygon.dart a` is a simple polygon over `ℝ`. -/
theorem isSimple_dart {a : ℝ} (ha : 1 < a) : (dart a).IsSimple ℝ := by
  refine ⟨fun i heq ↦ ?_, fun i j x hij hxi hxj ↦ ?_⟩
  · fin_cases i
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at h0
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
      simp [finRotate_apply] at h1
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at h0; linarith
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at h0; linarith
  · obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hxi
    obtain ⟨t, ⟨ht0, ht1⟩, heq⟩ := hxj
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq,
        not_true_eq_false] at hij
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, AffineMap.lineMap_apply_module, dart_zero, dart_one, dart_two, dart_three,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
    all_goals first
      | (exfalso; nlinarith)
      | exact Or.inl ⟨rfl, by rw [show s = 1 by nlinarith, AffineMap.lineMap_apply_one]; rfl⟩
      | exact Or.inr ⟨rfl, by rw [show s = 0 by nlinarith, AffineMap.lineMap_apply_zero]⟩

/-- For `1 < a`, `Polygon.dart a` maps under `planeToComplexL2` to a positively oriented simple
polygon. -/
theorem isPositivelyOriented_map_planeToComplexL2_dart {a : ℝ} (ha : 1 < a) :
    ((dart a).map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented :=
  isPositivelyOriented_of_isSimple_of_signedArea_pos (isSimple_dart ha) (by simp; linarith)

/-- For `1 < a`, the Jordan enclosed Lebesgue area of `Polygon.dart a` is `a - 1`. -/
theorem measureReal_enclosedRegion_dart {a : ℝ} (ha : 1 < a) :
    MeasureTheory.volume.real (dart a).enclosedRegion = a - 1 := by
  rw [(isSimple_dart ha).measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented
    (isPositivelyOriented_map_planeToComplexL2_dart ha), signedArea_dart]

/-- Explicit half-space union characterization of the closed region enclosed by `Polygon.dart a`. -/
def dartRegion (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (1 ≤ p 0 ∨ 1 ≤ p 1) ∧ a * (p 1 - 1) ≤ (a - 1) * p 0 ∧ a * (p 0 - 1) ≤ (a - 1) * p 1}

/-- Definitional unfolding of `Polygon.dartRegion`. -/
theorem dartRegion_def (a : ℝ) :
    dartRegion a = {p | (1 ≤ p 0 ∨ 1 ≤ p 1) ∧
      a * (p 1 - 1) ≤ (a - 1) * p 0 ∧ a * (p 0 - 1) ≤ (a - 1) * p 1} := rfl

/-- Membership criterion for `Polygon.dartRegion`. -/
@[simp, grind =] theorem mem_dartRegion_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ dartRegion a ↔
      (1 ≤ p 0 ∨ 1 ≤ p 1) ∧ a * (p 1 - 1) ≤ (a - 1) * p 0 ∧ a * (p 0 - 1) ≤ (a - 1) * p 1 :=
  Iff.rfl

/-- Upper half triangle `(0, 1), (1, 1), (a, a)` of `Polygon.dart a` for `1 < a`. -/
noncomputable def dartTopTri {a : ℝ} (ha : 1 < a) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 1], !₂[1, 1], !₂[a, a]],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simp only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith)⟩

/-- Definitional vertex array of `Polygon.dartTopTri`. -/
theorem dartTopTri_def {a : ℝ} (ha : 1 < a) :
    (dartTopTri ha).points = ![!₂[0, 1], !₂[1, 1], !₂[a, a]] := rfl

/-- Vertex `0` of `Polygon.dartTopTri ha` is `(0, 1)`. -/
@[simp, grind =] theorem dartTopTri_zero {a : ℝ} (ha : 1 < a) :
    (dartTopTri ha).points 0 = !₂[0, 1] := rfl
/-- Vertex `1` of `Polygon.dartTopTri ha` is `(1, 1)`. -/
@[simp, grind =] theorem dartTopTri_one {a : ℝ} (ha : 1 < a) :
    (dartTopTri ha).points 1 = !₂[1, 1] := rfl
/-- Vertex `2` of `Polygon.dartTopTri ha` is `(a, a)`. -/
@[simp, grind =] theorem dartTopTri_two {a : ℝ} (ha : 1 < a) :
    (dartTopTri ha).points 2 = !₂[a, a] := rfl

/-- The upper half triangle `Polygon.dartTopTri ha` has area `(a - 1) / 2`. -/
theorem dartTopTri_volume {a : ℝ} (ha : 1 < a) : (dartTopTri ha).volume = (a - 1) / 2 := by
  have hdet : ((dartTopTri ha).points 1 0 - (dartTopTri ha).points 0 0) *
        ((dartTopTri ha).points 2 1 - (dartTopTri ha).points 0 1) -
      ((dartTopTri ha).points 1 1 - (dartTopTri ha).points 0 1) *
        ((dartTopTri ha).points 2 0 - (dartTopTri ha).points 0 0) = a - 1 := by simp
  rw [triangle_volume_eq, hdet, abs_of_pos (by linarith)]; ring

/-- Lower half triangle `(1, 1), (1, 0), (a, a)` of `Polygon.dart a` for `1 < a`. -/
noncomputable def dartBotTri {a : ℝ} (ha : 1 < a) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[1, 1], !₂[1, 0], !₂[a, a]],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simp only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith)⟩

/-- Definitional vertex array of `Polygon.dartBotTri`. -/
theorem dartBotTri_def {a : ℝ} (ha : 1 < a) :
    (dartBotTri ha).points = ![!₂[1, 1], !₂[1, 0], !₂[a, a]] := rfl

/-- Vertex `0` of `Polygon.dartBotTri ha` is `(1, 1)`. -/
@[simp, grind =] theorem dartBotTri_zero {a : ℝ} (ha : 1 < a) :
    (dartBotTri ha).points 0 = !₂[1, 1] := rfl
/-- Vertex `1` of `Polygon.dartBotTri ha` is `(1, 0)`. -/
@[simp, grind =] theorem dartBotTri_one {a : ℝ} (ha : 1 < a) :
    (dartBotTri ha).points 1 = !₂[1, 0] := rfl
/-- Vertex `2` of `Polygon.dartBotTri ha` is `(a, a)`. -/
@[simp, grind =] theorem dartBotTri_two {a : ℝ} (ha : 1 < a) :
    (dartBotTri ha).points 2 = !₂[a, a] := rfl

/-- The lower half triangle `Polygon.dartBotTri ha` has area `(a - 1) / 2`. -/
theorem dartBotTri_volume {a : ℝ} (ha : 1 < a) : (dartBotTri ha).volume = (a - 1) / 2 := by
  have hdet : ((dartBotTri ha).points 1 0 - (dartBotTri ha).points 0 0) *
        ((dartBotTri ha).points 2 1 - (dartBotTri ha).points 0 1) -
      ((dartBotTri ha).points 1 1 - (dartBotTri ha).points 0 1) *
        ((dartBotTri ha).points 2 0 - (dartBotTri ha).points 0 0) = a - 1 := by simp
  rw [triangle_volume_eq, hdet, abs_of_pos (by linarith)]; ring

private lemma mem_closedInterior_dartTopTri_iff {a : ℝ} (ha : 1 < a)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (dartTopTri ha).closedInterior ↔
      1 ≤ p 1 ∧ p 0 ≤ p 1 ∧ a * (p 1 - 1) ≤ (a - 1) * p 0 := by
  constructor
  · intro hp
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | 1 ≤ q 1 ∧ q 0 ≤ q 1 ∧ a * (q 1 - 1) ≤ (a - 1) * q 0}
    have hS_conv : Convex ℝ S := by
      have hEq : S = {q | 0 ≤ planeAff 0 1 (-1) q ∧
          0 ≤ (-1) * q 0 + 1 * q 1 + 0 ∧ 0 ≤ (a - 1) * q 0 + (-a) * q 1 + a} := by
        ext q; simp only [S, mem_ofPred_eq, planeAff_apply]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
      rw [hEq]
      exact convex_three_halfSpace (planeAff 0 1 (-1)) (-1) 1 0 (a - 1) (-a) a
    rw [← (dartTopTri ha).convexHull_eq_closedInterior] at hp
    refine convexHull_min (by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dartTopTri_zero,
        dartTopTri_one, dartTopTri_two, S, mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, by linarith⟩
      · exact ⟨ha.le, le_rfl, by nlinarith⟩) hS_conv hp
  · rintro ⟨hp1, h01, hline⟩
    have ha1 : 0 < a - 1 := by linarith
    let w : Fin 3 → ℝ := ![p 1 - p 0, p 0 - a * (p 1 - 1) / (a - 1), (p 1 - 1) / (a - 1)]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp; ring
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      fin_cases i
      · exact sub_nonneg.mpr h01
      · dsimp [w]; rw [sub_nonneg, div_le_iff₀ ha1]; linarith
      · exact div_nonneg (sub_nonneg.mpr hp1) ha1.le
    have hcomb : Finset.univ.affineCombination ℝ (dartTopTri ha).points w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext c; fin_cases c <;> simp [w] <;> field_simp <;> ring
    rw [← hcomb, (dartTopTri ha).affineCombination_mem_closedInterior_iff hw_sum]
    exact fun i ↦ ⟨hw_nn i, Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
      |>.trans_eq hw_sum⟩

private lemma dartBotTri_eq_swap_dartTopTri {a : ℝ} (ha : 1 < a) :
    swapAff '' (dartTopTri ha).closedInterior = (dartBotTri ha).closedInterior := by
  refine triangle_image_eq_of_perm swapAff (fun i ↦ ?_) (fun j ↦ ?_)
  · fin_cases i; exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨2, by simp⟩]
  · fin_cases j; exacts [⟨_, ⟨1, rfl⟩, by simp⟩, ⟨_, ⟨0, rfl⟩, by simp⟩, ⟨_, ⟨2, rfl⟩, by simp⟩]

private lemma mem_closedInterior_dartBotTri_iff {a : ℝ} (ha : 1 < a)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (dartBotTri ha).closedInterior ↔
      1 ≤ p 0 ∧ p 1 ≤ p 0 ∧ a * (p 0 - 1) ≤ (a - 1) * p 1 := by
  have hmem : p ∈ (dartBotTri ha).closedInterior ↔ swapAff p ∈ (dartTopTri ha).closedInterior := by
    rw [← dartBotTri_eq_swap_dartTopTri ha]
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨swapAff p, hp, swapAff_swapAff p⟩⟩
    rw [← hqp, swapAff_swapAff q]; exact hq
  rw [hmem, mem_closedInterior_dartTopTri_iff ha]; simp

private lemma dartRegion_eq_union {a : ℝ} (ha : 1 < a) :
    dartRegion a = (dartTopTri ha).closedInterior ∪ (dartBotTri ha).closedInterior := by
  ext p
  simp only [mem_dartRegion_iff, mem_union, mem_closedInterior_dartTopTri_iff ha,
    mem_closedInterior_dartBotTri_iff ha]
  constructor
  · rintro ⟨hor, htop, hbot⟩
    rcases le_total (p 0) (p 1) with h01 | h10
    · exact Or.inl ⟨hor.elim (fun h ↦ h.trans h01) id, h01, htop⟩
    · exact Or.inr ⟨hor.elim id (fun h ↦ h.trans h10), h10, hbot⟩
  · rintro (⟨hp1, h01, htop⟩ | ⟨hp0, h10, hbot⟩)
    · have hpa : p 1 ≤ a := by nlinarith
      exact ⟨Or.inr hp1, htop, by nlinarith⟩
    · have hpa : p 0 ≤ a := by nlinarith
      exact ⟨Or.inl hp0, by nlinarith, hbot⟩

private def dartOpenRegion (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (1 < p 0 ∨ 1 < p 1) ∧ a * (p 1 - 1) < (a - 1) * p 0 ∧ a * (p 0 - 1) < (a - 1) * p 1}

private lemma isOpen_dartOpenRegion (a : ℝ) : IsOpen (dartOpenRegion a) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 1 < p 0 ∨ 1 < p 1} :=
    (isOpen_lt continuous_const hc0).union (isOpen_lt continuous_const hc1)
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | a * (p 1 - 1) < (a - 1) * p 0} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | a * (p 0 - 1) < (a - 1) * p 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  simpa only [dartOpenRegion, ofPred_and] using h1.inter (h2.inter h3)

private lemma interior_dartTri_subset_dartOpenRegion {a : ℝ} (ha : 1 < a) :
    interior (dartTopTri ha).closedInterior ⊆ dartOpenRegion a ∧
      interior (dartBotTri ha).closedInterior ⊆ dartOpenRegion a := by
  have htop : interior (dartTopTri ha).closedInterior ⊆ dartOpenRegion a := fun p hp ↦ by
    have h1 := Convex.lt_of_mem_interior_of_affineMap_le (planeAff 0 (-1) 1) (c := 0)
      (fun q hq ↦ by have := (mem_closedInterior_dartTopTri_iff ha).mp hq; simp; linarith)
      ⟨(dartTopTri ha).points 2, (dartTopTri ha).point_mem_closedInterior 2, by simp; linarith⟩ hp
    have h2 := Convex.lt_of_mem_interior_of_affineMap_le (planeAff (-(a - 1)) a (-a)) (c := 0)
      (fun q hq ↦ by have := (mem_closedInterior_dartTopTri_iff ha).mp hq; simp; linarith)
      ⟨(dartTopTri ha).points 1, (dartTopTri ha).point_mem_closedInterior 1, by simp; linarith⟩ hp
    have h3 := Convex.lt_of_mem_interior_of_affineMap_le (planeAff a (-(a - 1)) (-a)) (c := 0)
      (fun q hq ↦ by
        have hq' := (mem_closedInterior_dartTopTri_iff ha).mp hq
        have hqa : q 1 ≤ a := by nlinarith
        simp; nlinarith)
      ⟨(dartTopTri ha).points 0, (dartTopTri ha).point_mem_closedInterior 0, by simp; linarith⟩ hp
    simp only [planeAff_apply] at h1 h2 h3
    exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
  refine ⟨htop, fun p hp ↦ ?_⟩
  have hsw : interior (dartBotTri ha).closedInterior =
      swapHomeo '' interior (dartTopTri ha).closedInterior := by
    rw [← dartBotTri_eq_swap_dartTopTri ha]
    exact (swapHomeo.image_interior _).symm
  rw [hsw] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := htop hq
  exact ⟨h1.symm, by simpa using h3, by simpa using h2⟩

private lemma closure_dartOpenRegion {a : ℝ} (ha : 1 < a) :
    closure (dartOpenRegion a) = dartRegion a := by
  have hclosed : IsClosed (dartRegion a) := by
    rw [dartRegion_eq_union ha]
    exact (dartTopTri ha).isClosed_closedInterior.union (dartBotTri ha).isClosed_closedInterior
  refine Subset.antisymm (closure_minimal (fun p ⟨h1, h2, h3⟩ ↦
    ⟨h1.imp le_of_lt le_of_lt, h2.le, h3.le⟩) hclosed) ?_
  rw [dartRegion_eq_union ha]
  refine union_subset ?_ ?_
  · rw [← closure_interior_closedInterior_eq (dartTopTri ha)]
    exact closure_mono (interior_dartTri_subset_dartOpenRegion ha).1
  · rw [← closure_interior_closedInterior_eq (dartBotTri ha)]
    exact closure_mono (interior_dartTri_subset_dartOpenRegion ha).2

private lemma frontier_dartOpenRegion {a : ℝ} (ha : 1 < a) :
    frontier (dartOpenRegion a) = (dart a).boundary ℝ := by
  rw [(isOpen_dartOpenRegion a).frontier_eq, closure_dartOpenRegion ha]
  ext p
  refine ⟨fun ⟨hp_reg, hp_nopen⟩ ↦ ?_, fun hp_bd ↦ ⟨?_, ?_⟩⟩
  · rw [mem_dartRegion_iff] at hp_reg
    obtain ⟨h1, h2, h3⟩ := hp_reg
    by_cases h1lt : 1 < p 0 ∨ 1 < p 1
    · by_cases h2lt : a * (p 1 - 1) < (a - 1) * p 0
      · have h3eq : a * (p 0 - 1) = (a - 1) * p 1 :=
          le_antisymm h3 (not_lt.mp fun hlt ↦ hp_nopen ⟨h1lt, h2lt, hlt⟩)
        have hp1_nn : 0 ≤ p 1 := by
          rcases h1 with h | h; · nlinarith
          · linarith
        have hp1_le : p 1 ≤ a := by nlinarith
        refine mem_boundary_iff.mpr ⟨2, p 1 / a,
          ⟨div_nonneg hp1_nn (by linarith), (div_le_one (by linarith)).mpr hp1_le⟩, ?_⟩
        have ha0 : a ≠ 0 := by linarith
        ext c; fin_cases c
        · simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply]
          field_simp; linear_combination -h3eq
        · simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply]; field_simp
      · have h2eq : a * (p 1 - 1) = (a - 1) * p 0 := le_antisymm h2 (not_lt.mp h2lt)
        have hp0_nn : 0 ≤ p 0 := by
          rcases h1 with h | h; · linarith
          · nlinarith
        have hp0_le : p 0 ≤ a := by nlinarith
        refine mem_boundary_iff.mpr ⟨3, 1 - p 0 / a,
          ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp0_le),
            sub_le_self _ (div_nonneg hp0_nn (by linarith))⟩, ?_⟩
        have ha0 : a ≠ 0 := by linarith
        ext c; fin_cases c
        · simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply]; field_simp
        · simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply]
          field_simp; linear_combination -h2eq
    · push Not at h1lt
      rcases h1 with hp0 | hp1
      · have hp0_eq : p 0 = 1 := le_antisymm h1lt.1 hp0
        have hp1_nn : 0 ≤ p 1 := by nlinarith
        refine mem_boundary_iff.mpr ⟨1, 1 - p 1, ⟨by linarith, by linarith⟩, ?_⟩
        ext c; fin_cases c <;>
          simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply, hp0_eq]
      · have hp1_eq : p 1 = 1 := le_antisymm h1lt.2 hp1
        have hp0_nn : 0 ≤ p 0 := by nlinarith
        refine mem_boundary_iff.mpr ⟨0, p 0, ⟨hp0_nn, h1lt.1⟩, ?_⟩
        ext c; fin_cases c <;>
          simp [edgePath, AffineMap.lineMap_apply_module, finRotate_apply, hp1_eq]
  · obtain ⟨i, s, hs, rfl⟩ := mem_boundary_iff.mp hp_bd
    rw [mem_dartRegion_iff]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, edgePath,
        AffineMap.lineMap_apply_module, finRotate_apply, Fin.reduceAdd, dart_zero, dart_one,
        dart_two, dart_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · exact ⟨Or.inr (by linarith), by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
    · exact ⟨Or.inl (by linarith), by nlinarith [hs.1, hs.2], by nlinarith [hs.2]⟩
    · exact ⟨Or.inl (by nlinarith [hs.1]), by nlinarith [hs.2], by ring_nf; rfl⟩
    · exact ⟨Or.inr (by nlinarith [hs.2]), by ring_nf; rfl, by nlinarith [hs.1]⟩
  · obtain ⟨i, s, hs, rfl⟩ := mem_boundary_iff.mp hp_bd
    rintro ⟨h1, h2, h3⟩
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, edgePath,
        AffineMap.lineMap_apply_module, finRotate_apply, Fin.reduceAdd, dart_zero, dart_one,
        dart_two, dart_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h1 h2 h3
    · rcases h1 with h | h <;> linarith [hs.2]
    · rcases h1 with h | h <;> linarith [hs.1]
    · linarith
    · linarith

/-- For `1 < a`, `(dart a).enclosedRegion` coincides with `Polygon.dartRegion a`. -/
theorem enclosedRegion_dart {a : ℝ} (ha : 1 < a) : (dart a).enclosedRegion = dartRegion a := by
  let polyC : Polygon ℂ 4 := (dart a).map EuclideanGeometry.planeToComplexL2
  let U : Set ℂ := EuclideanGeometry.planeToComplexL2 '' dartOpenRegion a
  have hU_open : IsOpen U :=
    EuclideanGeometry.planeToComplexL2.toHomeomorph.isOpenMap _ (isOpen_dartOpenRegion a)
  have hU_bdd : Bornology.IsBounded U := by
    have hbdd_reg : Bornology.IsBounded (dartRegion a) := by
      rw [dartRegion_eq_union ha]
      exact ((dartTopTri ha).isCompact_closedInterior.union
        (dartBotTri ha).isCompact_closedInterior).isBounded
    exact EuclideanGeometry.planeToComplexL2.lipschitzWith.isBounded_image
      (hbdd_reg.subset fun p ⟨h1, h2, h3⟩ ↦ ⟨h1.imp le_of_lt le_of_lt, h2.le, h3.le⟩)
  have hU_fr : frontier U = polyC.boundary ℝ := by
    change frontier (EuclideanGeometry.planeToComplexL2.toHomeomorph '' dartOpenRegion a) = _
    rw [← EuclideanGeometry.planeToComplexL2.toHomeomorph.image_frontier]
    change EuclideanGeometry.planeToComplexL2 '' frontier (dartOpenRegion a) = polyC.boundary ℝ
    rw [frontier_dartOpenRegion ha, (dart a).image_planeToComplexL2_boundary]
  have hJ : TauCeti.IsJordanCurve (frontier U) := by
    rw [hU_fr]; exact (isSimple_dart ha).map_planeToComplexL2.isJordanCurve_boundary
  have hU_eq : U = polyC.interiorRegion := by
    rw [hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hU_open hU_bdd, hU_fr, interiorRegion_def]
  have hopen : (dart a).openEnclosedRegion = dartOpenRegion a := by
    rw [openEnclosedRegion_def]
    change EuclideanGeometry.planeToComplexL2 ⁻¹' polyC.interiorRegion = dartOpenRegion a
    rw [← hU_eq, preimage_image_eq _ EuclideanGeometry.planeToComplexL2.injective]
  rw [← (isSimple_dart ha).closure_openEnclosedRegion, hopen, closure_dartOpenRegion ha]

/-- For `1 < a`, `(dart a).enclosedRegion` is the union of `dartTopTri ha` and `dartBotTri ha`. -/
theorem enclosedRegion_dart_eq_union {a : ℝ} (ha : 1 < a) :
    (dart a).enclosedRegion = (dartTopTri ha).closedInterior ∪ (dartBotTri ha).closedInterior := by
  rw [enclosedRegion_dart ha, dartRegion_eq_union ha]

/-- If all three vertices of `t` lie in the upper (`1 ≤ p 1`) half-space and satisfy the two slant
edge inequalities of `dartRegion a`, then `t.closedInterior ⊆ (dart a).enclosedRegion`. -/
theorem closedInterior_subset_dartRegion_of_top {a : ℝ} (ha : 1 < a)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, 1 ≤ t.points i 1 ∧
      a * (t.points i 1 - 1) ≤ (a - 1) * t.points i 0 ∧
      a * (t.points i 0 - 1) ≤ (a - 1) * t.points i 1) :
    t.closedInterior ⊆ (dart a).enclosedRegion := by
  rw [enclosedRegion_dart ha, ← t.convexHull_eq_closedInterior]
  refine (convexHull_min (by
    rintro _ ⟨i, rfl⟩; obtain ⟨h1, h2, h3⟩ := hv i
    exact ⟨by simp; linarith, by linarith, by linarith⟩)
    (convex_three_halfSpace (planeAff 0 1 (-1)) (a - 1) (-a) a (-a) (a - 1) a)).trans ?_
  rintro p ⟨h1, h2, h3⟩; simp only [planeAff_apply] at h1
  exact ⟨Or.inr (by linarith), by linarith, by linarith⟩

/-- If all three vertices of `t` lie in the right (`1 ≤ p 0`) half-space and satisfy the two slant
edge inequalities of `dartRegion a`, then `t.closedInterior ⊆ (dart a).enclosedRegion`. -/
theorem closedInterior_subset_dartRegion_of_bot {a : ℝ} (ha : 1 < a)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, 1 ≤ t.points i 0 ∧
      a * (t.points i 1 - 1) ≤ (a - 1) * t.points i 0 ∧
      a * (t.points i 0 - 1) ≤ (a - 1) * t.points i 1) :
    t.closedInterior ⊆ (dart a).enclosedRegion := by
  rw [enclosedRegion_dart ha, ← t.convexHull_eq_closedInterior]
  refine (convexHull_min (by
    rintro _ ⟨i, rfl⟩; obtain ⟨h1, h2, h3⟩ := hv i
    exact ⟨by simp; linarith, by linarith, by linarith⟩)
    (convex_three_halfSpace (planeAff 1 0 (-1)) (a - 1) (-a) a (-a) (a - 1) a)).trans ?_
  rintro p ⟨h1, h2, h3⟩; simp only [planeAff_apply] at h1
  exact ⟨Or.inl (by linarith), by linarith, by linarith⟩

/-- If an affine functional `L` is strictly negative on `{p | p 0 < 1 ∧ p 1 < 1}` and all three
vertices of `t` satisfy `0 ≤ L p` together with the two slant edge inequalities of `dartRegion a`,
then `t.closedInterior ⊆ (dart a).enclosedRegion`. -/
theorem closedInterior_subset_dartRegion_of_affine_cut {a : ℝ} (ha : 1 < a)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hL_neg : ∀ p : EuclideanSpace ℝ (Fin 2), p 0 < 1 → p 1 < 1 → L p < 0)
    (hv : ∀ i : Fin 3, 0 ≤ L (t.points i) ∧
      a * (t.points i 1 - 1) ≤ (a - 1) * t.points i 0 ∧
      a * (t.points i 0 - 1) ≤ (a - 1) * t.points i 1) :
    t.closedInterior ⊆ (dart a).enclosedRegion := by
  rw [enclosedRegion_dart ha, ← t.convexHull_eq_closedInterior]
  refine (convexHull_min (by
    rintro _ ⟨i, rfl⟩; obtain ⟨h1, h2, h3⟩ := hv i; exact ⟨h1, by linarith, by linarith⟩)
    (convex_three_halfSpace L (a - 1) (-a) a (-a) (a - 1) a)).trans ?_
  rintro p ⟨h1, h2, h3⟩
  refine ⟨?_, by linarith, by linarith⟩
  by_contra hnot; push Not at hnot
  exact absurd (hL_neg p hnot.1 hnot.2) (not_lt.mpr h1)

/-- For `1 < a`, `Polygon.dart a` cannot be equidissected into `1` triangle. -/
theorem one_notMem_equidissectionSpectrum_dart {a : ℝ} (ha : 1 < a) :
    1 ∉ (dart a).equidissectionSpectrum := by
  refine one_notMem_equidissectionSpectrum_of_not_convex_enclosedRegion fun hconv ↦ ?_
  have h0 : !₂[(0 : ℝ), 1] ∈ (dart a).enclosedRegion := by
    rw [← dart_zero a]; exact mem_enclosedRegion_iff.mpr (Or.inr ((dart a).apply_mem_boundary ℝ 0))
  have h2 : !₂[(1 : ℝ), 0] ∈ (dart a).enclosedRegion := by
    rw [← dart_two a]; exact mem_enclosedRegion_iff.mpr (Or.inr ((dart a).apply_mem_boundary ℝ 2))
  have hmid : (2⁻¹ : ℝ) • !₂[(0 : ℝ), 1] + (2⁻¹ : ℝ) • !₂[(1 : ℝ), 0] ∈ (dart a).enclosedRegion :=
    hconv h0 h2 (by norm_num) (by norm_num) (by norm_num)
  rw [enclosedRegion_dart ha, mem_dartRegion_iff] at hmid
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hmid
  rcases hmid.1 with h | h <;> linarith

/-- For `1 < a`, `2 ∈ (dart a).equidissectionSpectrum`. -/
theorem two_mem_equidissectionSpectrum_dart {a : ℝ} (ha : 1 < a) :
    2 ∈ (dart a).equidissectionSpectrum :=
  two_mem_spectrum_of_pair (dartTopTri ha) (dartBotTri ha)
    (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      (dartTopTri ha) (dartBotTri ha) (planeAff 1 (-1) 0) 0
      (fun i ↦ by fin_cases i <;> simp) ⟨0, by simp⟩ (fun j ↦ by fin_cases j <;> simp))
    (enclosedRegion_dart_eq_union ha).symm (dartTopTri_volume ha) (dartBotTri_volume ha)

/-- For `1 < a`, every positive even integer belongs to `(dart a).equidissectionSpectrum`. -/
theorem even_mem_equidissectionSpectrum_dart {a : ℝ} (ha : 1 < a) {m : ℕ} (hm : Even m)
    (hpos : 0 < m) : m ∈ (dart a).equidissectionSpectrum :=
  even_mem_equidissectionSpectrum_of_two_mem (two_mem_equidissectionSpectrum_dart ha) hm hpos

/-! ### Section 2: The Kite / Nonconvex Kite `Q(a)` and Affine Equivalence -/

/-- The kite / nonconvex kite quadrilateral `Q(a)` with vertices `(0, 0), (1, 0), (a, a), (0, 1)`
in counterclockwise cyclic order. -/
noncomputable def kiteDart (a : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[a, a], !₂[0, 1]]⟩

/-- Definitional unfolding of `Polygon.kiteDart`. -/
theorem kiteDart_def (a : ℝ) :
    kiteDart a = ⟨![!₂[0, 0], !₂[1, 0], !₂[a, a], !₂[0, 1]]⟩ := rfl

/-- Vertex `0` of `Polygon.kiteDart a` is `(0, 0)`. -/
@[simp, grind =] theorem kiteDart_zero (a : ℝ) : kiteDart a 0 = !₂[0, 0] := rfl
/-- Vertex `1` of `Polygon.kiteDart a` is `(1, 0)`. -/
@[simp, grind =] theorem kiteDart_one (a : ℝ) : kiteDart a 1 = !₂[1, 0] := rfl
/-- Vertex `2` of `Polygon.kiteDart a` is `(a, a)`. -/
@[simp, grind =] theorem kiteDart_two (a : ℝ) : kiteDart a 2 = !₂[a, a] := rfl
/-- Vertex `3` of `Polygon.kiteDart a` is `(0, 1)`. -/
@[simp, grind =] theorem kiteDart_three (a : ℝ) : kiteDart a 3 = !₂[0, 1] := rfl

/-- The signed area of `Polygon.kiteDart a` is `a`. -/
@[simp, grind =] theorem signedArea_kiteDart (a : ℝ) :
    (kiteDart a).signedArea EuclideanGeometry.stdPlaneOrientation = a := by
  rw [signedArea_four_eq_diag]; simp; ring

/-- The affine equivalence sending `(x, y)` to
`(2 * a - 1)⁻¹ • ((a - 1) * x + a * (1 - y), (a - 1) * y + a * (1 - x))`, taking `dart a` to
`(kiteDart ((a - 1) / (2 * a - 1))).reverse.rotate`. -/
noncomputable def dartToKiteDartAffine (a : ℝ) (ha : 2 * a - 1 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[(2 * a - 1)⁻¹ * ((a - 1) * p 0 + a * (1 - p 1)),
    (2 * a - 1)⁻¹ * ((a - 1) * p 1 + a * (1 - p 0))]
  invFun q := !₂[a - (a - 1) * q 0 - a * q 1, a - a * q 0 - (a - 1) * q 1]
  left_inv p := by
    have hinv : (2 * a - 1)⁻¹ * (2 * a - 1) = 1 := inv_mul_cancel₀ ha
    ext i; fin_cases i <;> simp
    · linear_combination (p 0 - a) * hinv
    · linear_combination (p 1 - a) * hinv
  right_inv q := by
    have hinv : (2 * a - 1)⁻¹ * (2 * a - 1) = 1 := inv_mul_cancel₀ ha
    ext i; fin_cases i <;> simp
    · linear_combination q 0 * hinv
    · linear_combination q 1 * hinv
  linear :=
    { toFun := fun v ↦ !₂[(2 * a - 1)⁻¹ * ((a - 1) * v 0 - a * v 1),
        (2 * a - 1)⁻¹ * ((a - 1) * v 1 - a * v 0)]
      invFun := fun w ↦ !₂[-((a - 1) * w 0 + a * w 1), -(a * w 0 + (a - 1) * w 1)]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by
        have hinv : (2 * a - 1)⁻¹ * (2 * a - 1) = 1 := inv_mul_cancel₀ ha
        ext i; fin_cases i <;> simp
        · linear_combination v 0 * hinv
        · linear_combination v 1 * hinv
      right_inv := fun w ↦ by
        have hinv : (2 * a - 1)⁻¹ * (2 * a - 1) = 1 := inv_mul_cancel₀ ha
        ext i; fin_cases i <;> simp
        · linear_combination w 0 * hinv
        · linear_combination w 1 * hinv }
  map_vadd' p v := by ext i; fin_cases i <;> simp [vadd_eq_add] <;> ring

/-- Definitional unfolding of `Polygon.dartToKiteDartAffine`. -/
theorem dartToKiteDartAffine_def (a : ℝ) (ha : 2 * a - 1 ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    dartToKiteDartAffine a ha p =
      !₂[(2 * a - 1)⁻¹ * ((a - 1) * p 0 + a * (1 - p 1)),
        (2 * a - 1)⁻¹ * ((a - 1) * p 1 + a * (1 - p 0))] := rfl

/-- Coordinate evaluation of `Polygon.dartToKiteDartAffine`. -/
@[simp, grind =] theorem dartToKiteDartAffine_apply (a : ℝ) (ha : 2 * a - 1 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dartToKiteDartAffine a ha p =
      !₂[(2 * a - 1)⁻¹ * ((a - 1) * p 0 + a * (1 - p 1)),
        (2 * a - 1)⁻¹ * ((a - 1) * p 1 + a * (1 - p 0))] := rfl

/-- First coordinate of `Polygon.dartToKiteDartAffine`. -/
theorem dartToKiteDartAffine_apply_zero (a : ℝ) (ha : 2 * a - 1 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dartToKiteDartAffine a ha p 0 = (2 * a - 1)⁻¹ * ((a - 1) * p 0 + a * (1 - p 1)) := rfl

/-- Second coordinate of `Polygon.dartToKiteDartAffine`. -/
theorem dartToKiteDartAffine_apply_one (a : ℝ) (ha : 2 * a - 1 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dartToKiteDartAffine a ha p 1 = (2 * a - 1)⁻¹ * ((a - 1) * p 1 + a * (1 - p 0)) := rfl

/-- Evaluation of the inverse `(dartToKiteDartAffine a ha).symm`. -/
theorem dartToKiteDartAffine_symm_apply (a : ℝ) (ha : 2 * a - 1 ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (dartToKiteDartAffine a ha).symm q =
      !₂[a - (a - 1) * q 0 - a * q 1, a - a * q 0 - (a - 1) * q 1] := rfl

/-- `Polygon.dartToKiteDartAffine a ha` sends `dart a` to
`(kiteDart ((a - 1) / (2 * a - 1))).reverse.rotate`. -/
theorem dart_map_dartToKiteDartAffine (a : ℝ) (ha : 2 * a - 1 ≠ 0) :
    (dart a).map (dartToKiteDartAffine a ha).toAffineMap =
      (kiteDart ((a - 1) / (2 * a - 1))).reverse.rotate := by
  have h1 : (2 * a - 1)⁻¹ * (a - 1 + a) = 1 := by
    rw [show a - 1 + a = 2 * a - 1 by ring, inv_mul_cancel₀ ha]
  apply Polygon.ext; intro i
  rw [map_apply, AffineEquiv.coe_toAffineMap, rotate_apply, reverse_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [dart_zero, dartToKiteDartAffine_apply, show -(finRotate 4 0) = 3 from rfl,
      kiteDart_three]
    ext c; fin_cases c <;> simp [h1]
  · rw [dart_one, dartToKiteDartAffine_apply, show -(finRotate 4 1) = 2 from rfl,
      kiteDart_two]
    ext c; fin_cases c <;> simp [div_eq_inv_mul]
  · rw [dart_two, dartToKiteDartAffine_apply, show -(finRotate 4 2) = 1 from rfl,
      kiteDart_one]
    ext c; fin_cases c <;> simp [h1]
  · rw [dart_three, dartToKiteDartAffine_apply, show -(finRotate 4 3) = 0 from rfl,
      kiteDart_zero]
    ext c; fin_cases c <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      show (a - 1) * a + a * (1 - a) = 0 by ring, mul_zero]

/-- If `1 < a`, then `0 < (a - 1) / (2 * a - 1) < 1 / 2`. -/
theorem lt_half_of_one_lt {a : ℝ} (ha : 1 < a) :
    0 < (a - 1) / (2 * a - 1) ∧ (a - 1) / (2 * a - 1) < 1 / 2 := by
  have hden : 0 < 2 * a - 1 := by linarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- For `1 < a`, `dart a` and `kiteDart ((a - 1) / (2 * a - 1))` have the exact same
equidissection spectrum. -/
theorem equidissectionSpectrum_dart_eq_kiteDart {a : ℝ} (ha : 1 < a) :
    (dart a).equidissectionSpectrum =
      (kiteDart ((a - 1) / (2 * a - 1))).equidissectionSpectrum := by
  have ha' : 2 * a - 1 ≠ 0 := by linarith
  rw [← equidissectionSpectrum_map_affineEquiv (dartToKiteDartAffine a ha') (dart a),
    dart_map_dartToKiteDartAffine a ha', equidissectionSpectrum_rotate,
    equidissectionSpectrum_reverse]

private lemma isStrictlyPosConvex_kiteDart {a : ℝ} (ha : 1 / 2 < a) :
    (kiteDart a).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq,
      not_true_eq_false] at hki hkr ⊢
  all_goals
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, kiteDart_zero, kiteDart_one,
      kiteDart_two, kiteDart_three, PiLp.sub_apply,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  all_goals first | contradiction | nlinarith

private lemma lt_half_preimage_params {a : ℝ} (ha : 0 < a) (ha_lt : a < 1 / 2) :
    let b : ℝ := (1 - a) / (1 - 2 * a)
    1 < b ∧ 2 * b - 1 ≠ 0 ∧ (b - 1) / (2 * b - 1) = a := by
  have hden : 0 < 1 - 2 * a := by linarith
  have hb : 1 < (1 - a) / (1 - 2 * a) := (one_lt_div hden).mpr (by linarith)
  refine ⟨hb, by linarith, ?_⟩
  have hinv : (1 - 2 * a)⁻¹ * (1 - 2 * a) = 1 := inv_mul_cancel₀ hden.ne'
  have hnum : (1 - a) / (1 - 2 * a) - 1 = a * (1 - 2 * a)⁻¹ := by
    rw [div_eq_mul_inv]; linear_combination hinv
  have hden2 : 2 * ((1 - a) / (1 - 2 * a)) - 1 = (1 - 2 * a)⁻¹ := by
    rw [div_eq_mul_inv]; linear_combination hinv
  rw [hnum, hden2, mul_div_cancel_right₀ a (inv_ne_zero hden.ne')]

/-- For `0 < a` and `a ≠ 1 / 2`, `Polygon.kiteDart a` is a simple polygon over `ℝ`. -/
theorem isSimple_kiteDart {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2) : (kiteDart a).IsSimple ℝ := by
  rcases hne.lt_or_gt with ha_lt | ha_gt
  · obtain ⟨hb, hb', hEq⟩ := lt_half_preimage_params ha ha_lt
    have hsimp := (isSimple_dart hb).map (f := (dartToKiteDartAffine _ hb').toAffineMap)
      (dartToKiteDartAffine _ hb').injective
    rwa [dart_map_dartToKiteDartAffine _ hb', hEq, isSimple_rotate_iff, isSimple_reverse_iff]
      at hsimp
  · exact (isStrictlyPosConvex_kiteDart ha_gt).isSimple

/-- For `0 < a` and `a ≠ 1 / 2`, `Polygon.kiteDart a` maps under `planeToComplexL2` to a
positively oriented simple polygon. -/
theorem isPositivelyOriented_map_planeToComplexL2_kiteDart {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2) :
    ((kiteDart a).map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented :=
  isPositivelyOriented_of_isSimple_of_signedArea_pos (isSimple_kiteDart ha hne) (by simp [ha])

/-- For `0 < a` and `a ≠ 1 / 2`, the Jordan enclosed Lebesgue area of `Polygon.kiteDart a` is
`a`. -/
theorem measureReal_enclosedRegion_kiteDart {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2) :
    MeasureTheory.volume.real (kiteDart a).enclosedRegion = a := by
  rw [(isSimple_kiteDart ha hne).measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented
    (isPositivelyOriented_map_planeToComplexL2_kiteDart ha hne), signedArea_kiteDart]

/-- Lower triangle `(0, 0), (1, 0), (a, a)` of `Polygon.kiteDart a` for `0 < a`. -/
noncomputable def kiteBotTri {a : ℝ} (ha : 0 < a) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[a, a]],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simp only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith)⟩

/-- Definitional vertex array of `Polygon.kiteBotTri`. -/
theorem kiteBotTri_def {a : ℝ} (ha : 0 < a) :
    (kiteBotTri ha).points = ![!₂[0, 0], !₂[1, 0], !₂[a, a]] := rfl

/-- Vertex `0` of `Polygon.kiteBotTri ha` is `(0, 0)`. -/
@[simp, grind =] theorem kiteBotTri_zero {a : ℝ} (ha : 0 < a) :
    (kiteBotTri ha).points 0 = !₂[0, 0] := rfl
/-- Vertex `1` of `Polygon.kiteBotTri ha` is `(1, 0)`. -/
@[simp, grind =] theorem kiteBotTri_one {a : ℝ} (ha : 0 < a) :
    (kiteBotTri ha).points 1 = !₂[1, 0] := rfl
/-- Vertex `2` of `Polygon.kiteBotTri ha` is `(a, a)`. -/
@[simp, grind =] theorem kiteBotTri_two {a : ℝ} (ha : 0 < a) :
    (kiteBotTri ha).points 2 = !₂[a, a] := rfl

/-- The lower triangle `Polygon.kiteBotTri ha` has area `a / 2`. -/
theorem kiteBotTri_volume {a : ℝ} (ha : 0 < a) : (kiteBotTri ha).volume = a / 2 := by
  have hdet : ((kiteBotTri ha).points 1 0 - (kiteBotTri ha).points 0 0) *
        ((kiteBotTri ha).points 2 1 - (kiteBotTri ha).points 0 1) -
      ((kiteBotTri ha).points 1 1 - (kiteBotTri ha).points 0 1) *
        ((kiteBotTri ha).points 2 0 - (kiteBotTri ha).points 0 0) = a := by simp
  rw [triangle_volume_eq, hdet, abs_of_pos ha]; ring

/-- Upper triangle `(0, 0), (a, a), (0, 1)` of `Polygon.kiteDart a` for `0 < a`. -/
noncomputable def kiteTopTri {a : ℝ} (ha : 0 < a) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[a, a], !₂[0, 1]],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simp only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith)⟩

/-- Definitional vertex array of `Polygon.kiteTopTri`. -/
theorem kiteTopTri_def {a : ℝ} (ha : 0 < a) :
    (kiteTopTri ha).points = ![!₂[0, 0], !₂[a, a], !₂[0, 1]] := rfl

/-- Vertex `0` of `Polygon.kiteTopTri ha` is `(0, 0)`. -/
@[simp, grind =] theorem kiteTopTri_zero {a : ℝ} (ha : 0 < a) :
    (kiteTopTri ha).points 0 = !₂[0, 0] := rfl
/-- Vertex `1` of `Polygon.kiteTopTri ha` is `(a, a)`. -/
@[simp, grind =] theorem kiteTopTri_one {a : ℝ} (ha : 0 < a) :
    (kiteTopTri ha).points 1 = !₂[a, a] := rfl
/-- Vertex `2` of `Polygon.kiteTopTri ha` is `(0, 1)`. -/
@[simp, grind =] theorem kiteTopTri_two {a : ℝ} (ha : 0 < a) :
    (kiteTopTri ha).points 2 = !₂[0, 1] := rfl

/-- The upper triangle `Polygon.kiteTopTri ha` has area `a / 2`. -/
theorem kiteTopTri_volume {a : ℝ} (ha : 0 < a) : (kiteTopTri ha).volume = a / 2 := by
  have hdet : ((kiteTopTri ha).points 1 0 - (kiteTopTri ha).points 0 0) *
        ((kiteTopTri ha).points 2 1 - (kiteTopTri ha).points 0 1) -
      ((kiteTopTri ha).points 1 1 - (kiteTopTri ha).points 0 1) *
        ((kiteTopTri ha).points 2 0 - (kiteTopTri ha).points 0 0) = a := by simp
  rw [triangle_volume_eq, hdet, abs_of_pos ha]; ring

/-- Half-space union characterization of the closed enclosed region of `Polygon.kiteDart a` when
`0 < a < 1 / 2`. -/
def kiteDartNonconvexRegion (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (a * p 0 + (1 - a) * p 1 ≤ a ∨ a * p 1 + (1 - a) * p 0 ≤ a)}

/-- Definitional unfolding of `Polygon.kiteDartNonconvexRegion`. -/
theorem kiteDartNonconvexRegion_def (a : ℝ) :
    kiteDartNonconvexRegion a =
      {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (a * p 0 + (1 - a) * p 1 ≤ a ∨ a * p 1 + (1 - a) * p 0 ≤ a)} :=
  rfl

/-- Membership criterion for `Polygon.kiteDartNonconvexRegion`. -/
@[simp, grind =] theorem mem_kiteDartNonconvexRegion_iff {a : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ kiteDartNonconvexRegion a ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (a * p 0 + (1 - a) * p 1 ≤ a ∨ a * p 1 + (1 - a) * p 0 ≤ a) :=
  Iff.rfl

/-- Half-space intersection characterization of the closed enclosed region of `Polygon.kiteDart a`
when `1 / 2 < a`. -/
def kiteDartConvexRegion (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ a * p 0 + (1 - a) * p 1 ≤ a ∧ a * p 1 + (1 - a) * p 0 ≤ a}

/-- Definitional unfolding of `Polygon.kiteDartConvexRegion`. -/
theorem kiteDartConvexRegion_def (a : ℝ) :
    kiteDartConvexRegion a =
      {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ a * p 0 + (1 - a) * p 1 ≤ a ∧ a * p 1 + (1 - a) * p 0 ≤ a} := rfl

/-- Membership criterion for `Polygon.kiteDartConvexRegion`. -/
@[simp, grind =] theorem mem_kiteDartConvexRegion_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ kiteDartConvexRegion a ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ a * p 0 + (1 - a) * p 1 ≤ a ∧ a * p 1 + (1 - a) * p 0 ≤ a :=
  Iff.rfl

private lemma mem_closedInterior_kiteBotTri_iff {a : ℝ} (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (kiteBotTri ha).closedInterior ↔
      0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ a * p 0 + (1 - a) * p 1 ≤ a := by
  constructor
  · intro hp
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | 0 ≤ q 1 ∧ q 1 ≤ q 0 ∧ a * q 0 + (1 - a) * q 1 ≤ a}
    have hS_conv : Convex ℝ S := by
      have hEq : S = {q | 0 ≤ planeAff 0 1 0 q ∧
          0 ≤ 1 * q 0 + (-1) * q 1 + 0 ∧ 0 ≤ (-a) * q 0 + (-(1 - a)) * q 1 + a} := by
        ext q; simp only [S, mem_ofPred_eq, planeAff_apply]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
      rw [hEq]
      exact convex_three_halfSpace (planeAff 0 1 0) 1 (-1) 0 (-a) (-(1 - a)) a
    rw [← (kiteBotTri ha).convexHull_eq_closedInterior] at hp
    refine convexHull_min (by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kiteBotTri_zero,
        kiteBotTri_one, kiteBotTri_two, S, mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      · exact ⟨le_rfl, le_rfl, by linarith⟩
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
      · exact ⟨ha.le, le_rfl, by nlinarith⟩) hS_conv hp
  · rintro ⟨hp1, h10, hline⟩
    let w : Fin 3 → ℝ := ![1 - p 0 + (a - 1) / a * p 1, p 0 - p 1, p 1 / a]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ha.ne']; ring
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      fin_cases i
      · dsimp [w]
        have hdiv : a * (1 - p 0 + (a - 1) / a * p 1) = a - a * p 0 - (1 - a) * p 1 := by
          field_simp [ha.ne']; ring
        exact nonneg_of_mul_nonneg_right (by linarith) ha
      · exact sub_nonneg.mpr h10
      · exact div_nonneg hp1 ha.le
    have hcomb : Finset.univ.affineCombination ℝ (kiteBotTri ha).points w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext c; fin_cases c <;> simp [w, div_mul_cancel₀ _ ha.ne']
    rw [← hcomb, (kiteBotTri ha).affineCombination_mem_closedInterior_iff hw_sum]
    exact fun i ↦ ⟨hw_nn i, Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
      |>.trans_eq hw_sum⟩

private lemma kiteTopTri_eq_swap_kiteBotTri {a : ℝ} (ha : 0 < a) :
    swapAff '' (kiteBotTri ha).closedInterior = (kiteTopTri ha).closedInterior := by
  refine triangle_image_eq_of_perm swapAff (fun i ↦ ?_) (fun j ↦ ?_)
  · fin_cases i; exacts [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨1, by simp⟩]
  · fin_cases j; exacts [⟨_, ⟨0, rfl⟩, by simp⟩, ⟨_, ⟨2, rfl⟩, by simp⟩, ⟨_, ⟨1, rfl⟩, by simp⟩]

private lemma mem_closedInterior_kiteTopTri_iff {a : ℝ} (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (kiteTopTri ha).closedInterior ↔
      0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ a * p 1 + (1 - a) * p 0 ≤ a := by
  have hmem : p ∈ (kiteTopTri ha).closedInterior ↔ swapAff p ∈ (kiteBotTri ha).closedInterior := by
    rw [← kiteTopTri_eq_swap_kiteBotTri ha]
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨swapAff p, hp, swapAff_swapAff p⟩⟩
    rw [← hqp, swapAff_swapAff q]; exact hq
  rw [hmem, mem_closedInterior_kiteBotTri_iff ha]; simp

private lemma kiteDartNonconvexRegion_eq_union {a : ℝ} (ha : 0 < a) (ha_lt : a < 1 / 2) :
    kiteDartNonconvexRegion a =
      (kiteBotTri ha).closedInterior ∪ (kiteTopTri ha).closedInterior := by
  ext p
  simp only [mem_kiteDartNonconvexRegion_iff, mem_union, mem_closedInterior_kiteBotTri_iff ha,
    mem_closedInterior_kiteTopTri_iff ha]
  constructor
  · rintro ⟨hp0, hp1, hor⟩
    rcases le_total (p 1) (p 0) with h10 | h01
    · exact Or.inl ⟨hp1, h10, hor.elim id fun h ↦ by nlinarith⟩
    · exact Or.inr ⟨hp0, h01, hor.elim (fun h ↦ by nlinarith) id⟩
  · rintro (⟨hp1, h10, hbot⟩ | ⟨hp0, h01, htop⟩)
    · exact ⟨hp1.trans h10, hp1, Or.inl hbot⟩
    · exact ⟨hp0, hp0.trans h01, Or.inr htop⟩

private lemma kiteDartConvexRegion_eq_union {a : ℝ} (ha : 1 / 2 < a) :
    kiteDartConvexRegion a =
      (kiteBotTri (by linarith : 0 < a)).closedInterior ∪
        (kiteTopTri (by linarith : 0 < a)).closedInterior := by
  ext p
  simp only [mem_kiteDartConvexRegion_iff, mem_union,
    mem_closedInterior_kiteBotTri_iff (by linarith : 0 < a),
    mem_closedInterior_kiteTopTri_iff (by linarith : 0 < a)]
  constructor
  · rintro ⟨hp0, hp1, hbot, htop⟩
    rcases le_total (p 1) (p 0) with h10 | h01
    exacts [Or.inl ⟨hp1, h10, hbot⟩, Or.inr ⟨hp0, h01, htop⟩]
  · rintro (⟨hp1, h10, hbot⟩ | ⟨hp0, h01, htop⟩)
    · exact ⟨hp1.trans h10, hp1, hbot, by nlinarith⟩
    · exact ⟨hp0, hp0.trans h01, by nlinarith, htop⟩

private lemma convex_kiteDartConvexRegion (a : ℝ) : Convex ℝ (kiteDartConvexRegion a) := by
  have hEq : kiteDartConvexRegion a =
      {p | 0 ≤ 1 * p 0 + 0 * p 1 + 0} ∩ {p | 0 ≤ 0 * p 0 + 1 * p 1 + 0} ∩
        {p | 0 ≤ (-a) * p 0 + (-(1 - a)) * p 1 + a} ∩
        {p | 0 ≤ (-(1 - a)) * p 0 + (-a) * p 1 + a} := by
    ext p; simp only [mem_kiteDartConvexRegion_iff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩,
      fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  rw [hEq]
  exact (((convex_halfSpace 1 0 0).inter (convex_halfSpace 0 1 0)).inter
    (convex_halfSpace (-a) (-(1 - a)) a)).inter (convex_halfSpace (-(1 - a)) (-a) a)

/-- For `0 < a` and `a ≠ 1 / 2`, `(kiteDart a).enclosedRegion` is the union of `kiteBotTri ha` and
`kiteTopTri ha`. -/
theorem enclosedRegion_kiteDart_eq_union {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2) :
    (kiteDart a).enclosedRegion =
      (kiteBotTri ha).closedInterior ∪ (kiteTopTri ha).closedInterior := by
  rcases hne.lt_or_gt with ha_lt | ha_gt
  · obtain ⟨hb, hb', hEq⟩ := lt_half_preimage_params ha ha_lt
    let b : ℝ := (1 - a) / (1 - 2 * a)
    let e := dartToKiteDartAffine b hb'
    have hdart_map : (dart b).map e.toAffineMap = (kiteDart a).reverse.rotate := by
      have h0 := dart_map_dartToKiteDartAffine b hb'; rwa [hEq] at h0
    have henc : (kiteDart a).enclosedRegion = e '' (dart b).enclosedRegion := by
      rw [← (kiteDart a).enclosedRegion_reverse, ← (kiteDart a).reverse.enclosedRegion_rotate,
        ← hdart_map, enclosedRegion_map_affineEquiv]
    have hv : ∀ k : Fin 4, e (dart b k) = (kiteDart a).reverse.rotate k := fun k ↦ by
      simpa using congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ p k) hdart_map
    have htop_img : e '' (dartTopTri hb).closedInterior = (kiteTopTri ha).closedInterior := by
      refine triangle_image_eq_of_perm e (fun i ↦ ?_) (fun j ↦ ?_)
      · fin_cases i
        · exact ⟨2, by simpa [finRotate_apply, Fin.neg_def] using (hv 0).symm⟩
        · exact ⟨1, by simpa [finRotate_apply, Fin.neg_def] using (hv 1).symm⟩
        · exact ⟨0, by simpa [finRotate_apply, Fin.neg_def] using (hv 3).symm⟩
      · fin_cases j
        · exact ⟨_, ⟨2, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 3⟩
        · exact ⟨_, ⟨1, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 1⟩
        · exact ⟨_, ⟨0, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 0⟩
    have hbot_img : e '' (dartBotTri hb).closedInterior = (kiteBotTri ha).closedInterior := by
      refine triangle_image_eq_of_perm e (fun i ↦ ?_) (fun j ↦ ?_)
      · fin_cases i
        · exact ⟨2, by simpa [finRotate_apply, Fin.neg_def] using (hv 1).symm⟩
        · exact ⟨1, by simpa [finRotate_apply, Fin.neg_def] using (hv 2).symm⟩
        · exact ⟨0, by simpa [finRotate_apply, Fin.neg_def] using (hv 3).symm⟩
      · fin_cases j
        · exact ⟨_, ⟨2, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 3⟩
        · exact ⟨_, ⟨1, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 2⟩
        · exact ⟨_, ⟨0, rfl⟩, by simpa [finRotate_apply, Fin.neg_def] using hv 1⟩
    rw [henc, enclosedRegion_dart_eq_union hb, image_union, htop_img, hbot_img, union_comm]
  · rw [(isStrictlyPosConvex_kiteDart ha_gt).enclosedRegion_eq_hull,
      ← kiteDartConvexRegion_eq_union ha_gt, hull_def]
    refine Subset.antisymm (convexHull_min ?_ (convex_kiteDartConvexRegion a)) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · simp; linarith
      · simp; linarith
      · simp only [Fin.reduceFinMk, kiteDart_two, mem_kiteDartConvexRegion_iff,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
      · simp; linarith
    · rw [kiteDartConvexRegion_eq_union ha_gt, ← hull_def]
      refine union_subset ?_ ?_
      · rw [← (kiteBotTri ha).convexHull_eq_closedInterior, hull_def]
        refine convexHull_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;>
          first | exact (kiteDart a).apply_mem_vertexSet 0 |
            exact (kiteDart a).apply_mem_vertexSet 1 |
            exact (kiteDart a).apply_mem_vertexSet 2)
      · rw [← (kiteTopTri ha).convexHull_eq_closedInterior, hull_def]
        refine convexHull_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;>
          first | exact (kiteDart a).apply_mem_vertexSet 0 |
            exact (kiteDart a).apply_mem_vertexSet 2 |
            exact (kiteDart a).apply_mem_vertexSet 3)

/-- For `0 < a < 1 / 2`, `(kiteDart a).enclosedRegion` coincides with
`Polygon.kiteDartNonconvexRegion a`. -/
theorem enclosedRegion_kiteDart_of_lt_half {a : ℝ} (ha : 0 < a) (ha_lt : a < 1 / 2) :
    (kiteDart a).enclosedRegion = kiteDartNonconvexRegion a := by
  rw [enclosedRegion_kiteDart_eq_union ha ha_lt.ne, kiteDartNonconvexRegion_eq_union ha ha_lt]

/-- For `1 / 2 < a`, `(kiteDart a).enclosedRegion` coincides with `Polygon.kiteDartConvexRegion a`.
-/
theorem enclosedRegion_kiteDart_of_half_lt {a : ℝ} (ha : 1 / 2 < a) :
    (kiteDart a).enclosedRegion = kiteDartConvexRegion a := by
  rw [enclosedRegion_kiteDart_eq_union (by linarith) ha.ne', kiteDartConvexRegion_eq_union ha]

/-- For `0 < a < 1 / 2`, if all three vertices of `t` lie in the convex lower half-kite
`{p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ a * p 0 + (1 - a) * p 1 ≤ a}`, then
`t.closedInterior ⊆ (kiteDart a).enclosedRegion`. -/
theorem closedInterior_subset_kiteDart_of_bot_half {a : ℝ} (ha : 0 < a) (ha_lt : a < 1 / 2)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, 0 ≤ t.points i 0 ∧ 0 ≤ t.points i 1 ∧
      a * t.points i 0 + (1 - a) * t.points i 1 ≤ a) :
    t.closedInterior ⊆ (kiteDart a).enclosedRegion := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ a * p 0 + (1 - a) * p 1 ≤ a}
  have hS_conv : Convex ℝ S := by
    have hEq : S = {p | 0 ≤ planeAff 1 0 0 p ∧
        0 ≤ 0 * p 0 + 1 * p 1 + 0 ∧ 0 ≤ (-a) * p 0 + (-(1 - a)) * p 1 + a} := by
      ext p; simp only [S, mem_ofPred_eq, planeAff_apply]
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    rw [hEq]
    exact convex_three_halfSpace (planeAff 1 0 0) 0 1 0 (-a) (-(1 - a)) a
  rw [enclosedRegion_kiteDart_of_lt_half ha ha_lt, ← t.convexHull_eq_closedInterior]
  refine (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i) hS_conv).trans ?_
  intro p hp; exact ⟨hp.1, hp.2.1, Or.inl hp.2.2⟩

/-- For `0 < a` and `a ≠ 1 / 2`, if all three vertices of `t` lie in the upper half triangle
`{p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ a * p 1 + (1 - a) * p 0 ≤ a}`, then
`t.closedInterior ⊆ (kiteDart a).enclosedRegion`. -/
theorem closedInterior_subset_kiteDart_of_top_tri {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, 0 ≤ t.points i 0 ∧ t.points i 0 ≤ t.points i 1 ∧
      a * t.points i 1 + (1 - a) * t.points i 0 ≤ a) :
    t.closedInterior ⊆ (kiteDart a).enclosedRegion := by
  rw [enclosedRegion_kiteDart_eq_union ha hne]
  refine Subset.trans ?_ subset_union_right
  rw [← t.convexHull_eq_closedInterior, ← (kiteTopTri ha).convexHull_eq_closedInterior]
  refine convexHull_min (by rintro _ ⟨i, rfl⟩; rw [(kiteTopTri ha).convexHull_eq_closedInterior,
    mem_closedInterior_kiteTopTri_iff ha]; exact hv i) (convex_convexHull ℝ _)

/-- For `0 < a` and `a ≠ 1 / 2`, if all three vertices of `t` lie in the lower half triangle
`{p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ a * p 0 + (1 - a) * p 1 ≤ a}`, then
`t.closedInterior ⊆ (kiteDart a).enclosedRegion`. -/
theorem closedInterior_subset_kiteDart_of_bot_tri {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, 0 ≤ t.points i 1 ∧ t.points i 1 ≤ t.points i 0 ∧
      a * t.points i 0 + (1 - a) * t.points i 1 ≤ a) :
    t.closedInterior ⊆ (kiteDart a).enclosedRegion := by
  rw [enclosedRegion_kiteDart_eq_union ha hne]
  refine Subset.trans ?_ subset_union_left
  rw [← t.convexHull_eq_closedInterior, ← (kiteBotTri ha).convexHull_eq_closedInterior]
  refine convexHull_min (by rintro _ ⟨i, rfl⟩; rw [(kiteBotTri ha).convexHull_eq_closedInterior,
    mem_closedInterior_kiteBotTri_iff ha]; exact hv i) (convex_convexHull ℝ _)

/-- For `1 / 2 < a`, if all three vertices of `t` lie in `kiteDartConvexRegion a`, then
`t.closedInterior ⊆ (kiteDart a).enclosedRegion`. -/
theorem closedInterior_subset_kiteDart_of_convex {a : ℝ} (ha : 1 / 2 < a)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : ∀ i : Fin 3, t.points i ∈ kiteDartConvexRegion a) :
    t.closedInterior ⊆ (kiteDart a).enclosedRegion := by
  rw [enclosedRegion_kiteDart_of_half_lt ha, ← t.convexHull_eq_closedInterior]
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i) (convex_kiteDartConvexRegion a)

/-- Monotonicity of `(kiteDart a).enclosedRegion` in `a`. -/
theorem enclosedRegion_kiteDart_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ha_ne : a ≠ 1 / 2)
    (hb_ne : b ≠ 1 / 2) : (kiteDart a).enclosedRegion ⊆ (kiteDart b).enclosedRegion := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [enclosedRegion_kiteDart_eq_union ha ha_ne, enclosedRegion_kiteDart_eq_union hb hb_ne]
  intro p hp
  rcases hp with hp | hp
  · rw [mem_closedInterior_kiteBotTri_iff ha] at hp
    refine Or.inl ((mem_closedInterior_kiteBotTri_iff hb).mpr ⟨hp.1, hp.2.1, ?_⟩)
    have h1 : 0 ≤ 1 - (p 0 - p 1) := by nlinarith
    nlinarith
  · rw [mem_closedInterior_kiteTopTri_iff ha] at hp
    refine Or.inr ((mem_closedInterior_kiteTopTri_iff hb).mpr ⟨hp.1, hp.2.1, ?_⟩)
    have h1 : 0 ≤ 1 - (p 1 - p 0) := by nlinarith
    nlinarith

/-- For `0 < a` and `a ≠ 1 / 2`, `2 ∈ (kiteDart a).equidissectionSpectrum`. -/
theorem two_mem_equidissectionSpectrum_kiteDart {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2) :
    2 ∈ (kiteDart a).equidissectionSpectrum :=
  two_mem_spectrum_of_pair (kiteBotTri ha) (kiteTopTri ha)
    (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      (kiteBotTri ha) (kiteTopTri ha) (planeAff (-1) 1 0) 0
      (fun i ↦ by fin_cases i <;> simp) ⟨1, by simp⟩ (fun j ↦ by fin_cases j <;> simp))
    (enclosedRegion_kiteDart_eq_union ha hne).symm (kiteBotTri_volume ha) (kiteTopTri_volume ha)

/-- For `0 < a` and `a ≠ 1 / 2`, every positive even integer belongs to
`(kiteDart a).equidissectionSpectrum`. -/
theorem even_mem_equidissectionSpectrum_kiteDart {a : ℝ} (ha : 0 < a) (hne : a ≠ 1 / 2)
    {m : ℕ} (hm : Even m) (hpos : 0 < m) : m ∈ (kiteDart a).equidissectionSpectrum :=
  even_mem_equidissectionSpectrum_of_two_mem
    (two_mem_equidissectionSpectrum_kiteDart ha hne) hm hpos

/-- For `0 < a < 1 / 2`, `Polygon.kiteDart a` cannot be equidissected into `1` triangle. -/
theorem one_notMem_equidissectionSpectrum_kiteDart_of_lt_half {a : ℝ} (ha : 0 < a)
    (ha_lt : a < 1 / 2) : 1 ∉ (kiteDart a).equidissectionSpectrum := by
  obtain ⟨hb, _, hEq⟩ := lt_half_preimage_params ha ha_lt
  rw [← hEq, ← equidissectionSpectrum_dart_eq_kiteDart hb]
  exact one_notMem_equidissectionSpectrum_dart hb

/-! ### Section 3: Area-Proportional Refinement -/

/-- **Area-proportional triangle refinement**: if `poly.enclosedRegion` is covered by `m > 0`
triangles with pairwise disjoint open interiors whose areas are proportional to positive integers
`t : Fin m → ℕ`, then `∑ i, t i` belongs to `poly.equidissectionSpectrum`. -/
theorem lemma_one_equidissection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {m : ℕ} (hm : 0 < m) (tri : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior))
    (hcov : (⋃ i : Fin m, (tri i).closedInterior) = poly.enclosedRegion)
    (t : Fin m → ℕ) (ht : ∀ i : Fin m, 0 < t i)
    (hratio : ∀ i j : Fin m, (tri i).volume * (t j : ℝ) = (tri j).volume * (t i : ℝ)) :
    (∑ i : Fin m, t i) ∈ poly.equidissectionSpectrum := by
  rw [mem_equidissectionSpectrum_iff]
  exact EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_fin_ratio
    hm tri hdisj hcov t ht hratio

/-- **Measure-coverage variant for simple polygons**: for a nonempty simple polygon `poly`,
`hcov` may be replaced by containment `∀ i, (tri i).closedInterior ⊆ poly.enclosedRegion` and
area matching `∑ i, (tri i).volume = MeasureTheory.volume.real poly.enclosedRegion`. -/
theorem lemma_one_of_sum_volume_eq {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    {m : ℕ} (hm : 0 < m) (tri : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior))
    (hsub : ∀ i : Fin m, (tri i).closedInterior ⊆ poly.enclosedRegion)
    (hsum : ∑ i : Fin m, (tri i).volume = MeasureTheory.volume.real poly.enclosedRegion)
    (t : Fin m → ℕ) (ht : ∀ i : Fin m, 0 < t i)
    (hratio : ∀ i j : Fin m, (tri i).volume * (t j : ℝ) = (tri j).volume * (t i : ℝ)) :
    (∑ i : Fin m, t i) ∈ poly.equidissectionSpectrum := by
  classical
  have hinj : Function.Injective tri := fun i j heq ↦ by
    by_contra hne
    have hd : Disjoint (interior (tri i).closedInterior) (interior (tri j).closedInterior) :=
      hdisj (Set.mem_univ i) (Set.mem_univ j) hne
    rw [heq, disjoint_self, ← (tri j).convexHull_eq_closedInterior] at hd
    exact (tri j).nonempty_interior_convexHull.ne_empty hd
  let T : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image tri
  have hT_disj : (T : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun u ↦ interior u.closedInterior) := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hdisj (Set.mem_univ i) (Set.mem_univ j) (fun heq ↦ huv (heq ▸ rfl))
  have hT_sub : ∀ u ∈ T, u.closedInterior ⊆ poly.enclosedRegion := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hsub i
  have hT_sum : ∑ u ∈ T, u.volume = MeasureTheory.volume.real poly.enclosedRegion := by
    rw [Finset.sum_image (fun i _ j _ heq ↦ hinj heq)]; exact hsum
  have hdis := hS.isTriangleDissection_of_sum_volume_eq hT_sub hT_disj hT_sum
  have hcov : (⋃ i : Fin m, (tri i).closedInterior) = poly.enclosedRegion := by
    rw [← hdis.2]; ext x; simp [T]
  exact lemma_one_equidissection poly hm tri hdisj hcov t ht hratio

end Polygon

end Papers.arxiv_2308_06423

