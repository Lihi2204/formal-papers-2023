module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Haider, Martin Ehler, Peter Balazs,
   "Convex Geometry of ReLU-layers, Injectivity on the Ball and Local Reconstruction",
   arXiv:2307.09672 (v1), https://arxiv.org/abs/2307.09672. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09672.FrameDefs
public import Papers.arxiv_2307_09672.PolytopeFacets
public import Papers.arxiv_2307_09672.PolytopeBiasEstimation
public import Papers.arxiv_2307_09672.Reconstruction
public import Mathlib.NumberTheory.Real.GoldenRatio

import Papers.arxiv_2307_09672.SimplexExamples
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed

/-!
# Regular Icosahedron Frame and Polytope Bias Estimation in `ℝ³`

Formalization of the 3D regular Icosahedron frame `icosahedronFrame` built on `Real.goldenRatio`,
classification of all 20 triangular facets up to polytope isometry via coordinate sign-flips and
cyclic permutations covering `ℝ³`, exact computation of its PBE biases
(`pbeVertexBias = φ / (1 + φ²)`, `pbeSphereBias = φ / (1 + φ²)`, `pbeBallBias = 0`), `0`-rectifying
injectivity on the unit closed ball, and local reconstruction via facets from Haider, Ehler, and
Balazs (`arXiv:2307.09672v1`), proved under standard Lean axioms.

## Main declarations

* Icosahedron frame and basic frame properties: `icosahedronFrame`, `norm_icosahedronFrame`,
  `isFrame_icosahedronFrame`, `isOmnidirectional_icosahedronFrame`.
* Facet classification and PBE values: `facet_icosahedronFrame_iff`,
  `pbeVertexBias_icosahedronFrame`, `pbeSphereBias_icosahedronFrame`,
  `pbeBallBias_icosahedronFrame`.
* Ball injectivity and local reconstruction: `isAlphaRectifying_icosahedronFrame`,
  `injOn_reluLayer_icosahedronFrame`,
  `exists_isFacet_facetLeftInverse_reluLayer_eq_icosahedronFrame`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Section 4.1, Example 1(b) at `camera_ready.tex:596–617`, Figure `\ref{fig:regular}`, and
Figure `\ref{fig:pbe}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Icosahedron Frame in `ℝ³` -/

section Icosahedron

private lemma eq_of_isFacet_of_mem_facetCone {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) {F G : Set E} (hF : Convex.IsFacet (framePolytope X) F)
    (hG : Convex.IsFacet (framePolytope X) G) {p : E} (hp : p ∈ intrinsicInterior ℝ F)
    (hpG : p ∈ facetCone G) : F = G := by
  let P := framePolytope X
  have hP : Convex.IsPolytope P := isPolytope_framePolytope X
  have hP_conv : Convex ℝ P := convex_framePolytope X
  have hpF : p ∈ F := intrinsicInterior_subset hp
  have hpP : p ∈ P := hF.isFace.subset hpF
  obtain ⟨t, ht0, q, hqG, hpq⟩ := mem_facetCone.mp hpG
  have hqP : q ∈ P := hG.isFace.subset hqG
  have hmem_int : ∀ {u : E} {s : ℝ}, u ∈ P → 0 < s → s < 1 → s • u ∈ interior P := by
    intro u s hu hs0 hs1
    simpa [smul_zero, zero_add] using hP_conv.combo_interior_self_mem_interior h_omni hu
      (sub_pos.mpr hs1) hs0.le (sub_add_cancel 1 s)
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun ht0' ↦
    h_omni.zero_not_mem_facet hF ((by simpa [← ht0'] using hpq) ▸ hpF)
  have ht_eq1 : t = 1 := by
    rcases lt_trichotomy t 1 with ht_lt | ht_eq | ht_gt
    · exact False.elim (hF.ne (IsExposed.eq_of_mem_intrinsicInterior hF.isFace hpF
        (interior_subset_intrinsicInterior (hpq ▸ hmem_int hqP ht_pos ht_lt))))
    · exact ht_eq
    · have hq_eq : q = t⁻¹ • p := by rw [hpq, inv_smul_smul₀ ht_pos.ne']
      exact False.elim (hG.ne (IsExposed.eq_of_mem_intrinsicInterior hG.isFace hqG
        (interior_subset_intrinsicInterior
          (hq_eq ▸ hmem_int hpP (inv_pos.mpr ht_pos) (inv_lt_one_of_one_lt₀ ht_gt)))))
  have hp_mem_G : p ∈ G := by rwa [hpq, ht_eq1, one_smul]
  have hFG : F ⊆ G :=
    ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF.isFace hpP).mpr hp) ▸
      Convex.minimalFace_subset hG.isFace hp_mem_G
  have haff_eq : affineSpan ℝ F = affineSpan ℝ G := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨p, subset_affineSpan ℝ F hpF⟩ (affineSpan_mono ℝ hFG)
    rw [direction_affineSpan, direction_affineSpan]
    refine Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hFG) ?_
    have h1 := hF.finrank_vectorSpan; have h2 := hG.finrank_vectorSpan; omega
  rw [← inter_affineSpan_eq_of_isFace hF.isFace hF.nonempty,
    ← inter_affineSpan_eq_of_isFace hG.isFace hG.nonempty, haff_eq]

/-- The 3D Icosahedron frame built from the 12 normalized cyclic golden-rectangle vertices
`(1 / √(1 + φ²)) • (0, ±1, ±φ), (±1, ±φ, 0), (±φ, 0, ±1)`. -/
def icosahedronFrame : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  let s : ℝ := 1 / Real.sqrt (1 + Real.goldenRatio ^ 2)
  let φ : ℝ := Real.goldenRatio
  ![s • WithLp.toLp 2 ![0, 1, φ], s • WithLp.toLp 2 ![0, -1, φ],
    s • WithLp.toLp 2 ![0, 1, -φ], s • WithLp.toLp 2 ![0, -1, -φ],
    s • WithLp.toLp 2 ![1, φ, 0], s • WithLp.toLp 2 ![-1, φ, 0],
    s • WithLp.toLp 2 ![1, -φ, 0], s • WithLp.toLp 2 ![-1, -φ, 0],
    s • WithLp.toLp 2 ![φ, 0, 1], s • WithLp.toLp 2 ![φ, 0, -1],
    s • WithLp.toLp 2 ![-φ, 0, 1], s • WithLp.toLp 2 ![-φ, 0, -1]]

/-- Definitional equation for `icosahedronFrame`. -/
theorem icosahedronFrame_def :
    icosahedronFrame =
      let s : ℝ := 1 / Real.sqrt (1 + Real.goldenRatio ^ 2)
      let φ : ℝ := Real.goldenRatio
      ![s • WithLp.toLp 2 ![0, 1, φ], s • WithLp.toLp 2 ![0, -1, φ],
        s • WithLp.toLp 2 ![0, 1, -φ], s • WithLp.toLp 2 ![0, -1, -φ],
        s • WithLp.toLp 2 ![1, φ, 0], s • WithLp.toLp 2 ![-1, φ, 0],
        s • WithLp.toLp 2 ![1, -φ, 0], s • WithLp.toLp 2 ![-1, -φ, 0],
        s • WithLp.toLp 2 ![φ, 0, 1], s • WithLp.toLp 2 ![φ, 0, -1],
        s • WithLp.toLp 2 ![-φ, 0, 1], s • WithLp.toLp 2 ![-φ, 0, -1]] := by rfl

private lemma icoDenom_pos : 0 < 1 + Real.goldenRatio ^ 2 := by
  have := sq_nonneg Real.goldenRatio; linarith

private lemma icoSqrt_pos : 0 < Real.sqrt (1 + Real.goldenRatio ^ 2) :=
  Real.sqrt_pos.mpr icoDenom_pos

private lemma inner_smul_toLp3 (s a b c d e f : ℝ) :
    ⟪s • (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![d, e, f]⟫_ℝ = s * (a * d + b * e + c * f) := by
  rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma inner_smul_smul_toLp3 {r : ℝ} (hr : 0 < r) (a b c d e f : ℝ) :
    ⟪(1 / Real.sqrt r) • (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)),
      (1 / Real.sqrt r) • (WithLp.toLp 2 ![d, e, f] : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        (a * d + b * e + c * f) / r := by
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hpos : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hpos, hr.ne']; rw [hsq]; ring

private lemma ico_norm_sq_aux {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1 + Real.goldenRatio ^ 2) :
    ‖(1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) •
      (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) •
      (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_smul_toLp3 icoDenom_pos,
      show a * a + b * b + c * c = 1 + Real.goldenRatio ^ 2 by nlinarith [h],
      div_self icoDenom_pos.ne']
  nlinarith [norm_nonneg ((1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) •
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)))]

/-- Every vector of `icosahedronFrame` has unit Euclidean norm. -/
theorem norm_icosahedronFrame (i : Fin 12) : ‖icosahedronFrame i‖ = 1 := by
  fin_cases i <;> exact ico_norm_sq_aux (by ring)

/-- `icosahedronFrame` is a finite frame of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_icosahedronFrame : FiniteFrame.IsFrame ℝ icosahedronFrame := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
  intro v _
  have hs := icoSqrt_pos
  have hv : v = ((Real.sqrt (1 + Real.goldenRatio ^ 2) / 2) * v 0) •
        (icosahedronFrame 4 - icosahedronFrame 5) +
      ((Real.sqrt (1 + Real.goldenRatio ^ 2) / 2) * v 1) •
        (icosahedronFrame 0 - icosahedronFrame 1) +
      ((Real.sqrt (1 + Real.goldenRatio ^ 2) / 2) * v 2) •
        (icosahedronFrame 8 - icosahedronFrame 9) := by
    ext j; fin_cases j <;> simp [icosahedronFrame] <;> field_simp [hs.ne'] <;> ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨4, rfl⟩)
      (Submodule.subset_span ⟨5, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨8, rfl⟩)
      (Submodule.subset_span ⟨9, rfl⟩)))

private def icoCycleMap : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2, x 0]
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp }
    { toFun := fun x ↦ WithLp.toLp 2 ![x 2, x 0, x 1]
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp }
    (by ext x j; fin_cases j <;> simp)
    (by ext x j; fin_cases j <;> simp)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1; simp [Fin.sum_univ_three]; ring

private def icoSignMap (s : Fin 3 → Bool) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ if s j then -x j else x j
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp }
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ if s j then -x j else x j
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp }
    (by ext x j; dsimp; split_ifs <;> simp)
    (by ext x j; dsimp; split_ifs <;> simp)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp; split_ifs <;> simp

private lemma icoCycleMap_apply (x : EuclideanSpace ℝ (Fin 3)) :
    icoCycleMap x = WithLp.toLp 2 ![x 1, x 2, x 0] := rfl

private lemma icoCycleMap_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    icoCycleMap.symm x = WithLp.toLp 2 ![x 2, x 0, x 1] := rfl

private lemma icoSignMap_apply (s : Fin 3 → Bool) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    icoSignMap s x j = if s j then -x j else x j := rfl

private lemma icoSignMap_involutive (s : Fin 3 → Bool) (y : EuclideanSpace ℝ (Fin 3)) :
    icoSignMap s (icoSignMap s y) = y := by
  ext j; rw [icoSignMap_apply, icoSignMap_apply]; split_ifs <;> simp

private def icoPreserves (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ π : Equiv.Perm (Fin 12), ∀ i, e (icosahedronFrame i) = icosahedronFrame (π i)

private lemma icoPreserves_symm {e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (he : icoPreserves e) : icoPreserves e.symm := by
  obtain ⟨π, hπ⟩ := he
  exact ⟨π.symm, fun i ↦ e.injective (by rw [e.apply_symm_apply, hπ, Equiv.apply_symm_apply])⟩

private lemma icoPreserves_trans {e₁ e₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h₁ : icoPreserves e₁) (h₂ : icoPreserves e₂) : icoPreserves (e₁.trans e₂) := by
  obtain ⟨π₁, hπ₁⟩ := h₁; obtain ⟨π₂, hπ₂⟩ := h₂
  exact ⟨π₁.trans π₂, fun i ↦ by simp [hπ₁, hπ₂]⟩

private lemma icoPreserves_cycle : icoPreserves icoCycleMap := by
  refine ⟨Equiv.addRight (4 : Fin 12), fun i ↦ ?_⟩
  fin_cases i <;> (ext j; fin_cases j <;> simp [icoCycleMap_apply, icosahedronFrame])

private lemma icoPreserves_sign (s : Fin 3 → Bool) : icoPreserves (icoSignMap s) := by
  have hflip2 : icoPreserves (icoSignMap ![false, false, true]) := by
    let f : Fin 12 → Fin 12 := ![2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10]
    have hinv : Function.Involutive f := fun i ↦ by fin_cases i <;> rfl
    refine ⟨⟨f, f, hinv, hinv⟩, fun i ↦ ?_⟩
    change icoSignMap ![false, false, true] (icosahedronFrame i) = icosahedronFrame (f i)
    fin_cases i <;> (ext j; fin_cases j <;> simp [f, icoSignMap_apply, icosahedronFrame])
  have hflip0 : icoPreserves (icoSignMap ![true, false, false]) := by
    have heq : icoSignMap ![true, false, false] =
        (icoCycleMap.trans (icoSignMap ![false, false, true])).trans icoCycleMap.symm := by
      ext x j; fin_cases j <;> simp [icoSignMap_apply, icoCycleMap_apply, icoCycleMap_symm_apply]
    rw [heq]
    exact icoPreserves_trans (icoPreserves_trans icoPreserves_cycle hflip2)
      (icoPreserves_symm icoPreserves_cycle)
  have hflip1 : icoPreserves (icoSignMap ![false, true, false]) := by
    have heq : icoSignMap ![false, true, false] =
        (icoCycleMap.symm.trans (icoSignMap ![false, false, true])).trans icoCycleMap := by
      ext x j; fin_cases j <;> simp [icoSignMap_apply, icoCycleMap_apply, icoCycleMap_symm_apply]
    rw [heq]
    exact icoPreserves_trans (icoPreserves_trans (icoPreserves_symm icoPreserves_cycle) hflip2)
      icoPreserves_cycle
  have hdecomp : icoSignMap s =
      ((if s 0 then icoSignMap ![true, false, false] else LinearIsometryEquiv.refl ℝ _).trans
        (if s 1 then icoSignMap ![false, true, false] else LinearIsometryEquiv.refl ℝ _)).trans
        (if s 2 then icoSignMap ![false, false, true] else LinearIsometryEquiv.refl ℝ _) := by
    ext x j
    fin_cases j <;>
      (cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
        simp [icoSignMap_apply, h0, h1, h2])
  rw [hdecomp]
  have hrefl : icoPreserves (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨Equiv.refl _, fun _ ↦ rfl⟩
  refine icoPreserves_trans (icoPreserves_trans ?_ ?_) ?_
  · cases s 0 <;> simp [hflip0, hrefl]
  · cases s 1 <;> simp [hflip1, hrefl]
  · cases s 2 <;> simp [hflip2, hrefl]

private lemma icoPreserves_polytope {e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (he : icoPreserves e) :
    e '' framePolytope icosahedronFrame = framePolytope icosahedronFrame := by
  obtain ⟨π, hπ⟩ := he
  have hrange : e '' Set.range icosahedronFrame = Set.range icosahedronFrame := by
    ext y; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨π i, (hπ i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨icosahedronFrame (π.symm i), ⟨π.symm i, rfl⟩, by rw [hπ, Equiv.apply_symm_apply]⟩
  rw [framePolytope_def]
  exact (e.toLinearMap.image_convexHull (Set.range icosahedronFrame)).trans
    (congrArg (convexHull ℝ) hrange)

private lemma ico_oct_combo_aux {S φ x0 x1 x2 : ℝ} (hS : S ≠ 0) (hD : 1 + φ ^ 3 ≠ 0) :
    let D := 1 + φ ^ 3
    let a := S * (x1 + φ ^ 2 * x2 - φ * x0) / D
    let b := S * (x0 + φ ^ 2 * x1 - φ * x2) / D
    let c := S * (x2 + φ ^ 2 * x0 - φ * x1) / D
    a * (1 / S * 0) + b * (1 / S * 1) + c * (1 / S * φ) = x0 ∧
    a * (1 / S * 1) + b * (1 / S * φ) + c * (1 / S * 0) = x1 ∧
    a * (1 / S * φ) + b * (1 / S * 0) + c * (1 / S * 1) = x2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hS, hD] <;> ring

private lemma ico_oct_combo (x : EuclideanSpace ℝ (Fin 3)) :
    let D : ℝ := 1 + Real.goldenRatio ^ 3
    let S : ℝ := Real.sqrt (1 + Real.goldenRatio ^ 2)
    (S * (x 1 + Real.goldenRatio ^ 2 * x 2 - Real.goldenRatio * x 0) / D) • icosahedronFrame 0 +
      (S * (x 0 + Real.goldenRatio ^ 2 * x 1 - Real.goldenRatio * x 2) / D) • icosahedronFrame 4 +
      (S * (x 2 + Real.goldenRatio ^ 2 * x 0 - Real.goldenRatio * x 1) / D) • icosahedronFrame 8 =
        x := by
  have hD : (1 : ℝ) + Real.goldenRatio ^ 3 ≠ 0 := by positivity
  have h := ico_oct_combo_aux (x0 := x 0) (x1 := x 1) (x2 := x 2) icoSqrt_pos.ne' hD
  ext j; fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private lemma sum_fin12_six {M : Type*} [AddCommMonoid M] (f : Fin 12 → M)
    (h1 : f 1 = 0) (h2 : f 2 = 0) (h5 : f 5 = 0) (h6 : f 6 = 0) (h9 : f 9 = 0) (h10 : f 10 = 0) :
    ∑ i : Fin 12, f i = f 0 + f 3 + f 4 + f 7 + f 8 + f 11 := by
  have hsum : ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]; rfl
  rw [hsum, h1, h2, h5, h6, h9, h10]; simp only [add_zero]

/-- `icosahedronFrame` is omnidirectional (`0 ∈ interior (framePolytope icosahedronFrame)`). -/
theorem isOmnidirectional_icosahedronFrame : IsOmnidirectional icosahedronFrame := by
  have hs := icoSqrt_pos
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  let D : ℝ := 1 + Real.goldenRatio ^ 3
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let S : ℝ := Real.sqrt (1 + Real.goldenRatio ^ 2)
  let M : ℝ := (1 + Real.goldenRatio ^ 2 + Real.goldenRatio) * S / D
  have hM_pos : 0 < M := by dsimp [M, S]; positivity
  let r : ℝ := 1 / (6 * M)
  have hr : 0 < r := by positivity
  rw [isOmnidirectional_iff, mem_interior]
  refine ⟨Metric.ball 0 r, fun x hx ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord : ∀ j : Fin 3, |x j| ≤ r := fun j ↦ (PiLp.norm_apply_le x j).trans hx.le
  let a : ℝ := S * (x 1 + Real.goldenRatio ^ 2 * x 2 - Real.goldenRatio * x 0) / D
  let b : ℝ := S * (x 0 + Real.goldenRatio ^ 2 * x 1 - Real.goldenRatio * x 2) / D
  let c : ℝ := S * (x 2 + Real.goldenRatio ^ 2 * x 0 - Real.goldenRatio * x 1) / D
  have hbound : ∀ u v w : ℝ, |u| ≤ r → |v| ≤ r → |w| ≤ r →
      |S * (u + Real.goldenRatio ^ 2 * v - Real.goldenRatio * w) / D| ≤ 1 / 6 := by
    intro u v w hu hv hw
    have htri : |u + Real.goldenRatio ^ 2 * v - Real.goldenRatio * w| ≤
        (1 + Real.goldenRatio ^ 2 + Real.goldenRatio) * r := by
      have h1 := abs_sub (u + Real.goldenRatio ^ 2 * v) (Real.goldenRatio * w)
      have h2 := abs_add_le u (Real.goldenRatio ^ 2 * v)
      rw [abs_mul, abs_of_pos hphi_pos] at h1
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hphi_pos)] at h2
      nlinarith [sq_nonneg Real.goldenRatio, hphi_pos]
    rw [abs_div, abs_of_pos hD_pos, abs_mul, abs_of_pos hs]
    calc S * |u + Real.goldenRatio ^ 2 * v - Real.goldenRatio * w| / D
        ≤ S * ((1 + Real.goldenRatio ^ 2 + Real.goldenRatio) * r) / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hs.le) hD_pos.le
      _ = M * r := by dsimp only [M]; ring
      _ = 1 / 6 := by dsimp only [r]; field_simp [hM_pos.ne']
  have ha : -(1 / 6) ≤ a ∧ a ≤ 1 / 6 :=
    abs_le.mp (hbound (x 1) (x 2) (x 0) (hcoord 1) (hcoord 2) (hcoord 0))
  have hb : -(1 / 6) ≤ b ∧ b ≤ 1 / 6 :=
    abs_le.mp (hbound (x 0) (x 1) (x 2) (hcoord 0) (hcoord 1) (hcoord 2))
  have hc : -(1 / 6) ≤ c ∧ c ≤ 1 / 6 :=
    abs_le.mp (hbound (x 2) (x 0) (x 1) (hcoord 2) (hcoord 0) (hcoord 1))
  have hneg3 : icosahedronFrame 3 = -icosahedronFrame 0 := by
    ext j; fin_cases j <;> simp [icosahedronFrame]
  have hneg7 : icosahedronFrame 7 = -icosahedronFrame 4 := by
    ext j; fin_cases j <;> simp [icosahedronFrame]
  have hneg11 : icosahedronFrame 11 = -icosahedronFrame 8 := by
    ext j; fin_cases j <;> simp [icosahedronFrame]
  let w : Fin 12 → ℝ :=
    ![1 / 6 + a / 2, 0, 0, 1 / 6 - a / 2, 1 / 6 + b / 2, 0, 0, 1 / 6 - b / 2,
      1 / 6 + c / 2, 0, 0, 1 / 6 - c / 2]
  rw [mem_framePolytope_iff_convexCombo]
  refine ⟨w, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> dsimp [w] <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  · rw [sum_fin12_six w rfl rfl rfl rfl rfl rfl]
    change (1 / 6 + a / 2) + (1 / 6 - a / 2) + (1 / 6 + b / 2) + (1 / 6 - b / 2) +
      (1 / 6 + c / 2) + (1 / 6 - c / 2) = 1
    ring
  · rw [sum_fin12_six (fun i ↦ w i • icosahedronFrame i) (zero_smul _ _) (zero_smul _ _)
      (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)]
    change (1 / 6 + a / 2) • icosahedronFrame 0 + (1 / 6 - a / 2) • icosahedronFrame 3 +
        (1 / 6 + b / 2) • icosahedronFrame 4 + (1 / 6 - b / 2) • icosahedronFrame 7 +
        (1 / 6 + c / 2) • icosahedronFrame 8 + (1 / 6 - c / 2) • icosahedronFrame 11 = x
    rw [hneg3, hneg7, hneg11]
    convert ico_oct_combo x using 1
    module

private def icoOctFacet : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({icosahedronFrame 0, icosahedronFrame 4, icosahedronFrame 8} :
    Set (EuclideanSpace ℝ (Fin 3)))

private def icoEdgeFacet : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({icosahedronFrame 0, icosahedronFrame 1, icosahedronFrame 8} :
    Set (EuclideanSpace ℝ (Fin 3)))

private lemma ico_supportFace_and_indices {u : EuclideanSpace ℝ (Fin 3)} {M : ℝ}
    {S : Finset (Fin 12)} (hS_ne : S.Nonempty)
    (heq : ∀ i ∈ S, ⟪icosahedronFrame i, u⟫_ℝ = M)
    (hlt : ∀ i, i ∉ S → ⟪icosahedronFrame i, u⟫_ℝ < M) :
    Convex.IsFace (framePolytope icosahedronFrame)
        (convexHull ℝ (icosahedronFrame '' (S : Set (Fin 12)))) ∧
      facetIndices icosahedronFrame (convexHull ℝ (icosahedronFrame '' (S : Set (Fin 12)))) =
        S := by
  have hle : ∀ i : Fin 12, ⟪icosahedronFrame i, u⟫_ℝ ≤ M := fun i ↦
    if hi : i ∈ S then (heq i hi).le else (hlt i hi).le
  have hface := Convex.isFace_supportFaceSet (framePolytope icosahedronFrame) u
  have hidx : facetIndices icosahedronFrame
      (Convex.supportFaceSet (framePolytope icosahedronFrame) u) = S := by
    ext i; rw [mem_facetIndices, Convex.mem_supportFaceSet_iff]; constructor
    · rintro ⟨_, hmax⟩; by_contra hi
      obtain ⟨j, hj⟩ := hS_ne
      linarith [hmax (icosahedronFrame j) (mem_framePolytope _ j), heq j hj, hlt i hi]
    · intro hi; refine ⟨mem_framePolytope _ i, fun y hyP ↦ ?_⟩
      rw [heq i hi]
      have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 3) | ⟪z, u⟫_ℝ ≤ M} := by
        convert (convex_Iic M).linear_preimage (innerSL ℝ u).toLinearMap using 1
        ext z; simp [real_inner_comm]
      exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact hle j) hconv hyP
  have hsupp : Convex.supportFaceSet (framePolytope icosahedronFrame) u =
      convexHull ℝ (icosahedronFrame '' (S : Set (Fin 12))) := by
    rw [face_eq_convexHull_facetIndices hface, hidx]
  exact ⟨hsupp ▸ hface, hsupp ▸ hidx⟩

private lemma ico_oct_dot (i : Fin 12) :
    ⟪icosahedronFrame i, WithLp.toLp 2 ![1, 1, 1]⟫_ℝ =
      (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
        (![1 + Real.goldenRatio, -1 + Real.goldenRatio, 1 - Real.goldenRatio, -1 - Real.goldenRatio,
           1 + Real.goldenRatio, -1 + Real.goldenRatio, 1 - Real.goldenRatio, -1 - Real.goldenRatio,
           1 + Real.goldenRatio, -1 + Real.goldenRatio, 1 - Real.goldenRatio,
           -1 - Real.goldenRatio] i) := by
  fin_cases i <;> (dsimp [icosahedronFrame]; rw [inner_smul_toLp3]; ring)

private lemma ico_edge_dot_aux {s φ : ℝ} (hφ2 : φ ^ 2 = φ + 1) (i : Fin 12) :
    ⟪(![s • WithLp.toLp 2 ![0, 1, φ], s • WithLp.toLp 2 ![0, -1, φ],
        s • WithLp.toLp 2 ![0, 1, -φ], s • WithLp.toLp 2 ![0, -1, -φ],
        s • WithLp.toLp 2 ![1, φ, 0], s • WithLp.toLp 2 ![-1, φ, 0],
        s • WithLp.toLp 2 ![1, -φ, 0], s • WithLp.toLp 2 ![-1, -φ, 0],
        s • WithLp.toLp 2 ![φ, 0, 1], s • WithLp.toLp 2 ![φ, 0, -1],
        s • WithLp.toLp 2 ![-φ, 0, 1], s • WithLp.toLp 2 ![-φ, 0, -1]] :
        Fin 12 → EuclideanSpace ℝ (Fin 3)) i, WithLp.toLp 2 ![1, 0, φ ^ 2]⟫_ℝ =
      s * (![2 * φ + 1, 2 * φ + 1, -(2 * φ + 1), -(2 * φ + 1), 1, -1, 1, -1,
             2 * φ + 1, -1, 1, -(2 * φ + 1)] i) := by
  fin_cases i <;> (dsimp; rw [inner_smul_toLp3]; congr 1; nlinarith [hφ2])

private lemma ico_edge_dot (i : Fin 12) :
    ⟪icosahedronFrame i, WithLp.toLp 2 ![1, 0, Real.goldenRatio ^ 2]⟫_ℝ =
      (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
        (![2 * Real.goldenRatio + 1, 2 * Real.goldenRatio + 1, -(2 * Real.goldenRatio + 1),
           -(2 * Real.goldenRatio + 1), 1, -1, 1, -1, 2 * Real.goldenRatio + 1, -1, 1,
           -(2 * Real.goldenRatio + 1)] i) := ico_edge_dot_aux Real.goldenRatio_sq i

private lemma finrank_vectorSpan_convexHull_three_of_det01 {u v w : EuclideanSpace ℝ (Fin 3)}
    (hdet : (v - u) 0 * (w - u) 1 - (v - u) 1 * (w - u) 0 ≠ 0) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))))) = 2 := by
  have hind : LinearIndependent ℝ ![v - u, w - u] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have h0 : c 0 * (v - u) 0 + c 1 * (w - u) 0 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hc
    have h1 : c 0 * (v - u) 1 + c 1 * (w - u) 1 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hc
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination (w - u) 1 * h0 - (w - u) 0 * h1)).resolve_right hdet
    have hc1 : c 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination -(v - u) 1 * h0 + (v - u) 0 * h1)).resolve_right hdet
    fin_cases i <;> assumption
  have haff : AffineIndependent ℝ ![u, v, w] := by
    rw [affineIndependent_iff_linearIndependent_sub_zero]
    convert hind using 1; ext i; fin_cases i <;> rfl
  have hrange : Set.range ![u, v, w] = {u, v, w} := by ext x; simp; tauto
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, ← hrange]
  exact haff.finrank_vectorSpan (Fintype.card_fin 3)

private lemma ico_oct_face_and_indices :
    Convex.IsFace (framePolytope icosahedronFrame) icoOctFacet ∧
      facetIndices icosahedronFrame icoOctFacet = {0, 4, 8} := by
  have hinv_pos : 0 < 1 / Real.sqrt (1 + Real.goldenRatio ^ 2) := div_pos one_pos icoSqrt_pos
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hset : convexHull ℝ (icosahedronFrame '' (({0, 4, 8} : Finset (Fin 12)) : Set (Fin 12))) =
      icoOctFacet := by simp [icoOctFacet]
  rw [← hset]
  exact ico_supportFace_and_indices (u := WithLp.toLp 2 ![1, 1, 1])
    (M := (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) * (1 + Real.goldenRatio))
    ⟨0, by simp⟩
    (fun i hi ↦ by rw [ico_oct_dot]; fin_cases i <;> simp at hi ⊢)
    (fun i hi ↦ by
      rw [ico_oct_dot]; refine mul_lt_mul_of_pos_left ?_ hinv_pos
      fin_cases i <;> simp at hi ⊢ <;> linarith)

private lemma ico_edge_face_and_indices :
    Convex.IsFace (framePolytope icosahedronFrame) icoEdgeFacet ∧
      facetIndices icosahedronFrame icoEdgeFacet = {0, 1, 8} := by
  have hinv_pos : 0 < 1 / Real.sqrt (1 + Real.goldenRatio ^ 2) := div_pos one_pos icoSqrt_pos
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hset : convexHull ℝ (icosahedronFrame '' (({0, 1, 8} : Finset (Fin 12)) : Set (Fin 12))) =
      icoEdgeFacet := by simp [icoEdgeFacet]
  rw [← hset]
  exact ico_supportFace_and_indices (u := WithLp.toLp 2 ![1, 0, Real.goldenRatio ^ 2])
    (M := (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) * (2 * Real.goldenRatio + 1))
    ⟨0, by simp⟩
    (fun i hi ↦ by rw [ico_edge_dot]; fin_cases i <;> simp at hi ⊢)
    (fun i hi ↦ by
      rw [ico_edge_dot]; refine mul_lt_mul_of_pos_left ?_ hinv_pos
      fin_cases i <;> simp at hi ⊢ <;> linarith)

private lemma ico_base_facets :
    Convex.IsFacet (framePolytope icosahedronFrame) icoOctFacet ∧
      Convex.IsFacet (framePolytope icosahedronFrame) icoEdgeFacet := by
  let s : ℝ := 1 / Real.sqrt (1 + Real.goldenRatio ^ 2)
  have hs_pos : 0 < s := div_pos one_pos icoSqrt_pos
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hPdim : finrank ℝ (vectorSpan ℝ (framePolytope icosahedronFrame)) = 3 := by
    have hvec : vectorSpan ℝ (framePolytope icosahedronFrame) = ⊤ := by
      rw [eq_top_iff, ← FiniteFrame.isFrame_iff_span_range_eq_top.mp isFrame_icosahedronFrame,
        Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa using vsub_mem_vectorSpan ℝ (mem_framePolytope icosahedronFrame i)
        isOmnidirectional_icosahedronFrame.zero_mem_framePolytope
    rw [hvec, finrank_top, finrank_euclideanSpace_fin]
  have hOct_dim : finrank ℝ (vectorSpan ℝ icoOctFacet) = 2 := by
    refine finrank_vectorSpan_convexHull_three_of_det01 ?_
    change (s * 1 - s * 0) * (s * 0 - s * 1) -
      (s * Real.goldenRatio - s * 1) * (s * Real.goldenRatio - s * 0) ≠ 0
    have hfac : (s * 1 - s * 0) * (s * 0 - s * 1) -
        (s * Real.goldenRatio - s * 1) * (s * Real.goldenRatio - s * 0) =
        -s ^ 2 * (Real.goldenRatio ^ 2 - Real.goldenRatio + 1) := by ring
    rw [hfac]; nlinarith [sq_pos_of_pos hs_pos, hphi_sq]
  have hEdge_dim : finrank ℝ (vectorSpan ℝ icoEdgeFacet) = 2 := by
    refine finrank_vectorSpan_convexHull_three_of_det01 ?_
    change (s * 0 - s * 0) * (s * 0 - s * 1) -
      (s * -1 - s * 1) * (s * Real.goldenRatio - s * 0) ≠ 0
    have hfac : (s * 0 - s * 0) * (s * 0 - s * 1) -
        (s * -1 - s * 1) * (s * Real.goldenRatio - s * 0) =
        s ^ 2 * (2 * Real.goldenRatio) := by ring
    rw [hfac]; nlinarith [sq_pos_of_pos hs_pos, hphi_pos]
  exact ⟨(Convex.isFacet_iff_finrank_vectorSpan.mpr
    ⟨ico_oct_face_and_indices.1, ⟨icosahedronFrame 0, subset_convexHull ℝ _ (by simp)⟩,
      by rw [hOct_dim, hPdim]⟩),
    (Convex.isFacet_iff_finrank_vectorSpan.mpr
      ⟨ico_edge_face_and_indices.1, ⟨icosahedronFrame 0, subset_convexHull ℝ _ (by simp)⟩,
        by rw [hEdge_dim, hPdim]⟩)⟩

private lemma ico_edge_combo_aux {S φ y0 y1 y2 : ℝ} (hS : S ≠ 0) (hφ : φ ≠ 0) :
    let c3 := S * (y0 / φ)
    let c1 := S * ((y2 - y0 / φ) / φ + y1) / 2
    let c2 := S * ((y2 - y0 / φ) / φ - y1) / 2
    c1 * (1 / S * 0) + c2 * (1 / S * 0) + c3 * (1 / S * φ) = y0 ∧
    c1 * (1 / S * 1) + c2 * (1 / S * (-1)) + c3 * (1 / S * 0) = y1 ∧
    c1 * (1 / S * φ) + c2 * (1 / S * φ) + c3 * (1 / S * 1) = y2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hS, hφ] <;> ring

private lemma ico_edge_diff_nonneg {φ y0 y1 y2 : ℝ} (hφ : 0 < φ)
    (hineq : y0 + φ ^ 2 * y1 ≤ φ * y2) : 0 ≤ (y2 - y0 / φ) / φ - y1 := by
  have h3 : ((y2 - y0 / φ) / φ - y1) * φ ^ 2 = φ * y2 - y0 - φ ^ 2 * y1 := by
    field_simp [hφ.ne']
  nlinarith [sq_pos_of_pos hφ]

private lemma ico_nonneg_cone_cover {x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hx2 : 0 ≤ x 2) :
    x ∈ facetCone icoOctFacet ∨ x ∈ facetCone icoEdgeFacet ∨
      x ∈ facetCone (icoCycleMap '' icoEdgeFacet) ∨
      x ∈ facetCone (icoCycleMap.symm '' icoEdgeFacet) := by
  have hs := icoSqrt_pos
  have hphi_pos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have hcone_edge : ∀ (y : EuclideanSpace ℝ (Fin 3)),
      0 ≤ y 0 → 0 ≤ y 1 → 0 ≤ y 2 →
      y 0 + Real.goldenRatio ^ 2 * y 1 ≤ Real.goldenRatio * y 2 →
      y ∈ facetCone icoEdgeFacet := by
    intro y hy0 hy1 hy2 hineq
    let S : ℝ := Real.sqrt (1 + Real.goldenRatio ^ 2)
    let c3 : ℝ := S * (y 0 / Real.goldenRatio)
    let c1 : ℝ := S * ((y 2 - y 0 / Real.goldenRatio) / Real.goldenRatio + y 1) / 2
    let c2 : ℝ := S * ((y 2 - y 0 / Real.goldenRatio) / Real.goldenRatio - y 1) / 2
    have hdiff_nn := ico_edge_diff_nonneg hphi_pos hineq
    refine mem_facetCone_convexHull_three (a := c1) (b := c2) (c := c3)
      (div_nonneg (mul_nonneg hs.le (by linarith)) (by norm_num))
      (div_nonneg (mul_nonneg hs.le hdiff_nn) (by norm_num))
      (mul_nonneg hs.le (div_nonneg hy0 hphi_pos.le)) ?_
    have h := ico_edge_combo_aux (y0 := y 0) (y1 := y 1) (y2 := y 2) hs.ne' hphi_pos.ne'
    ext j; fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  by_cases h1 : x 0 + Real.goldenRatio ^ 2 * x 1 ≤ Real.goldenRatio * x 2
  · exact Or.inr (Or.inl (hcone_edge x hx0 hx1 hx2 h1))
  · by_cases h2 : x 1 + Real.goldenRatio ^ 2 * x 2 ≤ Real.goldenRatio * x 0
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨t, ht0, p, hp, hpeq⟩ := mem_facetCone.mp (hcone_edge (icoCycleMap x) hx1 hx2 hx0 h2)
      exact mem_facetCone.mpr ⟨t, ht0, icoCycleMap.symm p, ⟨p, hp, rfl⟩,
        by rw [← map_smul, ← hpeq, icoCycleMap.symm_apply_apply]⟩
    · by_cases h3 : x 2 + Real.goldenRatio ^ 2 * x 0 ≤ Real.goldenRatio * x 1
      · refine Or.inr (Or.inr (Or.inl ?_))
        obtain ⟨t, ht0, p, hp, hpeq⟩ :=
          mem_facetCone.mp (hcone_edge (icoCycleMap.symm x) hx2 hx0 hx1 h3)
        exact mem_facetCone.mpr ⟨t, ht0, icoCycleMap p, ⟨p, hp, rfl⟩,
          by rw [← map_smul, ← hpeq, icoCycleMap.apply_symm_apply]⟩
      · left
        have h1' := (not_le.mp h1).le; have h2' := (not_le.mp h2).le; have h3' := (not_le.mp h3).le
        have hD_pos : (0 : ℝ) < 1 + Real.goldenRatio ^ 3 := by positivity
        exact mem_facetCone_convexHull_three
          (div_nonneg (mul_nonneg hs.le (by linarith)) hD_pos.le)
          (div_nonneg (mul_nonneg hs.le (by linarith)) hD_pos.le)
          (div_nonneg (mul_nonneg hs.le (by linarith)) hD_pos.le)
          (ico_oct_combo x)

private lemma ico_facet_orbit (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : Convex.IsFacet (framePolytope icosahedronFrame) F) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      icoPreserves e ∧ (F = e '' icoOctFacet ∨ F = e '' icoEdgeFacet) := by
  have h_omni := isOmnidirectional_icosahedronFrame
  obtain ⟨p, hp_int⟩ :=
    hF.nonempty.intrinsicInterior (hF.isFace.convex (convex_framePolytope icosahedronFrame))
  let s : Fin 3 → Bool := fun j ↦ decide (p j < 0)
  let σ := icoSignMap s
  have hσ_pres : icoPreserves σ := icoPreserves_sign s
  have hσ_inv : ∀ y, σ (σ y) = y := icoSignMap_involutive s
  have hσp : ∀ j : Fin 3, 0 ≤ σ p j := fun j ↦ by
    rw [icoSignMap_apply]; dsimp only [s]; split_ifs with h
    · have : p j < 0 := of_decide_eq_true h; linarith
    · have : ¬ p j < 0 := of_decide_eq_false (Bool.eq_false_iff.mpr h); linarith
  have hbase := ico_base_facets
  have hstep : ∀ (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (H : Set (EuclideanSpace ℝ (Fin 3))),
      icoPreserves e → Convex.IsFacet (framePolytope icosahedronFrame) H →
      p ∈ facetCone (e '' H) → F = e '' H := by
    intro e H he hH hp_cone
    have heH : Convex.IsFacet (framePolytope icosahedronFrame) (e '' H) := by
      have := (Convex.isFacet_image_linearIsometryEquiv e _ _).mpr hH
      rwa [icoPreserves_polytope he] at this
    exact eq_of_isFacet_of_mem_facetCone h_omni hF heH hp_int hp_cone
  rcases ico_nonneg_cone_cover (hσp 0) (hσp 1) (hσp 2) with h | h | h | h
  · obtain ⟨t, ht0, q, hq, hqeq⟩ := mem_facetCone.mp h
    exact ⟨σ, hσ_pres, Or.inl (hstep σ icoOctFacet hσ_pres hbase.1
      (mem_facetCone.mpr ⟨t, ht0, σ q, ⟨q, hq, rfl⟩, by rw [← map_smul, ← hqeq, hσ_inv]⟩))⟩
  · obtain ⟨t, ht0, q, hq, hqeq⟩ := mem_facetCone.mp h
    exact ⟨σ, hσ_pres, Or.inr (hstep σ icoEdgeFacet hσ_pres hbase.2
      (mem_facetCone.mpr ⟨t, ht0, σ q, ⟨q, hq, rfl⟩, by rw [← map_smul, ← hqeq, hσ_inv]⟩))⟩
  · obtain ⟨t, ht0, _, ⟨r, hr, rfl⟩, hqeq⟩ := mem_facetCone.mp h
    let e := icoCycleMap.trans σ
    have he : icoPreserves e := icoPreserves_trans icoPreserves_cycle hσ_pres
    exact ⟨e, he, Or.inr (hstep e icoEdgeFacet he hbase.2
      (mem_facetCone.mpr ⟨t, ht0, e r, ⟨r, hr, rfl⟩, by
        change p = t • σ (icoCycleMap r); rw [← map_smul, ← hqeq, hσ_inv]⟩))⟩
  · obtain ⟨t, ht0, _, ⟨r, hr, rfl⟩, hqeq⟩ := mem_facetCone.mp h
    let e := icoCycleMap.symm.trans σ
    have he : icoPreserves e := icoPreserves_trans (icoPreserves_symm icoPreserves_cycle) hσ_pres
    exact ⟨e, he, Or.inr (hstep e icoEdgeFacet he hbase.2
      (mem_facetCone.mpr ⟨t, ht0, e r, ⟨r, hr, rfl⟩, by
        change p = t • σ (icoCycleMap.symm r); rw [← map_smul, ← hqeq, hσ_inv]⟩))⟩

/-- Every facet of `framePolytope icosahedronFrame` is isometric (via a polytope symmetry) to
either the octant triangle `{X 0, X 4, X 8}` or the edge triangle `{X 0, X 1, X 8}`. -/
theorem facet_icosahedronFrame_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsFacet (framePolytope icosahedronFrame) F ↔
      ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        e '' framePolytope icosahedronFrame = framePolytope icosahedronFrame ∧
        (F = e '' convexHull ℝ ({icosahedronFrame 0, icosahedronFrame 4, icosahedronFrame 8} :
            Set (EuclideanSpace ℝ (Fin 3))) ∨
          F = e '' convexHull ℝ ({icosahedronFrame 0, icosahedronFrame 1, icosahedronFrame 8} :
            Set (EuclideanSpace ℝ (Fin 3)))) := by
  constructor
  · intro hF; obtain ⟨e, he, h⟩ := ico_facet_orbit F hF; exact ⟨e, icoPreserves_polytope he, h⟩
  · rintro ⟨e, heP, rfl | rfl⟩
    · have h := (Convex.isFacet_image_linearIsometryEquiv e _ _).mpr ico_base_facets.1
      rwa [heP] at h
    · have h := (Convex.isFacet_image_linearIsometryEquiv e _ _).mpr ico_base_facets.2
      rwa [heP] at h

private lemma ico_exists_symm_to_zero (i : Fin 12) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      icoPreserves e ∧ e (icosahedronFrame 0) = icosahedronFrame i := by
  let g : Fin 12 → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ![icoSignMap ![false, false, false], icoSignMap ![false, true, false],
      icoSignMap ![false, false, true], icoSignMap ![false, true, true],
      icoCycleMap, icoCycleMap.trans (icoSignMap ![true, false, false]),
      icoCycleMap.trans (icoSignMap ![false, true, false]),
      icoCycleMap.trans (icoSignMap ![true, true, false]),
      icoCycleMap.symm, icoCycleMap.symm.trans (icoSignMap ![false, false, true]),
      icoCycleMap.symm.trans (icoSignMap ![true, false, false]),
      icoCycleMap.symm.trans (icoSignMap ![true, false, true])]
  refine ⟨g i, ?_, ?_⟩
  · fin_cases i <;> dsimp [g] <;>
      (first | exact icoPreserves_sign _ | exact icoPreserves_cycle |
        exact icoPreserves_symm icoPreserves_cycle |
        exact icoPreserves_trans icoPreserves_cycle (icoPreserves_sign _) |
        exact icoPreserves_trans (icoPreserves_symm icoPreserves_cycle) (icoPreserves_sign _))
  · fin_cases i <;>
      (ext j; fin_cases j <;>
        simp [g, icoSignMap_apply, icoCycleMap_apply, icoCycleMap_symm_apply, icosahedronFrame])

private lemma ico_pair_inner_ge {u v : EuclideanSpace ℝ (Fin 3)} {a b c d e f : ℝ}
    (hu : u = (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) • WithLp.toLp 2 ![a, b, c])
    (hv : v = (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) • WithLp.toLp 2 ![d, e, f])
    (hge : Real.goldenRatio ≤ a * d + b * e + c * f) :
    Real.goldenRatio / (1 + Real.goldenRatio ^ 2) ≤ ⟪u, v⟫_ℝ := by
  rw [hu, hv, inner_smul_smul_toLp3 icoDenom_pos]
  exact div_le_div_of_nonneg_right hge icoDenom_pos.le

private lemma ico_base_vertex_inner_ge {k₁ k₂ : Fin 12}
    (hk : (k₁ ∈ ({0, 4, 8} : Finset (Fin 12)) ∧ k₂ ∈ ({0, 4, 8} : Finset (Fin 12))) ∨
      (k₁ ∈ ({0, 1, 8} : Finset (Fin 12)) ∧ k₂ ∈ ({0, 1, 8} : Finset (Fin 12)))) :
    Real.goldenRatio / (1 + Real.goldenRatio ^ 2) ≤
      ⟪icosahedronFrame k₁, icosahedronFrame k₂⟫_ℝ := by
  have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hphi_gt1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · fin_cases k₁ <;> simp at h1 <;> fin_cases k₂ <;> simp at h2 <;>
      exact ico_pair_inner_ge rfl rfl (by nlinarith [hphi_sq, hphi_gt1])
  · fin_cases k₁ <;> simp at h1 <;> fin_cases k₂ <;> simp at h2 <;>
      exact ico_pair_inner_ge rfl rfl (by nlinarith [hphi_sq, hphi_gt1])

/-- The vertex-correlation PBE bias of `icosahedronFrame` is identically `φ / (1 + φ ^ 2)`. -/
theorem pbeVertexBias_icosahedronFrame (i : Fin 12) :
    pbeVertexBias icosahedronFrame i = Real.goldenRatio / (1 + Real.goldenRatio ^ 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨e, ⟨π, hπ⟩, he0⟩ := ico_exists_symm_to_zero i
    have hFe : Convex.IsFacet (framePolytope icosahedronFrame) (e '' icoOctFacet) :=
      facet_icosahedronFrame_iff.mpr ⟨e, icoPreserves_polytope ⟨π, hπ⟩, Or.inl rfl⟩
    have hdot_eq : ⟪icosahedronFrame (π 4), icosahedronFrame i⟫_ℝ =
        Real.goldenRatio / (1 + Real.goldenRatio ^ 2) := by
      rw [← hπ 4, ← he0, e.inner_map_map]
      change ⟪(1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) •
          WithLp.toLp 2 ![1, Real.goldenRatio, 0],
        (1 / Real.sqrt (1 + Real.goldenRatio ^ 2)) •
          WithLp.toLp 2 ![0, 1, Real.goldenRatio]⟫_ℝ = _
      rw [inner_smul_smul_toLp3 icoDenom_pos]; ring
    exact hdot_eq ▸ pbeVertexBias_le_inner_of_mem hFe
      ⟨icosahedronFrame 0, subset_convexHull ℝ _ (by simp), he0⟩
      ⟨icosahedronFrame 4, subset_convexHull ℝ _ (by simp), hπ 4⟩
  · obtain ⟨F, hF, hiF, ℓ, hℓF, heq⟩ :=
      exists_eq_pbeVertexBias isOmnidirectional_icosahedronFrame norm_icosahedronFrame i
    rw [heq]
    obtain ⟨e, ⟨π, hπ⟩, hF_eq⟩ := ico_facet_orbit F hF
    have hpre : ∀ k : Fin 12, ∀ H : Set (EuclideanSpace ℝ (Fin 3)),
        icosahedronFrame k ∈ e '' H → π.symm k ∈ facetIndices icosahedronFrame H := by
      rintro k H ⟨u, hu, hueq⟩; rw [mem_facetIndices]
      rwa [e.injective (by rw [hπ, Equiv.apply_symm_apply, hueq] :
        e (icosahedronFrame (π.symm k)) = e u)]
    rw [show ⟪icosahedronFrame ℓ, icosahedronFrame i⟫_ℝ =
        ⟪icosahedronFrame (π.symm ℓ), icosahedronFrame (π.symm i)⟫_ℝ by
      symm; rw [← e.inner_map_map, hπ, hπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]]
    rcases hF_eq with rfl | rfl
    · exact ico_base_vertex_inner_ge (Or.inl
        ⟨ico_oct_face_and_indices.2 ▸ hpre ℓ icoOctFacet hℓF,
         ico_oct_face_and_indices.2 ▸ hpre i icoOctFacet hiF⟩)
    · exact ico_base_vertex_inner_ge (Or.inr
        ⟨ico_edge_face_and_indices.2 ▸ hpre ℓ icoEdgeFacet hℓF,
         ico_edge_face_and_indices.2 ▸ hpre i icoEdgeFacet hiF⟩)

/-- The spherical PBE bias of `icosahedronFrame` is identically `φ / (1 + φ ^ 2)`. -/
theorem pbeSphereBias_icosahedronFrame (i : Fin 12) :
    pbeSphereBias icosahedronFrame i = Real.goldenRatio / (1 + Real.goldenRatio ^ 2) := by
  have hnn : 0 ≤ pbeVertexBias icosahedronFrame i := by
    rw [pbeVertexBias_icosahedronFrame i]
    exact div_nonneg Real.goldenRatio_pos.le icoDenom_pos.le
  rw [pbeSphereBias_eq_pbeVertexBias_of_nonneg isOmnidirectional_icosahedronFrame
    norm_icosahedronFrame hnn, pbeVertexBias_icosahedronFrame i]

/-- The unit-ball PBE bias of `icosahedronFrame` is identically `0`. -/
theorem pbeBallBias_icosahedronFrame (i : Fin 12) :
    pbeBallBias icosahedronFrame i = 0 := by
  rw [pbeBallBias_eq_ite isOmnidirectional_icosahedronFrame norm_icosahedronFrame i,
    pbeVertexBias_icosahedronFrame i]
  exact ite_eq_left_iff.mpr fun h ↦
    absurd (div_nonneg Real.goldenRatio_pos.le icoDenom_pos.le) h

/-- `icosahedronFrame` is `0`-rectifying on the unit closed ball. -/
theorem isAlphaRectifying_icosahedronFrame :
    IsAlphaRectifying icosahedronFrame 0 (Metric.closedBall 0 1) := by
  have h := isOmnidirectional_icosahedronFrame.isAlphaRectifying_pbeBallBias norm_icosahedronFrame
  rwa [funext pbeBallBias_icosahedronFrame] at h

/-- The ReLU-layer of `icosahedronFrame` with zero bias is injective on the unit closed ball. -/
theorem injOn_reluLayer_icosahedronFrame :
    Set.InjOn (reluLayer icosahedronFrame 0) (Metric.closedBall 0 1) :=
  isAlphaRectifying_icosahedronFrame.injOn_reluLayer_closedBall

/-- Local reconstruction via facets on the unit closed ball for `icosahedronFrame` with zero bias.
-/
theorem exists_isFacet_facetLeftInverse_reluLayer_eq_icosahedronFrame
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsFacet (framePolytope icosahedronFrame) F ∧
      facetLeftInverse icosahedronFrame 0 (facetIndices icosahedronFrame F)
        (reluLayer icosahedronFrame 0 x) = x := by
  have h :=
    isOmnidirectional_icosahedronFrame.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeBallBias
      norm_icosahedronFrame hx
  rwa [funext pbeBallBias_icosahedronFrame] at h

end Icosahedron

end

end Papers.arxiv_2307_09672
