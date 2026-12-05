module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_02339.LdpPolygon

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Converse Construction of LDP Polygons from Planar Lattice Polytopes

This module establishes the converse reconstruction of an `LdpPoly` from an arbitrary planar
lattice polytope `Δ ⊆ EuclideanSpace ℝ (Fin 2)` (Section 2.1,  of
Bücking--Haase--Schaller--de Wiljes, `arXiv:2309.02339`):

1. **Counterclockwise angular ordering of primitive lattice vectors**:
   - Embedding `(Fin 2 → ℝ) → ℂ` via `vecToComplex` and `(Fin 2 → ℤ) → ℂ` via
     `intVecToComplex`.
   - Determinant-angle identity: `finTwoDet u v` in terms of `‖vecToComplex u‖`,
     `‖vecToComplex v‖`, and `Real.sin ((vecToComplex v).arg - (vecToComplex u).arg)`.
   - Uniqueness of primitive lattice vectors with equal complex argument
     (`eq_of_isPrimitive_of_arg_eq`).
2. **Converse `LdpPoly` reconstruction**:
   - `exists_ldpPoly_of_latticePolytope`: any planar lattice polytope `Δ`
     (`AlgebraicGeometry.IsLatticePolytope Δ`) with `0 ∈ interior Δ` whose extreme points are
     primitive lattice vectors is realized as `P.hullSet` for some `P : LdpPoly`.
   - `exists_ldpPoly_of_isReflexivePolytope`: every planar reflexive polytope
     (`AlgebraicGeometry.IsReflexivePolytope Δ`) is realized as `P.hullSet` for a reflexive
     `P : LdpPoly`.
   - `exists_ldpPoly_of_finset_primitive`: the convex hull of any finite set
     `S : Finset (Fin 2 → ℤ)` of primitive vectors containing `0` in its interior is realized as
     `P.hullSet` for some `P : LdpPoly`.

## Main declarations

- `Papers.arxiv_2309_02339.exists_ldpPoly_of_latticePolytope`
- `Papers.arxiv_2309_02339.exists_ldpPoly_of_isReflexivePolytope`
- `Papers.arxiv_2309_02339.exists_ldpPoly_of_finset_primitive`

## Source correspondence

- `main.tex`:
  - Section 2.1: `exists_ldpPoly_of_latticePolytope`,
    `exists_ldpPoly_of_isReflexivePolytope`, `exists_ldpPoly_of_finset_primitive`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti.Toric AlgebraicGeometry
open scoped BigOperators EuclideanGeometry Real

namespace Papers.arxiv_2309_02339

section AngularOrdering

/-- View a real plane vector `x : Fin 2 → ℝ` as a complex number `x 0 + x 1 * I`. -/
noncomputable def vecToComplex (x : Fin 2 → ℝ) : ℂ :=
  ⟨x 0, x 1⟩

@[simp] theorem vecToComplex_re (x : Fin 2 → ℝ) : (vecToComplex x).re = x 0 := rfl

@[simp] theorem vecToComplex_im (x : Fin 2 → ℝ) : (vecToComplex x).im = x 1 := rfl

@[simp] theorem vecToComplex_eq_zero_iff (x : Fin 2 → ℝ) : vecToComplex x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by apply Complex.ext <;> simp [h, vecToComplex]⟩
  ext k; fin_cases k
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- View an integer lattice vector `v : Fin 2 → ℤ` as a complex number
`(v 0 : ℝ) + (v 1 : ℝ) * I`. -/
noncomputable def intVecToComplex (v : Fin 2 → ℤ) : ℂ :=
  vecToComplex (intCastVec v)

@[simp] theorem intVecToComplex_eq_zero_iff (v : Fin 2 → ℤ) : intVecToComplex v = 0 ↔ v = 0 := by
  rw [intVecToComplex, vecToComplex_eq_zero_iff, intCastVec_eq_zero_iff]

/-- Determinant-angle identity in `ℝ²`:
`det(u, v) = ‖vecToComplex u‖ * ‖vecToComplex v‖ * sin(arg(v) - arg(u))`. -/
theorem finTwoDet_eq_norm_mul_sin_sub_arg (u v : Fin 2 → ℝ) :
    finTwoDet u v =
      ‖vecToComplex u‖ * ‖vecToComplex v‖ *
        Real.sin ((vecToComplex v).arg - (vecToComplex u).arg) := by
  set z₁ := vecToComplex u
  set z₂ := vecToComplex v
  have h1re : u 0 = ‖z₁‖ * Real.cos z₁.arg := by simp [z₁]
  have h1im : u 1 = ‖z₁‖ * Real.sin z₁.arg := by simp [z₁]
  have h2re : v 0 = ‖z₂‖ * Real.cos z₂.arg := by simp [z₂]
  have h2im : v 1 = ‖z₂‖ * Real.sin z₂.arg := by simp [z₂]
  rw [finTwoDet_apply, h1re, h1im, h2re, h2im, Real.sin_sub]
  ring

/-- Sign of `finTwoDet u v` for nonzero vectors in terms of `sin(arg(v) - arg(u))`. -/
theorem zero_lt_finTwoDet_iff_sin_pos {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < finTwoDet u v ↔ 0 < Real.sin ((vecToComplex v).arg - (vecToComplex u).arg) := by
  rw [finTwoDet_eq_norm_mul_sin_sub_arg]
  have hn1 : 0 < ‖vecToComplex u‖ := norm_pos_iff.mpr (mt (vecToComplex_eq_zero_iff u).mp hu)
  have hn2 : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr (mt (vecToComplex_eq_zero_iff v).mp hv)
  exact mul_pos_iff_of_pos_left (mul_pos hn1 hn2)

/-- Nonnegativity of `finTwoDet u v` for nonzero vectors in terms of `sin(arg(v) - arg(u))`. -/
theorem zero_le_finTwoDet_iff_sin_nonneg {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 ≤ finTwoDet u v ↔ 0 ≤ Real.sin ((vecToComplex v).arg - (vecToComplex u).arg) := by
  rw [finTwoDet_eq_norm_mul_sin_sub_arg]
  have hn1 : 0 < ‖vecToComplex u‖ := norm_pos_iff.mpr (mt (vecToComplex_eq_zero_iff u).mp hu)
  have hn2 : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr (mt (vecToComplex_eq_zero_iff v).mp hv)
  exact mul_nonneg_iff_of_pos_left (mul_pos hn1 hn2)

/-- Two primitive lattice vectors with the same complex argument are equal. -/
theorem eq_of_isPrimitive_of_arg_eq {u v : Fin 2 → ℤ}
    (hu : TauCeti.IsPrimitive u) (hv : TauCeti.IsPrimitive v)
    (harg : (intVecToComplex u).arg = (intVecToComplex v).arg) : u = v := by
  have hzu : intVecToComplex u ≠ 0 := mt (intVecToComplex_eq_zero_iff u).mp hu.ne_zero
  have hzv : intVecToComplex v ≠ 0 := mt (intVecToComplex_eq_zero_iff v).mp hv.ne_zero
  have hratio := (Complex.arg_eq_arg_iff hzu hzv).mp harg
  set t : ℝ := ‖intVecToComplex v‖ / ‖intVecToComplex u‖
  have ht_pos : 0 < t := div_pos (norm_pos_iff.mpr hzv) (norm_pos_iff.mpr hzu)
  have hv_eq_t : intCastVec v = t • intCastVec u := by
    ext k; fin_cases k
    · simpa [t, intVecToComplex, vecToComplex] using (congrArg Complex.re hratio).symm
    · simpa [t, intVecToComplex, vecToComplex] using (congrArg Complex.im hratio).symm
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp hu
  let fR : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (f (Pi.single 0 1) : ℝ) * x 0 + (f (Pi.single 1 1) : ℝ) * x 1
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hfR_int : ∀ w : Fin 2 → ℤ, fR (intCastVec w) = (f w : ℝ) := by
    intro w
    have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    have hfw := congrArg f hw
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfw
    simp only [fR, LinearMap.coe_mk, AddHom.coe_mk, intCastVec_apply, hfw, Int.cast_add,
      Int.cast_mul]
    ring
  have hf_v : (f v : ℝ) = t := by
    rw [← hfR_int v, hv_eq_t, map_smul, smul_eq_mul, hfR_int u, hf, Int.cast_one, mul_one]
  have hv_zsmul : v = (f v) • u := by
    apply intCastVec_injective
    rw [intCastVec_zsmul, hf_v, hv_eq_t]
  have hfv_pos : (0 : ℤ) < f v := by
    have : (0 : ℝ) < (f v : ℝ) := by linarith
    exact_mod_cast this
  have hfv_one : f v = 1 := by
    have hnat : v = (f v).natAbs • u := by
      conv_lhs => rw [hv_zsmul]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg hfv_pos.le]
    have h1 := hv.eq_one_of_eq_nsmul hnat
    omega
  rw [hv_zsmul, hfv_one, one_smul]

private lemma sin_nonpos_of_pi_le_of_le_two_pi {θ : ℝ} (h1 : π ≤ θ) (h2 : θ ≤ 2 * π) :
    Real.sin θ ≤ 0 := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ - π) (by linarith : θ - π ≤ π)
  rw [Real.sin_sub_pi] at h
  linarith

private lemma cyclic_interval_cover {c : ℕ} (hc : 1 ≤ c) {θ : Fin c → ℝ}
    (_hmono : StrictMono θ) {φ : ℝ} :
    ∃ i : Fin c,
      (i.1 + 1 < c ∧ θ i ≤ φ ∧ φ ≤ θ (cyclicNext i)) ∨
      (i.1 + 1 = c ∧ (θ i ≤ φ ∨ φ ≤ θ ⟨0, by omega⟩)) := by
  by_cases h0 : φ ≤ θ ⟨0, by omega⟩
  · refine ⟨⟨c - 1, by omega⟩, Or.inr ⟨?_, Or.inr h0⟩⟩
    dsimp only; omega
  · push Not at h0
    let S : Finset (Fin c) := Finset.univ.filter fun i ↦ θ i ≤ φ
    have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.le⟩⟩
    let i := S.max' hS_ne
    have hi_mem : θ i ≤ φ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    by_cases hlast : i.1 + 1 = c
    · exact ⟨i, Or.inr ⟨hlast, Or.inl hi_mem⟩⟩
    · have hi_lt : i.1 + 1 < c := by omega
      let j : Fin c := ⟨i.1 + 1, hi_lt⟩
      have hjn : cyclicNext i = j := Fin.ext (by simp [cyclicNext_val, Nat.mod_eq_of_lt hi_lt, j])
      have hj_gt : φ < θ j := by
        by_contra hle; push Not at hle
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hle_i : j ≤ i := Finset.le_max' S j hjS
        have hle_val : j.1 ≤ i.1 := hle_i
        dsimp only [j] at hle_val
        omega
      exact ⟨i, Or.inl ⟨hi_lt, hi_mem, by rw [hjn]; exact hj_gt.le⟩⟩

private lemma cyclic_interval_disjoint_of_nonadjacent {c : ℕ} (hc : 3 ≤ c) {θ : Fin c → ℝ}
    (hmono : StrictMono θ)
    {i j : Fin c} (hji : j ≠ i) (hjn : j ≠ cyclicNext i) (hin : i ≠ cyclicNext j)
    {φ : ℝ} :
    ¬ (((i.1 + 1 < c ∧ θ i ≤ φ ∧ φ ≤ θ (cyclicNext i)) ∨
        (i.1 + 1 = c ∧ (θ i ≤ φ ∨ φ ≤ θ ⟨0, by omega⟩))) ∧
       ((j.1 + 1 < c ∧ θ j ≤ φ ∧ φ ≤ θ (cyclicNext j)) ∨
        (j.1 + 1 = c ∧ (θ j ≤ φ ∨ φ ≤ θ ⟨0, by omega⟩)))) := by
  have hnext_lt (k : Fin c) (hk : k.1 + 1 < c) : (cyclicNext k).1 = k.1 + 1 := by
    simp [cyclicNext_val, Nat.mod_eq_of_lt hk]
  have hnext_last (k : Fin c) (hk : k.1 + 1 = c) : cyclicNext k = ⟨0, by omega⟩ :=
    Fin.ext (by simp [cyclicNext_val, hk])
  rintro ⟨hi_case, hj_case⟩
  rcases hi_case with ⟨hi_lt, hi1, hi2⟩ | ⟨hi_eq, hi_wrap⟩ <;>
  rcases hj_case with ⟨hj_lt, hj1, hj2⟩ | ⟨hj_eq, hj_wrap⟩
  · have hni := hnext_lt i hi_lt
    have hnj := hnext_lt j hj_lt
    have hij_ne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    have h1 : i.1 + 1 ≠ j.1 := fun h ↦ hjn (Fin.ext (by omega))
    have h2 : j.1 + 1 ≠ i.1 := fun h ↦ hin (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · have hlt2 : cyclicNext i < j := show (cyclicNext i).1 < j.1 by omega
      linarith [hmono hlt2]
    · have hlt2 : cyclicNext j < i := show (cyclicNext j).1 < i.1 by omega
      linarith [hmono hlt2]
  · have hni := hnext_lt i hi_lt
    have h0_ne_i : (⟨0, by omega⟩ : Fin c) ≠ i := fun h ↦ hin (by rw [hnext_last j hj_eq, h])
    have h0_lt_i : (⟨0, by omega⟩ : Fin c) < i :=
      lt_of_le_of_ne (Nat.zero_le _) h0_ne_i
    have hni_lt_j : cyclicNext i < j := show (cyclicNext i).1 < j.1 by
      have : i.1 + 1 ≠ j.1 := fun h ↦ hjn (Fin.ext (by omega))
      omega
    rcases hj_wrap with hj_ge | hj_le
    · linarith [hmono hni_lt_j]
    · linarith [hmono h0_lt_i]
  · have hnj := hnext_lt j hj_lt
    have h0_ne_j : (⟨0, by omega⟩ : Fin c) ≠ j := fun h ↦ hjn (by rw [hnext_last i hi_eq, h])
    have h0_lt_j : (⟨0, by omega⟩ : Fin c) < j :=
      lt_of_le_of_ne (Nat.zero_le _) h0_ne_j
    have hnj_lt_i : cyclicNext j < i := show (cyclicNext j).1 < i.1 by
      have : j.1 + 1 ≠ i.1 := fun h ↦ hin (Fin.ext (by omega))
      omega
    rcases hi_wrap with hi_ge | hi_le
    · linarith [hmono hnj_lt_i]
    · linarith [hmono h0_lt_j]
  · exact hji (Fin.ext (by omega))

end AngularOrdering

section ConverseConstruction

/-- **Converse `LdpPoly` reconstruction from any planar lattice polytope** (Section 2.1,
): if `Δ ⊆ EuclideanSpace ℝ (Fin 2)` is a lattice polytope with `0 ∈ interior Δ`
whose extreme points are primitive lattice vectors, then `Δ = P.hullSet` for some `P : LdpPoly`. -/
theorem exists_ldpPoly_of_latticePolytope {Δ : Set (EuclideanSpace ℝ (Fin 2))}
    (hlat : AlgebraicGeometry.IsLatticePolytope Δ)
    (hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Δ)
    (hprim : ∀ x ∈ Δ.extremePoints ℝ,
      ∃ v : Fin 2 → ℤ, AlgebraicGeometry.intToEuclidean 2 v = x ∧ TauCeti.IsPrimitive v) :
    ∃ P : LdpPoly, P.hullSet = Δ := by
  classical
  obtain ⟨S, rfl⟩ := hlat
  have hS_fin : (AlgebraicGeometry.intToEuclidean 2 '' (S : Set (Fin 2 → ℤ))).Finite :=
    (Finset.finite_toSet S).image _
  have hΔ_comp : IsCompact (AlgebraicGeometry.latticePolytope S) := by
    rw [AlgebraicGeometry.latticePolytope_def]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS_fin
  have hΔ_conv : Convex ℝ (AlgebraicGeometry.latticePolytope S) :=
    AlgebraicGeometry.convex_latticePolytope S
  have hE_sub : (AlgebraicGeometry.latticePolytope S).extremePoints ℝ ⊆
      AlgebraicGeometry.intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)) := by
    rw [AlgebraicGeometry.latticePolytope_def]
    exact extremePoints_convexHull_subset
  have hE_fin : ((AlgebraicGeometry.latticePolytope S).extremePoints ℝ).Finite :=
    hS_fin.subset hE_sub
  have hΔ_eq_hullE :
      convexHull ℝ ((AlgebraicGeometry.latticePolytope S).extremePoints ℝ) =
        AlgebraicGeometry.latticePolytope S := by
    rw [← (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hE_fin).isClosed.closure_eq]
    exact closure_convexHull_extremePoints hΔ_comp hΔ_conv
  let E_fin : Finset (EuclideanSpace ℝ (Fin 2)) := hE_fin.toFinset
  have hE_fin_coe :
      (E_fin : Set (EuclideanSpace ℝ (Fin 2))) =
        (AlgebraicGeometry.latticePolytope S).extremePoints ℝ :=
    hE_fin.coe_toFinset
  let vOfExt : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℤ) := fun x ↦
    if hx : x ∈ E_fin then
      (hprim x (hE_fin_coe ▸ hx)).choose
    else 0
  have hvOfExt_eq : ∀ x ∈ E_fin,
      AlgebraicGeometry.intToEuclidean 2 (vOfExt x) = x := by
    intro x hx
    have hdif : vOfExt x = (hprim x (hE_fin_coe ▸ hx)).choose := by
      dsimp only [vOfExt]; split_ifs; rfl
    rw [hdif]
    exact (hprim x (hE_fin_coe ▸ hx)).choose_spec.1
  have hvOfExt_prim : ∀ x ∈ E_fin, TauCeti.IsPrimitive (vOfExt x) := by
    intro x hx
    have hdif : vOfExt x = (hprim x (hE_fin_coe ▸ hx)).choose := by
      dsimp only [vOfExt]; split_ifs; rfl
    rw [hdif]
    exact (hprim x (hE_fin_coe ▸ hx)).choose_spec.2
  let V_fin : Finset (Fin 2 → ℤ) := E_fin.image vOfExt
  have hV_prim : ∀ v ∈ V_fin, TauCeti.IsPrimitive v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hvOfExt_prim x hx
  have hΔ_eq_V : convexHull ℝ (toEuclid ∘ intCastVec '' (V_fin : Set (Fin 2 → ℤ))) =
      AlgebraicGeometry.latticePolytope S := by
    rw [← hΔ_eq_hullE, ← hE_fin_coe]
    congr 1; ext x
    simp only [V_fin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Function.comp_apply,
      toEuclid_intCastVec_eq_intToEuclidean]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hvOfExt_eq y hy]
    · intro hx
      exact ⟨vOfExt x, ⟨x, hx, rfl⟩, hvOfExt_eq x hx⟩
  let A_fin : Finset ℝ := V_fin.image (fun v ↦ (intVecToComplex v).arg)
  let angles : List ℝ := A_fin.sort (· ≤ ·)
  let c : ℕ := angles.length
  have hangles_lt : angles.Pairwise (· < ·) := (A_fin.sortedLT_sort).pairwise
  let θ : Fin c → ℝ := fun i ↦ angles[i.1]
  have hθ_mono : StrictMono θ :=
    fun i j hij ↦ List.pairwise_iff_getElem.mp hangles_lt i.1 j.1 i.2 j.2 hij
  have hθ_mem_A : ∀ i : Fin c, θ i ∈ A_fin := fun i ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
  let r : Fin c → (Fin 2 → ℤ) := fun i ↦
    (Finset.mem_image.mp (hθ_mem_A i)).choose
  have hr_mem_V : ∀ i : Fin c, r i ∈ V_fin := fun i ↦
    (Finset.mem_image.mp (hθ_mem_A i)).choose_spec.1
  have hr_arg : ∀ i : Fin c, (vecToComplex (intCastVec (r i))).arg = θ i := fun i ↦
    (Finset.mem_image.mp (hθ_mem_A i)).choose_spec.2
  have hr_prim : ∀ i : Fin c, TauCeti.IsPrimitive (r i) := fun i ↦ hV_prim (r i) (hr_mem_V i)
  have hV_subset_range : (V_fin : Set (Fin 2 → ℤ)) ⊆ Set.range r := by
    intro v hv
    have ha : (intVecToComplex v).arg ∈ A_fin := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr ha)
    let i : Fin c := ⟨idx, hidx⟩
    refine ⟨i, eq_of_isPrimitive_of_arg_eq (hr_prim i) (hV_prim v hv) ?_⟩
    rw [intVecToComplex, hr_arg i]; exact hget
  have hΔ_eq_range : convexHull ℝ (Set.range fun i : Fin c ↦ toEuclid (intCastVec (r i))) =
      AlgebraicGeometry.latticePolytope S := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ hΔ_conv
      rintro _ ⟨i, rfl⟩
      rw [← hΔ_eq_V]
      exact subset_convexHull ℝ _ ⟨r i, hr_mem_V i, rfl⟩
    · rw [← hΔ_eq_V]
      refine convexHull_mono ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := hV_subset_range hv
      exact ⟨i, rfl⟩
  -- Nonemptiness of interior forces `3 ≤ c`
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hc_ge3 : 3 ≤ c := by
    by_contra hlt; push Not at hlt
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc_cases with hc0 | hc1 | hc2
    · have hemp : (Set.range fun i : Fin c ↦ toEuclid (intCastVec (r i))) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i; exact absurd i.2 (by omega)
      rw [← hΔ_eq_range, hemp, convexHull_empty] at hzero
      simp at hzero
    · let i0 : Fin c := ⟨0, by omega⟩
      have hsub : AlgebraicGeometry.latticePolytope S ⊆ {toEuclid (intCastVec (r i0))} := by
        rw [← hΔ_eq_range]
        refine convexHull_min ?_ (convex_singleton _)
        rintro _ ⟨i, rfl⟩
        have : i = i0 := Fin.ext (by omega)
        simp [this]
      let e0 : EuclideanSpace ℝ (Fin 2) := toEuclid ![1, 0]
      have he0_norm : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e0, Fin.sum_univ_two]
      let p1 : EuclideanSpace ℝ (Fin 2) := (ε / 2) • e0
      let p2 : EuclideanSpace ℝ (Fin 2) := (-ε / 2) • e0
      have hp1 : p1 ∈ AlgebraicGeometry.latticePolytope S := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          he0_norm, mul_one]; linarith)
      have hp2 : p2 ∈ AlgebraicGeometry.latticePolytope S := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonpos (by linarith),
          he0_norm, mul_one]; linarith)
      have heq1 : p1 = toEuclid (intCastVec (r i0)) := hsub hp1
      have heq2 : p2 = toEuclid (intCastVec (r i0)) := hsub hp2
      have h0 : p1 0 = p2 0 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (heq1.trans heq2.symm)
      simp only [p1, p2, e0, PiLp.smul_apply, toEuclid_apply, Matrix.cons_val_zero,
        smul_eq_mul] at h0
      linarith
    · let i0 : Fin c := ⟨0, by omega⟩
      let i1 : Fin c := ⟨1, by omega⟩
      let u0 := intCastVec (r i0)
      let u1 := intCastVec (r i1)
      let w : Fin 2 → ℝ := u1 - u0
      have hw_orth : finTwoDet (u1 - u0) w = 0 := finTwoDet_self _
      have hsub : AlgebraicGeometry.latticePolytope S ⊆ {z : EuclideanSpace ℝ (Fin 2) |
          finTwoDet (WithLp.ofLp z - u0) w = 0} := by
        rw [← hΔ_eq_range]
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          rw [Set.mem_ofPred_eq]
          have hi : i = i0 ∨ i = i1 := by
            rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hi with rfl | rfl
          · have : WithLp.ofLp (toEuclid (intCastVec (r i0))) - u0 = 0 := by
              ext k; simp [u0]
            rw [this, finTwoDet_zero_left]
          · have : WithLp.ofLp (toEuclid (intCastVec (r i1))) - u0 = u1 - u0 := by
              ext k; simp [u1, u0]
            rw [this, hw_orth]
        · intro a ha b hb s t _ _ hst
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          have hlin : WithLp.ofLp (s • a + t • b) - u0 =
              s • (WithLp.ofLp a - u0) + t • (WithLp.ofLp b - u0) := by
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]
            linear_combination u0 k * hst
          rw [hlin, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left, ha, hb,
            mul_zero, mul_zero, add_zero]
      have h0_mem : finTwoDet (0 - u0) w = 0 := by
        have := hsub (hball (Metric.mem_ball_self hε_pos))
        simpa using this
      by_cases hw0 : w = 0
      · have hu10 : u1 = u0 := sub_eq_zero.mp hw0
        have hr10 : r i1 = r i0 := intCastVec_injective hu10
        have harg10 : θ i1 = θ i0 := by rw [← hr_arg i1, ← hr_arg i0, hr10]
        exact absurd harg10.symm (hθ_mono (show i0 < i1 from Nat.zero_lt_one)).ne
      · let wp : Fin 2 → ℝ := ![-(w 1), w 0]
        have hwp_ne0 : wp ≠ 0 := by
          intro h0; apply hw0; ext k; fin_cases k
          · have h := congrFun h0 1; simpa [wp] using h
          · have h := congrFun h0 0; simp [wp] at h ⊢; linarith
        have hwp_euclid_ne0 : toEuclid wp ≠ 0 := by
          intro h0; apply hwp_ne0; ext k; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) h0
        have hwp_norm_pos : 0 < ‖toEuclid wp‖ := norm_pos_iff.mpr hwp_euclid_ne0
        let q : EuclideanSpace ℝ (Fin 2) := (ε / (2 * ‖toEuclid wp‖)) • toEuclid wp
        have hq_norm : ‖q‖ = ε / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_div_div,
            div_mul_cancel₀ _ hwp_norm_pos.ne']
        have hq_mem : finTwoDet (WithLp.ofLp q - u0) w = 0 :=
          hsub (hball (by rw [Metric.mem_ball, dist_zero_right, hq_norm]; linarith))
        have hq_eq : WithLp.ofLp q - u0 = (ε / (2 * ‖toEuclid wp‖)) • wp + (0 - u0) := by
          ext k; simp [q, sub_eq_add_neg]
        rw [hq_eq, finTwoDet_add_left, finTwoDet_smul_left, h0_mem, add_zero] at hq_mem
        have hdet_wp : finTwoDet wp w ≠ 0 := by
          rw [finTwoDet_apply]; simp only [wp, Matrix.cons_val_zero, Matrix.cons_val_one]
          intro h0
          have hw0_0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          have hw0_1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          apply hw0; ext k; fin_cases k <;> assumption
        have hsc_ne0 : ε / (2 * ‖toEuclid wp‖) ≠ 0 := by positivity
        exact mul_ne_zero hsc_ne0 hdet_wp hq_mem
  have hθ_lo : ∀ i : Fin c, -π < θ i := fun i ↦ by
    rw [← hr_arg i]; exact Complex.neg_pi_lt_arg _
  have hθ_hi : ∀ i : Fin c, θ i ≤ π := fun i ↦ by
    rw [← hr_arg i]; exact Complex.arg_le_pi _
  -- Helper: no nonzero vector `w` can have `∀ k, finTwoDet (r k) w ≤ 0`
  have hnot_all_nonpos : ∀ w : Fin 2 → ℝ, w ≠ 0 →
      ¬ (∀ k : Fin c, finTwoDet (intCastVec (r k)) w ≤ 0) := by
    intro w hw hall
    have hsub : AlgebraicGeometry.latticePolytope S ⊆
        {z : EuclideanSpace ℝ (Fin 2) | finTwoDet (WithLp.ofLp z) w ≤ 0} := by
      rw [← hΔ_eq_range]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩
        rw [Set.mem_ofPred_eq]
        exact hall k
      · intro a ha b hb s t hs ht _
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
          finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left]
        exact add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hs ha) (mul_nonpos_of_nonneg_of_nonpos ht hb)
    let wp : Fin 2 → ℝ := ![w 1, -(w 0)]
    have hwp_ne0 : wp ≠ 0 := by
      intro h0; apply hw; ext k; fin_cases k
      · have h := congrFun h0 1; simp [wp] at h ⊢; linarith
      · have h := congrFun h0 0; simpa [wp] using h
    have hwp_euclid_ne0 : toEuclid wp ≠ 0 := by
      intro h0; apply hwp_ne0; ext k; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) h0
    have hwp_norm_pos : 0 < ‖toEuclid wp‖ := norm_pos_iff.mpr hwp_euclid_ne0
    let q : EuclideanSpace ℝ (Fin 2) := (ε / (2 * ‖toEuclid wp‖)) • toEuclid wp
    have hq_norm : ‖q‖ = ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_div_div,
        div_mul_cancel₀ _ hwp_norm_pos.ne']
    have hq_mem : finTwoDet (WithLp.ofLp q) w ≤ 0 :=
      hsub (hball (by rw [Metric.mem_ball, dist_zero_right, hq_norm]; linarith))
    have hq_eq : WithLp.ofLp q = (ε / (2 * ‖toEuclid wp‖)) • wp := by ext k; simp [q]
    rw [hq_eq, finTwoDet_smul_left] at hq_mem
    have hdet_pos : 0 < finTwoDet wp w := by
      rw [finTwoDet_apply]; simp only [wp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra h0; push Not at h0; apply hw; ext k; fin_cases k <;> simp [h0]
      rcases hne with h0 | h1
      · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (w 1)]
      · have : 0 < w 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (w 0)]
    have hsc_pos : 0 < ε / (2 * ‖toEuclid wp‖) := by positivity
    linarith [mul_pos hsc_pos hdet_pos]
  -- Positivity of adjacent determinants
  have hdet_pos : ∀ i : Fin c, 0 < finTwoDet (r i) (r (cyclicNext i)) := by
    intro i
    by_contra hle; push Not at hle
    have hleR : finTwoDet (intCastVec (r i)) (intCastVec (r (cyclicNext i))) ≤ 0 := by
      rw [finTwoDet_intCastVec]; exact_mod_cast hle
    have hsin_le : Real.sin (θ (cyclicNext i) - θ i) ≤ 0 := by
      rw [← hr_arg (cyclicNext i), ← hr_arg i]
      by_contra hgt; push Not at hgt
      have hpos := (zero_lt_finTwoDet_iff_sin_pos
        (mt intCastVec_eq_zero_iff.mp (hr_prim i).ne_zero)
        (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext i)).ne_zero)).mpr hgt
      linarith
    by_cases hi_lt : i.1 + 1 < c
    · have hni : (cyclicNext i).1 = i.1 + 1 := by simp [cyclicNext_val, Nat.mod_eq_of_lt hi_lt]
      have hlt_ij : i < cyclicNext i := show i.1 < (cyclicNext i).1 by omega
      have hgap_lt : θ (cyclicNext i) - θ i < 2 * π := by linarith [hθ_lo i, hθ_hi (cyclicNext i)]
      have hgap_ge_pi : π ≤ θ (cyclicNext i) - θ i := by
        by_contra hlt_pi; push Not at hlt_pi
        linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ_mono hlt_ij)) hlt_pi]
      refine hnot_all_nonpos (intCastVec (r (cyclicNext i)))
        (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext i)).ne_zero) (fun k ↦ ?_)
      by_cases hki : k ≤ i
      · have h1 : π ≤ θ (cyclicNext i) - θ k := by linarith [hθ_mono.monotone hki]
        have h2 : θ (cyclicNext i) - θ k ≤ 2 * π := by linarith [hθ_lo k, hθ_hi (cyclicNext i)]
        rw [finTwoDet_eq_norm_mul_sin_sub_arg, hr_arg, hr_arg]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (sin_nonpos_of_pi_le_of_le_two_pi h1 h2)
      · push Not at hki
        have hni_le_k : cyclicNext i ≤ k := show (cyclicNext i).1 ≤ k.1 by omega
        have h1 : 0 ≤ θ k - θ (cyclicNext i) := sub_nonneg.mpr (hθ_mono.monotone hni_le_k)
        have h2 : θ k - θ (cyclicNext i) ≤ π := by linarith [hθ_hi k, hθ_lo i]
        have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
        have hdet_nonneg : 0 ≤ finTwoDet (intCastVec (r (cyclicNext i))) (intCastVec (r k)) := by
          rw [zero_le_finTwoDet_iff_sin_nonneg
            (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext i)).ne_zero)
            (mt intCastVec_eq_zero_iff.mp (hr_prim k).ne_zero), hr_arg, hr_arg]
          exact hsin_nonneg
        rw [finTwoDet_swap]; linarith
    · have hi_eq : i.1 + 1 = c := by omega
      have hni : cyclicNext i = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext_val, hi_eq])
      rw [hni] at hsin_le hleR
      have h0_lt_i : (⟨0, by omega⟩ : Fin c) < i := show 0 < i.1 by omega
      have hgap_pos : 0 < θ i - θ ⟨0, by omega⟩ := sub_pos.mpr (hθ_mono h0_lt_i)
      have hgap_le_pi : θ i - θ ⟨0, by omega⟩ ≤ π := by
        by_contra hgt_pi; push Not at hgt_pi
        have hsin_neg : Real.sin (θ i - θ ⟨0, by omega⟩) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ i - θ ⟨0, by omega⟩ - π)
            (by linarith [hθ_lo ⟨0, by omega⟩, hθ_hi i] : θ i - θ ⟨0, by omega⟩ - π < π)
          rw [Real.sin_sub_pi] at this; linarith
        have hrew : θ ⟨0, by omega⟩ - θ i = -(θ i - θ ⟨0, by omega⟩) := by ring
        rw [hrew, Real.sin_neg] at hsin_le
        linarith
      refine hnot_all_nonpos (intCastVec (r ⟨0, by omega⟩))
        (mt intCastVec_eq_zero_iff.mp (hr_prim ⟨0, by omega⟩).ne_zero) (fun k ↦ ?_)
      have h0_le_k : (⟨0, by omega⟩ : Fin c) ≤ k := Nat.zero_le k.1
      have hk_le_i : k ≤ i := Nat.lt_succ_iff.mp (by omega : k.1 < i.1 + 1)
      have h1 : 0 ≤ θ k - θ ⟨0, by omega⟩ := sub_nonneg.mpr (hθ_mono.monotone h0_le_k)
      have h2 : θ k - θ ⟨0, by omega⟩ ≤ π := by linarith [hθ_mono.monotone hk_le_i]
      have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hdet_nonneg : 0 ≤ finTwoDet (intCastVec (r ⟨0, by omega⟩)) (intCastVec (r k)) := by
        rw [zero_le_finTwoDet_iff_sin_nonneg
          (mt intCastVec_eq_zero_iff.mp (hr_prim ⟨0, by omega⟩).ne_zero)
          (mt intCastVec_eq_zero_iff.mp (hr_prim k).ne_zero), hr_arg, hr_arg]
        exact hsin_nonneg
      rw [finTwoDet_swap]; linarith
  -- Angular gap `< π` for every adjacent pair
  have hgap_lt_pi : ∀ i : Fin c,
      (i.1 + 1 < c → θ (cyclicNext i) - θ i < π) ∧
      (i.1 + 1 = c → θ ⟨0, by omega⟩ + 2 * π - θ i < π) := by
    intro i
    have hdetR : 0 < finTwoDet (intCastVec (r i)) (intCastVec (r (cyclicNext i))) := by
      rw [finTwoDet_intCastVec]; exact_mod_cast hdet_pos i
    have hsin_pos : 0 < Real.sin (θ (cyclicNext i) - θ i) := by
      have := (zero_lt_finTwoDet_iff_sin_pos
        (mt intCastVec_eq_zero_iff.mp (hr_prim i).ne_zero)
        (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext i)).ne_zero)).mp hdetR
      rwa [hr_arg, hr_arg] at this
    refine ⟨fun hi_lt ↦ ?_, fun hi_eq ↦ ?_⟩
    · by_contra hge; push Not at hge
      linarith [sin_nonpos_of_pi_le_of_le_two_pi hge (by linarith [hθ_lo i, hθ_hi (cyclicNext i)])]
    · have hni : cyclicNext i = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext_val, hi_eq])
      rw [hni] at hsin_pos
      have hper : Real.sin (θ ⟨0, by omega⟩ + 2 * π - θ i) = Real.sin (θ ⟨0, by omega⟩ - θ i) := by
        rw [show θ ⟨0, by omega⟩ + 2 * π - θ i = (θ ⟨0, by omega⟩ - θ i) + 2 * π by ring,
          Real.sin_add_two_pi]
      rw [← hper] at hsin_pos
      by_contra hge; push Not at hge
      have hle2pi : θ ⟨0, by omega⟩ + 2 * π - θ i ≤ 2 * π := by
        have h0_lt_i : (⟨0, by omega⟩ : Fin c) < i := show 0 < i.1 by omega
        linarith [hθ_mono h0_lt_i]
      linarith [sin_nonpos_of_pi_le_of_le_two_pi hge hle2pi]
  -- Construct `IsCyclicPlanarFanRays r`
  have hfan : IsCyclicPlanarFanRays r := by
    refine isCyclicPlanarFanRays_of_nonadjacent_disjoint hc_ge3 hr_prim hdet_pos ?_ ?_
    · intro x
      by_cases hx0 : x = 0
      · exact ⟨⟨0, by omega⟩, by rw [hx0, planarCyclicMaxCone_def]; exact zero_mem _⟩
      · set φ := (vecToComplex x).arg
        have hφ_lo : -π < φ := Complex.neg_pi_lt_arg (vecToComplex x)
        have hφ_hi : φ ≤ π := Complex.arg_le_pi (vecToComplex x)
        obtain ⟨i, hi⟩ := cyclic_interval_cover (by omega : 1 ≤ c) hθ_mono (φ := φ)
        refine ⟨i, ?_⟩
        have hdetR : 0 < finTwoDet (intCastVec (r i)) (intCastVec (r (cyclicNext i))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast hdet_pos i
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR,
          zero_le_finTwoDet_iff_sin_nonneg (mt intCastVec_eq_zero_iff.mp (hr_prim i).ne_zero) hx0,
          zero_le_finTwoDet_iff_sin_nonneg hx0
            (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext i)).ne_zero),
          hr_arg, hr_arg]
        change 0 ≤ Real.sin (φ - θ i) ∧ 0 ≤ Real.sin (θ (cyclicNext i) - φ)
        rcases hi with ⟨hi_lt, h1, h2⟩ | ⟨hi_eq, h1 | h2⟩
        · have hg := (hgap_lt_pi i).1 hi_lt
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith),
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
        · have hni : cyclicNext i = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext_val, hi_eq])
          have hg := (hgap_lt_pi i).2 hi_eq
          rw [hni]
          have hsin2 : Real.sin (θ ⟨0, by omega⟩ - φ) =
              Real.sin (θ ⟨0, by omega⟩ + 2 * π - φ) := by
            rw [show θ ⟨0, by omega⟩ + 2 * π - φ = (θ ⟨0, by omega⟩ - φ) + 2 * π by ring,
              Real.sin_add_two_pi]
          rw [hsin2]
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [hθ_lo ⟨0, by omega⟩]),
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_lo ⟨0, by omega⟩])
              (by linarith)⟩
        · have hni : cyclicNext i = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext_val, hi_eq])
          have hg := (hgap_lt_pi i).2 hi_eq
          rw [hni]
          have hsin1 : Real.sin (φ - θ i) = Real.sin (φ + 2 * π - θ i) := by
            rw [show φ + 2 * π - θ i = (φ - θ i) + 2 * π by ring, Real.sin_add_two_pi]
          rw [hsin1]
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_hi i]) (by linarith),
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_hi i])⟩
    · intro i j hji hjn hin
      apply le_antisymm _ bot_le
      intro x ⟨hxi, hxj⟩
      rw [Submodule.mem_bot]
      by_contra hx0
      set φ := (vecToComplex x).arg
      have hφ_lo : -π < φ := Complex.neg_pi_lt_arg (vecToComplex x)
      have hφ_hi : φ ≤ π := Complex.arg_le_pi (vecToComplex x)
      have hmem_int (k : Fin c) (hxk : x ∈ planarCyclicMaxCone r k) :
          (k.1 + 1 < c ∧ θ k ≤ φ ∧ φ ≤ θ (cyclicNext k)) ∨
          (k.1 + 1 = c ∧ (θ k ≤ φ ∨ φ ≤ θ ⟨0, by omega⟩)) := by
        have hdetR : 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast hdet_pos k
        obtain ⟨hs1, hs2⟩ := (mem_planarTwoRayCone_iff_det hdetR).mp hxk
        rw [zero_le_finTwoDet_iff_sin_nonneg (mt intCastVec_eq_zero_iff.mp (hr_prim k).ne_zero) hx0,
          hr_arg] at hs1
        rw [zero_le_finTwoDet_iff_sin_nonneg hx0
          (mt intCastVec_eq_zero_iff.mp (hr_prim (cyclicNext k)).ne_zero), hr_arg] at hs2
        change 0 ≤ Real.sin (φ - θ k) at hs1
        change 0 ≤ Real.sin (θ (cyclicNext k) - φ) at hs2
        by_cases hk_lt : k.1 + 1 < c
        · have hk_lt_nk : k < cyclicNext k := by
            change k.1 < (cyclicNext k).1; simp [cyclicNext_val, Nat.mod_eq_of_lt hk_lt]
          have hθ_lt : θ k < θ (cyclicNext k) := hθ_mono hk_lt_nk
          refine Or.inl ⟨hk_lt, ?_, ?_⟩
          · by_contra hlt; push Not at hlt
            have h1 : π ≤ θ k - φ := by
              by_contra hlt_pi; push Not at hlt_pi
              have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hlt_pi
              rw [show φ - θ k = -(θ k - φ) by ring, Real.sin_neg] at hs1
              linarith
            have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ (cyclicNext k) - φ - π)
              (by linarith [hφ_lo, hθ_hi (cyclicNext k)] : θ (cyclicNext k) - φ - π < π)
            rw [Real.sin_sub_pi] at this; linarith
          · by_contra hgt; push Not at hgt
            have h1 : π ≤ φ - θ (cyclicNext k) := by
              by_contra hlt_pi; push Not at hlt_pi
              have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) hlt_pi
              rw [show θ (cyclicNext k) - φ = -(φ - θ (cyclicNext k)) by ring, Real.sin_neg] at hs2
              linarith
            have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ - θ k - π)
              (by linarith [hφ_hi, hθ_lo k] : φ - θ k - π < π)
            rw [Real.sin_sub_pi] at this; linarith
        · have hk_eq : k.1 + 1 = c := by omega
          have hnk : cyclicNext k = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext_val, hk_eq])
          rw [hnk] at hs2
          refine Or.inr ⟨hk_eq, ?_⟩
          by_contra hneither; push Not at hneither
          rcases hneither with ⟨hlt_k, hgt_0⟩
          have h0_lt_k : (⟨0, by omega⟩ : Fin c) < k := show 0 < k.1 by omega
          have h1 : π ≤ θ k - φ := by
            by_contra hlt_pi; push Not at hlt_pi
            have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt_k) hlt_pi
            rw [show φ - θ k = -(θ k - φ) by ring, Real.sin_neg] at hs1
            linarith
          have h2 : π ≤ φ - θ ⟨0, by omega⟩ := by
            by_contra hlt_pi; push Not at hlt_pi
            have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt_0) hlt_pi
            rw [show θ ⟨0, by omega⟩ - φ = -(φ - θ ⟨0, by omega⟩) by ring, Real.sin_neg] at hs2
            linarith
          linarith [hθ_lo ⟨0, by omega⟩, hθ_hi k]
      exact cyclic_interval_disjoint_of_nonadjacent hc_ge3 hθ_mono hji hjn hin
        ⟨hmem_int i hxi, hmem_int j hxj⟩
  -- Finally, strict convexity of `Polygon.mk (toEuclid ∘ intCastVec ∘ r)`:
  have hstrict : ∀ i k : Fin c, k ≠ i → k ≠ cyclicNext i →
      0 < finTwoDet (r (cyclicNext i) - r i) (r k - r i) := by
    intro i k hki hkn
    have hk_ext : toEuclid (intCastVec (r k)) ∈
        (AlgebraicGeometry.latticePolytope S).extremePoints ℝ := by
      have hk_in : r k ∈ V_fin := hr_mem_V k
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hk_in
      rw [← hE_fin_coe, Finset.mem_coe]
      convert hy using 1
      rw [← hy_eq, toEuclid_intCastVec_eq_intToEuclidean, hvOfExt_eq y hy]
    have hdetR : 0 < finTwoDet (intCastVec (r i)) (intCastVec (r (cyclicNext i))) := by
      rw [finTwoDet_intCastVec]; exact_mod_cast hdet_pos i
    have hnot_cone : intCastVec (r k) ∉ planarCyclicMaxCone r i :=
      hfan.notMem_cone_of_ne hki hkn
    have hdet_id : finTwoDet (r (cyclicNext i) - r i) (r k - r i) =
        finTwoDet (r i) (r (cyclicNext i)) -
          (finTwoDet (r i) (r k) + finTwoDet (r k) (r (cyclicNext i))) := by
      rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
      simp only [Pi.sub_apply]; ring
    by_contra hle; push Not at hle
    have hsum_ge : finTwoDet (r i) (r (cyclicNext i)) ≤
        finTwoDet (r i) (r k) + finTwoDet (r k) (r (cyclicNext i)) := by linarith
    have hboth : ¬ (0 ≤ finTwoDet (r i) (r k) ∧ 0 ≤ finTwoDet (r k) (r (cyclicNext i))) := by
      rintro ⟨h1, h2⟩
      apply hnot_cone
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR,
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rcases lt_or_ge (finTwoDet (r i) (r k)) 0 with h1_neg | h1_nonneg
    · have h2_gt : finTwoDet (r i) (r (cyclicNext i)) < finTwoDet (r k) (r (cyclicNext i)) := by
        linarith
      have hi_ext : toEuclid (intCastVec (r i)) ∈
          (AlgebraicGeometry.latticePolytope S).extremePoints ℝ := by
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hr_mem_V i)
        rw [← hE_fin_coe, Finset.mem_coe]
        convert hy using 1
        rw [← hy_eq, toEuclid_intCastVec_eq_intToEuclidean, hvOfExt_eq y hy]
      have hdet_ki_pos : 0 < finTwoDet (r k) (r i) := by rw [finTwoDet_swap]; linarith
      have hdet_kni_pos : 0 < finTwoDet (r k) (r (cyclicNext i)) := by linarith [hdet_pos i]
      let V0 : ℝ := ((finTwoDet (r k) (r (cyclicNext i)) : ℤ) : ℝ)
      let a0 : ℝ := ((finTwoDet (r i) (r (cyclicNext i)) : ℤ) : ℝ) / V0
      let b0 : ℝ := ((finTwoDet (r k) (r i) : ℤ) : ℝ) / V0
      have hV0_pos : 0 < V0 := Int.cast_pos.mpr hdet_kni_pos
      have ha0_pos : 0 < a0 := div_pos (Int.cast_pos.mpr (hdet_pos i)) hV0_pos
      have hb0_pos : 0 < b0 := div_pos (Int.cast_pos.mpr hdet_ki_pos) hV0_pos
      have hab_le1 : a0 + b0 ≤ 1 := by
        rw [← add_div, div_le_one hV0_pos]
        dsimp only [V0]
        have hswap := finTwoDet_swap (r k) (r i)
        exact_mod_cast (show finTwoDet (r i) (r (cyclicNext i)) + finTwoDet (r k) (r i) ≤
          finTwoDet (r k) (r (cyclicNext i)) by linarith)
      have hri_comb : toEuclid (intCastVec (r i)) =
          a0 • toEuclid (intCastVec (r k)) + b0 • toEuclid (intCastVec (r (cyclicNext i))) +
            (1 - a0 - b0) • (0 : EuclideanSpace ℝ (Fin 2)) := by
        have hcr := finTwoDet_smul_eq (intCastVec (r k)) (intCastVec (r (cyclicNext i)))
          (intCastVec (r i))
        rw [finTwoDet_intCastVec, finTwoDet_intCastVec, finTwoDet_intCastVec] at hcr
        ext t
        have ht := congrFun hcr t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply] at ht
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, toEuclid_apply,
          intCastVec_apply, smul_eq_mul, mul_zero, add_zero, a0, b0, V0]
        field_simp [hV0_pos.ne']; linarith
      rcases lt_or_eq_of_le hab_le1 with hab_lt1 | hab_eq1
      · have hab_pos : 0 < a0 + b0 := add_pos ha0_pos hb0_pos
        let p : EuclideanSpace ℝ (Fin 2) :=
          (a0 / (a0 + b0)) • toEuclid (intCastVec (r k)) +
            (b0 / (a0 + b0)) • toEuclid (intCastVec (r (cyclicNext i)))
        have hp_mem : p ∈ AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_range.mpr ⟨k, rfl⟩))
            (subset_convexHull ℝ _ (Set.mem_range.mpr ⟨cyclicNext i, rfl⟩))
            (div_nonneg ha0_pos.le hab_pos.le) (div_nonneg hb0_pos.le hab_pos.le)
            (by rw [← add_div, div_self hab_pos.ne'])
        have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ AlgebraicGeometry.latticePolytope S :=
          interior_subset hzero
        have hseg : (a0 + b0) • p + (1 - (a0 + b0)) • (0 : EuclideanSpace ℝ (Fin 2)) =
            toEuclid (intCastVec (r i)) := by
          rw [hri_comb]
          ext t
          simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
            add_zero]
          field_simp [hab_pos.ne']
        have hab1 : (a0 + b0) + (1 - (a0 + b0)) = 1 := by ring
        have heqp := (mem_extremePoints_iff_left.mp hi_ext).2 p hp_mem 0 h0_mem
          ⟨a0 + b0, 1 - (a0 + b0), hab_pos, sub_pos.mpr hab_lt1, hab1, hseg⟩
        rw [heqp] at hseg
        have hrem_ne0 : 1 - (a0 + b0) ≠ 0 := sub_ne_zero.mpr hab_lt1.ne'
        apply (hr_prim i).ne_zero
        apply intCastVec_injective
        ext t
        have ht := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t) hseg
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, toEuclid_apply,
          intCastVec_apply, smul_eq_mul, mul_zero, add_zero] at ht
        have hzero_t : (1 - (a0 + b0)) * (r i t : ℝ) = 0 := by linarith
        simp only [intCastVec_apply, Pi.zero_apply, Int.cast_zero]
        exact (mul_eq_zero.mp hzero_t).resolve_left hrem_ne0
      · have hseg : a0 • toEuclid (intCastVec (r k)) +
            b0 • toEuclid (intCastVec (r (cyclicNext i))) = toEuclid (intCastVec (r i)) := by
          rw [hri_comb, show 1 - a0 - b0 = 0 by linarith]; simp
        have hk_mem : toEuclid (intCastVec (r k)) ∈ AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]; exact subset_convexHull ℝ _ (Set.mem_range.mpr ⟨k, rfl⟩)
        have hni_mem : toEuclid (intCastVec (r (cyclicNext i))) ∈
            AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]
          exact subset_convexHull ℝ _ (Set.mem_range.mpr ⟨cyclicNext i, rfl⟩)
        have heqki := (mem_extremePoints_iff_left.mp hi_ext).2
          (toEuclid (intCastVec (r k))) hk_mem
          (toEuclid (intCastVec (r (cyclicNext i)))) hni_mem
          ⟨a0, b0, ha0_pos, hb0_pos, hab_eq1, hseg⟩
        have hrki : r k = r i := by
          apply intCastVec_injective
          ext t; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t) heqki
        exact hki (hfan.injective hrki)
    · have h2_neg : finTwoDet (r k) (r (cyclicNext i)) < 0 := by
        by_contra h2_nonneg; push Not at h2_nonneg
        exact hboth ⟨h1_nonneg, h2_nonneg⟩
      have h1_gt : finTwoDet (r i) (r (cyclicNext i)) < finTwoDet (r i) (r k) := by linarith
      have hni_ext : toEuclid (intCastVec (r (cyclicNext i))) ∈
          (AlgebraicGeometry.latticePolytope S).extremePoints ℝ := by
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hr_mem_V (cyclicNext i))
        rw [← hE_fin_coe, Finset.mem_coe]
        convert hy using 1
        rw [← hy_eq, toEuclid_intCastVec_eq_intToEuclidean, hvOfExt_eq y hy]
      have hdet_nik_pos : 0 < finTwoDet (r (cyclicNext i)) (r k) := by rw [finTwoDet_swap]; linarith
      have hdet_ik_pos : 0 < finTwoDet (r i) (r k) := by linarith [hdet_pos i]
      let V0 : ℝ := ((finTwoDet (r i) (r k) : ℤ) : ℝ)
      let a0 : ℝ := ((finTwoDet (r (cyclicNext i)) (r k) : ℤ) : ℝ) / V0
      let b0 : ℝ := ((finTwoDet (r i) (r (cyclicNext i)) : ℤ) : ℝ) / V0
      have hV0_pos : 0 < V0 := Int.cast_pos.mpr hdet_ik_pos
      have ha0_pos : 0 < a0 := div_pos (Int.cast_pos.mpr hdet_nik_pos) hV0_pos
      have hb0_pos : 0 < b0 := div_pos (Int.cast_pos.mpr (hdet_pos i)) hV0_pos
      have hab_le1 : a0 + b0 ≤ 1 := by
        rw [← add_div, div_le_one hV0_pos]
        dsimp only [V0]
        have hswap := finTwoDet_swap (r (cyclicNext i)) (r k)
        exact_mod_cast (show finTwoDet (r (cyclicNext i)) (r k) +
          finTwoDet (r i) (r (cyclicNext i)) ≤ finTwoDet (r i) (r k) by linarith)
      have hrni_comb : toEuclid (intCastVec (r (cyclicNext i))) =
          a0 • toEuclid (intCastVec (r i)) + b0 • toEuclid (intCastVec (r k)) +
            (1 - a0 - b0) • (0 : EuclideanSpace ℝ (Fin 2)) := by
        have hcr := finTwoDet_smul_eq (intCastVec (r i)) (intCastVec (r k))
          (intCastVec (r (cyclicNext i)))
        rw [finTwoDet_intCastVec, finTwoDet_intCastVec, finTwoDet_intCastVec] at hcr
        ext t
        have ht := congrFun hcr t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply] at ht
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, toEuclid_apply,
          intCastVec_apply, smul_eq_mul, mul_zero, add_zero, a0, b0, V0]
        field_simp [hV0_pos.ne']; linarith
      rcases lt_or_eq_of_le hab_le1 with hab_lt1 | hab_eq1
      · have hab_pos : 0 < a0 + b0 := add_pos ha0_pos hb0_pos
        let p : EuclideanSpace ℝ (Fin 2) :=
          (a0 / (a0 + b0)) • toEuclid (intCastVec (r i)) +
            (b0 / (a0 + b0)) • toEuclid (intCastVec (r k))
        have hp_mem : p ∈ AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_range.mpr ⟨i, rfl⟩))
            (subset_convexHull ℝ _ (Set.mem_range.mpr ⟨k, rfl⟩))
            (div_nonneg ha0_pos.le hab_pos.le) (div_nonneg hb0_pos.le hab_pos.le)
            (by rw [← add_div, div_self hab_pos.ne'])
        have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ AlgebraicGeometry.latticePolytope S :=
          interior_subset hzero
        have hseg : (a0 + b0) • p + (1 - (a0 + b0)) • (0 : EuclideanSpace ℝ (Fin 2)) =
            toEuclid (intCastVec (r (cyclicNext i))) := by
          rw [hrni_comb]
          ext t
          simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
            add_zero]
          field_simp [hab_pos.ne']
        have hab1 : (a0 + b0) + (1 - (a0 + b0)) = 1 := by ring
        have heqp := (mem_extremePoints_iff_left.mp hni_ext).2 p hp_mem 0 h0_mem
          ⟨a0 + b0, 1 - (a0 + b0), hab_pos, sub_pos.mpr hab_lt1, hab1, hseg⟩
        rw [heqp] at hseg
        have hrem_ne0 : 1 - (a0 + b0) ≠ 0 := sub_ne_zero.mpr hab_lt1.ne'
        apply (hr_prim (cyclicNext i)).ne_zero
        apply intCastVec_injective
        ext t
        have ht := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t) hseg
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, toEuclid_apply,
          intCastVec_apply, smul_eq_mul, mul_zero, add_zero] at ht
        have hzero_t : (1 - (a0 + b0)) * (r (cyclicNext i) t : ℝ) = 0 := by linarith
        simp only [intCastVec_apply, Pi.zero_apply, Int.cast_zero]
        exact (mul_eq_zero.mp hzero_t).resolve_left hrem_ne0
      · have hseg : a0 • toEuclid (intCastVec (r i)) +
            b0 • toEuclid (intCastVec (r k)) = toEuclid (intCastVec (r (cyclicNext i))) := by
          rw [hrni_comb, show 1 - a0 - b0 = 0 by linarith]; simp
        have hi_mem : toEuclid (intCastVec (r i)) ∈ AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]; exact subset_convexHull ℝ _ (Set.mem_range.mpr ⟨i, rfl⟩)
        have hk_mem : toEuclid (intCastVec (r k)) ∈ AlgebraicGeometry.latticePolytope S := by
          rw [← hΔ_eq_range]; exact subset_convexHull ℝ _ (Set.mem_range.mpr ⟨k, rfl⟩)
        have heqkni := (mem_extremePoints_iff_left.mp hni_ext).2
          (toEuclid (intCastVec (r k))) hk_mem
          (toEuclid (intCastVec (r i))) hi_mem
          ⟨b0, a0, hb0_pos, ha0_pos, by linarith, by rw [add_comm]; exact hseg⟩
        have hrkni : r k = r (cyclicNext i) := by
          apply intCastVec_injective
          ext t; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t) heqkni
        exact hkn (hfan.injective hrkni)
  let P : LdpPoly :=
    { c := c
      hc := hc_ge3
      verts := r
      prim := hr_prim
      det_pos := hdet_pos
      strictConvex := hstrict }
  refine ⟨P, ?_⟩
  rw [LdpPoly.hullSet_def, Polygon.hull_def, Polygon.vertexSet_def]
  exact hΔ_eq_range

/-- Every planar reflexive polytope `Δ ⊆ EuclideanSpace ℝ (Fin 2)` (`IsReflexivePolytope Δ`) is
realized as `P.hullSet` for a reflexive `LdpPoly`. -/
theorem exists_ldpPoly_of_isReflexivePolytope {Δ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΔ : AlgebraicGeometry.IsReflexivePolytope Δ) :
    ∃ P : LdpPoly, P.hullSet = Δ ∧ P.IsReflexive := by
  obtain ⟨P, hP⟩ := exists_ldpPoly_of_latticePolytope hΔ.isLatticePolytope hΔ.zero_mem_interior
    (fun x hx ↦ isPrimitive_of_isReflexivePolytope hΔ hx)
  exact ⟨P, hP, (P.isReflexive_iff_isReflexivePolytope).mpr (hP.symm ▸ hΔ)⟩

/-- Any finite collection `S : Finset (Fin 2 → ℤ)` of primitive lattice vectors whose convex hull
contains `0` in its interior is realized as `P.hullSet` for some `P : LdpPoly`. -/
theorem exists_ldpPoly_of_finset_primitive {S : Finset (Fin 2 → ℤ)}
    (hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (AlgebraicGeometry.latticePolytope S))
    (hprim : ∀ v ∈ S, TauCeti.IsPrimitive v) :
    ∃ P : LdpPoly, P.hullSet = AlgebraicGeometry.latticePolytope S := by
  refine exists_ldpPoly_of_latticePolytope ⟨S, rfl⟩ hzero ?_
  intro x hx
  rw [AlgebraicGeometry.latticePolytope_def] at hx
  obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hx
  exact ⟨v, rfl, hprim v hv⟩

end ConverseConstruction

end Papers.arxiv_2309_02339
