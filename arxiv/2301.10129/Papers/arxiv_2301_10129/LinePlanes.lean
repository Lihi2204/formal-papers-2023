module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Papers.arxiv_2301_10129.IndependentVectors
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lines, Planes, Triangles, and Maximal Independent Sets in `ℝ³`

Section 2 of István Tomon's *Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`, lines 154–221): `toEuc3`, `intGridCube`, `gridLine`,
`IsLineType`, `lineFamily`, `card_lineFamily_ge`, `indepNum_lineIntersectionGraph_le`,
`inter_nonempty_of_pairwise_adj`, `planeFamilyUV`, `planeFamily`, `card_planeFamilyUV_le`,
`card_cliqueFinset_three_lineIntersectionGraph_le`, `maxIndepSets`, `exists_maxIndepSet_superset`,
and `card_maxIndepSets_lineIntersectionGraph_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10129

open Finset

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Aff3 := AffineSubspace ℝ E3
private abbrev VecIndep (S : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
    LinearIndependent ℝ (fun (u : T) (i : Fin 3) ↦ ((u : Fin 3 → ℤ) i : ℝ))
private abbrev VecBds (S : Finset (Fin 3 → ℤ)) (ε : ℝ) (N : ℕ) : Prop :=
  ∀ w ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ w i ∧ w i ≤ (N : ℤ)

/-- Embed an integer vector `v : Fin 3 → ℤ` into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def toEuc3 (v : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (v i : ℝ)

/-- Definitional expansion of `toEuc3`. -/
theorem toEuc3_def (v : Fin 3 → ℤ) : toEuc3 v = WithLp.toLp 2 fun i ↦ (v i : ℝ) := by rfl

/-- Coordinate evaluation of `toEuc3 v`. -/
@[simp, grind =] theorem toEuc3_apply (v : Fin 3 → ℤ) (i : Fin 3) :
    (toEuc3 v) i = (v i : ℝ) := by rfl

/-- `toEuc3` is injective. -/
theorem toEuc3_injective : Function.Injective toEuc3 := fun _ _ h ↦ by
  ext i; simpa [Int.cast_inj] using congrArg (fun z : E3 ↦ z i) h

/-- Equality characterization for `toEuc3`. -/
@[simp, grind =] theorem toEuc3_inj {u v : Fin 3 → ℤ} : toEuc3 u = toEuc3 v ↔ u = v :=
  toEuc3_injective.eq_iff

/-- `toEuc3` sends `0` to `0`. -/
@[simp] theorem toEuc3_zero : toEuc3 0 = 0 := by ext i; simp

/-- `toEuc3 v` vanishes iff `v = 0`. -/
@[simp] theorem toEuc3_eq_zero_iff {v : Fin 3 → ℤ} : toEuc3 v = 0 ↔ v = 0 :=
  ⟨fun h ↦ toEuc3_injective (h.trans toEuc3_zero.symm), fun h ↦ h ▸ toEuc3_zero⟩

/-- `ℝ`-linear independence of `toEuc3 ∘ v` matches `ℝ`-linear independence of casts. -/
theorem linearIndependent_toEuc3_iff {ι : Type*} (v : ι → Fin 3 → ℤ) :
    LinearIndependent ℝ (fun j ↦ toEuc3 (v j)) ↔
      LinearIndependent ℝ (fun j i ↦ (v j i : ℝ)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have heq : (fun j i ↦ (v j i : ℝ)) = e ∘ (fun j ↦ toEuc3 (v j)) := by ext j i; rfl
  rw [heq]; exact ⟨fun h ↦ h.map' e (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).ker, fun h ↦ h.of_comp e⟩

private lemma li_pair {S : Finset (Fin 3 → ℤ)} (hlin : VecIndep S) {u v : Fin 3 → ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : LinearIndependent ℝ ![toEuc3 u, toEuc3 v] := by
  classical
  convert (linearIndependent_toEuc3_iff ![u, v]).mpr
    ((hlin (image_subset_iff.mpr fun j _ ↦ by fin_cases j <;> assumption)
      (card_image_le.trans (by decide))).comp
      (fun j ↦ ⟨![u, v] j, mem_image_of_mem _ (mem_univ j)⟩) fun i j hij ↦ by
        replace hij := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [huv, huv.symm] at hij ⊢) using 1
  ext j i; fin_cases j <;> rfl

private lemma li_triple {S : Finset (Fin 3 → ℤ)} (hlin : VecIndep S) {v₀ v₁ v₂ : Fin 3 → ℤ}
    (hv₀ : v₀ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) :
    LinearIndependent ℝ ![toEuc3 v₀, toEuc3 v₁, toEuc3 v₂] := by
  convert (linearIndependent_toEuc3_iff ![v₀, v₁, v₂]).mpr (linearIndependent_three_of_mem hlin
    (fun j ↦ by fin_cases j <;> assumption) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [h01, h01.symm, h02, h02.symm, h12, h12.symm] at hij ⊢) using 1
  ext j i; fin_cases j <;> rfl

/-- The integer grid cube `[1, k]³` embedded in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def intGridCube (k : ℕ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  (univ : Finset (Fin 3 → Fin k)).map
    ⟨fun p ↦ WithLp.toLp 2 fun i ↦ ((p i : ℕ) + 1 : ℝ), fun p q hpq ↦ by
      ext i; exact_mod_cast add_right_cancel
        (congrArg (fun z : E3 ↦ z i) hpq : ((p i : ℕ) + 1 : ℝ) = (q i : ℕ) + 1)⟩

/-- Definitional expansion of `intGridCube k` as the image of `Fin 3 → Fin k`. -/
theorem intGridCube_def (k : ℕ) [DecidableEq (EuclideanSpace ℝ (Fin 3))] :
    intGridCube k = (univ : Finset (Fin 3 → Fin k)).image
      fun p ↦ WithLp.toLp 2 fun i ↦ ((p i : ℕ) + 1 : ℝ) := by
  ext x; simp only [intGridCube, mem_map, mem_univ, true_and, mem_image]; rfl

/-- Membership characterization for `intGridCube k`: coordinates are integers in `[1, k]`. -/
@[simp, grind =] theorem mem_intGridCube_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ intGridCube k ↔ ∀ i : Fin 3, ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ x i = (m : ℝ) := by
  simp only [intGridCube, mem_map, mem_univ, true_and]
  refine ⟨fun ⟨p, hp⟩ i ↦ ⟨(p i : ℕ) + 1, Nat.succ_pos _, (p i).isLt,
      by rw [← hp]; exact (Nat.cast_succ (p i : ℕ)).symm⟩, fun h ↦ ?_⟩
  choose m hm1 hmk hxm using h
  refine ⟨fun i ↦ ⟨m i - 1, by have := hm1 i; have := hmk i; omega⟩, ?_⟩
  ext i; change (((m i - 1 : ℕ) : ℝ) + 1) = x i; rw [hxm i]
  exact_mod_cast Nat.sub_add_cancel (hm1 i)

/-- Cardinality of `intGridCube k` equals `k ^ 3`. -/
theorem card_intGridCube (k : ℕ) : (intGridCube k).card = k ^ 3 := by
  simp [intGridCube, card_map, card_univ, Fintype.card_fin]

/-- The affine line through `x` in direction `toEuc3 v`. -/
noncomputable def gridLine (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' x (ℝ ∙ toEuc3 v)

/-- Definitional expansion of `gridLine`. -/
theorem gridLine_def (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) :
    gridLine x v = AffineSubspace.mk' x (ℝ ∙ toEuc3 v) := by rfl

/-- Membership characterization for `gridLine x v`. -/
@[simp, grind =] theorem mem_gridLine_iff {x y : EuclideanSpace ℝ (Fin 3)} {v : Fin 3 → ℤ} :
    y ∈ gridLine x v ↔ ∃ t : ℝ, y = x + t • toEuc3 v := by
  rw [gridLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (eq_add_of_sub_eq ht.symm).trans (add_comm _ _)⟩,
    fun ⟨t, h⟩ ↦ ⟨t, by rw [h, add_sub_cancel_left]⟩⟩

/-- The base point `x` lies on `gridLine x v`. -/
theorem self_mem_gridLine (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) : x ∈ gridLine x v :=
  mem_gridLine_iff.mpr ⟨0, by simp⟩

/-- The direction submodule of `gridLine x v` is `ℝ ∙ toEuc3 v`. -/
@[simp] theorem direction_gridLine (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) :
    (gridLine x v).direction = ℝ ∙ toEuc3 v := by rw [gridLine_def, AffineSubspace.direction_mk']

/-- Every `gridLine x v` is nonempty. -/
theorem gridLine_nonempty (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) :
    (gridLine x v : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨x, self_mem_gridLine x v⟩

/-- For `v ≠ 0`, `gridLine x v` has 1-dimensional direction over `ℝ`. -/
theorem finrank_direction_gridLine {x : EuclideanSpace ℝ (Fin 3)} {v : Fin 3 → ℤ} (hv : v ≠ 0) :
    Module.finrank ℝ (gridLine x v).direction = 1 := by
  rw [direction_gridLine]; exact finrank_span_singleton (mt toEuc3_eq_zero_iff.mp hv)

/-- An affine subspace `ℓ` is of *`v`-type* if it is nonempty and parallel to `toEuc3 v`. -/
def IsLineType (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (v : Fin 3 → ℤ) : Prop :=
  (ℓ : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧ ℓ.direction = ℝ ∙ toEuc3 v

/-- Definitional expansion of `IsLineType`. -/
theorem isLineType_def (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (v : Fin 3 → ℤ) :
    IsLineType ℓ v ↔
      (ℓ : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧ ℓ.direction = ℝ ∙ toEuc3 v := by rfl

/-- `IsLineType ℓ v` holds iff `ℓ = gridLine x v` for some `x`. -/
theorem isLineType_iff_exists_gridLine {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 3 → ℤ} : IsLineType ℓ v ↔ ∃ x : EuclideanSpace ℝ (Fin 3), ℓ = gridLine x v := by
  rw [isLineType_def]
  exact ⟨fun ⟨⟨x, hx⟩, hdir⟩ ↦ ⟨x, by rw [← AffineSubspace.mk'_eq hx, hdir, gridLine_def]⟩,
    fun ⟨x, h⟩ ↦ h ▸ ⟨gridLine_nonempty x v, direction_gridLine x v⟩⟩

/-- `gridLine x v` is always of `v`-type. -/
@[simp] theorem isLineType_gridLine (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℤ) :
    IsLineType (gridLine x v) v := isLineType_iff_exists_gridLine.mpr ⟨x, rfl⟩

private lemma mem_dir_le {ℓ H : Aff3} {v : Fin 3 → ℤ} (h : IsLineType ℓ v) (hℓH : ℓ ≤ H) :
    toEuc3 v ∈ H.direction :=
  AffineSubspace.direction_le hℓH
    (((isLineType_def ℓ v).mp h).2 ▸ Submodule.mem_span_singleton_self _)

private lemma vec_pos {S : Finset (Fin 3 → ℤ)} {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε0 : 0 < ε)
    (hB : VecBds S ε N) {v : Fin 3 → ℤ} (hv : v ∈ S) (i : Fin 3) : 1 ≤ v i :=
  (Int.ceil_pos.mpr (mul_pos hε0 (by exact_mod_cast hN))).trans_le (hB v hv i).1

/-- Uniqueness of line type inside a `≤ 3`-independent family `S`. -/
theorem eq_of_isLineType_of_isLineType {S : Finset (Fin 3 → ℤ)}
    (hlin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ)))
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {u v : Fin 3 → ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (hℓu : IsLineType ℓ u) (hℓv : IsLineType ℓ v) : u = v := by
  by_contra huv
  rcases Submodule.mem_span_singleton.mp
      (((isLineType_def ℓ v).mp hℓv).2 ▸ mem_dir_le hℓu le_rfl) with ⟨c, hc⟩
  simpa using (Fintype.linearIndependent_iff.mp (li_pair hlin hu hv huv)
    ![1, -c] (by simp [Fin.sum_univ_two, hc])) 0

/-- The finite family `ℒ` of `v`-type lines (`v ∈ S`) containing at least `r` points of
`intGridCube k` (empty when `r = 0`). -/
noncomputable def lineFamily (S : Finset (Fin 3 → ℤ)) (k r : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := by
  classical exact if r = 0 then ∅ else
    ((intGridCube k ×ˢ S).image fun xv ↦ gridLine xv.1 xv.2).filter fun ℓ ↦
      r ≤ ((intGridCube k).filter fun x ↦ x ∈ ℓ).card

/-- `lineFamily S k 0` is empty. -/
@[simp] theorem lineFamily_zero (S : Finset (Fin 3 → ℤ)) (k : ℕ) : lineFamily S k 0 = ∅ := by
  unfold lineFamily; simp

/-- Membership characterization for `lineFamily S k r` when `1 ≤ r`. -/
theorem mem_lineFamily_iff {S : Finset (Fin 3 → ℤ)} {k r : ℕ} (hr : 1 ≤ r)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} [DecidablePred fun x ↦ x ∈ ℓ] :
    ℓ ∈ lineFamily S k r ↔
      (∃ v ∈ S, IsLineType ℓ v) ∧ r ≤ ((intGridCube k).filter fun x ↦ x ∈ ℓ).card := by
  classical
  unfold lineFamily; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mem_filter, mem_image]
  constructor
  · rintro ⟨⟨⟨x, v⟩, hxv, rfl⟩, hc⟩
    exact ⟨⟨v, (mem_product.mp hxv).2, isLineType_gridLine x v⟩,
      hc.trans_eq (congrArg Finset.card (Finset.ext fun _ ↦ by simp))⟩
  · rintro ⟨⟨v, hvS, hℓv⟩, hc⟩
    obtain ⟨x, hx⟩ := card_pos.mp (hr.trans hc); rw [mem_filter] at hx
    exact ⟨⟨(x, v), mem_product.mpr ⟨hx.1, hvS⟩,
        by rw [gridLine_def, ← ((isLineType_def ℓ v).mp hℓv).2, AffineSubspace.mk'_eq hx.2]⟩,
      hc.trans_eq (congrArg Finset.card (Finset.ext fun _ ↦ by simp))⟩

private lemma mem_lineFamily_props {S : Finset (Fin 3 → ℤ)} {k r : ℕ} {ℓ : Aff3}
    [DecidablePred fun x ↦ x ∈ ℓ] (hℓ : ℓ ∈ lineFamily S k r) :
    1 ≤ r ∧ (∃ v ∈ S, IsLineType ℓ v) ∧ r ≤ ((intGridCube k).filter fun x ↦ x ∈ ℓ).card :=
  have hr : 1 ≤ r := by
    by_contra h; rw [show r = 0 by omega, lineFamily_zero] at hℓ; exact notMem_empty ℓ hℓ
  ⟨hr, (mem_lineFamily_iff hr).mp hℓ⟩

private lemma exists_nat_shift {M : ℕ} {ℓ : Aff3} {v : Fin 3 → ℤ} (hℓv : IsLineType ℓ v)
    (hv_ind : IsIndivisibleVec v) (hv_pos : ∀ i : Fin 3, 1 ≤ v i) [DecidablePred fun x ↦ x ∈ ℓ]
    (hne : ((intGridCube M).filter fun x ↦ x ∈ ℓ).Nonempty) :
    ∃ x₀ ∈ (intGridCube M).filter fun x ↦ x ∈ ℓ,
      ∀ y ∈ (intGridCube M).filter fun x ↦ x ∈ ℓ, ∃ t : ℕ, y = x₀ + (t : ℝ) • toEuc3 v := by
  obtain ⟨x₀, hx₀F, hx₀_min⟩ :=
    ((intGridCube M).filter fun x ↦ x ∈ ℓ).exists_min_image (fun x ↦ x 0) hne
  refine ⟨x₀, hx₀F, fun y hyF ↦ ?_⟩; rw [mem_filter] at hx₀F hyF
  rcases Submodule.mem_span_singleton.mp (((isLineType_def ℓ v).mp hℓv).2 ▸
    AffineSubspace.vsub_mem_direction hyF.2 hx₀F.2) with ⟨q, hq⟩
  obtain ⟨t, rfl⟩ := int_of_rat_smul_mem_int_of_isIndivisibleVec hv_ind fun i ↦ by
    obtain ⟨a, _, _, hya⟩ := mem_intGridCube_iff.mp hyF.1 i
    obtain ⟨b, _, _, hxb⟩ := mem_intGridCube_iff.mp hx₀F.1 i
    have hi := congrArg (fun z : E3 ↦ z i) hq
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply] at hi
    exact ⟨(a : ℤ) - b, by rw [hi, hya, hxb]; push_cast; ring⟩
  have hi0 := congrArg (fun z : E3 ↦ z 0) hq
  simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply] at hi0
  have ht_nn : (0 : ℤ) ≤ t := by
    exact_mod_cast nonneg_of_mul_nonneg_left
      (by linarith [hx₀_min y (mem_filter.mpr hyF)] : 0 ≤ (t : ℝ) * (v 0 : ℝ))
      (by exact_mod_cast hv_pos 0)
  exact ⟨t.toNat, by rw [(by exact_mod_cast Int.toNat_of_nonneg ht_nn :
    ((t.toNat : ℕ) : ℝ) = (t : ℝ)), hq, vsub_eq_sub, add_sub_cancel]⟩

/-- **Lemma `lemma:size_of_L`**: lower bound on `|lineFamily S k r|`. -/
theorem card_lineFamily_ge {S : Finset (Fin 3 → ℤ)} {N k r : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hk : k = 2 * N * r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hS_bounds : ∀ v ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ v i ∧ v i ≤ (N : ℤ))
    (hS_indiv : ∀ v ∈ S, IsIndivisibleVec v)
    (hS_lin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (v : T) (i : Fin 3) ↦ ((v : Fin 3 → ℤ) i : ℝ))) :
    (ε / 24) * (k : ℝ) ^ 3 * (S.card : ℝ) / (r : ℝ) ≤ ((lineFamily S k r).card : ℝ) := by
  classical
  let P := intGridCube (N * r) ×ˢ S
  have hmaps : ∀ xv ∈ P, gridLine xv.1 xv.2 ∈ lineFamily S k r := by
    rintro ⟨x, v⟩ hxv; obtain ⟨hx, hv⟩ := mem_product.mp hxv; dsimp only at hx hv ⊢
    rw [mem_lineFamily_iff hr]
    refine ⟨⟨v, hv, isLineType_gridLine x v⟩, (card_fin r).symm.trans_le ?_⟩
    let pt : Fin r → E3 := fun t ↦ x + ((t : ℕ) : ℝ) • toEuc3 v
    have hinj : Function.Injective pt := fun _ _ ht ↦ Fin.ext (by
      exact_mod_cast smul_left_injective ℝ
        (mt toEuc3_eq_zero_iff.mp (hS_indiv v hv).ne_zero) (add_left_cancel ht))
    refine (card_image_of_injective univ hinj).symm.trans_le (card_le_card fun y hy ↦ ?_)
    rcases mem_image.mp hy with ⟨t, _, rfl⟩
    refine mem_filter.mpr ⟨mem_intGridCube_iff.mpr fun i ↦ ?_, mem_gridLine_iff.mpr ⟨_, rfl⟩⟩
    obtain ⟨m, hm1, hmNr, hxm⟩ := mem_intGridCube_iff.mp hx i
    have := vec_pos hN hε0 hS_bounds hv i; have := (hS_bounds v hv i).2
    have hvnR : ((v i).toNat : ℝ) = (v i : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((v i).toNat : ℤ) = v i)
    refine ⟨m + (t : ℕ) * (v i).toNat, by omega,
      by have := Nat.mul_le_mul t.isLt.le (by omega : (v i).toNat ≤ N); nlinarith,
      by simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply]
         rw [hxm]; push_cast; rw [hvnR]⟩
  let M : ℕ := Nat.ceil ((r : ℝ) / ε)
  have hfiber : ∀ ℓ ∈ lineFamily S k r,
      (P.filter fun xv ↦ gridLine xv.1 xv.2 = ℓ).card ≤ M := fun ℓ _ ↦ by
    by_cases hne : (P.filter fun xv ↦ gridLine xv.1 xv.2 = ℓ).Nonempty
    · obtain ⟨⟨x₀, v₀⟩, hx₀v₀⟩ := hne; rw [mem_filter, mem_product] at hx₀v₀
      obtain ⟨x_min, hx_minF, hx_shift⟩ := exists_nat_shift
        (hx₀v₀.2 ▸ isLineType_gridLine x₀ v₀) (hS_indiv v₀ hx₀v₀.1.2)
        (vec_pos hN hε0 hS_bounds hx₀v₀.1.2)
        ⟨x₀, mem_filter.mpr ⟨hx₀v₀.1.1, hx₀v₀.2 ▸ self_mem_gridLine x₀ v₀⟩⟩
      have hF_sub : (intGridCube (N * r)).filter (fun x ↦ x ∈ ℓ) ⊆
          (range M).image fun t : ℕ ↦ x_min + (t : ℝ) • toEuc3 v₀ := fun y hyF ↦ by
        obtain ⟨t, rfl⟩ := hx_shift y hyF
        refine mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_ceil.mpr ?_), rfl⟩
        obtain ⟨a, _, haNr, hya⟩ := mem_intGridCube_iff.mp (mem_filter.mp hyF).1 0
        obtain ⟨b, hb1, _, hxb⟩ := mem_intGridCube_iff.mp (mem_filter.mp hx_minF).1 0
        have hv0 : ε * (N : ℝ) ≤ (v₀ 0 : ℝ) :=
          (Int.le_ceil _).trans (by exact_mod_cast (hS_bounds v₀ hx₀v₀.1.2 0).1)
        have hle := mul_le_mul_of_nonneg_left hv0 (Nat.cast_nonneg t)
        have haR : (a : ℝ) ≤ (N : ℝ) * r := by exact_mod_cast haNr
        have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply, hxb] at hya
        exact (lt_div_iff₀ hε0).mpr (lt_of_mul_lt_mul_right (by linarith) (Nat.cast_nonneg N))
      exact (card_le_card_of_injOn Prod.fst (fun ⟨x, v⟩ hxv ↦ by
          rw [mem_coe, mem_filter, mem_product] at hxv
          exact mem_filter.mpr ⟨hxv.1.1, hxv.2 ▸ self_mem_gridLine x v⟩)
          (fun ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ hfst ↦ by
            rw [mem_coe, mem_filter, mem_product] at h₁ h₂; dsimp only at hfst; subst hfst
            have := eq_of_isLineType_of_isLineType hS_lin h₁.1.2 h₂.1.2
              (isLineType_gridLine x₁ v₁) ((h₁.2.trans h₂.2.symm) ▸ isLineType_gridLine x₁ v₂)
            subst this; rfl)).trans
        ((card_le_card hF_sub).trans (card_image_le.trans (card_range M).le))
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le M
  have hP_le : ((P.card : ℕ) : ℝ) ≤ ((lineFamily S k r).card : ℝ) * (M : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmaps).trans_le
      ((sum_le_sum hfiber).trans_eq (by simp))
  have hM_le : (M : ℝ) ≤ 3 * ((r : ℝ) / ε) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) / ε :=
      (le_div_iff₀ hε0).mpr (by linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)])
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (r : ℝ) / ε)]
  rw [card_product, card_intGridCube, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul] at hP_le
  have h2 := mul_le_mul_of_nonneg_left
    (hP_le.trans (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)))
    (by positivity : (0 : ℝ) ≤ ε / 3)
  rw [show (ε / 3) * (((lineFamily S k r).card : ℝ) * (3 * ((r : ℝ) / ε))) =
      ((lineFamily S k r).card : ℝ) * (r : ℝ) by field_simp [hε0.ne'],
    show ((N : ℝ) * (r : ℝ)) ^ 3 = (k : ℝ) ^ 3 / 8 by
      rw [show (k : ℝ) = 2 * (N : ℝ) * (r : ℝ) by exact_mod_cast hk]; ring] at h2
  rw [div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < (r : ℝ))]; linarith

/-- Upper bound `α(lineIntersectionGraph (lineFamily S k r)) ≤ k ^ 3 / r` for `1 ≤ r`. -/
theorem indepNum_lineIntersectionGraph_le (S : Finset (Fin 3 → ℤ)) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((lineIntersectionGraph (lineFamily S k r)).indepNum : ℝ) ≤ (k : ℝ) ^ 3 / (r : ℝ) := by
  classical
  obtain ⟨I, hI⟩ := (lineIntersectionGraph (lineFamily S k r)).exists_isNIndepSet_indepNum
  have hdisj : (I : Set (lineFamily S k r)).PairwiseDisjoint
      fun ℓ ↦ (intGridCube k).filter fun x ↦ x ∈ ℓ.1 := fun ℓ₁ h₁ ℓ₂ h₂ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    exact (hI.isIndepSet h₁ h₂ hne) ((lineIntersectionGraph_adj ℓ₁ ℓ₂).mpr
      ⟨hne, x, (mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2⟩)
  rw [le_div_iff₀ (by exact_mod_cast hr : (0 : ℝ) < (r : ℝ))]
  exact_mod_cast (calc (lineIntersectionGraph (lineFamily S k r)).indepNum * r
      = ∑ _ℓ ∈ I, r := by rw [sum_const, smul_eq_mul, hI.card_eq]
    _ ≤ ∑ ℓ ∈ I, ((intGridCube k).filter fun x ↦ x ∈ ℓ.1).card :=
        sum_le_sum fun ℓ _ ↦ (mem_lineFamily_props ℓ.2).2.2
    _ = (I.biUnion fun ℓ ↦ (intGridCube k).filter fun x ↦ x ∈ ℓ.1).card :=
        (card_biUnion hdisj).symm
    _ ≤ k ^ 3 := (card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)).trans_eq
        (card_intGridCube k))

private lemma type_ne_of_adj {S : Finset (Fin 3 → ℤ)} {k r : ℕ} {ℓ₁ ℓ₂ : lineFamily S k r}
    {v₁ v₂ : Fin 3 → ℤ} (h₁ : IsLineType ℓ₁.1 v₁) (h₂ : IsLineType ℓ₂.1 v₂)
    (hadj : (lineIntersectionGraph (lineFamily S k r)).Adj ℓ₁ ℓ₂) : v₁ ≠ v₂ := by
  rintro rfl; rcases (lineIntersectionGraph_adj ℓ₁ ℓ₂).mp hadj with ⟨hne, x, hx₁, hx₂⟩
  exact hne (Subtype.ext (AffineSubspace.ext_of_direction_eq
    (((isLineType_def ℓ₁.1 v₁).mp h₁).2.trans ((isLineType_def ℓ₂.1 v₁).mp h₂).2.symm)
    ⟨x, hx₁, hx₂⟩))

/-- **Triple intersection lemma**: any three pairwise adjacent lines in
`lineIntersectionGraph (lineFamily S k r)` pass through a common point in `ℝ³`. -/
theorem inter_nonempty_of_pairwise_adj {S : Finset (Fin 3 → ℤ)} {k r : ℕ}
    (hlin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ)))
    {ℓ₁ ℓ₂ ℓ₃ : lineFamily S k r}
    (h₁₂ : (lineIntersectionGraph (lineFamily S k r)).Adj ℓ₁ ℓ₂)
    (h₁₃ : (lineIntersectionGraph (lineFamily S k r)).Adj ℓ₁ ℓ₃)
    (h₂₃ : (lineIntersectionGraph (lineFamily S k r)).Adj ℓ₂ ℓ₃) :
    ((ℓ₁.1 : Set (EuclideanSpace ℝ (Fin 3))) ∩ (ℓ₂.1 : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (ℓ₃.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  classical
  obtain ⟨v₁, hv₁S, hℓ₁⟩ := (mem_lineFamily_props ℓ₁.2).2.1
  obtain ⟨v₂, hv₂S, hℓ₂⟩ := (mem_lineFamily_props ℓ₂.2).2.1
  obtain ⟨v₃, hv₃S, hℓ₃⟩ := (mem_lineFamily_props ℓ₃.2).2.1
  have hli := li_triple hlin hv₁S hv₂S hv₃S
    (type_ne_of_adj hℓ₁ hℓ₂ h₁₂) (type_ne_of_adj hℓ₁ hℓ₃ h₁₃) (type_ne_of_adj hℓ₂ hℓ₃ h₂₃)
  obtain ⟨p₁₂, hp₁₂_1, hp₁₂_2⟩ := ((lineIntersectionGraph_adj ℓ₁ ℓ₂).mp h₁₂).2
  obtain ⟨p₁₃, hp₁₃_1, hp₁₃_3⟩ := ((lineIntersectionGraph_adj ℓ₁ ℓ₃).mp h₁₃).2
  obtain ⟨p₂₃, hp₂₃_2, hp₂₃_3⟩ := ((lineIntersectionGraph_adj ℓ₂ ℓ₃).mp h₂₃).2
  obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp
    (((isLineType_def _ _).mp hℓ₁).2 ▸ AffineSubspace.vsub_mem_direction hp₁₂_1 hp₁₃_1)
  obtain ⟨a₂, ha₂⟩ := Submodule.mem_span_singleton.mp
    (((isLineType_def _ _).mp hℓ₂).2 ▸ AffineSubspace.vsub_mem_direction hp₂₃_2 hp₁₂_2)
  obtain ⟨a₃, ha₃⟩ := Submodule.mem_span_singleton.mp
    (((isLineType_def _ _).mp hℓ₃).2 ▸ AffineSubspace.vsub_mem_direction hp₁₃_3 hp₂₃_3)
  have ha₁_0 : a₁ = 0 := (Fintype.linearIndependent_iff.mp hli ![a₁, a₂, a₃] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ha₁, ha₂, ha₃]; simp only [vsub_eq_sub]; abel)) 0
  rw [ha₁_0, zero_smul, vsub_eq_sub] at ha₁
  exact ⟨p₁₂, ⟨hp₁₂_1, hp₁₂_2⟩, (sub_eq_zero.mp ha₁.symm) ▸ hp₁₃_3⟩

/-- The family `ℋ_{u, v}` of 2-dimensional affine planes in `ℝ³` containing both a `u`-type
line and a `v`-type line of `lineFamily S k r` (empty when `u = v`). -/
noncomputable def planeFamilyUV (S : Finset (Fin 3 → ℤ)) (k r : ℕ) (u v : Fin 3 → ℤ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact if u = v then ∅ else
    (((lineFamily S k r).filter fun ℓ ↦ IsLineType ℓ u) ×ˢ
        ((lineFamily S k r).filter fun ℓ ↦ IsLineType ℓ v)).filter
      (fun p ↦ ((p.1 : Set E3) ∩ (p.2 : Set E3)).Nonempty ∧
        Module.finrank ℝ (p.1 ⊔ p.2).direction = 2) |>.image fun p ↦ p.1 ⊔ p.2

private lemma span_pair_finrank {u v : Fin 3 → ℤ}
    (hli : LinearIndependent ℝ ![toEuc3 u, toEuc3 v]) :
    Module.finrank ℝ (Submodule.span ℝ ({toEuc3 u, toEuc3 v} : Set E3)) = 2 := by
  rw [← (by ext z; simp [or_comm] : Set.range ![toEuc3 u, toEuc3 v] = {toEuc3 u, toEuc3 v}),
    finrank_span_eq_card hli, Fintype.card_fin]

private lemma dir_eq_span_pair {H ℓ₁ ℓ₂ : Aff3} {u v : Fin 3 → ℤ}
    (hli : LinearIndependent ℝ ![toEuc3 u, toEuc3 v]) (h₁ : IsLineType ℓ₁ u)
    (h₂ : IsLineType ℓ₂ v) (h₁H : ℓ₁ ≤ H) (h₂H : ℓ₂ ≤ H)
    (hdim : Module.finrank ℝ H.direction = 2) :
    H.direction = Submodule.span ℝ {toEuc3 u, toEuc3 v} :=
  (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun w hw ↦ by
    rcases hw with rfl | rfl; exacts [mem_dir_le h₁ h₁H, mem_dir_le h₂ h₂H])
    ((span_pair_finrank hli).trans hdim.symm)).symm

/-- Membership characterization for `planeFamilyUV S k r u v` for distinct `u, v ∈ S`. -/
theorem mem_planeFamilyUV_iff {S : Finset (Fin 3 → ℤ)} {k r : ℕ}
    (hlin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ)))
    {u v : Fin 3 → ℤ} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} :
    H ∈ planeFamilyUV S k r u v ↔ Module.finrank ℝ H.direction = 2 ∧
      (∃ ℓ₁ ∈ lineFamily S k r, IsLineType ℓ₁ u ∧ ℓ₁ ≤ H) ∧
      (∃ ℓ₂ ∈ lineFamily S k r, IsLineType ℓ₂ v ∧ ℓ₂ ≤ H) := by
  classical
  unfold planeFamilyUV; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), mem_image]
  constructor
  · rintro ⟨⟨ℓ₁, ℓ₂⟩, hp, rfl⟩; rw [mem_filter, mem_product, mem_filter, mem_filter] at hp
    exact ⟨hp.2.2, ⟨ℓ₁, hp.1.1.1, hp.1.1.2, le_sup_left⟩, ⟨ℓ₂, hp.1.2.1, hp.1.2.2, le_sup_right⟩⟩
  · rintro ⟨hdim, ⟨ℓ₁, hℓ₁, ht₁, h₁H⟩, ⟨ℓ₂, hℓ₂, ht₂, h₂H⟩⟩
    have hli := li_pair hlin hu hv huv
    have hsp : Submodule.span ℝ ({toEuc3 u, toEuc3 v} : Set E3) =
        ℓ₁.direction ⊔ ℓ₂.direction := by
      rw [((isLineType_def ℓ₁ u).mp ht₁).2, ((isLineType_def ℓ₂ v).mp ht₂).2,
        ← Submodule.span_union, Set.singleton_union]
    have hdir_sup : ℓ₁.direction ⊔ ℓ₂.direction = (ℓ₁ ⊔ ℓ₂).direction := by
      apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.sup_direction_le ℓ₁ ℓ₂)
      have h2 := Submodule.finrank_mono (AffineSubspace.direction_le (sup_le h₁H h₂H))
      have h3 := Submodule.finrank_mono (AffineSubspace.sup_direction_le ℓ₁ ℓ₂)
      rw [← hsp, span_pair_finrank hli] at h3 ⊢; rw [hdim] at h2; omega
    have hH_eq : ℓ₁ ⊔ ℓ₂ = H := by
      refine AffineSubspace.ext_of_direction_eq
        (by rw [← hdir_sup, ← hsp, dir_eq_span_pair hli ht₁ ht₂ h₁H h₂H hdim]) ?_
      obtain ⟨x, hx⟩ := ((isLineType_def ℓ₁ u).mp ht₁).1
      exact ⟨x, (le_sup_left : ℓ₁ ≤ ℓ₁ ⊔ ℓ₂) hx, h₁H hx⟩
    exact ⟨(ℓ₁, ℓ₂), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hℓ₁, ht₁⟩, mem_filter.mpr ⟨hℓ₂, ht₂⟩⟩,
      ⟨by by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hlt := AffineSubspace.sup_direction_lt_of_nonempty_of_inter_empty
            ((isLineType_def ℓ₁ u).mp ht₁).1 ((isLineType_def ℓ₂ v).mp ht₂).1 hempty
          rw [hdir_sup] at hlt; exact lt_irrefl _ hlt, hH_eq.symm ▸ hdim⟩⟩, hH_eq⟩

private lemma sup_mem_planeFamilyUV {S : Finset (Fin 3 → ℤ)} {k r : ℕ} (hlin : VecIndep S)
    {ℓ₁ ℓ₂ : lineFamily S k r} {u v : Fin 3 → ℤ} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (h₁ : IsLineType ℓ₁.1 u) (h₂ : IsLineType ℓ₂.1 v)
    (hadj : (lineIntersectionGraph (lineFamily S k r)).Adj ℓ₁ ℓ₂) :
    ℓ₁.1 ⊔ ℓ₂.1 ∈ planeFamilyUV S k r u v := by
  rw [mem_planeFamilyUV_iff hlin hu hv huv]
  obtain ⟨z, hz₁, hz₂⟩ := ((lineIntersectionGraph_adj ℓ₁ ℓ₂).mp hadj).2
  have hdir : (ℓ₁.1 ⊔ ℓ₂.1).direction = Submodule.span ℝ {toEuc3 u, toEuc3 v} := by
    rw [AffineSubspace.direction_sup_eq_sup_direction hz₁ hz₂, ((isLineType_def ℓ₁.1 u).mp h₁).2,
      ((isLineType_def ℓ₂.1 v).mp h₂).2, ← Submodule.span_union, Set.singleton_union]
  exact ⟨by rw [hdir, span_pair_finrank (li_pair hlin hu hv huv)],
    ⟨ℓ₁.1, ℓ₁.2, h₁, le_sup_left⟩, ⟨ℓ₂.1, ℓ₂.2, h₂, le_sup_right⟩⟩

/-- Distinct planes in `planeFamilyUV S k r u v` are pairwise disjoint. -/
theorem pairwiseDisjoint_planeFamilyUV {S : Finset (Fin 3 → ℤ)} {k r : ℕ}
    (hlin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ)))
    {u v : Fin 3 → ℤ} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∀ H₁ ∈ planeFamilyUV S k r u v, ∀ H₂ ∈ planeFamilyUV S k r u v, H₁ ≠ H₂ →
      Disjoint (H₁ : Set (EuclideanSpace ℝ (Fin 3))) (H₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro H₁ h₁ H₂ h₂ hne; rw [mem_planeFamilyUV_iff hlin hu hv huv] at h₁ h₂
  rcases h₁ with ⟨d₁, ⟨_, _, t₁₁, l₁₁⟩, ⟨_, _, t₁₂, l₁₂⟩⟩
  rcases h₂ with ⟨d₂, ⟨_, _, t₂₁, l₂₁⟩, ⟨_, _, t₂₂, l₂₂⟩⟩
  exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (AffineSubspace.ext_of_direction_eq
    ((dir_eq_span_pair (li_pair hlin hu hv huv) t₁₁ t₁₂ l₁₁ l₁₂ d₁).trans
      (dir_eq_span_pair (li_pair hlin hu hv huv) t₂₁ t₂₂ l₂₁ l₂₂ d₂).symm) ⟨x, hx₁, hx₂⟩)

/-- The union `ℋ = ⋃_{u ≠ v ∈ S} ℋ_{u, v}` of planes spanned by intersecting lines in `ℒ`. -/
noncomputable def planeFamily (S : Finset (Fin 3 → ℤ)) (k r : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := by
  classical exact S.offDiag.biUnion fun uv ↦ planeFamilyUV S k r uv.1 uv.2

/-- Membership characterization for `planeFamily S k r`. -/
@[simp, grind =] theorem mem_planeFamily_iff {S : Finset (Fin 3 → ℤ)} {k r : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} :
    H ∈ planeFamily S k r ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ H ∈ planeFamilyUV S k r u v := by
  classical
  unfold planeFamily; rw [mem_biUnion]
  exact ⟨fun ⟨⟨u, v⟩, huv, hH⟩ ↦ let ⟨hu, hv, hne⟩ := mem_offDiag.mp huv; ⟨u, hu, v, hv, hne, hH⟩,
    fun ⟨u, hu, v, hv, hne, hH⟩ ↦ ⟨(u, v), mem_offDiag.mpr ⟨hu, hv, hne⟩, hH⟩⟩

private lemma card_grid_in_plane_ge {S : Finset (Fin 3 → ℤ)} {N k r : ℕ} {ε : ℝ} {u v : Fin 3 → ℤ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hε0 : 0 < ε) (hB : VecBds S ε N) (hI : ∀ w ∈ S, IsIndivisibleVec w)
    (hL : VecIndep S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {H : Aff3}
    [DecidablePred fun x ↦ x ∈ H] (hH : H ∈ planeFamilyUV S k r u v) :
    (r / 2) * Nat.floor (ε * (r : ℝ) / 4) ≤ ((intGridCube k).filter fun x ↦ x ∈ H).card := by
  classical
  rcases (mem_planeFamilyUV_iff hL hu hv huv).mp hH with
    ⟨_, ⟨ℓ₁, hℓ₁, ht₁, h₁H⟩, ⟨_, _, ht₂, h₂H⟩⟩
  let F := (intGridCube k).filter fun x ↦ x ∈ ℓ₁
  have hF_ne : F.Nonempty := card_pos.mp (hr.trans (mem_lineFamily_props hℓ₁).2.2)
  obtain ⟨x_min, hx_minF, hx_shift⟩ := exists_nat_shift ht₁ (hI u hu) (vec_pos hN hε0 hB hu) hF_ne
  obtain ⟨x_max, hx_maxF, hx_max⟩ := F.exists_max_image (fun x ↦ x 0) hF_ne
  obtain ⟨T, hT_eq⟩ := hx_shift x_max hx_maxF
  have hT_ge : r - 1 ≤ T := by
    have h1 := (mem_lineFamily_props hℓ₁).2.2.trans ((card_le_card (s := F)
      (t := (range (T + 1)).image fun t : ℕ ↦ x_min + (t : ℝ) • toEuc3 u) fun y hyF ↦ by
        obtain ⟨t, ht_eq⟩ := hx_shift y hyF
        have hy_le := hx_max y hyF; rw [ht_eq, hT_eq] at hy_le
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply] at hy_le
        have hu0 : (0 : ℝ) < (u 0 : ℝ) := by exact_mod_cast vec_pos hN hε0 hB hu 0
        exact mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast
          (show (t : ℝ) ≤ (T : ℝ) by nlinarith))), ht_eq.symm⟩).trans card_image_le)
    rw [card_range] at h1; omega
  let A := r / 2; let B := Nat.floor (ε * (r : ℝ) / 4)
  let y : ℕ × ℕ → E3 := fun ij ↦ x_max - (ij.1 : ℝ) • toEuc3 u - (ij.2 : ℝ) • toEuc3 v
  have hy_inj : Set.InjOn y ↑(range A ×ˢ range B) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hij ↦ by
    have hli0 := Fintype.linearIndependent_iff.mp (li_pair hL hu hv huv)
      ![(i₂ : ℝ) - i₁, (j₂ : ℝ) - j₁] (by simpa [Fin.sum_univ_two] using (calc
        ((i₂ : ℝ) - i₁) • toEuc3 u + ((j₂ : ℝ) - j₁) • toEuc3 v =
          y (i₁, j₁) - y (i₂, j₂) := by ext b; simp [y]; ring
        _ = 0 := sub_eq_zero.mpr hij))
    have h0 := hli0 0; have h1 := hli0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] at h0 h1
    exact Prod.ext (by exact_mod_cast h0.symm) (by exact_mod_cast h1.symm)
  have hy_sub : (range A ×ˢ range B).image y ⊆ (intGridCube k).filter fun z ↦ z ∈ H := by
    intro z hz; rcases mem_image.mp hz with ⟨⟨i, j⟩, hij, rfl⟩
    rw [mem_product, mem_range, mem_range] at hij
    refine mem_filter.mpr ⟨mem_intGridCube_iff.mpr fun b ↦ ?_, ?_⟩
    · obtain ⟨m₁, hm₁, _, hminb⟩ := mem_intGridCube_iff.mp (mem_filter.mp hx_minF).1 b
      obtain ⟨m₂, _, hm₂k, hmaxb⟩ := mem_intGridCube_iff.mp (mem_filter.mp hx_maxF).1 b
      have hmax_eq : (m₂ : ℝ) = (m₁ : ℝ) + (T : ℝ) * (u b : ℝ) := by
        have hb := congrArg (fun p : E3 ↦ p b) hT_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply] at hb
        rwa [hmaxb, hminb] at hb
      have hmax_Z : (m₂ : ℤ) = (m₁ : ℤ) + (T : ℤ) * u b := by exact_mod_cast hmax_eq
      let mz : ℤ := (m₁ : ℤ) + ((T : ℤ) - i) * u b - j * v b
      have hj := (Nat.cast_lt.mpr hij.2).trans_le (Nat.floor_le (by positivity))
      have hul : ε * (N : ℝ) ≤ (u b : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast (hB u hu b).1)
      have hri : (r : ℝ) ≤ 2 * ((T : ℝ) - (i : ℝ)) := by
        exact_mod_cast (by omega : (r : ℤ) ≤ 2 * ((T : ℤ) - i))
      have hTi : (0 : ℝ) ≤ (T : ℝ) - (i : ℝ) := by linarith [(by positivity : (0 : ℝ) ≤ r)]
      have hv0 : (0 : ℝ) ≤ (v b : ℝ) := by
        exact_mod_cast (by have := vec_pos hN hε0 hB hv b; omega : (0 : ℤ) ≤ v b)
      have hvN : (v b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hB v hv b).2
      have hdiff_R : (0 : ℝ) ≤ ((T : ℝ) - (i : ℝ)) * (u b : ℝ) - (j : ℝ) * (v b : ℝ) := by
        nlinarith [mul_le_mul hj.le hvN hv0 (by positivity),
          mul_le_mul_of_nonneg_left hul hTi,
          mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg N)]
      have hdiff_Z : (0 : ℤ) ≤ ((T : ℤ) - i) * u b - j * v b := by exact_mod_cast hdiff_R
      have := vec_pos hN hε0 hB hu b; have := vec_pos hN hε0 hB hv b
      have hm_ub : mz ≤ (k : ℤ) := by
        have : (0 : ℤ) ≤ (i : ℤ) * u b := by nlinarith
        have : (0 : ℤ) ≤ (j : ℤ) * v b := by nlinarith
        linarith [(by exact_mod_cast hm₂k : (m₂ : ℤ) ≤ k),
          show mz = (m₂ : ℤ) - i * u b - j * v b by dsimp [mz]; linarith]
      have hm_lb : (1 : ℤ) ≤ mz := by linarith [(by exact_mod_cast hm₁ : (1 : ℤ) ≤ m₁)]
      refine ⟨mz.toNat, by omega, by omega, ?_⟩
      rw [show ((mz.toNat : ℕ) : ℝ) = (mz : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
      simp only [mz, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuc3_apply,
        hmaxb, hmax_eq]; push_cast; ring
    · rw [show y (i, j) = (-((i : ℝ) • toEuc3 u) - (j : ℝ) • toEuc3 v) +ᵥ x_max by
        simp only [y, vadd_eq_add]; abel]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (H.direction.sub_mem
          (H.direction.neg_mem (H.direction.smul_mem (i : ℝ) (mem_dir_le ht₁ h₁H)))
          (H.direction.smul_mem (j : ℝ) (mem_dir_le ht₂ h₂H))) (h₁H (mem_filter.mp hx_maxF).2)
  calc A * B = ((range A ×ˢ range B).image y).card := by
        rw [card_image_of_injOn hy_inj, card_product, card_range, card_range]
    _ ≤ ((intGridCube k).filter fun z ↦ z ∈ H).card :=
        (card_le_card hy_sub).trans_eq (congrArg Finset.card (Finset.ext fun _ ↦ by simp))

/-- **Lemma `lemma:size_of_H`**: upper bound on `|planeFamilyUV S k r u v|`. -/
theorem card_planeFamilyUV_le {S : Finset (Fin 3 → ℤ)} {N k r : ℕ} {ε : ℝ} {u v : Fin 3 → ℤ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hS_bounds : ∀ w ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ w i ∧ w i ≤ (N : ℤ))
    (hS_indiv : ∀ w ∈ S, IsIndivisibleVec w)
    (hS_lin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ)))
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ((planeFamilyUV S k r u v).card : ℝ) ≤ (64 / ε ^ 2) * (k : ℝ) ^ 3 / (r : ℝ) ^ 2 := by
  classical
  have hsum_le : ∑ H ∈ planeFamilyUV S k r u v, ((intGridCube k).filter fun x ↦ x ∈ H).card ≤
      k ^ 3 := (card_biUnion fun H₁ h₁ H₂ h₂ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_planeFamilyUV hS_lin hu hv huv H₁ h₁ H₂ h₂ hne)
      (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2).symm.trans_le
    ((card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)).trans_eq
      (card_intGridCube k))
  rw [le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hr : (0 : ℝ) < (r : ℝ)))]
  by_cases hcase : (r : ℝ) < 8 / ε
  · have hk3 : ((planeFamilyUV S k r u v).card : ℝ) ≤ (k : ℝ) ^ 3 := by
      exact_mod_cast ((by simp : (planeFamilyUV S k r u v).card =
        ∑ _H ∈ planeFamilyUV S k r u v, 1).trans_le ((sum_le_sum fun H hH ↦ by
          rcases (mem_planeFamilyUV_iff hS_lin hu hv huv).mp hH with ⟨_, ⟨ℓ, hℓ, _, hℓH⟩, _⟩
          exact (hr.trans (mem_lineFamily_props hℓ).2.2).trans (card_le_card fun x hx ↦
            mem_filter.mpr ⟨(mem_filter.mp hx).1, hℓH (mem_filter.mp hx).2⟩)).trans hsum_le))
    have : (8 / ε) ^ 2 = 64 / ε ^ 2 := by ring
    nlinarith [sq_nonneg (r : ℝ), mul_le_mul hk3 (show (r : ℝ) ^ 2 ≤ 64 / ε ^ 2 by
      nlinarith [sq_nonneg (r : ℝ)]) (sq_nonneg _) (by positivity)]
  · push Not at hcase
    let A := r / 2; let B := Nat.floor (ε * (r : ℝ) / 4)
    have hA : (r : ℝ) / 4 ≤ (A : ℝ) := by
      have hr8 : (8 : ℝ) ≤ (r : ℝ) := ((le_div_iff₀ hε0).mpr (by nlinarith)).trans hcase
      have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
      have h2 : ((r - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by
        exact_mod_cast (by omega : r - 1 ≤ 2 * (r / 2))
      linarith
    have hB : ε * (r : ℝ) / 8 ≤ (B : ℝ) := by
      linarith [(div_le_iff₀ hε0).mp hcase, Nat.lt_floor_add_one (ε * (r : ℝ) / 4)]
    have hAB : ε ^ 2 * (r : ℝ) ^ 2 / 64 ≤ (A : ℝ) * (B : ℝ) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact (show ε ^ 2 * (r : ℝ) ^ 2 / 64 ≤ ((r : ℝ) / 4) * (ε * (r : ℝ) / 8) by
        have := sq_nonneg (r : ℝ); nlinarith).trans
        (mul_le_mul hA hB (by positivity) (by positivity))
    have hreal : ((planeFamilyUV S k r u v).card : ℝ) * (ε ^ 2 * (r : ℝ) ^ 2 / 64) ≤
        (k : ℝ) ^ 3 := (mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg _)).trans (by
      exact_mod_cast ((by simp : (planeFamilyUV S k r u v).card * (A * B) =
        ∑ _H ∈ planeFamilyUV S k r u v, A * B).trans_le ((sum_le_sum fun H hH ↦
          card_grid_in_plane_ge hN hr hε0 hS_bounds hS_indiv hS_lin hu hv huv hH).trans hsum_le)))
    calc ((planeFamilyUV S k r u v).card : ℝ) * (r : ℝ) ^ 2
        = (64 / ε ^ 2) * (((planeFamilyUV S k r u v).card : ℝ) * (ε ^ 2 * (r : ℝ) ^ 2 / 64)) := by
          field_simp [hε0.ne']
      _ ≤ (64 / ε ^ 2) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hreal (by positivity)

private lemma line_eq_inf_planes {S : Finset (Fin 3 → ℤ)} (hlin : VecIndep S)
    {ℓ₀ ℓ₁ ℓ₂ : Aff3} {v₀ v₁ v₂ : Fin 3 → ℤ} (hv₀ : v₀ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (ht₀ : IsLineType ℓ₀ v₀) (ht₁ : IsLineType ℓ₁ v₁) (ht₂ : IsLineType ℓ₂ v₂)
    (hinter : ((ℓ₀ : Set E3) ∩ (ℓ₁ : Set E3) ∩ (ℓ₂ : Set E3)).Nonempty) :
    ℓ₀ = (ℓ₀ ⊔ ℓ₂) ⊓ (ℓ₀ ⊔ ℓ₁) := by
  obtain ⟨z, ⟨hz₀, hz₁⟩, hz₂⟩ := hinter
  have hz02 : z ∈ ℓ₀ ⊔ ℓ₂ := (le_sup_left : ℓ₀ ≤ ℓ₀ ⊔ ℓ₂) hz₀
  have hz01 : z ∈ ℓ₀ ⊔ ℓ₁ := (le_sup_left : ℓ₀ ≤ ℓ₀ ⊔ ℓ₁) hz₀
  refine AffineSubspace.ext_of_direction_eq (le_antisymm
    (AffineSubspace.direction_le (le_inf le_sup_left le_sup_left)) ?_) ⟨z, hz₀, hz02, hz01⟩
  rw [AffineSubspace.direction_inf_of_mem hz02 hz01,
    AffineSubspace.direction_sup_eq_sup_direction hz₀ hz₂,
    AffineSubspace.direction_sup_eq_sup_direction hz₀ hz₁, ((isLineType_def ℓ₀ v₀).mp ht₀).2,
    ((isLineType_def ℓ₁ v₁).mp ht₁).2, ((isLineType_def ℓ₂ v₂).mp ht₂).2]
  intro w ⟨hw02, hw01⟩; rw [SetLike.mem_coe, Submodule.mem_sup] at hw02 hw01
  rcases hw02 with ⟨_, h0, _, h2, hs02⟩; rcases hw01 with ⟨_, h0', _, h1, hs01⟩
  rcases Submodule.mem_span_singleton.mp h0 with ⟨a₀, rfl⟩
  rcases Submodule.mem_span_singleton.mp h2 with ⟨a₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp h0' with ⟨a₀', rfl⟩
  rcases Submodule.mem_span_singleton.mp h1 with ⟨a₁, rfl⟩
  have ha₂ : a₂ = 0 := (Fintype.linearIndependent_iff.mp (li_triple hlin hv₀ hv₁ hv₂ h01 h02 h12)
    ![a₀ - a₀', -a₁, a₂] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← sub_eq_zero.mpr (hs02.trans hs01.symm)]; module)) 2
  rw [ha₂, zero_smul, add_zero] at hs02; exact Submodule.mem_span_singleton.mpr ⟨a₀, hs02⟩

/-- The finite collection of all `3`-cliques (triangles) in a finite simple graph `G`. -/
noncomputable def triangleFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical exact G.cliqueFinset 3

/-- Membership in `triangleFinset G` characterizes `3`-cliques of `G`. -/
@[simp, grind =] theorem mem_triangleFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : Finset V} : T ∈ triangleFinset G ↔ G.IsNClique 3 T := by
  classical simp [triangleFinset]

/-- **Lemma `lemma:triangles`**: upper bound on triangles in `lineIntersectionGraph`. -/
theorem card_cliqueFinset_three_lineIntersectionGraph_le {S : Finset (Fin 3 → ℤ)}
    {N k r : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hS_bounds : ∀ w ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ w i ∧ w i ≤ (N : ℤ))
    (hS_indiv : ∀ w ∈ S, IsIndivisibleVec w)
    (hS_lin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ))) :
    ((triangleFinset (lineIntersectionGraph (lineFamily S k r))).card : ℝ) ≤
      (64 / ε ^ 2) ^ 3 * (S.card : ℝ) ^ 3 * (k : ℝ) ^ 9 / (r : ℝ) ^ 6 := by
  classical
  let G := lineIntersectionGraph (lineFamily S k r)
  let Target := (S ×ˢ S ×ˢ S).biUnion fun vs ↦
    planeFamilyUV S k r vs.2.1 vs.2.2 ×ˢ planeFamilyUV S k r vs.1 vs.2.2 ×ˢ
      planeFamilyUV S k r vs.1 vs.2.1
  have hmap : ∀ T ∈ triangleFinset G,
      ∃ x ∈ Target, ∃ ℓ₀ ℓ₁ ℓ₂ : lineFamily S k r, T = {ℓ₀, ℓ₁, ℓ₂} ∧
        ℓ₀.1 = x.2.1 ⊓ x.2.2 ∧ ℓ₁.1 = x.1 ⊓ x.2.2 ∧ ℓ₂.1 = x.1 ⊓ x.2.1 := fun T hT ↦ by
    rw [mem_triangleFinset_iff] at hT
    obtain ⟨ℓ₀, ℓ₁, ℓ₂, h01, h02, h12, rfl⟩ := card_eq_three.mp hT.card_eq
    have a01 := hT.isClique (by simp) (by simp) h01
    have a02 := hT.isClique (by simp) (by simp) h02
    have a12 := hT.isClique (by simp) (by simp) h12
    obtain ⟨v₀, hv₀, ht₀⟩ := (mem_lineFamily_props ℓ₀.2).2.1
    obtain ⟨v₁, hv₁, ht₁⟩ := (mem_lineFamily_props ℓ₁.2).2.1
    obtain ⟨v₂, hv₂, ht₂⟩ := (mem_lineFamily_props ℓ₂.2).2.1
    have n01 := type_ne_of_adj ht₀ ht₁ a01; have n02 := type_ne_of_adj ht₀ ht₂ a02
    have n12 := type_ne_of_adj ht₁ ht₂ a12
    obtain ⟨z, ⟨z0, z1⟩, z2⟩ := inter_nonempty_of_pairwise_adj hS_lin a01 a02 a12
    refine ⟨(ℓ₁.1 ⊔ ℓ₂.1, ℓ₀.1 ⊔ ℓ₂.1, ℓ₀.1 ⊔ ℓ₁.1), mem_biUnion.mpr ⟨(v₀, v₁, v₂),
        mem_product.mpr ⟨hv₀, mem_product.mpr ⟨hv₁, hv₂⟩⟩,
        mem_product.mpr ⟨sup_mem_planeFamilyUV hS_lin hv₁ hv₂ n12 ht₁ ht₂ a12,
          mem_product.mpr ⟨sup_mem_planeFamilyUV hS_lin hv₀ hv₂ n02 ht₀ ht₂ a02,
            sup_mem_planeFamilyUV hS_lin hv₀ hv₁ n01 ht₀ ht₁ a01⟩⟩⟩,
      ℓ₀, ℓ₁, ℓ₂, rfl,
      line_eq_inf_planes hS_lin hv₀ hv₁ hv₂ n01 n02 n12 ht₀ ht₁ ht₂ ⟨z, ⟨z0, z1⟩, z2⟩,
      by simpa [sup_comm] using
        line_eq_inf_planes hS_lin hv₁ hv₀ hv₂ n01.symm n12 n02 ht₁ ht₀ ht₂ ⟨z, ⟨z1, z0⟩, z2⟩,
      by simpa [sup_comm] using
        line_eq_inf_planes hS_lin hv₂ hv₀ hv₁ n02.symm n12.symm n01 ht₂ ht₀ ht₁ ⟨z, ⟨z2, z0⟩, z1⟩⟩
  have hcard_le : (triangleFinset G).card ≤ Target.card := by
    rw [← (triangleFinset G).card_attach]
    refine card_le_card_of_injOn (fun T : triangleFinset G ↦ (hmap T.1 T.2).choose)
      (fun T _ ↦ (hmap T.1 T.2).choose_spec.1) fun T₁ _ T₂ _ heq ↦ ?_
    obtain ⟨_, _, _, hT₁, ha0, ha1, ha2⟩ := (hmap T₁.1 T₁.2).choose_spec.2
    obtain ⟨_, _, _, hT₂, hb0, hb1, hb2⟩ := (hmap T₂.1 T₂.2).choose_spec.2
    exact Subtype.ext (hT₁.trans (by
      rw [Subtype.ext (ha0.trans ((congrArg (fun p ↦ p.2.1 ⊓ p.2.2) heq).trans hb0.symm)),
        Subtype.ext (ha1.trans ((congrArg (fun p ↦ p.1 ⊓ p.2.2) heq).trans hb1.symm)),
        Subtype.ext (ha2.trans ((congrArg (fun p ↦ p.1 ⊓ p.2.1) heq).trans hb2.symm))]
      exact hT₂.symm))
  let M : ℝ := (64 / ε ^ 2) * (k : ℝ) ^ 3 / (r : ℝ) ^ 2; have hM_nn : 0 ≤ M := by positivity
  have hb : ∀ {a b : Fin 3 → ℤ}, a ∈ S → b ∈ S → ((planeFamilyUV S k r a b).card : ℝ) ≤ M :=
    fun {a b} ha hb ↦ if hab : a = b then by
      have he : planeFamilyUV S k r a b = ∅ := by
        unfold planeFamilyUV; exact ite_eq_left_iff.mpr fun h ↦ absurd hab h
      simp [he, hM_nn]
    else card_planeFamilyUV_le hN hr hε0 hε1 hS_bounds hS_indiv hS_lin ha hb hab
  have hTarget_le : (Target.card : ℝ) ≤ (S.card : ℝ) ^ 3 * M ^ 3 :=
    (by exact_mod_cast card_biUnion_le : (Target.card : ℝ) ≤ ∑ vs ∈ S ×ˢ S ×ˢ S,
      ((planeFamilyUV S k r vs.2.1 vs.2.2 ×ˢ planeFamilyUV S k r vs.1 vs.2.2 ×ˢ
        planeFamilyUV S k r vs.1 vs.2.1).card : ℝ)).trans
      ((sum_le_sum (g := fun _ ↦ M ^ 3) fun ⟨v₀, v₁, v₂⟩ hvs ↦ by
        rcases mem_product.mp hvs with ⟨hv₀, hvs'⟩; rcases mem_product.mp hvs' with ⟨hv₁, hv₂⟩
        rw [card_product, card_product]; push_cast
        exact (mul_le_mul (hb hv₁ hv₂) (mul_le_mul (hb hv₀ hv₂) (hb hv₀ hv₁)
          (Nat.cast_nonneg _) hM_nn) (by positivity) hM_nn).trans_eq (by ring)).trans_eq
        (by simp [pow_three, mul_assoc]))
  exact ((by exact_mod_cast hcard_le : ((triangleFinset G).card : ℝ) ≤ (Target.card : ℝ)).trans
    hTarget_le).trans_eq
    (by dsimp only [M]; field_simp [hε0.ne', (by positivity : (0 : ℝ) < r).ne'])

/-- The finite collection `𝒥(G)` of all maximal independent sets of a finite graph `G`. -/
noncomputable def maxIndepSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical exact univ.filter fun I : Finset V ↦
    G.IsIndepSet (I : Set V) ∧ ∀ J : Finset V, G.IsIndepSet (J : Set V) → I ⊆ J → J = I

/-- Membership in `maxIndepSets G` characterizes maximal independent sets of `G`. -/
@[simp, grind =] theorem mem_maxIndepSets_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {I : Finset V} : I ∈ maxIndepSets G ↔ Maximal G.IsIndepSet (I : Set V) := by
  classical
  unfold maxIndepSets; rw [mem_filter, SimpleGraph.isMaximalIndepSet_iff]
  simp only [mem_univ, true_and]
  exact ⟨fun ⟨hI, hmax⟩ ↦ ⟨hI, fun t ht hIt x hx ↦
      mem_coe.mp ((hmax t.toFinset (by simpa using ht)
        fun y hy ↦ Set.mem_toFinset.mpr (hIt hy)) ▸ Set.mem_toFinset.mpr hx)⟩,
    fun ⟨hI, hmax⟩ ↦ ⟨hI, fun J hJ hIJ ↦ coe_inj.mp (Set.Subset.antisymm (hmax _ hJ hIJ) hIJ)⟩⟩

/-- Every independent set `I` of a finite graph `G` extends to `J ∈ maxIndepSets G`. -/
theorem exists_maxIndepSet_superset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : ∃ J ∈ maxIndepSets G, I ⊆ J := by
  classical
  obtain ⟨J, hJ_mem, hJ_max⟩ := (univ.filter fun J : Finset V ↦ I ⊆ J ∧ G.IsIndepSet (J : Set V))
    |>.exists_max_image Finset.card ⟨I, mem_filter.mpr ⟨mem_univ I, Subset.rfl, hI⟩⟩
  rw [mem_filter] at hJ_mem
  exact ⟨J, mem_maxIndepSets_iff.mpr (SimpleGraph.isMaximalIndepSet_iff.mpr ⟨hJ_mem.2.2,
    fun t ht hJt x hx ↦ mem_coe.mp ((eq_of_subset_of_card_le
      (fun y hy ↦ Set.mem_toFinset.mpr (hJt hy)) (hJ_max _ (mem_filter.mpr ⟨mem_univ _,
        fun y hy ↦ Set.mem_toFinset.mpr (hJt (hJ_mem.2.1 hy)),
        by simpa using ht⟩))).symm ▸ Set.mem_toFinset.mpr hx)⟩), hJ_mem.2.1⟩

/-- Combinatorial bound `|maxIndepSets (lineIntersectionGraph (lineFamily S k r))| ≤ 2 ^ |ℋ|`. -/
theorem card_maxIndepSets_lineIntersectionGraph_le_two_pow {S : Finset (Fin 3 → ℤ)} (k r : ℕ)
    (hS_lin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ))) :
    (maxIndepSets (lineIntersectionGraph (lineFamily S k r))).card ≤
      2 ^ (planeFamily S k r).card := by
  classical
  let G := lineIntersectionGraph (lineFamily S k r)
  let uH : planeFamily S k r → Fin 3 → ℤ := fun H ↦ (mem_planeFamily_iff.mp H.2).choose
  let vH : planeFamily S k r → Fin 3 → ℤ :=
    fun H ↦ (mem_planeFamily_iff.mp H.2).choose_spec.2.choose
  have hpick : ∀ H : planeFamily S k r, uH H ∈ S ∧ vH H ∈ S ∧ uH H ≠ vH H ∧
      H.1 ∈ planeFamilyUV S k r (uH H) (vH H) := fun H ↦
    let h1 := (mem_planeFamily_iff.mp H.2).choose_spec; let h2 := h1.2.choose_spec
    ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩
  let X : planeFamily S k r → Finset (lineFamily S k r) := fun H ↦
    univ.filter fun ℓ ↦ ℓ.1 ≤ H.1 ∧ IsLineType ℓ.1 (uH H)
  let Y : planeFamily S k r → Finset (lineFamily S k r) := fun H ↦
    univ.filter fun ℓ ↦ ℓ.1 ≤ H.1 ∧ IsLineType ℓ.1 (vH H)
  have hXY_disj : ∀ H, Disjoint (X H) (Y H) := fun H ↦ disjoint_left.mpr fun ℓ hX hY ↦
    let ⟨hu, hv, huv, _⟩ := hpick H
    huv (eq_of_isLineType_of_isLineType hS_lin hu hv
      (mem_filter.mp hX).2.2 (mem_filter.mp hY).2.2)
  have hXY_adj : ∀ H, ∀ ℓ₁ ∈ X H, ∀ ℓ₂ ∈ Y H, G.Adj ℓ₁ ℓ₂ := fun H ℓ₁ h₁ ℓ₂ h₂ ↦ by
    obtain ⟨hu, hv, huv, hHuv⟩ := hpick H
    have h₁' := (mem_filter.mp h₁).2; have h₂' := (mem_filter.mp h₂).2
    obtain ⟨p₁, hp₁⟩ := ((isLineType_def ℓ₁.1 (uH H)).mp h₁'.2).1
    obtain ⟨p₂, hp₂⟩ := ((isLineType_def ℓ₂.1 (vH H)).mp h₂'.2).1
    rcases Submodule.mem_span_pair.mp
      ((dir_eq_span_pair (li_pair hS_lin hu hv huv) h₁'.2 h₂'.2 h₁'.1 h₂'.1
        ((mem_planeFamilyUV_iff hS_lin hu hv huv).mp hHuv).1) ▸
        AffineSubspace.vsub_mem_direction (h₂'.1 hp₂) (h₁'.1 hp₁)) with ⟨a, b, hab⟩
    rw [vsub_eq_sub] at hab
    refine (lineIntersectionGraph_adj ℓ₁ ℓ₂).mpr ⟨fun heq ↦ huv
      (eq_of_isLineType_of_isLineType hS_lin hu hv (heq ▸ h₁'.2) h₂'.2), p₁ + a • toEuc3 (uH H),
      (show p₁ + a • toEuc3 (uH H) = (a • toEuc3 (uH H)) +ᵥ p₁ by rw [vadd_eq_add, add_comm]) ▸
        AffineSubspace.vadd_mem_of_mem_direction
          (ℓ₁.1.direction.smul_mem a (mem_dir_le h₁'.2 le_rfl)) hp₁,
      (show p₁ + a • toEuc3 (uH H) = (-b) • toEuc3 (vH H) +ᵥ p₂ by
        rw [vadd_eq_add, neg_smul, ← sub_eq_neg_add, eq_sub_iff_add_eq, add_assoc, hab,
          add_sub_cancel]) ▸ AffineSubspace.vadd_mem_of_mem_direction
          (ℓ₂.1.direction.smul_mem (-b) (mem_dir_le h₂'.2 le_rfl)) hp₂⟩
  have hEdge : ∀ ℓ₁ ℓ₂ : lineFamily S k r, G.Adj ℓ₁ ℓ₂ →
      ∃ H : planeFamily S k r, (ℓ₁ ∈ X H ∧ ℓ₂ ∈ Y H) ∨ (ℓ₁ ∈ Y H ∧ ℓ₂ ∈ X H) := by
    intro ℓ₁ ℓ₂ hadj
    obtain ⟨w₁, hw₁, ht₁⟩ := (mem_lineFamily_props ℓ₁.2).2.1
    obtain ⟨w₂, hw₂, ht₂⟩ := (mem_lineFamily_props ℓ₂.2).2.1
    have hw12 : w₁ ≠ w₂ := type_ne_of_adj ht₁ ht₂ hadj
    let H : planeFamily S k r := ⟨ℓ₁.1 ⊔ ℓ₂.1, mem_planeFamily_iff.mpr
      ⟨w₁, hw₁, w₂, hw₂, hw12, sup_mem_planeFamilyUV hS_lin hw₁ hw₂ hw12 ht₁ ht₂ hadj⟩⟩
    obtain ⟨hu, hv, huv, hHuv⟩ := hpick H
    rcases (mem_planeFamilyUV_iff hS_lin hu hv huv).mp hHuv with
      ⟨hdim, ⟨_, _, hta, haH⟩, ⟨_, _, htb, hbH⟩⟩
    have hdirH := dir_eq_span_pair (li_pair hS_lin hu hv huv) hta htb haH hbH hdim
    have htin : ∀ {ℓ : lineFamily S k r} {w : Fin 3 → ℤ},
        w ∈ S → IsLineType ℓ.1 w → ℓ.1 ≤ H.1 → w = uH H ∨ w = vH H := fun {ℓ w} hwS htw hℓH ↦ by
      by_contra hnot; push Not at hnot
      rcases Submodule.mem_span_pair.mp (hdirH ▸ mem_dir_le htw hℓH) with ⟨a, b, hab⟩
      simpa using (Fintype.linearIndependent_iff.mp
        (li_triple hS_lin hu hv hwS huv hnot.1.symm hnot.2.symm) ![a, b, -1] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, neg_smul, one_smul]; rw [hab]; abel)) 2
    refine ⟨H, ?_⟩
    rcases htin hw₁ ht₁ le_sup_left with h1u | h1v <;>
      rcases htin hw₂ ht₂ le_sup_right with h2u | h2v
    · exact absurd (h1u.trans h2u.symm) hw12
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, le_sup_left, h1u ▸ ht₁⟩,
        mem_filter.mpr ⟨mem_univ _, le_sup_right, h2v ▸ ht₂⟩⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, le_sup_left, h1v ▸ ht₁⟩,
        mem_filter.mpr ⟨mem_univ _, le_sup_right, h2u ▸ ht₂⟩⟩
    · exact absurd (h1v.trans h2v.symm) hw12
  let C : (planeFamily S k r → Bool) → Finset (lineFamily S k r) := fun f ↦ univ.filter fun ℓ ↦
    ∀ H : planeFamily S k r, (ℓ ∈ X H ∨ ℓ ∈ Y H) → if f H then ℓ ∈ Y H else ℓ ∈ X H
  have hC_indep : ∀ f, G.IsIndepSet (C f : Set (lineFamily S k r)) := by
    intro f ℓ₁ h₁ ℓ₂ h₂ _ hadj; rw [mem_coe, mem_filter] at h₁ h₂
    rcases hEdge ℓ₁ ℓ₂ hadj with ⟨H, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> cases hfH : f H
    · exact disjoint_left.mp (hXY_disj H) (by simpa [hfH] using h₂.2 H (Or.inr h2)) h2
    · exact disjoint_left.mp (hXY_disj H) h1 (by simpa [hfH] using h₁.2 H (Or.inl h1))
    · exact disjoint_left.mp (hXY_disj H) (by simpa [hfH] using h₁.2 H (Or.inr h1)) h1
    · exact disjoint_left.mp (hXY_disj H) h2 (by simpa [hfH] using h₂.2 H (Or.inl h2))
  exact (card_le_card (s := maxIndepSets G) (t := univ.image C) fun I hI ↦ by
    rw [mem_maxIndepSets_iff, SimpleGraph.isMaximalIndepSet_iff] at hI
    let f : planeFamily S k r → Bool := fun H ↦ decide (∃ ℓ ∈ I, ℓ ∈ Y H)
    have hIC : I ⊆ C f := fun ℓ hℓI ↦ mem_filter.mpr ⟨mem_univ _, fun H hXY ↦ by
      cases hfH : f H
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hXY.resolve_right fun hY ↦ of_decide_eq_false hfH ⟨ℓ, hℓI, hY⟩
      · simp only [↓reduceIte]; obtain ⟨ℓ', hℓ'I, hℓ'Y⟩ := of_decide_eq_true hfH
        exact hXY.resolve_left fun hX ↦
          have hadj := hXY_adj H ℓ hX ℓ' hℓ'Y; hI.1 hℓI hℓ'I hadj.ne hadj⟩
    exact mem_image.mpr ⟨f, mem_univ f,
      Subset.antisymm (fun ℓ hℓ ↦ hI.2 _ (hC_indep f) hIC hℓ) hIC⟩).trans
    (card_image_le.trans_eq (by simp))

/-- **Lemma `lemma:independent`**: exponential upper bound on maximal independent sets. -/
theorem card_maxIndepSets_lineIntersectionGraph_le {S : Finset (Fin 3 → ℤ)}
    {N k r : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hS_bounds : ∀ w ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ w i ∧ w i ≤ (N : ℤ))
    (hS_indiv : ∀ w ∈ S, IsIndivisibleVec w)
    (hS_lin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (w : T) (i : Fin 3) ↦ ((w : Fin 3 → ℤ) i : ℝ))) :
    ((maxIndepSets (lineIntersectionGraph (lineFamily S k r))).card : ℝ) ≤
      (2 : ℝ) ^ ((64 / ε ^ 2) * (S.card : ℝ) ^ 2 * (k : ℝ) ^ 3 / (r : ℝ) ^ 2) := by
  classical
  let M : ℝ := (64 / ε ^ 2) * (k : ℝ) ^ 3 / (r : ℝ) ^ 2
  have hoff : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    exact_mod_cast ((card_le_card (s := S.offDiag) (t := S ×ˢ S) fun ⟨_, _⟩ h ↦
      mem_product.mpr ⟨(mem_offDiag.mp h).1, (mem_offDiag.mp h).2.1⟩)).trans_eq (by simp [sq])
  have hsum : ∑ uv ∈ S.offDiag, ((planeFamilyUV S k r uv.1 uv.2).card : ℝ) ≤
      (S.offDiag.card : ℝ) * M := by
    simpa using sum_le_sum (g := fun _ ↦ M) fun uv huv ↦
      let ⟨hu, hv, hne⟩ := mem_offDiag.mp huv
      card_planeFamilyUV_le hN hr hε0 hε1 hS_bounds hS_indiv hS_lin hu hv hne
  refine (by simpa [Real.rpow_natCast] using (by exact_mod_cast
      card_maxIndepSets_lineIntersectionGraph_le_two_pow k r hS_lin :
        ((maxIndepSets (lineIntersectionGraph (lineFamily S k r))).card : ℝ) ≤
          ((2 ^ (planeFamily S k r).card : ℕ) : ℝ)) :
    ((maxIndepSets (lineIntersectionGraph (lineFamily S k r))).card : ℝ) ≤
      (2 : ℝ) ^ ((planeFamily S k r).card : ℝ)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact ((by unfold planeFamily; exact_mod_cast card_biUnion_le :
      ((planeFamily S k r).card : ℝ) ≤
        ∑ uv ∈ S.offDiag, ((planeFamilyUV S k r uv.1 uv.2).card : ℝ)).trans hsum).trans
    ((mul_le_mul_of_nonneg_right hoff (by positivity)).trans_eq (by dsimp [M]; ring))

end Papers.arxiv_2301_10129
