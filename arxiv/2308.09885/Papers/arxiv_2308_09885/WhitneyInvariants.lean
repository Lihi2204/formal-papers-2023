module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.Defs

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Characteristic Polynomial Deletion–Restriction and Whitney Polynomial Identities

Formalization of affine equivalence invariance, deletion–restriction for `charPolyAffine`,
alternating sign properties of characteristic polynomial coefficients, and the Whitney polynomial
expansions and doubly-indexed Whitney identities (Section 2.1, `\eqref{Whitney-Polynomial}`–
`\eqref{Whitney-Polynomial-I}`) from `Extension-Affine.tex`
(`arXiv:2308.09885`).

## Main declarations

- **Affine equivalence & deletion–restriction for `charPolyAffine`**:
  `charPolyAffine_of_affineEquiv`, `charPolyExt_of_affineEquiv_set`, `flatOfHyperplane`,
  `charPolyAffine_eq_sub_restrict`, `charPolyAffine_eq_castSucc_of_degenerate`.
- **Whitney polynomial identities**:
  `neg_one_pow_mul_coeff_charPolyAffine`, `neg_one_pow_mul_coeff_charPolyExt`,
  `whitneyFirstUnsigned_eq_whitneyCoeff_top`,
  `whitneyCoeff_eq_neg_one_pow_mul_whitneyDoublyIndexed`,
  `whitneyPoly_eq_sum_charPolyExt`, `whitneyPoly_eq_sum_whitneyCoeff`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, Section 2.1
lines 276–299). Errata: none in these sections.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset LinearAlgebra.Projectivization
open HyperplaneArrangement Module
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective)

/-! ### 1. Affine equivalence invariance and characteristic polynomial deletion–restriction -/

section AffineEquivAndDelRes

variable {F V W ι ι' : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

private lemma mu_congr_orderIso' {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

/-- Any affine hyperplane `(f, c)` with `f ≠ 0` over a field `F` is nonempty. -/
theorem nonempty_affineHyperplaneSet_of_ne_zero {f : V →ₗ[F] F} (hf : f ≠ 0) (c : F) :
    (affineHyperplaneSet (f, c)).Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  exact ⟨(c / f v) • v, by simp [mem_affineHyperplaneSet_iff, map_smul, div_mul_cancel₀ _ hv]⟩

lemma not_hasAmbientHyperplane_arrRestrict [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) :
    ¬ hasAmbientHyperplane (arrRestrict A X) := by
  rw [hasAmbientHyperplane_def]; rintro ⟨k, hk0⟩
  apply k.2; intro x hxX
  obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hxX
  rw [← mem_affineHyperplaneSet_arrRestrict, mem_affineHyperplaneSet_iff, hk0]
  rfl

lemma mem_dirSubspace_iff [Fintype ι] {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A)
    {v : V} : v ∈ dirSubspace X ↔ basePoint X + v ∈ X.set := by
  refine ⟨fun hv ↦ (mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨⟨v, hv⟩, rfl⟩, fun hx ↦ ?_⟩
  obtain ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hx
  have hweq : w.1 = v := add_left_cancel hw
  exact hweq ▸ w.2

lemma finrank_dirSubspace_eq [Fintype ι]
    {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) :
    finrank F (dirSubspace X) = affineFlatDim X := by
  classical
  have _ : Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)} := Subtype.fintype _
  have hbot : (affineFlatRestrictOrderIso A X (⊥ : AffineFlat (arrRestrict A X))).1 = X :=
    AffineFlat.ext (by
      rw [set_affineFlatRestrictOrderIso, AffineFlat.set_bot]
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and]
      exact (mem_affineFlat_set_iff_add_dirSubspace X).symm)
  have hdim := affineFlatDim_affineFlatRestrictOrderIso A X (⊥ : AffineFlat (arrRestrict A X))
  rw [hbot, affineFlatDim_def ⊥, AffineFlat.set_bot] at hdim
  have htop : vectorSpan F (Set.univ : Set ↥(dirSubspace X)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    simpa [vsub_eq_sub] using
      vsub_mem_vectorSpan F (Set.mem_univ v) (Set.mem_univ (0 : ↥(dirSubspace X)))
  rw [htop, finrank_top] at hdim
  exact hdim.symm

private lemma coneForm_arrRestrict_eq_zero_iff [Fintype ι] {A : ι → (V →ₗ[F] F) × F}
    {X : AffineFlat A} {k : {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}}
    (hk : (arrRestrict A X k).1 ≠ 0) (v : ↥(dirSubspace X)) (z : F) :
    coneForm (arrRestrict A X k) (v, z) = 0 ↔
      coneForm (A k.1) (z • basePoint X + v.1, z) = 0 := by
  obtain ⟨v₀, hv₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero hk (arrRestrict A X k).2
  have hv₀' : (arrRestrict A X k).1 v₀ = (arrRestrict A X k).2 :=
    mem_affineHyperplaneSet_iff.mp hv₀
  have hy₀ : (A k.1).1 (basePoint X + v₀.1) = (A k.1).2 :=
    mem_affineHyperplaneSet_iff.mp (mem_affineHyperplaneSet_arrRestrict.mp hv₀)
  by_cases hz : z = 0
  · subst hz
    simp only [coneForm_apply, mul_zero, sub_zero, zero_smul, zero_add]
    have h1 : (arrRestrict A X k).1 v = 0 ↔
        v₀ + v ∈ affineHyperplaneSet (arrRestrict A X k) := by
      rw [mem_affineHyperplaneSet_iff, map_add, hv₀']
      exact ⟨fun h ↦ by rw [h, add_zero], fun h ↦ add_left_cancel (h.trans (add_zero _).symm)⟩
    rw [h1, mem_affineHyperplaneSet_arrRestrict, mem_affineHyperplaneSet_iff]
    simp only [Submodule.coe_add, ← add_assoc, map_add, hy₀]
    exact ⟨fun h ↦ add_left_cancel (h.trans (add_zero _).symm), fun h ↦ by rw [h, add_zero]⟩
  · simp only [coneForm_apply, sub_eq_zero, map_add, map_smul, smul_eq_mul]
    have h1 : (arrRestrict A X k).1 v = (arrRestrict A X k).2 * z ↔
        z⁻¹ • v ∈ affineHyperplaneSet (arrRestrict A X k) := by
      rw [mem_affineHyperplaneSet_iff, map_smul, smul_eq_mul]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h, mul_comm _ z, inv_mul_cancel_left₀ hz]
      · have h' := congrArg (z * ·) h
        rw [mul_inv_cancel_left₀ hz] at h'
        rw [h', mul_comm]
    rw [h1, mem_affineHyperplaneSet_arrRestrict, mem_affineHyperplaneSet_iff]
    simp only [Submodule.coe_smul, map_add, map_smul, smul_eq_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (z * ·) h
      rw [mul_add, mul_inv_cancel_left₀ hz] at h'
      linear_combination h'
    · have h' := congrArg (z⁻¹ * ·) h
      rw [mul_add, inv_mul_cancel_left₀ hz, mul_comm (A k.1).2 z, inv_mul_cancel_left₀ hz] at h'
      exact h'

/-- Transporting an affine arrangement along an affine equivalence `w ↦ v₀ + e w` and index
bijection `σ : ι' ≃ ι` preserves `hasAmbientHyperplane`. -/
theorem hasAmbientHyperplane_iff_of_affineEquiv_set
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j))) :
    hasAmbientHyperplane B ↔ hasAmbientHyperplane A := by
  rw [hasAmbientHyperplane_def, hasAmbientHyperplane_def]
  constructor
  · rintro ⟨j, hj⟩
    have hlin0 : (A (σ j)).1 = 0 := (hAB_zero j).mp (congrArg Prod.fst hj)
    have hmem0 : (0 : W) ∈ affineHyperplaneSet (B j) := by
      rw [mem_affineHyperplaneSet_iff, hj]; rfl
    have hmemV := (hAB_set j 0).mp hmem0
    rw [mem_affineHyperplaneSet_iff, hlin0, LinearMap.zero_apply] at hmemV
    exact ⟨σ j, Prod.ext hlin0 hmemV.symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨σ.symm i, ?_⟩
    have hlin0 : (B (σ.symm i)).1 = 0 :=
      (hAB_zero (σ.symm i)).mpr (by rw [σ.apply_symm_apply, hi]; rfl)
    have hmemV : v₀ + e 0 ∈ affineHyperplaneSet (A (σ (σ.symm i))) := by
      rw [σ.apply_symm_apply, hi, mem_affineHyperplaneSet_iff]; rfl
    have hmem0 := (hAB_set (σ.symm i) 0).mpr hmemV
    rw [mem_affineHyperplaneSet_iff, hlin0, LinearMap.zero_apply] at hmem0
    exact Prod.ext hlin0 hmem0.symm

/-- Order isomorphism `AffineFlat B ≃o AffineFlat A` induced by an affine equivalence `w ↦ v₀ + e w`
identifying hyperplane sets. -/
noncomputable def affineFlatOrderIsoOfAffineEquiv [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j))) :
    AffineFlat B ≃o AffineFlat A where
  toFun Y := by
    classical
    refine ⟨OrderDual.toDual ((fun w : W ↦ v₀ + e w) '' Y.set), ?_⟩
    obtain ⟨⟨w₀, hw₀⟩, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
    refine mem_affineFlatFinset_iff.mpr
      ⟨⟨v₀ + e w₀, ⟨w₀, hw₀, rfl⟩⟩, S.image σ, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact fun h0 ↦ hS j hj ((hAB_zero j).mpr h0)
    · ext x; constructor
      · intro hx
        let w : W := e.symm (x - v₀)
        have hwx : v₀ + e w = x := by simp [w]
        refine ⟨w, ?_, hwx⟩
        rw [AffineFlat.set_def, ← hSY]; refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
        have hmem := Set.mem_iInter₂.mp hx (σ j) (Finset.mem_image_of_mem _ hj)
        exact (hAB_set j w).mpr (hwx.symm ▸ hmem)
      · rintro ⟨w, hwY, rfl⟩
        rw [AffineFlat.set_def, ← hSY] at hwY
        refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (hAB_set j w).mp (Set.mem_iInter₂.mp hwY j hj)
  invFun X := by
    classical
    refine ⟨OrderDual.toDual ((fun x : V ↦ e.symm (x - v₀)) '' X.set), ?_⟩
    obtain ⟨⟨x₀, hx₀⟩, T, hT, hTX⟩ := mem_affineFlatFinset_iff.mp X.2
    refine mem_affineFlatFinset_iff.mpr
      ⟨⟨e.symm (x₀ - v₀), ⟨x₀, hx₀, rfl⟩⟩, T.image σ.symm, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      intro h0
      apply hT i hi
      have h1 := (hAB_zero (σ.symm i)).mp h0
      rwa [σ.apply_symm_apply] at h1
    · ext w; constructor
      · intro hw
        refine ⟨v₀ + e w, ?_, by simp⟩
        rw [AffineFlat.set_def, ← hTX]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        have hmem := (hAB_set (σ.symm i) w).mp
          (Set.mem_iInter₂.mp hw (σ.symm i) (Finset.mem_image_of_mem _ hi))
        rwa [σ.apply_symm_apply] at hmem
      · rintro ⟨x, hxX, rfl⟩
        rw [AffineFlat.set_def, ← hTX] at hxX
        refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hmem : v₀ + e (e.symm (x - v₀)) ∈ affineHyperplaneSet (A (σ (σ.symm i))) := by
          rw [σ.apply_symm_apply, e.apply_symm_apply, add_sub_cancel]
          exact Set.mem_iInter₂.mp hxX i hi
        exact (hAB_set (σ.symm i) _).mpr hmem
  left_inv Y := AffineFlat.ext (by
    ext w
    change (∃ x ∈ (fun u : W ↦ v₀ + e u) '' Y.set, e.symm (x - v₀) = w) ↔ w ∈ Y.set
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
      have : u = w := by simpa using h
      exact this ▸ hu, fun hw ↦ ⟨v₀ + e w, ⟨w, hw, rfl⟩, by simp⟩⟩)
  right_inv X := AffineFlat.ext (by
    ext x
    change (∃ w ∈ (fun y : V ↦ e.symm (y - v₀)) '' X.set, v₀ + e w = x) ↔ x ∈ X.set
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by
      have hyx : y = x := by simpa using h
      exact hyx ▸ hy, fun hx ↦ ⟨e.symm (x - v₀), ⟨x, hx, rfl⟩, by simp⟩⟩)
  map_rel_iff' := fun {Y₁ Y₂} ↦ by
    change ((fun w : W ↦ v₀ + e w) '' Y₂.set) ⊆
      ((fun w : W ↦ v₀ + e w) '' Y₁.set) ↔ Y₂.set ⊆ Y₁.set
    refine ⟨fun h w hw ↦ ?_, fun h ↦ Set.image_mono h⟩
    obtain ⟨u, hu, heq⟩ := h ⟨w, hw, rfl⟩
    have : u = w := e.injective (add_left_cancel heq)
    exact this ▸ hu

theorem affineFlatDim_affineFlatOrderIsoOfAffineEquiv [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j)))
    (Y : AffineFlat B) :
    affineFlatDim (affineFlatOrderIsoOfAffineEquiv e σ v₀ hAB_zero hAB_set Y) =
      affineFlatDim Y := by
  rw [affineFlatDim_def, affineFlatDim_def]
  change finrank F (vectorSpan F ((fun w : W ↦ v₀ + e w) '' Y.set)) = finrank F (vectorSpan F Y.set)
  have hmap : (vectorSpan F Y.set).map e.toLinearMap =
      vectorSpan F ((fun w : W ↦ v₀ + e w) '' Y.set) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change e (u - v) ∈ vectorSpan F ((fun w : W ↦ v₀ + e w) '' Y.set)
      rw [map_sub, show e u - e v = (v₀ + e u) - (v₀ + e v) by abel]
      exact vsub_mem_vectorSpan F (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      change (v₀ + e u) - (v₀ + e v) ∈ (vectorSpan F Y.set).map e.toLinearMap
      rw [show (v₀ + e u) - (v₀ + e v) = e (u - v) by rw [map_sub]; abel]
      exact Submodule.mem_map_of_mem
        (Submodule.subset_span (R := F) (M := W) ⟨u, hu, v, hv, rfl⟩)
  have hfin := (e.submoduleMap (vectorSpan F Y.set)).finrank_eq
  rw [hmap] at hfin; exact hfin.symm

/-- `charPolyAffine` is invariant under affine equivalence `w ↦ v₀ + e w`. -/
theorem charPolyAffine_of_affineEquiv_set [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j))) :
    charPolyAffine B = charPolyAffine A := by
  classical
  let iso := affineFlatOrderIsoOfAffineEquiv e σ v₀ hAB_zero hAB_set
  rw [charPolyAffine_def, charPolyAffine_def]
  refine Fintype.sum_equiv iso.toEquiv
    (fun Y ↦ Polynomial.C (affineMobius B ⊥ Y) * Polynomial.X ^ affineFlatDim Y)
    (fun X ↦ Polynomial.C (affineMobius A ⊥ X) * Polynomial.X ^ affineFlatDim X)
    fun Y ↦ ?_
  dsimp only [OrderIso.coe_toEquiv]
  have hbot : iso ⊥ = ⊥ := map_bot iso
  have hmu : affineMobius A ⊥ (iso Y) = affineMobius B ⊥ Y := by
    rw [← hbot, affineMobius_def, affineMobius_def]
    exact mu_congr_orderIso' iso ⊥ Y
  have hdim : affineFlatDim (iso Y) = affineFlatDim Y :=
    affineFlatDim_affineFlatOrderIsoOfAffineEquiv e σ v₀ hAB_zero hAB_set Y
  rw [hmu, hdim]

/-- `charPolyAffine` is invariant under explicit affine pullback `B j = (A (σ j) ∘ e, ...)`. -/
theorem charPolyAffine_of_affineEquiv [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB : ∀ j : ι', B j = ((A (σ j)).1.comp e.toLinearMap, (A (σ j)).2 - (A (σ j)).1 v₀)) :
    charPolyAffine B = charPolyAffine A :=
  charPolyAffine_of_affineEquiv_set e σ v₀
    (fun j ↦ ⟨fun h0 ↦ LinearMap.ext fun v ↦ by
        have h' := LinearMap.congr_fun (congrArg Prod.fst (hAB j)) (e.symm v)
        rw [h0] at h'; simpa using h'.symm,
      fun h0 ↦ by rw [hAB j, h0]; ext; simp⟩)
    (fun j w ↦ by
      rw [hAB j, mem_affineHyperplaneSet_iff, mem_affineHyperplaneSet_iff, map_add]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩)

/-- `charPolyExt` and `whitneyFirstUnsigned` are invariant under affine equivalence. -/
theorem charPolyExt_of_affineEquiv_set [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j))) :
    charPolyExt B = charPolyExt A := by
  by_cases hB : hasAmbientHyperplane B
  · have hA := (hasAmbientHyperplane_iff_of_affineEquiv_set e σ v₀ hAB_zero hAB_set).mp hB
    rw [charPolyExt_of_hasAmbientHyperplane hB, charPolyExt_of_hasAmbientHyperplane hA]
  · have hA := mt (hasAmbientHyperplane_iff_of_affineEquiv_set e σ v₀ hAB_zero hAB_set).mpr hB
    rw [charPolyExt_of_not_hasAmbientHyperplane hB, charPolyExt_of_not_hasAmbientHyperplane hA,
      charPolyAffine_of_affineEquiv_set e σ v₀ hAB_zero hAB_set]

theorem whitneyFirstUnsigned_of_affineEquiv_set [Fintype ι] [Fintype ι']
    {B : ι' → (W →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    (e : W ≃ₗ[F] V) (σ : ι' ≃ ι) (v₀ : V)
    (hAB_zero : ∀ j : ι', (B j).1 = 0 ↔ (A (σ j)).1 = 0)
    (hAB_set : ∀ (j : ι') (w : W),
      w ∈ affineHyperplaneSet (B j) ↔ v₀ + e w ∈ affineHyperplaneSet (A (σ j)))
    (k : ℕ) :
    whitneyFirstUnsigned B k = whitneyFirstUnsigned A k := by
  rw [whitneyFirstUnsigned_def, whitneyFirstUnsigned_def,
    charPolyExt_of_affineEquiv_set e σ v₀ hAB_zero hAB_set, e.finrank_eq]

/-- Restricting `A` to `⊥ : AffineFlat A` when `¬ hasAmbientHyperplane A` preserves
`whitneyFirstUnsigned`. -/
theorem whitneyFirstUnsigned_arrRestrict_bot [Fintype ι]
    {A : ι → (V →ₗ[F] F) × F} (hA : ¬ hasAmbientHyperplane A) (j : ℕ) :
    let _ : Fintype {i : ι // ¬ (⊥ : AffineFlat A).set ⊆ affineHyperplaneSet (A i)} :=
      by classical exact Subtype.fintype _
    whitneyFirstUnsigned (arrRestrict A (⊥ : AffineFlat A)) j = whitneyFirstUnsigned A j := by
  classical
  have hall : ∀ i : ι, ¬ (⊥ : AffineFlat A).set ⊆ affineHyperplaneSet (A i) := by
    intro i hsub
    have h0 : (0 : V) ∈ affineHyperplaneSet (A i) := hsub (Set.mem_univ 0)
    rw [mem_affineHyperplaneSet_iff, map_zero] at h0
    have hlin0 : (A i).1 = 0 := LinearMap.ext fun v ↦ by
      have hv : v ∈ affineHyperplaneSet (A i) := hsub (Set.mem_univ v)
      rw [mem_affineHyperplaneSet_iff, h0.symm] at hv
      exact hv
    exact hA ((hasAmbientHyperplane_def A).mpr ⟨i, Prod.ext hlin0 h0.symm⟩)
  have hdir : dirSubspace (⊥ : AffineFlat A) = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [mem_dirSubspace_iff, AffineFlat.set_bot]; trivial
  let e : ↥(dirSubspace (⊥ : AffineFlat A)) ≃ₗ[F] V :=
    (LinearEquiv.ofEq _ _ hdir).trans Submodule.topEquiv
  let σ : {i : ι // ¬ (⊥ : AffineFlat A).set ⊆ affineHyperplaneSet (A i)} ≃ ι :=
    Equiv.subtypeUnivEquiv hall
  refine whitneyFirstUnsigned_of_affineEquiv_set e σ (basePoint (⊥ : AffineFlat A))
    (fun k ↦ ?_) (fun k w ↦ mem_affineHyperplaneSet_arrRestrict) j
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h2 : (arrRestrict A (⊥ : AffineFlat A) k).2 ≠ 0 := fun h2 ↦
      not_hasAmbientHyperplane_arrRestrict A (⊥ : AffineFlat A)
        ((hasAmbientHyperplane_def _).mpr ⟨k, Prod.ext h0 h2⟩)
    by_contra hne
    obtain ⟨y, hy⟩ := nonempty_affineHyperplaneSet_of_ne_zero hne (A k.1).2
    obtain ⟨w₀, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace (⊥ : AffineFlat A)).mp
      (show y ∈ (⊥ : AffineFlat A).set from trivial)
    have hm₀ := (mem_affineHyperplaneSet_arrRestrict
      (A := A) (X := (⊥ : AffineFlat A)) (i := k) (v := w₀)).mpr hy
    rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply] at hm₀
    exact h2 hm₀.symm
  · have h0' : (A k.1).1 = 0 := h0
    have h2 : (A k.1).2 ≠ 0 := fun h2 ↦
      hA ((hasAmbientHyperplane_def A).mpr ⟨k.1, Prod.ext h0' h2⟩)
    by_contra hne
    obtain ⟨w₀, hw₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero hne
      (arrRestrict A (⊥ : AffineFlat A) k).2
    have hy := mem_affineHyperplaneSet_iff.mp (mem_affineHyperplaneSet_arrRestrict.mp hw₀)
    rw [h0', LinearMap.zero_apply] at hy
    exact h2 hy.symm

/-- Construct the hyperplane flat `H_i ∈ AffineFlat A` when `(A i).1 ≠ 0`. -/
@[expose] noncomputable def flatOfHyperplane [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (i : ι)
    (hi : (A i).1 ≠ 0) : AffineFlat A :=
  ⟨OrderDual.toDual (affineHyperplaneSet (A i)),
    mem_affineFlatFinset_iff.mpr ⟨nonempty_affineHyperplaneSet_of_ne_zero hi (A i).2,
      {i}, fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hi, by simp⟩⟩

@[simp, grind =]
theorem set_flatOfHyperplane [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (i : ι) (hi : (A i).1 ≠ 0) :
    (flatOfHyperplane A i hi).set = affineHyperplaneSet (A i) := rfl

lemma dirSubspace_flatOfHyperplane [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (i : ι)
    (hi : (A i).1 ≠ 0) :
    dirSubspace (flatOfHyperplane A i hi) = LinearMap.ker (A i).1 := by
  ext v
  rw [mem_dirSubspace_iff, set_flatOfHyperplane, mem_affineHyperplaneSet_iff, LinearMap.mem_ker,
    map_add]
  have hb : (A i).1 (basePoint (flatOfHyperplane A i hi)) = (A i).2 :=
    mem_affineHyperplaneSet_iff.mp (basePoint_mem (flatOfHyperplane A i hi))
  rw [hb]
  exact ⟨fun h ↦ add_left_cancel (h.trans (add_zero _).symm), fun h ↦ by rw [h, add_zero]⟩

lemma finrank_dirSubspace_flatOfHyperplane [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) (i : ι) (hi : (A i).1 ≠ 0) :
    finrank F (dirSubspace (flatOfHyperplane A i hi)) + 1 = finrank F V := by
  rw [dirSubspace_flatOfHyperplane]
  obtain ⟨v, hv⟩ : ∃ v : V, (A i).1 v ≠ 0 := by
    by_contra h; push Not at h; exact hi (LinearMap.ext h)
  have htop : LinearMap.range (A i).1 = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦ ⟨(c / (A i).1 v) • v, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (A i).1
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma mk_coneForm_eq_iff {h₁ h₂ : (V →ₗ[F] F) × F} (hh₁ : h₁.1 ≠ 0) (hh₂ : h₂.1 ≠ 0) :
    Projectivization.mk F (coneForm h₁) (coneForm_ne_zero hh₁) =
      Projectivization.mk F (coneForm h₂) (coneForm_ne_zero hh₂) ↔
      affineHyperplaneSet h₁ = affineHyperplaneSet h₂ := by
  constructor
  · intro heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
    have hc0 : c ≠ 0 := fun h0 ↦ coneForm_ne_zero hh₁ (by rw [← hc, h0, zero_smul])
    ext v; simp only [mem_affineHyperplaneSet_iff]
    have hv := LinearMap.congr_fun hc (v, 1)
    simp only [LinearMap.smul_apply, coneForm_apply, mul_one, smul_eq_mul] at hv
    exact ⟨fun h ↦ by
      have : c * (h₂.1 v - h₂.2) = 0 := by rw [hv, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc0),
      fun h ↦ sub_eq_zero.mp (by rw [← hv, h, sub_self, mul_zero])⟩
  · intro heq
    obtain ⟨v₀, hv₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero hh₁ h₁.2
    have hv₀₂ : v₀ ∈ affineHyperplaneSet h₂ := heq ▸ hv₀
    have hker : LinearMap.ker h₁.1 = LinearMap.ker h₂.1 := by
      have h1 := vectorSpan_affineFlat_eq_iInf_ker (A := fun _ : Unit ↦ h₁) (S := {()})
        ⟨v₀, hv₀⟩ (by simp [Set.iInter_const])
      have h2 := vectorSpan_affineFlat_eq_iInf_ker (A := fun _ : Unit ↦ h₂) (S := {()})
        ⟨v₀, hv₀₂⟩ (by simp [Set.iInter_const])
      simp only [Finset.iInf_singleton] at h1 h2
      rw [← h1, heq, h2]
    obtain ⟨w, hw⟩ : ∃ w : V, h₂.1 w ≠ 0 := by
      by_contra h; push Not at h; exact hh₂ (LinearMap.ext h)
    let c : F := h₁.1 w / h₂.1 w
    have hc_lin : c • h₂.1 = h₁.1 := by
      ext v
      have hv_ker : v - (h₂.1 v / h₂.1 w) • w ∈ LinearMap.ker h₂.1 := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
      have hv_ker1 : v - (h₂.1 v / h₂.1 w) • w ∈ LinearMap.ker h₁.1 := hker ▸ hv_ker
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv_ker1
      simp only [LinearMap.smul_apply, smul_eq_mul, c]
      rw [hv_ker1]; ring
    have hc_const : c * h₂.2 = h₁.2 := by
      have h1 := mem_affineHyperplaneSet_iff.mp hv₀
      have h2 := mem_affineHyperplaneSet_iff.mp hv₀₂
      have hc0 := LinearMap.congr_fun hc_lin v₀
      simp only [LinearMap.smul_apply, smul_eq_mul] at hc0
      rw [← h1, ← h2, ← hc0]
    refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, LinearMap.ext fun p ↦ ?_⟩
    rcases p with ⟨v, z⟩
    have hc0 := LinearMap.congr_fun hc_lin v
    simp only [LinearMap.smul_apply, smul_eq_mul] at hc0
    simp only [LinearMap.smul_apply, coneForm_apply, smul_eq_mul]
    linear_combination hc0 - z * hc_const

/-- Linear equivalence identifying the restriction space `dirSubspace H_i × F` with the ambient
cone hyperplane `(coneForm (A i)).ker`. -/
private noncomputable def restrictConeEquiv [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (i₀ : ι) (hi₀ : (A i₀).1 ≠ 0) :
    (↥(dirSubspace (flatOfHyperplane A i₀ hi₀)) × F) ≃ₗ[F]
      ↥(hyperplane (Projectivization.mk F (coneForm (A i₀)) (coneForm_ne_zero hi₀))) :=
  let Hfl := flatOfHyperplane A i₀ hi₀
  let x₀ := basePoint Hfl
  have hx₀ : (A i₀).1 x₀ = (A i₀).2 := mem_affineHyperplaneSet_iff.mp (basePoint_mem Hfl)
  have hker : hyperplane (Projectivization.mk F (coneForm (A i₀)) (coneForm_ne_zero hi₀)) =
      LinearMap.ker (coneForm (A i₀)) := hyperplane_mk _
  { toFun := fun p ↦ ⟨(p.2 • x₀ + p.1.1, p.2), by
      rw [hker, LinearMap.mem_ker, coneForm_apply, map_add, map_smul, smul_eq_mul, hx₀]
      have hp : p.1.1 ∈ LinearMap.ker (A i₀).1 := by
        rw [← dirSubspace_flatOfHyperplane]; exact p.1.2
      rw [LinearMap.mem_ker.mp hp]; ring⟩
    invFun := fun q ↦ (⟨q.1.1 - q.1.2 • x₀, by
      rw [dirSubspace_flatOfHyperplane, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hx₀]
      have hq : q.1 ∈ LinearMap.ker (coneForm (A i₀)) := by rw [← hker]; exact q.2
      rw [LinearMap.mem_ker, coneForm_apply] at hq
      linear_combination hq⟩, q.1.2)
    map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [add_smul]; abel) rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [smul_add, smul_smul]) rfl)
    left_inv := fun _ ↦ Prod.ext (Subtype.ext (by simp)) rfl
    right_inv := fun _ ↦ Subtype.ext (Prod.ext (by simp) rfl) }

private lemma restrictConeEquiv_apply [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (i₀ : ι) (hi₀ : (A i₀).1 ≠ 0)
    (v : ↥(dirSubspace (flatOfHyperplane A i₀ hi₀))) (z : F) :
    (restrictConeEquiv A i₀ hi₀ (v, z)).1 =
      (z • basePoint (flatOfHyperplane A i₀ hi₀) + v.1, z) := rfl

private lemma restrictConeEquiv_symm_apply [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (i₀ : ι) (hi₀ : (A i₀).1 ≠ 0)
    (q : ↥(hyperplane (Projectivization.mk F (coneForm (A i₀)) (coneForm_ne_zero hi₀)))) :
    ((restrictConeEquiv A i₀ hi₀).symm q).1.1 =
      q.1.1 - q.1.2 • basePoint (flatOfHyperplane A i₀ hi₀) ∧
    ((restrictConeEquiv A i₀ hi₀).symm q).2 = q.1.2 := ⟨rfl, rfl⟩

private lemma mapCentral_restrictConeEquiv [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) (i₀ : ι) (hi₀ : (A i₀).1 ≠ 0)
    [Fintype {i : ι // ¬ (flatOfHyperplane A i₀ hi₀).set ⊆ affineHyperplaneSet (A i)}] :
    mapCentral (restrictConeEquiv A i₀ hi₀)
        (cone (arrRestrict A (flatOfHyperplane A i₀ hi₀))) =
      restrictCentral (cone A)
        (Projectivization.mk F (coneForm (A i₀)) (coneForm_ne_zero hi₀)) := by
  let Hfl := flatOfHyperplane A i₀ hi₀
  let H₀ := Projectivization.mk F (coneForm (A i₀)) (coneForm_ne_zero hi₀)
  let ψ := restrictConeEquiv A i₀ hi₀
  let x₀ := basePoint Hfl
  have hx₀ : (A i₀).1 x₀ = (A i₀).2 := mem_affineHyperplaneSet_iff.mp (basePoint_mem Hfl)
  ext K'; rw [mem_mapCentral_iff, mem_cone_iff, mem_restrictCentral_iff]
  constructor
  · rintro (heq | ⟨k, hk, heq⟩)
    · refine ⟨infHyperplane F V, infHyperplane_mem_cone A,
        (mk_coneForm_ne_infHyperplane hi₀).symm, hyperplane_injective ?_⟩
      have hheq := congrArg hyperplane heq
      rw [hyperplane_mapDual, hyperplane_infHyperplane] at hheq
      rw [hyperplane_restrictPoint, hyperplane_infHyperplane]
      refine Submodule.ext fun p ↦ ?_
      have hmem : p ∈ hyperplane K' ↔
          ψ.symm p ∈ LinearMap.ker (LinearMap.snd F ↥(dirSubspace Hfl) F) := by
        rw [← hheq, Submodule.mem_map]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨q, hq, hqe⟩ ↦ ψ.symm.injective hqe ▸ hq⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, LinearMap.snd_apply,
        hmem, LinearMap.mem_ker, LinearMap.snd_apply]
      rfl
    · have hk_lin : (A k.1).1 ≠ 0 := fun h0 ↦ by
        obtain ⟨v₁, hv₁⟩ := nonempty_affineHyperplaneSet_of_ne_zero hk (arrRestrict A Hfl k).2
        have hy₁ := mem_affineHyperplaneSet_iff.mp (mem_affineHyperplaneSet_arrRestrict.mp hv₁)
        rw [h0, LinearMap.zero_apply] at hy₁
        apply k.2; intro x _
        rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hy₁]
      have hne : Projectivization.mk F (coneForm (A k.1)) (coneForm_ne_zero hk_lin) ≠ H₀ :=
        fun h0 ↦ by
          have heq' := (mk_coneForm_eq_iff hk_lin hi₀).mp h0
          rw [← set_flatOfHyperplane A i₀ hi₀] at heq'
          exact k.2 heq'.symm.subset
      refine ⟨Projectivization.mk F (coneForm (A k.1)) (coneForm_ne_zero hk_lin),
        mem_cone_iff.mpr (Or.inr ⟨k.1, hk_lin, rfl⟩), hne, hyperplane_injective ?_⟩
      have hheq := congrArg hyperplane heq
      rw [hyperplane_mapDual, hyperplane_mk (coneForm_ne_zero hk)] at hheq
      rw [hyperplane_restrictPoint, hyperplane_mk (coneForm_ne_zero hk_lin)]
      refine Submodule.ext fun p ↦ ?_
      have hmem : p ∈ hyperplane K' ↔
          ψ.symm p ∈ LinearMap.ker (coneForm (arrRestrict A Hfl k)) := by
        rw [hheq, Submodule.mem_map]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨q, hq, hqe⟩ ↦ ψ.symm.injective hqe ▸ hq⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, hmem,
        LinearMap.mem_ker, coneForm_arrRestrict_eq_zero_iff hk]
      have hs1 := (restrictConeEquiv_symm_apply A i₀ hi₀ p).1
      have hs2 := (restrictConeEquiv_symm_apply A i₀ hi₀ p).2
      change coneForm (A k.1) p.1 = 0 ↔
        coneForm (A k.1) ((ψ.symm p).2 • x₀ + (ψ.symm p).1.1, (ψ.symm p).2) = 0
      rw [hs1, hs2, add_sub_cancel]
  · rintro ⟨H, hHA, hne, rfl⟩
    rcases mem_cone_iff.mp hHA with rfl | ⟨j, hj, rfl⟩
    · refine Or.inl (hyperplane_injective ?_)
      have h2 := hyperplane_mapDual ψ.symm
        (restrictPoint (mk_coneForm_ne_infHyperplane hi₀).symm)
      rw [hyperplane_restrictPoint, hyperplane_infHyperplane] at h2
      rw [h2, hyperplane_infHyperplane]
      refine Submodule.ext fun ⟨⟨v, hv⟩, z⟩ ↦ ?_
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_ker, LinearMap.snd_apply]
      refine ⟨fun ⟨q, hq0, hqe⟩ ↦ ?_, fun hz0 ↦ ?_⟩
      · have hsnd : ((restrictConeEquiv A i₀ hi₀).symm q).2 = z := congrArg Prod.snd hqe
        rw [(restrictConeEquiv_symm_apply A i₀ hi₀ q).2] at hsnd
        exact hsnd.symm.trans hq0
      · refine ⟨ψ (⟨v, hv⟩, z), ?_, ψ.symm_apply_apply _⟩
        rw [restrictConeEquiv_apply]; exact hz0
    · have hnot : ¬ Hfl.set ⊆ affineHyperplaneSet (A j) := by
        intro hsub
        apply hne ((mk_coneForm_eq_iff hj hi₀).mpr ?_)
        have hker_le : LinearMap.ker (A i₀).1 ≤ LinearMap.ker (A j).1 := by
          intro v hv
          have hvx : x₀ + v ∈ Hfl.set := by
            rw [set_flatOfHyperplane, mem_affineHyperplaneSet_iff, map_add, hx₀,
              LinearMap.mem_ker.mp hv, add_zero]
          have h1 := mem_affineHyperplaneSet_iff.mp (hsub (basePoint_mem Hfl))
          have h2 := mem_affineHyperplaneSet_iff.mp (hsub hvx)
          rw [map_add, h1] at h2
          exact LinearMap.mem_ker.mpr (add_left_cancel (h2.trans (add_zero _).symm))
        have hfin1 := finrank_dirSubspace_flatOfHyperplane A i₀ hi₀
        have hfin2 := finrank_dirSubspace_flatOfHyperplane A j hj
        rw [dirSubspace_flatOfHyperplane] at hfin1 hfin2
        have hkeq : LinearMap.ker (A i₀).1 = LinearMap.ker (A j).1 :=
          Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
        have hjx₀ : (A j).1 x₀ = (A j).2 :=
          mem_affineHyperplaneSet_iff.mp (hsub (basePoint_mem Hfl))
        ext v; simp only [mem_affineHyperplaneSet_iff]
        have hiff : v - x₀ ∈ LinearMap.ker (A j).1 ↔ v - x₀ ∈ LinearMap.ker (A i₀).1 := by
          rw [hkeq]
        rw [LinearMap.mem_ker, LinearMap.mem_ker, map_sub, map_sub, hjx₀, hx₀,
          sub_eq_zero, sub_eq_zero] at hiff
        exact hiff
      by_cases hj_rest : (arrRestrict A Hfl ⟨j, hnot⟩).1 = 0
      · refine Or.inl (hyperplane_injective ?_)
        have h2 := hyperplane_mapDual ψ.symm (restrictPoint hne)
        rw [hyperplane_restrictPoint, hyperplane_mk (coneForm_ne_zero hj)] at h2
        rw [h2, hyperplane_infHyperplane]
        have hker_le : LinearMap.ker (A i₀).1 ≤ LinearMap.ker (A j).1 := by
          intro v hv
          have hv' : v ∈ dirSubspace Hfl := by rwa [dirSubspace_flatOfHyperplane]
          have h1 : (arrRestrict A Hfl ⟨j, hnot⟩).1 ⟨v, hv'⟩ = 0 :=
            LinearMap.congr_fun hj_rest ⟨v, hv'⟩
          have h0 := mem_affineHyperplaneSet_arrRestrict
            (A := A) (X := Hfl) (i := ⟨j, hnot⟩) (v := ⟨v, hv'⟩)
          have h0' := mem_affineHyperplaneSet_arrRestrict
            (A := A) (X := Hfl) (i := ⟨j, hnot⟩) (v := 0)
          simp only [mem_affineHyperplaneSet_iff, h1, map_zero, Submodule.coe_zero, add_zero,
            map_add] at h0 h0'
          have hdiff : (A j).1 x₀ + (A j).1 v = (A j).1 x₀ := by
            by_cases h2z : (arrRestrict A Hfl ⟨j, hnot⟩).2 = 0
            · rw [h0.mp h2z.symm, h0'.mp h2z.symm]
            · by_contra hne_v
              exfalso
              have hv_ne : (A j).1 v ≠ 0 := fun hz ↦ hne_v (by rw [hz, add_zero])
              let c : F := ((A j).2 - (A j).1 x₀) / (A j).1 v
              have hc_mem : basePoint Hfl + (c • (⟨v, hv'⟩ : ↥(dirSubspace Hfl))).1 ∈
                  affineHyperplaneSet (A j) := by
                rw [mem_affineHyperplaneSet_iff, map_add, Submodule.coe_smul, map_smul,
                  smul_eq_mul, div_mul_cancel₀ _ hv_ne]
                ring
              have hc_rest := (mem_affineHyperplaneSet_arrRestrict
                (A := A) (X := Hfl) (i := ⟨j, hnot⟩) (v := c • ⟨v, hv'⟩)).mpr hc_mem
              rw [mem_affineHyperplaneSet_iff, hj_rest, LinearMap.zero_apply] at hc_rest
              exact h2z hc_rest.symm
          exact LinearMap.mem_ker.mpr (add_left_cancel (hdiff.trans (add_zero _).symm))
        have hjx₀_ne : (A j).1 x₀ ≠ (A j).2 := by
          intro heq; apply hnot; intro x hxH
          obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Hfl).mp hxH
          have hv0 : v.1 ∈ LinearMap.ker (A i₀).1 := by
            rw [← dirSubspace_flatOfHyperplane]; exact v.2
          rw [mem_affineHyperplaneSet_iff, map_add, heq, LinearMap.mem_ker.mp (hker_le hv0),
            add_zero]
        refine Submodule.ext fun ⟨⟨v, hv⟩, z⟩ ↦ ?_
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_ker, LinearMap.snd_apply]
        refine ⟨fun ⟨q, hker, hqe⟩ ↦ ?_, fun hz0 ↦ ?_⟩
        · have hfst : ((restrictConeEquiv A i₀ hi₀).symm q).1.1 = v :=
            congrArg (fun p ↦ p.1.1) hqe
          have hsnd : ((restrictConeEquiv A i₀ hi₀).symm q).2 = z :=
            congrArg Prod.snd hqe
          rw [(restrictConeEquiv_symm_apply A i₀ hi₀ q).1] at hfst
          rw [(restrictConeEquiv_symm_apply A i₀ hi₀ q).2] at hsnd
          have hv0 : v ∈ LinearMap.ker (A i₀).1 := by
            rw [← dirSubspace_flatOfHyperplane]; exact hv
          have hw_j : (A j).1 q.1.1 = z * (A j).1 x₀ := by
            have h0 := LinearMap.mem_ker.mp (hker_le (hfst.symm ▸ hv0))
            rw [map_sub, map_smul, smul_eq_mul, hsnd] at h0
            exact sub_eq_zero.mp h0
          rw [coneForm_apply, hw_j, hsnd] at hker
          have hfac : ((A j).1 x₀ - (A j).2) * z = 0 := by linear_combination hker
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hjx₀_ne)
        · subst hz0
          refine ⟨ψ (⟨v, hv⟩, 0), ?_, ψ.symm_apply_apply _⟩
          rw [restrictConeEquiv_apply, zero_smul, zero_add, coneForm_apply, mul_zero, sub_zero]
          have hv0 : v ∈ LinearMap.ker (A i₀).1 := by
            rw [← dirSubspace_flatOfHyperplane]; exact hv
          exact LinearMap.mem_ker.mp (hker_le hv0)
      · refine Or.inr ⟨⟨j, hnot⟩, hj_rest, hyperplane_injective ?_⟩
        have h2 := hyperplane_mapDual ψ.symm (restrictPoint hne)
        rw [hyperplane_restrictPoint, hyperplane_mk (coneForm_ne_zero hj)] at h2
        rw [h2, hyperplane_mk (coneForm_ne_zero hj_rest)]
        refine Submodule.ext fun ⟨⟨v, hv⟩, z⟩ ↦ ?_
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_ker]
        refine ⟨fun h ↦ ?_, fun ⟨q, hker, hqe⟩ ↦ ?_⟩
        · rw [coneForm_arrRestrict_eq_zero_iff hj_rest] at h
          refine ⟨ψ (⟨v, hv⟩, z), ?_, ψ.symm_apply_apply _⟩
          rw [restrictConeEquiv_apply]; exact h
        · have hfst : ((restrictConeEquiv A i₀ hi₀).symm q).1.1 = v :=
            congrArg (fun p ↦ p.1.1) hqe
          have hsnd : ((restrictConeEquiv A i₀ hi₀).symm q).2 = z :=
            congrArg Prod.snd hqe
          rw [(restrictConeEquiv_symm_apply A i₀ hi₀ q).1] at hfst
          rw [(restrictConeEquiv_symm_apply A i₀ hi₀ q).2] at hsnd
          rw [coneForm_arrRestrict_eq_zero_iff hj_rest]
          have hqeq : (z • x₀ + v, z) = q.1 := by
            ext
            · change z • x₀ + v = q.1.1
              rw [← hfst, ← hsnd]; abel
            · exact hsnd.symm
          rw [hqeq]; exact hker

/-- Deletion–restriction identity for `charPolyAffine` when appending a distinct nonzero hyperplane
`A (Fin.last m)`. -/
theorem charPolyAffine_eq_sub_restrict [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (h_lin : (A (Fin.last m)).1 ≠ 0)
    (h_uniq : ∀ i : Fin m,
      affineHyperplaneSet (A i.castSucc) ≠ affineHyperplaneSet (A (Fin.last m)))
    [Fintype {i : Fin (m + 1) //
      ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A i)}] :
    charPolyAffine A =
      charPolyAffine (A ∘ Fin.castSucc) -
        charPolyAffine (arrRestrict A (flatOfHyperplane A (Fin.last m) h_lin)) := by
  classical
  let Hfl := flatOfHyperplane A (Fin.last m) h_lin
  let H₀ : ℙ F (Dual F (V × F)) :=
    Projectivization.mk F (coneForm (A (Fin.last m))) (coneForm_ne_zero h_lin)
  have hH₀_mem : H₀ ∈ cone A := mem_cone_iff.mpr (Or.inr ⟨Fin.last m, h_lin, rfl⟩)
  have hH₀_not_del : H₀ ∉ cone (A ∘ Fin.castSucc) := by
    rw [mem_cone_iff]; rintro (heq | ⟨i, hi, heq⟩)
    · exact mk_coneForm_ne_infHyperplane h_lin heq
    · exact h_uniq i ((mk_coneForm_eq_iff hi h_lin).mp heq)
  have herase : (cone A).erase H₀ = cone (A ∘ Fin.castSucc) := by
    ext H; simp only [Finset.mem_erase, mem_cone_iff, Function.comp_apply]
    constructor
    · rintro ⟨hne, rfl | ⟨j, hj, rfl⟩⟩
      · exact Or.inl rfl
      · cases j using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast i => exact Or.inr ⟨i, hj, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨fun h ↦ hH₀_not_del (h ▸ infHyperplane_mem_cone _), Or.inl rfl⟩
      · exact ⟨fun h ↦ hH₀_not_del (h ▸ mem_cone_iff.mpr (Or.inr ⟨i, hi, rfl⟩)),
          Or.inr ⟨i.castSucc, hi, rfl⟩⟩
  have hcone := charPolyCentral_cone A
  rw [charPolyCentral_eq_sub hH₀_mem, herase,
    ← mapCentral_restrictConeEquiv A (Fin.last m) h_lin, charPolyCentral_mapCentral,
    charPolyCentral_cone, charPolyCentral_cone, ← mul_sub] at hcone
  exact mul_left_cancel₀ (show (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 from fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this) hcone.symm

/-- If the last hyperplane has zero linear functional or coincides with an earlier hyperplane,
`charPolyAffine A = charPolyAffine (A ∘ Fin.castSucc)`. -/
theorem charPolyAffine_eq_castSucc_of_degenerate [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F)
    (hdeg : (A (Fin.last m)).1 = 0 ∨
      ∃ i : Fin m, affineHyperplaneSet (A i.castSucc) = affineHyperplaneSet (A (Fin.last m))) :
    charPolyAffine A = charPolyAffine (A ∘ Fin.castSucc) := by
  have hcone_eq : cone A = cone (A ∘ Fin.castSucc) := by
    ext H; simp only [mem_cone_iff, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · cases j using Fin.lastCases with
        | last =>
          rcases hdeg with h0 | ⟨i, hi_eq⟩
          · exact (hj h0).elim
          · have hi_lin : (A i.castSucc).1 ≠ 0 := fun h0 ↦ by
              obtain ⟨v₀, hv₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero hj (A (Fin.last m)).2
              rw [← hi_eq, mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply] at hv₀
              obtain ⟨w, hw⟩ : ∃ w : V, (A (Fin.last m)).1 w ≠ 0 := by
                by_contra h; push Not at h; exact hj (LinearMap.ext h)
              obtain ⟨v₁, hv₁⟩ := nonempty_affineHyperplaneSet_of_ne_zero hj (A (Fin.last m)).2
              have hv₂ : v₁ + w ∈ affineHyperplaneSet (A (Fin.last m)) := by
                rw [← hi_eq, mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply]; exact hv₀
              rw [mem_affineHyperplaneSet_iff, map_add,
                mem_affineHyperplaneSet_iff.mp hv₁] at hv₂
              exact hw (add_left_cancel (hv₂.trans (add_zero _).symm))
            exact Or.inr ⟨i, hi_lin, (mk_coneForm_eq_iff hi_lin hj).mpr hi_eq⟩
        | cast i => exact Or.inr ⟨i, hj, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i.castSucc, hi, rfl⟩
  have h1 := charPolyCentral_cone A
  rw [hcone_eq, charPolyCentral_cone] at h1
  exact mul_left_cancel₀ (show (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 from fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this) h1.symm

end AffineEquivAndDelRes

/-! ### 2. Whitney polynomial identities -/

section WhitneyPolynomialIdentities

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

lemma coeff_charPolyAffine_eq_zero_of_lt [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) {n : ℕ} (hn : finrank F V < n) :
    (charPolyAffine A).coeff n = 0 := by
  rw [charPolyAffine_def, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  have hle : affineFlatDim X ≤ finrank F V := by
    rw [affineFlatDim_def]; exact Submodule.finrank_le _
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hle) (not_le_of_gt hn)

private lemma neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
      (A : Fin m → (V →ₗ[F] F) × F) (k : ℕ),
      k ≤ finrank F V → 0 ≤ (-1 : ℤ) ^ k * (charPolyAffine A).coeff (finrank F V - k)
  | 0, V, _, _, _, A, k, hk => by
    rw [charPolyAffine_empty, Polynomial.coeff_X_pow]
    split_ifs with h
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · simp
  | m + 1, V, _, _, _, A, k, hk => by
    by_cases hdeg : (A (Fin.last m)).1 = 0 ∨
        ∃ i : Fin m, affineHyperplaneSet (A i.castSucc) = affineHyperplaneSet (A (Fin.last m))
    · rw [charPolyAffine_eq_castSucc_of_degenerate A hdeg]
      exact neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux m V (A ∘ Fin.castSucc) k hk
    · push Not at hdeg
      obtain ⟨h_lin, h_uniq⟩ := hdeg
      classical
      have _ : Fintype {i : Fin (m + 1) //
          ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A i)} :=
        Subtype.fintype _
      rw [charPolyAffine_eq_sub_restrict A h_lin h_uniq, Polynomial.coeff_sub, mul_sub]
      let Hfl := flatOfHyperplane A (Fin.last m) h_lin
      have hdim : finrank F (dirSubspace Hfl) + 1 = finrank F V :=
        finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
      cases k with
      | zero =>
        have h0 : (charPolyAffine (arrRestrict A Hfl)).coeff (finrank F V - 0) = 0 :=
          coeff_charPolyAffine_eq_zero_of_lt _ (by omega)
        rw [h0, mul_zero, sub_zero]
        exact neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux m V (A ∘ Fin.castSucc) 0 hk
      | succ k' =>
        have hsub : finrank F V - (k' + 1) = finrank F (dirSubspace Hfl) - k' := by omega
        have hlt :
            finrank F ↥(dirSubspace (flatOfHyperplane A (Fin.last m) h_lin)) < finrank F V := by
          dsimp only [Hfl] at hdim; omega
        have h1 := neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux m V
          (A ∘ Fin.castSucc) (k' + 1) hk
        have h2 := neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux _ (dirSubspace Hfl)
          (arrRestrict A Hfl ∘ (Fintype.equivFin _).symm) k' (by omega)
        have hcomp : charPolyAffine (arrRestrict A Hfl ∘ (Fintype.equivFin _).symm) =
            charPolyAffine (arrRestrict A Hfl) :=
          charPolyAffine_of_affineEquiv (LinearEquiv.refl F _) (Fintype.equivFin _).symm 0
            (fun j ↦ by simp)
        rw [hcomp, ← hsub] at h2
        have hpow : (-1 : ℤ) ^ (k' + 1) = -((-1 : ℤ) ^ k') := by
          rw [pow_succ', neg_one_mul]
        rw [hpow] at h1
        rw [hpow, neg_mul]
        linarith
termination_by m V _ _ _ _ _ _ => (finrank F V, m)
decreasing_by all_goals simp_wf; omega

/-- Alternating sign property of `charPolyAffine`: for `k ≤ finrank F V`,
`(-1)^k * [t^{d - k}] χ_aff(A, t) = |[t^{d - k}] χ_aff(A, t)| ≥ 0`. -/
theorem neg_one_pow_mul_coeff_charPolyAffine [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) {k : ℕ} (hk : k ≤ finrank F V) :
    (-1 : ℤ) ^ k * (charPolyAffine A).coeff (finrank F V - k) =
      (((charPolyAffine A).coeff (finrank F V - k)).natAbs : ℤ) := by
  have hcomp : charPolyAffine (A ∘ (Fintype.equivFin ι).symm) = charPolyAffine A :=
    charPolyAffine_of_affineEquiv (LinearEquiv.refl F V) (Fintype.equivFin ι).symm 0
      (fun _ ↦ by simp)
  have hnonneg : 0 ≤ (-1 : ℤ) ^ k * (charPolyAffine A).coeff (finrank F V - k) := by
    rw [← hcomp]
    exact neg_one_pow_mul_coeff_charPolyAffine_nonneg_aux (Fintype.card ι) V _ k hk
  have habs : ((-1 : ℤ) ^ k * (charPolyAffine A).coeff (finrank F V - k)).natAbs =
      ((charPolyAffine A).coeff (finrank F V - k)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  rw [← habs]
  exact (Int.natAbs_of_nonneg hnonneg).symm

/-- When `¬ hasAmbientHyperplane A` and `k ≤ finrank F V`,
`(-1)^k * [t^{d - k}] χ(A, t) = w_k^+(A)`. -/
theorem neg_one_pow_mul_coeff_charPolyExt [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} (hA : ¬ hasAmbientHyperplane A) {k : ℕ} (hk : k ≤ finrank F V) :
    (-1 : ℤ) ^ k * (charPolyExt A).coeff (finrank F V - k) = (whitneyFirstUnsigned A k : ℤ) := by
  rw [whitneyFirstUnsigned_def, charPolyExt_of_not_hasAmbientHyperplane hA]
  exact neg_one_pow_mul_coeff_charPolyAffine A hk

/-- `w_k^+(A) = c_{d, k}(A)`, and in particular `w_d^+(A) = c_{d, d}(A)`. -/
theorem whitneyFirstUnsigned_eq_whitneyCoeff_top [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) (k : ℕ) :
    whitneyFirstUnsigned A k = whitneyCoeff A (finrank F V) k := by
  classical
  rw [whitneyCoeff_def]
  split_ifs with hA
  · rw [whitneyFirstUnsigned_def, charPolyExt_of_hasAmbientHyperplane hA]; simp
  · have hfilt : (Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = finrank F V) =
        {⊥} := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hdim ↦ AffineFlat.ext ?_, fun hX ↦ ?_⟩
      · have htop : dirSubspace X = ⊤ := Submodule.eq_top_of_finrank_eq
          ((finrank_dirSubspace_eq X).trans hdim)
        ext x; simp only [AffineFlat.set_bot, Set.mem_univ, iff_true]
        rw [mem_affineFlat_set_iff_add_dirSubspace]
        exact ⟨⟨x - basePoint X, htop ▸ trivial⟩, add_sub_cancel _ _⟩
      · subst hX; rw [← finrank_dirSubspace_eq (⊥ : AffineFlat A)]
        have htop : dirSubspace (⊥ : AffineFlat A) = ⊤ := by
          rw [eq_top_iff]; intro v _
          rw [mem_dirSubspace_iff, AffineFlat.set_bot]; trivial
        rw [htop, finrank_top]
    have _ : Fintype {i : ι // ¬ (⊥ : AffineFlat A).set ⊆ affineHyperplaneSet (A i)} :=
      Subtype.fintype _
    rw [hfilt, Finset.sum_singleton]
    exact (whitneyFirstUnsigned_arrRestrict_bot hA k).symm

private lemma affineMobius_arrRestrict_eq [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Y : AffineFlat (arrRestrict A X)) :
    affineMobius (arrRestrict A X) ⊥ Y =
      affineMobius A X (affineFlatRestrictOrderIso A X Y).1 := by
  classical
  let iso := affineFlatRestrictOrderIso A X
  have hbot : iso ⊥ = ⟨X, Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext (AffineFlat.ext (by
    rw [set_affineFlatRestrictOrderIso, AffineFlat.set_bot]
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact (mem_affineFlat_set_iff_add_dirSubspace X).symm))
  rw [affineMobius_def, affineMobius_def, ← mu_congr_orderIso' iso ⊥ Y, hbot]
  exact IncidenceAlgebra.mu_subtype_Ici (⟨X, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici X) (iso Y)

private lemma coeff_charPolyExt_arrRestrict [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}] (m : ℕ)
    [DecidablePred fun Y : AffineFlat A ↦ X ≤ Y ∧ affineFlatDim Y = m] :
    (charPolyExt (arrRestrict A X)).coeff m =
      ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y ∧ affineFlatDim Y = m),
        affineMobius A X Y := by
  classical
  rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict A X),
    charPolyAffine_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  let iso := affineFlatRestrictOrderIso A X
  refine Finset.sum_bij (fun Y' _ ↦ (iso Y').1)
    (fun Y' hY' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso Y').2, by
      dsimp only [iso]; rw [affineFlatDim_affineFlatRestrictOrderIso]
      exact (Finset.mem_filter.mp hY').2.symm⟩)
    (fun _ _ _ _ heq ↦ iso.injective (Subtype.ext heq))
    (fun Y hY ↦ ⟨iso.symm ⟨Y, (Finset.mem_filter.mp hY).2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hdim := affineFlatDim_affineFlatRestrictOrderIso A X
          (iso.symm ⟨Y, (Finset.mem_filter.mp hY).2.1⟩)
        rw [iso.apply_symm_apply] at hdim
        exact (Finset.mem_filter.mp hY).2.2.symm.trans hdim⟩,
      congrArg Subtype.val (iso.apply_symm_apply _)⟩)
    (fun Y' _ ↦ affineMobius_arrRestrict_eq A X Y')

/-- Relation between `c_{ij}(A)` and doubly indexed Whitney numbers `w_{d-i, d+j-i}(A)`
(Section 2.1): `c_{ij}(A) = (-1)^j w_{d-i, d+j-i}(A)` for `0 ≤ j ≤ i ≤ d`. -/
theorem whitneyCoeff_eq_neg_one_pow_mul_whitneyDoublyIndexed [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} (hA : ¬ hasAmbientHyperplane A) {i j : ℕ}
    (hji : j ≤ i) (hid : i ≤ finrank F V) :
    (whitneyCoeff A i j : ℤ) =
      (-1 : ℤ) ^ j * whitneyDoublyIndexed A (finrank F V - i) (finrank F V + j - i) := by
  classical
  rw [whitneyCoeff_def, whitneyDoublyIndexed_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hA), Nat.cast_sum, Finset.mul_sum]
  have hX : ∀ X ∈ Finset.univ.filter (fun X : AffineFlat A ↦ affineFlatDim X = i),
      (whitneyFirstUnsigned (arrRestrict A X) j : ℤ) =
        (-1 : ℤ) ^ j * ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
          if finrank F V - affineFlatDim X = finrank F V - i ∧
              finrank F V - affineFlatDim Y = finrank F V + j - i then
            affineMobius A X Y else 0 := by
    intro X hXm
    have hXi : affineFlatDim X = i := (Finset.mem_filter.mp hXm).2
    have hjX : j ≤ finrank F (dirSubspace X) := by rw [finrank_dirSubspace_eq, hXi]; exact hji
    rw [← neg_one_pow_mul_coeff_charPolyExt (not_hasAmbientHyperplane_arrRestrict A X) hjX,
      finrank_dirSubspace_eq, hXi, coeff_charPolyExt_arrRestrict]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hXY : X ≤ Y
    · have hYX : affineFlatDim Y ≤ i := by
        rw [← hXi, affineFlatDim_def, affineFlatDim_def]
        exact Submodule.finrank_mono (vectorSpan_mono F hXY)
      have hiff : affineFlatDim Y = i - j ↔
          finrank F V - affineFlatDim X = finrank F V - i ∧
            finrank F V - affineFlatDim Y = finrank F V + j - i := by
        rw [hXi]; omega
      by_cases hY : affineFlatDim Y = i - j
      · have hY' := hiff.mp hY
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hXY, hY⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hXY h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hXi ▸ hY') h]
      · have hY' : ¬ (finrank F V - affineFlatDim X = finrank F V - i ∧
            finrank F V - affineFlatDim Y = finrank F V + j - i) := fun h ↦ hY (hiff.mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hY,
          ite_eq_left_iff.mpr fun h ↦ absurd hXY h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (hXi ▸ hY')]
    · simp only [hXY, false_and, ↓reduceIte]
  refine (Finset.sum_congr rfl hX).trans ((Finset.sum_filter _ _).trans ?_)
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hXi : affineFlatDim X = i
  · simp [hXi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hXi)]
    symm; refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun Y _ ↦ ?_))
    have hXle : affineFlatDim X ≤ finrank F V := by
      rw [affineFlatDim_def]; exact Submodule.finrank_le _
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : affineFlatDim X = i) hXi

/-- Equation `\eqref{Whitney-Polynomial-I}`:
`w(A; s, t) = ∑_{X ∈ L(A)} χ(A / X, t) s^{d - dim X}` when `V ∉ A`. -/
theorem whitneyPoly_eq_sum_charPolyExt [Fintype ι]
    {A : ι → (V →ₗ[F] F) × F} (hA : ¬ hasAmbientHyperplane A)
    [∀ X : AffineFlat A, Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}] :
    whitneyPoly A =
      ∑ X : AffineFlat A,
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict A X)) *
          MvPolynomial.X 0 ^ (finrank F V - affineFlatDim X) := by
  classical
  rw [whitneyPoly_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict A X),
    charPolyAffine_def, Polynomial.eval₂_finsetSum, Finset.sum_mul]
  let iso := affineFlatRestrictOrderIso A X
  refine (Finset.sum_bij (fun Y' _ ↦ (iso Y').1)
    (fun Y' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso Y').2⟩)
    (fun _ _ _ _ heq ↦ iso.injective (Subtype.ext heq))
    (fun Y hY ↦ ⟨iso.symm ⟨Y, (Finset.mem_filter.mp hY).2⟩, Finset.mem_univ _,
      congrArg Subtype.val (iso.apply_symm_apply _)⟩)
    (fun Y' _ ↦ ?_)).symm
  dsimp only [iso]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    affineMobius_arrRestrict_eq, affineFlatDim_affineFlatRestrictOrderIso]
  ring

/-- Equation `\eqref{Whitney-Polynomial}`:
`w(A; s, t) = ∑_{0 ≤ j ≤ i ≤ d} (-1)^j c_{ij}(A) s^{d - i} t^{i - j}`. -/
theorem whitneyPoly_eq_sum_whitneyCoeff [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) :
    whitneyPoly A =
      ∑ i ∈ Finset.range (finrank F V + 1),
        ∑ j ∈ Finset.range (i + 1),
          MvPolynomial.C ((-1 : ℤ) ^ j * (whitneyCoeff A i j : ℤ)) *
            MvPolynomial.X 0 ^ (finrank F V - i) * MvPolynomial.X 1 ^ (i - j) := by
  classical
  by_cases hA : hasAmbientHyperplane A
  · rw [whitneyPoly_def]
    simp_rw [whitneyCoeff_def]
    simp [hA]
  · rw [whitneyPoly_eq_sum_charPolyExt hA]
    have hmaps : ∀ X ∈ (Finset.univ : Finset (AffineFlat A)),
        affineFlatDim X ∈ Finset.range (finrank F V + 1) := fun X _ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by rw [affineFlatDim_def]; exact Submodule.finrank_le _))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ finrank F V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hXsum : ∀ X ∈ Finset.univ.filter (fun X : AffineFlat A ↦ affineFlatDim X = i),
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict A X)) *
          MvPolynomial.X 0 ^ (finrank F V - affineFlatDim X) =
        ∑ j ∈ Finset.range (i + 1),
          MvPolynomial.C (σ := Fin 2)
            ((-1 : ℤ) ^ j * (whitneyFirstUnsigned (arrRestrict A X) j : ℤ)) *
            MvPolynomial.X 0 ^ (finrank F V - i) * MvPolynomial.X 1 ^ (i - j) := by
      intro X hXm
      have hXi : affineFlatDim X = i := (Finset.mem_filter.mp hXm).2
      have hdeg : (charPolyExt (arrRestrict A X)).natDegree < i + 1 := by
        rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict A X)]
        refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
        refine coeff_charPolyAffine_eq_zero_of_lt _ ?_
        rw [finrank_dirSubspace_eq, hXi]; exact hn
      rw [Polynomial.as_sum_range' _ (i + 1) hdeg, Polynomial.eval₂_finsetSum, Finset.sum_mul,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjX : j ≤ finrank F (dirSubspace X) := by rw [finrank_dirSubspace_eq, hXi]; exact hji
      have hcoeff := neg_one_pow_mul_coeff_charPolyExt
        (not_hasAmbientHyperplane_arrRestrict A X) hjX
      rw [finrank_dirSubspace_eq, hXi] at hcoeff
      have hmul : (charPolyExt (arrRestrict A X)).coeff (i - j) =
          (-1 : ℤ) ^ j * (whitneyFirstUnsigned (arrRestrict A X) j : ℤ) := by
        have h' := congrArg ((-1 : ℤ) ^ j * ·) hcoeff
        simpa [← mul_assoc, ← pow_add, ← two_mul] using h'
      have hidx : i + 1 - 1 - j = i - j := by omega
      rw [Polynomial.eval₂_monomial, hXi, hidx, hmul, map_mul]
      ring
    refine (Finset.sum_congr rfl hXsum).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [whitneyCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA), Nat.cast_sum,
      Finset.mul_sum, map_sum, Finset.sum_mul, Finset.sum_mul]

end WhitneyPolynomialIdentities

end Papers.arxiv_2308_09885
