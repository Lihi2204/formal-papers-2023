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

public import Papers.arxiv_2308_09885.HyperplaneRestriction

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 2.4 Arrangement, Flat Poset, and Induced Adjoint Arrangement

Setup and flat enumeration for Example 2.4 (`\label{example-1}`, lines 348–375) of Hang Cai,
Houshan Fu, and Suijie Wang, *One-element Extensions of Hyperplane Arrangements*
(`arXiv:2308.09885`), under standard Lean axioms:

- **Low-dimensional flat and polynomial helpers**: `mkAffineFlat`, `charPolyExt_of_finrank_zero`,
  `charPolyExt_of_finrank_one`, `lines_eq_image_flatOfHyperplane`, `whitneyPoly_two_dim_eq`.
- **Example 2.4 (`example24Arr`)**: `{H_1 : x_1 = 0, H_2 : x_1 = 1, H_3 : x_2 = 0}` in `ℝ^2`,
  essentiality (`isEssentialArr_example24Arr`), computation of `L_0(A) = {(0, 0), (1, 0)}`
  (`zeroFlats_example24Arr`) and `L_1(A^o) = {ℝ(1, 0), ℝ(0, 1)}` (`oneFlats_example24Arr`),
  and explicit enumeration of all `10` flats in `L(Ã)` with graded counts `1, 4, 4, 1`
  (`card_affineFlat_inducedAdjointArr_example24Arr`,
  `graded_card_affineFlat_inducedAdjointArr_example24Arr`).

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`,
lines 348–375).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. General low-dimensional flat and polynomial helpers -/

section LowDimHelpers

/-- Package a set `S ∈ affineFlatFinset B` as an element of `AffineFlat B`. -/
def mkAffineFlat {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : ι → (V →ₗ[ℝ] ℝ) × ℝ) (S : Set V) (hS : S ∈ affineFlatFinset B) : AffineFlat B :=
  ⟨OrderDual.toDual S, hS⟩

@[simp]
lemma set_mkAffineFlat {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (B : ι → (V →ₗ[ℝ] ℝ) × ℝ) (S : Set V) (hS : S ∈ affineFlatFinset B) :
    (mkAffineFlat B S hS).set = S := by
  rw [AffineFlat.set_def]
  dsimp only [mkAffineFlat]
  rfl

private lemma finrank_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (hsub : Subsingleton V) : finrank ℝ V = 0 := by
  rw [← finrank_top]; exact Submodule.finrank_eq_zero.mpr Submodule.eq_bot_of_subsingleton

lemma not_set_eq_singleton_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (h1 : finrank ℝ V = 1) (v : V) (S : Set V) (hS : S = Set.univ) :
    S ≠ {v} := fun hsing ↦ by
  have hsub : Subsingleton V := ⟨fun x y ↦ by
    have hx : x ∈ ({v} : Set V) := hsing ▸ hS ▸ Set.mem_univ x
    have hy : y ∈ ({v} : Set V) := hsing ▸ hS ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩
  have h0 := finrank_zero_of_subsingleton hsub; omega

lemma set_eq_singleton_of_affineFlatDim_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] {B : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    {P : AffineFlat B} (hP0 : affineFlatDim P = 0) :
    P.set = {P.set_nonempty.choose} := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ P.set_nonempty.choose_spec⟩
  have hdir0 : vectorSpan ℝ P.set = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [← affineFlatDim_def]; exact hP0)
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hdir0 ▸ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx P.set_nonempty.choose_spec))

lemma eq_bot_of_affineFlatDim_eq_finrank {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] {B : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    {X : AffineFlat B} (hX : affineFlatDim X = finrank ℝ V) : X = ⊥ := by
  apply AffineFlat.ext; rw [AffineFlat.set_bot]
  have htop : vectorSpan ℝ X.set = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← affineFlatDim_def]; exact hX)
  ext v; simp only [Set.mem_univ, iff_true]
  obtain ⟨x₀, hx₀⟩ := X.set_nonempty
  obtain ⟨⟨u, hu⟩, hxu⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hx₀
  have hv_dir : v - x₀ ∈ dirSubspace X := by rw [← vectorSpan_eq_dirSubspace X, htop]; trivial
  exact (mem_affineFlat_set_iff_add_dirSubspace X).mpr
    ⟨⟨u + (v - x₀), (dirSubspace X).add_mem hu hv_dir⟩, by rw [← add_assoc, hxu, add_sub_cancel]⟩

lemma affineFlatDim_bot_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (B : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    affineFlatDim (⊥ : AffineFlat B) = finrank ℝ V := by
  rw [affineFlatDim_def, AffineFlat.set_bot]
  have htop : vectorSpan ℝ (Set.univ : Set V) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mem_univ v) (Set.mem_univ 0)
  rw [htop, finrank_top]

lemma affineFlatDim_lt_of_ne_bot {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] {B : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    {X : AffineFlat B} (hne : X ≠ ⊥) : affineFlatDim X < finrank ℝ V :=
  lt_of_le_of_ne (by rw [affineFlatDim_def]; exact Submodule.finrank_le _)
    fun h ↦ hne (eq_bot_of_affineFlatDim_eq_finrank h)

lemma eq_of_le_of_affineFlatDim_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] {B : ι → (V →ₗ[ℝ] ℝ) × ℝ} {X Y : AffineFlat B}
    (hle : X ≤ Y) (hdim : affineFlatDim X = affineFlatDim Y) : X = Y := by
  have hdir_eq : vectorSpan ℝ Y.set = vectorSpan ℝ X.set :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hle)
      (by rw [← affineFlatDim_def, ← affineFlatDim_def, hdim])
  obtain ⟨y₀, hy₀⟩ := Y.set_nonempty
  apply AffineFlat.ext; refine Set.Subset.antisymm (fun x hx ↦ ?_) hle
  have hvw : x - y₀ ∈ dirSubspace Y := by
    rw [← vectorSpan_eq_dirSubspace Y, hdir_eq]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx (hle hy₀)
  obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy₀
  exact (mem_affineFlat_set_iff_add_dirSubspace Y).mpr
    ⟨⟨u + (x - y₀), (dirSubspace Y).add_mem hu hvw⟩, by rw [← add_assoc, hyu, add_sub_cancel]⟩

lemma card_filter_ne_bot (α : Type*) [Fintype α] [LE α] [OrderBot α] [DecidableEq α] :
    (Finset.univ.filter fun Y : α ↦ Y ≠ ⊥).card = Fintype.card α - 1 := by
  have hsub : (Finset.univ : Finset α) = insert ⊥ (Finset.univ.filter fun Y : α ↦ Y ≠ ⊥) := by
    ext Y; simp [eq_or_ne Y ⊥]
  have hc := congrArg Finset.card hsub
  rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp)] at hc; omega

lemma charPolyExt_of_finrank_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] (h0 : finrank ℝ V = 0)
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hnot : ¬ hasAmbientHyperplane A) : charPolyExt A = 1 := by
  classical
  have hbot : (⊤ : Submodule ℝ V) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [finrank_top]; exact h0)
  have hsub : Subsingleton V := ⟨fun x y ↦ by
    have hx : x ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  rw [charPolyExt_of_not_hasAmbientHyperplane hnot, charPolyAffine_def]
  have huniv : (Finset.univ : Finset (AffineFlat A)) = {⊥} := Finset.ext fun X ↦
    ⟨fun _ ↦ Finset.mem_singleton.mpr (eq_bot_of_affineFlatDim_eq_finrank (by
      rw [h0, affineFlatDim_def]; exact Submodule.finrank_eq_zero.mpr
        Submodule.eq_bot_of_subsingleton)), fun _ ↦ Finset.mem_univ X⟩
  rw [huniv, Finset.sum_singleton, affineMobius_def, IncidenceAlgebra.mu_self,
    affineFlatDim_bot_eq, h0, pow_zero, map_one, mul_one]

lemma charPolyExt_of_finrank_one {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] [Fintype ι] (h1 : finrank ℝ V = 1)
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hnot : ¬ hasAmbientHyperplane A) :
    charPolyExt A = Polynomial.X - Polynomial.C (((Fintype.card (AffineFlat A) : ℤ) - 1)) := by
  classical
  rw [charPolyExt_of_not_hasAmbientHyperplane hnot, charPolyAffine_def]
  have hsplit : (Finset.univ : Finset (AffineFlat A)) =
      insert ⊥ (Finset.univ.filter fun X : AffineFlat A ↦ X ≠ ⊥) := by
    ext X; simp [eq_or_ne X ⊥]
  rw [hsplit, Finset.sum_insert (by simp), affineMobius_def, IncidenceAlgebra.mu_self,
    affineFlatDim_bot_eq, h1, map_one, one_mul, pow_one]
  have hterms : ∀ X ∈ Finset.univ.filter (fun X : AffineFlat A ↦ X ≠ ⊥),
      Polynomial.C (affineMobius A ⊥ X) * Polynomial.X ^ affineFlatDim X = -1 := fun X hX ↦ by
    have hne : X ≠ ⊥ := (Finset.mem_filter.mp hX).2
    have hdim0 : affineFlatDim X = 0 := by have hlt := affineFlatDim_lt_of_ne_bot hne; omega
    have hlt_bot : (⊥ : AffineFlat A) < X := lt_of_le_of_ne bot_le hne.symm
    have hIco : Finset.Ico (⊥ : AffineFlat A) X = {⊥} := Finset.ext fun Z ↦ by
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨fun ⟨_, hZX⟩ ↦ ?_, fun hZ ↦ ⟨hZ ▸ le_rfl, hZ ▸ hlt_bot⟩⟩
      by_contra hZ_ne
      have hdimZ0 : affineFlatDim Z = 0 := by have hlt := affineFlatDim_lt_of_ne_bot hZ_ne; omega
      exact hZX.ne (eq_of_le_of_affineFlatDim_eq hZX.le (hdimZ0.trans hdim0.symm))
    rw [affineMobius_def, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hlt_bot.ne, hIco,
      Finset.sum_singleton, IncidenceAlgebra.mu_self, hdim0, pow_zero, mul_one, map_neg, map_one]
  have hpos : 1 ≤ Fintype.card (AffineFlat A) := Fintype.card_pos_iff.mpr ⟨⊥⟩
  rw [Finset.sum_congr rfl hterms, Finset.sum_const, card_filter_ne_bot, nsmul_eq_mul,
    mul_neg_one, ← sub_eq_add_neg, ← Polynomial.C_eq_natCast, Nat.cast_sub hpos, Nat.cast_one]

lemma lines_eq_image_flatOfHyperplane {m : ℕ}
    (B : Fin m → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hB_lin : ∀ k : Fin m, (B k).1 ≠ 0)
    [DecidableEq (AffineFlat B)] :
    (Finset.univ.filter fun X : AffineFlat B ↦ affineFlatDim X = 1) =
      Finset.univ.image fun k : Fin m ↦ flatOfHyperplane B k (hB_lin k) := by
  classical
  ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdim_k : ∀ k : Fin m, affineFlatDim (flatOfHyperplane B k (hB_lin k)) = 1 := fun k ↦ by
    have h := finrank_dirSubspace_flatOfHyperplane B k (hB_lin k)
    rw [← vectorSpan_eq_dirSubspace, ← affineFlatDim_def, Module.finrank_fin_fun] at h; omega
  refine ⟨fun hX1 ↦ ?_, fun hX ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hX; exact hdim_k k⟩
  obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hX_bot : X = ⊥ :=
      AffineFlat.ext (by rw [AffineFlat.set_bot, AffineFlat.set_def, ← hSX]; simp)
    rw [hX_bot, affineFlatDim_bot_eq, Module.finrank_fin_fun] at hX1; omega
  obtain ⟨k, hkS⟩ := hS_ne
  have hle : flatOfHyperplane B k (hB_lin k) ≤ X := AffineFlat.le_iff.mpr fun x hx ↦ by
    rw [AffineFlat.set_def, ← hSX] at hx; rw [set_flatOfHyperplane]
    exact Set.mem_iInter₂.mp hx k hkS
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
    eq_of_le_of_affineFlatDim_eq hle ((hdim_k k).trans hX1.symm)⟩

lemma whitneyPoly_two_dim_eq {m : ℕ}
    {B : Fin m → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hB : ¬ hasAmbientHyperplane B)
    [∀ L : AffineFlat B, DecidablePred (fun p ↦ p ∈ L.set)] :
    whitneyPoly B =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt B) +
        (∑ L ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 1),
          (MvPolynomial.X 1 - MvPolynomial.C ((((zeroFlats B).filter
            (fun p ↦ p ∈ L.set)).card : ℤ)))) *
          MvPolynomial.X 0 +
        MvPolynomial.C (((zeroFlats B).card : ℤ)) * MvPolynomial.X 0 ^ 2 := by
  classical
  rw [whitneyPoly_eq_sum_charPolyExt hB, Module.finrank_fin_fun]
  have huniv_split : (Finset.univ : Finset (AffineFlat B)) =
      (Finset.univ.filter fun X : AffineFlat B ↦ affineFlatDim X = 2) ∪
      ((Finset.univ.filter fun X : AffineFlat B ↦ affineFlatDim X = 1) ∪
       (Finset.univ.filter fun X : AffineFlat B ↦ affineFlatDim X = 0)) := by
    ext X; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    have h : affineFlatDim X ≤ 2 := by
      rw [affineFlatDim_def]
      simpa [Module.finrank_fin_fun] using (Submodule.finrank_le (vectorSpan ℝ X.set))
    omega
  have hfilt2 : (Finset.univ.filter fun X : AffineFlat B ↦ affineFlatDim X = 2) = {⊥} := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h2 ↦ eq_bot_of_affineFlatDim_eq_finrank (by rw [Module.finrank_fin_fun]; exact h2),
      fun hX ↦ hX ▸ (by rw [affineFlatDim_bot_eq, Module.finrank_fin_fun])⟩
  have hsum2 :
      (∑ X ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 2),
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict B X)) *
          MvPolynomial.X 0 ^ (2 - affineFlatDim X)) =
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt B) :
          MvPolynomial (Fin 2) ℤ) := by
    rw [hfilt2, Finset.sum_singleton, affineFlatDim_bot_eq, Module.finrank_fin_fun, Nat.sub_self,
      pow_zero, mul_one]
    have htop_dir : dirSubspace (⊥ : AffineFlat B) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [← vectorSpan_eq_dirSubspace, ← affineFlatDim_def, affineFlatDim_bot_eq])
    let σ : {i : Fin m // ¬ (⊥ : AffineFlat B).set ⊆ affineHyperplaneSet (B i)} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, fun hsub ↦ hB ((hasAmbientHyperplane_def B).mpr ⟨i, by
          have hall : ∀ x : Fin 2 → ℝ, (B i).1 x = (B i).2 := fun x ↦
            mem_affineHyperplaneSet_iff.mp (hsub (by rw [AffineFlat.set_bot]; trivial))
          have h0 := hall 0; rw [map_zero] at h0
          refine Prod.ext (LinearMap.ext fun x ↦ ?_) h0.symm
          rw [Prod.fst_zero, LinearMap.zero_apply]; linarith [hall x]⟩)⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
    rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict B _),
      charPolyExt_of_not_hasAmbientHyperplane hB,
      charPolyAffine_of_affineEquiv (LinearEquiv.ofTop (dirSubspace (⊥ : AffineFlat B)) htop_dir)
        σ (basePoint (⊥ : AffineFlat B)) (fun j ↦ by rw [arrRestrict_apply]; ext <;> rfl)]
  have hsum1 :
      (∑ L ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 1),
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict B L)) *
          MvPolynomial.X 0 ^ (2 - affineFlatDim L)) =
        ((∑ L ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 1),
          (MvPolynomial.X 1 - MvPolynomial.C ((((zeroFlats B).filter
            (fun p ↦ p ∈ L.set)).card : ℤ)))) * MvPolynomial.X 0 :
          MvPolynomial (Fin 2) ℤ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hL1 : affineFlatDim L = 1 := (Finset.mem_filter.mp hL).2
    have hdir1 : finrank ℝ (dirSubspace L) = 1 := by
      rw [← vectorSpan_eq_dirSubspace L, ← affineFlatDim_def, hL1]
    rw [charPolyExt_of_finrank_one hdir1 (not_hasAmbientHyperplane_arrRestrict B L),
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hL1,
      show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    let iso := affineFlatRestrictOrderIso B L
    have hdim0 : ∀ {Y : AffineFlat (arrRestrict B L)}, Y ≠ ⊥ → affineFlatDim (iso Y).1 = 0 := by
      intro Y hY; rw [affineFlatDim_affineFlatRestrictOrderIso]
      have hlt := affineFlatDim_lt_of_ne_bot hY; omega
    have hcard_eq : Fintype.card (AffineFlat (arrRestrict B L)) - 1 =
        ((zeroFlats B).filter fun p ↦ p ∈ L.set).card := by
      rw [← card_filter_ne_bot]
      refine Finset.card_bij (fun Y _ ↦ (iso Y).1.set_nonempty.choose)
        (fun Y hY ↦ Finset.mem_filter.mpr ⟨mem_zeroFlats_iff.mpr
          ((set_eq_singleton_of_affineFlatDim_zero (hdim0 (Finset.mem_filter.mp hY).2)) ▸
            (iso Y).1.2), (iso Y).2 (iso Y).1.set_nonempty.choose_spec⟩)
        (fun Y₁ hY₁ Y₂ hY₂ heq ↦ iso.injective (Subtype.ext (AffineFlat.ext
          ((set_eq_singleton_of_affineFlatDim_zero (hdim0 (Finset.mem_filter.mp hY₁).2)).trans
            (by rw [heq, ← set_eq_singleton_of_affineFlatDim_zero
              (hdim0 (Finset.mem_filter.mp hY₂).2)])))))
        (fun p hp ↦ by
          obtain ⟨hp0, hpL⟩ := Finset.mem_filter.mp hp
          let P := mkAffineFlat B {p} (mem_zeroFlats_iff.mp hp0)
          have hPL : L ≤ P := fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hpL
          refine ⟨iso.symm ⟨P, hPL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot ↦ ?_⟩, ?_⟩
          · have hdimP := affineFlatDim_affineFlatRestrictOrderIso B L (iso.symm ⟨P, hPL⟩)
            rw [iso.apply_symm_apply, hbot, affineFlatDim_bot_eq, hdir1] at hdimP
            dsimp only at hdimP
            have hP0 : affineFlatDim P = 0 := by
              rw [affineFlatDim_def]; change finrank ℝ (vectorSpan ℝ ({p} : Set _)) = 0; simp
            omega
          · have h1 := congrArg (fun Z : Set.Ici L ↦ Z.1.set) (iso.apply_symm_apply ⟨P, hPL⟩)
            have hmem : (iso (iso.symm ⟨P, hPL⟩)).1.set_nonempty.choose ∈ P.set :=
              h1 ▸ (iso (iso.symm ⟨P, hPL⟩)).1.set_nonempty.choose_spec
            exact Set.mem_singleton_iff.mp hmem)
    have hpos : 1 ≤ Fintype.card (AffineFlat (arrRestrict B L)) := Fintype.card_pos_iff.mpr ⟨⊥⟩
    congr 3; rw [← hcard_eq, Nat.cast_sub hpos, Nat.cast_one]
  have hsum0 :
      (∑ P ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 0),
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict B P)) *
          MvPolynomial.X 0 ^ (2 - affineFlatDim P)) =
        (MvPolynomial.C (((zeroFlats B).card : ℤ)) * MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 2) ℤ) := by
    have hterms : ∀ P ∈ Finset.univ.filter (fun X : AffineFlat B ↦ affineFlatDim X = 0),
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (charPolyExt (arrRestrict B P)) *
          MvPolynomial.X 0 ^ (2 - affineFlatDim P) =
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) := fun P hP ↦ by
      have hP0 : affineFlatDim P = 0 := (Finset.mem_filter.mp hP).2
      have hdir0 : finrank ℝ (dirSubspace P) = 0 := by
        rw [← vectorSpan_eq_dirSubspace P, ← affineFlatDim_def, hP0]
      rw [charPolyExt_of_finrank_zero hdir0 (not_hasAmbientHyperplane_arrRestrict B P),
        Polynomial.eval₂_one, one_mul, hP0]
    have hcard0 : (Finset.univ.filter fun P : AffineFlat B ↦ affineFlatDim P = 0).card =
        (zeroFlats B).card :=
      Finset.card_bij (fun P _ ↦ P.set_nonempty.choose)
        (fun P hP ↦ mem_zeroFlats_iff.mpr
          ((set_eq_singleton_of_affineFlatDim_zero (Finset.mem_filter.mp hP).2) ▸ P.2))
        (fun P₁ hP₁ P₂ hP₂ heq ↦ AffineFlat.ext
          ((set_eq_singleton_of_affineFlatDim_zero (Finset.mem_filter.mp hP₁).2).trans
            (by rw [heq, ← set_eq_singleton_of_affineFlatDim_zero (Finset.mem_filter.mp hP₂).2])))
        (fun p hp ↦ ⟨mkAffineFlat B {p} (mem_zeroFlats_iff.mp hp),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [affineFlatDim_def]; change finrank ℝ (vectorSpan ℝ ({p} : Set _)) = 0; simp⟩,
          Set.mem_singleton_iff.mp
            (mkAffineFlat B {p} (mem_zeroFlats_iff.mp hp)).set_nonempty.choose_spec⟩)
    rw [Finset.sum_congr rfl hterms, Finset.sum_const, hcard0, nsmul_eq_mul]; simp
  conv_lhs =>
    rw [huniv_split,
      Finset.sum_union (Finset.disjoint_left.mpr fun X h2 h10 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter] at h2 h10; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun X h1 h0 ↦ by
        simp only [Finset.mem_filter] at h1 h0; omega)]
  rw [hsum2, hsum1, hsum0, ← add_assoc]

end LowDimHelpers

/-! ### 2. Example 2.4 arrangement, flats, and induced adjoint arrangement -/

section Example24

/-- The hyperplane arrangement `A = {H_1 : x_1 = 0, H_2 : x_1 = 1, H_3 : x_2 = 0}` in `ℝ^2`
from Example 2.4 (`\label{example-1}`, line 349). -/
noncomputable def example24Arr : Fin 3 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  ![hypPair ![1, 0] 0, hypPair ![1, 0] 1, hypPair ![0, 1] 0]

lemma example24Arr_def :
    example24Arr = ![hypPair ![1, 0] 0, hypPair ![1, 0] 1, hypPair ![0, 1] 0] := by
  dsimp only [example24Arr]

@[simp] lemma example24Arr_zero : example24Arr 0 = hypPair ![1, 0] 0 := by simp [example24Arr]
@[simp] lemma example24Arr_one : example24Arr 1 = hypPair ![1, 0] 1 := by simp [example24Arr]
@[simp] lemma example24Arr_two : example24Arr 2 = hypPair ![0, 1] 0 := by simp [example24Arr]

lemma mem_affineHyperplaneSet_example24Arr_zero {x : Fin 2 → ℝ} :
    x ∈ affineHyperplaneSet (example24Arr 0) ↔ x 0 = 0 := by
  rw [example24Arr_zero, mem_affineHyperplaneSet_hypPair, Fin.sum_univ_two]; simp

lemma mem_affineHyperplaneSet_example24Arr_one {x : Fin 2 → ℝ} :
    x ∈ affineHyperplaneSet (example24Arr 1) ↔ x 0 = 1 := by
  rw [example24Arr_one, mem_affineHyperplaneSet_hypPair, Fin.sum_univ_two]; simp

lemma mem_affineHyperplaneSet_example24Arr_two {x : Fin 2 → ℝ} :
    x ∈ affineHyperplaneSet (example24Arr 2) ↔ x 1 = 0 := by
  rw [example24Arr_two, mem_affineHyperplaneSet_hypPair, Fin.sum_univ_two]; simp

/-- `example24Arr` does not contain the degenerate ambient hyperplane `(0, 0)`. -/
theorem not_hasAmbientHyperplane_example24Arr : ¬ hasAmbientHyperplane example24Arr := by
  rw [hasAmbientHyperplane_def]; rintro ⟨i, hi⟩
  fin_cases i <;> simp [example24Arr, hypPair_def, dotForm_eq_zero_iff] at hi

/-- `example24Arr` is essential in `ℝ^2`. -/
theorem isEssentialArr_example24Arr : IsEssentialArr example24Arr := by
  rw [isEssentialArr_def, eq_top_iff]; intro x _
  have h0 : normalVec example24Arr 0 = ![1, 0] := by
    have hd := congrArg normalOfLin (dotForm_normalVec example24Arr 0)
    rw [normalOfLin_dotForm, example24Arr_zero, hypPair_def, normalOfLin_dotForm] at hd; exact hd
  have h2 : normalVec example24Arr 2 = ![0, 1] := by
    have hd := congrArg normalOfLin (dotForm_normalVec example24Arr 2)
    rw [normalOfLin_dotForm, example24Arr_two, hypPair_def, normalOfLin_dotForm] at hd; exact hd
  have hx : x = x 0 • normalVec example24Arr 0 + x 1 • normalVec example24Arr 2 := by
    rw [h0, h2]; ext i; fin_cases i <;> simp
  rw [hx]; exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- `L_0(A) = {(0, 0), (1, 0)}` for Example 2.4 (`\label{example-1}`, line 351). -/
theorem zeroFlats_example24Arr : zeroFlats example24Arr = {![0, 0], ![1, 0]} := by
  classical
  ext v; rw [mem_zeroFlats_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨_, S, _, hSv⟩ := mem_affineFlatFinset_iff.mp hv
    have hvS : v ∈ ⋂ i ∈ S, affineHyperplaneSet (example24Arr i) := hSv.symm ▸ Set.mem_singleton v
    have h2S : (2 : Fin 3) ∈ S := by
      by_contra h2
      have hw : ![v 0, v 1 + 1] ∈ ⋂ i ∈ S, affineHyperplaneSet (example24Arr i) :=
        Set.mem_iInter₂.mpr fun i hi ↦ by
          fin_cases i
          · have h0 := mem_affineHyperplaneSet_example24Arr_zero.mp (Set.mem_iInter₂.mp hvS 0 hi)
            simp [hypPair_def, dotForm_apply, Fin.sum_univ_two, h0]
          · have h1 := mem_affineHyperplaneSet_example24Arr_one.mp (Set.mem_iInter₂.mp hvS 1 hi)
            simp [hypPair_def, dotForm_apply, Fin.sum_univ_two, h1]
          · exact absurd hi h2
      rw [hSv, Set.mem_singleton_iff] at hw; have h1 := congrFun hw 1; simp at h1
    have hv1 : v 1 = 0 := mem_affineHyperplaneSet_example24Arr_two.mp (Set.mem_iInter₂.mp hvS 2 h2S)
    by_cases h0S : (0 : Fin 3) ∈ S
    · left
      have hv0 := mem_affineHyperplaneSet_example24Arr_zero.mp (Set.mem_iInter₂.mp hvS 0 h0S)
      ext i; fin_cases i <;> simp [hv0, hv1]
    · by_cases h1S : (1 : Fin 3) ∈ S
      · right
        have hv0 := mem_affineHyperplaneSet_example24Arr_one.mp (Set.mem_iInter₂.mp hvS 1 h1S)
        ext i; fin_cases i <;> simp [hv0, hv1]
      · exfalso
        have hw : ![v 0 + 1, v 1] ∈ ⋂ i ∈ S, affineHyperplaneSet (example24Arr i) :=
          Set.mem_iInter₂.mpr fun i hi ↦ by
            fin_cases i <;> simp_all [hypPair_def, dotForm_apply, Fin.sum_univ_two]
        rw [hSv, Set.mem_singleton_iff] at hw; have h0 := congrFun hw 0; simp at h0
  · rcases hv with rfl | rfl
    · refine mem_affineFlatFinset_iff.mpr ⟨⟨![0, 0], Set.mem_singleton _⟩, {0, 2},
        fun i hi ↦ by fin_cases i <;> simp [hypPair_def, dotForm_eq_zero_iff] at hi ⊢, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hx i hi ↦ by
        subst hx; rcases hi with rfl | rfl <;> simp [hypPair_def, dotForm_apply, Fin.sum_univ_two]⟩
      have h0 := mem_affineHyperplaneSet_example24Arr_zero.mp (h 0 (Or.inl rfl))
      have h2 := mem_affineHyperplaneSet_example24Arr_two.mp (h 2 (Or.inr rfl))
      ext j; fin_cases j <;> simp [h0, h2]
    · refine mem_affineFlatFinset_iff.mpr ⟨⟨![1, 0], Set.mem_singleton _⟩, {1, 2},
        fun i hi ↦ by fin_cases i <;> simp [hypPair_def, dotForm_eq_zero_iff] at hi ⊢, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hx i hi ↦ by
        subst hx; rcases hi with rfl | rfl <;> simp [hypPair_def, dotForm_apply, Fin.sum_univ_two]⟩
      have h1 := mem_affineHyperplaneSet_example24Arr_one.mp (h 1 (Or.inl rfl))
      have h2 := mem_affineHyperplaneSet_example24Arr_two.mp (h 2 (Or.inr rfl))
      ext j; fin_cases j <;> simp [h1, h2]

private lemma span_e0_eq_ker :
    Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) = LinearMap.ker (dotForm ![0, 1]) := by
  ext v; simp only [Submodule.mem_span_singleton, LinearMap.mem_ker, dotForm_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, one_mul, zero_add]
  exact ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp, fun hv1 ↦ ⟨v 0, by ext j; fin_cases j <;> simp [hv1]⟩⟩

private lemma span_e1_eq_ker :
    Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) = LinearMap.ker (dotForm ![1, 0]) := by
  ext v; simp only [Submodule.mem_span_singleton, LinearMap.mem_ker, dotForm_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, zero_mul, add_zero]
  exact ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp, fun hv0 ↦ ⟨v 1, by ext j; fin_cases j <;> simp [hv0]⟩⟩

/-- `L_1(A^o) = {ℝ(1, 0), ℝ(0, 1)}` for Example 2.4 (`\label{example-1}`, line 355). -/
theorem oneFlats_example24Arr :
    oneFlats example24Arr =
      {Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)),
       Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))} := by
  classical
  ext L; rw [mem_oneFlats_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hfr, X, hXL⟩ ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
    have h0X : (0 : Fin 2 → ℝ) ∈ X.set := by
      rw [AffineFlat.set_def, ← hSX]
      exact Set.mem_iInter₂.mpr fun i _ ↦ by simp [mem_affineHyperplaneSet_iff]
    have hL_eq : L = ⨅ i ∈ S, LinearMap.ker (linearizeArr example24Arr i).1 := by
      rw [← hXL]; exact vectorSpan_affineFlat_eq_iInf_ker ⟨0, h0X⟩ hSX
    by_cases h2S : (2 : Fin 3) ∈ S
    · by_cases h01S : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S
      · exfalso; have hL_bot : L = ⊥ := by
          rw [eq_bot_iff]; intro v hv; rw [hL_eq, Submodule.mem_iInf] at hv
          have hv2 : v 1 = 0 := by
            have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hv 2) h2S)
            simpa [dotForm_apply, Fin.sum_univ_two, hypPair_def] using h
          have hv0 : v 0 = 0 := by
            rcases h01S with h0 | h1
            · have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hv 0) h0)
              simpa [dotForm_apply, Fin.sum_univ_two, hypPair_def] using h
            · have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hv 1) h1)
              simpa [dotForm_apply, Fin.sum_univ_two, hypPair_def] using h
          ext j; fin_cases j <;> simp [hv0, hv2]
        rw [hL_bot, finrank_bot] at hfr; omega
      · left; rw [span_e0_eq_ker, hL_eq]
        ext v; simp only [Submodule.mem_iInf, LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_two]
        refine ⟨fun h ↦ by simpa [hypPair_def] using h 2 h2S, fun hv1 i hi ↦ ?_⟩
        fin_cases i <;> simp_all [hypPair_def]
    · by_cases h01S : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S
      · right; rw [span_e1_eq_ker, hL_eq]
        ext v; simp only [Submodule.mem_iInf, LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_two]
        refine ⟨fun h ↦ ?_, fun hv0 i hi ↦ ?_⟩
        · rcases h01S with h0 | h1
          · simpa [hypPair_def] using h 0 h0
          · simpa [hypPair_def] using h 1 h1
        · fin_cases i <;> simp_all [hypPair_def]
      · exfalso; have hL_top : L = ⊤ := by
          rw [eq_top_iff]; intro v _
          rw [hL_eq, Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hi
          fin_cases i <;> simp_all
        rw [hL_top, finrank_top, Module.finrank_fin_fun] at hfr; omega
  · have hmk : ∀ (i : Fin 3),
        ∃ X : AffineFlat (linearizeArr example24Arr),
          vectorSpan ℝ X.set = LinearMap.ker (linearizeArr example24Arr i).1 := fun i ↦
      let X := mkAffineFlat (linearizeArr example24Arr)
        (affineHyperplaneSet (linearizeArr example24Arr i))
        (mem_affineFlatFinset_iff.mpr ⟨⟨0, by simp [mem_affineHyperplaneSet_iff]⟩, {i},
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; fin_cases i <;>
            simp [hypPair_def, dotForm_eq_zero_iff], by simp⟩)
      have hX_eq : ⋂ j ∈ ({i} : Finset (Fin 3)),
          affineHyperplaneSet (linearizeArr example24Arr j) = X.set := by
        dsimp only [X]; rw [set_mkAffineFlat]; ext v; simp
      ⟨X, by
        rw [vectorSpan_affineFlat_eq_iInf_ker ⟨0, by
          dsimp only [X]; rw [set_mkAffineFlat]; simp [mem_affineHyperplaneSet_iff]⟩ hX_eq]
        ext v; simp⟩
    rcases hL with rfl | rfl
    · refine ⟨by rw [finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)], ?_⟩
      obtain ⟨X, hX⟩ := hmk 2
      exact ⟨X, hX.trans (by rw [span_e0_eq_ker]; ext v; simp [hypPair_def])⟩
    · refine ⟨by rw [finrank_span_singleton (fun h ↦ by simpa using congrFun h 1)], ?_⟩
      obtain ⟨X, hX⟩ := hmk 0
      exact ⟨X, hX.trans (by rw [span_e1_eq_ker]; ext v; simp [hypPair_def])⟩

/-- Enumeration of the `4` hyperplanes in the induced adjoint arrangement `Ã` of Example 2.4. -/
noncomputable def adjIdx24 : Fin 4 → zeroFlats example24Arr ⊕ oneFlats example24Arr
  | 0 => Sum.inr ⟨Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)), by simp [oneFlats_example24Arr]⟩
  | 1 => Sum.inr ⟨Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)), by simp [oneFlats_example24Arr]⟩
  | 2 => Sum.inl ⟨![0, 0], by simp [zeroFlats_example24Arr]⟩
  | 3 => Sum.inl ⟨![1, 0], by simp [zeroFlats_example24Arr]⟩

/-- Normal vectors of the `4` hyperplanes in the induced adjoint arrangement `Ã` of Example 2.4. -/
def adjVec24 : Fin 4 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, -1] ]

@[simp] lemma adjVec24_zero : adjVec24 0 = ![1, 0, 0] := by dsimp only [adjVec24]; rfl
@[simp] lemma adjVec24_one : adjVec24 1 = ![0, 1, 0] := by dsimp only [adjVec24]; rfl
@[simp] lemma adjVec24_two : adjVec24 2 = ![0, 0, 1] := by dsimp only [adjVec24]; rfl
@[simp] lemma adjVec24_three : adjVec24 3 = ![1, 0, -1] := by dsimp only [adjVec24]; rfl

private lemma adjIdx24_injective : Function.Injective adjIdx24 := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂ <;> dsimp only [adjIdx24] at h
  all_goals first
    | rfl
    | (have h_eq := Subtype.mk.inj (Sum.inr.inj h)
       have hm : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) := by
         first | (rw [← h_eq]; exact Submodule.subset_span (Set.mem_singleton _))
               | (rw [h_eq]; exact Submodule.subset_span (Set.mem_singleton _))
       rw [span_e1_eq_ker, LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_two] at hm; simp at hm)
    | (have h0 := congrFun (Subtype.mk.inj (Sum.inl.inj h)) 0; norm_num at h0)
    | exact absurd h (by simp)

private lemma oneFlatGen_spec_of_span {w : Fin 2 → ℝ}
    (hw : Submodule.span ℝ ({w} : Set (Fin 2 → ℝ)) ∈ oneFlats example24Arr) :
    ∃ c : ℝ, c ≠ 0 ∧ oneFlatGen example24Arr ⟨_, hw⟩ = c • w := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (oneFlatGen_mem example24Arr ⟨_, hw⟩)
  exact ⟨c, fun h0 ↦ oneFlatGen_ne_zero example24Arr _ (by rw [← hc, h0, zero_smul]), hc.symm⟩

lemma mem_inducedAdjointArr_example24Arr_iff
    (k : zeroFlats example24Arr ⊕ oneFlats example24Arr) (y : Fin 3 → ℝ) :
    y ∈ affineHyperplaneSet (inducedAdjointArr example24Arr k) ↔
      ∃ r : Fin 4, k = adjIdx24 r ∧ dotForm (adjVec24 r) y = 0 := by
  have hy_snoc : y = Fin.snoc ![y 0, y 1] (y 2) := by ext i; fin_cases i <;> simp
  rcases k with ⟨v, hv⟩ | ⟨L, hL⟩
  · have hv' := hv; rw [zeroFlats_example24Arr, Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · conv_lhs =>
        rw [hy_snoc, inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero,
          Fin.sum_univ_two]
      refine ⟨fun h ↦ ⟨2, rfl, by
        rw [dotForm_apply, Fin.sum_univ_three]; simp [adjVec24] at h ⊢; linarith⟩,
        fun ⟨r, hr, hd⟩ ↦ ?_⟩
      fin_cases r <;> simp [adjIdx24, adjVec24, dotForm_apply, Fin.sum_univ_three] at hr hd ⊢
      linarith
    · conv_lhs =>
        rw [hy_snoc, inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero,
          Fin.sum_univ_two]
      refine ⟨fun h ↦ ⟨3, rfl, by
        rw [dotForm_apply, Fin.sum_univ_three]; simp [adjVec24] at h ⊢; linarith⟩,
        fun ⟨r, hr, hd⟩ ↦ ?_⟩
      fin_cases r <;> simp [adjIdx24, adjVec24, dotForm_apply, Fin.sum_univ_three] at hr hd ⊢
      linarith
  · have hL' := hL; rw [oneFlats_example24Arr, Finset.mem_insert, Finset.mem_singleton] at hL'
    rcases hL' with rfl | rfl
    · obtain ⟨c, hc0, hc⟩ := oneFlatGen_spec_of_span hL
      conv_lhs =>
        rw [hy_snoc, inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne,
          Fin.sum_univ_two, hc]
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero]
      refine ⟨fun h ↦ ⟨0, rfl, by
        rw [dotForm_apply, Fin.sum_univ_three, adjVec24_zero]
        simpa using (mul_eq_zero.mp h).resolve_left hc0⟩, fun ⟨r, hr, hd⟩ ↦ ?_⟩
      fin_cases r <;> dsimp only at hr hd
      · have hd' : y 0 = 0 := by simpa [adjVec24, dotForm_apply, Fin.sum_univ_three] using hd
        exact mul_eq_zero.mpr (Or.inr hd')
      · dsimp only [adjIdx24] at hr
        have h_eq := Subtype.mk.inj (Sum.inr.inj hr)
        have hm : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) :=
          h_eq ▸ Submodule.subset_span (Set.mem_singleton _)
        rw [span_e1_eq_ker, LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_two] at hm; simp at hm
      · simp [adjIdx24] at hr
      · simp [adjIdx24] at hr
    · obtain ⟨c, hc0, hc⟩ := oneFlatGen_spec_of_span hL
      conv_lhs =>
        rw [hy_snoc, inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne,
          Fin.sum_univ_two, hc]
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero, zero_mul, zero_add]
      refine ⟨fun h ↦ ⟨1, rfl, by
        rw [dotForm_apply, Fin.sum_univ_three, adjVec24_one]
        simpa using (mul_eq_zero.mp h).resolve_left hc0⟩, fun ⟨r, hr, hd⟩ ↦ ?_⟩
      fin_cases r <;> dsimp only at hr hd
      · dsimp only [adjIdx24] at hr
        have h_eq := Subtype.mk.inj (Sum.inr.inj hr)
        have hm : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) :=
          h_eq.symm ▸ Submodule.subset_span (Set.mem_singleton _)
        rw [span_e1_eq_ker, LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_two] at hm; simp at hm
      · have hd' : y 1 = 0 := by simpa [adjVec24, dotForm_apply, Fin.sum_univ_three] using hd
        exact mul_eq_zero.mpr (Or.inr hd')
      · simp [adjIdx24] at hr
      · simp [adjIdx24] at hr

/-- Hyperplane index masks describing each of the `10` flats in `L(Ã)` for Example 2.4. -/
def adjMask24 : Fin 10 → Finset (Fin 4) :=
  ![∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {0, 1, 2}]

lemma adjMask24_def :
    adjMask24 = ![∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {0, 1, 2}] := by
  dsimp only [adjMask24]

@[simp] lemma adjMask24_apply (i : Fin 10) :
    adjMask24 i =
      (![∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {0, 1, 2}] :
        Fin 10 → Finset (Fin 4)) i := by
  dsimp only [adjMask24]

/-- Explicit coordinate description of the `10` flats in `L(Ã)` for Example 2.4
(`\label{example-1}`, lines 362–368), indexed by `i : Fin 10` (`0`: `ℝ^3`; `1..4`: planes
`H_{ũ_1}, H_{ũ_2}, H_{ṽ_1}, H_{ṽ_2}`; `5..8`: lines `ℝ(0,0,1), ℝ(0,1,0), ℝ(1,0,0), ℝ(1,0,1)`;
`9`: `{0}`). -/
def example24AdjointFlatSet (i : Fin 10) : Set (Fin 3 → ℝ) :=
  {y | ∀ r ∈ adjMask24 i, dotForm (adjVec24 r) y = 0}

lemma example24AdjointFlatSet_def (i : Fin 10) :
    example24AdjointFlatSet i = {y | ∀ r ∈ adjMask24 i, dotForm (adjVec24 r) y = 0} := by
  dsimp only [example24AdjointFlatSet]

@[simp] lemma mem_example24AdjointFlatSet_iff (i : Fin 10) (y : Fin 3 → ℝ) :
    y ∈ example24AdjointFlatSet i ↔ ∀ r ∈ adjMask24 i, dotForm (adjVec24 r) y = 0 := Iff.rfl

private noncomputable def sig24 (i : Fin 10) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  let _ := Classical.propDecidable
  (decide (![1, 1, 1] ∈ example24AdjointFlatSet i),
   decide (![0, 1, 1] ∈ example24AdjointFlatSet i),
   decide (![1, 0, 1] ∈ example24AdjointFlatSet i),
   decide (![1, 1, 0] ∈ example24AdjointFlatSet i),
   decide (![0, 0, 1] ∈ example24AdjointFlatSet i),
   decide (![0, 1, 0] ∈ example24AdjointFlatSet i),
   decide (![1, 0, 0] ∈ example24AdjointFlatSet i))

private lemma sig24_eq (i : Fin 10) :
    sig24 i = ![
      (true, true, true, true, true, true, true),
      (false, true, false, false, true, true, false),
      (false, false, true, false, true, false, true),
      (false, false, false, true, false, true, true),
      (true, false, true, false, false, true, false),
      (false, false, false, false, true, false, false),
      (false, false, false, false, false, true, false),
      (false, false, false, false, false, false, true),
      (false, false, true, false, false, false, false),
      (false, false, false, false, false, false, false)] i := by
  fin_cases i <;>
    dsimp only [sig24, example24AdjointFlatSet, adjMask24, adjVec24] <;>
    simp [dotForm_apply, Fin.sum_univ_three]

private lemma example24AdjointFlatSet_injective : Function.Injective example24AdjointFlatSet := by
  intro i j h
  have hsig : sig24 i = sig24 j := by dsimp only [sig24]; rw [h]
  rw [sig24_eq i, sig24_eq j] at hsig
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsig (by decide)

private lemma example24AdjointFlatSet_mem (i : Fin 10) :
    example24AdjointFlatSet i ∈ affineFlatFinset (inducedAdjointArr example24Arr) := by
  refine mem_affineFlatFinset_iff.mpr
    ⟨⟨0, fun r _ ↦ by simp⟩, (adjMask24 i).image adjIdx24, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk; intro h0
    have hm0 := (mem_inducedAdjointArr_example24Arr_iff _ (0 : Fin 3 → ℝ)).mpr ⟨r, rfl, by simp⟩
    have hm1 : (![1, 2, 3] : Fin 3 → ℝ) ∈
        affineHyperplaneSet (inducedAdjointArr example24Arr (adjIdx24 r)) := by
      have h1 := mem_affineHyperplaneSet_iff.mp hm0; rw [h0, LinearMap.zero_apply] at h1
      rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, h1]
    obtain ⟨r', hr', hd⟩ := (mem_inducedAdjointArr_example24Arr_iff _ _).mp hm1
    obtain rfl := adjIdx24_injective hr'
    fin_cases r <;> simp [adjVec24, dotForm_apply, Fin.sum_univ_three] at hd; norm_num at hd
  · ext y; rw [example24AdjointFlatSet_def]
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Set.mem_iInter, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun h r hr ↦ ?_,
      fun h r hr ↦ (mem_inducedAdjointArr_example24Arr_iff _ _).mpr ⟨r, rfl, h r hr⟩⟩
    obtain ⟨r', hr', hd⟩ := (mem_inducedAdjointArr_example24Arr_iff _ _).mp (h r hr)
    obtain rfl := adjIdx24_injective hr'; exact hd

private def idx24OfBools : Bool → Bool → Bool → Bool → Fin 10
  | true, true, true, _ => 9 | true, true, false, true => 9 | true, true, false, false => 5
  | true, false, true, _ => 6 | true, false, false, true => 6 | true, false, false, false => 1
  | false, true, true, true => 9 | false, true, true, false => 7 | false, true, false, true => 8
  | false, true, false, false => 2 | false, false, true, true => 6
  | false, false, true, false => 3 | false, false, false, true => 4
  | false, false, false, false => 0

private lemma mem_example24AdjointFlatSet_idx24OfBools
    (b0 b1 b2 b3 : Bool) (y : Fin 3 → ℝ) :
    y ∈ example24AdjointFlatSet (idx24OfBools b0 b1 b2 b3) ↔
      (b0 = true → y 0 = 0) ∧ (b1 = true → y 1 = 0) ∧
      (b2 = true → y 2 = 0) ∧ (b3 = true → y 0 - y 2 = 0) := by
  have hchar : ∀ i : Fin 10, y ∈ example24AdjointFlatSet i ↔
      ![True, y 0 = 0, y 1 = 0, y 2 = 0, y 0 - y 2 = 0, y 0 = 0 ∧ y 1 = 0,
        y 0 = 0 ∧ y 2 = 0, y 1 = 0 ∧ y 2 = 0, y 1 = 0 ∧ y 0 - y 2 = 0,
        y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0] i := fun i ↦ by
    fin_cases i <;> simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
      Fin.sum_univ_three, sub_eq_add_neg]
  rw [hchar]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals
    dsimp only [idx24OfBools]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, false_implies, true_implies, and_true, true_and]
  all_goals
    constructor <;> intro h <;> (repeat' apply And.intro) <;> linarith

private lemma exists_idx_eq_of_affineFlat_inducedAdjointArr_example24Arr
    (X : AffineFlat (inducedAdjointArr example24Arr)) :
    ∃ i : Fin 10, X.set = example24AdjointFlatSet i := by
  classical
  obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  refine ⟨idx24OfBools (decide (adjIdx24 0 ∈ S)) (decide (adjIdx24 1 ∈ S))
    (decide (adjIdx24 2 ∈ S)) (decide (adjIdx24 3 ∈ S)), ?_⟩
  ext y; rw [mem_example24AdjointFlatSet_idx24OfBools, AffineFlat.set_def, ← hSX, Set.mem_iInter₂]
  simp only [decide_eq_true_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ k hk ↦ ?_⟩
  · have hproj : ∀ r : Fin 4, adjIdx24 r ∈ S → dotForm (adjVec24 r) y = 0 := fun r hr ↦ by
      obtain ⟨r', hr', hd⟩ := (mem_inducedAdjointArr_example24Arr_iff _ _).mp (h _ hr)
      exact adjIdx24_injective hr' ▸ hd
    exact ⟨fun h0 ↦ by simpa [adjVec24, dotForm_apply, Fin.sum_univ_three] using hproj 0 h0,
      fun h1 ↦ by simpa [adjVec24, dotForm_apply, Fin.sum_univ_three] using hproj 1 h1,
      fun h2 ↦ by simpa [adjVec24, dotForm_apply, Fin.sum_univ_three] using hproj 2 h2,
      fun h3 ↦ by
        simpa [adjVec24, dotForm_apply, Fin.sum_univ_three, sub_eq_add_neg] using hproj 3 h3⟩
  · rcases k with ⟨v, hv⟩ | ⟨L, hL⟩
    · have hv' := hv; rw [zeroFlats_example24Arr, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · exact (mem_inducedAdjointArr_example24Arr_iff _ _).mpr
          ⟨2, rfl, by simp [adjVec24, dotForm_apply, Fin.sum_univ_three, h2 hk]⟩
      · exact (mem_inducedAdjointArr_example24Arr_iff _ _).mpr
          ⟨3, rfl, by simp [adjVec24, dotForm_apply, Fin.sum_univ_three]; linarith [h3 hk]⟩
    · have hL' := hL; rw [oneFlats_example24Arr, Finset.mem_insert, Finset.mem_singleton] at hL'
      rcases hL' with rfl | rfl
      · exact (mem_inducedAdjointArr_example24Arr_iff _ _).mpr
          ⟨0, rfl, by simp [adjVec24, dotForm_apply, Fin.sum_univ_three, h0 hk]⟩
      · exact (mem_inducedAdjointArr_example24Arr_iff _ _).mpr
          ⟨1, rfl, by simp [adjVec24, dotForm_apply, Fin.sum_univ_three, h1 hk]⟩

/-- The `10` flats in `L(Ã)` for Example 2.4 indexed by `Fin 10`. -/
noncomputable def example24AdjointFlat (i : Fin 10) :
    AffineFlat (inducedAdjointArr example24Arr) :=
  mkAffineFlat (inducedAdjointArr example24Arr) (example24AdjointFlatSet i)
    (example24AdjointFlatSet_mem i)

@[simp] lemma set_example24AdjointFlat (i : Fin 10) :
    (example24AdjointFlat i).set = example24AdjointFlatSet i := by
  dsimp only [example24AdjointFlat]
  rw [set_mkAffineFlat]

lemma example24AdjointFlat_bijective : Function.Bijective example24AdjointFlat :=
  ⟨fun _ _ h ↦ example24AdjointFlatSet_injective (congrArg AffineFlat.set h),
   fun X ↦ let ⟨i, hi⟩ := exists_idx_eq_of_affineFlat_inducedAdjointArr_example24Arr X
     ⟨i, AffineFlat.ext hi.symm⟩⟩

private lemma affineFlatDim_example24AdjointFlat (i : Fin 10) :
    affineFlatDim (example24AdjointFlat i) = ![3, 2, 2, 2, 2, 1, 1, 1, 1, 0] i := by
  have hker_dim : ∀ (r : Fin 4),
      finrank ℝ (vectorSpan ℝ {y : Fin 3 → ℝ | dotForm (adjVec24 r) y = 0}) = 2 := fun r ↦ by
    have hsp : vectorSpan ℝ {y : Fin 3 → ℝ | dotForm (adjVec24 r) y = 0} =
        LinearMap.ker (dotForm (adjVec24 r)) := by
      ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · induction hv using Submodule.span_induction with
        | mem _ hm =>
          obtain ⟨x, hx, y, hy, rfl⟩ := hm
          rw [LinearMap.mem_ker]; change dotForm (adjVec24 r) (x - y) = 0
          rw [map_sub, hx, hy, sub_self]
        | zero => exact (LinearMap.ker _).zero_mem
        | add _ _ _ _ h1 h2 => exact (LinearMap.ker _).add_mem h1 h2
        | smul c _ _ h1 => exact (LinearMap.ker _).smul_mem c h1
      · rw [LinearMap.mem_ker, dotForm_apply, Fin.sum_univ_three] at hv
        simpa [vsub_eq_sub, dotForm_apply, Fin.sum_univ_three] using vsub_mem_vectorSpan ℝ
          (show v ∈ {y : Fin 3 → ℝ | dotForm (adjVec24 r) y = 0} by
            rw [Set.mem_ofPred_eq, dotForm_apply, Fin.sum_univ_three]; exact hv)
          (show (0 : Fin 3 → ℝ) ∈ {y : Fin 3 → ℝ | dotForm (adjVec24 r) y = 0} by simp)
    rw [hsp]
    obtain ⟨j, hj⟩ : ∃ j, adjVec24 r j ≠ 0 := by
      fin_cases r <;> dsimp only [adjVec24]
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have htop : LinearMap.range (dotForm (adjVec24 r)) = ⊤ :=
      Submodule.eq_top_iff'.mpr fun c ↦ ⟨Pi.single j (c / adjVec24 r j), by
        rw [dotForm_apply, Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, mul_div_cancel₀ _ hj]
        · intro k _ hkj; simp [hkj]
        · intro hk; exact absurd (Finset.mem_univ j) hk⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotForm (adjVec24 r))
    rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn; omega
  have hline_dim : ∀ (w : Fin 3 → ℝ), w ≠ 0 →
      (∀ y ∈ example24AdjointFlatSet i, ∃ c : ℝ, y = c • w) → w ∈ example24AdjointFlatSet i →
      finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet i)) = 1 := fun w hw hsub hw_mem ↦ by
    have h0_mem : (0 : Fin 3 → ℝ) ∈ example24AdjointFlatSet i := fun r _ ↦ by simp
    have heq : vectorSpan ℝ (example24AdjointFlatSet i) = Submodule.span ℝ {w} :=
      le_antisymm
        (by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
            obtain ⟨cx, rfl⟩ := hsub x hx; obtain ⟨cy, rfl⟩ := hsub y hy
            exact Submodule.mem_span_singleton.mpr ⟨cx - cy, sub_smul cx cy w⟩)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (by simpa using vsub_mem_vectorSpan ℝ hw_mem h0_mem)))
    rw [heq, finrank_span_singleton hw]
  rw [affineFlatDim_def]; change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet i)) = _
  fin_cases i <;> dsimp only
  · change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 0)) = 3
    have huniv : example24AdjointFlatSet 0 = Set.univ := by
      ext y; simp [example24AdjointFlatSet, adjMask24]
    have htop : vectorSpan ℝ (example24AdjointFlatSet 0) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      rw [huniv]
      simpa [vsub_eq_sub] using
        vsub_mem_vectorSpan ℝ (Set.mem_univ v) (Set.mem_univ (0 : Fin 3 → ℝ))
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 1)) = 2
    have hset : example24AdjointFlatSet 1 = {y : Fin 3 → ℝ | dotForm (adjVec24 0) y = 0} := by
      ext y; simp [example24AdjointFlatSet, adjMask24]
    rw [hset, hker_dim 0]
  · change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 2)) = 2
    have hset : example24AdjointFlatSet 2 = {y : Fin 3 → ℝ | dotForm (adjVec24 1) y = 0} := by
      ext y; simp [example24AdjointFlatSet, adjMask24]
    rw [hset, hker_dim 1]
  · change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 3)) = 2
    have hset : example24AdjointFlatSet 3 = {y : Fin 3 → ℝ | dotForm (adjVec24 2) y = 0} := by
      ext y; simp [example24AdjointFlatSet, adjMask24]
    rw [hset, hker_dim 2]
  · change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 4)) = 2
    have hset : example24AdjointFlatSet 4 = {y : Fin 3 → ℝ | dotForm (adjVec24 3) y = 0} := by
      ext y; simp [example24AdjointFlatSet, adjMask24]
    rw [hset, hker_dim 3]
  · exact hline_dim ![0, 0, 1] (fun h ↦ by simpa using congrFun h 2)
      (fun y hy ↦ ⟨y 2, by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
        Fin.sum_univ_three] at hy; ext j; fin_cases j <;> simp [hy.1, hy.2]⟩)
      (by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply, Fin.sum_univ_three])
  · exact hline_dim ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1)
      (fun y hy ↦ ⟨y 1, by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
        Fin.sum_univ_three] at hy; ext j; fin_cases j <;> simp [hy.1, hy.2]⟩)
      (by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply, Fin.sum_univ_three])
  · exact hline_dim ![1, 0, 0] (fun h ↦ by simpa using congrFun h 0)
      (fun y hy ↦ ⟨y 0, by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
        Fin.sum_univ_three] at hy; ext j; fin_cases j <;> simp [hy.1, hy.2]⟩)
      (by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply, Fin.sum_univ_three])
  · exact hline_dim ![1, 0, 1] (fun h ↦ by simpa using congrFun h 0)
      (fun y hy ↦ ⟨y 0, by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
        Fin.sum_univ_three] at hy; ext j; fin_cases j <;> simp [hy.1]; linarith⟩)
      (by simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply, Fin.sum_univ_three])
  · have hbot : vectorSpan ℝ (example24AdjointFlatSet 9) = ⊥ := by
      rw [eq_bot_iff, vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [example24AdjointFlatSet, adjMask24, adjVec24, dotForm_apply,
        Fin.sum_univ_three] at hx hy
      change x - y = 0; ext j; fin_cases j <;> simp [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
    change finrank ℝ (vectorSpan ℝ (example24AdjointFlatSet 9)) = 0
    rw [hbot, finrank_bot]

/-- The induced adjoint arrangement `Ã` of Example 2.4 has exactly `10` flats in `L(Ã)`
(`\label{example-1}`, lines 362–368). -/
theorem card_affineFlat_inducedAdjointArr_example24Arr :
    Fintype.card (AffineFlat (inducedAdjointArr example24Arr)) = 10 := by
  rw [← Fintype.card_fin 10]
  exact (Fintype.card_of_bijective example24AdjointFlat_bijective).symm

/-- Graded counts `#L_0(Ã) = 1, #L_1(Ã) = 4, #L_2(Ã) = 4, #L_3(Ã) = 1` for Example 2.4
(`\label{example-1}`, lines 364–368). -/
theorem graded_card_affineFlat_inducedAdjointArr_example24Arr :
    (Finset.univ.filter fun X : AffineFlat (inducedAdjointArr example24Arr) ↦
      affineFlatDim X = 0).card = 1 ∧
    (Finset.univ.filter fun X : AffineFlat (inducedAdjointArr example24Arr) ↦
      affineFlatDim X = 1).card = 4 ∧
    (Finset.univ.filter fun X : AffineFlat (inducedAdjointArr example24Arr) ↦
      affineFlatDim X = 2).card = 4 ∧
    (Finset.univ.filter fun X : AffineFlat (inducedAdjointArr example24Arr) ↦
      affineFlatDim X = 3).card = 1 := by
  classical
  have hdim_card : ∀ d : ℕ,
      (Finset.univ.filter fun X : AffineFlat (inducedAdjointArr example24Arr) ↦
        affineFlatDim X = d).card =
      (Finset.univ.filter fun i : Fin 10 ↦
        (![3, 2, 2, 2, 2, 1, 1, 1, 1, 0] : Fin 10 → ℕ) i = d).card := fun d ↦
    (Finset.card_bij (fun i _ ↦ example24AdjointFlat i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (affineFlatDim_example24AdjointFlat i).trans (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ example24AdjointFlat_bijective.1 h)
      (fun X hX ↦ let ⟨i, hi⟩ := example24AdjointFlat_bijective.2 X
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (affineFlatDim_example24AdjointFlat i).symm.trans
            (hi ▸ (Finset.mem_filter.mp hX).2)⟩, hi⟩)).symm
  rw [hdim_card 0, hdim_card 1, hdim_card 2, hdim_card 3]
  refine ⟨by decide, by decide, by decide, by decide⟩

end Example24

end Papers.arxiv_2308_09885
