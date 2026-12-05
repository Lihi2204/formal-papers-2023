module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.ConfigSymmetry
public import Papers.arxiv_2302_03243.SemiSimplexes

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Collinear Perspectivity Centers for Three Semi-Simplexes

Formalization of Section 11 of Aiden A. Bruen,
*"The Extension of the Desargues Theorem, the Converse, Symmetry and Enumeration"*
(`arXiv:2302.03243v1`), building on `SemiSimplexes` and `ConfigSymmetry` under standard Lean
axioms.

## Main declarations

* `section_collinear_semiSimplexes_perspective`: inside the hyperplane section `X_n` (`2 ≤ n`),
  three `n`-semi-simplexes `A, B, C` (`k ↦ (0, k+3), (1, k+3), (2, k+3)`) pairwise perspective
  from the three collinear points `(0, 1), (1, 2), (0, 2)` share the common `(n - 2)`-axis
  `K_Z = span (Γ '' {3..n+2}) ⊓ H` (equivalently spanned by `{(3, 4), ..., (3, n+2)}`) for all
  corresponding `t`-subspace and edge intersections, inside a common hyperplane `W ≤ H`.
* `semiSimplexes_edge_axis_of_collinear_centers`: general division-ring theorem (`2 ≤ n`) showing
  that three semi-simplexes pairwise perspective from distinct collinear centers `V₁, V₂, V₃` whose
  vertices avoid `joinLine V₁ V₂` admit a common `(n - 2)`-space `K ≤ span A ⊓ span B ⊓ span C`
  inside a hyperplane `W ≤ H` containing a common intersection point of every triple of
  corresponding edges.
* `semiSimplexes_perspective_of_collinear_centers`: full `t`-subspace perspectivity theorem over an
  arbitrary division ring (`2 ≤ n`) when `span (Set.range A)`, `span (Set.range B)`, and
  `span (Set.range C)` are pairwise distinct: all corresponding `t`-subspaces (`2 ≤ S.card`) of the
  three pairs intersect in the exact same `(S.card - 1)`-subspace inside the common `(n - 2)`-axis
  `K ≤ W ≤ H`, and each triple of corresponding edges concurs at a unique point of `K`.
* `exists_semiSimplexes_perspective_of_collinear_centers_rat`: concrete `ℚ` witness at `n = 4`
  (`Σ_4`) reusing `exists_seven_arc_disjoint_hyperplane_rat`.
* `exists_collinear_semiSimplexes_no_common_hyperplane_of_mem_line`: concrete `ℚ^4` (`Σ_3`)
  counterexample establishing Erratum #5 when vertices lie on `joinLine V₁ V₂`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 11:
  * Arc-section realization (lines 1332–1350 & 1360–1371):
    `section_collinear_semiSimplexes_perspective`.
  * Theorem 11.1 (lines 1353–1359): `semiSimplexes_edge_axis_of_collinear_centers`,
    `semiSimplexes_perspective_of_collinear_centers`.

## Formalization Notes

* Erratum #5 (Section 11, Theorem 11.1, lines 1353–1359 of `BruenDesarguesExtension.tex`): the
  statement omits the hypothesis (used explicitly on lines 1341–1342 for the arc-section case)
  that none of the semi-simplex vertices lie on the line containing the three perspectivity
  centers (as well as pairwise distinctness of `span A`, `span B`, `span C` for `t`-subspace
  perspectivity). Without vertex avoidance of `joinLine V₁ V₂`, three `3`-semi-simplexes in
  `ℙ ℚ (Fin 4 → ℚ)` with pairwise distinct spans can be pairwise perspective from three distinct
  collinear points yet admit four non-coplanar edge-intersection points spanning all of `Σ_3`
  (`exists_collinear_semiSimplexes_no_common_hyperplane_of_mem_line`); see
  `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

section Helpers

private lemma subspace_inf_le_left {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ A := fun _ h ↦ h.1

private lemma subspace_inf_le_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ B := fun _ h ↦ h.2

private lemma subspace_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {C A B : Projectivization.Subspace F V} (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ A ⊓ B :=
  fun _ hx ↦ ⟨hCA hx, hCB hx⟩

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma map_comap_subtype_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {H K : Projectivization.Subspace F V} (hKH : K ≤ H) :
    (K.submodule.comap H.submodule.subtype).map H.submodule.subtype = K.submodule :=
  Submodule.map_comap_eq_self (by
    rw [Submodule.range_subtype]; exact Projectivization.Subspace.submodule.monotone hKH)

private lemma finrank_comap_subtype_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {H K : Projectivization.Subspace F V} (hKH : K ≤ H) :
    Module.finrank F (K.submodule.comap H.submodule.subtype) = Module.finrank F K.submodule := by
  have h := ((K.submodule.comap H.submodule.subtype).equivMapOfInjective H.submodule.subtype
    Subtype.val_injective).finrank_eq
  rwa [map_comap_subtype_eq hKH] at h

private lemma exists_hyperplane_containing {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {H K : Projectivization.Subspace F V}
    (hKH : K ≤ H) (hlt : Module.finrank F K.submodule < Module.finrank F H.submodule) :
    ∃ W : Projectivization.Subspace F V, K ≤ W ∧ W ≤ H ∧
      Module.finrank F W.submodule = Module.finrank F H.submodule - 1 := by
  have hfin : FiniteDimensional F H.submodule := Module.finite_of_finrank_pos (by omega)
  let K' := K.submodule.comap H.submodule.subtype
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K'
  have hfr_add : Module.finrank F K' + Module.finrank F C = Module.finrank F H.submodule := by
    have := (Submodule.finrank_sup_add_finrank_inf_eq K' C).symm
    rw [hKC.sup_eq_top, hKC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
    exact this
  have hCpos : 0 < Module.finrank F C := by rw [finrank_comap_subtype_eq hKH] at hfr_add; omega
  let b := Module.finBasisOfFinrankEq F C (rfl : Module.finrank F C = Module.finrank F C)
  let i0 : Fin (Module.finrank F C) := ⟨0, hCpos⟩
  let C' : Submodule F H.submodule := Submodule.span F
    (Set.range fun j : {j : Fin (Module.finrank F C) // j ≠ i0} ↦ (b j.1 : H.submodule))
  let W' : Submodule F H.submodule := K' ⊔ C'
  let W := (W'.map H.submodule.subtype).projectivization
  have hW_sub : W.submodule = W'.map H.submodule.subtype :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  have hKW : K ≤ W := by
    rw [← Projectivization.Subspace.submodule.le_iff_le, hW_sub, ← map_comap_subtype_eq hKH]
    exact Submodule.map_mono le_sup_left
  have hWH : W ≤ H := by
    rw [← Projectivization.Subspace.submodule.le_iff_le, hW_sub]
    exact Submodule.map_subtype_le _ _
  have hcompl_b0 : IsCompl W' (F ∙ (b i0 : H.submodule)) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; rintro x hxW hxb
      obtain ⟨k, hk, c', hc', rfl⟩ := Submodule.mem_sup.mp hxW
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hxb
      have hk0 : k = 0 := by
        have hkc : k ∈ K' ⊓ C := ⟨hk, by
          have : k = α • (b i0 : H.submodule) - c' := by rw [hα]; abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (b i0).2)
            (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b j.1).2) hc')⟩
        rwa [hKC.inf_eq_bot, Submodule.mem_bot] at hkc
      rw [hk0, zero_add] at hα
      have hc'C : (⟨c', Submodule.span_le.mpr
            (by rintro _ ⟨j, rfl⟩; exact (b j.1).2) hc'⟩ : C) ∈
          Submodule.span F
            (Set.range fun j : {j : Fin (Module.finrank F C) // j ≠ i0} ↦ b j.1) := by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hc'
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨g, Subtype.ext <| by simpa [Submodule.coe_sum] using hg⟩
      have hα0 : α = 0 := by
        by_contra hne
        have hb0 : b i0 ∈ Submodule.span F
            (Set.range fun j : {j : Fin (Module.finrank F C) // j ≠ i0} ↦ b j.1) := by
          have hmem : α⁻¹ • (⟨c', _⟩ : C) ∈ Submodule.span F
              (Set.range fun j : {j : Fin (Module.finrank F C) // j ≠ i0} ↦ b j.1) :=
            Submodule.smul_mem _ α⁻¹ hc'C
          convert hmem using 1
          apply Subtype.ext; change (b i0 : H.submodule) = α⁻¹ • c'
          rw [← hα, smul_smul, inv_mul_cancel₀ hne, one_smul]
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb0
        have hsum : ∑ j : Fin (Module.finrank F C),
            (if hj : j = i0 then (1 : F) else -if hj2 : j ≠ i0 then g ⟨j, hj2⟩ else 0) •
              b j = 0 := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, dite_eq_left rfl, one_smul]
          have ht : (∑ x : {j : Fin (Module.finrank F C) // j ≠ i0},
              (if hj : x.1 = i0 then (1 : F)
                else -if hj2 : x.1 ≠ i0 then g ⟨x.1, hj2⟩ else 0) • b x.1) =
              -(∑ x : {j : Fin (Module.finrank F C) // j ≠ i0}, g x • b x.1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [dite_eq_right x.2, dite_eq_left x.2, neg_smul]
          rw [ht, ← hg, add_neg_cancel]
        have := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum i0
        simp at this
      rw [hk0, zero_add, ← hα, hα0, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hxKC : x ∈ K' ⊔ C := hKC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hxKC
      have hc_eq : (⟨c, hc⟩ : C) = ∑ j, b.repr ⟨c, hc⟩ j • b j := (b.sum_repr ⟨c, hc⟩).symm
      have hc_split : c = b.repr ⟨c, hc⟩ i0 • (b i0 : H.submodule) +
          ∑ j : {j : Fin (Module.finrank F C) // j ≠ i0},
            b.repr ⟨c, hc⟩ j.1 • (b j.1 : H.submodule) := by
        have := congrArg Subtype.val hc_eq
        rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ b.repr ⟨c, hc⟩ j • b j) i0] at this
        simpa [Submodule.coe_sum] using this
      rw [hc_split, show k + (b.repr ⟨c, hc⟩ i0 • (b i0 : H.submodule) +
          ∑ j : {j // j ≠ i0}, b.repr ⟨c, hc⟩ j.1 • (b j.1 : H.submodule)) =
          (k + ∑ j : {j // j ≠ i0}, b.repr ⟨c, hc⟩ j.1 • (b j.1 : H.submodule)) +
          b.repr ⟨c, hc⟩ i0 • (b i0 : H.submodule) by abel]
      refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr ⟨k, hk, _,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
        rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, rfl⟩
  have hW_fr : Module.finrank F W' + 1 = Module.finrank F H.submodule := by
    have hsum := (Submodule.finrank_sup_add_finrank_inf_eq W' (F ∙ (b i0 : H.submodule))).symm
    rw [hcompl_b0.sup_eq_top, hcompl_b0.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_span_singleton (fun h0 ↦ b.ne_zero i0 (Subtype.ext h0))] at hsum
    exact hsum
  refine ⟨W, hKW, hWH, ?_⟩
  rw [hW_sub, (W'.equivMapOfInjective H.submodule.subtype Subtype.val_injective).finrank_eq.symm]
  omega

private lemma mem_joinLine_swap {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {a b v : ℙ F V} (hv : v ∈ joinLine a b) (hva : v ≠ a) (hba : b ≠ a) :
    b ∈ joinLine a v := by
  have hfin : FiniteDimensional F (joinLine a b).submodule :=
    Module.finite_of_finrank_eq_succ (finrank_submodule_joinLine_eq_two_iff.mpr hba.symm)
  have heq : joinLine a v = joinLine a b := subspace_eq_of_le_of_finrank_eq
    (joinLine_le_iff.mpr ⟨mem_joinLine_left _ _, hv⟩)
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hva.symm,
      finrank_submodule_joinLine_eq_two_iff.mpr hba.symm])
  exact heq ▸ mem_joinLine_right a b

private lemma eq_of_mem_joinLine_self {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {x y : ℙ F V} (hx : x ∈ joinLine y y) : x = y := by
  rw [joinLine_self] at hx
  exact mem_joinLine_self_iff.mp (by simpa [joinLine_self] using hx)

private lemma linearIndependent_of_independent {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {X : ι → ℙ F V} (hX : Independent X) {x : ι → V} (hx0 : ∀ k, x k ≠ 0)
    (hmk : ∀ k, Projectivization.mk F (x k) (hx0 k) = X k) : LinearIndependent F x := by
  choose u hu using fun k ↦ exists_smul_eq_mk_rep F (x k) (hx0 k)
  have hrep : x = fun k ↦ (u k)⁻¹ • (X k).rep := by
    ext k; rw [← hmk k, ← hu k, inv_smul_smul]
  rw [hrep]
  exact (independent_iff.mp hX).units_smul fun k ↦ (u k)⁻¹

private lemma submodule_span_image_eq_span_lift {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} {x : Fin n → V} {hx0 : ∀ k, x k ≠ 0} {X : Fin n → ℙ F V}
    (hmk : ∀ k, Projectivization.mk F (x k) (hx0 k) = X k) (S : Finset (Fin n)) :
    (Projectivization.Subspace.span (X '' (S : Set (Fin n)))).submodule =
      Submodule.span F (Set.range fun k : S ↦ x k.1) := by
  choose u hu using fun k ↦ exists_smul_eq_mk_rep F (x k) (hx0 k)
  rw [Projectivization.Subspace.submodule_span_eq_span_rep]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨k, hkS, rfl⟩, rfl⟩
    rw [← hmk k, ← hu k, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkS⟩, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    have hxk : x k.1 = (u k.1)⁻¹ • (X k.1).rep := by rw [← hmk k.1, ← hu k.1, inv_smul_smul]
    dsimp only
    rw [hxk, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X k.1, ⟨k.1, k.2, rfl⟩, rfl⟩)

private lemma subspan_inf_eq_diffSpan {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} {x y : Fin n → V} {hx0 : ∀ k, x k ≠ 0} {hy0 : ∀ k, y k ≠ 0}
    {X Y : Fin n → ℙ F V} (hmkX : ∀ k, Projectivization.mk F (x k) (hx0 k) = X k)
    (hmkY : ∀ k, Projectivization.mk F (y k) (hy0 k) = Y k)
    (hxli : LinearIndependent F x) {v : V} (hv0 : v ≠ 0)
    (hvX : Projectivization.mk F v hv0 ∉ Projectivization.Subspace.span (Set.range X))
    (hxy : ∀ k, y k = x k + v) {S : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∈ S) :
    Projectivization.Subspace.span (X '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (Y '' (S : Set (Fin n))) =
      (Submodule.span F
        (Set.range fun j : {j : Fin n // j ∈ S ∧ j ≠ i₀} ↦ x j.1 - x i₀)).projectivization := by
  classical
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_inf, submodule_span_image_eq_span_lift hmkX S,
    submodule_span_image_eq_span_lift hmkY S, Projectivization.Subspace.submodule.apply_symm_apply]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro z ⟨hzX, hzY⟩
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hzX
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hzY
    have hsum_eq : ∑ k : S, (α k - β k) • x k.1 = (∑ k : S, β k) • v := by
      have hy_eq : ∑ k : S, β k • y k.1 = (∑ k : S, β k • x k.1) + (∑ k : S, β k) • v := by
        simp_rw [hxy, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
      have hbal := (hα.trans hβ.symm).trans hy_eq
      calc ∑ k : S, (α k - β k) • x k.1
          = (∑ k : S, α k • x k.1) - ∑ k : S, β k • x k.1 := by
              simp_rw [sub_smul, Finset.sum_sub_distrib]
        _ = (∑ k : S, β k) • v := by rw [hbal]; abel
    have hβ0 : ∑ k : S, β k = 0 := by
      by_contra hs0
      have hv_mem : v ∈ Submodule.span F (Set.range fun k : S ↦ x k.1) := by
        have hm : (∑ k : S, β k)⁻¹ • ∑ k : S, (α k - β k) • x k.1 ∈
            Submodule.span F (Set.range fun k : S ↦ x k.1) :=
          Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        rwa [hsum_eq, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hm
      have hv_top : Projectivization.mk F v hv0 ∈ Projectivization.Subspace.span (Set.range X) := by
        rw [← Projectivization.Subspace.mem_submodule_iff _ hv0]
        have hrg : Set.range X = X '' (Finset.univ : Finset (Fin n)) := by ext p; simp
        rw [hrg, submodule_span_image_eq_span_lift hmkX Finset.univ]
        refine Submodule.span_mono ?_ hv_mem
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨k.1, Finset.mem_univ _⟩, rfl⟩
      exact hvX hv_top
    rw [hβ0, zero_smul] at hsum_eq
    have hxS : LinearIndependent F (fun k : S ↦ x k.1) := hxli.comp _ Subtype.coe_injective
    have hαβ : ∀ k : S, α k = β k := fun k ↦
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hxS _ hsum_eq k)
    have hα0 : ∑ k : S, α k = 0 := by
      rw [Finset.sum_congr rfl fun k _ ↦ hαβ k]; exact hβ0
    have hα_split : α ⟨i₀, hi₀⟩ = -∑ k : {k : S // k ≠ ⟨i₀, hi₀⟩}, α k.1 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne α ⟨i₀, hi₀⟩] at hα0
      exact eq_neg_of_add_eq_zero_left hα0
    let e : {k : S // k ≠ ⟨i₀, hi₀⟩} ≃ {j : Fin n // j ∈ S ∧ j ≠ i₀} :=
      ⟨fun k ↦ ⟨k.1.1, k.1.2, fun h ↦ k.2 (Subtype.ext h)⟩,
       fun j ↦ ⟨⟨j.1, j.2.1⟩, fun h ↦ j.2.2 (congrArg Subtype.val h)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hz_eq : z = ∑ j : {j : Fin n // j ∈ S ∧ j ≠ i₀}, α (e.symm j).1 • (x j.1 - x i₀) := by
      calc z = ∑ k : S, α k • x k.1 := hα.symm
        _ = α ⟨i₀, hi₀⟩ • x i₀ + ∑ k : {k : S // k ≠ ⟨i₀, hi₀⟩}, α k.1 • x k.1.1 :=
              Fintype.sum_eq_add_sum_subtype_ne (fun k : S ↦ α k • x k.1) ⟨i₀, hi₀⟩
        _ = ∑ k : {k : S // k ≠ ⟨i₀, hi₀⟩}, α k.1 • (x k.1.1 - x i₀) := by
              rw [hα_split, neg_smul, Finset.sum_smul, add_comm, ← sub_eq_add_neg,
                ← Finset.sum_sub_distrib]
              simp only [smul_sub]
        _ = ∑ j : {j : Fin n // j ∈ S ∧ j ≠ i₀}, α (e.symm j).1 • (x j.1 - x i₀) := by
              refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (e.sum_comp _)
              simp [e]
    rw [hz_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    refine ⟨Submodule.sub_mem _ (Submodule.subset_span ⟨⟨j.1, j.2.1⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩), ?_⟩
    dsimp only
    rw [show x j.1 - x i₀ = y j.1 - y i₀ by rw [hxy j.1, hxy i₀]; abel]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨j.1, j.2.1⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩)

private lemma center_notMem_span_of_span_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V} {A B : Fin n → ℙ F V}
    (hA : SemiSimplex H n A) (hB : SemiSimplex H n B)
    (hspan : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B))
    {V₀ : ℙ F V} (hV : ∀ k, V₀ ∈ joinLine (A k) (B k))
    (hVA : ∀ k, A k ≠ V₀) : V₀ ∉ Projectivization.Subspace.span (Set.range A) := by
  intro hmem
  have hle : Projectivization.Subspace.span (Set.range B) ≤
      Projectivization.Subspace.span (Set.range A) := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨k, rfl⟩
    have hBA : B k ≠ A k := fun h ↦ hVA k (by
      have hk := hV k; rw [h] at hk; exact (eq_of_mem_joinLine_self hk).symm)
    have hBk := mem_joinLine_swap (hV k) (hVA k).symm hBA
    exact joinLine_le_iff.mpr
      ⟨Projectivization.Subspace.subset_span _ (Set.mem_range_self k), hmem⟩ hBk
  have hfin : FiniteDimensional F (Projectivization.Subspace.span (Set.range A)).submodule :=
    Module.finite_of_finrank_pos (by rw [(semiSimplex_finrank hA).2.1]; omega)
  exact hspan (subspace_eq_of_le_of_finrank_eq hle
    ((semiSimplex_finrank hB).2.1.trans (semiSimplex_finrank hA).2.1.symm)).symm

private lemma collinear_persp_normalized_lifts {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} {V₁ V₂ V₃ : ℙ F V} {A B C : Fin n → ℙ F V}
    (h12 : V₁ ≠ V₂) (h13 : V₁ ≠ V₃) (h23 : V₂ ≠ V₃) (hcol : V₃ ∈ joinLine V₁ V₂)
    (hAB : ∀ k, V₁ ∈ joinLine (A k) (B k)) (hBC : ∀ k, V₂ ∈ joinLine (B k) (C k))
    (hAC : ∀ k, V₃ ∈ joinLine (A k) (C k))
    (havoid : ∀ k, A k ∉ joinLine V₁ V₂ ∧ B k ∉ joinLine V₁ V₂ ∧ C k ∉ joinLine V₁ V₂) :
    ∃ (v₁ v₂ : V) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₁ + v₂ ≠ 0)
      (a b c : Fin n → V) (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0) (hc : ∀ k, c k ≠ 0),
      Projectivization.mk F v₁ hv₁ = V₁ ∧ Projectivization.mk F v₂ hv₂ = V₂ ∧
      Projectivization.mk F (v₁ + v₂) hv₃ = V₃ ∧
      (∀ k, Projectivization.mk F (a k) (ha k) = A k) ∧
      (∀ k, Projectivization.mk F (b k) (hb k) = B k) ∧
      (∀ k, Projectivization.mk F (c k) (hc k) = C k) ∧
      (∀ k, b k = a k + v₁) ∧ (∀ k, c k = a k + v₁ + v₂) := by
  have hV3_sup : V₃.rep ∈ (F ∙ V₁.rep) ⊔ (F ∙ V₂.rep) := by
    rw [← Projectivization.submodule_mk _ V₁.rep_ne_zero,
      ← Projectivization.submodule_mk _ V₂.rep_ne_zero, V₁.mk_rep, V₂.mk_rep,
      ← Projectivization.submodule_joinLine, Projectivization.Subspace.mem_submodule_iff _
        V₃.rep_ne_zero, V₃.mk_rep]
    exact hcol
  obtain ⟨_, hu, _, hw, hv3⟩ := Submodule.mem_sup.mp hV3_sup
  obtain ⟨α₀, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β₀, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hα₀ : α₀ ≠ 0 := fun h ↦ h23 <| by
    rw [h, zero_smul, zero_add] at hv3
    have hβ0 : β₀ ≠ 0 := fun hβ ↦ V₃.rep_ne_zero (by rw [← hv3, hβ, zero_smul])
    have hm := (Projectivization.mk_eq_mk_iff' F V₂.rep V₃.rep V₂.rep_ne_zero V₃.rep_ne_zero).mpr
      ⟨β₀⁻¹, by rw [← hv3, smul_smul, inv_mul_cancel₀ hβ0, one_smul]⟩
    simpa only [V₂.mk_rep, V₃.mk_rep] using hm
  have hβ₀ : β₀ ≠ 0 := fun h ↦ h13 <| by
    rw [h, zero_smul, add_zero] at hv3
    have hm := (Projectivization.mk_eq_mk_iff' F V₁.rep V₃.rep V₁.rep_ne_zero V₃.rep_ne_zero).mpr
      ⟨α₀⁻¹, by rw [← hv3, smul_smul, inv_mul_cancel₀ hα₀, one_smul]⟩
    simpa only [V₁.mk_rep, V₃.mk_rep] using hm
  let v₁ : V := α₀ • V₁.rep
  let v₂ : V := β₀ • V₂.rep
  have hv₁0 : v₁ ≠ 0 := smul_ne_zero hα₀ V₁.rep_ne_zero
  have hv₂0 : v₂ ≠ 0 := smul_ne_zero hβ₀ V₂.rep_ne_zero
  have hv₁mk : Projectivization.mk F v₁ hv₁0 = V₁ := by
    conv_rhs => rw [← V₁.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ V₁.rep_ne_zero).mpr ⟨α₀, rfl⟩
  have hv₂mk : Projectivization.mk F v₂ hv₂0 = V₂ := by
    conv_rhs => rw [← V₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ V₂.rep_ne_zero).mpr ⟨β₀, rfl⟩
  have hv₁₂0 : v₁ + v₂ ≠ 0 := by
    change α₀ • V₁.rep + β₀ • V₂.rep ≠ 0; rw [hv3]; exact V₃.rep_ne_zero
  have hv₃mk : Projectivization.mk F (v₁ + v₂) hv₁₂0 = V₃ := by
    conv_rhs => rw [← V₃.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ V₃.rep_ne_zero).mpr
      ⟨1, by rw [one_smul]; exact hv3.symm⟩
  have hv12_li : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : g 0 • v₁ + g 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hv12 : V₁ = V₂ := by
        rw [← hv₁mk, ← hv₂mk]
        exact (Projectivization.mk_eq_mk_iff' F v₁ v₂ hv₁0 hv₂0).mpr
          ⟨-((g 0)⁻¹ * g 1), by
            have := congrArg ((g 0)⁻¹ • ·) hg'
            simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at this
            rw [eq_neg_of_add_eq_zero_left this, neg_smul]⟩
      exact h12 hv12
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg'
      exact (smul_eq_zero_iff_left hv₂0).mp hg'
    intro i; fin_cases i <;> [exact hg0; exact hg1]
  have hshift : ∀ k : Fin n, ∃ (a b c : V) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0),
      Projectivization.mk F a ha = A k ∧ Projectivization.mk F b hb = B k ∧
      Projectivization.mk F c hc = C k ∧ b = a + v₁ ∧ c = a + v₁ + v₂ := fun k ↦ by
    have hAk_l := (havoid k).1; have hBk_l := (havoid k).2.1; have hCk_l := (havoid k).2.2
    have hBk_AB : B k ∈ joinLine (A k) V₁ :=
      mem_joinLine_swap (hAB k) (fun he ↦ hAk_l (he ▸ Projectivization.mem_joinLine_left _ _))
        fun he ↦ hAk_l (by
          have h := hAB k; rw [he] at h
          exact eq_of_mem_joinLine_self h ▸ Projectivization.mem_joinLine_left _ _)
    have hCk_BC : C k ∈ joinLine (B k) V₂ :=
      mem_joinLine_swap (hBC k) (fun he ↦ hBk_l (he ▸ Projectivization.mem_joinLine_right _ _))
        fun he ↦ hBk_l (by
          have h := hBC k; rw [he] at h
          exact eq_of_mem_joinLine_self h ▸ Projectivization.mem_joinLine_right _ _)
    have mem_join_rep : ∀ {x y : V} {hx : x ≠ 0} {hy : y ≠ 0} {z : ℙ F V},
        z ∈ joinLine (Projectivization.mk F x hx) (Projectivization.mk F y hy) →
        z ≠ Projectivization.mk F y hy →
        ∃ (z' : V) (hz' : z' ≠ 0) (r : F), Projectivization.mk F z' hz' = z ∧ z' = x + r • y := by
      intro x y hx hy z hzm hzne
      rw [← z.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ z.rep_ne_zero,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk, Submodule.mem_sup] at hzm
      obtain ⟨_, hu1, _, hu2, hsum⟩ := hzm
      obtain ⟨l₁, rfl⟩ := Submodule.mem_span_singleton.mp hu1
      obtain ⟨l₂, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      have hl₁ : l₁ ≠ 0 := fun h ↦ hzne <| by
        rw [h, zero_smul, zero_add] at hsum
        have hm := (Projectivization.mk_eq_mk_iff' F z.rep y z.rep_ne_zero hy).mpr
          ⟨l₂, by rw [← hsum]⟩
        rwa [z.mk_rep] at hm
      refine ⟨l₁⁻¹ • z.rep, smul_ne_zero (inv_ne_zero hl₁) z.rep_ne_zero, l₁⁻¹ * l₂, ?_, ?_⟩
      · have hmk := (Projectivization.mk_eq_mk_iff' F (l₁⁻¹ • z.rep) z.rep
          (smul_ne_zero (inv_ne_zero hl₁) z.rep_ne_zero) z.rep_ne_zero).mpr ⟨l₁⁻¹, rfl⟩
        rwa [z.mk_rep] at hmk
      · rw [← hsum, smul_add, smul_smul, inv_mul_cancel₀ hl₁, one_smul, smul_smul]
    obtain ⟨b0, hb0, αk, hmkB0, hb0eq⟩ := mem_join_rep (x := (A k).rep) (y := v₁)
      (by rw [(A k).mk_rep, hv₁mk]; exact hBk_AB)
      (fun h ↦ hBk_l (by rw [h, hv₁mk]; exact Projectivization.mem_joinLine_left V₁ V₂))
    obtain ⟨c0, hc0, βk, hmkC0, hc0eq⟩ := mem_join_rep (x := b0) (y := v₂)
      (by rw [hmkB0, hv₂mk]; exact hCk_BC)
      (fun h ↦ hCk_l (by rw [h, hv₂mk]; exact Projectivization.mem_joinLine_right V₁ V₂))
    have hV3_AC : V₃ ∈ joinLine (A k) (C k) := hAC k
    rw [← (A k).mk_rep, ← hmkC0, ← hv₃mk, ← Projectivization.Subspace.mem_submodule_iff _
      hv₁₂0, Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk, Submodule.mem_sup] at hV3_AC
    obtain ⟨_, huA, _, huC, hsumV3⟩ := hV3_AC
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp huA
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp huC
    have hrew : (s + t) • (A k).rep + (t * αk) • v₁ + (t * βk) • v₂ = v₁ + v₂ := by
      calc (s + t) • (A k).rep + (t * αk) • v₁ + (t * βk) • v₂
          = s • (A k).rep + t • (b0 + βk • v₂) := by
              rw [hb0eq]; simp only [add_smul, smul_add, smul_smul, add_assoc]
        _ = s • (A k).rep + t • c0 := by rw [← hc0eq]
        _ = v₁ + v₂ := hsumV3
    have hst : s + t = 0 := by
      by_contra hne
      have hAk_mem : (A k).rep ∈ (F ∙ v₁) ⊔ (F ∙ v₂) := by
        have hlin : (s + t) • (A k).rep = (1 - t * αk) • v₁ + (1 - t * βk) • v₂ := by
          calc (s + t) • (A k).rep
              = ((s + t) • (A k).rep + (t * αk) • v₁ + (t * βk) • v₂) -
                  (t * αk) • v₁ - (t * βk) • v₂ := by abel
            _ = (v₁ + v₂) - (t * αk) • v₁ - (t * βk) • v₂ := by rw [hrew]
            _ = (1 - t * αk) • v₁ + (1 - t * βk) • v₂ := by
                  rw [sub_smul, sub_smul, one_smul, one_smul]; abel
        have hAeq : (A k).rep = (s + t)⁻¹ • ((s + t) • (A k).rep) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hAeq, hlin]; simp only [smul_add, smul_smul]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
      exact hAk_l (by
        rw [← hv₁mk, ← hv₂mk, ← (A k).mk_rep,
          ← Projectivization.Subspace.mem_submodule_iff _ (A k).rep_ne_zero,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_mk]
        exact hAk_mem)
    rw [hst, zero_smul, zero_add] at hrew
    have hcoeff : ((t * αk - 1) • v₁ + (t * βk - 1) • v₂) = 0 := by
      calc (t * αk - 1) • v₁ + (t * βk - 1) • v₂
          = ((t * αk) • v₁ + (t * βk) • v₂) - (v₁ + v₂) := by
              rw [sub_smul, sub_smul, one_smul, one_smul]; abel
        _ = 0 := by rw [← hrew]; abel
    have hli_sum := Fintype.linearIndependent_iff.mp hv12_li ![t * αk - 1, t * βk - 1]
      (by simpa [Fin.sum_univ_two] using hcoeff)
    have hta : t * αk = 1 := sub_eq_zero.mp (by simpa using hli_sum 0)
    have htb : t * βk = 1 := sub_eq_zero.mp (by simpa using hli_sum 1)
    have ht0 : t ≠ 0 := fun h ↦ by simp [h] at hta
    refine ⟨t • (A k).rep, t • b0, t • c0, smul_ne_zero ht0 (A k).rep_ne_zero, smul_ne_zero ht0 hb0,
      smul_ne_zero ht0 hc0,
      by conv_rhs => rw [← (A k).mk_rep]
         exact (Projectivization.mk_eq_mk_iff' F _ _ _ (A k).rep_ne_zero).mpr ⟨t, rfl⟩,
      by conv_rhs => rw [← hmkB0]
         exact (Projectivization.mk_eq_mk_iff' F _ _ _ hb0).mpr ⟨t, rfl⟩,
      by conv_rhs => rw [← hmkC0]
         exact (Projectivization.mk_eq_mk_iff' F _ _ _ hc0).mpr ⟨t, rfl⟩,
      by rw [hb0eq, smul_add, smul_smul, hta, one_smul],
      by simp only [hc0eq, hb0eq, smul_add, smul_smul, hta, htb, one_smul]⟩
  choose a b c ha hb hc hmka hmkb hmkc hbeq hceq using hshift
  exact ⟨v₁, v₂, hv₁0, hv₂0, hv₁₂0, a, b, c, ha, hb, hc, hv₁mk, hv₂mk, hv₃mk,
    hmka, hmkb, hmkc, hbeq, hceq⟩

private lemma arc_section_notMem_joinLine012 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {c : Fin (n + 3)} (hc : c.1 < 3) (k : Fin n) :
    hyperplaneSectionPoint H (Γ c) (Γ ⟨k.1 + 3, by omega⟩) ∉
      joinLine (hyperplaneSectionPoint H (Γ 0) (Γ 1))
        (hyperplaneSectionPoint H (Γ 1) (Γ 2)) := by
  classical
  intro hmem
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let S3 : Finset (Fin (n + 3)) := {0, 1, 2}
  let x : Fin (n + 3) := ⟨k.1 + 3, by omega⟩
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at this
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at this
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at this
  have hS3c : S3.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hxS3 : x ∉ S3 := fun h ↦ by
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · have := congrArg Fin.val h; change k.1 + 3 = 0 at this; omega
    · have := congrArg Fin.val h
      simp [x, Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at this
    · have := congrArg Fin.val h
      simp [x, Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at this
  have hcS3 : c ∈ S3 := by
    interval_cases hc' : c.1
    · rw [show c = 0 from Fin.ext (by simp [hc'])]; exact Finset.mem_insert_self _ _
    · rw [show c = 1 from Fin.ext (by simp [hc', Nat.mod_eq_of_lt (by omega : 1 < n + 3)])]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [show c = 2 from Fin.ext (by simp [hc', Nat.mod_eq_of_lt (by omega : 2 < n + 3)])]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcx : c ≠ x := fun h ↦ hxS3 (h ▸ hcS3)
  have hline : joinLine (hyperplaneSectionPoint H (Γ 0) (Γ 1))
      (hyperplaneSectionPoint H (Γ 1) (Γ 2)) ≤
      Projectivization.Subspace.span (Γ '' (S3 : Set (Fin (n + 3)))) :=
    joinLine_le_iff.mpr
      ⟨joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨0, by simp [S3], rfl⟩,
          Projectivization.Subspace.subset_span (Γ '' _) ⟨1, by simp [S3], rfl⟩⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne h01) (hΓH 0)),
        joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨1, by simp [S3], rfl⟩,
          Projectivization.Subspace.subset_span (Γ '' _) ⟨2, by simp [S3], rfl⟩⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne h12) (hΓH 1))⟩
  have hjl : joinLine (Γ c) (hyperplaneSectionPoint H (Γ c) (Γ x)) ≤
      Projectivization.Subspace.span (Γ '' (S3 : Set (Fin (n + 3)))) :=
    joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨c, hcS3, rfl⟩, hline hmem⟩
  rw [joinLine_left_hyperplaneSectionPoint hHq (hΓ.injective.ne hcx) (hΓH c)] at hjl
  have hx_mem : Γ x ∈ Projectivization.Subspace.span (Γ '' (S3 : Set (Fin (n + 3)))) :=
    hjl (mem_joinLine_right _ _)
  let S4 := insert x S3
  have hS4c : S4.card = 4 := by rw [Finset.card_insert_of_notMem hxS3, hS3c]
  have hsp_eq : Projectivization.Subspace.span (Γ '' (S4 : Set (Fin (n + 3)))) =
      Projectivization.Subspace.span (Γ '' (S3 : Set (Fin (n + 3)))) := by
    refine le_antisymm (Projectivization.Subspace.span_le_subspace_iff.mpr ?_)
      (Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))))
    rintro _ ⟨y, hy, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy3
    · exact hx_mem
    · exact Projectivization.Subspace.subset_span (Γ '' _) ⟨y, hy3, rfl⟩
  have h4 := hΓ.finrank_span_image (by rw [hS4c]; omega)
  have h3 := hΓ.finrank_span_image (by rw [hS3c]; omega)
  rw [hsp_eq, h3, hS4c, hS3c] at h4
  omega

end Helpers

/-! ### Collinear Centers for Three Semi-Simplexes -/

section CollinearPerspectivityCenters

/-- Inside `X_n` (`2 ≤ n`), three `n`-semi-simplexes `A, B, C` (`k ↦ (0, k+3), (1, k+3), (2, k+3)`)
pairwise perspective from the three collinear centers `(0, 1), (1, 2), (0, 2)` share the common
`(n - 2)`-axis `K_Z = span (Γ '' {3..n+2}) ⊓ H` (`finrank = n - 1`, equivalently spanned by
`{(3, 4), ..., (3, n+2)}`) for every corresponding `t`-subspace intersection and every edge
intersection, inside a common hyperplane `W ≤ H`. -/
theorem section_collinear_semiSimplexes_perspective {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    let A : Fin n → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ ⟨k.1 + 3, by omega⟩)
    let B : Fin n → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ ⟨k.1 + 3, by omega⟩)
    let C : Fin n → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 2) (Γ ⟨k.1 + 3, by omega⟩)
    let V₁ := hyperplaneSectionPoint H (Γ 0) (Γ 1)
    let V₂ := hyperplaneSectionPoint H (Γ 1) (Γ 2)
    let V₃ := hyperplaneSectionPoint H (Γ 0) (Γ 2)
    let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 3 ≤ k.1)
    let K_Z := Projectivization.Subspace.span (Γ '' (SZ : Set (Fin (n + 3)))) ⊓ H
    SemiSimplex H n A ∧ SemiSimplex H n B ∧ SemiSimplex H n C ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range B) ∧
      Projectivization.Subspace.span (Set.range B) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      V₁ ∈ H ∧ V₂ ∈ H ∧ V₃ ∈ H ∧ V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧ V₃ ∈ joinLine V₁ V₂ ∧
      (∀ k, A k ∉ joinLine V₁ V₂ ∧ B k ∉ joinLine V₁ V₂ ∧ C k ∉ joinLine V₁ V₂) ∧
      (∀ k, V₁ ∈ joinLine (A k) (B k)) ∧ (∀ k, V₂ ∈ joinLine (B k) (C k)) ∧
      (∀ k, V₃ ∈ joinLine (A k) (C k)) ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) = K_Z ∧
      Projectivization.Subspace.span (Set.range B) ⊓
        Projectivization.Subspace.span (Set.range C) = K_Z ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range C) = K_Z ∧
      Module.finrank F K_Z.submodule = n - 1 ∧ projDim K_Z = (n : ℤ) - 2 ∧
      K_Z = Projectivization.Subspace.span (Set.range fun j : Fin (n - 1) ↦
        hyperplaneSectionPoint H (Γ 3) (Γ ⟨j.1 + 4, by omega⟩)) ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        let S_Γ : Finset (Fin (n + 3)) := S.image (fun k ↦ ⟨k.1 + 3, by omega⟩)
        let K_S := Projectivization.Subspace.span (Γ '' (S_Γ : Set (Fin (n + 3)))) ⊓ H
        Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin n))) = K_S ∧
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin n))) = K_S ∧
        Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin n))) = K_S ∧
        Module.finrank F K_S.submodule = S.card - 1 ∧ K_S ≤ K_Z) ∧
      (∀ a b : Fin n, a ≠ b →
        hyperplaneSectionPoint H (Γ ⟨a.1 + 3, by omega⟩) (Γ ⟨b.1 + 3, by omega⟩) ∈
          K_Z ⊓ joinLine (A a) (A b) ⊓ joinLine (B a) (B b) ⊓ joinLine (C a) (C b)) ∧
      ∃ W : Projectivization.Subspace F V,
        K_Z ≤ W ∧ W ≤ H ∧ Module.finrank F W.submodule = n := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 3 ≤ k.1)
  have hSZc : SZ.card = n := by
    rw [← Fintype.card_coe]
    let f : SZ → Fin n := fun k ↦ ⟨k.1.1 - 3, by have := k.1.isLt; omega⟩
    let g : Fin n → SZ := fun b ↦
      ⟨⟨b.1 + 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin n)
  have h0v : (0 : Fin (n + 3)).1 = 0 := rfl
  have h1v : (1 : Fin (n + 3)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
  have h2v : (2 : Fin (n + 3)).1 = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
  have h3v : (3 : Fin (n + 3)).1 = 3 := by simp [Nat.mod_eq_of_lt (by omega : 3 < n + 3)]
  have h01 : (0 : Fin (n + 3)) ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [h0v, h1v] at this; omega
  have h02 : (0 : Fin (n + 3)) ≠ 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [h0v, h2v] at this; omega
  have h12 : (1 : Fin (n + 3)) ≠ 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [h1v, h2v] at this; omega
  have pair_sub : ∀ (T : Finset (Fin n)) (hT2 : 2 ≤ T.card) (i j : Fin (n + 3)),
      i.1 < 3 → j.1 < 3 → i ≠ j →
      let T_Γ : Finset (Fin (n + 3)) := T.image (fun k ↦ ⟨k.1 + 3, by omega⟩)
      Projectivization.Subspace.span
          ((fun k ↦ hyperplaneSectionPoint H (Γ i) (Γ ⟨k.1 + 3, by omega⟩)) '' (T : Set (Fin n))) ≠
        Projectivization.Subspace.span
          ((fun k ↦ hyperplaneSectionPoint H (Γ j) (Γ ⟨k.1 + 3, by omega⟩)) ''
            (T : Set (Fin n))) ∧
      Projectivization.Subspace.span
          ((fun k ↦ hyperplaneSectionPoint H (Γ i) (Γ ⟨k.1 + 3, by omega⟩)) '' (T : Set (Fin n))) ⊓
        Projectivization.Subspace.span
          ((fun k ↦ hyperplaneSectionPoint H (Γ j) (Γ ⟨k.1 + 3, by omega⟩)) '' (T : Set (Fin n))) =
        Projectivization.Subspace.span (Γ '' (T_Γ : Set (Fin (n + 3)))) ⊓ H ∧
      Module.finrank F
        (Projectivization.Subspace.span (Γ '' (T_Γ : Set (Fin (n + 3)))) ⊓ H).submodule =
        T.card - 1 := by
    intro T hT2 i j hi3 hj3 hij
    let T_Γ : Finset (Fin (n + 3)) := T.image (fun k ↦ ⟨k.1 + 3, by omega⟩)
    have hT_card : T_Γ.card = T.card := Finset.card_image_of_injective T fun a b h ↦ by
      have hv := congrArg Fin.val h; exact Fin.ext (by simp only at hv; omega)
    have hiT : i ∉ T_Γ := fun h ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      have hv := congrArg Fin.val hk; change k.1 + 3 = i.1 at hv; omega
    have hjT : j ∉ T_Γ := fun h ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      have hv := congrArg Fin.val hk; change k.1 + 3 = j.1 at hv; omega
    let S := insert i (insert j T_Γ)
    have hSc : S.card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hiT]),
        Finset.card_insert_of_notMem hjT, hT_card]
    have hTle : T.card ≤ n := (Finset.card_le_univ T).trans (by simp)
    have hR_eq : (S.erase i).erase j = T_Γ := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hxj, hxi, hx⟩ ↦ hx.resolve_left hxi |>.resolve_left hxj,
        fun hx ↦ ⟨fun h ↦ hjT (h ▸ hx), fun h ↦ hiT (h ▸ hx), Or.inr (Or.inr hx)⟩⟩
    have hcore := arc_subspace_persp_core hn hH hΓ hΓH (S := S) (by rw [hSc]; omega)
      (by rw [hSc]; omega) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hij
    rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, hKRf, hPne, _, _, hmeet, _, _, _, _⟩
    have himg : ∀ c : Fin (n + 3),
        (fun k ↦ hyperplaneSectionPoint H (Γ c) (Γ ⟨k.1 + 3, by omega⟩)) '' (T : Set (Fin n)) =
        Set.range fun r : ((S.erase i).erase j) ↦ hyperplaneSectionPoint H (Γ c) (Γ r.1) := by
      intro c; ext p; constructor
      · rintro ⟨k, hkT, rfl⟩
        exact ⟨⟨⟨k.1 + 3, by omega⟩, by rw [hR_eq]; exact Finset.mem_image_of_mem _ hkT⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        rw [hR_eq] at hx
        obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨k, hkT, rfl⟩
    dsimp only
    rw [himg i, himg j, hmeet]
    have hmet' : Projectivization.Subspace.span (Γ '' (((S.erase i).erase j : Finset _) :
        Set (Fin (n + 3)))) ⊓ H =
        Projectivization.Subspace.span (Γ '' (T_Γ : Set (Fin (n + 3)))) ⊓ H := by rw [hR_eq]
    have hKRf' : Module.finrank F
        (Projectivization.Subspace.span (Γ '' (T_Γ : Set (Fin (n + 3)))) ⊓ H).submodule =
        T.card - 1 := by rw [← hR_eq, hKRf, hSc]; omega
    exact ⟨hPne, hmet', hKRf'⟩
  have pair_core : ∀ (i j : Fin (n + 3)), i.1 < 3 → j.1 < 3 → i ≠ j →
      SemiSimplex H n (fun k ↦ hyperplaneSectionPoint H (Γ i) (Γ ⟨k.1 + 3, by omega⟩)) ∧
      SemiSimplex H n (fun k ↦ hyperplaneSectionPoint H (Γ j) (Γ ⟨k.1 + 3, by omega⟩)) ∧
      (∀ k : Fin n, hyperplaneSectionPoint H (Γ i) (Γ j) ∈
        joinLine (hyperplaneSectionPoint H (Γ i) (Γ ⟨k.1 + 3, by omega⟩))
          (hyperplaneSectionPoint H (Γ j) (Γ ⟨k.1 + 3, by omega⟩))) ∧
      (∀ a b : Fin n, a ≠ b → hyperplaneSectionPoint H (Γ ⟨a.1 + 3, by omega⟩)
          (Γ ⟨b.1 + 3, by omega⟩) ∈
        joinLine (hyperplaneSectionPoint H (Γ i) (Γ ⟨a.1 + 3, by omega⟩))
          (hyperplaneSectionPoint H (Γ i) (Γ ⟨b.1 + 3, by omega⟩)) ⊓
        joinLine (hyperplaneSectionPoint H (Γ j) (Γ ⟨a.1 + 3, by omega⟩))
          (hyperplaneSectionPoint H (Γ j) (Γ ⟨b.1 + 3, by omega⟩))) := by
    intro i j hi3 hj3 hij
    let S := insert i (insert j SZ)
    have hiSZ : i ∉ SZ := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
    have hjSZ : j ∉ SZ := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
    have hSc : S.card = n + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hiSZ]),
        Finset.card_insert_of_notMem hjSZ, hSZc]
    have hR_eq : (S.erase i).erase j = SZ := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hxj, hxi, hx⟩ ↦ hx.resolve_left hxi |>.resolve_left hxj,
        fun hx ↦ ⟨fun h ↦ hjSZ (h ▸ hx), fun h ↦ hiSZ (h ▸ hx), Or.inr (Or.inr hx)⟩⟩
    have hmem_e : ∀ k : Fin n, (⟨k.1 + 3, by omega⟩ : Fin (n + 3)) ∈ (S.erase i).erase j :=
      fun k ↦ by rw [hR_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    have hmem_SZ_3 : ∀ r : (S.erase i).erase j, 3 ≤ r.1.1 := fun r ↦ by
      let x : Fin (n + 3) := r.1; have hx : x ∈ (S.erase i).erase j := r.2
      rw [hR_eq] at hx; exact (Finset.mem_filter.mp hx).2
    let e : Fin n ≃ ((S.erase i).erase j) :=
      ⟨fun k ↦ ⟨⟨k.1 + 3, by omega⟩, hmem_e k⟩,
       fun r ↦ ⟨r.1.1 - 3, by have := r.1.isLt; omega⟩,
       fun k ↦ Fin.ext (by simp),
       fun r ↦ Subtype.ext (Fin.ext (by
         have h3 := hmem_SZ_3 r; change r.1.1 - 3 + 3 = r.1.1; omega))⟩
    rcases arc_subspace_persp_core hn hH hΓ hΓH (S := S) (by rw [hSc]; omega) (by rw [hSc])
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hij with
      ⟨_, _, _, hAi, hBi, _, _, _, _, _, _, _, _, _, _, _, hpe, hed, _⟩
    have hmemH : ∀ c : Fin (n + 3), c.1 < 3 → ∀ k : Fin n,
        hyperplaneSectionPoint H (Γ c) (Γ ⟨k.1 + 3, by omega⟩) ∈ H := fun c hc3 k ↦
      hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne fun h ↦ by
        have hv := congrArg Fin.val h; change c.1 = k.1 + 3 at hv; omega) (hΓH c)
    refine ⟨semiSimplex_iff.mpr ⟨hmemH i hi3, hAi.comp_injective e.injective⟩,
      semiSimplex_iff.mpr ⟨hmemH j hj3, hBi.comp_injective e.injective⟩,
      fun k ↦ hpe (e k), fun a b hab ↦ hed (e a) (e b) (e.injective.ne hab)⟩
  have hc01 := pair_core 0 1 (by omega) (by omega) h01
  have hc12 := pair_core 1 2 (by omega) (by omega) h12
  have hc02 := pair_core 0 2 (by omega) (by omega) h02
  have hSZ_univ : Finset.univ.image (fun k : Fin n ↦ (⟨k.1 + 3, by omega⟩ : Fin (n + 3))) = SZ := by
    ext x; simp only [SZ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk]; simp,
      fun hx ↦ ⟨⟨x.1 - 3, by have := x.isLt; omega⟩, Fin.ext (by simp; omega)⟩⟩
  have hps01 := pair_sub Finset.univ (by simp; omega) 0 1 (by omega) (by omega) h01
  have hps12 := pair_sub Finset.univ (by simp; omega) 1 2 (by omega) (by omega) h12
  have hps02 := pair_sub Finset.univ (by simp; omega) 0 2 (by omega) (by omega) h02
  simp only [Set.image_univ, Finset.coe_univ, hSZ_univ, Finset.card_univ, Fintype.card_fin]
    at hps01 hps12 hps02
  have hcol_012 := hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH h01 h02 h12
  have hV1mem : hyperplaneSectionPoint H (Γ 0) (Γ 1) ∈ H :=
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne h01) (hΓH 0)
  have hV2mem : hyperplaneSectionPoint H (Γ 1) (Γ 2) ∈ H :=
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne h12) (hΓH 1)
  have hV3mem : hyperplaneSectionPoint H (Γ 0) (Γ 2) ∈ H :=
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne h02) (hΓH 0)
  have hsec_KZ := section_subset_finrank (t := n - 1) (by omega) (by omega) hH hΓ hΓH
    (show SZ.card = n - 1 + 1 by rw [hSZc]; omega)
  have hKZ_alt : Projectivization.Subspace.span (Γ '' (SZ : Set (Fin (n + 3)))) ⊓ H =
      Projectivization.Subspace.span (Set.range fun j : Fin (n - 1) ↦
        hyperplaneSectionPoint H (Γ 3) (Γ ⟨j.1 + 4, by omega⟩)) := by
    have h3SZ : (3 : Fin (n + 3)) ∈ SZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h3v]⟩
    rw [(hsec_KZ.2.2.2.2 3 h3SZ).1]; congr 1; ext p; simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨x, hxSZ, hx3⟩, rfl⟩
      have hx3le : 3 ≤ x.1 := (Finset.mem_filter.mp hxSZ).2
      have hx4 : 4 ≤ x.1 := by
        have hne : x.1 ≠ 3 := fun h ↦ hx3 (Fin.ext (h.trans h3v.symm))
        omega
      refine ⟨⟨x.1 - 4, by have := x.isLt; omega⟩, ?_⟩
      congr 2; exact Fin.ext (by simp; omega)
    · rintro ⟨j, rfl⟩
      exact ⟨⟨⟨j.1 + 4, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        fun h ↦ by have hv := congrArg Fin.val h; rw [h3v] at hv; simp only at hv; omega⟩, rfl⟩
  obtain ⟨W, hKW, hWH, hWfr⟩ := exists_hyperplane_containing (subspace_inf_le_right _ H)
    (by rw [hsec_KZ.2.2.1, hH.finrank_submodule]; omega)
  refine ⟨hc01.1, hc01.2.1, hc12.2.1, hps01.1, hps12.1, hps02.1, hV1mem, hV2mem, hV3mem,
    hcol_012.2.1, hcol_012.1, hcol_012.2.2.1.symm,
    mem_joinLine_swap hcol_012.2.2.2 hcol_012.2.1.symm hcol_012.1.symm, fun k ↦
      ⟨arc_section_notMem_joinLine012 hn hH hΓ hΓH (by omega) k,
       arc_section_notMem_joinLine012 hn hH hΓ hΓH (by omega) k,
       arc_section_notMem_joinLine012 hn hH hΓ hΓH (by omega) k⟩,
    hc01.2.2.1, hc12.2.2.1, hc02.2.2.1, hps01.2.1, hps12.2.1, hps02.2.1, hsec_KZ.2.2.1,
    by rw [projDim_def, hsec_KZ.2.2.1]; omega, hKZ_alt, fun S hS2 ↦ ?_, fun a b hab ↦ ?_,
    ⟨W, hKW, hWH, by rw [hWfr, hH.finrank_submodule]; omega⟩⟩
  · have p01 := pair_sub S hS2 0 1 (by omega) (by omega) h01
    have p12 := pair_sub S hS2 1 2 (by omega) (by omega) h12
    have p02 := pair_sub S hS2 0 2 (by omega) (by omega) h02
    refine ⟨p01.2.1, p12.2.1, p02.2.1, p01.2.2, subspace_le_inf ((subspace_inf_le_left _ _).trans
      (Projectivization.Subspace.span_le_span (Set.image_mono (Finset.coe_subset.mpr ?_))))
      (subspace_inf_le_right _ _)⟩
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · have hab' : (⟨a.1 + 3, by omega⟩ : Fin (n + 3)) ≠ ⟨b.1 + 3, by omega⟩ := fun h ↦
      hab (Fin.ext (by have hv := congrArg Fin.val h; change a.1 + 3 = b.1 + 3 at hv; omega))
    have hKZ_mem : hyperplaneSectionPoint H (Γ ⟨a.1 + 3, by omega⟩) (Γ ⟨b.1 + 3, by omega⟩) ∈
        Projectivization.Subspace.span (Γ '' (SZ : Set _)) ⊓ H :=
      ⟨joinLine_le_iff.mpr
          ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨_, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, rfl⟩,
            Projectivization.Subspace.subset_span (Γ '' _) ⟨_, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hab') (hΓH _)),
        hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hab') (hΓH _)⟩
    exact ⟨⟨⟨hKZ_mem, (hc01.2.2.2 a b hab).1⟩, (hc01.2.2.2 a b hab).2⟩, (hc12.2.2.2 a b hab).2⟩

/-- Division-ring theorem (`2 ≤ n`): three `n`-semi-simplexes `A, B, C` inside `H` (`Σ_n`)
pairwise perspective from distinct collinear centers `V₁, V₂, V₃` whose vertices avoid
`joinLine V₁ V₂` admit a common `(n - 2)`-axis `K ≤ span A ⊓ span B ⊓ span C` inside a hyperplane
`W ≤ H`, containing a common intersection point of every triple of corresponding edges. -/
theorem semiSimplexes_edge_axis_of_collinear_centers {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : Module.finrank F H.submodule = n + 1) {A B C : Fin n → ℙ F V}
    (hA : SemiSimplex H n A) (hB : SemiSimplex H n B) (hC : SemiSimplex H n C)
    {V₁ V₂ V₃ : ℙ F V} (h12 : V₁ ≠ V₂) (h13 : V₁ ≠ V₃) (h23 : V₂ ≠ V₃)
    (hcol : V₃ ∈ joinLine V₁ V₂) (hAB : ∀ k, V₁ ∈ joinLine (A k) (B k))
    (hBC : ∀ k, V₂ ∈ joinLine (B k) (C k)) (hAC : ∀ k, V₃ ∈ joinLine (A k) (C k))
    (havoid : ∀ k, A k ∉ joinLine V₁ V₂ ∧ B k ∉ joinLine V₁ V₂ ∧ C k ∉ joinLine V₁ V₂) :
    ∃ K W : Projectivization.Subspace F V, K ≤ W ∧ W ≤ H ∧
      Module.finrank F K.submodule = n - 1 ∧ Module.finrank F W.submodule = n ∧
      projDim K = (n : ℤ) - 2 ∧ projDim W = (n : ℤ) - 1 ∧
      V₁ ∈ H ∧ V₂ ∈ H ∧ V₃ ∈ H ∧
      K ≤ Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) ⊓
        Projectivization.Subspace.span (Set.range C) ∧
      ∀ a b : Fin n, a ≠ b →
        ∃ q ∈ K, q ∈ joinLine (A a) (A b) ⊓ joinLine (B a) (B b) ⊓ joinLine (C a) (C b) := by
  classical
  obtain ⟨v₁, v₂, _, _, _, a, b, c, ha, hb, hc, _, _, _, hmka, hmkb, hmkc, hbeq, hceq⟩ :=
    collinear_persp_normalized_lifts h12 h13 h23 hcol hAB hBC hAC havoid
  have hli_a := linearIndependent_of_independent hA.independent ha hmka
  let i0 : Fin n := ⟨0, by omega⟩
  let K' : Submodule F V :=
    Submodule.span F (Set.range fun j : {j : Fin n // j ≠ i0} ↦ a j.1 - a i0)
  let K : Projectivization.Subspace F V := K'.projectivization
  have hKsub : K.submodule = K' := Projectivization.Subspace.submodule.apply_symm_apply _
  have hspan_le : ∀ {x : Fin n → V} {hx0 : ∀ k, x k ≠ 0} {X : Fin n → ℙ F V},
      (∀ k, Projectivization.mk F (x k) (hx0 k) = X k) →
      (∀ j : {j : Fin n // j ≠ i0}, a j.1 - a i0 = x j.1 - x i0) →
      K ≤ Projectivization.Subspace.span (Set.range X) := fun {x} {hx0} {X} hmkX hdiff ↦ by
    rw [← Projectivization.Subspace.submodule.le_iff_le, hKsub]
    refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; dsimp only
    rw [hdiff j]
    have hmem : ∀ k : Fin n,
        x k ∈ (Projectivization.Subspace.span (Set.range X)).submodule := fun k ↦ by
      have hmk' := Projectivization.Subspace.submodule.monotone
        (Projectivization.Subspace.span_le_span
          (Set.singleton_subset_iff.mpr ⟨k, rfl⟩ : {X k} ⊆ Set.range X))
      rw [← hmkX k, Projectivization.Subspace.submodule_span_singleton,
        Projectivization.submodule_mk] at hmk'
      exact hmk' (Submodule.mem_span_singleton_self _)
    exact Submodule.sub_mem _ (hmem j.1) (hmem i0)
  have hKA := hspan_le hmka fun _ ↦ rfl
  have hKB := hspan_le hmkb fun j ↦ by rw [hbeq j.1, hbeq i0]; abel
  have hKC := hspan_le hmkc fun j ↦ by rw [hceq j.1, hceq i0]; abel
  have hli_K : LinearIndependent F (fun j : {j : Fin n // j ≠ i0} ↦ a j.1 - a i0) := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    let f : Fin n → F := fun k ↦ if hk : k = i0 then -(∑ x, g x) else g ⟨k, hk⟩
    have hsum : ∑ k : Fin n, f k • a k = 0 := by
      have ht : ∑ k : {k : Fin n // k ≠ i0}, f k.1 • a k.1 = ∑ k : {k // k ≠ i0}, g k • a k.1 :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [dite_eq_right k.2]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, ht,
        show f i0 = -(∑ x, g x) by simp [f], neg_smul, Finset.sum_smul, add_comm,
        ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      simpa [smul_sub] using hg
    simpa [f, dite_eq_right j.2] using Fintype.linearIndependent_iff.mp hli_a f hsum j.1
  have hKfr : Module.finrank F K.submodule = n - 1 := by
    have hcard : Fintype.card {j : Fin n // j ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i0), Fintype.card_fin]; simp
    rw [hKsub, finrank_span_eq_card hli_K, hcard]
  have hKH : K ≤ H := hKA.trans (semiSimplex_finrank hA).1
  obtain ⟨W, hKW, hWH, hWfr⟩ := exists_hyperplane_containing hKH (by rw [hKfr, hH]; omega)
  have hV1H : V₁ ∈ H := joinLine_le_iff.mpr ⟨hA.mem i0, hB.mem i0⟩ (hAB i0)
  have hV2H : V₂ ∈ H := joinLine_le_iff.mpr ⟨hB.mem i0, hC.mem i0⟩ (hBC i0)
  have hV3H : V₃ ∈ H := joinLine_le_iff.mpr ⟨hV1H, hV2H⟩ hcol
  refine ⟨K, W, hKW, hWH, hKfr, (by rw [hWfr, hH]; omega), by rw [projDim_def, hKfr]; omega,
    by rw [projDim_def, hWfr, hH]; omega, hV1H, hV2H, hV3H,
    subspace_le_inf (subspace_le_inf hKA hKB) hKC, fun x y hxy ↦ ?_⟩
  have hdiff0 : a x - a y ≠ 0 := fun h0 ↦ hxy <| by
    have hsum : ∑ k : Fin n, ((if k = x then (1 : F) else 0) - (if k = y then 1 else 0)) • a k =
        0 := by
      simp [sub_smul, Finset.sum_sub_distrib, sub_eq_zero.mp h0]
    have hx0 := Fintype.linearIndependent_iff.mp hli_a _ hsum x
    simp [hxy] at hx0
  let q := Projectivization.mk F (a x - a y) hdiff0
  have hqK : q ∈ K := by
    rw [← Projectivization.Subspace.mem_submodule_iff _ hdiff0, hKsub]
    have hsub_span : ∀ k : Fin n, a k - a i0 ∈ K' := fun k ↦ by
      by_cases hki : k = i0
      · subst hki; rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hki⟩, rfl⟩
    rw [show a x - a y = (a x - a i0) - (a y - a i0) by abel]
    exact Submodule.sub_mem _ (hsub_span x) (hsub_span y)
  have hqA : q ∈ joinLine (A x) (A y) := by
    rw [← hmka x, ← hmka y]; exact mk_diff_mem_joinLine (Or.inl rfl)
  have hqB : q ∈ joinLine (B x) (B y) := by
    rw [← hmkb x, ← hmkb y]; exact mk_diff_mem_joinLine (Or.inl (by rw [hbeq x, hbeq y]; abel))
  have hqC : q ∈ joinLine (C x) (C y) := by
    rw [← hmkc x, ← hmkc y]; exact mk_diff_mem_joinLine (Or.inl (by rw [hceq x, hceq y]; abel))
  exact ⟨q, hqK, ⟨⟨hqA, hqB⟩, hqC⟩⟩

/-- Full `t`-subspace perspectivity theorem (`2 ≤ n`, arbitrary division ring `F`) for three
`n`-semi-simplexes `A, B, C` in `H` (`Σ_n`) with pairwise distinct spans `span A, span B, span C`,
pairwise perspective from three distinct collinear points `V₁, V₂, V₃` whose vertices avoid
`joinLine V₁ V₂`: all corresponding `t`-subspaces (`2 ≤ S.card`) of `(A, B)`, `(B, C)`, and
`(A, C)` intersect in the exact same `(S.card - 1)`-subspace inside the common `(n - 2)`-axis
`K = span A ⊓ span B = span B ⊓ span C = span A ⊓ span C ≤ W ≤ H`, and each triple of
corresponding edges concurs at a unique point of `K`. -/
theorem semiSimplexes_perspective_of_collinear_centers {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : Module.finrank F H.submodule = n + 1) {A B C : Fin n → ℙ F V}
    (hA : SemiSimplex H n A) (hB : SemiSimplex H n B) (hC : SemiSimplex H n C)
    (hspanAB : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B))
    (hspanBC : Projectivization.Subspace.span (Set.range B) ≠
      Projectivization.Subspace.span (Set.range C))
    (hspanAC : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range C))
    {V₁ V₂ V₃ : ℙ F V} (h12 : V₁ ≠ V₂) (h13 : V₁ ≠ V₃) (h23 : V₂ ≠ V₃)
    (hcol : V₃ ∈ joinLine V₁ V₂) (hAB : ∀ k, V₁ ∈ joinLine (A k) (B k))
    (hBC : ∀ k, V₂ ∈ joinLine (B k) (C k)) (hAC : ∀ k, V₃ ∈ joinLine (A k) (C k))
    (havoid : ∀ k, A k ∉ joinLine V₁ V₂ ∧ B k ∉ joinLine V₁ V₂ ∧ C k ∉ joinLine V₁ V₂) :
    ∃ K W : Projectivization.Subspace F V, K ≤ W ∧ W ≤ H ∧
      Module.finrank F K.submodule = n - 1 ∧ Module.finrank F W.submodule = n ∧
      projDim K = (n : ℤ) - 2 ∧ projDim W = (n : ℤ) - 1 ∧
      V₁ ∈ H ∧ V₂ ∈ H ∧ V₃ ∈ H ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) = K ∧
      Projectivization.Subspace.span (Set.range B) ⊓
        Projectivization.Subspace.span (Set.range C) = K ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range C) = K ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin n))) =
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin n))) ∧
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin n))) =
        Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin n))) ∧
        Module.finrank F (Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin n)))).submodule = S.card - 1 ∧
        Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin n))) ≤ K) ∧
      ∀ a b : Fin n, a ≠ b →
        ∃ q ∈ K,
          joinLine (A a) (A b) ⊓ joinLine (B a) (B b) = Projectivization.Subspace.span {q} ∧
          joinLine (B a) (B b) ⊓ joinLine (C a) (C b) = Projectivization.Subspace.span {q} ∧
          joinLine (A a) (A b) ⊓ joinLine (C a) (C b) = Projectivization.Subspace.span {q} := by
  classical
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₃, a, b, c, ha, hb, hc, hmv₁, hmv₂, hmv₃, hmka, hmkb, hmkc,
    hbeq, hceq⟩ := collinear_persp_normalized_lifts h12 h13 h23 hcol hAB hBC hAC havoid
  have hli_a := linearIndependent_of_independent hA.independent ha hmka
  have hli_b := linearIndependent_of_independent hB.independent hb hmkb
  have hV1A : V₁ ∉ Projectivization.Subspace.span (Set.range A) :=
    center_notMem_span_of_span_ne (by omega) hA hB hspanAB hAB
      (fun k h ↦ (havoid k).1 (h ▸ Projectivization.mem_joinLine_left _ _))
  have hV2B : V₂ ∉ Projectivization.Subspace.span (Set.range B) :=
    center_notMem_span_of_span_ne (by omega) hB hC hspanBC hBC
      (fun k h ↦ (havoid k).2.1 (h ▸ Projectivization.mem_joinLine_right _ _))
  have hV3A : V₃ ∉ Projectivization.Subspace.span (Set.range A) :=
    center_notMem_span_of_span_ne (by omega) hA hC hspanAC hAC
      (fun k h ↦ (havoid k).1 (h ▸ hcol))
  let i0 : Fin n := ⟨0, by omega⟩
  let K' : Submodule F V :=
    Submodule.span F (Set.range fun j : {j : Fin n // j ≠ i0} ↦ a j.1 - a i0)
  let K : Projectivization.Subspace F V := K'.projectivization
  have hKsub : K.submodule = K' := Projectivization.Subspace.submodule.apply_symm_apply _
  have hli_K : LinearIndependent F (fun j : {j : Fin n // j ≠ i0} ↦ a j.1 - a i0) := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    let f : Fin n → F := fun k ↦ if hk : k = i0 then -(∑ x, g x) else g ⟨k, hk⟩
    have hsum : ∑ k : Fin n, f k • a k = 0 := by
      have ht : ∑ k : {k : Fin n // k ≠ i0}, f k.1 • a k.1 = ∑ k : {k // k ≠ i0}, g k • a k.1 :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [dite_eq_right k.2]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, ht,
        show f i0 = -(∑ x, g x) by simp [f], neg_smul, Finset.sum_smul, add_comm,
        ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      simpa [smul_sub] using hg
    simpa [f, dite_eq_right j.2] using Fintype.linearIndependent_iff.mp hli_a f hsum j.1
  have hKfr : Module.finrank F K.submodule = n - 1 := by
    have hcard : Fintype.card {j : Fin n // j ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i0), Fintype.card_fin]; simp
    rw [hKsub, finrank_span_eq_card hli_K, hcard]
  have hS_sub : ∀ S : Finset (Fin n), 2 ≤ S.card →
      Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) =
      Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (C '' (S : Set (Fin n))) ∧
      Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (C '' (S : Set (Fin n))) =
      Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (C '' (S : Set (Fin n))) ∧
      Module.finrank F (Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (B '' (S : Set (Fin n)))).submodule = S.card - 1 ∧
      Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) ≤ K := fun S hS2 ↦ by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hAB_S := subspan_inf_eq_diffSpan hmka hmkb hli_a hv₁ (hmv₁.symm ▸ hV1A) hbeq hj₀
    have hBC_S := subspan_inf_eq_diffSpan hmkb hmkc hli_b hv₂ (hmv₂.symm ▸ hV2B)
      (fun k ↦ by rw [hceq k, hbeq k]) hj₀
    have hAC_S := subspan_inf_eq_diffSpan hmka hmkc hli_a hv₃ (hmv₃.symm ▸ hV3A)
      (fun k ↦ by rw [hceq k, add_assoc]) hj₀
    have hbc_eq : (fun j : {j : Fin n // j ∈ S ∧ j ≠ j₀} ↦ b j.1 - b j₀) =
        (fun j : {j : Fin n // j ∈ S ∧ j ≠ j₀} ↦ a j.1 - a j₀) := by
      ext j; rw [hbeq j.1, hbeq j₀]; abel
    have hBC_S' : Projectivization.Subspace.span (B '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (C '' (S : Set (Fin n))) =
        (Submodule.span F
          (Set.range fun j : {j : Fin n // j ∈ S ∧ j ≠ j₀} ↦ a j.1 - a j₀)).projectivization := by
      simpa only [hbc_eq] using hBC_S
    have hli_S : LinearIndependent F (fun j : {j : Fin n // j ∈ S ∧ j ≠ j₀} ↦ a j.1 - a j₀) := by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      let f : Fin n → F := fun k ↦
        if hk : k = j₀ then -(∑ x, g x) else if hks : k ∈ S then g ⟨k, hks, hk⟩ else 0
      have hsum : ∑ k : Fin n, f k • a k = 0 := by
        have hsp := Fintype.sum_eq_add_sum_subtype_ne (fun k : Fin n ↦ f k • a k) j₀
        have ht : ∑ k : {k : Fin n // k ≠ j₀}, f k.1 • a k.1 =
            ∑ j : {j : Fin n // j ∈ S ∧ j ≠ j₀}, g j • a j.1 := by
          let p := fun k : {k : Fin n // k ≠ j₀} ↦ k.1 ∈ S
          rw [← Fintype.sum_subtype_add_sum_subtype p (fun k ↦ f k.1 • a k.1)]
          have h0 : ∑ k : {k : {k : Fin n // k ≠ j₀} // ¬p k}, f k.1.1 • a k.1.1 = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              dsimp [f]; rw [dite_eq_right k.1.2, dite_eq_right k.2, zero_smul]
          let e : {k : {k : Fin n // k ≠ j₀} // p k} ≃ {j : Fin n // j ∈ S ∧ j ≠ j₀} :=
            ⟨fun k ↦ ⟨k.1.1, k.2, k.1.2⟩, fun j ↦ ⟨⟨j.1, j.2.2⟩, j.2.1⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [h0, add_zero]
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (e.sum_comp (fun j ↦ g j • a j.1))
          dsimp [f, e]; rw [dite_eq_right k.1.2, dite_eq_left k.2]
        rw [hsp, ht, show f j₀ = -(∑ x, g x) by simp [f], neg_smul, Finset.sum_smul,
          add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        simpa [smul_sub] using hg
      have hj0 := Fintype.linearIndependent_iff.mp hli_a f hsum j.1
      simpa [f, dite_eq_right j.2.2, dite_eq_left j.2.1] using hj0
    have hfr_S : Module.finrank F (Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (B '' (S : Set (Fin n)))).submodule = S.card - 1 := by
      rw [hAB_S, Projectivization.Subspace.submodule.apply_symm_apply, finrank_span_eq_card hli_S]
      have heq : {j : Fin n // j ∈ S ∧ j ≠ j₀} ≃ S.erase j₀ :=
        ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, j.2.1⟩⟩,
         fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).2, (Finset.mem_erase.mp j.2).1⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem hj₀]
    have hle_K : Projectivization.Subspace.span (A '' (S : Set (Fin n))) ⊓
        Projectivization.Subspace.span (B '' (S : Set (Fin n))) ≤ K := by
      rw [hAB_S, ← Projectivization.Subspace.submodule.le_iff_le,
        Projectivization.Subspace.submodule.apply_symm_apply, hKsub]
      refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; dsimp only
      have hsub_K : ∀ k : Fin n, a k - a i0 ∈ K' := fun k ↦ by
        by_cases hki : k = i0
        · subst hki; rw [sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨k, hki⟩, rfl⟩
      rw [show a j.1 - a j₀ = (a j.1 - a i0) - (a j₀ - a i0) by abel]
      exact Submodule.sub_mem _ (hsub_K j.1) (hsub_K j₀)
    exact ⟨hAB_S.trans hBC_S'.symm, hBC_S'.trans hAC_S.symm, hfr_S, hle_K⟩
  have huniv := hS_sub Finset.univ (by simp; omega)
  have himg_univ : ∀ X : Fin n → ℙ F V,
      X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.range X := fun _ ↦ by
    rw [Finset.coe_univ, Set.image_univ]
  rw [himg_univ A, himg_univ B, himg_univ C, Finset.card_univ, Fintype.card_fin] at huniv
  have hfinK : FiniteDimensional F K.submodule :=
    Module.finite_of_finrank_pos (by rw [hKfr]; omega)
  have hAB_K : Projectivization.Subspace.span (Set.range A) ⊓
      Projectivization.Subspace.span (Set.range B) = K :=
    subspace_eq_of_le_of_finrank_eq huniv.2.2.2 (huniv.2.2.1.trans hKfr.symm)
  have hBC_K : Projectivization.Subspace.span (Set.range B) ⊓
      Projectivization.Subspace.span (Set.range C) = K :=
    subspace_eq_of_le_of_finrank_eq (huniv.1 ▸ huniv.2.2.2)
      ((huniv.1 ▸ huniv.2.2.1).trans hKfr.symm)
  have hAC_K : Projectivization.Subspace.span (Set.range A) ⊓
      Projectivization.Subspace.span (Set.range C) = K :=
    subspace_eq_of_le_of_finrank_eq ((huniv.1.trans huniv.2.1) ▸ huniv.2.2.2)
      (((huniv.1.trans huniv.2.1) ▸ huniv.2.2.1).trans hKfr.symm)
  have hKH : K ≤ H := hAB_K ▸ (subspace_inf_le_left _ _).trans (semiSimplex_finrank hA).1
  obtain ⟨W, hKW, hWH, hWfr⟩ := exists_hyperplane_containing hKH (by rw [hKfr, hH]; omega)
  have hV1H : V₁ ∈ H := joinLine_le_iff.mpr ⟨hA.mem i0, hB.mem i0⟩ (hAB i0)
  have hV2H : V₂ ∈ H := joinLine_le_iff.mpr ⟨hB.mem i0, hC.mem i0⟩ (hBC i0)
  have hV3H : V₃ ∈ H := joinLine_le_iff.mpr ⟨hV1H, hV2H⟩ hcol
  refine ⟨K, W, hKW, hWH, hKfr, (by rw [hWfr, hH]; omega), by rw [projDim_def, hKfr]; omega,
    by rw [projDim_def, hWfr, hH]; omega, hV1H, hV2H, hV3H, hAB_K, hBC_K, hAC_K, hS_sub,
    fun x y hxy ↦ ?_⟩
  have hpair := hS_sub {x, y} (by rw [Finset.card_pair hxy])
  have hjoin : ∀ X : Fin n → ℙ F V,
      Projectivization.Subspace.span (X '' (({x, y} : Finset (Fin n)) : Set (Fin n))) =
      joinLine (X x) (X y) := fun X ↦ by
    rw [joinLine_def]; congr 1; ext p; simp
  rw [hjoin A, hjoin B, hjoin C] at hpair
  have h1 : Module.finrank F (joinLine (A x) (A y) ⊓ joinLine (B x) (B y)).submodule = 1 := by
    simpa [Finset.card_pair hxy] using hpair.2.2.1
  have hfin_edge : FiniteDimensional F (joinLine (A x) (A y) ⊓ joinLine (B x) (B y)).submodule :=
    Module.finite_of_finrank_pos (by rw [h1]; omega)
  have hne_bot : (joinLine (A x) (A y) ⊓ joinLine (B x) (B y)).submodule ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at h1; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let q := Projectivization.mk F v hv0
  have hq_mem : q ∈ joinLine (A x) (A y) ⊓ joinLine (B x) (B y) :=
    (Projectivization.Subspace.mem_submodule_iff _ hv0).mp hv
  have hq_span : Projectivization.Subspace.span {q} =
      joinLine (A x) (A y) ⊓ joinLine (B x) (B y) :=
    subspace_eq_of_le_of_finrank_eq
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hq_mem))
      (by rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule, h1])
  exact ⟨q, hpair.2.2.2 hq_mem, hq_span.symm, hpair.1.symm.trans hq_span.symm,
    (hpair.1.trans hpair.2.1).symm.trans hq_span.symm⟩

end CollinearPerspectivityCenters

/-! ### Concrete `ℚ` Witness and Erratum #5 Counterexample -/

section RationalWitnessAndErratum

/-- Concrete `ℚ` witness at `n = 4` (`Σ_4` inside `ℙ ℚ (Fin 6 → ℚ)`) jointly inhabiting all
hypotheses and full `t`-subspace perspectivity conclusions of
`semiSimplexes_perspective_of_collinear_centers`. -/
theorem exists_semiSimplexes_perspective_of_collinear_centers_rat :
    ∃ (H : Projectivization.Subspace ℚ (Fin 6 → ℚ)) (A B C : Fin 4 → ℙ ℚ (Fin 6 → ℚ))
      (V₁ V₂ V₃ : ℙ ℚ (Fin 6 → ℚ)) (K W : Projectivization.Subspace ℚ (Fin 6 → ℚ)),
      Module.finrank ℚ H.submodule = 5 ∧
      SemiSimplex H 4 A ∧ SemiSimplex H 4 B ∧ SemiSimplex H 4 C ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range B) ∧
      Projectivization.Subspace.span (Set.range B) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      V₁ ∈ H ∧ V₂ ∈ H ∧ V₃ ∈ H ∧ V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧ V₃ ∈ joinLine V₁ V₂ ∧
      (∀ k, A k ∉ joinLine V₁ V₂ ∧ B k ∉ joinLine V₁ V₂ ∧ C k ∉ joinLine V₁ V₂) ∧
      (∀ k, V₁ ∈ joinLine (A k) (B k) ∧ V₂ ∈ joinLine (B k) (C k) ∧
        V₃ ∈ joinLine (A k) (C k)) ∧
      K ≤ W ∧ W ≤ H ∧ Module.finrank ℚ K.submodule = 3 ∧ Module.finrank ℚ W.submodule = 4 ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) = K ∧
      Projectivization.Subspace.span (Set.range B) ⊓
        Projectivization.Subspace.span (Set.range C) = K ∧
      Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range C) = K ∧
      (∀ S : Finset (Fin 4), 2 ≤ S.card →
        Projectivization.Subspace.span (A '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin 4))) =
        Projectivization.Subspace.span (B '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin 4))) ∧
        Projectivization.Subspace.span (B '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin 4))) =
        Projectivization.Subspace.span (A '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (C '' (S : Set (Fin 4))) ∧
        Module.finrank ℚ (Projectivization.Subspace.span (A '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin 4)))).submodule = S.card - 1 ∧
        Projectivization.Subspace.span (A '' (S : Set (Fin 4))) ⊓
          Projectivization.Subspace.span (B '' (S : Set (Fin 4))) ≤ K) ∧
      ∀ a b : Fin 4, a ≠ b →
        ∃ q ∈ K, q ∈ joinLine (A a) (A b) ⊓ joinLine (B a) (B b) ⊓ joinLine (C a) (C b) := by
  obtain ⟨H, Γ, hH, _, hΓ, hdisj⟩ := exists_seven_arc_disjoint_hyperplane_rat
  have hsec := section_collinear_semiSimplexes_perspective (n := 4) (by decide) hH hΓ hdisj
  rcases hsec with ⟨hA, hB, hC, hABne, hBCne, hACne, hV1, hV2, hV3, h12, h13, h23, hcol,
    havoid, hAB, hBC, hAC, hSAB, hSBC, hSAC, hKfr, _, _, hS, hed, W, hKW, hWH, hWfr⟩
  exact ⟨H, _, _, _, _, _, _, _, W, hH.finrank_submodule, hA, hB, hC, hABne, hBCne, hACne,
    hV1, hV2, hV3, h12, h13, h23, hcol, havoid, fun k ↦ ⟨hAB k, hBC k, hAC k⟩, hKW, hWH,
    hKfr, hWfr, hSAB, hSBC, hSAC, fun S hS2 ↦
      ⟨(hS S hS2).1.trans (hS S hS2).2.1.symm, (hS S hS2).2.1.trans (hS S hS2).2.2.1.symm,
        (hS S hS2).1 ▸ (hS S hS2).2.2.2.1, (hS S hS2).1 ▸ (hS S hS2).2.2.2.2⟩,
    fun a b hab ↦ ⟨_, (hed a b hab).1.1.1, ⟨(hed a b hab).1.1.2, (hed a b hab).1.2⟩,
      (hed a b hab).2⟩⟩

/-- Concrete `ℚ^4` (`Σ_3`) counterexample establishing Erratum #5: three `3`-semi-simplexes
`A, B, C` with pairwise distinct spans `span A, span B, span C` that are pairwise perspective from
three distinct collinear centers `V₁, V₂, V₃`, where `A 0, B 0, C 0 ∈ joinLine V₁ V₂`, yield
four non-coplanar edge-intersection points (`det ≠ 0`) spanning all of `ℚ^4`, so no common
hyperplane contains all pairwise edge meets. -/
theorem exists_collinear_semiSimplexes_no_common_hyperplane_of_mem_line :
    ∃ (A B C : Fin 3 → ℙ ℚ (Fin 4 → ℚ)) (V₁ V₂ V₃ : ℙ ℚ (Fin 4 → ℚ)),
      SemiSimplex ⊤ 3 A ∧ SemiSimplex ⊤ 3 B ∧ SemiSimplex ⊤ 3 C ∧
      V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧ V₃ ∈ joinLine V₁ V₂ ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range B) ∧
      Projectivization.Subspace.span (Set.range B) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range C) ∧
      A 0 ∈ joinLine V₁ V₂ ∧ B 0 ∈ joinLine V₁ V₂ ∧ C 0 ∈ joinLine V₁ V₂ ∧
      (∀ k, V₁ ∈ joinLine (A k) (B k) ∧ V₂ ∈ joinLine (B k) (C k) ∧
        V₃ ∈ joinLine (A k) (C k)) ∧
      ¬∃ W : Projectivization.Subspace ℚ (Fin 4 → ℚ), W < ⊤ ∧
        ∀ a b : Fin 3, a ≠ b →
          (∃ q ∈ W, q ∈ joinLine (A a) (A b) ⊓ joinLine (B a) (B b)) ∧
          (∃ q ∈ W, q ∈ joinLine (B a) (B b) ⊓ joinLine (C a) (C b)) ∧
          (∃ q ∈ W, q ∈ joinLine (A a) (A b) ⊓ joinLine (C a) (C b)) := by
  let v1 : Fin 4 → ℚ := ![1, 0, 0, 0]
  let v2 : Fin 4 → ℚ := ![0, 1, 0, 0]
  let v3 : Fin 4 → ℚ := ![1, 1, 0, 0]
  let av : Fin 3 → Fin 4 → ℚ :=
    ![(![1, 2, 0, 0] : Fin 4 → ℚ), ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let bv : Fin 3 → Fin 4 → ℚ :=
    ![(![3, 2, 0, 0] : Fin 4 → ℚ), ![1, 0, 1, 0], ![2, 0, 0, 1]]
  let cv : Fin 3 → Fin 4 → ℚ :=
    ![(![3, 5, 0, 0] : Fin 4 → ℚ), ![1, 1, 1, 0], ![2, 2, 0, 1]]
  have hv10 : v1 ≠ 0 := by intro h; simpa [v1] using congrFun h 0
  have hv20 : v2 ≠ 0 := by intro h; simpa [v2] using congrFun h 1
  have hv30 : v3 ≠ 0 := by intro h; simpa [v3] using congrFun h 0
  have hav0 : ∀ k, av k ≠ 0 := fun k h ↦ by
    fin_cases k <;> [simpa [av] using congrFun h 0; simpa [av] using congrFun h 2;
      simpa [av] using congrFun h 3]
  have hbv0 : ∀ k, bv k ≠ 0 := fun k h ↦ by
    fin_cases k <;> [simpa [bv] using congrFun h 0; simpa [bv] using congrFun h 0;
      simpa [bv] using congrFun h 0]
  have hcv0 : ∀ k, cv k ≠ 0 := fun k h ↦ by
    fin_cases k <;> [simpa [cv] using congrFun h 0; simpa [cv] using congrFun h 0;
      simpa [cv] using congrFun h 0]
  let V₁ := Projectivization.mk ℚ v1 hv10
  let V₂ := Projectivization.mk ℚ v2 hv20
  let V₃ := Projectivization.mk ℚ v3 hv30
  let A : Fin 3 → ℙ ℚ (Fin 4 → ℚ) := fun k ↦ Projectivization.mk ℚ (av k) (hav0 k)
  let B : Fin 3 → ℙ ℚ (Fin 4 → ℚ) := fun k ↦ Projectivization.mk ℚ (bv k) (hbv0 k)
  let C : Fin 3 → ℙ ℚ (Fin 4 → ℚ) := fun k ↦ Projectivization.mk ℚ (cv k) (hcv0 k)
  have li_minor : ∀ (f : Fin 3 → Fin 4 → ℚ) (hf : ∀ k, f k ≠ 0),
      (Matrix.of fun i j : Fin 3 ↦ f i j.succ).det ≠ 0 →
      SemiSimplex (⊤ : Projectivization.Subspace ℚ (Fin 4 → ℚ)) 3
        (fun k ↦ Projectivization.mk ℚ (f k) (hf k)) := fun f hf hdet ↦ by
    refine semiSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · rw [← Projectivization.Subspace.mem_submodule_iff _ (hf k),
        Projectivization.Subspace.submodule.map_top]
      exact Submodule.mem_top
    have hli : LinearIndependent ℚ f := by
      let res : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
        { toFun := fun v j ↦ v j.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact LinearIndependent.of_comp res (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
    choose c hc using fun k ↦ Projectivization.exists_smul_eq_mk_rep ℚ (f k) (hf k)
    rw [Projectivization.independent_iff]
    have hrep : Projectivization.rep ∘ (fun k ↦ Projectivization.mk ℚ (f k) (hf k)) =
        fun k ↦ (c k : ℚ) • f k := by
      ext k; rw [Function.comp_apply, ← hc k, Units.smul_def]
    rw [hrep]; exact hli.units_smul c
  have hdetA : (Matrix.of fun i j : Fin 3 ↦ av i j.succ).det ≠ 0 := by
    rw [Matrix.det_fin_three]; norm_num [av]
  have hdetB : (Matrix.of fun i j : Fin 3 ↦ bv i j.succ).det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, bv, Fin.succ]; norm_num
  have hdetC : (Matrix.of fun i j : Fin 3 ↦ cv i j.succ).det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, cv, Fin.succ]; norm_num
  have mk_ne : ∀ {x y : Fin 4 → ℚ} {hx : x ≠ 0} {hy : y ≠ 0},
      (∀ c : ℚ, x ≠ c • y) → Projectivization.mk ℚ x hx ≠ Projectivization.mk ℚ y hy :=
    fun {x y} {hx} {hy} hne heq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ hx hy).mp heq
      exact hne c hc.symm
  have mem_span_comb : ∀ {x y z : Fin 4 → ℚ} {hx : x ≠ 0} {hy : y ≠ 0} {hz : z ≠ 0} (a b : ℚ),
      z = a • x + b • y → Projectivization.mk ℚ z hz ∈
        joinLine (Projectivization.mk ℚ x hx) (Projectivization.mk ℚ y hy) := by
    intro x y z hx hy hz a b hcomb
    rw [← Projectivization.Subspace.mem_submodule_iff _ hz, Projectivization.submodule_joinLine,
      Projectivization.submodule_mk, Projectivization.submodule_mk, hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (Submodule.smul_mem _ _ (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)))
  have not_in_span_eq : ∀ (f : Fin 3 → Fin 4 → ℚ) (hf : ∀ k, f k ≠ 0)
      (φ : (Fin 4 → ℚ) →ₗ[ℚ] ℚ), (∀ k, φ (f k) = 0) → ∀ (g : Fin 4 → ℚ) (hg : g ≠ 0),
      φ g ≠ 0 → Projectivization.mk ℚ g hg ∉ Projectivization.Subspace.span
        (Set.range fun k ↦ Projectivization.mk ℚ (f k) (hf k)) := by
    intro f hf φ hφ g hg hφg hmem
    rw [← Projectivization.Subspace.mem_submodule_iff _ hg,
      Projectivization.Subspace.submodule_span, iSup_range] at hmem
    have hle : (⨆ k, (Projectivization.mk ℚ (f k) (hf k)).submodule) ≤ LinearMap.ker φ :=
      iSup_le fun k ↦ by rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
        LinearMap.mem_ker]; exact hφ k
    exact hφg (LinearMap.mem_ker.mp (hle hmem))
  let φA : (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ 2 * x 0 - x 1,
      map_add' := fun x y ↦ by
        change 2 * (x + y) 0 - (x + y) 1 = (2 * x 0 - x 1) + (2 * y 0 - y 1)
        simp only [Pi.add_apply]; ring,
      map_smul' := fun c x ↦ by
        change 2 * (c • x) 0 - (c • x) 1 = c • (2 * x 0 - x 1)
        simp only [Pi.smul_apply, smul_eq_mul]; ring }
  let φB : (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ 2 * x 0 - 3 * x 1 - 2 * x 2 - 4 * x 3,
      map_add' := fun x y ↦ by
        change 2 * (x + y) 0 - 3 * (x + y) 1 - 2 * (x + y) 2 - 4 * (x + y) 3 =
          (2 * x 0 - 3 * x 1 - 2 * x 2 - 4 * x 3) + (2 * y 0 - 3 * y 1 - 2 * y 2 - 4 * y 3)
        simp only [Pi.add_apply]; ring,
      map_smul' := fun c x ↦ by
        change 2 * (c • x) 0 - 3 * (c • x) 1 - 2 * (c • x) 2 - 4 * (c • x) 3 =
          c • (2 * x 0 - 3 * x 1 - 2 * x 2 - 4 * x 3)
        simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hABne : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B) := fun heq ↦
    not_in_span_eq av hav0 φA (fun k ↦ by fin_cases k <;> norm_num [φA, av]) (bv 1) (hbv0 1)
      (by norm_num [φA, bv]) (heq ▸ Projectivization.Subspace.subset_span _ ⟨1, rfl⟩)
  have hBCne : Projectivization.Subspace.span (Set.range B) ≠
      Projectivization.Subspace.span (Set.range C) := fun heq ↦
    not_in_span_eq bv hbv0 φB (fun k ↦ by fin_cases k <;> norm_num [φB, bv]) (cv 0) (hcv0 0)
      (by norm_num [φB, cv]) (heq ▸ Projectivization.Subspace.subset_span _ ⟨0, rfl⟩)
  have hACne : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range C) := fun heq ↦
    not_in_span_eq av hav0 φA (fun k ↦ by fin_cases k <;> norm_num [φA, av]) (cv 1) (hcv0 1)
      (by norm_num [φA, cv]) (heq ▸ Projectivization.Subspace.subset_span _ ⟨1, rfl⟩)
  refine ⟨A, B, C, V₁, V₂, V₃, li_minor av hav0 hdetA, li_minor bv hbv0 hdetB,
    li_minor cv hcv0 hdetC,
    mk_ne (fun c h ↦ by have := congrFun h 0; simp [v1, v2] at this),
    mk_ne (fun c h ↦ by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [v1, v3] at h0 h1; exact absurd (h0.trans h1.symm) one_ne_zero),
    mk_ne (fun c h ↦ by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [v2, v3] at h0 h1; exact absurd (h1.trans h0.symm) one_ne_zero),
    mem_span_comb 1 1 (by ext i; fin_cases i <;> simp [v1, v2, v3]), hABne, hBCne, hACne,
    mem_span_comb 1 2 (by ext i; fin_cases i <;> norm_num [v1, v2, av]),
    mem_span_comb 3 2 (by ext i; fin_cases i <;> norm_num [v1, v2, bv]),
    mem_span_comb 3 5 (by ext i; fin_cases i <;> norm_num [v1, v2, cv]),
    fun k ↦ ?_, ?_⟩
  · fin_cases k
    · exact ⟨mem_span_comb (-2⁻¹) 2⁻¹ (by ext i; fin_cases i <;> norm_num [v1, av, bv]),
        mem_span_comb (-3⁻¹) 3⁻¹ (by ext i; fin_cases i <;> norm_num [v2, bv, cv]),
        mem_span_comb (-2) 1 (by ext i; fin_cases i <;> norm_num [v3, av, cv])⟩
    · exact ⟨mem_span_comb (-1) 1 (by ext i; fin_cases i <;> norm_num [v1, av, bv]),
        mem_span_comb (-1) 1 (by ext i; fin_cases i <;> norm_num [v2, bv, cv]),
        mem_span_comb (-1) 1 (by ext i; fin_cases i <;> norm_num [v3, av, cv])⟩
    · exact ⟨mem_span_comb (-2⁻¹) 2⁻¹ (by ext i; fin_cases i <;> norm_num [v1, av, bv]),
        mem_span_comb (-2⁻¹) 2⁻¹ (by ext i; fin_cases i <;> norm_num [v2, bv, cv]),
        mem_span_comb (-2⁻¹) 2⁻¹ (by ext i; fin_cases i <;> norm_num [v3, av, cv])⟩
  · rintro ⟨W, hWlt, hW⟩
    let p : Fin 4 → Fin 4 → ℚ :=
      ![(![1, 2, -2, 0] : Fin 4 → ℚ), ![1, 2, 0, -1], ![0, 2, -3, 0], ![4, 8, 0, -1]]
    have hp0 : ∀ i : Fin 4, p i ≠ 0 := fun i h ↦ by
      fin_cases i <;> [simpa [p] using congrFun h 0; simpa [p] using congrFun h 0;
        simpa [p] using congrFun h 1; simpa [p] using congrFun h 0]
    have hli_p : LinearIndependent ℚ p := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      have h2 := congrFun hg 2; have h3 := congrFun hg 3
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_four, p,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3
      intro i; fin_cases i <;>
        [change g 0 = 0; change g 1 = 0; change g 2 = 0; change g 3 = 0] <;> linarith
    have finrank_joinLine_le : ∀ x y : ℙ ℚ (Fin 4 → ℚ),
        Module.finrank ℚ (joinLine x y).submodule ≤ 2 := fun x y ↦ by
      rw [← x.mk_rep, ← y.mk_rep, Projectivization.submodule_joinLine,
        Projectivization.submodule_mk, Projectivization.submodule_mk]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ℚ ∙ x.rep) (ℚ ∙ y.rep)
      have hx1 : Module.finrank ℚ (ℚ ∙ x.rep) = 1 := finrank_span_singleton x.rep_ne_zero
      have hy1 : Module.finrank ℚ (ℚ ∙ y.rep) = 1 := finrank_span_singleton y.rep_ne_zero
      omega
    have hq_uniq : ∀ {x₁ x₂ y₁ y₂ : Fin 4 → ℚ} {hx₁ : x₁ ≠ 0} {hx₂ : x₂ ≠ 0} {hy₁ : y₁ ≠ 0}
        {hy₂ : y₂ ≠ 0},
        joinLine (Projectivization.mk ℚ x₁ hx₁) (Projectivization.mk ℚ x₂ hx₂) ≠
          joinLine (Projectivization.mk ℚ y₁ hy₁) (Projectivization.mk ℚ y₂ hy₂) →
        ∀ {q₀ : ℙ ℚ (Fin 4 → ℚ)},
          q₀ ∈ joinLine (Projectivization.mk ℚ x₁ hx₁) (Projectivization.mk ℚ x₂ hx₂) ⊓
            joinLine (Projectivization.mk ℚ y₁ hy₁) (Projectivization.mk ℚ y₂ hy₂) →
          ∀ {q : ℙ ℚ (Fin 4 → ℚ)},
            q ∈ joinLine (Projectivization.mk ℚ x₁ hx₁) (Projectivization.mk ℚ x₂ hx₂) ⊓
              joinLine (Projectivization.mk ℚ y₁ hy₁) (Projectivization.mk ℚ y₂ hy₂) →
            q = q₀ := by
      intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hLne q₀ hq₀ q hq
      by_contra hqq₀
      have hsub1 : joinLine q q₀ ≤
          joinLine (Projectivization.mk ℚ x₁ hx₁) (Projectivization.mk ℚ x₂ hx₂) :=
        Projectivization.joinLine_le_iff.mpr ⟨hq.1, hq₀.1⟩
      have hsub2 : joinLine q q₀ ≤
          joinLine (Projectivization.mk ℚ y₁ hy₁) (Projectivization.mk ℚ y₂ hy₂) :=
        Projectivization.joinLine_le_iff.mpr ⟨hq.2, hq₀.2⟩
      have h2 := Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hqq₀
      have hle_le : ∀ {L₁ L₂ : Projectivization.Subspace ℚ (Fin 4 → ℚ)}, L₁ ≤ L₂ →
          Module.finrank ℚ L₂.submodule ≤ 2 → Module.finrank ℚ L₁.submodule = 2 → L₁ = L₂ :=
        fun hL₁₂ hfr2 hfr1 ↦ Projectivization.Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hL₁₂)
            (le_antisymm (hfr1 ▸ Submodule.finrank_mono
              (Projectivization.Subspace.submodule.monotone hL₁₂)) (hfr1 ▸ hfr2)))
      exact hLne
        ((hle_le hsub1 (finrank_joinLine_le _ _) h2).symm.trans
        (hle_le hsub2 (finrank_joinLine_le _ _) h2))
    have hnot_mem : ∀ {u₁ u₂ w : Fin 4 → ℚ} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {hw : w ≠ 0},
        (∀ a b : ℚ, a • u₁ + b • u₂ ≠ w) →
        Projectivization.mk ℚ w hw ∉
          joinLine (Projectivization.mk ℚ u₁ hu₁) (Projectivization.mk ℚ u₂ hu₂) := by
      intro u₁ u₂ w hu₁ hu₂ hw hno hmem
      rw [← Projectivization.Subspace.mem_submodule_iff _ hw, Projectivization.submodule_joinLine,
        Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.mem_sup] at hmem
      obtain ⟨_, ha, _, hb, hab⟩ := hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
      exact hno a b hab
    have hp_mem : ∀ i : Fin 4, Projectivization.mk ℚ (p i) (hp0 i) ∈ W := fun i ↦ by
      fin_cases i
      · obtain ⟨q, hqW, hq⟩ := (hW 0 1 (by decide)).1
        have hLne : joinLine (A 0) (A 1) ≠ joinLine (B 0) (B 1) := fun h ↦
          hnot_mem (fun a b hab ↦ by
            have h0 := congrFun hab 0; have h1 := congrFun hab 1
            simp [av, bv] at h0 h1; linarith)
            (h ▸ Projectivization.mem_joinLine_left (B 0) (B 1))
        have hp₀ : Projectivization.mk ℚ (p 0) (hp0 0) ∈
            joinLine (A 0) (A 1) ⊓ joinLine (B 0) (B 1) :=
          ⟨mem_span_comb 1 (-2) (by ext j; fin_cases j <;> norm_num [p, av]),
           mem_span_comb 1 (-2) (by ext j; fin_cases j <;> norm_num [p, bv])⟩
        change Projectivization.mk ℚ (p 0) (hp0 0) ∈ W; rwa [← hq_uniq hLne hp₀ hq]
      · obtain ⟨q, hqW, hq⟩ := (hW 0 2 (by decide)).1
        have hLne : joinLine (A 0) (A 2) ≠ joinLine (B 0) (B 2) := fun h ↦
          hnot_mem (fun a b hab ↦ by
            have h0 := congrFun hab 0; have h1 := congrFun hab 1
            simp [av, bv] at h0 h1; linarith)
            (h ▸ Projectivization.mem_joinLine_left (B 0) (B 2))
        have hp₀ : Projectivization.mk ℚ (p 1) (hp0 1) ∈
            joinLine (A 0) (A 2) ⊓ joinLine (B 0) (B 2) :=
          ⟨mem_span_comb 1 (-1) (by ext j; fin_cases j <;> norm_num [p, av]),
           mem_span_comb 1 (-1) (by ext j; fin_cases j <;> norm_num [p, bv])⟩
        change Projectivization.mk ℚ (p 1) (hp0 1) ∈ W; rwa [← hq_uniq hLne hp₀ hq]
      · obtain ⟨q, hqW, hq⟩ := (hW 0 1 (by decide)).2.1
        have hLne : joinLine (B 0) (B 1) ≠ joinLine (C 0) (C 1) := fun h ↦
          hnot_mem (fun a b hab ↦ by
            have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h2 := congrFun hab 2
            simp [bv, cv] at h0 h1 h2; linarith)
            (h ▸ Projectivization.mem_joinLine_left (C 0) (C 1))
        have hp₀ : Projectivization.mk ℚ (p 2) (hp0 2) ∈
            joinLine (B 0) (B 1) ⊓ joinLine (C 0) (C 1) :=
          ⟨mem_span_comb 1 (-3) (by ext j; fin_cases j <;> norm_num [p, bv]),
           mem_span_comb 1 (-3) (by ext j; fin_cases j <;> norm_num [p, cv])⟩
        change Projectivization.mk ℚ (p 2) (hp0 2) ∈ W; rwa [← hq_uniq hLne hp₀ hq]
      · obtain ⟨q, hqW, hq⟩ := (hW 0 2 (by decide)).2.2
        have hLne : joinLine (A 0) (A 2) ≠ joinLine (C 0) (C 2) := fun h ↦
          hnot_mem (fun a b hab ↦ by
            have h0 := congrFun hab 0; have h1 := congrFun hab 1
            simp [av, cv] at h0 h1; linarith)
            (h ▸ Projectivization.mem_joinLine_left (C 0) (C 2))
        have hp₀ : Projectivization.mk ℚ (p 3) (hp0 3) ∈
            joinLine (A 0) (A 2) ⊓ joinLine (C 0) (C 2) :=
          ⟨mem_span_comb 4 (-1) (by ext j; fin_cases j <;> norm_num [p, av]),
           mem_span_comb 2 (-1) (by ext j; fin_cases j <;> norm_num [p, cv])⟩
        change Projectivization.mk ℚ (p 3) (hp0 3) ∈ W; rwa [← hq_uniq hLne hp₀ hq]
    have hW_top : W = ⊤ := Projectivization.Subspace.submodule.injective <| by
      have hsp : Submodule.span ℚ (Set.range p) ≤ W.submodule := Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        exact (Projectivization.Subspace.mem_submodule_iff W (hp0 i)).mpr (hp_mem i)
      have h4 : Module.finrank ℚ (Submodule.span ℚ (Set.range p)) = 4 := by
        rw [finrank_span_eq_card hli_p, Fintype.card_fin]
      have h4le : 4 ≤ Module.finrank ℚ W.submodule := calc
        4 = Module.finrank ℚ (Submodule.span ℚ (Set.range p)) := h4.symm
        _ ≤ Module.finrank ℚ W.submodule := Submodule.finrank_mono hsp
      have h4W : Module.finrank ℚ W.submodule = 4 := le_antisymm
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le W.submodule) h4le
      exact (Submodule.eq_top_of_finrank_eq (h4W.trans (Module.finrank_fin_fun ℚ).symm)).trans
        Projectivization.Subspace.submodule.map_top.symm
    exact hWlt.ne hW_top

end RationalWitnessAndErratum

end Papers.arxiv_2302_03243
