module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, "Finite normal
   subgroups of strongly verbally closed groups", arXiv:2301.02752,
   https://arxiv.org/abs/2301.02752, DOI: https://doi.org/10.1515/jgth-2023-0015. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import PaperLib.GroupTheory.Presentation.Relative.Basic

import PaperLib.GroupTheory.Presentation.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.PresentedGroup

/-!
# Relative Finite Presentations, Finite Normal Extensions, and Fibered Products

This module formalizes Section 3.1–3.2 (Lemmas 1, 2, 3, and 5) of Filipp D. Denissov, *Finite
normal subgroups of strongly verbally closed groups* (`arXiv:2301.02752`, submitted 2023-01-06;
explicit `vN` version suffix absent in `NOTICE`; `main.tex`,
lines 313–381 and 449–459) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `lem1_presentation_invariance_right`: right presentation-invariance of unpointed relative finite
  presentability across arbitrary universes and presentations (Lemma 1).
* `lem2_finite_normal_extension`, `lem2_finite_normal_extension_quotient`: Hall-type finite normal
  extension theorem for pointed relative finite presentability under finite generation
  `[Group.FG H]` and its quotient identification `H.map (QuotientGroup.mk' N) ≃* H ⧸ N.subgroupOf H`
  (Lemma 2, repaired).
* `lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`,
  `lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`: retract criterion
  for pointed relatively finitely presented subgroups and homomorphisms (Lemma 3).
* `lem5_fiberedProduct_isFinitelyPresentedOver`,
  `lem5_fiberedProduct_range_isFinitelyPresentedOver`: relative finite presentability of a finitely
  generated group in its `t`-fold fibered product over a finite normal subgroup (Lemma 5, repaired).
* `isFinitelyPresentedOver_zpowers_swap_finThree`: concrete positive witness on
  `Equiv.Perm (Fin 3)`.

## Source correspondence

* `main.tex`, Section 3 (lines 313–381, 449–459):
  - Lemma 1 (lines 317–319): `lem1_presentation_invariance_right`.
  - Lemma 2 (lines 335–337): `lem2_finite_normal_extension`,
    `lem2_finite_normal_extension_quotient`.
  - Lemma 3 (lines 361–363): `lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`,
    `lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`.
  - Lemma 5 (lines 449–451): `lem5_fiberedProduct_isFinitelyPresentedOver`,
    `lem5_fiberedProduct_range_isFinitelyPresentedOver`.

## Formalization Notes

* Lemma 2 (`main.tex`, lines 335–337) and Lemma 5 (`main.tex`, lines 449–451) require finite
  generation `[Group.FG H]`; Lemma 3 (`main.tex`, lines 361–363) requires pointed relative finite
  presentability (counterexamples live in `Papers/arxiv_2301_02752/RelativeFPCounterexamples.lean`;
  see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

open TauCeti.GroupAlgGeom

universe u v w

/-! ### 1. Lemma 1: Right Presentation-Invariance -/

/-- Right presentation-invariance of unpointed relative finite presentability across arbitrary
universes and presentations: if `(X, R)` is finitely presented over `(Y, S)` and
`PresentedGroup S ≃* PresentedGroup S'`, then `(X, R)` is finitely presented over `(Y', S')`. -/
theorem lem1_presentation_invariance_right {X : Type u} {Y : Type v} {Y' : Type w}
    {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)} {S' : Set (FreeGroup Y')}
    (h : PresentedGroup.IsFinitelyPresentedOverPresentation R S)
    (e : PresentedGroup S ≃* PresentedGroup S') :
    PresentedGroup.IsFinitelyPresentedOverPresentation R S' := by
  obtain ⟨m, B, hBfin, ⟨eG⟩⟩ := PresentedGroup.isFinitelyPresentedOverPresentation_iff.mp h
  choose u hu using fun y : Y ↦ PresentedGroup.mk_surjective S' (e (PresentedGroup.of y))
  choose v hv using fun y' : Y' ↦ PresentedGroup.mk_surjective S (e.symm (PresentedGroup.of y'))
  let uLift : FreeGroup Y →* FreeGroup Y' := FreeGroup.lift u
  let vLift : FreeGroup Y' →* FreeGroup Y := FreeGroup.lift v
  have hu_mk : ∀ w : FreeGroup Y,
      PresentedGroup.mk S' (uLift w) = e (PresentedGroup.mk S w) := fun w ↦
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk S').comp uLift)
      (e.toMonoidHom.comp (PresentedGroup.mk S)) fun y ↦ by
        change PresentedGroup.mk S' (FreeGroup.lift u (FreeGroup.of y)) = e (PresentedGroup.of y)
        rw [FreeGroup.lift_apply_of, hu y]) w
  have hv_mk : ∀ w' : FreeGroup Y',
      PresentedGroup.mk S (vLift w') = e.symm (PresentedGroup.mk S' w') := fun w' ↦
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk S).comp vLift)
      (e.symm.toMonoidHom.comp (PresentedGroup.mk S')) fun y' ↦ by
        change PresentedGroup.mk S (FreeGroup.lift v (FreeGroup.of y')) =
          e.symm (PresentedGroup.of y')
        rw [FreeGroup.lift_apply_of, hv y']) w'
  let α : FreeGroup (Y ⊕ Fin m) →* FreeGroup (Y' ⊕ Fin m) :=
    FreeGroup.lift (Sum.elim (fun y ↦ FreeGroup.map Sum.inl (u y))
      (fun i ↦ FreeGroup.of (Sum.inr i)))
  let β : FreeGroup (Y' ⊕ Fin m) →* FreeGroup (Y ⊕ Fin m) :=
    FreeGroup.lift (Sum.elim (fun y' ↦ FreeGroup.map Sum.inl (v y'))
      (fun i ↦ FreeGroup.of (Sum.inr i)))
  have hα_inl : α.comp (FreeGroup.map Sum.inl) = (FreeGroup.map Sum.inl).comp uLift :=
    FreeGroup.ext_hom _ _ fun y ↦ by simp [α, uLift]
  have hβ_inl : β.comp (FreeGroup.map Sum.inl) = (FreeGroup.map Sum.inl).comp vLift :=
    FreeGroup.ext_hom _ _ fun y' ↦ by simp [β, vLift]
  let T : Set (FreeGroup (Y ⊕ Fin m)) := (FreeGroup.map Sum.inl '' S) ∪ B
  let T' : Set (FreeGroup (Y' ⊕ Fin m)) := (FreeGroup.map Sum.inl '' S') ∪ (α '' B)
  have hS_to_T : ∀ w : FreeGroup Y,
      PresentedGroup.mk S w = 1 → PresentedGroup.mk T (FreeGroup.map Sum.inl w) = 1 := by
    intro w hw
    rw [PresentedGroup.mk_eq_one_iff] at hw ⊢
    have hmap := Subgroup.map_normalClosure_le S (FreeGroup.map (Sum.inl : Y → Y ⊕ Fin m))
    exact Subgroup.normalClosure_mono Set.subset_union_left (hmap ⟨w, hw, rfl⟩)
  have hS'_to_T' : ∀ w' : FreeGroup Y',
      PresentedGroup.mk S' w' = 1 → PresentedGroup.mk T' (FreeGroup.map Sum.inl w') = 1 := by
    intro w' hw'
    rw [PresentedGroup.mk_eq_one_iff] at hw' ⊢
    have hmap := Subgroup.map_normalClosure_le S' (FreeGroup.map (Sum.inl : Y' → Y' ⊕ Fin m))
    exact Subgroup.normalClosure_mono Set.subset_union_left (hmap ⟨w', hw', rfl⟩)
  have hα_rel : ∀ r ∈ T, PresentedGroup.mk T' (α r) = 1 := by
    rintro r (⟨s, hs, rfl⟩ | hb)
    · rw [show α (FreeGroup.map Sum.inl s) = FreeGroup.map Sum.inl (uLift s) from
        DFunLike.congr_fun hα_inl s]
      exact hS'_to_T' (uLift s) (by rw [hu_mk s, PresentedGroup.one_of_mem hs, map_one])
    · exact PresentedGroup.one_of_mem (Or.inr ⟨r, hb, rfl⟩)
  have hβα_mk : ∀ w : FreeGroup (Y ⊕ Fin m),
      PresentedGroup.mk T (β (α w)) = PresentedGroup.mk T w := fun w ↦ by
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((PresentedGroup.mk T).comp (β.comp α)) (PresentedGroup.mk T) ?_) w
    rintro (y | i)
    · simp only [MonoidHom.comp_apply]
      have hαy : α (FreeGroup.of (Sum.inl y)) = FreeGroup.map Sum.inl (u y) := by simp [α]
      have h1 : β (α (FreeGroup.of (Sum.inl y))) = FreeGroup.map Sum.inl (vLift (u y)) := by
        rw [hαy]
        exact DFunLike.congr_fun hβ_inl (u y)
      rw [h1]
      have hdiff : PresentedGroup.mk S (vLift (u y) * (FreeGroup.of y)⁻¹) = 1 := by
        rw [map_mul, map_inv, hv_mk (u y), hu y, MulEquiv.symm_apply_apply]
        exact mul_inv_cancel (PresentedGroup.of y)
      have hTdiff := hS_to_T _ hdiff
      rw [map_mul, map_inv, map_mul, map_inv, FreeGroup.map.of, mul_inv_eq_one] at hTdiff
      exact hTdiff
    · simp [α, β]
  have hαβ_mk : ∀ w' : FreeGroup (Y' ⊕ Fin m),
      PresentedGroup.mk T' (α (β w')) = PresentedGroup.mk T' w' := fun w' ↦ by
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((PresentedGroup.mk T').comp (α.comp β)) (PresentedGroup.mk T') ?_) w'
    rintro (y' | i)
    · simp only [MonoidHom.comp_apply]
      have hβy' : β (FreeGroup.of (Sum.inl y')) = FreeGroup.map Sum.inl (v y') := by simp [β]
      have h1 : α (β (FreeGroup.of (Sum.inl y'))) = FreeGroup.map Sum.inl (uLift (v y')) := by
        rw [hβy']
        exact DFunLike.congr_fun hα_inl (v y')
      rw [h1]
      have hdiff : PresentedGroup.mk S' (uLift (v y') * (FreeGroup.of y')⁻¹) = 1 := by
        rw [map_mul, map_inv, hu_mk (v y'), hv y', MulEquiv.apply_symm_apply]
        exact mul_inv_cancel (PresentedGroup.of y')
      have hT'diff := hS'_to_T' _ hdiff
      rw [map_mul, map_inv, map_mul, map_inv, FreeGroup.map.of, mul_inv_eq_one] at hT'diff
      exact hT'diff
    · simp [α, β]
  have hβ_rel : ∀ r' ∈ T', PresentedGroup.mk T (β r') = 1 := by
    rintro r' (⟨s', hs', rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [show β (FreeGroup.map Sum.inl s') = FreeGroup.map Sum.inl (vLift s') from
        DFunLike.congr_fun hβ_inl s']
      exact hS_to_T (vLift s') (by rw [hv_mk s', PresentedGroup.one_of_mem hs', map_one])
    · rw [hβα_mk b, PresentedGroup.one_of_mem (Or.inr hb)]
  have hα_lift :
      FreeGroup.lift (fun a ↦ PresentedGroup.mk T' (α (FreeGroup.of a))) =
        (PresentedGroup.mk T').comp α :=
    FreeGroup.ext_hom _ _ fun a ↦ by simp
  have hβ_lift :
      FreeGroup.lift (fun a' ↦ PresentedGroup.mk T (β (FreeGroup.of a'))) =
        (PresentedGroup.mk T).comp β :=
    FreeGroup.ext_hom _ _ fun a' ↦ by simp
  let fwd : PresentedGroup T →* PresentedGroup T' :=
    PresentedGroup.toGroup fun r hr ↦ by rw [hα_lift]; exact hα_rel r hr
  let bwd : PresentedGroup T' →* PresentedGroup T :=
    PresentedGroup.toGroup fun r' hr' ↦ by rw [hβ_lift]; exact hβ_rel r' hr'
  have hfwd_mk : ∀ w, fwd (PresentedGroup.mk T w) = PresentedGroup.mk T' (α w) := fun w ↦ by
    rw [PresentedGroup.toGroup_mk, hα_lift]; rfl
  have hbwd_mk : ∀ w', bwd (PresentedGroup.mk T' w') = PresentedGroup.mk T (β w') := fun w' ↦ by
    rw [PresentedGroup.toGroup_mk, hβ_lift]; rfl
  let eTT' : PresentedGroup T ≃* PresentedGroup T' :=
    MonoidHom.toMulEquiv fwd bwd
      (MonoidHom.ext fun x ↦ by
        obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective T x
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, hfwd_mk, hbwd_mk, hβα_mk])
      (MonoidHom.ext fun x' ↦ by
        obtain ⟨w', rfl⟩ := PresentedGroup.mk_surjective T' x'
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, hbwd_mk, hfwd_mk, hαβ_mk])
  exact PresentedGroup.isFinitelyPresentedOverPresentation_iff.mpr
    ⟨m, α '' B, hBfin.image α, ⟨eG.trans eTT'⟩⟩

/-! ### 2. Lemma 2: Finite Normal Extension Theorem -/

section FiniteNormalExtension

/-- Auxiliary conjugacy lemma: if a normalizer contains a generating set of `H` and all
free generators `Fin m`, it contains the entire coproduct quotient. -/
private lemma normal_of_conj_generators {G : Type u} [Group G] {H : Subgroup G}
    {m : ℕ} {N : Subgroup G} [N.Normal]
    {K : Subgroup (Monoid.Coprod H (FreeGroup (Fin m ⊕ N)))} [K.Normal]
    (X : Finset H) (hX : Subgroup.closure (X : Set H) = ⊤)
    (hHpos : ∀ (x : X) (n : N),
      Monoid.Coprod.inl x.1 * Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
        (Monoid.Coprod.inl x.1)⁻¹ *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(x.1 : G) * (n : G) * (x.1 : G)⁻¹,
          ‹N.Normal›.conj_mem _ n.2 _⟩)))⁻¹ ∈ K)
    (hHneg : ∀ (x : X) (n : N),
      (Monoid.Coprod.inl x.1)⁻¹ * Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
        Monoid.Coprod.inl x.1 *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(x.1 : G)⁻¹ * (n : G) * (x.1 : G),
          ‹N.Normal›.conj_mem' _ n.2 _⟩)))⁻¹ ∈ K)
    (a : Fin m → G)
    (hApos : ∀ (i : Fin m) (n : N),
      Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)) *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))⁻¹ *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨a i * (n : G) * (a i)⁻¹,
          ‹N.Normal›.conj_mem _ n.2 _⟩)))⁻¹ ∈ K)
    (hAneg : ∀ (i : Fin m) (n : N),
      (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))⁻¹ *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(a i)⁻¹ * (n : G) * a i,
          ‹N.Normal›.conj_mem' _ n.2 _⟩)))⁻¹ ∈ K) :
    (((QuotientGroup.mk' K).comp
      (Monoid.Coprod.inr.comp (FreeGroup.map (Sum.inr : N → Fin m ⊕ N)))).range).Normal := by
  let π := QuotientGroup.mk' K
  let ιN : FreeGroup N →* Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) :=
    Monoid.Coprod.inr.comp (FreeGroup.map Sum.inr)
  let Ntilde : Subgroup (Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) ⧸ K) := (π.comp ιN).range
  have conj_mem_Ntilde (y : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) ⧸ K)
      (hy : ∀ n : N, y * π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n))) * y⁻¹ ∈ Ntilde) :
      ∀ z ∈ Ntilde, y * z * y⁻¹ ∈ Ntilde := by
    rintro _ ⟨u, rfl⟩
    induction u using FreeGroup.induction_on with
    | one => simp
    | of n => exact hy n
    | inv_of n =>
      have hinv : y * (π.comp ιN) (FreeGroup.of n)⁻¹ * y⁻¹ =
          (y * (π.comp ιN) (FreeGroup.of n) * y⁻¹)⁻¹ := by simp [mul_assoc]
      exact hinv ▸ Ntilde.inv_mem (hy n)
    | mul u₁ u₂ hu₁ hu₂ =>
      have hmul : y * (π.comp ιN) (u₁ * u₂) * y⁻¹ =
          (y * (π.comp ιN) u₁ * y⁻¹) * (y * (π.comp ιN) u₂ * y⁻¹) := by
        simp [map_mul, mul_assoc]
      exact hmul ▸ Ntilde.mul_mem hu₁ hu₂
  have mem_norm_of_conj (y : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) ⧸ K)
      (hpos : ∀ n : N, y * π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n))) * y⁻¹ ∈ Ntilde)
      (hneg : ∀ n : N, y⁻¹ * π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n))) * y ∈ Ntilde) :
      y ∈ Subgroup.normalizer (Ntilde : Set _) := by
    have h1 := conj_mem_Ntilde y hpos
    have h2 : ∀ z ∈ Ntilde, y⁻¹ * z * y ∈ Ntilde := by
      have h2' := conj_mem_Ntilde y⁻¹ (fun n ↦ by simpa using hneg n)
      intro z hz
      simpa using h2' z hz
    rw [Subgroup.mem_normalizer_iff]
    intro z
    exact ⟨fun hz ↦ h1 z hz, fun hz ↦ by
      have := h2 (y * z * y⁻¹) hz
      simpa [mul_assoc] using this⟩
  have hA_mem (i : Fin m) :
      π (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i))) ∈ Subgroup.normalizer (Ntilde : Set _) :=
    mem_norm_of_conj _
      (fun n ↦ by
        have h1 : π (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)) *
            Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
            (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))⁻¹ *
            (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨a i * (n : G) * (a i)⁻¹,
              ‹N.Normal›.conj_mem _ n.2 _⟩)))⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hApos i n)
        rw [map_mul, map_inv, mul_inv_eq_one] at h1
        exact ⟨FreeGroup.of ⟨a i * (n : G) * (a i)⁻¹, ‹N.Normal›.conj_mem _ n.2 _⟩, by
          simpa [ιN, mul_assoc] using h1.symm⟩)
      (fun n ↦ by
        have h1 : π ((Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))⁻¹ *
            Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
            Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)) *
            (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(a i)⁻¹ * (n : G) * a i,
              ‹N.Normal›.conj_mem' _ n.2 _⟩)))⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hAneg i n)
        rw [map_mul, map_inv, mul_inv_eq_one] at h1
        exact ⟨FreeGroup.of ⟨(a i)⁻¹ * (n : G) * a i, ‹N.Normal›.conj_mem' _ n.2 _⟩, by
          simpa [ιN, mul_assoc] using h1.symm⟩)
  have hall : ∀ w : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)),
      π w ∈ Subgroup.normalizer (Ntilde : Set _) := by
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inl h =>
      have hh : h ∈ Subgroup.closure (X : Set H) := hX ▸ Subgroup.mem_top h
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · intro x hx
        exact mem_norm_of_conj (π (Monoid.Coprod.inl x))
          (fun n ↦ by
            have h1 : π (Monoid.Coprod.inl x * Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
                (Monoid.Coprod.inl x)⁻¹ *
                (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(x : G) * (n : G) * (x : G)⁻¹,
                  ‹N.Normal›.conj_mem _ n.2 _⟩)))⁻¹) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (hHpos ⟨x, hx⟩ n)
            rw [map_mul, map_inv, mul_inv_eq_one] at h1
            exact ⟨FreeGroup.of ⟨(x : G) * (n : G) * (x : G)⁻¹, ‹N.Normal›.conj_mem _ n.2 _⟩, by
              simpa [ιN, mul_assoc] using h1.symm⟩)
          (fun n ↦ by
            have h1 : π ((Monoid.Coprod.inl x)⁻¹ * Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)) *
                Monoid.Coprod.inl x *
                (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(x : G)⁻¹ * (n : G) * (x : G),
                  ‹N.Normal›.conj_mem' _ n.2 _⟩)))⁻¹) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (hHneg ⟨x, hx⟩ n)
            rw [map_mul, map_inv, mul_inv_eq_one] at h1
            exact ⟨FreeGroup.of ⟨(x : G)⁻¹ * (n : G) * (x : G), ‹N.Normal›.conj_mem' _ n.2 _⟩, by
              simpa [ιN, mul_assoc] using h1.symm⟩)
      · simp
      · intro h₁ h₂ _ _ ih₁ ih₂
        rw [map_mul, map_mul]
        exact Subgroup.mul_mem _ ih₁ ih₂
      · intro h₁ _ ih₁
        rw [map_inv, map_inv]
        exact Subgroup.inv_mem _ ih₁
    | inr u =>
      induction u using FreeGroup.induction_on with
      | one => simp
      | of s =>
        cases s with
        | inl i => exact hA_mem i
        | inr n => exact Subgroup.le_normalizer ⟨FreeGroup.of n, rfl⟩
      | inv_of s =>
        rw [map_inv, map_inv]
        refine Subgroup.inv_mem _ ?_
        cases s with
        | inl i => exact hA_mem i
        | inr n => exact Subgroup.le_normalizer ⟨FreeGroup.of n, rfl⟩
      | mul u₁ u₂ hu₁ hu₂ =>
        rw [map_mul, map_mul]
        exact Subgroup.mul_mem _ hu₁ hu₂
    | mul w₁ w₂ hw₁ hw₂ =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hw₁ hw₂
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
  intro q _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K q
  exact hall w

/-- Finite normal extension theorem for relative finite presentability: if `H ≤ G` is finitely
generated, `N ⊴ G` is finite normal, and `H.map (QuotientGroup.mk' N)` is finitely presented over
inside `G ⧸ N`, then `H` is finitely presented over inside `G`. -/
theorem lem2_finite_normal_extension {G : Type u} [Group G] {H : Subgroup G} [hHfg : Group.FG H]
    {N : Subgroup G} [hNnorm : N.Normal] [hNfin : Finite N]
    (hq : (H.map (QuotientGroup.mk' N)).IsFinitelyPresentedOver) :
    H.IsFinitelyPresentedOver := by
  classical
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let Hbar : Subgroup (G ⧸ N) := H.map q
  obtain ⟨m, fbar, hφbar_surj, B₀, hB₀fin, hB₀ker⟩ :=
    MonoidHom.isFinitelyPresentedOver_iff.mp (Subgroup.isFinitelyPresentedOver_iff.mp hq)
  let φbar : Monoid.Coprod Hbar (FreeGroup (Fin m)) →* G ⧸ N :=
    Monoid.Coprod.lift Hbar.subtype (FreeGroup.lift fbar)
  choose a ha using fun i : Fin m ↦ QuotientGroup.mk'_surjective N (fbar i)
  obtain ⟨X, hX⟩ := Group.isMulFG_iff.mp hHfg
  let gFun : Fin m ⊕ N → G := Sum.elim a (fun n ↦ (n : G))
  let Φ : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) →* G :=
    Monoid.Coprod.lift H.subtype (FreeGroup.lift gFun)
  let ιA : Monoid.Coprod H (FreeGroup (Fin m)) →* Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) :=
    Monoid.Coprod.map (.id H) (FreeGroup.map Sum.inl)
  let ιN : FreeGroup N →* Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) :=
    Monoid.Coprod.inr.comp (FreeGroup.map Sum.inr)
  let qH : H →* Hbar := (q.comp H.subtype).codRestrict Hbar fun h ↦ ⟨h.1, h.2, rfl⟩
  have hqH_surj : Function.Surjective qH := by
    rintro ⟨_, ⟨h, hh, rfl⟩⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  let σ : Monoid.Coprod H (FreeGroup (Fin m)) →* Monoid.Coprod Hbar (FreeGroup (Fin m)) :=
    Monoid.Coprod.map qH (.id (FreeGroup (Fin m)))
  have hσ_surj : Function.Surjective σ := by
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inl hb =>
      obtain ⟨h, rfl⟩ := hqH_surj hb
      exact ⟨Monoid.Coprod.inl h, by simp [σ]⟩
    | inr u => exact ⟨Monoid.Coprod.inr u, by simp [σ]⟩
    | mul u v hu hv =>
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      exact ⟨x * y, map_mul _ x y⟩
  have hqΦ_ιA : q.comp (Φ.comp ιA) = φbar.comp σ :=
    Monoid.Coprod.hom_ext
      (MonoidHom.ext fun h ↦ by
        simp only [MonoidHom.comp_apply, Φ, ιA, φbar, σ, Monoid.Coprod.map_apply_inl,
          Monoid.Coprod.lift_apply_inl, MonoidHom.id_apply, Subgroup.coe_subtype]
        rfl)
      (FreeGroup.ext_hom _ _ fun i ↦ by simpa [Φ, ιA, φbar, σ, gFun, q] using ha i)
  have hΦ_surj : Function.Surjective Φ := fun g ↦ by
    obtain ⟨wbar, hwbar⟩ := hφbar_surj (q g)
    obtain ⟨w, rfl⟩ := hσ_surj wbar
    have hdiff : g * (Φ (ιA w))⁻¹ ∈ N := by
      have h1 : q (Φ (ιA w)) = φbar (σ w) := DFunLike.congr_fun hqΦ_ιA w
      have h2 : q (g * (Φ (ιA w))⁻¹) = 1 := by
        rw [map_mul, map_inv, h1, hwbar, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h2
    refine ⟨ιN (FreeGroup.of ⟨g * (Φ (ιA w))⁻¹, hdiff⟩) * ιA w, ?_⟩
    simp [map_mul, Φ, ιN, gFun]
  choose bLift hbLift using fun b : B₀ ↦ hσ_surj b.1
  have hbLift_mem_N : ∀ b : B₀, Φ (ιA (bLift b)) ∈ N := fun b ↦ by
    have h1 : q (Φ (ιA (bLift b))) = φbar (σ (bLift b)) := DFunLike.congr_fun hqΦ_ιA (bLift b)
    have h2 : φbar b.1 = 1 := MonoidHom.mem_ker.mp (hB₀ker ▸ Subgroup.subset_normalClosure b.2)
    have h3 : q (Φ (ιA (bLift b))) = 1 := by rw [h1, hbLift b, h2]
    exact (QuotientGroup.eq_one_iff _).mp h3
  let R₁ : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) :=
    Set.range fun p : N × N ↦
      Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.1)) *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.2)) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr (p.1 * p.2))))⁻¹
  let R₂ : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) :=
    (Set.range fun p : Fin m × N ↦
      Monoid.Coprod.inr (FreeGroup.of (Sum.inl p.1)) *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.2)) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inl p.1)))⁻¹ *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨a p.1 * (p.2 : G) * (a p.1)⁻¹,
          hNnorm.conj_mem _ p.2.2 _⟩)))⁻¹) ∪
    (Set.range fun p : Fin m × N ↦
      (Monoid.Coprod.inr (FreeGroup.of (Sum.inl p.1)))⁻¹ *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.2)) *
        Monoid.Coprod.inr (FreeGroup.of (Sum.inl p.1)) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(a p.1)⁻¹ * (p.2 : G) * a p.1,
          hNnorm.conj_mem' _ p.2.2 _⟩)))⁻¹)
  let R₃ : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) :=
    (Set.range fun p : X × N ↦
      Monoid.Coprod.inl p.1.1 * Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.2)) *
        (Monoid.Coprod.inl p.1.1)⁻¹ *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(p.1.1 : G) * (p.2 : G) * (p.1.1 : G)⁻¹,
          hNnorm.conj_mem _ p.2.2 _⟩)))⁻¹) ∪
    (Set.range fun p : X × N ↦
      (Monoid.Coprod.inl p.1.1)⁻¹ * Monoid.Coprod.inr (FreeGroup.of (Sum.inr p.2)) *
        Monoid.Coprod.inl p.1.1 *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨(p.1.1 : G)⁻¹ * (p.2 : G) * (p.1.1 : G),
          hNnorm.conj_mem' _ p.2.2 _⟩)))⁻¹)
  let HN : Set G := (H ⊓ N : Subgroup G)
  have hHN_fin : Finite HN := by
    have hinj : Function.Injective (fun x : HN ↦ (⟨x.1, x.2.2⟩ : N)) := fun x y h ↦
      Subtype.ext (congrArg (Subtype.val : N → G) h)
    exact Finite.of_injective _ hinj
  let R₄ : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) :=
    Set.range fun y : HN ↦
      Monoid.Coprod.inl (⟨y.1, y.2.1⟩ : H) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨y.1, y.2.2⟩)))⁻¹
  have : Finite B₀ := hB₀fin.to_subtype
  let R₅ : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) :=
    Set.range fun b : B₀ ↦
      ιA (bLift b) *
        (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨Φ (ιA (bLift b)), hbLift_mem_N b⟩)))⁻¹
  let R : Set (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) := R₁ ∪ R₂ ∪ R₃ ∪ R₄ ∪ R₅
  have hR_fin : R.Finite :=
    ((((Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))).union
      ((Set.finite_range _).union (Set.finite_range _))).union (Set.finite_range _)).union
      (Set.finite_range _)
  let K : Subgroup (Monoid.Coprod H (FreeGroup (Fin m ⊕ N))) := Subgroup.normalClosure R
  have hK_le : K ≤ Φ.ker := Subgroup.normalClosure_le_normal fun r hr ↦ by
    rcases hr with
      (((⟨p, rfl⟩ | (⟨p, rfl⟩ | ⟨p, rfl⟩)) | (⟨p, rfl⟩ | ⟨p, rfl⟩)) | ⟨y, rfl⟩) | ⟨b, rfl⟩
    · simp [Φ, gFun]
    · simp [Φ, gFun]
    · simp [Φ, gFun]
    · simp [Φ, gFun]
    · simp [Φ, gFun]
    · simp [Φ, gFun]
    · simp [Φ, gFun]
  have hKer_eq : K = Φ.ker := by
    refine le_antisymm hK_le fun w hw ↦ ?_
    let Q := Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) ⧸ K
    let π : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) →* Q := QuotientGroup.mk' K
    let Ntilde : Subgroup Q := (π.comp ιN).range
    have hNtilde_norm : Ntilde.Normal :=
      normal_of_conj_generators X hX
        (fun x n ↦ Subgroup.subset_normalClosure
          (Or.inl (Or.inl (Or.inr (Or.inl ⟨(x, n), rfl⟩)))))
        (fun x n ↦ Subgroup.subset_normalClosure
          (Or.inl (Or.inl (Or.inr (Or.inr ⟨(x, n), rfl⟩)))))
        a
        (fun i n ↦ Subgroup.subset_normalClosure
          (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨(i, n), rfl⟩))))))
        (fun i n ↦ Subgroup.subset_normalClosure
          (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨(i, n), rfl⟩))))))
    have hmul_N (n₁ n₂ : N) :
        π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n₁))) *
          π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n₂))) =
        π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr (n₁ * n₂)))) := by
      have h1 : π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n₁)) *
          Monoid.Coprod.inr (FreeGroup.of (Sum.inr n₂)) *
          (Monoid.Coprod.inr (FreeGroup.of (Sum.inr (n₁ * n₂))))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Or.inl (Or.inl (Or.inl (Or.inl ⟨(n₁, n₂), rfl⟩)))))
      rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    have hone_N : π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr (1 : N)))) = 1 := by
      have h11 := hmul_N 1 1; rw [mul_one] at h11; simpa using h11
    let jN : N →* Q :=
      { toFun := fun n ↦ π (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)))
        map_one' := hone_N
        map_mul' := fun n₁ n₂ ↦ (hmul_N n₁ n₂).symm }
    have hπ_ιN : π.comp ιN = jN.comp FreeGroup.prod :=
      FreeGroup.ext_hom _ _ fun n ↦ by simp [ιN, jN]
    let ρ : Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) →* Q ⧸ Ntilde :=
      (QuotientGroup.mk' Ntilde).comp π
    have hρ_ιN : ∀ u : FreeGroup N, ρ (ιN u) = 1 := fun u ↦
      (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
    have hρ_factor : ∀ h : H, qH h = 1 → ρ (Monoid.Coprod.inl h) = 1 := by
      intro h hh
      have hhN : (h : G) ∈ N := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
        exact Subtype.ext_iff.mp hh
      have h4 : π (Monoid.Coprod.inl h *
          (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨h.1, hhN⟩)))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨⟨h.1, h.2, hhN⟩, rfl⟩)))
      rw [map_mul, map_inv, mul_inv_eq_one] at h4
      change QuotientGroup.mk' Ntilde (π (Monoid.Coprod.inl h)) = 1
      rw [h4]
      exact hρ_ιN (FreeGroup.of ⟨h.1, hhN⟩)
    let qH_equiv : (H ⧸ qH.ker) ≃* Hbar := QuotientGroup.quotientKerEquivOfSurjective qH hqH_surj
    let ψHbar : Hbar →* Q ⧸ Ntilde :=
      (QuotientGroup.lift qH.ker (ρ.comp Monoid.Coprod.inl) hρ_factor).comp
        qH_equiv.symm.toMonoidHom
    have hψHbar_qH : ψHbar.comp qH = ρ.comp Monoid.Coprod.inl := by
      ext h
      have hq : qH_equiv.symm (qH h) = QuotientGroup.mk h := by
        rw [MulEquiv.symm_apply_eq]; rfl
      change QuotientGroup.lift qH.ker (ρ.comp Monoid.Coprod.inl) hρ_factor
        (qH_equiv.symm (qH h)) = _
      rw [hq]; rfl
    let ψbar : Monoid.Coprod Hbar (FreeGroup (Fin m)) →* Q ⧸ Ntilde :=
      Monoid.Coprod.lift ψHbar
        (FreeGroup.lift fun i ↦ ρ (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i))))
    have hψbar_σ : ψbar.comp σ = ρ.comp ιA :=
      Monoid.Coprod.hom_ext
        (by
          ext h
          change ψHbar (qH h) = ρ (Monoid.Coprod.inl h)
          exact DFunLike.congr_fun hψHbar_qH h)
        (FreeGroup.ext_hom _ _ fun i ↦ by simp [ψbar, σ, ιA])
    have hψbar_ker : φbar.ker ≤ ψbar.ker := by
      rw [← hB₀ker]
      refine Subgroup.normalClosure_le_normal fun b hb ↦ ?_
      have hbl : σ (bLift ⟨b, hb⟩) = b := hbLift ⟨b, hb⟩
      change ψbar b = 1
      rw [← hbl]
      change (ψbar.comp σ) (bLift ⟨b, hb⟩) = 1
      rw [hψbar_σ, MonoidHom.comp_apply]
      have h5 : π (ιA (bLift ⟨b, hb⟩) *
          (Monoid.Coprod.inr (FreeGroup.of (Sum.inr ⟨Φ (ιA (bLift ⟨b, hb⟩)),
            hbLift_mem_N ⟨b, hb⟩⟩)))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Or.inr ⟨⟨b, hb⟩, rfl⟩))
      rw [map_mul, map_inv, mul_inv_eq_one] at h5
      change QuotientGroup.mk' Ntilde (π (ιA (bLift ⟨b, hb⟩))) = 1
      rw [h5]
      exact hρ_ιN (FreeGroup.of ⟨Φ (ιA (bLift ⟨b, hb⟩)), hbLift_mem_N ⟨b, hb⟩⟩)
    let φbar_equiv : (Monoid.Coprod Hbar (FreeGroup (Fin m)) ⧸ φbar.ker) ≃* G ⧸ N :=
      QuotientGroup.quotientKerEquivOfSurjective φbar hφbar_surj
    let θbar : G ⧸ N →* Q ⧸ Ntilde :=
      (QuotientGroup.lift φbar.ker ψbar hψbar_ker).comp φbar_equiv.symm.toMonoidHom
    have hθbar_qΦ : θbar.comp (q.comp Φ) = ρ := by
      refine Monoid.Coprod.hom_ext (MonoidHom.ext fun h ↦ ?_)
        (FreeGroup.ext_hom _ _ (Sum.rec (fun i ↦ ?_) (fun n ↦ ?_)))
      · have hq1 : q (Φ (Monoid.Coprod.inl h)) = φbar (Monoid.Coprod.inl (qH h)) := by
          simp only [Φ, φbar, Monoid.Coprod.lift_apply_inl, Subgroup.coe_subtype]
          rfl
        have hq2 : φbar_equiv.symm (q (Φ (Monoid.Coprod.inl h))) =
            QuotientGroup.mk (Monoid.Coprod.inl (qH h)) := by
          rw [MulEquiv.symm_apply_eq]; exact hq1
        change QuotientGroup.lift φbar.ker ψbar hψbar_ker
          (φbar_equiv.symm (q (Φ (Monoid.Coprod.inl h)))) = ρ (Monoid.Coprod.inl h)
        rw [hq2, QuotientGroup.lift_mk,
          show ψbar (Monoid.Coprod.inl (qH h)) = ψHbar (qH h) from rfl]
        exact DFunLike.congr_fun hψHbar_qH h
      · have hq1 : q (Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))) =
            φbar (Monoid.Coprod.inr (FreeGroup.of i)) := by
          simpa [Φ, φbar, gFun, q] using ha i
        have hq2 : φbar_equiv.symm (q (Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i))))) =
            QuotientGroup.mk (Monoid.Coprod.inr (FreeGroup.of i)) := by
          rw [MulEquiv.symm_apply_eq]; exact hq1
        change QuotientGroup.lift φbar.ker ψbar hψbar_ker
          (φbar_equiv.symm (q (Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))))) =
          ρ (Monoid.Coprod.inr (FreeGroup.of (Sum.inl i)))
        rw [hq2, QuotientGroup.lift_mk]
        simp [ψbar]
      · have hq1 : q (Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n)))) = 1 := by
          simp only [Φ, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of, gFun, Sum.elim_inr]
          exact (QuotientGroup.eq_one_iff (n : G)).mpr n.2
        change θbar (q (Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n))))) = _
        rw [hq1, map_one]
        exact (hρ_ιN (FreeGroup.of n)).symm
    have hρw : ρ w = 1 := by
      have h1 : θbar (q (Φ w)) = ρ w := DFunLike.congr_fun hθbar_qΦ w
      rw [← h1, MonoidHom.mem_ker.mp hw, map_one, map_one]
    have hπw_mem : π w ∈ Ntilde := (QuotientGroup.eq_one_iff (π w)).mp hρw
    obtain ⟨u, hu⟩ := hπw_mem
    let n : N := FreeGroup.prod u
    have hπw_eq : π w = jN n := by
      rw [← hu]
      exact DFunLike.congr_fun hπ_ιN u
    let θ : Q →* G := QuotientGroup.lift K Φ hK_le
    have hθ_jN : θ (jN n) = (n : G) := by
      change Φ (Monoid.Coprod.inr (FreeGroup.of (Sum.inr n))) = (n : G)
      simp [Φ, gFun]
    have hn1 : n = 1 := Subtype.ext <| by
      rw [← hθ_jN, ← hπw_eq]
      exact MonoidHom.mem_ker.mp hw
    have hπw1 : π w = 1 := by rw [hπw_eq, hn1, map_one]
    exact (QuotientGroup.eq_one_iff w).mp hπw1
  let eFin : Fin m ⊕ N ≃ Fin (m + Nat.card N) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) (Finite.equivFin N)).trans finSumFinEquiv
  let E : Monoid.Coprod H (FreeGroup (Fin (m + Nat.card N))) ≃*
      Monoid.Coprod H (FreeGroup (Fin m ⊕ N)) :=
    MulEquiv.coprodCongr (MulEquiv.refl H) (FreeGroup.freeGroupCongr eFin.symm)
  refine Subgroup.isFinitelyPresentedOver_iff.mpr
    (MonoidHom.isFinitelyPresentedOver_iff.mpr ⟨m + Nat.card N, gFun ∘ eFin.symm, ?_, ?_⟩)
  · have hcomp : Monoid.Coprod.lift H.subtype (FreeGroup.lift (gFun ∘ eFin.symm)) =
        Φ.comp E.toMonoidHom :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [Φ, E])
        (FreeGroup.ext_hom _ _ fun _ ↦ by simp [Φ, E])
    rw [hcomp]
    exact hΦ_surj.comp E.surjective
  · have hcomp : Monoid.Coprod.lift H.subtype (FreeGroup.lift (gFun ∘ eFin.symm)) =
        Φ.comp E.toMonoidHom :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [Φ, E])
        (FreeGroup.ext_hom _ _ fun _ ↦ by simp [Φ, E])
    have hker_eq : (Monoid.Coprod.lift H.subtype (FreeGroup.lift (gFun ∘ eFin.symm))).ker =
        Φ.ker.map E.symm.toMonoidHom := by
      rw [hcomp]
      ext z
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_map]
      exact ⟨fun hz ↦ ⟨E z, hz, E.symm_apply_apply z⟩, fun ⟨u, hu, heu⟩ ↦ by
        have : E z = u := by rw [← heu]; exact E.apply_symm_apply u
        simpa [this] using hu⟩
    rw [hker_eq]
    have hΦker_fng : Φ.ker.IsFinitelyNormallyGenerated := ⟨R, hR_fin, hKer_eq⟩
    exact hΦker_fng.map E.symm.surjective

/-- Quotient formulation of the finite normal extension theorem: identifies
`(H ⊓ N).subgroupOf H = N.subgroupOf H`, links the canonical injection
`ι : H ⧸ N.subgroupOf H →* G ⧸ N` with `H.map (QuotientGroup.mk' N)` via
`H.map (QuotientGroup.mk' N) ≃* H ⧸ N.subgroupOf H`, and deduces `H.IsFinitelyPresentedOver` from
`ι.IsFinitelyPresentedOver` when `[Group.FG H]`. -/
theorem lem2_finite_normal_extension_quotient {G : Type u} [Group G] {H : Subgroup G}
    [Group.FG H] {N : Subgroup G} [N.Normal] [Finite N] :
    let ι : H ⧸ N.subgroupOf H →* G ⧸ N :=
      QuotientGroup.lift (N.subgroupOf H) ((QuotientGroup.mk' N).comp H.subtype)
        fun h hh ↦ (QuotientGroup.eq_one_iff (h : G)).mpr hh
    (H ⊓ N).subgroupOf H = N.subgroupOf H ∧
      Function.Injective ι ∧
      Nonempty (H.map (QuotientGroup.mk' N) ≃* H ⧸ N.subgroupOf H) ∧
      (ι.IsFinitelyPresentedOver → H.IsFinitelyPresentedOver) := by
  intro ι
  have hsub : (H ⊓ N).subgroupOf H = N.subgroupOf H := by
    ext h; simp [Subgroup.mem_subgroupOf]
  have hker : ι.ker = ⊥ := by
    ext q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (h : G) = 1 ↔ QuotientGroup.mk h = 1
    simp [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hinj : Function.Injective ι := (MonoidHom.ker_eq_bot_iff ι).mp hker
  have hrange : ι.range = H.map (QuotientGroup.mk' N) := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨(h : G), h.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩
  have hequiv : H.map (QuotientGroup.mk' N) ≃* H ⧸ N.subgroupOf H :=
    ((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).symm
  refine ⟨hsub, hinj, ⟨hequiv⟩, fun hfp ↦ ?_⟩
  exact lem2_finite_normal_extension
    (hrange ▸ (MonoidHom.isFinitelyPresentedOver_iff_range hinj).mp hfp)

end FiniteNormalExtension

/-! ### 3. Lemma 3: Retract Criterion -/

section RetractCriterion

/-- Homomorphism form of the retract criterion: if `ι : H →* G` is finitely presented over `H`, then
`ι` is relatively algebraically closed if and only if `ι` is a retract. -/
theorem lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver
    {H : Type u} {G : Type v} [Group H] [Group G] {ι : H →* G}
    (hfp : ι.IsFinitelyPresentedOver) :
    ι.IsRelAlgebraicallyClosed ↔ ι.IsRetract := by
  refine ⟨fun hrac ↦ ?_, fun hret ↦ hret.isInfAlgebraicallyClosed.isRelAlgebraicallyClosed⟩
  obtain ⟨m, f, hsurj, B, hBfin, hBker⟩ := MonoidHom.isFinitelyPresentedOver_iff.mp hfp
  let φ : GX H (Fin m) →* G := TauCeti.GroupAlgGeom.eval ι f
  have hφ_eq : φ = Monoid.Coprod.lift ι (FreeGroup.lift f) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [φ])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [φ])
  have hφ_surj : Function.Surjective φ := hφ_eq ▸ hsurj
  have hφ_ker : Subgroup.normalClosure B = φ.ker := hφ_eq ▸ hBker
  have hf_sol : f ∈ V ι B := mem_V.mpr fun b hb ↦ by
    change b ∈ φ.ker
    rw [← hφ_ker]
    exact Subgroup.subset_normalClosure hb
  obtain ⟨h, hh⟩ := hrac m B hBfin ⟨f, hf_sol⟩
  have hker_le : φ.ker ≤ (TauCeti.GroupAlgGeom.eval (.id H) h).ker := by
    rw [← hφ_ker]
    exact Subgroup.normalClosure_le_normal fun b hb ↦ mem_V.mp hh b hb
  let qEquiv : (GX H (Fin m) ⧸ φ.ker) ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  let qLift : (GX H (Fin m) ⧸ φ.ker) →* H :=
    QuotientGroup.lift φ.ker (TauCeti.GroupAlgGeom.eval (.id H) h) fun _ hw ↦ hker_le hw
  refine ⟨qLift.comp qEquiv.symm.toMonoidHom, ?_⟩
  ext x
  have hq : qEquiv.symm (ι x) = QuotientGroup.mk (Monoid.Coprod.inl x) := by
    rw [MulEquiv.symm_apply_eq]
    change ι x = φ (Monoid.Coprod.inl x)
    simp [φ]
  change qLift (qEquiv.symm (ι x)) = x
  rw [hq]
  simp [qLift]

/-- Retract criterion for relatively finitely presented subgroups: if `H ≤ G` is finitely presented
over in the pointed sense, then `H` is relatively algebraically closed in `G` if and only if `H` is
a retract of `G`. -/
theorem lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver
    {G : Type u} [Group G] {H : Subgroup G} (hfp : H.IsFinitelyPresentedOver) :
    H.IsRelAlgebraicallyClosed ↔ H.IsRetract := by
  rw [← MonoidHom.isRelAlgebraicallyClosed_subtype_iff, ← MonoidHom.isRetract_subtype_iff]
  exact lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver
    (Subgroup.isFinitelyPresentedOver_iff.mp hfp)

end RetractCriterion

/-! ### 4. Lemma 5: Fibered Product Relative Finite Presentability and Positive Witness -/

section FiberedProducts

private def kernelSubgroup {H : Type u} [Group H] (L : Subgroup H) [L.Normal] (t : ℕ) :
    Subgroup (Subgroup.fiberedProduct L t) where
  carrier := { f : Subgroup.fiberedProduct L t | ∀ i : Fin t, (f : Fin t → H) i ∈ L }
  one_mem' _ := L.one_mem
  mul_mem' ha hb i := L.mul_mem (ha i) (hb i)
  inv_mem' ha i := L.inv_mem (ha i)

private instance kernelSubgroup_normal {H : Type u} [Group H] (L : Subgroup H) [L.Normal]
    (t : ℕ) : (kernelSubgroup L t).Normal := ⟨fun f hf g i ↦
  ‹L.Normal›.conj_mem _ (hf i) ((g : Fin t → H) i)⟩

private instance kernelSubgroup_finite {H : Type u} [Group H] (L : Subgroup H) [L.Normal]
    [Finite L] (t : ℕ) : Finite (kernelSubgroup L t) := by
  have hinj : Function.Injective (fun x : kernelSubgroup L t ↦
      (fun i : Fin t ↦ (⟨(x.1 : Fin t → H) i, x.2 i⟩ : L))) := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  exact Finite.of_injective _ hinj

/-- Subgroup range form of fibered-product relative finite presentability: for a finitely generated
group `H`, finite normal subgroup `L ⊴ H`, and `0 < t`, the diagonal subgroup
`(diagHom L t).range ≤ fiberedProduct L t` is finitely presented over. -/
theorem lem5_fiberedProduct_range_isFinitelyPresentedOver {H : Type u} [Group H] [Group.FG H]
    (L : Subgroup H) [L.Normal] [Finite L] {t : ℕ} (ht : 0 < t) :
    (Subgroup.fiberedProduct.diagHom L t).range.IsFinitelyPresentedOver := by
  let N := kernelSubgroup L t
  have hFG_range : Group.FG (Subgroup.fiberedProduct.diagHom L t).range :=
    Group.fg_of_surjective ((Subgroup.fiberedProduct.diagHom L t).rangeRestrict_surjective)
  refine lem2_finite_normal_extension (N := N) ?_
  have hmap_top :
      (Subgroup.fiberedProduct.diagHom L t).range.map (QuotientGroup.mk' N) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N q
    let h₀ : H := (f : Fin t → H) ⟨0, ht⟩
    refine ⟨Subgroup.fiberedProduct.diagHom L t h₀, ⟨h₀, rfl⟩, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    intro i
    change ((Subgroup.fiberedProduct.diagHom L t h₀ : Fin t → H) i)⁻¹ * (f : Fin t → H) i ∈ L
    have h1 : h₀⁻¹ * (f : Fin t → H) i = h₀⁻¹ * ((f : Fin t → H) i * h₀⁻¹) * h₀ := by group
    rw [Subgroup.fiberedProduct.diagHom_apply, h1]
    exact ‹L.Normal›.conj_mem' _ ((Subgroup.mem_fiberedProduct_iff L t).mp f.2 i ⟨0, ht⟩) h₀
  rw [hmap_top]
  exact Subgroup.isFinitelyPresentedOver_top _

/-- Relative finite presentability of the diagonal embedding into a fibered product: for a finitely
generated group `H`, finite normal subgroup `L ⊴ H`, and `0 < t`, the diagonal embedding
`diagHom L t : H →* fiberedProduct L t` is finitely presented over `H`. -/
theorem lem5_fiberedProduct_isFinitelyPresentedOver {H : Type u} [Group H] [Group.FG H]
    (L : Subgroup H) [L.Normal] [Finite L] {t : ℕ} (ht : 0 < t) :
    (Subgroup.fiberedProduct.diagHom L t).IsFinitelyPresentedOver :=
  (MonoidHom.isFinitelyPresentedOver_iff_range
    (Subgroup.fiberedProduct.diagHom_injective L ht)).mpr
    (lem5_fiberedProduct_range_isFinitelyPresentedOver L ht)

/-- Positive witness: the transposition subgroup `⟨(0 1)⟩ ≤ Equiv.Perm (Fin 3)` is finitely
presented over (an application of `lem2_finite_normal_extension` with finite normal subgroup `⊤`).
-/
theorem isFinitelyPresentedOver_zpowers_swap_finThree :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsFinitelyPresentedOver := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  have hFG : Group.FG H := Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩
  refine lem2_finite_normal_extension (N := ⊤) ?_
  have htop : H.map (QuotientGroup.mk' (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      have h1 : Subsingleton (Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :=
        QuotientGroup.subsingleton_quotient_top
      exact Nat.card_eq_of_bijective Subtype.val
        ⟨Subtype.val_injective, fun x ↦ ⟨1, Subsingleton.elim _ x⟩⟩)
  rw [htop]
  exact Subgroup.isFinitelyPresentedOver_top _

end FiberedProducts

end Papers.arxiv_2301_02752
