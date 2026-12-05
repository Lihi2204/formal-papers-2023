module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Weiner, "Realization of an arbitrary
   structure of perfect distinguishability of states in general probability theory",
   arXiv:2301.06553 (v1), https://arxiv.org/abs/2301.06553v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Set
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Joint Perfect Distinguishability and Independence Systems

This module formalizes the general probability theory (GPT) measurement and distinguishability
framework from Sections 2.2–2.3 and the independence-system preliminaries from Section 3 of
Mihály Weiner, *"Realization of an arbitrary structure of perfect distinguishability of states
in general probability theory"* (`arXiv:2301.06553v1`).

In a convex state space `X`, a finite indexed family of states `s : H → X` is *jointly perfectly
distinguishable* (`IsJPD s`) if there exists a finite-outcome affine measurement
`Φ : X → Δ_k` and an embedding `ι : H ↪ Fin k` such that `(Φ (s j)).weights (ι j) = 1` for
every `j : H`.

## Main declarations

* `Papers.arxiv_2301_06553.IsJPD`, `Papers.arxiv_2301_06553.SetIsJPD`: joint perfect
  distinguishability in an abstract convex space and in a convex subset of a real vector space.
* `Papers.arxiv_2301_06553.isJPD_iff_exists_affineMap_stdSimplex`,
  `Papers.arxiv_2301_06553.isJPD_fin_iff`,
  `Papers.arxiv_2301_06553.isAffineMap_to_stdSimplex_iff_convexCombPair`,
  `Papers.arxiv_2301_06553.setIsJPD_iff_exists_affine_fun`: characterizations of j.p.d.
  collections via simplex-valued affine maps and coordinatewise affine functions.
* `Papers.arxiv_2301_06553.isJPD_of_isEmpty`, `Papers.arxiv_2301_06553.isJPD_of_subsingleton`,
  `Papers.arxiv_2301_06553.IsJPD.comp_injective`,
  `Papers.arxiv_2301_06553.SetIsJPD.comp_injective`,
  `Papers.arxiv_2301_06553.IsJPD.prefix_le`, `Papers.arxiv_2301_06553.not_isJPD_of_eq`,
  `Papers.arxiv_2301_06553.isJPD_stdSimplex_single`: structural properties of j.p.d. families.
* `Papers.arxiv_2301_06553.IsIndepSystem`, `Papers.arxiv_2301_06553.isIndepSystem_jpdSubsets`,
  `Papers.arxiv_2301_06553.IsMinimallyDependent`,
  `Papers.arxiv_2301_06553.minDependentSets`,
  `Papers.arxiv_2301_06553.two_le_card_of_isMinimallyDependent`,
  `Papers.arxiv_2301_06553.ssubset_mem_of_isMinimallyDependent`,
  `Papers.arxiv_2301_06553.exists_minDependent_subset_of_notMem`,
  `Papers.arxiv_2301_06553.minDependentSets_eq_empty_of_univ_mem`: independence systems and
  minimally dependent subsets.

## Source correspondence

* Section 2.2 ("GPT in a nutshell") & Section 2.3 ("Joint perfect distinguishability"):
  `IsJPD`, `SetIsJPD`, `isJPD_iff_exists_affineMap_stdSimplex`, `isJPD_fin_iff`,
  `setIsJPD_iff_exists_affine_fun`, `IsJPD.prefix_le`, `not_isJPD_of_eq`.
* Section 1 & Section 3 ("The construction"): `IsIndepSystem`, `isIndepSystem_jpdSubsets`,
  `IsMinimallyDependent`, `minDependentSets`, `two_le_card_of_isMinimallyDependent`,
  `ssubset_mem_of_isMinimallyDependent`, `exists_minDependent_subset_of_notMem`,
  `minDependentSets_eq_empty_of_univ_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06553

open Convexity

/-! ### Convex Subsets and Binary Convex Combinations -/

/-- A convex subset `S` of a real vector space satisfies `Convexity.IsConvexSet ℝ S` with
respect to `Convexity.ConvexSpace.ofModule`. -/
theorem isConvexSet_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    let _ : Convexity.ConvexSpace ℝ E := Convexity.ConvexSpace.ofModule
    Convexity.IsConvexSet ℝ S := by
  let _ : Convexity.ConvexSpace ℝ E := Convexity.ConvexSpace.ofModule
  exact Convexity.IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy => by
    rw [Convexity.convexCombPair_eq_sum]
    exact hS hx hy ha hb hab

private lemma eq_single_of_weights_eq_one {X : Type*} {w : StdSimplex ℝ X} {i : X}
    (hi : w.weights i = 1) : w = StdSimplex.single i := by
  classical
  rw [← StdSimplex.support_weights_eq_singleton]
  ext x
  simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hxi
    have hsum : w.weights i + w.weights x ≤ 1 := by
      rw [← Finset.sum_pair (Ne.symm hxi), ← w.total, Finsupp.sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => w.weights_nonneg _
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact Finsupp.mem_support_iff.2 (by simp [hi])
      · exact Finset.mem_singleton.1 hz' ▸ Finsupp.mem_support_iff.2 hx
    have hpos : 0 < w.weights x := (w.weights_nonneg x).lt_of_ne' hx
    linarith
  · rintro rfl
    simp [hi]

private lemma convexCombPair_congr_weights {X : Type*} [ConvexSpace ℝ X]
    {s₁ t₁ s₂ t₂ : ℝ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (hs₁ : 0 ≤ s₁) (ht₁ : 0 ≤ t₁) (hst₁ : s₁ + t₁ = 1)
    (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂) (hst₂ : s₂ + t₂ = 1) (x y : X) :
    convexCombPair s₁ t₁ hs₁ ht₁ hst₁ x y = convexCombPair s₂ t₂ hs₂ ht₂ hst₂ x y := by
  subst hs
  subst ht
  rfl

private lemma isAffineMap_of_convexCombPair {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] {f : X → Y}
    (hf : ∀ (x y : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      f (convexCombPair a b ha hb hab x y) = convexCombPair a b ha hb hab (f x) (f y)) :
    IsAffineMap ℝ f := by
  classical
  refine ⟨fun w => ?_⟩
  set t := w.weights.support with hsw
  have ht : t.Nonempty := w.support_weights_nonempty
  clear_value t
  induction ht using Finset.Nonempty.cons_induction generalizing w with
  | singleton x =>
    have hw : w = StdSimplex.single x := StdSimplex.support_weights_eq_singleton.1 hsw.symm
    simp [hw]
  | cons x t hx ht ih =>
    have hwx : w.weights x ≠ 0 := by
      have hmem : x ∈ w.weights.support := hsw ▸ Finset.mem_cons_self x t
      simpa using hmem
    obtain ⟨y, hy⟩ := ht
    have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
    have hwy : w.weights y ≠ 0 := by
      have hmem : y ∈ w.weights.support := hsw ▸ Finset.mem_cons_of_mem hy
      simpa using hmem
    have hs₁ : ∃ z ∈ ({x} : Set X), w.weights z ≠ 0 := ⟨x, rfl, hwx⟩
    have hs₂ : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0 := ⟨y, hyx, hwy⟩
    let a : ℝ := (w.weights.filter (· ∈ ({x} : Set X))).sum fun _ k => k
    let b : ℝ := (w.weights.filter (· ∉ ({x} : Set X))).sum fun _ k => k
    have ha : 0 ≤ a :=
      Finset.sum_nonneg fun _ _ => by simp [Finsupp.filter_apply]; split_ifs <;> simp
    have hb : 0 ≤ b :=
      Finset.sum_nonneg fun _ _ => by simp [Finsupp.filter_apply]; split_ifs <;> simp
    have hab : a + b = 1 := by
      have hadd := (Finsupp.sum_add_index (f := w.weights.filter (· ∈ ({x} : Set X)))
        (g := w.weights.filter (· ∉ ({x} : Set X))) (h := fun _ k => k)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)).symm
      rw [Finsupp.filter_add_filter_not, w.total] at hadd
      exact hadd
    let w' : StdSimplex ℝ X := w.restrict ({x} : Set X)ᶜ hs₂
    have hw_eq : convexCombPair a b ha hb hab (StdSimplex.single x) w' = w := by
      have hdecomp := StdSimplex.convexCombPair_restrict_restrict_compl w {x} hs₁ hs₂
      rw [StdSimplex.restrict_singleton] at hdecomp
      exact (convexCombPair_congr_weights rfl rfl ha hb hab _ _ _
        (StdSimplex.single x) w').trans hdecomp
    have hw'_supp : w'.weights.support = t := by
      change (w.restrict ({x} : Set X)ᶜ hs₂).weights.support = t
      rw [StdSimplex.support_weights_restrict, ← hsw]
      ext z
      simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_cons]
      exact ⟨fun ⟨hz, hne⟩ => hz.resolve_left hne,
        fun hz => ⟨Or.inr hz, ne_of_mem_of_not_mem hz hx⟩⟩
    have ihw' : f w'.sConvexComb = (w'.map f).sConvexComb := ih w' hw'_supp.symm
    conv_lhs => rw [← hw_eq]
    conv_rhs => rw [← hw_eq]
    rw [sConvexComb_convexCombPair, sConvexComb_single, hf x w'.sConvexComb ha hb hab, ihw',
      (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair, StdSimplex.map_single,
      sConvexComb_convexCombPair, sConvexComb_single]

/-! ### Joint Perfect Distinguishability -/

/-- A finite family of states `s : H → X` in a real convex space `X` is *jointly perfectly
distinguishable* (j.p.d.) if there exists a `k`-outcome measurement (`0 < k`), modeled as an
affine map `Φ : X → Δ_k`, and an injection `ι : H ↪ Fin k` such that `(Φ (s j)).weights (ι j) = 1`
for every `j : H`. -/
@[expose]
def IsJPD {X : Type*} [ConvexSpace ℝ X] {H : Type*} (s : H → X) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (ι : H ↪ Fin k)
    (Φ : ConvexSpace.AffineMap ℝ X (StdSimplex ℝ (Fin k))),
    ∀ j : H, (Φ (s j)).weights (ι j) = 1

/-- Definitional unfolding of `IsJPD`. -/
theorem isJPD_def {X : Type*} [ConvexSpace ℝ X] {H : Type*} (s : H → X) :
    IsJPD s ↔
      ∃ (k : ℕ) (_ : 0 < k) (ι : H ↪ Fin k)
        (Φ : ConvexSpace.AffineMap ℝ X (StdSimplex ℝ (Fin k))),
        ∀ j : H, (Φ (s j)).weights (ι j) = 1 :=
  Iff.rfl

/-- A family of states `s : H → S` in a convex subset `S` of a real vector space `E` is
*jointly perfectly distinguishable* (`SetIsJPD S hS s`) if it satisfies `IsJPD` with respect to
the canonical subtype convex space structure on `S`. -/
@[expose]
def SetIsJPD {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hS : Convex ℝ S) {H : Type*} (s : H → S) : Prop :=
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  IsJPD s

/-- Definitional unfolding of `SetIsJPD`. -/
theorem setIsJPD_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hS : Convex ℝ S) {H : Type*} (s : H → S) :
    SetIsJPD S hS s ↔
      let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
      let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
      IsJPD s :=
  Iff.rfl

/-! ### Measurement and Vector-Space Characterizations -/

/-- For a nonempty finite index type `H`, a family `s : H → X` is j.p.d. if and only if there is
an `H`-outcome affine measurement `Φ : X → Δ_H` sending each `s j` to the vertex at `j`. -/
theorem isJPD_iff_exists_affineMap_stdSimplex {X : Type*} [ConvexSpace ℝ X]
    {H : Type*} [Finite H] [Nonempty H] (s : H → X) :
    IsJPD s ↔
      ∃ Φ : ConvexSpace.AffineMap ℝ X (StdSimplex ℝ H),
        ∀ j : H, (Φ (s j)).weights j = 1 := by
  classical
  let _ := Fintype.ofFinite H
  constructor
  · rintro ⟨k, hk, ι, Φ, hΦ⟩
    let r : Fin k → H := fun m =>
      if h : ∃ j : H, ι j = m then h.choose else Classical.arbitrary H
    have hr : ∀ j : H, r (ι j) = j := fun j => by
      dsimp only [r]
      split_ifs with h
      · exact ι.injective h.choose_spec
      · exact False.elim (h ⟨j, rfl⟩)
    refine ⟨(StdSimplex.affineMap (R := ℝ) r).comp Φ, fun j => ?_⟩
    have hsingle : Φ (s j) = StdSimplex.single (ι j) := eq_single_of_weights_eq_one (hΦ j)
    simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
      StdSimplex.coe_affineMap, hsingle, StdSimplex.map_single, hr]
    simp
  · rintro ⟨Φ, hΦ⟩
    let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
    refine ⟨Fintype.card H, Fintype.card_pos, e.toEmbedding,
      (StdSimplex.affineMap (R := ℝ) e).comp Φ, fun j => ?_⟩
    have hsingle : Φ (s j) = StdSimplex.single j := eq_single_of_weights_eq_one (hΦ j)
    simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
      StdSimplex.coe_affineMap, hsingle, StdSimplex.map_single, Equiv.coe_toEmbedding]
    simp

/-- For `m > 0`, a family `s : Fin m → X` is j.p.d. if and only if there is an `m`-outcome affine
measurement `Φ : X → Δ_m` sending each `s k` to the `k`-th vertex of `Δ_m`. -/
theorem isJPD_fin_iff {X : Type*} [ConvexSpace ℝ X] {m : ℕ} (hm : 0 < m) (s : Fin m → X) :
    IsJPD s ↔
      ∃ Φ : ConvexSpace.AffineMap ℝ X (StdSimplex ℝ (Fin m)),
        ∀ k : Fin m, (Φ (s k)).weights k = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact isJPD_iff_exists_affineMap_stdSimplex s

/-- A map `f : S → StdSimplex ℝ κ` from a convex subset `S` of a real vector space is affine
with respect to `ConvexSpace.subtype` if and only if it preserves binary convex combinations. -/
theorem isAffineMap_to_stdSimplex_iff_convexCombPair
    {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (hS : Convex ℝ S)
    {κ : Type*} (f : S → StdSimplex ℝ κ) :
    (let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
     let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
     IsAffineMap ℝ f) ↔
      ∀ (x y : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        f ⟨a • (x : E) + b • (y : E), hS x.2 y.2 ha hb hab⟩ =
          convexCombPair a b ha hb hab (f x) (f y) := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  have hcomb : ∀ (x y : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      convexCombPair a b ha hb hab x y =
        ⟨a • (x : E) + b • (y : E), hS x.2 y.2 ha hb hab⟩ := fun x y {a b} ha hb hab => by
    ext1
    rw [subtypeVal_convexCombPair, convexCombPair_eq_sum]
  constructor
  · intro hf x y a b ha hb hab
    rw [← hcomb x y ha hb hab]
    exact hf.map_convexCombPair ha hb hab x y
  · intro hf
    refine isAffineMap_of_convexCombPair fun x y {a b} ha hb hab => ?_
    rw [hcomb x y ha hb hab]
    exact hf x y ha hb hab

/-- Pure vector-space characterization of `SetIsJPD S hS s` for nonempty `H`: `s : H → S` is j.p.d.
if and only if there exists a map `Φ : S → (H → ℝ)` preserving binary convex combinations, taking
values in the standard simplex, and satisfying `(Φ (s j)) j = 1` for all `j : H`. -/
theorem setIsJPD_iff_exists_affine_fun {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hS : Convex ℝ S) {H : Type*} [Fintype H] [Nonempty H] (s : H → S) :
    SetIsJPD S hS s ↔
      ∃ Φ : S → (H → ℝ),
        (∀ (x y : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          Φ ⟨a • (x : E) + b • (y : E), hS x.2 y.2 ha hb hab⟩ = a • Φ x + b • Φ y) ∧
        (∀ x : S, (∀ j : H, 0 ≤ Φ x j) ∧ ∑ j : H, Φ x j = 1) ∧
        (∀ j : H, Φ (s j) j = 1) := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  rw [setIsJPD_def, isJPD_iff_exists_affineMap_stdSimplex]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨fun x => ⇑(Ψ x).weights, fun x y {a b} ha hb hab => ?_, fun x => ?_, hΨ⟩
    · have hmap :=
        (isAffineMap_to_stdSimplex_iff_convexCombPair S hS Ψ).mp Ψ.isAffineMap x y ha hb hab
      ext j
      have hw := congrArg (fun w : StdSimplex ℝ H => w.weights j) hmap
      simpa [StdSimplex.weights_convexCombPair] using hw
    · exact ⟨(Ψ x).weights_nonneg, (Ψ x).total_of_fintype⟩
  · rintro ⟨Φ, haff, hsimp, hdiag⟩
    let f : S → StdSimplex ℝ H := fun x =>
      { weights := Finsupp.equivFunOnFinite.symm (Φ x)
        nonneg := fun j => by simpa using (hsimp x).1 j
        total := by simpa [Finsupp.sum_fintype] using (hsimp x).2 }
    have hf : IsAffineMap ℝ f := by
      refine (isAffineMap_to_stdSimplex_iff_convexCombPair S hS f).mpr fun x y {a b} ha hb hab => ?_
      ext j
      have hfj := congrFun (haff x y ha hb hab) j
      simpa [f, StdSimplex.weights_convexCombPair] using hfj
    exact ⟨⟨f, hf⟩, fun j => by simpa [f] using hdiag j⟩

/-! ### Structural Properties of Joint Perfect Distinguishability -/

/-- Any empty family of states is jointly perfectly distinguishable. -/
theorem isJPD_of_isEmpty {X : Type*} [ConvexSpace ℝ X]
    {H : Type*} [IsEmpty H] (s : H → X) : IsJPD s :=
  ⟨1, Nat.one_pos, Function.Embedding.ofIsEmpty,
    ConvexSpace.AffineMap.const (StdSimplex.single (R := ℝ) (0 : Fin 1)),
    fun j => IsEmpty.elim inferInstance j⟩

/-- Any family of states indexed by a subsingleton (empty or singleton) is jointly perfectly
distinguishable. -/
theorem isJPD_of_subsingleton {X : Type*} [ConvexSpace ℝ X]
    {H : Type*} [Subsingleton H] (s : H → X) : IsJPD s :=
  ⟨1, Nat.one_pos, ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩,
    ConvexSpace.AffineMap.const (StdSimplex.single (R := ℝ) (0 : Fin 1)),
    fun _ => Finsupp.single_eq_same⟩

/-- Reindexing a j.p.d. family along an injective map preserves joint perfect
distinguishability. -/
theorem IsJPD.comp_injective {X : Type*} [ConvexSpace ℝ X]
    {H K : Type*} {s : H → X} (hs : IsJPD s)
    {f : K → H} (hf : Function.Injective f) : IsJPD (s ∘ f) := by
  rcases hs with ⟨k, hk, ι, Φ, hΦ⟩
  exact ⟨k, hk, ⟨ι ∘ f, ι.injective.comp hf⟩, Φ, fun j => hΦ (f j)⟩

/-- Reindexing a j.p.d. family in a convex set along an injective map preserves `SetIsJPD`. -/
theorem SetIsJPD.comp_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {hS : Convex ℝ S} {H K : Type*}
    {s : H → S} (hs : SetIsJPD S hS s) {f : K → H} (hf : Function.Injective f) :
    SetIsJPD S hS (s ∘ f) := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  exact IsJPD.comp_injective hs hf

/-- Any prefix `s ∘ Fin.castLE hk` (`k ≤ n`) of a j.p.d. family `s : Fin n → X` is j.p.d. -/
theorem IsJPD.prefix_le {X : Type*} [ConvexSpace ℝ X]
    {n k : ℕ} {s : Fin n → X} (hs : IsJPD s) (hk : k ≤ n) :
    IsJPD (fun j : Fin k => s (Fin.castLE hk j)) :=
  hs.comp_injective (Fin.castLE_injective hk)

/-- Any prefix `s ∘ Fin.castLE hk` (`k ≤ n`) of a j.p.d. family `s : Fin n → S` in a convex set
`S` is j.p.d. -/
theorem SetIsJPD.prefix_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {hS : Convex ℝ S} {n k : ℕ} {s : Fin n → S}
    (hs : SetIsJPD S hS s) (hk : k ≤ n) :
    SetIsJPD S hS (fun j : Fin k => s (Fin.castLE hk j)) :=
  hs.comp_injective (Fin.castLE_injective hk)

/-- A family containing two equal states at distinct indices cannot be jointly perfectly
distinguishable. -/
theorem not_isJPD_of_eq {X : Type*} [ConvexSpace ℝ X]
    {H : Type*} {s : H → X} {i j : H} (hij : i ≠ j) (hs : s i = s j) :
    ¬ IsJPD s := by
  rintro ⟨k, hk, ι, Φ, hΦ⟩
  have hi : (Φ (s i)).weights (ι i) = 1 := hΦ i
  have hj : (Φ (s i)).weights (ι j) = 1 := hs ▸ hΦ j
  have hsum : (Φ (s i)).weights (ι i) + (Φ (s i)).weights (ι j) ≤ 1 := by
    rw [← Finset.sum_pair (ι.injective.ne hij), ← (Φ (s i)).total_of_fintype]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => (Φ (s i)).weights_nonneg _
  linarith

/-- A family in a convex set containing two equal states at distinct indices cannot be jointly
perfectly distinguishable. -/
theorem not_setIsJPD_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {hS : Convex ℝ S} {H : Type*}
    {s : H → S} {i j : H} (hij : i ≠ j) (hs : s i = s j) :
    ¬ SetIsJPD S hS s := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  exact not_isJPD_of_eq hij hs

/-- The vertices `StdSimplex.single j` (`j : Fin n`) of the standard simplex form a j.p.d.
collection. -/
theorem isJPD_stdSimplex_single (n : ℕ) :
    IsJPD (fun j : Fin n => StdSimplex.single (R := ℝ) j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isJPD_of_isEmpty _
  · exact ⟨n, hn, Function.Embedding.refl _,
      ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin n)), fun j => by simp⟩

/-! ### Independence Systems and Minimally Dependent Sets -/

/-- A family `𝒜` of finite subsets of `ι` is an *independence system* if `∅ ∈ 𝒜`, every
singleton `{x}` belongs to `𝒜`, and `𝒜` is downward closed under inclusion (`IsLowerSet 𝒜`). -/
@[expose]
def IsIndepSystem {ι : Type*} (𝒜 : Set (Finset ι)) : Prop :=
  ∅ ∈ 𝒜 ∧ (∀ x : ι, {x} ∈ 𝒜) ∧ IsLowerSet 𝒜

/-- Definitional unfolding of `IsIndepSystem`. -/
theorem isIndepSystem_def {ι : Type*} (𝒜 : Set (Finset ι)) :
    IsIndepSystem 𝒜 ↔ ∅ ∈ 𝒜 ∧ (∀ x : ι, {x} ∈ 𝒜) ∧ IsLowerSet 𝒜 :=
  Iff.rfl

/-- Characterization of `IsIndepSystem`. -/
@[simp]
theorem isIndepSystem_iff {ι : Type*} (𝒜 : Set (Finset ι)) :
    IsIndepSystem 𝒜 ↔ ∅ ∈ 𝒜 ∧ (∀ x : ι, {x} ∈ 𝒜) ∧ IsLowerSet 𝒜 :=
  Iff.rfl

/-- The empty set belongs to every independence system. -/
theorem IsIndepSystem.empty_mem {ι : Type*} {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) :
    ∅ ∈ 𝒜 :=
  h𝒜.1

/-- Every singleton belongs to an independence system. -/
theorem IsIndepSystem.singleton_mem {ι : Type*} {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜)
    (x : ι) : {x} ∈ 𝒜 :=
  h𝒜.2.1 x

/-- Every independence system is a lower set under inclusion. -/
theorem IsIndepSystem.lower {ι : Type*} {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) :
    IsLowerSet 𝒜 :=
  h𝒜.2.2

/-- Downward closure under subset inclusion for an independence system. -/
theorem IsIndepSystem.subset {ι : Type*} {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜)
    {H L : Finset ι} (hH : H ∈ 𝒜) (hLH : L ⊆ H) : L ∈ 𝒜 :=
  h𝒜.2.2 hLH hH

/-- On a nonempty ground type `ι`, a lower-closed family containing all singletons is an
independence system. -/
theorem IsIndepSystem.of_singleton_of_lowerSet {ι : Type*} [Nonempty ι]
    {𝒜 : Set (Finset ι)} (hsingle : ∀ x : ι, {x} ∈ 𝒜) (hlow : IsLowerSet 𝒜) :
    IsIndepSystem 𝒜 := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  exact ⟨hlow (Finset.empty_subset {x}) (hsingle x), hsingle, hlow⟩

/-- For any convex subset `S` of a real vector space and any `n`-tuple of states `s : Fin n → S`,
the collection of index subsets `H ⊆ Fin n` whose corresponding subcollection `(s j)_{j ∈ H}` is
j.p.d. forms an independence system. -/
theorem isIndepSystem_jpdSubsets {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hS : Convex ℝ S) {n : ℕ} (s : Fin n → S) :
    IsIndepSystem { H : Finset (Fin n) | SetIsJPD S hS (fun j : H => s j.1) } := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ S := ConvexSpace.subtype S (isConvexSet_of_convex hS)
  refine ⟨?_, fun x => ?_, fun H L hLH hH => ?_⟩
  · have : IsEmpty (∅ : Finset (Fin n)) := ⟨fun j => Finset.notMem_empty j.1 j.2⟩
    exact isJPD_of_isEmpty _
  · have : Subsingleton ({x} : Finset (Fin n)) := ⟨fun a b => by
      have ha : a.1 = x := Finset.mem_singleton.mp a.2
      have hb : b.1 = x := Finset.mem_singleton.mp b.2
      exact Subtype.ext (ha.trans hb.symm)⟩
    exact isJPD_of_subsingleton _
  · change SetIsJPD S hS (fun j : H => s j.1) at hH
    let f : L → H := fun j => ⟨j.1, hLH j.2⟩
    have hf : Function.Injective f :=
      fun a b hab => Subtype.ext (congrArg (fun x : H => x.1) hab)
    exact SetIsJPD.comp_injective hH hf

/-- A finite subset `H` is *minimally dependent* with respect to `𝒜` if `H ∉ 𝒜`, whereas
removing any element `x ∈ H` produces a subset `H.erase x ∈ 𝒜`. -/
@[expose]
def IsMinimallyDependent {ι : Type*} [DecidableEq ι] (𝒜 : Set (Finset ι)) (H : Finset ι) :
    Prop :=
  H ∉ 𝒜 ∧ ∀ x ∈ H, H.erase x ∈ 𝒜

/-- Definitional unfolding of `IsMinimallyDependent`. -/
theorem isMinimallyDependent_def {ι : Type*} [DecidableEq ι]
    (𝒜 : Set (Finset ι)) (H : Finset ι) :
    IsMinimallyDependent 𝒜 H ↔ H ∉ 𝒜 ∧ ∀ x ∈ H, H.erase x ∈ 𝒜 :=
  Iff.rfl

/-- Characterization of `IsMinimallyDependent`. -/
@[simp]
theorem isMinimallyDependent_iff {ι : Type*} [DecidableEq ι]
    (𝒜 : Set (Finset ι)) (H : Finset ι) :
    IsMinimallyDependent 𝒜 H ↔ H ∉ 𝒜 ∧ ∀ x ∈ H, H.erase x ∈ 𝒜 :=
  Iff.rfl

/-- The finite family of all minimally dependent subsets of `ι` with respect to `𝒜`. -/
noncomputable def minDependentSets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝒜 : Set (Finset ι)) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (IsMinimallyDependent 𝒜)

/-- Membership in `minDependentSets 𝒜` is equivalent to `IsMinimallyDependent 𝒜`. -/
@[simp]
theorem mem_minDependentSets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (Finset ι)} {H : Finset ι} :
    H ∈ minDependentSets 𝒜 ↔ IsMinimallyDependent 𝒜 H := by
  classical
  simp [minDependentSets]

/-- Every minimally dependent set with respect to an independence system has at least `2`
elements. -/
theorem two_le_card_of_isMinimallyDependent {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) {H : Finset ι}
    (hH : IsMinimallyDependent 𝒜 H) : 2 ≤ H.card := by
  by_contra! hlt
  have hcases : H.card = 0 ∨ H.card = 1 := by omega
  rcases hcases with h0 | h1
  · obtain rfl : H = ∅ := Finset.card_eq_zero.mp h0
    exact hH.1 h𝒜.empty_mem
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact hH.1 (h𝒜.singleton_mem x)

/-- Every proper subset of a minimally dependent set in an independence system belongs to `𝒜`. -/
theorem ssubset_mem_of_isMinimallyDependent {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) {H L : Finset ι}
    (hH : IsMinimallyDependent 𝒜 H) (hLH : L ⊂ H) : L ∈ 𝒜 := by
  obtain ⟨x, hxH, hxL⟩ := Finset.exists_of_ssubset hLH
  exact h𝒜.subset (hH.2 x hxH) (Finset.subset_erase.mpr ⟨hLH.subset, hxL⟩)

/-- Every finite subset `H ∉ 𝒜` contains a minimally dependent subset `K ⊆ H`. -/
theorem exists_minDependent_subset_of_notMem {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} {H : Finset ι} (hH : H ∉ 𝒜) :
    ∃ K ⊆ H, IsMinimallyDependent 𝒜 K := by
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases hmin : ∀ x ∈ H, H.erase x ∈ 𝒜
    · exact ⟨H, Finset.Subset.rfl, hH, hmin⟩
    · push Not at hmin
      obtain ⟨x, hxH, hxnot⟩ := hmin
      obtain ⟨K, hKH, hKmin⟩ := ih (H.erase x) (Finset.erase_ssubset hxH) hxnot
      exact ⟨K, hKH.trans (Finset.erase_subset x H), hKmin⟩

/-- If the full ground set `Finset.univ` belongs to an independence system `𝒜`, then there are
no minimally dependent subsets. -/
theorem minDependentSets_eq_empty_of_univ_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) (huniv : (Finset.univ : Finset ι) ∈ 𝒜) :
    minDependentSets 𝒜 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  rw [mem_minDependentSets] at hH
  exact hH.1 (h𝒜.subset huniv (Finset.subset_univ H))

end Papers.arxiv_2301_06553
