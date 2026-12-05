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

public import Papers.arxiv_2302_03243.ExtendedDesargues

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Configuration Partition, Symmetry, and the Twenty-One Desargues Subsets

Formalization of Section 9 ( and )
of Aiden A. Bruen, *"The Extension of the Desargues Theorem, the Converse, Symmetry and
Enumeration"* (`arXiv:2302.03243v1`), unified on the canonical hyperplane-section carriers
`configPointSet`, `edgeMeetSet`, `arcSectionSimplexLeft`, `arcSectionSimplexRight`, and
`arcSectionVertex` under standard Lean axioms.

## Main declarations

* `choose_two_partition_card`, `configPointSet_eq_partition`: the binomial identity
  `(n + 3).choose 2 = 2 * (n + 1) + 1 + (n + 1).choose 2` and pairwise-disjoint decomposition of
  `configPointSet H Γ` into the two `n`-simplex images, `{arcSectionVertex H Γ}`, and
  `edgeMeetSet H Γ` (spanning a hyperplane of `H` and consisting of all corresponding edge meets).
* `vertex_persp_of_configPoint`, `perm_share_symbol_iff`, `mem_sectionLine_iff_subset_of_three_le`,
  `perm_configPoint_persp`: both proofs (direct section re-centering and permutation action on
  symbol-sharing collinearity) that every point of `configPointSet H Γ` is a center of
  perspectivity for two vertex- and face-disjoint `n`-simplexes in `H` whose corresponding edge
  intersections lie in `configPointSet H Γ` and span a hyperplane of `H`.
* `card_configPointSet_four`, `sigmaFive_tenPoint_symmetric_persp`,
  `sigmaFive_tenPoint_incidences`, `sigmaFive_twentyOne_configs`: the `n = 4` configuration of
  `21` points in `H = Σ_4`, symmetric perspective-triangle structure at every one of the `10`
  points of `edgeMeetSet H Γ`, `(10, 10, 5)` line/plane incidences in `v = Σ_3`, and `21` distinct
  `10`-point Desargues subsets.
* `exists_seven_arc_disjoint_hyperplane_rat`: Vandermonde `ℚ` witness of a `7`-point coordinate
  system in `ℙ ℚ (Fin 6 → ℚ)` avoiding a hyperplane `H`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 9:
  * Equation (9.1) and partition of `W`: `choose_two_partition_card`, `configPointSet_eq_partition`.
  * Theorem 9.1, Proof 1:
    `vertex_persp_of_configPoint`.
  * Theorem 9.1, Proof 2:
    `perm_share_symbol_iff`, `mem_sectionLine_iff_subset_of_three_le`, `perm_configPoint_persp`.
* Section 9, case `n = 4`: `card_configPointSet_four`,
  `sigmaFive_tenPoint_symmetric_persp`, `sigmaFive_tenPoint_incidences`,
  `sigmaFive_twentyOne_configs`, `exists_seven_arc_disjoint_hyperplane_rat`.

## Formalization Notes

In Section 9 (, line 1186 of `BruenDesarguesExtension.tex`),
the three intersections of corresponding sides of the triangles `{(3, 5), (3, 6), (3, 7)}` and
`{(4, 5), (4, 6), (4, 7)}` are printed as `{(4, 5), (4, 6), (4, 7)}` instead of
`{(5, 6), (5, 7), (6, 7)}`; `sigmaFive_tenPoint_symmetric_persp` establishes the true side
intersections `{(c, d)}` on the axis line `π₁ ⊓ π₂` for every choice of center `(a, b)` in
`edgeMeetSet H Γ`.
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

/-! ### Combinatorial Partition and Edge-Intersection Helpers -/

section Helpers

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma mem_span_point_iff_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {p q : ℙ F V} : q ∈ Projectivization.Subspace.span {p} ↔ q = p := by
  rw [← joinLine_self]; exact mem_joinLine_self_iff

private lemma subspace_inf_le_left {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ A := fun _ h ↦ h.1

private lemma subspace_inf_le_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ B := fun _ h ↦ h.2

private lemma subspace_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {C A B : Projectivization.Subspace F V} (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ A ⊓ B :=
  fun _ hx ↦ ⟨hCA hx, hCB hx⟩

private lemma fin_zero_ne_one {n : ℕ} : (0 : Fin (n + 3)) ≠ 1 :=
  Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])

private lemma fin_zero_ne_succ_succ {n : ℕ} (k : Fin (n + 1)) :
    (0 : Fin (n + 3)) ≠ k.succ.succ :=
  (Fin.succ_ne_zero k.succ).symm

private lemma fin_one_ne_succ_succ {n : ℕ} (k : Fin (n + 1)) :
    (1 : Fin (n + 3)) ≠ k.succ.succ :=
  Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])

private lemma card_filter_image_of_injOn {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) (hf : Set.InjOn f (A : Set α))
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (hiff : ∀ a ∈ A, P a ↔ Q (f a)) :
    ((A.image f).filter Q).card = (A.filter P).card := by
  classical
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (hf.mono fun _ ha ↦ (Finset.mem_filter.mp ha).1)]
  exact congrArg Finset.card (Finset.filter_congr fun a ha ↦ (hiff a ha).symm)

private def leftSimplexPairs (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  (Finset.univ : Finset (Fin (n + 1))).image fun k ↦ {(0 : Fin (n + 3)), k.succ.succ}

private def rightSimplexPairs (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  (Finset.univ : Finset (Fin (n + 1))).image fun k ↦ {(1 : Fin (n + 3)), k.succ.succ}

private def vertexPairFinset (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  {({(0 : Fin (n + 3)), (1 : Fin (n + 3))} : Finset (Fin (n + 3)))}

private lemma pairFinset_disjoint_parts (n : ℕ) :
    Disjoint (leftSimplexPairs n) (rightSimplexPairs n) ∧
      Disjoint (leftSimplexPairs n) (vertexPairFinset n) ∧
      Disjoint (leftSimplexPairs n) (edgeMeetPairs n) ∧
      Disjoint (rightSimplexPairs n) (vertexPairFinset n) ∧
      Disjoint (rightSimplexPairs n) (edgeMeetPairs n) ∧
      Disjoint (vertexPairFinset n) (edgeMeetPairs n) := by
  simp only [Finset.disjoint_left, leftSimplexPairs, rightSimplexPairs, vertexPairFinset,
    edgeMeetPairs_def, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter]
  have not01 : ∀ a : Fin (n + 1), a.succ.succ ∈ ({0, 1} : Finset (Fin (n + 3))) → False :=
    fun a h ↦ by
      rcases Finset.mem_insert.mp h with h0 | h1
      · exact fin_zero_ne_succ_succ a h0.symm
      · exact fin_one_ne_succ_succ a (Finset.mem_singleton.mp h1).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h0 : (0 : Fin (n + 3)) ∈ ({1, b.succ.succ} : Finset _) := by rw [hb]; simp
    rcases Finset.mem_insert.mp h0 with h | h
    · exact fin_zero_ne_one h
    · exact fin_zero_ne_succ_succ b (Finset.mem_singleton.mp h)
  · rintro _ ⟨a, rfl⟩ h; exact not01 a (by rw [← h]; simp)
  · rintro _ ⟨a, rfl⟩ ⟨hs, _⟩; exact absurd (hs (Finset.mem_insert_self 0 _)) (by simp)
  · rintro _ ⟨a, rfl⟩ h; exact not01 a (by rw [← h]; simp)
  · rintro _ ⟨a, rfl⟩ ⟨hs, _⟩
    have h1 : 2 ≤ (1 : Fin (n + 3)).1 := hs (Finset.mem_insert_self 1 _)
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at h1
  · rintro _ rfl ⟨hs, _⟩; exact absurd (hs (Finset.mem_insert_self 0 _)) (by simp)

private lemma pairFinset_eq_partition (n : ℕ) :
    pairFinset n =
      leftSimplexPairs n ∪ rightSimplexPairs n ∪ vertexPairFinset n ∪ edgeMeetPairs n := by
  ext s; simp only [mem_pairFinset_iff, Finset.mem_union]
  refine ⟨fun hs ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    have pshift : ∀ c x : Fin (n + 3), 2 ≤ x.1 →
        ∃ k : Fin (n + 1), ({c, k.succ.succ} : Finset (Fin (n + 3))) = {c, x} :=
      fun c x hx ↦ ⟨⟨x.1 - 2, by have := x.isLt; omega⟩,
        by congr 2; exact Fin.ext (by simp; omega)⟩
    by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2
    · interval_cases ha1 : a.1 <;> interval_cases hb1 : b.1
      · exact absurd (Fin.ext (ha1.trans hb1.symm)) hab
      · left; right; rw [vertexPairFinset, Finset.mem_singleton, show a = 0 from Fin.ext ha1,
          show b = 1 from Fin.ext (by simp [hb1, Nat.mod_eq_of_lt (by omega : 1 < n + 3)])]
      · left; right; rw [vertexPairFinset, Finset.mem_singleton, Finset.pair_comm,
          show a = 1 from Fin.ext (by simp [ha1, Nat.mod_eq_of_lt (by omega : 1 < n + 3)]),
          show b = 0 from Fin.ext hb1]
      · exact absurd (Fin.ext (ha1.trans hb1.symm)) hab
    · obtain ⟨k, hk⟩ := pshift a b (Nat.le_of_not_lt hb)
      interval_cases ha1 : a.1
      · have ha0 : a = 0 := Fin.ext ha1; subst ha0
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)))
      · have ha0 : a = 1 := Fin.ext (by simp [ha1, Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
        subst ha0
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)))
    · obtain ⟨k, hk⟩ := pshift b a (Nat.le_of_not_lt ha)
      interval_cases hb1 : b.1
      · have hb0 : b = 0 := Fin.ext hb1; subst hb0
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by
          simpa [Finset.pair_comm] using hk⟩)))
      · have hb0 : b = 1 := Fin.ext (by simp [hb1, Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
        subst hb0
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by
          simpa [Finset.pair_comm] using hk⟩)))
    · right; rw [edgeMeetPairs_def]
      exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rcases Finset.mem_insert.mp hx with rfl | hx <;>
          [exact Nat.le_of_not_lt ha;
           (rw [Finset.mem_singleton.mp hx]; exact Nat.le_of_not_lt hb)]⟩,
        Finset.card_pair hab⟩
  · rcases h with (((hL | hR) | hV) | hE)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hL
      exact Finset.card_pair (fin_zero_ne_succ_succ k)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hR
      exact Finset.card_pair (fin_one_ne_succ_succ k)
    · rw [Finset.mem_singleton.mp hV]
      exact Finset.card_pair fin_zero_ne_one
    · rw [edgeMeetPairs_def] at hE; exact (Finset.mem_powersetCard.mp hE).2

private lemma sectionPoint_mem_span_arc_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {S : Finset (Fin (n + 3))} {x y : Fin (n + 3)} (hxy : x ≠ y)
    (hcard : (insert x (insert y S)).card ≤ n + 2) :
    hyperplaneSectionPoint H (Γ x) (Γ y) ∈
      Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ↔ x ∈ S ∧ y ∈ S := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  refine ⟨fun hmem ↦ ?_, fun ⟨hxS, hyS⟩ ↦
    joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨x, hxS, rfl⟩,
      Projectivization.Subspace.subset_span (Γ '' _) ⟨y, hyS, rfl⟩⟩
      (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hxy) (hΓH x))⟩
  let p := hyperplaneSectionPoint H (Γ x) (Γ y)
  have hpH : p ∈ H := hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hxy) (hΓH x)
  let U : Finset (Fin (n + 3)) := insert x (insert y S)
  have hU := hΓ.independent_subset hcard
  have hp_xy : p ∈ Projectivization.Subspace.span
      (Γ '' (({x, y} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) := by
    have himg : Γ '' (({x, y} : Finset (Fin (n + 3))) : Set (Fin (n + 3))) = {Γ x, Γ y} := by
      ext q; simp
    rw [himg, ← joinLine_def]
    exact hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hxy) (hΓH x)
  have hxU : ({x, y} : Finset (Fin (n + 3))) ⊆ U := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSU : S ⊆ U := (Finset.subset_insert y S).trans (Finset.subset_insert x _)
  have hp_inter : p ∈ Projectivization.Subspace.span
      (Γ '' ((({x, y} ∩ S : Finset (Fin (n + 3))) : Set (Fin (n + 3))))) := by
    rw [← span_image_inf_of_subset hU hxU hSU]
    exact ⟨hp_xy, hmem⟩
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · exact ⟨hxS, hyS⟩
  · exfalso
    have hsub : ({x, y} ∩ S : Finset _) ⊆ {x} := fun z hz ↦ by
      obtain ⟨hzxy, hzS⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_insert.mp hzxy with rfl | hzy
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_singleton.mp hzy ▸ hzS) hyS
    have hpx : p ∈ Projectivization.Subspace.span {Γ x} := by
      simpa using Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr hsub)) hp_inter
    exact hΓH x (mem_span_point_iff_eq.mp hpx ▸ hpH)
  · exfalso
    have hsub : ({x, y} ∩ S : Finset _) ⊆ {y} := fun z hz ↦ by
      obtain ⟨hzxy, hzS⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_insert.mp hzxy with rfl | hzy
      · exact absurd hzS hxS
      · exact hzy
    have hpy : p ∈ Projectivization.Subspace.span {Γ y} := by
      simpa using Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr hsub)) hp_inter
    exact hΓH y (mem_span_point_iff_eq.mp hpy ▸ hpH)
  · exfalso
    have hempty : ({x, y} ∩ S : Finset _) = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hempty, Finset.coe_empty, Set.image_empty, Projectivization.Subspace.span_empty] at hp_inter
    have h0 : p.rep ∈ (⊥ : Projectivization.Subspace F V).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ p.rep_ne_zero).mpr
        (by simpa [mk_rep] using hp_inter)
    rw [Projectivization.Subspace.submodule.map_bot, Submodule.mem_bot] at h0
    exact p.rep_ne_zero h0

private lemma span_arc_inf_le_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {T₁ T₂ : Finset (Fin (n + 3))} (hT₂ : T₂.card ≤ n + 1) (hinter : (T₁ ∩ T₂).Nonempty) :
    Projectivization.Subspace.span (Γ '' (T₁ : Set (Fin (n + 3)))) ⊓ H ≤
      Projectivization.Subspace.span (Γ '' (T₂ : Set (Fin (n + 3)))) ⊓ H ↔ T₁ ⊆ T₂ := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  refine ⟨fun hle x hx₁ ↦ ?_, fun hsub ↦ subspace_le_inf
    ((subspace_inf_le_left _ _).trans
      (Projectivization.Subspace.span_le_span (Set.image_mono (Finset.coe_subset.mpr hsub))))
    (subspace_inf_le_right _ _)⟩
  by_cases hx₂ : x ∈ T₂
  · exact hx₂
  · obtain ⟨y, hy⟩ := hinter
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    have hxy : x ≠ y := fun h ↦ hx₂ (h ▸ hy₂)
    have hmem : hyperplaneSectionPoint H (Γ x) (Γ y) ∈
        Projectivization.Subspace.span (Γ '' (T₁ : Set (Fin (n + 3)))) ⊓ H :=
      ⟨joinLine_le_iff.mpr
          ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨x, hx₁, rfl⟩,
            Projectivization.Subspace.subset_span (Γ '' _) ⟨y, hy₁, rfl⟩⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hxy) (hΓH x)),
        hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hxy) (hΓH x)⟩
    have hcard : (insert x (insert y T₂)).card ≤ n + 2 := by
      rw [Finset.insert_eq_of_mem hy₂]
      exact (Finset.card_insert_le x T₂).trans (by omega)
    exact ((sectionPoint_mem_span_arc_iff hH hΓ hΓH hxy hcard).mp (hle hmem).1).1

private lemma edgeMeet_joinLine_eq_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {a b r s : Fin (n + 3)} (hab : a ≠ b) (har : a ≠ r) (has : a ≠ s)
    (hbr : b ≠ r) (hbs : b ≠ s) (hrs : r ≠ s) :
    joinLine (hyperplaneSectionPoint H (Γ a) (Γ r)) (hyperplaneSectionPoint H (Γ a) (Γ s)) ⊓
      joinLine (hyperplaneSectionPoint H (Γ b) (Γ r)) (hyperplaneSectionPoint H (Γ b) (Γ s)) =
      Projectivization.Subspace.span {hyperplaneSectionPoint H (Γ r) (Γ s)} := by
  classical
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  have hcolA := hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH har has hrs
  have hcolB := hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH hbr hbs hrs
  set LA := joinLine (hyperplaneSectionPoint H (Γ a) (Γ r)) (hyperplaneSectionPoint H (Γ a) (Γ s))
  set LB := joinLine (hyperplaneSectionPoint H (Γ b) (Γ r)) (hyperplaneSectionPoint H (Γ b) (Γ s))
  set prs := hyperplaneSectionPoint H (Γ r) (Γ s)
  have hle : Projectivization.Subspace.span {prs} ≤ LA ⊓ LB :=
    Projectivization.Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨hcolA.2.2.2, hcolB.2.2.2⟩)
  have hne_L : LA ≠ LB := fun heq ↦ by
    have hpar_LB : hyperplaneSectionPoint H (Γ a) (Γ r) ∈
        Projectivization.Subspace.span
          (Γ '' (({b, r, s} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) := by
      have hLB_le : LB ≤ Projectivization.Subspace.span
          (Γ '' (({b, r, s} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) :=
        joinLine_le_iff.mpr
          ⟨joinLine_le_iff.mpr
              ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨b, by simp, rfl⟩,
                Projectivization.Subspace.subset_span (Γ '' _) ⟨r, by simp, rfl⟩⟩
              (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hbr) (hΓH b)),
            joinLine_le_iff.mpr
              ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨b, by simp, rfl⟩,
                Projectivization.Subspace.subset_span (Γ '' _) ⟨s, by simp, rfl⟩⟩
              (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hbs) (hΓH b))⟩
      exact hLB_le (heq ▸ mem_joinLine_left _ _)
    have hcard : (insert a (insert r ({b, r, s} : Finset (Fin (n + 3))))).card ≤ n + 2 := by
      have h1 : insert r ({b, r, s} : Finset (Fin (n + 3))) = {b, r, s} :=
        Finset.insert_eq_of_mem (by simp)
      rw [h1]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_le_three 1 |>.trans (by omega))
    have ha_mem := ((sectionPoint_mem_span_arc_iff hH hΓ hΓH har hcard).mp hpar_LB).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl | rfl
    · exact hab rfl
    · exact har rfl
    · exact has rfl
  have hLA2 : Module.finrank F LA.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hcolA.1
  have hlt : LA ⊓ LB < LA := lt_of_le_of_ne (subspace_inf_le_left _ _) fun h ↦ by
    have hLB2 : Module.finrank F LB.submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hcolB.1
    exact hne_L (subspace_eq_of_le_of_finrank_eq
      (h ▸ subspace_inf_le_right LA LB) (hLA2.trans hLB2.symm))
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt
    (Projectivization.Subspace.submodule.lt_iff_lt.mpr hlt)
  have hdim_sp : Module.finrank F (Projectivization.Subspace.span {prs}).submodule = 1 := by
    rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule]
  have hdim_le := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
  exact (subspace_eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma span_powersetCard_two_eq_section {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {U : Finset (Fin (n + 3))} (hU2 : 2 ≤ U.card) (hUn : U.card ≤ n + 2)
    [DecidableEq (ℙ F V)] :
    Projectivization.Subspace.span
        (((U.powersetCard 2).image (pairSectionPoint H Γ) : Finset (ℙ F V)) : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (U : Set (Fin (n + 3)))) ⊓ H ∧
    Module.finrank F
        (Projectivization.Subspace.span (Γ '' (U : Set (Fin (n + 3)))) ⊓ H).submodule =
      U.card - 1 := by
  have hHq := hH.finrank_quotient_eq_one
  have hthm := section_subset_finrank (t := U.card - 1) (by omega) (by omega)
    hH hΓ hΓH (S := U) (by omega)
  refine ⟨?_, hthm.2.2.1⟩
  rw [hthm.2.2.2.1]; congr 1; ext p
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨hsU, hs2⟩, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs2
    exact ⟨i, hsU (by simp), j, hsU (by simp), hij,
      pairSectionPoint_pair hHq hΓ.injective hΓH hij⟩
  · rintro ⟨i, hiU, j, hjU, hij, rfl⟩
    exact ⟨{i, j}, ⟨Finset.insert_subset_iff.mpr ⟨hiU, Finset.singleton_subset_iff.mpr hjU⟩,
      Finset.card_pair hij⟩, pairSectionPoint_pair hHq hΓ.injective hΓH hij⟩

end Helpers

/-! ### Partition of the Configuration and Symmetry Proofs -/

section ConfigPartitionAndSymmetry

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Binomial partition identity `(n + 3).choose 2 = 2 * (n + 1) + 1 + (n + 1).choose 2`. -/
theorem choose_two_partition_card (n : ℕ) :
    (n + 3).choose 2 = 2 * (n + 1) + 1 + (n + 1).choose 2 := by
  rw [Nat.choose_succ_succ (n + 2) 1, Nat.choose_succ_succ (n + 1) 1,
    Nat.choose_one_right, Nat.choose_one_right]
  ring

/-- For `2 ≤ n`, `configPointSet H Γ` decomposes as the pairwise-disjoint union of the left simplex
image `Finset.univ.image (arcSectionSimplexLeft H Γ)` (size `n + 1`), the right simplex image
`Finset.univ.image (arcSectionSimplexRight H Γ)` (size `n + 1`), `{arcSectionVertex H Γ}`
(size `1`), and `edgeMeetSet H Γ` (size `(n + 1).choose 2`), where `edgeMeetSet H Γ` consists of
the corresponding edge intersections of the two simplexes and spans a subspace of `H` of vector
dimension `n`. -/
theorem configPointSet_eq_partition {n : ℕ} (hn : 2 ≤ n)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let Aset : Finset (ℙ F V) := @Finset.image _ _ (Classical.decEq _)
      (arcSectionSimplexLeft H Γ) Finset.univ
    let Bset : Finset (ℙ F V) := @Finset.image _ _ (Classical.decEq _)
      (arcSectionSimplexRight H Γ) Finset.univ
    let Vset : Finset (ℙ F V) := {arcSectionVertex H Γ}
    let Yset : Finset (ℙ F V) := edgeMeetSet H Γ
    configPointSet H Γ = @Max.max _ (@Finset.instMax _ (Classical.decEq _))
      (@Max.max _ (@Finset.instMax _ (Classical.decEq _))
        (@Max.max _ (@Finset.instMax _ (Classical.decEq _)) Aset Bset) Vset) Yset ∧
      Disjoint Aset Bset ∧ Disjoint Aset Vset ∧ Disjoint Aset Yset ∧
      Disjoint Bset Vset ∧ Disjoint Bset Yset ∧ Disjoint Vset Yset ∧
      Aset.card = n + 1 ∧ Bset.card = n + 1 ∧ Vset.card = 1 ∧
      Yset.card = (n + 1).choose 2 ∧
      Projectivization.Subspace.span (Yset : Set (ℙ F V)) ≤ H ∧
      Module.finrank F (Projectivization.Subspace.span (Yset : Set (ℙ F V))).submodule = n ∧
      (∀ a b : Fin (n + 1), a ≠ b →
        hyperplaneSectionPoint H (Γ a.succ.succ) (Γ b.succ.succ) ∈ Yset ∧
        joinLine (arcSectionSimplexLeft H Γ a) (arcSectionSimplexLeft H Γ b) ⊓
          joinLine (arcSectionSimplexRight H Γ a) (arcSectionSimplexRight H Γ b) =
          Projectivization.Subspace.span
            {hyperplaneSectionPoint H (Γ a.succ.succ) (Γ b.succ.succ)}) ∧
      (Yset : Set (ℙ F V)) = {p : ℙ F V | ∃ a b : Fin (n + 1), a ≠ b ∧
        p = hyperplaneSectionPoint H (Γ a.succ.succ) (Γ b.succ.succ)} := by
  classical
  dsimp only
  have hHq := hH.finrank_quotient_eq_one
  have hinj := pairSectionPoint_injOn hn hH hΓ hΓH
  have hpart := pairFinset_eq_partition n
  have hdis := pairFinset_disjoint_parts n
  have hsub : Set.Subset (leftSimplexPairs n : Set (Finset (Fin (n + 3)))) (pairFinset n) ∧
      Set.Subset (rightSimplexPairs n : Set (Finset (Fin (n + 3)))) (pairFinset n) ∧
      Set.Subset (vertexPairFinset n : Set (Finset (Fin (n + 3)))) (pairFinset n) ∧
      Set.Subset (edgeMeetPairs n : Set (Finset (Fin (n + 3)))) (pairFinset n) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ hs <;> rw [Finset.mem_coe, hpart]
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    · exact Finset.mem_union_right _ hs
  have hAeq : (leftSimplexPairs n).image (pairSectionPoint H Γ) =
      Finset.univ.image (arcSectionSimplexLeft H Γ) := by
    ext p; simp only [leftSimplexPairs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [arcSectionSimplexLeft_apply,
        pairSectionPoint_pair hHq hΓ.injective hΓH (fin_zero_ne_succ_succ k)]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨{0, k.succ.succ}, ⟨k, rfl⟩, by rw [arcSectionSimplexLeft_apply,
        pairSectionPoint_pair hHq hΓ.injective hΓH (fin_zero_ne_succ_succ k)]⟩
  have hBeq : (rightSimplexPairs n).image (pairSectionPoint H Γ) =
      Finset.univ.image (arcSectionSimplexRight H Γ) := by
    ext p; simp only [rightSimplexPairs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [arcSectionSimplexRight_apply,
        pairSectionPoint_pair hHq hΓ.injective hΓH (fin_one_ne_succ_succ k)]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨{1, k.succ.succ}, ⟨k, rfl⟩, by rw [arcSectionSimplexRight_apply,
        pairSectionPoint_pair hHq hΓ.injective hΓH (fin_one_ne_succ_succ k)]⟩
  have hVeq : (vertexPairFinset n).image (pairSectionPoint H Γ) = {arcSectionVertex H Γ} := by
    rw [vertexPairFinset, Finset.image_singleton,
      pairSectionPoint_pair hHq hΓ.injective hΓH fin_zero_ne_one, arcSectionVertex_apply]
  have hYeq : (edgeMeetPairs n).image (pairSectionPoint H Γ) = edgeMeetSet H Γ := by
    ext p; rw [edgeMeetSet_def, Finset.mem_image]
  have hcfg : configPointSet H Γ =
      Finset.univ.image (arcSectionSimplexLeft H Γ) ∪
        Finset.univ.image (arcSectionSimplexRight H Γ) ∪
        {arcSectionVertex H Γ} ∪ edgeMeetSet H Γ := by
    have hc : configPointSet H Γ = (pairFinset n).image (pairSectionPoint H Γ) := by
      ext p; rw [configPointSet_def, Finset.mem_image]
    rw [hc, hpart, Finset.image_union, Finset.image_union, Finset.image_union,
      hAeq, hBeq, hVeq, hYeq]
  have disjImg : ∀ {S T : Finset (Finset (Fin (n + 3)))},
      Set.Subset (S : Set (Finset (Fin (n + 3)))) (pairFinset n) →
      Set.Subset (T : Set (Finset (Fin (n + 3)))) (pairFinset n) → Disjoint S T →
      Disjoint (S.image (pairSectionPoint H Γ)) (T.image (pairSectionPoint H Γ)) := by
    intro S T hS hT hST; rw [Finset.disjoint_left]
    intro p hpS hpT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hpS
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hpT
    exact Finset.disjoint_left.mp hST hs (hinj (hT ht) (hS hs) hts ▸ ht)
  have hAcard : (Finset.univ.image (arcSectionSimplexLeft H Γ)).card = n + 1 := by
    rw [Finset.card_image_of_injective _
      (independent_injective (arcSectionSimplexLeft_isSimplex hH hΓ hΓH).2.1), Finset.card_fin]
  have hBcard : (Finset.univ.image (arcSectionSimplexRight H Γ)).card = n + 1 := by
    rw [Finset.card_image_of_injective _
      (independent_injective (arcSectionSimplexRight_isSimplex hH hΓ hΓH).2.1), Finset.card_fin]
  let U : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
  have hUcard : U.card = n + 1 := by
    rw [← Fintype.card_coe]
    let f : U → Fin (n + 1) := fun k ↦ ⟨k.1.1 - 2, by have := k.1.isLt; omega⟩
    let g : Fin (n + 1) → U := fun b ↦
      ⟨b.succ.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin (n + 1))
  have hYU : edgeMeetSet H Γ = (U.powersetCard 2).image (pairSectionPoint H Γ) := by
    ext p; rw [edgeMeetSet_def, edgeMeetPairs_def, Finset.mem_image]
  have hspanY := span_powersetCard_two_eq_section hH hΓ hΓH (U := U) (by omega) (by omega)
  rw [← hYU] at hspanY
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Finset.card_singleton _,
    card_edgeMeetSet hn hH hΓ hΓH,
    hspanY.1 ▸ subspace_inf_le_right _ _,
    by rw [hspanY.1, hspanY.2, hUcard]; omega,
    fun a b hab ↦ ?_, ?_⟩
  · convert hcfg
  · convert hAeq ▸ hBeq ▸ disjImg hsub.1 hsub.2.1 hdis.1
  · convert hAeq ▸ hVeq ▸ disjImg hsub.1 hsub.2.2.1 hdis.2.1
  · convert hAeq ▸ hYeq ▸ disjImg hsub.1 hsub.2.2.2 hdis.2.2.1
  · convert hBeq ▸ hVeq ▸ disjImg hsub.2.1 hsub.2.2.1 hdis.2.2.2.1
  · convert hBeq ▸ hYeq ▸ disjImg hsub.2.1 hsub.2.2.2 hdis.2.2.2.2.1
  · convert hVeq ▸ hYeq ▸ disjImg hsub.2.2.1 hsub.2.2.2 hdis.2.2.2.2.2
  · convert hAcard
  · convert hBcard
  · have hab' : a.succ.succ ≠ b.succ.succ :=
      fun h ↦ hab (Fin.succ_inj.mp (Fin.succ_inj.mp h))
    refine ⟨?_, ?_⟩
    · rw [hYU, Finset.mem_image]
      exact ⟨{a.succ.succ, b.succ.succ}, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            [simp; (rw [Finset.mem_singleton.mp hx]; simp)]⟩,
          Finset.card_pair hab'⟩,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab'⟩
    · simp only [arcSectionSimplexLeft_apply, arcSectionSimplexRight_apply]
      exact edgeMeet_joinLine_eq_span hn hH hΓ hΓH fin_zero_ne_one
        (fin_zero_ne_succ_succ a) (fin_zero_ne_succ_succ b)
        (fin_one_ne_succ_succ a) (fin_one_ne_succ_succ b) hab'
  · ext p; simp only [hYU, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, ⟨hsU, hs2⟩, rfl⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs2
      have hx2 : 2 ≤ x.1 := (Finset.mem_filter.mp (hsU (by simp))).2
      have hy2 : 2 ≤ y.1 := (Finset.mem_filter.mp (hsU (by simp))).2
      let a : Fin (n + 1) := ⟨x.1 - 2, by have := x.isLt; omega⟩
      let b : Fin (n + 1) := ⟨y.1 - 2, by have := y.isLt; omega⟩
      have hax : a.succ.succ = x := Fin.ext (by simp [a]; omega)
      have hby : b.succ.succ = y := Fin.ext (by simp [b]; omega)
      exact ⟨a, b, fun h ↦ hxy (hax ▸ hby ▸ congrArg (fun z : Fin (n + 1) ↦ z.succ.succ) h),
        by rw [hax, hby, pairSectionPoint_pair hHq hΓ.injective hΓH hxy]⟩
    · rintro ⟨a, b, hab, rfl⟩
      have hab' : a.succ.succ ≠ b.succ.succ :=
        fun h ↦ hab (Fin.succ_inj.mp (Fin.succ_inj.mp h))
      exact ⟨{a.succ.succ, b.succ.succ},
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            [simp; (rw [Finset.mem_singleton.mp hx]; simp)]⟩,
          Finset.card_pair hab'⟩,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab'⟩

/-- Any permutation `σ` of `Fin (n + 3)` preserves symbol sharing between index subsets. -/
theorem perm_share_symbol_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 3)))
    (p q : Finset (Fin (n + 3))) :
    ((p ∩ q).card = 1 ↔ ((p.image σ) ∩ (q.image σ)).card = 1) ∧
      ((p ∩ q).Nonempty ↔ ((p.image σ) ∩ (q.image σ)).Nonempty) := by
  have heq : (p ∩ q).image σ = p.image σ ∩ q.image σ := Finset.image_inter _ _ σ.injective
  rw [← heq, Finset.card_image_of_injective _ σ.injective]
  exact ⟨Iff.rfl, Finset.image_nonempty.symm⟩

/-- For `3 ≤ n`, a configuration point `(a, b)` lies on the line joining two distinct
symbol-sharing configuration points `(x, y)` and `(z, w)` (`{x, y} ≠ {z, w}`,
`({x, y} ∩ {z, w}).Nonempty`) if and only if `{a, b} ⊆ {x, y} ∪ {z, w}`. -/
theorem mem_sectionLine_iff_subset_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {x y z w a b : Fin (n + 3)} (hxy : x ≠ y) (hzw : z ≠ w)
    (hne : ({x, y} : Finset (Fin (n + 3))) ≠ {z, w})
    (hshare : (({x, y} : Finset (Fin (n + 3))) ∩ {z, w}).Nonempty) (hab : a ≠ b) :
    hyperplaneSectionPoint H (Γ a) (Γ b) ∈
      joinLine (hyperplaneSectionPoint H (Γ x) (Γ y))
        (hyperplaneSectionPoint H (Γ z) (Γ w)) ↔
      ({a, b} : Finset (Fin (n + 3))) ⊆ {x, y} ∪ {z, w} := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  obtain ⟨u, hu⟩ := hshare
  obtain ⟨huxy, huzw⟩ := Finset.mem_inter.mp hu
  obtain ⟨v, hxv_eq, huv⟩ : ∃ v : Fin (n + 3),
      ({x, y} : Finset (Fin (n + 3))) = {u, v} ∧ u ≠ v := by
    rcases Finset.mem_insert.mp huxy with rfl | huy
    · exact ⟨y, rfl, hxy⟩
    · rw [Finset.mem_singleton.mp huy]
      exact ⟨x, Finset.pair_comm x y, hxy.symm⟩
  obtain ⟨t, hzw_eq, hut⟩ : ∃ t : Fin (n + 3),
      ({z, w} : Finset (Fin (n + 3))) = {u, t} ∧ u ≠ t := by
    rcases Finset.mem_insert.mp huzw with rfl | huw
    · exact ⟨w, rfl, hzw⟩
    · rw [Finset.mem_singleton.mp huw]
      exact ⟨z, Finset.pair_comm z w, hzw.symm⟩
  have hvt : v ≠ t := fun h ↦ hne (hxv_eq.trans (h ▸ hzw_eq.symm))
  have hunion : ({x, y} : Finset (Fin (n + 3))) ∪ {z, w} = {u, v, t} := by
    rw [hxv_eq, hzw_eq]; ext m; simp only [Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hpxy : hyperplaneSectionPoint H (Γ x) (Γ y) = hyperplaneSectionPoint H (Γ u) (Γ v) :=
    (hyperplaneSectionPoint_arc_eq_iff (by omega) hH hΓ hΓH hxy huv).mpr hxv_eq
  have hpzw : hyperplaneSectionPoint H (Γ z) (Γ w) = hyperplaneSectionPoint H (Γ u) (Γ t) :=
    (hyperplaneSectionPoint_arc_eq_iff (by omega) hH hΓ hΓH hzw hut).mpr hzw_eq
  rw [hpxy, hpzw, hunion]
  refine ⟨fun hmem ↦ ?_, fun hsub ↦ ?_⟩
  · have hline : joinLine (hyperplaneSectionPoint H (Γ u) (Γ v))
        (hyperplaneSectionPoint H (Γ u) (Γ t)) ≤
        Projectivization.Subspace.span
          (Γ '' (({u, v, t} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) :=
      joinLine_le_iff.mpr
        ⟨joinLine_le_iff.mpr
            ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨u, by simp, rfl⟩,
              Projectivization.Subspace.subset_span (Γ '' _) ⟨v, by simp, rfl⟩⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne huv) (hΓH u)),
          joinLine_le_iff.mpr
            ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨u, by simp, rfl⟩,
              Projectivization.Subspace.subset_span (Γ '' _) ⟨t, by simp, rfl⟩⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hut) (hΓH u))⟩
    have hcard : (insert a (insert b ({u, v, t} : Finset (Fin (n + 3))))).card ≤ n + 2 :=
      ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)).trans
        (Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_three 1) 1 |>.trans (by omega))
    have hab_mem := (sectionPoint_mem_span_arc_iff hH hΓ hΓH hab hcard).mp (hline hmem)
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hab_mem.1
    · rw [Finset.mem_singleton.mp hm]; exact hab_mem.2
  · have hcol :=
      (hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH huv hut hvt).2.2.2
    have ha := hsub (Finset.mem_insert_self a _)
    have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact mem_joinLine_left _ _ |
        exact mem_joinLine_right _ _ | exact hcol |
        (rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hab) (hΓH _) (hΓH _)];
          first | exact mem_joinLine_left _ _ | exact mem_joinLine_right _ _ | exact hcol)

/-- Permutation action on `configPointSet H Γ` (`2 ≤ n`): for every `σ : Equiv.Perm (Fin (n + 3))`,
reindexing `Γ` by `σ` leaves `configPointSet H Γ` invariant while mapping `arcSectionSimplexLeft`,
`arcSectionSimplexRight`, `arcSectionVertex`, and `edgeMeetSet` to two disjoint `n`-simplexes in `H`
in perspective from `(σ 0, σ 1)` together with their `(n + 1).choose 2`-point edge-meet hyperplane
in `H`. -/
theorem perm_configPoint_persp {n : ℕ} (hn : 2 ≤ n)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    (σ : Equiv.Perm (Fin (n + 3))) :
    let A := arcSectionSimplexLeft H (Γ ∘ σ)
    let B := arcSectionSimplexRight H (Γ ∘ σ)
    let V₀ := arcSectionVertex H (Γ ∘ σ)
    let Y := edgeMeetSet H (Γ ∘ σ)
    configPointSet H (Γ ∘ σ) = configPointSet H Γ ∧
      V₀ = hyperplaneSectionPoint H (Γ (σ 0)) (Γ (σ 1)) ∧
      (∀ k, A k = hyperplaneSectionPoint H (Γ (σ 0)) (Γ (σ k.succ.succ))) ∧
      (∀ k, B k = hyperplaneSectionPoint H (Γ (σ 1)) (Γ (σ k.succ.succ))) ∧
      (∀ k, A k ∈ configPointSet H Γ) ∧ (∀ k, B k ∈ configPointSet H Γ) ∧
      V₀ ∈ configPointSet H Γ ∧ Y ⊆ configPointSet H Γ ∧
      (∃ (S T : Fin (n + 1) → ℙ F H.submodule) (V₀' : ℙ F H.submodule),
        Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ S = A ∧
        Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ T = B ∧
        Projectivization.map H.submodule.subtype H.submodule.injective_subtype V₀' = V₀ ∧
        IsSimplex S ∧ IsSimplex T ∧ DisjointSimplexes S T ∧ InPerspectiveFromPoint S T V₀') ∧
      InPerspectiveFromPoint A B V₀ ∧
      Y.card = (n + 1).choose 2 ∧
      Projectivization.Subspace.span (Y : Set (ℙ F V)) ≤ H ∧
      Module.finrank F (Projectivization.Subspace.span (Y : Set (ℙ F V))).submodule = n ∧
      (∀ a b : Fin (n + 1), a ≠ b →
        hyperplaneSectionPoint H (Γ (σ a.succ.succ)) (Γ (σ b.succ.succ)) ∈ Y ∧
        joinLine (A a) (A b) ⊓ joinLine (B a) (B b) =
          Projectivization.Subspace.span
            {hyperplaneSectionPoint H (Γ (σ a.succ.succ)) (Γ (σ b.succ.succ))}) ∧
      (configPointSet H Γ : Set (ℙ F V)) =
        Set.range A ∪ Set.range B ∪ {V₀} ∪ (Y : Set (ℙ F V)) := by
  classical
  dsimp only
  have hHq := hH.finrank_quotient_eq_one
  have hΓσ : IsArc (n + 1) (Γ ∘ σ) := hΓ.comp_equiv σ
  have hΓHσ : ∀ k, (Γ ∘ σ) k ∉ H := fun k ↦ hΓH (σ k)
  have hset : configPointSet H (Γ ∘ σ) = configPointSet H Γ := by
    ext p
    rw [mem_configPointSet_iff hHq hΓσ.injective hΓHσ,
      mem_configPointSet_iff hHq hΓ.injective hΓH]
    exact ⟨fun ⟨a, b, hab, hp⟩ ↦ ⟨σ a, σ b, σ.injective.ne hab, hp⟩,
      fun ⟨i, j, hij, hp⟩ ↦ ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using hp⟩⟩
  have hpart := configPointSet_eq_partition hn hH hΓσ hΓHσ
  obtain ⟨S, T, V₀', hS, hT, hV₀', hS_sim, hT_sim, hST_disj, hST_persp, _, _⟩ :=
    arcSectionSimplexes_pullback_inPerspective hn hH hΓσ hΓHσ
  have hAmem : ∀ k, arcSectionSimplexLeft H (Γ ∘ σ) k ∈ configPointSet H Γ := fun k ↦ by
    rw [mem_configPointSet_iff hHq hΓ.injective hΓH, arcSectionSimplexLeft_apply]
    exact ⟨σ 0, σ k.succ.succ, σ.injective.ne (fin_zero_ne_succ_succ k), rfl⟩
  have hBmem : ∀ k, arcSectionSimplexRight H (Γ ∘ σ) k ∈ configPointSet H Γ := fun k ↦ by
    rw [mem_configPointSet_iff hHq hΓ.injective hΓH, arcSectionSimplexRight_apply]
    exact ⟨σ 1, σ k.succ.succ, σ.injective.ne (fin_one_ne_succ_succ k), rfl⟩
  have hVmem : arcSectionVertex H (Γ ∘ σ) ∈ configPointSet H Γ := by
    rw [mem_configPointSet_iff hHq hΓ.injective hΓH, arcSectionVertex_apply]
    exact ⟨σ 0, σ 1, σ.injective.ne fin_zero_ne_one, rfl⟩
  have hYsub : edgeMeetSet H (Γ ∘ σ) ⊆ configPointSet H Γ := fun p hp ↦ by
    rw [← hset, hpart.1]
    exact Finset.mem_union_right _ hp
  have hset_union : (configPointSet H Γ : Set (ℙ F V)) =
      Set.range (arcSectionSimplexLeft H (Γ ∘ σ)) ∪
        Set.range (arcSectionSimplexRight H (Γ ∘ σ)) ∪
        {arcSectionVertex H (Γ ∘ σ)} ∪ (edgeMeetSet H (Γ ∘ σ) : Set (ℙ F V)) := by
    rw [← hset]
    ext p
    rw [Finset.mem_coe, hpart.1]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_coe, Set.mem_union, Set.mem_range, Set.mem_singleton_iff,
      eq_comm]
  refine ⟨hset, arcSectionVertex_apply H (Γ ∘ σ), fun k ↦ arcSectionSimplexLeft_apply H (Γ ∘ σ) k,
    fun k ↦ arcSectionSimplexRight_apply H (Γ ∘ σ) k, hAmem, hBmem, hVmem, hYsub,
    ⟨S, T, V₀', hS, hT, hV₀', hS_sim, hT_sim, hST_disj, hST_persp⟩,
    arcSectionSimplexes_perspective (by omega) hH hΓσ hΓHσ,
    hpart.2.2.2.2.2.2.2.2.2.2.1,
    hpart.2.2.2.2.2.2.2.2.2.2.2.1,
    hpart.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hset_union⟩

/-- Every point `p ∈ configPointSet H Γ` (`2 ≤ n`) is a center of perspectivity for two
`n`-simplexes `A, B` in `configPointSet H Γ` formed by sectioning the lines from the arc pair
`{i, j}` (`p = (i, j)`) to the remaining `n + 1` arc points: `A` and `B` pull back to vertex-
and face-disjoint `n`-simplexes in `ℙ F H.submodule` in perspective from the pullback of `p`, and
their `(n + 1).choose 2` corresponding edge intersections lie in `configPointSet H Γ` and span a
subspace of `H` of vector dimension `n`. -/
theorem vertex_persp_of_configPoint {n : ℕ} (hn : 2 ≤ n)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {p : ℙ F V} (hp : p ∈ configPointSet H Γ) :
    ∃ (i j : Fin (n + 3)) (_hij : i ≠ j)
      (e : Fin (n + 1) ≃ {r : Fin (n + 3) // r ≠ i ∧ r ≠ j})
      (Y : Finset (ℙ F V)),
      let A : Fin (n + 1) → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ i) (Γ (e k).1)
      let B : Fin (n + 1) → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ j) (Γ (e k).1)
      p = hyperplaneSectionPoint H (Γ i) (Γ j) ∧
        (∀ k, A k ∈ configPointSet H Γ) ∧ (∀ k, B k ∈ configPointSet H Γ) ∧
        InPerspectiveFromPoint A B p ∧
        (∃ (S T : Fin (n + 1) → ℙ F H.submodule) (V₀ : ℙ F H.submodule),
          Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ S = A ∧
          Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ T = B ∧
          Projectivization.map H.submodule.subtype H.submodule.injective_subtype V₀ = p ∧
          IsSimplex S ∧ IsSimplex T ∧ DisjointSimplexes S T ∧ InPerspectiveFromPoint S T V₀) ∧
        Y ⊆ configPointSet H Γ ∧ Y.card = (n + 1).choose 2 ∧
        Projectivization.Subspace.span (Y : Set (ℙ F V)) ≤ H ∧
        Module.finrank F (Projectivization.Subspace.span (Y : Set (ℙ F V))).submodule = n ∧
        (∀ a b : Fin (n + 1), a ≠ b →
          hyperplaneSectionPoint H (Γ (e a).1) (Γ (e b).1) ∈ Y ∧
          joinLine (A a) (A b) ⊓ joinLine (B a) (B b) =
            Projectivization.Subspace.span {hyperplaneSectionPoint H (Γ (e a).1) (Γ (e b).1)}) := by
  have hHq := hH.finrank_quotient_eq_one
  obtain ⟨i, j, hij, rfl⟩ := (mem_configPointSet_iff hHq hΓ.injective hΓH).mp hp
  let σ₁ : Equiv.Perm (Fin (n + 3)) := Equiv.swap 0 i
  let σ : Equiv.Perm (Fin (n + 3)) := (Equiv.swap 1 (σ₁.symm j)).trans σ₁
  have hσ0 : σ 0 = i := by
    have h2 : (0 : Fin (n + 3)) ≠ σ₁.symm j := fun h ↦
      hij (by have := congrArg σ₁ h; simpa [σ₁] using this)
    change σ₁ (Equiv.swap 1 (σ₁.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne fin_zero_ne_one h2]
    exact Equiv.swap_apply_left 0 i
  have hσ1 : σ 1 = j := by simp [σ, σ₁]
  let e : Fin (n + 1) ≃ {r : Fin (n + 3) // r ≠ i ∧ r ≠ j} :=
    ⟨fun k ↦ ⟨σ k.succ.succ,
      fun h ↦ fin_zero_ne_succ_succ k (σ.injective (hσ0.trans h.symm)),
      fun h ↦ fin_one_ne_succ_succ k (σ.injective (hσ1.trans h.symm))⟩,
     fun r ↦ ((σ.symm r.1).pred (fun h ↦ r.2.1 (by simpa [hσ0] using congrArg σ h))).pred
       (fun h ↦ r.2.2 (by
         have hs : σ.symm r.1 = 1 := by
           have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this
         simpa [hσ1] using congrArg σ hs)),
     fun k ↦ by simp,
     fun r ↦ Subtype.ext (by simp)⟩
  rcases perm_configPoint_persp hn hH hΓ hΓH σ with
    ⟨_, hVeq, hAeq, hBeq, hAmem, hBmem, _, hYsub, ⟨S, T, V₀, hS, hT, hV₀, hSs, hTs, hST, hSTp⟩,
      hpersp, hYcard, hYle, hYfr, hedge, _⟩
  have he_val : ∀ k : Fin (n + 1), (e k).1 = σ k.succ.succ := fun _ ↦ rfl
  have hA_eq : (fun k : Fin (n + 1) ↦ hyperplaneSectionPoint H (Γ i) (Γ (e k).1)) =
      arcSectionSimplexLeft H (Γ ∘ σ) := by
    ext k; rw [he_val k, hAeq k, hσ0]
  have hB_eq : (fun k : Fin (n + 1) ↦ hyperplaneSectionPoint H (Γ j) (Γ (e k).1)) =
      arcSectionSimplexRight H (Γ ∘ σ) := by
    ext k; rw [he_val k, hBeq k, hσ1]
  have hp_eq : hyperplaneSectionPoint H (Γ i) (Γ j) = arcSectionVertex H (Γ ∘ σ) := by
    rw [hVeq, hσ0, hσ1]
  refine ⟨i, j, hij, e, edgeMeetSet H (Γ ∘ σ), rfl, ?_, ?_, ?_, ?_,
    hYsub, hYcard, hYle, hYfr, fun a b hab ↦ ?_⟩
  · intro k; rw [hA_eq]; exact hAmem k
  · intro k; rw [hB_eq]; exact hBmem k
  · rw [hA_eq, hB_eq, hp_eq]; exact hpersp
  · exact ⟨S, T, V₀, hS.trans hA_eq.symm, hT.trans hB_eq.symm, hV₀.trans hp_eq.symm,
      hSs, hTs, hST, hSTp⟩
  · refine ⟨?_, ?_⟩
    · rw [he_val a, he_val b]; exact (hedge a b hab).1
    · have hAa : hyperplaneSectionPoint H (Γ i) (Γ (e a).1) =
          arcSectionSimplexLeft H (Γ ∘ σ) a := congrFun hA_eq a
      have hAb : hyperplaneSectionPoint H (Γ i) (Γ (e b).1) =
          arcSectionSimplexLeft H (Γ ∘ σ) b := congrFun hA_eq b
      have hBa : hyperplaneSectionPoint H (Γ j) (Γ (e a).1) =
          arcSectionSimplexRight H (Γ ∘ σ) a := congrFun hB_eq a
      have hBb : hyperplaneSectionPoint H (Γ j) (Γ (e b).1) =
          arcSectionSimplexRight H (Γ ∘ σ) b := congrFun hB_eq b
      change joinLine (hyperplaneSectionPoint H (Γ i) (Γ (e a).1))
            (hyperplaneSectionPoint H (Γ i) (Γ (e b).1)) ⊓
          joinLine (hyperplaneSectionPoint H (Γ j) (Γ (e a).1))
            (hyperplaneSectionPoint H (Γ j) (Γ (e b).1)) =
        Projectivization.Subspace.span {hyperplaneSectionPoint H (Γ (e a).1) (Γ (e b).1)}
      rw [hAa, hAb, hBa, hBb, he_val a, he_val b]
      exact (hedge a b hab).2

end ConfigPartitionAndSymmetry

/-! ### The Case `n = 4`: Twenty-One Points and Ten-Point Desargues Subsets -/

section SigmaFiveCase

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma card_powersetCard_superset {α : Type*} [DecidableEq α] {U s : Finset α}
    {b : ℕ} (hsU : s ⊆ U) (hsb : s.card ≤ b) :
    ((U.powersetCard b).filter (s ⊆ ·)).card = (U.card - s.card).choose (b - s.card) := by
  have heq : (U.powersetCard b).filter (s ⊆ ·) =
      ((U \ s).powersetCard (b - s.card)).image (s ∪ ·) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    refine ⟨fun ⟨⟨hTU, hTb⟩, hsT⟩ ↦ ⟨T \ s, ⟨Finset.sdiff_subset_sdiff hTU Finset.Subset.rfl, by
        rw [Finset.card_sdiff_of_subset hsT, hTb]⟩, Finset.union_sdiff_of_subset hsT⟩,
      fun ⟨C, ⟨hCU, hCc⟩, hT⟩ ↦ ?_⟩
    subst hT
    have hCs : Disjoint s C := (disjoint_sdiff_self_right : Disjoint s (U \ s)).mono_right hCU
    exact ⟨⟨Finset.union_subset hsU (hCU.trans Finset.sdiff_subset), by
      rw [Finset.card_union_of_disjoint hCs, hCc]; omega⟩, Finset.subset_union_left⟩
  rw [heq, Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ h12 ↦ by
    have h₁ : Disjoint s C₁ := (disjoint_sdiff_self_right : Disjoint s (U \ s)).mono_right
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hC₁)).1
    have h₂ : Disjoint s C₂ := (disjoint_sdiff_self_right : Disjoint s (U \ s)).mono_right
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hC₂)).1
    simpa [Finset.union_sdiff_cancel_left h₁, Finset.union_sdiff_cancel_left h₂] using
      congrArg (· \ s) h12,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset hsU]

private lemma card_powersetCard_subset {α : Type*} [DecidableEq α] {U W : Finset α}
    (hWU : W ⊆ U) (b : ℕ) : ((U.powersetCard b).filter (· ⊆ W)).card = W.card.choose b := by
  have heq : (U.powersetCard b).filter (· ⊆ W) = W.powersetCard b := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨fun ⟨⟨_, hc⟩, hw⟩ ↦
      ⟨hw, hc⟩, fun ⟨hw, hc⟩ ↦ ⟨⟨hw.trans hWU, hc⟩, hw⟩⟩
  rw [heq, Finset.card_powersetCard]

/-- For `n = 4` (`H` a hyperplane in `Σ_5`, `Γ` a `7`-arc avoiding `H`), `configPointSet H Γ` has
cardinality `21` and `edgeMeetSet H Γ` has cardinality `10`, spanning a subspace `v ≤ H` of vector
dimension `4` (`projDim v = 3`). -/
theorem card_configPointSet_four {H : Projectivization.Subspace F V} (hH : IsHyperplane 5 H)
    {Γ : Fin 7 → ℙ F V} (hΓ : IsArc 5 Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let v := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    (configPointSet H Γ).card = 21 ∧ (edgeMeetSet H Γ).card = 10 ∧
      v ≤ H ∧ Module.finrank F v.submodule = 4 ∧ projDim v = 3 := by
  dsimp only
  have hpart := configPointSet_eq_partition (n := 4) (by decide) hH hΓ hΓH
  have hv4 : Module.finrank F
      (Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))).submodule = 4 :=
    hpart.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(card_configPointSet (n := 4) (by decide) hH hΓ hΓH).trans (by decide),
    (card_edgeMeetSet (n := 4) (by decide) hH hΓ hΓH).trans (by decide),
    hpart.2.2.2.2.2.2.2.2.2.2.2.1, hv4, by rw [projDim_def, hv4]; norm_num⟩

/-- Symmetric Desargues structure of all `10` points of `edgeMeetSet H Γ` at `n = 4`: for every
point `p ∈ edgeMeetSet H Γ` (so `p = (a, b)` for distinct `a, b` in `X = {2, 3, 4, 5, 6}`), the
two triangles `T₁ = {(a, c) | c ∈ X \ {a, b}}` and `T₂ = {(b, c) | c ∈ X \ {a, b}}` inside
`edgeMeetSet H Γ` are projectively independent, span distinct planes `π₁ ≠ π₂` (`finrank = 3`) in
`v = span (edgeMeetSet H Γ)`, are in perspective from `p`, and have their three corresponding side
intersections `{(c, d) | c, d ∈ X \ {a, b}, c ≠ d}` lying on the axis line `ℓ = π₁ ⊓ π₂`
(`finrank = 2` in `v`). -/
theorem sigmaFive_tenPoint_symmetric_persp {H : Projectivization.Subspace F V}
    (hH : IsHyperplane 5 H) {Γ : Fin 7 → ℙ F V} (hΓ : IsArc 5 Γ) (hΓH : ∀ k, Γ k ∉ H)
    {p : ℙ F V} (hp : p ∈ edgeMeetSet H Γ) :
    let X : Finset (Fin 7) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
    let v := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    ∃ (a b : Fin 7) (_ha : a ∈ X) (_hb : b ∈ X) (_hab : a ≠ b)
      (e : Fin 3 ≃ {c : Fin 7 // c ∈ X \ {a, b}}),
      let T₁ : Fin 3 → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ a) (Γ (e r).1)
      let T₂ : Fin 3 → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ b) (Γ (e r).1)
      let π₁ := Projectivization.Subspace.span (Set.range T₁)
      let π₂ := Projectivization.Subspace.span (Set.range T₂)
      let ℓ := π₁ ⊓ π₂
      p = hyperplaneSectionPoint H (Γ a) (Γ b) ∧
        (∀ r, T₁ r ∈ edgeMeetSet H Γ) ∧ (∀ r, T₂ r ∈ edgeMeetSet H Γ) ∧
        Independent T₁ ∧ Independent T₂ ∧ (∀ r s, T₁ r ≠ T₂ s) ∧
        π₁ ≤ v ∧ π₂ ≤ v ∧ π₁ ≠ π₂ ∧
        Module.finrank F π₁.submodule = 3 ∧ Module.finrank F π₂.submodule = 3 ∧
        Module.finrank F ℓ.submodule = 2 ∧ ℓ ≤ v ∧
        InPerspectiveFromPoint T₁ T₂ p ∧
        (∀ r s : Fin 3, r ≠ s →
          hyperplaneSectionPoint H (Γ (e r).1) (Γ (e s).1) ∈ edgeMeetSet H Γ ∧
          joinLine (T₁ r) (T₁ s) ⊓ joinLine (T₂ r) (T₂ s) =
            Projectivization.Subspace.span {hyperplaneSectionPoint H (Γ (e r).1) (Γ (e s).1)} ∧
          hyperplaneSectionPoint H (Γ (e r).1) (Γ (e s).1) ∈ ℓ) := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let X : Finset (Fin 7) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
  have hXcard : X.card = 5 := by decide
  have hYX : edgeMeetSet H Γ = (X.powersetCard 2).image (pairSectionPoint H Γ) := by
    ext q; rw [edgeMeetSet_def, edgeMeetPairs_def, Finset.mem_image]
  have hp' : p ∈ (X.powersetCard 2).image (pairSectionPoint H Γ) := hYX ▸ hp
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨hsX, hs2⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
  have ha : a ∈ X := hsX (by simp)
  have hb : b ∈ X := hsX (by simp)
  let R : Finset (Fin 7) := X \ {a, b}
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset hsX, Finset.card_pair hab, hXcard]
  let e : Fin 3 ≃ {c : Fin 7 // c ∈ R} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
  refine ⟨a, b, ha, hb, hab, e, ?_⟩
  have hp_ab := pairSectionPoint_pair hHq hΓ.injective hΓH hab
  have hc_prop : ∀ r : Fin 3, (e r).1 ∈ X ∧ (e r).1 ≠ a ∧ (e r).1 ≠ b := fun r ↦ by
    have hm := (e r).2
    simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have hmemY : ∀ {x y : Fin 7}, x ∈ X → y ∈ X → x ≠ y →
      hyperplaneSectionPoint H (Γ x) (Γ y) ∈ edgeMeetSet H Γ := fun {x y} hx hy hxy ↦ by
    rw [hYX, Finset.mem_image]
    exact ⟨{x, y}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
        Finset.card_pair hxy⟩,
      pairSectionPoint_pair hHq hΓ.injective hΓH hxy⟩
  let S₁ : Finset (Fin 7) := insert a R
  let S₂ : Finset (Fin 7) := insert b R
  have haR : a ∉ R := by simp [R]
  have hbR : b ∉ R := by simp [R]
  have hS₁card : S₁.card = 4 := by rw [Finset.card_insert_of_notMem haR, hRcard]
  have hS₂card : S₂.card = 4 := by rw [Finset.card_insert_of_notMem hbR, hRcard]
  have hthm₁ := section_subset_finrank (n := 4) (t := 3) (by decide) (by decide)
    hH hΓ hΓH hS₁card
  have hthm₂ := section_subset_finrank (n := 4) (t := 3) (by decide) (by decide)
    hH hΓ hΓH hS₂card
  have hproj₁ := hthm₁.2.2.2.2 a (Finset.mem_insert_self a R)
  have hproj₂ := hthm₂.2.2.2.2 b (Finset.mem_insert_self b R)
  let e₁ : Fin 3 ≃ {j : Fin 7 // j ∈ S₁ ∧ j ≠ a} :=
    e.trans ⟨fun c ↦ ⟨c.1, Finset.mem_insert_of_mem c.2,
        fun h ↦ (Finset.mem_sdiff.mp c.2).2 (by simp [h])⟩,
      fun j ↦ ⟨j.1, (Finset.mem_insert.mp j.2.1).resolve_left j.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : Fin 3 ≃ {j : Fin 7 // j ∈ S₂ ∧ j ≠ b} :=
    e.trans ⟨fun c ↦ ⟨c.1, Finset.mem_insert_of_mem c.2,
        fun h ↦ (Finset.mem_sdiff.mp c.2).2 (by simp [h])⟩,
      fun j ↦ ⟨j.1, (Finset.mem_insert.mp j.2.1).resolve_left j.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T₁ : Fin 3 → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ a) (Γ (e r).1)
  let T₂ : Fin 3 → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ b) (Γ (e r).1)
  have hT₁_ind : Independent T₁ := hproj₁.2.comp_injective e₁.injective
  have hT₂_ind : Independent T₂ := hproj₂.2.comp_injective e₂.injective
  have hπ₁_eq : Projectivization.Subspace.span (Set.range T₁) =
      Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin 7))) ⊓ H := by
    rw [hproj₁.1]; congr 1; ext q; constructor
    · rintro ⟨r, rfl⟩; exact ⟨e₁ r, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨e₁.symm j, ?_⟩
      change hyperplaneSectionPoint H (Γ a) (Γ (e (e₁.symm j)).1) = _
      have hej : (e (e₁.symm j)).1 = j.1 := by
        simp [e₁]
      rw [hej]
  have hπ₂_eq : Projectivization.Subspace.span (Set.range T₂) =
      Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin 7))) ⊓ H := by
    rw [hproj₂.1]; congr 1; ext q; constructor
    · rintro ⟨r, rfl⟩; exact ⟨e₂ r, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨e₂.symm j, ?_⟩
      change hyperplaneSectionPoint H (Γ b) (Γ (e (e₂.symm j)).1) = _
      have hej : (e (e₂.symm j)).1 = j.1 := by
        simp [e₂]
      rw [hej]
  have hv_eq : Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (X : Set (Fin 7))) ⊓ H := by
    rw [hYX]
    exact (span_powersetCard_two_eq_section (n := 4) hH hΓ hΓH
      (U := X) (by omega) (by omega)).1
  have hS₁X : S₁ ⊆ X := Finset.insert_subset_iff.mpr ⟨ha, Finset.sdiff_subset⟩
  have hS₂X : S₂ ⊆ X := Finset.insert_subset_iff.mpr ⟨hb, Finset.sdiff_subset⟩
  have hπ₁_le : Projectivization.Subspace.span (Set.range T₁) ≤
      Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) := by
    rw [hπ₁_eq, hv_eq, span_arc_inf_le_iff hH hΓ hΓH (by omega)
      ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self a R, ha⟩⟩]
    exact hS₁X
  have hπ₂_le : Projectivization.Subspace.span (Set.range T₂) ≤
      Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) := by
    rw [hπ₂_eq, hv_eq, span_arc_inf_le_iff hH hΓ hΓH (by omega)
      ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_self b R, hb⟩⟩]
    exact hS₂X
  have hπ_ne : Projectivization.Subspace.span (Set.range T₁) ≠
      Projectivization.Subspace.span (Set.range T₂) := fun heq ↦ by
    have hS_eq := section_subspace_injOn (n := 4) (k := 4) (by decide) (by decide) (by decide)
      hH hΓ hΓH hS₁card hS₂card (hπ₁_eq.symm.trans (heq.trans hπ₂_eq))
    have ha_in : a ∈ S₂ := hS_eq ▸ Finset.mem_insert_self a R
    rcases Finset.mem_insert.mp ha_in with rfl | haR'
    · exact hab rfl
    · exact haR haR'
  have hℓ_eq : Projectivization.Subspace.span (Set.range T₁) ⊓
      Projectivization.Subspace.span (Set.range T₂) =
      Projectivization.Subspace.span (Γ '' (R : Set (Fin 7))) ⊓ H := by
    have hR_le : Projectivization.Subspace.span (Γ '' (R : Set (Fin 7))) ⊓ H ≤
        Projectivization.Subspace.span (Set.range T₁) ⊓
          Projectivization.Subspace.span (Set.range T₂) :=
      subspace_le_inf
        (hπ₁_eq ▸ subspace_le_inf ((subspace_inf_le_left _ _).trans
          (Projectivization.Subspace.span_le_span
            (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a R)))))
          (subspace_inf_le_right _ _))
        (hπ₂_eq ▸ subspace_le_inf ((subspace_inf_le_left _ _).trans
          (Projectivization.Subspace.span_le_span
            (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert b R)))))
          (subspace_inf_le_right _ _))
    have hdimR := (section_subset_finrank (n := 4) (t := 2) (by decide) (by decide)
      hH hΓ hΓH hRcard).2.2.1
    have hdim₁ : Module.finrank F (Projectivization.Subspace.span (Set.range T₁)).submodule = 3 :=
      hπ₁_eq ▸ hthm₁.2.2.1
    have hdim₂ : Module.finrank F (Projectivization.Subspace.span (Set.range T₂)).submodule = 3 :=
      hπ₂_eq ▸ hthm₂.2.2.1
    have hlt : Projectivization.Subspace.span (Set.range T₁) ⊓
        Projectivization.Subspace.span (Set.range T₂) <
        Projectivization.Subspace.span (Set.range T₁) :=
      lt_of_le_of_ne (subspace_inf_le_left _ _) fun h ↦
        hπ_ne (subspace_eq_of_le_of_finrank_eq
          (h ▸ subspace_inf_le_right _ _) (hdim₁.trans hdim₂.symm))
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.lt_iff_lt.mpr hlt)
    have hdim_le := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hR_le)
    exact (subspace_eq_of_le_of_finrank_eq hR_le (by omega)).symm
  have hdimR := (section_subset_finrank (n := 4) (t := 2) (by decide) (by decide)
    hH hΓ hΓH hRcard).2.2.1
  have hT_disj : ∀ r s : Fin 3, T₁ r ≠ T₂ s := fun r s heq ↦ by
    have hset := (hyperplaneSectionPoint_arc_eq_iff (n := 4) (by decide) hH hΓ hΓH
      (hc_prop r).2.1.symm (hc_prop s).2.2.symm).mp heq
    have ha_mem : a ∈ ({b, (e s).1} : Finset (Fin 7)) := hset ▸ Finset.mem_insert_self a _
    rcases Finset.mem_insert.mp ha_mem with rfl | hac
    · exact hab rfl
    · exact (hc_prop s).2.1 (Finset.mem_singleton.mp hac).symm
  have hpersp : InPerspectiveFromPoint T₁ T₂ (hyperplaneSectionPoint H (Γ a) (Γ b)) :=
    inPerspectiveFromPoint_iff.mpr fun r ↦ by
      have hcol := hyperplaneSectionPoint_arc_collinear_triple (n := 4) (by decide) hH hΓ hΓH
        hab (hc_prop r).2.1.symm (hc_prop r).2.2.symm
      have hjl : joinLine (T₂ r) (T₁ r) =
          joinLine (hyperplaneSectionPoint H (Γ a) (Γ b)) (T₁ r) := by
        dsimp only [T₁, T₂]
        rw [joinLine_comm (hyperplaneSectionPoint H (Γ a) (Γ b)),
          joinLine_comm (hyperplaneSectionPoint H (Γ b) (Γ (e r).1))]
        exact joinLine_eq_of_mem_ne
          (joinLine_comm (hyperplaneSectionPoint H (Γ a) (Γ b))
            (hyperplaneSectionPoint H (Γ a) (Γ (e r).1)) ▸ hcol.2.2.2)
          hcol.2.2.1 hcol.1.symm
      rw [joinLine_comm, hjl]; exact mem_joinLine_left _ _
  refine ⟨hp_ab,
    fun r ↦ hmemY ha (hc_prop r).1 (hc_prop r).2.1.symm,
    fun r ↦ hmemY hb (hc_prop r).1 (hc_prop r).2.2.symm,
    hT₁_ind, hT₂_ind, hT_disj, hπ₁_le, hπ₂_le, hπ_ne,
    hπ₁_eq ▸ hthm₁.2.2.1, hπ₂_eq ▸ hthm₂.2.2.1,
    hℓ_eq ▸ hdimR, (subspace_inf_le_left _ _).trans hπ₁_le,
    hp_ab ▸ hpersp, fun r s hrs ↦ ?_⟩
  have hrs_val : (e r).1 ≠ (e s).1 := fun h ↦ hrs (e.injective (Subtype.ext h))
  have hmeet_eq := edgeMeet_joinLine_eq_span (n := 4) (by decide) hH hΓ hΓH hab
    (hc_prop r).2.1.symm (hc_prop s).2.1.symm
    (hc_prop r).2.2.symm (hc_prop s).2.2.symm hrs_val
  have hin_ℓ : hyperplaneSectionPoint H (Γ (e r).1) (Γ (e s).1) ∈
      Projectivization.Subspace.span (Set.range T₁) ⊓
        Projectivization.Subspace.span (Set.range T₂) := by
    have hin_edges : hyperplaneSectionPoint H (Γ (e r).1) (Γ (e s).1) ∈
        joinLine (T₁ r) (T₁ s) ⊓ joinLine (T₂ r) (T₂ s) := by
      dsimp only [T₁, T₂]; rw [hmeet_eq]; exact mem_span_point_iff_eq.mpr rfl
    exact ⟨joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range T₁) ⟨r, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range T₁) ⟨s, rfl⟩⟩ hin_edges.1,
      joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range T₂) ⟨r, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range T₂) ⟨s, rfl⟩⟩ hin_edges.2⟩
  exact ⟨hmemY (hc_prop r).1 (hc_prop s).1 hrs_val, hmeet_eq, hin_ℓ⟩

/-- Incidence structure of the `10`-point Desargues subset `edgeMeetSet H Γ` inside `v = Σ_3` at
`n = 4`: the `3`-subsets and `4`-subsets of `X = {2, 3, 4, 5, 6}` determine `10` distinct section
lines (`finrank = 2` in `v`) and `5` distinct section planes (`finrank = 3` in `v`), every section
line contains `3` points of `edgeMeetSet H Γ` and lies in `2` section planes, every section plane
contains `6` points of `edgeMeetSet H Γ` and `4` section lines, and every point of `edgeMeetSet H Γ`
lies on `3` section lines and `3` section planes. -/
theorem sigmaFive_tenPoint_incidences {H : Projectivization.Subspace F V} (hH : IsHyperplane 5 H)
    {Γ : Fin 7 → ℙ F V} (hΓ : IsArc 5 Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let X : Finset (Fin 7) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
    let v := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    let subAt : Finset (Fin 7) → Projectivization.Subspace F V := fun T ↦
      Projectivization.Subspace.span (Γ '' (T : Set (Fin 7))) ⊓ H
    let tenLines : Finset (Projectivization.Subspace F V) :=
      @Finset.image _ _ (Classical.decEq _) subAt (X.powersetCard 3)
    let fivePlanes : Finset (Projectivization.Subspace F V) :=
      @Finset.image _ _ (Classical.decEq _) subAt (X.powersetCard 4)
    tenLines.card = 10 ∧ fivePlanes.card = 5 ∧
      (∀ L ∈ tenLines, L ≤ v ∧ Module.finrank F L.submodule = 2 ∧
        (@Finset.filter _ (· ∈ L) (fun _ ↦ Classical.propDecidable _) (edgeMeetSet H Γ)).card = 3 ∧
        (@Finset.filter _ (L ≤ ·) (fun _ ↦ Classical.propDecidable _) fivePlanes).card = 2) ∧
      (∀ π ∈ fivePlanes, π ≤ v ∧ Module.finrank F π.submodule = 3 ∧
        (@Finset.filter _ (· ∈ π) (fun _ ↦ Classical.propDecidable _) (edgeMeetSet H Γ)).card = 6 ∧
        (@Finset.filter _ (· ≤ π) (fun _ ↦ Classical.propDecidable _) tenLines).card = 4) ∧
      (∀ p ∈ edgeMeetSet H Γ,
        (@Finset.filter _ (fun L : Projectivization.Subspace F V ↦ p ∈ L)
          (fun _ ↦ Classical.propDecidable _) tenLines).card = 3 ∧
        (@Finset.filter _ (fun π : Projectivization.Subspace F V ↦ p ∈ π)
          (fun _ ↦ Classical.propDecidable _) fivePlanes).card = 3) := by
  classical
  dsimp only
  have hHq := hH.finrank_quotient_eq_one
  let X : Finset (Fin 7) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
  have hX : X.card = 5 := by decide
  let subAt : Finset (Fin 7) → Projectivization.Subspace F V := fun T ↦
    Projectivization.Subspace.span (Γ '' (T : Set (Fin 7))) ⊓ H
  have hYX : edgeMeetSet H Γ = (X.powersetCard 2).image (pairSectionPoint H Γ) := by
    ext q; rw [edgeMeetSet_def, edgeMeetPairs_def, Finset.mem_image]
  have hv_eq : Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) = subAt X := by
    rw [hYX]
    exact (span_powersetCard_two_eq_section (n := 4) hH hΓ hΓH (U := X) (by omega) (by omega)).1
  have hinj_pts : Set.InjOn (pairSectionPoint H Γ) (X.powersetCard 2 : Set (Finset (Fin 7))) :=
    (pairSectionPoint_injOn (n := 4) (by decide) hH hΓ hΓH).mono fun s hs ↦
      mem_pairFinset_iff.mpr (Finset.mem_powersetCard.mp hs).2
  have hinj3 : Set.InjOn subAt (X.powersetCard 3 : Set (Finset (Fin 7))) :=
    (section_subspace_injOn (n := 4) (k := 3) (by decide) (by decide) (by decide) hH hΓ hΓH).mono
      fun _ hT ↦ (Finset.mem_powersetCard.mp hT).2
  have hinj4 : Set.InjOn subAt (X.powersetCard 4 : Set (Finset (Fin 7))) :=
    (section_subspace_injOn (n := 4) (k := 4) (by decide) (by decide) (by decide) hH hΓ hΓH).mono
      fun _ hT ↦ (Finset.mem_powersetCard.mp hT).2
  have mem_pt_sub_iff : ∀ (s T : Finset (Fin 7)), s ∈ X.powersetCard 2 → T ⊆ X →
      (pairSectionPoint H Γ s ∈ subAt T ↔ s ⊆ T) := by
    intro s T hs hTX
    obtain ⟨hsX, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
    rw [pairSectionPoint_pair hHq hΓ.injective hΓH hab]
    have hcard : (insert a (insert b T)).card ≤ 6 :=
      (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hsX (by simp),
        Finset.insert_subset_iff.mpr ⟨hsX (by simp), hTX⟩⟩)).trans (by omega)
    refine ⟨fun ⟨hm, _⟩ ↦ ?_, fun hsub ↦
      ⟨joinLine_le_iff.mpr
          ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨a, hsub (by simp), rfl⟩,
            Projectivization.Subspace.subset_span (Γ '' _) ⟨b, hsub (by simp), rfl⟩⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hab) (hΓH a)),
        hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hab) (hΓH a)⟩⟩
    have hmem := (sectionPoint_mem_span_arc_iff (n := 4) hH hΓ hΓH hab hcard).mp hm
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz <;>
      [exact hmem.1; (rw [Finset.mem_singleton.mp hz]; exact hmem.2)]
  have sub_le_iff : ∀ (T₁ T₂ : Finset (Fin 7)), T₁ ∈ X.powersetCard 3 → T₂ ∈ X.powersetCard 4 →
      (subAt T₁ ≤ subAt T₂ ↔ T₁ ⊆ T₂) := by
    intro T₁ T₂ hT₁ hT₂
    obtain ⟨hT₁X, hT₁c⟩ := Finset.mem_powersetCard.mp hT₁
    obtain ⟨hT₂X, hT₂c⟩ := Finset.mem_powersetCard.mp hT₂
    have hinter : (T₁ ∩ T₂).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hc := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
      have hle : (T₁ ∪ T₂).card ≤ X.card := Finset.card_le_card (Finset.union_subset hT₁X hT₂X)
      omega
    exact span_arc_inf_le_iff (n := 4) hH hΓ hΓH (by omega) hinter
  have hten10 : ((X.powersetCard 3).image subAt).card = 10 := by
    rw [Finset.card_image_of_injOn hinj3, Finset.card_powersetCard, hX]; decide
  have hfive5 : ((X.powersetCard 4).image subAt).card = 5 := by
    rw [Finset.card_image_of_injOn hinj4, Finset.card_powersetCard, hX]; decide
  refine ⟨by convert hten10, by convert hfive5, fun L hL ↦ ?_, fun π hπ ↦ ?_, fun p hp ↦ ?_⟩
  · have hL' : L ∈ (X.powersetCard 3).image subAt := by convert hL
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hL'
    obtain ⟨hTX, hTc⟩ := Finset.mem_powersetCard.mp hT
    refine ⟨hv_eq ▸ subspace_le_inf ((subspace_inf_le_left _ _).trans
        (Projectivization.Subspace.span_le_span (Set.image_mono (Finset.coe_subset.mpr hTX))))
        (subspace_inf_le_right _ _),
      (section_subset_finrank (n := 4) (t := 2) (by decide) (by decide) hH hΓ hΓH hTc).2.2.1,
      ?_, ?_⟩
    · have hcard : ((X.powersetCard 2).image (pairSectionPoint H Γ) |>.filter
          (· ∈ subAt T)).card = 3 := by
        rw [card_filter_image_of_injOn (X.powersetCard 2) (pairSectionPoint H Γ) hinj_pts
          (· ⊆ T) (· ∈ subAt T) (fun s hs ↦ (mem_pt_sub_iff s T hs hTX).symm),
          card_powersetCard_subset hTX 2, hTc]; decide
      convert hcard using 2; rw [hYX]
    · have hcard : ((X.powersetCard 4).image subAt |>.filter (subAt T ≤ ·)).card = 2 := by
        rw [card_filter_image_of_injOn (X.powersetCard 4) subAt hinj4
          (T ⊆ ·) (subAt T ≤ ·) (fun W hW ↦ (sub_le_iff T W hT hW).symm),
          card_powersetCard_superset hTX (by omega), hX, hTc]; decide
      convert hcard using 2
  · have hπ' : π ∈ (X.powersetCard 4).image subAt := by convert hπ
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hπ'
    obtain ⟨hWX, hWc⟩ := Finset.mem_powersetCard.mp hW
    refine ⟨hv_eq ▸ subspace_le_inf ((subspace_inf_le_left _ _).trans
        (Projectivization.Subspace.span_le_span (Set.image_mono (Finset.coe_subset.mpr hWX))))
        (subspace_inf_le_right _ _),
      (section_subset_finrank (n := 4) (t := 3) (by decide) (by decide) hH hΓ hΓH hWc).2.2.1,
      ?_, ?_⟩
    · have hcard : ((X.powersetCard 2).image (pairSectionPoint H Γ) |>.filter
          (· ∈ subAt W)).card = 6 := by
        rw [card_filter_image_of_injOn (X.powersetCard 2) (pairSectionPoint H Γ) hinj_pts
          (· ⊆ W) (· ∈ subAt W) (fun s hs ↦ (mem_pt_sub_iff s W hs hWX).symm),
          card_powersetCard_subset hWX 2, hWc]; decide
      convert hcard using 2; rw [hYX]
    · have hcard : ((X.powersetCard 3).image subAt |>.filter (· ≤ subAt W)).card = 4 := by
        rw [card_filter_image_of_injOn (X.powersetCard 3) subAt hinj3
          (· ⊆ W) (· ≤ subAt W) (fun T hT ↦ (sub_le_iff T W hT hW).symm),
          card_powersetCard_subset hWX 3, hWc]; decide
      convert hcard using 2
  · rw [hYX] at hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hsX, hsc⟩ := Finset.mem_powersetCard.mp hs
    refine ⟨?_, ?_⟩
    · have hcard : ((X.powersetCard 3).image subAt |>.filter
          (fun L ↦ pairSectionPoint H Γ s ∈ L)).card = 3 := by
        rw [card_filter_image_of_injOn (X.powersetCard 3) subAt hinj3
          (s ⊆ ·) (fun L ↦ pairSectionPoint H Γ s ∈ L)
          (fun T hT ↦ (mem_pt_sub_iff s T hs (Finset.mem_powersetCard.mp hT).1).symm),
          card_powersetCard_superset hsX (by omega), hX, hsc]; decide
      convert hcard using 2
    · have hcard : ((X.powersetCard 4).image subAt |>.filter
          (fun π ↦ pairSectionPoint H Γ s ∈ π)).card = 3 := by
        rw [card_filter_image_of_injOn (X.powersetCard 4) subAt hinj4
          (s ⊆ ·) (fun π ↦ pairSectionPoint H Γ s ∈ π)
          (fun W hW ↦ (mem_pt_sub_iff s W hs (Finset.mem_powersetCard.mp hW).1).symm),
          card_powersetCard_superset hsX (by omega), hX, hsc]; decide
      convert hcard using 2

/-- At `n = 4`, each of the `21` index pairs `s ∈ pairFinset 4` (`21` points of
`configPointSet H Γ`) yields via its complementary `5`-subset `Finset.univ \ s` a `10`-point
edge-intersection subset of `configPointSet H Γ` spanning a `Σ_3` (`finrank = 4`) in `H`, giving
`21` distinct `10`-point Desargues subsets and `21` distinct `Σ_3` subspaces. -/
theorem sigmaFive_twentyOne_configs {H : Projectivization.Subspace F V} (hH : IsHyperplane 5 H)
    {Γ : Fin 7 → ℙ F V} (hΓ : IsArc 5 Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let tenSet : Finset (Fin 7) → Finset (ℙ F V) := fun s ↦
      @Finset.image _ _ (Classical.decEq _) (pairSectionPoint H Γ)
        ((Finset.univ \ s).powersetCard 2)
    let subAt : Finset (Fin 7) → Projectivization.Subspace F V := fun s ↦
      Projectivization.Subspace.span
        (Γ '' (((Finset.univ \ s : Finset (Fin 7)) : Set (Fin 7)))) ⊓ H
    (@Finset.image _ _ (Classical.decEq _) tenSet (pairFinset 4)).card = 21 ∧
      (@Finset.image _ _ (Classical.decEq _) subAt (pairFinset 4)).card = 21 ∧
      ∀ s ∈ pairFinset 4,
        (tenSet s).card = 10 ∧ tenSet s ⊆ configPointSet H Γ ∧
          Projectivization.Subspace.span (tenSet s : Set (ℙ F V)) = subAt s ∧
          subAt s ≤ H ∧ Module.finrank F (subAt s).submodule = 4 ∧
          ∃ σ : Equiv.Perm (Fin 7),
            arcSectionVertex H (Γ ∘ σ) = pairSectionPoint H Γ s ∧
              edgeMeetSet H (Γ ∘ σ) = tenSet s := by
  classical
  dsimp only
  have hHq := hH.finrank_quotient_eq_one
  let tenSet : Finset (Fin 7) → Finset (ℙ F V) := fun s ↦
    ((Finset.univ \ s).powersetCard 2).image (pairSectionPoint H Γ)
  let subAt : Finset (Fin 7) → Projectivization.Subspace F V := fun s ↦
    Projectivization.Subspace.span
      (Γ '' (((Finset.univ \ s : Finset (Fin 7)) : Set (Fin 7)))) ⊓ H
  have hs_compl_card : ∀ s ∈ pairFinset 4, (Finset.univ \ s).card = 5 := fun s hs ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin,
      mem_pairFinset_iff.mp hs]
  have hten_span : ∀ s ∈ pairFinset 4,
      Projectivization.Subspace.span (tenSet s : Set (ℙ F V)) = subAt s ∧
        Module.finrank F (subAt s).submodule = 4 := fun s hs ↦ by
    have hc := hs_compl_card s hs
    have hsp := span_powersetCard_two_eq_section (n := 4) hH hΓ hΓH
      (U := Finset.univ \ s) (by omega) (by omega)
    exact ⟨hsp.1, by rw [hsp.2, hc]⟩
  have hinjSub : Set.InjOn subAt (pairFinset 4 : Set (Finset (Fin 7))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hU := section_subspace_injOn (n := 4) (k := 5) (by decide) (by decide) (by decide)
      hH hΓ hΓH (hs_compl_card s₁ hs₁) (hs_compl_card s₂ hs₂) heq
    ext x; constructor <;> intro hx
    · by_contra hx₂
      have : x ∈ Finset.univ \ s₁ := hU ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₂⟩
      exact (Finset.mem_sdiff.mp this).2 hx
    · by_contra hx₁
      have : x ∈ Finset.univ \ s₂ := hU.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₁⟩
      exact (Finset.mem_sdiff.mp this).2 hx
  have hinjSet : Set.InjOn tenSet (pairFinset 4 : Set (Finset (Fin 7))) :=
    fun s₁ hs₁ s₂ hs₂ heq ↦ hinjSub hs₁ hs₂ <| by
      rw [← (hten_span s₁ hs₁).1, ← (hten_span s₂ hs₂).1, heq]
  have h21 : (pairFinset 4).card = 21 := (card_pairFinset 4).trans (by decide)
  refine ⟨by convert (Finset.card_image_of_injOn hinjSet).trans h21,
    by convert (Finset.card_image_of_injOn hinjSub).trans h21, fun s hs ↦ ?_⟩
  have hc := hs_compl_card s hs
  have hinj_s : Set.InjOn (pairSectionPoint H Γ) ((Finset.univ \ s).powersetCard 2 : Set _) :=
    (pairSectionPoint_injOn (n := 4) (by decide) hH hΓ hΓH).mono fun t ht ↦
      mem_pairFinset_iff.mpr (Finset.mem_powersetCard.mp ht).2
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_pairFinset_iff.mp hs)
  let σ₁ : Equiv.Perm (Fin 7) := Equiv.swap 0 i
  let σ : Equiv.Perm (Fin 7) := (Equiv.swap 1 (σ₁.symm j)).trans σ₁
  have hσ0 : σ 0 = i := by
    have h2 : (0 : Fin 7) ≠ σ₁.symm j := fun h ↦
      hij (by have := congrArg σ₁ h; simpa [σ₁] using this)
    change σ₁ (Equiv.swap 1 (σ₁.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 7) ≠ 1) h2]
    exact Equiv.swap_apply_left 0 i
  have hσ1 : σ 1 = j := by simp [σ, σ₁]
  have hcard10 : (((Finset.univ \ {i, j}).powersetCard 2).image (pairSectionPoint H Γ)).card =
      10 := by
    rw [Finset.card_image_of_injOn hinj_s, Finset.card_powersetCard, hc]; decide
  refine ⟨by convert hcard10, fun p hp ↦ ?_, by convert (hten_span {i, j} hs).1,
    subspace_inf_le_right _ _, (hten_span {i, j} hs).2, σ, ?_, ?_⟩
  · have hp' : p ∈ tenSet {i, j} := by convert hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp'
    rw [configPointSet_def]
    exact Finset.mem_image_of_mem _ (mem_pairFinset_iff.mpr (Finset.mem_powersetCard.mp ht).2)
  · rw [arcSectionVertex_apply, pairSectionPoint_pair hHq hΓ.injective hΓH hij]
    simp [hσ0, hσ1]
  · ext p
    have hΓσ := hΓ.comp_equiv σ
    have hΓHσ : ∀ k, (Γ ∘ σ) k ∉ H := fun k ↦ hΓH (σ k)
    have hpartσ := (configPointSet_eq_partition (n := 4) (by decide) hH hΓσ hΓHσ)
      |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hm1 : p ∈ edgeMeetSet H (Γ ∘ σ) ↔ p ∈ (edgeMeetSet H (Γ ∘ σ) : Set (ℙ F V)) := Iff.rfl
    have hten_eq : p ∈ @Finset.image _ _ (Classical.decEq _) (pairSectionPoint H Γ)
        ((Finset.univ \ {i, j}).powersetCard 2) ↔ p ∈ tenSet {i, j} := by
      simp only [tenSet, Finset.mem_image]
    rw [hm1, hpartσ, hten_eq]
    simp only [Set.mem_ofPred_eq, Function.comp_apply, tenSet, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      have hab' : σ a.succ.succ ≠ σ b.succ.succ :=
        σ.injective.ne fun h ↦ hab (Fin.succ_inj.mp (Fin.succ_inj.mp h))
      refine ⟨{σ a.succ.succ, σ b.succ.succ}, ⟨fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, ?_⟩, Finset.card_pair hab'⟩,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab'⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ fin_zero_ne_succ_succ a (σ.injective (h.trans hσ0.symm)).symm,
          fun h ↦ fin_one_ne_succ_succ a (σ.injective (h.trans hσ1.symm)).symm⟩
      · rw [Finset.mem_singleton.mp hx]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ fin_zero_ne_succ_succ b (σ.injective (h.trans hσ0.symm)).symm,
          fun h ↦ fin_one_ne_succ_succ b (σ.injective (h.trans hσ1.symm)).symm⟩
    · rintro ⟨t, ⟨ht_sub, ht2⟩, rfl⟩
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp ht2
      have hu : u ≠ i ∧ u ≠ j := by
        have hm := (Finset.mem_sdiff.mp (ht_sub (Finset.mem_insert_self u {w}))).2
        simpa [not_or] using hm
      have hw : w ≠ i ∧ w ≠ j := by
        have hm := (Finset.mem_sdiff.mp
          (ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2
        simpa [not_or] using hm
      have hu0 : σ.symm u ≠ 0 := fun h ↦ hu.1 (by simpa [hσ0] using congrArg σ h)
      have hu1 : (σ.symm u).pred hu0 ≠ 0 := fun h ↦ hu.2 (by
        have hs : σ.symm u = 1 := by have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this
        simpa [hσ1] using congrArg σ hs)
      have hw0 : σ.symm w ≠ 0 := fun h ↦ hw.1 (by simpa [hσ0] using congrArg σ h)
      have hw1 : (σ.symm w).pred hw0 ≠ 0 := fun h ↦ hw.2 (by
        have hs : σ.symm w = 1 := by have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this
        simpa [hσ1] using congrArg σ hs)
      let a : Fin 5 := ((σ.symm u).pred hu0).pred hu1
      let b : Fin 5 := ((σ.symm w).pred hw0).pred hw1
      have ha : σ a.succ.succ = u := by simp [a]
      have hb : σ b.succ.succ = w := by simp [b]
      exact ⟨a, b, fun h ↦ huw (ha ▸ hb ▸ congrArg (fun z : Fin 5 ↦ σ z.succ.succ) h),
        by rw [ha, hb, pairSectionPoint_pair hHq hΓ.injective hΓH huw]⟩

end SigmaFiveCase

/-! ### Concrete Vandermonde Witness over `ℚ` -/

section RationalWitness

private def ratArcVec (k : Fin 7) (j : Fin 6) : ℚ := (k.1 : ℚ) ^ j.1

private lemma ratArcVec_ne_zero (k : Fin 7) : ratArcVec k ≠ 0 := fun h ↦ by
  have := congrFun h 0; simp [ratArcVec] at this

private noncomputable def ratArc (k : Fin 7) : ℙ ℚ (Fin 6 → ℚ) :=
  Projectivization.mk ℚ (ratArcVec k) (ratArcVec_ne_zero k)

/-- Concrete Vandermonde witness over `ℚ`: a `7`-point coordinate-system arc
`Γ : Fin 7 → ℙ ℚ (Fin 6 → ℚ)` (`IsCoordSystem 5 Γ` and `IsArc 5 Γ`) disjoint from a hyperplane `H`
(`IsHyperplane 5 H`). -/
theorem exists_seven_arc_disjoint_hyperplane_rat :
    ∃ (H : Projectivization.Subspace ℚ (Fin 6 → ℚ)) (Γ : Fin 7 → ℙ ℚ (Fin 6 → ℚ)),
      IsHyperplane 5 H ∧ IsCoordSystem 5 Γ ∧ IsArc 5 Γ ∧ ∀ k, Γ k ∉ H := by
  let proj0 : (Fin 6 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (R := ℚ) (φ := fun _ : Fin 6 ↦ ℚ) 0
  let H₀ : Submodule ℚ (Fin 6 → ℚ) := LinearMap.ker proj0
  let H : Projectivization.Subspace ℚ (Fin 6 → ℚ) := H₀.projectivization
  have hHsub : H.submodule = H₀ := Projectivization.Subspace.submodule.apply_symm_apply _
  have hH : IsHyperplane 5 H := isHyperplane_iff.mpr ⟨by simp, by
    have hq := LinearMap.finrank_range_add_finrank_ker proj0
    have hrg : LinearMap.range proj0 = ⊤ :=
      LinearMap.range_eq_top.mpr fun q ↦ ⟨fun i ↦ if i = 0 then q else 0, by simp [proj0]⟩
    rw [hrg, finrank_top, Module.finrank_self ℚ, Module.finrank_fin_fun] at hq
    rw [hHsub]; change 1 + Module.finrank ℚ H₀ = 6 at hq; omega⟩
  have hgp : InGeneralPosition 6 ratArc := fun s hs ↦ by
    rw [Projectivization.independent_iff]
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe s)
    let M : Matrix (Fin s.card) (Fin s.card) ℚ :=
      Matrix.vandermonde (fun j ↦ ((e.symm j).1.1 : ℚ))
    have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun a b h ↦
      e.symm.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
    have hli_M : LinearIndependent ℚ (fun j : Fin s.card ↦ M j) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    let res : (Fin 6 → ℚ) →ₗ[ℚ] (Fin s.card → ℚ) :=
      { toFun := fun v c ↦ v (Fin.castLE hs c), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hli_vec : LinearIndependent ℚ (fun i : s ↦ ratArcVec i.1) := by
      have h1 : LinearIndependent ℚ (fun j : Fin s.card ↦ ratArcVec (e.symm j).1) :=
        LinearIndependent.of_comp res (by convert hli_M using 1; ext j c; rfl)
      convert h1.comp e e.injective using 1; ext i; simp
    choose c hc using fun i : s ↦ Projectivization.exists_smul_eq_mk_rep ℚ (ratArcVec i.1)
      (ratArcVec_ne_zero i.1)
    have hrep : Projectivization.rep ∘ (fun i : s ↦ ratArc i.1) =
        fun i ↦ (c i : ℚ) • ratArcVec i.1 := by
      ext i; rw [Function.comp_apply, ratArc, ← hc i, Units.smul_def]
    rw [hrep]; exact hli_vec.units_smul c
  have hcs : IsCoordSystem 5 ratArc :=
    (isCoordSystem_fin_iff_inGeneralPosition (by decide) (by simp) ratArc).mpr hgp
  refine ⟨H, ratArc, hH, hcs, hcs.isArc, fun k hk ↦ ?_⟩
  dsimp only [ratArc] at hk
  rw [← Projectivization.Subspace.mem_submodule_iff _ (ratArcVec_ne_zero k), hHsub,
    LinearMap.mem_ker] at hk
  simp [proj0, ratArcVec] at hk

end RationalWitness

end Papers.arxiv_2302_03243
