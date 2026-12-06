module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.SplittingElements

import Mathlib.Data.Finset.Sort

/-!
# In-Edges, Out-Edges, and Non-Interleaving Along a Maximal Chain

This module formalizes the subset in-edge/out-edge definitions and edge-index ordering lemmas from
Section 6 (The Upper Bound) of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain
Cardinalities"* (`arXiv:2305.17541v1`):

1. **In-edges and out-edges (`IsInEdge`, `IsOutEdge`)**:
   covering pairs crossing the boundary of a subset `A ⊆ P`, together with existence of boundary
   covering edges along any comparable pair `w < z` crossing `A` (`exists_isInEdge_between`,
   `exists_isOutEdge_between`).
2. **Canonical chain enumeration (`chainOrderEmb`)**:
   strictly monotone enumeration `Fin M.card ↪o P` of a finite chain `M : Finset P`, range
   characterization `range_chainOrderEmb`, and uniqueness `eq_chainOrderEmb`.
3. **Splitting elements from edge interleaving**:
   whenever an in-edge of `M` occurs at `t i` and an out-edge at `t j` with `i ≤ j`, every
   intermediate spine vertex `t k` (`i ≤ k ≤ j`) is a splitting element
   (`isSplittingElement_of_inEdge_le_outEdge`). Consequently, when `P` has no splitting elements,
   every out-edge index is strictly less than every in-edge index
   (`out_index_lt_in_index_of_no_splitting`), and every maximal chain `C` includes at most one
   in-edge and at most one out-edge of `M` (`atMostOne_inEdge_of_mem_maximalChains`,
   `atMostOne_outEdge_of_mem_maximalChains`).

## Main declarations

- `Papers.«arxiv-2305.17541».IsInEdge`,
  `Papers.«arxiv-2305.17541».isInEdge_def`,
  `Papers.«arxiv-2305.17541».isInEdge_iff`
- `Papers.«arxiv-2305.17541».IsOutEdge`,
  `Papers.«arxiv-2305.17541».isOutEdge_def`,
  `Papers.«arxiv-2305.17541».isOutEdge_iff`
- `Papers.«arxiv-2305.17541».exists_isInEdge_between`,
  `Papers.«arxiv-2305.17541».exists_isOutEdge_between`
- `Papers.«arxiv-2305.17541».chainOrderEmb`,
  `Papers.«arxiv-2305.17541».range_chainOrderEmb`,
  `Papers.«arxiv-2305.17541».eq_chainOrderEmb`
- `Papers.«arxiv-2305.17541».isSplittingElement_of_inEdge_le_outEdge`,
  `Papers.«arxiv-2305.17541».out_index_lt_in_index_of_no_splitting`,
  `Papers.«arxiv-2305.17541».atMostOne_inEdge_of_mem_maximalChains`,
  `Papers.«arxiv-2305.17541».atMostOne_outEdge_of_mem_maximalChains`

## Source correspondence

- `arXiv:2305.17541v1`, Section 6 (The Upper Bound, paragraphs 3–4 and proof paragraph 3):
  `IsInEdge`, `IsOutEdge`, `chainOrderEmb`, `isSplittingElement_of_inEdge_le_outEdge`,
  `out_index_lt_in_index_of_no_splitting`, `atMostOne_inEdge_of_mem_maximalChains`,
  `atMostOne_outEdge_of_mem_maximalChains`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### In-Edges, Out-Edges, and Covering Step Bridges -/

section InOutEdges

/-- An *in-edge* of a subset `A ⊆ P` is a covering pair `y ⋖ x` with `y ∉ A` and `x ∈ A`. -/
@[nolint defsWithUnderscore]
def IsInEdge (P : Type*) [Preorder P] (A : Set P) (y x : P) : Prop :=
  x ∈ A ∧ y ∉ A ∧ y ⋖ x

/-- Definitional unfolding of `IsInEdge`. -/
lemma isInEdge_def (P : Type*) [Preorder P] (A : Set P) (y x : P) :
    IsInEdge P A y x = (x ∈ A ∧ y ∉ A ∧ y ⋖ x) := by
  rfl

/-- Characterization of `IsInEdge`. -/
@[simp, grind =]
theorem isInEdge_iff {P : Type*} [Preorder P] {A : Set P} {y x : P} :
    IsInEdge P A y x ↔ x ∈ A ∧ y ∉ A ∧ y ⋖ x :=
  Iff.rfl

/-- An *out-edge* of a subset `A ⊆ P` is a covering pair `x ⋖ y` with `x ∈ A` and `y ∉ A`. -/
@[nolint defsWithUnderscore]
def IsOutEdge (P : Type*) [Preorder P] (A : Set P) (x y : P) : Prop :=
  x ∈ A ∧ y ∉ A ∧ x ⋖ y

/-- Definitional unfolding of `IsOutEdge`. -/
lemma isOutEdge_def (P : Type*) [Preorder P] (A : Set P) (x y : P) :
    IsOutEdge P A x y = (x ∈ A ∧ y ∉ A ∧ x ⋖ y) := by
  rfl

/-- Characterization of `IsOutEdge`. -/
@[simp, grind =]
theorem isOutEdge_iff {P : Type*} [Preorder P] {A : Set P} {x y : P} :
    IsOutEdge P A x y ↔ x ∈ A ∧ y ∉ A ∧ x ⋖ y :=
  Iff.rfl

private noncomputable def closedIccCard {P : Type*} [Preorder P] [Fintype P] (w z : P) : ℕ := by
  classical
  exact #{x : P | w ≤ x ∧ x ≤ z}

private theorem closedIccCard_lt_left {P : Type*} [PartialOrder P] [Fintype P] {w u z : P}
    (hwu : w < u) (huz : u ≤ z) : closedIccCard u z < closedIccCard w z := by
  classical
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hwu.le.trans hx.1, hx.2⟩
  · have hw : w ∈ ({x : P | w ≤ x ∧ x ≤ z} : Finset P) := by
      simp [hwu.le.trans huz]
    have hwu' := hsub hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwu'
    exact not_lt_of_ge hwu'.1 hwu

private theorem closedIccCard_lt_right {P : Type*} [PartialOrder P] [Fintype P] {w u z : P}
    (hwu : w ≤ u) (huz : u < z) : closedIccCard w u < closedIccCard w z := by
  classical
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.trans huz.le⟩
  · have hz : z ∈ ({x : P | w ≤ x ∧ x ≤ z} : Finset P) := by
      simp [hwu.trans huz.le]
    have huz' := hsub hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huz'
    exact not_lt_of_ge huz'.2 huz

/-- In a finite partial order `P`, if `w < z` with `w ∉ A` and `z ∈ A`, then there exists an
in-edge `(u, v)` of `A` satisfying `w ≤ u` and `v ≤ z`. -/
theorem exists_isInEdge_between {P : Type*} [PartialOrder P] [Finite P] (A : Set P)
    {w z : P} (hwz : w < z) (hw : w ∉ A) (hz : z ∈ A) :
    ∃ u v : P, IsInEdge P A u v ∧ w ≤ u ∧ v ≤ z := by
  let _ := Fintype.ofFinite P
  obtain ⟨n, hn⟩ : ∃ n, closedIccCard w z = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w z with
  | ind n ih =>
    by_cases hcov : w ⋖ z
    · exact ⟨w, z, ⟨hz, hw, hcov⟩, le_rfl, le_rfl⟩
    · rw [covBy_iff_lt_and_eq_or_eq] at hcov
      push Not at hcov
      obtain ⟨u, hwu_le, huz_le, huw_ne, huz_ne⟩ := hcov hwz
      have hwu : w < u := lt_of_le_of_ne hwu_le huw_ne.symm
      have huz : u < z := lt_of_le_of_ne huz_le huz_ne
      by_cases hu : u ∈ A
      · obtain ⟨x, y, hxy, hwx, hyu⟩ :=
          ih _ (hn ▸ closedIccCard_lt_right hwu_le huz) hwu hw hu rfl
        exact ⟨x, y, hxy, hwx, hyu.trans huz_le⟩
      · obtain ⟨x, y, hxy, hux, hyz⟩ :=
          ih _ (hn ▸ closedIccCard_lt_left hwu huz_le) huz hu hz rfl
        exact ⟨x, y, hxy, hwu_le.trans hux, hyz⟩

/-- In a finite partial order `P`, if `w < z` with `w ∈ A` and `z ∉ A`, then there exists an
out-edge `(u, v)` of `A` satisfying `w ≤ u` and `v ≤ z`. -/
theorem exists_isOutEdge_between {P : Type*} [PartialOrder P] [Finite P] (A : Set P)
    {w z : P} (hwz : w < z) (hw : w ∈ A) (hz : z ∉ A) :
    ∃ u v : P, IsOutEdge P A u v ∧ w ≤ u ∧ v ≤ z := by
  let _ := Fintype.ofFinite P
  obtain ⟨n, hn⟩ : ∃ n, closedIccCard w z = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w z with
  | ind n ih =>
    by_cases hcov : w ⋖ z
    · exact ⟨w, z, ⟨hw, hz, hcov⟩, le_rfl, le_rfl⟩
    · rw [covBy_iff_lt_and_eq_or_eq] at hcov
      push Not at hcov
      obtain ⟨u, hwu_le, huz_le, huw_ne, huz_ne⟩ := hcov hwz
      have hwu : w < u := lt_of_le_of_ne hwu_le huw_ne.symm
      have huz : u < z := lt_of_le_of_ne huz_le huz_ne
      by_cases hu : u ∈ A
      · obtain ⟨x, y, hxy, hux, hyz⟩ :=
          ih _ (hn ▸ closedIccCard_lt_left hwu huz_le) huz hu hz rfl
        exact ⟨x, y, hxy, hwu_le.trans hux, hyz⟩
      · obtain ⟨x, y, hxy, hwx, hyu⟩ :=
          ih _ (hn ▸ closedIccCard_lt_right hwu_le huz) hwu hw hu rfl
        exact ⟨x, y, hxy, hwx, hyu.trans huz_le⟩

end InOutEdges

/-! ### Edge Indices Along a Chain and Non-Interleaving -/

section EdgeIndices

@[instance_reducible]
private noncomputable def chainSubtypeLinearOrder {P : Type*} [PartialOrder P] (M : Finset P)
    (hM : IsChain (· ≤ ·) (M : Set P)) : LinearOrder M := by
  classical
  exact
    { le := (· ≤ ·)
      lt := (· < ·)
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ hab hbc ↦ hab.trans hbc
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
      le_antisymm := fun _ _ hab hba ↦ le_antisymm hab hba
      le_total := fun a b ↦ hM.total a.2 b.2
      toDecidableLE := Classical.decRel _ }

/-- Canonical strictly monotone enumeration `Fin M.card ↪o P` of a finite chain `M : Finset P`. -/
@[nolint defsWithUnderscore]
noncomputable def chainOrderEmb {P : Type*} [PartialOrder P] (M : Finset P)
    (hM : IsChain (· ≤ ·) (M : Set P)) : Fin M.card ↪o P := by
  let instLO := chainSubtypeLinearOrder M hM
  have hcard : (Finset.univ : Finset M).card = M.card :=
    Finset.card_univ.trans (Fintype.card_coe M)
  let iso := @Finset.orderIsoOfFin M instLO Finset.univ M.card hcard
  exact (iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)).trans (OrderEmbedding.subtype _)

/-- The range of `chainOrderEmb M hM` is `(M : Set P)`. -/
@[simp]
theorem range_chainOrderEmb {P : Type*} [PartialOrder P] (M : Finset P)
    (hM : IsChain (· ≤ ·) (M : Set P)) :
    Set.range (chainOrderEmb M hM) = (M : Set P) := by
  let instLO := chainSubtypeLinearOrder M hM
  have hcard : (Finset.univ : Finset M).card = M.card :=
    Finset.card_univ.trans (Fintype.card_coe M)
  let iso := @Finset.orderIsoOfFin M instLO Finset.univ M.card hcard
  ext x
  simp only [chainOrderEmb, Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (iso i).1.2, fun hx ↦ ?_⟩
  refine ⟨iso.symm ⟨⟨x, hx⟩, Finset.mem_univ _⟩, ?_⟩
  have happ := iso.apply_symm_apply ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  exact congrArg (fun u : {y : M // y ∈ (Finset.univ : Finset M)} ↦ u.1.1) happ

/-- Any strictly monotone enumeration `t : Fin m ↪o P` with `Set.range t = (M : Set P)` agrees
with `chainOrderEmb M hM` up to `Fin.cast`. -/
theorem eq_chainOrderEmb {P : Type*} [PartialOrder P] {m : ℕ} (M : Finset P)
    (hM : IsChain (· ≤ ·) (M : Set P)) (t : Fin m ↪o P) (ht : Set.range t = (M : Set P))
    (hm : M.card = m) (i : Fin m) :
    t i = chainOrderEmb M hM (i.cast hm.symm) := by
  let s := chainOrderEmb M hM
  have hs : Set.range s = (M : Set P) := range_chainOrderEmb M hM
  suffices h : ∀ (k : ℕ) (hk : k < m), t ⟨k, hk⟩ = s ⟨k, hm ▸ hk⟩ from h i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let a := t ⟨k, hk⟩
    let b := s ⟨k, hm ▸ hk⟩
    have haM : a ∈ (M : Set P) := ht ▸ ⟨⟨k, hk⟩, rfl⟩
    have hbM : b ∈ (M : Set P) := hs ▸ ⟨⟨k, hm ▸ hk⟩, rfl⟩
    rcases eq_or_ne a b with hab | hne
    · exact hab
    · rcases hM haM hbM hne with hab | hba
      · have halt : a < b := lt_of_le_of_ne hab hne
        obtain ⟨j, hj⟩ := hs ▸ haM
        have hjk : j.1 < k := s.lt_iff_lt.mp (hj ▸ halt)
        have heq := ih j.1 hjk (hm ▸ j.2)
        have hteq : t ⟨j.1, hm ▸ j.2⟩ = t ⟨k, hk⟩ := heq.trans hj
        have hjk_eq : j.1 = k := congrArg Fin.val (t.injective hteq)
        omega
      · have hblt : b < a := lt_of_le_of_ne hba (Ne.symm hne)
        obtain ⟨j, hj⟩ := ht ▸ hbM
        have hjk : j.1 < k := t.lt_iff_lt.mp (hj ▸ hblt)
        have heq := ih j.1 hjk j.2
        have hseq : s ⟨j.1, hm ▸ j.2⟩ = s ⟨k, hm ▸ hk⟩ := heq.symm.trans hj
        have hjk_eq : j.1 = k := congrArg Fin.val (s.injective hseq)
        omega

private theorem not_between_consecutive_of_mem_maximalChains {P : Type*} [PartialOrder P]
    [Fintype P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P)) {y : P} (hyM : y ∉ (M : Set P))
    {r₀ r₁ : Fin m} (hconsec : r₀.1 + 1 = r₁.1) (hr₀y : t r₀ < y) (hyr₁ : y < t r₁) :
    False := by
  have hins : IsChain (· ≤ ·) (insert y (M : Set P)) := by
    refine (mem_maximalChains_iff.mp hM).isChain.insert fun w hw _ ↦ ?_
    rw [← ht] at hw
    obtain ⟨r, rfl⟩ := hw
    by_cases hle : r.1 ≤ r₀.1
    · exact .inr ((t.monotone (Fin.le_def.mpr hle)).trans hr₀y.le)
    · have hge : r₁.1 ≤ r.1 := by omega
      exact .inl (hyr₁.le.trans (t.monotone (Fin.le_def.mpr hge)))
  have heq := (mem_maximalChains_iff.mp hM).2 hins (Set.subset_insert _ _)
  have hy' : y ∈ (M : Set P) := by
    rw [heq]
    exact Set.mem_insert y _
  exact hyM hy'

private theorem two_lt_chains_Iic_of_inEdge {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P)) {y : P} {i k : Fin m}
    [Fintype (Set.Iic (t k))]
    (hin : IsInEdge P (M : Set P) y (t i)) (hik : i ≤ k) :
    1 < (maximalChains (Set.Iic (t k))).card := by
  classical
  have hyk : y ≤ t k := hin.2.2.lt.le.trans (t.monotone hik)
  let S_le : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r ≤ k)
  let A₁ : Finset (Set.Iic (t k)) :=
    S_le.attach.map
      ⟨fun r ↦ ⟨t r.1, by
        have hr := Finset.mem_filter.mp r.2
        exact t.monotone hr.2⟩,
        fun r₁ r₂ h ↦ Subtype.ext (t.injective (congrArg Subtype.val h))⟩
  have hA₁_chain : IsChain (· ≤ ·) (A₁ : Set (Set.Iic (t k))) := by
    intro u hu v hv _
    simp only [A₁, S_le, Finset.coe_map, Finset.coe_attach, Set.mem_image, Set.mem_univ,
      true_and, Subtype.exists, Finset.mem_filter] at hu hv
    obtain ⟨r₁, hr₁, rfl⟩ := hu
    obtain ⟨r₂, hr₂, rfl⟩ := hv
    rcases le_total r₁ r₂ with h12 | h21
    · exact .inl (t.monotone h12)
    · exact .inr (t.monotone h21)
  obtain ⟨C₁, hC₁, hA₁C₁⟩ := exists_mem_maximalChains_subset hA₁_chain
  let A₂ : Finset (Set.Iic (t k)) := {⟨y, hyk⟩, ⟨t k, le_rfl⟩}
  have hA₂_chain : IsChain (· ≤ ·) (A₂ : Set (Set.Iic (t k))) := by
    intro u hu v hv _
    simp only [A₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .inl le_rfl
    · exact .inl hyk
    · exact .inr hyk
    · exact .inl le_rfl
  obtain ⟨C₂, hC₂, hA₂C₂⟩ := exists_mem_maximalChains_subset hA₂_chain
  refine Finset.one_lt_card.mpr ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro hCeq
  have hyC₁ : (⟨y, hyk⟩ : Set.Iic (t k)) ∈ C₁ := by
    rw [hCeq]
    exact hA₂C₂ (by simp [A₂])
  have htrC₁ : ∀ (r : Fin m) (hrk : r ≤ k), (⟨t r, t.monotone hrk⟩ : Set.Iic (t k)) ∈ C₁ := by
    intro r hrk
    apply hA₁C₁
    simp only [A₁, S_le, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨r, hrk, rfl⟩
  have hcomp : ∀ (r : Fin m), r ≤ k → t r ≤ y ∨ y ≤ t r := by
    intro r hrk
    have hne : (⟨t r, t.monotone hrk⟩ : Set.Iic (t k)) ≠ ⟨y, hyk⟩ := by
      intro h
      have hval : t r = y := congrArg Subtype.val h
      exact hin.2.1 (ht ▸ ⟨r, hval⟩)
    exact (mem_maximalChains_iff.mp hC₁).isChain (htrC₁ r hrk) hyC₁ hne
  by_cases hex : ∃ r : Fin m, r ≤ k ∧ t r ≤ y
  · let R : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r ≤ k ∧ t r ≤ y)
    have hRne : R.Nonempty := by
      obtain ⟨r, hrk, hry⟩ := hex
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrk, hry⟩⟩
    let r₀ := R.max' hRne
    have hr₀_mem := Finset.mem_filter.mp (R.max'_mem hRne)
    have hr₀k : r₀ ≤ k := hr₀_mem.2.1
    have hr₀y : t r₀ ≤ y := hr₀_mem.2.2
    have hr₀i : r₀ < i := by
      by_contra hnot
      have hir₀ : i ≤ r₀ := le_of_not_gt hnot
      exact not_lt_of_ge ((t.monotone hir₀).trans hr₀y) hin.2.2.lt
    have hr₀_lt_i_nat : r₀.1 < i.1 := hr₀i
    have hi_lt_m : i.1 < m := i.2
    let r₁ : Fin m := ⟨r₀.1 + 1, by omega⟩
    have hr₁i : r₁ ≤ i := Fin.le_def.mpr (by dsimp [r₁]; omega)
    have hr₁k : r₁ ≤ k := hr₁i.trans hik
    have hr₀_lt_r₁ : r₀ < r₁ := Fin.lt_def.mpr (by dsimp [r₁]; omega)
    have hnot_r₁y : ¬ (t r₁ ≤ y) := by
      intro hr₁y
      have hr₁R : r₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hr₁k, hr₁y⟩
      exact not_lt_of_ge (R.le_max' r₁ hr₁R) hr₀_lt_r₁
    have hyr₁ : y ≤ t r₁ := (hcomp r₁ hr₁k).resolve_left hnot_r₁y
    have hr₀_lt_y : t r₀ < y := lt_of_le_of_ne hr₀y (fun h ↦ hin.2.1 (ht ▸ ⟨r₀, h⟩))
    have hy_lt_r₁ : y < t r₁ := lt_of_le_of_ne hyr₁ (fun h ↦ hin.2.1 (ht ▸ ⟨r₁, h.symm⟩))
    exact not_between_consecutive_of_mem_maximalChains hM ht hin.2.1 rfl hr₀_lt_y hy_lt_r₁
  · push Not at hex
    have hy_le_all : ∀ r : Fin m, r ≤ k → y ≤ t r := fun r hrk ↦
      (hcomp r hrk).resolve_left (hex r hrk)
    have hm_pos : 0 < m := Nat.zero_lt_of_lt i.2
    let r0 : Fin m := ⟨0, hm_pos⟩
    have hr0k : r0 ≤ k := Fin.le_def.mpr (Nat.zero_le k.1)
    have hy_le_r0 : y ≤ t r0 := hy_le_all r0 hr0k
    have hins : IsChain (· ≤ ·) (insert y (M : Set P)) := by
      refine (mem_maximalChains_iff.mp hM).isChain.insert fun w hw _ ↦ ?_
      rw [← ht] at hw
      obtain ⟨r, rfl⟩ := hw
      exact .inl (hy_le_r0.trans (t.monotone (Fin.le_def.mpr (Nat.zero_le r.1))))
    have heq := (mem_maximalChains_iff.mp hM).2 hins (Set.subset_insert _ _)
    have hy' : y ∈ (M : Set P) := by
      rw [heq]
      exact Set.mem_insert y _
    exact hin.2.1 hy'

private theorem two_lt_chains_Ici_of_outEdge {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P)) {z : P} {j k : Fin m}
    [Fintype (Set.Ici (t k))]
    (hout : IsOutEdge P (M : Set P) (t j) z) (hkj : k ≤ j) :
    1 < (maximalChains (Set.Ici (t k))).card := by
  classical
  have hkz : t k ≤ z := (t.monotone hkj).trans hout.2.2.lt.le
  let S_ge : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ k ≤ r)
  let B₁ : Finset (Set.Ici (t k)) :=
    S_ge.attach.map
      ⟨fun r ↦ ⟨t r.1, by
        have hr := Finset.mem_filter.mp r.2
        exact t.monotone hr.2⟩,
        fun r₁ r₂ h ↦ Subtype.ext (t.injective (congrArg Subtype.val h))⟩
  have hB₁_chain : IsChain (· ≤ ·) (B₁ : Set (Set.Ici (t k))) := by
    intro u hu v hv _
    simp only [B₁, S_ge, Finset.coe_map, Finset.coe_attach, Set.mem_image, Set.mem_univ,
      true_and, Subtype.exists, Finset.mem_filter] at hu hv
    obtain ⟨r₁, hr₁, rfl⟩ := hu
    obtain ⟨r₂, hr₂, rfl⟩ := hv
    rcases le_total r₁ r₂ with h12 | h21
    · exact .inl (t.monotone h12)
    · exact .inr (t.monotone h21)
  obtain ⟨D₁, hD₁, hB₁D₁⟩ := exists_mem_maximalChains_subset hB₁_chain
  let B₂ : Finset (Set.Ici (t k)) := {⟨t k, le_rfl⟩, ⟨z, hkz⟩}
  have hB₂_chain : IsChain (· ≤ ·) (B₂ : Set (Set.Ici (t k))) := by
    intro u hu v hv _
    simp only [B₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .inl le_rfl
    · exact .inl hkz
    · exact .inr hkz
    · exact .inl le_rfl
  obtain ⟨D₂, hD₂, hB₂D₂⟩ := exists_mem_maximalChains_subset hB₂_chain
  refine Finset.one_lt_card.mpr ⟨D₁, hD₁, D₂, hD₂, ?_⟩
  intro hDeq
  have hzD₁ : (⟨z, hkz⟩ : Set.Ici (t k)) ∈ D₁ := by
    rw [hDeq]
    exact hB₂D₂ (by simp [B₂])
  have htrD₁ : ∀ (r : Fin m) (hkr : k ≤ r), (⟨t r, t.monotone hkr⟩ : Set.Ici (t k)) ∈ D₁ := by
    intro r hkr
    apply hB₁D₁
    simp only [B₁, S_ge, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨r, hkr, rfl⟩
  have hcomp : ∀ (r : Fin m), k ≤ r → z ≤ t r ∨ t r ≤ z := by
    intro r hkr
    have hne : (⟨t r, t.monotone hkr⟩ : Set.Ici (t k)) ≠ ⟨z, hkz⟩ := by
      intro h
      have hval : t r = z := congrArg Subtype.val h
      exact hout.2.1 (ht ▸ ⟨r, hval⟩)
    exact ((mem_maximalChains_iff.mp hD₁).isChain (htrD₁ r hkr) hzD₁ hne).symm
  by_cases hex : ∃ r : Fin m, k ≤ r ∧ z ≤ t r
  · let R : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ k ≤ r ∧ z ≤ t r)
    have hRne : R.Nonempty := by
      obtain ⟨r, hkr, hzr⟩ := hex
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hkr, hzr⟩⟩
    let r₀ := R.min' hRne
    have hr₀_mem := Finset.mem_filter.mp (R.min'_mem hRne)
    have hkr₀ : k ≤ r₀ := hr₀_mem.2.1
    have hzr₀ : z ≤ t r₀ := hr₀_mem.2.2
    have hjr₀ : j < r₀ := by
      by_contra hnot
      have hr₀j : r₀ ≤ j := le_of_not_gt hnot
      exact not_lt_of_ge (hzr₀.trans (t.monotone hr₀j)) hout.2.2.lt
    have hj_lt_r₀_nat : j.1 < r₀.1 := hjr₀
    have hk_le_j_nat : k.1 ≤ j.1 := hkj
    have hr₀_lt_m : r₀.1 < m := r₀.2
    let r₁ : Fin m := ⟨r₀.1 - 1, by omega⟩
    have hjr₁ : j ≤ r₁ := Fin.le_def.mpr (by dsimp [r₁]; omega)
    have hkr₁ : k ≤ r₁ := hkj.trans hjr₁
    have hr₁_lt_r₀ : r₁ < r₀ := Fin.lt_def.mpr (by dsimp [r₁]; omega)
    have hnot_zr₁ : ¬ (z ≤ t r₁) := by
      intro hzr₁
      have hr₁R : r₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hkr₁, hzr₁⟩
      exact not_lt_of_ge (R.min'_le r₁ hr₁R) hr₁_lt_r₀
    have tr₁z : t r₁ ≤ z := (hcomp r₁ hkr₁).resolve_left hnot_zr₁
    have hr₁_lt_z : t r₁ < z := lt_of_le_of_ne tr₁z (fun h ↦ hout.2.1 (ht ▸ ⟨r₁, h⟩))
    have hz_lt_r₀ : z < t r₀ := lt_of_le_of_ne hzr₀ (fun h ↦ hout.2.1 (ht ▸ ⟨r₀, h.symm⟩))
    exact not_between_consecutive_of_mem_maximalChains hM ht hout.2.1
      (by dsimp [r₁]; omega) hr₁_lt_z hz_lt_r₀
  · push Not at hex
    have hall_le_z : ∀ r : Fin m, k ≤ r → t r ≤ z := fun r hkr ↦
      (hcomp r hkr).resolve_left (hex r hkr)
    have hk_lt_m : k.1 < m := k.2
    let rmax : Fin m := ⟨m - 1, by omega⟩
    have hk_rmax : k ≤ rmax := Fin.le_def.mpr (by dsimp [rmax]; omega)
    have hrmax_le_z : t rmax ≤ z := hall_le_z rmax hk_rmax
    have hins : IsChain (· ≤ ·) (insert z (M : Set P)) := by
      refine (mem_maximalChains_iff.mp hM).isChain.insert fun w hw _ ↦ ?_
      rw [← ht] at hw
      obtain ⟨r, rfl⟩ := hw
      have hr_lt_m : r.1 < m := r.2
      exact .inr ((t.monotone (Fin.le_def.mpr (by omega : r.1 ≤ m - 1))).trans hrmax_le_z)
    have heq := (mem_maximalChains_iff.mp hM).2 hins (Set.subset_insert _ _)
    have hz' : z ∈ (M : Set P) := by
      rw [heq]
      exact Set.mem_insert z _
    exact hout.2.1 hz'

/-- If a maximal chain `M` admits an in-edge at `t i` and an out-edge at `t j` with `i ≤ j`,
then `t k` is a splitting element of `P` for every `k` satisfying `i ≤ k ≤ j`. -/
theorem isSplittingElement_of_inEdge_le_outEdge {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    {y z : P} {i j k : Fin m}
    (hin : IsInEdge P (M : Set P) y (t i))
    (hout : IsOutEdge P (M : Set P) (t j) z)
    (hik : i ≤ k) (hkj : k ≤ j) :
    IsSplittingElement P (t k) := by
  classical
  rw [isSplittingElement_iff]
  exact ⟨two_lt_chains_Iic_of_inEdge hM ht hin hik,
    two_lt_chains_Ici_of_outEdge hM ht hout hkj⟩

/-- If `P` has no splitting elements, then every out-edge index `j` of a maximal chain `M` is
strictly less than every in-edge index `i` of `M`. -/
theorem out_index_lt_in_index_of_no_splitting {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    {y z : P} {i j : Fin m}
    (hin : IsInEdge P (M : Set P) y (t i))
    (hout : IsOutEdge P (M : Set P) (t j) z) :
    j < i := by
  by_contra hnot
  have hij : i ≤ j := le_of_not_gt hnot
  exact hNoSplit (t i) (isSplittingElement_of_inEdge_le_outEdge hM ht hin hout le_rfl hij)

/-- When `P` has no splitting elements, every maximal chain `C ∈ maximalChains P` includes at
most one in-edge of `M`. -/
theorem atMostOne_inEdge_of_mem_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    (hC : C ∈ maximalChains P)
    {y₁ x₁ y₂ x₂ : P}
    (hy₁ : y₁ ∈ C) (hx₁ : x₁ ∈ C) (he₁ : IsInEdge P (M : Set P) y₁ x₁)
    (hy₂ : y₂ ∈ C) (hx₂ : x₂ ∈ C) (he₂ : IsInEdge P (M : Set P) y₂ x₂) :
    y₁ = y₂ ∧ x₁ = x₂ := by
  have hMchain := isChain_of_mem_maximalChains hM
  have hCchain := isChain_of_mem_maximalChains hC
  let t := chainOrderEmb M hMchain
  have ht : Set.range t = (M : Set P) := range_chainOrderEmb M hMchain
  have hx_eq : x₁ = x₂ := by
    by_contra hne
    rcases hMchain he₁.1 he₂.1 hne with h12 | h21
    · have hx₁_lt_x₂ : x₁ < x₂ := lt_of_le_of_ne h12 hne
      have hy₂_ne_x₁ : y₂ ≠ x₁ := fun h ↦ he₂.2.1 (h ▸ he₁.1)
      have hx₁_lt_y₂ : x₁ < y₂ := by
        rcases hCchain hy₂ hx₁ hy₂_ne_x₁ with hy₂x₁ | hx₁y₂
        · exact absurd (he₂.2.2.2 (lt_of_le_of_ne hy₂x₁ hy₂_ne_x₁) hx₁_lt_x₂) id
        · exact lt_of_le_of_ne hx₁y₂ hy₂_ne_x₁.symm
      obtain ⟨u, v, hout_uv, hx₁_le_u, _⟩ :=
        exists_isOutEdge_between (M : Set P) hx₁_lt_y₂ he₁.1 he₂.2.1
      obtain ⟨i₁, hi₁⟩ := ht ▸ he₁.1
      obtain ⟨j, hj⟩ := ht ▸ hout_uv.1
      have hin₁ : IsInEdge P (M : Set P) y₁ (t i₁) := hi₁ ▸ he₁
      have hout_j : IsOutEdge P (M : Set P) (t j) v := hj ▸ hout_uv
      have hi₁_le_j : i₁ ≤ j := t.le_iff_le.mp (hi₁ ▸ (hj ▸ hx₁_le_u))
      have hj_lt_i₁ := out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin₁ hout_j
      exact not_lt_of_ge hi₁_le_j hj_lt_i₁
    · have hx₂_lt_x₁ : x₂ < x₁ := lt_of_le_of_ne h21 (Ne.symm hne)
      have hy₁_ne_x₂ : y₁ ≠ x₂ := fun h ↦ he₁.2.1 (h ▸ he₂.1)
      have hx₂_lt_y₁ : x₂ < y₁ := by
        rcases hCchain hy₁ hx₂ hy₁_ne_x₂ with hy₁x₂ | hx₂y₁
        · exact absurd (he₁.2.2.2 (lt_of_le_of_ne hy₁x₂ hy₁_ne_x₂) hx₂_lt_x₁) id
        · exact lt_of_le_of_ne hx₂y₁ hy₁_ne_x₂.symm
      obtain ⟨u, v, hout_uv, hx₂_le_u, _⟩ :=
        exists_isOutEdge_between (M : Set P) hx₂_lt_y₁ he₂.1 he₁.2.1
      obtain ⟨i₂, hi₂⟩ := ht ▸ he₂.1
      obtain ⟨j, hj⟩ := ht ▸ hout_uv.1
      have hin₂ : IsInEdge P (M : Set P) y₂ (t i₂) := hi₂ ▸ he₂
      have hout_j : IsOutEdge P (M : Set P) (t j) v := hj ▸ hout_uv
      have hi₂_le_j : i₂ ≤ j := t.le_iff_le.mp (hi₂ ▸ (hj ▸ hx₂_le_u))
      have hj_lt_i₂ := out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin₂ hout_j
      exact not_lt_of_ge hi₂_le_j hj_lt_i₂
  subst hx_eq
  refine ⟨?_, rfl⟩
  by_contra hyne
  rcases hCchain hy₁ hy₂ hyne with h12 | h21
  · exact he₁.2.2.2 (lt_of_le_of_ne h12 hyne) he₂.2.2.lt
  · exact he₂.2.2.2 (lt_of_le_of_ne h21 (Ne.symm hyne)) he₁.2.2.lt

/-- When `P` has no splitting elements, every maximal chain `C ∈ maximalChains P` includes at
most one out-edge of `M`. -/
theorem atMostOne_outEdge_of_mem_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    (hC : C ∈ maximalChains P)
    {x₁ y₁ x₂ y₂ : P}
    (hx₁ : x₁ ∈ C) (hy₁ : y₁ ∈ C) (he₁ : IsOutEdge P (M : Set P) x₁ y₁)
    (hx₂ : x₂ ∈ C) (hy₂ : y₂ ∈ C) (he₂ : IsOutEdge P (M : Set P) x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hMchain := isChain_of_mem_maximalChains hM
  have hCchain := isChain_of_mem_maximalChains hC
  let t := chainOrderEmb M hMchain
  have ht : Set.range t = (M : Set P) := range_chainOrderEmb M hMchain
  have hx_eq : x₁ = x₂ := by
    by_contra hne
    rcases hMchain he₁.1 he₂.1 hne with h12 | h21
    · have hx₁_lt_x₂ : x₁ < x₂ := lt_of_le_of_ne h12 hne
      have hy₁_ne_x₂ : y₁ ≠ x₂ := fun h ↦ he₁.2.1 (h ▸ he₂.1)
      have hy₁_lt_x₂ : y₁ < x₂ := by
        rcases hCchain hy₁ hx₂ hy₁_ne_x₂ with hy₁x₂ | hx₂y₁
        · exact lt_of_le_of_ne hy₁x₂ hy₁_ne_x₂
        · exact absurd (he₁.2.2.2 hx₁_lt_x₂ (lt_of_le_of_ne hx₂y₁ hy₁_ne_x₂.symm)) id
      obtain ⟨u, v, hin_uv, _, hv_le_x₂⟩ :=
        exists_isInEdge_between (M : Set P) hy₁_lt_x₂ he₁.2.1 he₂.1
      obtain ⟨j₂, hj₂⟩ := ht ▸ he₂.1
      obtain ⟨i, hi⟩ := ht ▸ hin_uv.1
      have hout₂ : IsOutEdge P (M : Set P) (t j₂) y₂ := hj₂ ▸ he₂
      have hin_i : IsInEdge P (M : Set P) u (t i) := hi ▸ hin_uv
      have hi_le_j₂ : i ≤ j₂ := t.le_iff_le.mp (hi ▸ (hj₂ ▸ hv_le_x₂))
      have hj₂_lt_i := out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin_i hout₂
      exact not_lt_of_ge hi_le_j₂ hj₂_lt_i
    · have hx₂_lt_x₁ : x₂ < x₁ := lt_of_le_of_ne h21 (Ne.symm hne)
      have hy₂_ne_x₁ : y₂ ≠ x₁ := fun h ↦ he₂.2.1 (h ▸ he₁.1)
      have hy₂_lt_x₁ : y₂ < x₁ := by
        rcases hCchain hy₂ hx₁ hy₂_ne_x₁ with hy₂x₁ | hx₁y₂
        · exact lt_of_le_of_ne hy₂x₁ hy₂_ne_x₁
        · exact absurd (he₂.2.2.2 hx₂_lt_x₁ (lt_of_le_of_ne hx₁y₂ hy₂_ne_x₁.symm)) id
      obtain ⟨u, v, hin_uv, _, hv_le_x₁⟩ :=
        exists_isInEdge_between (M : Set P) hy₂_lt_x₁ he₂.2.1 he₁.1
      obtain ⟨j₁, hj₁⟩ := ht ▸ he₁.1
      obtain ⟨i, hi⟩ := ht ▸ hin_uv.1
      have hout₁ : IsOutEdge P (M : Set P) (t j₁) y₁ := hj₁ ▸ he₁
      have hin_i : IsInEdge P (M : Set P) u (t i) := hi ▸ hin_uv
      have hi_le_j₁ : i ≤ j₁ := t.le_iff_le.mp (hi ▸ (hj₁ ▸ hv_le_x₁))
      have hj₁_lt_i := out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin_i hout₁
      exact not_lt_of_ge hi_le_j₁ hj₁_lt_i
  subst hx_eq
  refine ⟨rfl, ?_⟩
  by_contra hyne
  rcases hCchain hy₁ hy₂ hyne with h12 | h21
  · exact he₂.2.2.2 he₁.2.2.lt (lt_of_le_of_ne h12 hyne)
  · exact he₁.2.2.2 he₂.2.2.lt (lt_of_le_of_ne h21 (Ne.symm hyne))

end EdgeIndices

end Papers.arxiv_2305_17541
