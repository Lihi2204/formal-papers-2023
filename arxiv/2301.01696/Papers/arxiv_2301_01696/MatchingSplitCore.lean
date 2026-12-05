module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Canonical Splitting Sets and Core-Extension Decomposition

This file establishes the first two structural pillars for the polynomial-time algorithm for
`⊕Sub(ℋ)` on any matching-splittable class `ℋ` (bound `B`):

1. **Canonical `Aut(H)`-invariant splitting set (`canonicalSplit`)**: for any finite graph `H`
   with matching-split number `≤ B`, the 2-hop first-order vertex subset
   `canonicalSplit B H := U_high ∪ U_big` is a splitting set (`canonicalSplit_isSplittingSet`),
   is preserved by every graph isomorphism (`canonicalSplit_iso`), and has constant-bounded
   cardinality `≤ B + B * (B + 2) ^ 2` (`canonicalSplit_card_le`).
2. **Exact core-extension decomposition (`subgraphCount_eq_sum_ext`)**: `#Sub(H → G)` equals the
   sum over `AutCore H U`-orbit representatives `f : H[U] ↪ G` of `#ExtSub(H, U, f, G)`.
-/

public section

namespace Papers.arxiv_2301_01696

/-! ### 1. Canonical Isomorphism-Invariant Splitting Set -/

section CanonicalSplit

/-- Constant upper bound `B + B * (B + 2)^2` on the size of `canonicalSplit B H`. -/
@[expose]
def splitBound (B : ℕ) : ℕ := B + B * (B + 2) ^ 2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- High-degree vertices: degree strictly greater than `B + 1`. -/
@[expose]
def canonicalSplitHigh (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  Finset.univ.filter fun v => B + 1 < (Finset.univ.filter fun w => H.Adj v w).card

omit [DecidableEq V] in
theorem canonicalSplitHigh_def (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    canonicalSplitHigh B H = (
      Finset.univ.filter fun v => B + 1 < (Finset.univ.filter fun w => H.Adj v w).card) := rfl

/-- Low-degree vertices that have at least two distinct low-degree neighbours. -/
@[expose]
def canonicalSplitDeg2 (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  let Uhigh := canonicalSplitHigh B H
  Finset.univ.filter fun u =>
    u ∉ Uhigh ∧ ∃ x ∈ Finset.univ, ∃ y ∈ Finset.univ,
      x ∉ Uhigh ∧ y ∉ Uhigh ∧ x ≠ y ∧ H.Adj u x ∧ H.Adj u y

theorem canonicalSplitDeg2_def (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    canonicalSplitDeg2 B H = (
      let Uhigh := canonicalSplitHigh B H
      Finset.univ.filter fun u =>
        u ∉ Uhigh ∧ ∃ x ∈ Finset.univ, ∃ y ∈ Finset.univ,
          x ∉ Uhigh ∧ y ∉ Uhigh ∧ x ≠ y ∧ H.Adj u x ∧ H.Adj u y) := rfl

/-- Low-degree vertices in the closed neighbourhood of `canonicalSplitDeg2`. -/
@[expose]
def canonicalSplitBig (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  let Uhigh := canonicalSplitHigh B H
  let Udeg2 := canonicalSplitDeg2 B H
  Finset.univ.filter fun v =>
    v ∉ Uhigh ∧ (v ∈ Udeg2 ∨ ∃ u ∈ Udeg2, H.Adj v u)

theorem canonicalSplitBig_def (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    canonicalSplitBig B H = (
      let Uhigh := canonicalSplitHigh B H
      let Udeg2 := canonicalSplitDeg2 B H
      Finset.univ.filter fun v =>
        v ∉ Uhigh ∧ (v ∈ Udeg2 ∨ ∃ u ∈ Udeg2, H.Adj v u)) := rfl

/-- The canonical `Aut(H)`-invariant splitting set `U_high ∪ U_big`. -/
@[expose]
def canonicalSplit (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  canonicalSplitHigh B H ∪ canonicalSplitBig B H

theorem canonicalSplit_def (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    canonicalSplit B H = (canonicalSplitHigh B H ∪ canonicalSplitBig B H) := rfl

theorem canonicalSplit_isSplittingSet (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsSplittingSet H (canonicalSplit B H : Set V) := by
  rintro ⟨v, hv⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h₁ h₂
  by_contra hne
  have hne' : u₁ ≠ u₂ := fun h => hne (Subtype.ext h)
  have hv_nh : v ∉ canonicalSplitHigh B H := fun hm => hv (Finset.mem_union_left _ hm)
  have hu₁_nh : u₁ ∉ canonicalSplitHigh B H := fun hm => hu₁ (Finset.mem_union_left _ hm)
  have hu₂_nh : u₂ ∉ canonicalSplitHigh B H := fun hm => hu₂ (Finset.mem_union_left _ hm)
  have hv_deg2 : v ∈ canonicalSplitDeg2 B H := by
    simp only [canonicalSplitDeg2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv_nh, u₁, u₂, hu₁_nh, hu₂_nh, hne', h₁, h₂⟩
  have hv_big : v ∈ canonicalSplitBig B H := by
    simp only [canonicalSplitBig, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv_nh, Or.inl hv_deg2⟩
  exact hv (Finset.mem_union_right _ hv_big)

theorem canonicalSplit_iso {W : Type*} [Fintype W] [DecidableEq W]
    (B : ℕ) {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (v : V) :
    e v ∈ canonicalSplit B H₂ ↔ v ∈ canonicalSplit B H₁ := by
  have hhigh : ∀ x : V, e x ∈ canonicalSplitHigh B H₂ ↔ x ∈ canonicalSplitHigh B H₁ := by
    intro x
    simp only [canonicalSplitHigh, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard : (Finset.univ.filter fun w => H₂.Adj (e x) w).card =
        (Finset.univ.filter fun w => H₁.Adj x w).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa using e.symm.map_rel_iff.mpr hw
      · intro a _ b _ h; exact e.symm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.map_rel_iff.mpr hw⟩,
          e.symm_apply_apply w⟩
    rw [hcard]
  have hdeg2 : ∀ x : V, e x ∈ canonicalSplitDeg2 B H₂ ↔ x ∈ canonicalSplitDeg2 B H₁ := by
    intro x
    simp only [canonicalSplitDeg2, Finset.mem_filter, Finset.mem_univ, true_and, hhigh]
    constructor
    · rintro ⟨hx, a, b, ha, hb, hne, hxa, hxb⟩
      refine ⟨hx, e.symm a, e.symm b, ?_, ?_, fun h => hne (e.symm.injective h), ?_, ?_⟩
      · rwa [← hhigh, e.apply_symm_apply]
      · rwa [← hhigh, e.apply_symm_apply]
      · simpa using e.symm.map_rel_iff.mpr hxa
      · simpa using e.symm.map_rel_iff.mpr hxb
    · rintro ⟨hx, a, b, ha, hb, hne, hxa, hxb⟩
      exact ⟨hx, e a, e b, (hhigh a).not.mpr ha, (hhigh b).not.mpr hb,
        fun h => hne (e.injective h), e.map_rel_iff.mpr hxa, e.map_rel_iff.mpr hxb⟩
  have hbig : ∀ x : V, e x ∈ canonicalSplitBig B H₂ ↔ x ∈ canonicalSplitBig B H₁ := by
    intro x
    simp only [canonicalSplitBig, Finset.mem_filter, Finset.mem_univ, true_and, hhigh, hdeg2]
    constructor
    · rintro ⟨hx, h | ⟨u, hu, hxu⟩⟩
      · exact ⟨hx, Or.inl h⟩
      · refine ⟨hx, Or.inr ⟨e.symm u, ?_, ?_⟩⟩
        · rwa [← hdeg2, e.apply_symm_apply]
        · simpa using e.symm.map_rel_iff.mpr hxu
    · rintro ⟨hx, h | ⟨u, hu, hxu⟩⟩
      · exact ⟨hx, Or.inl h⟩
      · exact ⟨hx, Or.inr ⟨e u, (hdeg2 u).mpr hu, e.map_rel_iff.mpr hxu⟩⟩
  simp only [canonicalSplit, Finset.mem_union, hhigh, hbig]

theorem canonicalSplit_card_le (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hB : HasMatchingSplitLe H B) :
    (canonicalSplit B H).card ≤ splitBound B := by
  obtain ⟨S, hScard, hS⟩ := hB
  let Uhigh := canonicalSplitHigh B H
  let Udeg2 := canonicalSplitDeg2 B H
  let Ubig := canonicalSplitBig B H
  have hhigh_sub : Uhigh ⊆ S := by
    intro v hv
    by_contra hvS
    simp only [Uhigh, canonicalSplitHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let N := Finset.univ.filter fun w => H.Adj v w
    have hsplit : N ⊆ (N.filter fun w => w ∈ S) ∪ (N.filter fun w => w ∉ S) := by
      intro w hw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwS⟩)
    have h1 : (N.filter fun w => w ∈ S).card ≤ S.card :=
      Finset.card_le_card fun w hw => (Finset.mem_filter.mp hw).2
    have h2 : (N.filter fun w => w ∉ S).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, N] at ha hb
      exact congrArg Subtype.val (hS ⟨v, hvS⟩ ⟨a, ha.2⟩ ⟨b, hb.2⟩ ha.1 hb.1)
    have hle : N.card ≤ S.card + 1 := by
      calc N.card ≤ ((N.filter fun w => w ∈ S) ∪ (N.filter fun w => w ∉ S)).card :=
            Finset.card_le_card hsplit
        _ ≤ (N.filter fun w => w ∈ S).card + (N.filter fun w => w ∉ S).card :=
            Finset.card_union_le _ _
        _ ≤ S.card + 1 := Nat.add_le_add h1 h2
    have hgt : B + 1 < N.card := hv
    omega
  have hhigh_card : Uhigh.card ≤ B := (Finset.card_le_card hhigh_sub).trans hScard
  let closedNbr : V → Finset V := fun x => insert x (Finset.univ.filter fun w => H.Adj x w)
  have hclosed_card : ∀ x ∉ Uhigh, (closedNbr x).card ≤ B + 2 := by
    intro x hx
    simp only [Uhigh, canonicalSplitHigh, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hx
    have h1 : (closedNbr x).card ≤ (Finset.univ.filter fun w => H.Adj x w).card + 1 :=
      Finset.card_insert_le x (Finset.univ.filter fun w => H.Adj x w)
    omega
  have hdeg2_sub : Udeg2 ⊆ (S \ Uhigh).biUnion closedNbr := by
    intro u hu
    simp only [Udeg2, canonicalSplitDeg2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hu_nh, x, y, hx_nh, hy_nh, hxy, hux, huy⟩
    rw [Finset.mem_biUnion]
    by_cases huS : u ∈ S
    · exact ⟨u, Finset.mem_sdiff.mpr ⟨huS, hu_nh⟩, Finset.mem_insert_self u _⟩
    · by_cases hxS : x ∈ S
      · refine ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hx_nh⟩,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.symm⟩)⟩
      · have hyS : y ∈ S := by
          by_contra hyS
          exact hxy (congrArg Subtype.val (hS ⟨u, huS⟩ ⟨x, hxS⟩ ⟨y, hyS⟩ hux huy))
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hy_nh⟩,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy.symm⟩)⟩
  have hdeg2_card : Udeg2.card ≤ B * (B + 2) := by
    calc Udeg2.card ≤ ((S \ Uhigh).biUnion closedNbr).card := Finset.card_le_card hdeg2_sub
      _ ≤ ∑ s ∈ S \ Uhigh, (closedNbr s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S \ Uhigh, (B + 2) :=
            Finset.sum_le_sum fun s hs => hclosed_card s (Finset.mem_sdiff.mp hs).2
      _ = (S \ Uhigh).card * (B + 2) := by simp
      _ ≤ B * (B + 2) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hScard)
  have hbig_sub : Ubig ⊆ Udeg2.biUnion closedNbr := by
    intro v hv
    simp only [Ubig, canonicalSplitBig, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_biUnion]
    rcases hv.2 with hv2 | ⟨u, hu, hvu⟩
    · exact ⟨v, hv2, Finset.mem_insert_self v _⟩
    · exact ⟨u, hu, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm⟩)⟩
  have hbig_card : Ubig.card ≤ B * (B + 2) ^ 2 := by
    calc Ubig.card ≤ (Udeg2.biUnion closedNbr).card := Finset.card_le_card hbig_sub
      _ ≤ ∑ u ∈ Udeg2, (closedNbr u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Udeg2, (B + 2) :=
            Finset.sum_le_sum fun u hu => by
              simp only [Udeg2, canonicalSplitDeg2, Finset.mem_filter, Finset.mem_univ,
                true_and] at hu
              exact hclosed_card u hu.1
      _ = Udeg2.card * (B + 2) := by simp
      _ ≤ (B * (B + 2)) * (B + 2) := Nat.mul_le_mul_right _ hdeg2_card
      _ = B * (B + 2) ^ 2 := by ring
  calc (canonicalSplit B H).card ≤ Uhigh.card + Ubig.card := Finset.card_union_le _ _
    _ ≤ B + B * (B + 2) ^ 2 := Nat.add_le_add hhigh_card hbig_card

end CanonicalSplit

/-! ### 2. Exact Core-Extension Decomposition of `#Sub(H → G)` -/

section CoreDecomposition

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The set of neighbours of `v` inside a subset `U : Finset V`. -/
@[expose]
def nbrInU (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (v : V) : Finset U :=
  Finset.univ.filter fun u => H.Adj v u.1

omit [Fintype V] [DecidableEq V] in
theorem nbrInU_def (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (v : V) :
    nbrInU H U v = (Finset.univ.filter fun u => H.Adj v u.1) := rfl

/-- Number of isolated vertices of `H - U` whose neighbourhood in `U` is `A`. -/
@[expose]
def isolatedTypeCount (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (A : Finset U) : ℕ :=
  (Finset.univ.filter fun v : V =>
    v ∉ U ∧ (∀ w : V, w ∉ U → ¬H.Adj v w) ∧ nbrInU H U v = A).card

theorem isolatedTypeCount_def (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (A : Finset U) :
    isolatedTypeCount H U A = (
      (Finset.univ.filter fun v : V =>
        v ∉ U ∧ (∀ w : V, w ∉ U → ¬H.Adj v w) ∧ nbrInU H U v = A).card) := rfl

/-- Number of matching edges of `H - U` whose unordered pair of neighbourhoods in `U` is `p`. -/
@[expose]
def matchingTypeCount (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (p : Sym2 (Finset U)) : ℕ :=
  (Finset.univ.filter fun e : Sym2 V =>
    (∀ x ∈ e, x ∉ U) ∧ e ∈ H.edgeSet ∧ Sym2.map (nbrInU H U) e = p).card

theorem matchingTypeCount_def (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (p : Sym2 (Finset U)) :
    matchingTypeCount H U p = (
      (Finset.univ.filter fun e : Sym2 V =>
        (∀ x ∈ e, x ∉ U) ∧ e ∈ H.edgeSet ∧ Sym2.map (nbrInU H U) e = p).card) := rfl

/-- An injective homomorphism from `H[U]` to `G`. -/
@[expose]
def CoreEmb (H : SimpleGraph V) (U : Finset V) (G : SimpleGraph W) : Type _ :=
  {f : H.induce (U : Set V) →g G // Function.Injective f}

/-- Automorphisms of `H[U]` preserving the isolated-vertex and matching-edge type multiplicities
of `H - U`. -/
@[expose]
def AutCore (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : Type _ :=
  {τ : H.induce (U : Set V) ≃g H.induce (U : Set V) //
    (∀ A : Finset U, isolatedTypeCount H U (A.map τ.toEquiv.toEmbedding) =
      isolatedTypeCount H U A) ∧
    (∀ p : Sym2 (Finset U),
      matchingTypeCount H U (Sym2.map (fun A => A.map τ.toEquiv.toEmbedding) p) =
        matchingTypeCount H U p)}

/-- Right action of `AutCore H U` on `CoreEmb H U G` by precomposition. -/
@[expose]
def coreEmbAct {H : SimpleGraph V} [DecidableRel H.Adj] {U : Finset V} {G : SimpleGraph W}
    (f : CoreEmb H U G) (τ : AutCore H U) : CoreEmb H U G :=
  ⟨f.1.comp τ.1.toHom, f.2.comp τ.1.injective⟩

/-- Subgraphs of `G` isomorphic to `H` via an isomorphism extending `f` on `U`. -/
@[expose]
def ExtSub (H : SimpleGraph V) (U : Finset V) {G : SimpleGraph W}
    (f : CoreEmb H U G) : Set G.Subgraph :=
  {S : G.Subgraph | ∃ φ : H ≃g S.coe, ∀ u : U, (φ u.1).1 = f.1 u}

private theorem sym2_exists_pair {α : Type*} (e : Sym2 α) : ∃ a b : α, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- Any `τ ∈ AutCore H U` extends to a full graph automorphism `σ : H ≃g H` when `U` is a
splitting set of `H`. -/
theorem exists_iso_extending_autCore {H : SimpleGraph V} [DecidableRel H.Adj] {U : Finset V}
    (hU : IsSplittingSet H (U : Set V)) (τ : AutCore H U) :
    ∃ σ : H ≃g H, ∀ u : U, σ u.1 = (τ.1 u).1 := by
  classical
  let mapA : Finset U → Finset U := fun A => A.map τ.1.toEquiv.toEmbedding
  have hmapA_inj : Function.Injective mapA := fun A₁ A₂ h => by
    ext u
    have hmem := Finset.ext_iff.mp h (τ.1 u)
    simp only [mapA, Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk] at hmem
    constructor
    · intro hu
      rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
      exact τ.1.injective hEq ▸ hu'
    · intro hu
      rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
      exact τ.1.injective hEq ▸ hu'
  let isoSet : Finset U → Finset V := fun A =>
    Finset.univ.filter fun v : V =>
      v ∉ U ∧ (∀ w : V, w ∉ U → ¬H.Adj v w) ∧ nbrInU H U v = A
  have hisoEquiv : ∀ A : Finset U, Nonempty (isoSet A ≃ isoSet (mapA A)) := fun A =>
    ⟨Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe]
      exact (τ.2.1 A).symm)⟩
  let isoBij : ∀ A : Finset U, isoSet A ≃ isoSet (mapA A) := fun A => (hisoEquiv A).some
  let edgeSetOf : Sym2 (Finset U) → Finset (Sym2 V) := fun p =>
    Finset.univ.filter fun e : Sym2 V =>
      (∀ x ∈ e, x ∉ U) ∧ e ∈ H.edgeSet ∧ Sym2.map (nbrInU H U) e = p
  have hedgeEquiv : ∀ p : Sym2 (Finset U),
      Nonempty (edgeSetOf p ≃ edgeSetOf (Sym2.map mapA p)) := fun p =>
    ⟨Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe]
      exact (τ.2.2 p).symm)⟩
  let edgeBij : ∀ p : Sym2 (Finset U), edgeSetOf p ≃ edgeSetOf (Sym2.map mapA p) :=
    fun p => (hedgeEquiv p).some
  have hmate_uniq : ∀ v : V, v ∉ U → (∃ w : V, w ∉ U ∧ H.Adj v w) →
      ∃! w : V, w ∉ U ∧ H.Adj v w := by
    rintro v hv ⟨w, hw, hvw⟩
    refine ⟨w, ⟨hw, hvw⟩, fun w' ⟨hw', hvw'⟩ => ?_⟩
    exact congrArg Subtype.val (hU ⟨v, hv⟩ ⟨w', hw'⟩ ⟨w, hw⟩ hvw' hvw)
  have hpair_map : ∀ (p : Sym2 (Finset U)) (e : edgeSetOf p),
      ∃ g : {x : V // x ∈ e.1} ≃ {y : V // y ∈ (edgeBij p e).1},
        ∀ x : {x : V // x ∈ e.1}, nbrInU H U (g x).1 = mapA (nbrInU H U x.1) := by
    intro p e
    have he := Finset.mem_filter.mp e.2
    have he' := Finset.mem_filter.mp (edgeBij p e).2
    rcases sym2_exists_pair e.1 with ⟨a, b, hab⟩
    rcases sym2_exists_pair (edgeBij p e).1 with ⟨c, d, hcd⟩
    have hne_ab : a ≠ b := by
      have : H.Adj a b := by simpa [hab] using he.2.2.1
      exact H.ne_of_adj this
    have hne_cd : c ≠ d := by
      have : H.Adj c d := by simpa [hcd] using he'.2.2.1
      exact H.ne_of_adj this
    have hsym : s(mapA (nbrInU H U a), mapA (nbrInU H U b)) =
        s(nbrInU H U c, nbrInU H U d) := by
      have h1 : Sym2.map mapA (Sym2.map (nbrInU H U) e.1) = Sym2.map mapA p :=
        congrArg (Sym2.map mapA) he.2.2.2
      rw [hab, Sym2.map_mk, Sym2.map_mk] at h1
      have h2 := he'.2.2.2
      rw [hcd, Sym2.map_mk] at h2
      exact h1.trans h2.symm
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨{
        toFun := fun x => if x.1 = a then ⟨c, by simp [hcd]⟩ else ⟨d, by simp [hcd]⟩
        invFun := fun y => if y.1 = c then ⟨a, by simp [hab]⟩ else ⟨b, by simp [hab]⟩
        left_inv := fun ⟨x, hx⟩ => by
          rw [hab, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> simp [hne_ab, hne_cd, Ne.symm]
        right_inv := fun ⟨y, hy⟩ => by
          rw [hcd, Sym2.mem_iff] at hy
          rcases hy with rfl | rfl <;> simp [hne_ab, hne_cd, Ne.symm]
      }, fun ⟨x, hx⟩ => by
        rw [hab, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · simp [h1.symm]
        · simp [hne_ab.symm, h2.symm]⟩
    · refine ⟨{
        toFun := fun x => if x.1 = a then ⟨d, by simp [hcd]⟩ else ⟨c, by simp [hcd]⟩
        invFun := fun y => if y.1 = d then ⟨a, by simp [hab]⟩ else ⟨b, by simp [hab]⟩
        left_inv := fun ⟨x, hx⟩ => by
          rw [hab, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> simp [hne_ab, hne_cd, Ne.symm]
        right_inv := fun ⟨y, hy⟩ => by
          rw [hcd, Sym2.mem_iff] at hy
          rcases hy with rfl | rfl <;> simp [hne_ab, hne_cd, Ne.symm]
      }, fun ⟨x, hx⟩ => by
        rw [hab, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · simp [h1.symm]
        · simp [hne_ab.symm, h2.symm]⟩
  let pairEquiv := fun (p : Sym2 (Finset U)) (e : edgeSetOf p) => (hpair_map p e).choose
  have hpair_nbr : ∀ p e x, nbrInU H U (pairEquiv p e x).1 = mapA (nbrInU H U x.1) :=
    fun p e => (hpair_map p e).choose_spec
  have hpair_congr : ∀ {p₁ p₂ : Sym2 (Finset U)} {e₁ : edgeSetOf p₁} {e₂ : edgeSetOf p₂}
      {x₁ : {x : V // x ∈ e₁.1}} {x₂ : {x : V // x ∈ e₂.1}},
      p₁ = p₂ → e₁.1 = e₂.1 → x₁.1 = x₂.1 →
      (pairEquiv p₁ e₁ x₁).1 = (pairEquiv p₂ e₂ x₂).1 := by
    rintro p _ ⟨e, he₁⟩ ⟨_, he₂⟩ ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl rfl rfl; rfl
  have hedge_congr : ∀ {p₁ p₂ : Sym2 (Finset U)} {e₁ : edgeSetOf p₁} {e₂ : edgeSetOf p₂},
      p₁ = p₂ → e₁.1 = e₂.1 → (edgeBij p₁ e₁).1 = (edgeBij p₂ e₂).1 := by
    rintro p _ ⟨e, he₁⟩ ⟨_, he₂⟩ rfl rfl; rfl
  -- Helper extracting the unique mate when `v ∉ U` is non-isolated in `H - U`.
  have hmate_ex : ∀ (v : V), (¬∀ w : V, w ∉ U → ¬H.Adj v w) → ∃ w : V, w ∉ U ∧ H.Adj v w := by
    intro v h
    rcases not_forall.mp h with ⟨w, hw⟩
    exact ⟨w, not_imp.mp hw |>.1, not_not.mp (not_imp.mp hw |>.2)⟩
  let f : V → V := fun v =>
    if hvU : v ∈ U then (τ.1 ⟨v, hvU⟩).1
    else if hiso : ∀ w : V, w ∉ U → ¬H.Adj v w then
      (isoBij (nbrInU H U v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).1
    else
      let w := (hmate_ex v hiso).choose
      have hw_spec : w ∉ U ∧ H.Adj v w := (hmate_ex v hiso).choose_spec
      let e : Sym2 V := s(v, w)
      let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
      have he_mem : e ∈ edgeSetOf p := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw_spec.2, rfl⟩
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hvU
        · exact hw_spec.1
      (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1
  have hf_U : ∀ u : U, f u.1 = (τ.1 u).1 := fun u => by
    simp [f, u.2]
  have hf_iso_val : ∀ (v : V) (hvU : v ∉ U) (hiso : ∀ w : V, w ∉ U → ¬H.Adj v w),
      f v = (isoBij (nbrInU H U v)
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).1 := by
    intro v hvU hiso
    simp only [f, hvU, ↓reduceDIte, eq_true hiso]
  have hf_match_val : ∀ (v w : V) (hvU : v ∉ U) (hwU : w ∉ U) (hvw : H.Adj v w),
      let e : Sym2 V := s(v, w)
      let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
      ∀ (he_mem : e ∈ edgeSetOf p),
        f v = (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1 := by
    intro v w hvU hwU hvw e p he_mem
    have hiso : ¬(∀ x : V, x ∉ U → ¬H.Adj v x) := fun h => h w hwU hvw
    have hw_eq : (hmate_ex v hiso).choose = w :=
      (hmate_uniq v hvU ⟨w, hwU, hvw⟩).unique (hmate_ex v hiso).choose_spec ⟨hwU, hvw⟩
    simp only [f, hvU, ↓reduceDIte, hiso]
    exact hpair_congr (by rw [hw_eq]) (by dsimp only; rw [hw_eq]) rfl
  have hf_memU : ∀ v : V, f v ∈ U ↔ v ∈ U := by
    intro v
    by_cases hvU : v ∈ U
    · simp only [hvU, iff_true, hf_U ⟨v, hvU⟩]; exact (τ.1 ⟨v, hvU⟩).2
    · simp only [hvU, iff_false]
      by_cases hiso : ∀ w : V, w ∉ U → ¬H.Adj v w
      · rw [hf_iso_val v hvU hiso]
        exact (Finset.mem_filter.mp (isoBij (nbrInU H U v)
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).2).2.1
      · rcases hmate_ex v hiso with ⟨w, hwU, hvw⟩
        let e : Sym2 V := s(v, w)
        let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
        have he_mem : e ∈ edgeSetOf p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact hvU
          · exact hwU
        rw [hf_match_val v w hvU hwU hvw he_mem]
        have he' := Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2
        exact he'.2.1 _ (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).2
  have hf_iso : ∀ (v : V) (hvU : v ∉ U) (hiso : ∀ w : V, w ∉ U → ¬H.Adj v w),
      (∀ w : V, w ∉ U → ¬H.Adj (f v) w) ∧ nbrInU H U (f v) = mapA (nbrInU H U v) := by
    intro v hvU hiso
    rw [hf_iso_val v hvU hiso]
    have h := Finset.mem_filter.mp
      (isoBij (nbrInU H U v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).2
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hf_matched : ∀ (v w : V) (hvU : v ∉ U) (hwU : w ∉ U) (hvw : H.Adj v w),
      H.Adj (f v) (f w) ∧ nbrInU H U (f v) = mapA (nbrInU H U v) := by
    intro v w hvU hwU hvw
    let e : Sym2 V := s(v, w)
    let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
    have he_mem : e ∈ edgeSetOf p := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw, rfl⟩
      intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
      · exact hvU
      · exact hwU
    have hfv : f v = (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1 :=
      hf_match_val v w hvU hwU hvw he_mem
    have hfw : f w = (pairEquiv p ⟨e, he_mem⟩ ⟨w, Sym2.mem_mk_right v w⟩).1 := by
      have hsym_e : s(w, v) = e := Sym2.eq_swap
      have he_mem' : s(w, v) ∈ edgeSetOf (Sym2.map (nbrInU H U) s(w, v)) := by
        simpa [hsym_e] using he_mem
      rw [hf_match_val w v hwU hvU hvw.symm he_mem']
      exact hpair_congr (by rw [hsym_e]) hsym_e rfl
    have hne : (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1 ≠
        (pairEquiv p ⟨e, he_mem⟩ ⟨w, Sym2.mem_mk_right v w⟩).1 := by
      intro heq
      have := (pairEquiv p ⟨e, he_mem⟩).injective (Subtype.ext heq)
      exact H.ne_of_adj hvw (congrArg Subtype.val this)
    have he' := Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2
    have hadj : H.Adj (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1
        (pairEquiv p ⟨e, he_mem⟩ ⟨w, Sym2.mem_mk_right v w⟩).1 := by
      rcases sym2_exists_pair (edgeBij p ⟨e, he_mem⟩).1 with ⟨c, d, hcd⟩
      have hcd_adj : H.Adj c d := by simpa [hcd] using he'.2.2.1
      set x1 := (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1
      set x2 := (pairEquiv p ⟨e, he_mem⟩ ⟨w, Sym2.mem_mk_right v w⟩).1
      have h1 : x1 ∈ s(c, d) := hcd ▸ (pairEquiv p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).2
      have h2 : x2 ∈ s(c, d) := hcd ▸ (pairEquiv p ⟨e, he_mem⟩ ⟨w, Sym2.mem_mk_right v w⟩).2
      rw [Sym2.mem_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hcd_adj
      · rw [h1, h2]; exact hcd_adj.symm
      · exact absurd (h1.trans h2.symm) hne
    rw [hfv, hfw]
    exact ⟨hadj, hpair_nbr p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩⟩
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hEq
    by_cases h1U : v₁ ∈ U
    · have h2U : v₂ ∈ U := by rw [← hf_memU v₂, ← hEq, hf_memU]; exact h1U
      have h1 := hf_U ⟨v₁, h1U⟩; have h2 := hf_U ⟨v₂, h2U⟩
      rw [h1, h2] at hEq
      exact congrArg Subtype.val (τ.1.injective (Subtype.ext hEq))
    · have h2U : v₂ ∉ U := fun h => h1U ((hf_memU v₁).mp (hEq ▸ (hf_memU v₂).mpr h))
      by_cases hi1 : ∀ w : V, w ∉ U → ¬H.Adj v₁ w
      · have hi2 : ∀ w : V, w ∉ U → ¬H.Adj v₂ w := by
          by_contra hn2
          rcases hmate_ex v₂ hn2 with ⟨w₂, hw₂U, h2w⟩
          have hadj := (hf_matched v₂ w₂ h2U hw₂U h2w).1
          rw [← hEq] at hadj
          exact (hf_iso v₁ h1U hi1).1 (f w₂) ((hf_memU w₂).not.mpr hw₂U) hadj
        have hnbr : nbrInU H U v₁ = nbrInU H U v₂ := by
          apply hmapA_inj
          rw [← (hf_iso v₁ h1U hi1).2, ← (hf_iso v₂ h2U hi2).2, hEq]
        rw [hf_iso_val v₁ h1U hi1, hf_iso_val v₂ h2U hi2] at hEq
        have hsub : (⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1U, hi1, rfl⟩⟩ :
            isoSet (nbrInU H U v₁)) =
            ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2U, hi2, hnbr.symm⟩⟩ := by
          apply (isoBij (nbrInU H U v₁)).injective
          apply Subtype.ext
          rw [hEq]
          have hiso_congr : ∀ {A₁ A₂ : Finset U} {x₁ : isoSet A₁} {x₂ : isoSet A₂},
              A₁ = A₂ → x₁.1 = x₂.1 → (isoBij A₁ x₁).1 = (isoBij A₂ x₂).1 := by
            rintro A _ ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl rfl; rfl
          exact hiso_congr hnbr.symm rfl
        exact congrArg Subtype.val hsub
      · rcases hmate_ex v₁ hi1 with ⟨w₁, hw₁U, h1w⟩
        have hi2 : ¬(∀ w : V, w ∉ U → ¬H.Adj v₂ w) := by
          intro hi2
          have hadj := (hf_matched v₁ w₁ h1U hw₁U h1w).1
          rw [hEq] at hadj
          exact (hf_iso v₂ h2U hi2).1 (f w₁) ((hf_memU w₁).not.mpr hw₁U) hadj
        rcases hmate_ex v₂ hi2 with ⟨w₂, hw₂U, h2w⟩
        let e₁ : Sym2 V := s(v₁, w₁)
        let e₂ : Sym2 V := s(v₂, w₂)
        let p₁ := Sym2.map (nbrInU H U) e₁
        let p₂ := Sym2.map (nbrInU H U) e₂
        have he₁ : e₁ ∈ edgeSetOf p₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1w, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact h1U
          · exact hw₁U
        have he₂ : e₂ ∈ edgeSetOf p₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2w, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact h2U
          · exact hw₂U
        have hfv1 := hf_match_val v₁ w₁ h1U hw₁U h1w he₁
        have hfv2 := hf_match_val v₂ w₂ h2U hw₂U h2w he₂
        have he'_eq : (edgeBij p₁ ⟨e₁, he₁⟩).1 = (edgeBij p₂ ⟨e₂, he₂⟩).1 := by
          have h1m : f v₁ ∈ (edgeBij p₁ ⟨e₁, he₁⟩).1 := by
            rw [hfv1]; exact (pairEquiv p₁ ⟨e₁, he₁⟩ ⟨v₁, Sym2.mem_mk_left v₁ w₁⟩).2
          have h2m : f v₁ ∈ (edgeBij p₂ ⟨e₂, he₂⟩).1 := by
            rw [hEq, hfv2]; exact (pairEquiv p₂ ⟨e₂, he₂⟩ ⟨v₂, Sym2.mem_mk_left v₂ w₂⟩).2
          have h1f := Finset.mem_filter.mp (edgeBij p₁ ⟨e₁, he₁⟩).2
          have h2f := Finset.mem_filter.mp (edgeBij p₂ ⟨e₂, he₂⟩).2
          rcases Sym2.mem_iff_exists.mp h1m with ⟨y₁, hy₁⟩
          rcases Sym2.mem_iff_exists.mp h2m with ⟨y₂, hy₂⟩
          have hadj1 : H.Adj (f v₁) y₁ := by simpa [hy₁] using h1f.2.2.1
          have hadj2 : H.Adj (f v₁) y₂ := by simpa [hy₂] using h2f.2.2.1
          have hfv_nU : f v₁ ∉ U := (hf_memU v₁).not.mpr h1U
          have hy1_nU : y₁ ∉ U := h1f.2.1 y₁ (by simp [hy₁])
          have hy2_nU : y₂ ∉ U := h2f.2.1 y₂ (by simp [hy₂])
          have hy_eq : y₁ = y₂ :=
            congrArg Subtype.val (hU ⟨f v₁, hfv_nU⟩ ⟨y₁, hy1_nU⟩ ⟨y₂, hy2_nU⟩ hadj1 hadj2)
          rw [hy₁, hy₂, hy_eq]
        have hp_eq : p₁ = p₂ := by
          have h1f := (Finset.mem_filter.mp (edgeBij p₁ ⟨e₁, he₁⟩).2).2.2.2
          have h2f := (Finset.mem_filter.mp (edgeBij p₂ ⟨e₂, he₂⟩).2).2.2.2
          rw [he'_eq] at h1f
          have hsym := h1f.symm.trans h2f
          rcases sym2_exists_pair p₁ with ⟨a₁, b₁, hp₁⟩
          rcases sym2_exists_pair p₂ with ⟨a₂, b₂, hp₂⟩
          rw [hp₁, hp₂] at hsym ⊢
          simp only [Sym2.map_mk, Sym2.eq_iff] at hsym ⊢
          rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨hmapA_inj ha, hmapA_inj hb⟩
          · exact Or.inr ⟨hmapA_inj ha, hmapA_inj hb⟩
        have he_eq : e₁ = e₂ := by
          have h1 : (⟨e₁, he₁⟩ : edgeSetOf p₁) = ⟨e₂, hp_eq ▸ he₂⟩ := by
            apply (edgeBij p₁).injective
            apply Subtype.ext
            rw [he'_eq]
            exact hedge_congr hp_eq.symm rfl
          exact congrArg Subtype.val h1
        have hEq' : (pairEquiv p₁ ⟨e₁, he₁⟩ ⟨v₁, Sym2.mem_mk_left v₁ w₁⟩).1 =
            (pairEquiv p₁ ⟨e₁, he₁⟩
              ⟨v₂, by dsimp only; rw [he_eq]; exact Sym2.mem_mk_left v₂ w₂⟩).1 := by
          rw [← hfv1, hEq, hfv2]
          exact hpair_congr hp_eq.symm he_eq.symm rfl
        exact congrArg Subtype.val ((pairEquiv p₁ ⟨e₁, he₁⟩).injective (Subtype.ext hEq'))
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  have hf_hom : ∀ x y : V, H.Adj x y → H.Adj (f x) (f y) := by
    intro x y hxy
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · rw [hf_U ⟨x, hxU⟩, hf_U ⟨y, hyU⟩]
      exact (τ.1.map_rel_iff).mpr hxy
    · have hnbr : nbrInU H U (f y) = mapA (nbrInU H U y) := by
        by_cases hi : ∀ w : V, w ∉ U → ¬H.Adj y w
        · exact (hf_iso y hyU hi).2
        · rcases hmate_ex y hi with ⟨w, hw, hyw⟩
          exact (hf_matched y w hyU hw hyw).2
      have hmem : τ.1 ⟨x, hxU⟩ ∈ nbrInU H U (f y) := by
        rw [hnbr]
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, rfl⟩
      rw [hf_U ⟨x, hxU⟩]
      exact (Finset.mem_filter.mp hmem).2.symm
    · have hnbr : nbrInU H U (f x) = mapA (nbrInU H U x) := by
        by_cases hi : ∀ w : V, w ∉ U → ¬H.Adj x w
        · exact (hf_iso x hxU hi).2
        · rcases hmate_ex x hi with ⟨w, hw, hxw⟩
          exact (hf_matched x w hxU hw hxw).2
      have hmem : τ.1 ⟨y, hyU⟩ ∈ nbrInU H U (f x) := by
        rw [hnbr]
        exact Finset.mem_map.mpr ⟨⟨y, hyU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
      rw [hf_U ⟨y, hyU⟩]
      exact (Finset.mem_filter.mp hmem).2
    · exact (hf_matched x y hxU hyU hxy).1
  have hf_rel : ∀ x y : V, H.Adj (f x) (f y) ↔ H.Adj x y := by
    let eV : V ≃ V := Equiv.ofBijective f hf_bij
    have hsub : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2) ⊆
        (Finset.univ.filter fun p : V × V => H.Adj (f p.1) (f p.2)) := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hf_hom p.1 p.2 hp
    have hcard : (Finset.univ.filter fun p : V × V => H.Adj (f p.1) (f p.2)).card =
        (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card := by
      refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro a _ b _ h
        exact Prod.ext (hf_inj (congrArg Prod.fst h)) (hf_inj (congrArg Prod.snd h))
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(eV.symm q.1, eV.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h1 : f (eV.symm q.1) = q.1 := eV.apply_symm_apply q.1
          have h2 : f (eV.symm q.2) = q.2 := eV.apply_symm_apply q.2
          rwa [h1, h2]
        · exact Prod.ext (eV.apply_symm_apply q.1) (eV.apply_symm_apply q.2)
    have heqSet := Finset.eq_of_subset_of_card_le hsub hcard.le
    intro x y
    have hmem := Finset.ext_iff.mp heqSet (x, y)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem.symm
  refine ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := fun {a b} => hf_rel a b },
    fun u => hf_U u⟩

/-- **Exact Core-Extension Decomposition**: for any canonical splitting set `U = canonicalSplit B H`
and any finite set `reps` containing exactly one representative per `AutCore H U`-orbit of
`CoreEmb H U G`, `#Sub(H → G) = ∑ f ∈ reps, |ExtSub H U f G|`. -/
theorem subgraphCount_eq_sum_ext [Finite W] (B : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (G : SimpleGraph W)
    (reps : Finset (CoreEmb H (canonicalSplit B H) G))
    (hcover : ∀ f' : CoreEmb H (canonicalSplit B H) G,
      ∃ f ∈ reps, ∃ τ : AutCore H (canonicalSplit B H), f' = coreEmbAct f τ)
    (huniq : ∀ f₁ ∈ reps, ∀ f₂ ∈ reps,
      (∃ τ : AutCore H (canonicalSplit B H), f₂ = coreEmbAct f₁ τ) → f₁ = f₂) :
    subgraphCount H G = ∑ f ∈ reps, Nat.card (ExtSub H (canonicalSplit B H) f) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let U := canonicalSplit B H
  have hU_split : IsSplittingSet H (U : Set V) := canonicalSplit_isSplittingSet B H
  have restrictAut : ∀ σ : H ≃g H, ∃ τ : AutCore H U, ∀ u : U, (τ.1 u).1 = σ u.1 := by
    intro σ
    have hU_mem : ∀ v : V, σ v ∈ U ↔ v ∈ U := canonicalSplit_iso B σ
    let τIso : H.induce (U : Set V) ≃g H.induce (U : Set V) :=
      { toFun := fun u => ⟨σ u.1, (hU_mem u.1).mpr u.2⟩
        invFun := fun u => ⟨σ.symm u.1,
          (hU_mem (σ.symm u.1)).mp (by rw [σ.apply_symm_apply]; exact u.2)⟩
        left_inv := fun u => Subtype.ext (σ.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (σ.apply_symm_apply u.1)
        map_rel_iff' := fun {a b} => σ.map_rel_iff }
    have hnbr_σ : ∀ v : V, nbrInU H U (σ v) = (nbrInU H U v).map τIso.toEquiv.toEmbedding := by
      intro v
      ext u
      simp only [nbrInU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        refine ⟨τIso.symm u, ?_, τIso.apply_symm_apply u⟩
        have h' : H.Adj (σ v) (σ (τIso.symm u).1) := by
          simpa [τIso] using h
        exact σ.map_rel_iff.mp h'
      · rintro ⟨w, hw, rfl⟩
        exact σ.map_rel_iff.mpr hw
    have hc1 : ∀ A : Finset U,
        isolatedTypeCount H U (A.map τIso.toEquiv.toEmbedding) = isolatedTypeCount H U A := by
      intro A
      unfold isolatedTypeCount
      refine Finset.card_bij (fun v _ => σ.symm v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨fun hm => hv.1 (by
          have := (hU_mem (σ.symm v)).mpr hm; rwa [σ.apply_symm_apply] at this), ?_, ?_⟩
        · intro w hw hadj
          exact hv.2.1 (σ w) ((hU_mem w).not.mpr hw) (by simpa using σ.map_rel_iff.mpr hadj)
        · have hmap := hnbr_σ (σ.symm v)
          rw [σ.apply_symm_apply, hv.2.2] at hmap
          ext u
          have hmem := Finset.ext_iff.mp hmap (τIso u)
          simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk] at hmem
          constructor
          · intro hu
            rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
            exact τIso.injective hEq ▸ hu'
          · intro hu
            rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
            exact τIso.injective hEq ▸ hu'
      · intro a _ b _ h; exact σ.symm.injective h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU_mem v).not.mpr hv.1,
          fun w hw hadj => hv.2.1 (σ.symm w)
            (fun hm => hw (by
              have := (hU_mem (σ.symm w)).mpr hm; rwa [σ.apply_symm_apply] at this))
            (by simpa using σ.symm.map_rel_iff.mpr hadj),
          by rw [hnbr_σ, hv.2.2]⟩, σ.symm_apply_apply v⟩
    have hc2 : ∀ p : Sym2 (Finset U),
        matchingTypeCount H U (Sym2.map (fun A => A.map τIso.toEquiv.toEmbedding) p) =
          matchingTypeCount H U p := by
      intro p
      unfold matchingTypeCount
      refine Finset.card_bij (fun e _ => Sym2.map σ.symm e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rcases sym2_exists_pair e with ⟨a, b, rfl⟩
        simp only [Sym2.map_mk] at he ⊢
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact fun hm => he.1 a (Sym2.mem_mk_left _ _)
              (by have := (hU_mem (σ.symm a)).mpr hm; rwa [σ.apply_symm_apply] at this)
          · exact fun hm => he.1 b (Sym2.mem_mk_right _ _)
              (by have := (hU_mem (σ.symm b)).mpr hm; rwa [σ.apply_symm_apply] at this)
        · exact σ.symm.map_rel_iff.mpr he.2.1
        · have h1 := he.2.2
          rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, hnbr_σ, hnbr_σ] at h1
          have h2 : Sym2.map (fun A => A.map τIso.toEquiv.toEmbedding)
              s(nbrInU H U (σ.symm a), nbrInU H U (σ.symm b)) =
              Sym2.map (fun A => A.map τIso.toEquiv.toEmbedding) p := by
            simpa [Sym2.map_mk] using h1
          have hmap_inj : Function.Injective (fun A : Finset U => A.map τIso.toEquiv.toEmbedding) :=
            fun A₁ A₂ h => by
              ext u
              have hmem := Finset.ext_iff.mp h (τIso u)
              simp only [Finset.mem_map, RelIso.coe_fn_toEquiv,
                Function.Embedding.coeFn_mk] at hmem
              exact ⟨fun hu => by
                  rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
                  exact τIso.injective hEq ▸ hu',
                fun hu => by
                  rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨u', hu', hEq⟩
                  exact τIso.injective hEq ▸ hu'⟩
          rcases sym2_exists_pair p with ⟨A₁, A₂, rfl⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at h2 ⊢
          rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨hmap_inj ha, hmap_inj hb⟩
          · exact Or.inr ⟨hmap_inj ha, hmap_inj hb⟩
      · intro e₁ _ e₂ _ h
        have := congrArg (Sym2.map σ) h
        simpa [Sym2.map_map, Function.comp_def] using this
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases sym2_exists_pair e with ⟨a, b, rfl⟩
        refine ⟨s(σ a, σ b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro x hx; rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact (hU_mem a).not.mpr (he.1 a (Sym2.mem_mk_left _ _))
          · exact (hU_mem b).not.mpr (he.1 b (Sym2.mem_mk_right _ _))
        · exact σ.map_rel_iff.mpr he.2.1
        · rw [Sym2.map_mk, hnbr_σ, hnbr_σ, ← Sym2.map_mk, ← he.2.2]
          simp [Sym2.map_mk]
        · simp [Sym2.map_mk]
    exact ⟨⟨τIso, hc1, hc2⟩, fun _ => rfl⟩
  have hmem_unique : ∀ S : G.Subgraph, Nonempty (S.coe ≃g H) →
      ∃! f : reps, S ∈ ExtSub H U f.1 := by
    rintro S ⟨ψ⟩
    let φ : H ≃g S.coe := ψ.symm
    let f' : CoreEmb H U G :=
      ⟨{ toFun := fun u => (φ u.1).1
         map_rel' := fun {a b} hab => S.adj_sub ((φ.map_rel_iff).mpr hab) },
       fun a b h => Subtype.ext (φ.injective (Subtype.ext h))⟩
    obtain ⟨f, hf_mem, τ, hf'_eq⟩ := hcover f'
    obtain ⟨σ, hσ⟩ := exists_iso_extending_autCore hU_split τ
    refine ⟨⟨f, hf_mem⟩, ⟨σ.symm.trans φ, fun u => ?_⟩, fun ⟨f₂, hf₂_mem⟩ ⟨φ₂, hφ₂⟩ => ?_⟩
    · have h1 : σ (τ.1.symm u).1 = u.1 := by rw [hσ]; simp
      have h2 : σ.symm u.1 = (τ.1.symm u).1 := by
        apply σ.injective; rw [σ.apply_symm_apply, h1]
      change (φ (σ.symm u.1)).1 = f.1 u
      rw [h2]
      have hf'a := congrArg (fun g : CoreEmb H U G => g.1 (τ.1.symm u)) hf'_eq
      simpa [f', coreEmbAct] using hf'a
    · apply Subtype.ext
      let φ₁ : H ≃g S.coe := σ.symm.trans φ
      have hφ₁ : ∀ u : U, (φ₁ u.1).1 = f.1 u := fun u => by
        have h1 : σ (τ.1.symm u).1 = u.1 := by rw [hσ]; simp
        have h2 : σ.symm u.1 = (τ.1.symm u).1 := by
          apply σ.injective; rw [σ.apply_symm_apply, h1]
        change (φ (σ.symm u.1)).1 = f.1 u
        rw [h2]
        have hf'a := congrArg (fun g : CoreEmb H U G => g.1 (τ.1.symm u)) hf'_eq
        simpa [f', coreEmbAct] using hf'a
      obtain ⟨τ', hτ'⟩ := restrictAut (φ₂.trans φ₁.symm)
      have heq₂ : f₂ = coreEmbAct f τ' := by
        apply Subtype.ext; ext u
        change f₂.1 u = f.1 (τ'.1 u)
        rw [← hφ₂ u, ← hφ₁ (τ'.1 u), hτ' u]
        simp
      exact (huniq f hf_mem f₂ hf₂_mem ⟨τ', heq₂⟩).symm
  let eBij : {S : G.Subgraph // Nonempty (S.coe ≃g H)} ≃ Σ f : reps, ExtSub H U f.1 :=
    { toFun := fun ⟨S, hS⟩ => ⟨(hmem_unique S hS).choose, ⟨S, (hmem_unique S hS).choose_spec.1⟩⟩
      invFun := fun ⟨_, ⟨S, hS⟩⟩ => ⟨S, ⟨hS.choose.symm⟩⟩
      left_inv := fun ⟨S, hS⟩ => Subtype.ext rfl
      right_inv := fun ⟨f, ⟨S, hS⟩⟩ => by
        have hne : Nonempty (S.coe ≃g H) := ⟨hS.choose.symm⟩
        have hf_eq : (hmem_unique S hne).choose = f :=
          ((hmem_unique S hne).choose_spec.2 f hS).symm
        cases hf_eq
        rfl }
  have hfin : ∀ f : reps, Finite (ExtSub H U f.1) := fun _ => Subtype.finite
  simp only [subgraphCount_def]
  rw [Nat.card_congr eBij, Nat.card_sigma]
  exact Finset.sum_coe_sort reps (fun f => Nat.card (ExtSub H U f))

end CoreDecomposition

end Papers.arxiv_2301_01696
