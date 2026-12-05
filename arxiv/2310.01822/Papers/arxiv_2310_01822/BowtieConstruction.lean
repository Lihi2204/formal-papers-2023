module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Bowtie Construction and Matched-Triples Theorem

Formalization of the extremal bowtie lower-bound construction and the matched-triples Turán theorem
for Conlon, Piga, and Schülke's *Simplicial Turán problems* (`arXiv:2310.01822`), under standard
Lean axioms.

## Main declarations

- `extremalBowtieComplex`, `bowtieComplex_not_embeds_extremalBowtieComplex`,
  `edgeCount_extremalBowtieComplex`, `edgeCount_extremalBowtieComplex_real`,
  `edgeCount_extremalBowtieComplex_empty_V1_counterexample`, `extremalBowtie_opt_ineq`,
  `extremalBowtie_opt_value`, `extremalBowtie_lower_bound`.
- `star3Graph`, `star3Complex`, `matchedTriplesComplex_not_embeds_star3Complex`,
  `edgeCount_star3Complex`, `theorem_match`.

## Source correspondence

`main.tex`:
- Section 1, Example: `extremalBowtieComplex`,
  `bowtieComplex_not_embeds_extremalBowtieComplex`, `edgeCount_extremalBowtieComplex`,
  `edgeCount_extremalBowtieComplex_real`,
  `edgeCount_extremalBowtieComplex_empty_V1_counterexample`, `extremalBowtie_opt_ineq`,
  `extremalBowtie_opt_value`, `extremalBowtie_lower_bound`.
- Section 1 & Section 3: `star3Graph`,
  `star3Complex`, `matchedTriplesComplex_not_embeds_star3Complex`, `edgeCount_star3Complex`,
  `theorem_match`.

## Formalization Notes

- Example 1.3 (`main.tex:573–582` in `arXiv:2310.01822`): when `V₁ = ∅` (e.g. `n = 6`,
  `V₂ = Fin 6`, and a perfect `2`-uniform matching `M` on `V₂`), the generator family `E'` is empty
  so `|E| = 0 ≠ 10` (`edgeCount_extremalBowtieComplex_empty_V1_counterexample`). Requiring
  `V₁.Nonempty` (with `2 ≤ Fintype.card V`, satisfied by `n ≡ 6 (mod 8)`) makes the face-count
  formula exact (`edgeCount_extremalBowtieComplex`, `edgeCount_extremalBowtieComplex_real`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_01822

/-! ### 1. Extremal Bowtie Construction -/

section ExtremalBowtie

/-- The generator family `E' = \{abc : ab \in M,\ c \in V_1\} \cup V_1^{(2)}`. -/
def extremalBowtieGenerators {V : Type*} [DecidableEq V]
    (V₁ : Finset V) (M : Finset (Finset V)) : Finset (Finset V) :=
  ((M ×ˢ V₁).image (fun p ↦ insert p.2 p.1)) ∪ V₁.powersetCard 2

lemma extremalBowtieGenerators_def {V : Type*} [DecidableEq V]
    (V₁ : Finset V) (M : Finset (Finset V)) :
    extremalBowtieGenerators V₁ M =
      ((M ×ˢ V₁).image (fun p ↦ insert p.2 p.1)) ∪ V₁.powersetCard 2 := rfl

/-- The extremal bowtie-free simplicial complex built from a vertex class `V₁` and a `2`-uniform
matching `M` on the complement `V₂`. -/
def extremalBowtieComplex {V : Type*} [DecidableEq V]
    (V₁ : Finset V) (M : Finset (Finset V)) : SimplicialComplex V :=
  SimplicialComplex.ofGenerators (extremalBowtieGenerators V₁ M)

lemma extremalBowtieComplex_def {V : Type*} [DecidableEq V]
    (V₁ : Finset V) (M : Finset (Finset V)) :
    extremalBowtieComplex V₁ M =
      SimplicialComplex.ofGenerators (extremalBowtieGenerators V₁ M) := rfl

@[simp, grind =]
lemma mem_extremalBowtieComplex_faces_iff {V : Type*} [DecidableEq V]
    {V₁ : Finset V} {M : Finset (Finset V)} {s : Finset V} :
    s ∈ (extremalBowtieComplex V₁ M).faces ↔
      (∃ e ∈ M, ∃ c ∈ V₁, s ⊆ insert c e) ∨ (∃ t ∈ V₁.powersetCard 2, s ⊆ t) := by
  simp only [extremalBowtieComplex_def, SimplicialComplex.mem_ofGenerators_iff,
    extremalBowtieGenerators_def, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨g, ⟨e, c, ⟨he, hc⟩, rfl⟩ | hg, hs⟩
    · exact Or.inl ⟨e, he, c, hc, hs⟩
    · exact Or.inr ⟨g, hg, hs⟩
  · rintro (⟨e, he, c, hc, hs⟩ | ⟨t, ht, hs⟩)
    · exact ⟨insert c e, Or.inl ⟨e, c, ⟨he, hc⟩, rfl⟩, hs⟩
    · exact ⟨t, Or.inr ht, hs⟩

private lemma card_insert_of_mem_matching {V : Type*} [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)} (hdisj : Disjoint V₁ V₂)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2) {e : Finset V} (he : e ∈ M) {c : V} (hc : c ∈ V₁) :
    #(insert c e) = 3 := by
  have hcne : c ∉ e := fun hce ↦
    Finset.disjoint_left.mp hdisj hc ((hMsub e he).1 hce)
  rw [Finset.card_insert_of_notMem hcne, (hMsub e he).2]

private lemma card_le_three_of_mem_extremalBowtieComplex {V : Type*} [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)} (hdisj : Disjoint V₁ V₂)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2) {s : Finset V}
    (hs : s ∈ (extremalBowtieComplex V₁ M).faces) : #s ≤ 3 := by
  rcases mem_extremalBowtieComplex_faces_iff.mp hs with
    ⟨e, he, c, hc, hsub⟩ | ⟨t, ht, hsub⟩
  · exact (Finset.card_le_card hsub).trans_eq (card_insert_of_mem_matching hdisj hMsub he hc)
  · exact (Finset.card_le_card hsub).trans (by rw [(Finset.mem_powersetCard.mp ht).2]; decide)

private lemma eq_insert_of_mem_extremalBowtieComplex_card_three {V : Type*} [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)} (hdisj : Disjoint V₁ V₂)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2) {s : Finset V}
    (hs : s ∈ (extremalBowtieComplex V₁ M).faces) (hcard : #s = 3) :
    ∃ e ∈ M, ∃ c ∈ V₁, s = insert c e := by
  rcases mem_extremalBowtieComplex_faces_iff.mp hs with
    ⟨e, he, c, hc, hsub⟩ | ⟨t, ht, hsub⟩
  · refine ⟨e, he, c, hc, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [card_insert_of_mem_matching hdisj hMsub he hc, hcard]
  · have hle := (Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp ht).2
    omega

private lemma mem_matching_of_mem_extremalBowtieComplex_subset {V : Type*} [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)} (hdisj : Disjoint V₁ V₂)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2) {s : Finset V}
    (hs : s ∈ (extremalBowtieComplex V₁ M).faces) (hsV₂ : s ⊆ V₂) (hcard : #s = 2) :
    s ∈ M := by
  rcases mem_extremalBowtieComplex_faces_iff.mp hs with
    ⟨e, he, c, hc, hsub⟩ | ⟨t, ht, hsub⟩
  · have hcns : c ∉ s := fun hcs ↦ Finset.disjoint_left.mp hdisj hc (hsV₂ hcs)
    have hse : s ⊆ e := fun x hx ↦
      (Finset.mem_insert.mp (hsub hx)).resolve_left (fun hxc ↦ hcns (hxc ▸ hx))
    rwa [Finset.eq_of_subset_of_card_le hse (by rw [(hMsub e he).2, hcard])]
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #s)
    exact False.elim (Finset.disjoint_left.mp hdisj
      ((Finset.mem_powersetCard.mp ht).1 (hsub hx)) (hsV₂ hx))

/-- The simplicial complex `extremalBowtieComplex V₁ M` is `bowtieComplex`-free whenever `V₁` and
`V₂` are disjoint and `M` is a `2`-uniform matching on `V₂`. -/
theorem bowtieComplex_not_embeds_extremalBowtieComplex {V : Type*} [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)} (hdisj : Disjoint V₁ V₂)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    ¬ bowtieComplex.Embeds (extremalBowtieComplex V₁ M) := by
  rw [embeds_bowtieComplex_iff]
  rintro ⟨f, hinj, h23, h012, h034⟩
  have hcard3 : ∀ {a b c : Fin 5}, a ≠ b → a ≠ c → b ≠ c →
      #({f a, f b, f c} : Finset V) = 3 := fun hab hac hbc ↦ by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (hinj.ne hbc)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact absurd (hinj h) (by assumption)
  rcases eq_insert_of_mem_extremalBowtieComplex_card_three hdisj hMsub h012
    (hcard3 (by decide) (by decide) (by decide)) with ⟨e₁, he₁, c₁, hc₁, hEq₁⟩
  rcases eq_insert_of_mem_extremalBowtieComplex_card_three hdisj hMsub h034
    (hcard3 (by decide) (by decide) (by decide)) with ⟨e₂, he₂, c₂, hc₂, hEq₂⟩
  by_cases hf0 : f 0 ∈ V₁
  · have hcenter : ∀ {e c} {a b : Fin 5}, e ∈ M → c ∈ V₁ → 0 ≠ a → 0 ≠ b →
        ({f 0, f a, f b} : Finset V) = insert c e → e = {f a, f b} := by
      intro e c a b he hc h0a h0b hEq
      have hfc : f 0 = c := (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self _ _)).resolve_right
        fun h ↦ Finset.disjoint_left.mp hdisj hf0 ((hMsub e he).1 h)
      have hcne : c ∉ e := fun h ↦ Finset.disjoint_left.mp hdisj hc ((hMsub e he).1 h)
      have hf0n : f 0 ∉ ({f a, f b} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> exact absurd (hinj h) (by assumption)
      have h := congrArg (Finset.erase · (f 0)) hEq
      rw [Finset.erase_insert hf0n, hfc, Finset.erase_insert hcne] at h
      exact h.symm
    have he₁eq := hcenter he₁ hc₁ (by decide) (by decide) hEq₁
    have he₂eq := hcenter he₂ hc₂ (by decide) (by decide) hEq₂
    have hsV₂ : ({f 2, f 3} : Finset V) ⊆ V₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hMsub e₁ he₁).1 (he₁eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [Finset.mem_singleton.mp hx]
        exact (hMsub e₂ he₂).1 (he₂eq ▸ Finset.mem_insert_self _ _)
    have h23M : ({f 2, f 3} : Finset V) ∈ M :=
      mem_matching_of_mem_extremalBowtieComplex_subset hdisj hMsub h23 hsV₂
        (Finset.card_pair (hinj.ne (by decide)))
    have hne : ({f 2, f 3} : Finset V) ≠ e₁ := by
      intro h; rw [he₁eq] at h
      have hf3mem : f 3 ∈ ({f 1, f 2} : Finset V) := h ▸ by simp
      rcases Finset.mem_insert.mp hf3mem with h1 | h2
      · exact absurd (hinj h1) (by decide)
      · exact absurd (hinj (Finset.mem_singleton.mp h2)) (by decide)
    exact Finset.disjoint_left.mp (hMdisj _ h23M _ he₁ hne)
      (Finset.mem_insert_self _ _)
      (he₁eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · have hf0e₁ : f 0 ∈ e₁ := (Finset.mem_insert.mp (hEq₁ ▸ Finset.mem_insert_self _ _)).resolve_left
      (fun h ↦ hf0 (h ▸ hc₁))
    have hf0e₂ : f 0 ∈ e₂ := (Finset.mem_insert.mp (hEq₂ ▸ Finset.mem_insert_self _ _)).resolve_left
      (fun h ↦ hf0 (h ▸ hc₂))
    have he₁₂ : e₁ = e₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hMdisj e₁ he₁ e₂ he₂ hne) hf0e₁ hf0e₂
    obtain ⟨y, hy₁, hyne⟩ :=
      Finset.exists_mem_ne (by rw [(hMsub e₁ he₁).2]; decide : 1 < #e₁) (f 0)
    have hy012 : y ∈ ({f 0, f 1, f 2} : Finset V) := by
      rw [hEq₁]; exact Finset.mem_insert_of_mem hy₁
    have hy034 : y ∈ ({f 0, f 3, f 4} : Finset V) := by
      rw [hEq₂]; exact Finset.mem_insert_of_mem (he₁₂ ▸ hy₁)
    rcases Finset.mem_insert.mp hy012 with h0 | hy12
    · exact hyne h0
    · rcases Finset.mem_insert.mp hy034 with h0 | hy34
      · exact hyne h0
      · rcases Finset.mem_insert.mp hy12 with h1 | h2 <;>
          rcases Finset.mem_insert.mp hy34 with h3 | h4
        · exact absurd (hinj (h1.symm.trans h3)) (by decide)
        · exact absurd (hinj (h1.symm.trans (Finset.mem_singleton.mp h4))) (by decide)
        · exact absurd (hinj ((Finset.mem_singleton.mp h2).symm.trans h3)) (by decide)
        · exact absurd (hinj ((Finset.mem_singleton.mp h2).symm.trans (Finset.mem_singleton.mp h4)))
            (by decide)

private lemma card_biUnion_matching_eq {V : Type*}
    {V₂ : Finset V} {M : Finset (Finset V)} (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMcov : ∀ v ∈ V₂, ∃ e ∈ M, v ∈ e) : 2 * #M = #V₂ := by
  classical
  have hbi : M.biUnion (fun e ↦ e) = V₂ := by
    ext v; simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨e, he, hve⟩ ↦ (hMsub e he).1 hve, hMcov v⟩
  rw [← hbi, Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne ↦ hMdisj e₁ he₁ e₂ he₂ hne)]
  rw [Finset.sum_congr rfl (fun e he ↦ (hMsub e he).2), Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact face count of `extremalBowtieComplex V₁ M` when `2 ≤ Fintype.card V`, `V₁` is nonempty,
and `M` is a perfect matching on `V₂`. -/
theorem edgeCount_extremalBowtieComplex {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)}
    (hcard : 2 ≤ Fintype.card V)
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2)
    (hMcov : ∀ v ∈ V₂, ∃ e ∈ M, v ∈ e) (hV₁ne : V₁.Nonempty) :
    (extremalBowtieComplex V₁ M).edgeCount =
      #M * #V₁ + #V₂ * #V₁ + (#V₁).choose 2 + #M + Fintype.card V + 1 := by
  let H := extremalBowtieComplex V₁ M
  have hsum4 : H.edgeCount =
      H.layerCount 0 + H.layerCount 1 + H.layerCount 2 + H.layerCount 3 := by
    classical
    have hfib := Finset.sum_card_fiberwise_eq_card_filter H.faces (Finset.range 4) Finset.card
    rw [Finset.filter_eq_self.mpr fun s hs ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (card_le_three_of_mem_extremalBowtieComplex hdisj hMsub hs))] at hfib
    rw [SimplicialComplex.edgeCount_def, ← hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      SimplicialComplex.layerCount_def]
  have hsing : ∀ v : V, ({v} : Finset V) ∈ H.faces := fun v ↦ by
    rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · have hV₂0 : V₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        let ⟨_, he, _⟩ := hMcov x hx; Finset.notMem_empty _ he
      have hV₁u : V₁ = Finset.univ := by simpa [hV₂0] using huniv
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne
        (by rw [hV₁u, Finset.card_univ]; omega : 1 < #V₁) v
      exact mem_extremalBowtieComplex_faces_iff.mpr
        (Or.inr ⟨{v, w}, Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hV₁u ▸ Finset.mem_univ v,
            Finset.singleton_subset_iff.mpr hw⟩, Finset.card_pair hwv.symm⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {w})⟩)
    · rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ v) with hv₁ | hv₂
      · exact mem_extremalBowtieComplex_faces_iff.mpr
          (Or.inl ⟨e₀, he₀, v, hv₁, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩)
      · obtain ⟨e, he, hve⟩ := hMcov v hv₂
        obtain ⟨c, hc⟩ := hV₁ne
        exact mem_extremalBowtieComplex_faces_iff.mpr
          (Or.inl ⟨e, he, c, hc, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hve)⟩)
  have h0 : H.layerCount 0 = 1 := by
    rw [SimplicialComplex.layerCount_def]
    obtain ⟨c, hc⟩ := hV₁ne
    have hempty : ∅ ∈ H.faces := H.subset_mem (Finset.empty_subset _) (hsing c)
    rw [show H.faces.filter (fun s ↦ #s = 0) = {∅} by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hcs⟩ ↦ Finset.card_eq_zero.mp hcs, fun hs ↦ hs ▸ ⟨hempty, rfl⟩⟩,
      Finset.card_singleton]
  have h1 : H.layerCount 1 = Fintype.card V := by
    rw [SimplicialComplex.layerCount_def, ← Finset.card_univ]
    refine (Finset.card_bij (fun v _ ↦ ({v} : Finset V)) ?_ ?_ ?_).symm
    · exact fun v _ ↦ Finset.mem_filter.mpr ⟨hsing v, Finset.card_singleton v⟩
    · intro v₁ _ v₂ _ hEq; exact Finset.singleton_injective hEq
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
      exact ⟨v, Finset.mem_univ v, rfl⟩
  have h2 : H.layerCount 2 = #V₂ * #V₁ + (#V₁).choose 2 + #M := by
    let A := V₁.powersetCard 2
    let B := (V₁ ×ˢ V₂).image (fun p : V × V ↦ ({p.1, p.2} : Finset V))
    have hfilt : H.faces.filter (fun s ↦ #s = 2) = A ∪ B ∪ M := by
      ext s; simp only [Finset.mem_filter, Finset.mem_union, A, B, Finset.mem_powersetCard,
        Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hsH, hcard⟩
        rcases mem_extremalBowtieComplex_faces_iff.mp hsH with
          ⟨e, he, c, hc, hsub⟩ | ⟨t, ht, hsub⟩
        · by_cases hcs : c ∈ s
          · have hsne : #(s.erase c) = 1 := by rw [Finset.card_erase_of_mem hcs, hcard]
            rcases Finset.card_eq_one.mp hsne with ⟨v, hv⟩
            have hve : v ∈ e := by
              have hvs : v ∈ s := Finset.mem_of_mem_erase (hv ▸ Finset.mem_singleton_self v)
              have hvc : v ≠ c := Finset.ne_of_mem_erase (hv ▸ Finset.mem_singleton_self v)
              exact (Finset.mem_insert.mp (hsub hvs)).resolve_left hvc
            refine Or.inl (Or.inr ⟨c, v, ⟨hc, (hMsub e he).1 hve⟩, ?_⟩)
            rw [← Finset.insert_erase hcs, hv]
          · have hse : s ⊆ e := fun x hx ↦
              (Finset.mem_insert.mp (hsub hx)).resolve_left (fun hxc ↦ hcs (hxc ▸ hx))
            exact Or.inr ((Finset.eq_of_subset_of_card_le hse
              (by rw [(hMsub e he).2, hcard])).symm ▸ he)
        · have hst := Finset.eq_of_subset_of_card_le hsub
            (by rw [(Finset.mem_powersetCard.mp ht).2, hcard])
          exact Or.inl (Or.inl (hst ▸ Finset.mem_powersetCard.mp ht))
      · rintro ((⟨hsV₁, hcard⟩ | ⟨c, v, ⟨hc, hv⟩, rfl⟩) | hsM)
        · exact ⟨mem_extremalBowtieComplex_faces_iff.mpr
            (Or.inr ⟨s, Finset.mem_powersetCard.mpr ⟨hsV₁, hcard⟩, Subset.rfl⟩), hcard⟩
        · obtain ⟨e, he, hve⟩ := hMcov v hv
          have hcv : c ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hc (h ▸ hv)
          refine ⟨mem_extremalBowtieComplex_faces_iff.mpr (Or.inl ⟨e, he, c, hc, ?_⟩),
            Finset.card_pair hcv⟩
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_self _ _, Finset.singleton_subset_iff.mpr
              (Finset.mem_insert_of_mem hve)⟩
        · obtain ⟨c, hc⟩ := hV₁ne
          exact ⟨mem_extremalBowtieComplex_faces_iff.mpr
            (Or.inl ⟨s, hsM, c, hc, Finset.subset_insert c s⟩), (hMsub s hsM).2⟩
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦ by
      rcases Finset.mem_image.mp hsB with ⟨⟨c, v⟩, hp, rfl⟩
      exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_powersetCard.mp hsA).1 (by simp)) (Finset.mem_product.mp hp).2
    have hAM : Disjoint A M := Finset.disjoint_left.mpr fun s hsA hsM ↦ by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hsA).2]; decide)
      exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_powersetCard.mp hsA).1 hx) ((hMsub s hsM).1 hx)
    have hBM : Disjoint B M := Finset.disjoint_left.mpr fun s hsB hsM ↦ by
      rcases Finset.mem_image.mp hsB with ⟨⟨c, v⟩, hp, rfl⟩
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_product.mp hp).1 ((hMsub _ hsM).1 (by simp))
    have hBinj : Set.InjOn (fun p : V × V ↦ ({p.1, p.2} : Finset V))
        (V₁ ×ˢ V₂ : Finset (V × V)) := by
      rintro ⟨c₁, v₁⟩ h₁ ⟨c₂, v₂⟩ h₂ hEq
      dsimp only at hEq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨hc₁, hv₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨hc₂, hv₂⟩
      have hcmem : c₁ ∈ ({c₂, v₂} : Finset V) := hEq ▸ Finset.mem_insert_self _ _
      have hc12 : c₁ = c₂ := (Finset.mem_insert.mp hcmem).resolve_right fun h ↦
        Finset.disjoint_left.mp hdisj hc₁ ((Finset.mem_singleton.mp h) ▸ hv₂)
      have hvmem : v₁ ∈ ({c₂, v₂} : Finset V) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hv12 : v₁ = v₂ := Finset.mem_singleton.mp ((Finset.mem_insert.mp hvmem).resolve_left
        fun h ↦ Finset.disjoint_left.mp hdisj hc₂ (h ▸ hv₁))
      exact Prod.ext hc12 hv12
    rw [SimplicialComplex.layerCount_def, hfilt,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAM, hBM⟩),
      Finset.card_union_of_disjoint hAB, Finset.card_powersetCard,
      Finset.card_image_of_injOn hBinj, Finset.card_product]
    ring
  have h3 : H.layerCount 3 = #M * #V₁ := by
    let C := (M ×ˢ V₁).image (fun p : Finset V × V ↦ insert p.2 p.1)
    have hfilt : H.faces.filter (fun s ↦ #s = 3) = C := by
      ext s; simp only [Finset.mem_filter, C, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hsH, hcard⟩
        rcases eq_insert_of_mem_extremalBowtieComplex_card_three hdisj hMsub hsH hcard with
          ⟨e, he, c, hc, rfl⟩
        exact ⟨e, c, ⟨he, hc⟩, rfl⟩
      · rintro ⟨e, c, ⟨he, hc⟩, rfl⟩
        exact ⟨mem_extremalBowtieComplex_faces_iff.mpr (Or.inl ⟨e, he, c, hc, Subset.rfl⟩),
          card_insert_of_mem_matching hdisj hMsub he hc⟩
    have hCinj : Set.InjOn (fun p : Finset V × V ↦ insert p.2 p.1)
        (M ×ˢ V₁ : Finset (Finset V × V)) := by
      rintro ⟨e₁, c₁⟩ h₁ ⟨e₂, c₂⟩ h₂ hEq
      dsimp only at hEq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨he₁, hc₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨he₂, hc₂⟩
      have hc12 : c₁ = c₂ := (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self _ _)).resolve_right
        fun h ↦ Finset.disjoint_left.mp hdisj hc₁ ((hMsub e₂ he₂).1 h)
      have hcne₁ : c₁ ∉ e₁ := fun h ↦ Finset.disjoint_left.mp hdisj hc₁ ((hMsub e₁ he₁).1 h)
      have hcne₂ : c₂ ∉ e₂ := fun h ↦ Finset.disjoint_left.mp hdisj hc₂ ((hMsub e₂ he₂).1 h)
      have he12 : e₁ = e₂ := by
        have h := congrArg (Finset.erase · c₁) hEq
        rw [Finset.erase_insert hcne₁, hc12, Finset.erase_insert hcne₂] at h
        exact h
      exact Prod.ext he12 hc12
    rw [SimplicialComplex.layerCount_def, hfilt, Finset.card_image_of_injOn hCinj,
      Finset.card_product]
  rw [hsum4, h0, h1, h2, h3]
  omega

/-- Real-valued form of the face count of `extremalBowtieComplex V₁ M` when `2 ≤ Fintype.card V`
and `V₁` is nonempty. -/
theorem edgeCount_extremalBowtieComplex_real {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {M : Finset (Finset V)}
    (hcard : 2 ≤ Fintype.card V)
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMcov : ∀ v ∈ V₂, ∃ e ∈ M, v ∈ e) (hV₁ne : V₁.Nonempty) :
    ((extremalBowtieComplex V₁ M).edgeCount : ℝ) =
      (((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2) * (#V₁ : ℝ) +
        ((Fintype.card V : ℝ) - (#V₁ : ℝ)) * (#V₁ : ℝ) +
        (((#V₁).choose 2 : ℕ) : ℝ) +
        ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 + (Fintype.card V : ℝ) + 1 := by
  have hnat := edgeCount_extremalBowtieComplex hcard hdisj huniv hMsub hMcov hV₁ne
  have hV₂ : #V₁ + #V₂ = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hM2 : 2 * #M = #V₂ := card_biUnion_matching_eq hMsub hMdisj hMcov
  have hnatR : ((extremalBowtieComplex V₁ M).edgeCount : ℝ) =
      (#M : ℝ) * (#V₁ : ℝ) + (#V₂ : ℝ) * (#V₁ : ℝ) + (((#V₁).choose 2 : ℕ) : ℝ) +
        (#M : ℝ) + (Fintype.card V : ℝ) + 1 := by
    exact_mod_cast hnat
  have hV₂R : (#V₂ : ℝ) = (Fintype.card V : ℝ) - (#V₁ : ℝ) := by
    have : (#V₁ : ℝ) + (#V₂ : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hV₂
    linarith
  have hMR : (#M : ℝ) = ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 := by
    have : 2 * (#M : ℝ) = (#V₂ : ℝ) := by exact_mod_cast hM2
    linarith
  rw [hnatR, hMR, hV₂R]

/-- Counterexample when `V₁ = ∅` on `V = Fin 6` (`6 ≡ 6 (mod 8)`): for `V₁ = ∅`,
`V₂ = Finset.univ`, and the perfect matching `M = {{0, 1}, {2, 3}, {4, 5}}`,
`(extremalBowtieComplex V₁ M).edgeCount = 0` whereas the positive-`|V₁|` polynomial formula
evaluates to `10`. -/
theorem edgeCount_extremalBowtieComplex_empty_V1_counterexample :
    let V₁ : Finset (Fin 6) := ∅
    let V₂ : Finset (Fin 6) := Finset.univ
    let M : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}}
    Fintype.card (Fin 6) % 8 = 6 ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧ Even #V₂ ∧
      (∀ e ∈ M, e ⊆ V₂ ∧ #e = 2) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ v ∈ V₂, ∃ e ∈ M, v ∈ e) ∧ (extremalBowtieComplex V₁ M).edgeCount = 0 ∧
      (((extremalBowtieComplex V₁ M).edgeCount : ℝ) ≠
        (((Fintype.card (Fin 6) : ℝ) - (#V₁ : ℝ)) / 2) * (#V₁ : ℝ) +
          ((Fintype.card (Fin 6) : ℝ) - (#V₁ : ℝ)) * (#V₁ : ℝ) +
          (((#V₁).choose 2 : ℕ) : ℝ) +
          ((Fintype.card (Fin 6) : ℝ) - (#V₁ : ℝ)) / 2 + (Fintype.card (Fin 6) : ℝ) + 1) := by
  dsimp only
  have hedge : (extremalBowtieComplex (∅ : Finset (Fin 6)) {{0, 1}, {2, 3}, {4, 5}}).edgeCount =
      0 := by decide
  refine ⟨by decide, by decide, by decide, ⟨3, by decide⟩, by decide, by decide, by decide,
    hedge, ?_⟩
  rw [hedge]; norm_num

/-- The real face-count expression for `extremalBowtieComplex` is maximized at
`x = (3 * n - 2) / 4`, where it attains `(9 / 8) * (n * (n - 1) / 2) + (21 / 16) * n + 5 / 4`. -/
theorem extremalBowtie_opt_ineq (n x : ℝ) :
    ((n - x) / 2) * x + (n - x) * x + x * (x - 1) / 2 + (n - x) / 2 + n + 1 ≤
      (9 / 8 : ℝ) * (n * (n - 1) / 2) + (21 / 16 : ℝ) * n + (5 / 4 : ℝ) := by
  nlinarith [sq_nonneg (x - (3 * n - 2) / 4)]

/-- At `x = (3 * n - 2) / 4`, the face-count polynomial equals
`(9 / 8) * (n * (n - 1) / 2) + (21 / 16) * n + 5 / 4`. -/
theorem extremalBowtie_opt_value (n : ℝ) :
    let x := (3 * n - 2) / 4
    ((n - x) / 2) * x + (n - x) * x + x * (x - 1) / 2 + (n - x) / 2 + n + 1 =
      (9 / 8 : ℝ) * (n * (n - 1) / 2) + (21 / 16 : ℝ) * n + (5 / 4 : ℝ) := by
  intro x; ring

/-- Lower bound for `ex(n, B)` when `n ≡ 6 (mod 8)` via `extremalBowtieComplex`. -/
theorem extremalBowtie_lower_bound {n : ℕ} (hn : n % 8 = 6) :
    (9 / 8 : ℝ) * ((n.choose 2 : ℕ) : ℝ) + (21 / 16 : ℝ) * (n : ℝ) + (5 / 4 : ℝ) ≤
      (SimplicialComplex.extremalNumber n bowtieComplex : ℝ) := by
  let k := n / 8
  have hn_eq : n = 8 * k + 6 := by omega
  let m₁ := 6 * k + 4
  let V₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < m₁)
  let V₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ m₁ ≤ i.1)
  let pairFn (j : ℕ) : Finset (Fin n) :=
    if h : j < k + 1 then
      ({⟨m₁ + 2 * j, by omega⟩, ⟨m₁ + 2 * j + 1, by omega⟩} : Finset (Fin n))
    else ∅
  have hpair (j : ℕ) (hj : j < k + 1) :
      pairFn j = ({⟨m₁ + 2 * j, by omega⟩, ⟨m₁ + 2 * j + 1, by omega⟩} : Finset (Fin n)) := by
    dsimp only [pairFn]; rw [dite_eq_left]; exact hj
  let M : Finset (Finset (Fin n)) := (Finset.range (k + 1)).image pairFn
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have huniv : V₁ ∪ V₂ = Finset.univ := by
    ext i; simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (lt_or_ge i.1 m₁) trivial
  have hMsub : ∀ e ∈ M, e ⊆ V₂ ∧ #e = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    rw [hpair j (Finset.mem_range.mp hj)]
    refine ⟨fun x hx ↦ ?_, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  have hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j₂, hj₂, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
    rw [hpair j₁ (Finset.mem_range.mp hj₁), hpair j₂ (Finset.mem_range.mp hj₂)]
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  have hMcov : ∀ v ∈ V₂, ∃ e ∈ M, v ∈ e := by
    intro v hv
    have hvlt := v.2
    have hvle : m₁ ≤ v.1 := (Finset.mem_filter.mp hv).2
    let j := (v.1 - m₁) / 2
    have hjlt : j < k + 1 := by omega
    refine ⟨pairFn j, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjlt), ?_⟩
    rw [hpair j hjlt]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases Nat.even_or_odd (v.1 - m₁) with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; omega
    · right; omega
  have hV₁card : #V₁ = m₁ := by
    have hbij : #V₁ = #(Finset.range m₁) := by
      refine Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) ?_
      intro a ha
      have halt := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩, rfl⟩
    rwa [Finset.card_range] at hbij
  have hV₂card : #V₂ = 2 * (k + 1) := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [huniv, Finset.card_univ, Fintype.card_fin, hV₁card] at hsum
    omega
  have hMcard : #M = k + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ hEq
    have hjlt₁ : j₁ < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
    have hjlt₂ : j₂ < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
    rw [hpair j₁ hjlt₁, hpair j₂ hjlt₂] at hEq
    have hmem : (⟨m₁ + 2 * j₁, by omega⟩ : Fin n) ∈
        ({⟨m₁ + 2 * j₂, by omega⟩, ⟨m₁ + 2 * j₂ + 1, by omega⟩} : Finset (Fin n)) :=
      hEq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    omega
  have hV₁ne : V₁.Nonempty := Finset.card_pos.mp (by rw [hV₁card]; omega)
  let H := extremalBowtieComplex V₁ M
  have hle : H.edgeCount ≤ SimplicialComplex.extremalNumber n bowtieComplex := by
    simpa using SimplicialComplex.edgeCount_le_extremalNumber
      (bowtieComplex_not_embeds_extremalBowtieComplex hdisj hMsub hMdisj)
  have hcnt : H.edgeCount = 36 * k ^ 2 + 60 * k + 26 := by
    have hnat := edgeCount_extremalBowtieComplex
      (by rw [Fintype.card_fin]; omega) hdisj huniv hMsub hMcov hV₁ne
    rw [hMcard, hV₁card, hV₂card, Fintype.card_fin] at hnat
    have hch : (6 * k + 4).choose 2 = (3 * k + 2) * (6 * k + 3) := by
      rw [Nat.choose_two_right, show 6 * k + 4 - 1 = 6 * k + 3 by omega,
        show 6 * k + 4 = 2 * (3 * k + 2) by ring, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [hnat, show m₁ = 6 * k + 4 from rfl, hch, hn_eq]; ring
  have hch_n : n.choose 2 = (4 * k + 3) * (8 * k + 5) := by
    rw [hn_eq, Nat.choose_two_right, show 8 * k + 6 - 1 = 8 * k + 5 by omega,
      show 8 * k + 6 = 2 * (4 * k + 3) by ring, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  have hleR : (H.edgeCount : ℝ) ≤ (SimplicialComplex.extremalNumber n bowtieComplex : ℝ) := by
    exact_mod_cast hle
  have hEqR : (9 / 8 : ℝ) * ((n.choose 2 : ℕ) : ℝ) + (21 / 16 : ℝ) * (n : ℝ) + (5 / 4 : ℝ) =
      (H.edgeCount : ℝ) := by rw [hcnt, hch_n, hn_eq]; push_cast; ring
  linarith

end ExtremalBowtie

/-! ### 2. Matched-Triples Theorem -/

section MatchedTriples

/-- The `3`-uniform star hypergraph on `Fin n` consisting of all `3`-edges containing vertex `0`
(empty when `n = 0`). -/
def star3Graph (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) where
  edges := if h : 0 < n then
    Finset.univ.filter (fun e : Finset (Fin n) ↦ (⟨0, h⟩ : Fin n) ∈ e ∧ #e = 3)
  else ∅
  edge_card e he := by
    split_ifs at he with h
    · exact (Finset.mem_filter.mp he).2.2
    · exact absurd he (Finset.notMem_empty _)

lemma star3Graph_edges_of_pos {n : ℕ} (hn : 0 < n) :
    (star3Graph n).edges =
      Finset.univ.filter (fun e : Finset (Fin n) ↦ (⟨0, hn⟩ : Fin n) ∈ e ∧ #e = 3) := by
  dsimp only [star3Graph]; rw [dite_eq_left]

/-- The lower-bound simplicial complex on `Fin n` containing all faces of size `< 3` together with
all `3`-edges containing vertex `0`. -/
def star3Complex (n : ℕ) : SimplicialComplex (Fin n) := addLowerLayers (star3Graph n)

lemma star3Complex_def (n : ℕ) : star3Complex n = addLowerLayers (star3Graph n) := rfl

/-- The complex `star3Complex n` contains no copy of `matchedTriplesComplex`. -/
theorem matchedTriplesComplex_not_embeds_star3Complex (n : ℕ) :
    ¬ matchedTriplesComplex.Embeds (star3Complex n) := by
  rw [embeds_matchedTriplesComplex_iff]
  rintro ⟨f, hinj, h012, h345, _⟩
  by_cases hn : 0 < n
  · have hm1 : ({f 0, f 1, f 2} : Finset (Fin n)) ∈ (star3Graph n).edges := by
      have hc1 : #({f 0, f 1, f 2} : Finset (Fin n)) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (hinj.ne (by decide))]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> exact absurd (hinj h) (by decide)
      have hl := SimplicialComplex.mem_layer_edges_iff.mpr ⟨h012, hc1⟩
      rwa [star3Complex, layer_addLowerLayers] at hl
    have hm2 : ({f 3, f 4, f 5} : Finset (Fin n)) ∈ (star3Graph n).edges := by
      have hc2 : #({f 3, f 4, f 5} : Finset (Fin n)) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (hinj.ne (by decide))]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> exact absurd (hinj h) (by decide)
      have hl := SimplicialComplex.mem_layer_edges_iff.mpr ⟨h345, hc2⟩
      rwa [star3Complex, layer_addLowerLayers] at hl
    rw [star3Graph_edges_of_pos hn, Finset.mem_filter] at hm1 hm2
    have h1 := hm1.2.1
    have h2 := hm2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      exact absurd (hinj (h1.symm.trans h2)) (by decide)
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hn ▸ f 0)

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel']
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (m - 1), by rw [ht]; ring⟩
  · refine ⟨m * t, ?_⟩
    have : m - 1 = 2 * t := by omega
    rw [this]; ring

/-- Exact face count of `star3Complex n` for `1 ≤ n`. -/
theorem edgeCount_star3Complex {n : ℕ} (hn : 1 ≤ n) :
    (star3Complex n).edgeCount = n ^ 2 - n + 2 := by
  rw [star3Complex_def, edgeCount_addLowerLayers, Fintype.card_fin]
  have hcards : #(star3Graph n).edges = (n - 1).choose 2 := by
    rw [star3Graph_edges_of_pos hn]
    let v₀ : Fin n := ⟨0, hn⟩
    have hbij : #(Finset.univ.filter (fun e : Finset (Fin n) ↦ v₀ ∈ e ∧ #e = 3)) =
        #(((Finset.univ : Finset (Fin n)).erase v₀).powersetCard 2) := by
      refine (Finset.card_bij (fun s _ ↦ insert v₀ s) ?_ ?_ ?_).symm
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        have hv₀ns : v₀ ∉ s := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
          by rw [Finset.card_insert_of_notMem hv₀ns, hcard]⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        have hv₁ : v₀ ∉ s₁ := fun h ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs₁).1 h)).1 rfl
        have hv₂ : v₀ ∉ s₂ := fun h ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs₂).1 h)).1 rfl
        have h := congrArg (Finset.erase · v₀) hEq
        rwa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] at h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hv₀e, hcard⟩
        refine ⟨e.erase v₀, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩,
          Finset.insert_erase hv₀e⟩
        · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem hv₀e, hcard]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsum3 : ∑ i ∈ Finset.range 3, n.choose i = 1 + n + n.choose 2 := by
    simp [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right]
  rw [hcards, hsum3]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hch : m.choose 2 + (m + 1).choose 2 = m * m := by
    have h1 := two_mul_choose_two m
    have h2 := two_mul_choose_two (m + 1)
    rcases m with _ | m'
    · simp
    · have hsum : 2 * ((m' + 1).choose 2 + (m' + 1 + 1).choose 2) =
          2 * ((m' + 1) * (m' + 1)) := by
        rw [Nat.mul_add, h1, h2, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
      omega
  have hle : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) (m + 1)
  zify [hle]
  have hchZ : (m.choose 2 : ℤ) + ((m + 1).choose 2 : ℤ) = (m : ℤ) * m := by exact_mod_cast hch
  linarith

/-- Lower bound on `ex(n, matchedTriplesComplex)` for `1 ≤ n`. -/
theorem matchedTriples_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 - n + 2 ≤ SimplicialComplex.extremalNumber n matchedTriplesComplex := by
  simpa [edgeCount_star3Complex hn] using
    SimplicialComplex.edgeCount_le_extremalNumber (matchedTriplesComplex_not_embeds_star3Complex n)

private lemma embeds_matchedTriples_of_disjoint_three_edges {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} {v a : V} {e f : Finset V}
    (hf : f ∈ H.faces) (hvf : v ∈ f) (hcf : #f = 3)
    (he : e ∈ H.faces) (hae : a ∈ e) (hce : #e = 3)
    (hva : ({v, a} : Finset V) ∈ H.faces) (hdisj : Disjoint f e) :
    matchedTriplesComplex.Embeds H := by
  rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvf, hcf] : #(f.erase v) = 2)
    with ⟨x₁, x₂, hx₁₂, hfx⟩
  rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hae, hce] : #(e.erase a) = 2)
    with ⟨y₁, y₂, hy₁₂, hey⟩
  have hx₁f : x₁ ∈ f := Finset.mem_of_mem_erase (hfx ▸ Finset.mem_insert_self _ _)
  have hx₂f : x₂ ∈ f :=
    Finset.mem_of_mem_erase (hfx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hy₁e : y₁ ∈ e := Finset.mem_of_mem_erase (hey ▸ Finset.mem_insert_self _ _)
  have hy₂e : y₂ ∈ e :=
    Finset.mem_of_mem_erase (hey ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hvx₁ : v ≠ x₁ := (Finset.ne_of_mem_erase (hfx ▸ Finset.mem_insert_self _ _)).symm
  have hvx₂ : v ≠ x₂ :=
    (Finset.ne_of_mem_erase (hfx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
  have hay₁ : a ≠ y₁ := (Finset.ne_of_mem_erase (hey ▸ Finset.mem_insert_self _ _)).symm
  have hay₂ : a ≠ y₂ :=
    (Finset.ne_of_mem_erase (hey ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
  have hnodup : [v, x₁, x₂, a, y₁, y₂].Nodup := by
    change ([v, x₁, x₂] ++ [a, y₁, y₂]).Nodup
    refine List.nodup_append.mpr ⟨by simp [hvx₁, hvx₂, hx₁₂], by simp [hay₁, hay₂, hy₁₂], ?_⟩
    intro z hz₁ w hz₂ hzw
    subst hzw
    exact Finset.disjoint_left.mp hdisj
      (by rcases (by simpa using hz₁ : z = v ∨ z = x₁ ∨ z = x₂) with rfl | rfl | rfl <;> assumption)
      (by rcases (by simpa using hz₂ : z = a ∨ z = y₁ ∨ z = y₂) with rfl | rfl | rfl <;> assumption)
  have h123 : ({v, x₁, x₂} : Finset V) ∈ H.faces := by
    rwa [show ({v, x₁, x₂} : Finset V) = f by rw [← hfx, Finset.insert_erase hvf]]
  have h456 : ({a, y₁, y₂} : Finset V) ∈ H.faces := by
    rwa [show ({a, y₁, y₂} : Finset V) = e by rw [← hey, Finset.insert_erase hae]]
  exact embeds_matchedTriplesComplex_of_mem hnodup h123 h456 hva

private lemma matchedTriples_of_four_inter_three_eq_one {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} (hfree : ¬ matchedTriplesComplex.Embeds H)
    {e f : Finset V} (he : e ∈ H.faces) (hce : #e = 4)
    (hf : f ∈ H.faces) (hcf : #f = 3) (hinter : #(e ∩ f) = 1) : False := by
  rcases Finset.card_eq_one.mp hinter with ⟨w, hw⟩
  have hwe : w ∈ e := (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).1
  have hwf : w ∈ f := (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).2
  have hce' : #(e.erase w) = 3 := by rw [Finset.card_erase_of_mem hwe, hce]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(e.erase w))
  have hdisj : Disjoint f (e.erase w) := Finset.disjoint_left.mpr fun a haf hae ↦
    Finset.ne_of_mem_erase hae
      (by simpa [hw] using Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hae, haf⟩)
  exact hfree (embeds_matchedTriples_of_disjoint_three_edges hf hwf hcf
    (H.subset_mem (Finset.erase_subset w e) he) hx hce'
    (H.subset_mem (Finset.insert_subset_iff.mpr
      ⟨hwe, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hx)⟩) he) hdisj)

private lemma four_edge_inter_card_eq_three {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} (hfree : ¬ matchedTriplesComplex.Embeds H)
    {e e' : Finset V} (he : e ∈ H.faces) (hce : #e = 4)
    (he' : e' ∈ H.faces) (hce' : #e' = 4) (hne : e ≠ e') (hinter : (e ∩ e').Nonempty) :
    #(e ∩ e') = 3 := by
  have hle : #(e ∩ e') ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hce
  have hpos : 0 < #(e ∩ e') := Finset.card_pos.mpr hinter
  have hne4 : #(e ∩ e') ≠ 4 := by
    intro h4
    have hsub1 : e ∩ e' = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub2 : e ∩ e' = e' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsub1.symm.trans hsub2)
  have hne1 : #(e ∩ e') ≠ 1 := by
    intro h1
    have hsdiff : 0 < #(e' \ e) := by
      have := Finset.card_sdiff_add_card_inter e' e
      rw [Finset.inter_comm, hce', h1] at this; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hsdiff
    rcases Finset.mem_sdiff.mp ha with ⟨hae', hnae⟩
    have hf : e'.erase a ∈ H.faces := H.subset_mem (Finset.erase_subset a e') he'
    have hcf : #(e'.erase a) = 3 := by rw [Finset.card_erase_of_mem hae', hce']
    have heq : e ∩ e'.erase a = e ∩ e' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨hx1, fun h ↦ hnae (h ▸ hx1), hx2⟩⟩
    exact matchedTriples_of_four_inter_three_eq_one hfree he hce hf hcf (heq ▸ h1)
  have hne2 : #(e ∩ e') ≠ 2 := by
    intro h2
    obtain ⟨a, ha⟩ := hinter
    rcases Finset.mem_inter.mp ha with ⟨hae, hae'⟩
    have ha_ns : a ∉ e' \ e := fun h ↦ (Finset.mem_sdiff.mp h).2 hae
    have hsdiff_card : #(e' \ e) = 2 := by
      have := Finset.card_sdiff_add_card_inter e' e
      rw [Finset.inter_comm, hce', h2] at this; omega
    let f := insert a (e' \ e)
    have hfsub : f ⊆ e' := Finset.insert_subset_iff.mpr ⟨hae', Finset.sdiff_subset⟩
    have hf : f ∈ H.faces := H.subset_mem hfsub he'
    have hcf : #f = 3 := by rw [Finset.card_insert_of_notMem ha_ns, hsdiff_card]
    have heq : e ∩ f = {a} := by
      ext x; simp only [Finset.mem_inter, f, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact ⟨fun ⟨hxe, h⟩ ↦ h.elim id (fun h' ↦ False.elim (h'.2 hxe)),
        fun h ↦ h.symm ▸ ⟨hae, Or.inl rfl⟩⟩
    exact matchedTriples_of_four_inter_three_eq_one hfree he hce hf hcf
      (by rw [heq, Finset.card_singleton])
  omega

private lemma subset_union_of_two_four_edges {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} (hfree : ¬ matchedTriplesComplex.Embeds H)
    {e e' : Finset V} (he : e ∈ H.faces) (hce : #e = 4)
    (he' : e' ∈ H.faces) (hinter : (e ∩ e').Nonempty)
    {w' : V} (hw'e' : w' ∈ e') (hw'ne : w' ∉ e)
    {s : Finset V} (hs : s ∈ H.faces) (hw's : w' ∈ s) (hcs : 3 ≤ #s) : s ⊆ e ∪ e' := by
  by_contra hnsub
  obtain ⟨u, hus, hun⟩ := Finset.not_subset.mp hnsub
  have hu_ne_w' : u ≠ w' := fun h ↦ hun (h ▸ Finset.mem_union_right _ hw'e')
  have hune : u ∉ e := fun h ↦ hun (Finset.mem_union_left _ h)
  have hus_erase : u ∈ s.erase w' := Finset.mem_erase.mpr ⟨hu_ne_w', hus⟩
  have hcard_er : 1 ≤ #((s.erase w').erase u) := by
    rw [Finset.card_erase_of_mem hus_erase, Finset.card_erase_of_mem hw's]; omega
  obtain ⟨z, hzmem⟩ := Finset.card_pos.mp hcard_er
  have hzw' : z ≠ w' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzmem)
  have hzu : z ≠ u := Finset.ne_of_mem_erase hzmem
  have hzs : z ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzmem)
  let f : Finset V := {w', u, z}
  have hfsub : f ⊆ s := by
    intro a ha; simp only [f, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hf : f ∈ H.faces := H.subset_mem hfsub hs
  have hcf : #f = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hzu.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> [exact hu_ne_w'.symm h; exact hzw'.symm h]
  have hsub_z : e ∩ f ⊆ {z} := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨hae, haf⟩
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at haf
    rcases haf with rfl | rfl | rfl
    · exact absurd hae hw'ne
    · exact absurd hae hune
    · exact Finset.mem_singleton_self _
  have hle1 : #(e ∩ f) ≤ 1 := (Finset.card_le_card hsub_z).trans_eq (Finset.card_singleton z)
  have hne1 : #(e ∩ f) ≠ 1 := fun h1 ↦
    matchedTriples_of_four_inter_three_eq_one hfree he hce hf hcf h1
  have hinter0 : #(e ∩ f) = 0 := by omega
  have hdisj_ef : Disjoint e f :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
  obtain ⟨x, hxinter⟩ := hinter
  rcases Finset.mem_inter.mp hxinter with ⟨hxe, hxe'⟩
  have hex_pos : 0 < #(e.erase x) := by rw [Finset.card_erase_of_mem hxe, hce]; decide
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hex_pos
  have hdisj_fg : Disjoint f (e.erase a) :=
    (Finset.disjoint_of_subset_left (Finset.erase_subset a e) hdisj_ef).symm
  exact hfree (embeds_matchedTriples_of_disjoint_three_edges hf (by simp [f]) hcf
    (H.subset_mem (Finset.erase_subset a e) he)
    (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, hxe⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase ha), hce])
    (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hw'e', Finset.singleton_subset_iff.mpr hxe'⟩) he')
    hdisj_fg)

private lemma vertUniformDegree_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimplicialComplex V) (v : V) : H.vertUniformDegree 2 v ≤ Fintype.card V - 1 := by
  rw [← H.card_vertNeighbors_eq_vertUniformDegree v]
  refine (Finset.card_le_card (fun w hw ↦ ?_)).trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])
  exact Finset.mem_erase.mpr ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hw).1, Finset.mem_univ _⟩

private lemma not_intersecting_four_edges_of_minDeg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimplicialComplex V} (hn : 35 ≤ Fintype.card V)
    (hfree : ¬ matchedTriplesComplex.Embeds H)
    (hmindeg : ∀ v : V, 2 * Fintype.card V - 2 ≤ H.vertDegree v)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.faces) (hc₁ : #e₁ = 4)
    (he₂ : e₂ ∈ H.faces) (hc₂ : #e₂ = 4) (hne : e₁ ≠ e₂) : Disjoint e₁ e₂ := by
  by_contra hndisj
  rw [Finset.not_disjoint_iff_nonempty_inter] at hndisj
  have h3 := four_edge_inter_card_eq_three hfree he₁ hc₁ he₂ hc₂ hne hndisj
  have hsdiff : 0 < #(e₂ \ e₁) := by
    have := Finset.card_sdiff_add_card_inter e₂ e₁
    rw [Finset.inter_comm, hc₂, h3] at this; omega
  obtain ⟨w', hw'⟩ := Finset.card_pos.mp hsdiff
  rcases Finset.mem_sdiff.mp hw' with ⟨hw'e₂, hw'ne₁⟩
  have hsplit : H.faces.filter (fun s ↦ w' ∈ s ∧ 2 ≤ #s) ⊆
      H.faces.filter (fun s ↦ w' ∈ s ∧ #s = 2) ∪ (e₁ ∪ e₂).powerset := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsH, hw's, hcs⟩
    by_cases h2 : #s = 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsH, hw's, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr
        (subset_union_of_two_four_edges hfree he₁ hc₁ he₂ hndisj hw'e₂ hw'ne₁ hsH hw's
          (by omega)))
  have hdegle : H.vertDegree w' ≤ H.vertUniformDegree 2 w' + 32 := by
    rw [SimplicialComplex.vertDegree_def, SimplicialComplex.vertUniformDegree_def]
    refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left ?_ _
    rw [Finset.card_powerset]
    have hun : #(e₁ ∪ e₂) = 5 := by
      have := Finset.card_union_add_card_inter e₁ e₂
      rw [hc₁, hc₂, h3] at this; omega
    rw [hun]; decide
  have h2le := vertUniformDegree_two_le H w'
  have hmd := hmindeg w'
  omega

private lemma card_le_four_of_disjoint_four_edges {V : Type*}
    {H : SimplicialComplex V}
    (h4disj : ∀ e₁ ∈ H.faces, #e₁ = 4 → ∀ e₂ ∈ H.faces, #e₂ = 4 → e₁ ≠ e₂ → Disjoint e₁ e₂) :
    ∀ s ∈ H.faces, #s ≤ 4 := by
  classical
  intro s hs
  by_contra hlt
  have h5 : 5 ≤ #s := by omega
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq h5
  have ht : t ∈ H.faces := H.subset_mem htsub hs
  obtain ⟨a, hat⟩ := Finset.card_pos.mp (by omega : 0 < #t)
  obtain ⟨b, hbt, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #t) a
  let e₁ := t.erase a
  let e₂ := t.erase b
  have he₁ : e₁ ∈ H.faces := H.subset_mem (Finset.erase_subset a t) ht
  have he₂ : e₂ ∈ H.faces := H.subset_mem (Finset.erase_subset b t) ht
  have hc₁ : #e₁ = 4 := by rw [Finset.card_erase_of_mem hat, htcard]
  have hc₂ : #e₂ = 4 := by rw [Finset.card_erase_of_mem hbt, htcard]
  have hne : e₁ ≠ e₂ := by
    intro h
    have hmem : a ∈ e₂ := Finset.mem_erase.mpr ⟨hba.symm, hat⟩
    rw [← h] at hmem
    exact Finset.notMem_erase a t hmem
  have hc3 : 1 ≤ #(t.erase a |>.erase b) := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbt⟩), hc₁]; decide
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hc3
  have hce₁ : c ∈ e₁ := Finset.mem_of_mem_erase hc
  have hce₂ : c ∈ e₂ := Finset.mem_erase.mpr
    ⟨Finset.ne_of_mem_erase hc, Finset.mem_of_mem_erase hce₁⟩
  exact Finset.disjoint_left.mp (h4disj e₁ he₁ hc₁ e₂ he₂ hc₂ hne) hce₁ hce₂

private lemma vertUniformDegree_four_le_one {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V}
    (h4disj : ∀ e₁ ∈ H.faces, #e₁ = 4 → ∀ e₂ ∈ H.faces, #e₂ = 4 → e₁ ≠ e₂ → Disjoint e₁ e₂)
    (v : V) : H.vertUniformDegree 4 v ≤ 1 := by
  rw [SimplicialComplex.vertUniformDegree_def, Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rcases Finset.mem_filter.mp he₁ with ⟨h1H, hv1, hc1⟩
  rcases Finset.mem_filter.mp he₂ with ⟨h2H, hv2, hc2⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h4disj e₁ h1H hc1 e₂ h2H hc2 hne) hv1 hv2

private lemma vertDegree_eq_sum_two_three_four {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} (hcard4 : ∀ s ∈ H.faces, #s ≤ 4) (v : V) :
    H.vertDegree v =
      H.vertUniformDegree 2 v + H.vertUniformDegree 3 v + H.vertUniformDegree 4 v := by
  simp only [SimplicialComplex.vertDegree_def, SimplicialComplex.vertUniformDegree_def]
  have hdisj23 : Disjoint (H.faces.filter (fun e ↦ v ∈ e ∧ #e = 2))
      (H.faces.filter (fun e ↦ v ∈ e ∧ #e = 3)) :=
    Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hdisj234 : Disjoint (H.faces.filter (fun e ↦ v ∈ e ∧ #e = 2) ∪
      H.faces.filter (fun e ↦ v ∈ e ∧ #e = 3))
      (H.faces.filter (fun e ↦ v ∈ e ∧ #e = 4)) := by
    refine Finset.disjoint_left.mpr fun e h23 h4 ↦ ?_
    have hc4 := (Finset.mem_filter.mp h4).2.2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have := (Finset.mem_filter.mp h2).2.2; omega
    · have := (Finset.mem_filter.mp h3).2.2; omega
  have heq : H.faces.filter (fun e ↦ v ∈ e ∧ 2 ≤ #e) =
      H.faces.filter (fun e ↦ v ∈ e ∧ #e = 2) ∪
        H.faces.filter (fun e ↦ v ∈ e ∧ #e = 3) ∪
        H.faces.filter (fun e ↦ v ∈ e ∧ #e = 4) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨he, hv, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h4 := hcard4 e he
      rcases (by omega : #e = 2 ∨ #e = 3 ∨ #e = 4) with h | h | h
      · exact Or.inl (Or.inl ⟨he, hv, h⟩)
      · exact Or.inl (Or.inr ⟨he, hv, h⟩)
      · exact Or.inr ⟨he, hv, h⟩
    · rcases h with (⟨he, hv, hc⟩ | ⟨he, hv, hc⟩) | ⟨he, hv, hc⟩ <;> exact ⟨he, hv, by omega⟩
  rw [heq, Finset.card_union_of_disjoint hdisj234, Finset.card_union_of_disjoint hdisj23]

private lemma vertUniformDegree_three_le_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimplicialComplex V} (hn : 3 ≤ Fintype.card V)
    (hfree : ¬ matchedTriplesComplex.Embeds H)
    (hmindeg : ∀ v : V, 2 * Fintype.card V - 2 ≤ H.vertDegree v)
    (h4disj : ∀ e₁ ∈ H.faces, #e₁ = 4 → ∀ e₂ ∈ H.faces, #e₂ = 4 → e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hcard4 : ∀ s ∈ H.faces, #s ≤ 4) (v : V) :
    H.vertUniformDegree 3 v ≤ 3 * Fintype.card V := by
  have h3pos : 0 < H.vertUniformDegree 3 v := by
    have heq := vertDegree_eq_sum_two_three_four hcard4 v
    have h2 := vertUniformDegree_two_le H v
    have h4 := vertUniformDegree_four_le_one h4disj v
    have hmd := hmindeg v
    omega
  rw [SimplicialComplex.vertUniformDegree_def, Finset.card_pos] at h3pos
  obtain ⟨f₀, hf₀⟩ := h3pos
  rcases Finset.mem_filter.mp hf₀ with ⟨hf₀H, hvf₀, hcf₀⟩
  have hcf₀' : 0 < #(f₀.erase v) := by rw [Finset.card_erase_of_mem hvf₀, hcf₀]; decide
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcf₀'
  have hav : a ≠ v := Finset.ne_of_mem_erase ha
  have haf₀ : a ∈ f₀ := Finset.mem_of_mem_erase ha
  have hva : ({v, a} : Finset V) ∈ H.faces :=
    H.subset_mem (Finset.insert_subset_iff.mpr ⟨hvf₀, Finset.singleton_subset_iff.mpr haf₀⟩) hf₀H
  have hex_e : ∃ e ∈ H.faces, a ∈ e ∧ #e = 3 ∧ v ∉ e := by
    by_cases h4a : 0 < H.vertUniformDegree 4 a
    · rw [SimplicialComplex.vertUniformDegree_def, Finset.card_pos] at h4a
      obtain ⟨g, hg⟩ := h4a
      rcases Finset.mem_filter.mp hg with ⟨hgH, hag, hcg⟩
      by_cases hvg : v ∈ g
      · exact ⟨g.erase v, H.subset_mem (Finset.erase_subset v g) hgH,
          Finset.mem_erase.mpr ⟨hav, hag⟩, by rw [Finset.card_erase_of_mem hvg, hcg],
          Finset.notMem_erase v g⟩
      · obtain ⟨b, hbg, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #g) a
        exact ⟨g.erase b, H.subset_mem (Finset.erase_subset b g) hgH,
          Finset.mem_erase.mpr ⟨hba.symm, hag⟩, by rw [Finset.card_erase_of_mem hbg, hcg],
          fun hvgb ↦ hvg (Finset.mem_of_mem_erase hvgb)⟩
    · have h4zero : H.vertUniformDegree 4 a = 0 := by omega
      have h3a : Fintype.card V - 1 ≤ H.vertUniformDegree 3 a := by
        have heq := vertDegree_eq_sum_two_three_four hcard4 a
        have h2 := vertUniformDegree_two_le H a
        have hmd := hmindeg a
        omega
      let both := H.faces.filter (fun e ↦ a ∈ e ∧ #e = 3 ∧ v ∈ e)
      have hboth_sub : both ⊆ ((Finset.univ : Finset V).erase a |>.erase v).image
          (fun x ↦ ({a, v, x} : Finset V)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hae, hce, hve⟩
        have hce' : #((e.erase a).erase v) = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hav.symm, hve⟩),
            Finset.card_erase_of_mem hae, hce]
        rcases Finset.card_eq_one.mp hce' with ⟨x, hx⟩
        have hxe : x ∈ (e.erase a).erase v := hx ▸ Finset.mem_singleton_self x
        have hxv : x ≠ v := Finset.ne_of_mem_erase hxe
        have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxe)
        refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr
          ⟨hxa, Finset.mem_univ _⟩⟩, ?_⟩
        rw [← Finset.insert_erase hae,
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hav.symm, hve⟩), hx]
      have hboth_le : #both ≤ Fintype.card V - 2 := by
        refine (Finset.card_le_card hboth_sub).trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hav.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      have hdiff : ¬ H.faces.filter (fun e ↦ a ∈ e ∧ #e = 3) ⊆ both := by
        intro hsub
        have := (Finset.card_le_card hsub).trans hboth_le
        rw [← SimplicialComplex.vertUniformDegree_def] at this
        omega
      obtain ⟨e, he1, he2⟩ := Finset.not_subset.mp hdiff
      rcases Finset.mem_filter.mp he1 with ⟨heH, hae, hce⟩
      refine ⟨e, heH, hae, hce, fun hve ↦ he2 (Finset.mem_filter.mpr ⟨heH, hae, hce, hve⟩)⟩
  rcases hex_e with ⟨e, heH, hae, hce, hvne⟩
  have hsub_bi : H.faces.filter (fun f ↦ v ∈ f ∧ #f = 3) ⊆
      e.biUnion (fun u ↦ (Finset.univ : Finset V).image (fun z ↦ ({v, u, z} : Finset V))) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfH, hvf, hcf⟩
    have hndisj : ¬ Disjoint f e := fun hd ↦
      hfree (embeds_matchedTriples_of_disjoint_three_edges hfH hvf hcf heH hae hce hva hd)
    obtain ⟨u, hu⟩ := Finset.not_disjoint_iff.mp hndisj
    rcases hu with ⟨huf, hue⟩
    have huv : u ≠ v := fun h ↦ hvne (h ▸ hue)
    have hcf' : #((f.erase v).erase u) = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, huf⟩),
        Finset.card_erase_of_mem hvf, hcf]
    rcases Finset.card_eq_one.mp hcf' with ⟨z, hz⟩
    refine Finset.mem_biUnion.mpr ⟨u, hue, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩⟩
    rw [← Finset.insert_erase hvf, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨huv, huf⟩), hz]
  rw [SimplicialComplex.vertUniformDegree_def]
  refine (Finset.card_le_card hsub_bi).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ _u ∈ e, #((Finset.univ : Finset V).image (fun z ↦ ({v, _u, z} : Finset V)))
      ≤ ∑ _u ∈ e, Fintype.card V :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by rw [Finset.card_univ])
    _ = 3 * Fintype.card V := by rw [Finset.sum_const, hce, smul_eq_mul]

private lemma theorem_match_upper_aux :
    ∀ n : ℕ, 1 ≤ n → ∀ H : SimplicialComplex (Fin n),
      ¬ matchedTriplesComplex.Embeds H → H.edgeCount ≤ n ^ 2 - n + 2 ^ 100 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn H hfree
    by_cases hn_lt : n < 100
    · calc
        H.edgeCount ≤ 2 ^ n := by simpa using H.edgeCount_le_two_pow
        _ ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ n ^ 2 - n + 2 ^ 100 := Nat.le_add_left _ _
    · have hn100 : 100 ≤ n := by omega
      by_contra hgt
      have hcnt : n ^ 2 - n + 2 ^ 100 + 1 ≤ H.edgeCount := by omega
      have hmindeg : ∀ v : Fin n, 2 * n - 2 ≤ H.vertDegree v := by
        intro v
        by_contra hlt
        have hdeg : H.vertDegree v ≤ 2 * n - 3 := by omega
        let eqv : {x : Fin n // x ∈ Finset.univ.erase v} ≃ Fin (n - 1) :=
          @Fintype.equivFinOfCardEq _ (Finset.Subtype.fintype _) _ (by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin])
        let H' := (H.deleteVert v).mapEquiv eqv
        have hfree' : ¬ matchedTriplesComplex.Embeds H' := fun h ↦ by
          rw [SimplicialComplex.embeds_mapEquiv_right_iff] at h
          exact hfree (SimplicialComplex.Embeds.of_induce h)
        have hIH := ih (n - 1) (by omega) (by omega) H' hfree'
        rw [SimplicialComplex.edgeCount_mapEquiv] at hIH
        have hle := H.edgeCount_le_deleteVert_add_vertDegree_add_one v
        have hquad : (n - 1) ^ 2 - (n - 1) + (2 * n - 2) = n ^ 2 - n := by
          have h1 : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by decide) (n - 1)
          have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
          zify [h1, h2, show 1 ≤ n by omega, show 2 ≤ 2 * n by omega]
          ring
        omega
      have h4disj : ∀ e₁ ∈ H.faces, #e₁ = 4 → ∀ e₂ ∈ H.faces, #e₂ = 4 → e₁ ≠ e₂ →
          Disjoint e₁ e₂ :=
        fun e₁ he₁ hc₁ e₂ he₂ hc₂ hne ↦
          not_intersecting_four_edges_of_minDeg
            (by simpa using by omega : 35 ≤ Fintype.card (Fin n))
            hfree (by simpa using hmindeg) he₁ hc₁ he₂ hc₂ hne
      have hcard4 : ∀ s ∈ H.faces, #s ≤ 4 := card_le_four_of_disjoint_four_edges h4disj
      have h3bound : ∀ x : Fin n, H.vertUniformDegree 3 x ≤ 3 * n := fun x ↦ by
        simpa using vertUniformDegree_three_le_three_mul
          (by simpa using by omega : 3 ≤ Fintype.card (Fin n))
          hfree (by simpa using hmindeg) h4disj hcard4 x
      let v : Fin n := ⟨0, by omega⟩
      let S : Finset (Fin n) := H.vertNeighbors v
      let m := #S
      have hv_nmem : v ∉ S := fun h ↦ (SimplicialComplex.mem_vertNeighbors_iff.mp h).1 rfl
      have hm_le : m ≤ n - 1 := by
        refine (Finset.card_le_card
          (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hv_nmem⟩)).trans_eq ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have h3v_le : H.vertUniformDegree 3 v ≤ m.choose 2 := by
        rw [SimplicialComplex.vertUniformDegree_def, ← Finset.card_powersetCard 2 S]
        refine Finset.card_le_card_of_injOn (·.erase v) ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heH, hve, hce⟩
          refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun w hw ↦ ?_, ?_⟩)
          · exact SimplicialComplex.mem_vertNeighbors_iff.mpr ⟨Finset.ne_of_mem_erase hw,
              H.subset_mem (Finset.insert_subset_iff.mpr
                ⟨hve, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hw)⟩) heH⟩
          · rw [Finset.card_erase_of_mem hve, hce]
        · intro e₁ he₁ e₂ he₂ hEq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.1
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.1
          have := congrArg (insert v) hEq
          rwa [Finset.insert_erase hv₁, Finset.insert_erase hv₂] at this
      have hm20 : 20 ≤ m := by
        by_contra hlt
        have hch19 : m.choose 2 ≤ 171 :=
          (Nat.choose_le_choose 2 (show m ≤ 19 by omega)).trans (by decide)
        have heq := vertDegree_eq_sum_two_three_four hcard4 v
        have h2 : H.vertUniformDegree 2 v = m :=
          (H.card_vertNeighbors_eq_vertUniformDegree v).symm
        have h3 : H.vertUniformDegree 3 v ≤ 171 := h3v_le.trans hch19
        have h4 := vertUniformDegree_four_le_one h4disj v
        have hmd := hmindeg v
        omega
      have h3v_pos : 0 < H.vertUniformDegree 3 v := by
        have heq := vertDegree_eq_sum_two_three_four hcard4 v
        have h2 := vertUniformDegree_two_le H v
        have h4 := vertUniformDegree_four_le_one h4disj v
        have hmd := hmindeg v
        rw [Fintype.card_fin] at h2
        omega
      obtain ⟨f₀, hf₀⟩ :=
        Finset.card_pos.mp (by rwa [SimplicialComplex.vertUniformDegree_def] at h3v_pos)
      rcases Finset.mem_filter.mp hf₀ with ⟨hf₀H, hvf₀, hcf₀⟩
      have htouch_sub : H.faces.filter (fun e ↦ ¬ Disjoint e S) ⊆
          S.image (fun s ↦ ({s} : Finset (Fin n))) ∪
          (S.powersetCard 2 ∪
            (S ×ˢ (Finset.univ \ S)).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))) ∪
          f₀.biUnion (fun x ↦ H.faces.filter (fun e ↦ x ∈ e ∧ #e = 3)) ∪
          S.biUnion (fun s ↦ H.faces.filter (fun e ↦ s ∈ e ∧ #e = 4)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, hndisj⟩
        obtain ⟨z, hze, hzS⟩ := Finset.not_disjoint_iff.mp hndisj
        have hne0 : #e ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨z, hze⟩)
        have hle4 : #e ≤ 4 := hcard4 e heH
        rcases (by omega : #e = 1 ∨ #e = 2 ∨ #e = 3 ∨ #e = 4) with h1 | h2 | h3 | h4
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rcases Finset.card_eq_one.mp h1 with ⟨s, rfl⟩
          exact Finset.mem_image.mpr ⟨z, hzS, by rw [Finset.mem_singleton.mp hze]⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hze, h2] : #(e.erase z) = 1)
            with ⟨t, ht⟩
          have heqt : e = {z, t} := by rw [← Finset.insert_erase hze, ht]
          by_cases htS : t ∈ S
          · refine Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨fun w hw ↦ ?_, h2⟩)
            rw [heqt] at hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hzS
            · exact (Finset.mem_singleton.mp hw) ▸ htS
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z, t),
              Finset.mem_product.mpr ⟨hzS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩⟩,
              heqt.symm⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hvz := (SimplicialComplex.mem_vertNeighbors_iff.mp hzS).2
          obtain ⟨x, hxf₀, hxe⟩ := Finset.not_disjoint_iff.mp fun hd ↦
            hfree (embeds_matchedTriples_of_disjoint_three_edges hf₀H hvf₀ hcf₀ heH hze h3 hvz hd)
          exact Finset.mem_biUnion.mpr ⟨x, hxf₀, Finset.mem_filter.mpr ⟨heH, hxe, h3⟩⟩
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨heH, hze, h4⟩⟩)
      have htouch_le : #(H.faces.filter (fun e ↦ ¬ Disjoint e S)) ≤
          2 * m + m.choose 2 + m * (n - m) + 9 * n := by
        have h1 : #(S.image (fun s ↦ ({s} : Finset (Fin n)))) ≤ m := Finset.card_image_le
        have h2 : #(S.powersetCard 2 ∪
            (S ×ˢ (Finset.univ \ S)).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))) ≤
            m.choose 2 + m * (n - m) := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add (by rw [Finset.card_powersetCard])
            (Finset.card_image_le.trans ?_))
          rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
        have h3 : #(f₀.biUnion (fun x ↦ H.faces.filter (fun e ↦ x ∈ e ∧ #e = 3))) ≤ 9 * n := by
          refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 3 * n) fun x _ ↦
            by rw [← SimplicialComplex.vertUniformDegree_def]; exact h3bound x).trans_eq ?_)
          rw [Finset.sum_const, hcf₀, smul_eq_mul]; ring
        have h4 : #(S.biUnion (fun s ↦ H.faces.filter (fun e ↦ s ∈ e ∧ #e = 4))) ≤ m := by
          refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 1) fun s _ ↦ by
            rw [← SimplicialComplex.vertUniformDegree_def]
            exact vertUniformDegree_four_le_one h4disj s).trans_eq ?_)
          rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hc := (Finset.card_le_card htouch_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add
            ((Finset.card_union_le _ _).trans (Nat.add_le_add
              ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)) h4))
        omega
      have hdel_eq : (H.induce (Finset.univ \ S)).edgeCount +
          #(H.faces.filter (fun e ↦ ¬ Disjoint e S)) = H.edgeCount := by
        rw [SimplicialComplex.edgeCount_induce_eq, SimplicialComplex.edgeCount_def]
        have hpart := Finset.card_filter_add_card_filter_not (s := H.faces) (p := (Disjoint · S))
        have heq : H.faces.filter (· ⊆ Finset.univ \ S) = H.faces.filter (Disjoint · S) := by
          ext e; simp only [Finset.mem_filter, Finset.subset_sdiff, Finset.subset_univ, true_and]
        rwa [heq]
      let eqv : {x : Fin n // x ∈ Finset.univ \ S} ≃ Fin (n - m) :=
        @Fintype.equivFinOfCardEq _ (Finset.Subtype.fintype _) _ (by
          rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin])
      let H' := (H.induce (Finset.univ \ S)).mapEquiv eqv
      have hfree' : ¬ matchedTriplesComplex.Embeds H' := fun h ↦ by
        rw [SimplicialComplex.embeds_mapEquiv_right_iff] at h
        exact hfree (SimplicialComplex.Embeds.of_induce h)
      have hIH := ih (n - m) (by omega) (by omega) H' hfree'
      rw [SimplicialComplex.edgeCount_mapEquiv] at hIH
      have hineq : 2 * m + m.choose 2 + m * (n - m) + 9 * n ≤
          n ^ 2 - n - ((n - m) ^ 2 - (n - m)) := by
        refine Nat.le_sub_of_add_le ?_
        have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
        have h2 : n - m ≤ (n - m) ^ 2 := Nat.le_self_pow (by decide) (n - m)
        have hmnZ : (m : ℤ) ≤ n - 1 := by omega
        have hm20Z : (20 : ℤ) ≤ m := by omega
        have hchZ : 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
          have := two_mul_choose_two m; zify [show 1 ≤ m by omega] at this; exact this
        have hprod : 0 ≤ ((m : ℤ) - 20) * (2 * (n : ℤ) - m - 5) :=
          mul_nonneg (by omega) (by omega)
        zify [h1, h2, show m ≤ n by omega]
        nlinarith
      omega

/-- Asymptotic Turán extremal number of the matched-triples complex: there exists a constant
`C ∈ ℕ` such that `n^2 - n + 2 ≤ ex(n, matchedTriplesComplex) ≤ n^2 - n + C` for all `n ≥ 1`. -/
theorem theorem_match :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ^ 2 - n + 2 ≤ SimplicialComplex.extremalNumber n matchedTriplesComplex ∧
        SimplicialComplex.extremalNumber n matchedTriplesComplex ≤ n ^ 2 - n + C := by
  refine ⟨2 ^ 100, fun n hn ↦ ⟨matchedTriples_lower_bound hn, ?_⟩⟩
  have hne : matchedTriplesComplex.faces.Nonempty :=
    ⟨{0, 1, 2}, SimplicialComplex.mem_ofGenerators_of_mem (by simp)⟩
  obtain ⟨H, hfree, hcnt⟩ := SimplicialComplex.exists_not_embeds_edgeCount_eq_extremalNumber hne
  exact hcnt ▸ theorem_match_upper_aux n hn H hfree

end MatchedTriples

end Papers.arxiv_2310_01822
