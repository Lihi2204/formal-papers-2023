module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InTree
public import Papers.arxiv_2312_02962.CompletionBounds

/-!
# Compressed Coordinate-Split Binary Trie for PTN Reconstruction (Lemma 11)

Constructs the exact `𝒮`-bijective compressed coordinate-split binary phylogenetic tree
`trieTree S` for any non-empty taxon family `S : Finset (Finset (Fin k))` (`2 ≤ S.card`) in which
every character `c : Fin k` occurs in at least one taxon `s ∈ S`, bounds the Fitch
first-appearance count at coordinate `c` by `2 ^ c.1`, and proves the faithful `𝒮`-map bijection
upper bound of Lemma 11.

## Main declarations

- `Papers.arxiv_2312_02962.prefixSlice`, `Papers.arxiv_2312_02962.trieClades`,
  `Papers.arxiv_2312_02962.TrieVertex`, `Papers.arxiv_2312_02962.trieTree`
- `Papers.arxiv_2312_02962.trieTree_isBinaryTree`,
  `Papers.arxiv_2312_02962.trieTree_hasNoSubdivisionNodes`
- `Papers.arxiv_2312_02962.trieTree_firstAppearance_card_le`
- `Papers.arxiv_2312_02962.exists_ptn_reconstruction_upper_bound_on_taxa`
- `Papers.arxiv_2312_02962.exists_ptnTaxa_reconstruction_upper_bound`
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section CoordinateSplitTrie

/-- Equivalence class of taxa in `S` agreeing with `s₀` on all coordinates `< d`. -/
def prefixSlice {k : ℕ} (S : Finset (Finset (Fin k))) (d : ℕ) (s₀ : Finset (Fin k)) :
    Finset (Finset (Fin k)) :=
  S.filter fun s ↦ ∀ j : Fin k, j.1 < d → (j ∈ s ↔ j ∈ s₀)

/-- Family of non-empty prefix-slice clades of `S` across depths `0, …, k`. -/
def trieClades {k : ℕ} (S : Finset (Finset (Fin k))) : Finset (Finset (Finset (Fin k))) :=
  (Finset.range (k + 1)).biUnion fun d ↦ S.image fun s₀ ↦ prefixSlice S d s₀

/-- Vertex type `{U // U ∈ trieClades S}` of the compressed coordinate-split trie of `S`. -/
abbrev TrieVertex {k : ℕ} (S : Finset (Finset (Fin k))) : Type :=
  { U : Finset (Finset (Fin k)) // U ∈ trieClades S }

private lemma mem_trieClades_iff {k : ℕ} {S U : Finset (Finset (Fin k))} :
    U ∈ trieClades S ↔
      ∃ d ∈ Finset.range (k + 1), ∃ s₀ ∈ S, prefixSlice S d s₀ = U := by
  simp [trieClades]

private lemma self_mem_prefixSlice {k : ℕ} {S : Finset (Finset (Fin k))} (d : ℕ)
    {s₀ : Finset (Fin k)} (hs₀ : s₀ ∈ S) :
    s₀ ∈ prefixSlice S d s₀ := by
  simp [prefixSlice, hs₀]

private lemma prefixSlice_subset {k : ℕ} (S : Finset (Finset (Fin k))) (d : ℕ)
    (s₀ : Finset (Fin k)) :
    prefixSlice S d s₀ ⊆ S :=
  Finset.filter_subset _ S

private lemma trieClade_nonempty_and_subset {k : ℕ} {S U : Finset (Finset (Fin k))}
    (hU : U ∈ trieClades S) :
    U.Nonempty ∧ U ⊆ S := by
  obtain ⟨d, _, s₀, hs₀, rfl⟩ := mem_trieClades_iff.mp hU
  exact ⟨⟨s₀, self_mem_prefixSlice d hs₀⟩, prefixSlice_subset S d s₀⟩

private lemma root_mem_trieClades {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty) :
    S ∈ trieClades S := by
  obtain ⟨s₀, hs₀⟩ := hS
  rw [mem_trieClades_iff]
  refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), s₀, hs₀, ?_⟩
  ext s
  simp [prefixSlice]

private lemma singleton_mem_trieClades {k : ℕ} {S : Finset (Finset (Fin k))}
    {s₀ : Finset (Fin k)} (hs₀ : s₀ ∈ S) :
    ({s₀} : Finset (Finset (Fin k))) ∈ trieClades S := by
  rw [mem_trieClades_iff]
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), s₀, hs₀, ?_⟩
  ext s
  simp only [prefixSlice, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hagree⟩
    ext j
    exact hagree j j.2
  · rintro rfl
    exact ⟨hs₀, fun _ _ ↦ Iff.rfl⟩

private lemma trieClades_laminar {k : ℕ} {S A B : Finset (Finset (Fin k))}
    (hA : A ∈ trieClades S) (hB : B ∈ trieClades S) (hinter : (A ∩ B).Nonempty) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨d₁, _, s₁, _, rfl⟩ := mem_trieClades_iff.mp hA
  obtain ⟨d₂, _, s₂, _, rfl⟩ := mem_trieClades_iff.mp hB
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  simp only [prefixSlice, Finset.mem_filter] at hxA hxB
  rcases le_total d₁ d₂ with hd | hd
  · right
    intro y hy
    simp only [prefixSlice, Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, fun m hm ↦ ?_⟩
    have hm2 : m.1 < d₂ := Nat.lt_of_lt_of_le hm hd
    exact (hy.2 m hm2).trans ((hxB.2 m hm2).symm.trans (hxA.2 m hm))
  · left
    intro y hy
    simp only [prefixSlice, Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, fun m hm ↦ ?_⟩
    have hm1 : m.1 < d₁ := Nat.lt_of_lt_of_le hm hd
    exact (hy.2 m hm1).trans ((hxA.2 m hm1).symm.trans (hxB.2 m hm))

/-- Coordinates `j : Fin k` on which taxa in `U` take both values `false` and `true`. -/
def nonConstCoords {k : ℕ} (U : Finset (Finset (Fin k))) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ (∃ s₀ ∈ U, j ∉ s₀) ∧ (∃ s₁ ∈ U, j ∈ s₁)

/-- Any clade `U` of size at least `2` varies on at least one coordinate. -/
lemma nonConstCoords_nonempty {k : ℕ} {U : Finset (Finset (Fin k))}
    (hU : 2 ≤ U.card) :
    (nonConstCoords U).Nonempty := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := (Finset.one_lt_card (s := U)).mp (by omega)
  have hdiff : ¬ ∀ j : Fin k, j ∈ s₁ ↔ j ∈ s₂ := fun hall ↦ hne (Finset.ext hall)
  push Not at hdiff
  obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hdiff
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s₂, hs₂, hj2⟩, ⟨s₁, hs₁, hj1⟩⟩⟩
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s₁, hs₁, hj1⟩, ⟨s₂, hs₂, hj2⟩⟩⟩

/-- Minimum coordinate `j : Fin k` on which `U` splits non-trivially. -/
def splitCoord {k : ℕ} (U : Finset (Finset (Fin k))) (hU : 2 ≤ U.card) : Fin k :=
  (nonConstCoords U).min' (nonConstCoords_nonempty hU)

private lemma splitCoord_spec {k : ℕ} {U : Finset (Finset (Fin k))} (hU : 2 ≤ U.card) :
    (∃ s₀ ∈ U, splitCoord U hU ∉ s₀) ∧ (∃ s₁ ∈ U, splitCoord U hU ∈ s₁) :=
  (Finset.mem_filter.mp (Finset.min'_mem (nonConstCoords U) (nonConstCoords_nonempty hU))).2

private lemma splitCoord_le_of_nonConst {k : ℕ} {U : Finset (Finset (Fin k))}
    (hU : 2 ≤ U.card) {j : Fin k} (hs₀ : ∃ s₀ ∈ U, j ∉ s₀) (hs₁ : ∃ s₁ ∈ U, j ∈ s₁) :
    (splitCoord U hU).1 ≤ j.1 := by
  have hj : j ∈ nonConstCoords U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀, hs₁⟩
  exact Fin.le_def.mp (Finset.min'_le _ j hj)

private lemma agree_below_splitCoord {k : ℕ} {U : Finset (Finset (Fin k))}
    (hU : 2 ≤ U.card) {s₁ s₂ : Finset (Fin k)} (hs₁ : s₁ ∈ U) (hs₂ : s₂ ∈ U)
    {m : Fin k} (hm : m.1 < (splitCoord U hU).1) :
    m ∈ s₁ ↔ m ∈ s₂ := by
  constructor
  · intro hm1
    by_contra hm2
    have hle := splitCoord_le_of_nonConst hU ⟨s₂, hs₂, hm2⟩ ⟨s₁, hs₁, hm1⟩
    omega
  · intro hm2
    by_contra hm1
    have hle := splitCoord_le_of_nonConst hU ⟨s₁, hs₁, hm1⟩ ⟨s₂, hs₂, hm2⟩
    omega

private lemma eq_prefixSlice_splitCoord {k : ℕ} {S U : Finset (Finset (Fin k))}
    (hU_mem : U ∈ trieClades S) (hU2 : 2 ≤ U.card) {s₀ : Finset (Fin k)} (hs₀ : s₀ ∈ U) :
    U = prefixSlice S (splitCoord U hU2).1 s₀ := by
  set j := splitCoord U hU2
  obtain ⟨d, _, s_star, _, hslice⟩ := mem_trieClades_iff.mp hU_mem
  have hd_le : d ≤ j.1 := by
    by_contra hlt
    have hj_lt : j.1 < d := by omega
    obtain ⟨⟨a, ha, hja⟩, ⟨b, hb, hjb⟩⟩ := splitCoord_spec hU2
    rw [← hslice] at ha hb
    simp only [prefixSlice, Finset.mem_filter] at ha hb
    exact hja ((ha.2 j hj_lt).trans ((hb.2 j hj_lt).symm) |>.mpr hjb)
  ext s
  constructor
  · intro hs
    have hsS : s ∈ S := (trieClade_nonempty_and_subset hU_mem).2 hs
    refine Finset.mem_filter.mpr ⟨hsS, fun m hm ↦ ?_⟩
    exact agree_below_splitCoord hU2 hs hs₀ hm
  · intro hs
    simp only [prefixSlice, Finset.mem_filter] at hs
    have hs₀_slice : s₀ ∈ prefixSlice S d s_star := hslice ▸ hs₀
    simp only [prefixSlice, Finset.mem_filter] at hs₀_slice
    rw [← hslice]
    refine Finset.mem_filter.mpr ⟨hs.1, fun m hm ↦ ?_⟩
    have hm_j : m.1 < j.1 := Nat.lt_of_lt_of_le hm hd_le
    exact (hs.2 m hm_j).trans (hs₀_slice.2 m hm)

/-- Left child clade `{s ∈ U | splitCoord U hU ∉ s}` of an internal trie vertex `U`. -/
def trieLeft {k : ℕ} (U : Finset (Finset (Fin k))) (hU : 2 ≤ U.card) :
    Finset (Finset (Fin k)) :=
  U.filter fun s ↦ splitCoord U hU ∉ s

/-- Right child clade `{s ∈ U | splitCoord U hU ∈ s}` of an internal trie vertex `U`. -/
def trieRight {k : ℕ} (U : Finset (Finset (Fin k))) (hU : 2 ≤ U.card) :
    Finset (Finset (Fin k)) :=
  U.filter fun s ↦ splitCoord U hU ∈ s

private lemma trieLeft_eq_prefixSlice {k : ℕ} {S U : Finset (Finset (Fin k))}
    (hU_mem : U ∈ trieClades S) (hU2 : 2 ≤ U.card)
    {s₀ : Finset (Fin k)} (hs₀ : s₀ ∈ trieLeft U hU2) :
    trieLeft U hU2 = prefixSlice S ((splitCoord U hU2).1 + 1) s₀ := by
  let j := splitCoord U hU2
  have hj_eq : splitCoord U hU2 = j := rfl
  obtain ⟨hs₀U, hjs₀⟩ := Finset.mem_filter.mp hs₀
  have hU_eq := eq_prefixSlice_splitCoord hU_mem hU2 hs₀U
  ext s
  simp only [trieLeft, Finset.mem_filter, hj_eq]
  rw [hU_eq]
  simp only [prefixSlice, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hsS, hlt⟩, hjs⟩
    refine ⟨hsS, fun m hm ↦ ?_⟩
    by_cases hmj : m.1 < j.1
    · exact hlt m hmj
    · have heq : m = j := Fin.ext (by omega)
      subst heq
      exact ⟨fun h ↦ (hjs h).elim, fun h ↦ (hjs₀ h).elim⟩
  · rintro ⟨hsS, hle⟩
    refine ⟨⟨hsS, fun m hm ↦ hle m (by omega)⟩, ?_⟩
    intro hjs
    exact hjs₀ ((hle j (Nat.lt_succ_self j.1)).mp hjs)

private lemma trieRight_eq_prefixSlice {k : ℕ} {S U : Finset (Finset (Fin k))}
    (hU_mem : U ∈ trieClades S) (hU2 : 2 ≤ U.card)
    {s₁ : Finset (Fin k)} (hs₁ : s₁ ∈ trieRight U hU2) :
    trieRight U hU2 = prefixSlice S ((splitCoord U hU2).1 + 1) s₁ := by
  let j := splitCoord U hU2
  have hj_eq : splitCoord U hU2 = j := rfl
  obtain ⟨hs₁U, hjs₁⟩ := Finset.mem_filter.mp hs₁
  have hU_eq := eq_prefixSlice_splitCoord hU_mem hU2 hs₁U
  ext s
  simp only [trieRight, Finset.mem_filter, hj_eq]
  rw [hU_eq]
  simp only [prefixSlice, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hsS, hlt⟩, hjs⟩
    refine ⟨hsS, fun m hm ↦ ?_⟩
    by_cases hmj : m.1 < j.1
    · exact hlt m hmj
    · have heq : m = j := Fin.ext (by omega)
      subst heq
      exact ⟨fun _ ↦ hjs₁, fun _ ↦ hjs⟩
  · rintro ⟨hsS, hle⟩
    refine ⟨⟨hsS, fun m hm ↦ hle m (by omega)⟩, ?_⟩
    exact (hle j (Nat.lt_succ_self j.1)).mpr hjs₁

private lemma trieChildren_props {k : ℕ} {S U : Finset (Finset (Fin k))}
    (hU_mem : U ∈ trieClades S) (hU2 : 2 ≤ U.card) :
    trieLeft U hU2 ∈ trieClades S ∧
    trieRight U hU2 ∈ trieClades S ∧
    (trieLeft U hU2).Nonempty ∧
    (trieRight U hU2).Nonempty ∧
    trieLeft U hU2 ⊂ U ∧
    trieRight U hU2 ⊂ U ∧
    Disjoint (trieLeft U hU2) (trieRight U hU2) ∧
    trieLeft U hU2 ∪ trieRight U hU2 = U := by
  obtain ⟨⟨s₀, hs₀U, hjs₀⟩, ⟨s₁, hs₁U, hjs₁⟩⟩ := splitCoord_spec hU2
  have hs₀L : s₀ ∈ trieLeft U hU2 := Finset.mem_filter.mpr ⟨hs₀U, hjs₀⟩
  have hs₁R : s₁ ∈ trieRight U hU2 := Finset.mem_filter.mpr ⟨hs₁U, hjs₁⟩
  have hU_sub := (trieClade_nonempty_and_subset hU_mem).2
  have hL_eq := trieLeft_eq_prefixSlice hU_mem hU2 hs₀L
  have hR_eq := trieRight_eq_prefixSlice hU_mem hU2 hs₁R
  have hL_mem : trieLeft U hU2 ∈ trieClades S := by
    rw [hL_eq, mem_trieClades_iff]
    exact ⟨(splitCoord U hU2).1 + 1,
      Finset.mem_range.mpr (Nat.succ_lt_succ (splitCoord U hU2).2),
      s₀, hU_sub hs₀U, rfl⟩
  have hR_mem : trieRight U hU2 ∈ trieClades S := by
    rw [hR_eq, mem_trieClades_iff]
    exact ⟨(splitCoord U hU2).1 + 1,
      Finset.mem_range.mpr (Nat.succ_lt_succ (splitCoord U hU2).2),
      s₁, hU_sub hs₁U, rfl⟩
  have hL_ssub : trieLeft U hU2 ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ U, fun heq ↦ ?_⟩
    have hmem : s₁ ∈ trieLeft U hU2 := heq.symm ▸ hs₁U
    exact (Finset.mem_filter.mp hmem).2 hjs₁
  have hR_ssub : trieRight U hU2 ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ U, fun heq ↦ ?_⟩
    have hmem : s₀ ∈ trieRight U hU2 := heq.symm ▸ hs₀U
    exact hjs₀ (Finset.mem_filter.mp hmem).2
  have hdisj : Disjoint (trieLeft U hU2) (trieRight U hU2) := by
    rw [Finset.disjoint_left]
    intro s hsL hsR
    exact (Finset.mem_filter.mp hsL).2 (Finset.mem_filter.mp hsR).2
  have hunion : trieLeft U hU2 ∪ trieRight U hU2 = U := by
    ext s
    simp only [trieLeft, trieRight, Finset.mem_union, Finset.mem_filter]
    by_cases h : splitCoord U hU2 ∈ s
    · simp [h]
    · simp [h]
  exact ⟨hL_mem, hR_mem, ⟨s₀, hs₀L⟩, ⟨s₁, hs₁R⟩, hL_ssub, hR_ssub, hdisj, hunion⟩

/-- Compressed coordinate-split binary trie on `TrieVertex S`: an internal clade `U` (`2 ≤ U.card`)
has directed edges to `trieLeft U` and `trieRight U`. -/
def trieTree {k : ℕ} (S : Finset (Finset (Fin k))) : Digraph (TrieVertex S) where
  Adj U V := ∃ hU : 2 ≤ U.1.card, V.1 = trieLeft U.1 hU ∨ V.1 = trieRight U.1 hU

private def trieRoot {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty) : TrieVertex S :=
  ⟨S, root_mem_trieClades hS⟩

private lemma exists_trieParent {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty)
    (V : TrieVertex S) (hV : V ≠ trieRoot hS) :
    ∃ P : TrieVertex S,
      (trieTree S).Adj P V ∧
      ∀ Q : TrieVertex S, V.1 ⊂ Q.1 → P.1 ⊆ Q.1 := by
  classical
  let Sup : Finset (TrieVertex S) :=
    Finset.univ.filter fun U : TrieVertex S ↦ V.1 ⊂ U.1
  obtain ⟨hV_ne, hV_sub_S⟩ := trieClade_nonempty_and_subset V.2
  have hV_ne_S : V.1 ≠ S := fun heq ↦ hV (Subtype.ext heq)
  have hSup_ne : Sup.Nonempty :=
    ⟨trieRoot hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.ssubset_iff_subset_ne.mpr ⟨hV_sub_S, hV_ne_S⟩⟩⟩
  obtain ⟨P, hP_in, hP_min⟩ :=
    Finset.exists_min_image Sup (fun U : TrieVertex S ↦ U.1.card) hSup_ne
  have hVP : V.1 ⊂ P.1 := (Finset.mem_filter.mp hP_in).2
  have hP2 : 2 ≤ P.1.card := by
    have h1 : 1 ≤ V.1.card := Finset.one_le_card.mpr hV_ne
    have hlt : V.1.card < P.1.card := Finset.card_lt_card hVP
    omega
  obtain ⟨hL_mem, hR_mem, _, _, hL_ssub, hR_ssub, hdisj, hunion⟩ :=
    trieChildren_props P.2 hP2
  obtain ⟨v₀, hv₀V⟩ := hV_ne
  have hv₀_union : v₀ ∈ trieLeft P.1 hP2 ∪ trieRight P.1 hP2 := by
    rw [hunion]
    exact hVP.1 hv₀V
  have hadj_PV : (trieTree S).Adj P V := by
    refine ⟨hP2, ?_⟩
    rcases Finset.mem_union.mp hv₀_union with hv₀L | hv₀R
    · left
      have hinter_L : (V.1 ∩ trieLeft P.1 hP2).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀V, hv₀L⟩⟩
      rcases trieClades_laminar V.2 hL_mem hinter_L with hVL | hLV
      · by_contra hne_VL
        have hV_ssub_L : V.1 ⊂ trieLeft P.1 hP2 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hVL, hne_VL⟩
        have hL_in : (⟨trieLeft P.1 hP2, hL_mem⟩ : TrieVertex S) ∈ Sup :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV_ssub_L⟩
        have hle := hP_min ⟨trieLeft P.1 hP2, hL_mem⟩ hL_in
        dsimp only at hle
        have hlt := Finset.card_lt_card hL_ssub
        omega
      · by_contra hne_VL
        have hL_ssub_V : trieLeft P.1 hP2 ⊂ V.1 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hLV, Ne.symm hne_VL⟩
        obtain ⟨x, hxV, hx_not_L⟩ := Finset.exists_of_ssubset hL_ssub_V
        have hx_union : x ∈ trieLeft P.1 hP2 ∪ trieRight P.1 hP2 := by
          rw [hunion]
          exact hVP.1 hxV
        have hxR : x ∈ trieRight P.1 hP2 := (Finset.mem_union.mp hx_union).resolve_left hx_not_L
        have hinter_R : (V.1 ∩ trieRight P.1 hP2).Nonempty :=
          ⟨x, Finset.mem_inter.mpr ⟨hxV, hxR⟩⟩
        rcases trieClades_laminar V.2 hR_mem hinter_R with hVR | hRV
        · exact Finset.disjoint_left.mp hdisj hv₀L (hVR hv₀V)
        · have hP_sub_V : P.1 ⊆ V.1 := by
            rw [← hunion]
            exact Finset.union_subset hLV hRV
          have hlt := Finset.card_lt_card hVP
          have hle := Finset.card_le_card hP_sub_V
          omega
    · right
      have hinter_R : (V.1 ∩ trieRight P.1 hP2).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀V, hv₀R⟩⟩
      rcases trieClades_laminar V.2 hR_mem hinter_R with hVR | hRV
      · by_contra hne_VR
        have hV_ssub_R : V.1 ⊂ trieRight P.1 hP2 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hVR, hne_VR⟩
        have hR_in : (⟨trieRight P.1 hP2, hR_mem⟩ : TrieVertex S) ∈ Sup :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV_ssub_R⟩
        have hle := hP_min ⟨trieRight P.1 hP2, hR_mem⟩ hR_in
        dsimp only at hle
        have hlt := Finset.card_lt_card hR_ssub
        omega
      · by_contra hne_VR
        have hR_ssub_V : trieRight P.1 hP2 ⊂ V.1 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hRV, Ne.symm hne_VR⟩
        obtain ⟨x, hxV, hx_not_R⟩ := Finset.exists_of_ssubset hR_ssub_V
        have hx_union : x ∈ trieLeft P.1 hP2 ∪ trieRight P.1 hP2 := by
          rw [hunion]
          exact hVP.1 hxV
        have hxL : x ∈ trieLeft P.1 hP2 := (Finset.mem_union.mp hx_union).resolve_right hx_not_R
        have hinter_L : (V.1 ∩ trieLeft P.1 hP2).Nonempty :=
          ⟨x, Finset.mem_inter.mpr ⟨hxV, hxL⟩⟩
        rcases trieClades_laminar V.2 hL_mem hinter_L with hVL | hLV
        · exact Finset.disjoint_right.mp hdisj hv₀R (hVL hv₀V)
        · have hP_sub_V : P.1 ⊆ V.1 := by
            rw [← hunion]
            exact Finset.union_subset hLV hRV
          have hlt := Finset.card_lt_card hVP
          have hle := Finset.card_le_card hP_sub_V
          omega
  refine ⟨P, hadj_PV, fun Q hVQ ↦ ?_⟩
  have hinter_PQ : (P.1 ∩ Q.1).Nonempty :=
    ⟨v₀, Finset.mem_inter.mpr ⟨hVP.1 hv₀V, hVQ.1 hv₀V⟩⟩
  rcases trieClades_laminar P.2 Q.2 hinter_PQ with hPQ | hQP
  · exact hPQ
  · by_cases heq : Q = P
    · subst heq
      exact Finset.Subset.rfl
    · exfalso
      have hQ_in : Q ∈ Sup := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVQ⟩
      have hle : P.1.card ≤ Q.1.card := hP_min Q hQ_in
      have hQ_ssub_P : Q.1 ⊂ P.1 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hQP, fun h ↦ heq (Subtype.ext h)⟩
      have hlt := Finset.card_lt_card hQ_ssub_P
      omega

private noncomputable def trieParent {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty)
    (V : TrieVertex S) : TrieVertex S :=
  if hV : V ≠ trieRoot hS then (exists_trieParent hS V hV).choose else trieRoot hS

private lemma trieTree_adj_ssubset {k : ℕ} {S : Finset (Finset (Fin k))}
    {U V : TrieVertex S} (hUV : (trieTree S).Adj U V) :
    V.1 ⊂ U.1 := by
  obtain ⟨hU2, hL | hR⟩ := hUV
  · rw [hL]
    exact (trieChildren_props U.2 hU2).2.2.2.2.1
  · rw [hR]
    exact (trieChildren_props U.2 hU2).2.2.2.2.2.1

private lemma trieTree_adj_iff_parent {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty)
    (U V : TrieVertex S) :
    (trieTree S).Adj U V ↔ V ≠ trieRoot hS ∧ trieParent hS V = U := by
  constructor
  · intro hUV
    have hVU := trieTree_adj_ssubset hUV
    have hV_ne : V ≠ trieRoot hS := by
      intro hVr
      rw [hVr] at hVU
      change S ⊂ U.1 at hVU
      have hU_sub := (trieClade_nonempty_and_subset U.2).2
      have hlt := Finset.card_lt_card hVU
      have hle := Finset.card_le_card hU_sub
      omega
    refine ⟨hV_ne, ?_⟩
    dsimp only [trieParent]
    rw [dite_eq_left hV_ne]
    set P := (exists_trieParent hS V hV_ne).choose
    have hP_spec := (exists_trieParent hS V hV_ne).choose_spec
    have hPU : P.1 ⊆ U.1 := hP_spec.2 U hVU
    by_contra hne_PU
    have hP_ssub_U : P.1 ⊂ U.1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hPU, fun h ↦ hne_PU (Subtype.ext h)⟩
    obtain ⟨hU2, hVL | hVR⟩ := hUV
    · obtain ⟨hL_mem, _, _, _, _, _, hdisj, hunion⟩ := trieChildren_props U.2 hU2
      obtain ⟨v₀, hv₀V⟩ := (trieClade_nonempty_and_subset V.2).1
      have hv₀P : v₀ ∈ P.1 := (trieTree_adj_ssubset hP_spec.1).1 hv₀V
      have hinter_PL : (P.1 ∩ trieLeft U.1 hU2).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀P, hVL ▸ hv₀V⟩⟩
      rcases trieClades_laminar P.2 hL_mem hinter_PL with hPL | hLP
      · have hVP : V.1 ⊂ P.1 := trieTree_adj_ssubset hP_spec.1
        have hlt := Finset.card_lt_card hVP
        have hle := Finset.card_le_card (hVL ▸ hPL)
        omega
      · obtain ⟨x, hxP, hx_not_V⟩ := Finset.exists_of_ssubset (trieTree_adj_ssubset hP_spec.1)
        have hx_not_L : x ∉ trieLeft U.1 hU2 := hVL ▸ hx_not_V
        have hx_union : x ∈ trieLeft U.1 hU2 ∪ trieRight U.1 hU2 := by
          rw [hunion]
          exact hPU hxP
        have hxR : x ∈ trieRight U.1 hU2 := (Finset.mem_union.mp hx_union).resolve_left hx_not_L
        have hR_mem := (trieChildren_props U.2 hU2).2.1
        have hinter_PR : (P.1 ∩ trieRight U.1 hU2).Nonempty :=
          ⟨x, Finset.mem_inter.mpr ⟨hxP, hxR⟩⟩
        rcases trieClades_laminar P.2 hR_mem hinter_PR with hPR | hRP
        · exact Finset.disjoint_left.mp hdisj (hVL ▸ hv₀V) (hPR hv₀P)
        · have hU_sub_P : U.1 ⊆ P.1 := by
            rw [← hunion]
            exact Finset.union_subset hLP hRP
          have hlt := Finset.card_lt_card hP_ssub_U
          have hle := Finset.card_le_card hU_sub_P
          omega
    · obtain ⟨hL_mem, hR_mem, _, _, _, _, hdisj, hunion⟩ := trieChildren_props U.2 hU2
      obtain ⟨v₀, hv₀V⟩ := (trieClade_nonempty_and_subset V.2).1
      have hv₀P : v₀ ∈ P.1 := (trieTree_adj_ssubset hP_spec.1).1 hv₀V
      have hinter_PR : (P.1 ∩ trieRight U.1 hU2).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀P, hVR ▸ hv₀V⟩⟩
      rcases trieClades_laminar P.2 hR_mem hinter_PR with hPR | hRP
      · have hVP : V.1 ⊂ P.1 := trieTree_adj_ssubset hP_spec.1
        have hlt := Finset.card_lt_card hVP
        have hle := Finset.card_le_card (hVR ▸ hPR)
        omega
      · obtain ⟨x, hxP, hx_not_V⟩ := Finset.exists_of_ssubset (trieTree_adj_ssubset hP_spec.1)
        have hx_not_R : x ∉ trieRight U.1 hU2 := hVR ▸ hx_not_V
        have hx_union : x ∈ trieLeft U.1 hU2 ∪ trieRight U.1 hU2 := by
          rw [hunion]
          exact hPU hxP
        have hxL : x ∈ trieLeft U.1 hU2 := (Finset.mem_union.mp hx_union).resolve_right hx_not_R
        have hinter_PL : (P.1 ∩ trieLeft U.1 hU2).Nonempty :=
          ⟨x, Finset.mem_inter.mpr ⟨hxP, hxL⟩⟩
        rcases trieClades_laminar P.2 hL_mem hinter_PL with hPL | hLP
        · exact Finset.disjoint_right.mp hdisj (hVR ▸ hv₀V) (hPL hv₀P)
        · have hU_sub_P : U.1 ⊆ P.1 := by
            rw [← hunion]
            exact Finset.union_subset hLP hRP
          have hlt := Finset.card_lt_card hP_ssub_U
          have hle := Finset.card_le_card hU_sub_P
          omega
  · rintro ⟨hV_ne, rfl⟩
    dsimp only [trieParent]
    rw [dite_eq_left hV_ne]
    exact (exists_trieParent hS V hV_ne).choose_spec.1

private lemma trieTree_isRootedTree_and_acyclic {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS : S.Nonempty) :
    (trieTree S).IsRootedTree ∧ (trieTree S).toSimpleGraphInclusive.IsAcyclic := by
  have hrev2 : (trieTree S).reverse.reverse.IsRootedTree := by
    refine Digraph.isRootedTree_reverse_of_parentMap
      (trieTree S).reverse (trieRoot hS) (trieParent hS)
      (fun U ↦ S.card - U.1.card) ?_ ?_
    · intro U V
      exact trieTree_adj_iff_parent hS V U
    · intro U hU
      dsimp only [trieParent]
      rw [dite_eq_left hU]
      have hssub := trieTree_adj_ssubset (exists_trieParent hS U hU).choose_spec.1
      have hlt := Finset.card_lt_card hssub
      have hle_S := Finset.card_le_card
        (trieClade_nonempty_and_subset (exists_trieParent hS U hU).choose.2).2
      omega
  have hrt : (trieTree S).IsRootedTree := by simpa using hrev2
  exact ⟨hrt, hrt.isOrientedTree.2.2⟩

private lemma trieTree_reflTransGen_iff {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty)
    (U V : TrieVertex S) :
    ReflTransGen (trieTree S).Adj U V ↔ V.1 ⊆ U.1 := by
  constructor
  · intro hUV
    induction hUV with
    | refl => exact Finset.Subset.rfl
    | tail _ hBC ih => exact (trieTree_adj_ssubset hBC).1.trans ih
  · intro hsub
    have hrec : ∀ (n : ℕ) (B : TrieVertex S),
        U.1.card - B.1.card = n → B.1 ⊆ U.1 → ReflTransGen (trieTree S).Adj U B := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro B hdiff hBU
        by_cases heq : B = U
        · subst heq
          exact ReflTransGen.refl
        · have hB_ssub_U : B.1 ⊂ U.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hBU, fun h ↦ heq (Subtype.ext h)⟩
          have hB_ne_root : B ≠ trieRoot hS := by
            intro hBr
            rw [hBr] at hB_ssub_U
            change S ⊂ U.1 at hB_ssub_U
            have hle := Finset.card_le_card (trieClade_nonempty_and_subset U.2).2
            have hlt := Finset.card_lt_card hB_ssub_U
            omega
          have hadj_PB : (trieTree S).Adj (trieParent hS B) B :=
            (trieTree_adj_iff_parent hS _ _).mpr ⟨hB_ne_root, rfl⟩
          have hPU : (trieParent hS B).1 ⊆ U.1 := by
            dsimp only [trieParent]
            rw [dite_eq_left hB_ne_root]
            exact (exists_trieParent hS B hB_ne_root).choose_spec.2 U hB_ssub_U
          have hlt_BP := Finset.card_lt_card (trieTree_adj_ssubset hadj_PB)
          have hle_PU := Finset.card_le_card hPU
          have hsub_lt : U.1.card - (trieParent hS B).1.card < n := by omega
          exact (ih _ hsub_lt (trieParent hS B) rfl hPU).tail hadj_PB
    exact hrec _ V rfl hsub

private lemma trieTree_inDegree_root {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty) :
    (trieTree S).inDegree (trieRoot hS) = 0 := by
  rw [Digraph.inDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
  ext U
  simp [trieTree_adj_iff_parent hS]

private lemma trieTree_inDegree_of_ne_root {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS : S.Nonempty) {V : TrieVertex S} (hV : V ≠ trieRoot hS) :
    (trieTree S).inDegree V = 1 := by
  have heq : (trieTree S).inNeighborSet V = {trieParent hS V} := by
    ext U
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      trieTree_adj_iff_parent hS U V]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hV, h.symm⟩⟩
  rw [Digraph.inDegree_def, heq, Set.ncard_singleton]

private lemma trieTree_outDegree_of_card_one {k : ℕ} {S : Finset (Finset (Fin k))}
    {U : TrieVertex S} (hU1 : U.1.card = 1) :
    (trieTree S).outDegree U = 0 := by
  have hemp : (trieTree S).outNeighborSet U = ∅ := by
    ext V
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hU2, _⟩
    omega
  rw [Digraph.outDegree_def, hemp, Set.ncard_empty]

private lemma trieTree_outDegree_of_two_le {k : ℕ} {S : Finset (Finset (Fin k))}
    {U : TrieVertex S} (hU2 : 2 ≤ U.1.card) :
    (trieTree S).outDegree U = 2 := by
  obtain ⟨hL_mem, hR_mem, ⟨s₀, hs₀L⟩, _, _, _, hdisj, _⟩ := trieChildren_props U.2 hU2
  let cL : TrieVertex S := ⟨trieLeft U.1 hU2, hL_mem⟩
  let cR : TrieVertex S := ⟨trieRight U.1 hU2, hR_mem⟩
  have hne : cL ≠ cR := by
    intro heq
    have hval : trieLeft U.1 hU2 = trieRight U.1 hU2 := congrArg Subtype.val heq
    have hs₀R : s₀ ∈ trieRight U.1 hU2 := by
      rw [← hval]
      exact hs₀L
    exact Finset.disjoint_left.mp hdisj hs₀L hs₀R
  have hout : (trieTree S).outNeighborSet U = {cL, cR} := by
    ext V
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, trieTree]
    constructor
    · rintro ⟨_, hL | hR⟩
      · exact Or.inl (Subtype.ext hL)
      · exact Or.inr (Subtype.ext hR)
    · rintro (rfl | rfl)
      · exact ⟨hU2, Or.inl rfl⟩
      · exact ⟨hU2, Or.inr rfl⟩
  rw [Digraph.outDegree_def, hout, Set.ncard_pair hne]

private lemma card_trieVertex_ne_one_of_two_le {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS2 : 2 ≤ S.card) :
    Fintype.card (TrieVertex S) ≠ 1 := by
  intro h1
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := (Finset.one_lt_card (s := S)).mp (by omega)
  let v₁ : TrieVertex S := ⟨{s₁}, singleton_mem_trieClades hs₁⟩
  let v₂ : TrieVertex S := ⟨{s₂}, singleton_mem_trieClades hs₂⟩
  have hsub : Subsingleton (TrieVertex S) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have heq : ({s₁} : Finset (Finset (Fin k))) = {s₂} :=
    congrArg Subtype.val (Subsingleton.elim v₁ v₂)
  exact hne (Finset.singleton_injective heq)

/-- For any non-empty `S : Finset (Finset (Fin k))`, `trieTree S` is a binary phylogenetic tree. -/
theorem trieTree_isBinaryTree {k : ℕ} {S : Finset (Finset (Fin k))} (hS : S.Nonempty) :
    IsBinaryTree (trieTree S) := by
  obtain ⟨hrt, hacyc⟩ := trieTree_isRootedTree_and_acyclic hS
  refine ⟨⟨hrt.isAcyclic, ?_⟩, hacyc⟩
  by_cases hcard1 : Fintype.card (TrieVertex S) = 1
  · exact Or.inl hcard1
  · right
    have hS2 : 2 ≤ S.card := by
      have h1 : 1 ≤ S.card := Finset.one_le_card.mpr hS
      by_contra hlt
      have hS_eq1 : S.card = 1 := by omega
      obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS_eq1
      apply hcard1
      refine Fintype.card_eq_one_iff.mpr ⟨trieRoot hS, fun U ↦ ?_⟩
      obtain ⟨hU_ne, hU_sub⟩ := trieClade_nonempty_and_subset U.2
      have hx_s0 : ∀ z ∈ S, z = s₀ := fun z hz ↦ Finset.mem_singleton.mp (hs₀ ▸ hz)
      have hU_eq : U.1 = S := by
        ext x
        refine ⟨fun hx ↦ hU_sub hx, fun hx ↦ ?_⟩
        obtain ⟨y, hy⟩ := hU_ne
        have hx_eq : x = y := (hx_s0 x hx).trans (hx_s0 y (hU_sub hy)).symm
        exact hx_eq ▸ hy
      exact Subtype.ext hU_eq
    refine ⟨⟨trieRoot hS,
      ⟨trieTree_inDegree_root hS, trieTree_outDegree_of_two_le hS2⟩,
      fun Y ⟨hY_in, _⟩ ↦ ?_⟩, fun V ↦ ?_⟩
    · by_contra hne
      have h1 := trieTree_inDegree_of_ne_root hS hne
      omega
    · by_cases hVr : V = trieRoot hS
      · subst hVr
        exact Or.inl ⟨trieTree_inDegree_root hS, trieTree_outDegree_of_two_le hS2⟩
      · have hin1 := trieTree_inDegree_of_ne_root hS hVr
        have hV_pos : 1 ≤ V.1.card :=
          Finset.one_le_card.mpr (trieClade_nonempty_and_subset V.2).1
        by_cases hV2 : 2 ≤ V.1.card
        · exact Or.inr (Or.inr (Or.inl ⟨hin1, trieTree_outDegree_of_two_le hV2⟩))
        · have hV1 : V.1.card = 1 := by omega
          exact Or.inr (Or.inl ⟨hin1, trieTree_outDegree_of_card_one hV1⟩)

/-- `trieTree S` has no subdivision nodes. -/
theorem trieTree_hasNoSubdivisionNodes {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS : S.Nonempty) :
    HasNoSubdivisionNodes (trieTree S) := by
  rw [hasNoSubdivisionNodes_iff]
  rintro V ⟨hin1, hout1⟩
  by_cases hVr : V = trieRoot hS
  · subst hVr
    have h0 := trieTree_inDegree_root hS
    omega
  · have hV_pos : 1 ≤ V.1.card :=
      Finset.one_le_card.mpr (trieClade_nonempty_and_subset V.2).1
    by_cases hV2 : 2 ≤ V.1.card
    · have h2 := trieTree_outDegree_of_two_le hV2
      omega
    · have h0 := trieTree_outDegree_of_card_one (show V.1.card = 1 by omega)
      omega

private lemma trieTree_mem_leaves_iff {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS2 : 2 ≤ S.card) (V : TrieVertex S) :
    V ∈ networkLeaves (trieTree S) ↔ V.1.card = 1 := by
  have hS : S.Nonempty := Finset.one_le_card.mp (by omega)
  rw [mem_networkLeaves_iff_of_card_ne_one (card_trieVertex_ne_one_of_two_le hS2)]
  constructor
  · rintro ⟨_, hout0⟩
    have hV_pos : 1 ≤ V.1.card :=
      Finset.one_le_card.mpr (trieClade_nonempty_and_subset V.2).1
    by_cases hV2 : 2 ≤ V.1.card
    · have h2 := trieTree_outDegree_of_two_le hV2
      omega
    · omega
  · intro hV1
    have hVr : V ≠ trieRoot hS := by
      intro heq
      have hcard_eq : V.1.card = S.card := congrArg (fun X : TrieVertex S ↦ X.1.card) heq
      omega
    exact ⟨trieTree_inDegree_of_ne_root hS hVr, trieTree_outDegree_of_card_one hV1⟩

/-- Leaf character assignment on `trieTree S`: maps a singleton clade `{s}` to `s`. -/
def trieLeafChars {k : ℕ} {S : Finset (Finset (Fin k))} (V : TrieVertex S) : Finset (Fin k) :=
  V.1.biUnion id

private lemma mem_fitchLabeling_trieTree_iff {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS2 : 2 ≤ S.card) (U : TrieVertex S) (c : Fin k) :
    c ∈ fitchLabeling (trieTree S) trieLeafChars U ↔ ∀ s ∈ U.1, c ∈ s := by
  have hS : S.Nonempty := Finset.one_le_card.mp (by omega)
  rw [mem_fitchLabeling_iff]
  constructor
  · intro hall s hsU
    have hsS : s ∈ S := (trieClade_nonempty_and_subset U.2).2 hsU
    let W : TrieVertex S := ⟨{s}, singleton_mem_trieClades hsS⟩
    have hW_leaf : W ∈ networkLeaves (trieTree S) :=
      (trieTree_mem_leaves_iff hS2 W).mpr (Finset.card_singleton s)
    have hUW : ReflTransGen (trieTree S).Adj U W :=
      (trieTree_reflTransGen_iff hS U W).mpr (Finset.singleton_subset_iff.mpr hsU)
    have hcW := hall W hW_leaf hUW
    simpa [trieLeafChars, W] using hcW
  · intro hall W hW_leaf hUW
    have hW1 : W.1.card = 1 := (trieTree_mem_leaves_iff hS2 W).mp hW_leaf
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hW1
    have hsub : W.1 ⊆ U.1 := (trieTree_reflTransGen_iff hS U W).mp hUW
    have hsU : s ∈ U.1 := hsub (hs ▸ Finset.mem_singleton_self s)
    have hcs : c ∈ s := hall s hsU
    simpa [trieLeafChars, hs] using hcs

/-- Key Lemma 11 first-appearance bound: in `trieTree S`, character `c : Fin k` has at most
`2 ^ c.1` first-appearance nodes under the Fitch-labeling. -/
theorem trieTree_firstAppearance_card_le {k : ℕ} {S : Finset (Finset (Fin k))}
    (hS2 : 2 ≤ S.card) (c : Fin k) :
    (firstAppearanceFinset (trieTree S) (fitchLabeling (trieTree S) trieLeafChars) c).card ≤
      2 ^ c.1 := by
  classical
  have hS : S.Nonempty := Finset.one_le_card.mp (by omega)
  have hT : IsBinaryTree (trieTree S) := trieTree_isBinaryTree hS
  let lam := fitchLabeling (trieTree S) trieLeafChars
  let Ac := firstAppearanceFinset (trieTree S) lam c
  let rep : TrieVertex S → Finset (Fin k) := fun V ↦
    (trieClade_nonempty_and_subset V.2).1.choose
  have hrep_mem : ∀ V : TrieVertex S, rep V ∈ V.1 := fun V ↦
    (trieClade_nonempty_and_subset V.2).1.choose_spec
  let pref : TrieVertex S → (Fin c.1 → Bool) := fun V m ↦
    decide (⟨m.1, Nat.lt_trans m.2 c.2⟩ ∈ rep V)
  have hfa_slice : ∀ V ∈ Ac, ∃ d ≤ c.1 + 1, V.1 = prefixSlice S d (rep V) := by
    intro V hV
    have hfa : IsFirstAppearance (trieTree S) lam c V := mem_firstAppearanceFinset_iff.mp hV
    obtain ⟨P, hPV, hc_not_P⟩ := hfa.1
    have hc_V : c ∈ lam V := hfa.mem_self
    rw [mem_fitchLabeling_trieTree_iff hS2] at hc_V hc_not_P
    push Not at hc_not_P
    obtain ⟨s_no, hs_no_P, hc_not_sno⟩ := hc_not_P
    obtain ⟨hP2, hVL | hVR⟩ := hPV
    · have hrep_L : rep V ∈ trieLeft P.1 hP2 := hVL ▸ hrep_mem V
      have hrep_P : rep V ∈ P.1 := (Finset.mem_filter.mp hrep_L).1
      have hc_rep : c ∈ rep V := hc_V (rep V) (hrep_mem V)
      have hj_le_c : (splitCoord P.1 hP2).1 ≤ c.1 :=
        splitCoord_le_of_nonConst hP2 ⟨s_no, hs_no_P, hc_not_sno⟩ ⟨rep V, hrep_P, hc_rep⟩
      refine ⟨(splitCoord P.1 hP2).1 + 1, by omega, ?_⟩
      rw [hVL]
      exact trieLeft_eq_prefixSlice P.2 hP2 hrep_L
    · have hrep_R : rep V ∈ trieRight P.1 hP2 := hVR ▸ hrep_mem V
      have hrep_P : rep V ∈ P.1 := (Finset.mem_filter.mp hrep_R).1
      have hc_rep : c ∈ rep V := hc_V (rep V) (hrep_mem V)
      have hj_le_c : (splitCoord P.1 hP2).1 ≤ c.1 :=
        splitCoord_le_of_nonConst hP2 ⟨s_no, hs_no_P, hc_not_sno⟩ ⟨rep V, hrep_P, hc_rep⟩
      refine ⟨(splitCoord P.1 hP2).1 + 1, by omega, ?_⟩
      rw [hVR]
      exact trieRight_eq_prefixSlice P.2 hP2 hrep_R
  have hinj : Set.InjOn pref Ac := by
    intro V₁ hV₁ V₂ hV₂ heq
    by_contra hne
    obtain ⟨d₁, hd₁_le, hslice₁⟩ := hfa_slice V₁ hV₁
    have hc_V₁ : ∀ s ∈ V₁.1, c ∈ s :=
      (mem_fitchLabeling_trieTree_iff hS2 V₁ c).mp (mem_firstAppearanceFinset_iff.mp hV₁).mem_self
    have hc_V₂ : ∀ s ∈ V₂.1, c ∈ s :=
      (mem_fitchLabeling_trieTree_iff hS2 V₂ c).mp (mem_firstAppearanceFinset_iff.mp hV₂).mem_self
    have hrep₂_in_V₁ : rep V₂ ∈ V₁.1 := by
      rw [hslice₁]
      refine Finset.mem_filter.mpr
        ⟨(trieClade_nonempty_and_subset V₂.2).2 (hrep_mem V₂), fun m hm ↦ ?_⟩
      have hm_le : m.1 < c.1 + 1 := Nat.lt_of_lt_of_le hm hd₁_le
      by_cases hmc : m.1 < c.1
      · have hbit := congrFun heq ⟨m.1, hmc⟩
        dsimp only [pref] at hbit
        have hm_eq : (⟨m.1, Nat.lt_trans hmc c.2⟩ : Fin k) = m := Fin.ext rfl
        rw [hm_eq] at hbit
        exact decide_eq_decide.mp hbit.symm
      · have hm_eq_c : m = c := Fin.ext (by omega)
        subst hm_eq_c
        exact ⟨fun _ ↦ hc_V₁ (rep V₁) (hrep_mem V₁), fun _ ↦ hc_V₂ (rep V₂) (hrep_mem V₂)⟩
    have hinter : (V₁.1 ∩ V₂.1).Nonempty :=
      ⟨rep V₂, Finset.mem_inter.mpr ⟨hrep₂_in_V₁, hrep_mem V₂⟩⟩
    have hincomp := firstAppearance_pairwise_incomparable hT.isRootedTree.isRootedForest
      (mem_firstAppearanceFinset_iff.mp hV₁) (mem_firstAppearanceFinset_iff.mp hV₂) hne
    rcases trieClades_laminar V₁.2 V₂.2 hinter with h12 | h21
    · exact hincomp.2 ((trieTree_reflTransGen_iff hS V₂ V₁).mpr h12)
    · exact hincomp.1 ((trieTree_reflTransGen_iff hS V₁ V₂).mpr h21)
  calc
    Ac.card = (Ac.image pref).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin c.1 → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ c.1 := by simp

private lemma sum_two_pow_sub_one (k : ℕ) :
    ∑ i : Fin k, (2 ^ i.1 - 1) = 2 ^ k - k - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i - 1) k]
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, ih]
      clear ih
      have hpow_ge : m + 2 ≤ 2 ^ (m + 1) := by
        induction m with
        | zero => norm_num
        | succ r ihr =>
          calc
            r + 1 + 2 = (r + 2) + 1 := by omega
            _ ≤ 2 ^ (r + 1) + 2 ^ (r + 1) :=
              Nat.add_le_add ihr (Nat.one_le_pow _ 2 (by norm_num))
            _ = 2 ^ (r + 1 + 1) := by ring
      have hpow_step : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

private lemma empty_digraph_fin_one_isRootedTree :
    (⊥ : Digraph (Fin 1)).IsRootedTree := by
  have hrev2 : (⊥ : Digraph (Fin 1)).reverse.reverse.IsRootedTree := by
    refine Digraph.isRootedTree_reverse_of_parentMap
      (⊥ : Digraph (Fin 1)).reverse 0 (fun _ ↦ 0) (fun _ ↦ 0) ?_ ?_
    · intro u v
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      simp
    · intro u hu
      exact (hu (Subsingleton.elim u 0)).elim
  simpa using hrev2

/-- Lemma 11: for any non-empty taxon family `S ⊆ 2^𝒞` on `k` characters
in which every character `c : Fin k` appears in at least one taxon of `S`, there exists a
time-consistent tree-based network `G` with at most `2^k - k - 1` transfer edges and a `𝒞`-labeling
`l` explaining `S` whose restriction to `L(G)` is an exact bijection onto `S`. -/
theorem exists_ptn_reconstruction_upper_bound_on_taxa (k : ℕ) (S : Finset (Finset (Fin k)))
    (hS : S.Nonempty) (hchar : ∀ c : Fin k, ∃ s ∈ S, c ∈ s) :
    ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
      (l : CharLabeling (Fin n) (Fin k)),
      IsTimeConsistentMap G τ ∧
      G.transfer.arcCount ≤ 2 ^ k - k - 1 ∧
      Explains G l l ∧
      (∀ u ∈ networkLeaves G.digraph, l u ∈ S) ∧
      (∀ s ∈ S, ∃! u ∈ networkLeaves G.digraph, l u = s) := by
  classical
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  by_cases hS2 : 2 ≤ S.card
  · have hT : IsBinaryTree (trieTree S) := trieTree_isBinaryTree hS
    have hT_noSub : HasNoSubdivisionNodes (trieTree S) := trieTree_hasNoSubdivisionNodes hS
    let lam := fitchLabeling (trieTree S) trieLeafChars
    have hnonempty_char : ∀ c : Fin k, ∃ V : TrieVertex S, c ∈ lam V := by
      intro c
      obtain ⟨s, hsS, hcs⟩ := hchar c
      let W : TrieVertex S := ⟨{s}, singleton_mem_trieClades hsS⟩
      have hW_leaf : W ∈ networkLeaves (trieTree S) :=
        (trieTree_mem_leaves_iff hS2 W).mpr (Finset.card_singleton s)
      refine ⟨W, ?_⟩
      dsimp only [lam]
      rw [fitchLabeling_eq_on_leaves hT trieLeafChars hW_leaf]
      simpa [trieLeafChars, W] using hcs
    obtain ⟨out, hbase, htc, hpres, hexp_fn, harc⟩ :=
      exists_greedy_tree_completion hT hT_noSub trieLeafChars lam
        (fitchLabeling_isNoLoss (trieTree S) trieLeafChars)
        (fun V hV ↦ fitchLabeling_eq_on_leaves hT trieLeafChars hV)
        hnonempty_char
    have hexp : Explains out.net out.labeling out.labeling := by
      refine hexp_fn out.labeling fun W hW ↦ ?_
      rw [hpres W]
      exact fitchLabeling_eq_on_leaves hT trieLeafChars hW
    have harc_bound : out.net.transfer.arcCount ≤ 2 ^ k - k - 1 := by
      refine le_trans harc ?_
      rw [← sum_two_pow_sub_one k]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hle : (firstAppearanceFinset (trieTree S) lam c).card ≤ 2 ^ c.1 :=
        trieTree_firstAppearance_card_le hS2 c
      omega
    have hleaf_range : ∀ u ∈ networkLeaves out.net.digraph, u ∈ Set.range out.baseEmb := by
      intro u hu_leaf
      by_contra hnot
      have hsub := hbase.2.2.2.2 u hnot
      rw [mem_subdivisionNodes_iff] at hsub
      by_cases hcard1 : Fintype.card (Fin out.numVerts) = 1
      · have hsub1 : Subsingleton (Fin out.numVerts) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        exact hnot ⟨trieRoot hS, Subsingleton.elim _ _⟩
      · rw [mem_networkLeaves_iff_of_card_ne_one hcard1] at hu_leaf
        have hsupp_zero : out.net.support.outDegree u = 0 := by
          rw [Digraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
          rw [Digraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _)] at hu_leaf
          ext w
          simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hadj
          have hmem : w ∈ out.net.digraph.outNeighborSet u := Or.inl hadj
          rw [hu_leaf.2] at hmem
          exact hmem
        omega
    have hl_in_S : ∀ u ∈ networkLeaves out.net.digraph, out.labeling u ∈ S := by
      intro u hu_leaf
      obtain ⟨W, rfl⟩ := hleaf_range u hu_leaf
      have hW_leaf : W ∈ networkLeaves (trieTree S) := by
        rw [← out.net.leaves_eq] at hu_leaf
        exact (hbase.2.2.1 W).mpr hu_leaf
      have hW1 : W.1.card = 1 := (trieTree_mem_leaves_iff hS2 W).mp hW_leaf
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hW1
      have hsS : s ∈ S :=
        (trieClade_nonempty_and_subset W.2).2 (hs ▸ Finset.mem_singleton_self s)
      have hl_eq : out.labeling (out.baseEmb W) = s := by
        rw [hpres W]
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT trieLeafChars hW_leaf]
        simp [trieLeafChars, hs]
      exact hl_eq ▸ hsS
    have hbij : ∀ s ∈ S, ∃! u ∈ networkLeaves out.net.digraph, out.labeling u = s := by
      intro s hsS
      let W_s : TrieVertex S := ⟨{s}, singleton_mem_trieClades hsS⟩
      have hWs_leaf : W_s ∈ networkLeaves (trieTree S) :=
        (trieTree_mem_leaves_iff hS2 W_s).mpr (Finset.card_singleton s)
      have hu_leaf : out.baseEmb W_s ∈ networkLeaves out.net.digraph := by
        rw [← out.net.leaves_eq]
        exact (hbase.2.2.1 W_s).mp hWs_leaf
      have hlu : out.labeling (out.baseEmb W_s) = s := by
        rw [hpres W_s]
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT trieLeafChars hWs_leaf]
        simp [trieLeafChars, W_s]
      refine ⟨out.baseEmb W_s, ⟨hu_leaf, hlu⟩, ?_⟩
      rintro u ⟨hu'_leaf, hlu'⟩
      obtain ⟨W, rfl⟩ := hleaf_range u hu'_leaf
      have hW_leaf : W ∈ networkLeaves (trieTree S) := by
        rw [← out.net.leaves_eq] at hu'_leaf
        exact (hbase.2.2.1 W).mpr hu'_leaf
      have hW1 : W.1.card = 1 := (trieTree_mem_leaves_iff hS2 W).mp hW_leaf
      obtain ⟨s', hs'⟩ := Finset.card_eq_one.mp hW1
      have hl_W : out.labeling (out.baseEmb W) = s' := by
        rw [hpres W]
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT trieLeafChars hW_leaf]
        simp [trieLeafChars, hs']
      have hs_eq : s' = s := hl_W.symm.trans hlu'
      have hW_eq : W = W_s := Subtype.ext (hs'.trans (hs_eq ▸ rfl))
      rw [hW_eq]
    exact ⟨out.numVerts, out.net, out.timeMap, out.labeling, htc, harc_bound, hexp, hl_in_S, hbij⟩
  · have hS1 : S.card = 1 := by omega
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS1
    let G₀ : TreeBasedNetwork (Fin 1) := {
      support := ⊥
      transfer := ⊥
      disjoint_edges := disjoint_bot_right
      isBinaryNetwork_digraph := ⟨fun _ hv ↦ by
        obtain ⟨_, h1 | h2, _⟩ := TransGen.head'_iff.mp hv
        · exact h1.elim
        · exact h2.elim,
        Or.inl (Fintype.card_fin 1)⟩
      no_subdivision_digraph := by
        rw [hasNoSubdivisionNodes_iff]
        intro v ⟨hin, _⟩
        have h0 : ((⊥ ⊔ ⊥ : Digraph (Fin 1))).inDegree v = 0 := by
          rw [Digraph.inDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
          ext u
          simp
        omega
      isRootedTree_support := empty_digraph_fin_one_isRootedTree
      leaves_eq := by simp
    }
    let τ₀ : Fin 1 → ℝ := fun _ ↦ 0
    let l₀ : CharLabeling (Fin 1) (Fin k) := fun _ ↦ s₀
    have htc₀ : IsTimeConsistentMap G₀ τ₀ := ⟨fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩
    have harc₀ : G₀.transfer.arcCount ≤ 2 ^ k - k - 1 := by
      have h0 : G₀.transfer.arcCount = 0 := by
        rw [Digraph.arcCount_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext p
        simp [G₀]
      omega
    have hexp₀ : Explains G₀ l₀ l₀ := by
      refine ⟨fun _ _ ↦ rfl, fun _ _ h ↦ h.elim, fun c ↦ ?_⟩
      obtain ⟨s, hs, hcs⟩ := hchar c
      rw [hs₀, Finset.mem_singleton] at hs
      subst hs
      have h0_mem : (0 : Fin 1) ∈ charVerts l₀ c := hcs
      refine ⟨0, ⟨h0_mem, fun u hu ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y 0⟩
      have hu0 : (⟨u, hu⟩ : charVerts l₀ c) = ⟨0, h0_mem⟩ :=
        Subtype.ext (Subsingleton.elim u 0)
      rw [hu0]
    have hleaves_univ : networkLeaves G₀.digraph = Set.univ :=
      networkLeaves_eq_univ_of_card_eq_one (Fintype.card_fin 1)
    refine ⟨1, G₀, τ₀, l₀, htc₀, harc₀, hexp₀, ?_, ?_⟩
    · intro _ _
      rw [hs₀]
      exact Finset.mem_singleton_self s₀
    · intro s hs
      rw [hs₀, Finset.mem_singleton] at hs
      subst hs
      refine ⟨0, ⟨by simp [hleaves_univ], rfl⟩, fun u _ ↦ Subsingleton.elim u 0⟩

/-- Explicit `IsPTNTaxa` / `ExplainsTaxa` formulation of Lemma 11:
constructs an explicit `𝒮`-map equivalence `σ : networkLeaves G.digraph ≃ {s // s ∈ S}` and a
time-consistent PTN `(G, σ)` with at most `2^k - k - 1` transfer edges. -/
theorem exists_ptnTaxa_reconstruction_upper_bound (k : ℕ) (S : Finset (Finset (Fin k)))
    (hS : S.Nonempty) (hchar : ∀ c : Fin k, ∃ s ∈ S, c ∈ s) :
    ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
      (σ : networkLeaves G.digraph ≃ {s // s ∈ S})
      (l : CharLabeling (Fin n) (Fin k)),
      IsTimeConsistentMap G τ ∧
      G.transfer.arcCount ≤ 2 ^ k - k - 1 ∧
      ExplainsTaxa G σ Subtype.val l ∧
      IsPTNTaxa G σ Subtype.val := by
  classical
  obtain ⟨n, G, τ, l, htc, harc, hexp, hl_mem, hbij⟩ :=
    exists_ptn_reconstruction_upper_bound_on_taxa k S hS hchar
  let f : networkLeaves G.digraph → {s // s ∈ S} := fun u ↦ ⟨l u.1, hl_mem u.1 u.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ heq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · have hl_eq : l u₁.1 = l u₂.1 := congrArg Subtype.val heq
      have hu_eq := (hbij (l u₁.1) (hl_mem u₁.1 u₁.2)).unique ⟨u₁.2, rfl⟩ ⟨u₂.2, hl_eq.symm⟩
      exact Subtype.ext hu_eq
    · obtain ⟨u, ⟨hu_leaf, hlu⟩, _⟩ := hbij s hs
      exact ⟨⟨u, hu_leaf⟩, Subtype.ext hlu⟩
  let σ : networkLeaves G.digraph ≃ {s // s ∈ S} := Equiv.ofBijective f hf_bij
  have hexp_taxa : ExplainsTaxa G σ Subtype.val l := by
    refine ⟨fun v hv ↦ ?_, hexp.2.1, hexp.2.2⟩
    dsimp only
    rw [dite_eq_left hv]
    rfl
  exact ⟨n, G, τ, σ, l, htc, harc, hexp_taxa, ⟨l, hexp_taxa⟩⟩

end CoordinateSplitTrie

end Papers.arxiv_2312_02962
