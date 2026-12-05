module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.ColonyDominion
public import Papers.arxiv_2307_05216.KernelNetwork

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Suffixing Words, Fixing Sets, and Complexity of Prefix and Suffix Words

Formalization of Proposition 3 (with source erratum repair and counterexample), Corollary 1,
Theorem 2, and Proposition 4 of Maximilien Gadouleau and David C. Kutner, *"Words fixing the
kernel network and maximum independent sets in graphs"* (`arXiv:2307.05216v1`).

## Main declarations

- **Proposition 3 (repaired) and counterexample**:
  `Papers.arxiv_2307_05216.suffixes_iff_isStrongNonDominion`,
  `Papers.arxiv_2307_05216.suffixes_iff_isNonDominion_of_isVertexCover`,
  `Papers.arxiv_2307_05216.erratum_proposition_suffix_counterexample`.
- **Proposition 4 (characterization of fixing sets)**:
  `Papers.arxiv_2307_05216.Fixes.prefixes`,
  `Papers.arxiv_2307_05216.Fixes.suffixes`,
  `Papers.arxiv_2307_05216.fixes_append_self_iff_of_visited_eq`,
  `Papers.arxiv_2307_05216.proposition_fixing_sets_of_finite`,
  `Papers.arxiv_2307_05216.proposition_fixing_sets`.
- **Graph-word decision encoding and complexity of Prefix and Suffix**:
  `Papers.arxiv_2307_05216.GraphWordInstance`,
  `Papers.arxiv_2307_05216.wordBits`,
  `Papers.arxiv_2307_05216.encodeGraphWord`,
  `Papers.arxiv_2307_05216.encodeGraphWord_injective`,
  `Papers.arxiv_2307_05216.prefixWordLanguage`,
  `Papers.arxiv_2307_05216.suffixWordLanguage`,
  `Papers.arxiv_2307_05216.corollary_complexity_prefix`,
  `Papers.arxiv_2307_05216.suffixWordLanguage_inCoNP`,
  `Papers.arxiv_2307_05216.colonyToSuffixWord`,
  `Papers.arxiv_2307_05216.theorem_complexity_suffix`.

## Source correspondence

- Corollary 1 (`\label{corollary:complexity_prefix}`, line 337):
  `corollary_complexity_prefix`.
- Proposition 3 (`\label{proposition:suffix}`, line 360):
  `suffixes_iff_isStrongNonDominion`, `suffixes_iff_isNonDominion_of_isVertexCover`,
  `erratum_proposition_suffix_counterexample`.
- Theorem 2 (`\label{theorem:complexity_suffix}`, line 375):
  `theorem_complexity_suffix`.
- Proposition 4 (`\label{proposition:fixing_sets}`, line 387):
  `proposition_fixing_sets_of_finite`, `proposition_fixing_sets`.

## Formalization Notes

Proposition 3 (`\label{proposition:suffix}`, line 363 of `arXiv:2307.05216v1`) asserts
`Suffixes G w ↔ IsNonDominion G (visited w)` for all graphs `G` and words `w`. On `G = K_3`
(`⊤ : SimpleGraph (Fin 3)`) and `w = [1]`, `{1}` is a dominion (witnessed by `v = 0` and
`I = {2}`), yet `[1]` suffixes `K(K_3)` (`erratum_proposition_suffix_counterexample`). The sharp
exact equivalence is `Suffixes G w ↔ IsStrongNonDominion G (visited w)`
(`suffixes_iff_isStrongNonDominion`), which coincides with `IsNonDominion` whenever `[w]` is a
vertex cover of `G` (`suffixes_iff_isNonDominion_of_isVertexCover`).
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph Computability

/-! ### 1. Proposition 3 (Repaired) and Source Erratum Counterexample -/

section SuffixCharacterization

variable {V : Type*}

/-- Sharp exact characterization of suffixing words: `w` suffixes $\mathrm{K}(G)$ if and only if
`visited w` is a **strong non-dominion** of `G` (meaning no `v ∉ visited w` and independent set
`I` disjoint from `G.closedNeighborSet v` satisfy `visited w ∩ G.neighborSet v ⊆ N(I)`). -/
theorem suffixes_iff_isStrongNonDominion (G : SimpleGraph V) (w : List V) :
    Suffixes G w ↔ IsStrongNonDominion G (visited w) := by
  rw [suffixes_iff, isStrongNonDominion_iff, isStrongDominion_iff]
  constructor
  · rintro hsuf ⟨v, hv, I, hdisj, hIind, hIsub⟩
    let x := ofSet I
    have hx : G.IsIndepSet (ones x) := by simpa [x] using hIind
    let y := updateWord (kernelNet G) w x
    have hy : G.IsIndepDominatingSet (ones y) := hsuf x hx
    have hv_not_y : v ∉ ones y := by
      rw [mem_ones_iff, show y v = x v from updateWord_apply_of_not_mem_visited hv]
      simp only [x, ofSet_apply_eq_true_iff]
      exact fun hvI ↦ Set.disjoint_left.mp hdisj hvI (G.self_mem_closedNeighborSet v)
    obtain ⟨u, hu_y, hadj_vu⟩ := hy.isDominatingSet v hv_not_y
    by_cases huw : u ∈ visited w
    · have hu_mem : u ∈ visited w ∩ G.neighborSet v := ⟨huw, hadj_vu⟩
      obtain ⟨i, hiI, hadj_iu⟩ := (G.mem_setNeighborSet I u).mp (hIsub hu_mem)
      have hi_x : i ∈ ones x := by simp [x, hiI]
      have hi_y : i ∈ ones y := ones_subset_ones_updateWord_kernelNet hx w hi_x
      exact hy.isIndepSet hi_y hu_y (G.ne_of_adj hadj_iu) hadj_iu
    · have hu_x : u ∈ ones x := by
        rw [mem_ones_iff, ← updateWord_apply_of_not_mem_visited huw (F := kernelNet G) (x := x)]
        exact hu_y
      have huI : u ∈ I := by simpa [x] using hu_x
      exact Set.disjoint_left.mp hdisj huI ((G.mem_closedNeighborSet v u).mpr (Or.inr hadj_vu))
  · intro hnot x hx
    by_contra hbad
    let y := updateWord (kernelNet G) w x
    have hy_ind : G.IsIndepSet (ones y) := isIndepSet_ones_updateWord_kernelNet hx w
    have hy_not_dom : ¬ G.IsDominatingSet (ones y) := fun hdom ↦ hbad ⟨hy_ind, hdom⟩
    rw [isDominatingSet_iff] at hy_not_dom
    push Not at hy_not_dom
    obtain ⟨v, hv_not_y, hno_adj⟩ := hy_not_dom
    have hv_not_w : v ∉ visited w := by
      intro hv_w
      rcases exists_mem_ones_updateWord_kernelNet_of_mem_visited hx hv_w with hv_y | ⟨u, hu_y, h⟩
      · exact hv_not_y hv_y
      · exact hno_adj u hu_y h
    refine hnot ⟨v, hv_not_w, ones y, ?_, hy_ind, ?_⟩
    · rw [Set.disjoint_left]
      intro u hu_y huv
      rcases (G.mem_closedNeighborSet v u).mp huv with rfl | hadj
      · exact hv_not_y hu_y
      · exact hno_adj u hu_y hadj
    · intro u ⟨huw, hadj_vu⟩
      rcases exists_mem_ones_updateWord_kernelNet_of_mem_visited hx huw with hu_y | ⟨i, hi_y, hadj⟩
      · exact False.elim (hno_adj u hu_y hadj_vu)
      · exact (G.mem_setNeighborSet (ones y) u).mpr ⟨i, hi_y, hadj.symm⟩

/-- On any vertex cover `[w]` of `G`, suffixing $\mathrm{K}(G)$ coincides with `[w]` being a
non-dominion of `G`. -/
theorem suffixes_iff_isNonDominion_of_isVertexCover {G : SimpleGraph V} {w : List V}
    (hvc : G.IsVertexCover (visited w)) :
    Suffixes G w ↔ IsNonDominion G (visited w) := by
  rw [suffixes_iff_isStrongNonDominion, isStrongNonDominion_iff, isNonDominion_iff,
    isStrongDominion_iff_isDominion_of_isVertexCover hvc]

/-- Counterexample to Proposition 3 (`\label{proposition:suffix}` in `arXiv:2307.05216v1`):
on $K_3$ (`⊤ : SimpleGraph (Fin 3)`), the single-vertex word `[1]` suffixes $\mathrm{K}(K_3)$
yet its visited set `{1}` is a dominion (hence not a non-dominion), witnessed by `v = 0` and
`I = {2}` (which colonizes `{1} ∩ N(0)` in `K_3 - 0`). -/
theorem erratum_proposition_suffix_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : List (Fin 3) := [1]
    Suffixes G w ∧ ¬ IsNonDominion G (visited w) := by
  dsimp only
  refine ⟨(suffixes_iff_isStrongNonDominion (⊤ : SimpleGraph (Fin 3)) [1]).mpr ?_, ?_⟩
  · rintro ⟨v, hv, I, hdisj, _, hsub⟩
    have hv1 : v ≠ 1 := fun h ↦ hv (by simp [h])
    have hI_emp : I = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro huI
      refine Set.disjoint_left.mp hdisj huI ?_
      rw [(⊤ : SimpleGraph (Fin 3)).mem_closedNeighborSet v u]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (Ne.symm huv)
    have h1_mem : (1 : Fin 3) ∈ visited [1] ∩ (⊤ : SimpleGraph (Fin 3)).neighborSet v :=
      ⟨by simp, hv1⟩
    obtain ⟨z, hzI, _⟩ := ((⊤ : SimpleGraph (Fin 3)).mem_setNeighborSet I 1).mp (hsub h1_mem)
    rw [hI_emp] at hzI
    exact hzI
  · rw [isNonDominion_iff, not_not, isDominion_iff]
    refine ⟨0, by simp, {2}, by simp, Set.pairwise_singleton _ _, fun u ⟨hu1, _⟩ ↦ ?_⟩
    have hu_eq : u = 1 := by simpa using hu1
    subst hu_eq
    exact ((⊤ : SimpleGraph (Fin 3)).mem_setNeighborSet {2} 1).mpr
      ⟨2, Set.mem_singleton 2, by decide⟩

end SuffixCharacterization

/-! ### 2. Proposition 4: Characterization of Fixing Sets -/

section FixingSets

variable {V : Type*}

/-- Every word fixing $\mathrm{K}(G)$ prefixes $\mathrm{K}(G)$. -/
theorem Fixes.prefixes {G : SimpleGraph V} {w : List V} (h : Fixes (kernelNet G) w) :
    Prefixes G w :=
  fun x ↦ (mem_fixedPoints_kernelNet_iff_isIndepDominatingSet.mp (h x)).isIndepSet

/-- Every word fixing $\mathrm{K}(G)$ suffixes $\mathrm{K}(G)$. -/
theorem Fixes.suffixes {G : SimpleGraph V} {w : List V} (h : Fixes (kernelNet G) w) :
    Suffixes G w :=
  fun y _ ↦ mem_fixedPoints_kernelNet_iff_isIndepDominatingSet.mp (h y)

/-- For any word `w` with `[w] = S`, the doubled word `w ++ w` fixes $\mathrm{K}(G)$ if and only if
`S` is both a vertex cover and a non-dominion of `G`. -/
theorem fixes_append_self_iff_of_visited_eq {G : SimpleGraph V} {S : Set V} {w : List V}
    (hw : visited w = S) :
    Fixes (kernelNet G) (w ++ w) ↔ G.IsVertexCover S ∧ IsNonDominion G S := by
  have hww : visited (w ++ w) = S := by rw [visited_append, hw, Set.union_self]
  constructor
  · intro hfix
    have hvc : G.IsVertexCover S := hww ▸ (proposition_prefix G (w ++ w)).mp hfix.prefixes
    have hsuf : Suffixes G (w ++ w) := hfix.suffixes
    rw [suffixes_iff_isNonDominion_of_isVertexCover (hww.symm ▸ hvc), hww] at hsuf
    exact ⟨hvc, hsuf⟩
  · rintro ⟨hvc, hnd⟩
    have hp : Prefixes G w := (proposition_prefix G w).mpr (hw.symm ▸ hvc)
    have hs : Suffixes G w :=
      (suffixes_iff_isNonDominion_of_isVertexCover (hw.symm ▸ hvc)).mpr (hw.symm ▸ hnd)
    exact Fixes.of_prefixes_append_suffixes hp hs

/-- **Proposition 4** for any finite subset `S : Set V`:
existence of a fixing word with visited set `S`, fixing by every double pass `wp ++ ws` over `S`,
and being both a vertex cover and a non-dominion of `G` are pairwise equivalent. -/
theorem proposition_fixing_sets_of_finite {G : SimpleGraph V} {S : Set V} (hS : S.Finite) :
    List.TFAE [
      ∃ w : List V, visited w = S ∧ Fixes (kernelNet G) w,
      ∀ wp ws : List V, visited wp = S → visited ws = S → Fixes (kernelNet G) (wp ++ ws),
      G.IsVertexCover S ∧ IsNonDominion G S
    ] := by
  tfae_have 2 → 1 := by
    intro hall
    let w : List V := hS.toFinset.toList
    have hw : visited w = S := by
      ext v
      simp [w]
    exact ⟨w ++ w, by rw [visited_append, hw, Set.union_self], hall w w hw hw⟩
  tfae_have 1 → 3 := by
    rintro ⟨w, hw, hfix⟩
    have hvc : G.IsVertexCover S := hw ▸ (proposition_prefix G w).mp hfix.prefixes
    have hsuf : Suffixes G w := hfix.suffixes
    rw [suffixes_iff_isNonDominion_of_isVertexCover (hw.symm ▸ hvc), hw] at hsuf
    exact ⟨hvc, hsuf⟩
  tfae_have 3 → 2 := by
    rintro ⟨hvc, hnd⟩ wp ws hwp hws
    have hp : Prefixes G wp := (proposition_prefix G wp).mpr (hwp.symm ▸ hvc)
    have hs : Suffixes G ws :=
      (suffixes_iff_isNonDominion_of_isVertexCover (hws.symm ▸ hvc)).mpr (hws.symm ▸ hnd)
    exact Fixes.of_prefixes_append_suffixes hp hs
  tfae_finish

/-- **Proposition 4** on finite vertex types. -/
theorem proposition_fixing_sets [Finite V] (G : SimpleGraph V) (S : Set V) :
    List.TFAE [
      ∃ w : List V, visited w = S ∧ Fixes (kernelNet G) w,
      ∀ wp ws : List V, visited wp = S → visited ws = S → Fixes (kernelNet G) (wp ++ ws),
      G.IsVertexCover S ∧ IsNonDominion G S
    ] :=
  proposition_fixing_sets_of_finite (Set.toFinite S)

end FixingSets

/-! ### 3. Canonical Encoding of Graph-Word Decision Instances -/

section GraphWordEncoding

/-- Canonical decision instance pairing a finite simple graph `graph : SimpleGraph.FinGraph` with a
word `word : List (Fin graph.1)` over its vertex set. -/
@[ext]
structure GraphWordInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Word of vertices over `Fin graph.1`. -/
  word : List (Fin graph.1)

/-- One-hot Boolean encoding of `I.word` of length `I.word.length * I.graph.1`: each letter
`v : Fin I.graph.1` is represented by a length-`I.graph.1` block with `true` at index `v.1`. -/
@[expose] def wordBits (I : GraphWordInstance) : List Bool :=
  I.word.flatMap fun v ↦ (List.finRange I.graph.1).map fun u ↦ decide (u = v)

lemma wordBits_def (I : GraphWordInstance) :
    wordBits I = I.word.flatMap fun v ↦ (List.finRange I.graph.1).map fun u ↦ decide (u = v) :=
  rfl

@[simp, grind =]
lemma length_wordBits (I : GraphWordInstance) :
    (wordBits I).length = I.word.length * I.graph.1 := by
  simp [wordBits_def, List.length_flatMap, List.sum_replicate]

private lemma getElem?_flatMap_const_fw {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_fw hf as k j hj

private lemma encodeFinGraph_getD_entry_fw (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_fw (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range_fw {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_fw {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- Indexed bit lookup in `wordBits I`: entry `i * I.graph.1 + u.1` equals `decide (u = I.word[i])`
whenever `i < I.word.length`. -/
theorem wordBits_getD_entry (I : GraphWordInstance) {i : ℕ} (hi : i < I.word.length)
    (u : Fin I.graph.1) :
    (wordBits I).getD (i * I.graph.1 + u.1) false = decide (u = I.word[i]) := by
  rw [List.getD_eq_getElem?_getD, wordBits_def]
  rw [getElem?_flatMap_const_fw (m := I.graph.1) (fun _ ↦ by simp) I.word i u.1 u.2]
  simp [hi, u.2]

/-- Canonical finite-alphabet list encoding of `I : GraphWordInstance`, pairing
`SimpleGraph.encodeFinGraph I.graph` with `wordBits I`. -/
@[expose] noncomputable def encodeGraphWord (I : GraphWordInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool) (I.graph, wordBits I)

lemma encodeGraphWord_def (I : GraphWordInstance) :
    encodeGraphWord I =
      encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
        (I.graph, wordBits I) := rfl

@[simp, grind =]
lemma length_encodeGraphWord (I : GraphWordInstance) :
    (encodeGraphWord I).length = I.graph.1 * I.graph.1 + I.word.length * I.graph.1 := by
  simp [encodeGraphWord_def]

/-- `encodeGraphWord` is injective on `GraphWordInstance`. -/
theorem encodeGraphWord_injective : Function.Injective encodeGraphWord := by
  rintro ⟨⟨n₁, G₁⟩, w₁⟩ ⟨⟨n₂, G₂⟩, w₂⟩ h
  have hG : SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ = SimpleGraph.encodeFinGraph ⟨n₂, G₂⟩ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeGraphWord_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hW : wordBits ⟨⟨n₁, G₁⟩, w₁⟩ = wordBits ⟨⟨n₂, G₂⟩, w₂⟩ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeGraphWord_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hGeq := SimpleGraph.encodeFinGraph_injective hG
  injection hGeq with hn hG'
  subst hn
  have hG'' : G₁ = G₂ := heq_iff_eq.mp hG'
  subst hG''
  congr
  by_cases hn0 : n₁ = 0
  · subst hn0
    cases w₁ with
    | nil =>
      cases w₂ with
      | nil => rfl
      | cons x _ => exact Fin.elim0 x
    | cons x _ => exact Fin.elim0 x
  · have hn_pos : 0 < n₁ := Nat.pos_of_ne_zero hn0
    have hlen : w₁.length = w₂.length := by
      have hlen_bits := congrArg List.length hW
      simp only [length_wordBits] at hlen_bits
      exact Nat.eq_of_mul_eq_mul_right hn_pos hlen_bits
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hent₁ := wordBits_getD_entry ⟨⟨n₁, G₁⟩, w₁⟩ hi₁ (w₁[i]'hi₁)
    have hent₂ := wordBits_getD_entry ⟨⟨n₁, G₁⟩, w₂⟩ hi₂ (w₁[i]'hi₁)
    change (wordBits ⟨⟨n₁, G₁⟩, w₁⟩).getD (i * n₁ + (w₁[i]'hi₁).1) false = _ at hent₁
    change (wordBits ⟨⟨n₁, G₁⟩, w₂⟩).getD (i * n₁ + (w₁[i]'hi₁).1) false = _ at hent₂
    rw [hW] at hent₁
    have hdec : decide ((w₁[i]'hi₁) = (w₂[i]'hi₂)) = true := by
      simpa using hent₁.symm.trans hent₂
    exact of_decide_eq_true hdec

private lemma rawPair_graphWord :
    ComputableInPolyTime encodeGraphWord
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (fun I : GraphWordInstance ↦ (I.graph, wordBits I)) :=
  (computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode fun _ ↦ rfl

/-- Extracting the adjacency bit-list `SimpleGraph.encodeFinGraph I.graph` from `encodeGraphWord I`
is computable in polynomial time. -/
theorem computableInPolyTime_graphBits_graphWord :
    ComputableInPolyTime encodeGraphWord (id : List Bool → List Bool)
      (fun I : GraphWordInstance ↦ SimpleGraph.encodeFinGraph I.graph) :=
  (rawPair_graphWord.comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph (id : List Bool → List Bool))).comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

/-- Extracting the word bit-list `wordBits I` from `encodeGraphWord I` is computable in
polynomial time. -/
theorem computableInPolyTime_wordBits_graphWord :
    ComputableInPolyTime encodeGraphWord (id : List Bool → List Bool) wordBits :=
  rawPair_graphWord.comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph (id : List Bool → List Bool))

/-- Extracting the vertex count `I.graph.1` in unary from `encodeGraphWord I` is computable in
polynomial time. -/
theorem computableInPolyTime_numVertices_graphWord :
    ComputableInPolyTime encodeGraphWord unaryUnit (fun I : GraphWordInstance ↦ I.graph.1) :=
  ((computableInPolyTime_graphBits_graphWord.comp
    (computableInPolyTime_length (id : List Bool → List Bool))).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Extracting the word length `I.word.length` in unary from `encodeGraphWord I` is computable in
polynomial time. -/
theorem computableInPolyTime_wordLen_graphWord :
    ComputableInPolyTime encodeGraphWord unaryUnit (fun I : GraphWordInstance ↦ I.word.length) :=
  (((computableInPolyTime_wordBits_graphWord.comp
    (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    computableInPolyTime_numVertices_graphWord).comp computableInPolyTime_div_unary).of_eq
    fun I ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [length_wordBits]
    by_cases hn0 : I.graph.1 = 0
    · have hw : I.word = [] := by
        cases h : I.word with
        | nil => rfl
        | cons v _ => exact Fin.elim0 (hn0 ▸ v)
      simp [hn0, hw]
    · exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn0)

/-- The decision language **Prefix Word**: pairs `(G, w)` where `w` prefixes $\mathrm{K}(G)$. -/
@[expose] def prefixWordLanguage : Set GraphWordInstance :=
  {I | Prefixes I.graph.2 I.word}

lemma prefixWordLanguage_def :
    prefixWordLanguage = {I : GraphWordInstance | Prefixes I.graph.2 I.word} := rfl

@[simp, grind =]
lemma mem_prefixWordLanguage_iff {I : GraphWordInstance} :
    I ∈ prefixWordLanguage ↔ Prefixes I.graph.2 I.word := Iff.rfl

/-- The decision language **Suffix Word**: pairs `(G, w)` where `w` suffixes $\mathrm{K}(G)$. -/
@[expose] def suffixWordLanguage : Set GraphWordInstance :=
  {I | Suffixes I.graph.2 I.word}

lemma suffixWordLanguage_def :
    suffixWordLanguage = {I : GraphWordInstance | Suffixes I.graph.2 I.word} := rfl

@[simp, grind =]
lemma mem_suffixWordLanguage_iff {I : GraphWordInstance} :
    I ∈ suffixWordLanguage ↔ Suffixes I.graph.2 I.word := Iff.rfl

end GraphWordEncoding

/-! ### 4. Corollary 1 (`prefixWordLanguage` $\in \mathrm{P}$) -/

section PrefixComplexity

private lemma mem_visited_iff_any_wordBits (I : GraphWordInstance) (u : Fin I.graph.1) :
    u ∈ visited I.word ↔
      (List.range I.word.length).any (fun i ↦ (wordBits I).getD (i * I.graph.1 + u.1) false) =
        true := by
  simp only [mem_visited_iff, List.any_eq_true, List.mem_range]
  constructor
  · intro hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    exact ⟨i, hi, by rw [wordBits_getD_entry I hi (I.word[i]'hi)]; simp⟩
  · rintro ⟨i, hi, hbit⟩
    rw [wordBits_getD_entry I hi u, decide_eq_true_eq] at hbit
    exact hbit ▸ List.getElem_mem hi

private noncomputable def prefixCheck (I : GraphWordInstance) : Bool :=
  (List.range I.graph.1).all fun u ↦
    (List.range I.graph.1).all fun v ↦
      !((SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false) ||
        (((List.range I.word.length).any fun i ↦ (wordBits I).getD (i * I.graph.1 + u) false) ||
         ((List.range I.word.length).any fun i ↦ (wordBits I).getD (i * I.graph.1 + v) false))

/-- **Corollary 1**: deciding whether a word `w`
prefixes $\mathrm{K}(G)$ is in $\mathrm{P}$. -/
theorem corollary_complexity_prefix : InP encodeGraphWord prefixWordLanguage := by
  let enc1 := encodeProdList encodeGraphWord unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hn0 := computableInPolyTime_numVertices_graphWord
  have hgbits0 := computableInPolyTime_graphBits_graphWord
  have hwbits0 := computableInPolyTime_wordBits_graphWord
  have hwlen0 := computableInPolyTime_wordLen_graphWord
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphWord unaryUnit).comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphWord unaryUnit)).comp hgbits0
  have hwbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ wordBits q.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphWord unaryUnit)).comp hwbits0
  have hwlen2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.word.length) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeGraphWord unaryUnit)).comp hwlen0
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphWordInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeGraphWord unaryUnit)
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphWordInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hidx_uv := (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
    computableInPolyTime_add_unary
  have hadj_uv := (hgbits2.prodMk hidx_uv).comp computableInPolyTime_list_getD
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hn2
  have hwbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r ↦ wordBits r.1.1.1) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hwbits2
  have hu3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : ((GraphWordInstance × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hu2
  have hv3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : ((GraphWordInstance × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hv2
  have hi3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : ((GraphWordInstance × ℕ) × ℕ) × ℕ ↦ r.2) :=
    computableInPolyTime_snd enc2 unaryUnit
  have hidx_iu := (((hi3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hu3).comp
    computableInPolyTime_add_unary
  have hidx_iv := (((hi3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hv3).comp
    computableInPolyTime_add_unary
  have Hvis_u := hwlen2.exists_lt ((hwbits3.prodMk hidx_iu).comp computableInPolyTime_list_getD)
  have Hvis_v := hwlen2.exists_lt ((hwbits3.prodMk hidx_iv).comp computableInPolyTime_list_getD)
  have hdec : ComputableInPolyTime encodeGraphWord encodeBool prefixCheck :=
    (hn0.forall_lt (hn1.forall_lt (hadj_uv.not.or (Hvis_u.or Hvis_v)))).of_eq fun I ↦ by
      dsimp only [prefixCheck, Function.comp_apply, id_eq]
  refine inP_iff.mpr ⟨prefixCheck, fun I ↦ ?_, hdec⟩
  classical
  rw [mem_prefixWordLanguage_iff, proposition_prefix]
  simp only [prefixCheck, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  constructor
  · intro hvc u hu v hv
    by_cases hadj :
        (SimpleGraph.encodeFinGraph I.graph).getD (u * I.graph.1 + v) false = true
    · rw [encodeFinGraph_getD_entry_fw I.graph ⟨u, hu⟩ ⟨v, hv⟩, decide_eq_true_eq] at hadj
      rcases hvc hadj with huw | hvw
      · right; left; exact (mem_visited_iff_any_wordBits I ⟨u, hu⟩).mp huw
      · right; right; exact (mem_visited_iff_any_wordBits I ⟨v, hv⟩).mp hvw
    · left; exact Bool.eq_false_iff.mpr hadj
  · intro hcheck u v hadj
    rcases hcheck u.1 u.2 v.1 v.2 with hadjf | hvis
    · have hbit := encodeFinGraph_getD_entry_fw I.graph u v
      change (SimpleGraph.encodeFinGraph I.graph).getD (u.1 * I.graph.1 + v.1) false = _ at hbit
      rw [hbit, decide_eq_true hadj] at hadjf
      exact Bool.noConfusion hadjf
    · rcases hvis with huvis | hvvis
      · exact Or.inl ((mem_visited_iff_any_wordBits I u).mpr huvis)
      · exact Or.inr ((mem_visited_iff_any_wordBits I v).mpr hvvis)

end PrefixComplexity

/-! ### 5. Theorem 2 (`suffixWordLanguage` is $\mathrm{coNP}$-Complete) -/

section SuffixComplexity

private noncomputable def strongDomVerifier (p : GraphWordInstance × List Bool) : Bool :=
  let I := p.1
  let w := p.2
  let n := I.graph.1
  let gbits := SimpleGraph.encodeFinGraph I.graph
  let wbits := wordBits I
  let wlen := I.word.length
  ((List.range n).all fun a ↦
    (List.range n).all fun b ↦
      !((gbits.getD (a * n + b) false && w.getD a false) && w.getD b false)) &&
  ((List.range n).any fun v ↦
    ((!((List.range wlen).any fun i ↦ wbits.getD (i * n + v) false) && !(w.getD v false)) &&
      ((List.range n).all fun z ↦ !(gbits.getD (v * n + z) false && w.getD z false))) &&
    ((List.range n).all fun u ↦
      !(((List.range wlen).any fun i ↦ wbits.getD (i * n + u) false) &&
        gbits.getD (v * n + u) false) ||
      ((List.range n).any fun z ↦ w.getD z false && gbits.getD (z * n + u) false)))

/-- `suffixWordLanguage` belongs to `InCoNP encodeGraphWord`, proved via the exact
characterization `Suffixes G w ↔ IsStrongNonDominion G (visited w)`. -/
theorem suffixWordLanguage_inCoNP : InCoNP encodeGraphWord suffixWordLanguage := by
  rw [inCoNP_iff_compl_inNP]
  let enc := encodeProdList encodeGraphWord (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI : ComputableInPolyTime enc encodeGraphWord Prod.fst :=
    computableInPolyTime_fst encodeGraphWord (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd encodeGraphWord (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.graph.1) :=
    hI.comp computableInPolyTime_numVertices_graphWord
  have hgbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.graph) :=
    hI.comp computableInPolyTime_graphBits_graphWord
  have hwbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ wordBits p.1) :=
    hI.comp computableInPolyTime_wordBits_graphWord
  have hwlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.word.length) :=
    hI.comp computableInPolyTime_wordLen_graphWord
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.graph.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hn
  have hgbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1.graph) :=
    (computableInPolyTime_fst enc unaryUnit).comp hgbits
  have hwbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ wordBits p.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hwbits
  have hwlen1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.word.length) :=
    (computableInPolyTime_fst enc unaryUnit).comp hwlen
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    (computableInPolyTime_fst enc unaryUnit).comp hw
  have hv1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (GraphWordInstance × List Bool) × ℕ ↦ p.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.graph) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hgbits1
  have hwbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ wordBits q.1.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hwbits1
  have hwlen2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.word.length) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hwlen1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hw1
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphWordInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc unaryUnit)
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphWordInstance × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hidx_vu2 := (((hv2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hu2).comp
    computableInPolyTime_add_unary
  have hadj_vu2 := (hgbits2.prodMk hidx_vu2).comp computableInPolyTime_list_getD
  have hwv2 := (hw2.prodMk hv2).comp computableInPolyTime_list_getD
  have hwu2 := (hw2.prodMk hu2).comp computableInPolyTime_list_getD
  have hchkInd := hn.forall_lt (hn1.forall_lt (((hadj_vu2.and hwv2).and hwu2).not))
  have hidx_iv1 := (((hu2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hv2).comp
    computableInPolyTime_add_unary
  have Hvis_v1 := hwlen1.exists_lt ((hwbits2.prodMk hidx_iv1).comp computableInPolyTime_list_getD)
  have hwv1 := (hw1.prodMk hv1).comp computableInPolyTime_list_getD
  have hdisj_nbr := hn1.forall_lt ((hadj_vu2.and hwu2).not)
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hn2
  have hgbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1.graph) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hgbits2
  have hwbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r ↦ wordBits r.1.1.1.1) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hwbits2
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun r ↦ r.1.1.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp hw2
  have hu3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((GraphWordInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    (computableInPolyTime_fst enc2 unaryUnit).comp (computableInPolyTime_snd enc1 unaryUnit)
  have hz3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((GraphWordInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) :=
    computableInPolyTime_snd enc2 unaryUnit
  have hidx_zu3 := (((hz3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hu3).comp
    computableInPolyTime_add_unary
  have hadj_zu3 := (hgbits3.prodMk hidx_zu3).comp computableInPolyTime_list_getD
  have hwz3 := (hw3.prodMk hz3).comp computableInPolyTime_list_getD
  have hex_z := hn2.exists_lt (hwz3.and hadj_zu3)
  have hidx_iu2 := (((hz3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hu3).comp
    computableInPolyTime_add_unary
  have Hvis_u2 := hwlen2.exists_lt ((hwbits3.prodMk hidx_iu2).comp computableInPolyTime_list_getD)
  have hfor_u := hn1.forall_lt ((Hvis_u2.and hadj_vu2).not.or hex_z)
  have hchkDom := hn.exists_lt (((Hvis_v1.not.and hwv1.not).and hdisj_nbr).and hfor_u)
  have hV : ComputableInPolyTime enc encodeBool strongDomVerifier :=
    (hchkInd.and hchkDom).of_eq fun ⟨I, w⟩ ↦ by
      dsimp only [strongDomVerifier, Function.comp_apply, id_eq]
  refine inNP_iff.mpr ⟨Polynomial.X, strongDomVerifier, hV, fun I ↦ ?_⟩
  classical
  simp only [Set.mem_compl_iff, mem_suffixWordLanguage_iff, suffixes_iff_isStrongNonDominion,
    isStrongNonDominion_iff, not_not, isStrongDominion_iff, Polynomial.eval_X,
    strongDomVerifier, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hvW, K, hdisjK, hKind, hKsub⟩
    let w : List Bool := (List.finRange I.graph.1).map fun u ↦ decide (u ∈ K)
    have hw_len : w.length ≤ (encodeGraphWord I).length := by
      rw [length_encodeGraphWord]
      simp only [w, List.length_map, List.length_finRange]
      have h1 : I.graph.1 ≤ I.graph.1 * I.graph.1 := Nat.le_mul_self _
      omega
    have hw_getD : ∀ u : Fin I.graph.1, w.getD u.1 false = true ↔ u ∈ K := fun u ↦ by
      simp [w, List.getD_eq_getElem?_getD, u.2]
    refine ⟨w, hw_len, fun a ha b hb ↦ ?_, ⟨v.1, v.2, ⟨⟨?_, ?_⟩, fun z hz ↦ ?_⟩, fun u hu ↦ ?_⟩⟩
    · by_cases hadj :
          (SimpleGraph.encodeFinGraph I.graph).getD (a * I.graph.1 + b) false = true
      · rw [encodeFinGraph_getD_entry_fw I.graph ⟨a, ha⟩ ⟨b, hb⟩, decide_eq_true_eq] at hadj
        by_cases hwa : w.getD a false = true
        · right
          by_contra hwb
          have hwb_t : w.getD b false = true := by cases h : w.getD b false <;> simp_all
          exact hKind ((hw_getD ⟨a, ha⟩).mp hwa) ((hw_getD ⟨b, hb⟩).mp hwb_t)
            (I.graph.2.ne_of_adj hadj) hadj
        · left; right; exact Bool.eq_false_iff.mpr hwa
      · left; left; exact Bool.eq_false_iff.mpr hadj
    · rw [Bool.eq_false_iff]
      intro hmem
      exact hvW ((mem_visited_iff_any_wordBits I v).mpr (by simpa [List.any_eq_true] using hmem))
    · rw [Bool.eq_false_iff]
      intro hvt
      exact Set.disjoint_left.mp hdisjK ((hw_getD v).mp hvt)
        (I.graph.2.self_mem_closedNeighborSet v)
    · by_cases hadj :
          (SimpleGraph.encodeFinGraph I.graph).getD (v.1 * I.graph.1 + z) false = true
      · right
        rw [encodeFinGraph_getD_entry_fw I.graph v ⟨z, hz⟩, decide_eq_true_eq] at hadj
        rw [Bool.eq_false_iff]
        intro hwz
        exact Set.disjoint_left.mp hdisjK ((hw_getD ⟨z, hz⟩).mp hwz)
          ((I.graph.2.mem_closedNeighborSet v ⟨z, hz⟩).mpr (Or.inr hadj))
      · left; exact Bool.eq_false_iff.mpr hadj
    · by_cases hvis_u :
          (List.range I.word.length).any (fun i ↦ (wordBits I).getD (i * I.graph.1 + u) false) =
            true
      · by_cases hadj :
            (SimpleGraph.encodeFinGraph I.graph).getD (v.1 * I.graph.1 + u) false = true
        · right
          rw [encodeFinGraph_getD_entry_fw I.graph v ⟨u, hu⟩, decide_eq_true_eq] at hadj
          have huW : (⟨u, hu⟩ : Fin I.graph.1) ∈ visited I.word :=
            (mem_visited_iff_any_wordBits I ⟨u, hu⟩).mpr hvis_u
          obtain ⟨z, hzK, hzad⟩ :=
            (I.graph.2.mem_setNeighborSet K ⟨u, hu⟩).mp (hKsub ⟨huW, hadj⟩)
          refine ⟨z.1, z.2, (hw_getD z).mpr hzK, ?_⟩
          rw [encodeFinGraph_getD_entry_fw I.graph z ⟨u, hu⟩, decide_eq_true_eq]
          exact hzad
        · left; right; exact Bool.eq_false_iff.mpr hadj
      · left; left; exact Bool.eq_false_iff.mpr hvis_u
  · rintro ⟨w, _, hKind, v, hv, ⟨⟨hvW_bit, hvK_bit⟩, hdisj_bit⟩, hKcol⟩
    let K : Set (Fin I.graph.1) := {u | w.getD u.1 false = true}
    have hvW : (⟨v, hv⟩ : Fin I.graph.1) ∉ visited I.word := by
      intro hmem
      have hany := (mem_visited_iff_any_wordBits I ⟨v, hv⟩).mp hmem
      exact Bool.noConfusion (hvW_bit.symm.trans hany)
    refine ⟨⟨v, hv⟩, hvW, K, ?_, fun a ha b hb _ hadjG ↦ ?_, fun u ⟨huW, hadjG⟩ ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro z hzK hzv
      rcases (I.graph.2.mem_closedNeighborSet ⟨v, hv⟩ z).mp hzv with rfl | hadj
      · exact Bool.noConfusion (hvK_bit.symm.trans hzK)
      · have hbit := encodeFinGraph_getD_entry_fw I.graph ⟨v, hv⟩ z
        change (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + z.1) false = _ at hbit
        have hadj_bit :
            (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + z.1) false = true := by
          rw [hbit]; exact decide_eq_true hadj
        rcases hdisj_bit z.1 z.2 with h1 | h2
        · exact Bool.noConfusion (h1.symm.trans hadj_bit)
        · exact Bool.noConfusion (h2.symm.trans hzK)
    · have hadj_bit :
          (SimpleGraph.encodeFinGraph I.graph).getD (a.1 * I.graph.1 + b.1) false = true := by
        have hbit := encodeFinGraph_getD_entry_fw I.graph a b
        change (SimpleGraph.encodeFinGraph I.graph).getD (a.1 * I.graph.1 + b.1) false = _ at hbit
        rw [hbit]; exact decide_eq_true hadjG
      rcases hKind a.1 a.2 b.1 b.2 with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hadj_bit)
      · exact Bool.noConfusion (h.symm.trans ha)
      · exact Bool.noConfusion (h.symm.trans hb)
    · have hu_vis :
          (List.range I.word.length).any (fun i ↦ (wordBits I).getD (i * I.graph.1 + u.1) false) =
            true := (mem_visited_iff_any_wordBits I u).mp huW
      have hadj_vu :
          (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + u.1) false = true := by
        have hbit := encodeFinGraph_getD_entry_fw I.graph ⟨v, hv⟩ u
        change (SimpleGraph.encodeFinGraph I.graph).getD (v * I.graph.1 + u.1) false = _ at hbit
        rw [hbit]; exact decide_eq_true hadjG
      rcases hKcol u.1 u.2 with (h | h) | ⟨z, hz, hwz, hadj_zu⟩
      · exact Bool.noConfusion (h.symm.trans hu_vis)
      · exact Bool.noConfusion (h.symm.trans hadj_vu)
      · have hbit := encodeFinGraph_getD_entry_fw I.graph ⟨z, hz⟩ u
        change (SimpleGraph.encodeFinGraph I.graph).getD (z * I.graph.1 + u.1) false = _ at hbit
        rw [hbit] at hadj_zu
        exact (I.graph.2.mem_setNeighborSet K u).mpr
          ⟨⟨z, hz⟩, hwz, of_decide_eq_true hadj_zu⟩

/-- Encoding-level Karp reduction from Colony (`colonyLanguage`) to the complement of Suffix Word
(`suffixWordLanguageᶜ`): uses the graph `(colonyToDominion I).graph` on `Fin (I.graph.1 + 1)`
paired with the word visiting `0, 1, ..., I.graph.1 - 1` (which equals `(colonyToDominion I).subset`
and is a vertex cover). -/
@[expose] def colonyToSuffixWord (I : GraphSubsetInstance) : GraphWordInstance where
  graph := (colonyToDominion I).graph
  word := (List.finRange I.graph.1).map fun i ↦
    ⟨i.1, colonyToDominion_graph_fst I ▸ Nat.lt_succ_of_lt i.2⟩

/-- The visited set of `colonyToSuffixWord I` equals `(colonyToDominion I).subset`. -/
theorem visited_colonyToSuffixWord (I : GraphSubsetInstance) :
    visited (colonyToSuffixWord I).word =
      ((colonyToDominion I).subset : Set (Fin (colonyToDominion I).graph.1)) := by
  change visited ((List.finRange I.graph.1).map fun i ↦
    (⟨i.1, colonyToDominion_graph_fst I ▸ Nat.lt_succ_of_lt i.2⟩ :
      Fin (colonyToDominion I).graph.1)) =
    ((colonyToDominion I).subset : Set (Fin (colonyToDominion I).graph.1))
  ext u
  rw [mem_visited_iff, Finset.mem_coe, mem_colonyToDominion_subset_iff]
  simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hlt ↦ ⟨⟨u.1, hlt⟩, rfl⟩⟩

/-- `(colonyToDominion I).subset` is a vertex cover of `(colonyToDominion I).graph`. -/
theorem isVertexCover_colonyToDominion_subset (I : GraphSubsetInstance) :
    (colonyToDominion I).graph.2.IsVertexCover
      ((colonyToDominion I).subset : Set (Fin (colonyToDominion I).graph.1)) := by
  intro u v hadj
  rw [Finset.mem_coe, Finset.mem_coe, mem_colonyToDominion_subset_iff,
    mem_colonyToDominion_subset_iff]
  rcases (colonyToDominion_adj.mp hadj) with ⟨hu, _, _⟩ | ⟨_, hv, _⟩ | ⟨_, hu, _⟩
  · exact Or.inl hu
  · exact Or.inr hv
  · exact Or.inl hu

/-- Exact soundness and completeness of `colonyToSuffixWord`:
`colonyToSuffixWord I ∈ suffixWordLanguageᶜ ↔ I ∈ colonyLanguage`. -/
theorem colonyToSuffixWord_mem_compl_iff (I : GraphSubsetInstance) :
    colonyToSuffixWord I ∈ suffixWordLanguageᶜ ↔ I ∈ colonyLanguage := by
  have hvc : (colonyToSuffixWord I).graph.2.IsVertexCover (visited (colonyToSuffixWord I).word) :=
    visited_colonyToSuffixWord I ▸ isVertexCover_colonyToDominion_subset I
  have heq :
      IsNonDominion (colonyToSuffixWord I).graph.2 (visited (colonyToSuffixWord I).word) ↔
        IsNonDominion (colonyToDominion I).graph.2
          ((colonyToDominion I).subset : Set (Fin (colonyToDominion I).graph.1)) := by
    rw [visited_colonyToSuffixWord]
    rfl
  rw [Set.mem_compl_iff, mem_suffixWordLanguage_iff,
    suffixes_iff_isNonDominion_of_isVertexCover hvc, heq,
    isNonDominion_iff, not_not, ← mem_dominionLanguage_iff]
  exact colonyToDominion_mem_iff I

/-- `colonyToSuffixWord` is computable in polynomial time from `encodeGraphSubset` to
`encodeGraphWord`. -/
theorem computableInPolyTime_colonyToSuffixWord :
    ComputableInPolyTime encodeGraphSubset encodeGraphWord colonyToSuffixWord := by
  let enc1 := encodeProdList encodeGraphSubset unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hgbits : ComputableInPolyTime encodeGraphSubset (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph (colonyToDominion I).graph) :=
    computableInPolyTime_colonyToDominion.comp computableInPolyTime_graphBits_graphSubset
  have hn0 := computableInPolyTime_numVertices_graphSubset
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn0
  have hn1_1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1 + 1) :=
    hn1.comp computableInPolyTime_succ_unary
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeGraphSubset unaryUnit)
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hwbits : ComputableInPolyTime encodeGraphSubset (id : List Bool → List Bool)
      (fun I ↦ (List.range I.graph.1).flatMap fun i ↦
        (List.range (I.graph.1 + 1)).map fun j ↦ decide (j = i)) :=
    hn0.build_flatMap_bool
      (hn1_1.build_bool_list ((hj2.prodMk hi2).comp computableInPolyTime_eq_unary))
  let rawEnc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime encodeGraphSubset rawEnc _ := hgbits.prodMk hwbits
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq : encodeGraphWord (colonyToSuffixWord I) =
      rawEnc
        (SimpleGraph.encodeFinGraph (colonyToDominion I).graph,
          (List.range I.graph.1).flatMap fun i ↦
            (List.range (I.graph.1 + 1)).map fun j ↦ decide (j = i)) := by
    rw [encodeGraphWord_def]
    dsimp only [rawEnc]
    rw [encodeProdList_apply, encodeProdList_apply]
    congr 1
    congr 1
    dsimp only [colonyToSuffixWord]
    rw [wordBits_def]
    dsimp only
    rw [List.flatMap_map]
    refine flatMap_finRange_eq_range_fw I.graph.1 _ _ fun i ↦ ?_
    rw [← colonyToDominion_graph_fst I]
    refine map_finRange_eq_range_fw (colonyToDominion I).graph.1 _ _ fun j ↦ ?_
    rw [decide_eq_decide, Fin.ext_iff]
  simpa [heq] using hout

/-- Polynomial-time many-one reduction from `colonyLanguage` to `suffixWordLanguageᶜ`. -/
theorem polyTimeManyOneReducible_colony_suffixWord_compl :
    PolyTimeManyOneReducible encodeGraphSubset encodeGraphWord
      colonyLanguage suffixWordLanguageᶜ :=
  polyTimeManyOneReducible_iff.mpr
    ⟨colonyToSuffixWord, computableInPolyTime_colonyToSuffixWord,
     fun I ↦ (colonyToSuffixWord_mem_compl_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `suffixWordLanguageᶜ`. -/
theorem polyTimeManyOneReducible_threeSAT_suffixWord_compl :
    PolyTimeManyOneReducible encodeThreeSAT encodeGraphWord
      threeSATLanguage suffixWordLanguageᶜ :=
  polyTimeManyOneReducible_threeSAT_colony.trans polyTimeManyOneReducible_colony_suffixWord_compl

/-- **Theorem 2**: determining whether a word `w` suffixes
$\mathrm{K}(G)$ is $\mathrm{coNP}$-complete. -/
theorem theorem_complexity_suffix : IsCoNPComplete encodeGraphWord suffixWordLanguage :=
  ⟨suffixWordLanguage_inCoNP,
   IsCoNPHard.of_compl_threeSAT_reducible polyTimeManyOneReducible_threeSAT_suffixWord_compl⟩

end SuffixComplexity

end Papers.arxiv_2307_05216
