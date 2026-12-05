module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.StripTailsProperties
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning Trees of $C_5^2$ and $C_6^2$ Inside Strip Graphs with Tails

Under standard Lean axioms, this module verifies the small-order base cases $n \in \{5, 6\}$ of
Theorem 4.1 from Akihiro Munemasa and Yuuho Tanaka (`arXiv:2302.09283v1`): every spanning tree
$G$ of `squareCycleGraph n` ($n \in \{5, 6\}$) lies in some `stripGraphWithTails n k j` with
$0 \le j \le n - 1$ and $0 \le k \le \lceil (n - 2) / 2 \rceil$.

## Main declarations

- `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_five`: spanning-tree
  containment in $S_{5, k, j}$.
- `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_six`: spanning-tree
  containment in $S_{6, k, j}$.

## Source correspondence

- `arXiv:2302.09283v1`, Section 4 (`\label{sec:4}`, line 447):
  `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_five`,
  `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### 1. Frame/Window Edge Indices, Translations, and Obstructions -/

section SmallCycleHelpers

private noncomputable def frameIdx (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) :
    Finset (ZMod n) :=
  by classical exact Finset.univ.filter fun i : ZMod n ↦ G.Adj i (i + 1)

private noncomputable def winIdx (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) :
    Finset (ZMod n) :=
  by classical exact Finset.univ.filter fun i : ZMod n ↦ G.Adj i (i + 2)

private lemma mem_frameIdx_iff (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (x : ZMod n) :
    x ∈ frameIdx n G ↔ G.Adj x (x + 1) := by classical simp [frameIdx]

private lemma mem_winIdx_iff (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (x : ZMod n) :
    x ∈ winIdx n G ↔ G.Adj x (x + 2) := by classical simp [winIdx]

private lemma adj_of_frame {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)} {a b : ZMod n}
    (ha : a ∈ frameIdx n G) (hab : a + 1 = b) : G.Adj a b :=
  hab ▸ (mem_frameIdx_iff n G a).mp ha

private lemma adj_of_win {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)} {a b : ZMod n}
    (ha : a ∈ winIdx n G) (hab : a + 2 = b) : G.Adj a b :=
  hab ▸ (mem_winIdx_iff n G a).mp ha

private lemma frameEdge_mem_iff (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (i : ℤ) :
    frameEdge n i ∈ G.edgeSet ↔ (i : ZMod n) ∈ frameIdx n G := by
  rw [frameEdge_def, mem_edgeSet, mem_frameIdx_iff, Int.cast_add, Int.cast_one]

private lemma windowEdge_mem_iff (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (i : ℤ) :
    windowEdge n i ∈ G.edgeSet ↔ (i : ZMod n) ∈ winIdx n G := by
  rw [windowEdge_def, mem_edgeSet, mem_winIdx_iff, Int.cast_add, Int.cast_ofNat]

private lemma le_stripGraphWithTails_of_idx {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)}
    (hG_le : G ≤ squareCycleGraph n) (k j : ℤ) (hw1 : (j : ZMod n) ∉ winIdx n G)
    (hw2 : ((j + 2 * k + 1 : ℤ) : ZMod n) ∉ winIdx n G)
    (hf : ∀ i ∈ Finset.Icc (j + 1) (j + 2 * k + 1), (i : ZMod n) ∉ frameIdx n G) :
    G ≤ stripGraphWithTails n k j := by
  rw [← edgeSet_subset_edgeSet, edgeSet_stripGraphWithTails, Set.subset_sdiff]
  refine ⟨edgeSet_subset_edgeSet.mpr hG_le, Set.disjoint_left.mpr fun e heG heEsc ↦ ?_⟩
  simp only [Finset.mem_coe, escapeRoute_def, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image] at heEsc
  rcases heEsc with (rfl | rfl) | ⟨i, hi, rfl⟩
  · exact hw1 ((windowEdge_mem_iff n G j).mp heG)
  · exact hw2 ((windowEdge_mem_iff n G (j + 2 * k + 1)).mp heG)
  · exact hf i hi ((frameEdge_mem_iff n G i).mp heG)

private lemma k0_ex {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)}
    (hG_le : G ≤ squareCycleGraph n) (j : ℤ) (hw1 : (j : ZMod n) ∉ winIdx n G)
    (hw2 : ((j + 1 : ℤ) : ZMod n) ∉ winIdx n G)
    (hf : ((j + 1 : ℤ) : ZMod n) ∉ frameIdx n G) :
    ∃ j' k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails n k j' :=
  ⟨j, 0, by omega, by omega,
    le_stripGraphWithTails_of_idx hG_le 0 j hw1 (by simpa using hw2) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; have hij : i = j + 1 := by omega
      subst hij; exact hf⟩

private lemma k1_ex {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)}
    (hG_le : G ≤ squareCycleGraph n) (j : ℤ) (hw1 : (j : ZMod n) ∉ winIdx n G)
    (hw2 : ((j + 3 : ℤ) : ZMod n) ∉ winIdx n G)
    (hf1 : ((j + 1 : ℤ) : ZMod n) ∉ frameIdx n G)
    (hf2 : ((j + 2 : ℤ) : ZMod n) ∉ frameIdx n G)
    (hf3 : ((j + 3 : ℤ) : ZMod n) ∉ frameIdx n G) :
    ∃ j' k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails n k j' := by
  have hj3 : ((j + 2 * 1 + 1 : ℤ) : ZMod n) = ((j + 3 : ℤ) : ZMod n) := by push_cast; ring
  exact ⟨j, 1, by omega, by omega,
    le_stripGraphWithTails_of_idx hG_le 1 j hw1 (hj3 ▸ hw2) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rcases (by omega : i = j + 1 ∨ i = j + 2 ∨ i = j + 3) with rfl | rfl | rfl <;> assumption⟩

private lemma notMem_of_subset_card_le {α : Type*} {s t : Finset α}
    (ht : t ⊆ s) (hcard : s.card ≤ t.card) {x : α} (hx : x ∉ t) : x ∉ s := fun hxs ↦ by
  classical
  have hlt : t.card < (insert x t).card := by rw [Finset.card_insert_of_notMem hx]; omega
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxs, ht⟩)
  omega

private lemma notMem_of_card_one {α : Type*} {s : Finset α} (hs : s.card = 1)
    {a x : α} (ha : a ∈ s) (hxa : x ≠ a) : x ∉ s := by
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hs
  rw [Finset.mem_singleton] at ha ⊢; exact fun h ↦ hxa (h.trans ha.symm)

private lemma notMem_of_card_two {α : Type*} {s : Finset α} (hs : s.card = 2)
    {a b x : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∉ s := by
  classical
  exact notMem_of_subset_card_le (t := {a, b})
    (fun y hy ↦ by rcases (by simpa using hy : y = a ∨ y = b) with rfl | rfl <;> assumption)
    (by rw [hs, Finset.card_pair hab]) (by simp [hxa, hxb])

private lemma card_frameIdx_add_card_winIdx {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n) (hG_tree : G.IsTree) :
    (frameIdx n G).card + (winIdx n G).card = n - 1 := by
  classical
  let φ : ZMod n → Sym2 (ZMod n) := fun i ↦ s(i, i + 1)
  let ψ : ZMod n → Sym2 (ZMod n) := fun i ↦ s(i, i + 2)
  have hφ_eq : ∀ x : ZMod n, φ x = frameEdge n (x.val : ℤ) := fun x ↦ by simp [φ, frameEdge_def]
  have hψ_eq : ∀ x : ZMod n, ψ x = windowEdge n (x.val : ℤ) := fun x ↦ by simp [ψ, windowEdge_def]
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    rw [hφ_eq, hφ_eq, frameEdge_eq_frameEdge_iff hn] at hab; simpa using hab
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    rw [hψ_eq, hψ_eq, windowEdge_eq_windowEdge_iff hn] at hab; simpa using hab
  have hdisj : Disjoint ((frameIdx n G).image φ) ((winIdx n G).image ψ) := by
    rw [Finset.disjoint_left]; rintro e hf hw; rw [Finset.mem_image] at hf hw
    obtain ⟨a, _, rfl⟩ := hf; obtain ⟨b, _, hb⟩ := hw
    rw [hφ_eq, hψ_eq] at hb; exact frameEdge_ne_windowEdge hn a.val b.val hb.symm
  have hunion : (frameIdx n G).image φ ∪ (winIdx n G).image ψ = G.edgeFinset := by
    ext e; simp only [Finset.mem_union, Finset.mem_image, mem_edgeFinset, mem_frameIdx_iff,
      mem_winIdx_iff, φ, ψ]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> exact G.mem_edgeSet.mpr ‹_›
    · rcases (mem_edgeSet_squareCycleGraph_iff_frame_or_window hn).mp
          (edgeSet_subset_edgeSet.mpr hG_le he) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨(i : ZMod n), by simpa [frameEdge_def, mem_edgeSet] using he,
          by simp [frameEdge_def]⟩
      · exact Or.inr ⟨(i : ZMod n), by simpa [windowEdge_def, mem_edgeSet] using he,
          by simp [windowEdge_def]⟩
  have hcard := hG_tree.card_edgeFinset
  rw [ZMod.card, ← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hφ_inj, Finset.card_image_of_injective _ hψ_inj] at hcard
  omega

private lemma frameIdx_comap_translate (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (d : ℤ) :
    frameIdx n (G.comap (squareCycleTranslateIso n d)) =
      (frameIdx n G).image (fun x ↦ x - (d : ZMod n)) := by
  ext x; simp only [Finset.mem_image, mem_frameIdx_iff, comap_adj, squareCycleTranslateIso_apply]
  refine ⟨fun h ↦ ⟨x + (d : ZMod n), ?_, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · simpa only [add_right_comm] using h
  · rw [← hyx, show y - (d : ZMod n) + (d : ZMod n) = y by ring,
      show y - (d : ZMod n) + 1 + (d : ZMod n) = y + 1 by ring]; exact hy

private lemma winIdx_comap_translate (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n)) (d : ℤ) :
    winIdx n (G.comap (squareCycleTranslateIso n d)) =
      (winIdx n G).image (fun x ↦ x - (d : ZMod n)) := by
  ext x; simp only [Finset.mem_image, mem_winIdx_iff, comap_adj, squareCycleTranslateIso_apply]
  refine ⟨fun h ↦ ⟨x + (d : ZMod n), ?_, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · simpa only [add_right_comm] using h
  · rw [← hyx, show y - (d : ZMod n) + (d : ZMod n) = y by ring,
      show y - (d : ZMod n) + 2 + (d : ZMod n) = y + 2 by ring]; exact hy

private lemma card_frameIdx_comap_translate (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n))
    (d : ℤ) : (frameIdx n (G.comap (squareCycleTranslateIso n d))).card = (frameIdx n G).card := by
  rw [frameIdx_comap_translate]; exact Finset.card_image_of_injective _ sub_left_injective

private lemma card_winIdx_comap_translate (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n))
    (d : ℤ) : (winIdx n (G.comap (squareCycleTranslateIso n d))).card = (winIdx n G).card := by
  rw [winIdx_comap_translate]; exact Finset.card_image_of_injective _ sub_left_injective

private lemma sdiff_winIdx_comap_translate (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n))
    (d : ℤ) :
    Finset.univ \ winIdx n (G.comap (squareCycleTranslateIso n d)) =
      (Finset.univ \ winIdx n G).image (fun x ↦ x - (d : ZMod n)) := by
  rw [winIdx_comap_translate]; ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hx ↦ ⟨x + d, fun hm ↦ hx ⟨_, hm, add_sub_cancel_right x _⟩,
      add_sub_cancel_right x _⟩,
    fun ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ ↦ hy (by
      rw [show y = z by linear_combination hyx - hzx]; exact hz)⟩

private lemma exists_le_stripGraphWithTails_of_comap {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (d k j₀ : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 2)
    (hceil : ⌈((n : ℚ) - 2) / 2⌉ = 2)
    (hle : G.comap (squareCycleTranslateIso n d) ≤ stripGraphWithTails n k j₀) :
    ∃ j k' : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k' ∧ k' ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails n k' j := by
  have hn_pos : (0 : ℤ) < n := by omega
  refine ⟨(j₀ + d) % (n : ℤ), k, Int.emod_nonneg _ hn_pos.ne',
    by have := Int.emod_lt_of_pos (j₀ + d) hn_pos; omega, hk₀, hceil ▸ hk₁, ?_⟩
  intro u v huv
  have h1 : (G.comap (squareCycleTranslateIso n d)).Adj (u - (d : ZMod n)) (v - (d : ZMod n)) := by
    rw [comap_adj, squareCycleTranslateIso_apply, squareCycleTranslateIso_apply,
      sub_add_cancel, sub_add_cancel]; exact huv
  have h3 : ((stripGraphWithTails n k j₀).comap (squareCycleTranslateIso n (-d))).Adj u v := by
    rw [comap_adj, squareCycleTranslateIso_apply, squareCycleTranslateIso_apply, Int.cast_neg]
    simp only [← sub_eq_add_neg]; exact hle h1
  rw [comap_squareCycleTranslateIso_stripGraphWithTails, sub_neg_eq_add] at h3
  rwa [stripGraphWithTails_congr k (j₁ := (j₀ + d) % (n : ℤ)) (j₂ := j₀ + d) (by simp)]

private lemma no_triangle_of_isTree {V : Type*} {G : SimpleGraph V} (hG_tree : G.IsTree)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simp [p, Walk.isPath_def, hbc.ne, hab.ne.symm, hca.ne], by simp [p]⟩
  exact isAcyclic_iff_forall_not_isCycle.mp hG_tree.isAcyclic p hp

private lemma no_cycle4_of_isTree {V : Type*} {G : SimpleGraph V} (hG_tree : G.IsTree)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simp [p, Walk.isPath_def, hbc.ne, hbd, hab.ne.symm, hcd.ne, hac.symm, hda.ne],
      by simp [p]⟩
  exact isAcyclic_iff_forall_not_isCycle.mp hG_tree.isAcyclic p hp

private lemma mem_edges_around_of_isTree {n : ℕ} [NeZero n] [Nontrivial (ZMod n)]
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n) (hG_tree : G.IsTree)
    (v : ZMod n) :
    v ∈ frameIdx n G ∨ v - 1 ∈ frameIdx n G ∨ v ∈ winIdx n G ∨ v - 2 ∈ winIdx n G := by
  obtain ⟨w₀, hw₀⟩ := exists_ne v; obtain ⟨p⟩ := hG_tree.connected v w₀
  cases p with
  | nil => exact (hw₀ rfl).elim
  | @cons _ w _ hadj _ =>
    rcases (squareCycleGraph_adj.mp (hG_le hadj)).2 with h | h | h | h
    · right; left; rw [mem_frameIdx_iff]
      have hw : w = v - 1 := by linear_combination -h
      subst hw; simpa [show v - 1 + 1 = v by ring] using hadj.symm
    · right; right; right; rw [mem_winIdx_iff]
      have hw : w = v - 2 := by linear_combination -h
      subst hw; simpa [show v - 2 + 2 = v by ring] using hadj.symm
    · left; rw [mem_frameIdx_iff]; have hw : w = v + 1 := by linear_combination h
      rwa [← hw]
    · right; right; left; rw [mem_winIdx_iff]; have hw : w = v + 2 := by linear_combination h
      rwa [← hw]

private lemma exists_notMem_of_card_lt {α : Type*} [Fintype α] {s : Finset α}
    (hs : s.card < Fintype.card α) : ∃ x : α, x ∉ s := by
  classical
  by_contra h
  push Not at h
  have := Finset.card_le_card (show Finset.univ ⊆ s from fun x _ ↦ h x)
  rw [Finset.card_univ] at this; omega

private lemma exists_le_of_winIdx_empty {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hW : winIdx n G = ∅) (hF : (frameIdx n G).card < n)
    (hceil : ⌈((n : ℚ) - 2) / 2⌉ = 2) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails n k j := by
  obtain ⟨m, hm⟩ := exists_notMem_of_card_lt (s := frameIdx n G) (by rw [ZMod.card]; omega)
  let j₀ : ℤ := (m.val : ℤ) - 1
  have hn_pos : (0 : ℤ) < n := by omega
  have hle : G ≤ stripGraphWithTails n 0 j₀ := le_stripGraphWithTails_of_idx hG_le 0 j₀
    (by simp [hW]) (by simp [hW]) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; have hij : i = m.val := by omega
      subst hij; simpa using hm
  exact ⟨j₀ % n, 0, Int.emod_nonneg _ hn_pos.ne',
    by have := Int.emod_lt_of_pos j₀ hn_pos; omega, by omega, by rw [hceil]; omega,
    by rwa [stripGraphWithTails_congr 0 (j₁ := j₀ % n) (j₂ := j₀) (by simp)]⟩

end SmallCycleHelpers

/-! ### 2. Case $n = 5$ -/

section CaseFive

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have hlt := ZMod.val_lt x; have hval : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with
    h | h | h | h | h <;> rw [← hval, h] <;> norm_num

private lemma normalize_pair_zmod5 {S : Finset (ZMod 5)} (hS : S.card = 2) :
    ∃ d : ℤ, S.image (fun x ↦ x - (d : ZMod 5)) = {0, 1} ∨
      S.image (fun x ↦ x - (d : ZMod 5)) = {0, 2} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have himg : ∀ u : ZMod 5, ({a, b} : Finset (ZMod 5)).image
      (fun x ↦ x - ((u.val : ℤ) : ZMod 5)) = {a - u, b - u} := fun u ↦ by simp
  rcases zmod5_cases (b - a) with h | h | h | h | h
  · exact (sub_ne_zero.mpr hab.symm h).elim
  · exact ⟨a.val, Or.inl (by rw [himg a, sub_self, h])⟩
  · exact ⟨a.val, Or.inr (by rw [himg a, sub_self, h])⟩
  · exact ⟨b.val, Or.inr (by
      rw [himg b, sub_self, show a - b = -(b - a) by ring, h, Finset.pair_comm]; decide)⟩
  · exact ⟨b.val, Or.inl (by
      rw [himg b, sub_self, show a - b = -(b - a) by ring, h, Finset.pair_comm]; decide)⟩

private lemma five_win_one {G : SimpleGraph (ZMod 5)} (hG_le : G ≤ squareCycleGraph 5)
    (hG_tree : G.IsTree) (hW : winIdx 5 G = {0}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 5 k j := by
  by_cases h2 : (2 : ZMod 5) ∈ frameIdx 5 G
  · by_cases h3 : (3 : ZMod 5) ∈ frameIdx 5 G
    · by_cases h4 : (4 : ZMod 5) ∈ frameIdx 5 G
      · exact False.elim (no_cycle4_of_isTree hG_tree (by decide : (0 : ZMod 5) ≠ 3)
          (by decide : (2 : ZMod 5) ≠ 4) (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
          (adj_of_frame h2 (by decide)) (adj_of_frame h3 (by decide)) (adj_of_frame h4 (by decide)))
      · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
    · exact k0_ex hG_le 2 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h3)
  · exact k0_ex hG_le 1 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h2)

private lemma five_win_two {G : SimpleGraph (ZMod 5)} (hG_le : G ≤ squareCycleGraph 5)
    (hG_tree : G.IsTree) (hF : (frameIdx 5 G).card = 2)
    (hW : winIdx 5 G = {0, 1} ∨ winIdx 5 G = {0, 2}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 5 k j := by
  rcases hW with hW | hW
  · by_cases h3 : (3 : ZMod 5) ∈ frameIdx 5 G
    · by_cases h4 : (4 : ZMod 5) ∈ frameIdx 5 G
      · have hnot : ∀ x : ZMod 5, x ≠ 3 → x ≠ 4 → x ∉ frameIdx 5 G :=
          fun x hx3 hx4 ↦ notMem_of_card_two hF (by decide : (3 : ZMod 5) ≠ 4) h3 h4 hx3 hx4
        exact k1_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide)
          (hnot _ (by decide) (by decide)) (hnot _ (by decide) (by decide))
          (hnot _ (by decide) (by decide))
      · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
    · exact k0_ex hG_le 2 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h3)
  · by_cases h4 : (4 : ZMod 5) ∈ frameIdx 5 G
    · exact False.elim (no_triangle_of_isTree hG_tree
        (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
        (adj_of_win (a := 2) (by rw [hW]; decide) (by decide)) (adj_of_frame h4 (by decide)))
    · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)

private lemma five_win_three {G : SimpleGraph (ZMod 5)} (hG_le : G ≤ squareCycleGraph 5)
    (hG_tree : G.IsTree) (hF : (frameIdx 5 G).card = 1)
    (hcomp : Finset.univ \ winIdx 5 G = {0, 1} ∨ Finset.univ \ winIdx 5 G = {0, 2}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 5 k j := by
  rcases hcomp with hc | hc
  · have hnotW : ∀ x ∈ ({0, 1} : Finset (ZMod 5)), x ∉ winIdx 5 G := fun x hx ↦
      (Finset.mem_sdiff.mp (hc ▸ hx : x ∈ Finset.univ \ winIdx 5 G)).2
    have hmemW : ∀ x : ZMod 5, x ∉ ({0, 1} : Finset (ZMod 5)) → x ∈ winIdx 5 G := fun x hx ↦ by
      by_contra h; exact hx (hc ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases h1f : (1 : ZMod 5) ∈ frameIdx 5 G
    · exact False.elim (no_triangle_of_isTree hG_tree (adj_of_win (hmemW 2 (by decide)) (by decide))
        (adj_of_win (hmemW 4 (by decide)) (by decide)) (adj_of_frame h1f (by decide)))
    · exact k0_ex hG_le 0 (hnotW 0 (by decide)) (hnotW 1 (by decide)) (by simpa using h1f)
  · have hnotW : ∀ x ∈ ({0, 2} : Finset (ZMod 5)), x ∉ winIdx 5 G := fun x hx ↦
      (Finset.mem_sdiff.mp (hc ▸ hx : x ∈ Finset.univ \ winIdx 5 G)).2
    have hNontriv : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have h2a := mem_edges_around_of_isTree hG_le hG_tree 2
    rw [show (2 : ZMod 5) - 1 = 1 by decide, show (2 : ZMod 5) - 2 = 0 by decide] at h2a
    have hnot : ∀ x : ZMod 5, x ≠ 1 → x ≠ 2 → x ∉ frameIdx 5 G := fun x hx1 hx2 ↦ by
      rcases h2a with h2f | h1f | h2w | h0w
      · exact notMem_of_card_one hF h2f hx2
      · exact notMem_of_card_one hF h1f hx1
      · exact (hnotW _ (by decide) h2w).elim
      · exact (hnotW _ (by decide) h0w).elim
    exact k1_ex hG_le 2 (by simpa using hnotW 2 (by decide))
      (by convert hnotW 0 (by decide); decide) (hnot _ (by decide) (by decide))
      (hnot _ (by decide) (by decide)) (hnot _ (by decide) (by decide))

/-- Every spanning tree of `squareCycleGraph 5` is contained in `stripGraphWithTails 5 k j` for
some $0 \le j \le 4$ and $0 \le k \le \lceil (5 - 2) / 2 \rceil$. -/
theorem exists_le_stripGraphWithTails_of_isTree_five {G : SimpleGraph (ZMod 5)}
    (hG_le : G ≤ squareCycleGraph 5) (hG_tree : G.IsTree) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ 4 ∧ 0 ≤ k ∧ k ≤ ⌈((5 : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails 5 k j := by
  have hceil : ⌈(((5 : ℕ) : ℚ) - 2) / 2⌉ = 2 := by
    rw [ceil_sub_two_div_two_eq (by omega)]; norm_num
  have hceil5 : ⌈((5 : ℚ) - 2) / 2⌉ = 2 := by
    rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num]; exact hceil
  have hsum := card_frameIdx_add_card_winIdx (n := 5) (by omega) hG_le hG_tree
  have hle_tr : ∀ d : ℤ, G.comap (squareCycleTranslateIso 5 d) ≤ squareCycleGraph 5 := fun d _ _ h ↦
    (squareCycleTranslateIso 5 d).map_adj_iff.mp (hG_le h)
  have htr_tr : ∀ d : ℤ, (G.comap (squareCycleTranslateIso 5 d)).IsTree := fun d ↦
    (Iso.comap (squareCycleTranslateIso 5 d).toEquiv G).isTree_iff.mpr hG_tree
  rcases (by omega : (winIdx 5 G).card = 0 ∨ (winIdx 5 G).card = 1 ∨
      (winIdx 5 G).card = 2 ∨ (winIdx 5 G).card = 3 ∨ (winIdx 5 G).card = 4) with
    h0 | h1 | h2 | h3 | h4
  · simpa using exists_le_of_winIdx_empty (by omega) hG_le (Finset.card_eq_zero.mp h0)
      (by omega) hceil
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; let d : ℤ := a.val
    have hW' : winIdx 5 (G.comap (squareCycleTranslateIso 5 d)) = {0} := by
      rw [winIdx_comap_translate, ha, Finset.image_singleton]; simp [d]
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := five_win_one (hle_tr d) (htr_tr d) hW'
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · obtain ⟨d, hd⟩ := normalize_pair_zmod5 h2
    have hF' : (frameIdx 5 (G.comap (squareCycleTranslateIso 5 d))).card = 2 := by
      rw [card_frameIdx_comap_translate]; omega
    have hW' : winIdx 5 (G.comap (squareCycleTranslateIso 5 d)) = {0, 1} ∨
        winIdx 5 (G.comap (squareCycleTranslateIso 5 d)) = {0, 2} := by
      rwa [winIdx_comap_translate]
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := five_win_two (hle_tr d) (htr_tr d) hF' hW'
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · obtain ⟨d, hd⟩ := normalize_pair_zmod5 (S := Finset.univ \ winIdx 5 G) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, h3])
    have hF' : (frameIdx 5 (G.comap (squareCycleTranslateIso 5 d))).card = 1 := by
      rw [card_frameIdx_comap_translate]; omega
    have hcomp : Finset.univ \ winIdx 5 (G.comap (squareCycleTranslateIso 5 d)) = {0, 1} ∨
        Finset.univ \ winIdx 5 (G.comap (squareCycleTranslateIso 5 d)) = {0, 2} := by
      rwa [sdiff_winIdx_comap_translate]
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := five_win_three (hle_tr d) (htr_tr d) hF' hcomp
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · have hF_empty : frameIdx 5 G = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, hm⟩ := exists_notMem_of_card_lt (s := winIdx 5 G) (by rw [ZMod.card]; omega)
    have hm5 : (((m.val : ℤ) + 2 * 2 + 1 : ℤ) : ZMod 5) = m := by
      rw [show (m.val : ℤ) + 2 * 2 + 1 = (m.val : ℤ) + 5 by ring, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val, show ((5 : ℤ) : ZMod 5) = 0 by decide, add_zero]
    have hm_lt := ZMod.val_lt m
    exact ⟨m.val, 2, by omega, by omega, by omega, by rw [hceil5],
      le_stripGraphWithTails_of_idx hG_le 2 m.val (by simpa using hm) (by rw [hm5]; exact hm)
        fun i _ ↦ by simp [hF_empty]⟩

end CaseFive

/-! ### 3. Case $n = 6$ -/

section CaseSix

private lemma zmod6_cases (x : ZMod 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have hlt := ZMod.val_lt x; have hval : (x.val : ZMod 6) = x := ZMod.natCast_zmod_val x
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5)
    with h | h | h | h | h | h <;> rw [← hval, h] <;> norm_num

private lemma normalize_pair_zmod6 {S : Finset (ZMod 6)} (hS : S.card = 2) :
    ∃ d : ℤ, S.image (fun x ↦ x - (d : ZMod 6)) = {0, 1} ∨
      S.image (fun x ↦ x - (d : ZMod 6)) = {0, 2} ∨
      S.image (fun x ↦ x - (d : ZMod 6)) = {0, 3} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have himg : ∀ u : ZMod 6, ({a, b} : Finset (ZMod 6)).image
      (fun x ↦ x - ((u.val : ℤ) : ZMod 6)) = {a - u, b - u} := fun u ↦ by simp
  rcases zmod6_cases (b - a) with h | h | h | h | h | h
  · exact (sub_ne_zero.mpr hab.symm h).elim
  · exact ⟨a.val, Or.inl (by rw [himg a, sub_self, h])⟩
  · exact ⟨a.val, Or.inr (Or.inl (by rw [himg a, sub_self, h]))⟩
  · exact ⟨a.val, Or.inr (Or.inr (by rw [himg a, sub_self, h]))⟩
  · exact ⟨b.val, Or.inr (Or.inl (by
      rw [himg b, sub_self, show a - b = -(b - a) by ring, h, Finset.pair_comm]; decide))⟩
  · exact ⟨b.val, Or.inl (by
      rw [himg b, sub_self, show a - b = -(b - a) by ring, h, Finset.pair_comm]; decide)⟩

private lemma six_win_one {G : SimpleGraph (ZMod 6)} (hG_le : G ≤ squareCycleGraph 6)
    (hG_tree : G.IsTree) (hF : (frameIdx 6 G).card = 4) (hW : winIdx 6 G = {0}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 6 k j := by
  by_cases h2 : (2 : ZMod 6) ∈ frameIdx 6 G
  · by_cases h3 : (3 : ZMod 6) ∈ frameIdx 6 G
    · by_cases h4 : (4 : ZMod 6) ∈ frameIdx 6 G
      · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
        · exfalso
          have hFeq : frameIdx 6 G = {2, 3, 4, 5} := (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
            rcases (by simpa using hy : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) with
              rfl | rfl | rfl | rfl <;> assumption) (by rw [hF]; decide)).symm
          have hNontriv : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
          have h1a := mem_edges_around_of_isTree hG_le hG_tree 1
          rw [show (1 : ZMod 6) - 1 = 0 by decide, show (1 : ZMod 6) - 2 = 5 by decide,
            hFeq, hW] at h1a
          revert h1a; decide
        · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
      · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
    · exact k0_ex hG_le 2 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h3)
  · exact k0_ex hG_le 1 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h2)

private lemma six_win_two {G : SimpleGraph (ZMod 6)} (hG_le : G ≤ squareCycleGraph 6)
    (hG_tree : G.IsTree) (hF : (frameIdx 6 G).card = 3)
    (hW : winIdx 6 G = {0, 1} ∨ winIdx 6 G = {0, 2} ∨ winIdx 6 G = {0, 3}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 6 k j := by
  rcases hW with hW | hW | hW
  · by_cases h3 : (3 : ZMod 6) ∈ frameIdx 6 G
    · by_cases h4 : (4 : ZMod 6) ∈ frameIdx 6 G
      · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
        · have hnot : ∀ x : ZMod 6, x ∉ ({3, 4, 5} : Finset (ZMod 6)) → x ∉ frameIdx 6 G :=
            fun x hx ↦ notMem_of_subset_card_le (t := {3, 4, 5}) (fun y hy ↦ by
              rcases (by simpa using hy : y = 3 ∨ y = 4 ∨ y = 5) with
                rfl | rfl | rfl <;> assumption) (by rw [hF]; decide) hx
          exact k1_ex hG_le 5 (by rw [hW]; decide) (by rw [hW]; decide)
            (hnot _ (by decide)) (hnot _ (by decide)) (hnot _ (by decide))
        · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
      · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
    · exact k0_ex hG_le 2 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h3)
  · by_cases h4 : (4 : ZMod 6) ∈ frameIdx 6 G
    · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
      · exact False.elim (no_cycle4_of_isTree hG_tree (by decide : (0 : ZMod 6) ≠ 4)
          (by decide : (2 : ZMod 6) ≠ 5) (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
          (adj_of_win (a := 2) (by rw [hW]; decide) (by decide)) (adj_of_frame h4 (by decide))
          (adj_of_frame h5 (by decide)))
      · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
    · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
  · by_cases h2 : (2 : ZMod 6) ∈ frameIdx 6 G
    · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
      · exact False.elim (no_cycle4_of_isTree hG_tree (by decide : (0 : ZMod 6) ≠ 3)
          (by decide : (2 : ZMod 6) ≠ 5) (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
          (adj_of_frame h2 (by decide)) (adj_of_win (a := 3) (by rw [hW]; decide) (by decide))
          (adj_of_frame h5 (by decide)))
      · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
    · exact k0_ex hG_le 1 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h2)

private lemma notMem_frameIdx_of_card2_avoid {G : SimpleGraph (ZMod 6)}
    (hG_le : G ≤ squareCycleGraph 6) (hG_tree : G.IsTree) (hF : (frameIdx 6 G).card = 2)
    {u v : ZMod 6} (hu : u ∈ frameIdx 6 G) (hw1 : v ∉ winIdx 6 G)
    (hw2 : v - 2 ∉ winIdx 6 G) (huv1 : u ≠ v) (huv2 : u ≠ v - 1) :
    ∀ x : ZMod 6, x ≠ u → x ≠ v → x ≠ v - 1 → x ∉ frameIdx 6 G := fun x hxu hxv hxv1 ↦ by
  have hNontriv : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  rcases mem_edges_around_of_isTree hG_le hG_tree v with hv | hv1 | hw | hw
  · exact notMem_of_card_two hF huv1 hu hv hxu hxv
  · exact notMem_of_card_two hF huv2 hu hv1 hxu hxv1
  · exact (hw1 hw).elim
  · exact (hw2 hw).elim

private lemma six_win_three {G : SimpleGraph (ZMod 6)} (hG_le : G ≤ squareCycleGraph 6)
    (hG_tree : G.IsTree) (hF : (frameIdx 6 G).card = 2)
    (hW : winIdx 6 G = {0, 2, 1} ∨ winIdx 6 G = {0, 2, 3} ∨ winIdx 6 G = {0, 2, 5}) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 6 k j := by
  rcases hW with hW | hW | hW
  · by_cases h4 : (4 : ZMod 6) ∈ frameIdx 6 G
    · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
      · exact False.elim (no_cycle4_of_isTree hG_tree (by decide : (0 : ZMod 6) ≠ 4)
          (by decide : (2 : ZMod 6) ≠ 5) (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
          (adj_of_win (a := 2) (by rw [hW]; decide) (by decide)) (adj_of_frame h4 (by decide))
          (adj_of_frame h5 (by decide)))
      · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
    · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)
  · by_cases h5 : (5 : ZMod 6) ∈ frameIdx 6 G
    · have hnot := notMem_frameIdx_of_card2_avoid hG_le hG_tree hF h5 (v := 1)
        (by rw [hW]; decide) (by rw [hW]; decide) (by decide) (by decide)
      exact k1_ex hG_le 1 (by rw [hW]; decide) (by rw [hW]; decide)
        (hnot _ (by decide) (by decide) (by decide)) (hnot _ (by decide) (by decide) (by decide))
        (hnot _ (by decide) (by decide) (by decide))
    · exact k0_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h5)
  · by_cases h4 : (4 : ZMod 6) ∈ frameIdx 6 G
    · have hnot5 : (5 : ZMod 6) ∉ frameIdx 6 G := fun h5 ↦
        no_cycle4_of_isTree hG_tree (by decide : (0 : ZMod 6) ≠ 4)
          (by decide : (2 : ZMod 6) ≠ 5) (adj_of_win (a := 0) (by rw [hW]; decide) rfl)
          (adj_of_win (a := 2) (by rw [hW]; decide) (by decide)) (adj_of_frame h4 (by decide))
          (adj_of_frame h5 (by decide))
      have hnot := notMem_frameIdx_of_card2_avoid hG_le hG_tree hF h4 (v := 3)
        (by rw [hW]; decide) (by rw [hW]; decide) (by decide) (by decide)
      exact k1_ex hG_le 4 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using hnot5)
        (hnot _ (by decide) (by decide) (by decide)) (hnot _ (by decide) (by decide) (by decide))
    · exact k0_ex hG_le 3 (by rw [hW]; decide) (by rw [hW]; decide) (by simpa using h4)

private lemma six_win_four {G : SimpleGraph (ZMod 6)} (hG_le : G ≤ squareCycleGraph 6)
    (hF : (frameIdx 6 G).card = 1) (h0 : (0 : ZMod 6) ∉ winIdx 6 G)
    (hodd : (1 : ZMod 6) ∉ winIdx 6 G ∨ (3 : ZMod 6) ∉ winIdx 6 G ∨
      (5 : ZMod 6) ∉ winIdx 6 G) :
    ∃ j k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ G ≤ stripGraphWithTails 6 k j := by
  have hF_uniq := Finset.card_le_one.mp hF.le
  rcases hodd with h1 | h3 | h5
  · by_cases hf1 : (1 : ZMod 6) ∈ frameIdx 6 G
    · refine ⟨1, 2, by omega, by omega, le_stripGraphWithTails_of_idx hG_le 2 1 h1
        (by convert h0; decide) fun i hi hmem ↦ ?_⟩
      rw [Finset.mem_Icc] at hi; have hne1 := hF_uniq _ hmem _ hf1
      rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
        rfl | rfl | rfl | rfl | rfl <;> revert hne1 <;> decide
    · exact k0_ex hG_le 0 h0 (by simpa using h1) (by simpa using hf1)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hF
    have hnot : ∀ y : ZMod 6, y ≠ x → y ∉ frameIdx 6 G := fun y hy hmem ↦
      hy (by rw [hx, Finset.mem_singleton] at hmem; exact hmem)
    by_cases h123 : x = 1 ∨ x = 2 ∨ x = 3
    · refine k1_ex hG_le 3 (by simpa using h3) (by convert h0; decide) ?_ ?_ ?_ <;>
        exact hnot _ (by rcases h123 with rfl | rfl | rfl <;> decide)
    · have h045 : x = 0 ∨ x = 4 ∨ x = 5 := by
        rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      refine k1_ex hG_le 0 h0 (by simpa using h3) ?_ ?_ ?_ <;>
        exact hnot _ (by rcases h045 with rfl | rfl | rfl <;> decide)
  · by_cases hf0 : (0 : ZMod 6) ∈ frameIdx 6 G
    · refine ⟨0, 2, by omega, by omega,
        le_stripGraphWithTails_of_idx hG_le 2 0 h0 h5 fun i hi hmem ↦ ?_⟩
      rw [Finset.mem_Icc] at hi; have hne0 := hF_uniq _ hmem _ hf0
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl <;> revert hne0 <;> decide
    · exact k0_ex hG_le 5 (by simpa using h5) (by convert h0; decide) (by convert hf0; decide)

private lemma exists_adj_winIdx_of_card3 {G : SimpleGraph (ZMod 6)}
    (hW : (winIdx 6 G).card = 3) : ∃ a ∈ winIdx 6 G, a + 2 ∈ winIdx 6 G := by
  by_contra hno; push Not at hno
  have hEO_u : ({0, 2, 4} : Finset (ZMod 6)) ∪ {1, 3, 5} = Finset.univ := by decide
  have hEO_d : Disjoint ({0, 2, 4} : Finset (ZMod 6)) {1, 3, 5} := by decide
  have hsplit : (winIdx 6 G ∩ {0, 2, 4}).card + (winIdx 6 G ∩ {1, 3, 5}).card = 3 := by
    rw [← Finset.card_union_of_disjoint (hEO_d.mono Finset.inter_subset_right
      Finset.inter_subset_right), ← Finset.inter_union_distrib_left, hEO_u, Finset.inter_univ, hW]
  have hE1 : (winIdx 6 G ∩ {0, 2, 4}).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    rw [Finset.mem_inter] at hx hy
    have hnx := hno x hx.1
    have hny := hno y hy.1
    rcases (by simpa using hx.2 : x = 0 ∨ x = 2 ∨ x = 4) with rfl | rfl | rfl <;>
      rcases (by simpa using hy.2 : y = 0 ∨ y = 2 ∨ y = 4) with rfl | rfl | rfl <;>
      first | rfl | exact absurd hy.1 (by convert hnx; decide) |
        exact absurd hx.1 (by convert hny; decide)
  have hO1 : (winIdx 6 G ∩ {1, 3, 5}).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    rw [Finset.mem_inter] at hx hy
    have hnx := hno x hx.1
    have hny := hno y hy.1
    rcases (by simpa using hx.2 : x = 1 ∨ x = 3 ∨ x = 5) with rfl | rfl | rfl <;>
      rcases (by simpa using hy.2 : y = 1 ∨ y = 3 ∨ y = 5) with rfl | rfl | rfl <;>
      first | rfl | exact absurd hy.1 (by convert hnx; decide) |
        exact absurd hx.1 (by convert hny; decide)
  omega

private lemma normalize_winIdx_card3_six {G : SimpleGraph (ZMod 6)} (hG_tree : G.IsTree)
    (hW : (winIdx 6 G).card = 3) :
    ∃ d : ℤ, let W' := winIdx 6 (G.comap (squareCycleTranslateIso 6 d))
      W' = {0, 2, 1} ∨ W' = {0, 2, 3} ∨ W' = {0, 2, 5} := by
  obtain ⟨a, ha, hb⟩ := exists_adj_winIdx_of_card3 hW
  have hc : a + 4 ∉ winIdx 6 G := fun hc ↦ no_triangle_of_isTree hG_tree (adj_of_win ha rfl)
    (adj_of_win hb rfl) (adj_of_win (a := a + 2 + 2)
      (by rwa [add_assoc, show (2 : ZMod 6) + 2 = 4 by decide])
      (by rw [add_assoc, add_assoc, show (2 : ZMod 6) + (2 + 2) = 0 by decide, add_zero]))
  refine ⟨a.val, ?_⟩
  set W' := winIdx 6 (G.comap (squareCycleTranslateIso 6 a.val))
  have hW'eq : W' = (winIdx 6 G).image (fun x ↦ x - a) := by
    simp only [W', winIdx_comap_translate, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h0 : (0 : ZMod 6) ∈ W' := hW'eq ▸ Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
  have h2 : (2 : ZMod 6) ∈ W' := hW'eq ▸ Finset.mem_image.mpr ⟨a + 2, hb, by ring⟩
  have h4 : (4 : ZMod 6) ∉ W' := by
    rw [hW'eq, Finset.mem_image]; rintro ⟨x, hx, hxa⟩
    exact hc (sub_left_injective (hxa.trans (by ring : (4 : ZMod 6) = a + 4 - a)) ▸ hx)
  have hsub : ({0, 2} : Finset (ZMod 6)) ⊆ W' := fun x hx ↦ by
    rcases (by simpa using hx : x = 0 ∨ x = 2) with rfl | rfl <;> assumption
  have hsdiff : (W' \ {0, 2}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_winIdx_comap_translate, hW,
      show ({0, 2} : Finset (ZMod 6)).card = 2 by decide]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
  have hzW : z ∈ W' \ {0, 2} := hz ▸ Finset.mem_singleton_self z
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hzW
  have hW'is : W' = {0, 2, z} := by
    rw [← Finset.sdiff_union_of_subset hsub, hz]; ext x; simp; tauto
  have hz4 : z ≠ 4 := fun h ↦ h4 (h ▸ hzW.1)
  rcases zmod6_cases z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hzW.2 (Or.inl rfl)).elim
  · exact Or.inl hW'is
  · exact (hzW.2 (Or.inr rfl)).elim
  · exact Or.inr (Or.inl hW'is)
  · exact (hz4 rfl).elim
  · exact Or.inr (Or.inr hW'is)

private lemma normalize_winIdx_card4_six {G : SimpleGraph (ZMod 6)} (hG_tree : G.IsTree)
    (hW : (winIdx 6 G).card = 4) :
    ∃ d : ℤ, let W' := winIdx 6 (G.comap (squareCycleTranslateIso 6 d))
      (0 : ZMod 6) ∉ W' ∧
      ((1 : ZMod 6) ∉ W' ∨ (3 : ZMod 6) ∉ W' ∨ (5 : ZMod 6) ∉ W') := by
  obtain ⟨a, ha⟩ := exists_notMem_of_card_lt (s := winIdx 6 G) (by rw [ZMod.card, hW]; omega)
  refine ⟨a.val, ?_, ?_⟩
  · rw [winIdx_comap_translate, Finset.mem_image]; rintro ⟨y, hy, hya⟩
    have hy_eq : y = a := by simpa [sub_eq_zero] using hya
    exact ha (hy_eq ▸ hy)
  · by_contra hall; push Not at hall
    have htree' : (G.comap (squareCycleTranslateIso 6 a.val)).IsTree :=
      (Iso.comap (squareCycleTranslateIso 6 a.val).toEquiv G).isTree_iff.mpr hG_tree
    exact no_triangle_of_isTree htree' (adj_of_win hall.1 (by decide))
      (adj_of_win hall.2.1 (by decide)) (adj_of_win hall.2.2 (by decide))

/-- Every spanning tree of `squareCycleGraph 6` is contained in `stripGraphWithTails 6 k j` for
some $0 \le j \le 5$ and $0 \le k \le \lceil (6 - 2) / 2 \rceil$. -/
theorem exists_le_stripGraphWithTails_of_isTree_six {G : SimpleGraph (ZMod 6)}
    (hG_le : G ≤ squareCycleGraph 6) (hG_tree : G.IsTree) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ 5 ∧ 0 ≤ k ∧ k ≤ ⌈((6 : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails 6 k j := by
  have hceil : ⌈(((6 : ℕ) : ℚ) - 2) / 2⌉ = 2 := by
    rw [ceil_sub_two_div_two_eq (by omega)]; norm_num
  have hsum := card_frameIdx_add_card_winIdx (n := 6) (by omega) hG_le hG_tree
  have hle_tr : ∀ d : ℤ, G.comap (squareCycleTranslateIso 6 d) ≤ squareCycleGraph 6 := fun d _ _ h ↦
    (squareCycleTranslateIso 6 d).map_adj_iff.mp (hG_le h)
  have htr_tr : ∀ d : ℤ, (G.comap (squareCycleTranslateIso 6 d)).IsTree := fun d ↦
    (Iso.comap (squareCycleTranslateIso 6 d).toEquiv G).isTree_iff.mpr hG_tree
  have hW_ne5 : (winIdx 6 G).card ≠ 5 := by
    intro h5; have hF_empty : frameIdx 6 G = ∅ := Finset.card_eq_zero.mp (by omega)
    have hle_win : G ≤ windowCycleGraph 6 := fun u v huv ↦ by
      rw [windowCycleGraph_adj]; refine ⟨huv.ne, ?_⟩
      rcases (squareCycleGraph_adj.mp (hG_le huv)).2 with h | h | h | h
      · exact (Finset.notMem_empty v (hF_empty ▸ (mem_frameIdx_iff 6 G v).mpr
          (by rw [show v + 1 = u by linear_combination -h]; exact huv.symm))).elim
      · exact Or.inl h
      · exact (Finset.notMem_empty u (hF_empty ▸ (mem_frameIdx_iff 6 G u).mpr
          (by rw [show u + 1 = v by linear_combination -h]; exact huv))).elim
      · exact Or.inr h
    exact absurd ((connected_windowCycleGraph_iff_odd (n := 6) (by omega)).mp
      (hG_tree.connected.mono hle_win)) (by decide)
  rcases (by omega : (winIdx 6 G).card = 0 ∨ (winIdx 6 G).card = 1 ∨
      (winIdx 6 G).card = 2 ∨ (winIdx 6 G).card = 3 ∨ (winIdx 6 G).card = 4) with
    h0 | h1 | h2 | h3 | h4
  · simpa using exists_le_of_winIdx_empty (by omega) hG_le (Finset.card_eq_zero.mp h0)
      (by omega) hceil
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; let d : ℤ := a.val
    have hF' : (frameIdx 6 (G.comap (squareCycleTranslateIso 6 d))).card = 4 := by
      rw [card_frameIdx_comap_translate]; omega
    have hW' : winIdx 6 (G.comap (squareCycleTranslateIso 6 d)) = {0} := by
      rw [winIdx_comap_translate, ha, Finset.image_singleton]; simp [d]
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := six_win_one (hle_tr d) (htr_tr d) hF' hW'
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · obtain ⟨d, hd⟩ := normalize_pair_zmod6 h2
    have hF' : (frameIdx 6 (G.comap (squareCycleTranslateIso 6 d))).card = 3 := by
      rw [card_frameIdx_comap_translate]; omega
    have hW' : winIdx 6 (G.comap (squareCycleTranslateIso 6 d)) = {0, 1} ∨
        winIdx 6 (G.comap (squareCycleTranslateIso 6 d)) = {0, 2} ∨
        winIdx 6 (G.comap (squareCycleTranslateIso 6 d)) = {0, 3} := by
      rwa [winIdx_comap_translate]
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := six_win_two (hle_tr d) (htr_tr d) hF' hW'
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · obtain ⟨d, hd⟩ := normalize_winIdx_card3_six hG_tree h3
    have hF' : (frameIdx 6 (G.comap (squareCycleTranslateIso 6 d))).card = 2 := by
      rw [card_frameIdx_comap_translate]; omega
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := six_win_three (hle_tr d) (htr_tr d) hF' hd
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle
  · obtain ⟨d, h0not, hoddnot⟩ := normalize_winIdx_card4_six hG_tree h4
    have hF' : (frameIdx 6 (G.comap (squareCycleTranslateIso 6 d))).card = 1 := by
      rw [card_frameIdx_comap_translate]; omega
    obtain ⟨j₀, k, hk₀, hk₁, hle⟩ := six_win_four (hle_tr d) hF' h0not hoddnot
    simpa using exists_le_stripGraphWithTails_of_comap (by omega) d k j₀ hk₀ hk₁ hceil hle

end CaseSix

end Papers.arxiv_2302_09283

end
