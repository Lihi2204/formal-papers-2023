module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2312_09999.ExtremalGraphDef

import Mathlib.Tactic.Ring

/-!
# Edge Count and Cycle-Length Exclusion for the Extremal Cactus-Block Graph

This module proves the exact edge count and $(0 \pmod 4)$-cycle-freeness of the $n$-vertex extremal
block-gluing graph `Papers.arxiv_2312_09999.extremalCycleModFourGraph` ($G_n$, defined in
`Papers/arxiv_2312_09999/ExtremalGraphDef.lean`) for `n ≥ 1`, together with a cycle existence
witness for `n ≥ 3`.

## Main declarations

* `Papers.arxiv_2312_09999.card_edgeFinset_extremalCycleModFourGraph`: exact edge count
  `((extremalCycleModFourGraph n).edgeFinset.card : ℤ) = ⌊(19 : ℚ) / 12 * (n - 1)⌋` for $n \ge 1$.
* `Papers.arxiv_2312_09999.not_dvd_four_length_isCycle_extremalCycleModFourGraph`: every cycle
  in `extremalCycleModFourGraph n` has length not divisible by $4$ (for $n \ge 1$).
* `Papers.arxiv_2312_09999.exists_isCycle_extremalCycleModFourGraph`: for $n \ge 3$,
  `extremalCycleModFourGraph n` contains at least one cycle.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 4 (`\label{extremal}`, lines 635–644):
  `card_edgeFinset_extremalCycleModFourGraph`,
  `not_dvd_four_length_isCycle_extremalCycleModFourGraph`, and
  `exists_isCycle_extremalCycleModFourGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Edge Count Formula of `extremalCycleModFourGraph` -/

private lemma ext_floor_formula (n : ℕ) (hn : 1 ≤ n) :
    ((19 * extQ1 n + 11 * extQ2 n + 3 * extQ3 n + extR3 n : ℕ) : ℤ) =
      ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋ := by
  have hr1_eq : extR1 n = 7 * extQ2 n + 2 * extQ3 n + extR3 n := by
    have h2 : 7 * extQ2 n + extR2 n = extR1 n := Nat.div_add_mod (extR1 n) 7
    have h3 : 2 * extQ3 n + extR3 n = extR2 n := Nat.div_add_mod (extR2 n) 2
    omega
  have hr1_lt : extR1 n < 12 := Nat.mod_lt _ (by decide)
  have hq : (19 : ℚ) / 12 * ((n : ℚ) - 1) =
      (((19 * extQ1 n + 11 * extQ2 n + 3 * extQ3 n + extR3 n : ℕ) : ℤ) : ℚ) +
        (19 * (extR1 n : ℚ) - 12 * (11 * (extQ2 n : ℚ) + 3 * (extQ3 n : ℚ) + (extR3 n : ℚ))) /
          12 := by
    have hn_q : (n : ℚ) - 1 = 12 * (extQ1 n : ℚ) + (extR1 n : ℚ) := by
      have h1 : 12 * extQ1 n + extR1 n = n - 1 := Nat.div_add_mod (n - 1) 12
      have hn1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast Nat.sub_add_cancel hn
      rw [← hn1, ← h1]
      push_cast; ring
    rw [hn_q]
    push_cast
    ring
  rw [hq, Int.floor_intCast_add]
  suffices hzero : ⌊(19 * (extR1 n : ℚ) -
      12 * (11 * (extQ2 n : ℚ) + 3 * (extQ3 n : ℚ) + (extR3 n : ℚ))) / 12⌋ = 0 by
    simp [hzero]
  rw [Int.floor_eq_zero_iff]
  rcases (by omega : extR1 n = 0 ∨ extR1 n = 1 ∨ extR1 n = 2 ∨ extR1 n = 3 ∨ extR1 n = 4 ∨
      extR1 n = 5 ∨ extR1 n = 6 ∨ extR1 n = 7 ∨ extR1 n = 8 ∨ extR1 n = 9 ∨
      extR1 n = 10 ∨ extR1 n = 11) with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have hq2 : extQ2 n = extR1 n / 7 := rfl
    have hq3 : extQ3 n = (extR1 n % 7) / 2 := rfl
    have hr3 : extR3 n = (extR1 n % 7) % 2 := rfl
    simp only [h, hq2, hq3, hr3]
    norm_num

private noncomputable def l13EdgeFinset (n : ℕ) (hn : 1 ≤ n) (i : Fin (extQ1 n)) :
    Finset (Sym2 (Fin n)) :=
  l13Graph.edgeFinset.map ⟨Sym2.map (fun v ↦ ⟨l13Embed i.val v, l13Embed_lt i.isLt hn v⟩),
    Sym2.map.injective (fun _ _ h ↦ l13Embed_inj i.val (Fin.mk.inj h))⟩

private noncomputable def l8EdgeFinset (n : ℕ) (hn : 1 ≤ n) (hq2 : extQ2 n = 1) :
    Finset (Sym2 (Fin n)) :=
  l8Graph.edgeFinset.map ⟨Sym2.map (fun v ↦ ⟨l8Embed n v, l8Embed_lt hq2 hn v⟩),
    Sym2.map.injective (fun _ _ h ↦ l8Embed_inj n (Fin.mk.inj h))⟩

private noncomputable def k3EdgeFinset (n : ℕ) (hn : 1 ≤ n) (j : Fin (extQ3 n)) :
    Finset (Sym2 (Fin n)) :=
  (completeGraph (Fin 3)).edgeFinset.map
    ⟨Sym2.map (fun v ↦ ⟨k3Embed n j.val v, k3Embed_lt j.isLt hn v⟩),
      Sym2.map.injective (fun _ _ h ↦ k3Embed_inj n j.val (Fin.mk.inj h))⟩

private noncomputable def extEdgeList (n : ℕ) (hn : 1 ≤ n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.biUnion (l13EdgeFinset n hn)) ∪
  (if hq2 : extQ2 n = 1 then l8EdgeFinset n hn hq2 else ∅) ∪
  (Finset.univ.biUnion (k3EdgeFinset n hn)) ∪
  (if hr3 : extR3 n = 1 then {s(⟨0, hn⟩, ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩)} else ∅)

private lemma adj_mem_extEdgeList_of_root {n : ℕ} (hn : 1 ≤ n) {u v : Fin n}
    (hu0 : u.val = 0) (hv0 : v.val ≠ 0) :
    (extremalCycleModFourGraph n).Adj u v → s(u, v) ∈ extEdgeList n hn := by
  intro hadj
  have hu_eq : u = ⟨0, hn⟩ := Fin.ext hu0; subst hu_eq
  have hbv_ge := blockOfIdx_pos hv0
  by_cases h1 : blockOfIdx n v ≤ extQ1 n
  · obtain ⟨x, _, hvx⟩ := blockOfIdx_mem_l13 hv0 hbv_ge h1
    have hi : blockOfIdx n v - 1 < extQ1 n := by omega
    have hadj13 : l13Graph.Adj 0 x := by
      rw [← l13Embed_adj hi hn 0 x]
      rwa [show (⟨l13Embed (blockOfIdx n v - 1) 0, l13Embed_lt hi hn 0⟩ : Fin n) = ⟨0, hn⟩ from
        Fin.ext (l13Embed_zero _),
        show (⟨l13Embed (blockOfIdx n v - 1) x, l13Embed_lt hi hn x⟩ : Fin n) = v from Fin.ext hvx]
    simp only [extEdgeList, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      l13EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, mem_edgeFinset]
    left; left; left
    refine ⟨⟨blockOfIdx n v - 1, hi⟩, s(0, x), hadj13, ?_⟩
    simp only [Sym2.map_mk, Sym2.eq_iff]
    exact Or.inl ⟨Fin.ext (l13Embed_zero (blockOfIdx n v - 1)), Fin.ext hvx⟩
  · by_cases h2 : blockOfIdx n v ≤ extQ1 n + extQ2 n
    · obtain ⟨hq2, x, _, hvx⟩ := blockOfIdx_mem_l8 hn hv0 (by omega) h2
      have hadj8 : l8Graph.Adj 0 x := by
        rw [← l8Embed_adj hq2 hn 0 x]
        rwa [show (⟨l8Embed n 0, l8Embed_lt hq2 hn 0⟩ : Fin n) = ⟨0, hn⟩ from
          Fin.ext (l8Embed_zero n),
          show (⟨l8Embed n x, l8Embed_lt hq2 hn x⟩ : Fin n) = v from Fin.ext hvx]
      simp only [extEdgeList, Finset.mem_union]
      left; left; right
      have hdite :
          (if h : extQ2 n = 1 then l8EdgeFinset n hn h else ∅) = l8EdgeFinset n hn hq2 := by
        split_ifs; rfl
      rw [hdite]
      simp only [l8EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset]
      refine ⟨s(0, x), hadj8, ?_⟩
      simp only [Sym2.map_mk, Sym2.eq_iff]
      exact Or.inl ⟨Fin.ext (l8Embed_zero n), Fin.ext hvx⟩
    · by_cases h3 : blockOfIdx n v ≤ extQ1 n + extQ2 n + extQ3 n
      · obtain ⟨j, hj, x, _, hx0, hvx⟩ := blockOfIdx_mem_k3 hv0 (by omega) h3
        have hadj3 : (completeGraph (Fin 3)).Adj 0 x := by
          simp only [completeGraph_eq_top, top_adj, ne_eq]
          intro h0x; apply hx0; rw [← h0x]; rfl
        simp only [extEdgeList, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          k3EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, mem_edgeFinset]
        left; right
        refine ⟨⟨j, hj⟩, s(0, x), hadj3, ?_⟩
        simp only [Sym2.map_mk, Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext (k3Embed_zero n j), Fin.ext hvx⟩
      · obtain ⟨hr3, _, hvk⟩ := blockOfIdx_mem_k2 hn hv0 (by omega)
        simp only [extEdgeList, Finset.mem_union]
        right
        have hdite : (if h : extR3 n = 1 then
            ({s((⟨0, hn⟩ : Fin n), ⟨k2Embed n 1, k2Embed_lt h hn 1⟩)} : Finset (Sym2 (Fin n)))
            else ∅) = {s((⟨0, hn⟩ : Fin n), ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩)} := by
          split_ifs; rfl
        rw [hdite, Finset.mem_singleton]
        congr 1; exact Fin.ext hvk

private lemma edge_eq_extEdgeList (n : ℕ) (hn : 1 ≤ n) :
    (extremalCycleModFourGraph n).edgeFinset = extEdgeList n hn := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  rw [mem_edgeFinset, mem_edgeSet]
  constructor
  · intro hadj
    by_cases hu0 : u.val = 0
    · exact adj_mem_extEdgeList_of_root hn hu0
        (fun h ↦ (ne_of_adj _ hadj) (Fin.ext (hu0.trans h.symm))) hadj
    · by_cases hv0 : v.val = 0
      · rw [Sym2.eq_swap]
        exact adj_mem_extEdgeList_of_root hn hv0 hu0 hadj.symm
      · have hbu_eq : blockOfIdx n u = blockOfIdx n v := adj_same_block_or_zero hadj hu0 hv0
        have hbu_ge := blockOfIdx_pos hu0
        by_cases h1 : blockOfIdx n u ≤ extQ1 n
        · obtain ⟨x, _, hux⟩ := blockOfIdx_mem_l13 hu0 hbu_ge h1
          obtain ⟨y, _, hvy⟩ := blockOfIdx_mem_l13 hv0 (hbu_eq ▸ hbu_ge) (hbu_eq ▸ h1)
          have hi : blockOfIdx n u - 1 < extQ1 n := by omega
          have hy' : l13Embed (blockOfIdx n u - 1) y = v.val := hbu_eq ▸ hvy
          have hadj13 : l13Graph.Adj x y := by
            rw [← l13Embed_adj hi hn x y]
            rwa [show (⟨l13Embed (blockOfIdx n u - 1) x, l13Embed_lt hi hn x⟩ : Fin n) = u from
              Fin.ext hux,
              show (⟨l13Embed (blockOfIdx n u - 1) y, l13Embed_lt hi hn y⟩ : Fin n) = v from
                Fin.ext hy']
          simp only [extEdgeList, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            l13EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, mem_edgeFinset]
          left; left; left
          refine ⟨⟨blockOfIdx n u - 1, hi⟩, s(x, y), hadj13, ?_⟩
          simp only [Sym2.map_mk, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext hux, Fin.ext hy'⟩
        · by_cases h2 : blockOfIdx n u ≤ extQ1 n + extQ2 n
          · obtain ⟨hq2, x, _, hux⟩ := blockOfIdx_mem_l8 hn hu0 (by omega) h2
            obtain ⟨_, y, _, hvy⟩ := blockOfIdx_mem_l8 hn hv0 (hbu_eq ▸ by omega) (hbu_eq ▸ h2)
            have hadj8 : l8Graph.Adj x y := by
              rw [← l8Embed_adj hq2 hn x y]
              rwa [show (⟨l8Embed n x, l8Embed_lt hq2 hn x⟩ : Fin n) = u from Fin.ext hux,
                show (⟨l8Embed n y, l8Embed_lt hq2 hn y⟩ : Fin n) = v from Fin.ext hvy]
            simp only [extEdgeList, Finset.mem_union]
            left; left; right
            have hdite : (if h : extQ2 n = 1 then l8EdgeFinset n hn h else ∅) =
                l8EdgeFinset n hn hq2 := by split_ifs; rfl
            rw [hdite]
            simp only [l8EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset]
            refine ⟨s(x, y), hadj8, ?_⟩
            simp only [Sym2.map_mk, Sym2.eq_iff]
            exact Or.inl ⟨Fin.ext hux, Fin.ext hvy⟩
          · by_cases h3 : blockOfIdx n u ≤ extQ1 n + extQ2 n + extQ3 n
            · obtain ⟨j, hj, x, hbu_j, _, hux⟩ := blockOfIdx_mem_k3 hu0 (by omega) h3
              obtain ⟨j', _, y, hbv_j, _, hvy⟩ :=
                blockOfIdx_mem_k3 hv0 (hbu_eq ▸ by omega) (hbu_eq ▸ h3)
              have hjj' : j = j' := by omega
              subst hjj'
              have hadj3 : (completeGraph (Fin 3)).Adj x y := by
                have hne_xy : x ≠ y := fun h ↦ (extremalCycleModFourGraph n).ne_of_adj hadj
                  (Fin.ext (by rw [← hux, ← hvy, h]))
                simp [hne_xy]
              simp only [extEdgeList, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
                k3EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, true_and,
                mem_edgeFinset]
              left; right
              refine ⟨⟨j, hj⟩, s(x, y), hadj3, ?_⟩
              simp only [Sym2.map_mk, Sym2.eq_iff]
              exact Or.inl ⟨Fin.ext hux, Fin.ext hvy⟩
            · obtain ⟨_, _, huk⟩ := blockOfIdx_mem_k2 hn hu0 (by omega)
              obtain ⟨_, _, hvk⟩ := blockOfIdx_mem_k2 hn hv0 (hbu_eq ▸ by omega)
              have huv : u = v := Fin.ext (huk.trans hvk.symm)
              exact ((extremalCycleModFourGraph n).ne_of_adj hadj huv).elim
  · simp only [extEdgeList, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      l13EdgeFinset, l8EdgeFinset, k3EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, mem_edgeFinset]
    rintro (((⟨i, e, he, hmap⟩ | h8) | ⟨j, e, he, hmap⟩) | hk2)
    · induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact (l13Embed_adj i.isLt hn a b).mpr he
        · rw [← ha, ← hb]; exact (l13Embed_adj i.isLt hn b a).mpr he.symm
    · by_cases hq2 : extQ2 n = 1
      · simp only [hq2, ↓reduceDIte, Finset.mem_map, Function.Embedding.coeFn_mk] at h8
        obtain ⟨e, he, hmap⟩ := h8
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← ha, ← hb]; exact (l8Embed_adj hq2 hn a b).mpr (mem_edgeFinset.mp he)
          · rw [← ha, ← hb]; exact (l8Embed_adj hq2 hn b a).mpr (mem_edgeFinset.mp he).symm
      · simp [hq2] at h8
    · induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        have hab : a ≠ b := (completeGraph (Fin 3)).ne_of_adj he
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact (k3Embed_adj j.isLt hn a b).mpr hab
        · rw [← ha, ← hb]; exact (k3Embed_adj j.isLt hn b a).mpr hab.symm
    · split_ifs at hk2 with hr3
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hk2
        rcases hk2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact k2Embed_adj_01 hr3 hn
        · rw [ha, hb]; exact (k2Embed_adj_01 hr3 hn).symm
      · simp at hk2

private lemma sym2_mem_nonroot_block_l13 {n : ℕ} (hn : 1 ≤ n) {i : Fin (extQ1 n)}
    {e : Sym2 (Fin 13)} (he : e ∈ l13Graph.edgeFinset) :
    ∃ x ∈ e.map (fun v ↦ (⟨l13Embed i.val v, l13Embed_lt i.isLt hn v⟩ : Fin n)),
      x.val ≠ 0 ∧ blockOfIdx n x = 1 + i.val := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := l13Graph.ne_of_adj (mem_edgeFinset.mp he)
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext (ha0.trans h.symm))
      refine ⟨⟨l13Embed i.val b, l13Embed_lt i.isLt hn b⟩, ?_, ?_,
        blockOfIdx_l13Embed i.isLt hn b hb0⟩
      · simp [Sym2.map_mk]
      · exact mt (l13Embed_eq_zero_iff i.val b).mp hb0
    · refine ⟨⟨l13Embed i.val a, l13Embed_lt i.isLt hn a⟩, ?_, ?_,
        blockOfIdx_l13Embed i.isLt hn a ha0⟩
      · simp [Sym2.map_mk]
      · exact mt (l13Embed_eq_zero_iff i.val a).mp ha0

private lemma sym2_mem_nonroot_block_l8 {n : ℕ} (hn : 1 ≤ n) (hq2 : extQ2 n = 1)
    {e : Sym2 (Fin 8)} (he : e ∈ l8Graph.edgeFinset) :
    ∃ x ∈ e.map (fun v ↦ (⟨l8Embed n v, l8Embed_lt hq2 hn v⟩ : Fin n)),
      x.val ≠ 0 ∧ blockOfIdx n x = 1 + extQ1 n := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := l8Graph.ne_of_adj (mem_edgeFinset.mp he)
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext (ha0.trans h.symm))
      refine ⟨⟨l8Embed n b, l8Embed_lt hq2 hn b⟩, ?_, ?_,
        blockOfIdx_l8Embed hq2 hn b hb0⟩
      · simp [Sym2.map_mk]
      · exact mt (l8Embed_eq_zero_iff n b).mp hb0
    · refine ⟨⟨l8Embed n a, l8Embed_lt hq2 hn a⟩, ?_, ?_,
        blockOfIdx_l8Embed hq2 hn a ha0⟩
      · simp [Sym2.map_mk]
      · exact mt (l8Embed_eq_zero_iff n a).mp ha0

private lemma sym2_mem_nonroot_block_k3 {n : ℕ} (hn : 1 ≤ n) {j : Fin (extQ3 n)}
    {e : Sym2 (Fin 3)} (he : e ∈ (completeGraph (Fin 3)).edgeFinset) :
    ∃ x ∈ e.map (fun v ↦ (⟨k3Embed n j.val v, k3Embed_lt j.isLt hn v⟩ : Fin n)),
      x.val ≠ 0 ∧ blockOfIdx n x = 1 + extQ1 n + extQ2 n + j.val := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (completeGraph (Fin 3)).ne_of_adj (mem_edgeFinset.mp he)
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext (ha0.trans h.symm))
      refine ⟨⟨k3Embed n j.val b, k3Embed_lt j.isLt hn b⟩, ?_, ?_,
        blockOfIdx_k3Embed j.isLt hn b hb0⟩
      · simp [Sym2.map_mk]
      · exact mt (k3Embed_eq_zero_iff n j.val b).mp hb0
    · refine ⟨⟨k3Embed n j.val a, k3Embed_lt j.isLt hn a⟩, ?_, ?_,
        blockOfIdx_k3Embed j.isLt hn a ha0⟩
      · simp [Sym2.map_mk]
      · exact mt (k3Embed_eq_zero_iff n j.val a).mp ha0

private lemma all_nonroot_block_l13 {n : ℕ} (hn : 1 ≤ n) {i : Fin (extQ1 n)}
    {e : Sym2 (Fin 13)} {x : Fin n}
    (hx : x ∈ e.map (fun v ↦ (⟨l13Embed i.val v, l13Embed_lt i.isLt hn v⟩ : Fin n)))
    (hx0 : x.val ≠ 0) : blockOfIdx n x = 1 + i.val := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · have ha0 : a.val ≠ 0 := fun h ↦ hx0 ((l13Embed_eq_zero_iff i.val a).mpr h)
      exact blockOfIdx_l13Embed i.isLt hn a ha0
    · have hb0 : b.val ≠ 0 := fun h ↦ hx0 ((l13Embed_eq_zero_iff i.val b).mpr h)
      exact blockOfIdx_l13Embed i.isLt hn b hb0

private lemma all_nonroot_block_l8 {n : ℕ} (hn : 1 ≤ n) (hq2 : extQ2 n = 1)
    {e : Sym2 (Fin 8)} {x : Fin n}
    (hx : x ∈ e.map (fun v ↦ (⟨l8Embed n v, l8Embed_lt hq2 hn v⟩ : Fin n)))
    (hx0 : x.val ≠ 0) : blockOfIdx n x = 1 + extQ1 n := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · have ha0 : a.val ≠ 0 := fun h ↦ hx0 ((l8Embed_eq_zero_iff n a).mpr h)
      exact blockOfIdx_l8Embed hq2 hn a ha0
    · have hb0 : b.val ≠ 0 := fun h ↦ hx0 ((l8Embed_eq_zero_iff n b).mpr h)
      exact blockOfIdx_l8Embed hq2 hn b hb0

private lemma all_nonroot_block_k3 {n : ℕ} (hn : 1 ≤ n) {j : Fin (extQ3 n)}
    {e : Sym2 (Fin 3)} {x : Fin n}
    (hx : x ∈ e.map (fun v ↦ (⟨k3Embed n j.val v, k3Embed_lt j.isLt hn v⟩ : Fin n)))
    (hx0 : x.val ≠ 0) : blockOfIdx n x = 1 + extQ1 n + extQ2 n + j.val := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · have ha0 : a.val ≠ 0 := fun h ↦ hx0 ((k3Embed_eq_zero_iff n j.val a).mpr h)
      exact blockOfIdx_k3Embed j.isLt hn a ha0
    · have hb0 : b.val ≠ 0 := fun h ↦ hx0 ((k3Embed_eq_zero_iff n j.val b).mpr h)
      exact blockOfIdx_k3Embed j.isLt hn b hb0

/-- For `n ≥ 1`, `extremalCycleModFourGraph n` has exactly `⌊19 / 12 * (n - 1)⌋` edges. -/
theorem card_edgeFinset_extremalCycleModFourGraph (n : ℕ) (hn : 1 ≤ n) :
    (((extremalCycleModFourGraph n).edgeFinset.card : ℕ) : ℤ) =
      ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋ := by
  rw [edge_eq_extEdgeList n hn, ← ext_floor_formula n hn]
  congr 1
  unfold extEdgeList
  let S1 : Finset (Sym2 (Fin n)) := Finset.univ.biUnion (l13EdgeFinset n hn)
  let S2 : Finset (Sym2 (Fin n)) :=
    if hq2 : extQ2 n = 1 then l8EdgeFinset n hn hq2 else ∅
  let S3 : Finset (Sym2 (Fin n)) := Finset.univ.biUnion (k3EdgeFinset n hn)
  let S4 : Finset (Sym2 (Fin n)) :=
    if hr3 : extR3 n = 1 then {s(⟨0, hn⟩, ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩)} else ∅
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [S1, Finset.mem_biUnion, Finset.mem_univ, l13EdgeFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and] at he1
    obtain ⟨i, a, ha, rfl⟩ := he1
    obtain ⟨x, hx_mem, hx0, hbx⟩ := sym2_mem_nonroot_block_l13 hn ha
    dsimp only [S2] at he2
    split_ifs at he2 with hq2
    · rw [l8EdgeFinset, Finset.mem_map] at he2
      obtain ⟨b, _, hmap⟩ := he2
      have hbx' := all_nonroot_block_l8 hn hq2 (hmap ▸ hx_mem) hx0
      omega
    · simp at he2
  have h12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro e he12 he3
    simp only [S3, Finset.mem_biUnion, Finset.mem_univ, k3EdgeFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and] at he3
    obtain ⟨j, c, hc, rfl⟩ := he3
    obtain ⟨x, hx_mem, hx0, hbx⟩ := sym2_mem_nonroot_block_k3 hn hc
    rcases Finset.mem_union.mp he12 with he1 | he2
    · simp only [S1, Finset.mem_biUnion, Finset.mem_univ, l13EdgeFinset, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and] at he1
      obtain ⟨i, a, _, hmap⟩ := he1
      have hbx' := all_nonroot_block_l13 hn (hmap ▸ hx_mem) hx0
      omega
    · dsimp only [S2] at he2
      split_ifs at he2 with hq2
      · rw [l8EdgeFinset, Finset.mem_map] at he2
        obtain ⟨b, _, hmap⟩ := he2
        have hbx' := all_nonroot_block_l8 hn hq2 (hmap ▸ hx_mem) hx0
        omega
      · simp at he2
  have h123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro e he123 he4
    dsimp only [S4] at he4
    split_ifs at he4 with hr3
    · rw [Finset.mem_singleton] at he4
      subst he4
      have hx_mem : (⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩ : Fin n) ∈
          s((⟨0, hn⟩ : Fin n), ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩) :=
        Sym2.mem_mk_right _ _
      have hx0 : (⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩ : Fin n).val ≠ 0 :=
        k2Embed_one_ne_zero n
      have hbx := blockOfIdx_k2Embed hr3 hn
      rcases Finset.mem_union.mp he123 with he12 | he3
      · rcases Finset.mem_union.mp he12 with he1 | he2
        · simp only [S1, Finset.mem_biUnion, Finset.mem_univ, l13EdgeFinset, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and] at he1
          obtain ⟨i, a, _, hmap⟩ := he1
          have hbx' := all_nonroot_block_l13 hn (hmap ▸ hx_mem) hx0
          omega
        · dsimp only [S2] at he2
          split_ifs at he2 with hq2
          · rw [l8EdgeFinset, Finset.mem_map] at he2
            obtain ⟨b, _, hmap⟩ := he2
            have hbx' := all_nonroot_block_l8 hn hq2 (hmap ▸ hx_mem) hx0
            omega
          · simp at he2
      · simp only [S3, Finset.mem_biUnion, Finset.mem_univ, k3EdgeFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and] at he3
        obtain ⟨j, c, _, hmap⟩ := he3
        have hbx' := all_nonroot_block_k3 hn (hmap ▸ hx_mem) hx0
        omega
    · simp at he4
  change (S1 ∪ S2 ∪ S3 ∪ S4).card = 19 * extQ1 n + 11 * extQ2 n + 3 * extQ3 n + extR3 n
  rw [Finset.card_union_of_disjoint h123_4, Finset.card_union_of_disjoint h12_3,
    Finset.card_union_of_disjoint h12]
  have hS1 : S1.card = 19 * extQ1 n := by
    rw [Finset.card_biUnion]
    · simp [l13EdgeFinset, Finset.card_map, card_edgeFinset_l13Graph, mul_comm]
    · intro i _ i' _ hii'
      change Disjoint (l13EdgeFinset n hn i) (l13EdgeFinset n hn i')
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [l13EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at he he'
      obtain ⟨a, ha, rfl⟩ := he
      obtain ⟨a', _, hmap⟩ := he'
      obtain ⟨x, hx_mem, hx0, hbx⟩ := sym2_mem_nonroot_block_l13 hn ha
      have hbx' := all_nonroot_block_l13 hn (hmap ▸ hx_mem) hx0
      exact hii' (Fin.ext (by omega))
  have hS2 : S2.card = 11 * extQ2 n := by
    dsimp only [S2]
    split_ifs with hq2
    · rw [l8EdgeFinset, Finset.card_map, card_edgeFinset_l8Graph, hq2, mul_one]
    · have hq2_le := (ext_decomp n hn).2.1
      have : extQ2 n = 0 := by omega
      simp [this]
  have hS3 : S3.card = 3 * extQ3 n := by
    rw [Finset.card_biUnion]
    · have hk3 : (completeGraph (Fin 3)).edgeFinset.card = 3 := by decide
      simp only [k3EdgeFinset, Finset.card_map, hk3, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_comm]
    · intro j _ j' _ hjj'
      change Disjoint (k3EdgeFinset n hn j) (k3EdgeFinset n hn j')
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [k3EdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at he he'
      obtain ⟨c, hc, rfl⟩ := he
      obtain ⟨c', _, hmap⟩ := he'
      obtain ⟨x, hx_mem, hx0, hbx⟩ := sym2_mem_nonroot_block_k3 hn hc
      have hbx' := all_nonroot_block_k3 hn (hmap ▸ hx_mem) hx0
      exact hjj' (Fin.ext (by omega))
  have hS4 : S4.card = extR3 n := by
    dsimp only [S4]
    split_ifs with hr3
    · simp [hr3]
    · have hr3_le := (ext_decomp n hn).2.2.2
      have : extR3 n = 0 := by omega
      simp [this]
  rw [hS1, hS2, hS3, hS4]

/-! ### 2. Cycle-Length Exclusion on `extremalCycleModFourGraph` -/

private lemma walk_block_constant_of_nonzero {n : ℕ} {a z : Fin n}
    (p : (extremalCycleModFourGraph n).Walk a z)
    (hnonzero : ∀ w ∈ p.support, w.val ≠ 0) :
    blockOfIdx n z = blockOfIdx n a := by
  induction p with
  | nil => rfl
  | @cons a b z hab q ih =>
    have ha0 : a.val ≠ 0 := hnonzero a (Walk.start_mem_support _)
    have hb0 : b.val ≠ 0 := hnonzero b (by simp)
    have hq : ∀ w ∈ q.support, w.val ≠ 0 := fun w hw ↦
      hnonzero w (List.mem_cons_of_mem _ hw)
    exact (ih hq).trans (adj_same_block_or_zero hab ha0 hb0).symm

private lemma path_nonzero_of_cycle_start {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∀ {b : V} {hvb : G.Adj v b} {p : G.Walk b v},
      c = Walk.cons hvb p →
      ∀ {w : V}, w ∈ p.dropLast.support → w ≠ v := by
  intro b hvb p hc_eq w hw hwv
  subst hwv
  have hcons := hc.support_nodup
  rw [hc_eq, Walk.support_cons, List.tail_cons] at hcons
  have hp_sup : p.support.dropLast ++ [w] = p.support := by
    have h := List.dropLast_append_getLast p.support_ne_nil
    rwa [p.getLast_support] at h
  have hnnil : ¬ p.Nil := fun hn ↦ by
    cases p with
    | nil => exact G.loopless.irrefl _ hvb
    | cons _ _ => exact absurd hn (by simp)
  have hw_drop : w ∈ p.support.dropLast := by
    rwa [← Walk.support_dropLast hnnil]
  rw [← hp_sup] at hcons
  exact (List.nodup_append.mp hcons).2.2 w hw_drop w (List.mem_singleton_self w) rfl

private lemma cycle_block_constant {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n} {c : (extremalCycleModFourGraph n).Walk v v} (hc : c.IsCycle) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ x ∈ c.support, x.val ≠ 0 → blockOfIdx n x = b := by
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ c.support
  · let c0 := c.rotate ⟨0, hn⟩ h0
    have hc0 : c0.IsCycle := hc.rotate h0
    have hrot : ∀ x, x ∈ c0.support ↔ x ∈ c.support := fun x ↦ c.mem_support_rotate_iff _ h0
    cases hc0_eq : c0 with
    | nil => exact (hc0.not_nil (hc0_eq ▸ Walk.Nil.nil)).elim
    | @cons _ u _ h0u p =>
      have hp_nonzero : ∀ w ∈ p.dropLast.support, w.val ≠ 0 := by
        intro w hw hw0
        have hw_eq : w = ⟨0, hn⟩ := Fin.ext hw0
        exact path_nonzero_of_cycle_start hc0 hc0_eq hw hw_eq
      have hu_mem_drop : u ∈ p.dropLast.support := Walk.start_mem_support _
      have hu0 : u.val ≠ 0 := hp_nonzero u hu_mem_drop
      refine ⟨blockOfIdx n u, blockOfIdx_pos hu0, fun x hx hx0 ↦ ?_⟩
      have hx_c0 : x ∈ c0.support := (hrot x).mpr hx
      have hx_p : x ∈ p.support := by
        rw [hc0_eq, Walk.support_cons, List.mem_cons] at hx_c0
        exact hx_c0.resolve_left fun h ↦ hx0 (by rw [h])
      have hp_sup : p.support.dropLast ++ [⟨0, hn⟩] = p.support := by
        have h := List.dropLast_append_getLast p.support_ne_nil
        rwa [p.getLast_support] at h
      have hnnil : ¬ p.Nil := fun hnp ↦ by
        cases p with
        | nil => exact (extremalCycleModFourGraph n).loopless.irrefl _ h0u
        | cons _ _ => exact absurd hnp (by simp)
      have hx_drop : x ∈ p.dropLast.support := by
        have hx_in : x ∈ p.support.dropLast ++ [⟨0, hn⟩] := by rwa [hp_sup]
        rw [List.mem_append, List.mem_singleton] at hx_in
        rw [Walk.support_dropLast hnnil]
        exact hx_in.resolve_right fun h ↦ hx0 (by rw [h])
      exact walk_block_constant_of_nonzero (p.dropLast.takeUntil x hx_drop)
        (fun w hw ↦ hp_nonzero w (Walk.support_takeUntil_subset_support _ hx_drop hw))
  · have hc_nonzero : ∀ w ∈ c.support, w.val ≠ 0 := fun w hw hw0 ↦
      h0 ((Fin.ext hw0 : w = ⟨0, hn⟩) ▸ hw)
    have hv0 : v.val ≠ 0 := hc_nonzero v (Walk.start_mem_support _)
    refine ⟨blockOfIdx n v, blockOfIdx_pos hv0, fun x hx _ ↦ ?_⟩
    exact walk_block_constant_of_nonzero (c.takeUntil x hx)
      (fun w hw ↦ hc_nonzero w (Walk.support_takeUntil_subset_support c hx hw))

private lemma isCycle_of_lift_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u : V} (q : G.Walk u u) {v : W} (c : H.Walk v v) (hc : c.IsCycle)
    (heqv : f u = v) (hmap : q.map f = heqv ▸ c) :
    q.IsCycle := by
  subst heqv
  have hmap' : q.map f = c := hmap
  have hnd : q.support.tail.Nodup := by
    have hndc := hc.support_nodup
    have hsup : (q.map f).support = q.support.map f := Walk.support_map f q
    have htail_map : (q.support.map f).tail = q.support.tail.map f := by
      cases q <;> simp
    rw [← hmap', hsup, htail_map] at hndc
    exact List.Nodup.of_map f hndc
  have hlen3 : 3 ≤ q.length := by
    have := congrArg Walk.length hmap'
    rw [Walk.length_map] at this
    rw [this]
    exact hc.three_le_length
  have htrail : q.IsTrail := by
    rw [Walk.isTrail_def]
    have htrc := hc.isTrail
    rw [Walk.isTrail_def, ← hmap', Walk.edges_map] at htrc
    exact List.Nodup.of_map _ htrc
  have hnot_nil : q ≠ Walk.nil := by
    intro hnil
    rw [hnil] at hlen3
    simp at hlen3
  exact ⟨⟨htrail, hnot_nil⟩, hnd⟩

private lemma walk_lift_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf_adj : ∀ a b : V, H.Adj (f a) (f b) → G.Adj a b)
    (P : W → Prop) (hpre : ∀ x, P x → ∃ z : V, f z = x)
    {u w : W} (p : H.Walk u w) (hp : ∀ x ∈ p.support, P x) :
    ∃ (u' w' : V) (q : G.Walk u' w') (hu' : f u' = u) (hw' : f w' = w),
      q.map f = hu' ▸ hw' ▸ p := by
  induction p with
  | nil =>
    obtain ⟨u', hu'⟩ := hpre _ (hp _ (Walk.start_mem_support _))
    subst hu'
    exact ⟨u', u', Walk.nil, rfl, rfl, rfl⟩
  | @cons a b c' hab r ih =>
    have ha_mem : P a := hp a (Walk.start_mem_support _)
    have hr_mem : ∀ x ∈ r.support, P x := fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
    obtain ⟨a', ha'⟩ := hpre a ha_mem
    obtain ⟨b', c'', r', hb', hc'', hmap⟩ := ih hr_mem
    subst ha' hb' hc''
    have hab' : G.Adj a' b' := hf_adj a' b' hab
    refine ⟨a', c'', Walk.cons hab' r', rfl, rfl, ?_⟩
    simp only [Walk.map_cons]
    congr 1

private lemma cycle_lift_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf_inj : Function.Injective f)
    (hf_adj : ∀ a b : V, H.Adj (f a) (f b) → G.Adj a b)
    (P : W → Prop) (hpre : ∀ x, P x → ∃ z : V, f z = x)
    {v : W} (c : H.Walk v v) (hc : c.IsCycle) (hp : ∀ x ∈ c.support, P x) :
    ∃ (u' : V) (q : G.Walk u' u'), q.IsCycle ∧ q.length = c.length := by
  obtain ⟨u', w', q, hu', hw', hmap⟩ := walk_lift_of_hom f hf_adj P hpre c hp
  have huw : u' = w' := hf_inj (hu'.trans hw'.symm)
  subst huw
  cases hu'
  have hmap' : q.map f = c := hmap
  refine ⟨u', q, isCycle_of_lift_map f q c hc rfl hmap', ?_⟩
  have hlen := congrArg Walk.length hmap'
  simpa [Walk.length_map] using hlen

private lemma k3_cycle_length_eq_three {n j : ℕ} (hj : j < extQ3 n) (hn : 1 ≤ n)
    {v : Fin n} {c : (extremalCycleModFourGraph n).Walk v v} (hc : c.IsCycle)
    (hsub : ∀ x ∈ c.support, x.val = 0 ∨ blockOfIdx n x = 1 + extQ1 n + extQ2 n + j) :
    c.length = 3 := by
  let S : Finset (Fin n) := c.support.tail.toFinset
  have hcard : S.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup]
    have hcons := List.cons_head_tail c.support_ne_nil
    have hlen := congrArg List.length hcons
    rw [List.length_cons, c.length_support] at hlen
    omega
  let T : Finset (Fin n) :=
    {⟨0, hn⟩, ⟨k3Embed n j 1, k3Embed_lt hj hn 1⟩, ⟨k3Embed n j 2, k3Embed_lt hj hn 2⟩}
  have hST : S ⊆ T := by
    intro x hx
    have hx_sup : x ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hx)
    rcases hsub x hx_sup with hx0 | hbx
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx0))
    · have hx0 : x.val ≠ 0 := fun h ↦ by
        have := blockOfIdx_eq_zero_iff.mpr h
        omega
      obtain ⟨j', _, z, hbj, hz0, hzx⟩ := blockOfIdx_mem_k3 hx0 (by omega) (by omega)
      have hjj' : j' = j := by omega
      subst hjj'
      have hz12 : z.val = 1 ∨ z.val = 2 := by omega
      rcases hz12 with hz1 | hz2
      · have hz_eq : z = 1 := Fin.ext hz1
        subst hz_eq
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Fin.ext hzx.symm)))
      · have hz_eq : z = 2 := Fin.ext hz2
        subst hz_eq
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (Fin.ext hzx.symm)))
  have hle3 : c.length ≤ 3 := by
    rw [← hcard]
    exact (Finset.card_le_card hST).trans Finset.card_le_three
  have hge3 : 3 ≤ c.length := hc.three_le_length
  omega

/-- For `n ≥ 1`, every cycle in `extremalCycleModFourGraph n` has length not divisible by `4`. -/
theorem not_dvd_four_length_isCycle_extremalCycleModFourGraph (n : ℕ) (hn : 1 ≤ n)
    (v : Fin n) (c : (extremalCycleModFourGraph n).Walk v v) (hc : c.IsCycle) :
    ¬ 4 ∣ c.length := by
  obtain ⟨b, hb1, hb_eq⟩ := cycle_block_constant hn hc
  have hsup : ∀ x ∈ c.support, x.val = 0 ∨ blockOfIdx n x = b := fun x hx ↦ by
    by_cases hx0 : x.val = 0
    · exact Or.inl hx0
    · exact Or.inr (hb_eq x hx hx0)
  have hex_nz : ∃ x ∈ c.support, x.val ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have htail_len : 2 ≤ c.support.tail.length := by
      have := congrArg List.length (List.cons_head_tail c.support_ne_nil)
      rw [List.length_cons, c.length_support] at this
      have := hc.three_le_length
      omega
    match htail : c.support.tail with
    | [] => simp [htail] at htail_len
    | [x] => simp [htail] at htail_len
    | x :: y :: _ =>
      have hx0 := hnone x (List.mem_of_mem_tail (htail ▸ List.mem_cons_self))
      have hy0 := hnone y (List.mem_of_mem_tail (htail ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      have hxy : x = y := Fin.ext (hx0.trans hy0.symm)
      subst hxy
      have hnd : (x :: x :: _).Nodup := htail ▸ hc.support_nodup
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
  obtain ⟨x, hx_sup, hx0⟩ := hex_nz
  have hbx : blockOfIdx n x = b := hb_eq x hx_sup hx0
  by_cases h1 : b ≤ extQ1 n
  · have hi : b - 1 < extQ1 n := by omega
    have hbi : 1 + (b - 1) = b := by omega
    rw [← hbi] at hsup
    let f := l13Hom n (b - 1) hi hn
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
      l13Embed_inj (b - 1) (Fin.mk.inj h)
    have hf_adj : ∀ u₁ u₂ : Fin 13,
        (extremalCycleModFourGraph n).Adj (f u₁) (f u₂) → l13Graph.Adj u₁ u₂ :=
      fun u₁ u₂ h ↦ (l13Embed_adj hi hn u₁ u₂).mp h
    have hpre : ∀ y : Fin n, y.val = 0 ∨ blockOfIdx n y = 1 + (b - 1) → ∃ z : Fin 13, f z = y := by
      intro y hy
      rcases hy with hy0 | hby
      · exact ⟨0, Fin.ext (by simp [f, l13Embed_zero, hy0])⟩
      · by_cases hy0 : y.val = 0
        · exact ⟨0, Fin.ext (by simp [f, l13Embed_zero, hy0])⟩
        · obtain ⟨z, _, hzy⟩ := blockOfIdx_mem_l13 hy0 (by omega) (by omega)
          have hsub_i : blockOfIdx n y - 1 = b - 1 := by omega
          rw [hsub_i] at hzy
          exact ⟨z, Fin.ext hzy⟩
    obtain ⟨u', q, hq_cyc, hq_len⟩ := cycle_lift_of_hom f hf_inj hf_adj _ hpre c hc hsup
    rw [← hq_len]
    exact not_dvd_four_length_isCycle_l13Graph u' q hq_cyc
  · by_cases h2 : b ≤ extQ1 n + extQ2 n
    · obtain ⟨hq2, _⟩ := blockOfIdx_mem_l8 hn hx0 (by omega) (by omega)
      have hb_eq_q1 : b = 1 + extQ1 n := by omega
      rw [hb_eq_q1] at hsup
      let f := l8Hom n hq2 hn
      have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
        l8Embed_inj n (Fin.mk.inj h)
      have hf_adj : ∀ u₁ u₂ : Fin 8,
          (extremalCycleModFourGraph n).Adj (f u₁) (f u₂) → l8Graph.Adj u₁ u₂ :=
        fun u₁ u₂ h ↦ (l8Embed_adj hq2 hn u₁ u₂).mp h
      have hpre : ∀ y : Fin n, y.val = 0 ∨ blockOfIdx n y = 1 + extQ1 n → ∃ z : Fin 8, f z = y := by
        intro y hy
        rcases hy with hy0 | hby
        · exact ⟨0, Fin.ext (by simp [f, l8Embed_zero, hy0])⟩
        · by_cases hy0 : y.val = 0
          · exact ⟨0, Fin.ext (by simp [f, l8Embed_zero, hy0])⟩
          · obtain ⟨_, z, _, hzy⟩ := blockOfIdx_mem_l8 hn hy0 (by omega) (by omega)
            exact ⟨z, Fin.ext hzy⟩
      obtain ⟨u', q, hq_cyc, hq_len⟩ := cycle_lift_of_hom f hf_inj hf_adj _ hpre c hc hsup
      rw [← hq_len]
      exact not_dvd_four_length_isCycle_l8Graph u' q hq_cyc
    · by_cases h3 : b ≤ extQ1 n + extQ2 n + extQ3 n
      · obtain ⟨j, hj, _, hbj, _⟩ := blockOfIdx_mem_k3 hx0 (by omega) (by omega)
        have hbj' : b = 1 + extQ1 n + extQ2 n + j := by omega
        rw [hbj'] at hsup
        have hlen3 := k3_cycle_length_eq_three hj hn hc hsup
        omega
      · obtain ⟨hr3, _, _⟩ := blockOfIdx_mem_k2 hn hx0 (by omega)
        let S : Finset (Fin n) := c.support.tail.toFinset
        have hcard : S.card = c.length := by
          rw [List.toFinset_card_of_nodup hc.support_nodup]
          have hlen := congrArg List.length (List.cons_head_tail c.support_ne_nil)
          rw [List.length_cons, c.length_support] at hlen; omega
        have hST : S ⊆ {⟨0, hn⟩, ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩} := by
          intro y hy
          have hy_sup := List.mem_of_mem_tail (List.mem_toFinset.mp hy)
          rcases hsup y hy_sup with hy0 | hby
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hy0))
          · have hy0 : y.val ≠ 0 := fun h ↦ by have := blockOfIdx_eq_zero_iff.mpr h; omega
            obtain ⟨_, _, hyk⟩ := blockOfIdx_mem_k2 hn hy0 (by omega)
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hyk))
        have hle2 : c.length ≤ 2 := by
          rw [← hcard]
          exact (Finset.card_le_card hST).trans Finset.card_le_two
        have hge3 : 3 ≤ c.length := hc.three_le_length
        omega

/-- For `n ≥ 3`, `extremalCycleModFourGraph n` contains at least one cycle (witnessing that
`not_dvd_four_length_isCycle_extremalCycleModFourGraph` is non-vacuous). -/
theorem exists_isCycle_extremalCycleModFourGraph (n : ℕ) (hn : 3 ≤ n) :
    ∃ (v : Fin n) (c : (extremalCycleModFourGraph n).Walk v v), c.IsCycle := by
  have hn1 : 1 ≤ n := by omega
  by_cases h1 : 1 ≤ extQ1 n
  · obtain ⟨v0, c0, hc0⟩ := exists_isCycle_l13Graph
    have h0 : 0 < extQ1 n := by omega
    refine ⟨⟨l13Embed 0 v0, l13Embed_lt h0 hn1 v0⟩, c0.map (l13Hom n 0 h0 hn1), ?_⟩
    exact hc0.map (fun a b h ↦ l13Embed_inj 0 (Fin.mk.inj h))
  · by_cases h2 : extQ2 n = 1
    · obtain ⟨v0, c0, hc0⟩ := exists_isCycle_l8Graph
      refine ⟨⟨l8Embed n v0, l8Embed_lt h2 hn1 v0⟩, c0.map (l8Hom n h2 hn1), ?_⟩
      exact hc0.map (fun a b h ↦ l8Embed_inj n (Fin.mk.inj h))
    · have h3 : 1 ≤ extQ3 n := by
        have hd := (ext_decomp n hn1).1
        have hr3 := (ext_decomp n hn1).2.2.2
        have hq2 := (ext_decomp n hn1).2.1
        have hq1_0 : extQ1 n = 0 := by omega
        have hq2_0 : extQ2 n = 0 := by omega
        omega
      have h0 : 0 < extQ3 n := by omega
      let c3 : (completeGraph (Fin 3)).Walk (0 : Fin 3) 0 :=
        Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
          (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
            (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))
      have hc3 : c3.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨?_, by decide⟩
        rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.mk' (by decide), by decide⟩
      refine ⟨⟨k3Embed n 0 0, k3Embed_lt h0 hn1 0⟩, c3.map (k3Hom n 0 h0 hn1), ?_⟩
      exact hc3.map (fun a b h ↦ k3Embed_inj n 0 (Fin.mk.inj h))

end Papers.arxiv_2312_09999
