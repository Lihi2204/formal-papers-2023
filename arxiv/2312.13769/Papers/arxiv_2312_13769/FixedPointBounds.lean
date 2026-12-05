module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_13769.FixedPointUpper

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Fixed-Point Lower Bounds (`lem:lower1`, Diameter Bound) and Theorem 2 (`theo:2`)

Formalization of Section 4.3 lower bounds (`main.tex:831-854`) and **Theorem 2** (`theo:2`,
`main.tex:182-186`):
* `exists_matching_card_ge` and `lem_lower1` / `lem_lower1_real` (`lem:lower1`):
  $|E_{fix}(T)| \ge 2^{\lceil r / 2
ceil} \ge 2^{r / 2}$.
* `fib_diam_le_card_eFix`: $\mathbb{F}_D \le |E_{fix}(T)|$.
* `theorem2_fixedPoint_bounds` (**Theorem 2**, `theo:2`): combined lower and upper bounds on
  $|\mathcal{F}_{\mathcal{M}}(T)|$ for both minority and majority rules.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 5: Lower Bounds (`lem:lower1`, Diameter Bound) and Theorem 2 -/

/-- Every finite tree `H` has a matching `M` (edge subset with maximum degree at most `1`)
satisfying `(innerNodes H).card ≤ 2 * M.card`. -/
theorem exists_matching_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsTree) :
    ∃ M : Finset (Sym2 V), M ⊆ H.edgeFinset ∧ (∀ v : V, edgeDeg M v ≤ 1) ∧
      (innerNodes H).card ≤ 2 * M.card := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], G.IsTree → Fintype.card W = n →
      ∃ M : Finset (Sym2 W), M ⊆ G.edgeFinset ∧ (∀ v : W, edgeDeg M v ≤ 1) ∧
        (innerNodes G).card ≤ 2 * M.card from
    this (Fintype.card V) H hH rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ G _ hG hcard
    by_cases hine : (innerNodes G).card = 0
    · exact ⟨∅, Finset.empty_subset _, fun v ↦ by simp, by omega⟩
    · obtain ⟨root, hroot_mem⟩ := Finset.card_pos.mp (by omega : 0 < (innerNodes G).card)
      have hroot_deg : 2 ≤ G.degree root := mem_innerNodes_iff.mp hroot_mem
      by_cases hnt : ∃ x : W, 2 ≤ G.dist root x
      · obtain ⟨v, w, hvw, hv1, hwr, hdw, hv_max, hchild⟩ :=
          exists_max_dist_leaf_and_parent hG root hnt
        obtain ⟨p, ⟨hwp, hdp⟩, hp_uniq⟩ := exists_unique_parent_of_ne_root hG root w hwr
        -- Delete C = {w} ∪ {children of w} from G
        let C : Finset W := insert w ((G.neighborFinset w).erase p)
        have hvC : v ∈ C := by
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,
            (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm⟩)
          intro hvp; rw [hvp] at hdw; omega
        have hwC : w ∈ C := Finset.mem_insert_self w _
        have hC_children : ∀ z ∈ C, z = w ∨
            (G.Adj w z ∧ G.dist root z = G.dist root w + 1 ∧ G.degree z = 1) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Or.inl rfl
          · right
            rcases Finset.mem_erase.mp hz' with ⟨hzp, hz_nbr⟩
            have hwz := (SimpleGraph.mem_neighborFinset G w z).mp hz_nbr
            have hdz : G.dist root z = G.dist root w + 1 := by
              rcases hG.dist_eq_dist_add_one_of_adj root hwz with h1 | h2
              · exact False.elim (hzp (hp_uniq z ⟨hwz, h1.symm⟩))
              · exact h2
            exact ⟨hwz, hdz, hchild z hwz hdz⟩
        have hroot_notC : root ∉ C := fun hm ↦ by
          rcases hC_children root hm with h | ⟨_, h, _⟩
          · exact hwr h.symm
          · simp at h
        have hp_notC : p ∉ C := fun hm ↦ by
          rcases hC_children p hm with h | ⟨_, h, _⟩
          · exact hwp.ne h.symm
          · omega
        -- G' = G.induce Cᶜ is a tree!
        let S : Set W := (↑C : Set W)ᶜ
        have hG'_tree : (G.induce S).IsTree := by
          have : Nonempty S := ⟨⟨root, hroot_notC⟩⟩
          refine ⟨⟨fun a b ↦ ?_⟩, hG.isAcyclic.induce S⟩
          have hreach_r : ∀ x : S, (G.induce S).Reachable ⟨root, hroot_notC⟩ x := fun x ↦ by
            obtain ⟨q, hq, hqlen⟩ := (hG.connected root x.val).exists_path_of_dist
            have hmem : ∀ z ∈ q.support, z ∈ S := by
              intro z hz hzC
              -- If z ∈ C, either z = w or z is a leaf child of w
              -- First show any y ∈ q.support with y ≠ x.val cannot be a leaf (except possibly root)
              -- Along shortest path q, distance from root increases by 1 at each step
              have hdist_mono : ∀ i ≤ q.length, G.dist root (q.getVert i) = i := by
                have hle1 : ∀ i ≤ q.length, G.dist root (q.getVert i) ≤ i := by
                  intro i
                  induction i with
                  | zero => intro _; rw [Walk.getVert_zero, SimpleGraph.dist_self]
                  | succ i ih =>
                    intro hi
                    have hprev := ih (by omega)
                    obtain ⟨p1, _, hp1⟩ :=
                      (hG.connected root (q.getVert i)).exists_path_of_dist
                    have hadj := q.adj_getVert_succ (by omega : i < q.length)
                    have h := SimpleGraph.dist_le (p1.append (Walk.cons hadj Walk.nil))
                    rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hp1] at h
                    omega
                have hle2 : ∀ k ≤ q.length, G.dist (q.getVert (q.length - k)) x.val ≤ k := by
                  intro k
                  induction k with
                  | zero =>
                    intro _; rw [Nat.sub_zero, Walk.getVert_length, SimpleGraph.dist_self]
                  | succ k ih =>
                    intro hk
                    have hprev := ih (by omega)
                    obtain ⟨p2, _, hp2⟩ :=
                      (hG.connected (q.getVert (q.length - k)) x.val).exists_path_of_dist
                    have hlt : q.length - (k + 1) < q.length := by omega
                    have hidx : q.length - (k + 1) + 1 = q.length - k := by omega
                    have hadj : G.Adj (q.getVert (q.length - (k + 1))) (q.getVert (q.length - k)) :=
                      hidx ▸ q.adj_getVert_succ hlt
                    have h := SimpleGraph.dist_le (Walk.cons hadj p2)
                    rw [Walk.length_cons, hp2] at h
                    omega
                intro i hi
                have h1 := hle1 i hi
                have h2 : G.dist (q.getVert i) x.val ≤ q.length - i := by
                  have := hle2 (q.length - i) (by omega)
                  rwa [show q.length - (q.length - i) = i by omega] at this
                have htri : G.dist root x.val ≤
                    G.dist root (q.getVert i) + G.dist (q.getVert i) x.val := by
                  obtain ⟨p1, _, hp1⟩ := (hG.connected root (q.getVert i)).exists_path_of_dist
                  obtain ⟨p2, _, hp2⟩ := (hG.connected (q.getVert i) x.val).exists_path_of_dist
                  have h := SimpleGraph.dist_le (p1.append p2)
                  rw [Walk.length_append, hp1, hp2] at h
                  exact h
                omega
              have hz_idx : ∃ i ≤ q.length, q.getVert i = z := by
                have hm := hz
                rw [List.mem_iff_getElem] at hm
                obtain ⟨i, hi, hget⟩ := hm
                have hlen_s : q.support.length = q.length + 1 := Walk.length_support q
                refine ⟨i, by omega, ?_⟩
                rw [walk_getVert_eq_support_getElem q hi, hget]
              obtain ⟨i, hi, hqi⟩ := hz_idx
              -- Cannot have i = q.length because x.val ∉ C!
              have hi_lt : i < q.length := by
                by_contra hge
                have heq : i = q.length := by omega
                have hzx : z = x.val := by rw [← hqi, heq, Walk.getVert_length]
                exact x.prop (hzx ▸ hzC)
              -- Let y = q.getVert (i + 1): G.Adj z y and G.dist root y = G.dist root z + 1
              let y := q.getVert (i + 1)
              have hzy : G.Adj z y := hqi ▸ q.adj_getVert_succ hi_lt
              have hdy : G.dist root y = G.dist root z + 1 := by
                rw [← hqi, hdist_mono i hi, hdist_mono (i + 1) (by omega)]
              rcases hC_children z hzC with hzw | ⟨_, hdz, _⟩
              · -- z = w, so y is a child of w (hence y ∈ C and G.dist root y = G.dist root v)
                rw [hzw] at hzy hdy
                have hy_ne_p : y ≠ p := fun h ↦ by rw [h] at hdy; omega
                have hyC : y ∈ C := Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hy_ne_p, (SimpleGraph.mem_neighborFinset G w y).mpr hzy⟩)
                -- Since G.dist root y = max, i + 1 = q.length so x.val = y ∈ C!
                have hi1 : i + 1 = q.length := by
                  have hle := hv_max x.val
                  have hx_d := hdist_mono q.length le_rfl
                  rw [Walk.getVert_length] at hx_d
                  have hy_d := hdist_mono (i + 1) (by omega)
                  dsimp only [y] at hdy
                  omega
                have hyx : y = x.val := by
                  change q.getVert (i + 1) = x.val; rw [hi1, Walk.getVert_length]
                exact x.prop (hyx ▸ hyC)
              · -- z is a leaf child of w at maximum distance, contradicting hv_max
                have := hv_max y; omega
            exact ⟨q.induce S hmem⟩
          exact (hreach_r a).symm.trans (hreach_r b)
        -- Card bound: |S| < n
        have hcard_S : Fintype.card S < n := by
          have h1 : Fintype.card S = (Finset.univ \ C).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.prop⟩⟩,
               fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.prop).2⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨w, hwC⟩
          have hle : C.card ≤ Fintype.card W := Finset.card_le_univ C
          omega
        -- Inner nodes lost: every inner node x of G with x ≠ w and x ≠ p stays inner in G.induce S!
        have hinner_le : (innerNodes G).card ≤ (innerNodes (G.induce S)).card + 2 := by
          have hsub : ((innerNodes G).erase w).erase p ⊆
              (innerNodes (G.induce S)).image Subtype.val := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxp, hx'⟩
            rcases Finset.mem_erase.mp hx' with ⟨hxw, hx_in⟩
            have hx_deg2 : 2 ≤ G.degree x := mem_innerNodes_iff.mp hx_in
            have hx_notC : x ∉ C := fun hm ↦ by
              rcases hC_children x hm with h | ⟨_, _, h1⟩
              · exact hxw h
              · omega
            refine Finset.mem_image.mpr ⟨⟨x, hx_notC⟩, ?_, rfl⟩
            rw [mem_innerNodes_iff]
            -- All G-neighbors of x lie in S
            have hnbr_sub : G.neighborSet x ⊆ S := by
              intro y hy hyC
              rw [SimpleGraph.mem_neighborSet] at hy
              rcases hC_children y hyC with hyw | ⟨hwy, _, hy1⟩
              · -- G.Adj x w with x ≠ p, so x ∈ C, contradiction!
                rw [hyw] at hy
                exact hx_notC (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨hxp, (SimpleGraph.mem_neighborFinset G w x).mpr hy.symm⟩))
              · -- y is a leaf whose unique neighbor is w, so x = w, contradiction!
                have hcard1 : (G.neighborFinset y).card = 1 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree, hy1]
                obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
                have h1 : x = a := by
                  have hm : x ∈ G.neighborFinset y :=
                    (SimpleGraph.mem_neighborFinset G y x).mpr hy.symm
                  rwa [ha, Finset.mem_singleton] at hm
                have h2 : w = a := by
                  have hm : w ∈ G.neighborFinset y :=
                    (SimpleGraph.mem_neighborFinset G y w).mpr hwy.symm
                  rwa [ha, Finset.mem_singleton] at hm
                exact hxw (h1.trans h2.symm)
            have hdeg_eq : (G.induce S).degree ⟨x, hx_notC⟩ = G.degree x := by
              convert SimpleGraph.degree_induce_of_neighborSet_subset
                (G := G) (s := S) (v := ⟨x, hx_notC⟩) hnbr_sub
            omega
          have h1 : (((innerNodes G).erase w).erase p).card ≤ (innerNodes (G.induce S)).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h2 : (innerNodes G).card ≤ (((innerNodes G).erase w).erase p).card + 2 := by
            have ha := Finset.pred_card_le_card_erase (s := innerNodes G) (a := w)
            have hb := Finset.pred_card_le_card_erase (s := (innerNodes G).erase w) (a := p)
            omega
          omega
        -- Apply IH to G.induce S and add edge s(w, v)
        obtain ⟨M', hM'_sub, hM'_deg, hM'_card⟩ :=
          ih (Fintype.card S) hcard_S (G.induce S) hG'_tree rfl
        let emb : S ↪ W := Function.Embedding.subtype _
        let e : Sym2 W := s(w, v)
        have he_not : e ∉ M'.map emb.sym2Map := by
          intro hm
          rcases Finset.mem_map.mp hm with ⟨y, _, heq⟩
          induction y using Sym2.ind with
          | _ a b =>
            change s(a.val, b.val) = s(w, v) at heq
            rcases Sym2.eq_iff.mp heq with ⟨haw, _⟩ | ⟨_, hbw⟩
            · exact a.prop (haw ▸ hwC)
            · exact b.prop (hbw ▸ hwC)
        refine ⟨insert e (M'.map emb.sym2Map), ?_, ?_, ?_⟩
        · refine Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hvw.symm) ?_
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy' := SimpleGraph.mem_edgeFinset.mp (hM'_sub hy)
          rw [SimpleGraph.mem_edgeFinset]
          induction y using Sym2.ind with
          | _ a b => exact hy'
        · intro u
          rw [edgeDeg_insert_of_notMem he_not]
          by_cases huS : u ∈ S
          · have hu_not_e : u ∉ e := by
              intro hm; rcases Sym2.mem_iff.mp hm with rfl | rfl
              · exact huS hwC
              · exact huS hvC
            simp only [hu_not_e, ↓reduceIte, add_zero]
            have hdeg : edgeDeg (M'.map emb.sym2Map) u = edgeDeg M' ⟨u, huS⟩ := by
              simpa [emb] using edgeDeg_map emb M' ⟨u, huS⟩
            rw [hdeg]
            exact hM'_deg ⟨u, huS⟩
          · have hzero : edgeDeg (M'.map emb.sym2Map) u = 0 := by
              rw [edgeDeg_eq_zero_iff]
              intro x hx hum
              rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
              induction y using Sym2.ind with
              | _ a b =>
                change u ∈ s(a.val, b.val) at hum
                rcases Sym2.mem_iff.mp hum with rfl | rfl
                · exact huS a.prop
                · exact huS b.prop
            rw [hzero]
            split_ifs <;> omega
        · rw [Finset.card_insert_of_notMem he_not, Finset.card_map]
          omega
      · -- Every vertex has dist ≤ 1 from root: G is a star centered at root!
        push Not at hnt
        have hinner_sub : innerNodes G ⊆ {root} := by
          intro x hx
          rw [Finset.mem_singleton]
          by_contra hxr
          have hd1 : G.dist root x = 1 := by
            have hpos : 1 ≤ G.dist root x := by
              by_contra h0
              rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
                  (by omega : G.dist root x = 0) with h | h
              · exact hxr h.symm
              · exact h (hG.connected root x)
            have := hnt x; omega
          obtain ⟨px, ⟨hxp, _⟩, hpx_uniq⟩ := exists_unique_parent_of_ne_root hG root x hxr
          have hnf : G.neighborFinset x = {px} := by
            ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hxy
              rcases hG.dist_eq_dist_add_one_of_adj root hxy with h1 | h2
              · exact hpx_uniq y ⟨hxy, h1.symm⟩
              · have := hnt y; omega
            · rintro rfl; exact hxp
          have hx1 : G.degree x = 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
          have := mem_innerNodes_iff.mp hx; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset root).card)
        have hra : G.Adj root a := (SimpleGraph.mem_neighborFinset G root a).mp ha
        refine ⟨{s(root, a)}, Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr hra),
          fun v ↦ ?_, ?_⟩
        · rw [edgeDeg_eq_card_filter]
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        · have hc : (innerNodes G).card ≤ 1 := (Finset.card_le_card hinner_sub).trans (by simp)
          rw [Finset.card_singleton]; omega

/-- **Lemma `lem:lower1`** (`main.tex:838-842`, natural-number form):
$|E_{fix}(T)| \ge 2^{\lceil r / 2 \rceil}$, where $r$ is the number of inner nodes of $T_L$. -/
theorem lem_lower1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    2 ^ ((innerCountOfLeafPruned G + 1) / 2) ≤ (eFix G).card := by
  classical
  by_cases hne : (innerNodes G).Nonempty
  · have hTL : (leafPruned G).IsTree := isTree_leafPruned hT hne
    obtain ⟨M, hM_sub, hM_deg, hM_card⟩ := exists_matching_card_ge hTL
    let emb : LeafPrunedVert G ↪ V := Function.Embedding.subtype _
    let MG : Finset (Sym2 V) := M.map emb.sym2Map
    have hpow_sub : MG.powerset ⊆ eFix G := by
      intro F hF
      rw [Finset.mem_powerset] at hF
      rw [mem_eFix_iff, isFLegal_iff]
      refine ⟨fun x hx ↦ ?_, fun v ↦ ?_⟩
      · rcases Finset.mem_map.mp (hF hx) with ⟨y, hy, rfl⟩
        have hy' := SimpleGraph.mem_edgeFinset.mp (hM_sub hy)
        rw [SimpleGraph.mem_edgeFinset]
        induction y using Sym2.ind with
        | _ a b => exact leafPruned_adj_iff.mp hy'
      · by_cases hv : IsInner G v
        · have h1 : edgeDeg F v ≤ edgeDeg MG v := edgeDeg_mono hF v
          have h2 : edgeDeg MG v = edgeDeg M ⟨v, hv⟩ := by
            simpa [MG, emb] using edgeDeg_map emb M ⟨v, hv⟩
          have h3 := hM_deg ⟨v, hv⟩
          have h4 := isInner_iff.mp hv
          omega
        · have hzero : edgeDeg MG v = 0 := by
            rw [edgeDeg_eq_zero_iff]
            intro x hx hvm
            rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
            induction y using Sym2.ind with
            | _ a b =>
              change v ∈ s(a.val, b.val) at hvm
              rcases Sym2.mem_iff.mp hvm with rfl | rfl
              · exact hv a.prop
              · exact hv b.prop
          have h1 : edgeDeg F v ≤ edgeDeg MG v := edgeDeg_mono hF v
          omega
    have hcard_le : 2 ^ M.card ≤ (eFix G).card := by
      calc 2 ^ M.card = 2 ^ MG.card := by rw [Finset.card_map]
        _ = MG.powerset.card := (Finset.card_powerset MG).symm
        _ ≤ (eFix G).card := Finset.card_le_card hpow_sub
    have hexp : (innerCountOfLeafPruned G + 1) / 2 ≤ M.card := by
      rw [innerCountOfLeafPruned_eq_card_innerNodes]; omega
    exact (Nat.pow_le_pow_right (by omega) hexp).trans hcard_le
  · have hr0 : innerCountOfLeafPruned G = 0 := by
      rw [innerCountOfLeafPruned_eq_card_innerNodes]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u _
      exact hne ⟨u.val, mem_innerNodes_iff.mpr (isInner_iff.mp u.prop)⟩
    rw [hr0]
    exact card_eFix_pos G

/-- **Lemma `lem:lower1`** (`main.tex:838-842`, literal real-exponent form):
$2^{r / 2} \le |E_{fix}(T)|$. -/
theorem lem_lower1_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (2 : ℝ) ^ ((innerCountOfLeafPruned G : ℝ) / 2) ≤ ((eFix G).card : ℝ) := by
  have hnat := lem_lower1 hT
  have hexp : (innerCountOfLeafPruned G : ℝ) / 2 ≤
      (((innerCountOfLeafPruned G + 1) / 2 : ℕ) : ℝ) := by
    have hle : innerCountOfLeafPruned G ≤ 2 * ((innerCountOfLeafPruned G + 1) / 2) := by omega
    have hleR : (innerCountOfLeafPruned G : ℝ) ≤
        2 * (((innerCountOfLeafPruned G + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  calc (2 : ℝ) ^ ((innerCountOfLeafPruned G : ℝ) / 2)
      ≤ (2 : ℝ) ^ ((((innerCountOfLeafPruned G + 1) / 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ ((innerCountOfLeafPruned G + 1) / 2) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
    _ ≤ ((eFix G).card : ℝ) := by exact_mod_cast hnat

/-- Diameter lower bound (`main.tex:851-853`): for any finite tree $T$ of diameter $D$,
$\mathbb{F}_D \le |E_{fix}(T)|$. -/
theorem fib_diam_le_card_eFix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    Nat.fib G.diam ≤ (eFix G).card := by
  by_cases hD0 : G.diam = 0
  · rw [hD0]; simp
  · have : Nonempty V := hT.connected.nonempty
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp, hlen⟩ := (hT.connected a b).exists_path_of_dist
    have hp_len : p.length = G.diam := hlen.trans hab
    let f : pathGraph (G.diam + 1) →g G :=
      { toFun := fun i ↦ p.getVert i.val
        map_rel' := fun {i j} hij ↦ by
          rw [SimpleGraph.pathGraph_adj] at hij
          rcases hij with h | h
          · rw [← h]
            exact p.adj_getVert_succ (by omega)
          · rw [← h]
            exact (p.adj_getVert_succ (by omega)).symm }
    have hf_inj : Function.Injective f := fun i j heq ↦
      Fin.ext (hp.getVert_injOn (by simp [hp_len]; omega) (by simp [hp_len]; omega) heq)
    have hle := card_eFix_le_of_inj_hom f hf_inj
    rw [cor_path (by omega)] at hle
    simpa using hle

/-- **Theorem 2 (`theo:2`, `main.tex:182-186`)**: For any finite tree $T$ with $n$ nodes,
maximum degree $\Delta$, diameter $D$, and $r$ inner nodes in $T_L$, and either update rule
$\mathcal{M} \in \{\mathcal{MIN}, \mathcal{MAJ}\}$,
$\max(2^{r / 2 + 1}, 2 \mathbb{F}_D) \le |\mathcal{F}_{\mathcal{M}}(T)|
  \le \min(2^{n - \Delta}, 2 \mathbb{F}_{n - \lceil \Delta / 2 \rceil})$.
Proved in both the sharp natural-number form (with $\lceil r / 2 \rceil$) and the literal real
exponent form $2^{r / 2 + 1}$. -/
theorem theorem2_fixedPoint_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : Rule) :
    max (2 ^ ((innerCountOfLeafPruned G + 1) / 2 + 1)) (2 * Nat.fib G.diam) ≤
      (fixedPoints G r).card ∧
    (2 : ℝ) ^ ((innerCountOfLeafPruned G : ℝ) / 2 + 1) ≤ ((fixedPoints G r).card : ℝ) ∧
    (fixedPoints G r).card ≤
      min (2 ^ (Fintype.card V - G.maxDegree))
        (2 * Nat.fib (Fintype.card V - (G.maxDegree + 1) / 2)) := by
  rw [card_fixedPoints_eq_two_mul_card_eFix hT r]
  have hlow1 := lem_lower1 hT
  have hlow1R := lem_lower1_real hT
  have hlowD := fib_diam_le_card_eFix hT
  have hup1 := lem_firstBoundF hT
  have hup2 := lem_count_fix hT
  refine ⟨max_le ?_ (Nat.mul_le_mul_left 2 hlowD), ?_, le_min ?_ (Nat.mul_le_mul_left 2 hup2)⟩
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 hlow1
  · rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    push_cast
    linarith
  · have hn_ge : G.maxDegree + 1 ≤ Fintype.card V := by
      have : Nonempty V := hT.connected.nonempty
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have := G.degree_lt_card_verts v
      omega
    have hpow : 2 * 2 ^ (Fintype.card V - G.maxDegree - 1) =
        2 ^ (Fintype.card V - G.maxDegree) := by
      have hsub : Fintype.card V - G.maxDegree - 1 + 1 = Fintype.card V - G.maxDegree := by omega
      calc 2 * 2 ^ (Fintype.card V - G.maxDegree - 1)
          = 2 ^ (Fintype.card V - G.maxDegree - 1 + 1) := by rw [pow_succ, mul_comm]
        _ = 2 ^ (Fintype.card V - G.maxDegree) := by rw [hsub]
    calc 2 * (eFix G).card
        ≤ 2 * 2 ^ (Fintype.card V - G.maxDegree - 1) := Nat.mul_le_mul_left 2 hup1
      _ = 2 ^ (Fintype.card V - G.maxDegree) := hpow

end Papers.arxiv_2312_13769

