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

public import Papers.arxiv_2312_13769.FixedPointUpper

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure 2-Cycle Reductions, Degree-2 Suppression, and Fibonacci Lemmas

Formalization of Section 5 of Turau (`arXiv:2312.13769`, `main.tex:1079-1246`):
* **Lemma `lem:remPure`** (`lem_remPure`, `main.tex:1116-1121`): deleting a leaf from a vertex
  with $n_l > n_i + 1$ preserves $|E_{pure}|$.
* Single-vertex degree-2 suppression `suppressVertex` and canonical degree-2-suppressed tree $T^2$
  (`DegNeTwoVert`, `degTwoReduced`), together with **Lemma `lem:pureT2`** (`lem_pureT2`,
  `main.tex:1140-1142`): $E_{pure}(T) \subseteq E_{pure}(T^2)$.
* **Lemma `lem:Fib_rel`** (`lem_Fib_rel`, `main.tex:1213-1217`) and **Lemma `lem:Fib_sum`**
  (`lem_Fib_sum`, `main.tex:1236-1240`).
* **Theorem 3 (`theo:3`)** (`card_ePure_le_fib_half`, `theorem3_pureTwoCycle_bounds`,
  `main.tex:193-196`): for every finite tree $T$ with $n$ nodes and maximum degree $\Delta$,
  $|\mathcal{P}_{\mathcal{M}}(T)| \le \min(2^{n - \Delta}, 2 \mathbb{F}_{\lfloor n / 2 \rfloor})$.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Lemma `lem:remPure` -/

/-- **Lemma `lem:remPure`** (`main.tex:1116-1121`): Let `v` be a leaf of `G` with neighbor `w`.
If `w` satisfies $n_l > n_i + 1$, where $n_l$ (resp. $n_i$) is the number of leaf (resp. inner)
neighbors of `w`, then deleting `v` preserves $|E_{pure}|$:
$|E_{pure}(G)| = |E_{pure}(G \setminus \{v\})|$. -/
theorem lem_remPure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    (hvw : G.Adj v w) (hv : G.degree v = 1)
    (hgt : ((G.neighborFinset w).filter (IsInner G)).card + 1 <
      ((G.neighborFinset w).filter (IsLeaf G)).card) :
    (ePure G).card = (ePure (G.induce ({v}ᶜ : Set V))).card := by
  classical
  let emb : (↑({v}ᶜ : Set V) : Type _) ↪ V := Function.Embedding.subtype _
  symm
  refine Finset.card_bij (fun F _ ↦ F.map emb.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_ePure_iff, isPLegal_iff] at hF ⊢
    refine ⟨fun x hx ↦ ?_, fun u ↦ ?_⟩
    · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy' := SimpleGraph.mem_edgeFinset.mp (hF.1 hy)
      rw [SimpleGraph.mem_edgeFinset]
      induction y using Sym2.ind with
      | _ a b => exact hy'
    · by_cases huv : u = v
      · have hzero : edgeDeg (F.map emb.sym2Map) u = 0 := by
          rw [edgeDeg_eq_zero_iff]
          intro x hx hum
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          induction y using Sym2.ind with
          | _ a b =>
            change u ∈ s(a.val, b.val) at hum
            rcases Sym2.mem_iff.mp hum with h | h
            · exact a.prop (huv ▸ h.symm)
            · exact b.prop (huv ▸ h.symm)
        rw [hzero, huv, hv]; omega
      · let u' : (↑({v}ᶜ : Set V) : Type _) := ⟨u, huv⟩
        have hdeg : edgeDeg (F.map emb.sym2Map) u = edgeDeg F u' := by
          simpa [emb, u'] using edgeDeg_map emb F u'
        rw [hdeg]
        have hle := hF.2 u'
        rw [degree_induce_compl_singleton G v u'] at hle
        dsimp only [u'] at hle ⊢
        split_ifs at hle <;> omega
  · intro _ _ _ _ h; exact Finset.map_injective _ h
  · intro F hF
    have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
    rw [mem_ePure_iff, isPLegal_iff] at hF
    let F' : Finset (Sym2 (↑({v}ᶜ : Set V) : Type _)) :=
      (G.induce ({v}ᶜ : Set V)).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hmap : F'.map emb.sym2Map = F := by
      ext z
      simp only [Finset.mem_map, F', Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : a ≠ v := fun h ↦ by
            have := hz3.2 a (Sym2.mem_mk_left a b); rw [h, hv] at this; omega
          have hb : b ≠ v := fun h ↦ by
            have := hz3.2 b (Sym2.mem_mk_right a b); rw [h, hv] at this; omega
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]; exact hz_adj
    refine ⟨F', ?_, hmap⟩
    rw [mem_ePure_iff, isPLegal_iff]
    refine ⟨Finset.filter_subset _ _, fun u ↦ ?_⟩
    have hdeg : edgeDeg F' u = edgeDeg F u.val := by
      rw [← hmap]; simpa [emb] using (edgeDeg_map emb F' u).symm
    rw [hdeg, degree_induce_compl_singleton G v u]
    split_ifs with hadj
    · have huw : u.val = w := by
        have hcard1 : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have h1 : u.val = z := by
          have hm : u.val ∈ G.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset G v _).mpr hadj.symm
          rwa [hz, Finset.mem_singleton] at hm
        have h2 : w = z := by
          have hm : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hvw
          rwa [hz, Finset.mem_singleton] at hm
        exact h1.trans h2.symm
      rw [huw]
      have hdeg_le_ni : edgeDeg F w ≤ ((G.neighborFinset w).filter (IsInner G)).card := by
        rw [edgeDeg_eq_card_filter]
        refine Finset.card_le_card_of_injOn
          (fun e ↦ if h : w ∈ e then Sym2.Mem.other h else w) ?_ ?_
        · intro e he
          rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
          simp only [he.2, ↓reduceDIte]
          have hspec := Sym2.other_spec he.2
          have he3 := mem_highDegEdges_iff.mp (hsub3 he.1)
          have hadj_o : G.Adj w (Sym2.Mem.other he.2) := by
            have := SimpleGraph.mem_edgeFinset.mp he3.1; rwa [← hspec] at this
          refine ⟨(SimpleGraph.mem_neighborFinset G w _).mpr hadj_o, ?_⟩
          rw [isInner_iff]
          have hmem_o : Sym2.Mem.other he.2 ∈ e := by
            have h := Sym2.mem_mk_right w (Sym2.Mem.other he.2)
            rwa [hspec] at h
          have := he3.2 _ hmem_o
          omega
        · intro e₁ he₁ e₂ he₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
          simp only [he₁.2, he₂.2, ↓reduceDIte] at heq
          rw [← Sym2.other_spec he₁.2, ← Sym2.other_spec he₂.2, heq]
      have hpart : ((G.neighborFinset w).filter (IsInner G)).card +
          ((G.neighborFinset w).filter (IsLeaf G)).card = G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hdisj : Disjoint ((G.neighborFinset w).filter (IsInner G))
            ((G.neighborFinset w).filter (IsLeaf G)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_filter, isInner_iff, isLeaf_iff] at h1 h2; omega
        have hunion : (G.neighborFinset w).filter (IsInner G) ∪
            (G.neighborFinset w).filter (IsLeaf G) = G.neighborFinset w := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, isInner_iff, isLeaf_iff]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            have h1 : 1 ≤ G.degree z := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr
                ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm⟩
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · exact Or.inr ⟨hz, h.symm⟩
            · exact Or.inl ⟨hz, h⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    · exact hF.2 u.val

/-! ### Part 2: Degree-2 Suppression (`suppressVertex`), $T^2$, and `lem:pureT2` -/

/-- Single-vertex suppression of `w` in `G`: removes `w` and connects all distinct pairs of
neighbors of `w` (for a degree-2 vertex `w` in a tree, this replaces the 2-path `a - w - b` by the
single edge `s(a, b)`). -/
@[expose]
def suppressVertex {V : Type*} (G : SimpleGraph V) (w : V) :
    SimpleGraph (↑({w}ᶜ : Set V)) where
  Adj x y := G.Adj x.val y.val ∨ (x ≠ y ∧ G.Adj x.val w ∧ G.Adj y.val w)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, _, _⟩
    · exact G.loopless.irrefl x.val h
    · exact hne rfl⟩

instance instDecidableRelSuppressVertexAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    DecidableRel (suppressVertex G w).Adj :=
  fun x y ↦ by
    change Decidable (G.Adj x.val y.val ∨ (x ≠ y ∧ G.Adj x.val w ∧ G.Adj y.val w))
    infer_instance

/-- Suppressing a degree-2 vertex in a tree preserves the degree of every remaining vertex. -/
theorem degree_suppressVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {w : V} (hw : G.degree w = 2)
    (x : ↑({w}ᶜ : Set V)) :
    (suppressVertex G w).degree x = G.degree x.val := by
  classical
  have hcard2 : (G.neighborFinset w).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hw]
  obtain ⟨a, b, hab, hnw⟩ := Finset.card_eq_two.mp hcard2
  have hwa : G.Adj w a := (SimpleGraph.mem_neighborFinset G w a).mp (by rw [hnw]; simp)
  have hwb : G.Adj w b := (SimpleGraph.mem_neighborFinset G w b).mp (by rw [hnw]; simp)
  have hnot_ab : ¬G.Adj a b := fun h ↦ by
    have hp1 : (Walk.cons hwb Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hwb.ne])
    have hp2 : (Walk.cons hwa (Walk.cons h Walk.nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))
        (by simp [hwa.ne, hwb.ne])
    have heq := (hT.existsUnique_path w b).unique hp1 hp2
    have hlen := congrArg Walk.length heq
    simp at hlen
  have ha_ne_w : a ≠ w := hwa.ne.symm
  have hb_ne_w : b ≠ w := hwb.ne.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hxa : x.val = a
  · let emb : (↑({w}ᶜ : Set V) : Type _) ↪ V := Function.Embedding.subtype _
    have himg : ((suppressVertex G w).neighborFinset x).map emb =
        insert b ((G.neighborFinset a).erase w) := by
      ext z
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_erase, emb, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hadj | ⟨hne, _, hyw⟩
        · rw [hxa] at hadj
          exact Or.inr ⟨y.prop, hadj⟩
        · have hy_mem : y.val ∈ G.neighborFinset w :=
            (SimpleGraph.mem_neighborFinset G w y.val).mpr hyw.symm
          rw [hnw, Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with h1 | h2
          · exact False.elim (hne (Subtype.ext (hxa.trans h1.symm)))
          · exact Or.inl h2
      · rintro (hzb | ⟨hzw, haz⟩)
        · rw [hzb]
          refine ⟨⟨b, hb_ne_w⟩, Or.inr ⟨fun h ↦ hab (hxa.symm.trans (congrArg Subtype.val h)),
            hxa ▸ hwa.symm, hwb.symm⟩, rfl⟩
        · refine ⟨⟨z, hzw⟩, Or.inl (hxa.symm ▸ haz), rfl⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_map,
      Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset, hnot_ab]),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a w).mpr hwa.symm)] at hc
    rw [hxa]
    have hpos : 1 ≤ (G.neighborFinset a).card :=
      Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G a w).mpr hwa.symm⟩
    omega
  · by_cases hxb : x.val = b
    · let emb : (↑({w}ᶜ : Set V) : Type _) ↪ V := Function.Embedding.subtype _
      have himg : ((suppressVertex G w).neighborFinset x).map emb =
          insert a ((G.neighborFinset b).erase w) := by
        ext z
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_erase, emb, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases hy with hadj | ⟨hne, _, hyw⟩
          · rw [hxb] at hadj
            exact Or.inr ⟨y.prop, hadj⟩
          · have hy_mem : y.val ∈ G.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset G w y.val).mpr hyw.symm
            rw [hnw, Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with h1 | h2
            · exact Or.inl h1
            · exact False.elim (hne (Subtype.ext (hxb.trans h2.symm)))
        · rintro (hza | ⟨hzw, hbz⟩)
          · rw [hza]
            refine ⟨⟨a, ha_ne_w⟩,
              Or.inr ⟨fun h ↦ hab.symm (hxb.symm.trans (congrArg Subtype.val h)),
                hxb ▸ hwb.symm, hwa.symm⟩, rfl⟩
          · refine ⟨⟨z, hzw⟩, Or.inl (hxb.symm ▸ hbz), rfl⟩
      have hc := congrArg Finset.card himg
      have hnot_ba : ¬G.Adj b a := fun h ↦ hnot_ab h.symm
      rw [Finset.card_map,
        Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset, hnot_ba]),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G b w).mpr hwb.symm)] at hc
      rw [hxb]
      have hpos : 1 ≤ (G.neighborFinset b).card :=
        Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G b w).mpr hwb.symm⟩
      omega
    · have hnot_xw : ¬G.Adj x.val w := fun h ↦ by
        have hm : x.val ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w _).mpr h.symm
        rw [hnw, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · exact hxa h1
        · exact hxb h2
      let emb : (↑({w}ᶜ : Set V) : Type _) ↪ V := Function.Embedding.subtype _
      have himg : ((suppressVertex G w).neighborFinset x).map emb = G.neighborFinset x.val := by
        ext z
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, emb,
          Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases hy with hadj | ⟨_, hxw, _⟩
          · exact hadj
          · exact False.elim (hnot_xw hxw)
        · intro hxz
          have hzw : z ≠ w := fun h ↦ hnot_xw (h ▸ hxz)
          exact ⟨⟨z, hzw⟩, Or.inl hxz, rfl⟩
      have hc := congrArg Finset.card himg
      rwa [Finset.card_map] at hc

/-- Suppressing a degree-2 vertex in a tree produces a tree. -/
theorem isTree_suppressVertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {w : V} (hw : G.degree w = 2) :
    (suppressVertex G w).IsTree := by
  classical
  have hcard2 : (G.neighborFinset w).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hw]
  obtain ⟨a, b, hab, hnw⟩ := Finset.card_eq_two.mp hcard2
  have hwa : G.Adj w a := (SimpleGraph.mem_neighborFinset G w a).mp (by rw [hnw]; simp)
  have ha_ne_w : a ≠ w := hwa.ne.symm
  have : Nonempty (↑({w}ᶜ : Set V)) := ⟨⟨a, ha_ne_w⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · -- Lift a path in G between x.val and y.val into suppressVertex G w
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    have hlift : ∀ n : ℕ, ∀ {u v : V} (q : G.Walk u v), q.length ≤ n → q.IsPath →
        (hu : u ≠ w) → (hv : v ≠ w) →
        (suppressVertex G w).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v q hlen hq hu hv
        cases q with
        | nil => exact Reachable.rfl
        | @cons _ r₂ _ h12 q' =>
          by_cases hr2 : r₂ = w
          · cases q' with
            | nil => exact False.elim (hv hr2)
            | @cons _ r₄ _ h24 q'' =>
              have h1w : G.Adj u w := hr2 ▸ h12
              have hw4 : G.Adj w r₄ := hr2 ▸ h24
              have hr4 : r₄ ≠ w := hw4.ne.symm
              have hne14 : u ≠ r₄ := fun heq ↦ by
                have hnd := hq.support_nodup
                rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (by simp [heq, Walk.start_mem_support])
              have hadj : (suppressVertex G w).Adj ⟨u, hu⟩ ⟨r₄, hr4⟩ :=
                Or.inr ⟨fun h ↦ hne14 (congrArg Subtype.val h), h1w, hw4.symm⟩
              have hq'' : q''.IsPath := hq.of_cons.of_cons
              have hlt : q''.length < n := by simp [Walk.length_cons] at hlen; omega
              exact hadj.reachable.trans (ih q''.length hlt q'' le_rfl hq'' hr4 hv)
          · have hadj : (suppressVertex G w).Adj ⟨u, hu⟩ ⟨r₂, hr2⟩ := Or.inl h12
            have hlt : q'.length < n := by simp [Walk.length_cons] at hlen; omega
            exact hadj.reachable.trans (ih q'.length hlt q' le_rfl hq.of_cons hr2 hv)
    exact hlift p.length p le_rfl hp x.prop y.prop
  · -- Card(E(T')) + 1 = Card(V(T')) via handshaking (sum of degrees = 2 * |E|)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcardE : Fintype.card (suppressVertex G w).edgeSet =
        (suppressVertex G w).edgeFinset.card := by
      convert Fintype.card_coe (suppressVertex G w).edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE]
    have hsum1 : ∑ x : ↑({w}ᶜ : Set V), (suppressVertex G w).degree x =
        2 * (suppressVertex G w).edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges (suppressVertex G w)
    have hsum2 : ∑ x : V, G.degree x = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsum_eq : ∑ x : ↑({w}ᶜ : Set V), (suppressVertex G w).degree x =
        (∑ x : V, G.degree x) - 2 := by
      have h1 : ∑ x : ↑({w}ᶜ : Set V), (suppressVertex G w).degree x =
          ∑ x ∈ Finset.univ.erase w, G.degree x := by
        refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
        · intro x _; exact degree_suppressVertex hT hw x
      have h2 := Finset.add_sum_erase Finset.univ (fun v : V ↦ G.degree v) (Finset.mem_univ w)
      omega
    have hcardV : Fintype.card (↑({w}ᶜ : Set V)) = Fintype.card V - 1 := by
      have h1 : Fintype.card (↑({w}ᶜ : Set V)) = (Finset.univ.erase w).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
           fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    have hce := hT.card_edgeFinset
    have hEpos : 1 ≤ G.edgeFinset.card :=
      Finset.card_pos.mpr ⟨s(w, a), SimpleGraph.mem_edgeFinset.mpr hwa⟩
    omega

/-- Suppressing a degree-2 vertex in a tree never decreases $|E_{pure}|$. -/
theorem card_ePure_le_suppressVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {w : V} (hw : G.degree w = 2) :
    (ePure G).card ≤ (ePure (suppressVertex G w)).card := by
  classical
  let emb : (↑({w}ᶜ : Set V) : Type _) ↪ V := Function.Embedding.subtype _
  refine Finset.card_le_card_of_injOn
    (fun F ↦ (suppressVertex G w).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)) ?_ ?_
  · intro F hF
    rw [Finset.mem_coe] at hF ⊢
    have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
    rw [mem_ePure_iff, isPLegal_iff] at hF ⊢
    refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
    let F' := (suppressVertex G w).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hsubF : F'.map emb.sym2Map ⊆ F := fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
    have hdeg_le : edgeDeg F' x ≤ edgeDeg F x.val := by
      have h1 : edgeDeg F' x = edgeDeg (F'.map emb.sym2Map) x.val := by
        simpa [emb] using (edgeDeg_map emb F' x).symm
      rw [h1]; exact edgeDeg_mono hsubF x.val
    rw [degree_suppressVertex hT hw x]
    change 2 * edgeDeg F' x < G.degree x.val
    have := hF.2 x.val
    omega
  · intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe] at hF₁ hF₂
    have hrec : ∀ F ∈ ePure G,
        ((suppressVertex G w).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)).map
          emb.sym2Map = F := fun F hF ↦ by
      have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
      ext z; simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : a ≠ w := fun h ↦ by
            have := hz3.2 a (Sym2.mem_mk_left a b); rw [h, hw] at this; omega
          have hb : b ≠ w := fun h ↦ by
            have := hz3.2 b (Sym2.mem_mk_right a b); rw [h, hw] at this; omega
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]; exact Or.inl hz_adj
    dsimp only at heq
    rw [← hrec F₁ hF₁, ← hrec F₂ hF₂, heq]

/-- Vertex subtype of the degree-2-suppressed tree $T^2$ (`main.tex:1135-1138`). -/
abbrev DegNeTwoVert {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {v : V // G.degree v ≠ 2}

/-- Canonical degree-2-suppressed graph $T^2$ (`main.tex:1135-1138`) on the vertices of `G` with
degree $\neq 2$: two distinct vertices $u, v$ are adjacent iff there exists a simple path in `G`
between them whose strictly internal vertices all have degree `2`. -/
@[expose]
def degTwoReduced {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (DegNeTwoVert G) where
  Adj u v := u ≠ v ∧ ∃ p : G.Walk u.val v.val, p.IsPath ∧
    ∀ z ∈ p.support, z ≠ u.val → z ≠ v.val → G.degree z = 2
  symm := ⟨fun u v ⟨hne, p, hp, hall⟩ ↦ ⟨hne.symm, p.reverse, hp.reverse, fun z hz hzv hzu ↦
    hall z (by simpa using hz) hzu hzv⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- When `G` has no vertices of degree `2`, `degTwoReduced G` is isomorphic to `G`. -/
noncomputable def degTwoReducedIsoSelf {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hno2 : ∀ v : V, G.degree v ≠ 2) :
    degTwoReduced G ≃g G where
  toFun := Subtype.val
  invFun := fun v ↦ ⟨v, hno2 v⟩
  left_inv := fun _ ↦ Subtype.ext rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := fun {u v} ↦ by
    constructor
    · intro huv
      change G.Adj u.val v.val at huv
      exact ⟨fun h ↦ huv.ne (congrArg Subtype.val h),
        Walk.cons huv Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]),
        fun z hz hzu hzv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with h1 | h2
          · exact False.elim (hzu h1)
          · exact False.elim (hzv h2)⟩
    · rintro ⟨hne, p, hp, hall⟩
      have hlen_pos : 0 < p.length := by
        rcases Nat.eq_zero_or_pos p.length with h0 | hpos
        · exact False.elim (hne (Subtype.ext (Walk.eq_of_length_eq_zero h0)))
        · exact hpos
      have hlen_one : p.length = 1 := by
        by_contra hne1
        have h1lt : 1 < p.support.length := by rw [Walk.length_support]; omega
        let y := p.getVert 1
        have hy_in : y ∈ p.support := by
          change p.getVert 1 ∈ p.support
          rw [walk_getVert_eq_support_getElem p h1lt]; exact List.getElem_mem h1lt
        have hyu : y ≠ u.val := fun heq ↦ by
          have h0lt : 0 < p.support.length := by rw [Walk.length_support]; omega
          have h0 : p.support[0]'h0lt = u.val := by
            rw [← walk_getVert_eq_support_getElem p h0lt, Walk.getVert_zero]
          have h1 : p.support[1]'h1lt = u.val := by
            rw [← walk_getVert_eq_support_getElem p h1lt]; exact heq
          have hfin : (⟨0, h0lt⟩ : Fin p.support.length) = ⟨1, h1lt⟩ :=
            List.nodup_iff_injective_getElem.mp hp.support_nodup (by simpa using h0.trans h1.symm)
          have : 0 = 1 := congrArg Fin.val hfin
          omega
        have hyv : y ≠ v.val := fun heq ↦ by
          have hlt : p.length < p.support.length := by rw [Walk.length_support]; omega
          have hend : p.support[p.length]'hlt = v.val := by
            rw [← walk_getVert_eq_support_getElem p hlt, Walk.getVert_length]
          have h1 : p.support[1]'h1lt = v.val := by
            rw [← walk_getVert_eq_support_getElem p h1lt]; exact heq
          have hfin : (⟨1, h1lt⟩ : Fin p.support.length) = ⟨p.length, hlt⟩ :=
            List.nodup_iff_injective_getElem.mp hp.support_nodup
              (by simpa using h1.trans hend.symm)
          have : 1 = p.length := congrArg Fin.val hfin
          omega
        exact hno2 y (hall y hy_in hyu hyv)
      have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
      rw [Walk.getVert_zero, show (0 : ℕ) + 1 = p.length by omega, Walk.getVert_length] at hadj
      exact hadj

/-- Suppressing a single degree-2 vertex `w` in a tree `G` leaves `degTwoReduced` invariant up to
canonical graph isomorphism: `degTwoReduced G ≃g degTwoReduced (suppressVertex G w)`. -/
noncomputable def degTwoReducedIsoSuppress {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {w : V} (hw : G.degree w = 2) :
    degTwoReduced G ≃g degTwoReduced (suppressVertex G w) := by
  classical
  refine
    { toFun := fun u ↦ ⟨⟨u.val, fun h ↦ u.prop (h ▸ hw)⟩, by
        rw [degree_suppressVertex hT hw]; exact u.prop⟩
      invFun := fun u ↦ ⟨u.val.val, by
        have := u.prop; rwa [degree_suppressVertex hT hw] at this⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {u v} ↦ ?_ }
  let u' : ↑({w}ᶜ : Set V) := ⟨u.val, fun h ↦ u.prop (h ▸ hw)⟩
  let v' : ↑({w}ᶜ : Set V) := ⟨v.val, fun h ↦ v.prop (h ▸ hw)⟩
  change (degTwoReduced (suppressVertex G w)).Adj
      ⟨u', by rw [degree_suppressVertex hT hw]; exact u.prop⟩
      ⟨v', by rw [degree_suppressVertex hT hw]; exact v.prop⟩ ↔
    (degTwoReduced G).Adj u v
  have huw : u.val ≠ w := fun h ↦ u.prop (by rw [h]; exact hw)
  have hvw : v.val ≠ w := fun h ↦ v.prop (by rw [h]; exact hw)
  constructor
  · rintro ⟨hne, p, _, hall⟩
    have huv : u ≠ v := fun h ↦ by subst h; exact hne rfl
    refine ⟨huv, ?_⟩
    have hexpand : ∀ {x y : ↑({w}ᶜ : Set V)} (q : (suppressVertex G w).Walk x y),
        (∀ z ∈ q.support, z ≠ u' → z ≠ v' → (suppressVertex G w).degree z = 2) →
        ∃ r : G.Walk x.val y.val,
          ∀ z ∈ r.support, z ≠ u.val → z ≠ v.val → G.degree z = 2 := by
      intro x y q
      induction q with
      | @nil x₀ =>
        intro hq
        refine ⟨Walk.nil, fun z hz hzu hzv ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        have h1' : x₀ ≠ u' := fun h ↦ hzu (congrArg Subtype.val h)
        have h2' : x₀ ≠ v' := fun h ↦ hzv (congrArg Subtype.val h)
        have := hq x₀ (List.mem_singleton_self _) h1' h2'
        rwa [degree_suppressVertex hT hw] at this
      | @cons x₁ x₂ _ h12 q' ih =>
        intro hq
        have hq' : ∀ z ∈ q'.support, z ≠ u' → z ≠ v' → (suppressVertex G w).degree z = 2 :=
          fun z hz h1 h2 ↦ hq z (List.mem_cons_of_mem _ hz) h1 h2
        obtain ⟨r', hr'⟩ := ih hq'
        have hx₁_deg : x₁.val ≠ u.val → x₁.val ≠ v.val → G.degree x₁.val = 2 := fun h1 h2 ↦ by
          have h1' : x₁ ≠ u' := fun h ↦ h1 (congrArg Subtype.val h)
          have h2' : x₁ ≠ v' := fun h ↦ h2 (congrArg Subtype.val h)
          have := hq x₁ (Walk.start_mem_support _) h1' h2'
          rwa [degree_suppressVertex hT hw] at this
        rcases h12 with hG | ⟨_, h1w, h2w⟩
        · refine ⟨Walk.cons hG r', fun z hz hzu hzv ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hx₁_deg hzu hzv
          · exact hr' z hz' hzu hzv
        · refine ⟨Walk.cons h1w (Walk.cons h2w.symm r'), fun z hz hzu hzv ↦ ?_⟩
          rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
          rcases hz with rfl | rfl | hz'
          · exact hx₁_deg hzu hzv
          · exact hw
          · exact hr' z hz' hzu hzv
    obtain ⟨r, hr⟩ := hexpand p hall
    exact ⟨r.toPath, r.toPath.prop, fun z hz hzu hzv ↦
      hr z (Walk.support_toPath_subset_support r hz) hzu hzv⟩
  · rintro ⟨huv, p, hp, hall⟩
    have hne : (⟨u', by rw [degree_suppressVertex hT hw]; exact u.prop⟩ :
        DegNeTwoVert (suppressVertex G w)) ≠
        ⟨v', by rw [degree_suppressVertex hT hw]; exact v.prop⟩ :=
      fun h ↦ huv (Subtype.ext (congrArg (fun x ↦ x.val.val) h))
    refine ⟨hne, ?_⟩
    have hcontract : ∀ n : ℕ, ∀ {x y : V} (hx : x ≠ w) (hy : y ≠ w) (q : G.Walk x y),
        q.length ≤ n → q.IsPath →
        ∃ r : (suppressVertex G w).Walk ⟨x, hx⟩ ⟨y, hy⟩,
          ∀ z ∈ r.support, z.val ∈ q.support := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hx hy q hlen hq
        cases q with
        | nil =>
          refine ⟨Walk.nil, fun z hz ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact List.mem_singleton_self _
        | @cons _ r₂ _ h12 q' =>
          by_cases hr2 : r₂ = w
          · cases q' with
            | nil => exact False.elim (hy hr2)
            | @cons _ r₄ _ h24 q'' =>
              have h1w : G.Adj x w := hr2 ▸ h12
              have hw4 : G.Adj w r₄ := hr2 ▸ h24
              have hr4 : r₄ ≠ w := hw4.ne.symm
              have hne14 : x ≠ r₄ := fun heq ↦ by
                have hnd := hq.support_nodup
                rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (by simp [heq, Walk.start_mem_support])
              have hadj : (suppressVertex G w).Adj ⟨x, hx⟩ ⟨r₄, hr4⟩ :=
                Or.inr ⟨fun h ↦ hne14 (congrArg Subtype.val h), h1w, hw4.symm⟩
              have hlt : q''.length < n := by simp [Walk.length_cons] at hlen; omega
              obtain ⟨r', hr'⟩ := ih q''.length hlt hr4 hy q'' le_rfl hq.of_cons.of_cons
              refine ⟨Walk.cons hadj r', fun z hz ↦ ?_⟩
              rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr' z hz'))
          · have hadj : (suppressVertex G w).Adj ⟨x, hx⟩ ⟨r₂, hr2⟩ := Or.inl h12
            have hlt : q'.length < n := by simp [Walk.length_cons] at hlen; omega
            obtain ⟨r', hr'⟩ := ih q'.length hlt hr2 hy q' le_rfl hq.of_cons
            refine ⟨Walk.cons hadj r', fun z hz ↦ ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hr' z hz')
    obtain ⟨r, hr⟩ := hcontract p.length huw hvw p le_rfl hp
    refine ⟨r.toPath, r.toPath.prop, fun z hz hzu hzv ↦ ?_⟩
    have hz_in : z.val ∈ p.support := hr z (Walk.support_toPath_subset_support r hz)
    have hzu' : z.val ≠ u.val := fun h ↦ hzu (Subtype.ext h)
    have hzv' : z.val ≠ v.val := fun h ↦ hzv (Subtype.ext h)
    rw [degree_suppressVertex hT hw z]
    exact hall z.val hz_in hzu' hzv'

/-- `degTwoReduced G` ($T^2$) is a tree and preserves the degree of every vertex of degree $\neq 2$
(`main.tex:1137-1138`). -/
theorem isTree_and_degree_degTwoReduced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    [DecidableRel (degTwoReduced G).Adj] :
    (degTwoReduced G).IsTree ∧
      ∀ x : DegNeTwoVert G, (degTwoReduced G).degree x = G.degree x.val := by
  classical
  suffices ∀ k : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (degTwoReduced H).Adj],
      H.IsTree → (Finset.univ.filter (fun v : W ↦ H.degree v = 2)).card = k →
      (degTwoReduced H).IsTree ∧
        ∀ x : DegNeTwoVert H, (degTwoReduced H).degree x = H.degree x.val from
    this (Finset.univ.filter (fun v : V ↦ G.degree v = 2)).card G hT rfl
  intro k
  induction k with
  | zero =>
    intro W _ _ H _ _ hH hk0
    have hno2 : ∀ v : W, H.degree v ≠ 2 := fun v hv ↦ by
      have hm : v ∈ Finset.univ.filter (fun v : W ↦ H.degree v = 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have := Finset.card_pos.mpr ⟨v, hm⟩
      omega
    let e := degTwoReducedIsoSelf hno2
    refine ⟨e.isTree_iff.mpr hH, fun x ↦ ?_⟩
    convert (e.degree_eq x).symm; rfl
  | succ k ih =>
    intro W _ _ H _ _ hH hk
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun v : W ↦ H.degree v = 2)).card)
    have hw : H.degree w = 2 := (Finset.mem_filter.mp hw_mem).2
    let H' := suppressVertex H w
    have hH' : H'.IsTree := isTree_suppressVertex hH hw
    have hk' : (Finset.univ.filter (fun x : ↑({w}ᶜ : Set W) ↦ H'.degree x = 2)).card = k := by
      have hcard_eq : (Finset.univ.filter (fun x : ↑({w}ᶜ : Set W) ↦ H'.degree x = 2)).card =
          ((Finset.univ.filter (fun v : W ↦ H.degree v = 2)).erase w).card := by
        refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
        · intro x hx
          have hx2 := (Finset.mem_filter.mp hx).2
          rw [degree_suppressVertex hH hw x] at hx2
          exact Finset.mem_erase.mpr ⟨x.prop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvw, hv2⟩
          refine ⟨⟨v, hvw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [degree_suppressVertex hH hw]; exact (Finset.mem_filter.mp hv2).2
      rw [hcard_eq, Finset.card_erase_of_mem hw_mem, hk]; omega
    obtain ⟨hT', hdeg'⟩ := ih H' hH' hk'
    let e := degTwoReducedIsoSuppress hH hw
    refine ⟨e.isTree_iff.mpr hT', fun x ↦ ?_⟩
    have h1 : (degTwoReduced H).degree x = (degTwoReduced H').degree (e x) := by
      convert (e.degree_eq x).symm
    have h2 := hdeg' (e x)
    have h3 : (e x).val.val = x.val := rfl
    rw [h1, h2, degree_suppressVertex hH hw, h3]

/-- `degTwoReduced G` ($T^2$) is a tree whenever `G` is a tree. -/
theorem isTree_degTwoReduced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (degTwoReduced G).IsTree := by
  classical
  exact (isTree_and_degree_degTwoReduced hT).1

/-- Every vertex of $T^2$ retains its original degree in $T$ (`main.tex:1138`). -/
theorem degree_degTwoReduced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    [DecidableRel (degTwoReduced G).Adj] (x : DegNeTwoVert G) :
    (degTwoReduced G).degree x = G.degree x.val :=
  (isTree_and_degree_degTwoReduced hT).2 x

/-- **Lemma `lem:pureT2`** (`main.tex:1140-1142`): For every tree $T$,
$E_{pure}(T) \subseteq E_{pure}(T^2)$ (via the canonical vertex embedding `DegNeTwoVert G ↪ V`),
and in particular $|E_{pure}(T)| \le |E_{pure}(T^2)|$. -/
theorem lem_pureT2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    [DecidableRel (degTwoReduced G).Adj] :
    (∀ F ∈ ePure G, ∃ F' ∈ ePure (degTwoReduced G),
      F'.map (Function.Embedding.subtype (fun v : V ↦ G.degree v ≠ 2)).sym2Map = F) ∧
    (ePure G).card ≤ (ePure (degTwoReduced G)).card := by
  classical
  let emb : DegNeTwoVert G ↪ V := Function.Embedding.subtype _
  have hsub : ∀ F ∈ ePure G, ∃ F' ∈ ePure (degTwoReduced G), F'.map emb.sym2Map = F := by
    intro F hF
    have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
    rw [mem_ePure_iff, isPLegal_iff] at hF
    let F' : Finset (Sym2 (DegNeTwoVert G)) :=
      (degTwoReduced G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hmap : F'.map emb.sym2Map = F := by
      ext z; simp only [Finset.mem_map, F', Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : G.degree a ≠ 2 := by
            have := hz3.2 a (Sym2.mem_mk_left a b); omega
          have hb : G.degree b ≠ 2 := by
            have := hz3.2 b (Sym2.mem_mk_right a b); omega
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          change (degTwoReduced G).Adj ⟨a, ha⟩ ⟨b, hb⟩
          have hab : G.Adj a b := hz_adj
          refine ⟨fun h ↦ hab.ne (congrArg Subtype.val h),
            Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]),
            fun t ht hta htb ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with h1 | h2
          · exact False.elim (hta h1)
          · exact False.elim (htb h2)
    refine ⟨F', ?_, hmap⟩
    rw [mem_ePure_iff, isPLegal_iff]
    refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
    have hdeg : edgeDeg F' x = edgeDeg F x.val := by
      rw [← hmap]; simpa [emb] using (edgeDeg_map emb F' x).symm
    rw [hdeg, degree_degTwoReduced hT x]
    exact hF.2 x.val
  refine ⟨hsub, ?_⟩
  refine Finset.card_le_card_of_injOn
    (fun F ↦ (degTwoReduced G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)) ?_ ?_
  · intro F hF
    rw [Finset.mem_coe] at hF ⊢
    obtain ⟨F', hF'_mem, hF'_map⟩ := hsub F hF
    have hF'_eq : F' = (degTwoReduced G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F) := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · intro hy
        refine ⟨(isPLegal_iff.mp (mem_ePure_iff.mp hF'_mem)).1 hy, ?_⟩
        rw [← hF'_map]; exact Finset.mem_map_of_mem _ hy
      · rintro ⟨_, hy⟩
        rw [← hF'_map, Finset.mem_map] at hy
        rcases hy with ⟨y', hy', heq⟩
        exact (emb.sym2Map.injective heq) ▸ hy'
    dsimp only
    rwa [← hF'_eq]
  · intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe] at hF₁ hF₂
    obtain ⟨F₁', h1_mem, h1_map⟩ := hsub F₁ hF₁
    obtain ⟨F₂', h2_mem, h2_map⟩ := hsub F₂ hF₂
    have heq1 : F₁' = (degTwoReduced G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F₁) := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · intro hy; exact ⟨(isPLegal_iff.mp (mem_ePure_iff.mp h1_mem)).1 hy,
          by rw [← h1_map]; exact Finset.mem_map_of_mem _ hy⟩
      · rintro ⟨_, hy⟩; rw [← h1_map, Finset.mem_map] at hy
        rcases hy with ⟨y', hy', e⟩; exact (emb.sym2Map.injective e) ▸ hy'
    have heq2 : F₂' = (degTwoReduced G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F₂) := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · intro hy; exact ⟨(isPLegal_iff.mp (mem_ePure_iff.mp h2_mem)).1 hy,
          by rw [← h2_map]; exact Finset.mem_map_of_mem _ hy⟩
      · rintro ⟨_, hy⟩; rw [← h2_map, Finset.mem_map] at hy
        rcases hy with ⟨y', hy', e⟩; exact (emb.sym2Map.injective e) ▸ hy'
    dsimp only at heq
    rw [← h1_map, ← h2_map, heq1, heq2, heq]

/-! ### Part 3: Fibonacci Lemmas `lem:Fib_rel` and `lem:Fib_sum` -/

/-- **Lemma `lem:Fib_rel`** (`main.tex:1213-1217`): For all $k \ge 0$ and $c \ge 2 k + 3$,
$\mathbb{F}_{c - (2 k + 3)} = \sum_{i = 0}^{k} (-1)^i \binom{k}{i} \mathbb{F}_{c - (i + 3)}$. -/
theorem lem_Fib_rel {k c : ℕ} (hc : 2 * k + 3 ≤ c) :
    (Nat.fib (c - (2 * k + 3)) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    have hc1 : 2 * k + 3 ≤ c := by omega
    have hc2 : 2 * k + 3 ≤ c - 1 := by omega
    have h1 := ih hc1
    have h2 := ih hc2
    -- Split sum_{i=0}^{k+1} (-1)^i C(k+1, i) F_{c - (i+3)} via Pascal's identity
    have hsplit : ∑ i ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ) =
        (∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ)) -
        (∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - 1 - (i + 3)) : ℤ)) := by
      rw [Finset.sum_range_succ' (f := fun i ↦
        (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ))]
      have hpad : ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℤ) *
              (Nat.fib (c - (i + 1 + 3)) : ℤ) =
          (∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (i + 1) * (k.choose (i + 1) : ℤ) * (Nat.fib (c - (i + 1 + 3)) : ℤ)) +
          (∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (i + 1) * (k.choose i : ℤ) * (Nat.fib (c - (i + 1 + 3)) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [hpad]
      have hfirst : (∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (i + 1) * (k.choose (i + 1) : ℤ) * (Nat.fib (c - (i + 1 + 3)) : ℤ)) +
          (-1 : ℤ) ^ 0 * ((k + 1).choose 0 : ℤ) * (Nat.fib (c - (0 + 3)) : ℤ) =
          ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ) := by
        rw [Finset.sum_range_succ (f := fun i ↦
          (-1 : ℤ) ^ (i + 1) * (k.choose (i + 1) : ℤ) * (Nat.fib (c - (i + 1 + 3)) : ℤ)),
          Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (f := fun i ↦
          (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - (i + 3)) : ℤ))]
        simp
      have hsecond : ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (i + 1) * (k.choose i : ℤ) * (Nat.fib (c - (i + 1 + 3)) : ℤ) =
          -(∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ i * (k.choose i : ℤ) * (Nat.fib (c - 1 - (i + 3)) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsub : c - (i + 1 + 3) = c - 1 - (i + 3) := by omega
        rw [hsub, pow_succ]
        ring
      linarith
    rw [hsplit, ← h1, ← h2]
    have hfib : Nat.fib (c - (2 * k + 3)) =
        Nat.fib (c - (2 * (k + 1) + 3)) + Nat.fib (c - 1 - (2 * k + 3)) := by
      have e1 : c - (2 * k + 3) = (c - (2 * (k + 1) + 3)) + 2 := by omega
      have e2 : c - 1 - (2 * k + 3) = (c - (2 * (k + 1) + 3)) + 1 := by omega
      rw [e1, e2, Nat.fib_add_two]
    have hfibZ : (Nat.fib (c - (2 * k + 3)) : ℤ) =
        (Nat.fib (c - (2 * (k + 1) + 3)) : ℤ) + (Nat.fib (c - 1 - (2 * k + 3)) : ℤ) := by
      exact_mod_cast hfib
    linarith

/-- **Lemma `lem:Fib_sum`** (`main.tex:1236-1240`): For all $c \ge 1$ and $d \le (c + 1) / 2$
(equivalently $2 d \le c + 1$),
$\sum_{i = 1}^{d} \mathbb{F}_{c - (2 i - 1)} \le \mathbb{F}_c$. -/
theorem lem_Fib_sum {c d : ℕ} (hc : 1 ≤ c) (hd : 2 * d ≤ c + 1) :
    ∑ i ∈ Finset.Icc 1 d, Nat.fib (c - (2 * i - 1)) ≤ Nat.fib c := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      exact Nat.fib_mono (by omega)
    | succ d' =>
      have hc3 : 3 ≤ c := by omega
      have hsplit : ∑ i ∈ Finset.Icc 1 (d' + 2), Nat.fib (c - (2 * i - 1)) =
          Nat.fib (c - 1) + ∑ j ∈ Finset.Icc 1 (d' + 1), Nat.fib ((c - 2) - (2 * j - 1)) := by
        have hcons : Finset.Icc 1 (d' + 2) = insert 1 (Finset.Icc 2 (d' + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hcons, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ h1 i₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_Icc] at hi
          congr 1; omega
      rw [hsplit]
      have hih := ih (c := c - 2) (by omega) (by omega)
      have hfib : Nat.fib c = Nat.fib (c - 2) + Nat.fib (c - 1) := by
        have e1 : c = (c - 2) + 2 := by omega
        have e2 : c - 1 = (c - 2) + 1 := by omega
        conv_lhs => rw [e1]
        rw [Nat.fib_add_two, ← e2]
      omega

/-! ### Part 4: Theorem 3 (`theo:3`) -/

/-- Auxiliary graph obtained by attaching two new leaf vertices to `u` in `T`. -/
@[expose] def attachTwoLeaves {A : Type*} (T : SimpleGraph A) (u : A) :
    SimpleGraph (A ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b => T.Adj a b
    | .inl a, .inr _ => a = u
    | .inr _, .inl b => b = u
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact T.loopless.irrefl _ h
    · exact h⟩

instance instDecidableRelAttachTwoLeavesAdj {A : Type*} [DecidableEq A]
    (T : SimpleGraph A) [DecidableRel T.Adj] (u : A) :
    DecidableRel (attachTwoLeaves T u).Adj :=
  fun x y ↦ by
    cases x <;> cases y
    · exact inferInstanceAs (Decidable (T.Adj _ _))
    · exact inferInstanceAs (Decidable (_ = u))
    · exact inferInstanceAs (Decidable (_ = u))
    · exact inferInstanceAs (Decidable False)

theorem degree_attachTwoLeaves {A : Type*} [Fintype A] [DecidableEq A]
    (T : SimpleGraph A) [DecidableRel T.Adj] (u : A) (x : A ⊕ Fin 2) :
    (attachTwoLeaves T u).degree x = match x with
      | .inl a => if a = u then T.degree u + 2 else T.degree a
      | .inr _ => 1 := by
  classical
  cases x with
  | inr i =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : (attachTwoLeaves T u).neighborFinset (.inr i) = {.inl u} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      cases y <;> simp [attachTwoLeaves]
    rw [hnf, Finset.card_singleton]
  | inl a =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hau : a = u
    · subst hau
      have hnf : (attachTwoLeaves T a).neighborFinset (.inl a) =
          (T.neighborFinset a).map Function.Embedding.inl ∪
          ({.inr 0, .inr 1} : Finset (A ⊕ Fin 2)) := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y with
        | inl b =>
          simp [SimpleGraph.mem_neighborFinset, attachTwoLeaves]
        | inr j =>
          simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
            Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, and_false, exists_false,
            false_or, Sum.inr.injEq, attachTwoLeaves]
          fin_cases j <;> simp
      have hdisj : Disjoint ((T.neighborFinset a).map Function.Embedding.inl)
          ({.inr 0, .inr 1} : Finset (A ⊕ Fin 2)) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        simp at h2
      have hne01 : (Sum.inr (0 : Fin 2) : A ⊕ Fin 2) ≠ Sum.inr 1 := by simp
      rw [hnf, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hne01]
      simp
    · simp only [hau, ↓reduceIte]
      have hnf : (attachTwoLeaves T u).neighborFinset (.inl a) =
          (T.neighborFinset a).map Function.Embedding.inl := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y <;> simp [SimpleGraph.mem_neighborFinset, attachTwoLeaves, hau]
      rw [hnf, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

theorem isTree_attachTwoLeaves {A : Type*} [Finite A]
    {T : SimpleGraph A} (hT : T.IsTree) (u : A) :
    (attachTwoLeaves T u).IsTree := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Nonempty (A ⊕ Fin 2) := ⟨.inl u⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have h0 : ∀ z : A ⊕ Fin 2, (attachTwoLeaves T u).Reachable (.inl u) z := fun z ↦ by
      cases z with
      | inl a =>
        obtain ⟨p⟩ := hT.connected u a
        let f : T →g attachTwoLeaves T u := ⟨Sum.inl, fun {x y} h ↦ h⟩
        exact ⟨p.map f⟩
      | inr i => exact Adj.reachable rfl
    exact (h0 x).symm.trans (h0 y)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcardE : Fintype.card (attachTwoLeaves T u).edgeSet =
        (attachTwoLeaves T u).edgeFinset.card := by
      convert Fintype.card_coe (attachTwoLeaves T u).edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE, Fintype.card_sum, Fintype.card_fin]
    have hsum1 := SimpleGraph.sum_degrees_eq_twice_card_edges (attachTwoLeaves T u)
    have hsum2 := SimpleGraph.sum_degrees_eq_twice_card_edges T
    have hsum_eq : ∑ x : A ⊕ Fin 2, (attachTwoLeaves T u).degree x =
        (∑ a : A, T.degree a) + 4 := by
      rw [Fintype.sum_sum_type]
      have hR : ∑ i : Fin 2, (attachTwoLeaves T u).degree (.inr i) = 2 := by
        simp [degree_attachTwoLeaves]
      have hL : ∑ a : A, (attachTwoLeaves T u).degree (.inl a) = (∑ a : A, T.degree a) + 2 := by
        rw [Finset.sum_congr rfl fun a _ ↦ degree_attachTwoLeaves T u (.inl a)]
        rw [← Finset.add_sum_erase Finset.univ
          (fun a ↦ if a = u then T.degree u + 2 else T.degree a) (Finset.mem_univ u)]
        simp only [↓reduceIte]
        have her : ∑ a ∈ Finset.univ.erase u,
            (if a = u then T.degree u + 2 else T.degree a) =
            ∑ a ∈ Finset.univ.erase u, T.degree a :=
          Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
        rw [her]
        have htot := Finset.add_sum_erase Finset.univ (fun a : A ↦ T.degree a) (Finset.mem_univ u)
        omega
      omega
    have hce := hT.card_edgeFinset
    omega


/-- Deleting a finset `D` whose boundary into `Dᶜ` meets only a single portal vertex `u ∉ D`
preserves being a tree. -/
theorem isTree_induce_compl_of_unique_portal {V : Type*}
    {G : SimpleGraph V} (hT : G.IsTree)
    {D : Finset V} {u : V} (hu : u ∉ D)
    (hportal : ∀ z ∈ D, ∀ x : V, x ∉ D → G.Adj z x → x = u) :
    (G.induce (↑D : Set V)ᶜ).IsTree := by
  classical
  let R : Set V := (↑D : Set V)ᶜ
  have huR : u ∈ R := hu
  have : Nonempty R := ⟨⟨u, huR⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce R⟩
  have hreach : ∀ z : R, (G.induce R).Reachable ⟨u, huR⟩ z := fun z ↦ by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath u z.val
    have hmem : ∀ t ∈ q.support, t ∈ R := fun t ht hD ↦ by
      have hlast_R : ∃ i < q.length, q.getVert i ∈ D ∧ q.getVert (i + 1) ∈ R := by
        have ht_idx : ∃ j ≤ q.length, q.getVert j = t := by
          have hm := ht; rw [List.mem_iff_getElem] at hm
          obtain ⟨j, hj, hget⟩ := hm
          have hl := Walk.length_support q
          exact ⟨j, by omega, by rw [walk_getVert_eq_support_getElem q hj, hget]⟩
        obtain ⟨j, hj, hqj⟩ := ht_idx
        have hj_lt : j < q.length := by
          by_contra hge
          have : j = q.length := by omega
          exact z.prop (by rw [← Walk.getVert_length q, ← this, hqj]; exact hD)
        suffices ∀ m ≤ q.length - j, q.getVert (j + m) ∈ R →
            ∃ i < q.length, q.getVert i ∈ D ∧ q.getVert (i + 1) ∈ R from
          this (q.length - j) le_rfl (by
            have hzR : q.getVert q.length ∈ R := by simp [z.prop]
            rwa [show j + (q.length - j) = q.length by omega])
        intro m
        induction m with
        | zero => intro _ hR; exact False.elim (hR (by simpa [hqj] using hD))
        | succ m ihm =>
          intro hm hR
          by_cases hprev : q.getVert (j + m) ∈ D
          · exact ⟨j + m, by omega, hprev, by rwa [show j + m + 1 = j + (m + 1) by omega]⟩
          · exact ihm (by omega) hprev
      obtain ⟨i, hi, hiD, hi1R⟩ := hlast_R
      have hadj := q.adj_getVert_succ hi
      have hu_eq : q.getVert (i + 1) = u := hportal _ hiD _ hi1R hadj
      have hnd := hq.support_nodup
      have hlen_s := Walk.length_support q
      have h0lt : 0 < q.support.length := by omega
      have hi1lt : i + 1 < q.support.length := by omega
      have h0 : q.support[0]'h0lt = u := by
        rw [← walk_getVert_eq_support_getElem q h0lt, Walk.getVert_zero]
      have hi1 : q.support[i + 1]'hi1lt = u := by
        rw [← walk_getVert_eq_support_getElem q hi1lt, hu_eq]
      have hfin : (⟨0, h0lt⟩ : Fin q.support.length) = ⟨i + 1, hi1lt⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) (by simpa using h0.trans hi1.symm)
      have : 0 = i + 1 := congrArg Fin.val hfin
      omega
    exact ⟨q.induce R hmem⟩
  exact (hreach x).symm.trans (hreach y)

/-- Number of subsets of a finite set `E` of cardinality at most `k` equals
`spiderBinomSum E.card k`. -/
theorem card_powerset_filter_le_eq_spiderBinomSum {α : Type*}
    (E : Finset α) (k : ℕ) :
    (E.powerset.filter (fun S ↦ S.card ≤ k)).card = spiderBinomSum E.card k := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := E.powerset.filter (fun S ↦ S.card ≤ k))
    (t := Finset.range (k + 1)) (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; omega))
    (f := fun _ ↦ (1 : ℕ))
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
  rw [← hfib, spiderBinomSum_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpc : (E.powerset.filter (fun S ↦ S.card ≤ k)).filter (fun S ↦ S.card = i) =
      E.powersetCard i := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, _⟩, rfl⟩; exact ⟨hs, rfl⟩
    · rintro ⟨hs, rfl⟩; exact ⟨⟨hs, by omega⟩, rfl⟩
  rw [hpc, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard]

end Papers.arxiv_2312_13769
