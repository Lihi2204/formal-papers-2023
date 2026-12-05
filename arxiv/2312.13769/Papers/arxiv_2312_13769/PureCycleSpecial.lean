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
public import Papers.arxiv_2312_13769.PureCycleBounds

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Special-Case Bounds for Pure 2-Cycles (Section 5.1)

Formalization of Section 5.1 (`main.tex:1252-1325`) of Turau (`arXiv:2312.13769`):
- **Lemma `lem:pureDiam`** (`lem_pureDiam`, `lem_pureDiam_sharp`):
  $|E_{pure}(T)| \le \mathbb{F}_{n - D}$, sharp via the comb trees `combTree n D` (in particular
  $H_{2 D} = \mathrm{combTree}(2 D, D)$ of Fig. `fig:kamm` for $2 D \ge n$).
- **Unlabeled Lemma** (`main.tex:1281-1286`, `lem_pure_large_maxDegree`,
  `lem_pure_large_maxDegree_sharp`): $|E_{pure}(T)| \le 2^{\lfloor (n - \Delta - 1) / 2 \rfloor}$,
  sharp for all $1 \le \Delta$ and $\Delta + 1 \le n < 2 \Delta + 1$ via `pureStarGraph n Δ`.
- **Lemma `lem:pureB3`** (`main.tex:1302-1305`, `lem_pureB3`, `lem_pureB3_real`):
  for $\Delta > 2$ and $n' = |V(T^2)|$, $|E_{pure}(T)| \le 2^{(n' - 2) / (\delta_T - 1) - 1}$ in
  both natural-floor and literal real-exponent forms.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Lemma `lem:pureDiam` and Sharpness via `combTree` -/

/-- **Lemma `lem:pureDiam`** (`main.tex:1254-1257`, upper bound): For every finite tree $T$ with
$n$ nodes and diameter $D$, $|E_{pure}(T)| \le \mathbb{F}_{n - D}$. (The upper bound holds for all
finite trees; sharpness holds whenever $2 D \ge n$, proved in `lem_pureDiam_sharp`.) -/
theorem lem_pureDiam {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (ePure G).card ≤ Nat.fib (Fintype.card V - G.diam) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  by_cases hn1 : Fintype.card V ≤ 1
  · have hzero : (ePure G).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro F hF
      obtain ⟨v⟩ := hT.connected.nonempty
      have hd0 : G.degree v = 0 := by have := G.degree_lt_card_verts v; omega
      have hlt := (isPLegal_iff.mp (mem_ePure_iff.mp hF)).2 v
      omega
    omega
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := (hT.connected a b).exists_path_of_dist
  have hp_len : p.length = G.diam := hlen.trans hab
  let P : Finset V := p.support.toFinset
  have hcard_P : P.card = G.diam + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hp_len]
  -- Every vertex on p other than a and b has degree ≥ 2, so leaves G ∩ P ⊆ {a, b}
  have hleaves_inter : leaves G ∩ P ⊆ {a, b} := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv_leaf, hv_P⟩
    have hv1 : G.degree v = 1 := mem_leaves_iff.mp hv_leaf
    rw [List.mem_toFinset] at hv_P
    rw [List.mem_iff_getElem] at hv_P
    obtain ⟨i, hi, hget⟩ := hv_P
    have hslen := Walk.length_support p
    by_cases hi0 : i = 0
    · subst hi0
      have : v = a := by
        rw [← hget, ← walk_getVert_eq_support_getElem p hi, Walk.getVert_zero]
      simp [this]
    · by_cases hiend : i = p.length
      · have : v = b := by
          rw [← hget, ← walk_getVert_eq_support_getElem p hi, hiend, Walk.getVert_length]
        simp [this]
      · exfalso
        have hprev_adj : G.Adj (p.getVert (i - 1)) v := by
          have := p.adj_getVert_succ (by omega : i - 1 < p.length)
          have heq_v : p.getVert (i - 1 + 1) = v := by
            rw [show i - 1 + 1 = i by omega, walk_getVert_eq_support_getElem p hi, hget]
          rwa [heq_v] at this
        have hnext_adj : G.Adj v (p.getVert (i + 1)) := by
          have := p.adj_getVert_succ (by omega : i < p.length)
          have heq_v : p.getVert i = v := by rw [walk_getVert_eq_support_getElem p hi, hget]
          rwa [heq_v] at this
        have hne_pn : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
          have hm1 : i - 1 < p.support.length := by omega
          have hp1 : i + 1 < p.support.length := by omega
          have hfin : (⟨i - 1, hm1⟩ : Fin p.support.length) = ⟨i + 1, hp1⟩ :=
            List.nodup_iff_injective_getElem.mp hp.support_nodup (by
              simpa [← walk_getVert_eq_support_getElem] using heq)
          have : i - 1 = i + 1 := congrArg Fin.val hfin
          omega
        have hpair_sub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
            G.neighborFinset v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hprev_adj.symm
          · exact hnext_adj
        have h2 := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree] at h2
        omega
  have hcard_inter : (leaves G ∩ P).card ≤ 2 :=
    (Finset.card_le_card hleaves_inter).trans Finset.card_le_two
  have hcard_union := Finset.card_union_add_card_inter (leaves G) P
  have hunion_le : (leaves G ∪ P).card ≤ Fintype.card V := Finset.card_le_univ _
  have hP_le : G.diam + 1 ≤ Fintype.card V := by
    have := Finset.card_le_univ P; omega
  have hl_le : (leaves G).card ≤ Fintype.card V - G.diam + 1 := by omega
  -- Count H3 = {v | 3 ≤ G.degree v} via handshaking on leaves
  let H3 : Finset V := Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v)
  have hH3_le : H3.card ≤ (leaves G).card - 2 := by
    have hlf := card_leaves_eq_two_add_sum_deg hT (by omega)
    have hsum1 : H3.card ≤ ∑ v ∈ H3, (G.degree v - 2) := by
      calc H3.card = ∑ _v ∈ H3, 1 := by simp
        _ ≤ ∑ v ∈ H3, (G.degree v - 2) :=
          Finset.sum_le_sum fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
    dsimp only [H3] at hsum1 ⊢
    omega
  -- Every vertex of DegNeTwoVert G is either a leaf or in H3
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨q⟩ := hT.connected v w
    cases q with
    | nil => exact False.elim (hw rfl)
    | @cons _ z _ hvz _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G v z).mpr hvz⟩
  have hcard_T2 : Fintype.card (DegNeTwoVert G) ≤ (leaves G).card + H3.card := by
    have hsub : (Finset.univ.filter (fun v : V ↦ G.degree v ≠ 2)) ⊆ leaves G ∪ H3 := by
      intro v hv
      have hne2 := (Finset.mem_filter.mp hv).2
      have hpos := hdeg_pos v
      rw [Finset.mem_union, mem_leaves_iff, Finset.mem_filter]
      by_cases h1 : G.degree v = 1
      · exact Or.inl h1
      · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
    have heq : Fintype.card (DegNeTwoVert G) =
        (Finset.univ.filter (fun v : V ↦ G.degree v ≠ 2)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.prop⟩⟩,
         fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.prop).2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hhalf_le : Fintype.card (DegNeTwoVert G) / 2 ≤ Fintype.card V - G.diam := by omega
  have h1 := (lem_pureT2 hT).2
  have h2 := card_ePure_le_fib_half (isTree_degTwoReduced hT)
  exact h1.trans (h2.trans (Nat.fib_mono hhalf_le))

/-- Independent subsets of `Fin m` (no two consecutive indices). -/
private def indepPathSubsets (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun S : Finset (Fin m) ↦
    ∀ i : Fin m, i ∈ S → ∀ h : i.val + 1 < m, ⟨i.val + 1, h⟩ ∉ S)

private theorem card_indepPathSubsets (m : ℕ) :
    (indepPathSubsets m).card = Nat.fib (m + 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      let last : Fin (m + 2) := ⟨m + 1, by omega⟩
      let prev : Fin (m + 2) := ⟨m, by omega⟩
      let S0 := (indepPathSubsets (m + 2)).filter (fun S ↦ last ∉ S)
      let S1 := (indepPathSubsets (m + 2)).filter (fun S ↦ last ∈ S)
      have hsplit : (indepPathSubsets (m + 2)).card = S0.card + S1.card := by
        have := Finset.card_filter_add_card_filter_not (s := indepPathSubsets (m + 2))
          (p := fun S ↦ last ∈ S)
        dsimp only [S0, S1]; omega
      let emb1 : Fin (m + 1) ↪ Fin (m + 2) :=
        ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      let emb0 : Fin m ↪ Fin (m + 2) :=
        ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hemb1_val : ∀ a : Fin (m + 1), (emb1 a).val = a.val := fun _ ↦ rfl
      have hemb0_val : ∀ a : Fin m, (emb0 a).val = a.val := fun _ ↦ rfl
      have hS0 : S0.card = (indepPathSubsets (m + 1)).card := by
        symm
        refine Finset.card_bij (fun S _ ↦ S.map emb1) ?_ ?_ ?_
        · intro S hS
          have hS' := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hi hlt hm
            rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp hm with ⟨b, hb, hbeq⟩
            have hbv : b.val = a.val + 1 := by
              have hval := congrArg Fin.val hbeq
              dsimp only at hval
              rw [hemb1_val, hemb1_val] at hval; omega
            have halt : a.val + 1 < m + 1 := by omega
            have hbeq' : b = ⟨a.val + 1, halt⟩ := Fin.ext hbv
            exact hS' a ha halt (hbeq' ▸ hb)
          · intro hm
            rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
            have hval := congrArg Fin.val ha
            rw [hemb1_val] at hval; dsimp [last] at hval; omega
        · intro _ _ _ _ h; exact Finset.map_injective emb1 h
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSind, hnot⟩
          have hSind' := (Finset.mem_filter.mp hSind).2
          let S' : Finset (Fin (m + 1)) := Finset.univ.filter (fun a ↦ emb1 a ∈ S)
          refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro a ha hlt hm
            exact hSind' (emb1 a) (Finset.mem_filter.mp ha).2 (by rw [hemb1_val]; omega)
              (Finset.mem_filter.mp hm).2
          · ext x; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx
              have hne : x.val ≠ m + 1 := fun h ↦ hnot ((Fin.ext h : x = last) ▸ hx)
              exact ⟨⟨x.val, by omega⟩, by convert hx, Fin.ext rfl⟩
      have hS1 : S1.card = (indepPathSubsets m).card := by
        symm
        refine Finset.card_bij (fun S _ ↦ insert last (S.map emb0)) ?_ ?_ ?_
        · intro S hS
          have hS' := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_insert_self _ _⟩
          intro i hi hlt hm
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · dsimp [last] at hlt; omega
          · rcases Finset.mem_map.mp hi' with ⟨a, ha, rfl⟩
            rcases Finset.mem_insert.mp hm with heq | hm'
            · have hval := congrArg Fin.val heq
              dsimp only [last] at hval; rw [hemb0_val] at hval; omega
            · rcases Finset.mem_map.mp hm' with ⟨b, hb, hbeq⟩
              have hbv : b.val = a.val + 1 := by
                have hval := congrArg Fin.val hbeq
                dsimp only at hval
                rw [hemb0_val, hemb0_val] at hval; omega
              have halt : a.val + 1 < m := by omega
              have hbeq' : b = ⟨a.val + 1, halt⟩ := Fin.ext hbv
              exact hS' a ha halt (hbeq' ▸ hb)
        · intro S₁ _ S₂ _ h
          have hnot1 : last ∉ S₁.map emb0 := fun hm ↦ by
            rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
            have hval := congrArg Fin.val ha
            rw [hemb0_val] at hval; dsimp [last] at hval; omega
          have hnot2 : last ∉ S₂.map emb0 := fun hm ↦ by
            rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
            have hval := congrArg Fin.val ha
            rw [hemb0_val] at hval; dsimp [last] at hval; omega
          have hmap : S₁.map emb0 = S₂.map emb0 := by
            have := congrArg (fun T ↦ T.erase last) h
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
          exact Finset.map_injective emb0 hmap
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSind, hlast⟩
          have hSind' := (Finset.mem_filter.mp hSind).2
          have hnot_prev : prev ∉ S := fun hm ↦ hSind' prev hm (by dsimp [prev]; omega) hlast
          let S' : Finset (Fin m) := Finset.univ.filter (fun a ↦ emb0 a ∈ S)
          refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro a ha hlt hm
            exact hSind' (emb0 a) (Finset.mem_filter.mp ha).2 (by rw [hemb0_val]; omega)
              (Finset.mem_filter.mp hm).2
          · ext x
            simp only [Finset.mem_insert, Finset.mem_map, S', Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨a, ha, rfl⟩)
              · exact hlast
              · exact ha
            · intro hx
              by_cases hx1 : x = last
              · exact Or.inl hx1
              · right
                have hne1 : x.val ≠ m + 1 := fun h ↦ hx1 (Fin.ext h)
                have hne2 : x.val ≠ m := fun h ↦ hnot_prev ((Fin.ext h : x = prev) ▸ hx)
                exact ⟨⟨x.val, by omega⟩, by convert hx, Fin.ext rfl⟩
      have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := by
        simpa [add_assoc] using (Nat.fib_add_two (n := m + 2))
      rw [hsplit, hS0, hS1, ih (m + 1) (by omega), ih m (by omega)]
      omega

/-- `combTree n D` is a tree whenever `1 ≤ D` and `D + 1 ≤ n ≤ 2 * D`. -/
theorem isTree_combTree {n D : ℕ} (hD : 1 ≤ D) (hDn : D + 1 ≤ n) (hn2D : n ≤ 2 * D) :
    (combTree n D).IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hback : ∀ k : ℕ, (hk : k ≤ D) →
        (combTree n D).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; exact Reachable.rfl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (Adj.reachable ?_)
        exact Or.inl ⟨rfl, hk⟩
    have h0 : ∀ x : Fin n, (combTree n D).Reachable ⟨0, by omega⟩ x := fun x ↦ by
      by_cases hx : x.val ≤ D
      · exact hback x.val hx
      · have hle : x.val - D ≤ D := by omega
        refine (hback (x.val - D) hle).trans (Adj.reachable ?_)
        exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by dsimp only; omega⟩))
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardE : Fintype.card (combTree n D).edgeSet = (combTree n D).edgeFinset.card := by
      convert Fintype.card_coe (combTree n D).edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE]
    let parentEdge : Fin (n - 1) → Sym2 (Fin n) := fun i ↦
      if hi : i.val < D then s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      else s(⟨i.val + 1 - D, by omega⟩, ⟨i.val + 1, by omega⟩)
    have hcard_eq : (combTree n D).edgeFinset.card = n - 1 := by
      rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun i _ ↦ parentEdge i) ?_ ?_ ?_
      · intro i _
        rw [SimpleGraph.mem_edgeFinset]
        dsimp only [parentEdge]
        split_ifs with hi
        · exact Or.inl ⟨rfl, by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl, by dsimp only; omega⟩))
      · intro i₁ _ i₂ _ heq
        dsimp only [parentEdge] at heq
        split_ifs at heq with h1 h2 <;>
        · rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
            dsimp only at v1 v2
            apply Fin.ext; omega
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          change (combTree n D).Adj u v at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hlt : u.val < D := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hlt : v.val < D := by omega
            simp only [hlt, ↓reduceDIte]
            rw [Sym2.eq_swap]; congr 1; apply Fin.ext; dsimp only; omega
          · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hge : ¬(v.val - 1 < D) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hge : ¬(u.val - 1 < D) := by omega
            simp only [hge, ↓reduceDIte]
            rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
    omega

/-- Diameter of `combTree n D` equals `D` whenever `1 ≤ D` and `D + 1 ≤ n ≤ 2 * D`. -/
theorem diam_combTree {n D : ℕ} (hD : 1 ≤ D) (hDn : D + 1 ≤ n) (hn2D : n ≤ 2 * D) :
    (combTree n D).diam = D := by
  have hT := isTree_combTree hD hDn hn2D
  -- Exact path of length k along backbone from 0 to k ≤ D
  have hpath_back : ∀ k : ℕ, (hk : k ≤ D) →
      ∃ p : (combTree n D).Walk ⟨0, by omega⟩ ⟨k, by omega⟩,
        p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z.val ≤ k := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp, hlen, hsup⟩ := ih (by omega)
      have hadj : (combTree n D).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := Or.inl ⟨rfl, hk⟩
      have hnot : (⟨k + 1, by omega⟩ : Fin n) ∉ p.support := fun hm ↦ by
        have := hsup _ hm; dsimp only at this; omega
      let q := p.append (Walk.cons hadj Walk.nil)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        have hsup_q : q.support = p.support ++ [⟨k + 1, by omega⟩] := by
          simp [q, Walk.support_append]
        rw [hsup_q, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        intro heq; exact hnot (heq ▸ hx)
      refine ⟨q, hq_path, by simp [q, hlen], fun z hz ↦ ?_⟩
      have hsup_q : q.support = p.support ++ [⟨k + 1, by omega⟩] := by
        simp [q, Walk.support_append]
      rw [hsup_q, List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl
      · have := hsup z h1; omega
      · dsimp only; omega
  have hdist_0D : (combTree n D).dist ⟨0, by omega⟩ ⟨D, by omega⟩ = D := by
    obtain ⟨p, hp, hlen, _⟩ := hpath_back D le_rfl
    obtain ⟨q, hq, hqlen⟩ := (hT.connected ⟨0, by omega⟩ ⟨D, by omega⟩).exists_path_of_dist
    have heq := (hT.existsUnique_path ⟨0, by omega⟩ ⟨D, by omega⟩).unique hp hq
    rw [← hqlen, ← heq, hlen]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle_diam : D ≤ (combTree n D).diam := by
    calc D = (combTree n D).dist ⟨0, by omega⟩ ⟨D, by omega⟩ := hdist_0D.symm
      _ ≤ (combTree n D).diam :=
        SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
  -- Distance between backbone vertices i, j ≤ D is ≤ |i - j|
  have hdist_back : ∀ i j : ℕ, (hi : i ≤ D) → (hj : j ≤ D) →
      (combTree n D).dist ⟨i, by omega⟩ ⟨j, by omega⟩ ≤ max i j - min i j := by
    suffices ∀ a d : ℕ, (had : a + d ≤ D) →
        (combTree n D).dist ⟨a, by omega⟩ ⟨a + d, by omega⟩ ≤ d by
      intro i j hi hj
      rcases le_total i j with hij | hji
      · have h := this i (j - i) (by omega)
        have heq : (⟨i + (j - i), by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at h
        rw [max_eq_right hij, min_eq_left hij]
        exact h
      · have h := this j (i - j) (by omega)
        have heq : (⟨j + (i - j), by omega⟩ : Fin n) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, SimpleGraph.dist_comm] at h
        rw [max_eq_left hji, min_eq_right hji]
        exact h
    intro a d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro had
      have h1 := ih (by omega)
      have h2 : (combTree n D).dist ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
      have htri := hT.connected.dist_triangle (u := ⟨a, by omega⟩) (v := ⟨a + d, by omega⟩)
        (w := ⟨a + (d + 1), by omega⟩)
      omega
  have hdiam_le : (combTree n D).diam ≤ D := by
    obtain ⟨u, v, huv⟩ := (combTree n D).exists_dist_eq_diam
    rw [← huv]
    let pu : ℕ := if u.val ≤ D then u.val else u.val - D
    let pv : ℕ := if v.val ≤ D then v.val else v.val - D
    have hpu_le : pu ≤ D := by dsimp [pu]; split_ifs <;> omega
    have hpv_le : pv ≤ D := by dsimp [pv]; split_ifs <;> omega
    have hdu : (combTree n D).dist u ⟨pu, by omega⟩ ≤ if u.val ≤ D then 0 else 1 := by
      dsimp only [pu]; split_ifs with hu
      · simp
      · have hadj : (combTree n D).Adj u ⟨u.val - D, by omega⟩ :=
          Or.inr (Or.inr (Or.inr ⟨by omega, rfl, by dsimp only; omega⟩))
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    have hdv : (combTree n D).dist ⟨pv, by omega⟩ v ≤ if v.val ≤ D then 0 else 1 := by
      dsimp only [pv]; split_ifs with hv
      · simp
      · have hadj : (combTree n D).Adj ⟨v.val - D, by omega⟩ v :=
          Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by dsimp only; omega⟩))
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    have hmid := hdist_back pu pv hpu_le hpv_le
    have htri1 := hT.connected.dist_triangle (u := u) (v := ⟨pu, by omega⟩) (w := ⟨pv, by omega⟩)
    have htri2 := hT.connected.dist_triangle (u := u) (v := ⟨pv, by omega⟩) (w := v)
    dsimp only [pu, pv] at hdu hdv hmid htri1 htri2 ⊢
    by_cases hu : u.val ≤ D <;> by_cases hv : v.val ≤ D <;>
    · simp only [hu, hv, ↓reduceIte] at hdu hdv hmid htri1 htri2
      omega
  omega

/-- Exact count of $|E_{pure}(\mathrm{combTree}\ n\ D)| = \mathbb{F}_{n - D}$ and sharpness of
**Lemma `lem:pureDiam`** (`main.tex:1254-1265`) for all $1 \le D$ and $D + 1 \le n \le 2 D$. -/
theorem lem_pureDiam_sharp {n D : ℕ} (hD : 1 ≤ D) (hDn : D + 1 ≤ n) (hn2D : n ≤ 2 * D) :
    (combTree n D).IsTree ∧
    (combTree n D).diam = D ∧
    (ePure (combTree n D)).card = Nat.fib (n - D) := by
  classical
  have hT := isTree_combTree hD hDn hn2D
  have hdiam := diam_combTree hD hDn hn2D
  refine ⟨hT, hdiam, ?_⟩
  let G := combTree n D
  -- Exact degree of every vertex in combTree n D
  have hdeg : ∀ u : Fin n, G.degree u =
      if 1 ≤ u.val ∧ u.val + D < n then 3
      else if 1 ≤ u.val ∧ u.val < D then 2
      else 1 := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with h3 h2
    · have hnf : G.neighborFinset u =
          {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩, ⟨u.val + D, by omega⟩} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
          · right; left; apply Fin.ext; dsimp only; omega
          · left; apply Fin.ext; dsimp only; omega
          · right; right; apply Fin.ext; dsimp only; omega
          · omega
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl ⟨by dsimp only; omega, by omega⟩)
          · exact Or.inl ⟨rfl, by dsimp only; omega⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by omega⟩))
      rw [hnf,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    · have hnf : G.neighborFinset u = {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
          · right; apply Fin.ext; dsimp only; omega
          · left; apply Fin.ext; dsimp only; omega
          · omega
          · omega
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl ⟨by dsimp only; omega, by omega⟩)
          · exact Or.inl ⟨rfl, by dsimp only; omega⟩
      rw [hnf, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    · by_cases hu0 : u.val = 0
      · have hnf : G.neighborFinset u = {⟨1, by omega⟩} := by
          ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, _, _⟩
            · apply Fin.ext; dsimp only; omega
            · omega
            · omega
            · omega
          · rintro rfl; exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
        rw [hnf, Finset.card_singleton]
      · by_cases huD : u.val = D
        · have hnf : G.neighborFinset u = {⟨D - 1, by omega⟩} := by
            ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, _, _⟩
              · omega
              · apply Fin.ext; dsimp only; omega
              · omega
              · omega
            · rintro rfl; exact Or.inr (Or.inl ⟨by dsimp only; omega, by omega⟩)
          rw [hnf, Finset.card_singleton]
        · have hnf : G.neighborFinset u = {⟨u.val - D, by omega⟩} := by
            ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
              · omega
              · omega
              · omega
              · apply Fin.ext; dsimp only; omega
            · rintro rfl; exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, by dsimp only; omega⟩))
          rw [hnf, Finset.card_singleton]
  have hdeg_pos : ∀ u : Fin n, 1 ≤ G.degree u := fun u ↦ by
    rw [hdeg u]; split_ifs <;> omega
  -- Case n - D = 1: E^3 = ∅, so ePure = {∅} has card 1 = F_1
  by_cases h1 : n - D ≤ 1
  · have hEq : ePure G = {∅} := by
      ext F; simp only [mem_ePure_iff, isPLegal_iff, Finset.mem_singleton]
      constructor
      · intro hF
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he3 := mem_highDegEdges_iff.mp (subset_highDegEdges_three_of_mem_ePure
          (mem_ePure_iff.mpr (isPLegal_iff.mpr hF)) he)
        induction e using Sym2.ind with
        | _ a b =>
          have := he3.2 a (Sym2.mem_mk_left a b)
          rw [hdeg a] at this; split_ifs at this <;> omega
      · rintro rfl
        exact ⟨Finset.empty_subset _, fun u ↦ by
          simp only [edgeDeg_empty, mul_zero]; exact hdeg_pos u⟩
    rw [hEq, Finset.card_singleton]
    have : n - D = 1 := by omega
    rw [this]; decide
  -- Case n - D ≥ 2: bijection with indepPathSubsets (n - D - 2)
  let m := n - D - 2
  have hm_eq : m + 2 = n - D := by omega
  rw [← hm_eq, ← card_indepPathSubsets m]
  let mkEdge : Fin m → Sym2 (Fin n) := fun i ↦
    s(⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩)
  have hmk_inj : Function.Injective mkEdge := fun i j heq ↦ by
    dsimp only [mkEdge] at heq
    rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨e1, e2⟩
    · have := congrArg Fin.val e1; dsimp only at this; apply Fin.ext; omega
    · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
      dsimp only at v1 v2; apply Fin.ext; omega
  let embEdge : Fin m ↪ Sym2 (Fin n) := ⟨mkEdge, hmk_inj⟩
  symm
  refine Finset.card_bij (fun S _ ↦ S.map embEdge) ?_ ?_ ?_
  · intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    rw [mem_ePure_iff, isPLegal_iff]
    refine ⟨fun e he ↦ ?_, fun u ↦ ?_⟩
    · rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact Or.inl ⟨rfl, by dsimp only; omega⟩
    · by_cases hu3 : 1 ≤ u.val ∧ u.val + D < n
      · have hdu : G.degree u = 3 := by rw [hdeg u]; simp [hu3]
        rw [hdu]
        have hle1 : edgeDeg (S.map embEdge) u ≤ 1 := by
          rw [edgeDeg_eq_card_filter, Finset.card_le_one]
          intro e₁ he₁ e₂ he₂
          rcases Finset.mem_filter.mp he₁ with ⟨he1_map, hu1⟩
          rcases Finset.mem_filter.mp he₂ with ⟨he2_map, hu2⟩
          rcases Finset.mem_map.mp he1_map with ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp he2_map with ⟨j, hj, rfl⟩
          change u ∈ s(⟨i.val + 1, _⟩, ⟨i.val + 2, _⟩) at hu1
          change u ∈ s(⟨j.val + 1, _⟩, ⟨j.val + 2, _⟩) at hu2
          rw [Sym2.mem_iff] at hu1 hu2
          rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            have : i = j := Fin.ext (by omega)
            rw [this]
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            have hjlt : j.val + 1 < m := by omega
            have heqi : i = ⟨j.val + 1, hjlt⟩ := Fin.ext (by dsimp only; omega)
            exact False.elim (hS' j hj hjlt (heqi ▸ hi))
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            have hilt : i.val + 1 < m := by omega
            have heqj : j = ⟨i.val + 1, hilt⟩ := Fin.ext (by dsimp only; omega)
            exact False.elim (hS' i hi hilt (heqj ▸ hj))
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            have : i = j := Fin.ext (by omega)
            rw [this]
        omega
      · have hzero : edgeDeg (S.map embEdge) u = 0 := by
          rw [edgeDeg_eq_zero_iff]; intro e he hum
          rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
          change u ∈ s(⟨i.val + 1, _⟩, ⟨i.val + 2, _⟩) at hum
          rw [Sym2.mem_iff] at hum
          rcases hum with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
        change 2 * edgeDeg (S.map embEdge) u < G.degree u
        rw [hzero]; have := hdeg_pos u; omega
  · intro _ _ _ _ h; exact Finset.map_injective embEdge h
  · intro F hF
    have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
    rw [mem_ePure_iff, isPLegal_iff] at hF
    let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ embEdge i ∈ F)
    have hmap : S.map embEdge = F := by
      ext e; simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro he
        have he3 := mem_highDegEdges_iff.mp (hsub3 he)
        have hadj := SimpleGraph.mem_edgeFinset.mp he3.1
        induction e using Sym2.ind with
        | _ a b =>
          have ha3 : 3 ≤ G.degree a := he3.2 a (Sym2.mem_mk_left a b)
          have hb3 : 3 ≤ G.degree b := he3.2 b (Sym2.mem_mk_right a b)
          rw [hdeg a] at ha3; rw [hdeg b] at hb3
          have ha_bd : 1 ≤ a.val ∧ a.val + D < n := by split_ifs at ha3 <;> omega
          have hb_bd : 1 ≤ b.val ∧ b.val + D < n := by split_ifs at hb3 <;> omega
          change G.Adj a b at hadj
          rcases hadj with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩
          · have heq_e : embEdge ⟨a.val - 1, by omega⟩ = s(a, b) := by
              change s(⟨a.val - 1 + 1, _⟩, ⟨a.val - 1 + 2, _⟩) = s(a, b)
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            exact ⟨⟨a.val - 1, by omega⟩, heq_e.symm ▸ he, heq_e⟩
          · have heq_e : embEdge ⟨b.val - 1, by omega⟩ = s(a, b) := by
              rw [Sym2.eq_swap]
              change s(⟨b.val - 1 + 1, _⟩, ⟨b.val - 1 + 2, _⟩) = s(b, a)
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            exact ⟨⟨b.val - 1, by omega⟩, heq_e.symm ▸ he, heq_e⟩
          · omega
          · omega
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
    intro i hi hlt hm
    have hiF : embEdge i ∈ F := (Finset.mem_filter.mp hi).2
    have hmF : embEdge ⟨i.val + 1, hlt⟩ ∈ F := (Finset.mem_filter.mp hm).2
    let v : Fin n := ⟨i.val + 2, by omega⟩
    have hv3 : G.degree v = 3 := by rw [hdeg v]; dsimp only [v]; split_ifs <;> omega
    have hne : embEdge i ≠ embEdge ⟨i.val + 1, hlt⟩ := fun h ↦ by
      have := hmk_inj h; have := congrArg Fin.val this; dsimp only at this; omega
    have hsub : ({embEdge i, embEdge ⟨i.val + 1, hlt⟩} : Finset (Sym2 (Fin n))) ⊆
        F.filter (v ∈ ·) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hiF, Sym2.mem_mk_right _ _⟩
      · refine ⟨hmF, ?_⟩
        change v ∈ s(⟨i.val + 1 + 1, _⟩, ⟨i.val + 1 + 2, _⟩)
        exact Sym2.mem_iff.mpr (Or.inl rfl)
    have h2 : 2 ≤ edgeDeg F v := by
      rw [edgeDeg_eq_card_filter]
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have hlt_v : 2 * edgeDeg F v < G.degree v := hF.2 v
    omega

/-- Sharpness of **Theorem 3** (`theo:3`) for even trees $H_{2 D} = \mathrm{combTree}(2 D, D)$
(`main.tex:1097-1101`, Fig. `fig:kamm`): $|E_{pure}(H_{2 D})| = \mathbb{F}_D$ and
$|\mathcal{P}_{\mathcal{M}}(H_{2 D})| = 2 \mathbb{F}_D$. -/
theorem card_pureTwoCycles_combTree_even {D : ℕ} (hD : 1 ≤ D) (r : Rule) :
    (combTree (2 * D) D).IsTree ∧
    (combTree (2 * D) D).diam = D ∧
    (ePure (combTree (2 * D) D)).card = Nat.fib D ∧
    (pureTwoCycles (combTree (2 * D) D) r).card = 2 * Nat.fib D := by
  obtain ⟨hT, hdiam, hcard⟩ := lem_pureDiam_sharp (n := 2 * D) (D := D) hD (by omega) le_rfl
  have hsub : 2 * D - D = D := by omega
  rw [hsub] at hcard
  refine ⟨hT, hdiam, hcard, ?_⟩
  rw [card_pureTwoCycles_eq_two_mul_card_ePure hT r, hcard]

/-! ### Part 2: Unlabeled Lemma (`main.tex:1281-1286`) for Large Maximum Degree -/

/-- **Unlabeled Lemma** (`main.tex:1281-1286`, upper bound): For every finite tree $T$ with $n$
nodes and maximum degree $\Delta$,
$|E_{pure}(T)| \le 2^{\lfloor (n - \Delta - 1) / 2 \rfloor}$.
(Sharpness for $n < 2 \Delta + 1$ is proved in `lem_pure_large_maxDegree_sharp`.) -/
theorem lem_pure_large_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (ePure G).card ≤ 2 ^ ((Fintype.card V - G.maxDegree - 1) / 2) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  let H3 : Finset V := Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v)
  by_cases hH3_empty : H3.card = 0
  · have he3_empty : highDegEdges G 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he3 := mem_highDegEdges_iff.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have ha3 := he3.2 a (Sym2.mem_mk_left a b)
        have hpos : 0 < H3.card := Finset.card_pos.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩⟩
        omega
    have hle1 : (ePure G).card ≤ 1 := by
      have := card_ePure_le_two_pow_highDegEdges G
      rw [he3_empty, Finset.card_empty] at this
      simpa using this
    exact hle1.trans (Nat.one_le_two_pow)
  · obtain ⟨v₀, hv₀_deg⟩ := G.exists_maximal_degree_vertex
    have hΔ3 : 3 ≤ G.maxDegree := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < H3.card)
      have hu3 := (Finset.mem_filter.mp hu).2
      have hle := G.degree_le_maxDegree u
      omega
    have hv₀_mem : v₀ ∈ H3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hn2 : 2 ≤ Fintype.card V := by have := G.degree_lt_card_verts v₀; omega
    -- Bound |E^3(G)| ≤ |H3| - 1 by mapping each edge in E^3(G) to its endpoint farther from v₀
    have he3_le : (highDegEdges G 3).card ≤ H3.card - 1 := by
      have hcard_er : (H3.erase v₀).card = H3.card - 1 := by
        rw [Finset.card_erase_of_mem hv₀_mem]
      rw [← hcard_er]
      let farEnd : Sym2 V → V := fun e ↦
        if h : e ∈ G.edgeFinset then
          let a := e.out.1
          let b := e.out.2
          if G.dist v₀ a < G.dist v₀ b then b else a
        else v₀
      refine Finset.card_le_card_of_injOn farEnd ?_ ?_
      · intro e he
        rw [Finset.mem_coe] at he ⊢
        have he3 := mem_highDegEdges_iff.mp he
        have heE := he3.1
        have hout := Sym2.mk_fst_out_snd_out e
        have hadj : G.Adj e.out.1 e.out.2 := by
          have := SimpleGraph.mem_edgeFinset.mp heE
          rwa [← hout] at this
        have hmem1 : e.out.1 ∈ e := Sym2.out_fst_mem e
        have hmem2 : e.out.2 ∈ e := Sym2.out_snd_mem e
        have hd1 : 3 ≤ G.degree e.out.1 := he3.2 _ hmem1
        have hd2 : 3 ≤ G.degree e.out.2 := he3.2 _ hmem2
        dsimp only [farEnd]
        simp only [heE, ↓reduceDIte]
        rcases hT.dist_eq_dist_add_one_of_adj v₀ hadj with hlt | hgt
        · have hcond : ¬G.dist v₀ e.out.1 < G.dist v₀ e.out.2 := by omega
          simp only [hcond, ↓reduceIte]
          have hne : e.out.1 ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hlt; omega
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩⟩
        · have hcond : G.dist v₀ e.out.1 < G.dist v₀ e.out.2 := by omega
          simp only [hcond, ↓reduceIte]
          have hne : e.out.2 ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hgt; omega
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩
      · intro e₁ h1 e₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        have h1E := (mem_highDegEdges_iff.mp h1).1
        have h2E := (mem_highDegEdges_iff.mp h2).1
        -- Every tree edge s(x, y) with dist(v₀, y) = dist(v₀, x) + 1 has x = parent(y)
        have hrec : ∀ (e : Sym2 V) (hE : e ∈ G.edgeFinset),
            let w := farEnd e
            w ≠ v₀ ∧ ∃ p, G.Adj w p ∧ G.dist v₀ p + 1 = G.dist v₀ w ∧ e = s(w, p) := by
          intro e hE
          have hout := Sym2.mk_fst_out_snd_out e
          have hadj : G.Adj e.out.1 e.out.2 := by
            have := SimpleGraph.mem_edgeFinset.mp hE; rwa [← hout] at this
          dsimp only [farEnd]
          simp only [hE, ↓reduceDIte]
          rcases hT.dist_eq_dist_add_one_of_adj v₀ hadj with hlt | hgt
          · have hcond : ¬G.dist v₀ e.out.1 < G.dist v₀ e.out.2 := by omega
            simp only [hcond, ↓reduceIte]
            refine ⟨fun h ↦ by rw [h, SimpleGraph.dist_self] at hlt; omega,
              e.out.2, hadj, hlt.symm, hout.symm⟩
          · have hcond : G.dist v₀ e.out.1 < G.dist v₀ e.out.2 := by omega
            simp only [hcond, ↓reduceIte]
            refine ⟨fun h ↦ by rw [h, SimpleGraph.dist_self] at hgt; omega,
              e.out.1, hadj.symm, hgt.symm, by rw [Sym2.eq_swap]; exact hout.symm⟩
        obtain ⟨hw1, p1, hp1_adj, hp1_dist, he1_eq⟩ := hrec e₁ h1E
        obtain ⟨_, p2, hp2_adj, hp2_dist, he2_eq⟩ := hrec e₂ h2E
        rw [← heq] at hp2_adj hp2_dist he2_eq
        obtain ⟨p, _, hp_uniq⟩ := exists_unique_parent_of_ne_root hT v₀ (farEnd e₁) hw1
        have hp_eq : p1 = p2 :=
          (hp_uniq p1 ⟨hp1_adj, hp1_dist⟩).trans (hp_uniq p2 ⟨hp2_adj, hp2_dist⟩).symm
        rw [he1_eq, he2_eq, hp_eq]
    -- Handshaking gives l ≥ Δ + (|H3| - 1), and l + |H3| ≤ n ⇒ |H3| - 1 ≤ (n - Δ - 1) / 2
    have hlf := card_leaves_eq_two_add_sum_deg hT hn2
    have hsum_ge : G.maxDegree - 2 + (H3.card - 1) ≤ ∑ v ∈ H3, (G.degree v - 2) := by
      have h2 := Finset.add_sum_erase H3 (fun v : V ↦ G.degree v - 2) hv₀_mem
      have h3 : (H3.erase v₀).card ≤ ∑ v ∈ H3.erase v₀, (G.degree v - 2) := by
        calc (H3.erase v₀).card = ∑ _v ∈ H3.erase v₀, 1 := by simp
          _ ≤ ∑ v ∈ H3.erase v₀, (G.degree v - 2) :=
            Finset.sum_le_sum fun v hv ↦ by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2; omega
      rw [Finset.card_erase_of_mem hv₀_mem] at h3
      omega
    have hdisj : Disjoint (leaves G) H3 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := mem_leaves_iff.mp h1; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_le_n : (leaves G).card + H3.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hexp : (highDegEdges G 3).card ≤ (Fintype.card V - G.maxDegree - 1) / 2 := by
      dsimp only [H3] at hsum_ge hcard_le_n he3_le
      omega
    exact (card_ePure_le_two_pow_highDegEdges G).trans (Nat.pow_le_pow_right (by omega) hexp)

/-- Extremal tree family realizing the sharp bound of the unlabeled Lemma (`main.tex:1281-1293`)
for $1 \le \Delta$ and $\Delta + 1 \le n < 2 \Delta + 1$: center `0` has $\Delta$ neighbors
`1, ..., Δ`, the first $k = \lfloor (n - \Delta - 1) / 2 \rfloor$ of which each receive two leaves,
and (if $n - \Delta - 1$ is odd) vertex $1 + k$ receives one extra leaf `n - 1`. -/
@[expose]
def pureStarGraph (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    let k := (n - Δ - 1) / 2
    let r := (n - Δ - 1) % 2
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ Δ) ∨
    (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ Δ) ∨
    (∃ j < k, u.val = 1 + j ∧ (v.val = Δ + 1 + 2 * j ∨ v.val = Δ + 2 + 2 * j) ∧ 1 ≤ Δ) ∨
    (∃ j < k, v.val = 1 + j ∧ (u.val = Δ + 1 + 2 * j ∨ u.val = Δ + 2 + 2 * j) ∧ 1 ≤ Δ) ∨
    (r = 1 ∧ 1 ≤ Δ ∧ ((u.val = 1 + k ∧ v.val = Δ + 1 + 2 * k) ∨
              (v.val = 1 + k ∧ u.val = Δ + 1 + 2 * k)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | ⟨hr, hΔ, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, hΔ, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, hΔ, Or.inl h⟩)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨j, _, h1, h2 | h2, hΔ⟩ |
      ⟨j, _, h1, h2 | h2, hΔ⟩ | ⟨hr, hΔ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

instance instDecidableRelPureStarGraphAdj (n Δ : ℕ) : DecidableRel (pureStarGraph n Δ).Adj :=
  fun u v ↦ by
    dsimp only [pureStarGraph]
    infer_instance

/-- Sharpness of the unlabeled Lemma (`main.tex:1281-1293`): for all $1 \le \Delta$ and
$\Delta + 1 \le n < 2 \Delta + 1$, `pureStarGraph n Δ` is a tree on `Fin n` with maximum degree
$\Delta$ and $|E_{pure}(\mathrm{pureStarGraph}\ n\ \Delta)| =
2^{\lfloor (n - \Delta - 1) / 2 \rfloor}$. -/
theorem lem_pure_large_maxDegree_sharp {n Δ : ℕ} (hΔ : 1 ≤ Δ) (hlo : Δ + 1 ≤ n)
    (hhi : n < 2 * Δ + 1) :
    (pureStarGraph n Δ).IsTree ∧
    (pureStarGraph n Δ).maxDegree = Δ ∧
    (ePure (pureStarGraph n Δ)).card = 2 ^ ((n - Δ - 1) / 2) := by
  classical
  let G := pureStarGraph n Δ
  let k := (n - Δ - 1) / 2
  let r := (n - Δ - 1) % 2
  have hkr : 2 * k + r = n - Δ - 1 := by dsimp [k, r]; omega
  have hr_le : r ≤ 1 := by dsimp [r]; omega
  have h2k_lt : 2 * k < Δ := by omega
  have hkr_le : k + r ≤ Δ := by omega
  have hT : G.IsTree := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · have h0 : ∀ x : Fin n, G.Reachable ⟨0, by omega⟩ x := fun x ↦ by
        by_cases hx0 : x.val = 0
        · have : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [this]
        · by_cases hxΔ : x.val ≤ Δ
          · exact Adj.reachable (Or.inl ⟨rfl, by omega, hxΔ⟩)
          · by_cases hxk : x.val < Δ + 1 + 2 * k
            · let j := (x.val - (Δ + 1)) / 2
              have hj : j < k := by dsimp [j]; omega
              have h1 : G.Adj ⟨0, by omega⟩ ⟨1 + j, by omega⟩ :=
                Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
              have h2 : G.Adj ⟨1 + j, by omega⟩ x :=
                Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, by dsimp [j]; omega, hΔ⟩))
              exact h1.reachable.trans h2.reachable
            · have hr1 : r = 1 := by omega
              have hxe : x.val = Δ + 1 + 2 * k := by omega
              have h1 : G.Adj ⟨0, by omega⟩ ⟨1 + k, by omega⟩ :=
                Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
              have h2 : G.Adj ⟨1 + k, by omega⟩ x :=
                Or.inr (Or.inr (Or.inr (Or.inr ⟨hr1, hΔ, Or.inl ⟨rfl, hxe⟩⟩)))
              exact h1.reachable.trans h2.reachable
      exact (h0 u).symm.trans (h0 v)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := by
        convert Fintype.card_coe G.edgeFinset using 1
        refine Fintype.card_congr
          ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
           fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcardE]
      let parentEdge : Fin (n - 1) → Sym2 (Fin n) := fun i ↦
        if hi : i.val < Δ then s(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩)
        else if hi2 : i.val < Δ + 2 * k then
          s(⟨1 + (i.val - Δ) / 2, by omega⟩, ⟨i.val + 1, by omega⟩)
        else s(⟨1 + k, by omega⟩, ⟨i.val + 1, by omega⟩)
      have hcard_eq : G.edgeFinset.card = n - 1 := by
        rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun i _ ↦ parentEdge i) ?_ ?_ ?_
        · intro i _
          rw [SimpleGraph.mem_edgeFinset]
          dsimp only [parentEdge]
          split_ifs with h1 h2
          · exact Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
          · refine Or.inr (Or.inr (Or.inl ⟨(i.val - Δ) / 2, by omega, rfl, ?_, hΔ⟩))
            dsimp only; omega
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hΔ, Or.inl ⟨rfl, ?_⟩⟩)))
            dsimp only; omega
        · intro i₁ _ i₂ _ heq
          dsimp only [parentEdge] at heq
          split_ifs at heq with h1 h2 h3 h4 <;>
          · rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
              dsimp only at v1 v2; apply Fin.ext; omega
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            change G.Adj u v at he
            rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨j, hj, h1, h2 | h2, _⟩ |
              ⟨j, hj, h1, h2 | h2, _⟩ | ⟨hr1, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]; have hlt : v.val - 1 < Δ := by omega
              simp only [hlt, ↓reduceDIte]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]; have hlt : u.val - 1 < Δ := by omega
              simp only [hlt, ↓reduceDIte]; rw [Sym2.eq_swap]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(v.val - 1 < Δ) := by omega
              have h2' : v.val - 1 < Δ + 2 * k := by omega
              simp only [h1', h2', ↓reduceDIte]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(v.val - 1 < Δ) := by omega
              have h2' : v.val - 1 < Δ + 2 * k := by omega
              simp only [h1', h2', ↓reduceDIte]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(u.val - 1 < Δ) := by omega
              have h2' : u.val - 1 < Δ + 2 * k := by omega
              simp only [h1', h2', ↓reduceDIte]; rw [Sym2.eq_swap]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(u.val - 1 < Δ) := by omega
              have h2' : u.val - 1 < Δ + 2 * k := by omega
              simp only [h1', h2', ↓reduceDIte]; rw [Sym2.eq_swap]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(v.val - 1 < Δ) := by omega
              have h2' : ¬(v.val - 1 < Δ + 2 * k) := by omega
              simp only [h1', h2', ↓reduceDIte]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [parentEdge]
              have h1' : ¬(u.val - 1 < Δ) := by omega
              have h2' : ¬(u.val - 1 < Δ + 2 * k) := by omega
              simp only [h1', h2', ↓reduceDIte]; rw [Sym2.eq_swap]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      omega
  -- Exact degrees of all vertices
  have hdeg0 : G.degree ⟨0, by omega⟩ = Δ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset ⟨0, by omega⟩ =
        Finset.univ.filter (fun v : Fin n ↦ 1 ≤ v.val ∧ v.val ≤ Δ) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases h with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1 | h1, _⟩ |
          ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ <;> (dsimp only at *; omega)
      · intro ⟨h1, h2⟩; exact Or.inl ⟨rfl, h1, h2⟩
    rw [hnf]
    conv_rhs => rw [← Fintype.card_fin Δ, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨i.val + 1, by omega⟩) ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _ _ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
    · intro v hv; have := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hdeg_other : ∀ u : Fin n, u.val ≠ 0 → G.degree u =
      if 1 ≤ u.val ∧ u.val ≤ k then 3
      else if r = 1 ∧ u.val = 1 + k then 2
      else 1 := fun u hu0 ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with h3 h2
    · let j := u.val - 1
      have hj : j < k := by dsimp [j]; omega
      have hnf : G.neighborFinset u =
          {⟨0, by omega⟩, ⟨Δ + 1 + 2 * j, by omega⟩, ⟨Δ + 2 + 2 * j, by omega⟩} := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨j', _, h1, h2 | h2, _⟩ |
            ⟨_, _, _, h1 | h1, _⟩ | ⟨hr1, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩
          · omega
          · left; apply Fin.ext; exact h1
          · right; left; apply Fin.ext; dsimp [j]; omega
          · right; right; apply Fin.ext; dsimp [j]; omega
          · omega
          · omega
          · omega
          · omega
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨j, hj, by dsimp [j]; omega, Or.inl rfl, hΔ⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨j, hj, by dsimp [j]; omega, Or.inr rfl, hΔ⟩))
      rw [hnf,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    · have hnf : G.neighborFinset u = {⟨0, by omega⟩, ⟨Δ + 1 + 2 * k, by omega⟩} := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨j', hj', h1, _, _⟩ |
            ⟨_, _, _, h1 | h1, _⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · omega
          · left; apply Fin.ext; exact h1
          · omega
          · omega
          · omega
          · right; apply Fin.ext; exact h2
          · omega
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2.1, hΔ, Or.inl ⟨h2.2, rfl⟩⟩)))
      rw [hnf, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    · by_cases huΔ : u.val ≤ Δ
      · have hnf : G.neighborFinset u = {⟨0, by omega⟩} := by
          ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨j', hj', h1, _, _⟩ |
              ⟨_, _, _, h1 | h1, _⟩ | ⟨hr1, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩
            · omega
            · apply Fin.ext; exact h1
            · omega
            · omega
            · omega
            · omega
            · omega
          · rintro rfl; exact Or.inr (Or.inl ⟨rfl, by omega, huΔ⟩)
        rw [hnf, Finset.card_singleton]
      · by_cases huk : u.val < Δ + 1 + 2 * k
        · let j := (u.val - (Δ + 1)) / 2
          have hj : j < k := by dsimp [j]; omega
          have hnf : G.neighborFinset u = {⟨1 + j, by omega⟩} := by
            ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h1, _, _⟩ |
                ⟨j', _, h1, h2 | h2, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩
              · omega
              · omega
              · omega
              · apply Fin.ext; dsimp [j]; omega
              · apply Fin.ext; dsimp [j]; omega
              · omega
              · omega
            · rintro rfl
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, by dsimp [j]; omega, hΔ⟩)))
          rw [hnf, Finset.card_singleton]
        · have hr1 : r = 1 := by omega
          have hu_eq : u.val = Δ + 1 + 2 * k := by omega
          have hnf : G.neighborFinset u = {⟨1 + k, by omega⟩} := by
            ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h1, _, _⟩ |
                ⟨j', hj', _, h2 | h2, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · apply Fin.ext; dsimp only; omega
            · rintro rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr1, hΔ, Or.inr ⟨rfl, hu_eq⟩⟩)))
          rw [hnf, Finset.card_singleton]
  have hmax : G.maxDegree = Δ := by
    apply le_antisymm
    · apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro u
      by_cases hu0 : u.val = 0
      · have : u = ⟨0, by omega⟩ := Fin.ext hu0; rw [this, hdeg0]
      · rw [hdeg_other u hu0]; split_ifs <;> omega
    · have hle := G.degree_le_maxDegree ⟨0, by omega⟩
      rw [hdeg0] at hle; exact hle
  -- Compute E^3(G) = {s(0, 1 + j) | j < k} and show ePure G = (E^3(G)).powerset
  let mkE : Fin k → Sym2 (Fin n) := fun j ↦ s(⟨0, by omega⟩, ⟨1 + j.val, by omega⟩)
  have hmkE_inj : Function.Injective mkE := fun a b heq ↦ by
    dsimp only [mkE] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, e2⟩ | ⟨e1, _⟩
    · have := congrArg Fin.val e2; dsimp only at this; apply Fin.ext; omega
    · have := congrArg Fin.val e1; dsimp only at this; omega
  let embE : Fin k ↪ Sym2 (Fin n) := ⟨mkE, hmkE_inj⟩
  let E3 : Finset (Sym2 (Fin n)) := Finset.univ.map embE
  have hcard_E3 : E3.card = k := by simp [E3]
  have hE3_eq : highDegEdges G 3 = E3 := by
    ext e; simp only [mem_highDegEdges_iff, E3, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heE, h3⟩
      have hadj := SimpleGraph.mem_edgeFinset.mp heE
      induction e using Sym2.ind with
      | _ a b =>
        have ha3 := h3 a (Sym2.mem_mk_left a b)
        have hb3 := h3 b (Sym2.mem_mk_right a b)
        change G.Adj a b at hadj
        rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨j, hj, _, h2 | h2, _⟩ |
          ⟨j, hj, _, h2 | h2, _⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · have hb_bd : 1 ≤ b.val ∧ b.val ≤ k := by
            rw [hdeg_other b (by omega)] at hb3; split_ifs at hb3 <;> omega
          refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
          change s(⟨0, _⟩, ⟨1 + (b.val - 1), _⟩) = s(a, b)
          congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
        · have ha_bd : 1 ≤ a.val ∧ a.val ≤ k := by
            rw [hdeg_other a (by omega)] at ha3; split_ifs at ha3 <;> omega
          refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]
          change s(⟨0, _⟩, ⟨1 + (a.val - 1), _⟩) = s(b, a)
          congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
        all_goals
          first
          | (rw [hdeg_other b (by omega)] at hb3; split_ifs at hb3 <;> omega)
          | (rw [hdeg_other a (by omega)] at ha3; split_ifs at ha3 <;> omega)
    · rintro ⟨j, rfl⟩
      have hk1 : 1 ≤ k := by have := j.isLt; omega
      refine ⟨SimpleGraph.mem_edgeFinset.mpr
        (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩), fun v hv ↦ ?_⟩
      change v ∈ s(⟨0, _⟩, ⟨1 + j.val, _⟩) at hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rw [hdeg0]; omega
      · rw [hdeg_other ⟨1 + j.val, by omega⟩ (by dsimp only; omega)]
        dsimp only; split_ifs <;> omega
  have hePure_eq : ePure G = E3.powerset := by
    ext F; rw [Finset.mem_powerset]
    constructor
    · intro hF; rw [← hE3_eq]; exact subset_highDegEdges_three_of_mem_ePure hF
    · intro hsub
      rw [mem_ePure_iff, isPLegal_iff]
      refine ⟨fun e he ↦ ?_, fun u ↦ ?_⟩
      · have := hE3_eq ▸ hsub he; exact (mem_highDegEdges_iff.mp this).1
      · by_cases hu0 : u.val = 0
        · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [hu_eq, hdeg0]
          have hle : edgeDeg F ⟨0, by omega⟩ ≤ k := by
            rw [edgeDeg_eq_card_filter]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
              ((Finset.card_le_card hsub).trans (by omega))
          omega
        · by_cases hu3 : 1 ≤ u.val ∧ u.val ≤ k
          · have hdu : G.degree u = 3 := by rw [hdeg_other u hu0]; simp [hu3]
            rw [hdu]
            have hle1 : edgeDeg F u ≤ 1 := by
              rw [edgeDeg_eq_card_filter, Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              rcases Finset.mem_filter.mp he₁ with ⟨he1F, hu1⟩
              rcases Finset.mem_filter.mp he₂ with ⟨he2F, hu2⟩
              rcases Finset.mem_map.mp (hsub he1F) with ⟨j₁, _, rfl⟩
              rcases Finset.mem_map.mp (hsub he2F) with ⟨j₂, _, rfl⟩
              change u ∈ s(⟨0, _⟩, ⟨1 + j₁.val, _⟩) at hu1
              change u ∈ s(⟨0, _⟩, ⟨1 + j₂.val, _⟩) at hu2
              rw [Sym2.mem_iff] at hu1 hu2
              rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
              · have := congrArg Fin.val h1; dsimp only at this; omega
              · have := congrArg Fin.val h1; dsimp only at this; omega
              · have := congrArg Fin.val h2; dsimp only at this; omega
              · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
                dsimp only at v1 v2
                have : j₁ = j₂ := Fin.ext (by omega)
                rw [this]
            omega
          · have hzero : edgeDeg F u = 0 := by
              rw [edgeDeg_eq_zero_iff]; intro e he hum
              rcases Finset.mem_map.mp (hsub he) with ⟨j, _, rfl⟩
              change u ∈ s(⟨0, _⟩, ⟨1 + j.val, _⟩) at hum
              rw [Sym2.mem_iff] at hum
              rcases hum with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
            rw [hzero, hdeg_other u hu0]; split_ifs <;> omega
  refine ⟨hT, hmax, ?_⟩
  rw [hePure_eq, Finset.card_powerset, hcard_E3]

/-! ### Part 3: Lemma `lem:pureB3` -/

/-- **Lemma `lem:pureB3`** (`main.tex:1302-1305`, natural-floor form): Let $T$ be a finite tree with
$\Delta > 2$, let $n' = |V(T^2)|$ be the number of nodes of $T^2$, and let
$\delta_T = \mathrm{minHighDeg}(T) = \min \{\deg(v) \mid \deg(v) > 2\}$. Then
$|E_{pure}(T)| \le 2^{\lfloor (n' - 2) / (\delta_T - 1) \rfloor - 1}$. -/
theorem lem_pureB3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hΔ : 2 < G.maxDegree) :
    (ePure G).card ≤
      2 ^ ((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) - 1) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  obtain ⟨hδ_ge3, hδ_le⟩ := minHighDeg_spec hΔ
  -- Pass to T^2 = degTwoReduced G
  let T2 := degTwoReduced G
  have hT2 : T2.IsTree := isTree_degTwoReduced hT
  have hdeg2 : ∀ x : DegNeTwoVert G, T2.degree x = G.degree x.val := degree_degTwoReduced hT
  let v₀' : DegNeTwoVert G := ⟨v₀, by omega⟩
  have hv₀'_deg : 3 ≤ T2.degree v₀' := by rw [hdeg2]; dsimp [v₀']; omega
  have hn'_ge2 : 2 ≤ Fintype.card (DegNeTwoVert G) := by
    have := T2.degree_lt_card_verts v₀'; omega
  have hdeg2_pos : ∀ x : DegNeTwoVert G, 1 ≤ T2.degree x := fun x ↦ by
    have : Nontrivial (DegNeTwoVert G) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨p⟩ := hT2.connected x y
    cases p with
    | nil => exact False.elim (hy rfl)
    | @cons _ z _ hxz _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset T2 x z).mpr hxz⟩
  -- Every vertex of T2 is either a leaf or has degree ≥ δ_T ≥ 3
  have hpart : (leaves T2).card + (innerNodes T2).card = Fintype.card (DegNeTwoVert G) := by
    have hdisj : Disjoint (leaves T2) (innerNodes T2) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := mem_leaves_iff.mp h1; have := mem_innerNodes_iff.mp h2; omega
    have hunion : leaves T2 ∪ innerNodes T2 = Finset.univ := by
      ext x; simp only [Finset.mem_union, mem_leaves_iff, mem_innerNodes_iff, Finset.mem_univ,
        iff_true]
      have := hdeg2_pos x; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hinner_geδ : ∀ x ∈ innerNodes T2, minHighDeg G ≤ T2.degree x := fun x hx ↦ by
    have hx2 := mem_innerNodes_iff.mp hx
    have hxne2 := x.prop
    rw [hdeg2 x] at hx2 ⊢
    exact hδ_le x.val (by omega)
  have hinner_eq_H3 : Finset.univ.filter (fun x : DegNeTwoVert G ↦ 3 ≤ T2.degree x) =
      innerNodes T2 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_innerNodes_iff]
    have hxne2 := x.prop; rw [hdeg2 x]; omega
  have hine : (innerNodes T2).Nonempty := ⟨v₀', mem_innerNodes_iff.mpr (by omega)⟩
  have hi_pos : 1 ≤ (innerNodes T2).card := Finset.card_pos.mpr hine
  have hlf := card_leaves_eq_two_add_sum_deg hT2 hn'_ge2
  rw [hinner_eq_H3] at hlf
  have hsum_ge : (innerNodes T2).card * (minHighDeg G - 2) ≤
      ∑ x ∈ innerNodes T2, (T2.degree x - 2) := by
    calc (innerNodes T2).card * (minHighDeg G - 2)
        = ∑ _x ∈ innerNodes T2, (minHighDeg G - 2) := by simp
      _ ≤ ∑ x ∈ innerNodes T2, (T2.degree x - 2) :=
        Finset.sum_le_sum fun x hx ↦ by have := hinner_geδ x hx; omega
  have hmul_le : (innerNodes T2).card * (minHighDeg G - 1) ≤
      Fintype.card (DegNeTwoVert G) - 2 := by
    have hmul_split : (innerNodes T2).card * (minHighDeg G - 1) =
        (innerNodes T2).card + (innerNodes T2).card * (minHighDeg G - 2) := by
      have : minHighDeg G - 1 = 1 + (minHighDeg G - 2) := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    omega
  have hi_le_div : (innerNodes T2).card ≤
      (Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < minHighDeg G - 1)).mpr hmul_le
  -- Bound |E^3(T2)| ≤ |innerNodes T2| - 1 via leafPruned T2
  have hTL2 : (leafPruned T2).IsTree := isTree_leafPruned hT2 hine
  have hcard_TL2 : Fintype.card (LeafPrunedVert T2) = (innerNodes T2).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.val, mem_innerNodes_iff.mpr (isInner_iff.mp x.prop)⟩,
       fun x ↦ ⟨x.val, isInner_iff.mpr (mem_innerNodes_iff.mp x.prop)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he3_le : (highDegEdges T2 3).card ≤ (innerNodes T2).card - 1 := by
    let embI : LeafPrunedVert T2 ↪ DegNeTwoVert G := Function.Embedding.subtype _
    have hsub : highDegEdges T2 3 ⊆ (leafPruned T2).edgeFinset.map embI.sym2Map := by
      intro e he
      have he3 := mem_highDegEdges_iff.mp he
      have hadj := SimpleGraph.mem_edgeFinset.mp he3.1
      induction e using Sym2.ind with
      | _ a b =>
        have ha : IsInner T2 a :=
          isInner_iff.mpr (by have := he3.2 a (Sym2.mem_mk_left a b); omega)
        have hb : IsInner T2 b :=
          isInner_iff.mpr (by have := he3.2 b (Sym2.mem_mk_right a b); omega)
        exact Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
          SimpleGraph.mem_edgeFinset.mpr (leafPruned_adj_iff.mpr hadj), rfl⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map] at h1
    have hce := hTL2.card_edgeFinset
    omega
  have h1 := (lem_pureT2 hT).2
  have h2 := card_ePure_le_two_pow_highDegEdges T2
  exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Lemma `lem:pureB3`** (`main.tex:1302-1305`, literal real-exponent form):
$|E_{pure}(T)| \le 2^{(n' - 2) / (\delta_T - 1) - 1}$. -/
theorem lem_pureB3_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hΔ : 2 < G.maxDegree) :
    ((ePure G).card : ℝ) ≤
      (2 : ℝ) ^ (((Fintype.card (DegNeTwoVert G) : ℝ) - 2) /
        ((minHighDeg G : ℝ) - 1) - 1) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  obtain ⟨hδ_ge3, hδ_le⟩ := minHighDeg_spec hΔ
  have hδ_le_Δ : minHighDeg G ≤ G.degree v₀ := hδ_le v₀ (by omega)
  -- Ensure n' - 2 ≥ δ_T - 1 so the natural floor exponent is ≥ 1 (no ℕ-subtraction underflow)
  have hT2 := isTree_degTwoReduced hT
  have hdeg2 := degree_degTwoReduced hT
  let v₀' : DegNeTwoVert G := ⟨v₀, by omega⟩
  have hcard_n'_ge : minHighDeg G + 1 ≤ Fintype.card (DegNeTwoVert G) := by
    have := (degTwoReduced G).degree_lt_card_verts v₀'
    rw [hdeg2 v₀'] at this
    dsimp [v₀'] at this
    omega
  have hdiv_ge1 : 1 ≤ (Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < minHighDeg G - 1)).mpr (by omega)
  have hnat := lem_pureB3 hT hΔ
  have hδ_posR : (0 : ℝ) < (minHighDeg G : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (minHighDeg G : ℝ) := by exact_mod_cast hδ_ge3
    linarith
  have hdiv_leR : (((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) : ℕ) : ℝ) ≤
      ((Fintype.card (DegNeTwoVert G) : ℝ) - 2) / ((minHighDeg G : ℝ) - 1) := by
    rw [le_div_iff₀ hδ_posR]
    have hmul : ((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1)) * (minHighDeg G - 1) ≤
        Fintype.card (DegNeTwoVert G) - 2 :=
      Nat.div_mul_le_self _ _
    have hmulR : (((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) : ℕ) : ℝ) *
        ((minHighDeg G - 1 : ℕ) : ℝ) ≤ ((Fintype.card (DegNeTwoVert G) - 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hc1 : ((minHighDeg G - 1 : ℕ) : ℝ) = (minHighDeg G : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((Fintype.card (DegNeTwoVert G) - 2 : ℕ) : ℝ) =
        (Fintype.card (DegNeTwoVert G) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hc1, hc2] at hmulR
    exact hmulR
  have hexp : (((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) - 1 : ℕ) : ℝ) ≤
      ((Fintype.card (DegNeTwoVert G) : ℝ) - 2) / ((minHighDeg G : ℝ) - 1) - 1 := by
    rw [Nat.cast_sub hdiv_ge1, Nat.cast_one]; linarith
  calc ((ePure G).card : ℝ)
      ≤ ((2 ^ ((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = (2 : ℝ) ^ (((Fintype.card (DegNeTwoVert G) - 2) / (minHighDeg G - 1) - 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ (((Fintype.card (DegNeTwoVert G) : ℝ) - 2) /
          ((minHighDeg G : ℝ) - 1) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end Papers.arxiv_2312_13769
