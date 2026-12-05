module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.ExceptionalGraphs

/-!
# Minor-Freeness of $\Gamma_2$ and Double Wheels $DW_n$

This module proves $(K_{3,3}+v)$-minor-freeness for the exceptional $8$-vertex graph $\Gamma_2$
and for the entire infinite family of double wheels $DW_n$ ($n \in \mathbb{N}$), matching the
structural minor-freeness results of Wei, Xu, Yang, and Zhang (`arXiv:2310.12283`) under standard
Lean axioms:

1. **$(K_{3,3}+v)$-minor-freeness of $\Gamma_2$ (`not_isMinor_k33PlusV_gamma2`)**: any minor
   model either uses $7$ singleton branch sets (impossible by edge counts on $7$-vertex induced
   subgraphs) or contracts an edge of $\Gamma_2$, yielding either $\Gamma_1$ or a $13$-edge graph
   with an untouched $K_4$.
2. **$(K_{3,3}+v)$-minor-freeness of double wheels (`not_isMinor_k33PlusV_doubleWheel`)**: at
   least $5$ branch sets lie entirely on the rim $C_n$, forcing a branch set with $3$ distinct
   neighboring rim branch sets and contradicting cyclic interval connectedness.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. $(K_{3,3}+v)$-Minor-Freeness of $\Gamma_2$ -/

private def gamma2AutoOfPerm (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ u v : Fin 8, gamma2.Adj (σ u) (σ v) ↔ gamma2.Adj u v) : gamma2 ≃g gamma2 where
  toEquiv := σ
  map_rel_iff' {u v} := hσ u v

private noncomputable def gamma2ContractSixSevenIso :
    gamma2.contractEdge s(6, 7) ≃g gamma1 := by
  let col : Fin 8 → Fin 7 := fun x ↦
    if hx3 : x.val < 3 then ⟨x.val, by omega⟩
    else if hx6 : x.val < 6 then ⟨x.val + 1, by omega⟩
    else 3
  have hcol : ∀ u v : Fin 8, (edgeSetoid s(6, 7)).r u v → col u = col v := fun u v h ↦ by
    rcases h with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  let sec : Fin 7 → Fin 8 := fun y ↦
    if hy3 : y.val < 3 then ⟨y.val, by omega⟩
    else if hy_eq : y.val = 3 then 6
    else ⟨y.val - 1, by have := y.isLt; omega⟩
  refine
    { toFun := Quotient.lift col hcol
      invFun := fun y ↦ contractProj s(6, 7) (sec y)
      left_inv := Quotient.ind fun x ↦ by
        change contractProj s(6, 7) (sec (col x)) = contractProj s(6, 7) x
        rw [contractProj_eq_iff]
        fin_cases x <;> decide
      right_inv := fun y ↦ by fin_cases y <;> rfl
      map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun x₁ x₂ ↦ ?_) c₁ c₂ }
  change gamma1.Adj (col x₁) (col x₂) ↔
    (gamma2.contractEdge s(6, 7)).Adj (contractProj s(6, 7) x₁) (contractProj s(6, 7) x₂)
  rw [contractEdge_adj_iff]
  refine ⟨fun h1 ↦ ?_, fun ⟨hcne, u, v, huv, hpu, hpv⟩ ↦ ?_⟩
  · refine ⟨fun heq ↦ h1.ne <| by
        have hlift := congrArg (Quotient.lift col hcol) heq
        simpa [contractProj_def] using hlift, ?_⟩
    revert h1
    fin_cases x₁ <;> fin_cases x₂ <;> intro h1
    all_goals first
      | (exfalso; revert h1; decide)
      | refine ⟨_, _, by decide, rfl, rfl⟩
      | refine ⟨7, _, by decide, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩
      | refine ⟨_, 7, by decide, rfl, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)⟩
      | refine ⟨6, _, by decide, contractProj_eq_iff.mpr (Or.inr rfl), rfl⟩
      | refine ⟨_, 6, by decide, rfl, contractProj_eq_iff.mpr (Or.inr rfl)⟩
  · have hcu : col u = col x₁ := by
      have h := congrArg (Quotient.lift col hcol) hpu; simpa [contractProj_def] using h
    have hcv : col v = col x₂ := by
      have h := congrArg (Quotient.lift col hcol) hpv; simpa [contractProj_def] using h
    have hnot67 : s(u, v) ≠ s(6, 7) := fun h67 ↦
      hcne (hpu.symm.trans ((contractProj_eq_iff.mpr (Or.inr h67)).trans hpv))
    rw [← hcu, ← hcv]
    revert huv hnot67; fin_cases u <;> fin_cases v <;> decide

/-- `gamma2` does not contain $K_{3,3}+v$ as a minor: any minor model either uses `7` singleton
branch sets (impossible since every $7$-vertex induced subgraph of $4$-regular `gamma2` has `12`
edges whereas `k33PlusV` has `13`) or contracts an edge `e` of `gamma2`; contracting a matching
edge yields `gamma1`, while contracting a $K_4$-edge leaves `16 - 3 = 13` edges with an untouched
$K_4$, contradicting `cliqueFree_four_k33PlusV`. -/
theorem not_isMinor_k33PlusV_gamma2 : ¬ IsMinor k33PlusV gamma2 := by
  classical
  intro hmin
  obtain ⟨B, hB⟩ := (isMinor_iff k33PlusV gamma2).mp hmin
  by_cases hex : ∃ w₀, 2 ≤ (B w₀).ncard
  · obtain ⟨w₀, hw₀⟩ := hex
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite (B w₀))).mp (by omega)
    obtain ⟨⟨z, hz⟩, hadj⟩ :=
      ((hB.connected w₀).preconnected ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left
        fun h ↦ hxy (congrArg Subtype.val h)
    change gamma2.Adj x z at hadj
    have hmin_c : IsMinor k33PlusV (gamma2.contractEdge s(x, z)) :=
      isMinor_contractEdge_of_branch_pair hB hx hz
    by_cases hmatch : (x.val + z.val) % 8 = 5
    · have hiso_67 : Nonempty (gamma2.contractEdge s(x, z) ≃g gamma2.contractEdge s(6, 7)) := by
        have hcases : (x = 0 ∧ z = 5) ∨ (x = 5 ∧ z = 0) ∨ (x = 1 ∧ z = 4) ∨ (x = 4 ∧ z = 1) ∨
            (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2) ∨ (x = 6 ∧ z = 7) ∨ (x = 7 ∧ z = 6) := by
          revert hadj hmatch; fin_cases x <;> fin_cases z <;> decide
        have liftIso : ∀ (g : gamma2 ≃g gamma2) (a b : Fin 8),
            gamma2.contractEdge s(a, b) ≃g gamma2.contractEdge s(g a, g b) := fun g a b ↦
          { toFun := Quotient.lift (fun u ↦ contractProj s(g a, g b) (g u)) fun u v h ↦ by
              rw [contractProj_eq_iff]; rcases h with rfl | h
              · exact Or.inl rfl
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  [exact Or.inr rfl; exact Or.inr Sym2.eq_swap]
            invFun := Quotient.lift (fun u ↦ contractProj s(a, b) (g.symm u)) fun u v h ↦ by
              rw [contractProj_eq_iff]; rcases h with rfl | h
              · exact Or.inl rfl
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
            left_inv := Quotient.ind fun u ↦ by simp [contractProj_def]
            right_inv := Quotient.ind fun u ↦ by simp [contractProj_def]
            map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun u₁ u₂ ↦ by
              change (gamma2.contractEdge s(g a, g b)).Adj
                  (contractProj s(g a, g b) (g u₁)) (contractProj s(g a, g b) (g u₂)) ↔
                (gamma2.contractEdge s(a, b)).Adj
                  (contractProj s(a, b) u₁) (contractProj s(a, b) u₂)
              have heq : ∀ p q, contractProj s(g a, g b) (g p) = contractProj s(g a, g b) (g q) ↔
                  contractProj s(a, b) p = contractProj s(a, b) q := fun p q ↦ by
                simp [contractProj_eq_iff, g.injective.eq_iff]
              rw [contractEdge_adj_iff, contractEdge_adj_iff, ne_eq, heq]
              exact ⟨fun ⟨hne, p, q, hpq, hp, hq⟩ ↦ ⟨hne, g.symm p, g.symm q,
                  g.symm.map_rel_iff.mpr hpq, (heq _ _).mp (by simpa using hp),
                  (heq _ _).mp (by simpa using hq)⟩,
                fun ⟨hne, p, q, hpq, hp, hq⟩ ↦ ⟨hne, g p, g q, g.map_rel_iff.mpr hpq,
                  (heq _ _).mpr hp, (heq _ _).mpr hq⟩⟩) c₁ c₂ }
        have symmEdge : ∀ a b : Fin 8,
            gamma2.contractEdge s(a, b) ≃g gamma2.contractEdge s(b, a) := fun a b ↦ by
          rw [Sym2.eq_swap]
        let g05 := gamma2AutoOfPerm (Equiv.swap 0 7 * Equiv.swap 5 6) (by decide)
        let g14 := gamma2AutoOfPerm (Equiv.swap 1 7 * Equiv.swap 4 6) (by decide)
        let g23 := gamma2AutoOfPerm (Equiv.swap 2 7 * Equiv.swap 3 6) (by decide)
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(symmEdge 0 5).trans (liftIso g05 5 0)⟩
        · exact ⟨liftIso g05 5 0⟩
        · exact ⟨(symmEdge 1 4).trans (liftIso g14 4 1)⟩
        · exact ⟨liftIso g14 4 1⟩
        · exact ⟨(symmEdge 2 3).trans (liftIso g23 3 2)⟩
        · exact ⟨liftIso g23 3 2⟩
        · exact ⟨Iso.refl⟩
        · exact ⟨symmEdge 7 6⟩
      obtain ⟨e67⟩ := hiso_67
      exact not_isMinor_k33PlusV_gamma1
        ((Iso.isMinor_congr_right (e67.trans gamma2ContractSixSevenIso)).mp hmin_c)
    · have h16 : gamma2.edgeSet.ncard = 16 := by
        rw [← gamma2.coe_edgeFinset, Set.ncard_coe_finset]
        have hsum := gamma2.sum_degrees_eq_twice_card_edges
        have hdeg : ∑ v, gamma2.degree v = 32 := by decide
        omega
      have hinter : (gamma2.neighborSet x ∩ gamma2.neighborSet z).ncard = 2 := by
        have hfeq : gamma2.neighborSet x ∩ gamma2.neighborSet z =
            ↑(gamma2.neighborFinset x ∩ gamma2.neighborFinset z) := by simp
        rw [hfeq, Set.ncard_coe_finset]
        revert hadj hmatch; fin_cases x <;> fin_cases z <;> decide
      have hedge_c : (gamma2.contractEdge s(x, z)).edgeSet.ncard = 13 := by
        have hc := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
        omega
      have hcard_c : Fintype.card (Option (Fin 3 ⊕ Fin 3)) =
          Fintype.card (Quotient (edgeSetoid s(x, z))) := by
        have hq := hadj.card_quotient_edgeSetoid_add_one
        have h8 : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
        have h7 : Fintype.card (Option (Fin 3 ⊕ Fin 3)) = 7 := by decide
        omega
      obtain ⟨e, he_adj⟩ := exists_equiv_of_isMinor_of_card_eq hmin_c hcard_c
      let f_copy : Copy k33PlusV (gamma2.contractEdge s(x, z)) :=
        ⟨⟨e, fun huv ↦ he_adj _ _ huv⟩, e.injective⟩
      have hmap_card : (Sym2.map e '' k33PlusV.edgeSet).ncard = 13 := by
        rw [Set.ncard_image_of_injective _ (Sym2.map.injective e.injective),
          ncard_edgeSet_k33PlusV]
      have hmap_eq : Sym2.map e '' k33PlusV.edgeSet = (gamma2.contractEdge s(x, z)).edgeSet :=
        Set.eq_of_subset_of_ncard_le f_copy.toHom.image_edgeSet_subset (by omega)
      let iso : k33PlusV ≃g gamma2.contractEdge s(x, z) :=
        { toEquiv := e
          map_rel_iff' := fun {u v} ↦ ⟨fun hg ↦ by
            have hm : Sym2.map e s(u, v) ∈ (gamma2.contractEdge s(x, z)).edgeSet := by
              rw [Sym2.map_mk]; exact (gamma2.contractEdge s(x, z)).mem_edgeSet.mpr hg
            rw [← hmap_eq] at hm
            rcases hm with ⟨e', he', heq⟩
            have heq' := Sym2.map.injective e.injective heq
            subst heq'
            exact k33PlusV.mem_edgeSet.mp he',
            he_adj u v⟩ }
      have hcf : (gamma2.contractEdge s(x, z)).CliqueFree 4 := by
        intro t ht
        exact cliqueFree_four_k33PlusV (t.map iso.symm.toEquiv.toEmbedding)
          ⟨fun a ha b hb hab ↦ by
            rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
            exact iso.symm.map_rel_iff.mpr (ht.1 ha' hb' (by simpa using hab)),
            by rw [Finset.card_map, ht.2]⟩
      have hside : ((x.val < 3 ∨ x = 7) ∧ (z.val < 3 ∨ z = 7)) ∨
          ((3 ≤ x.val ∧ x.val < 7) ∧ (3 ≤ z.val ∧ z.val < 7)) := by
        rcases (gamma2_adj.mp hadj).2 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hmatch h3).elim
      have hclique_disj : ∀ f : Fin 4 → Fin 8, Function.Injective f →
          (∀ i, f i ≠ x ∧ f i ≠ z) →
          (∀ i j, i ≠ j → gamma2.Adj (f i) (f j)) → False := by
        intro f hfinj hf_ne hf_adj
        let emb : Fin 4 ↪ Quotient (edgeSetoid s(x, z)) :=
          ⟨fun i ↦ contractProj s(x, z) (f i), fun i j hij ↦ hfinj <| by
            rcases contractProj_eq_iff.mp hij with h | hp
            · exact h
            · rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ((hf_ne i).1 h1).elim
              · exact ((hf_ne i).2 h1).elim⟩
        refine hcf (Finset.univ.map emb) ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, by simp⟩
        rcases Finset.mem_map.mp hc₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hc₂ with ⟨j, _, rfl⟩
        exact contractEdge_adj_iff.mpr
          ⟨hne, f i, f j, hf_adj i j (fun h ↦ hne (congrArg emb h)), rfl, rfl⟩
      rcases hside with ⟨hxL, hzL⟩ | ⟨hxR, hzR⟩
      · refine hclique_disj ![3, 4, 5, 6] (by decide) (fun i ↦ ?_) (by decide)
        fin_cases i <;> constructor <;> (rintro rfl; simp at hxL hzL)
      · refine hclique_disj ![0, 1, 2, 7] (by decide) (fun i ↦ ?_) (by decide)
        fin_cases i <;> constructor <;> (rintro rfl; simp at hxR hzR)
  · push Not at hex
    let f : Option (Fin 3 ⊕ Fin 3) → Fin 8 := fun w ↦ (hB.nonempty w).some
    have hf_mem : ∀ w, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
    have hf_eq : ∀ w y, y ∈ B w → y = f w := fun w y hy ↦ by
      have hpos : 0 < (B w).ncard := (Set.ncard_pos (Set.toFinite (B w))).mpr (hB.nonempty w)
      have hlt : (B w).ncard < 2 := hex w
      have h1 : (B w).ncard = 1 := by omega
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      exact (Set.mem_singleton_iff.mp (ha ▸ hy)).trans
        (Set.mem_singleton_iff.mp (ha ▸ hf_mem w)).symm
    have hf_inj : Function.Injective f := fun u v huv ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
    have hf_adj : ∀ u v, k33PlusV.Adj u v → gamma2.Adj (f u) (f v) := fun u v huv ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      rwa [← hf_eq u x hx, ← hf_eq v y hy]
    have hex_miss : ∃ z : Fin 8, z ∉ Finset.univ.image f := by
      by_contra! hall
      have hcard8 : (Finset.univ.image f).card = 8 := by
        rw [Finset.eq_univ_iff_forall.mpr hall]; decide
      rw [Finset.card_image_of_injective _ hf_inj] at hcard8
      exact absurd hcard8 (by decide)
    obtain ⟨z, hz⟩ := hex_miss
    let Gz := gamma2.induce {x : Fin 8 | x ≠ z}
    let fz : Copy k33PlusV Gz :=
      { toHom :=
          { toFun := fun u ↦ ⟨f u, fun h ↦ hz (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩)⟩
            map_rel' := fun huv ↦ hf_adj _ _ huv }
        injective' := fun u v huv ↦ hf_inj (congrArg Subtype.val huv) }
    have hcard13 : (Sym2.map fz.toHom '' k33PlusV.edgeSet).ncard = 13 := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective fz.injective),
        ncard_edgeSet_k33PlusV]
    have hle_Gz : 13 ≤ Gz.edgeSet.ncard :=
      hcard13 ▸ Set.ncard_le_ncard fz.toHom.image_edgeSet_subset (Set.toFinite _)
    have hGz12 : Gz.edgeSet.ncard = 12 := by
      rw [← Gz.coe_edgeFinset, Set.ncard_coe_finset]
      have hsum := Gz.sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v, Gz.degree v = 24 := by fin_cases z <;> decide
      omega
    omega

/-! ### 2. General Minor-Freeness of Double Wheels (`not_isMinor_k33PlusV_doubleWheel`) -/

private lemma exists_three_neighbors_in_five_subset
    {S : Finset (Option (Fin 3 ⊕ Fin 3))} (hS : S.card = 5) :
    ∃ z ∈ S, 3 ≤ (S.filter (k33PlusV.Adj z)).card := by
  classical
  have hcompl : (Finset.univ \ S).card = 2 := by
    have h7 : (Finset.univ : Finset (Option (Fin 3 ⊕ Fin 3))).card = 7 := by decide
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    omega
  obtain ⟨u₁, u₂, _, hu12⟩ := Finset.card_eq_two.mp hcompl
  have hSeq : S = (Finset.univ.erase u₁).erase u₂ := by
    ext x
    have hx := Finset.ext_iff.mp hu12 x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  subst hSeq
  have check49 : ∀ a b : Option (Fin 3 ⊕ Fin 3), a ≠ b →
      ∃ z ∈ (Finset.univ.erase a).erase b,
        3 ≤ (((Finset.univ.erase a).erase b).filter (k33PlusV.Adj z)).card := by
    decide
  exact check49 u₁ u₂ ‹u₁ ≠ u₂›

private lemma cycleGraph_adj_val_cases {n : ℕ} (hn : 2 ≤ n) {x y : Fin n}
    (hxy : (cycleGraph n).Adj x y) :
    (y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0)) ∨
      (x.val = y.val + 1 ∨ (y.val = n - 1 ∧ x.val = 0)) := by
  have sub_one : ∀ a b : Fin n, (a - b).val = 1 →
      a.val = b.val + 1 ∨ (b.val = n - 1 ∧ a.val = 0) := fun a b h ↦ by
    rw [Fin.sub_def] at h
    simp only at h
    have ha := a.isLt; have hb := b.isLt
    by_cases hlt : n - b.val + a.val < n
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  rcases cycleGraph_adj'.mp hxy with h1 | h2
  · exact Or.inr (sub_one x y h1)
  · exact Or.inl (sub_one y x h2)

private lemma cycleGraph_connected_not_three_exterior_neighbors {n : ℕ} (hn : 5 ≤ n)
    {K : Set (Fin n)} (hKne : K.Nonempty) (hKconn : ((cycleGraph n).induce K).Connected)
    {b₁ b₂ b₃ : Fin n} (hb₁ : b₁ ∉ K) (hb₂ : b₂ ∉ K) (hb₃ : b₃ ∉ K)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    {a₁ a₂ a₃ : Fin n} (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K) (ha₃ : a₃ ∈ K)
    (hadj₁ : (cycleGraph n).Adj a₁ b₁) (hadj₂ : (cycleGraph n).Adj a₂ b₂)
    (hadj₃ : (cycleGraph n).Adj a₃ b₃) : False := by
  classical
  let φ : Fin n → ℤ := fun x ↦
    if x.val ≤ b₃.val then (x.val : ℤ) + (n : ℤ) - 1 - (b₃.val : ℤ)
    else (x.val : ℤ) - 1 - (b₃.val : ℤ)
  have hφ_range : ∀ x : Fin n, 0 ≤ φ x ∧ φ x < n := fun x ↦ by
    have := x.isLt; have := b₃.isLt; dsimp only [φ]; split_ifs <;> omega
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have := x.isLt; have := y.isLt; have := b₃.isLt
    dsimp only [φ] at hxy; split_ifs at hxy <;> (ext; omega)
  have hφ_b₃ : φ b₃ = (n : ℤ) - 1 := by
    dsimp only [φ]; split_ifs <;> omega
  have hφ_ne_b₃ : ∀ x : Fin n, x ≠ b₃ → φ x ≤ (n : ℤ) - 2 := fun x hx ↦ by
    have hr := hφ_range x
    have hne : φ x ≠ (n : ℤ) - 1 := fun h ↦ hx (hφ_inj (h.trans hφ_b₃.symm))
    omega
  have hstep : ∀ {x y : Fin n}, (cycleGraph n).Adj x y →
      (φ y = (if φ x = 0 then (n : ℤ) - 1 else φ x - 1)) ∨
        (φ y = (if φ x = (n : ℤ) - 1 then 0 else φ x + 1)) := by
    intro x y hxy
    have := x.isLt; have := y.isLt; have := b₃.isLt
    rcases cycleGraph_adj_val_cases (by omega) hxy with hfwd | hbwd
    · right; dsimp only [φ]; split_ifs <;> omega
    · left; dsimp only [φ]; split_ifs <;> omega
  have hhasse_K : ∀ {x y : Fin n}, x ∈ K → y ∈ K → (cycleGraph n).Adj x y →
      (hasse ℤ).Adj (φ x) (φ y) := fun {x y} hxK hyK hxy ↦ by
    have hxle := hφ_ne_b₃ x (fun h ↦ hb₃ (h ▸ hxK))
    have hyle := hφ_ne_b₃ y (fun h ↦ hb₃ (h ▸ hyK))
    have hxr := hφ_range x; have hyr := hφ_range y
    rw [adj_hasse_int_iff]
    rcases hstep hxy with hL | hR
    · split_ifs at hL <;> omega
    · split_ifs at hR <;> omega
  let Kf : Finset (Fin n) := K.toFinset
  have hKf_ne : Kf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne; exact ⟨x₀, Set.mem_toFinset.mpr hx₀⟩
  let If : Finset ℤ := Kf.image φ
  have hIf_ne : If.Nonempty := hKf_ne.image φ
  let lo : ℤ := If.min' hIf_ne
  let hi : ℤ := If.max' hIf_ne
  obtain ⟨x_lo, hx_loKf, hφ_lo⟩ := Finset.mem_image.mp (Finset.min'_mem If hIf_ne)
  obtain ⟨x_hi, hx_hiKf, hφ_hi⟩ := Finset.mem_image.mp (Finset.max'_mem If hIf_ne)
  have hx_loK : x_lo ∈ K := Set.mem_toFinset.mp hx_loKf
  have hx_hiK : x_hi ∈ K := Set.mem_toFinset.mp hx_hiKf
  obtain ⟨p⟩ := hKconn.preconnected ⟨x_lo, hx_loK⟩ ⟨x_hi, hx_hiK⟩
  let f_hom : (cycleGraph n).induce K →g hasse ℤ :=
    { toFun := fun z ↦ φ z.1
      map_rel' := fun {u v} huv ↦ hhasse_K u.2 v.2 huv }
  let q : (hasse ℤ).Walk lo hi := (p.map f_hom).copy hφ_lo hφ_hi
  have hIcc_mem : ∀ z : Fin n, lo ≤ φ z → φ z ≤ hi → z ∈ K := fun z h1 h2 ↦ by
    have hmem : φ z ∈ (p.map f_hom).support := by
      have hm := Walk.mem_support_hasse_of_min_le_of_le_max q
        (show min lo hi ≤ φ z by omega) (show φ z ≤ max lo hi by omega)
      rwa [Walk.support_copy] at hm
    rw [Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨w, _, hw⟩
    exact hφ_inj hw ▸ w.2
  let extL : ℤ := if lo = 0 then (n : ℤ) - 1 else lo - 1
  let extR : ℤ := hi + 1
  have hext_two : ∀ {a b : Fin n}, a ∈ K → b ∉ K → (cycleGraph n).Adj a b →
      φ b = extL ∨ φ b = extR := fun {a b} haK hbK hab ↦ by
    have haIf : φ a ∈ If := Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr haK, rfl⟩
    have halo : lo ≤ φ a := Finset.min'_le If _ haIf
    have hahi : φ a ≤ hi := Finset.le_max' If _ haIf
    have hhle : hi ≤ (n : ℤ) - 2 := by
      have := hφ_ne_b₃ x_hi (fun h ↦ hb₃ (h ▸ hx_hiK)); omega
    have hlo_nonneg : 0 ≤ lo := by have := (hφ_range x_lo).1; omega
    have hnot_Icc : ¬ (lo ≤ φ b ∧ φ b ≤ hi) := fun ⟨h1, h2⟩ ↦ hbK (hIcc_mem b h1 h2)
    rcases hstep hab with hL | hR
    · left
      by_cases ha0 : φ a = 0
      · have hlo0 : lo = 0 := by omega
        simp only [ha0, ↓reduceIte] at hL
        simp only [extL, hlo0, ↓reduceIte]; exact hL
      · simp only [ha0, ↓reduceIte] at hL
        have hal : φ a = lo := by omega
        have hlo0 : lo ≠ 0 := hal ▸ ha0
        simp only [extL, hlo0, ↓reduceIte]; omega
    · right
      have han : φ a ≠ (n : ℤ) - 1 := by omega
      simp only [han, ↓reduceIte] at hR
      dsimp only [extR]; omega
  have h1 := hext_two ha₁ hb₁ hadj₁
  have h2 := hext_two ha₂ hb₂ hadj₂
  have h3 := hext_two ha₃ hb₃ hadj₃
  have hn12 : φ b₁ ≠ φ b₂ := hφ_inj.ne h12
  have hn13 : φ b₁ ≠ φ b₃ := hφ_inj.ne h13
  have hn23 : φ b₂ ≠ φ b₃ := hφ_inj.ne h23
  omega

/-- For every `n : ℕ`, the double wheel `doubleWheel n` does not contain $K_{3,3}+v$ as a
minor. -/
theorem not_isMinor_k33PlusV_doubleWheel (n : ℕ) : ¬ IsMinor k33PlusV (doubleWheel n) := by
  classical
  intro hmin
  by_cases hn : n ≤ 4
  · have hle := hmin.card_le
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hle
    have h7 : Fintype.card (Option (Fin 3 ⊕ Fin 3)) = 7 := by decide
    omega
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨B, hB⟩ := (isMinor_iff k33PlusV (doubleWheel n)).mp hmin
    let Ff : Finset (Option (Fin 3 ⊕ Fin 3)) := Finset.univ.filter (fun u ↦ Sum.inr false ∈ B u)
    let Ft : Finset (Option (Fin 3 ⊕ Fin 3)) := Finset.univ.filter (fun u ↦ Sum.inr true ∈ B u)
    have hFf : Ff.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne)
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hFt : Ft.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne)
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    let T : Finset (Option (Fin 3 ⊕ Fin 3)) := Finset.univ \ (Ff ∪ Ft)
    have hT5 : 5 ≤ T.card := by
      have hsub : Ff ∪ Ft ⊆ Finset.univ := Finset.subset_univ _
      have hunion : (Ff ∪ Ft).card ≤ Ff.card + Ft.card := Finset.card_union_le Ff Ft
      have hcard7 : (Finset.univ : Finset (Option (Fin 3 ⊕ Fin 3))).card = 7 := by decide
      have hsdiff : T.card + (Ff ∪ Ft).card = Finset.univ.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hT5
    have hS_rim : ∀ u ∈ S, ∀ w ∈ B u, ∃ i : Fin n, w = .inl i := fun u hu w hw ↦ by
      have huT := hST hu
      simp only [T, Ff, Ft, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or] at huT
      rcases w with i | (_ | _)
      · exact ⟨i, rfl⟩
      · exact (huT.1 hw).elim
      · exact (huT.2 hw).elim
    obtain ⟨z, hzS, hN3⟩ := exists_three_neighbors_in_five_subset hScard
    obtain ⟨N₃, hN₃_sub, hN₃_card⟩ := Finset.exists_subset_card_eq hN3
    rw [Finset.card_eq_three] at hN₃_card
    obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, rfl⟩ := hN₃_card
    have hy1 : y₁ ∈ S ∧ k33PlusV.Adj z y₁ :=
      Finset.mem_filter.mp (hN₃_sub (by simp))
    have hy2 : y₂ ∈ S ∧ k33PlusV.Adj z y₂ :=
      Finset.mem_filter.mp (hN₃_sub (by simp))
    have hy3 : y₃ ∈ S ∧ k33PlusV.Adj z y₃ :=
      Finset.mem_filter.mp (hN₃_sub (by simp))
    let C : Option (Fin 3 ⊕ Fin 3) → Set (Fin n) := fun u ↦ Sum.inl ⁻¹' B u
    have hC_ne : ∀ u ∈ S, (C u).Nonempty := fun u hu ↦ by
      obtain ⟨w, hw⟩ := hB.nonempty u
      obtain ⟨i, rfl⟩ := hS_rim u hu w hw
      exact ⟨i, hw⟩
    have hCz_conn : ((cycleGraph n).induce (C z)).Connected := by
      let toC : B z → C z := fun x ↦
        ⟨(hS_rim z hzS x.1 x.2).choose, by
          change Sum.inl _ ∈ B z
          rw [← (hS_rim z hzS x.1 x.2).choose_spec]
          exact x.2⟩
      let iso : (doubleWheel n).induce (B z) ≃g (cycleGraph n).induce (C z) :=
        { toFun := toC
          invFun := fun i ↦ ⟨.inl i.1, i.2⟩
          left_inv := fun x ↦ Subtype.ext (hS_rim z hzS x.1 x.2).choose_spec.symm
          right_inv := fun i ↦ Subtype.ext
            (Sum.inl.inj (hS_rim z hzS (.inl i.1) i.2).choose_spec.symm)
          map_rel_iff' := fun {x₁ x₂} ↦ by
            change (cycleGraph n).Adj (toC x₁).1 (toC x₂).1 ↔ (doubleWheel n).Adj x₁.1 x₂.1
            have h1 := (hS_rim z hzS x₁.1 x₁.2).choose_spec
            have h2 := (hS_rim z hzS x₂.1 x₂.2).choose_spec
            rw [h1, h2, doubleWheel_adj_inl_inl] }
      exact iso.connected_iff.mp (hB.connected z)
    have hC_disj : ∀ {u v}, u ≠ v → Disjoint (C u) (C v) := fun {u v} hne ↦
      Set.disjoint_left.mpr fun i hiu hiv ↦
        Set.disjoint_left.mp (hB.disjoint hne) hiu hiv
    have hex_edge : ∀ {y}, y ∈ S → k33PlusV.Adj z y →
        ∃ a ∈ C z, ∃ b ∈ C y, (cycleGraph n).Adj a b := fun {y} hyS hzy ↦ by
      obtain ⟨w₁, hw₁, w₂, hw₂, hw_adj⟩ := hB.exists_adj hzy
      obtain ⟨a, rfl⟩ := hS_rim z hzS w₁ hw₁
      obtain ⟨b, rfl⟩ := hS_rim y hyS w₂ hw₂
      exact ⟨a, hw₁, b, hw₂, doubleWheel_adj_inl_inl.mp hw_adj⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, hadj₁⟩ := hex_edge hy1.1 hy1.2
    obtain ⟨a₂, ha₂, b₂, hb₂, hadj₂⟩ := hex_edge hy2.1 hy2.2
    obtain ⟨a₃, ha₃, b₃, hb₃, hadj₃⟩ := hex_edge hy3.1 hy3.2
    exact cycleGraph_connected_not_three_exterior_neighbors hn5 (hC_ne z hzS) hCz_conn
      (Set.disjoint_left.mp (hC_disj hy1.2.ne.symm) hb₁)
      (Set.disjoint_left.mp (hC_disj hy2.2.ne.symm) hb₂)
      (Set.disjoint_left.mp (hC_disj hy3.2.ne.symm) hb₃)
      (fun h ↦ Set.disjoint_left.mp (hC_disj hy12) hb₁ (h ▸ hb₂))
      (fun h ↦ Set.disjoint_left.mp (hC_disj hy13) hb₁ (h ▸ hb₃))
      (fun h ↦ Set.disjoint_left.mp (hC_disj hy23) hb₂ (h ▸ hb₃))
      ha₁ ha₂ ha₃ hadj₁ hadj₂ hadj₃

end Papers.arxiv_2310_12283
