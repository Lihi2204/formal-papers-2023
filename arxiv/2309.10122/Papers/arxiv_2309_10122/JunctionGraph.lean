module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2309_10122.Defs
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Graph Threading: Constructing Connected Junction Graphs

Formalization of Section 2.1 of *Graph Threading* (Demaine, Kirkpatrick, and Lin,
`arXiv:2309.10122`):

- **Lemma 2.3** (`exists_tree_of_degree_seq`): constructing a tree `S` on `d ≥ 2` vertices
  realizing any positive degree sequence summing to `2(d - 1)`.
- **Algorithm 1** (`exists_redundant_edges_and_tree_degrees`): greedy extraction of redundant
  non-loop edges `R` preserving `(C3)` until the remaining degrees sum to `2(d - 1)` and stay
  positive.
- **Lemma 2.4** (`exists_junctionGraph_pairList`, `exists_junctionGraph`): unioning `R` with the
  spanning tree `S` to construct a connected loopless junction multigraph `J(v)` realizing any
  local threading `x` at vertex `v`.
-/

public section

namespace Papers.arxiv_2309_10122

section SpanningTree

universe u

private theorem exists_tree_of_degree_seq_aux :
    ∀ n : ℕ, 2 ≤ n → ∀ {α : Type u} [Fintype α], Fintype.card α = n →
      ∀ (y : α → ℕ), (∀ i, 1 ≤ y i) → ∑ i : α, y i = 2 * (n - 1) →
        ∃ (S : SimpleGraph α), S.IsTree ∧
          ∀ [DecidableRel S.Adj] (i : α), S.degree i = y i := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm α _ hα y hypos hysum
    classical
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨⊤, ?_, ?_⟩
      · rw [SimpleGraph.isTree_iff_connected_and_card]
        have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
        refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
        · by_cases huv : u = v
          · subst huv; exact SimpleGraph.Reachable.refl u
          · exact SimpleGraph.Adj.reachable huv
        · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
            SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hα]
          decide
      · intro _ i
        have hdeg : (⊤ : SimpleGraph α).degree i = 1 := by
          have hset : (⊤ : SimpleGraph α).neighborFinset i = {i}ᶜ := by
            ext w
            simp [SimpleGraph.mem_neighborFinset, ne_comm]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
            Finset.card_compl, Finset.card_singleton, hα]
        rw [hdeg]
        have hsum_er : y i + ∑ j ∈ Finset.univ.erase i, y j = 2 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hysum]
        have hcard_er : (Finset.univ.erase i).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hα]
        have hge_er : 1 ≤ ∑ j ∈ Finset.univ.erase i, y j := by
          calc
            1 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [hcard_er]
            _ ≤ ∑ j ∈ Finset.univ.erase i, y j := Finset.sum_le_sum fun j _ ↦ hypos j
        have hge := hypos i
        omega
    · have hm2 : 2 ≤ m := by omega
      have hj_ex : ∃ j : α, y j = 1 := by
        by_contra hno
        push Not at hno
        have hge2 : ∀ j : α, 2 ≤ y j := fun j ↦ by
          have h1 := hypos j
          have h2 := hno j
          omega
        have hbig : 2 * (m + 1) ≤ ∑ j : α, y j := by
          calc
            2 * (m + 1) = ∑ _j : α, 2 := by simp [hα, mul_comm]
            _ ≤ ∑ j : α, y j := Finset.sum_le_sum fun j _ ↦ hge2 j
        omega
      rcases hj_ex with ⟨j, hj⟩
      let α' : Type u := { k : α // k ≠ j }
      have hα' : Fintype.card α' = m := by
        have h1 : Fintype.card α' = (Finset.univ.erase j).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext k
          simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, hα]
        omega
      have hsum_α' : ∑ k : α', y k.1 = 2 * m - 1 := by
        have hsplit : y j + ∑ k ∈ Finset.univ.erase j, y k = 2 * m := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hysum]
          omega
        have hsub : ∑ k : α', y k.1 = ∑ k ∈ Finset.univ.erase j, y k := by
          refine Finset.sum_bij (fun k _ ↦ k.1)
            (fun k _ ↦ Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsub]
        omega
      have hi_ex : ∃ i : α', 2 ≤ y i.1 := by
        by_contra hno
        push Not at hno
        have hle1 : ∀ k : α', y k.1 ≤ 1 := fun k ↦ by
          have := hno k; omega
        have hsmall : ∑ k : α', y k.1 ≤ m := by
          calc
            ∑ k : α', y k.1 ≤ ∑ _k : α', 1 := Finset.sum_le_sum fun k _ ↦ hle1 k
            _ = m := by simp [hα']
        omega
      rcases hi_ex with ⟨i, hi⟩
      let y' : α' → ℕ := fun k ↦ if k = i then y k.1 - 1 else y k.1
      have hy'pos : ∀ k : α', 1 ≤ y' k := by
        intro k
        dsimp [y']
        split_ifs with hki
        · subst hki; omega
        · exact hypos k.1
      have hy'sum : ∑ k : α', y' k = 2 * (m - 1) := by
        have hadd : ∑ k : α', y' k + 1 = ∑ k : α', y k.1 := by
          rw [← Finset.add_sum_erase _ y' (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun k : α' ↦ y k.1) (Finset.mem_univ i)]
          have her : ∑ k ∈ Finset.univ.erase i, y' k =
              ∑ k ∈ Finset.univ.erase i, y k.1 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [y', (Finset.mem_erase.1 hk).1]
          rw [her]
          simp only [y', ↓reduceIte]
          omega
        omega
      obtain ⟨S', hS'tree, hS'deg⟩ := ih hm2 hα' y' hy'pos hy'sum
      let S : SimpleGraph α :=
        { Adj := fun a b ↦
            (∃ (ha : a ≠ j) (hb : b ≠ j), S'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
              (a = j ∧ b = i.1) ∨ (a = i.1 ∧ b = j)
          symm := ⟨fun a b hab ↦ by
            rcases hab with ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hb, ha, h.symm⟩
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun a ha ↦ by
            rcases ha with ⟨ha1, _, h⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
            · exact S'.loopless.irrefl ⟨a, ha1⟩ h
            · exact i.2 h.symm
            · exact i.2 h.symm⟩ }
      have hSdeg : ∀ [DecidableRel S.Adj] (v : α), S.degree v = y v := by
        intro _ v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hvj : v = j
        · rw [hvj]
          have hset : S.neighborFinset j = {i.1} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro (⟨hjj, _, _⟩ | ⟨_, rfl⟩ | ⟨hji, _⟩)
              · exact absurd rfl hjj
              · rfl
              · exact absurd hji.symm i.2
            · rintro rfl
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [hset, Finset.card_singleton, hj]
        · by_cases hvi : v = i.1
          · rw [hvi]
            have hset : S.neighborFinset i.1 =
                insert j ((S'.neighborFinset i).map
                  ⟨Subtype.val, Subtype.val_injective⟩) := by
              ext w
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro (⟨_, hwj, hadj⟩ | ⟨hij, _⟩ | ⟨_, rfl⟩)
                · right; exact ⟨⟨w, hwj⟩, hadj, rfl⟩
                · exact absurd hij i.2
                · left; rfl
              · rintro (rfl | ⟨⟨w', hw'⟩, hadj, rfl⟩)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inl ⟨i.2, hw', hadj⟩
            have hjnot : j ∉ (S'.neighborFinset i).map
                ⟨Subtype.val, Subtype.val_injective⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro k _ hk
              exact k.2 hk
            rw [hset, Finset.card_insert_of_notMem hjnot, Finset.card_map,
              SimpleGraph.card_neighborFinset_eq_degree, hS'deg i]
            simp only [y', ↓reduceIte]
            omega
          · have hset : S.neighborFinset v =
                (S'.neighborFinset ⟨v, hvj⟩).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
              ext w
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro (⟨_, hwj, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact ⟨⟨w, hwj⟩, hadj, rfl⟩
                · exact absurd h1 hvj
                · exact absurd h1 hvi
              · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
                exact Or.inl ⟨hvj, hw', hadj⟩
            rw [hset, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
              hS'deg ⟨v, hvj⟩]
            have hne : (⟨v, hvj⟩ : α') ≠ i := fun h ↦ hvi (congrArg Subtype.val h)
            simp [y', hne]
      have hSconn : S.Connected := by
        have : Nonempty α := ⟨j⟩
        have hreach_i : ∀ v : α, S.Reachable v i.1 := by
          intro v
          by_cases hvj : v = j
          · subst hvj
            exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · have hlift : ∀ {a b : α'}, S'.Reachable a b → S.Reachable a.1 b.1 := by
              intro a b hr
              obtain ⟨p⟩ := hr
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons a b c hab _ ih =>
                exact (SimpleGraph.Adj.reachable (Or.inl ⟨a.2, b.2, hab⟩)).trans ih
            exact hlift (hS'tree.connected ⟨v, hvj⟩ i)
        exact ⟨fun u v ↦ (hreach_i u).trans (hreach_i v).symm⟩
      refine ⟨S, ?_, hSdeg⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hSconn, ?_⟩
      have hhand : ∑ v : α, S.degree v = 2 * S.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges S
      have hsum_deg : ∑ v : α, S.degree v = 2 * m := by
        have hcongr : ∑ v : α, S.degree v = ∑ v : α, y v :=
          Finset.sum_congr rfl fun v _ ↦ hSdeg v
        rw [hcongr, hysum]
        omega
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, hα]
      omega

/-- **Lemma 2.3 (`lemma:spanning-tree`)**: For any finite type `ι` with `d = |ι| ≥ 2` and positive
degrees `x : ι → ℕ` summing to `2(d - 1)`, there exists a tree `S` on `ι` with `S.degree i = x i`
for every `i : ι`. -/
theorem exists_tree_of_degree_seq {ι : Type u} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℕ) (hpos : ∀ i, 1 ≤ x i)
    (hsum : ∑ i : ι, x i = 2 * (Fintype.card ι - 1)) :
    ∃ (S : SimpleGraph ι), S.IsTree ∧
      ∀ [DecidableRel S.Adj] (i : ι), S.degree i = x i :=
  exists_tree_of_degree_seq_aux (Fintype.card ι) hcard rfl x hpos hsum

end SpanningTree

section JunctionGraphConstruction

/-- Count of occurrences of `i` as an endpoint of pairs in a list `R` of ordered pairs. -/
def pairListDeg {ι : Type*} [DecidableEq ι] (R : List (ι × ι)) (i : ι) : ℕ :=
  (R.filter (fun p ↦ p.1 = i)).length + (R.filter (fun p ↦ p.2 = i)).length

/-- Unfolding formula for `pairListDeg`. -/
theorem pairListDeg_eq {ι : Type*} [DecidableEq ι] (R : List (ι × ι)) (i : ι) :
    pairListDeg R i =
      (R.filter (fun p ↦ p.1 = i)).length + (R.filter (fun p ↦ p.2 = i)).length := by rfl

/-- Empty pair list has degree `0` at every vertex. -/
theorem pairListDeg_nil {ι : Type*} [DecidableEq ι] (i : ι) :
    pairListDeg ([] : List (ι × ι)) i = 0 := by rfl

/-- Degree update when consing an edge `(a, b)` onto a pair list `R`. -/
theorem pairListDeg_cons {ι : Type*} [DecidableEq ι] (a b : ι) (R : List (ι × ι)) (i : ι) :
    pairListDeg ((a, b) :: R) i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) + pairListDeg R i := by
  unfold pairListDeg
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] <;> omega

/-- **Algorithm 1 (`alg:junction-graph`) loop invariant and decomposition**: Given `d = |ι| ≥ 2`
and vertex counts `x : ι → ℕ` satisfying `(C1)`--`(C4)`, the greedy reduction loop extracts a list
`R` of `(∑ x_i - 2(d - 1)) / 2` non-loop redundant edges and residual degrees `x'` satisfying
`x' i ≥ 1`, `∑ x' i = 2(d - 1)`, and `x' i + pairListDeg R i = x i`. -/
theorem exists_redundant_edges_and_tree_degrees {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℕ)
    (hc1 : ∀ i, 1 ≤ x i)
    (hc2 : Even (∑ i : ι, x i))
    (hc3 : ∀ i, x i ≤ ∑ j ∈ Finset.univ.erase i, x j)
    (hc4 : 2 * (Fintype.card ι - 1) ≤ ∑ i : ι, x i) :
    ∃ (R : List (ι × ι)) (x' : ι → ℕ),
      (∀ p ∈ R, p.1 ≠ p.2) ∧
      (∀ i, 1 ≤ x' i) ∧
      (∑ i : ι, x' i = 2 * (Fintype.card ι - 1)) ∧
      (∀ i, x' i + pairListDeg R i = x i) ∧
      2 * R.length + 2 * (Fintype.card ι - 1) = ∑ i : ι, x i := by
  have haux : ∀ k : ℕ, ∀ (y : ι → ℕ),
      (∀ i, 1 ≤ y i) →
      Even (∑ i : ι, y i) →
      (∀ i, y i ≤ ∑ j ∈ Finset.univ.erase i, y j) →
      ∑ i : ι, y i = 2 * (Fintype.card ι - 1) + 2 * k →
      ∃ (R : List (ι × ι)) (x' : ι → ℕ),
        (∀ p ∈ R, p.1 ≠ p.2) ∧
        (∀ i, 1 ≤ x' i) ∧
        (∑ i : ι, x' i = 2 * (Fintype.card ι - 1)) ∧
        (∀ i, x' i + pairListDeg R i = y i) ∧
        R.length = k := by
    intro k
    induction k with
    | zero =>
      intro y hy1 _ _ hysum
      refine ⟨[], y, by simp, hy1, by omega, fun i ↦ by simp [pairListDeg_nil], rfl⟩
    | succ k ih =>
      intro y hy1 hy2 hy3 hysum
      have hne_univ : (Finset.univ : Finset ι).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_univ]; omega)
      obtain ⟨ia, _, hia_max⟩ := Finset.exists_max_image Finset.univ y hne_univ
      have hne_er : (Finset.univ.erase ia).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ ia), Finset.card_univ]
        omega
      obtain ⟨ib, hib_mem, hib_max⟩ := Finset.exists_max_image (Finset.univ.erase ia) y hne_er
      have hba : ib ≠ ia := (Finset.mem_erase.1 hib_mem).1
      have hab : ia ≠ ib := hba.symm
      have hia_ge2 : 2 ≤ y ia := by
        by_contra hlt
        have hle1 : ∀ i : ι, y i ≤ 1 := fun i ↦ by
          have := hia_max i (Finset.mem_univ i); omega
        have hsum_le : ∑ i : ι, y i ≤ Fintype.card ι := by
          calc
            ∑ i : ι, y i ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
            _ = Fintype.card ι := by simp
        omega
      have hib_ge2 : 2 ≤ y ib := by
        by_contra hlt
        have hle1 : ∀ i ∈ Finset.univ.erase ia, y i ≤ 1 := fun i hi ↦ by
          have := hib_max i hi; omega
        have hsum_er_le : ∑ i ∈ Finset.univ.erase ia, y i ≤ Fintype.card ι - 1 := by
          calc
            ∑ i ∈ Finset.univ.erase ia, y i
                ≤ ∑ _i ∈ Finset.univ.erase ia, 1 := Finset.sum_le_sum fun i hi ↦ hle1 i hi
            _ = (Finset.univ.erase ia).card := by simp
            _ = Fintype.card ι - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ ia), Finset.card_univ]
        have hsplit : y ia + ∑ i ∈ Finset.univ.erase ia, y i = ∑ i : ι, y i :=
          Finset.add_sum_erase _ _ (Finset.mem_univ ia)
        have h3 := hy3 ia
        omega
      let y' : ι → ℕ := fun i ↦ if i = ia ∨ i = ib then y i - 1 else y i
      have hy'1 : ∀ i, 1 ≤ y' i := by
        intro i
        dsimp [y']
        split_ifs with h
        · rcases h with rfl | rfl <;> omega
        · exact hy1 i
      have hy'sum_add : ∑ i : ι, y' i + 2 = ∑ i : ι, y i := by
        have ha_split : ∑ i : ι, y' i = y' ia + ∑ i ∈ Finset.univ.erase ia, y' i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ ia)).symm
        have hb_split : ∑ i ∈ Finset.univ.erase ia, y' i =
            y' ib + ∑ i ∈ (Finset.univ.erase ia).erase ib, y' i :=
          (Finset.add_sum_erase _ _ hib_mem).symm
        have hy_split : ∑ i : ι, y i =
            y ia + (y ib + ∑ i ∈ (Finset.univ.erase ia).erase ib, y i) := by
          rw [Finset.add_sum_erase _ _ hib_mem, Finset.add_sum_erase _ _ (Finset.mem_univ ia)]
        have hrest : ∑ i ∈ (Finset.univ.erase ia).erase ib, y' i =
            ∑ i ∈ (Finset.univ.erase ia).erase ib, y i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_b : i ≠ ib := (Finset.mem_erase.1 hi).1
          have hi_a : i ≠ ia := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [y', hi_a, hi_b]
        rw [ha_split, hb_split, hrest, hy_split]
        simp only [y', true_or, or_true, ↓reduceIte]
        omega
      have hy'sum : ∑ i : ι, y' i = 2 * (Fintype.card ι - 1) + 2 * k := by omega
      have hy'2 : Even (∑ i : ι, y' i) := by
        rw [hy'sum]
        exact ⟨(Fintype.card ι - 1) + k, by omega⟩
      have hy'3 : ∀ i, y' i ≤ ∑ j ∈ Finset.univ.erase i, y' j := by
        intro i
        have htot : y' i + ∑ j ∈ Finset.univ.erase i, y' j = ∑ j : ι, y' j :=
          Finset.add_sum_erase _ _ (Finset.mem_univ i)
        have htot_y : y i + ∑ j ∈ Finset.univ.erase i, y j = ∑ j : ι, y j :=
          Finset.add_sum_erase _ _ (Finset.mem_univ i)
        by_cases hia : i = ia
        · rw [hia] at htot htot_y ⊢
          have h3 := hy3 ia
          have hy'a : y' ia = y ia - 1 := by simp [y']
          rw [hy'a] at htot ⊢
          omega
        · by_cases hib : i = ib
          · rw [hib] at htot htot_y ⊢
            have h3 := hy3 ib
            have hy'b : y' ib = y ib - 1 := by simp [y']
            rw [hy'b] at htot ⊢
            omega
          · have ha_in : ia ∈ Finset.univ.erase i :=
              Finset.mem_erase.2 ⟨Ne.symm hia, Finset.mem_univ _⟩
            have hb_in : ib ∈ (Finset.univ.erase i).erase ia :=
              Finset.mem_erase.2 ⟨hba, Finset.mem_erase.2 ⟨Ne.symm hib, Finset.mem_univ _⟩⟩
            have hsum_er_ge : y ia + y ib ≤ ∑ j ∈ Finset.univ.erase i, y j := by
              rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
              omega
            have hi_le_b : y i ≤ y ib :=
              hib_max i (Finset.mem_erase.2 ⟨hia, Finset.mem_univ _⟩)
            have hy'i : y' i = y i := by simp [y', hia, hib]
            rw [hy'i] at htot ⊢
            omega
      obtain ⟨R', x', hR'ne, hx'1, hx'sum, hx'deg, hR'len⟩ := ih y' hy'1 hy'2 hy'3 hy'sum
      refine ⟨(ia, ib) :: R', x', ?_, hx'1, hx'sum, ?_, by simp [hR'len]⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hab
        · exact hR'ne p hp'
      · intro i
        rw [pairListDeg_cons]
        have hdeg := hx'deg i
        dsimp [y'] at hdeg
        by_cases hia : i = ia
        · rw [hia] at hdeg ⊢
          simp only [↓reduceIte, hba, true_or] at hdeg ⊢
          omega
        · by_cases hib : i = ib
          · rw [hib] at hdeg ⊢
            simp only [↓reduceIte, hab, or_true] at hdeg ⊢
            omega
          · have h1 : ¬ (ia = i) := Ne.symm hia
            have h2 : ¬ (ib = i) := Ne.symm hib
            simp only [h1, h2, ↓reduceIte, hia, hib, or_self] at hdeg ⊢
            omega
  rcases hc2 with ⟨t, ht⟩
  have hk_eq : ∑ i : ι, x i =
      2 * (Fintype.card ι - 1) + 2 * (t - (Fintype.card ι - 1)) := by omega
  obtain ⟨R, x', hRne, hx'1, hx'sum, hx'deg, hRlen⟩ :=
    haux (t - (Fintype.card ι - 1)) x hc1 ⟨t, ht⟩ hc3 hk_eq
  exact ⟨R, x', hRne, hx'1, hx'sum, hx'deg, by omega⟩

/-- Converts a list of ordered pairs on `ι` into a `Combinatorics.Multigraph` on `ι`
with edge set `Fin L.length`. -/
def multigraphOfPairList {ι : Type*} (L : List (ι × ι)) :
    Combinatorics.Multigraph ι (Fin L.length) where
  ends k := s(L[k.val].1, L[k.val].2)

/-- Endpoint formula for `multigraphOfPairList`. -/
theorem multigraphOfPairList_ends {ι : Type*} (L : List (ι × ι)) (k : Fin L.length) :
    (multigraphOfPairList L).ends k = s(L[k.val].1, L[k.val].2) := by rfl

/-- `multigraphOfPairList L` is loopless whenever every pair in `L` has distinct endpoints. -/
theorem multigraphOfPairList_isLoopless {ι : Type*} (L : List (ι × ι))
    (hne : ∀ p ∈ L, p.1 ≠ p.2) :
    (multigraphOfPairList L).IsLoopless := by
  rw [Combinatorics.Multigraph.isLoopless_iff]
  intro k hdiag
  rw [multigraphOfPairList_ends, Sym2.mk_isDiag_iff] at hdiag
  exact hne L[k.val] (List.getElem_mem k.isLt) hdiag

/-- The vertex degree in `multigraphOfPairList L` equals `pairListDeg L`. -/
theorem multigraphOfPairList_vertexDegree {ι : Type*} [DecidableEq ι] (L : List (ι × ι)) (i : ι) :
    (multigraphOfPairList L).vertexDegree i = pairListDeg L i := by
  classical
  rw [(multigraphOfPairList L).vertexDegree_def]
  have hinc : ∀ k : Fin L.length,
      (multigraphOfPairList L).edgeIncidenceCount i k =
        (if L[k.val].1 = i then 1 else 0) + (if L[k.val].2 = i then 1 else 0) := by
    intro k
    have hlink : (multigraphOfPairList L).IsLink k L[k.val].1 L[k.val].2 := by
      rw [Combinatorics.Multigraph.isLink_iff, multigraphOfPairList_ends]
    exact (multigraphOfPairList L).edgeIncidenceCount_of_isLink hlink i
  simp_rw [hinc, Finset.sum_add_distrib]
  unfold pairListDeg
  have hcnt : ∀ (f : ι × ι → Bool),
      ∑ k : Fin L.length, (if f L[k.val] then 1 else 0) = (L.filter f).length := by
    intro f
    have hof : L = List.ofFn (fun k : Fin L.length ↦ L[k.val]) := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [hof]
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext k
    simp
  have h1 := hcnt (fun p ↦ decide (p.1 = i))
  have h2 := hcnt (fun p ↦ decide (p.2 = i))
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2]

/-- **Lemma 2.4 (`lemma:junction-graph`)**: Given `d = |ι| ≥ 2` and counts `x : ι → ℕ` satisfying
`(C1)`--`(C4)`, there exists a list `L` of non-loop edges realizing a connected loopless multigraph
on `ι` with vertex degrees `x`. -/
theorem exists_junctionGraph_pairList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℕ)
    (hc1 : ∀ i, 1 ≤ x i)
    (hc2 : Even (∑ i : ι, x i))
    (hc3 : ∀ i, x i ≤ ∑ j ∈ Finset.univ.erase i, x j)
    (hc4 : 2 * (Fintype.card ι - 1) ≤ ∑ i : ι, x i) :
    ∃ L : List (ι × ι),
      (∀ p ∈ L, p.1 ≠ p.2) ∧
      (multigraphOfPairList L).toSimpleGraph.Connected ∧
      (∀ i : ι, (multigraphOfPairList L).vertexDegree i = x i) ∧
      2 * L.length = ∑ i : ι, x i := by
  classical
  obtain ⟨R, x', hRne, hx'1, hx'sum, hx'deg, hRlen⟩ :=
    exists_redundant_edges_and_tree_degrees hcard x hc1 hc2 hc3 hc4
  obtain ⟨S, hStree, hSdeg⟩ := exists_tree_of_degree_seq hcard x' hx'1 hx'sum
  have hchoose : ∀ e : S.edgeSet, ∃ p : ι × ι, s(p.1, p.2) = e.1 ∧ p.1 ≠ p.2 := by
    intro e
    rcases e with ⟨e, he⟩
    rcases e with ⟨a, b⟩
    exact ⟨(a, b), rfl, S.ne_of_adj he⟩
  choose orient horient_eq horient_ne using hchoose
  let SList : List (ι × ι) := (Finset.univ : Finset S.edgeSet).toList.map orient
  have hSList_ne : ∀ p ∈ SList, p.1 ≠ p.2 := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨e, _, rfl⟩
    exact horient_ne e
  have hSList_deg : ∀ i : ι, pairListDeg SList i = S.degree i := by
    intro i
    rw [← multigraphOfPairList_vertexDegree]
    have h1 : (multigraphOfPairList SList).vertexDegree i =
        ∑ e : S.edgeSet, (if i ∈ (e.1 : Sym2 ι) then 1 else 0) := by
      rw [(multigraphOfPairList SList).vertexDegree_def]
      have hlen : SList.length = (Finset.univ : Finset S.edgeSet).toList.length :=
        List.length_map _
      have hnodup : (Finset.univ : Finset S.edgeSet).toList.Nodup := Finset.nodup_toList _
      let eqv : Fin SList.length ≃ S.edgeSet :=
        { toFun := fun k ↦ (Finset.univ : Finset S.edgeSet).toList[k.val]'(hlen ▸ k.isLt)
          invFun := fun e ↦
            ⟨(Finset.univ : Finset S.edgeSet).toList.idxOf e,
              hlen ▸ List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))⟩
          left_inv := fun k ↦ by
            ext
            exact List.Nodup.idxOf_getElem hnodup k.val (hlen ▸ k.isLt)
          right_inv := fun e ↦ by
            exact List.getElem_idxOf (List.idxOf_lt_length_of_mem
              (Finset.mem_toList.2 (Finset.mem_univ e))) }
      refine Fintype.sum_equiv eqv _ _ fun k ↦ ?_
      have hget : SList[k.val] = orient (eqv k) := by
        simp [SList, eqv]
      have hends : (multigraphOfPairList SList).ends k = (eqv k).1 := by
        rw [multigraphOfPairList_ends, hget]
        exact horient_eq (eqv k)
      rw [(multigraphOfPairList SList).edgeIncidenceCount_def, hends]
      have hndiag : (eqv k).1 ≠ s(i, i) := by
        intro heq
        have hdiag : ((eqv k).1 : Sym2 ι).IsDiag := heq ▸ Sym2.mk_isDiag_iff.2 rfl
        exact S.not_isDiag_of_mem_edgeSet (eqv k).2 hdiag
      simp [hndiag]
    rw [h1, ← SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij
      (fun (e : S.edgeSet) (he : e ∈ Finset.univ.filter (fun e : S.edgeSet ↦ i ∈ (e.1 : Sym2 ι))) ↦
        Sym2.Mem.other (Finset.mem_filter.1 he).2) ?_ ?_ ?_
    · intro e he
      have him : i ∈ (e.1 : Sym2 ι) := (Finset.mem_filter.1 he).2
      rw [SimpleGraph.mem_neighborFinset]
      have hEq : s(i, Sym2.Mem.other him) = e.1 := Sym2.other_spec him
      have hadj : s(i, Sym2.Mem.other him) ∈ S.edgeSet := hEq.symm ▸ e.2
      exact hadj
    · intro e₁ he₁ e₂ he₂ hEq
      have h1m : i ∈ (e₁.1 : Sym2 ι) := (Finset.mem_filter.1 he₁).2
      have h2m : i ∈ (e₂.1 : Sym2 ι) := (Finset.mem_filter.1 he₂).2
      apply Subtype.ext
      rw [← Sym2.other_spec h1m, ← Sym2.other_spec h2m, hEq]
    · intro w hw
      have hiw : S.Adj i w := (SimpleGraph.mem_neighborFinset S i w).1 hw
      let e : S.edgeSet := ⟨s(i, w), hiw⟩
      have him : i ∈ (e.1 : Sym2 ι) := Sym2.mem_mk_left i w
      refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, him⟩, ?_⟩
      have hspec : s(i, Sym2.Mem.other him) = s(i, w) := Sym2.other_spec him
      rcases Sym2.eq_iff.1 hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (S.ne_of_adj hiw)
  let L := R ++ SList
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hR | hS
    · exact hRne p hR
    · exact hSList_ne p hS
  · have hle : S ≤ (multigraphOfPairList L).toSimpleGraph := by
      intro a b hab
      rw [(multigraphOfPairList L).toSimpleGraph_adj, (multigraphOfPairList L).adj_iff]
      refine ⟨S.ne_of_adj hab, ?_⟩
      let e : S.edgeSet := ⟨s(a, b), hab⟩
      have hmem : orient e ∈ SList :=
        List.mem_map.2 ⟨e, Finset.mem_toList.2 (Finset.mem_univ e), rfl⟩
      have hmemL : orient e ∈ L := List.mem_append_right R hmem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
      refine ⟨⟨idx, hidx⟩, ?_⟩
      rw [multigraphOfPairList_ends, hget]
      exact horient_eq e
    exact hStree.connected.mono hle
  · intro i
    rw [multigraphOfPairList_vertexDegree]
    have hdeg_app : pairListDeg (R ++ SList) i = pairListDeg R i + pairListDeg SList i := by
      unfold pairListDeg
      simp only [List.filter_append, List.length_append]
      omega
    rw [hdeg_app, hSList_deg i, hSdeg i, add_comm]
    exact hx'deg i
  · have hSlen : SList.length = Fintype.card ι - 1 := by
      have h1 : SList.length = Fintype.card S.edgeSet := by
        simp [SList]
      have h2 : Nat.card S.edgeSet + 1 = Nat.card ι :=
        (SimpleGraph.isTree_iff_connected_and_card.1 hStree).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
      omega
    simp only [L, List.length_append, hSlen]
    omega

/-- **Lemma 2.4 (`lemma:junction-graph`)** specialized to a vertex `v` of a graph `G` with
minimum degree at least `2` and a local threading `x`. -/
theorem exists_junctionGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x) (v : V) (hdv : 2 ≤ G.degree v) :
    ∃ L : List (G.neighborSet v × G.neighborSet v),
      (∀ p ∈ L, p.1 ≠ p.2) ∧
      (multigraphOfPairList L).toSimpleGraph.Connected ∧
      (∀ u : G.neighborSet v, (multigraphOfPairList L).vertexDegree u = x s(u.1, v)) ∧
      2 * L.length = ∑ u ∈ G.neighborFinset v, x s(u, v) := by
  classical
  have hcard : 2 ≤ Fintype.card (G.neighborSet v) := by
    have hEq : Fintype.card (G.neighborSet v) = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Set.toFinset_card (G.neighborSet v)).symm
    omega
  let xv : G.neighborSet v → ℕ := fun u ↦ x s(u.1, v)
  have hsum_eq : ∑ u : G.neighborSet v, xv u = ∑ u ∈ G.neighborFinset v, x s(u, v) := by
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hc1 : ∀ u : G.neighborSet v, 1 ≤ xv u := fun u ↦ hx.c1 u.1 v u.2.symm
  have hc2 : Even (∑ u : G.neighborSet v, xv u) := hsum_eq ▸ hx.c2 v
  have hc3 : ∀ u : G.neighborSet v, xv u ≤ ∑ w ∈ Finset.univ.erase u, xv w := by
    intro u
    have her : ∑ w ∈ Finset.univ.erase u, xv w =
        ∑ w ∈ (G.neighborFinset v).erase u.1, x s(w, v) := by
      refine Finset.sum_bij (fun w _ ↦ w.1)
        (fun w hw ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hw).1 (Subtype.ext h),
          (SimpleGraph.mem_neighborFinset G v w.1).2 w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)⟩,
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hw).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [her]
    exact hx.c3 u.1 v u.2.symm
  have hc4 : 2 * (Fintype.card (G.neighborSet v) - 1) ≤ ∑ u : G.neighborSet v, xv u := by
    have hEq : Fintype.card (G.neighborSet v) = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Set.toFinset_card (G.neighborSet v)).symm
    rw [hEq, hsum_eq]
    exact hx.c4 v
  obtain ⟨L, hne, hconn, hdeg, hlen⟩ :=
    exists_junctionGraph_pairList hcard xv hc1 hc2 hc3 hc4
  exact ⟨L, hne, hconn, hdeg, hsum_eq ▸ hlen⟩

end JunctionGraphConstruction

end Papers.arxiv_2309_10122
