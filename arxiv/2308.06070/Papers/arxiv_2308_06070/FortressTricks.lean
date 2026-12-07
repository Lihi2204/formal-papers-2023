module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06070.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fortress Extension Tricks and Space-Limitation Facts for Moulds

Formalization of the fortress extension lemmas and mould space-limitation facts from Tomasz
Łuczak, Joanna Polcyn, and Christian Reiher, *The next case of Andrásfai's conjecture*
(`arXiv:2308.06070`), proven under standard Lean axioms:
- `exists_fortress_disjoint_and_adj_of_edge` (Lemma 3.4 / `cl:1`);
- `exists_fortress_adj_and_adj_of_edge` (Corollary 3.5 / `cor:n`);
- `card_low_degree_lt` (Lemma 3.6 / `lem:q`);
- `ramseyTuranNumber_succ_lt` (Equation `(3.2)` / `eq:44`);
- `exists_fortress_disjoint_of_card_ge_pred` (Lemma 3.7 / `cl:62`);
- `Mould.exists_adj_of_edge_triple` (Fact 4.2 / `f:edge`);
- `Mould.exists_adj_of_claw_mould` (Fact 4.3 / `f:claw`).
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph

/-! ### Section 3: Vertex-Addition Tricks and Low-Degree Bound -/

/-- Auxiliary: degree written as an indicator sum over all vertices. -/
private theorem degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    G.degree w = ∑ z : V, if G.Adj w z then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext z
  simp [SimpleGraph.mem_neighborFinset]

/-- Auxiliary: cardinality of a finset written as an indicator sum over `Fintype`. -/
private theorem sum_ite_mem_eq_card {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    (∑ u : V, if u ∈ A then (1 : ℕ) else 0) = A.card := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- Lemma 3.4 (`cl:1`): For a minimal counterexample `(n, s)`, an extremal graph `G ∈ 𝔈(n, s)`,
an edge `XY` of the fortress `fortress G s`, and an independent set `C` in `G` with
`|C| > 4n - 10s`, there exists a fortress vertex `Z` disjoint from `C` and adjacent to `X` or `Y`
in `fortress G s`. -/
theorem exists_fortress_disjoint_and_adj_of_edge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {X Y : { X : Finset V // G.IsNIndepSet s X }}
    (hXY : (fortress G s).Adj X Y)
    {C : Finset V} (hC_ind : G.IsIndepSet (C : Set V))
    (hC_card : 4 * Fintype.card V - 10 * s < C.card) :
    ∃ Z : { X : Finset V // G.IsNIndepSet s X },
      Disjoint C Z.1 ∧ ((fortress G s).Adj X Z ∨ (fortress G s).Adj Y Z) := by
  classical
  set n := Fintype.card V
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have hhi : 8 * s < 3 * n := hmin.eight_mul_lt_three_mul
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  -- Build `Gplus` on `V ⊕ Fin 3` by attaching `0` to `X`, `1` to `Y`, `2` to `C`, and edge `0-1`.
  let adj : (V ⊕ Fin 3) → (V ⊕ Fin 3) → Prop
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr i =>
        (i = 0 ∧ u ∈ X.1) ∨ (i = 1 ∧ u ∈ Y.1) ∨ (i = 2 ∧ u ∈ C)
    | Sum.inr i, Sum.inl u =>
        (i = 0 ∧ u ∈ X.1) ∨ (i = 1 ∧ u ∈ Y.1) ∨ (i = 2 ∧ u ∈ C)
    | Sum.inr i, Sum.inr j =>
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  let Gplus : SimpleGraph (V ⊕ Fin 3) :=
    { Adj := adj
      symm := ⟨by
        rintro (u | i) (v | j) h
        · exact h.symm
        · exact h
        · exact h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [adj]⟩
      loopless := ⟨by
        rintro (u | i) h
        · exact G.loopless.irrefl u h
        · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  have hnot_two_inl : ∀ (u v : V) (i : Fin 3),
      Gplus.Adj (Sum.inl u) (Sum.inl v) →
      Gplus.Adj (Sum.inl u) (Sum.inr i) →
      Gplus.Adj (Sum.inl v) (Sum.inr i) → False := by
    intro u v i huv hui hvi
    have huv' : G.Adj u v := huv
    rcases hui with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
      rcases hvi with ⟨h1, hv⟩ | ⟨h1, hv⟩ | ⟨h1, hv⟩
    · exact X.2.1 hu hv huv'.ne huv'
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact Y.2.1 hu hv huv'.ne huv'
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact hC_ind hu hv huv'.ne huv'
  have hnot_one_inl : ∀ (u : V) (i j : Fin 3),
      Gplus.Adj (Sum.inl u) (Sum.inr i) →
      Gplus.Adj (Sum.inl u) (Sum.inr j) →
      Gplus.Adj (Sum.inr i) (Sum.inr j) → False := by
    intro u i j hui huj hij
    have hdisj_XY : Disjoint X.1 Y.1 := (fortress_adj.mp hXY).2
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have huX : u ∈ X.1 := by simpa [Gplus, adj] using hui
      have huY : u ∈ Y.1 := by simpa [Gplus, adj] using huj
      exact Finset.disjoint_left.mp hdisj_XY huX huY
    · have huY : u ∈ Y.1 := by simpa [Gplus, adj] using hui
      have huX : u ∈ X.1 := by simpa [Gplus, adj] using huj
      exact Finset.disjoint_left.mp hdisj_XY huX huY
  have hcf_plus : Gplus.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have hab' : Gplus.Adj a b := ht.1 (by simp) (by simp) hab
    have hac' : Gplus.Adj a c := ht.1 (by simp) (by simp) hac
    have hbc' : Gplus.Adj b c := ht.1 (by simp) (by simp) hbc
    rcases a with a | i <;> rcases b with b | j <;> rcases c with c | k
    · have htri : G.IsNClique 3 ({a, b, c} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hab'
          · exact hac'
          · exact hab'.symm
          · exact absurd rfl huv
          · exact hbc'
          · exact hac'.symm
          · exact hbc'.symm
          · exact absurd rfl huv
        · have hab_v : a ≠ b := fun h ↦ hab (congrArg Sum.inl h)
          have hac_v : a ≠ c := fun h ↦ hac (congrArg Sum.inl h)
          have hbc_v : b ≠ c := fun h ↦ hbc (congrArg Sum.inl h)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbc_v]
          · simp [hab_v, hac_v]
      exact hcf {a, b, c} htri
    · exact hnot_two_inl a b k hab' hac' hbc'
    · exact hnot_two_inl a c j hac' hab' hbc'.symm
    · exact hnot_one_inl a j k hab' hac' hbc'
    · exact hnot_two_inl b c i hbc' hab'.symm hac'.symm
    · exact hnot_one_inl b i k hab'.symm hbc' hac'
    · exact hnot_one_inl c i j hac'.symm hbc'.symm hab'
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Gplus, adj] at hab' hac' hbc'
  -- Compute `#Gplus.edgeFinset` via the handshake lemma.
  have hedges_plus : #Gplus.edgeFinset = #G.edgeFinset + X.1.card + Y.1.card + C.card + 1 := by
    have hsum_plus : ∑ w : V ⊕ Fin 3, Gplus.degree w = 2 * #Gplus.edgeFinset :=
      Gplus.sum_degrees_eq_twice_card_edges
    have hsum_G : ∑ u : V, G.degree u = 2 * #G.edgeFinset :=
      G.sum_degrees_eq_twice_card_edges
    have hcalc :
        ∑ w : V ⊕ Fin 3, Gplus.degree w =
          (∑ u : V, G.degree u) + 2 * X.1.card + 2 * Y.1.card + 2 * C.card + 2 := by
      have h1 : (∑ u : V, ∑ v : V, if Gplus.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) =
          ∑ u : V, G.degree u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [degree_eq_sum_ite G u]
      have h2 : (∑ u : V, ∑ j : Fin 3, if Gplus.Adj (Sum.inl u) (Sum.inr j) then 1 else 0) =
          X.1.card + Y.1.card + C.card := by
        simp only [Fin.sum_univ_three, Gplus, adj, Fin.isValue, Fin.reduceEq, false_and,
          true_and, false_or, or_false]
        simp only [Finset.sum_add_distrib, sum_ite_mem_eq_card]
      have h3 : (∑ i : Fin 3, ∑ v : V, if Gplus.Adj (Sum.inr i) (Sum.inl v) then 1 else 0) =
          X.1.card + Y.1.card + C.card := by
        simp only [Fin.sum_univ_three, Gplus, adj, Fin.isValue, Fin.reduceEq, false_and,
          true_and, false_or, or_false]
        simp only [sum_ite_mem_eq_card]
      have h4 : (∑ i : Fin 3, ∑ j : Fin 3, if Gplus.Adj (Sum.inr i) (Sum.inr j) then 1 else 0) =
          2 := by
        simp only [Fin.sum_univ_three, Gplus, adj]
        simp
      calc
        ∑ w : V ⊕ Fin 3, Gplus.degree w
            = ((∑ u : V, ∑ v : V, if Gplus.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) +
                ∑ u : V, ∑ j : Fin 3, if Gplus.Adj (Sum.inl u) (Sum.inr j) then 1 else 0) +
              ((∑ i : Fin 3, ∑ v : V, if Gplus.Adj (Sum.inr i) (Sum.inl v) then 1 else 0) +
                ∑ i : Fin 3, ∑ j : Fin 3, if Gplus.Adj (Sum.inr i) (Sum.inr j) then 1 else 0) := by
              simp_rw [degree_eq_sum_ite Gplus, Fintype.sum_sum_type, Finset.sum_add_distrib]
              congr!
        _ = (∑ u : V, G.degree u) + 2 * X.1.card + 2 * Y.1.card + 2 * C.card + 2 := by
              rw [h1, h2, h3, h4]
              omega
    omega
  -- Apply minimality at `(n + 3, s + 1)` to force `Gplus.indepNum > s + 1`.
  have hδ : delta (n + 3) (s + 1) < delta n s := by
    simp only [delta_def]
    omega
  have hmin_le : (SimpleGraph.ramseyTuranNumber 3 (n + 3) (s + 1) : ℤ) ≤
      SimpleGraph.andrasfaiQuad 4 (n + 3) (s + 1) :=
    hmin.le_of_delta_lt hδ
  have hlt_edges : SimpleGraph.ramseyTuranNumber 3 (n + 3) (s + 1) < #Gplus.edgeFinset := by
    have hg4_n := andrasfaiQuad_four n s
    have hg4_n3 := andrasfaiQuad_four (n + 3) (s + 1)
    have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
      ((isMinCounterexample_def n s).mp hmin).1
    have hXcard : X.1.card = s := X.2.card_eq
    have hYcard : Y.1.card = s := Y.2.card_eq
    have h10s : 10 * s ≤ 4 * n := by omega
    have hC_int : 4 * (n : ℤ) - 10 * (s : ℤ) < (C.card : ℤ) := by
      have : ((4 * n - 10 * s : ℕ) : ℤ) < (C.card : ℤ) := by exact_mod_cast hC_card
      rw [Nat.cast_sub h10s] at this
      push_cast at this
      exact this
    have hplus_int : (#Gplus.edgeFinset : ℤ) =
        (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) + (s : ℤ) + (s : ℤ) + (C.card : ℤ) + 1 := by
      rw [hedges_plus, hedges, hXcard, hYcard]
      push_cast
      ring
    have hquad_diff : SimpleGraph.andrasfaiQuad 4 (n + 3) (s + 1) =
        SimpleGraph.andrasfaiQuad 4 n s + 2 * (s : ℤ) + (4 * (n : ℤ) - 10 * (s : ℤ)) + 2 := by
      rw [hg4_n, hg4_n3]
      push_cast
      ring
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n + 3) (s + 1) : ℤ) < (#Gplus.edgeFinset : ℤ) := by
      linarith
    exact_mod_cast hlt_int
  have hind_gt : s + 1 < Gplus.indepNum := by
    by_contra hle
    push Not at hle
    have hle_edges :
        #Gplus.edgeFinset ≤ SimpleGraph.ramseyTuranNumber 3 (Fintype.card (V ⊕ Fin 3)) (s + 1) :=
      SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf_plus hle
    have hcard_sum : Fintype.card (V ⊕ Fin 3) = n + 3 := by
      simp [n]
    rw [hcard_sum] at hle_edges
    omega
  -- Extract an independent set `Zplus` of size `s + 2` in `Gplus` and decompose it.
  obtain ⟨Zmax, hZmax⟩ := Gplus.exists_isNIndepSet_indepNum
  have hle_Zmax : s + 2 ≤ Zmax.card := by
    rw [hZmax.card_eq]
    omega
  obtain ⟨Zplus, hZplus_sub, hZplus_card⟩ := Finset.exists_subset_card_eq hle_Zmax
  have hZplus_ind : Gplus.IsIndepSet (Zplus : Set (V ⊕ Fin 3)) :=
    hZmax.1.mono (Finset.coe_subset.mpr hZplus_sub)
  let Z : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ Zplus
  let N : Finset (Fin 3) := Finset.univ.filter fun i ↦ Sum.inr i ∈ Zplus
  have hZplus_eq :
      Zplus = Z.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ N.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (u | i) <;> simp [Z, N]
  have hdisj_ZN :
      Disjoint (Z.map ⟨Sum.inl, Sum.inl_injective⟩) (N.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw1 hw2
    obtain ⟨u, _, rfl⟩ := hw1
    obtain ⟨i, _, hi⟩ := hw2
    exact Sum.inl_ne_inr hi.symm
  have hcard_split : Z.card + N.card = s + 2 := by
    have h := congrArg Finset.card hZplus_eq
    rw [hZplus_card, Finset.card_union_of_disjoint hdisj_ZN, Finset.card_map, Finset.card_map] at h
    exact h.symm
  have hZ_ind : G.IsIndepSet (Z : Set V) := by
    intro u hu v hv huv hadj
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp hu).2
    have hv' : Sum.inl v ∈ Zplus := (Finset.mem_filter.mp hv).2
    exact hZplus_ind hu' hv' (fun h ↦ huv (Sum.inl.inj h)) hadj
  have hZ_le : Z.card ≤ s := hZ_ind.card_le_indepNum.trans hind
  have hnot01 : ¬ ((0 : Fin 3) ∈ N ∧ (1 : Fin 3) ∈ N) := by
    rintro ⟨h0, h1⟩
    have h0' : Sum.inr (0 : Fin 3) ∈ Zplus := (Finset.mem_filter.mp h0).2
    have h1' : Sum.inr (1 : Fin 3) ∈ Zplus := (Finset.mem_filter.mp h1).2
    exact hZplus_ind h0' h1' (by simp) (by simp [Gplus, adj])
  have hN_le : N.card ≤ 2 := by
    have hsub : N ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
      intro i _
      fin_cases i <;> simp
    by_cases h0 : (0 : Fin 3) ∈ N
    · have h1 : (1 : Fin 3) ∉ N := fun h1 ↦ hnot01 ⟨h0, h1⟩
      have hsub' : N ⊆ ({0, 2} : Finset (Fin 3)) := by
        intro i hi
        fin_cases i
        · simp
        · exact absurd hi h1
        · simp
      exact (Finset.card_le_card hsub').trans (by decide)
    · have hsub' : N ⊆ ({1, 2} : Finset (Fin 3)) := by
        intro i hi
        fin_cases i
        · exact absurd hi h0
        · simp
        · simp
      exact (Finset.card_le_card hsub').trans (by decide)
  have hZ_card : Z.card = s := by omega
  have hN_card : N.card = 2 := by omega
  have h2_mem : (2 : Fin 3) ∈ N := by
    by_contra h2
    have hsub : N ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      fin_cases i
      · simp
      · simp
      · exact absurd hi h2
    have heq : N = ({0, 1} : Finset (Fin 3)) :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hN_card])
    exact hnot01 ⟨by simp [heq], by simp [heq]⟩
  have h01_mem : (0 : Fin 3) ∈ N ∨ (1 : Fin 3) ∈ N := by
    by_contra hnone
    push Not at hnone
    have hsub : N ⊆ ({2} : Finset (Fin 3)) := by
      intro i hi
      fin_cases i
      · exact absurd hi hnone.1
      · exact absurd hi hnone.2
      · simp
    have hle1 : N.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
    omega
  have hdisj_C : Disjoint C Z := by
    rw [Finset.disjoint_left]
    intro u huC huZ
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp huZ).2
    have h2' : Sum.inr (2 : Fin 3) ∈ Zplus := (Finset.mem_filter.mp h2_mem).2
    exact hZplus_ind hu' h2' (by simp) (by simp [Gplus, adj, huC])
  refine ⟨⟨Z, hZ_ind, hZ_card⟩, hdisj_C, ?_⟩
  rcases h01_mem with h0 | h1
  · left
    rw [fortress_adj_iff_disjoint hs_pos, Finset.disjoint_left]
    intro u huX huZ
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp huZ).2
    have h0' : Sum.inr (0 : Fin 3) ∈ Zplus := (Finset.mem_filter.mp h0).2
    exact hZplus_ind hu' h0' (by simp) (by simp [Gplus, adj, huX])
  · right
    rw [fortress_adj_iff_disjoint hs_pos, Finset.disjoint_left]
    intro u huY huZ
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp huZ).2
    have h1' : Sum.inr (1 : Fin 3) ∈ Zplus := (Finset.mem_filter.mp h1).2
    exact hZplus_ind hu' h1' (by simp) (by simp [Gplus, adj, huY])

/-- Corollary 3.5 (`cor:n`): For a minimal counterexample `(n, s)` and an extremal graph
`G ∈ 𝔈(n, s)`, given an edge `XY` and any vertex `Z` of `fortress G s`, there exists a vertex `T`
of `fortress G s` adjacent to `Z` and adjacent to either `X` or `Y`. -/
theorem exists_fortress_adj_and_adj_of_edge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {X Y : { X : Finset V // G.IsNIndepSet s X }}
    (hXY : (fortress G s).Adj X Y)
    (Z : { X : Finset V // G.IsNIndepSet s X }) :
    ∃ T : { X : Finset V // G.IsNIndepSet s X },
      (fortress G s).Adj Z T ∧ ((fortress G s).Adj X T ∨ (fortress G s).Adj Y T) := by
  have hlo : 4 * Fintype.card V < 11 * s := hmin.four_mul_lt_eleven_mul
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  have hZ_card : 4 * Fintype.card V - 10 * s < Z.1.card := by
    rw [Z.2.card_eq]
    omega
  obtain ⟨T, hdisj, hadj⟩ :=
    exists_fortress_disjoint_and_adj_of_edge hmin hG hXY Z.2.1 hZ_card
  exact ⟨T, (fortress_adj_iff_disjoint hs_pos).mpr hdisj, hadj⟩

/-- Lemma 3.6 (`lem:q`): If `4n < 11s` and `8s < 3n` and `G ∈ 𝔈(n, s)`, then fewer than `3s - n`
vertices of `G` have degree at most `4n - 10s`. -/
theorem card_low_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hhi : 8 * s < 3 * Fintype.card V)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    (Finset.univ.filter fun x : V ↦ G.degree x ≤ 4 * Fintype.card V - 10 * s).card <
      3 * s - Fintype.card V := by
  classical
  set n := Fintype.card V
  set L : Finset V := Finset.univ.filter fun x : V ↦ G.degree x ≤ 4 * n - 10 * s
  set q := L.card
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  -- Lower bound: `g_4(n, s) ≤ e(G)`.
  have hlo_r : (4 : ℝ) / (3 * (4 : ℕ) - 1 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
    have h : 4 * (n : ℝ) < 11 * (s : ℝ) := by exact_mod_cast hlo
    norm_num
    linarith
  have hhi_r : (s : ℝ) ≤ ((4 : ℕ) - 1 : ℝ) / (3 * (4 : ℕ) - 4 : ℝ) * (n : ℝ) := by
    have h : 8 * (s : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hhi
    norm_num
    linarith
  have hg4_le : SimpleGraph.andrasfaiQuad 4 n s ≤ (#G.edgeFinset : ℤ) := by
    rw [hedges]
    exact SimpleGraph.andrasfaiQuad_le_ramseyTuranNumber_three (k := 4) (by omega) hlo_r hhi_r
  -- Upper bound: `2 e(G) = ∑ deg(x) ≤ (n - q) s + q (4n - 10s)`.
  have hsum_deg : ∑ x : V, G.degree x = 2 * #G.edgeFinset :=
    G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : V, G.degree x = (∑ x ∈ L, G.degree x) + ∑ x ∈ Lᶜ, G.degree x := by
    rw [Finset.sum_add_sum_compl]
  have hL_le : ∑ x ∈ L, G.degree x ≤ q * (4 * n - 10 * s) := by
    calc
      ∑ x ∈ L, G.degree x ≤ ∑ _x ∈ L, (4 * n - 10 * s) :=
        Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = q * (4 * n - 10 * s) := by simp [q]
  have hLc_card : Lᶜ.card = n - q := by
    rw [Finset.card_compl]
  have hLc_le : ∑ x ∈ Lᶜ, G.degree x ≤ (n - q) * s := by
    calc
      ∑ x ∈ Lᶜ, G.degree x ≤ ∑ _x ∈ Lᶜ, s :=
        Finset.sum_le_sum fun x _ ↦ (hcf.degree_le_indepNum x).trans hind
      _ = (n - q) * s := by simp [hLc_card]
  have htwo_le : 2 * #G.edgeFinset ≤ (n - q) * s + q * (4 * n - 10 * s) := by
    omega
  -- Compare the quadratic lower bound and degree-sum upper bound in `ℤ`.
  have hqn : q ≤ n := Finset.card_le_univ L
  have h10s : 10 * s ≤ 4 * n := by omega
  have htwo_le_int :
      2 * (#G.edgeFinset : ℤ) ≤
        ((n : ℤ) - (q : ℤ)) * (s : ℤ) + (q : ℤ) * (4 * (n : ℤ) - 10 * (s : ℤ)) := by
    have hcast : (2 * #G.edgeFinset : ℤ) ≤ (((n - q) * s + q * (4 * n - 10 * s) : ℕ) : ℤ) := by
      exact_mod_cast htwo_le
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqn, Nat.cast_sub h10s] at hcast
    push_cast at hcast
    linarith
  have hg4_eq := andrasfaiQuad_four n s
  have hquad_id :
      2 * SimpleGraph.andrasfaiQuad 4 n s =
        (n : ℤ) * (s : ℤ) - (3 * (n : ℤ) - 8 * (s : ℤ)) * (11 * (s : ℤ) - 4 * (n : ℤ)) := by
    rw [hg4_eq]
    ring
  have hprod_le :
      (q : ℤ) * (11 * (s : ℤ) - 4 * (n : ℤ)) ≤
        (3 * (n : ℤ) - 8 * (s : ℤ)) * (11 * (s : ℤ) - 4 * (n : ℤ)) := by
    linarith
  have hpos_d : (0 : ℤ) < 11 * (s : ℤ) - 4 * (n : ℤ) := by omega
  have hq_le : (q : ℤ) ≤ 3 * (n : ℤ) - 8 * (s : ℤ) := by nlinarith
  omega

/-- Equation `(3.2)` (`eq:44`): For any minimal counterexample `(n, s)`,
`ex(n + 1, s) < ex(n, s) + (s - 1)`. -/
theorem ramseyTuranNumber_succ_lt {n s : ℕ} (hmin : IsMinCounterexample n s) :
    SimpleGraph.ramseyTuranNumber 3 (n + 1) s <
      SimpleGraph.ramseyTuranNumber 3 n s + (s - 1) := by
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have hhi : 8 * s < 3 * n := hmin.eight_mul_lt_three_mul
  have hs1 : 1 ≤ s := by
    have := hmin.ge_nineteen_and_seven
    omega
  have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
    ((isMinCounterexample_def n s).mp hmin).1
  have hg4 := andrasfaiQuad_four n s
  by_cases hδ : delta n s ≤ 2
  · have htriv :
        2 * (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) ≤ ((n : ℤ) + 1) * (s : ℤ) := by
      have h := SimpleGraph.two_mul_ramseyTuranNumber_three_le (n + 1) s
      exact_mod_cast h
    have hδ_le : 11 * (s : ℤ) - 4 * (n : ℤ) ≤ 2 := by
      simpa [delta_def] using hδ
    have h3n8s_pos : (0 : ℤ) < 3 * (n : ℤ) - 8 * (s : ℤ) := by omega
    have hmul_le :
        (11 * (s : ℤ) - 4 * (n : ℤ)) * (3 * (n : ℤ) - 8 * (s : ℤ)) ≤
          2 * (3 * (n : ℤ) - 8 * (s : ℤ)) := by
      nlinarith
    have hid :
        ((n : ℤ) + 1) * (s : ℤ) =
          2 * SimpleGraph.andrasfaiQuad 4 n s +
            (11 * (s : ℤ) - 4 * (n : ℤ)) * (3 * (n : ℤ) - 8 * (s : ℤ)) + (s : ℤ) := by
      rw [hg4]
      ring
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) + ((s : ℤ) - 1) := by
      linarith
    have hlt_nat :
        (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) <
          ((SimpleGraph.ramseyTuranNumber 3 n s + (s - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hs1]
      push_cast
      exact hlt_int
    exact_mod_cast hlt_nat
  · have hδ_ge : 3 ≤ 11 * (s : ℤ) - 4 * (n : ℤ) := by
      rw [delta_def] at hδ
      omega
    have hδ' : delta (n + 1) s < delta n s := by
      simp only [delta_def]
      omega
    have hmin_le : (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) ≤
        SimpleGraph.andrasfaiQuad 4 (n + 1) s :=
      hmin.le_of_delta_lt hδ'
    have hg4_succ := andrasfaiQuad_four (n + 1) s
    have hstep :
        SimpleGraph.andrasfaiQuad 4 (n + 1) s =
          SimpleGraph.andrasfaiQuad 4 n s + (s : ℤ) + 6 -
            3 * (11 * (s : ℤ) - 4 * (n : ℤ)) := by
      rw [hg4, hg4_succ]
      push_cast
      ring
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) + ((s : ℤ) - 1) := by
      linarith
    have hlt_nat :
        (SimpleGraph.ramseyTuranNumber 3 (n + 1) s : ℤ) <
          ((SimpleGraph.ramseyTuranNumber 3 n s + (s - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hs1]
      push_cast
      exact hlt_int
    exact_mod_cast hlt_nat

/-- Lemma 3.7 (`cl:62`): For a minimal counterexample `(n, s)`, an extremal graph `G ∈ 𝔈(n, s)`,
and any independent set `Q` of size at least `s - 1`, there exists an independent set `X` of size
`s` disjoint from `Q`. -/
theorem exists_fortress_disjoint_of_card_ge_pred {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {Q : Finset V} (hQ_ind : G.IsIndepSet (Q : Set V)) (hQ_card : s - 1 ≤ Q.card) :
    ∃ X : { X : Finset V // G.IsNIndepSet s X }, Disjoint Q X.1 := by
  classical
  set n := Fintype.card V
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  -- Build `Gplus` on `Option V` by attaching `none` to all vertices of `Q`.
  let adj : Option V → Option V → Prop
    | some u, some v => G.Adj u v
    | some u, none => u ∈ Q
    | none, some u => u ∈ Q
    | none, none => False
  let Gplus : SimpleGraph (Option V) :=
    { Adj := adj
      symm := ⟨by
        rintro (_ | u) (_ | v) h
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (_ | u) h
        · exact h
        · exact G.loopless.irrefl u h⟩ }
  have hcf_plus : Gplus.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have hab' : Gplus.Adj a b := ht.1 (by simp) (by simp) hab
    have hac' : Gplus.Adj a c := ht.1 (by simp) (by simp) hac
    have hbc' : Gplus.Adj b c := ht.1 (by simp) (by simp) hbc
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c
    · exact hab rfl
    · exact hab rfl
    · exact hac rfl
    · exact hQ_ind hab' hac' (fun h ↦ hbc (congrArg some h)) hbc'
    · exact hbc rfl
    · exact hQ_ind hab' hbc' (fun h ↦ hac (congrArg some h)) hac'
    · exact hQ_ind hac' hbc' (fun h ↦ hab (congrArg some h)) hab'
    · have htri : G.IsNClique 3 ({a, b, c} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hab'
          · exact hac'
          · exact hab'.symm
          · exact absurd rfl huv
          · exact hbc'
          · exact hac'.symm
          · exact hbc'.symm
          · exact absurd rfl huv
        · have hab_v : a ≠ b := fun h ↦ hab (congrArg some h)
          have hac_v : a ≠ c := fun h ↦ hac (congrArg some h)
          have hbc_v : b ≠ c := fun h ↦ hbc (congrArg some h)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbc_v]
          · simp [hab_v, hac_v]
      exact hcf {a, b, c} htri
  -- Count edges of `Gplus` via the degree sum.
  have hedges_plus : #Gplus.edgeFinset = #G.edgeFinset + Q.card := by
    have hsum_plus : ∑ w : Option V, Gplus.degree w = 2 * #Gplus.edgeFinset :=
      Gplus.sum_degrees_eq_twice_card_edges
    have hsum_G : ∑ u : V, G.degree u = 2 * #G.edgeFinset :=
      G.sum_degrees_eq_twice_card_edges
    have hcalc : ∑ w : Option V, Gplus.degree w = (∑ u : V, G.degree u) + 2 * Q.card := by
      have hnone_none : (if Gplus.Adj none none then 1 else 0) = 0 := by
        simp [Gplus, adj]
      have hnone_some : (∑ u : V, if Gplus.Adj none (some u) then 1 else 0) = Q.card := by
        simp [Gplus, adj]
      have hsome_some :
          (∑ u : V, ∑ v : V, if Gplus.Adj (some u) (some v) then 1 else 0) =
            ∑ u : V, G.degree u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [degree_eq_sum_ite G u]
      calc
        ∑ w : Option V, Gplus.degree w
            = ((if Gplus.Adj none none then 1 else 0) +
                ∑ u : V, if Gplus.Adj none (some u) then 1 else 0) +
              ((∑ u : V, if Gplus.Adj (some u) none then 1 else 0) +
                ∑ u : V, ∑ v : V, if Gplus.Adj (some u) (some v) then 1 else 0) := by
              simp_rw [degree_eq_sum_ite Gplus, Fintype.sum_option, Finset.sum_add_distrib]
              congr!
        _ = (∑ u : V, G.degree u) + 2 * Q.card := by
              rw [hnone_none, hnone_some, hsome_some]
              omega
    omega
  -- By equation `(3.2)`, `#Gplus.edgeFinset > ex(n + 1, s)`, so `Gplus.indepNum > s`.
  have hlt_edges : SimpleGraph.ramseyTuranNumber 3 (n + 1) s < #Gplus.edgeFinset := by
    have h32 := ramseyTuranNumber_succ_lt hmin
    have hedges' : #G.edgeFinset = SimpleGraph.ramseyTuranNumber 3 n s := hedges
    omega
  have hind_gt : s < Gplus.indepNum := by
    by_contra hle
    push Not at hle
    have hle_edges :
        #Gplus.edgeFinset ≤ SimpleGraph.ramseyTuranNumber 3 (Fintype.card (Option V)) s :=
      SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf_plus hle
    have hcard_opt : Fintype.card (Option V) = n + 1 := by
      simp [n]
    rw [hcard_opt] at hle_edges
    omega
  obtain ⟨Xmax, hXmax⟩ := Gplus.exists_isNIndepSet_indepNum
  have hle_Xmax : s + 1 ≤ Xmax.card := by
    rw [hXmax.card_eq]
    omega
  obtain ⟨Xplus, hXplus_sub, hXplus_card⟩ := Finset.exists_subset_card_eq hle_Xmax
  have hXplus_ind : Gplus.IsIndepSet (Xplus : Set (Option V)) :=
    hXmax.1.mono (Finset.coe_subset.mpr hXplus_sub)
  let X : Finset V := Finset.univ.filter fun u ↦ some u ∈ Xplus
  have hX_ind : G.IsIndepSet (X : Set V) := by
    intro u hu v hv huv hadj
    have hu' : some u ∈ Xplus := (Finset.mem_filter.mp hu).2
    have hv' : some v ∈ Xplus := (Finset.mem_filter.mp hv).2
    exact hXplus_ind hu' hv' (fun h ↦ huv (Option.some.inj h)) hadj
  have hX_le : X.card ≤ s := hX_ind.card_le_indepNum.trans hind
  have hnone_mem : (none : Option V) ∈ Xplus := by
    by_contra hnone
    have hsub : Xplus ⊆ X.map ⟨some, Option.some_injective V⟩ := by
      intro w hw
      rcases w with _ | u
      · exact absurd hw hnone
      · exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩, rfl⟩
    have hle : Xplus.card ≤ s := by
      calc
        Xplus.card ≤ (X.map ⟨some, Option.some_injective V⟩).card := Finset.card_le_card hsub
        _ = X.card := Finset.card_map _
        _ ≤ s := hX_le
    omega
  have hXplus_sub_union : Xplus ⊆ insert none (X.map ⟨some, Option.some_injective V⟩) := by
    intro w hw
    rcases w with _ | u
    · exact Finset.mem_insert_self none _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩, rfl⟩)
  have hX_card : X.card = s := by
    have hle : Xplus.card ≤ X.card + 1 := by
      calc
        Xplus.card ≤ (insert none (X.map ⟨some, Option.some_injective V⟩)).card :=
          Finset.card_le_card hXplus_sub_union
        _ ≤ (X.map ⟨some, Option.some_injective V⟩).card + 1 := Finset.card_insert_le _ _
        _ = X.card + 1 := by rw [Finset.card_map]
    omega
  have hdisj : Disjoint Q X := by
    rw [Finset.disjoint_left]
    intro u huQ huX
    have hu' : some u ∈ Xplus := (Finset.mem_filter.mp huX).2
    exact hXplus_ind hu' hnone_mem (by simp) huQ
  exact ⟨⟨X, hX_ind, hX_card⟩, hdisj⟩

/-! ### Section 4: Space-Limitation Facts for Moulds -/

/-- Auxiliary: non-adjacency to `M.φ w` in the fortress implies disjointness from `M.ψ w`. -/
private theorem Mould.disjoint_ψ_of_not_adj {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) {A : { X : Finset V // G.IsNIndepSet s X }} {w : W}
    (hnot : ¬ (fortress G s).Adj A (M.φ w)) :
    Disjoint A.1 (M.ψ w) := by
  classical
  have hs_pos : 0 < s := by omega
  have hnot_disj : ¬ Disjoint (M.φ w).1 A.1 := by
    intro hdisj
    exact hnot ((fortress_adj_iff_disjoint hs_pos).mpr hdisj.symm)
  have hnot_nonempty : ¬ (M.ψ w ∩ A.1).Nonempty := by
    rwa [M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s A w]
  rw [Finset.not_nonempty_iff_eq_empty, Finset.inter_comm, ← Finset.disjoint_iff_inter_eq_empty]
    at hnot_nonempty
  exact hnot_nonempty

/-- Fact 4.2 (`f:edge`): If `4n < 11s`, `G ∈ 𝔈(n, s)`, `M` is an `H`-mould in `G`, `XY` is an
edge of `fortress G s`, and `i, j, k` are three distinct vertices of `H`, then some edge of
`fortress G s` connects `{X, Y}` to `{M.φ i, M.φ j, M.φ k}`. -/
theorem Mould.exists_adj_of_edge_triple {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {H : SimpleGraph W}
    (hlo : 4 * Fintype.card V < 11 * s) (hG : G.IsRamseyTuranExtremal 3 s)
    (M : Mould G s H) {X Y : { X : Finset V // G.IsNIndepSet s X }}
    (hXY : (fortress G s).Adj X Y) {i j k : W} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (fortress G s).Adj X (M.φ i) ∨ (fortress G s).Adj X (M.φ j) ∨
      (fortress G s).Adj X (M.φ k) ∨ (fortress G s).Adj Y (M.φ i) ∨
      (fortress G s).Adj Y (M.φ j) ∨ (fortress G s).Adj Y (M.φ k) := by
  classical
  obtain ⟨hcf, hind, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  have h3s : Fintype.card V < 3 * s := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨hXi, hXj, hXk, hYi, hYj, hYk⟩ := hnot
  have hdXY : Disjoint X.1 Y.1 := (fortress_adj.mp hXY).2
  have hdXi : Disjoint X.1 (M.ψ i) := M.disjoint_ψ_of_not_adj hcf hind h3s hXi
  have hdXj : Disjoint X.1 (M.ψ j) := M.disjoint_ψ_of_not_adj hcf hind h3s hXj
  have hdXk : Disjoint X.1 (M.ψ k) := M.disjoint_ψ_of_not_adj hcf hind h3s hXk
  have hdYi : Disjoint Y.1 (M.ψ i) := M.disjoint_ψ_of_not_adj hcf hind h3s hYi
  have hdYj : Disjoint Y.1 (M.ψ j) := M.disjoint_ψ_of_not_adj hcf hind h3s hYj
  have hdYk : Disjoint Y.1 (M.ψ k) := M.disjoint_ψ_of_not_adj hcf hind h3s hYk
  have hdij : Disjoint (M.ψ i) (M.ψ j) := M.disjoint_ψ hcf hind hij
  have hdik : Disjoint (M.ψ i) (M.ψ k) := M.disjoint_ψ hcf hind hik
  have hdjk : Disjoint (M.ψ j) (M.ψ k) := M.disjoint_ψ hcf hind hjk
  have hd1 : Disjoint (X.1 ∪ Y.1) (M.ψ i) := Finset.disjoint_union_left.mpr ⟨hdXi, hdYi⟩
  have hd2 : Disjoint (X.1 ∪ Y.1 ∪ M.ψ i) (M.ψ j) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdXj, hdYj⟩, hdij⟩
  have hd3 : Disjoint (X.1 ∪ Y.1 ∪ M.ψ i ∪ M.ψ j) (M.ψ k) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdXk, hdYk⟩, hdik⟩, hdjk⟩
  have hcard :
      (X.1 ∪ Y.1 ∪ M.ψ i ∪ M.ψ j ∪ M.ψ k).card =
        2 * s + 3 * (3 * s - Fintype.card V) := by
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdXY,
      X.2.card_eq, Y.2.card_eq, (M.ψ_isNIndepSet i).card_eq,
      (M.ψ_isNIndepSet j).card_eq, (M.ψ_isNIndepSet k).card_eq]
    omega
  have hle : (X.1 ∪ Y.1 ∪ M.ψ i ∪ M.ψ j ∪ M.ψ k).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- Fact 4.3 (`f:claw`): If `4n < 11s`, `G ∈ 𝔈(n, s)`, and `M` is a `K_{1,3}`-mould in `G`, then
the image `{M.φ v | v ∈ V(K_{1,3})}` dominates the fortress `fortress G s`. -/
theorem Mould.exists_adj_of_claw_mould {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hG : G.IsRamseyTuranExtremal 3 s)
    (M : Mould G s (completeBipartiteGraph (Fin 1) (Fin 3)))
    (Z : { X : Finset V // G.IsNIndepSet s X }) :
    ∃ v : Fin 1 ⊕ Fin 3, (fortress G s).Adj Z (M.φ v) := by
  classical
  obtain ⟨hcf, hind, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  have h3s : Fintype.card V < 3 * s := by omega
  let x : Fin 1 ⊕ Fin 3 := Sum.inl 0
  let u : Fin 1 ⊕ Fin 3 := Sum.inr 0
  let v : Fin 1 ⊕ Fin 3 := Sum.inr 1
  let w : Fin 1 ⊕ Fin 3 := Sum.inr 2
  by_cases hx : (fortress G s).Adj Z (M.φ x)
  · exact ⟨x, hx⟩
  · have hdisj_Zψx : Disjoint Z.1 (M.ψ x) := M.disjoint_ψ_of_not_adj hcf hind h3s hx
    have hdisj_sdiff : Disjoint (Z.1 \ (M.φ x).1) (M.ψ x) :=
      hdisj_Zψx.mono_left Finset.sdiff_subset
    have hunion_ind : G.IsIndepSet ((((Z.1 \ (M.φ x).1) ∪ M.ψ x : Finset V) : Set V)) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff] at ha hb
      rcases ha with ⟨haZ, haφ⟩ | haψ <;> rcases hb with ⟨hbZ, hbφ⟩ | hbψ
      · exact Z.2.1 haZ hbZ hab hadj
      · have ha_mem : a ∈ G.neighborSet b := hadj.symm
        rw [M.neighborSet_eq_φ hcf hind hbψ, Finset.mem_coe] at ha_mem
        exact haφ ha_mem
      · have hb_mem : b ∈ G.neighborSet a := hadj
        rw [M.neighborSet_eq_φ hcf hind haψ, Finset.mem_coe] at hb_mem
        exact hbφ hb_mem
      · exact (M.ψ_isNIndepSet x).1 haψ hbψ hab hadj
    have hunion_le : ((Z.1 \ (M.φ x).1) ∪ M.ψ x).card ≤ s :=
      hunion_ind.card_le_indepNum.trans hind
    rw [Finset.card_union_of_disjoint hdisj_sdiff, (M.ψ_isNIndepSet x).card_eq] at hunion_le
    have hZ_split : (Z.1 \ (M.φ x).1).card + (Z.1 ∩ (M.φ x).1).card = s := by
      rw [Finset.card_sdiff_add_card_inter, Z.2.card_eq]
    have hinter_ge : 3 * s - Fintype.card V ≤ (Z.1 ∩ (M.φ x).1).card := by omega
    have hsub_leaf : ∀ t : Fin 1 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 1) (Fin 3)).Adj t x → M.ψ t ⊆ (M.φ x).1 := by
      intro t htx
      have hdisj_φ : Disjoint (M.φ t).1 (M.φ x).1 :=
        (fortress_adj.mp (M.φ.map_adj_iff.mpr htx)).2
      exact (M.ψ_subset_iff_disjoint_φ hcf hind h3s (M.φ x) t).mpr hdisj_φ
    have hsub_u : M.ψ u ⊆ (M.φ x).1 := hsub_leaf u (by simp [completeBipartiteGraph_adj, u, x])
    have hsub_v : M.ψ v ⊆ (M.φ x).1 := hsub_leaf v (by simp [completeBipartiteGraph_adj, v, x])
    have hsub_w : M.ψ w ⊆ (M.φ x).1 := hsub_leaf w (by simp [completeBipartiteGraph_adj, w, x])
    by_contra hnone
    push Not at hnone
    have hdu : Disjoint (Z.1 ∩ (M.φ x).1) (M.ψ u) :=
      (M.disjoint_ψ_of_not_adj hcf hind h3s (hnone u)).mono_left Finset.inter_subset_left
    have hdv : Disjoint (Z.1 ∩ (M.φ x).1) (M.ψ v) :=
      (M.disjoint_ψ_of_not_adj hcf hind h3s (hnone v)).mono_left Finset.inter_subset_left
    have hdw : Disjoint (Z.1 ∩ (M.φ x).1) (M.ψ w) :=
      (M.disjoint_ψ_of_not_adj hcf hind h3s (hnone w)).mono_left Finset.inter_subset_left
    have hduv : Disjoint (M.ψ u) (M.ψ v) := M.disjoint_ψ hcf hind (by decide)
    have hduw : Disjoint (M.ψ u) (M.ψ w) := M.disjoint_ψ hcf hind (by decide)
    have hdvw : Disjoint (M.ψ v) (M.ψ w) := M.disjoint_ψ hcf hind (by decide)
    have hd1 : Disjoint (Z.1 ∩ (M.φ x).1 ∪ M.ψ u) (M.ψ v) :=
      Finset.disjoint_union_left.mpr ⟨hdv, hduv⟩
    have hd2 : Disjoint (Z.1 ∩ (M.φ x).1 ∪ M.ψ u ∪ M.ψ v) (M.ψ w) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdw, hduw⟩, hdvw⟩
    have hall_sub : Z.1 ∩ (M.φ x).1 ∪ M.ψ u ∪ M.ψ v ∪ M.ψ w ⊆ (M.φ x).1 := by
      refine Finset.union_subset ?_ hsub_w
      refine Finset.union_subset ?_ hsub_v
      exact Finset.union_subset Finset.inter_subset_right hsub_u
    have hall_le : (Z.1 ∩ (M.φ x).1 ∪ M.ψ u ∪ M.ψ v ∪ M.ψ w).card ≤ s := by
      calc
        (Z.1 ∩ (M.φ x).1 ∪ M.ψ u ∪ M.ψ v ∪ M.ψ w).card ≤ (M.φ x).1.card :=
          Finset.card_le_card hall_sub
        _ = s := (M.φ x).2.card_eq
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hdu, (M.ψ_isNIndepSet u).card_eq,
      (M.ψ_isNIndepSet v).card_eq, (M.ψ_isNIndepSet w).card_eq] at hall_le
    omega

end Papers.arxiv_2308_06070
