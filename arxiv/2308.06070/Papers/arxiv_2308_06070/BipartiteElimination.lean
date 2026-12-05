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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2308_06070.Defs
public import Papers.arxiv_2308_06070.FortressTricks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Fortress Elimination

Formalization of the bipartite-fortress elimination argument from Tomasz Łuczak, Joanna Polcyn,
and Christian Reiher, *The next case of Andrásfai's conjecture* (`arXiv:2308.06070`), proven
under standard Lean axioms:
- `not_exists_bipartite_fortress_chain`: absence of cyclic bipartite fortress chains with large
  disjoint independent sets;
- `not_exists_bipartite_fortress_overlap_cycle`: absence of cyclic bipartite fortress overlap
  cycles with intersections of size at least `3 * s - n`;
- `exists_mem_right_forall_adj_small_inter`: existence of a vertex on the right side of a
  bipartite fortress all of whose neighbors have small intersections with the right side;
- `exists_fortress_edge_small_inter_of_isBipartite`: existence of a fortress edge `XY` such that
  every fortress vertex has intersection less than `3 * s - n` with `X` or with `Y`;
- `ramseyTuranNumber_sub_two_sub_one_add_lt` and `ramseyTuranNumber_sub_two_sub_one_lt`: the
  two-vertex reduction bound `ex(n - 2, s - 1) + (2 * s - 1) < ex(n, s)`;
- `false_of_isMinCounterexample_of_isBipartite`: elimination of any minimal counterexample whose
  extremal graph has a bipartite fortress.
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph

/-! ### Auxiliary Helpers -/

private theorem degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    G.degree w = ∑ z : V, if G.Adj w z then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext z
  simp [SimpleGraph.mem_neighborFinset]

private theorem sum_ite_mem_eq_card {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    (∑ u : V, if u ∈ A then (1 : ℕ) else 0) = A.card := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, mul_one]

private theorem sum_finset_eq_sum_coe {V : Type*} (U : Finset V) (f : V → ℕ) :
    ∑ v ∈ U, f v = ∑ u : ↥(U : Set V), f u.1 := by
  rw [← Finset.sum_attach U f]
  exact Finset.sum_bij (fun a _ ↦ ⟨a.1, a.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ by cases a₁; cases a₂; simp at h; simp [h])
    (fun u _ ↦ ⟨⟨u.1, u.2⟩, Finset.mem_attach U _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Every fortress vertex of an extremal graph for a minimal counterexample has a fortress
neighbor. -/
private theorem exists_fortress_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    (X : { X : Finset V // G.IsNIndepSet s X }) :
    ∃ Y : { X : Finset V // G.IsNIndepSet s X }, (fortress G s).Adj X Y := by
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  have hcard : s - 1 ≤ X.1.card := by
    rw [X.2.card_eq]
    omega
  obtain ⟨Y, hdisj⟩ := exists_fortress_disjoint_of_card_ge_pred hmin hG X.2.1 hcard
  exact ⟨Y, (fortress_adj_iff_disjoint hs_pos).mpr hdisj⟩

private def fin6CycAdj (i j : Fin 6) : Prop :=
  (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val

private instance instDecidableRelFin6CycAdj : DecidableRel fin6CycAdj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

private theorem fin6CycAdj_irrefl (i : Fin 6) : ¬ fin6CycAdj i i := by
  dsimp [fin6CycAdj]
  omega

private theorem fin6CycAdj_no_triangle (i j k : Fin 6) :
    ¬ (fin6CycAdj i j ∧ fin6CycAdj i k ∧ fin6CycAdj j k) := by
  dsimp [fin6CycAdj]
  omega

private theorem sum_fin6CycAdj :
    (∑ i : Fin 6, ∑ j : Fin 6, if fin6CycAdj i j then (1 : ℕ) else 0) = 12 := by
  decide

private theorem fin6_eq_cases (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

/-- Independent sets in the 6-cycle on `Fin 6` have size at most 3, and any independent set of
size 3 contains either `{0, 4}` or `{1, 3}`. -/
private theorem fin6_cycle_indep_card_and_pairs (N : Finset (Fin 6))
    (hN : ∀ i ∈ N, ∀ j ∈ N, ¬ fin6CycAdj i j) :
    N.card ≤ 3 ∧
      (N.card = 3 → ((0 : Fin 6) ∈ N ∧ (4 : Fin 6) ∈ N) ∨ ((1 : Fin 6) ∈ N ∧ (3 : Fin 6) ∈ N)) := by
  have h01 : ¬ ((0 : Fin 6) ∈ N ∧ (1 : Fin 6) ∈ N) :=
    fun ⟨h0, h1⟩ ↦ hN 0 h0 1 h1 (Or.inl (by decide))
  have h12 : ¬ ((1 : Fin 6) ∈ N ∧ (2 : Fin 6) ∈ N) :=
    fun ⟨h1, h2⟩ ↦ hN 1 h1 2 h2 (Or.inl (by decide))
  have h23 : ¬ ((2 : Fin 6) ∈ N ∧ (3 : Fin 6) ∈ N) :=
    fun ⟨h2, h3⟩ ↦ hN 2 h2 3 h3 (Or.inl (by decide))
  have h34 : ¬ ((3 : Fin 6) ∈ N ∧ (4 : Fin 6) ∈ N) :=
    fun ⟨h3, h4⟩ ↦ hN 3 h3 4 h4 (Or.inl (by decide))
  have h45 : ¬ ((4 : Fin 6) ∈ N ∧ (5 : Fin 6) ∈ N) :=
    fun ⟨h4, h5⟩ ↦ hN 4 h4 5 h5 (Or.inl (by decide))
  have h50 : ¬ ((5 : Fin 6) ∈ N ∧ (0 : Fin 6) ∈ N) :=
    fun ⟨h5, h0⟩ ↦ hN 5 h5 0 h0 (Or.inl (by decide))
  have hpair_le : ∀ a b : Fin 6, ¬ (a ∈ N ∧ b ∈ N) → (N ∩ ({a, b} : Finset (Fin 6))).card ≤ 1 := by
    intro a b hab
    by_cases ha : a ∈ N
    · have hb : b ∉ N := fun hb ↦ hab ⟨ha, hb⟩
      have hsub : N ∩ ({a, b} : Finset (Fin 6)) ⊆ {a} := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with rfl | rfl
        · rfl
        · exact absurd hx.1 hb
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : N ∩ ({a, b} : Finset (Fin 6)) ⊆ {b} := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with rfl | rfl
        · exact absurd hx.1 ha
        · rfl
      exact (Finset.card_le_card hsub).trans (by simp)
  have hle3 : N.card ≤ 3 := by
    have hcov : N ⊆ (N ∩ {0, 1}) ∪ (N ∩ {2, 3}) ∪ (N ∩ {4, 5}) := by
      intro x hx
      rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
    have h1 := hpair_le 0 1 h01
    have h2 := hpair_le 2 3 h23
    have h3 := hpair_le 4 5 h45
    calc
      N.card ≤ ((N ∩ {0, 1}) ∪ (N ∩ {2, 3}) ∪ (N ∩ {4, 5})).card := Finset.card_le_card hcov
      _ ≤ ((N ∩ {0, 1}) ∪ (N ∩ {2, 3})).card + (N ∩ {4, 5}).card := Finset.card_union_le _ _
      _ ≤ (N ∩ {0, 1}).card + (N ∩ {2, 3}).card + (N ∩ {4, 5}).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  refine ⟨hle3, fun hcard ↦ ?_⟩
  by_cases h0 : (0 : Fin 6) ∈ N
  · left
    have h1 : (1 : Fin 6) ∉ N := fun h ↦ h01 ⟨h0, h⟩
    have h5 : (5 : Fin 6) ∉ N := fun h ↦ h50 ⟨h, h0⟩
    have h3 : (3 : Fin 6) ∉ N := by
      intro h3
      have h2 : (2 : Fin 6) ∉ N := fun h ↦ h23 ⟨h, h3⟩
      have h4 : (4 : Fin 6) ∉ N := fun h ↦ h34 ⟨h3, h⟩
      have hsub : N ⊆ ({0, 3} : Finset (Fin 6)) := by
        intro x hx
        rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact absurd hx h1
        · exact absurd hx h2
        · simp
        · exact absurd hx h4
        · exact absurd hx h5
      have hle2 : N.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      omega
    have hsub : N ⊆ ({0, 2, 4} : Finset (Fin 6)) := by
      intro x hx
      rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hx h1
      · simp
      · exact absurd hx h3
      · simp
      · exact absurd hx h5
    have heq : N = ({0, 2, 4} : Finset (Fin 6)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    exact ⟨h0, by simp [heq]⟩
  · right
    have h1 : (1 : Fin 6) ∈ N := by
      by_contra h1
      have hcov : N ⊆ (N ∩ {2, 3}) ∪ (N ∩ {4, 5}) := by
        intro x hx
        rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx h0
        · exact absurd hx h1
        · simp [hx]
        · simp [hx]
        · simp [hx]
        · simp [hx]
      have h2 := hpair_le 2 3 h23
      have h3 := hpair_le 4 5 h45
      have hle2 : N.card ≤ 2 := by
        calc
          N.card ≤ ((N ∩ {2, 3}) ∪ (N ∩ {4, 5})).card := Finset.card_le_card hcov
          _ ≤ (N ∩ {2, 3}).card + (N ∩ {4, 5}).card := Finset.card_union_le _ _
          _ ≤ 2 := by omega
      omega
    have h2 : (2 : Fin 6) ∉ N := fun h ↦ h12 ⟨h1, h⟩
    have h4 : (4 : Fin 6) ∉ N := by
      intro h4
      have h3 : (3 : Fin 6) ∉ N := fun h ↦ h34 ⟨h, h4⟩
      have h5 : (5 : Fin 6) ∉ N := fun h ↦ h45 ⟨h4, h⟩
      have hsub : N ⊆ ({1, 4} : Finset (Fin 6)) := by
        intro x hx
        rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx h0
        · simp
        · exact absurd hx h2
        · exact absurd hx h3
        · simp
        · exact absurd hx h5
      have hle2 : N.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      omega
    have hsub : N ⊆ ({1, 3, 5} : Finset (Fin 6)) := by
      intro x hx
      rcases fin6_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hx h0
      · simp
      · exact absurd hx h2
      · simp
      · exact absurd hx h4
      · simp
    have heq : N = ({1, 3, 5} : Finset (Fin 6)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    exact ⟨h1, by simp [heq]⟩

/-- Base case (`r = 2`) of the bipartite fortress chain elimination. -/
private theorem not_exists_bipartite_fortress_chain_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {𝒳 𝒴 : Set { X : Finset V // G.IsNIndepSet s X }}
    (hbip : (fortress G s).IsBipartiteWith 𝒳 𝒴)
    {X₀ X₁ Y₀ Y₁ : { X : Finset V // G.IsNIndepSet s X }}
    {C₀ C₁ : Finset V}
    (hX₀ : X₀ ∈ 𝒳) (hX₁ : X₁ ∈ 𝒳) (hY₀ : Y₀ ∈ 𝒴) (hY₁ : Y₁ ∈ 𝒴)
    (hC₀_ind : G.IsIndepSet (C₀ : Set V)) (hC₁_ind : G.IsIndepSet (C₁ : Set V))
    (hXY₀ : (fortress G s).Adj X₀ Y₀) (hXY₁ : (fortress G s).Adj X₁ Y₁)
    (hC₀_card : 4 * Fintype.card V - 10 * s < C₀.card)
    (hC₁_card : 4 * Fintype.card V - 10 * s < C₁.card)
    (hdY₀C₀ : Disjoint Y₀.1 C₀) (hdX₁C₀ : Disjoint X₁.1 C₀)
    (hdY₁C₁ : Disjoint Y₁.1 C₁) (hdX₀C₁ : Disjoint X₀.1 C₁) :
    False := by
  classical
  set n := Fintype.card V
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have hhi : 8 * s < 3 * n := hmin.eight_mul_lt_three_mul
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  let S : Fin 6 → Finset V
    | 0 => X₀.1
    | 1 => Y₀.1
    | 2 => C₀
    | 3 => X₁.1
    | 4 => Y₁.1
    | 5 => C₁
  have hS_ind : ∀ i : Fin 6, G.IsIndepSet (S i : Set V) := by
    intro i
    rcases fin6_eq_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact X₀.2.1
    · exact Y₀.2.1
    · exact hC₀_ind
    · exact X₁.2.1
    · exact Y₁.2.1
    · exact hC₁_ind
  have hS_disj_step : ∀ i j : Fin 6, (i.val + 1) % 6 = j.val → Disjoint (S i) (S j) := by
    intro i j hij
    have hdXY₀ : Disjoint X₀.1 Y₀.1 := (fortress_adj.mp hXY₀).2
    have hdXY₁ : Disjoint X₁.1 Y₁.1 := (fortress_adj.mp hXY₁).2
    rcases fin6_eq_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hj : j = 1 := Fin.ext (by omega)
      subst hj; exact hdXY₀
    · have hj : j = 2 := Fin.ext (by omega)
      subst hj; exact hdY₀C₀
    · have hj : j = 3 := Fin.ext (by omega)
      subst hj; exact hdX₁C₀.symm
    · have hj : j = 4 := Fin.ext (by omega)
      subst hj; exact hdXY₁
    · have hj : j = 5 := Fin.ext (by omega)
      subst hj; exact hdY₁C₁
    · have hj : j = 0 := Fin.ext (by omega)
      subst hj; exact hdX₀C₁.symm
  have hS_disj : ∀ i j : Fin 6, fin6CycAdj i j → Disjoint (S i) (S j) := by
    intro i j hij
    rcases hij with h | h
    · exact hS_disj_step i j h
    · exact (hS_disj_step j i h).symm
  let adj : (V ⊕ Fin 6) → (V ⊕ Fin 6) → Prop
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr i => u ∈ S i
    | Sum.inr i, Sum.inl u => u ∈ S i
    | Sum.inr i, Sum.inr j => fin6CycAdj i j
  let Gplus : SimpleGraph (V ⊕ Fin 6) :=
    { Adj := adj
      symm := ⟨by
        rintro (u | i) (v | j) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | i) h
        · exact G.loopless.irrefl u h
        · exact fin6CycAdj_irrefl i h⟩ }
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
    · exact hS_ind k hac' hbc' (fun h ↦ hab (congrArg Sum.inl h)) hab'
    · exact hS_ind j hab' hbc'.symm (fun h ↦ hac (congrArg Sum.inl h)) hac'
    · exact Finset.disjoint_left.mp (hS_disj j k hbc') hab' hac'
    · exact hS_ind i hab'.symm hac'.symm (fun h ↦ hbc (congrArg Sum.inl h)) hbc'
    · exact Finset.disjoint_left.mp (hS_disj i k hac') hab'.symm hbc'
    · exact Finset.disjoint_left.mp (hS_disj i j hab') hac'.symm hbc'.symm
    · exact fin6CycAdj_no_triangle i j k ⟨hab', hac', hbc'⟩
  -- Count edges of `Gplus` via the handshake lemma.
  have hedges_plus :
      #Gplus.edgeFinset =
        #G.edgeFinset + X₀.1.card + Y₀.1.card + C₀.card + X₁.1.card + Y₁.1.card + C₁.card + 6 := by
    have hsum_plus : ∑ w : V ⊕ Fin 6, Gplus.degree w = 2 * #Gplus.edgeFinset :=
      Gplus.sum_degrees_eq_twice_card_edges
    have hsum_G : ∑ u : V, G.degree u = 2 * #G.edgeFinset :=
      G.sum_degrees_eq_twice_card_edges
    have h1 : (∑ u : V, ∑ v : V, if Gplus.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) =
        ∑ u : V, G.degree u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [degree_eq_sum_ite G u]
    have hS_sum : (∑ i : Fin 6, (S i).card) =
        X₀.1.card + Y₀.1.card + C₀.card + X₁.1.card + Y₁.1.card + C₁.card := by
      rw [Fin.sum_univ_six]
    have h2 : (∑ u : V, ∑ j : Fin 6, if Gplus.Adj (Sum.inl u) (Sum.inr j) then 1 else 0) =
        ∑ j : Fin 6, (S j).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Gplus, adj]
    have h3 : (∑ i : Fin 6, ∑ v : V, if Gplus.Adj (Sum.inr i) (Sum.inl v) then 1 else 0) =
        ∑ i : Fin 6, (S i).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Gplus, adj]
    have h4 : (∑ i : Fin 6, ∑ j : Fin 6, if Gplus.Adj (Sum.inr i) (Sum.inr j) then 1 else 0) =
        12 := by
      simpa [Gplus, adj] using sum_fin6CycAdj
    have hcalc :
        ∑ w : V ⊕ Fin 6, Gplus.degree w =
          (∑ u : V, G.degree u) + 2 * (∑ i : Fin 6, (S i).card) + 12 := by
      calc
        ∑ w : V ⊕ Fin 6, Gplus.degree w
            = ((∑ u : V, ∑ v : V, if Gplus.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) +
                ∑ u : V, ∑ j : Fin 6, if Gplus.Adj (Sum.inl u) (Sum.inr j) then 1 else 0) +
              ((∑ i : Fin 6, ∑ v : V, if Gplus.Adj (Sum.inr i) (Sum.inl v) then 1 else 0) +
                ∑ i : Fin 6, ∑ j : Fin 6, if Gplus.Adj (Sum.inr i) (Sum.inr j) then 1 else 0) := by
              simp_rw [degree_eq_sum_ite Gplus, Fintype.sum_sum_type, Finset.sum_add_distrib]
              congr!
        _ = (∑ u : V, G.degree u) + 2 * (∑ i : Fin 6, (S i).card) + 12 := by
              rw [h1, h2, h3, h4]
              omega
    omega
  -- Minimality at `(n + 6, s + 2)` forces `s + 2 < Gplus.indepNum`.
  have hδ : delta (n + 6) (s + 2) < delta n s := by
    simp only [delta_def]
    omega
  have hmin_le : (SimpleGraph.ramseyTuranNumber 3 (n + 6) (s + 2) : ℤ) ≤
      SimpleGraph.andrasfaiQuad 4 (n + 6) (s + 2) :=
    hmin.le_of_delta_lt hδ
  have hlt_edges : SimpleGraph.ramseyTuranNumber 3 (n + 6) (s + 2) < #Gplus.edgeFinset := by
    have hg4_n := andrasfaiQuad_four n s
    have hg4_n6 := andrasfaiQuad_four (n + 6) (s + 2)
    have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
      ((isMinCounterexample_def n s).mp hmin).1
    have h10s : 10 * s ≤ 4 * n := by omega
    have hC₀_int : 4 * (n : ℤ) - 10 * (s : ℤ) < (C₀.card : ℤ) := by
      have : ((4 * n - 10 * s : ℕ) : ℤ) < (C₀.card : ℤ) := by exact_mod_cast hC₀_card
      rw [Nat.cast_sub h10s] at this
      push_cast at this
      exact this
    have hC₁_int : 4 * (n : ℤ) - 10 * (s : ℤ) < (C₁.card : ℤ) := by
      have : ((4 * n - 10 * s : ℕ) : ℤ) < (C₁.card : ℤ) := by exact_mod_cast hC₁_card
      rw [Nat.cast_sub h10s] at this
      push_cast at this
      exact this
    have hplus_int : (#Gplus.edgeFinset : ℤ) =
        (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) + 4 * (s : ℤ) +
          (C₀.card : ℤ) + (C₁.card : ℤ) + 6 := by
      rw [hedges_plus, hedges, X₀.2.card_eq, Y₀.2.card_eq, X₁.2.card_eq, Y₁.2.card_eq]
      push_cast
      ring
    have hquad_diff : SimpleGraph.andrasfaiQuad 4 (n + 6) (s + 2) =
        SimpleGraph.andrasfaiQuad 4 n s + 4 * (s : ℤ) +
          2 * (4 * (n : ℤ) - 10 * (s : ℤ)) + 8 := by
      rw [hg4_n, hg4_n6]
      push_cast
      ring
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n + 6) (s + 2) : ℤ) < (#Gplus.edgeFinset : ℤ) := by
      linarith
    exact_mod_cast hlt_int
  have hind_gt : s + 2 < Gplus.indepNum := by
    by_contra hle
    push Not at hle
    have hle_edges :
        #Gplus.edgeFinset ≤ SimpleGraph.ramseyTuranNumber 3 (Fintype.card (V ⊕ Fin 6)) (s + 2) :=
      SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf_plus hle
    have hcard_sum : Fintype.card (V ⊕ Fin 6) = n + 6 := by simp [n]
    rw [hcard_sum] at hle_edges
    omega
  obtain ⟨Zmax, hZmax⟩ := Gplus.exists_isNIndepSet_indepNum
  have hle_Zmax : s + 3 ≤ Zmax.card := by
    rw [hZmax.card_eq]
    omega
  obtain ⟨Zplus, hZplus_sub, hZplus_card⟩ := Finset.exists_subset_card_eq hle_Zmax
  have hZplus_ind : Gplus.IsIndepSet (Zplus : Set (V ⊕ Fin 6)) :=
    hZmax.1.mono (Finset.coe_subset.mpr hZplus_sub)
  let Z : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ Zplus
  let N : Finset (Fin 6) := Finset.univ.filter fun i ↦ Sum.inr i ∈ Zplus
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
  have hcard_split : Z.card + N.card = s + 3 := by
    have h := congrArg Finset.card hZplus_eq
    rw [hZplus_card, Finset.card_union_of_disjoint hdisj_ZN, Finset.card_map, Finset.card_map] at h
    exact h.symm
  have hZ_ind : G.IsIndepSet (Z : Set V) := by
    intro u hu v hv huv hadj
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp hu).2
    have hv' : Sum.inl v ∈ Zplus := (Finset.mem_filter.mp hv).2
    exact hZplus_ind hu' hv' (fun h ↦ huv (Sum.inl.inj h)) hadj
  have hZ_le : Z.card ≤ s := hZ_ind.card_le_indepNum.trans hind
  have hN_ind : ∀ i ∈ N, ∀ j ∈ N, ¬ fin6CycAdj i j := by
    intro i hi j hj hij
    have hi' : Sum.inr i ∈ Zplus := (Finset.mem_filter.mp hi).2
    have hj' : Sum.inr j ∈ Zplus := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := fun h ↦ fin6CycAdj_irrefl i (h ▸ hij)
    exact hZplus_ind hi' hj' (fun h ↦ hne (Sum.inr.inj h)) hij
  obtain ⟨hN_le, hN_pairs⟩ := fin6_cycle_indep_card_and_pairs N hN_ind
  have hZ_card : Z.card = s := by omega
  have hN_card : N.card = 3 := by omega
  let Zv : { X : Finset V // G.IsNIndepSet s X } := ⟨Z, hZ_ind, hZ_card⟩
  have hdisj_of_mem : ∀ i ∈ N, Disjoint Z (S i) := by
    intro i hi
    rw [Finset.disjoint_left]
    intro u huZ huS
    have hu' : Sum.inl u ∈ Zplus := (Finset.mem_filter.mp huZ).2
    have hi' : Sum.inr i ∈ Zplus := (Finset.mem_filter.mp hi).2
    exact hZplus_ind hu' hi' (by simp) huS
  rcases hN_pairs hN_card with ⟨h0, h4⟩ | ⟨h1, h3⟩
  · have hadjX₀ : (fortress G s).Adj X₀ Zv :=
      (fortress_adj_iff_disjoint hs_pos).mpr (hdisj_of_mem 0 h0).symm
    have hadjY₁ : (fortress G s).Adj Zv Y₁ :=
      (fortress_adj_iff_disjoint hs_pos).mpr (hdisj_of_mem 4 h4)
    have hZ_Y : Zv ∈ 𝒴 := hbip.mem_of_mem_adj hX₀ hadjX₀
    have hZ_X : Zv ∈ 𝒳 := hbip.mem_of_mem_adj' hY₁ hadjY₁
    exact Set.disjoint_left.mp hbip.disjoint hZ_X hZ_Y
  · have hadjY₀ : (fortress G s).Adj Zv Y₀ :=
      (fortress_adj_iff_disjoint hs_pos).mpr (hdisj_of_mem 1 h1)
    have hadjX₁ : (fortress G s).Adj X₁ Zv :=
      (fortress_adj_iff_disjoint hs_pos).mpr (hdisj_of_mem 3 h3).symm
    have hZ_X : Zv ∈ 𝒳 := hbip.mem_of_mem_adj' hY₀ hadjY₀
    have hZ_Y : Zv ∈ 𝒴 := hbip.mem_of_mem_adj hX₁ hadjX₁
    exact Set.disjoint_left.mp hbip.disjoint hZ_X hZ_Y

/-! ### Bipartite Fortress Elimination -/

/-- No bipartite fortress of an extremal graph for a minimal counterexample admits a cyclic
alternating chain of length `r ≥ 2` with large disjoint independent sets `C_i` (`|C_i| > 4n - 10s`)
satisfying `Disjoint Y_i C_i` and `Disjoint X_{i+1} C_i`. -/
theorem not_exists_bipartite_fortress_chain {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {𝒳 𝒴 : Set { X : Finset V // G.IsNIndepSet s X }}
    (hbip : (fortress G s).IsBipartiteWith 𝒳 𝒴) :
    ¬ ∃ (r : ℕ) (_ : 2 ≤ r)
      (X Y : Fin r → { X : Finset V // G.IsNIndepSet s X })
      (C : Fin r → Finset V),
      (∀ i : Fin r, X i ∈ 𝒳) ∧
      (∀ i : Fin r, Y i ∈ 𝒴) ∧
      (∀ i : Fin r, G.IsIndepSet (C i : Set V)) ∧
      (∀ i : Fin r, (fortress G s).Adj (X i) (Y i)) ∧
      (∀ i : Fin r, 4 * Fintype.card V - 10 * s < (C i).card) ∧
      (∀ i : Fin r, Disjoint (Y i).1 (C i) ∧
        Disjoint (X ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 (C i)) := by
  rintro ⟨r, hr, X, Y, C, hX, hY, hC_ind, hXY, hC_card, hdisj⟩
  revert hr X Y C
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr X Y C hX hY hC_ind hXY hC_card hdisj
    by_cases hr2 : r = 2
    · subst hr2
      have hd0 := hdisj ⟨0, by omega⟩
      have hd1 := hdisj ⟨1, by omega⟩
      exact not_exists_bipartite_fortress_chain_two hmin hG hbip
        (hX ⟨0, by omega⟩) (hX ⟨1, by omega⟩) (hY ⟨0, by omega⟩) (hY ⟨1, by omega⟩)
        (hC_ind ⟨0, by omega⟩) (hC_ind ⟨1, by omega⟩)
        (hXY ⟨0, by omega⟩) (hXY ⟨1, by omega⟩)
        (hC_card ⟨0, by omega⟩) (hC_card ⟨1, by omega⟩)
        hd0.1 hd0.2 hd1.1 hd1.2
    · have hr3 : 3 ≤ r := by omega
      obtain ⟨Z, hZ_disj, hZ_adj⟩ := exists_fortress_disjoint_and_adj_of_edge hmin hG
        (hXY ⟨0, by omega⟩) (hC_ind ⟨1, by omega⟩) (hC_card ⟨1, by omega⟩)
      rcases hZ_adj with hXZ | hYZ
      · -- Subcase 1: `X 0` is adjacent to `Z`, so `Z ∈ 𝒴`, yielding a chain of length `r - 1`.
        have hZ_Y : Z ∈ 𝒴 := hbip.mem_of_mem_adj (hX ⟨0, by omega⟩) hXZ
        let X' : Fin (r - 1) → { X : Finset V // G.IsNIndepSet s X } := fun i ↦
          if i.val = 0 then X ⟨0, by omega⟩ else X ⟨i.val + 1, by omega⟩
        let Y' : Fin (r - 1) → { X : Finset V // G.IsNIndepSet s X } := fun i ↦
          if i.val = 0 then Z else Y ⟨i.val + 1, by omega⟩
        let C' : Fin (r - 1) → Finset V := fun i ↦ C ⟨i.val + 1, by omega⟩
        refine ih (r - 1) (by omega) (by omega) X' Y' C' ?_ ?_ ?_ ?_ ?_ ?_
        · intro i
          simp only [X']
          split_ifs
          · exact hX ⟨0, by omega⟩
          · exact hX ⟨i.val + 1, by omega⟩
        · intro i
          simp only [Y']
          split_ifs
          · exact hZ_Y
          · exact hY ⟨i.val + 1, by omega⟩
        · intro i
          exact hC_ind ⟨i.val + 1, by omega⟩
        · intro i
          simp only [X', Y']
          split_ifs
          · exact hXZ
          · exact hXY ⟨i.val + 1, by omega⟩
        · intro i
          exact hC_card ⟨i.val + 1, by omega⟩
        · intro i
          constructor
          · simp only [Y', C']
            split_ifs with hi0
            · have hi1 : (⟨i.val + 1, by omega⟩ : Fin r) = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi1]
              exact hZ_disj.symm
            · exact (hdisj ⟨i.val + 1, by omega⟩).1
          · simp only [X', C']
            split_ifs with hnext0
            · have hlast : i.val + 1 = r - 1 := by
                have hi := i.isLt
                have hmod : (i.val + 1) % (r - 1) = 0 := hnext0
                by_cases hlt : i.val + 1 < r - 1
                · rw [Nat.mod_eq_of_lt hlt] at hmod
                  omega
                · omega
              have hd := (hdisj ⟨i.val + 1, by omega⟩).2
              have hidx : (⟨((i.val + 1) + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                  ⟨0, by omega⟩ := by
                apply Fin.ext
                dsimp
                have hsum : (i.val + 1) + 1 = r := by omega
                rw [hsum, Nat.mod_self]
              simpa [hidx] using hd
            · have hlt : i.val + 1 < r - 1 := by
                have hi := i.isLt
                by_contra hge
                have heq : i.val + 1 = r - 1 := by omega
                rw [heq, Nat.mod_self] at hnext0
                exact hnext0 rfl
              have hmod : (i.val + 1) % (r - 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
              have hd := (hdisj ⟨i.val + 1, by omega⟩).2
              have hidx : (⟨((i.val + 1) + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                  ⟨(i.val + 1) % (r - 1) + 1, by omega⟩ := by
                apply Fin.ext
                dsimp
                rw [Nat.mod_eq_of_lt (by omega), hmod]
              simpa [hidx] using hd
      · -- Subcase 2: `Y 0` is adjacent to `Z`, so `Z ∈ 𝒳`, yielding a chain of length `2`.
        have hZ_X : Z ∈ 𝒳 := hbip.mem_of_mem_adj' (hY ⟨0, by omega⟩) hYZ.symm
        have hd0 := hdisj ⟨0, by omega⟩
        have hd1 := hdisj ⟨1, by omega⟩
        have hidx0 : (⟨(0 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨1, by omega⟩ := by
          ext
          exact Nat.mod_eq_of_lt (by omega)
        have hdX₁C₀ : Disjoint (X ⟨1, by omega⟩).1 (C ⟨0, by omega⟩) := by
          simpa [hidx0] using hd0.2
        exact not_exists_bipartite_fortress_chain_two hmin hG hbip
          hZ_X (hX ⟨1, by omega⟩) (hY ⟨0, by omega⟩) (hY ⟨1, by omega⟩)
          (hC_ind ⟨0, by omega⟩) (hC_ind ⟨1, by omega⟩)
          hYZ.symm (hXY ⟨1, by omega⟩)
          (hC_card ⟨0, by omega⟩) (hC_card ⟨1, by omega⟩)
          hd0.1 hdX₁C₀ hd1.1 hZ_disj.symm

/-- No bipartite fortress of an extremal graph for a minimal counterexample admits a cyclic
sequence of edges `X_i Y_i` (`i ∈ Fin r`, `r ≥ 1`) with `3 * s - n ≤ |X_i ∩ Y_{i+1}|`. -/
theorem not_exists_bipartite_fortress_overlap_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {𝒳 𝒴 : Set { X : Finset V // G.IsNIndepSet s X }}
    (hbip : (fortress G s).IsBipartiteWith 𝒳 𝒴) :
    ¬ ∃ (r : ℕ) (_ : 1 ≤ r)
      (X Y : Fin r → { X : Finset V // G.IsNIndepSet s X }),
      (∀ i : Fin r, X i ∈ 𝒳) ∧
      (∀ i : Fin r, Y i ∈ 𝒴) ∧
      (∀ i : Fin r, (fortress G s).Adj (X i) (Y i)) ∧
      (∀ i : Fin r, 3 * s - Fintype.card V ≤
        ((X i).1 ∩ (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1).card) := by
  rintro ⟨r, hr1, X, Y, hX, hY, hXY, hinter⟩
  obtain ⟨hcf, -, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  have h3s : Fintype.card V < 3 * s := hmin.lt_three_mul
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have h0 := hinter ⟨0, by omega⟩
    have hdisj : Disjoint (X ⟨0, by omega⟩).1 (Y ⟨0, by omega⟩).1 :=
      (fortress_adj.mp (hXY ⟨0, by omega⟩)).2
    have hemp : (X ⟨0, by omega⟩).1 ∩ (Y ⟨0, by omega⟩).1 = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hdisj
    have hmod : (⟨(0 + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = ⟨0, by omega⟩ := by
      ext
      simp
    rw [hmod, hemp, Finset.card_empty] at h0
    omega
  -- Pick a high-degree vertex `c i ∈ X i ∩ Y (i + 1)` for each `i : Fin r`.
  have hlow := card_low_degree_lt hmin.four_mul_lt_eleven_mul hmin.eight_mul_lt_three_mul hG
  have hex_c : ∀ i : Fin r, ∃ c : V,
      c ∈ (X i).1 ∧ c ∈ (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 ∧
        4 * Fintype.card V - 10 * s < G.degree c := by
    intro i
    let L : Finset V := Finset.univ.filter fun x : V ↦ G.degree x ≤ 4 * Fintype.card V - 10 * s
    let I : Finset V := (X i).1 ∩ (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1
    have hlt_card : L.card < I.card := lt_of_lt_of_le hlow (hinter i)
    have hnot_sub : ¬ I ⊆ L := fun hsub ↦ not_le_of_gt hlt_card (Finset.card_le_card hsub)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨c, hcI, hcL⟩ := hnot_sub
    rw [Finset.mem_inter] at hcI
    have hdeg : 4 * Fintype.card V - 10 * s < G.degree c := by
      by_contra hle
      push Not at hle
      exact hcL (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hle⟩)
    exact ⟨c, hcI.1, hcI.2, hdeg⟩
  let c : Fin r → V := fun i ↦ (hex_c i).choose
  have hc_spec : ∀ i : Fin r,
      c i ∈ (X i).1 ∧ c i ∈ (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 ∧
        4 * Fintype.card V - 10 * s < G.degree (c i) := fun i ↦ (hex_c i).choose_spec
  let C₀ : Fin r → Finset V := fun i ↦ G.neighborFinset (c i)
  have hC₀_ind : ∀ i : Fin r, G.IsIndepSet (C₀ i : Set V) := by
    intro i u hu v hv huv hadj
    have hcu : G.Adj (c i) u := (G.mem_neighborFinset (c i) u).mp hu
    have hcv : G.Adj (c i) v := (G.mem_neighborFinset (c i) v).mp hv
    have htri : G.IsNClique 3 ({c i, u, v} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hcu
        · exact hcv
        · exact hcu.symm
        · exact absurd rfl hab
        · exact hadj
        · exact hcv.symm
        · exact hadj.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [huv]
        · simp [hcu.ne, hcv.ne]
    exact hcf {c i, u, v} htri
  have hC₀_card : ∀ i : Fin r, 4 * Fintype.card V - 10 * s < (C₀ i).card := by
    intro i
    rw [G.card_neighborFinset_eq_degree]
    exact (hc_spec i).2.2
  have hC₀_disjX : ∀ i : Fin r, Disjoint (X i).1 (C₀ i) := by
    intro i
    rw [Finset.disjoint_left]
    intro u huX huC
    have hadj : G.Adj (c i) u := (G.mem_neighborFinset (c i) u).mp huC
    exact (X i).2.1 (hc_spec i).1 huX hadj.ne hadj
  have hC₀_disjY : ∀ i : Fin r,
      Disjoint (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 (C₀ i) := by
    intro i
    rw [Finset.disjoint_left]
    intro u huY huC
    have hadj : G.Adj (c i) u := (G.mem_neighborFinset (c i) u).mp huC
    exact (Y ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).2.1 (hc_spec i).2.1 huY hadj.ne hadj
  -- Reverse the cyclic order so that `C' j` is disjoint from `Y' j` and `X' (j + 1)`.
  let rev : Fin r → Fin r := fun j ↦ ⟨(r - j.val) % r, Nat.mod_lt _ (by omega)⟩
  let next : Fin r → Fin r := fun j ↦ ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  have hnext_rev : ∀ j : Fin r, next (rev (next j)) = rev j := by
    intro j
    ext
    simp only [next, rev]
    by_cases hj0 : j.val = 0
    · have h1 : (0 + 1) % r = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : r - 1 + 1 = r := by omega
      rw [hj0, h1, h2, h3, Nat.sub_zero, Nat.mod_self]
    · by_cases hlast : j.val + 1 = r
      · have h1 : (0 + 1) % r = 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : r - j.val = 1 := by omega
        rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, h1, h2, Nat.mod_eq_of_lt (by omega)]
      · have hlt : j.val + 1 < r := by omega
        have h1 : (j.val + 1) % r = j.val + 1 := Nat.mod_eq_of_lt hlt
        have h2 : (r - (j.val + 1)) % r = r - (j.val + 1) := Nat.mod_eq_of_lt (by omega)
        have h3 : r - (j.val + 1) + 1 = r - j.val := by omega
        rw [h1, h2, h3]
  refine not_exists_bipartite_fortress_chain hmin hG hbip ?_
  refine ⟨r, hr2, fun j ↦ X (rev j), fun j ↦ Y (rev j), fun j ↦ C₀ (rev (next j)),
    fun j ↦ hX (rev j), fun j ↦ hY (rev j), fun j ↦ hC₀_ind (rev (next j)),
    fun j ↦ hXY (rev j), fun j ↦ hC₀_card (rev (next j)), fun j ↦ ?_⟩
  constructor
  · have h := hC₀_disjY (rev (next j))
    simpa [next, hnext_rev j] using h
  · exact hC₀_disjX (rev (next j))

/-- In a bipartite fortress `(𝒳, 𝒴)` of an extremal graph for a minimal counterexample, there
exists a vertex `Ystar ∈ 𝒴` all of whose neighbors lie in `𝒳` and intersect every vertex of `𝒴` in
fewer than `3 * s - n` elements. -/
theorem exists_mem_right_forall_adj_small_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    {𝒳 𝒴 : Set { X : Finset V // G.IsNIndepSet s X }}
    (hbip : (fortress G s).IsBipartiteWith 𝒳 𝒴) :
    ∃ Ystar ∈ 𝒴, ∀ X : { X : Finset V // G.IsNIndepSet s X },
      (fortress G s).Adj X Ystar →
        X ∈ 𝒳 ∧ ∀ Y ∈ 𝒴, (X.1 ∩ Y.1).card < 3 * s - Fintype.card V := by
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  have h2s : 2 * s ≤ Fintype.card V := by
    have := hmin.two_mul_lt
    omega
  have hY_ne : 𝒴.Nonempty := by
    obtain ⟨A, B, hAB⟩ := exists_disjoint_isNIndepSet_of_extremal h2s hG
    have hadj : (fortress G s).Adj A B := (fortress_adj_iff_disjoint hs_pos).mpr hAB
    rcases hbip.mem_of_adj hadj with ⟨-, hB⟩ | ⟨hA, -⟩
    · exact ⟨B, hB⟩
    · exact ⟨A, hA⟩
  by_contra hnone
  push Not at hnone
  have hstep : ∀ Y : { X : Finset V // G.IsNIndepSet s X }, Y ∈ 𝒴 →
      ∃ X : { X : Finset V // G.IsNIndepSet s X },
        ∃ Y' : { X : Finset V // G.IsNIndepSet s X },
          X ∈ 𝒳 ∧ Y' ∈ 𝒴 ∧ (fortress G s).Adj X Y ∧
            3 * s - Fintype.card V ≤ (X.1 ∩ Y'.1).card := by
    intro Y hY
    obtain ⟨X, hXY, hbad⟩ := hnone Y hY
    have hX_mem : X ∈ 𝒳 := hbip.mem_of_mem_adj' hY hXY
    obtain ⟨Y', hY', hge⟩ := hbad hX_mem
    exact ⟨X, Y', hX_mem, hY', hXY, hge⟩
  let stepY : { Y // Y ∈ 𝒴 } → { Y // Y ∈ 𝒴 } :=
    fun p ↦ ⟨(hstep p.1 p.2).choose_spec.choose, (hstep p.1 p.2).choose_spec.choose_spec.2.1⟩
  let stepX : { Y // Y ∈ 𝒴 } → { X : Finset V // G.IsNIndepSet s X } :=
    fun p ↦ (hstep p.1 p.2).choose
  have hstep_spec : ∀ p : { Y // Y ∈ 𝒴 },
      stepX p ∈ 𝒳 ∧ (fortress G s).Adj (stepX p) p.1 ∧
        3 * s - Fintype.card V ≤ ((stepX p).1 ∩ (stepY p).1.1).card := by
    intro p
    have h := (hstep p.1 p.2).choose_spec.choose_spec
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨Y₀, hY₀⟩ := hY_ne
  let seqY : ℕ → { Y // Y ∈ 𝒴 } := Nat.rec ⟨Y₀, hY₀⟩ (fun _ cur ↦ stepY cur)
  let seqX : ℕ → { X : Finset V // G.IsNIndepSet s X } := fun k ↦ stepX (seqY k)
  obtain ⟨a, b, hab, hseq_eq⟩ := Finite.exists_ne_map_eq_of_infinite seqY
  have hpq : ∃ p q : ℕ, p < q ∧ seqY p = seqY q := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hseq_eq⟩
    · exact ⟨b, a, hgt, hseq_eq.symm⟩
  obtain ⟨p, q, hpq_lt, hseq_pq⟩ := hpq
  refine not_exists_bipartite_fortress_overlap_cycle hmin hG hbip ?_
  refine ⟨q - p, by omega,
    fun i ↦ seqX (p + i.val), fun i ↦ (seqY (p + i.val)).1,
    fun i ↦ (hstep_spec (seqY (p + i.val))).1,
    fun i ↦ (seqY (p + i.val)).2,
    fun i ↦ (hstep_spec (seqY (p + i.val))).2.1,
    fun i ↦ ?_⟩
  have hge := (hstep_spec (seqY (p + i.val))).2.2
  have hstep_eq : stepY (seqY (p + i.val)) = seqY (p + i.val + 1) := rfl
  rw [hstep_eq] at hge
  by_cases hlast : i.val + 1 = q - p
  · have hmod : (i.val + 1) % (q - p) = 0 := by rw [hlast, Nat.mod_self]
    have hsum : p + i.val + 1 = q := by omega
    have heqY : (seqY (p + (i.val + 1) % (q - p))).1 = (seqY (p + i.val + 1)).1 := by
      rw [hmod, add_zero, hsum, hseq_pq]
    simpa [heqY] using hge
  · have hlt : i.val + 1 < q - p := by omega
    have hmod : (i.val + 1) % (q - p) = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hsum : p + (i.val + 1) % (q - p) = p + i.val + 1 := by omega
    simpa [hsum] using hge

/-- Given a minimal counterexample `(n, s)` and an extremal graph `G ∈ 𝔈(n, s)` whose fortress
is bipartite, there exists a fortress edge `XY` such that every fortress vertex `Z` satisfies
`|X ∩ Z| < 3 * s - n` or `|Y ∩ Z| < 3 * s - n`. -/
theorem exists_fortress_edge_small_inter_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    (hbip : (fortress G s).IsBipartite) :
    ∃ X Y : { X : Finset V // G.IsNIndepSet s X },
      (fortress G s).Adj X Y ∧
        ∀ Z : { X : Finset V // G.IsNIndepSet s X },
          (X.1 ∩ Z.1).card < 3 * s - Fintype.card V ∨
            (Y.1 ∩ Z.1).card < 3 * s - Fintype.card V := by
  obtain ⟨𝒳, 𝒴, hXYbip⟩ := hbip.exists_isBipartiteWith
  obtain ⟨Ystar, _hYstar_mem, hYstar⟩ :=
    exists_mem_right_forall_adj_small_inter hmin hG hXYbip
  obtain ⟨X₀, hX₀_mem, hX₀⟩ :=
    exists_mem_right_forall_adj_small_inter hmin hG hXYbip.symm
  obtain ⟨Y, hX₀Y⟩ := exists_fortress_adj hmin hG X₀
  have hY_good := hX₀ Y hX₀Y.symm
  obtain ⟨X, hYstarX, hX_adj⟩ := exists_fortress_adj_and_adj_of_edge hmin hG hX₀Y Ystar
  have hX_good := hYstar X hYstarX.symm
  have hXY : (fortress G s).Adj X Y := by
    rcases hX_adj with hX₀X | hYX
    · have hX_Y : X ∈ 𝒴 := hXYbip.mem_of_mem_adj hX₀_mem hX₀X
      exact absurd hX_Y (Set.disjoint_left.mp hXYbip.disjoint hX_good.1)
    · exact hYX.symm
  refine ⟨X, Y, hXY, fun Z ↦ ?_⟩
  obtain ⟨W, hZW⟩ := exists_fortress_adj hmin hG Z
  rcases hXYbip.mem_of_adj hZW with ⟨hZ_X, -⟩ | ⟨hZ_Y, -⟩
  · right
    exact hY_good.2 Z hZ_X
  · left
    exact hX_good.2 Z hZ_Y

/-- Two-vertex reduction inequality in addition form: for any minimal counterexample `(n, s)`,
`ex(n - 2, s - 1) + (2 * s - 1) < ex(n, s)`. -/
theorem ramseyTuranNumber_sub_two_sub_one_add_lt {n s : ℕ} (hmin : IsMinCounterexample n s) :
    SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) + (2 * s - 1) <
      SimpleGraph.ramseyTuranNumber 3 n s := by
  have h19 : 19 ≤ n ∧ 7 ≤ s := hmin.ge_nineteen_and_seven
  have hn2 : 2 ≤ n := by omega
  have hs1 : 1 ≤ s := by omega
  have h2s1 : 1 ≤ 2 * s := by omega
  have h3s : n < 3 * s := hmin.lt_three_mul
  have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
    ((isMinCounterexample_def n s).mp hmin).1
  have hg4 := andrasfaiQuad_four n s
  by_cases hδ1 : delta n s = 1
  · have htriv :
        2 * (SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) ≤
          ((n : ℤ) - 2) * ((s : ℤ) - 1) := by
      have h := SimpleGraph.two_mul_ramseyTuranNumber_three_le (n - 2) (s - 1)
      have hcast :
          (2 * SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) ≤
            (((n - 2) * (s - 1) : ℕ) : ℤ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub hn2, Nat.cast_sub hs1] at hcast
      push_cast at hcast
      exact hcast
    have hδ_eq : 11 * (s : ℤ) - 4 * (n : ℤ) = 1 := by
      simpa [delta_def] using hδ1
    have hid :
        ((n : ℤ) - 2) * ((s : ℤ) - 1) =
          2 * SimpleGraph.andrasfaiQuad 4 n s +
            (11 * (s : ℤ) - 4 * (n : ℤ)) * (3 * (n : ℤ) - 8 * (s : ℤ)) -
              (n : ℤ) - 2 * (s : ℤ) + 2 := by
      rw [hg4]
      ring
    rw [hδ_eq] at hid
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) + (2 * (s : ℤ) - 1) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) := by
      linarith
    have hlt_nat :
        ((SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) + (2 * s - 1) : ℕ) : ℤ) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub h2s1]
      push_cast
      exact hlt_int
    exact_mod_cast hlt_nat
  · have hδ_ge : 2 ≤ 11 * (s : ℤ) - 4 * (n : ℤ) := by
      have hpos := hmin.delta_pos
      rw [delta_def] at hpos hδ1
      omega
    have hδ' : delta (n - 2) (s - 1) < delta n s := by
      simp only [delta_def]
      rw [Nat.cast_sub hn2, Nat.cast_sub hs1]
      push_cast
      omega
    have hmin_le : (SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) ≤
        SimpleGraph.andrasfaiQuad 4 (n - 2) (s - 1) :=
      hmin.le_of_delta_lt hδ'
    have hg4_sub := andrasfaiQuad_four (n - 2) (s - 1)
    have hstep :
        SimpleGraph.andrasfaiQuad 4 (n - 2) (s - 1) =
          SimpleGraph.andrasfaiQuad 4 n s -
            2 * (11 * (s : ℤ) - 4 * (n : ℤ)) - 2 * (s : ℤ) + 4 := by
      rw [hg4, hg4_sub, Nat.cast_sub hn2, Nat.cast_sub hs1]
      push_cast
      ring
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) : ℤ) + (2 * (s : ℤ) - 1) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) := by
      linarith
    have hlt_nat :
        ((SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) + (2 * s - 1) : ℕ) : ℤ) <
          (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub h2s1]
      push_cast
      exact hlt_int
    exact_mod_cast hlt_nat

/-- Two-vertex reduction inequality: for any minimal counterexample `(n, s)`,
`ex(n - 2, s - 1) < ex(n, s) - (2 * s - 1)`. -/
theorem ramseyTuranNumber_sub_two_sub_one_lt {n s : ℕ} (hmin : IsMinCounterexample n s) :
    SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) <
      SimpleGraph.ramseyTuranNumber 3 n s - (2 * s - 1) := by
  have h := ramseyTuranNumber_sub_two_sub_one_add_lt hmin
  omega

/-- Edge-count identity for deleting two adjacent vertices of equal degree `s`. -/
private theorem card_edgeFinset_induce_compl_pair_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b₁ b₂ : V} {s : ℕ}
    (hadj : G.Adj b₁ b₂) (hdeg₁ : G.degree b₁ = s) (hdeg₂ : G.degree b₂ = s) :
    #(G.induce ((({b₁, b₂} : Finset V)ᶜ : Finset V) : Set V)).edgeFinset + (2 * s - 1) =
      #G.edgeFinset := by
  set U : Finset V := ({b₁, b₂} : Finset V)ᶜ
  set Gminus := G.induce (U : Set V)
  have hne : b₁ ≠ b₂ := hadj.ne
  have hs1 : 1 ≤ s := by
    have : 0 < G.degree b₁ := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b₂, (G.mem_neighborFinset b₁ b₂).mpr hadj⟩
    omega
  have hsum_G : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hsum_M : ∑ u : ↥(U : Set V), Gminus.degree u = 2 * #Gminus.edgeFinset :=
    Gminus.sum_degrees_eq_twice_card_edges
  have hsplit_V :
      ∑ v : V, G.degree v = G.degree b₁ + G.degree b₂ + ∑ v ∈ U, G.degree v := by
    have hcomp :
        (∑ v ∈ ({b₁, b₂} : Finset V), G.degree v) + ∑ v ∈ U, G.degree v =
          ∑ v : V, G.degree v :=
      Finset.sum_add_sum_compl ({b₁, b₂} : Finset V) (fun v ↦ G.degree v)
    rw [Finset.sum_pair hne] at hcomp
    omega
  have hdeg_split : ∀ u : ↥(U : Set V),
      G.degree u.1 =
        Gminus.degree u + (if G.Adj u.1 b₁ then 1 else 0) + (if G.Adj u.1 b₂ then 1 else 0) := by
    intro u
    rw [degree_eq_sum_ite G u.1, degree_eq_sum_ite Gminus u]
    have hcomp :
        (∑ z ∈ ({b₁, b₂} : Finset V), if G.Adj u.1 z then 1 else 0) +
          (∑ z ∈ U, if G.Adj u.1 z then 1 else 0) =
          ∑ z : V, if G.Adj u.1 z then 1 else 0 :=
      Finset.sum_add_sum_compl ({b₁, b₂} : Finset V) (fun z ↦ if G.Adj u.1 z then 1 else 0)
    rw [Finset.sum_pair hne] at hcomp
    have hU_sum :
        (∑ z ∈ U, if G.Adj u.1 z then 1 else 0) =
          ∑ w : ↥(U : Set V), if Gminus.Adj u w then 1 else 0 :=
      sum_finset_eq_sum_coe U (fun z ↦ if G.Adj u.1 z then 1 else 0)
    omega
  have hsum_U :
      ∑ v ∈ U, G.degree v =
        (∑ u : ↥(U : Set V), Gminus.degree u) +
          (∑ v ∈ U, if G.Adj v b₁ then 1 else 0) +
          (∑ v ∈ U, if G.Adj v b₂ then 1 else 0) := by
    rw [sum_finset_eq_sum_coe U (fun v ↦ G.degree v),
      sum_finset_eq_sum_coe U (fun v ↦ if G.Adj v b₁ then 1 else 0),
      sum_finset_eq_sum_coe U (fun v ↦ if G.Adj v b₂ then 1 else 0)]
    simp_rw [hdeg_split, Finset.sum_add_distrib]
  have hsum_b₁ : (∑ v ∈ U, if G.Adj v b₁ then 1 else 0) + 1 = G.degree b₁ := by
    rw [degree_eq_sum_ite G b₁]
    have hcomp :
        (∑ v ∈ ({b₁, b₂} : Finset V), if G.Adj b₁ v then 1 else 0) +
          (∑ v ∈ U, if G.Adj b₁ v then 1 else 0) =
          ∑ v : V, if G.Adj b₁ v then 1 else 0 :=
      Finset.sum_add_sum_compl ({b₁, b₂} : Finset V) (fun v ↦ if G.Adj b₁ v then 1 else 0)
    rw [Finset.sum_pair hne] at hcomp
    have hsymm :
        (∑ v ∈ U, if G.Adj v b₁ then 1 else 0) = ∑ v ∈ U, if G.Adj b₁ v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm]
    have hb₁_self : (if G.Adj b₁ b₁ then 1 else 0) = 0 := by simp
    have hb₁_b₂ : (if G.Adj b₁ b₂ then 1 else 0) = 1 := by simp [hadj]
    omega
  have hsum_b₂ : (∑ v ∈ U, if G.Adj v b₂ then 1 else 0) + 1 = G.degree b₂ := by
    rw [degree_eq_sum_ite G b₂]
    have hcomp :
        (∑ v ∈ ({b₁, b₂} : Finset V), if G.Adj b₂ v then 1 else 0) +
          (∑ v ∈ U, if G.Adj b₂ v then 1 else 0) =
          ∑ v : V, if G.Adj b₂ v then 1 else 0 :=
      Finset.sum_add_sum_compl ({b₁, b₂} : Finset V) (fun v ↦ if G.Adj b₂ v then 1 else 0)
    rw [Finset.sum_pair hne] at hcomp
    have hsymm :
        (∑ v ∈ U, if G.Adj v b₂ then 1 else 0) = ∑ v ∈ U, if G.Adj b₂ v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm]
    have hb₂_self : (if G.Adj b₂ b₂ then 1 else 0) = 0 := by simp
    have hb₂_b₁ : (if G.Adj b₂ b₁ then 1 else 0) = 1 := by simp [hadj.symm]
    omega
  change #Gminus.edgeFinset + (2 * s - 1) = #G.edgeFinset
  omega

/-- No minimal counterexample `(n, s)` can admit an extremal graph `G ∈ 𝔈(n, s)` whose fortress
is bipartite. -/
theorem false_of_isMinCounterexample_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    (hbip : (fortress G s).IsBipartite) :
    False := by
  classical
  set n := Fintype.card V
  have h19 : 19 ≤ n ∧ 7 ≤ s := hmin.ge_nineteen_and_seven
  have h2s : 2 * s ≤ n := by
    have := hmin.two_mul_lt
    omega
  have h3s : n < 3 * s := hmin.lt_three_mul
  obtain ⟨A₁, A₂, hA₁A₂, hsmall⟩ :=
    exists_fortress_edge_small_inter_of_isBipartite hmin hG hbip
  have hdisj_A : Disjoint A₁.1 A₂.1 := (fortress_adj.mp hA₁A₂).2
  -- First symmetrisation: `G₁ := G.genZykovSymm A₁ B₁` with `B₁ ⊆ A₂`, `|B₁| = 3s - n`.
  obtain ⟨B₁, hB₁_sub, hB₁_card, hG₁_all⟩ :=
    exists_genZykovSymm_extremal h2s hG hdisj_A A₁.2 A₂.2
  let G₁ : SimpleGraph V := G.genZykovSymm (A₁.1 : Set V) (B₁ : Set V)
  have hG₁ : G₁.IsRamseyTuranExtremal 3 s := hG₁_all
  have hA₁B₁ : Disjoint A₁.1 B₁ := hdisj_A.mono_right hB₁_sub
  have hA₁B₁_coe : Disjoint (A₁.1 : Set V) (B₁ : Set V) := Finset.disjoint_coe.mpr hA₁B₁
  have hA₁_G₁ : G₁.IsNIndepSet s A₁.1 :=
    ⟨A₁.2.1.genZykovSymm_left hA₁B₁_coe, A₁.2.card_eq⟩
  have hA₂_G₁ : G₁.IsNIndepSet s A₂.1 := by
    refine ⟨?_, A₂.2.card_eq⟩
    intro u hu v hv huv hadj
    rw [SimpleGraph.genZykovSymm_adj_of_disjoint hA₁B₁_coe] at hadj
    rcases hadj with ⟨-, -, hGuv⟩ | ⟨huA₁, -⟩ | ⟨-, hvA₁⟩
    · exact A₂.2.1 hu hv huv hGuv
    · exact Finset.disjoint_left.mp hdisj_A huA₁ hu
    · exact Finset.disjoint_left.mp hdisj_A hvA₁ hv
  -- Second symmetrisation: `Gstar := G₁.genZykovSymm A₂ B₂` with `B₂ ⊆ A₁`, `|B₂| = 3s - n`.
  obtain ⟨B₂, hB₂_sub, hB₂_card, hGstar_all⟩ :=
    exists_genZykovSymm_extremal h2s hG₁ hdisj_A.symm hA₂_G₁ hA₁_G₁
  let Gstar : SimpleGraph V := G₁.genZykovSymm (A₂.1 : Set V) (B₂ : Set V)
  have hGstar : Gstar.IsRamseyTuranExtremal 3 s := hGstar_all
  obtain ⟨hcf_star, hind_star, hedges_star⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hGstar
  have hA₂B₂ : Disjoint A₂.1 B₂ := hdisj_A.symm.mono_right hB₂_sub
  have hA₂B₂_coe : Disjoint (A₂.1 : Set V) (B₂ : Set V) := Finset.disjoint_coe.mpr hA₂B₂
  have hB₁B₂ : Disjoint B₁ B₂ := hdisj_A.symm.mono hB₁_sub hB₂_sub
  have hB₁_ind_star : Gstar.IsIndepSet (B₁ : Set V) :=
    (hA₂_G₁.1.genZykovSymm_left hA₂B₂_coe).mono (Finset.coe_subset.mpr hB₁_sub)
  have hB₂_ind_star : Gstar.IsIndepSet (B₂ : Set V) :=
    SimpleGraph.isIndepSet_genZykovSymm_right G₁ hA₂B₂_coe
  have hN_B₁ : ∀ b ∈ B₁, Gstar.neighborSet b = (A₁.1 : Set V) := by
    intro b hb
    have hbA₂ : b ∈ (A₂.1 : Set V) := Finset.mem_coe.mpr (hB₁_sub hb)
    have hb_not_B₂ : b ∉ (B₂ : Set V) := Set.disjoint_left.mp hA₂B₂_coe hbA₂
    have hN₁ : G₁.neighborSet b = (A₁.1 : Set V) :=
      SimpleGraph.neighborSet_genZykovSymm_of_mem_right hA₁B₁_coe (Finset.mem_coe.mpr hb)
    ext v
    rw [SimpleGraph.mem_neighborSet]
    dsimp only [Gstar]
    rw [SimpleGraph.genZykovSymm_adj_of_disjoint hA₂B₂_coe]
    constructor
    · rintro (⟨-, -, hG₁bv⟩ | ⟨-, hvB₂⟩ | ⟨hbB₂, -⟩)
      · have hvN : v ∈ G₁.neighborSet b := hG₁bv
        rwa [hN₁] at hvN
      · exact Finset.mem_coe.mpr (hB₂_sub (Finset.mem_coe.mp hvB₂))
      · exact absurd hbB₂ hb_not_B₂
    · intro hvA₁
      by_cases hvB₂ : v ∈ (B₂ : Set V)
      · exact Or.inr (Or.inl ⟨hbA₂, hvB₂⟩)
      · left
        refine ⟨hb_not_B₂, hvB₂, ?_⟩
        change v ∈ G₁.neighborSet b
        rwa [hN₁]
  have hN_B₂ : ∀ b ∈ B₂, Gstar.neighborSet b = (A₂.1 : Set V) := fun b hb ↦
    SimpleGraph.neighborSet_genZykovSymm_of_mem_right hA₂B₂_coe (Finset.mem_coe.mpr hb)
  -- Pick `b₁ ∈ B₁` and `b₂ ∈ B₂`, and delete `{b₁, b₂}`.
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (show 0 < B₁.card by omega)
  obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp (show 0 < B₂.card by omega)
  have hb₁_ne_b₂ : b₁ ≠ b₂ := Finset.disjoint_left.mp hB₁B₂ hb₁ |> fun h hEq ↦ h (hEq ▸ hb₂)
  have hb₁b₂_adj : Gstar.Adj b₁ b₂ := by
    change b₂ ∈ Gstar.neighborSet b₁
    rw [hN_B₁ b₁ hb₁]
    exact Finset.mem_coe.mpr (hB₂_sub hb₂)
  have hdeg_b₁ : Gstar.degree b₁ = s := by
    rw [← Gstar.card_neighborFinset_eq_degree]
    have hnf : Gstar.neighborFinset b₁ = A₁.1 := by
      ext v
      have h := Set.ext_iff.mp (hN_B₁ b₁ hb₁) v
      simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet] using h
    rw [hnf, A₁.2.card_eq]
  have hdeg_b₂ : Gstar.degree b₂ = s := by
    rw [← Gstar.card_neighborFinset_eq_degree]
    have hnf : Gstar.neighborFinset b₂ = A₂.1 := by
      ext v
      have h := Set.ext_iff.mp (hN_B₂ b₂ hb₂) v
      simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet] using h
    rw [hnf, A₂.2.card_eq]
  set U : Finset V := ({b₁, b₂} : Finset V)ᶜ
  set Gminus := Gstar.induce (U : Set V)
  have hcard_U : Fintype.card ↥(U : Set V) = n - 2 := by
    have heq : Fintype.card ↥(U : Set V) = U.card := by
      rw [← Fintype.card_coe U]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)
    rw [heq, Finset.card_compl, Finset.card_pair hb₁_ne_b₂]
  have hedges_minus : #Gminus.edgeFinset + (2 * s - 1) = #Gstar.edgeFinset :=
    card_edgeFinset_induce_compl_pair_add hb₁b₂_adj hdeg_b₁ hdeg_b₂
  have hcf_minus : Gminus.CliqueFree 3 := by
    intro t ht
    let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht' : Gstar.IsNClique 3 t' := by
      refine ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
      intro u hu v hv huv
      simp only [t', Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hu hv
      obtain ⟨u₀, hu₀, rfl⟩ := hu
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      exact ht.1 hu₀ hv₀ (fun h ↦ huv (congrArg Subtype.val h))
    exact hcf_star t' ht'
  have hlt_minus : SimpleGraph.ramseyTuranNumber 3 (n - 2) (s - 1) < #Gminus.edgeFinset := by
    have h56 := ramseyTuranNumber_sub_two_sub_one_add_lt hmin
    have hedges_star' : #Gstar.edgeFinset = SimpleGraph.ramseyTuranNumber 3 n s := hedges_star
    omega
  have hind_minus : s ≤ Gminus.indepNum := by
    by_contra hlt
    have hle : Gminus.indepNum ≤ s - 1 := by omega
    have hle_edges :
        #Gminus.edgeFinset ≤ SimpleGraph.ramseyTuranNumber 3 (Fintype.card ↥(U : Set V)) (s - 1) :=
      SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf_minus hle
    rw [hcard_U] at hle_edges
    omega
  -- Extract an independent set `Z` of size `s` in `Gminus`, hence in `Gstar` avoiding `b₁, b₂`.
  obtain ⟨Zmax, hZmax⟩ := Gminus.exists_isNIndepSet_indepNum
  have hle_Zmax : s ≤ Zmax.card := by
    rw [hZmax.card_eq]
    exact hind_minus
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hle_Zmax
  have hZ₀_ind : Gminus.IsIndepSet (Z₀ : Set ↥(U : Set V)) :=
    hZmax.1.mono (Finset.coe_subset.mpr hZ₀_sub)
  let Z : Finset V := Z₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hZ_card : Z.card = s := by
    rw [Finset.card_map, hZ₀_card]
  have hZ_ind_star : Gstar.IsIndepSet (Z : Set V) := by
    intro u hu v hv huv hadj
    simp only [Z, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at hu hv
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    exact hZ₀_ind hu₀ hv₀ (fun h ↦ huv (congrArg Subtype.val h)) hadj
  have hb₁_not_Z : b₁ ∉ Z := by
    intro hb₁Z
    simp only [Z, Finset.mem_map, Function.Embedding.coeFn_mk] at hb₁Z
    obtain ⟨u₀, _, hu₀⟩ := hb₁Z
    have hmem : b₁ ∈ U := hu₀ ▸ u₀.2
    simp [U] at hmem
  have hb₂_not_Z : b₂ ∉ Z := by
    intro hb₂Z
    simp only [Z, Finset.mem_map, Function.Embedding.coeFn_mk] at hb₂Z
    obtain ⟨u₀, _, hu₀⟩ := hb₂Z
    have hmem : b₂ ∈ U := hu₀ ▸ u₀.2
    simp [U] at hmem
  -- `Z ∪ {b_i}` cannot be independent in `Gstar`, forcing `Z ∩ A_i ≠ ∅` and `Disjoint Z B_i`.
  have hinter_nonempty : ∀ (b : V) (A : Finset V), b ∉ Z → Gstar.neighborSet b = (A : Set V) →
      (Z ∩ A).Nonempty := by
    intro b A hbZ hNb
    have hnot_ind : ¬ Gstar.IsIndepSet ((insert b Z : Finset V) : Set V) := by
      intro hind_ins
      have hle : (insert b Z).card ≤ s := hind_ins.card_le_indepNum.trans hind_star
      rw [Finset.card_insert_of_notMem hbZ, hZ_card] at hle
      omega
    rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hnot_ind
    push Not at hnot_ind
    obtain ⟨u, hu, v, hv, huv, hadj⟩ := hnot_ind
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
    rcases hu with rfl | huZ <;> rcases hv with rfl | hvZ
    · exact absurd rfl huv
    · have hvA : v ∈ (A : Set V) := by
        rw [← hNb]
        exact hadj
      exact ⟨v, Finset.mem_inter.mpr ⟨hvZ, Finset.mem_coe.mp hvA⟩⟩
    · have huA : u ∈ (A : Set V) := by
        rw [← hNb]
        exact hadj.symm
      exact ⟨u, Finset.mem_inter.mpr ⟨huZ, Finset.mem_coe.mp huA⟩⟩
    · exact absurd hadj (hZ_ind_star huZ hvZ huv)
  have hZA₁_ne : (Z ∩ A₁.1).Nonempty := hinter_nonempty b₁ A₁.1 hb₁_not_Z (hN_B₁ b₁ hb₁)
  have hZA₂_ne : (Z ∩ A₂.1).Nonempty := hinter_nonempty b₂ A₂.1 hb₂_not_Z (hN_B₂ b₂ hb₂)
  have hdisj_ZB₁ : Disjoint Z B₁ := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB₁
    obtain ⟨z, hz⟩ := hZA₁_ne
    rw [Finset.mem_inter] at hz
    have hadj : Gstar.Adj x z := by
      change z ∈ Gstar.neighborSet x
      rw [hN_B₁ x hxB₁]
      exact Finset.mem_coe.mpr hz.2
    exact hZ_ind_star hxZ hz.1 hadj.ne hadj
  have hdisj_ZB₂ : Disjoint Z B₂ := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB₂
    obtain ⟨z, hz⟩ := hZA₂_ne
    rw [Finset.mem_inter] at hz
    have hadj : Gstar.Adj x z := by
      change z ∈ Gstar.neighborSet x
      rw [hN_B₂ x hxB₂]
      exact Finset.mem_coe.mpr hz.2
    exact hZ_ind_star hxZ hz.1 hadj.ne hadj
  -- Thus `Z` is already independent in `G`, so `Z ∈ V(fortress G s)`.
  have hZ_ind_G₁ : G₁.IsIndepSet (Z : Set V) :=
    hZ_ind_star.of_genZykovSymm_of_disjoint_right (Finset.disjoint_coe.mpr hdisj_ZB₂)
  have hZ_ind_G : G.IsIndepSet (Z : Set V) :=
    hZ_ind_G₁.of_genZykovSymm_of_disjoint_right (Finset.disjoint_coe.mpr hdisj_ZB₁)
  -- Replacing `Z ∩ A_i` by `B_i` gives an independent set in `Gstar`, forcing `|A_i ∩ Z| ≥ 3s - n`.
  have hinter_ge : ∀ (A B : Finset V),
      Gstar.IsIndepSet (B : Set V) → Disjoint Z B →
      (∀ b ∈ B, Gstar.neighborSet b = (A : Set V)) → B.card ≤ (A ∩ Z).card := by
    intro A B hB_ind hZB hNB
    have hunion_ind : Gstar.IsIndepSet (((Z \ A ∪ B : Finset V) : Set V)) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff] at hu hv
      rcases hu with ⟨huZ, huA⟩ | huB <;> rcases hv with ⟨hvZ, hvA⟩ | hvB
      · exact hZ_ind_star huZ hvZ huv hadj
      · have hu_mem : u ∈ Gstar.neighborSet v := hadj.symm
        rw [hNB v hvB, Finset.mem_coe] at hu_mem
        exact huA hu_mem
      · have hv_mem : v ∈ Gstar.neighborSet u := hadj
        rw [hNB u huB, Finset.mem_coe] at hv_mem
        exact hvA hv_mem
      · exact hB_ind huB hvB huv hadj
    have hdisj_sdiff : Disjoint (Z \ A) B := hZB.mono_left Finset.sdiff_subset
    have hle : (Z \ A ∪ B).card ≤ s := hunion_ind.card_le_indepNum.trans hind_star
    rw [Finset.card_union_of_disjoint hdisj_sdiff] at hle
    have hsplit : (Z \ A).card + (Z ∩ A).card = s := by
      rw [Finset.card_sdiff_add_card_inter, hZ_card]
    rw [Finset.inter_comm]
    omega
  have hge₁ : 3 * s - n ≤ (A₁.1 ∩ Z).card := by
    rw [← hB₁_card]
    exact hinter_ge A₁.1 B₁ hB₁_ind_star hdisj_ZB₁ hN_B₁
  have hge₂ : 3 * s - n ≤ (A₂.1 ∩ Z).card := by
    rw [← hB₂_card]
    exact hinter_ge A₂.1 B₂ hB₂_ind_star hdisj_ZB₂ hN_B₂
  rcases hsmall ⟨Z, hZ_ind_G, hZ_card⟩ with hlt₁ | hlt₂
  · dsimp only at hlt₁
    omega
  · dsimp only at hlt₂
    omega

end Papers.arxiv_2308_06070
