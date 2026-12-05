module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16784.Defs
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

/-!
# Mantel Edge-Count Lower Bound and Tightness for Complete Multigraph Coverings

Formalization of the `2 λ (n - 1)` Mantel edge-count lower bound on the bipartite covering
capacity of `K_n^λ` and all tightness constructions in §2.1 of Noga Alon, *On bipartite coverings
of graphs and multigraphs* (`arXiv:2307.16784v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16784.four_mul_ncard_edgeSet_le_sq_verts`: Mantel's edge bound
  `4 |E(G')| ≤ |V(G')|^2` for bipartite subgraphs.
- `Papers.arxiv_2307_16784.two_mul_sub_one_le_coverCapacity` and
  `Papers.arxiv_2307_16784.two_mul_sub_one_le_minCoverCapacity`: Mantel's double-counting lower
  bound `cap(H) ≥ 2 λ (n - 1)` and `cap(n, λ) ≥ 2 λ (n - 1)` for `n ≥ 2`.
- `Papers.arxiv_2307_16784.minCoverCapacity_add_eq_of_eq`: closure of equality
  `cap(n, λ) = 2 λ (n - 1)` under addition `λ = λ₁ + λ₂`.
- `Papers.arxiv_2307_16784.minCoverCapacity_even_balanced_eq` and
  `Papers.arxiv_2307_16784.infinite_tight_minCoverCapacity_of_even`: tightness for even `n ≥ 2`
  at `λ = (n - 2).choose (n / 2 - 1) = (n / (4n - 4)) * n.choose (n / 2)` and for infinitely many
  positive integers `λ`.
- `Papers.arxiv_2307_16784.minCoverCapacity_div_two_eq_of_isHadamard`: tightness at `λ = n / 2`
  whenever an integer Hadamard matrix of order `n ≥ 2` exists.

## Source correspondence

- `main.tex`, §2.1 lines 205–218:
  `four_mul_ncard_edgeSet_le_sq_verts`, `two_mul_sub_one_le_coverCapacity`,
  `two_mul_sub_one_le_minCoverCapacity`.
- `main.tex`, §2.1 lines 220–226:
  `minCoverCapacity_add_eq_of_eq`, `four_mul_sub_one_mul_choose_eq`,
  `minCoverCapacity_even_balanced_eq`, `infinite_tight_minCoverCapacity_of_even`,
  `minCoverCapacity_div_two_eq_of_isHadamard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16784

open Finset

/-! ### 1. First Lower Bound via Mantel's Inequality -/

/-- In any finite graph, a subgraph `G'` whose induced graph `G'.coe` is bipartite satisfies
`4 * |E(G')| ≤ |V(G')|^2`. -/
theorem four_mul_ncard_edgeSet_le_sq_verts {V : Type*} [Finite V] {G : SimpleGraph V}
    (G' : G.Subgraph) (hbip : G'.coe.IsBipartite) :
    4 * G'.edgeSet.ncard ≤ G'.verts.ncard ^ 2 := by
  have himg : G'.edgeSet.ncard = G'.coe.edgeSet.ncard := by
    rw [← G'.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have henc : 4 * G'.coe.edgeSet.encard ≤ ENat.card G'.verts ^ 2 :=
    hbip.four_mul_encard_edgeSet_le
  rw [← (Set.toFinite G'.coe.edgeSet).cast_ncard_eq, ENat.card_eq_coe_natCard,
    Nat.card_coe_set_eq] at henc
  rw [himg]
  exact_mod_cast henc

/-- Mantel's double-counting lower bound: for any `λ`-fold bipartite covering `H` of the complete
multigraph on a vertex set `V` with `2 ≤ |V|`, the capacity is at least `2 λ (|V| - 1)`. -/
theorem two_mul_sub_one_le_coverCapacity {V ι : Type*} [Fintype V] [Fintype ι] {lam : ℕ}
    (hn : 2 ≤ Fintype.card V) {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    2 * lam * (Fintype.card V - 1) ≤ coverCapacity H := by
  classical
  rw [isCompleteMultigraphBipartiteCover_iff] at hH
  obtain ⟨hbip, hcov⟩ := hH
  let E := (⊤ : SimpleGraph V).edgeFinset
  have hE_card : 2 * #E = Fintype.card V * (Fintype.card V - 1) := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
    have hdvd : 2 ∣ Fintype.card V * (Fintype.card V - 1) :=
      even_iff_two_dvd.mp (Nat.even_mul_pred_self (Fintype.card V))
    exact Nat.mul_div_cancel' hdvd
  have hedge_cov : ∀ e ∈ E, lam ≤ #(Finset.univ.filter fun i : ι ↦ e ∈ (H i).edgeSet) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [E, SimpleGraph.mem_edgeFinset] using he
      have hset : ((Finset.univ.filter fun i : ι ↦ s(u, v) ∈ (H i).edgeSet) : Set ι) =
          {i : ι | (H i).Adj u v} := by
        ext i
        simp
      rw [← Set.ncard_coe_finset, hset]
      exact hcov huv
  have hsum_edges : #E * lam ≤ ∑ i : ι, (H i).edgeSet.ncard := by
    calc
      #E * lam = ∑ _e ∈ E, lam := by simp
      _ ≤ ∑ e ∈ E, #(Finset.univ.filter fun i : ι ↦ e ∈ (H i).edgeSet) :=
          Finset.sum_le_sum hedge_cov
      _ = ∑ e ∈ E, ∑ i : ι, if e ∈ (H i).edgeSet then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ i : ι, ∑ e ∈ E, if e ∈ (H i).edgeSet then 1 else 0 := Finset.sum_comm
      _ = ∑ i : ι, (H i).edgeSet.ncard := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : ((E.filter fun e ↦ e ∈ (H i).edgeSet) : Set (Sym2 V)) = (H i).edgeSet := by
            ext e
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, E, SimpleGraph.mem_edgeFinset]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H i).edgeSet_subset h, h⟩⟩
          rw [← Finset.card_filter, ← Set.ncard_coe_finset, hsub]
  have h4 : Fintype.card V * (2 * lam * (Fintype.card V - 1)) ≤
      Fintype.card V * coverCapacity H := by
    calc
      Fintype.card V * (2 * lam * (Fintype.card V - 1))
          = 2 * (2 * #E) * lam := by
            calc
              Fintype.card V * (2 * lam * (Fintype.card V - 1))
                  = 2 * (Fintype.card V * (Fintype.card V - 1)) * lam := by ring
              _ = 2 * (2 * #E) * lam := by rw [hE_card]
      _ = 4 * (#E * lam) := by ring
      _ ≤ 4 * ∑ i : ι, (H i).edgeSet.ncard := Nat.mul_le_mul_left 4 hsum_edges
      _ = ∑ i : ι, 4 * (H i).edgeSet.ncard := by rw [Finset.mul_sum]
      _ ≤ ∑ i : ι, (H i).verts.ncard ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ four_mul_ncard_edgeSet_le_sq_verts (H i) (hbip i)
      _ ≤ ∑ i : ι, Fintype.card V * (H i).verts.ncard := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hni : (H i).verts.ncard ≤ Fintype.card V := by
            calc
              (H i).verts.ncard ≤ (Set.univ : Set V).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _)
              _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          rw [sq]
          exact Nat.mul_le_mul_right _ hni
      _ = Fintype.card V * coverCapacity H := by
          rw [← Finset.mul_sum, coverCapacity_def]
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- First lower bound on `minCoverCapacity`: `2 * lam * (n - 1) ≤ cap(n, lam)` for `2 ≤ n`. -/
theorem two_mul_sub_one_le_minCoverCapacity {n lam : ℕ} (hn : 2 ≤ n) :
    2 * lam * (n - 1) ≤ minCoverCapacity n lam := by
  rw [le_minCoverCapacity_iff]
  intro m H hH
  simpa [Fintype.card_fin] using two_mul_sub_one_le_coverCapacity (by simpa using hn) hH

/-! ### 2. Tightness Constructions for the First Lower Bound -/

/-- If the Mantel lower bound `cap(n, λ) = 2 λ (n - 1)` is tight for `lam₁` and `lam₂`, then it is
also tight for their sum `lam₁ + lam₂`. -/
theorem minCoverCapacity_add_eq_of_eq {n lam₁ lam₂ : ℕ} (hn : 2 ≤ n)
    (h₁ : minCoverCapacity n lam₁ = 2 * lam₁ * (n - 1))
    (h₂ : minCoverCapacity n lam₂ = 2 * lam₂ * (n - 1)) :
    minCoverCapacity n (lam₁ + lam₂) = 2 * (lam₁ + lam₂) * (n - 1) := by
  apply le_antisymm
  · calc
      minCoverCapacity n (lam₁ + lam₂)
          ≤ minCoverCapacity n lam₁ + minCoverCapacity n lam₂ := minCoverCapacity_add_le n lam₁ lam₂
      _ = 2 * lam₁ * (n - 1) + 2 * lam₂ * (n - 1) := by rw [h₁, h₂]
      _ = 2 * (lam₁ + lam₂) * (n - 1) := by ring
  · exact two_mul_sub_one_le_minCoverCapacity hn

/-- Binomial identity for even `n ≥ 2` relating `(n - 2).choose (n / 2 - 1)` to
`(n / (4 n - 4)) * n.choose (n / 2)`:
`4 * (n - 1) * (n - 2).choose (n / 2 - 1) = n * n.choose (n / 2)`. -/
theorem four_mul_sub_one_mul_choose_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    4 * (n - 1) * (n - 2).choose (n / 2 - 1) = n * n.choose (n / 2) := by
  rcases heven with ⟨k, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hdiv : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
  have hn1 : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
  have hn2 : m + 1 + (m + 1) - 2 = 2 * m := by omega
  have hn0 : m + 1 + (m + 1) = 2 * m + 2 := by omega
  rw [hdiv, hn1, hn2, hn0, Nat.add_sub_cancel]
  have h1 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
    rw [Nat.add_one_mul_choose_eq (2 * m) m, Nat.choose_symm_half m]
  have h2 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ',
      Nat.choose_symm_half m]
    omega
  calc
    4 * (2 * m + 1) * (2 * m).choose m
        = 4 * ((2 * m + 1) * (2 * m).choose m) := by ring
    _ = 4 * ((2 * m + 1).choose m * (m + 1)) := by rw [h1]
    _ = (2 * m + 2) * (2 * (2 * m + 1).choose m) := by ring
    _ = (2 * m + 2) * (2 * m + 2).choose (m + 1) := by rw [h2]

private lemma one_le_choose_even_balanced {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ (n - 2).choose (n / 2 - 1) :=
  Nat.choose_pos (by omega)

private lemma card_filter_mem_not_mem_powersetCard {n m : ℕ} {a b : Fin n} (hab : a ≠ b)
    (hn : n = 2 * m + 2) :
    #(((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).filter
      fun S ↦ a ∈ S ∧ b ∉ S) = (2 * m).choose m := by
  let rest : Finset (Fin n) := (Finset.univ.erase a).erase b
  have ha_rest : a ∉ rest := by simp [rest]
  have hcard_rest : #rest = 2 * m := by
    have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a := by simp [hab.symm]
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hcard_rest, ← Finset.card_powersetCard m rest]
  refine Finset.card_bij (fun S _ ↦ S.erase a) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
    (fun T hT ↦ ⟨insert a T, ?_, Finset.erase_insert
      (fun haT ↦ ha_rest (Finset.mem_powersetCard.mp hT |>.1 haT))⟩)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hS.2.1, hS.1]; omega⟩
    have hxa : x ≠ a := Finset.ne_of_mem_erase hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hxb : x ≠ b := fun h' ↦ hS.2.2 (h' ▸ hxS)
    simp [rest, hxa, hxb]
  · simp only [Finset.mem_filter] at hS₁ hS₂
    rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h]
  · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have haT : a ∉ T := fun ha ↦ ha_rest (hTsub ha)
    have hbT : b ∉ T := fun hb ↦ by
      have := hTsub hb
      simp [rest] at this
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_insert_of_notMem haT, hTcard], Finset.mem_insert_self a T, ?_⟩
    simp [hab.symm, hbT]

/-- For every even `n ≥ 2`, the balanced-bipartition multiplicity
`λ = (n - 2).choose (n / 2 - 1) = (n / (4 n - 4)) * n.choose (n / 2)` achieves equality
`cap(n, λ) = 2 λ (n - 1)`. -/
theorem minCoverCapacity_even_balanced_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    minCoverCapacity n ((n - 2).choose (n / 2 - 1)) =
      2 * ((n - 2).choose (n / 2 - 1)) * (n - 1) := by
  classical
  apply le_antisymm _ (two_mul_sub_one_le_minCoverCapacity hn)
  rcases heven with ⟨k, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let N := m + 1 + (m + 1)
  have hN : N = 2 * m + 2 := by omega
  let z0 : Fin N := ⟨0, by omega⟩
  let idxFinset : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).filter fun S ↦ z0 ∈ S
  have hcard_idx : #idxFinset = (2 * m + 1).choose m := by
    let rest0 : Finset (Fin N) := Finset.univ.erase z0
    have hrest0 : #rest0 = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hrest0, ← Finset.card_powersetCard m rest0]
    refine Finset.card_bij (fun S _ ↦ S.erase z0) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
      (fun T hT ↦ ⟨insert z0 T, ?_, Finset.erase_insert
        (fun hz ↦ Finset.notMem_erase z0 _ (Finset.mem_powersetCard.mp hT |>.1 hz))⟩)
    · simp only [idxFinset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS ⊢
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hS.2, hS.1]; omega⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩
    · simp only [idxFinset, Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h]
    · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hzT : z0 ∉ T := fun hz ↦ Finset.notMem_erase z0 _ (hTsub hz)
      simp [idxFinset, Finset.card_insert_of_notMem hzT, hTcard]
  let H : idxFinset → (⊤ : SimpleGraph (Fin N)).Subgraph := fun S ↦
    completeBipartiteSubgraph (S.1 : Set (Fin N)) (S.1 : Set (Fin N))ᶜ disjoint_compl_right
  have hcov : IsCompleteMultigraphBipartiteCover (Fin N) ((2 * m).choose m) H := by
    rw [isCompleteMultigraphBipartiteCover_iff]
    refine ⟨fun S ↦ isBipartite_coe_completeBipartiteSubgraph _ _ _, fun u v huv ↦ ?_⟩
    let sepAll : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).filter
        fun S ↦ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)
    let sepIn : Finset (Finset (Fin N)) := sepAll.filter fun S ↦ z0 ∈ S
    let sepOut : Finset (Finset (Fin N)) := sepAll.filter fun S ↦ z0 ∉ S
    have hpart : #sepIn + #sepOut = #sepAll := by
      have hdisjIO : Disjoint sepIn sepOut :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunIO : sepIn ∪ sepOut = sepAll := by
        ext S
        by_cases hz : z0 ∈ S <;> simp [sepIn, sepOut, hz]
      rw [← Finset.card_union_of_disjoint hdisjIO, hunIO]
    have hbij_compl : #sepIn = #sepOut := by
      refine Finset.card_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ compl_inj_iff.mp h)
        (fun T hT ↦ ⟨Tᶜ, ?_, compl_compl T⟩)
      · simp only [sepIn, sepOut, sepAll, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_compl] at hS ⊢
        refine ⟨⟨?_, ?_⟩, not_not.mpr hS.2⟩
        · rw [Finset.card_compl, Fintype.card_fin, hS.1.1]; omega
        · rcases hS.1.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact Or.inr ⟨hv, not_not.mpr hu⟩
          · exact Or.inl ⟨hu, not_not.mpr hv⟩
      · simp only [sepIn, sepOut, sepAll, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_compl] at hT ⊢
        refine ⟨⟨?_, ?_⟩, hT.2⟩
        · rw [Finset.card_compl, Fintype.card_fin, hT.1.1]; omega
        · rcases hT.1.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact Or.inr ⟨hv, not_not.mpr hu⟩
          · exact Or.inl ⟨hu, not_not.mpr hv⟩
    have hsepAll_card : #sepAll = 2 * (2 * m).choose m := by
      let A := ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).filter fun S ↦ u ∈ S ∧ v ∉ S
      let B := ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).filter fun S ↦ v ∈ S ∧ u ∉ S
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro S hSA hSB
        simp only [A, B, Finset.mem_filter] at hSA hSB
        exact hSB.2.2 hSA.2.1
      have hunionAB : sepAll = A ∪ B := by
        ext S
        simp [sepAll, A, B, filter_or]
      rw [hunionAB, Finset.card_union_of_disjoint hdisjAB,
        card_filter_mem_not_mem_powersetCard huv hN,
        card_filter_mem_not_mem_powersetCard huv.symm hN]
      omega
    have hsepIn_card : #sepIn = (2 * m).choose m := by omega
    have hsub_ncard : #sepIn = {S : idxFinset | (H S).Adj u v}.ncard := by
      have hset : ((idxFinset.attach.filter fun S ↦ (H S).Adj u v) : Set idxFinset) =
          {S : idxFinset | (H S).Adj u v} := by
        ext S
        simp
      rw [← hset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun S hS ↦ ⟨S, ?_⟩) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ congrArg Subtype.val h)
        (fun S hS ↦ ⟨S.1, ?_, Subtype.ext rfl⟩)
      · simp only [sepIn, sepAll, Finset.mem_filter] at hS
        exact Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
      · simp only [sepIn, sepAll, Finset.mem_filter] at hS
        simpa [H] using hS.1.2
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and, H,
          completeBipartiteSubgraph_adj, Set.mem_compl_iff, Finset.mem_coe] at hS
        have hSm := Finset.mem_filter.mp S.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSm.1, hS⟩, hSm.2⟩
    omega
  have hcap : coverCapacity H = 2 * ((2 * m).choose m) * (2 * m + 1) := by
    have hverts : ∀ S : idxFinset, (H S).verts.ncard = N := fun S ↦ by
      simp [H, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hmul : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
      rw [Nat.add_one_mul_choose_eq (2 * m) m, Nat.choose_symm_half m]
    rw [coverCapacity_def]
    simp only [hverts, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      hcard_idx, hN]
    calc
      (2 * m + 1).choose m * (2 * m + 2)
          = 2 * ((2 * m + 1).choose m * (m + 1)) := by ring
      _ = 2 * ((2 * m + 1) * (2 * m).choose m) := by rw [hmul]
      _ = 2 * (2 * m).choose m * (2 * m + 1) := by ring
  have hdiv : N / 2 - 1 = m := by omega
  have hN1 : N - 1 = 2 * m + 1 := by omega
  have hN2 : N - 2 = 2 * m := by omega
  change minCoverCapacity N ((N - 2).choose (N / 2 - 1)) ≤
    2 * ((N - 2).choose (N / 2 - 1)) * (N - 1)
  rw [hdiv, hN1, hN2, ← hcap]
  exact minCoverCapacity_le_coverCapacity (Fintype.card_fin N) hcov

/-- For every even `n ≥ 2`, there are infinitely many positive integers `λ` for which
`minCoverCapacity n λ = 2 * λ * (n - 1)`. -/
theorem infinite_tight_minCoverCapacity_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    {lam : ℕ | 1 ≤ lam ∧ minCoverCapacity n lam = 2 * lam * (n - 1)}.Infinite := by
  let lam₀ := (n - 2).choose (n / 2 - 1)
  have hlam₀_pos : 1 ≤ lam₀ := one_le_choose_even_balanced hn
  have htight : ∀ k : ℕ, minCoverCapacity n ((k + 1) * lam₀) = 2 * ((k + 1) * lam₀) * (n - 1) := by
    intro k
    induction k with
    | zero =>
      simpa [lam₀] using minCoverCapacity_even_balanced_eq hn heven
    | succ k ih =>
      rw [show (k + 1 + 1) * lam₀ = (k + 1) * lam₀ + lam₀ by ring]
      exact minCoverCapacity_add_eq_of_eq hn ih (minCoverCapacity_even_balanced_eq hn heven)
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 1) * lam₀) ?_ ?_
  · intro a b hab
    have hmul := Nat.eq_of_mul_eq_mul_right (by omega : 0 < lam₀) hab
    omega
  · intro k
    exact ⟨Nat.le_mul_of_pos_left lam₀ (Nat.succ_pos k) |>.trans' hlam₀_pos, htight k⟩

/-- If there exists an integer Hadamard matrix of order `n ≥ 2`, then the Mantel lower bound is
tight at `λ = n / 2`: `minCoverCapacity n (n / 2) = 2 * (n / 2) * (n - 1)`. -/
theorem minCoverCapacity_div_two_eq_of_isHadamard {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsHadamard) :
    minCoverCapacity n (n / 2) = 2 * (n / 2) * (n - 1) := by
  classical
  apply le_antisymm _ (two_mul_sub_one_le_minCoverCapacity hn)
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₁₀ : Fin n := ⟨0, by omega⟩
  let j₂₀ : Fin n := ⟨1, by omega⟩
  have hpmA : ∀ i j : Fin n, A i j = 1 ∨ A i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j)
  let B : Fin n → Fin n → ℤ := fun i j ↦ A i j * A i₀ j
  have hpmB : ∀ i j : Fin n, B i j = 1 ∨ B i j = -1 := by
    intro i j
    rcases hpmA i j with hi | hi <;> rcases hpmA i₀ j with h0 | h0 <;> simp [B, hi, h0]
  have hB0 : ∀ j : Fin n, B i₀ j = 1 := by
    intro j
    rcases hpmA i₀ j with h0 | h0 <;> simp [B, h0]
  have horthA : ∀ ⦃u v : Fin n⦄, u ≠ v → ∑ i : Fin n, A i u * A i v = 0 := by
    intro u v huv
    have h := congr_fun (congr_fun hA.conjTranspose_mul u) v
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, huv] using h
  have hdiff_count : ∀ ⦃u v : Fin n⦄, u ≠ v →
      2 * #(Finset.univ.filter fun i : Fin n ↦ B i u ≠ B i v) = n := by
    intro u v huv
    have horthB : ∑ i : Fin n, B i u * B i v = 0 := by
      have hrew : ∀ i : Fin n, B i u * B i v = (A i₀ u * A i₀ v) * (A i u * A i v) :=
        fun i ↦ by dsimp [B]; ring
      simp_rw [hrew, ← Finset.mul_sum, horthA huv, mul_zero]
    have hterm : ∀ i : Fin n, (1 - B i u * B i v : ℤ) =
        if B i u ≠ B i v then 2 else 0 := by
      intro i
      rcases hpmB i u with hu | hu <;> rcases hpmB i v with hv | hv <;> simp [hu, hv]
    have hsumZ : (2 * #(Finset.univ.filter fun i : Fin n ↦ B i u ≠ B i v) : ℤ) = (n : ℤ) := by
      calc
        (2 * #(Finset.univ.filter fun i : Fin n ↦ B i u ≠ B i v) : ℤ)
            = ∑ i : Fin n, if B i u ≠ B i v then (2 : ℤ) else 0 := by
                rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs <;> simp
        _ = ∑ i : Fin n, (1 - B i u * B i v : ℤ) :=
            Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
        _ = (n : ℤ) - ∑ i : Fin n, B i u * B i v := by simp [Finset.sum_sub_distrib]
        _ = (n : ℤ) := by rw [horthB, sub_zero]
    exact_mod_cast hsumZ
  have hn_even : 2 * (n / 2) = n := by
    have h01 := hdiff_count (u := j₁₀) (v := j₂₀) (by simp [j₁₀, j₂₀])
    omega
  let ι := {i : Fin n // i ≠ i₀}
  have hdisjLR : ∀ i : ι, Disjoint {j : Fin n | B i.1 j = 1} {j : Fin n | B i.1 j = -1} := by
    intro i
    rw [Set.disjoint_left]
    intro j hj1 hj2
    simp only [Set.mem_ofPred_eq] at hj1 hj2
    omega
  let H : ι → (⊤ : SimpleGraph (Fin n)).Subgraph := fun i ↦
    completeBipartiteSubgraph {j : Fin n | B i.1 j = 1} {j : Fin n | B i.1 j = -1} (hdisjLR i)
  have hcov : IsCompleteMultigraphBipartiteCover (Fin n) (n / 2) H := by
    rw [isCompleteMultigraphBipartiteCover_iff]
    refine ⟨fun i ↦ isBipartite_coe_completeBipartiteSubgraph _ _ _, fun u v huv ↦ ?_⟩
    have hadj_iff : ∀ i : ι, (H i).Adj u v ↔ B i.1 u ≠ B i.1 v := by
      intro i
      simp only [H, completeBipartiteSubgraph_adj, Set.mem_ofPred_eq]
      rcases hpmB i.1 u with hu | hu <;> rcases hpmB i.1 v with hv | hv <;> simp [hu, hv]
    have hset : {i : ι | (H i).Adj u v}.ncard =
        #(Finset.univ.filter fun i : Fin n ↦ B i u ≠ B i v) := by
      have hcoe : ((Finset.univ.filter fun i : ι ↦ B i.1 u ≠ B i.1 v) : Set ι) =
          {i : ι | (H i).Adj u v} := by
        ext i
        simp [hadj_iff i]
      rw [← hcoe, Set.ncard_coe_finset]
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi0 : i ≠ i₀ := by
          rintro rfl
          exact hi (by rw [hB0 u, hB0 v])
        exact ⟨⟨i, hi0⟩, by simp [hi], rfl⟩
    have h2 := hdiff_count huv
    omega
  have hcap : coverCapacity H = 2 * (n / 2) * (n - 1) := by
    have hverts : ∀ i : ι, (H i).verts.ncard = n := by
      intro i
      have huniv : {j : Fin n | B i.1 j = 1} ∪ {j : Fin n | B i.1 j = -1} = Set.univ := by
        ext j
        simpa using hpmB i.1 j
      simp [H, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hcard_ι : Fintype.card ι = n - 1 := by
      simp [ι]
    rw [coverCapacity_def]
    simp only [hverts, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_ι]
    calc
      (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
      _ = 2 * (n / 2) * (n - 1) := congrArg (· * (n - 1)) hn_even.symm
  rw [← hcap]
  exact minCoverCapacity_le_coverCapacity (Fintype.card_fin n) hcov

end Papers.arxiv_2307_16784
