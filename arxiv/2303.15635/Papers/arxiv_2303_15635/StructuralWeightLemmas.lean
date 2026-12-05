module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15635.PrelimLemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Degree and Perron-Weight Estimates (`arXiv:2303.15635`, Section 4)

Degree lower bounds, closed two-ball bipartite edge bounds, Perron weight refinements, and exact
cardinality of `veryLargeWeightSet` together with cardinality bounds on `commonRSet` and
`exceptionalSet` from Section 4 of Dheer Noal Desai, *Spectral Turán problems for intersecting
even cycles* (`main.tex`, `lines 515–682`), under standard Lean
axioms.

## Main declarations

- `completeBipartiteGraph_isContained_of_disjoint`
- `degree_ge_and_card_largeWeightSet_lt` (and `_of_isContained_iec`, `_of_isSpexExtremal`)
- `adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight`,
  `card_filter_degIn_ge_kappa_of_degree_lt`, `degree_ge_of_mem_veryLargeWeightSet` (and
  `_of_isSpexExtremal`)
- `card_filter_degIn_ge_kappa_of_between_gt`,
  `card_edgeFinset_between_smallWeight_insert_largeWeight_bounds` (and `_of_isSpexExtremal`)
- `veryLargeWeightSet_bounds_and_card_eq` (and `_of_isContained_iec`, `_of_isSpexExtremal`)

## Source correspondence

Corresponds to `main.tex`, Section 4 (`lines 515–682`):
- `\label{degrees of vertices in L}`: `degree_ge_and_card_largeWeightSet_lt`,
  `degree_ge_and_card_largeWeightSet_lt_of_isContained_iec`,
  `degree_ge_and_card_largeWeightSet_lt_of_isSpexExtremal`.
- `\eqref{upperbound on lambdasq 2}`: `adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight`.
- `\label{claim in many edges on (L, MUT)}`: `card_filter_degIn_ge_kappa_of_degree_lt`.
- `\label{mindegrees for vertices in L'}`: `degree_ge_of_mem_veryLargeWeightSet`,
  `degree_ge_of_mem_veryLargeWeightSet_of_isSpexExtremal`.
- `\label{claim in many edges on (L, MUT) modified}`: `card_filter_degIn_ge_kappa_of_between_gt`.
- `\label{neighborhood of x, L}`: `card_edgeFinset_between_smallWeight_insert_largeWeight_bounds`,
  `card_edgeFinset_between_smallWeight_insert_largeWeight_bounds_of_isSpexExtremal`.
- `\label{precise size of L}` and partition bounds (`lines 651–682`):
  `veryLargeWeightSet_bounds_and_card_eq`,
  `veryLargeWeightSet_bounds_and_card_eq_of_isContained_iec`,
  `veryLargeWeightSet_bounds_and_card_eq_of_isSpexExtremal`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

section Helpers

/-- Any two disjoint vertex subsets `A, B` of sizes `a, b` with all cross-pairs adjacent yield a
subgraph copy `completeBipartiteGraph (Fin a) (Fin b) ⊑ G`. -/
theorem completeBipartiteGraph_isContained_of_disjoint {V : Type*}
    {G : SimpleGraph V} {A B : Finset V} {a b : ℕ} (hdisj : Disjoint A B)
    (hA : #A = a) (hB : #B = b) (hadj : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w) :
    completeBipartiteGraph (Fin a) (Fin b) ⊑ G := by
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
  let eB : Fin b ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])).symm
  let f : Fin a ⊕ Fin b → V | .inl i => (eA i).1 | .inr j => (eB j).1
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq <;> dsimp only [f] at heq
    · exact congrArg Sum.inl (eA.injective (Subtype.ext heq))
    · exact False.elim (Finset.disjoint_left.mp hdisj (eA i₁).2 (heq ▸ (eB j₂).2))
    · exact False.elim (Finset.disjoint_left.mp hdisj (eA i₂).2 (heq.symm ▸ (eB j₁).2))
    · exact congrArg Sum.inr (eB.injective (Subtype.ext heq))
  refine ⟨⟨f, fun {u w} huw ↦ ?_⟩, hf_inj⟩
  rcases u with i | j <;> rcases w with i' | j' <;>
    [simp at huw; exact hadj (eA i).1 (eA i).2 (eB j').1 (eB j').2;
      exact (hadj (eA i').1 (eA i').2 (eB j).1 (eB j).2).symm; simp at huw]

private lemma exists_nat_rpow_ge {B δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ B ≤ (N : ℝ) ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk_mul : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * δ := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk |>.le
    push_cast; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ (m * (k + 1)), Nat.one_le_pow _ _ (by decide), ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
  have hexp : (m : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul, mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg m) hk_mul
  exact hm.le.trans ((Real.rpow_natCast 2 m).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp))

private lemma edist_eq_two_of_adj_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w) :
    G.edist u w = 2 := by
  have hle : G.edist u w ≤ 2 := by
    simpa using (Walk.cons huv (Walk.cons hvw .nil)).edist_le
  have h0 : G.edist u w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff]
  have h1 : G.edist u w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
  cases hed : G.edist u w with
  | top => rw [hed] at hle; simp at hle
  | coe d =>
    have hd : d ≤ 2 := by simpa [hed] using hle
    have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [hed, h])
    have hd1 : d ≠ 1 := fun h ↦ h1 (by simp [hed, h])
    exact congrArg Nat.cast (by omega : d = 2)

private lemma sum_degIn_eq_two_mul_card_edgeFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] :
    ∑ u ∈ A, #(A ∩ G.neighborFinset u) = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  rw [← (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges,
    ← Finset.sum_coe_sort A (fun u ↦ #(A ∩ G.neighborFinset u))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_inter.mp hy).1⟩) (fun y hy ↦ by
      rw [mem_neighborFinset]; exact (G.mem_neighborFinset u.1 y).mp (Finset.mem_inter.mp hy).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ⟨y.1, by
      rw [mem_neighborFinset] at hy
      exact Finset.mem_inter.mpr ⟨y.2, (G.mem_neighborFinset u.1 y.1).mpr hy⟩, Subtype.ext rfl⟩)

private lemma sum_degIn_eq_card_edgeFinset_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    [DecidableRel (G.between (A : Set V) (B : Set V)).Adj] :
    ∑ u ∈ A, #(B ∩ G.neighborFinset u) = (G.between (A : Set V) (B : Set V)).edgeFinset.card := by
  have hbip : (G.between (A : Set V) (B : Set V)).IsBipartiteWith (A : Set V) (B : Set V) :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun _ _ h ↦ (between_adj.mp h).2⟩
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← card_neighborFinset_eq_degree]; congr 1; ext w
  simp only [Finset.mem_inter, mem_neighborFinset, between_adj, mem_coe]
  exact ⟨fun ⟨hw, huw⟩ ↦ ⟨huw, Or.inl ⟨hu, hw⟩⟩, fun ⟨huw, hside⟩ ↦ hside.elim
    (fun ⟨_, hw⟩ ↦ ⟨hw, huw⟩) (fun ⟨hu', _⟩ ↦ absurd hu (Finset.disjoint_right.mp hdisj hu'))⟩

private lemma smallWeight_union_largeWeight_one_eq_neighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (α : ℝ) (v : V) :
    distLayerIn G (smallWeightSet x α) v 1 ∪ distLayerIn G (largeWeightSet x α) v 1 =
      G.neighborFinset v := by
  ext u; simp only [mem_distLayerIn, Finset.mem_union, mem_smallWeightSet, mem_largeWeightSet,
    Nat.cast_one, edist_eq_one_iff_adj, G.mem_neighborFinset]
  exact ⟨fun h ↦ h.elim And.right And.right,
    fun hadj ↦ (lt_or_ge (x u) α).elim (fun h ↦ Or.inl ⟨h, hadj⟩) (fun h ↦ Or.inr ⟨h, hadj⟩)⟩

private lemma adjSpectralRadius_sq_mul_eq_deg_add_induce_add_distLayer_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    G.adjSpectralRadius ^ 2 * x v = (G.degree v : ℝ) * x v +
      (∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, x w) +
      (∑ u ∈ G.neighborFinset v, ∑ w ∈ distLayer G v 2 ∩ G.neighborFinset u, x w) := by
  have hrow : ∀ u : V, G.adjSpectralRadius * x u = ∑ w ∈ G.neighborFinset u, x w :=
    fun u ↦ adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig u
  have hlam2 : G.adjSpectralRadius ^ 2 * x v =
      ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset u, x w := by
    rw [sq, mul_assoc, hrow v, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ hrow u
  let N₁ := G.neighborFinset v; let N₂ := distLayer G v 2
  have hdisj : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]; rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G v (by decide : 1 ≠ 2)
  have hsplit_u : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w =
      x v + (∑ w ∈ N₁ ∩ G.neighborFinset u, x w) + (∑ w ∈ N₂ ∩ G.neighborFinset u, x w) :=
      fun u hu ↦ by
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hset : G.neighborFinset u =
        insert v ((N₁ ∩ G.neighborFinset u) ∪ (N₂ ∩ G.neighborFinset u)) := by
      ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
        N₁, N₂, mem_distLayer]
      refine ⟨fun huw ↦ ?_, fun h ↦ by rcases h with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hvu.symm;
        exact h; exact h]⟩
      by_cases hwv : w = v
      · exact Or.inl hwv
      · by_cases hvw : G.Adj v w
        · exact Or.inr (Or.inl ⟨hvw, huw⟩)
        · exact Or.inr (Or.inr ⟨edist_eq_two_of_adj_adj hvu huw (Ne.symm hwv) hvw, huw⟩)
    conv_lhs => rw [hset]
    rw [Finset.sum_insert (by simp [N₁, N₂]), Finset.sum_union
      (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj), add_assoc]
  rw [hlam2, Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, G.card_neighborFinset_eq_degree v, nsmul_eq_mul]

private lemma not_degIn_filter_ge_of_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hfree : (intersectingEvenCycle k).Free G) {x : V → ℝ} {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL_lt : (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2) (v : V)
    (hn_c : Nat.ceil (((kappaVal k + t - 1 : ℕ) : ℝ) *
        ((Nat.ceil (12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2)).choose (kappaVal k) : ℝ) /
        (ε * α ^ 2 / (12500 * (kappaVal k : ℝ) ^ 3))) + 1 ≤ Fintype.card V) :
    ¬ ε * α ^ 2 / (12500 * (kappaVal k : ℝ) ^ 3) * (Fintype.card V : ℝ) ≤
      (#((distLayerIn G (smallWeightSet x α) v 1).filter fun u ↦
        kappaVal k ≤ degIn G (distLayerIn G (largeWeightSet x α) v 1 ∪
          distLayerIn G (largeWeightSet x α) v 2) u) : ℝ) := by
  intro hD_ge
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := by
    cases t with
    | zero =>
      have h0 : κ = 0 := by simp [κ, kappaVal_def]
      exfalso; refine hfree ⟨⟨fun w ↦ match w with | none => v | some s => s.1.elim0, ?_⟩, ?_⟩
      · rintro (_ | ⟨i, _⟩) (_ | ⟨j, _⟩) h <;>
          first | exact False.elim h | exact j.elim0 | exact i.elim0
      · rintro (_ | ⟨i, _⟩) (_ | ⟨j, _⟩) _ <;> [rfl; exact j.elim0; exact i.elim0; exact i.elim0]
    | succ t' => exact le_trans (Nat.succ_pos t') (le_kappaVal_of_two_le hk)
  let δ_c : ℝ := ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3)
  have hδc_pos : 0 < δ_c := by positivity
  let M_L : ℕ := Nat.ceil (12500 * (κ : ℝ) ^ 3 / α ^ 2)
  let c_num : ℝ := ((κ + t - 1 : ℕ) : ℝ) * (M_L.choose κ : ℝ) / δ_c
  have hceil_lt : Nat.ceil c_num < Fintype.card V := by dsimp only [c_num, M_L, δ_c, κ]; omega
  have hgt_n : c_num < (Fintype.card V : ℝ) :=
    (Nat.le_ceil c_num).trans_lt (Nat.cast_lt.mpr hceil_lt)
  have hid : δ_c * c_num = ((κ + t - 1 : ℕ) : ℝ) * (M_L.choose κ : ℝ) := by
    dsimp [c_num]; field_simp [hδc_pos.ne']
  have hD_gt_R : ((κ + t - 1 : ℕ) : ℝ) * (M_L.choose κ : ℝ) < δ_c * (Fintype.card V : ℝ) := by
    linarith [mul_lt_mul_of_pos_left hgt_n hδc_pos]
  let S₁ := distLayerIn G (smallWeightSet x α) v 1
  let L₁₂ := distLayerIn G (largeWeightSet x α) v 1 ∪ distLayerIn G (largeWeightSet x α) v 2
  let D := S₁.filter fun u ↦ κ ≤ degIn G L₁₂ u
  have hD_gt : (κ + t - 1) * M_L.choose κ < #D := by exact_mod_cast hD_gt_R.trans_le hD_ge
  have hL_le : #(largeWeightSet x α) ≤ M_L := Nat.cast_le.mp (hL_lt.le.trans (Nat.le_ceil _))
  have hL12_sub : L₁₂ ⊆ largeWeightSet x α := fun w hw ↦
    (Finset.mem_union.mp hw).elim (fun h ↦ (mem_distLayerIn.mp h).1)
      (fun h ↦ (mem_distLayerIn.mp h).1)
  have hdeg_D : ∀ u ∈ D, κ ≤ #(L₁₂ ∩ G.neighborFinset u) := fun u hu ↦ by
    simpa [degIn_def] using (Finset.mem_filter.mp hu).2
  let g : V → Finset V :=
    fun u ↦ if hu : u ∈ D then (Finset.exists_subset_card_eq (hdeg_D u hu)).choose else ∅
  have hg_spec : ∀ u (hu : u ∈ D), g u ⊆ L₁₂ ∩ G.neighborFinset u ∧ #(g u) = κ := fun u hu ↦ by
    simpa only [g, hu, ↓reduceDIte] using (Finset.exists_subset_card_eq (hdeg_D u hu)).choose_spec
  let P := L₁₂.powersetCard κ
  have hg_mem : ∀ u ∈ D, g u ∈ P := fun u hu ↦
    Finset.mem_powersetCard.mpr ⟨(hg_spec u hu).1.trans Finset.inter_subset_left, (hg_spec u hu).2⟩
  have hP_card : #P ≤ M_L.choose κ := Finset.card_powersetCard κ L₁₂ ▸
    Nat.choose_le_choose κ ((Finset.card_le_card hL12_sub).trans hL_le)
  have hex : ∃ K ∈ P, κ + t - 1 < #(D.filter fun u ↦ g u = K) := by
    by_contra! hle
    have hsum_le := Finset.sum_le_sum hle
    rw [(Finset.card_eq_sum_card_fiberwise hg_mem).symm, Finset.sum_const, smul_eq_mul,
      mul_comm] at hsum_le
    have := Nat.mul_le_mul_left (κ + t - 1) hP_card; omega
  obtain ⟨K, hKP, hK_gt⟩ := hex
  obtain ⟨hK_sub, hK_card⟩ := Finset.mem_powersetCard.mp hKP
  obtain ⟨B, hB_sub, hB_card⟩ :=
    Finset.exists_subset_card_eq (by omega : κ + t ≤ #(D.filter fun u ↦ g u = K))
  have hv_not_K : v ∉ K := fun hvK ↦ by
    rcases Finset.mem_union.mp (hK_sub hvK) with h | h <;>
      exact absurd (mem_distLayerIn.mp h).2 (by simp)
  have hBS1 : B ⊆ S₁ := fun b hb ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hB_sub hb)).1).1
  have hdisj : Disjoint (insert v K) B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    have hbS1 := mem_distLayerIn.mp (hBS1 hb)
    rcases Finset.mem_insert.mp ha with rfl | haK
    · have := hbS1.2; simp at this
    · exact Finset.disjoint_left.mp (disjoint_largeWeightSet_smallWeightSet x α)
        (hL12_sub (hK_sub haK)) hbS1.1
  refine hfree ((intersectingEvenCycle_isContained_completeBipartiteGraph hk).trans
    (completeBipartiteGraph_isContained_of_disjoint hdisj
      (by rw [Finset.card_insert_of_notMem hv_not_K, hK_card]) hB_card fun a ha b hb ↦ ?_))
  obtain ⟨hbD, hgb⟩ := Finset.mem_filter.mp (hB_sub hb)
  rcases Finset.mem_insert.mp ha with rfl | haK
  · have hb_edist := (mem_distLayerIn.mp (hBS1 hb)).2
    rwa [Nat.cast_one, edist_eq_one_iff_adj] at hb_edist
  · exact ((G.mem_neighborFinset b a).mp
      (Finset.mem_inter.mp ((hg_spec b hbD).1 (hgb.symm ▸ haK))).2).symm

private lemma card_edgeFinset_between_lt_of_filter_degIn_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn1 : 1 ≤ Fintype.card V) {x : V → ℝ} {ε α : ℝ}
    (hα : 0 < α) {κ : ℕ} (hκ1 : 1 ≤ κ)
    (hL_lt : (#(largeWeightSet x α) : ℝ) < 12500 * (κ : ℝ) ^ 3 / α ^ 2) (v : V)
    (hD_lt : (#((distLayerIn G (smallWeightSet x α) v 1).filter fun u ↦
        κ ≤ degIn G (distLayerIn G (largeWeightSet x α) v 1 ∪
          distLayerIn G (largeWeightSet x α) v 2) u) : ℝ) <
      ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3) * (Fintype.card V : ℝ)) :
    ((G.between (distLayerIn G (smallWeightSet x α) v 1 : Set V)
      ((distLayerIn G (largeWeightSet x α) v 1 ∪
        distLayerIn G (largeWeightSet x α) v 2 : Finset V) : Set V)).edgeFinset.card : ℝ) <
      ((κ : ℝ) - 1) * (#(distLayerIn G (smallWeightSet x α) v 1) : ℝ) +
        ε * (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn1
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ1
  let S₁ := distLayerIn G (smallWeightSet x α) v 1
  let L₁₂ := distLayerIn G (largeWeightSet x α) v 1 ∪ distLayerIn G (largeWeightSet x α) v 2
  let D := S₁.filter fun u ↦ κ ≤ degIn G L₁₂ u
  change (#D : ℝ) < ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3) * (Fintype.card V : ℝ) at hD_lt
  have hL12_sub : L₁₂ ⊆ largeWeightSet x α := fun u hu ↦
    (Finset.mem_union.mp hu).elim (fun h ↦ (mem_distLayerIn.mp h).1)
      (fun h ↦ (mem_distLayerIn.mp h).1)
  have hdisj : Disjoint S₁ L₁₂ := Disjoint.mono (fun u hu ↦ (mem_distLayerIn.mp hu).1) hL12_sub
    (disjoint_largeWeightSet_smallWeightSet x α).symm
  have hbet_eq : ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) =
      (∑ u ∈ S₁ \ D, (degIn G L₁₂ u : ℝ)) + (∑ u ∈ D, (degIn G L₁₂ u : ℝ)) := by
    have h1 := (sum_degIn_eq_card_edgeFinset_between G hdisj).symm
    have h2 : ∑ u ∈ S₁, #(L₁₂ ∩ G.neighborFinset u) =
        (∑ u ∈ S₁ \ D, #(L₁₂ ∩ G.neighborFinset u)) + ∑ u ∈ D, #(L₁₂ ∩ G.neighborFinset u) := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset (Finset.filter_subset _ S₁ : D ⊆ S₁)]
      exact Finset.sum_union disjoint_sdiff_self_left
    simp_rw [degIn_def]; rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]
    exact congrArg Nat.cast (h1.trans h2)
  have h_lo : ∑ u ∈ S₁ \ D, (degIn G L₁₂ u : ℝ) ≤ ((κ : ℝ) - 1) * (#S₁ : ℝ) := by
    have hnat : ∑ u ∈ S₁ \ D, degIn G L₁₂ u ≤ (κ - 1) * #S₁ := calc
      ∑ u ∈ S₁ \ D, degIn G L₁₂ u ≤ ∑ _u ∈ S₁ \ D, (κ - 1) := Finset.sum_le_sum fun u hu ↦ by
        have hnot : ¬ κ ≤ degIn G L₁₂ u := fun hge ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hge⟩)
        omega
      _ = #(S₁ \ D) * (κ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (κ - 1) * #S₁ :=
        mul_comm #S₁ (κ - 1) ▸ Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    have hR : (∑ u ∈ S₁ \ D, (degIn G L₁₂ u : ℝ)) ≤ ((κ - 1 : ℕ) : ℝ) * (#S₁ : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hκ1, Nat.cast_one] at hR
  have h_hi : ∑ u ∈ D, (degIn G L₁₂ u : ℝ) < ε * (Fintype.card V : ℝ) := by
    have hsum_le : ∑ u ∈ D, (degIn G L₁₂ u : ℝ) ≤ (#D : ℝ) * (#(largeWeightSet x α) : ℝ) := calc
      ∑ u ∈ D, (degIn G L₁₂ u : ℝ) ≤ ∑ _u ∈ D, (#(largeWeightSet x α) : ℝ) :=
        Finset.sum_le_sum fun u _ ↦
        Nat.cast_le.mpr ((degIn_le_card G L₁₂ u).trans (Finset.card_le_card hL12_sub))
      _ = (#D : ℝ) * (#(largeWeightSet x α) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    let C_L : ℝ := 12500 * (κ : ℝ) ^ 3 / α ^ 2
    have hprod_lt : (#D : ℝ) * (#(largeWeightSet x α) : ℝ) < ε * (Fintype.card V : ℝ) := calc
      (#D : ℝ) * (#(largeWeightSet x α) : ℝ) ≤ (#D : ℝ) * C_L :=
            mul_le_mul_of_nonneg_left hL_lt.le (Nat.cast_nonneg _)
      _ < (ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3) * (Fintype.card V : ℝ)) * C_L :=
            mul_lt_mul_of_pos_right hD_lt (by positivity)
      _ = ε * (Fintype.card V : ℝ) := by dsimp [C_L]; field_simp [hα.ne', hκ_pos.ne']
    exact hsum_le.trans_lt hprod_lt
  linarith

private lemma between_smallWeight_insert_eq_card_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} {α : ℝ} (z : V) :
    let S₁ := distLayerIn G (smallWeightSet x α) z 1
    let L₁₂ := distLayerIn G (largeWeightSet x α) z 1 ∪ distLayerIn G (largeWeightSet x α) z 2
    Disjoint S₁ L₁₂ ∧ Disjoint S₁ (insert z L₁₂) ∧
    (G.between (S₁ : Set V) ((insert z L₁₂ : Finset V) : Set V)).edgeFinset.card =
      #S₁ + (G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card := by
  intro S₁ L₁₂
  have hdisj : Disjoint S₁ L₁₂ := Disjoint.mono (fun u hu ↦ (mem_distLayerIn.mp hu).1)
    (fun u hu ↦ (Finset.mem_union.mp hu).elim (fun h ↦ (mem_distLayerIn.mp h).1)
      (fun h ↦ (mem_distLayerIn.mp h).1)) (disjoint_largeWeightSet_smallWeightSet x α).symm
  have hz_not_S1 : z ∉ S₁ := fun hz ↦ by have := (mem_distLayerIn.mp hz).2; simp at this
  have hdisj_ins : Disjoint S₁ (insert z L₁₂) := Finset.disjoint_insert_right.mpr ⟨hz_not_S1, hdisj⟩
  have hz_not_L12 : z ∉ L₁₂ := fun hz ↦ by
    rcases Finset.mem_union.mp hz with h | h <;> exact absurd (mem_distLayerIn.mp h).2 (by simp)
  refine ⟨hdisj, hdisj_ins, ?_⟩
  rw [← sum_degIn_eq_card_edgeFinset_between G hdisj_ins,
    ← sum_degIn_eq_card_edgeFinset_between G hdisj]
  have hterm : ∀ u ∈ S₁, #(insert z L₁₂ ∩ G.neighborFinset u) = 1 + #(L₁₂ ∩ G.neighborFinset u) :=
    fun u hu ↦ by
    have hzu : G.Adj z u := by
      have hed := (mem_distLayerIn.mp hu).2; rwa [Nat.cast_one, edist_eq_one_iff_adj] at hed
    have hz_nb : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr hzu.symm
    have hset : insert z L₁₂ ∩ G.neighborFinset u = insert z (L₁₂ ∩ G.neighborFinset u) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hL ↦ Or.inr ⟨hL, h2⟩,
        fun h ↦ h.elim (fun hzw ↦ ⟨Or.inl hzw, hzw ▸ hz_nb⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    rw [hset, Finset.card_insert_of_notMem fun h ↦ hz_not_L12 (Finset.mem_inter.mp h).1, add_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private lemma card_neighborFinset_eq_smallWeight_add_largeWeight {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (α : ℝ) (z : V) :
    G.degree z = #(distLayerIn G (smallWeightSet x α) z 1) +
      #(distLayerIn G (largeWeightSet x α) z 1) := by
  have hdisj : Disjoint (distLayerIn G (smallWeightSet x α) z 1)
      (distLayerIn G (largeWeightSet x α) z 1) :=
    Disjoint.mono (fun u hu ↦ (mem_distLayerIn.mp hu).1) (fun u hu ↦ (mem_distLayerIn.mp hu).1)
      (disjoint_largeWeightSet_smallWeightSet x α).symm
  rw [← G.card_neighborFinset_eq_degree z,
    ← smallWeight_union_largeWeight_one_eq_neighborFinset G x α z,
    Finset.card_union_of_disjoint hdisj]

private lemma card_commonRSet_ge_of_degree_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {c : ℝ}
    (hdeg : ∀ u ∈ A, (1 - c) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ)) :
    (1 - (#A : ℝ) * c) * (Fintype.card V : ℝ) ≤ (#(commonRSet G A) : ℝ) := by
  classical
  let n := Fintype.card V
  have hpart : ∀ S : Finset V, #(Finset.univ \ S) + #S = n := fun S ↦ by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hsub : Finset.univ \ commonRSet G A ⊆ A.biUnion fun u ↦ Finset.univ \ G.neighborFinset u :=
    by
    intro w hw; have hw' := (Finset.mem_sdiff.mp hw).2; rw [mem_commonRSet] at hw'; push Not at hw'
    obtain ⟨u, huA, hnadj⟩ := hw'
    exact Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
      fun hnb ↦ hnadj ((G.mem_neighborFinset u w).mp hnb)⟩⟩
  have hbi : (#(Finset.univ \ commonRSet G A) : ℝ) ≤ (#A : ℝ) * (c * (n : ℝ)) := calc
    (#(Finset.univ \ commonRSet G A) : ℝ)
        ≤ ∑ u ∈ A, (#(Finset.univ \ G.neighborFinset u) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ A, c * (n : ℝ) := Finset.sum_le_sum fun u hu ↦ by
          have h1 : (#(Finset.univ \ G.neighborFinset u) : ℝ) + (G.degree u : ℝ) = (n : ℝ) := by
            rw [← G.card_neighborFinset_eq_degree u, ← Nat.cast_add]
            exact congrArg Nat.cast (hpart _)
          linarith [hdeg u hu]
    _ = (#A : ℝ) * (c * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hR : (#(Finset.univ \ commonRSet G A) : ℝ) + (#(commonRSet G A) : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast (hpart _)
  linarith [show (1 - (#A : ℝ) * c) * (n : ℝ) = (n : ℝ) - (#A : ℝ) * (c * (n : ℝ)) by ring]

end Helpers

section LargeWeightBounds

/-- Linear minimum degree for vertices in `largeWeightSet x α` and constant upper bounds on
`#(largeWeightSet x α)` whenever `G` is `(intersectingEvenCycle k)`-free, `√(κ * |V|) ≤ λ(G)`,
and `#(midWeightSet x α) ≤ 4 * |V| ^ (1 - δ) / α`. -/
theorem degree_ge_and_card_largeWeightSet_lt {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - δ) / α →
        (∀ v ∈ largeWeightSet x α,
          α / (10 * (4 * (kappaVal k : ℝ) + (t : ℝ) - 1)) * (Fintype.card V : ℝ) ≤
            (G.degree v : ℝ)) ∧
        (#(largeWeightSet x α) : ℝ) < 100 * (4 * (kappaVal k : ℝ) + (t : ℝ)) ^ 3 / α ^ 2 ∧
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 := by
  classical
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans ht (le_kappaVal_of_two_le hk)
  have hκR : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ1
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_le_κR : (t : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (le_kappaVal_of_two_le hk)
  let D_den : ℝ := 10 * (4 * (κ : ℝ) + (t : ℝ) - 1)
  have hD_pos : 0 < D_den := by dsimp [D_den]; linarith
  let B : ℝ := 20 * (4 * (κ : ℝ) + (t : ℝ)) / α ^ 2
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_rpow_ge (B := B) hδ
  refine ⟨max 2 N₁, fun {V} _ G _ hn hfree hlam {x} hx_prop hx_eig hM ↦ ?_⟩
  let n := Fintype.card V
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N₁) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_rpow : B ≤ (n : ℝ) ^ δ := hN₁.trans (Real.rpow_le_rpow (Nat.cast_nonneg N₁)
    (Nat.cast_le.mpr (le_trans (le_max_right 2 N₁) hn)) hδ.le)
  have hdeg_ge : ∀ v ∈ largeWeightSet x α, α / D_den * (n : ℝ) ≤ (G.degree v : ℝ) := by
    intro v hv; by_contra! hdeg_lt
    have hc_ge : α ≤ x v := mem_largeWeightSet.mp hv
    have hc_pos : 0 < x v := lt_of_lt_of_le hα hc_ge
    have hlam_sq : (κ : ℝ) * (n : ℝ) * x v ≤ G.adjSpectralRadius ^ 2 * x v := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (κ : ℝ) * (n : ℝ))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2) hc_pos.le
    have h2eq := adjSpectralRadius_sq_mul_eq_deg_add_induce_add_distLayer_two hx_eig v
    let N₁v := G.neighborFinset v; let N₂v := distLayer G v 2
    let M₂v := distLayerIn G (midWeightSet x α) v 2; let R₂v := N₂v \ M₂v
    have hdisj_N : Disjoint N₁v N₂v := by
      dsimp only [N₁v, N₂v]; rw [← distLayer_one_eq_neighborFinset]
      exact pairwise_disjoint_distLayer G v (by decide : 1 ≠ 2)
    have hpos4 : 0 < 4 * (κ : ℝ) + (t : ℝ) - 1 := by linarith
    have hdeg_scaled : (4 * (κ : ℝ) + (t : ℝ) - 1) * (G.degree v : ℝ) < (α / 10) * (n : ℝ) := by
      have hid : (4 * (κ : ℝ) + (t : ℝ) - 1) * (α / D_den * (n : ℝ)) = (α / 10) * (n : ℝ) := by
        dsimp [D_den]; field_simp [hpos4.ne']
      linarith [mul_lt_mul_of_pos_left hdeg_lt hpos4]
    have h1_comb : (G.degree v : ℝ) * x v + ∑ u ∈ N₁v, ∑ w ∈ N₁v ∩ G.neighborFinset u, x w <
        (1 / 10 : ℝ) * (n : ℝ) * x v := by
      have hle1 : ∑ u ∈ N₁v, ∑ w ∈ N₁v ∩ G.neighborFinset u, x w ≤
          ∑ u ∈ N₁v, (#(N₁v ∩ G.neighborFinset u) : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
      have hnat : ∑ u ∈ N₁v, #(N₁v ∩ G.neighborFinset u) ≤ (4 * κ + t - 2) * G.degree v := by
        rw [sum_degIn_eq_two_mul_card_edgeFinset_induce]
        exact two_mul_card_edgeFinset_induce_neighborFinset_le_of_free_intersectingEvenCycle
          ht hk hfree v
      have hR : (∑ u ∈ N₁v, (#(N₁v ∩ G.neighborFinset u) : ℝ)) ≤
          ((4 * κ + t - 2 : ℕ) : ℝ) * (G.degree v : ℝ) := by exact_mod_cast hnat
      dsimp only [κ] at hR
      simp only [Nat.cast_sub (by omega : 2 ≤ 4 * kappaVal k + t), Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat] at hR
      have hdc : (G.degree v : ℝ) * x v ≤ (G.degree v : ℝ) :=
        (mul_le_mul_of_nonneg_left (hx_prop v).2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
      have hαc : (α / 10) * (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) * x v := by
        linarith [mul_le_mul_of_nonneg_left hc_ge (by positivity : 0 ≤ (1 / 10 : ℝ) * (n : ℝ))]
      linarith
    have hsplit_N2 : ∑ u ∈ N₁v, ∑ w ∈ N₂v ∩ G.neighborFinset u, x w =
        (∑ u ∈ N₁v, ∑ w ∈ M₂v ∩ G.neighborFinset u, x w) +
          ∑ u ∈ N₁v, ∑ w ∈ R₂v ∩ G.neighborFinset u, x w := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hun : (M₂v ∩ G.neighborFinset u) ∪ (R₂v ∩ G.neighborFinset u) =
          N₂v ∩ G.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter, R₂v, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Finset.inter_subset_right h1, h2⟩)
            (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ if hw : w ∈ M₂v then Or.inl ⟨hw, h2⟩ else Or.inr ⟨⟨h1, hw⟩, h2⟩⟩
      rw [← Finset.sum_union (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        disjoint_sdiff_self_right), hun]
    have hbet_w : ∀ (W : Finset V) (c : ℝ), v ∉ W → Disjoint N₁v W → (∀ w ∈ W, x w ≤ c) → 0 ≤ c →
        ∑ u ∈ N₁v, ∑ w ∈ W ∩ G.neighborFinset u, x w ≤
          (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (2 * (G.degree v : ℝ) + (#W : ℝ)) * c :=
      fun W c hvW hdj hwc hc0 ↦ by
        have hsum : ∑ u ∈ N₁v, ∑ w ∈ W ∩ G.neighborFinset u, x w ≤
            ((G.between (N₁v : Set V) (W : Set V)).edgeFinset.card : ℝ) * c := calc
          ∑ u ∈ N₁v, ∑ w ∈ W ∩ G.neighborFinset u, x w
              ≤ ∑ u ∈ N₁v, ∑ _w ∈ W ∩ G.neighborFinset u, c := Finset.sum_le_sum fun u _ ↦
                  Finset.sum_le_sum fun w hw ↦ hwc w (Finset.mem_inter.mp hw).1
          _ = (∑ u ∈ N₁v, (#(W ∩ G.neighborFinset u) : ℝ)) * c := by
                simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
          _ = ((G.between (N₁v : Set V) (W : Set V)).edgeFinset.card : ℝ) * c := by
                rw [show ∑ u ∈ N₁v, (#(W ∩ G.neighborFinset u) : ℝ) =
                  ((G.between (N₁v : Set V) (W : Set V)).edgeFinset.card : ℝ) from by
                    exact_mod_cast sum_degIn_eq_card_edgeFinset_between G hdj]
        have hbet := two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
          ht hk hfree v (U' := N₁v) (W' := W) Subset.rfl hvW hdj
        have h2bet : 2 * (G.between (N₁v : Set V) (W : Set V)).edgeFinset.card ≤
            (4 * κ + t - 2) * (2 * G.degree v + #W) := by
          have hN1 : #N₁v = G.degree v := G.card_neighborFinset_eq_degree v
          rw [hN1] at hbet; dsimp only [κ]; omega
        have hR : 2 * ((G.between (N₁v : Set V) (W : Set V)).edgeFinset.card : ℝ) ≤
            ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * (G.degree v : ℝ) + (#W : ℝ)) := by exact_mod_cast h2bet
        simp only [Nat.cast_sub (by omega : 2 ≤ 4 * κ + t), Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] at hR
        exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) hc0)
    have hM2_le : ∑ u ∈ N₁v, ∑ w ∈ M₂v ∩ G.neighborFinset u, x w <
        (2 / 10 : ℝ) * (n : ℝ) * x v := by
      have hb := hbet_w M₂v 1 (fun h ↦ by have := (mem_distLayerIn.mp h).2; simp at this)
        (Disjoint.mono_right Finset.inter_subset_right hdisj_N)
        (fun w _ ↦ (hx_prop w).2) zero_le_one
      rw [mul_one] at hb
      have hM_card : (#M₂v : ℝ) ≤ (#(midWeightSet x α) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
      have hp1 : (4 * (κ : ℝ) + (t : ℝ) - 2) * (G.degree v : ℝ) < (α / 10) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans_lt hdeg_scaled
      have hp2 : (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (#(midWeightSet x α) : ℝ) ≤
          (α / 10) * (n : ℝ) := by
        have hn_split : (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf; exact Real.rpow_one (n : ℝ)
        have hBn : B * (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hB_rpow (Real.rpow_nonneg hn_pos.le _)).trans_eq hn_split
        have hmul_B := mul_le_mul_of_nonneg_left hBn (by positivity : 0 ≤ α / 10)
        have hidB : α / 10 * (B * (n : ℝ) ^ (1 - δ)) =
            (4 * (κ : ℝ) + (t : ℝ)) / 2 * (4 * (n : ℝ) ^ (1 - δ) / α) := by
          dsimp [B]; field_simp [hα.ne']; ring
        rw [hidB] at hmul_B
        exact ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hM (by positivity))).trans hmul_B
      have hM_mul : (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (#M₂v : ℝ) ≤
          (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (#(midWeightSet x α) : ℝ) :=
        mul_le_mul_of_nonneg_left hM_card (by linarith)
      linarith [mul_le_mul_of_nonneg_left hc_ge (by positivity : 0 ≤ (2 / 10 : ℝ) * (n : ℝ))]
    have hR2_le : ∑ u ∈ N₁v, ∑ w ∈ R₂v ∩ G.neighborFinset u, x w ≤
        ((5 * (κ : ℝ) - 2) / 8 + 1 / 40) * ((n : ℝ) * x v) := by
      have hdisj_R2 : Disjoint N₁v R₂v := Disjoint.mono_right Finset.sdiff_subset hdisj_N
      have hb := hbet_w R₂v (α / 4)
        (fun h ↦ by have := mem_distLayer.mp (Finset.mem_sdiff.mp h).1; simp at this)
        hdisj_R2 (fun w hw ↦ by
          obtain ⟨hwN2, hwM2⟩ := Finset.mem_sdiff.mp hw; by_contra! hgt
          exact hwM2 (mem_distLayerIn.mpr ⟨mem_midWeightSet.mpr hgt.le, mem_distLayer.mp hwN2⟩))
        (by positivity)
      have hcard_sum : (G.degree v : ℝ) + (#R₂v : ℝ) ≤ (n : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree v, ← Nat.cast_add]
        exact Nat.cast_le.mpr (Finset.card_union_of_disjoint hdisj_R2 ▸ Finset.card_le_univ _)
      have hd1 : (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (G.degree v : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h1 : (4 * (κ : ℝ) + (t : ℝ) - 2) * (G.degree v : ℝ) ≤ (α / 10) * (n : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hdeg_scaled.le
        linarith [mul_le_mul_of_nonneg_right (by linarith [(hx_prop v).2] : α / 10 ≤ 1 / 10)
          hn_pos.le]
      have hn5 : (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * ((G.degree v : ℝ) + (#R₂v : ℝ)) ≤
          (5 * (κ : ℝ) - 2) / 2 * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hcard_sum (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
      have hcoef : (4 * (κ : ℝ) + (t : ℝ) - 2) / 2 * (2 * (G.degree v : ℝ) + (#R₂v : ℝ)) ≤
          ((5 * (κ : ℝ) - 2) / 2 + 1 / 20) * (n : ℝ) := by linarith
      calc ∑ u ∈ N₁v, ∑ w ∈ R₂v ∩ G.neighborFinset u, x w
          ≤ (((5 * (κ : ℝ) - 2) / 2 + 1 / 20) * (n : ℝ)) * (x v / 4) := hb.trans
              (mul_le_mul hcoef (by linarith) (by positivity) (mul_nonneg (by linarith) hn_pos.le))
        _ ≤ ((5 * (κ : ℝ) - 2) / 8 + 1 / 40) * ((n : ℝ) * x v) := by
            linarith [mul_nonneg hn_pos.le hc_pos.le]
    have hcontra : ((κ : ℝ) - 3 / 10) * ((n : ℝ) * x v) <
        ((5 * (κ : ℝ) - 2) / 8 + 1 / 40) * ((n : ℝ) * x v) := by
      dsimp only [N₁v, N₂v] at h1_comb hsplit_N2 hM2_le hR2_le
      linarith [hlam_sq, h2eq, h1_comb, hsplit_N2, hM2_le, hR2_le]
    linarith [lt_of_mul_lt_mul_right hcontra (mul_nonneg hn_pos.le hc_pos.le)]
  have hL_lt1 : (#(largeWeightSet x α) : ℝ) < 100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 3 / α ^ 2 := by
    have hsq_sum := sum_sq_degree_lt_of_free_intersectingEvenCycle ht hk hfree hn2
    have hsub_sq : (#(largeWeightSet x α) : ℝ) * (α / D_den * (n : ℝ)) ^ 2 ≤
        ∑ u : V, (G.degree u : ℝ) ^ 2 := calc
      (#(largeWeightSet x α) : ℝ) * (α / D_den * (n : ℝ)) ^ 2
          = ∑ _v ∈ largeWeightSet x α, (α / D_den * (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ largeWeightSet x α, (G.degree v : ℝ) ^ 2 :=
            Finset.sum_le_sum fun v hv ↦ pow_le_pow_left₀ (by positivity) (hdeg_ge v hv) 2
      _ ≤ ∑ u : V, (G.degree u : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hlt_n2 : ((4 * κ + t : ℕ) : ℝ) * ((n : ℝ) - 1) * (n : ℝ) <
        (4 * (κ : ℝ) + (t : ℝ)) * (n : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      exact mul_lt_mul_of_pos_left (by rw [sq]; linarith) (by positivity)
    have hcomb := hsub_sq.trans_lt (hsq_sum.trans hlt_n2)
    have hD_sq : D_den ^ 2 ≤ 100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 2 := calc
      D_den ^ 2 ≤ (10 * (4 * (κ : ℝ) + (t : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hD_pos.le (by dsimp [D_den]; linarith) 2
      _ = 100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 2 := by ring
    have h1 : (#(largeWeightSet x α) : ℝ) * (α ^ 2 * (n : ℝ) ^ 2) <
        (4 * (κ : ℝ) + (t : ℝ)) * D_den ^ 2 * (n : ℝ) ^ 2 := by
      have hid : (#(largeWeightSet x α) : ℝ) * (α / D_den * (n : ℝ)) ^ 2 * D_den ^ 2 =
          (#(largeWeightSet x α) : ℝ) * (α ^ 2 * (n : ℝ) ^ 2) := by field_simp [hD_pos.ne']
      linarith [mul_lt_mul_of_pos_right hcomb (pow_pos hD_pos 2),
        show (4 * (κ : ℝ) + (t : ℝ)) * (n : ℝ) ^ 2 * D_den ^ 2 =
          (4 * (κ : ℝ) + (t : ℝ)) * D_den ^ 2 * (n : ℝ) ^ 2 by ring]
    have h2 : (4 * (κ : ℝ) + (t : ℝ)) * D_den ^ 2 * (n : ℝ) ^ 2 ≤
        (100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 3 / α ^ 2) * (α ^ 2 * (n : ℝ) ^ 2) := by
      have hid : (100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 3 / α ^ 2) * (α ^ 2 * (n : ℝ) ^ 2) =
          (4 * (κ : ℝ) + (t : ℝ)) * (100 * (4 * (κ : ℝ) + (t : ℝ)) ^ 2) * (n : ℝ) ^ 2 := by
        field_simp [hα.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD_sq (by positivity)) (sq_nonneg _)
    exact lt_of_mul_lt_mul_right (h1.trans_le h2) (by positivity)
  refine ⟨hdeg_ge, hL_lt1, hL_lt1.trans_le (div_le_div_of_nonneg_right ?_ (sq_nonneg α))⟩
  have h5 : (4 * (κ : ℝ) + (t : ℝ)) ^ 3 ≤ (5 * (κ : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  linarith

/-- Self-contained version of `degree_ge_and_card_largeWeightSet_lt` for any `H`-extremal graph
when `H ⊑ intersectingEvenCycle k`, `2 ≤ kappaVal k`, and `snkGraph n (kappaVal k)` is `H`-free
for `4 * kappaVal k ≤ n`. -/
theorem degree_ge_and_card_largeWeightSet_lt_of_isContained_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hfree_snk : ∀ n : ℕ, 4 * kappaVal k ≤ n → H.Free (snkGraph n (kappaVal k)))
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal H → ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (∀ v ∈ largeWeightSet x α,
          α / (10 * (4 * (kappaVal k : ℝ) + (t : ℝ) - 1)) * (Fintype.card V : ℝ) ≤
            (G.degree v : ℝ)) ∧
        (#(largeWeightSet x α) : ℝ) < 100 * (4 * (kappaVal k : ℝ) + (t : ℝ)) ^ 3 / α ^ 2 ∧
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 := by
  have htmpl : ∀ n : ℕ, 4 * kappaVal k ≤ n →
      if kappaVal k = 1 then H.Free (fnkGraph n 1) else H.Free (snkGraph n (kappaVal k)) :=
    fun n hn ↦ by split_ifs <;> first | omega | exact hfree_snk n hn
  obtain ⟨δ, hδ, hLM⟩ := card_largeWeightSet_and_midWeightSet_le_of_isContained_iec ht hk hsub htmpl
  obtain ⟨N₁, hN₁⟩ := hLM hα; obtain ⟨N₂, hN₂⟩ := degree_ge_and_card_largeWeightSet_lt ht hk hα hδ
  refine ⟨max (4 * kappaVal k) (max N₁ N₂), fun {V} _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
  have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  exact hN₂ G (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    (fun hc ↦ hG.free (hsub.trans hc))
    (sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG (htmpl _ hn4))
    hx_prop hx_eig
    (hN₁ G (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hG hx_prop hx_eig).2

/-- Specialization of `degree_ge_and_card_largeWeightSet_lt` to `(intersectingEvenCycle k)`-extremal
graphs for `1 ≤ t` and `∀ i, 2 ≤ k i`. -/
theorem degree_ge_and_card_largeWeightSet_lt_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) → G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (∀ v ∈ largeWeightSet x α,
          α / (10 * (4 * (kappaVal k : ℝ) + (t : ℝ) - 1)) * (Fintype.card V : ℝ) ≤
            (G.degree v : ℝ)) ∧
        (#(largeWeightSet x α) : ℝ) < 100 * (4 * (kappaVal k : ℝ) + (t : ℝ)) ^ 3 / α ^ 2 ∧
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 := by
  obtain ⟨δ, hδ, hLM⟩ := card_largeWeightSet_and_midWeightSet_le_of_isSpexExtremal ht hk
  obtain ⟨N₁, hN₁⟩ := hLM hα; obtain ⟨N₂, hN₂⟩ := degree_ge_and_card_largeWeightSet_lt ht hk hα hδ
  refine ⟨max (4 * kappaVal k) (max N₁ N₂), fun {V} _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
  have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  exact hN₂ G (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)) hG.free
    (sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal ht hk hn4 hG) hx_prop hx_eig
    (hN₁ G (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hG hx_prop hx_eig).2

end LargeWeightBounds

section VeryLargeDegreeBounds

/-- Reusable second-order eigenvector upper bound around any vertex `v : V`, bounding all
contributions outside `(S_1(v), L_1(v) ∪ L_2(v))` by `10 * κ * α * |V| ≤ ε ^ 2 * |V| / 2`. -/
theorem adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 →
        ∀ v : V,
          G.adjSpectralRadius ^ 2 * x v ≤ (G.degree v : ℝ) * x v +
            (∑ u ∈ distLayerIn G (smallWeightSet x α) v 1,
              ∑ w ∈ (distLayerIn G (largeWeightSet x α) v 1 ∪
                distLayerIn G (largeWeightSet x α) v 2) ∩ G.neighborFinset u, x w) +
            ε ^ 2 * (Fintype.card V : ℝ) / 2 ∧
          (G.degree v : ℝ) * x v +
            (∑ u ∈ distLayerIn G (smallWeightSet x α) v 1,
              ∑ w ∈ (distLayerIn G (largeWeightSet x α) v 1 ∪
                distLayerIn G (largeWeightSet x α) v 2) ∩ G.neighborFinset u, x w) +
            ε ^ 2 * (Fintype.card V : ℝ) / 2 ≤ (G.degree v : ℝ) * x v +
            ((G.between (distLayerIn G (smallWeightSet x α) v 1 : Set V)
              ((distLayerIn G (largeWeightSet x α) v 1 ∪
                distLayerIn G (largeWeightSet x α) v 2 : Finset V) : Set V)).edgeFinset.card : ℝ) +
            ε ^ 2 * (Fintype.card V : ℝ) / 2 := by
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans ht (le_kappaVal_of_two_le hk)
  have ht_le_κ : t ≤ κ := le_kappaVal_of_two_le hk
  obtain ⟨_, _, hα_pos, _, _, _, _, _, _, _, hα_lt_ε⟩ := sectionTwoBounds_iff.mp hbds
  have hκR_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ1
  let C_L : ℝ := 12500 * (κ : ℝ) ^ 3 / α ^ 2
  refine ⟨Nat.ceil (C_L ^ 2 / (4 * α)) + 1,
    fun {V} _ _ G _ hn hfree {x} hx_prop hx_eig hL_lt v ↦ ?_⟩
  let n := Fintype.card V; let L := largeWeightSet x α; let S := smallWeightSet x α
  let N₁ := G.neighborFinset v; let N₂ := distLayer G v 2
  let S₁ := distLayerIn G S v 1; let L₁ := distLayerIn G L v 1
  let S₂ := distLayerIn G S v 2; let L₂ := distLayerIn G L v 2; let L₁₂ := L₁ ∪ L₂
  have hdisj_LS : Disjoint L S := disjoint_largeWeightSet_smallWeightSet x α
  have hdisj_S1_L12 : Disjoint S₁ L₁₂ := Disjoint.mono (fun u hu ↦ (mem_distLayerIn.mp hu).1)
    (fun u hu ↦ (Finset.mem_union.mp hu).elim (fun h ↦ (mem_distLayerIn.mp h).1)
      (fun h ↦ (mem_distLayerIn.mp h).1)) hdisj_LS.symm
  have h2_le : (G.degree v : ℝ) * x v + (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) +
      ε ^ 2 * (n : ℝ) / 2 ≤ (G.degree v : ℝ) * x v +
      ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) + ε ^ 2 * (n : ℝ) / 2 := by
    have hsum_le : ∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤
        ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := calc
      ∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤ ∑ u ∈ S₁, (#(L₁₂ ∩ G.neighborFinset u) : ℝ) :=
            Finset.sum_le_sum fun u _ ↦
              (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
      _ = ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
            exact_mod_cast sum_degIn_eq_card_edgeFinset_between G hdisj_S1_L12
    linarith
  refine ⟨?_, h2_le⟩
  have h2eq := adjSpectralRadius_sq_mul_eq_deg_add_induce_add_distLayer_two hx_eig v
  have hN1_part : S₁ ∪ L₁ = N₁ := smallWeight_union_largeWeight_one_eq_neighborFinset G x α v
  have hN2_part : S₂ ∪ L₂ = N₂ := by
    ext u; simp only [S₂, L₂, N₂, S, L, mem_distLayerIn, Finset.mem_union, mem_smallWeightSet,
      mem_largeWeightSet, mem_distLayer]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun hed ↦ (lt_or_ge (x u) α).elim (fun h ↦ Or.inl ⟨h, hed⟩) (fun h ↦ Or.inr ⟨h, hed⟩)⟩
  have hdisj_S1_L1 : Disjoint S₁ L₁ := Disjoint.mono (fun _ hu ↦ (mem_distLayerIn.mp hu).1)
    (fun _ hu ↦ (mem_distLayerIn.mp hu).1) hdisj_LS.symm
  have hdisj_S2_L2 : Disjoint S₂ L₂ := Disjoint.mono (fun _ hu ↦ (mem_distLayerIn.mp hu).1)
    (fun _ hu ↦ (mem_distLayerIn.mp hu).1) hdisj_LS.symm
  have hdisj_N : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]; rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G v (by decide : 1 ≠ 2)
  have hdisj_L1_L2 : Disjoint L₁ L₂ := Disjoint.mono
    (fun u hu ↦ by rw [← hN1_part]; exact Finset.mem_union_right S₁ hu)
    (fun u hu ↦ by rw [← hN2_part]; exact Finset.mem_union_right S₂ hu) hdisj_N
  have hdecomp : (∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w) +
      (∑ u ∈ N₁, ∑ w ∈ N₂ ∩ G.neighborFinset u, x w) =
      ((∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) +
        (∑ u ∈ L₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w)) +
      ((∑ u ∈ N₁, ∑ w ∈ S₁ ∩ G.neighborFinset u, x w) +
        (∑ u ∈ N₁, ∑ w ∈ S₂ ∩ G.neighborFinset u, x w)) := by
    have h1 : ∀ u, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w =
        (∑ w ∈ S₁ ∩ G.neighborFinset u, x w) + (∑ w ∈ L₁ ∩ G.neighborFinset u, x w) := fun u ↦ by
      rw [← hN1_part, Finset.union_inter_distrib_right, Finset.sum_union
        (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_S1_L1)]
    have h2 : ∀ u, ∑ w ∈ N₂ ∩ G.neighborFinset u, x w =
        (∑ w ∈ S₂ ∩ G.neighborFinset u, x w) + (∑ w ∈ L₂ ∩ G.neighborFinset u, x w) := fun u ↦ by
      rw [← hN2_part, Finset.union_inter_distrib_right, Finset.sum_union
        (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_S2_L2)]
    have h12 : ∀ u, (∑ w ∈ L₁ ∩ G.neighborFinset u, x w) + (∑ w ∈ L₂ ∩ G.neighborFinset u, x w) =
        ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w := fun u ↦ by
      dsimp only [L₁₂]; rw [Finset.union_inter_distrib_right, Finset.sum_union
        (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_L1_L2)]
    conv_lhs => arg 1; rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_add_distrib]
    conv_lhs => arg 2; rw [Finset.sum_congr rfl fun u _ ↦ h2 u, Finset.sum_add_distrib]
    have hL_part : (∑ u ∈ N₁, ∑ w ∈ L₁ ∩ G.neighborFinset u, x w) +
        (∑ u ∈ N₁, ∑ w ∈ L₂ ∩ G.neighborFinset u, x w) =
        (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) +
        (∑ u ∈ L₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ ↦ h12 u, ← hN1_part,
        Finset.sum_union hdisj_S1_L1]
    linarith
  have hb_small : (∑ u ∈ N₁, ∑ w ∈ S₁ ∩ G.neighborFinset u, x w) +
      (∑ u ∈ N₁, ∑ w ∈ S₂ ∩ G.neighborFinset u, x w) ≤
        (4 * (κ : ℝ) + (t : ℝ) - 2) * (n : ℝ) * α := by
    have hS1_le : ∑ u ∈ N₁, ∑ w ∈ S₁ ∩ G.neighborFinset u, x w ≤
        (2 * (G.induce (N₁ : Set V)).edgeFinset.card : ℝ) * α := calc
      _ ≤ (∑ u ∈ N₁, (#(S₁ ∩ G.neighborFinset u) : ℝ)) * α := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun _ hw ↦
          (mem_smallWeightSet.mp (mem_distLayerIn.mp (Finset.mem_inter.mp hw).1).1).le
      _ ≤ (∑ u ∈ N₁, (#(N₁ ∩ G.neighborFinset u) : ℝ)) * α := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (Finset.card_le_card
          (Finset.inter_subset_inter_right (hN1_part ▸ Finset.subset_union_left)))) hα_pos.le
      _ = (2 * (G.induce (N₁ : Set V)).edgeFinset.card : ℝ) * α := by
        congr 1; exact_mod_cast sum_degIn_eq_two_mul_card_edgeFinset_induce G N₁
    have hdisj_N1_S2 : Disjoint N₁ S₂ :=
      Disjoint.mono_right (hN2_part ▸ Finset.subset_union_left) hdisj_N
    have hS2_le : ∑ u ∈ N₁, ∑ w ∈ S₂ ∩ G.neighborFinset u, x w ≤
        ((G.between (N₁ : Set V) (S₂ : Set V)).edgeFinset.card : ℝ) * α := calc
      _ ≤ (∑ u ∈ N₁, (#(S₂ ∩ G.neighborFinset u) : ℝ)) * α := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun _ hw ↦
          (mem_smallWeightSet.mp (mem_distLayerIn.mp (Finset.mem_inter.mp hw).1).1).le
      _ = ((G.between (N₁ : Set V) (S₂ : Set V)).edgeFinset.card : ℝ) * α := by
        congr 1; exact_mod_cast sum_degIn_eq_card_edgeFinset_between G hdisj_N1_S2
    have hbet := two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
      ht hk hfree v Subset.rfl
      (fun h ↦ by have := (mem_distLayerIn.mp h).2; simp at this) hdisj_N1_S2
    have h2nat : 2 * (G.induce (N₁ : Set V)).edgeFinset.card +
        (G.between (N₁ : Set V) (S₂ : Set V)).edgeFinset.card ≤ (4 * κ + t - 2) * n := by
      have hcard1 : #N₁ ≤ n := Finset.card_le_univ _
      have hcard2 : #N₁ + #S₂ ≤ n :=
        Finset.card_union_of_disjoint hdisj_N1_S2 ▸ Finset.card_le_univ _
      have h3 := hbet.trans (Nat.mul_le_mul_left _ (by omega : 2 * #N₁ + #S₂ ≤ 2 * n))
      rw [← mul_assoc, mul_comm (4 * kappaVal k + t - 2) 2, mul_assoc] at h3
      dsimp only [κ, n, N₁] at h3 ⊢; exact Nat.le_of_mul_le_mul_left h3 zero_lt_two
    have hR : (2 * (G.induce (N₁ : Set V)).edgeFinset.card : ℝ) +
        ((G.between (N₁ : Set V) (S₂ : Set V)).edgeFinset.card : ℝ) ≤
        ((4 * κ + t - 2 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast h2nat
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hR
    have hm := mul_le_mul_of_nonneg_right hR hα_pos.le
    linarith [add_mul (2 * (G.induce (N₁ : Set V)).edgeFinset.card : ℝ)
      ((G.between (N₁ : Set V) (S₂ : Set V)).edgeFinset.card : ℝ) α]
  have hb_LL : ∑ u ∈ L₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤ 4 * (n : ℝ) * α := by
    have hL12_sub_L : L₁₂ ⊆ L := fun _ hu ↦ (Finset.mem_union.mp hu).elim
      (fun h ↦ (mem_distLayerIn.mp h).1) (fun h ↦ (mem_distLayerIn.mp h).1)
    have hsum_L : ∑ u ∈ L₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤ (#L : ℝ) ^ 2 := calc
      _ ≤ ∑ _u ∈ L₁, (#L : ℝ) := Finset.sum_le_sum fun u _ ↦
        ((Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)).trans (Nat.cast_le.mpr
          (Finset.card_le_card (s := L₁₂ ∩ G.neighborFinset u)
            (Finset.inter_subset_left.trans hL12_sub_L)))
      _ = (#L₁ : ℝ) * (#L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#L : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (Finset.card_le_card fun _ hu ↦ (mem_distLayerIn.mp hu).1)) (Nat.cast_nonneg _)
    have hCL_sq : C_L ^ 2 ≤ 4 * α * (n : ℝ) := by
      have hceil : C_L ^ 2 / (4 * α) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      have h4pos : 0 < 4 * α := by positivity
      calc C_L ^ 2 = (C_L ^ 2 / (4 * α)) * (4 * α) := by field_simp [h4pos.ne']
        _ ≤ (n : ℝ) * (4 * α) := mul_le_mul_of_nonneg_right hceil h4pos.le
        _ = 4 * α * (n : ℝ) := by ring
    exact (hsum_L.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_lt.le 2)).trans
      (hCL_sq.trans_eq (by ring))
  have ht_k : (t : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr ht_le_κ
  have hκR1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ1
  have h10_le : (4 * (κ : ℝ) + (t : ℝ) - 2) * (n : ℝ) * α + 4 * (n : ℝ) * α ≤
      10 * (κ : ℝ) * (n : ℝ) * α := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hα_pos.le]
  have h10_eps : 10 * (κ : ℝ) * (n : ℝ) * α ≤ ε ^ 2 * (n : ℝ) / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hid : 10 * (κ : ℝ) * (n : ℝ) * (ε ^ 2 / (20 * (κ : ℝ))) = ε ^ 2 * (n : ℝ) / 2 := by
      field_simp [hκR_pos.ne']; ring
    linarith [mul_lt_mul_of_pos_left hα_lt_ε (by positivity : 0 < 10 * (κ : ℝ) * (n : ℝ))]
  change G.adjSpectralRadius ^ 2 * x v ≤
    (G.degree v : ℝ) * x v + (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) + ε ^ 2 * (n : ℝ) / 2
  dsimp only [N₁, N₂] at hdecomp; linarith [h2eq, hdecomp, hb_small, hb_LL, h10_le, h10_eps]

/-- If `v ∈ veryLargeWeightSet x η` had `(G.degree v : ℝ) < (x v - ε) * |V|`, at least
`ε * α ^ 2 / (12500 * κ ^ 3) * |V|` vertices in `S_1(v)` would have degree at least `κ` into
`L_1(v) ∪ L_2(v)`. -/
theorem card_filter_degIn_ge_kappa_of_degree_lt {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 →
        ∀ {v : V}, v ∈ veryLargeWeightSet x η →
          (G.degree v : ℝ) < (x v - ε) * (Fintype.card V : ℝ) →
          ε * α ^ 2 / (12500 * (kappaVal k : ℝ) ^ 3) * (Fintype.card V : ℝ) ≤
            (#((distLayerIn G (smallWeightSet x α) v 1).filter fun u ↦
              kappaVal k ≤ degIn G (distLayerIn G (largeWeightSet x α) v 1 ∪
                distLayerIn G (largeWeightSet x α) v 2) u) : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight ht hk hbds
  refine ⟨max 1 N₁, fun {V} _ _ G _ hn hfree hlam {x} hx_prop hx_eig hL_lt {v} hv hdeg_lt ↦ ?_⟩
  let κ := kappaVal k; let n := Fintype.card V
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨_, hε_pos, hα_pos, _, _, hε_lt_η, _, _, _, _, _⟩ := sectionTwoBounds_iff.mp hbds
  have hc_gt_ε : ε < x v := lt_of_lt_of_le hε_lt_η (mem_veryLargeWeightSet.mp hv)
  have hc_pos : 0 < x v := lt_trans hε_pos hc_gt_ε
  have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have hlam_sq : (κ : ℝ) * (n : ℝ) * x v ≤ G.adjSpectralRadius ^ 2 * x v := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (κ : ℝ) * (n : ℝ))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2) hc_pos.le
  obtain ⟨hub1, hub2⟩ := hN₁ G (le_trans (le_max_right 1 N₁) hn) hfree hx_prop hx_eig hL_lt v
  let e_SL := ((G.between (distLayerIn G (smallWeightSet x α) v 1 : Set V)
    ((distLayerIn G (largeWeightSet x α) v 1 ∪
      distLayerIn G (largeWeightSet x α) v 2 : Finset V) : Set V)).edgeFinset.card : ℝ)
  have he_gt : ((κ : ℝ) - 1) * (n : ℝ) * x v + ε ^ 2 * (n : ℝ) / 2 < e_SL := by
    have hdc := mul_lt_mul_of_pos_right hdeg_lt hc_pos
    have h1 := mul_le_mul_of_nonneg_right (by linarith [(hx_prop v).2] : (κ : ℝ) - 1 ≤
      (κ : ℝ) - x v) (mul_nonneg hn_pos.le hc_pos.le)
    have h2 : ε ^ 2 * (n : ℝ) < ε * (n : ℝ) * x v :=
      (by ring : ε ^ 2 * (n : ℝ) = (ε * (n : ℝ)) * ε).le.trans_lt
        (mul_lt_mul_of_pos_left hc_gt_ε (mul_pos hε_pos hn_pos))
    linarith [hub1.trans hub2]
  by_contra! hD_lt
  have he_lt := card_edgeFinset_between_lt_of_filter_degIn_lt G hn1 hα_pos (by omega) hL_lt v hD_lt
  have hS1_deg : (#(distLayerIn G (smallWeightSet x α) v 1) : ℝ) ≤ (G.degree v : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree v]
    refine Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)
    have hed := (mem_distLayerIn.mp hu).2; rw [Nat.cast_one, edist_eq_one_iff_adj] at hed
    exact (G.mem_neighborFinset v u).mpr hed
  linarith [mul_le_mul_of_nonneg_left (hS1_deg.trans hdeg_lt.le) (by linarith : (0 : ℝ) ≤
    (κ : ℝ) - 1),
    mul_nonneg (by linarith : (0 : ℝ) ≤ (κ : ℝ) - 2) (mul_nonneg hε_pos.le hn_pos.le),
    (by positivity : (0 : ℝ) ≤ ε ^ 2 * (n : ℝ) / 2)]

/-- Minimum degree `(x v - ε) * |V| ≤ G.degree v` for all `v ∈ veryLargeWeightSet x η`, together
with `(1 - ε) * |V| ≤ G.degree z`, two-ball containment `L' ⊆ insert z (N_1(z) ∪ N_2(z))`, and
common-neighbor bound `(η - 2 * ε) * |V| ≤ #(N_1(z) ∩ N_1(v))` when `x z = 1`. -/
theorem degree_ge_of_mem_veryLargeWeightSet {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 →
        (∀ v ∈ veryLargeWeightSet x η, (x v - ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
        (∀ z : V, x z = 1 →
          (1 - ε) * (Fintype.card V : ℝ) ≤ (G.degree z : ℝ) ∧
          veryLargeWeightSet x η ⊆ insert z (G.neighborFinset z ∪ distLayer G z 2) ∧
          ∀ v ∈ veryLargeWeightSet x η,
            (η - 2 * ε) * (Fintype.card V : ℝ) ≤
              (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ)) := by
  let κ := kappaVal k
  obtain ⟨N₁, hN₁⟩ := card_filter_degIn_ge_kappa_of_degree_lt ht hk hκ2 hbds
  obtain ⟨_, hε_pos, hα_pos, hη_lt, _, _, hε_lt_half, _, _, _, _⟩ := sectionTwoBounds_iff.mp hbds
  let c_num : ℝ := ((κ + t - 1 : ℕ) : ℝ) * ((Nat.ceil (12500 * (κ : ℝ) ^ 3 / α ^ 2)).choose κ : ℝ) /
    (ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3))
  refine ⟨max (max 1 N₁) (Nat.ceil c_num + 1),
    fun {V} _ _ G _ hn hfree hlam {x} hx_prop hx_eig hL_lt ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) (le_trans (le_max_left _ _) hn)
  have hdeg_all : ∀ v ∈ veryLargeWeightSet x η, (x v - ε) * (n : ℝ) ≤ (G.degree v : ℝ) :=
    fun v hv ↦ by
    by_contra! hlt
    exact not_degIn_filter_ge_of_free hk hfree hε_pos hα_pos hL_lt v
      (le_trans (le_max_right _ _) hn)
      (hN₁ G (le_trans (le_max_right 1 N₁) (le_trans (le_max_left _ _) hn))
        hfree hlam hx_prop hx_eig hL_lt hv hlt)
  refine ⟨hdeg_all, fun z hz ↦ ?_⟩
  have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have hη_lt1 : η < 1 := hη_lt.trans (by rw [div_lt_one (by positivity)]; linarith)
  have hz_deg : (1 - ε) * (n : ℝ) ≤ (G.degree z : ℝ) := by
    simpa [hz] using hdeg_all z (mem_veryLargeWeightSet.mpr (hz ▸ hη_lt1.le))
  have hinter : ∀ v ∈ veryLargeWeightSet x η,
      (η - 2 * ε) * (n : ℝ) ≤ (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ) := fun v hv ↦ by
    have hv_deg : (η - ε) * (n : ℝ) ≤ (G.degree v : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith [mem_veryLargeWeightSet.mp hv])
        (Nat.cast_nonneg n)).trans (hdeg_all v hv)
    have h_ie := Finset.card_union_add_card_inter (G.neighborFinset z) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree z, G.card_neighborFinset_eq_degree v] at h_ie
    have h_ieR : (#(G.neighborFinset z ∪ G.neighborFinset v) : ℝ) +
        (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ) = (G.degree z : ℝ) + (G.degree v : ℝ) := by
      rw [← Nat.cast_add, ← Nat.cast_add]; exact congrArg Nat.cast h_ie
    linarith [Nat.cast_le.mpr (Finset.card_le_univ (G.neighborFinset z ∪ G.neighborFinset v))
      |>.trans_eq (rfl : (Fintype.card V : ℝ) = (n : ℝ))]
  refine ⟨hz_deg, fun v hv ↦ ?_, hinter⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
    exact_mod_cast lt_of_lt_of_le (mul_pos (by linarith) hn_pos) (hinter v hv))
  have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp (Finset.mem_inter.mp hu).1
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).2
  by_cases hvz : v = z
  · subst hvz; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (if hzv : G.Adj z v then
      Finset.mem_union_left _ ((G.mem_neighborFinset z v).mpr hzv)
      else Finset.mem_union_right _
        (mem_distLayer.mpr (edist_eq_two_of_adj_adj hzu hvu.symm (Ne.symm hvz) hzv)))

/-- Specialization of `degree_ge_of_mem_veryLargeWeightSet` to `intersectingEvenCycle k`. -/
theorem degree_ge_of_mem_veryLargeWeightSet_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (∀ v ∈ veryLargeWeightSet x η, (x v - ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
        (∀ z : V, x z = 1 →
          (1 - ε) * (Fintype.card V : ℝ) ≤ (G.degree z : ℝ) ∧
          veryLargeWeightSet x η ⊆ insert z (G.neighborFinset z ∪ distLayer G z 2) ∧
          ∀ v ∈ veryLargeWeightSet x η,
            (η - 2 * ε) * (Fintype.card V : ℝ) ≤
              (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ)) := by
  obtain ⟨hη_pos, hε_pos, hα_pos, hη_lt, _⟩ := sectionTwoBounds_iff.mp hbds
  by_cases hκ2 : 2 ≤ kappaVal k
  · obtain ⟨N₁, hN₁⟩ := degree_ge_and_card_largeWeightSet_lt_of_isSpexExtremal ht hk hα_pos
    obtain ⟨N₂, hN₂⟩ := degree_ge_of_mem_veryLargeWeightSet ht hk hκ2 hbds
    refine ⟨max (4 * kappaVal k) (max N₁ N₂), fun {V} _ _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
    have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_left _ _) hn
    exact hN₂ G (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)) hG.free
      (sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal ht hk hn4 hG) hx_prop hx_eig
      (hN₁ G (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hG hx_prop hx_eig).2.2
  · have hκ1 : kappaVal k = 1 := by have := le_kappaVal_of_two_le hk; omega
    obtain ⟨N₁, hN₁_10k, hN₁⟩ := isSpexExtremal_iec_const_two_one_perron_hub ht hk hκ1 hη_pos
    refine ⟨max N₁ (Nat.ceil (1 / ε) + 1), fun {V} _ _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
    obtain ⟨h, _, hdeg_h, _, _, hx_lt, hL'_sub, _, _⟩ :=
      hN₁ G (le_trans (le_max_left _ _) hn) hG hx_prop hx_eig
    have hεn : (1 : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
      have h1 : (1 / ε : ℝ) ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rwa [mul_one_div_cancel hε_pos.ne'] at h2
    have hdeg_ge : (1 - ε) * (Fintype.card V : ℝ) ≤ (G.degree h : ℝ) := by
      rw [hdeg_h, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; linarith
    refine ⟨fun v hv ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Finset.mem_singleton.mp (hL'_sub hv)]
      nlinarith [(hx_prop h).2, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    · have rfl_z : z = h := by by_contra hne; linarith [(hx_lt z hne).2]
      subst rfl_z; rw [hκ1, Nat.cast_one, mul_one] at hη_lt
      refine ⟨hdeg_ge, hL'_sub.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)),
        fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton.mp (hL'_sub hv), Finset.inter_self, G.card_neighborFinset_eq_degree]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

end VeryLargeDegreeBounds

section ClosedTwoBallEdgeBounds

/-- If `e(S_1(z), insert z (L_1(z) ∪ L_2(z))) > (κ + ε) * |V|`, then at least
`ε * α ^ 2 / (12500 * κ ^ 3) * |V|` vertices in `S_1(z)` have degree at least `κ` into
`L_1(z) ∪ L_2(z)`. -/
theorem card_filter_degIn_ge_kappa_of_between_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn1 : 1 ≤ Fintype.card V)
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {x : V → ℝ} {ε α : ℝ} (hα : 0 < α)
    (hL_lt : (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2) (z : V)
    (hgt : ((kappaVal k : ℝ) + ε) * (Fintype.card V : ℝ) <
      ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
        ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
          distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ)) :
    ε * α ^ 2 / (12500 * (kappaVal k : ℝ) ^ 3) * (Fintype.card V : ℝ) ≤
      (#((distLayerIn G (smallWeightSet x α) z 1).filter fun u ↦
        kappaVal k ≤ degIn G (distLayerIn G (largeWeightSet x α) z 1 ∪
          distLayerIn G (largeWeightSet x α) z 2) u) : ℝ) := by
  by_contra! hD_lt; let κ := kappaVal k
  have he_lt := card_edgeFinset_between_lt_of_filter_degIn_lt G hn1 hα
    (le_trans ht (le_kappaVal_of_two_le hk)) hL_lt z hD_lt
  have h_insR : ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
      ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
        distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) =
      (#(distLayerIn G (smallWeightSet x α) z 1) : ℝ) +
      ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
        ((distLayerIn G (largeWeightSet x α) z 1 ∪
          distLayerIn G (largeWeightSet x α) z 2 : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast (between_smallWeight_insert_eq_card_add (x := x) (α := α) G z).2.2
  have hκ_mul : (κ : ℝ) * (#(distLayerIn G (smallWeightSet x α) z 1) : ℝ) ≤
    (κ : ℝ) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg κ)
  linarith [show (#(distLayerIn G (smallWeightSet x α) z 1) : ℝ) +
    ((κ : ℝ) - 1) * (#(distLayerIn G (smallWeightSet x α) z 1) : ℝ) =
    (κ : ℝ) * (#(distLayerIn G (smallWeightSet x α) z 1) : ℝ) by ring,
    show ((κ : ℝ) + ε) * (Fintype.card V : ℝ) =
      (κ : ℝ) * (Fintype.card V : ℝ) + ε * (Fintype.card V : ℝ) by ring]

/-- Two-sided closed two-ball bipartite edge bounds around a maximum-weight vertex `z` (`x z = 1`):
`(1 - ε) * κ * |V| ≤ e(S_1(z), insert z (L_1(z) ∪ L_2(z))) ≤ (κ + ε) * |V|`. -/
theorem card_edgeFinset_between_smallWeight_insert_largeWeight_bounds {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 →
        ∀ {z : V}, x z = 1 →
          (1 - ε) * (kappaVal k : ℝ) * (Fintype.card V : ℝ) ≤
            ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
              ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
                distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) ∧
          ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
              ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
                distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
            ((kappaVal k : ℝ) + ε) * (Fintype.card V : ℝ) := by
  let κ := kappaVal k; have hκ1 : 1 ≤ κ := le_trans ht (le_kappaVal_of_two_le hk)
  have hκR1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ1
  obtain ⟨_, hε_pos, hα_pos, _, _, _, _, hε_lt_cube, _, _, _⟩ := sectionTwoBounds_iff.mp hbds
  obtain ⟨N₁, hN₁⟩ := adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight ht hk hbds
  let C_L : ℝ := 12500 * (κ : ℝ) ^ 3 / α ^ 2
  let c_num : ℝ :=
    ((κ + t - 1 : ℕ) : ℝ) * ((Nat.ceil C_L).choose κ : ℝ) / (ε * α ^ 2 / (12500 * (κ : ℝ) ^ 3))
  let N₂ : ℕ := max (Nat.ceil (2 * C_L / (ε * (κ : ℝ))) + 1) (Nat.ceil c_num + 1)
  refine ⟨max (max 1 N₁) N₂, fun {V} _ _ G _ hn hfree hlam {x} hx_prop hx_eig hL_lt {z} hz ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnN1 : N₁ ≤ n := le_trans (le_max_right 1 N₁) (le_trans (le_max_left _ _) hn)
  have hn_CL : Nat.ceil (2 * C_L / (ε * (κ : ℝ))) + 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  let S₁ := distLayerIn G (smallWeightSet x α) z 1; let L₁ := distLayerIn G (largeWeightSet x α) z 1
  let L₁₂ := L₁ ∪ distLayerIn G (largeWeightSet x α) z 2
  refine ⟨?_, ?_⟩
  · obtain ⟨hub1, hub2⟩ := hN₁ G hnN1 hfree hx_prop hx_eig hL_lt z
    have hlam_sq : (κ : ℝ) * (n : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (κ : ℝ) * (n : ℝ))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2
    have hdeg_eq : (G.degree z : ℝ) = (#S₁ : ℝ) + (#L₁ : ℝ) := by
      exact_mod_cast card_neighborFinset_eq_smallWeight_add_largeWeight G x α z
    have hins_eq :
        ((G.between (S₁ : Set V) ((insert z L₁₂ : Finset V) : Set V)).edgeFinset.card : ℝ) =
        (#S₁ : ℝ) + ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast (between_smallWeight_insert_eq_card_add (x := x) (α := α) G z).2.2
    have hL1_le : (#L₁ : ℝ) < C_L :=
      (Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ (mem_distLayerIn.mp hu).1)).trans_lt hL_lt
    have hCL_le : C_L ≤ ε * (κ : ℝ) * (n : ℝ) / 2 := by
      have hceil : 2 * C_L / (ε * (κ : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      have hpos_ek : 0 < ε * (κ : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hceil hpos_ek.le
      rw [div_mul_cancel₀ _ hpos_ek.ne'] at hm; linarith
    have he2_lt : ε ^ 2 * (n : ℝ) / 2 < ε * (κ : ℝ) * (n : ℝ) / 2 := by
      have hε_lt1 : ε < 1 := hε_lt_cube.trans_le
        (div_le_one_of_le₀ (by linarith [one_le_pow₀ hκR1 (n := 3)]) (by positivity))
      nlinarith
    have hub : (κ : ℝ) * (n : ℝ) ≤ (G.degree z : ℝ) +
        ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) + ε ^ 2 * (n : ℝ) / 2 := by
      have h := hub1.trans hub2; rw [hz, mul_one, mul_one] at h; exact hlam_sq.trans h
    change (1 - ε) * (κ : ℝ) * (n : ℝ) ≤
      ((G.between (S₁ : Set V) ((insert z L₁₂ : Finset V) : Set V)).edgeFinset.card : ℝ)
    nlinarith
  · by_contra! hgt
    exact not_degIn_filter_ge_of_free hk hfree hε_pos hα_pos hL_lt z
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      (card_filter_degIn_ge_kappa_of_between_gt G hn1 ht hk hα_pos hL_lt z hgt)

/-- Specialization of `card_edgeFinset_between_smallWeight_insert_largeWeight_bounds` to
`intersectingEvenCycle k`. -/
theorem card_edgeFinset_between_smallWeight_insert_largeWeight_bounds_of_isSpexExtremal
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ {z : V}, x z = 1 →
          (1 - ε) * (kappaVal k : ℝ) * (Fintype.card V : ℝ) ≤
            ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
              ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
                distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) ∧
          ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
              ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
                distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
            ((kappaVal k : ℝ) + ε) * (Fintype.card V : ℝ) := by
  obtain ⟨_, _, hα_pos, _⟩ := sectionTwoBounds_iff.mp hbds
  obtain ⟨N₁, hN₁⟩ := degree_ge_and_card_largeWeightSet_lt_of_isSpexExtremal ht hk hα_pos
  obtain ⟨N₂, hN₂⟩ := card_edgeFinset_between_smallWeight_insert_largeWeight_bounds ht hk hbds
  refine ⟨max (4 * kappaVal k) (max N₁ N₂), fun {V} _ _ G _ hn hG {x} hx_prop hx_eig {z} hz ↦ ?_⟩
  have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  exact hN₂ G (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)) hG.free
    (sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal ht hk hn4 hG) hx_prop hx_eig
    (hN₁ G (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hG hx_prop hx_eig).2.2 hz

end ClosedTwoBallEdgeBounds

section VeryLargeExactCard

private lemma near_unit_weight_of_mem_veryLargeWeightSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ} (hκ2 : 2 ≤ κ) {η ε α : ℝ} (hε_pos : 0 < ε)
    (hε_lt_cube : ε < 1 / (16 * (κ : ℝ) ^ 3)) (hε_lt_32 : ε < η / (32 * (κ : ℝ) ^ 3 + 2))
    (hα_lt_η : α < η) {x : V → ℝ} (hx_prop : ∀ u, 0 ≤ x u ∧ x u ≤ 1) {z : V} (hz : x z = 1)
    (h4CL : 4 * (#(largeWeightSet x α) : ℝ) < ε * (Fintype.card V : ℝ))
    (hub_z : (κ : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree z : ℝ) +
      (∑ u ∈ distLayerIn G (smallWeightSet x α) z 1,
        ∑ w ∈ (distLayerIn G (largeWeightSet x α) z 1 ∪
          distLayerIn G (largeWeightSet x α) z 2) ∩ G.neighborFinset u, x w) +
      ε ^ 2 * (Fintype.card V : ℝ) / 2)
    (he_ins_ub : ((G.between (distLayerIn G (smallWeightSet x α) z 1 : Set V)
      ((insert z (distLayerIn G (largeWeightSet x α) z 1 ∪
        distLayerIn G (largeWeightSet x α) z 2) : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
      ((κ : ℝ) + ε) * (Fintype.card V : ℝ))
    (hL'_2ball : veryLargeWeightSet x η ⊆ insert z (G.neighborFinset z ∪ distLayer G z 2))
    (hinter_zv : ∀ v ∈ veryLargeWeightSet x η,
      (η - 2 * ε) * (Fintype.card V : ℝ) ≤ (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ)) :
    ∀ v ∈ veryLargeWeightSet x η, 1 - 1 / (16 * (κ : ℝ) ^ 3) ≤ x v := by
  let n := Fintype.card V
  have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have h16_pos : (0 : ℝ) < 16 * (κ : ℝ) ^ 3 := by positivity
  have h1_le_16 : (1 : ℝ) ≤ 16 * (κ : ℝ) ^ 3 := by
    linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ (κ : ℝ)) (n := 3)]
  have hε_lt1 : ε < 1 := hε_lt_cube.trans_le (div_le_one_of_le₀ h1_le_16 h16_pos.le)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    pos_of_mul_pos_right ((by positivity : (0 : ℝ) ≤
      4 * (#(largeWeightSet x α) : ℝ)).trans_lt h4CL) hε_pos.le
  let S₁ := distLayerIn G (smallWeightSet x α) z 1; let L := largeWeightSet x α
  let L₁ := distLayerIn G L z 1; let L₁₂ := L₁ ∪ distLayerIn G L z 2
  have hL'_sub_L : veryLargeWeightSet x η ⊆ L := veryLargeWeightSet_subset_largeWeightSet hα_lt_η.le
  obtain ⟨hdisj_SL12, _, hins_card⟩ := between_smallWeight_insert_eq_card_add (x := x) (α := α) G z
  have hins_R : ((G.between (S₁ : Set V) ((insert z L₁₂ : Finset V) : Set V)).edgeFinset.card : ℝ) =
      (#S₁ : ℝ) + ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast hins_card
  have hdeg_z_eq : (G.degree z : ℝ) = (#S₁ : ℝ) + (#L₁ : ℝ) := by
    exact_mod_cast card_neighborFinset_eq_smallWeight_add_largeWeight G x α z
  intro v hv; by_contra! hx_lt
  have hv_ne_z : v ≠ z := fun hvz ↦ by rw [hvz, hz] at hx_lt; linarith [div_pos one_pos h16_pos]
  have hv_L12 : v ∈ L₁₂ := by
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp (hL'_2ball hv)).resolve_left hv_ne_z)
      with h1 | h2
    · rw [Finset.mem_union]; rw [← distLayer_one_eq_neighborFinset] at h1
      exact Or.inl (mem_distLayerIn.mpr ⟨hL'_sub_L hv, mem_distLayer.mp h1⟩)
    · exact Finset.mem_union_right _ (mem_distLayerIn.mpr ⟨hL'_sub_L hv, mem_distLayer.mp h2⟩)
  have hsum_split : (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) ≤
      ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) -
        (#(S₁ ∩ G.neighborFinset v) : ℝ) / (16 * (κ : ℝ) ^ 3) := by
    have hpart_S1 := (Finset.sdiff_union_inter S₁ (G.neighborFinset v)).symm
    have hdj_S1 := Finset.disjoint_sdiff_inter S₁ (G.neighborFinset v)
    have h_out : ∑ u ∈ S₁ \ G.neighborFinset v, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤
        ∑ u ∈ S₁ \ G.neighborFinset v, (#(L₁₂ ∩ G.neighborFinset u) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
    have h_in : ∑ u ∈ S₁ ∩ G.neighborFinset v, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤
        (∑ u ∈ S₁ ∩ G.neighborFinset v, (#(L₁₂ ∩ G.neighborFinset u) : ℝ)) -
          (#(S₁ ∩ G.neighborFinset v) : ℝ) / (16 * (κ : ℝ) ^ 3) := by
      have hterm : ∀ u ∈ S₁ ∩ G.neighborFinset v, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤
          (#(L₁₂ ∩ G.neighborFinset u) : ℝ) - 1 / (16 * (κ : ℝ) ^ 3) := fun u hu ↦ by
        have hv_nb : v ∈ L₁₂ ∩ G.neighborFinset u := Finset.mem_inter.mpr ⟨hv_L12,
          (G.mem_neighborFinset u v).mpr
            ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).2).symm⟩
        conv_lhs => rw [← Finset.insert_erase hv_nb, Finset.sum_insert (Finset.notMem_erase v _)]
        have her : ∑ w ∈ (L₁₂ ∩ G.neighborFinset u).erase v, x w ≤
            (#((L₁₂ ∩ G.neighborFinset u).erase v) : ℝ) :=
          (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
        have hcard_er : (#((L₁₂ ∩ G.neighborFinset u).erase v) : ℝ) + 1 =
            (#(L₁₂ ∩ G.neighborFinset u) : ℝ) := by exact_mod_cast Finset.card_erase_add_one hv_nb
        linarith
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1; exact h1
    have htot_deg : (∑ u ∈ S₁ \ G.neighborFinset v, (#(L₁₂ ∩ G.neighborFinset u) : ℝ)) +
        (∑ u ∈ S₁ ∩ G.neighborFinset v, (#(L₁₂ ∩ G.neighborFinset u) : ℝ)) =
        ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
      rw [← Finset.sum_union hdj_S1, ← hpart_S1]
      exact_mod_cast sum_degIn_eq_card_edgeFinset_between G hdisj_SL12
    conv_lhs => rw [hpart_S1, Finset.sum_union hdj_S1]
    linarith
  have hL1_le_L : (#L₁ : ℝ) ≤ (#L : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ (mem_distLayerIn.mp hu).1)
  have hS1_nb_ub : (#(S₁ ∩ G.neighborFinset v) : ℝ) / (16 * (κ : ℝ) ^ 3) ≤
      ε * (n : ℝ) + ε ^ 2 * (n : ℝ) / 2 + (#L : ℝ) := by
    dsimp only [S₁, L, L₁, L₁₂, n] at hdeg_z_eq hins_R hsum_split hL1_le_L ⊢; linarith
  have hzv_le : (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ) ≤
      (#(S₁ ∩ G.neighborFinset v) : ℝ) + (#L : ℝ) := by
    rw [← smallWeight_union_largeWeight_one_eq_neighborFinset G x α z,
      Finset.union_inter_distrib_right]
    have hcard_u : (#((S₁ ∩ G.neighborFinset v) ∪ (L₁ ∩ G.neighborFinset v)) : ℝ) ≤
        (#(S₁ ∩ G.neighborFinset v) : ℝ) + (#(L₁ ∩ G.neighborFinset v) : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hL1v : (#(L₁ ∩ G.neighborFinset v) : ℝ) ≤ (#L₁ : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    dsimp only [S₁, L₁] at hcard_u hL1v ⊢; linarith
  have he2_lt : ε ^ 2 * (n : ℝ) / 2 < ε * (n : ℝ) / 2 := by nlinarith
  have hzv_lt : (#(G.neighborFinset z ∩ G.neighborFinset v) : ℝ) <
      32 * (κ : ℝ) ^ 3 * ε * (n : ℝ) := by
    have hmul16 := mul_le_mul_of_nonneg_left hS1_nb_ub h16_pos.le
    have hid16 : 16 * (κ : ℝ) ^ 3 * ((#(S₁ ∩ G.neighborFinset v) : ℝ) / (16 * (κ : ℝ) ^ 3)) =
        (#(S₁ ∩ G.neighborFinset v) : ℝ) := by field_simp [h16_pos.ne']
    have hL_16 : (#L : ℝ) ≤ 16 * (κ : ℝ) ^ 3 * (#L : ℝ) :=
      (one_mul (#L : ℝ)).symm.le.trans (mul_le_mul_of_nonneg_right h1_le_16 (Nat.cast_nonneg _))
    have hsum_lt : ε * (n : ℝ) + ε ^ 2 * (n : ℝ) / 2 + 2 * (#L : ℝ) < 2 * ε * (n : ℝ) := by
      dsimp only [L, n] at *; linarith
    linarith [mul_lt_mul_of_pos_left hsum_lt h16_pos]
  have h32_lt : 32 * (κ : ℝ) ^ 3 * ε < η - 2 * ε := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * (κ : ℝ) ^ 3 + 2)).mp hε_lt_32]
  linarith [hinter_zv v hv, mul_lt_mul_of_pos_right h32_lt hn_pos]

/-- Near-unit Perron weights `1 - 1 / (16 * κ ^ 3) ≤ x v`, near-full degrees
`(1 - 1 / (8 * κ ^ 3)) * |V| ≤ G.degree v` for all `v ∈ veryLargeWeightSet x η`, exact cardinality
`#(veryLargeWeightSet x η) = κ`, and resulting cardinality bounds on `commonRSet` and
`exceptionalSet`. -/
theorem veryLargeWeightSet_bounds_and_card_eq {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (intersectingEvenCycle k).Free G →
      Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) < 12500 * (kappaVal k : ℝ) ^ 3 / α ^ 2 →
        (∀ v ∈ veryLargeWeightSet x η, 1 - 1 / (16 * (kappaVal k : ℝ) ^ 3) ≤ x v) ∧
        (∀ v ∈ veryLargeWeightSet x η,
          (1 - 1 / (8 * (kappaVal k : ℝ) ^ 3)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
        #(veryLargeWeightSet x η) = kappaVal k ∧
        (1 - 1 / (8 * (kappaVal k : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤
          (#(commonRSet G (veryLargeWeightSet x η)) : ℝ) ∧
        (#(exceptionalSet G x η) : ℝ) ≤ (Fintype.card V : ℝ) / (8 * (kappaVal k : ℝ) ^ 2) := by
  let κ := kappaVal k; have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have hκR_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  obtain ⟨hη_pos, hε_pos, _, hη_lt10, _, _, _, hε_lt_cube, hε_lt_32, hα_lt_η, _⟩ :=
    sectionTwoBounds_iff.mp hbds
  obtain ⟨N₁, hN₁⟩ := adjSpectralRadius_sq_mul_le_degree_add_between_largeWeight ht hk hbds
  obtain ⟨N₂, hN₂⟩ := degree_ge_of_mem_veryLargeWeightSet ht hk hκ2 hbds
  obtain ⟨N₃, hN₃⟩ := card_edgeFinset_between_smallWeight_insert_largeWeight_bounds ht hk hbds
  let C_L : ℝ := 12500 * (κ : ℝ) ^ 3 / α ^ 2; let N₄ : ℕ := Nat.ceil (4 * C_L / ε) + 2 * (κ + t) + 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄),
    fun {V} _ _ G _ hn hfree hlam {x} hx_prop ⟨z, hz⟩ hx_eig hL_lt ↦ ?_⟩
  let n := Fintype.card V
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN4 : N₄ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [N₄] at hnN4; omega : 0 < n)
  let L' := veryLargeWeightSet x η; let S₁ := distLayerIn G (smallWeightSet x α) z 1
  let L₁₂ := distLayerIn G (largeWeightSet x α) z 1 ∪ distLayerIn G (largeWeightSet x α) z 2
  obtain ⟨hub1, _⟩ := hN₁ G hnN1 hfree hx_prop hx_eig hL_lt z
  obtain ⟨hdeg_v, hz_spec⟩ := hN₂ G hnN2 hfree hlam hx_prop hx_eig hL_lt
  obtain ⟨_, hL'_2ball, hinter_zv⟩ := hz_spec z hz
  obtain ⟨_, he_ins_ub⟩ := hN₃ G hnN3 hfree hlam hx_prop hx_eig hL_lt hz
  have hub_z : (κ : ℝ) * (n : ℝ) ≤ (G.degree z : ℝ) +
      (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) + ε ^ 2 * (n : ℝ) / 2 := by
    have hlam_sq : (κ : ℝ) * (n : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (κ : ℝ) * (n : ℝ))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2
    have h := hub1; rw [hz, mul_one, mul_one] at h; exact hlam_sq.trans h
  have h4CL : 4 * (#(largeWeightSet x α) : ℝ) < ε * (n : ℝ) := by
    have hceil : 4 * C_L / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [N₄] at hnN4; omega : Nat.ceil _ ≤ n))
    have hm := mul_le_mul_of_nonneg_right hceil hε_pos.le
    have hid : 4 * C_L / ε * ε = 4 * C_L := by field_simp [hε_pos.ne']
    linarith [hL_lt]
  have hx_ge : ∀ v ∈ L', 1 - 1 / (16 * (κ : ℝ) ^ 3) ≤ x v :=
    near_unit_weight_of_mem_veryLargeWeightSet G hκ2 hε_pos hε_lt_cube hε_lt_32 hα_lt_η hx_prop hz
      h4CL hub_z he_ins_ub hL'_2ball hinter_zv
  have hdeg8 : ∀ v ∈ L', (1 - 1 / (8 * (κ : ℝ) ^ 3)) * (n : ℝ) ≤ (G.degree v : ℝ) := fun v hv ↦ by
    have hid : (1 : ℝ) - 1 / (16 * (κ : ℝ) ^ 3) - 1 / (16 * (κ : ℝ) ^ 3) =
        1 - 1 / (8 * (κ : ℝ) ^ 3) := by field_simp [hκR_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_right (by linarith [hx_ge v hv]) hn_pos.le).trans (hdeg_v v hv)
  have hcard_le : #L' ≤ κ := by
    by_contra! hgt_k
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (by omega : κ + 1 ≤ #L')
    have hRA := card_commonRSet_ge_of_degree_ge G (A := A) (c := 1 / (8 * (κ : ℝ) ^ 3))
      fun u hu ↦ hdeg8 u (hA_sub hu)
    rw [hA_card] at hRA
    have hhalf : ((κ + 1 : ℕ) : ℝ) * (1 / (8 * (κ : ℝ) ^ 3)) ≤ 1 / 2 := by
      rw [Nat.cast_add, Nat.cast_one, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : (1 : ℝ) ≤ (κ : ℝ))
        (by decide : (3 : ℕ) ≠ 0)) (by norm_num : (0 : ℝ) ≤ 4)]
    have hRA_ge : ((κ + t : ℕ) : ℝ) ≤ (#(commonRSet G A) : ℝ) := by
      have hn_2kt : 2 * ((κ + t : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp [N₄] at hnN4; omega : 2 * (κ + t) ≤ n)
      linarith [mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤
        1 - ((κ + 1 : ℕ) : ℝ) * (1 / (8 * (κ : ℝ) ^ 3))) hn_pos.le]
    obtain ⟨B, hB_sub, hB_card⟩ :=
      Finset.exists_subset_card_eq (Nat.cast_le.mp hRA_ge : κ + t ≤ #(commonRSet G A))
    exact hfree ((intersectingEvenCycle_isContained_completeBipartiteGraph hk).trans
      (completeBipartiteGraph_isContained_of_disjoint
        (Disjoint.mono_right hB_sub (disjoint_commonRSet G A))
        hA_card hB_card fun u hu b hb ↦ mem_commonRSet.mp (hB_sub hb) u hu))
  have hcard_eq : #L' = κ := by
    by_contra hne; have hlt_k : #L' ≤ κ - 1 := by omega
    have hη_lt1 : η < 1 := hη_lt10.trans (by rw [div_lt_one (by positivity)]; linarith)
    have hz_L' : z ∈ L' := mem_veryLargeWeightSet.mpr (hz ▸ hη_lt1.le)
    have hz_not_L12 : z ∉ L₁₂ := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2 <;>
        [have := (mem_distLayerIn.mp h1).2; have := (mem_distLayerIn.mp h2).2] <;> simp at this
    have hL12_cap_card : #(L₁₂ ∩ L') ≤ κ - 2 := by
      have hc := Finset.card_le_card (fun _ hw ↦ Finset.mem_erase.mpr
        ⟨fun hwz ↦ hz_not_L12 (hwz ▸ (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩ : L₁₂ ∩ L' ⊆ L'.erase z)
      rw [Finset.card_erase_of_mem hz_L'] at hc
      have : 1 ≤ #L' := Finset.card_pos.mpr ⟨z, hz_L'⟩; omega
    obtain ⟨hdisj_SL, _, hins_card⟩ := between_smallWeight_insert_eq_card_add (x := x) (α := α) G z
    have hsum_ub : (∑ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w) ≤
        ((κ : ℝ) - 2) * (#S₁ : ℝ) + η * ((κ : ℝ) + ε) * (n : ℝ) := by
      have hsplit_u : ∀ u ∈ S₁, ∑ w ∈ L₁₂ ∩ G.neighborFinset u, x w ≤
          ((κ : ℝ) - 2) + η * (#(L₁₂ ∩ G.neighborFinset u) : ℝ) := fun u _ ↦ by
        conv_lhs => rw [← Finset.sdiff_union_inter (L₁₂ ∩ G.neighborFinset u) L',
          Finset.sum_union (Finset.disjoint_sdiff_inter _ L')]
        have h_in : ∑ w ∈ (L₁₂ ∩ G.neighborFinset u) ∩ L', x w ≤ (κ : ℝ) - 2 := by
          have h1 : ∑ w ∈ (L₁₂ ∩ G.neighborFinset u) ∩ L', x w ≤
              (#((L₁₂ ∩ G.neighborFinset u) ∩ L') : ℝ) :=
            (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
          have hsub_cap : (L₁₂ ∩ G.neighborFinset u) ∩ L' ⊆ L₁₂ ∩ L' := fun _ hw ↦
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1,
              (Finset.mem_inter.mp hw).2⟩
          have h2R : (#((L₁₂ ∩ G.neighborFinset u) ∩ L') : ℝ) ≤ ((κ - 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_le_card hsub_cap).trans hL12_cap_card)
          rw [Nat.cast_sub hκ2, Nat.cast_ofNat] at h2R; exact h1.trans h2R
        have h_out : ∑ w ∈ (L₁₂ ∩ G.neighborFinset u) \ L', x w ≤
            η * (#(L₁₂ ∩ G.neighborFinset u) : ℝ) := calc
          _ ≤ ∑ _w ∈ (L₁₂ ∩ G.neighborFinset u) \ L', η := Finset.sum_le_sum fun _ hw ↦
            le_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hw).2 (mem_veryLargeWeightSet.mpr hge)
          _ = (#((L₁₂ ∩ G.neighborFinset u) \ L') : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ η * (#(L₁₂ ∩ G.neighborFinset u) : ℝ) :=
            mul_comm η (#(L₁₂ ∩ G.neighborFinset u) : ℝ) ▸ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hη_pos.le
        linarith
      have h1 := Finset.sum_le_sum hsplit_u
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
      have hbet_eq : (∑ u ∈ S₁, (#(L₁₂ ∩ G.neighborFinset u) : ℝ)) =
          ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast sum_degIn_eq_card_edgeFinset_between G hdisj_SL
      have hins_R : ((G.between (S₁ : Set V)
          ((insert z L₁₂ : Finset V) : Set V)).edgeFinset.card : ℝ) =
          (#S₁ : ℝ) + ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast hins_card
      have hbet_le : ((G.between (S₁ : Set V) (L₁₂ : Set V)).edgeFinset.card : ℝ) ≤
          ((κ : ℝ) + ε) * (n : ℝ) := by
        dsimp only [S₁, L₁₂, κ, n] at *; linarith [he_ins_ub, hins_R]
      have hmul_η := mul_le_mul_of_nonneg_left (hbet_eq.trans_le hbet_le) hη_pos.le
      nlinarith
    have hdeg_S1_le : (G.degree z : ℝ) + ((κ : ℝ) - 2) * (#S₁ : ℝ) ≤ ((κ : ℝ) - 1) * (n : ℝ) := by
      have hdz : (G.degree z : ℝ) ≤ (n : ℝ) :=
        G.card_neighborFinset_eq_degree z ▸ Nat.cast_le.mpr (Finset.card_le_univ _)
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ S₁))
        (by linarith : (0 : ℝ) ≤ (κ : ℝ) - 2)]
    have hε_lt1 : ε < 1 := hε_lt_cube.trans_le
      (div_le_one_of_le₀ (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ (κ : ℝ)) (n := 3)])
        (by positivity))
    have hη_prod : η * ((κ : ℝ) + ε) < 1 / 5 := calc
      η * ((κ : ℝ) + ε) < (1 / (10 * (κ : ℝ))) * (2 * (κ : ℝ)) :=
        mul_lt_mul'' hη_lt10 (by linarith) hη_pos.le (by positivity)
      _ = 1 / 5 := by field_simp [hκR_pos.ne']; norm_num
    have hsq1 : ε ^ 2 < 1 := pow_lt_one₀ hε_pos.le hε_lt1 (by decide)
    nlinarith [hub_z, hsum_ub, hdeg_S1_le]
  have hR_ge : (1 - 1 / (8 * (κ : ℝ) ^ 2)) * (n : ℝ) ≤ (#(commonRSet G L') : ℝ) := by
    have h := card_commonRSet_ge_of_degree_ge G (A := L') (c := 1 / (8 * (κ : ℝ) ^ 3)) hdeg8
    rw [hcard_eq] at h
    rwa [show (1 : ℝ) - (κ : ℝ) * (1 / (8 * (κ : ℝ) ^ 3)) = 1 - 1 / (8 * (κ : ℝ) ^ 2) by
      field_simp [hκR_pos.ne']] at h
  have hE_le : (#(exceptionalSet G x η) : ℝ) ≤ (n : ℝ) / (8 * (κ : ℝ) ^ 2) := by
    have hp : (#L' : ℝ) + (#(commonRSet G L') : ℝ) + (#(exceptionalSet G x η) : ℝ) = (n : ℝ) := by
      exact_mod_cast card_veryLarge_add_card_commonR_add_card_exceptional G x η
    linarith [Nat.cast_nonneg (α := ℝ) #L',
      show (1 - 1 / (8 * (κ : ℝ) ^ 2)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (8 * (κ : ℝ) ^ 2) by ring]
  exact ⟨hx_ge, hdeg8, hcard_eq, hR_ge, hE_le⟩

/-- General `H ⊑ intersectingEvenCycle k` version of `veryLargeWeightSet_bounds_and_card_eq`. -/
theorem veryLargeWeightSet_bounds_and_card_eq_of_isContained_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hfree_snk : ∀ n : ℕ, 4 * kappaVal k ≤ n → H.Free (snkGraph n (kappaVal k)))
    {η ε α : ℝ} (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal H →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (∀ v ∈ veryLargeWeightSet x η, 1 - 1 / (16 * (kappaVal k : ℝ) ^ 3) ≤ x v) ∧
        (∀ v ∈ veryLargeWeightSet x η,
          (1 - 1 / (8 * (kappaVal k : ℝ) ^ 3)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
        #(veryLargeWeightSet x η) = kappaVal k ∧
        (1 - 1 / (8 * (kappaVal k : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤
          (#(commonRSet G (veryLargeWeightSet x η)) : ℝ) ∧
        (#(exceptionalSet G x η) : ℝ) ≤ (Fintype.card V : ℝ) / (8 * (kappaVal k : ℝ) ^ 2) := by
  obtain ⟨_, _, hα_pos, _⟩ := sectionTwoBounds_iff.mp hbds
  obtain ⟨N₁, hN₁⟩ :=
    degree_ge_and_card_largeWeightSet_lt_of_isContained_iec ht hk hκ2 hsub hfree_snk hα_pos
  obtain ⟨N₂, hN₂⟩ := veryLargeWeightSet_bounds_and_card_eq ht hk hκ2 hbds
  refine ⟨max (4 * kappaVal k) (max N₁ N₂), fun {V} _ _ G _ hn hG {x} hx_prop hz hx_eig ↦ ?_⟩
  have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have htmpl : if kappaVal k = 1 then H.Free (fnkGraph (Fintype.card V) 1)
      else H.Free (snkGraph (Fintype.card V) (kappaVal k)) := by
    split_ifs <;> first | omega | exact hfree_snk _ hn4
  exact hN₂ G (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    (fun hc ↦ hG.free (hsub.trans hc))
    (sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG htmpl) hx_prop hz hx_eig
    (hN₁ G (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hG hx_prop hx_eig).2.2

/-- Specialization of `veryLargeWeightSet_bounds_and_card_eq` to `intersectingEvenCycle k`. -/
theorem veryLargeWeightSet_bounds_and_card_eq_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {η ε α : ℝ}
    (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (∀ v ∈ veryLargeWeightSet x η, 1 - 1 / (16 * (kappaVal k : ℝ) ^ 3) ≤ x v) ∧
        (∀ v ∈ veryLargeWeightSet x η,
          (1 - 1 / (8 * (kappaVal k : ℝ) ^ 3)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
        #(veryLargeWeightSet x η) = kappaVal k ∧
        (1 - 1 / (8 * (kappaVal k : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤
          (#(commonRSet G (veryLargeWeightSet x η)) : ℝ) ∧
        (#(exceptionalSet G x η) : ℝ) ≤ (Fintype.card V : ℝ) / (8 * (kappaVal k : ℝ) ^ 2) := by
  by_cases hκ2 : 2 ≤ kappaVal k
  · exact veryLargeWeightSet_bounds_and_card_eq_of_isContained_iec ht hk hκ2
      (IsContained.refl (intersectingEvenCycle k))
      (fun n _ ↦ free_intersectingEvenCycle_snkGraph n ht hk) hbds
  · have hκ1 : kappaVal k = 1 := by have := le_kappaVal_of_two_le hk; omega
    obtain ⟨hη_pos, _, _, hη_lt, _⟩ := sectionTwoBounds_iff.mp hbds
    obtain ⟨N₁, hN₁_10k, hN₁⟩ := isSpexExtremal_iec_const_two_one_perron_hub ht hk hκ1 hη_pos
    refine ⟨N₁, fun {V} _ _ G _ hn hG {x} hx_prop hz hx_eig ↦ ?_⟩
    obtain ⟨h, _, hdeg_h, _, _, _, _, hR_eq, hhub⟩ := hN₁ G hn hG hx_prop hx_eig
    obtain ⟨hxh, hL'E⟩ := hhub hz
    rw [hκ1, Nat.cast_one, mul_one] at hη_lt
    obtain ⟨hL'_eq, hE_eq⟩ := hL'E (by linarith)
    have hnR : (8 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 8 ≤ Fintype.card V)
    have hsubR : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [hκ1, hL'_eq, hR_eq, hE_eq]; simp only [Nat.cast_one, one_pow, mul_one,
      Finset.mem_singleton, forall_eq, Finset.card_singleton, Finset.card_erase_of_mem
        (Finset.mem_univ h), Finset.card_univ, Finset.card_empty, Nat.cast_zero, hxh, hdeg_h, hsubR]
    exact ⟨by norm_num, by linarith, trivial, by linarith, by linarith⟩

end VeryLargeExactCard

end Papers.arxiv_2303_15635
