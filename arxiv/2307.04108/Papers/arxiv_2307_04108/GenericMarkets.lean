module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v2), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2307_04108.EquilibriumPotential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Generic Linear Fisher Markets: Acyclicity, Uniqueness, and Regret Convergence

Formalizes Section 5 and the generic-market appendix proofs of
Kolumbus, Levy, and Nisan (`arXiv:2307.04108v2`) under standard Lean axioms: acyclicity and
sparsity of equilibrium support graphs, uniqueness of generic market
equilibrium, Neyman's correlated-equilibrium characterization, and
no-swap regret convergence in potential, Cesàro bids, and average distance.

## Source correspondence

- `\label{lemma:cycles}`: `bidGraph_isAcyclic_of_isGeneric`, `card_edgeFinset_le_of_isAcyclic`,
  `card_edgeFinset_bidGraph_le_of_isAcyclic`, `buyerSupport`,
  `sum_card_buyerSupport_le_of_isGeneric`, `avg_buyer_degree_le_of_isGeneric`.
- `\label{thm:generic}`: `existsUnique_isMarketEquilibriumBid_of_isGeneric`,
  `uniqueEquilibriumBid`, `uniqueEquilibriumBid_isMarketEquilibriumBid`,
  `eq_uniqueEquilibriumBid_iff`, `setOf_isMarketEquilibriumBid_eq_singleton`,
  `tendsto_uniqueEquilibriumBid_of_tendsto_infDist`.
- `\label{sec:generic-markets}`: `directionalPotentialSum`, `directionalPotentialSum_mono`,
  `exists_nat_potentialPhiMax_sub_le_directionalPotentialSum`, `IsAssocCorrelatedEquilibrium`,
  `measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibrium`,
  `isAssocCorrelatedEquilibrium_dirac`, `existsUnique_isAssocCorrelatedEquilibrium_of_isGeneric`,
  `HasNoSwapRegret`, `HasFullNoSwapRegret`, `tendsto_avg_potentialPhi_of_hasNoSwapRegret`,
  `tendsto_cesaro_uniqueEquilibriumBid_of_hasNoSwapRegret`,
  `tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegret`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset

/-! ### 1. Acyclicity of Equilibrium Support Graphs -/

section AcyclicityAndDegree

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma val_eq_and_pos_of_bid_pos {M : LinearFisherMarket B G} {b_star : B → G → ℝ}
    (hME : IsMarketEquilibriumBid M b_star) {i : B} {j : G} (hb : 0 < b_star i j) :
    0 < M.val i j ∧
      M.val i j = (buyerUtility M b_star i / M.budget i) * marketPrice b_star j := by
  obtain ⟨_, hp_pos⟩ := hME.mem_effectiveBidProfileSet
  obtain ⟨_, _, hu_pos, _, hsupp⟩ := hME.2.pos_price_and_bangPerBuck
  have hx_pos : 0 < tradingPostAlloc b_star i j := by
    rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
    exact div_pos hb (hp_pos j)
  have hbang := hsupp i j hx_pos; rw [← buyerUtility_def M b_star i] at hbang
  have hu_i : 0 < buyerUtility M b_star i := (buyerUtility_def M b_star i).symm ▸ hu_pos i
  have hval : M.val i j = (buyerUtility M b_star i / M.budget i) * marketPrice b_star j :=
    (div_eq_iff (hp_pos j).ne').mp hbang
  exact ⟨hval ▸ mul_pos (div_pos hu_i (M.budget_pos i)) (hp_pos j), hval⟩

omit [Fintype B] [Fintype G] in
private lemma bidGraph_walk_getVert_parity {b : B → G → ℝ} {i₀ : B} {v : B ⊕ G}
    (w : (bidGraph b).Walk (Sum.inl i₀) v) : ∀ {n : ℕ}, n ≤ w.length →
      (Even n → ∃ i, w.getVert n = Sum.inl i) ∧ (Odd n → ∃ j, w.getVert n = Sum.inr j)
  | 0, _ => ⟨fun _ ↦ ⟨i₀, w.getVert_zero⟩, fun hodd ↦ absurd hodd (by decide)⟩
  | n + 1, hn => by
    have hn' := Nat.lt_of_succ_le hn; have hadj := w.adj_getVert_succ hn'
    obtain ⟨ihe, iho⟩ := bidGraph_walk_getVert_parity w hn'.le
    refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
    · obtain ⟨j, hj⟩ := iho (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)); rw [hj] at hadj
      rcases hnext : w.getVert (n + 1) with i | j'
      · exact ⟨i, rfl⟩
      · rw [hnext] at hadj; exact absurd hadj (not_bidGraph_adj_inr_inr b j j')
    · obtain ⟨i, hi⟩ := ihe ((Nat.even_or_odd n).resolve_right
        fun ho ↦ absurd (ho.add_odd odd_one) (Nat.not_even_iff_odd.mpr hod)); rw [hi] at hadj
      rcases hnext : w.getVert (n + 1) with i' | j
      · rw [hnext] at hadj; exact absurd hadj (not_bidGraph_adj_inl_inl b i i')
      · exact ⟨j, rfl⟩

omit [Fintype B] [Fintype G] in
private lemma exists_inl_cycle_of_cycle {b : B → G → ℝ} {v : B ⊕ G}
    (c : (bidGraph b).Walk v v) (hc : c.IsCycle) :
    ∃ (i₀ : B) (c' : (bidGraph b).Walk (Sum.inl i₀) (Sum.inl i₀)), c'.IsCycle := by
  classical
  cases v with
  | inl i₀ => exact ⟨i₀, c, hc⟩
  | inr j₀ =>
    have hlen := hc.three_le_length; have hadj := c.adj_getVert_succ (i := 0) (by omega)
    rw [c.getVert_zero] at hadj
    rcases hv1 : c.getVert 1 with i₀ | j₁
    · have hmem : Sum.inl i₀ ∈ c.support := by
        rw [← hv1, c.getVert_eq_support_getElem (by omega)]; exact List.getElem_mem _
      exact ⟨i₀, c.rotate (Sum.inl i₀) hmem, hc.rotate hmem⟩
    · rw [hv1] at hadj; exact absurd hadj (not_bidGraph_adj_inr_inr b j₀ j₁)

/-- In any generic linear Fisher market, `bidGraph b_star` is acyclic at any equilibrium
`b_star`. -/
theorem bidGraph_isAcyclic_of_isGeneric {M : LinearFisherMarket B G} (hGen : IsGeneric M)
    {b_star : B → G → ℝ} (hME : IsMarketEquilibriumBid M b_star) :
    (bidGraph b_star).IsAcyclic := by
  classical
  intro v c₀ hc₀; obtain ⟨i₀, c, hc⟩ := exists_inl_cycle_of_cycle c₀ hc₀
  have hparity := bidGraph_walk_getVert_parity c le_rfl
  obtain ⟨k, hk_add⟩ : Even c.length := (Nat.even_or_odd c.length).resolve_right fun ho ↦ by
    obtain ⟨j, hj⟩ := hparity.2 ho; rw [c.getVert_length] at hj; cases hj
  have h3 := hc.three_le_length; have hk2 : 2 ≤ k := by omega
  have hg_ex : ∀ r : Fin k, ∃ j : G, c.getVert (2 * r.1 + 1) = Sum.inr j := fun r ↦
    (bidGraph_walk_getVert_parity c (by omega)).2 ⟨r.1, rfl⟩
  have hb_ex : ∀ r : Fin k, ∃ i : B, c.getVert (2 * r.1 + 2) = Sum.inl i := fun r ↦
    (bidGraph_walk_getVert_parity c (by omega)).1 ⟨r.1 + 1, by omega⟩
  let g : Fin k → G := fun r ↦ (hg_ex r).choose; let bNext : Fin k → B := fun r ↦ (hb_ex r).choose
  have hg_spec : ∀ r, c.getVert (2 * r.1 + 1) = Sum.inr (g r) := fun r ↦ (hg_ex r).choose_spec
  have hb_spec : ∀ r, c.getVert (2 * r.1 + 2) = Sum.inl (bNext r) := fun r ↦ (hb_ex r).choose_spec
  have hinj := hc.getVert_injOn
  have hg_inj : Function.Injective g := fun r s hrs ↦ by
    have _ := r.2; have _ := s.2
    have hidx := hinj (x₁ := 2 * r.1 + 1) (x₂ := 2 * s.1 + 1) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (by rw [hg_spec r, hg_spec s, hrs]); exact Fin.ext (by omega)
  have hb_inj : Function.Injective bNext := fun r s hrs ↦ by
    have _ := r.2; have _ := s.2
    have hidx := hinj (x₁ := 2 * r.1 + 2) (x₂ := 2 * s.1 + 2) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (by rw [hb_spec r, hb_spec s, hrs]); exact Fin.ext (by omega)
  let prev : Fin k → Fin k := fun r ↦ ⟨if r.1 = 0 then k - 1 else r.1 - 1, by split_ifs <;> omega⟩
  have hprev_bij : Function.Bijective prev := Finite.injective_iff_bijective.mp fun r s h ↦ by
    have hv := congrArg Fin.val h; have _ := r.2; have _ := s.2
    dsimp [prev] at hv; split_ifs at hv <;> exact Fin.ext (by omega)
  have hget_even : ∀ r : Fin k, c.getVert (2 * r.1) = Sum.inl (bNext (prev r)) := fun r ↦ by
    by_cases hr0 : r.1 = 0
    · have hp0 : 2 * (prev r).1 + 2 = c.length := by
        dsimp [prev]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h)]; omega
      rw [hr0, Nat.mul_zero, c.getVert_zero, ← c.getVert_length, ← hp0, hb_spec]
    · have hp1 : 2 * (prev r).1 + 2 = 2 * r.1 := by
        dsimp [prev]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)]; omega
      rw [← hp1, hb_spec]
  have hadj_curr : ∀ r : Fin k, 0 < b_star (bNext r) (g r) := fun r ↦ by
    have hadj := c.adj_getVert_succ (i := 2 * r.1 + 1) (by omega)
    rwa [hg_spec r, hb_spec r, bidGraph_adj_inr_inl] at hadj
  have hadj_prev : ∀ r : Fin k, 0 < b_star (bNext (prev r)) (g r) := fun r ↦ by
    have hadj := c.adj_getVert_succ (i := 2 * r.1) (by omega)
    rwa [hget_even r, hg_spec r, bidGraph_adj_inl_inr] at hadj
  let f₁ : Fin k → B × G := fun r ↦ (bNext r, g r)
  let f₂ : Fin k → B × G := fun r ↦ (bNext (prev r), g r)
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦ hg_inj (congrArg Prod.snd h)
  have hf₂_inj : Function.Injective f₂ := fun _ _ h ↦ hg_inj (congrArg Prod.snd h)
  let K := Finset.univ.image f₁; let K' := Finset.univ.image f₂; let r₀ : Fin k := ⟨0, by omega⟩
  have hK_ne : K.Nonempty := ⟨f₁ r₀, Finset.mem_image_of_mem f₁ (Finset.mem_univ r₀)⟩
  have hK'_ne : K'.Nonempty := ⟨f₂ r₀, Finset.mem_image_of_mem f₂ (Finset.mem_univ r₀)⟩
  have hKK'_ne : K ≠ K' := fun heq ↦ by
    have hmem : f₁ r₀ ∈ K' := heq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ r₀)
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
    have hsr : s = r₀ := hg_inj (congrArg Prod.snd hs); subst hsr
    have hval := congrArg Fin.val (hb_inj (congrArg Prod.fst hs : bNext (prev r₀) = bNext r₀))
    dsimp [prev, r₀] at hval; omega
  have hK_pos : ∀ p ∈ K, 0 < M.val p.1 p.2 := fun p hp ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact (val_eq_and_pos_of_bid_pos hME (hadj_curr r)).1
  have hK'_pos : ∀ p ∈ K', 0 < M.val p.1 p.2 := fun p hp ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact (val_eq_and_pos_of_bid_pos hME (hadj_prev r)).1
  have hprod_eq : ∏ p ∈ K, M.val p.1 p.2 = ∏ p ∈ K', M.val p.1 p.2 := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hf₁_inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hf₂_inj h)]; dsimp only [f₁, f₂]
    simp_rw [fun r ↦ (val_eq_and_pos_of_bid_pos hME (hadj_curr r)).2,
      fun r ↦ (val_eq_and_pos_of_bid_pos hME (hadj_prev r)).2, Finset.prod_mul_distrib]
    exact congrArg (· * _) (Fintype.prod_bijective prev hprev_bij _ _ fun _ ↦ rfl).symm
  exact (isGeneric_def M ▸ hGen) K K' hK_ne hK'_ne hKK'_ne hK_pos hK'_pos hprod_eq

/-! ### 2. Forest Edge Bound and Average Buyer Support Degree -/

/-- Any finite nonempty acyclic graph `H` satisfies `H.edgeFinset.card + 1 ≤ Fintype.card V`. -/
theorem card_edgeFinset_le_of_isAcyclic {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hAcyc : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  have h := hAcyc.ncard_edgeSet_add_one_le_card
  rwa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card' H.edgeSet] at h

/-- When `bidGraph b` is acyclic on a nonempty `B ⊕ G`, its edge count is `< card B + card G`. -/
theorem card_edgeFinset_bidGraph_le_of_isAcyclic [Nonempty (B ⊕ G)] (b : B → G → ℝ)
    [DecidableRel (bidGraph b).Adj] (hAcyc : (bidGraph b).IsAcyclic) :
    (bidGraph b).edgeFinset.card + 1 ≤ Fintype.card B + Fintype.card G := by
  simpa [Fintype.card_sum] using card_edgeFinset_le_of_isAcyclic (bidGraph b) hAcyc

/-- Support of buyer `i`'s bids: the finite set of goods `j` on which `0 < b i j`. -/
noncomputable def buyerSupport (b : B → G → ℝ) (i : B) : Finset G := by
  classical exact Finset.univ.filter fun j ↦ 0 < b i j

omit [Fintype B] in
theorem buyerSupport_def (b : B → G → ℝ) (i : B) [DecidablePred fun j ↦ 0 < b i j] :
    buyerSupport b i = Finset.univ.filter fun j ↦ 0 < b i j := by ext j; simp [buyerSupport]

omit [Fintype B] in
@[simp, grind =]
theorem mem_buyerSupport_iff {b : B → G → ℝ} {i : B} {j : G} :
    j ∈ buyerSupport b i ↔ 0 < b i j := by classical simp [buyerSupport]

/-- The sum of buyer support sizes equals the number of edges in `bidGraph b`. -/
theorem sum_card_buyerSupport_eq_card_edgeFinset (b : B → G → ℝ) [DecidableRel (bidGraph b).Adj] :
    ∑ i : B, (buyerSupport b i).card = (bidGraph b).edgeFinset.card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_sigma, mem_buyerSupport_iff] at hp
    simpa [SimpleGraph.mem_edgeFinset] using hp.2
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1; cases h2; rfl
    · cases h1
  · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      change (bidGraph b).Adj u v at he
      rcases u with i | j <;> rcases v with i' | j'
      · exact absurd he (not_bidGraph_adj_inl_inl b i i')
      · exact ⟨⟨i, j'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, mem_buyerSupport_iff.mpr he⟩, rfl⟩
      · exact ⟨⟨i', j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i', mem_buyerSupport_iff.mpr he⟩,
          Sym2.eq_swap⟩
      · exact absurd he (not_bidGraph_adj_inr_inr b j j')

/-- Total positive-bid count bound at any market equilibrium of a generic market. -/
theorem sum_card_buyerSupport_le_of_isGeneric [Nonempty B] {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) {b_star : B → G → ℝ} (hME : IsMarketEquilibriumBid M b_star) :
    (∑ i : B, (buyerSupport b_star i).card) + 1 ≤ Fintype.card B + Fintype.card G := by
  classical
  have : Nonempty (B ⊕ G) := ⟨Sum.inl (Classical.arbitrary B)⟩
  rw [sum_card_buyerSupport_eq_card_edgeFinset b_star]
  exact card_edgeFinset_bidGraph_le_of_isAcyclic b_star (bidGraph_isAcyclic_of_isGeneric hGen hME)

/-- Average buyer support degree bound in a generic linear Fisher market. -/
theorem avg_buyer_degree_le_of_isGeneric [Nonempty B] {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) {b_star : B → G → ℝ} (hME : IsMarketEquilibriumBid M b_star) :
    (∑ i : B, ((buyerSupport b_star i).card : ℝ)) / (Fintype.card B : ℝ) ≤
      1 + ((Fintype.card G : ℝ) - 1) / (Fintype.card B : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hreal : (∑ i : B, ((buyerSupport b_star i).card : ℝ)) + 1 ≤
      (Fintype.card B : ℝ) + (Fintype.card G : ℝ) := by
    exact_mod_cast sum_card_buyerSupport_le_of_isGeneric hGen hME
  have hsub : ∑ i : B, ((buyerSupport b_star i).card : ℝ) ≤
      (Fintype.card B : ℝ) + ((Fintype.card G : ℝ) - 1) := by linarith
  exact (div_le_div_of_nonneg_right hsub hcard_pos.le).trans_eq
    (by rw [add_div, div_self hcard_pos.ne'])

end AcyclicityAndDegree

/-! ### 3. Uniqueness of Generic Market Equilibrium -/

section GenericUniqueness

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma reachable_induce_of_walk {V : Type*} {H : SimpleGraph V} {u₀ : V} :
    ∀ {a b : V} (p : H.Walk a b) (ha : H.Reachable u₀ a),
      (H.induce {x : V | H.Reachable u₀ x}).Reachable ⟨a, ha⟩ ⟨b, ha.trans p.reachable⟩
  | _, _, .nil, ha => SimpleGraph.Reachable.refl (G := H.induce {x : V | H.Reachable u₀ x}) ⟨_, ha⟩
  | _, _, .cons hadj q, ha => by
    have hadj' :
        (H.induce {x : V | H.Reachable u₀ x}).Adj ⟨_, ha⟩ ⟨_, ha.trans hadj.reachable⟩ := hadj
    exact hadj'.reachable.trans (reachable_induce_of_walk q (ha.trans hadj.reachable))

private lemma not_isAcyclic_of_adj_of_forall_exists_ne_adj {V : Type*} [Finite V]
    {H : SimpleGraph V} {u₀ v₀ : V} (hadj₀ : H.Adj u₀ v₀)
    (hdeg : ∀ ⦃x y : V⦄, H.Adj x y → ∃ z, z ≠ y ∧ H.Adj x z) : ¬ H.IsAcyclic := by
  classical
  intro hAcyc; let S : Set V := {x : V | H.Reachable u₀ x}
  let _ : Fintype S := Fintype.ofFinite S; let H' : SimpleGraph S := H.induce S
  let root : S := ⟨u₀, SimpleGraph.Reachable.refl u₀⟩
  have hNontriv : Nontrivial S :=
    ⟨⟨root, ⟨v₀, hadj₀.reachable⟩, fun h ↦ hadj₀.ne (congrArg Subtype.val h)⟩⟩
  have : Nonempty S := ⟨root⟩
  have hConn : H'.Connected := SimpleGraph.Connected.mk fun x y ↦ by
    obtain ⟨px⟩ := x.2; obtain ⟨py⟩ := y.2
    exact (reachable_induce_of_walk px (SimpleGraph.Reachable.refl u₀)).symm.trans
      (reachable_induce_of_walk py (SimpleGraph.Reachable.refl u₀))
  let emb : H' ↪g H := SimpleGraph.Embedding.induce S
  have hTree : H'.IsTree := ⟨hConn, fun _ c hc ↦ hAcyc (c.map emb.toHom) (hc.map emb.injective)⟩
  obtain ⟨x, hx_deg⟩ := hTree.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree (G := H') (v := x), hx_deg]; omega)
  obtain ⟨z, hzy, hadj_xz⟩ := hdeg ((SimpleGraph.mem_neighborFinset H' x y).mp hy)
  let z' : S := ⟨z, x.2.trans hadj_xz.reachable⟩
  have htwo : 2 ≤ H'.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree (G := H') (v := x)]
    exact Finset.one_lt_card.mpr ⟨y, hy, z', (SimpleGraph.mem_neighborFinset H' x z').mpr hadj_xz,
      fun h ↦ hzy (congrArg Subtype.val h).symm⟩
  omega

private lemma exists_ne_of_sum_eq_zero {α : Type*} [Fintype α] {f : α → ℝ}
    (hsum : ∑ a, f a = 0) {a₀ : α} (ha₀ : f a₀ ≠ 0) : ∃ a₁, a₁ ≠ a₀ ∧ f a₁ ≠ 0 := by
  by_contra hnone; push Not at hnone
  exact ha₀ ((Finset.sum_eq_single a₀ (fun a _ hne ↦ hnone a hne)
    (fun hmem ↦ absurd (Finset.mem_univ a₀) hmem)).symm.trans hsum)

/-- Every generic linear Fisher market admits a unique market equilibrium bid profile. -/
theorem existsUnique_isMarketEquilibriumBid_of_isGeneric {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) : ∃! b_star, IsMarketEquilibriumBid M b_star := by
  obtain ⟨b₀, hb₀⟩ := exists_isMarketEquilibriumBid M; refine ⟨b₀, hb₀, fun b₁ hb₁ ↦ ?_⟩
  by_contra hne; let mid : B → G → ℝ := (2⁻¹ : ℝ) • b₁ + (2⁻¹ : ℝ) • b₀
  have hmid_ME : IsMarketEquilibriumBid M mid :=
    convex_setOf_isMarketEquilibriumBid M hb₁ hb₀ (by norm_num) (by norm_num) (by norm_num)
  have hb₁_bid := mem_bidProfileSet_iff.mp hb₁.1; have hb₀_bid := mem_bidProfileSet_iff.mp hb₀.1
  have hp_eq : marketPrice b₁ = marketPrice b₀ := hb₁.marketPrice_eq hb₀
  have hmid_pos : ∀ {i : B} {j : G}, b₁ i j ≠ b₀ i j → 0 < mid i j := fun {i j} hne_ij ↦ by
    simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ((hb₁_bid i).1 j) with h1 | h1
    · linarith [lt_of_le_of_ne ((hb₀_bid i).1 j) (fun h ↦ hne_ij (h1.symm.trans h))]
    · linarith [((hb₀_bid i).1 j)]
  let H : SimpleGraph (B ⊕ G) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => b₁ i j ≠ b₀ i j
        | _, _ => False
      symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
      loopless := ⟨fun u h ↦ by cases u <;> cases h⟩ }
  have hle : H ≤ bidGraph mid := fun u v hadj ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · cases hadj
    · exact (bidGraph_adj_inl_inr mid i j').mpr (hmid_pos hadj)
    · exact (bidGraph_adj_inr_inl mid j i').mpr (hmid_pos hadj)
    · cases hadj
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi₀
  have hdeg : ∀ ⦃x y : B ⊕ G⦄, H.Adj x y → ∃ z, z ≠ y ∧ H.Adj x z := fun x y hadj ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · cases hadj
    · have hsum : ∑ l : G, (b₁ i l - b₀ i l) = 0 := by
        rw [Finset.sum_sub_distrib, (hb₁_bid i).2, (hb₀_bid i).2, sub_self]
      obtain ⟨l, hlj, hdiff⟩ := exists_ne_of_sum_eq_zero hsum (sub_ne_zero.mpr hadj)
      exact ⟨Sum.inr l, fun h ↦ hlj (Sum.inr.inj h), sub_ne_zero.mp hdiff⟩
    · have hsum : ∑ k : B, (b₁ k j - b₀ k j) = 0 := by
        rw [Finset.sum_sub_distrib, ← marketPrice_apply, ← marketPrice_apply, hp_eq, sub_self]
      obtain ⟨k, hki, hdiff⟩ := exists_ne_of_sum_eq_zero hsum (sub_ne_zero.mpr hadj)
      exact ⟨Sum.inl k, fun h ↦ hki (Sum.inl.inj h), sub_ne_zero.mp hdiff⟩
    · cases hadj
  exact not_isAcyclic_of_adj_of_forall_exists_ne_adj (u₀ := Sum.inl i₀) (v₀ := Sum.inr j₀) hj₀
    hdeg (fun _ c hc ↦ bidGraph_isAcyclic_of_isGeneric hGen hmid_ME (c.mapLe hle)
      (hc.map Function.injective_id))

/-- Canonical unique market equilibrium bid profile $b^*$ of a generic linear Fisher market. -/
noncomputable def uniqueEquilibriumBid (M : LinearFisherMarket B G) (hGen : IsGeneric M) :
    B → G → ℝ := (existsUnique_isMarketEquilibriumBid_of_isGeneric hGen).choose

theorem uniqueEquilibriumBid_def (M : LinearFisherMarket B G) (hGen : IsGeneric M) :
    uniqueEquilibriumBid M hGen =
      (existsUnique_isMarketEquilibriumBid_of_isGeneric hGen).choose := by rfl

/-- `uniqueEquilibriumBid M hGen` is a market equilibrium bid profile. -/
theorem uniqueEquilibriumBid_isMarketEquilibriumBid {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) : IsMarketEquilibriumBid M (uniqueEquilibriumBid M hGen) :=
  (existsUnique_isMarketEquilibriumBid_of_isGeneric hGen).choose_spec.1

/-- Characterization of the unique market equilibrium bid profile in a generic market. -/
theorem eq_uniqueEquilibriumBid_iff {M : LinearFisherMarket B G} (hGen : IsGeneric M)
    {b : B → G → ℝ} : IsMarketEquilibriumBid M b ↔ b = uniqueEquilibriumBid M hGen :=
  ⟨(existsUnique_isMarketEquilibriumBid_of_isGeneric hGen).choose_spec.2 b,
    fun h ↦ h ▸ uniqueEquilibriumBid_isMarketEquilibriumBid hGen⟩

/-- In a generic market, the set of market equilibrium bid profiles is the singleton `{b*}`. -/
theorem setOf_isMarketEquilibriumBid_eq_singleton {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) : {b | IsMarketEquilibriumBid M b} = {uniqueEquilibriumBid M hGen} :=
  Set.ext fun _ ↦ eq_uniqueEquilibriumBid_iff hGen

/-- Trajectory convergence to `uniqueEquilibriumBid` when `infDist` to equilibria tends to `0`. -/
theorem tendsto_uniqueEquilibriumBid_of_tendsto_infDist {ι : Type*} {l : Filter ι}
    {M : LinearFisherMarket B G} (hGen : IsGeneric M) {b : ι → B → G → ℝ}
    (hd : Filter.Tendsto
      (fun t ↦ Metric.infDist (b t) {b_star | IsMarketEquilibriumBid M b_star}) l (nhds 0)) :
    Filter.Tendsto b l (nhds (uniqueEquilibriumBid M hGen)) := by
  rw [setOf_isMarketEquilibriumBid_eq_singleton hGen] at hd
  simp only [Metric.infDist_singleton] at hd; exact tendsto_iff_dist_tendsto_zero.mpr hd

end GenericUniqueness

/-! ### 4. Correlated Equilibria and No-Swap Regret Convergence -/

section CorrelatedAndNoSwapRegret

variable {B G : Type*} [Fintype B] [Fintype G]

private noncomputable def pricePot (u : ℝ) : ℝ := u + Real.negMulLog u

@[simp] private lemma pricePot_zero : pricePot 0 = 0 := by simp [pricePot]

/-- Sum of unilateral dyadic directional potential difference quotients toward `b_star`. -/
noncomputable def directionalPotentialSum (M : LinearFisherMarket B G) [DecidableEq B]
    (b_star : B → G → ℝ) (k : ℕ) (b : B → G → ℝ) : ℝ :=
  ∑ i : B, (potentialPhi M
      (Function.update b i ((1 - (2⁻¹ : ℝ) ^ k) • b i + ((2⁻¹ : ℝ) ^ k) • b_star i)) -
    potentialPhi M b) / ((2⁻¹ : ℝ) ^ k)

theorem directionalPotentialSum_def (M : LinearFisherMarket B G) [DecidableEq B]
    (b_star : B → G → ℝ) (k : ℕ) (b : B → G → ℝ) :
    directionalPotentialSum M b_star k b = ∑ i : B, (potentialPhi M
        (Function.update b i ((1 - (2⁻¹ : ℝ) ^ k) • b i + ((2⁻¹ : ℝ) ^ k) • b_star i)) -
      potentialPhi M b) / ((2⁻¹ : ℝ) ^ k) := by rfl

omit [Fintype B] [Fintype G] in
private lemma continuous_update_affine [DecidableEq B] (b_star : B → G → ℝ) (lam : ℝ) (i : B) :
    Continuous fun b : B → G → ℝ ↦ Function.update b i ((1 - lam) • b i + lam • b_star i) := by
  refine continuous_pi fun i' ↦ ?_; simp_rw [Function.update_apply]; split_ifs <;> fun_prop

private lemma continuous_directionalPotentialSum (M : LinearFisherMarket B G) [DecidableEq B]
    (b_star : B → G → ℝ) (k : ℕ) : Continuous (directionalPotentialSum M b_star k) := by
  rw [funext (directionalPotentialSum_def M b_star k)]
  have hterm : ∀ i : B, Continuous fun b : B → G → ℝ ↦ (potentialPhi M
        (Function.update b i ((1 - (2⁻¹ : ℝ) ^ k) • b i + ((2⁻¹ : ℝ) ^ k) • b_star i)) -
      potentialPhi M b) / ((2⁻¹ : ℝ) ^ k) := fun i ↦
    (((continuous_potentialPhi M).comp (continuous_update_affine b_star ((2⁻¹ : ℝ) ^ k) i)).sub
      (continuous_potentialPhi M)).div_const _
  fun_prop

private lemma concave_div_sub_le {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {f : E → ℝ} (hf : ConcaveOn ℝ s f) {x z : E} (hx : x ∈ s) (hz : z ∈ s) {μ lam : ℝ}
    (hμ : 0 < μ) (hμl : μ ≤ lam) (hl1 : lam ≤ 1) :
    (f ((1 - lam) • x + lam • z) - f x) / lam ≤ (f ((1 - μ) • x + μ • z) - f x) / μ := by
  have hl : 0 < lam := hμ.trans_le hμl
  have hxl := hf.1 hx hz (sub_nonneg.mpr hl1) hl.le (sub_add_cancel 1 lam)
  let t : ℝ := μ / lam; have htl : t * lam = μ := div_mul_cancel₀ μ hl.ne'
  have hcomb : (1 - t) • x + t • ((1 - lam) • x + lam • z) = (1 - μ) • x + μ • z := by
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, htl]; congr 2; linarith
  have hconc := hf.2 hx hxl (sub_nonneg.mpr ((div_le_one hl).mpr hμl))
    (div_nonneg hμ.le hl.le) (sub_add_cancel 1 t)
  rw [hcomb] at hconc; simp only [smul_eq_mul] at hconc
  have hmul : μ * (f ((1 - lam) • x + lam • z) - f x) ≤
      lam * (f ((1 - μ) • x + μ • z) - f x) := by
    conv_lhs => rw [← htl, mul_comm t lam, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hl.le
  exact (div_le_div_iff₀ hl hμ).mpr (by linarith)

/-- Monotonicity of `directionalPotentialSum` in `k` on `effectiveBidProfileSet M`. -/
theorem directionalPotentialSum_mono {M : LinearFisherMarket B G} [DecidableEq B]
    {b_star b : B → G → ℝ} (hb_star : b_star ∈ effectiveBidProfileSet M)
    (hb : b ∈ effectiveBidProfileSet M) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    directionalPotentialSum M b_star k₁ b ≤ directionalPotentialSum M b_star k₂ b := by
  rw [directionalPotentialSum_def, directionalPotentialSum_def]
  have hb_nn := fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb i)).1 j
  have hbs_nn := fun i j ↦
    (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb_star i)).1 j
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hz_nn : ∀ i' j, 0 ≤ Function.update b i (b_star i) i' j := fun i' j ↦ by
    rw [Function.update_apply]; split_ifs
    · exact hbs_nn i j
    · exact hb_nn i' j
  have hupd_eq : ∀ c : ℝ, Function.update b i ((1 - c) • b i + c • b_star i) =
      (1 - c) • b + c • Function.update b i (b_star i) := fun c ↦ by
    ext i' j; rw [Function.update_apply]; split_ifs with h
    · subst h; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne h]; ring
  rw [hupd_eq ((2⁻¹ : ℝ) ^ k₁), hupd_eq ((2⁻¹ : ℝ) ^ k₂)]
  exact concave_div_sub_le (concaveOn_potentialPhi_nonneg M) hb_nn hz_nn
    (pow_pos (by norm_num) k₂) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
    (pow_le_one₀ (by norm_num) (by norm_num))

private lemma directionalPotentialSum_sub_potentialPhi_diff (M : LinearFisherMarket B G)
    [DecidableEq B] (b_star b : B → G → ℝ) (k : ℕ) :
    directionalPotentialSum M b_star k b - (potentialPhi M b_star - potentialPhi M b) =
      ∑ j : G, ((∑ i : B, (pricePot (marketPrice b j + ((2⁻¹ : ℝ) ^ k) * (b_star i j - b i j)) -
            pricePot (marketPrice b j)) / ((2⁻¹ : ℝ) ^ k)) -
        (pricePot (marketPrice b_star j) - pricePot (marketPrice b j))) := by
  set c : ℝ := (2⁻¹ : ℝ) ^ k; have hc : c ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k).ne'
  have hsplit : ∀ x₁ y₁ x₂ y₂ : ℝ, ((x₁ + y₁) - (x₂ + y₂)) / c =
      (x₁ - x₂) / c + (y₁ - y₂) / c := fun _ _ _ _ ↦ by ring
  have hterm : ∀ i : B, (potentialPhi M
        (Function.update b i ((1 - c) • b i + c • b_star i)) - potentialPhi M b) / c =
      (∑ j : G, (b_star i j - b i j) * Real.log (M.val i j)) +
        ∑ j : G, (pricePot (marketPrice b j + c * (b_star i j - b i j)) -
          pricePot (marketPrice b j)) / c := fun i ↦ by
    rw [← associatedUtility_update_sub, associatedUtility_def, associatedUtility_def,
      Function.update_self]
    have hp : ∀ j, marketPrice (Function.update b i ((1 - c) • b i + c • b_star i)) j =
        marketPrice b j + c * (b_star i j - b i j) := fun j ↦ by
      rw [marketPrice_update, ← prePrice_add_bid i b j]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hp, show ∀ u, u + Real.negMulLog u = pricePot u from fun _ ↦ rfl]
    have hval : (∑ j, (((1 - c) • b i + c • b_star i) j * Real.log (M.val i j)) -
        ∑ j, b i j * Real.log (M.val i j)) =
        c * ∑ j, (b_star i j - b i j) * Real.log (M.val i j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, hval, mul_div_cancel_left₀ _ hc, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [directionalPotentialSum_def]
  simp_rw [show (2⁻¹ : ℝ) ^ k = c from rfl, hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ (pricePot (marketPrice b j + c * (b_star i j - b i j)) -
      pricePot (marketPrice b j)) / c)]
  have hlin : (∑ i : B, ∑ j : G, (b_star i j - b i j) * Real.log (M.val i j)) =
      (∑ i : B, ∑ j : G, b_star i j * Real.log (M.val i j)) -
        ∑ i : B, ∑ j : G, b i j * Real.log (M.val i j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, potentialPhi_def, potentialPhi_def]
  simp_rw [show ∀ u, u + Real.negMulLog u = pricePot u from fun _ ↦ rfl, Finset.sum_sub_distrib]
  ring

omit [Fintype B] [Fintype G] in
private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (L a))) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) Filter.atTop (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]; exact (hf a₀ (Finset.mem_insert_self a₀ s)).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

omit [Fintype G] in
private lemma eventually_good_quotient_gt {b_star b : B → G → ℝ} (hb_nn : ∀ i j, 0 ≤ b i j)
    (hbs_nn : ∀ i j, 0 ≤ b_star i j) {j : G} (hp_star : 0 < marketPrice b_star j)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in Filter.atTop,
      pricePot (marketPrice b_star j) - pricePot (marketPrice b j) - ε <
        ∑ i : B, (pricePot (marketPrice b j + ((2⁻¹ : ℝ) ^ k) * (b_star i j - b i j)) -
          pricePot (marketPrice b j)) / ((2⁻¹ : ℝ) ^ k) := by
  have hp_nn : 0 ≤ marketPrice b j := by
    rw [marketPrice_apply]; exact Finset.sum_nonneg fun i _ ↦ hb_nn i j
  rcases eq_or_lt_of_le hp_nn with hp0_symm | hp_pos
  · have hp0 : marketPrice b j = 0 := hp0_symm.symm
    have hbi0 : ∀ i, b i j = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hb_nn i' j).mp
        ((marketPrice_apply b j).symm.trans hp0) i (Finset.mem_univ i)
    have hident : ∀ k : ℕ, ∑ i : B,
        (pricePot (marketPrice b j + ((2⁻¹ : ℝ) ^ k) * (b_star i j - b i j)) -
          pricePot (marketPrice b j)) / ((2⁻¹ : ℝ) ^ k) =
        (∑ i : B, pricePot (b_star i j)) + (k : ℝ) * (marketPrice b_star j * Real.log 2) := by
      intro k; set c : ℝ := (2⁻¹ : ℝ) ^ k; have hc_pos : 0 < c := pow_pos (by norm_num) k
      have hlog_c : Real.log c = -(k : ℝ) * Real.log 2 := by
        simp only [c, Real.log_pow, Real.log_inv]; ring
      have hterm : ∀ i : B, (pricePot (marketPrice b j + c * (b_star i j - b i j)) -
            pricePot (marketPrice b j)) / c =
          pricePot (b_star i j) + b_star i j * ((k : ℝ) * Real.log 2) := fun i ↦ by
        rw [hp0, hbi0 i, pricePot_zero, sub_zero, zero_add, sub_zero]
        rcases eq_or_lt_of_le (hbs_nn i j) with hs0 | hs_pos
        · simp [← hs0]
        · simp only [pricePot, Real.negMulLog_def]
          rw [Real.log_mul hc_pos.ne' hs_pos.ne', hlog_c]; field_simp [hc_pos.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← marketPrice_apply]; ring
    have hslope_pos := mul_pos hp_star (Real.log_pos one_lt_two)
    obtain ⟨K, hK⟩ := exists_nat_gt ((pricePot (marketPrice b_star j) -
      ∑ i : B, pricePot (b_star i j)) / (marketPrice b_star j * Real.log 2))
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [hident k, hp0, pricePot_zero, sub_zero]
    linarith [(div_lt_iff₀ hslope_pos).mp hK,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hslope_pos.le]
  · have hg_deriv : HasDerivAt pricePot (-Real.log (marketPrice b j)) (marketPrice b j) := by
      have hd := (hasDerivAt_id (marketPrice b j)).add (Real.hasDerivAt_negMulLog hp_pos.ne')
      exact (by ring : 1 + (-Real.log (marketPrice b j) - 1) = -Real.log (marketPrice b j)) ▸ hd
    have hc_tend : Filter.Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall fun k ↦ (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k).ne')
    have hterm_tend : ∀ i : B, Filter.Tendsto
        (fun k : ℕ ↦ (pricePot (marketPrice b j + ((2⁻¹ : ℝ) ^ k) * (b_star i j - b i j)) -
          pricePot (marketPrice b j)) / ((2⁻¹ : ℝ) ^ k))
        Filter.atTop (nhds ((-Real.log (marketPrice b j)) * (b_star i j - b i j))) := fun i ↦ by
      let d : ℝ := b_star i j - b i j
      have hinner : HasDerivAt (fun t : ℝ ↦ marketPrice b j + t * d) (0 + 1 * d) 0 :=
        (hasDerivAt_const (0 : ℝ) (marketPrice b j)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const d)
      rw [zero_add, one_mul] at hinner
      have hg_at : HasDerivAt pricePot (-Real.log (marketPrice b j))
          (marketPrice b j + (0 : ℝ) * d) := by simpa using hg_deriv
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp (hg_at.comp (0 : ℝ) hinner)).comp
        hc_tend).congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul, d]
    have hsum_tend := tendsto_finset_sum_real Finset.univ _ _ fun i _ ↦ hterm_tend i
    have hbreg := sq_div_two_max_le_negMulLog_bregman hp_star.le hp_pos
    have hsq_nn : 0 ≤ (marketPrice b j - marketPrice b_star j) ^ 2 /
        (2 * max (marketPrice b_star j) (marketPrice b j)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_max_of_le_right hp_pos.le))
    have hlim_eq : ∑ i : B, (-Real.log (marketPrice b j)) * (b_star i j - b i j) =
        (-Real.log (marketPrice b j)) * (marketPrice b_star j - marketPrice b j) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← marketPrice_apply, ← marketPrice_apply]
    exact (tendsto_order.mp hsum_tend).1 _ (by rw [hlim_eq, pricePot, pricePot]; linarith)

/-- Uniform directional-concavity bound on `effectiveBidProfileSet M`. -/
theorem exists_nat_potentialPhiMax_sub_le_directionalPotentialSum
    {M : LinearFisherMarket B G} [DecidableEq B] {b_star : B → G → ℝ}
    (hME : IsMarketEquilibriumBid M b_star) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ b ∈ effectiveBidProfileSet M,
      potentialPhiMax M - potentialPhi M b - δ ≤ directionalPotentialSum M b_star k b := by
  obtain ⟨hb_star_eff, hp_star⟩ := hME.mem_effectiveBidProfileSet
  have hphi_star := (potentialPhi_eq_potentialPhiMax_iff_isMarketEquilibriumBid M
    hb_star_eff).mpr hME
  have hbs_nn := fun i j ↦
    (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb_star_eff i)).1 j
  let U : ℕ → Set (B → G → ℝ) := fun k ↦
    {b | potentialPhiMax M - potentialPhi M b - δ < directionalPotentialSum M b_star k b}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_lt ((continuous_const.sub (continuous_potentialPhi M)).sub continuous_const)
      (continuous_directionalPotentialSum M b_star k)
  have hCover : effectiveBidProfileSet M ⊆ ⋃ k : ℕ, U k := fun b hb ↦ by
    have hb_nn := fun i j ↦
      (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb i)).1 j
    let ε : ℝ := δ / ((Fintype.card G : ℝ) + 1)
    have hdenom_pos : (0 : ℝ) < (Fintype.card G : ℝ) + 1 := by positivity
    obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr fun j ↦
      eventually_good_quotient_gt hb_nn hbs_nn (hp_star j) (div_pos hδ hdenom_pos)).exists
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change potentialPhiMax M - potentialPhi M b - δ < directionalPotentialSum M b_star k b
    have hsum_le : ∑ _j : G, (-ε) ≤
        directionalPotentialSum M b_star k b - (potentialPhi M b_star - potentialPhi M b) := by
      rw [directionalPotentialSum_sub_potentialPhi_diff]
      exact Finset.sum_le_sum fun j _ ↦ by linarith [hk j]
    have hcard_eps : (Fintype.card G : ℝ) * ε < δ := by
      dsimp [ε]; rw [← mul_div_assoc, div_lt_iff₀ hdenom_pos]; linarith
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, hphi_star] at hsum_le
    linarith
  obtain ⟨t, ht⟩ := (isCompact_effectiveBidProfileSet M).elim_finite_subcover U hU_open hCover
  refine ⟨t.sup id, fun b hb ↦ ?_⟩; obtain ⟨k, hk_mem, hbk⟩ := Set.mem_iUnion₂.mp (ht hb)
  have hmono := directionalPotentialSum_mono hb_star_eff hb (Finset.le_sup (f := id) hk_mem)
  dsimp only [id] at hmono
  change potentialPhiMax M - potentialPhi M b - δ < directionalPotentialSum M b_star k b at hbk
  linarith

/-- Correlated equilibrium of the associated game $\tilde{G}$ on `effectiveBidProfileSet M`. -/
def IsAssocCorrelatedEquilibrium (M : LinearFisherMarket B G) [DecidableEq B]
    (μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M)) : Prop :=
  ∀ (i : B) (φ : effectiveBidSet M i → effectiveBidSet M i), Measurable φ →
    ∫ b : effectiveBidProfileSet M, associatedUtility M
        (Function.update b.1 i (φ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1) i
        ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M)) ≤
      ∫ b : effectiveBidProfileSet M, associatedUtility M b.1 i
        ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M))

theorem isAssocCorrelatedEquilibrium_def (M : LinearFisherMarket B G) [DecidableEq B]
    (μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M)) :
    IsAssocCorrelatedEquilibrium M μ =
      (∀ (i : B) (φ : effectiveBidSet M i → effectiveBidSet M i), Measurable φ →
        ∫ b : effectiveBidProfileSet M, associatedUtility M
            (Function.update b.1 i (φ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1) i
            ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M)) ≤
          ∫ b : effectiveBidProfileSet M, associatedUtility M b.1 i
            ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M))) := by rfl

@[grind =]
theorem isAssocCorrelatedEquilibrium_iff {M : LinearFisherMarket B G} [DecidableEq B]
    {μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M)} :
    IsAssocCorrelatedEquilibrium M μ ↔
      ∀ (i : B) (φ : effectiveBidSet M i → effectiveBidSet M i), Measurable φ →
        ∫ b : effectiveBidProfileSet M, associatedUtility M
            (Function.update b.1 i (φ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1) i
            ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M)) ≤
          ∫ b : effectiveBidProfileSet M, associatedUtility M b.1 i
            ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M)) := by
  rw [isAssocCorrelatedEquilibrium_def]

private lemma integrable_of_continuous_effectiveBidProfileSet {M : LinearFisherMarket B G}
    (μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M))
    {f : effectiveBidProfileSet M → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f (μ : MeasureTheory.Measure (effectiveBidProfileSet M)) := by
  have : CompactSpace (effectiveBidProfileSet M) :=
    isCompact_iff_compactSpace.mp (isCompact_effectiveBidProfileSet M)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integrable_and_integral_finset_sum_prob {α : Type*} {M : LinearFisherMarket B G}
    (μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M)) (s : Finset α)
    (f : α → effectiveBidProfileSet M → ℝ) (hf : ∀ a ∈ s,
      MeasureTheory.Integrable (f a) (μ : MeasureTheory.Measure (effectiveBidProfileSet M))) :
    MeasureTheory.Integrable (fun x ↦ ∑ a ∈ s, f a x)
        (μ : MeasureTheory.Measure (effectiveBidProfileSet M)) ∧
      (∫ x, (∑ a ∈ s, f a x) ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M))) =
        ∑ a ∈ s, ∫ x, f a x ∂(μ : MeasureTheory.Measure (effectiveBidProfileSet M)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s ha₀ ih =>
    have hf₀ := hf a₀ (Finset.mem_insert_self a₀ s)
    obtain ⟨hfs, hsum⟩ := ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    simp_rw [Finset.sum_insert ha₀]
    exact ⟨hf₀.add hfs, by rw [MeasureTheory.integral_add hf₀ hfs, hsum]⟩

/-- Neyman's correlated-equilibrium theorem: every correlated equilibrium `μ` of $\tilde{G}$
concentrates full probability `1` on market equilibrium bid profiles. -/
theorem measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibrium
    {M : LinearFisherMarket B G} [DecidableEq B]
    {μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M)}
    (hCE : IsAssocCorrelatedEquilibrium M μ) :
    (μ : MeasureTheory.Measure (effectiveBidProfileSet M))
      {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} = 1 := by
  rw [isAssocCorrelatedEquilibrium_iff] at hCE
  obtain ⟨b_star, hME⟩ := exists_isMarketEquilibriumBid M
  obtain ⟨hb_star_eff, _⟩ := hME.mem_effectiveBidProfileSet
  let ν : MeasureTheory.Measure (effectiveBidProfileSet M) := μ
  let gap : effectiveBidProfileSet M → ℝ := fun b ↦ potentialPhiMax M - potentialPhi M b.1
  have hgap_cont : Continuous gap :=
    continuous_const.sub ((continuous_potentialPhi M).comp continuous_subtype_val)
  have hgap_int := integrable_of_continuous_effectiveBidProfileSet μ hgap_cont
  have hgap_nn : 0 ≤ gap := fun b ↦ sub_nonneg.mpr (potentialPhi_le_potentialPhiMax M b.2)
  have hint_le_zero : (∫ b, gap b ∂ν) ≤ 0 := by
    by_contra hpos_not; have hpos : 0 < ∫ b, gap b ∂ν := not_le.mp hpos_not
    let δ : ℝ := (∫ b, gap b ∂ν) / 2
    obtain ⟨k, hk⟩ := exists_nat_potentialPhiMax_sub_le_directionalPotentialSum hME (half_pos hpos)
    set lam : ℝ := (2⁻¹ : ℝ) ^ k; have hlam_pos : 0 < lam := pow_pos (by norm_num) k
    have hlam_le : lam ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let term : B → effectiveBidProfileSet M → ℝ := fun i b ↦
      (potentialPhi M (Function.update b.1 i ((1 - lam) • b.1 i + lam • b_star i)) -
        potentialPhi M b.1) / lam
    have hterm_cont : ∀ i : B, Continuous (term i) := fun i ↦
      (((continuous_potentialPhi M).comp
        ((continuous_update_affine b_star lam i).comp continuous_subtype_val)).sub
        ((continuous_potentialPhi M).comp continuous_subtype_val)).div_const lam
    have hterm_nonpos : ∀ i : B, (∫ b, term i b ∂ν) ≤ 0 := fun i ↦ by
      let φ : effectiveBidSet M i → effectiveBidSet M i := fun x ↦
        ⟨(1 - lam) • x.1 + lam • b_star i,
          convex_effectiveBidSet M i x.2 (mem_effectiveBidProfileSet_iff.mp hb_star_eff i)
            (sub_nonneg.mpr hlam_le) hlam_pos.le (sub_add_cancel 1 lam)⟩
      have hφ_cont : Continuous φ :=
        ((continuous_subtype_val.const_smul (1 - lam)).add continuous_const).subtype_mk _
      have hle := hCE i φ hφ_cont.measurable
      let u1 : effectiveBidProfileSet M → ℝ := fun b ↦ associatedUtility M
        (Function.update b.1 i (φ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1) i
      let u2 : effectiveBidProfileSet M → ℝ := fun b ↦ associatedUtility M b.1 i
      have h1_cont : Continuous u1 := (continuous_associatedUtility M i).comp
        ((continuous_update_affine b_star lam i).comp continuous_subtype_val)
      have h2_cont : Continuous u2 := (continuous_associatedUtility M i).comp continuous_subtype_val
      have hsub_le : (∫ b, (u1 b - u2 b) ∂ν) ≤ 0 := by
        rw [MeasureTheory.integral_sub (integrable_of_continuous_effectiveBidProfileSet μ h1_cont)
          (integrable_of_continuous_effectiveBidProfileSet μ h2_cont)]; linarith
      have heq_fn : term i = fun b ↦ (u1 b - u2 b) / lam := by
        ext b; dsimp [term, u1, u2, φ]; rw [associatedUtility_update_sub]
      rw [heq_fn, MeasureTheory.integral_div]
      exact div_nonpos_of_nonpos_of_nonneg hsub_le hlam_pos.le
    have hdir_nonpos : (∫ b, directionalPotentialSum M b_star k b.1 ∂ν) ≤ 0 := by
      have hdir_eq : (fun b : effectiveBidProfileSet M ↦ directionalPotentialSum M b_star k b.1) =
          fun b ↦ ∑ i : B, term i b := funext fun b ↦ directionalPotentialSum_def M b_star k b.1
      rw [hdir_eq, (integrable_and_integral_finset_sum_prob μ Finset.univ term
        (fun i _ ↦ integrable_of_continuous_effectiveBidProfileSet μ (hterm_cont i))).2]
      exact Finset.sum_nonpos fun i _ ↦ hterm_nonpos i
    have hdir_int := integrable_of_continuous_effectiveBidProfileSet μ
      ((continuous_directionalPotentialSum M b_star k).comp continuous_subtype_val)
    have hconst_int := integrable_of_continuous_effectiveBidProfileSet μ
      (continuous_const : Continuous fun _ : effectiveBidProfileSet M ↦ δ)
    have hmono : (∫ b, (gap b - δ) ∂ν) ≤ ∫ b, directionalPotentialSum M b_star k b.1 ∂ν :=
      MeasureTheory.integral_mono (hgap_int.sub hconst_int) hdir_int (fun b ↦ hk b.1 b.2)
    rw [MeasureTheory.integral_sub hgap_int hconst_int, MeasureTheory.integral_const,
      MeasureTheory.ProbabilityMeasure.measureReal_eq_coe_coeFn,
      MeasureTheory.ProbabilityMeasure.coeFn_univ, NNReal.coe_one, smul_eq_mul, one_mul] at hmono
    dsimp [δ] at hmono; linarith [hmono, hdir_nonpos]
  have hint_zero := le_antisymm hint_le_zero (MeasureTheory.integral_nonneg hgap_nn)
  have hae_zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg hgap_nn hgap_int).mp hint_zero
  have hset_eq : {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} =
      {b : effectiveBidProfileSet M | gap b = 0} := by
    ext b; simp only [Set.mem_ofPred_eq, gap, sub_eq_zero, eq_comm (a := potentialPhiMax M),
      potentialPhi_eq_potentialPhiMax_iff_isMarketEquilibriumBid M b.2]
  have hmeas_set : MeasurableSet {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} :=
    hset_eq ▸ (isClosed_eq hgap_cont continuous_const).measurableSet
  exact (MeasureTheory.prob_compl_eq_zero_iff hmeas_set).mp
    (hset_eq ▸ MeasureTheory.ae_iff.mp hae_zero)

/-- The Dirac probability measure at any market equilibrium is a correlated equilibrium. -/
theorem isAssocCorrelatedEquilibrium_dirac {M : LinearFisherMarket B G} [DecidableEq B]
    {b_star : B → G → ℝ} (hME : IsMarketEquilibriumBid M b_star) :
    IsAssocCorrelatedEquilibrium M (MeasureTheory.Measure.dirac
      (⟨b_star, hME.mem_effectiveBidProfileSet.1⟩ :
        effectiveBidProfileSet M)).toProbabilityMeasure := by
  rw [isAssocCorrelatedEquilibrium_iff]; intro i φ _
  rw [MeasureTheory.Measure.coe_toProbabilityMeasure, MeasureTheory.integral_dirac,
    MeasureTheory.integral_dirac]
  exact ((isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid M).mpr hME).2 i _
    (φ ⟨b_star i, mem_effectiveBidProfileSet_iff.mp hME.mem_effectiveBidProfileSet.1 i⟩).2

/-- In any generic linear Fisher market, the Dirac probability measure concentrated on
`uniqueEquilibriumBid M hGen` is the unique correlated equilibrium of the associated game. -/
theorem existsUnique_isAssocCorrelatedEquilibrium_of_isGeneric {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) :
    ∃! μ : MeasureTheory.ProbabilityMeasure (effectiveBidProfileSet M),
      IsAssocCorrelatedEquilibrium M μ := by
  have hME := uniqueEquilibriumBid_isMarketEquilibriumBid hGen
  let x_star : effectiveBidProfileSet M :=
    ⟨uniqueEquilibriumBid M hGen, hME.mem_effectiveBidProfileSet.1⟩
  let δ_star := (MeasureTheory.Measure.dirac x_star).toProbabilityMeasure
  refine ⟨δ_star, isAssocCorrelatedEquilibrium_dirac hME, fun μ hCE ↦ ?_⟩
  have hprob1 := measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibrium hCE
  have hset_singleton :
      {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} = {x_star} := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_uniqueEquilibriumBid_iff hGen,
      Subtype.ext_iff, x_star]
  rw [hset_singleton] at hprob1
  have hcompl0 : (μ : MeasureTheory.Measure (effectiveBidProfileSet M)) {x_star}ᶜ = 0 :=
    (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_singleton x_star)).mpr hprob1
  refine MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq μ δ_star fun s hs ↦ ?_
  rw [MeasureTheory.Measure.coe_toProbabilityMeasure, MeasureTheory.Measure.dirac_apply' x_star hs]
  by_cases hxs : x_star ∈ s
  · rw [Set.indicator_of_mem hxs, Pi.one_apply]
    exact le_antisymm MeasureTheory.prob_le_one
      (hprob1 ▸ MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hxs))
  · rw [Set.indicator_of_notMem hxs]
    exact nonpos_iff_eq_zero.mp (hcompl0 ▸ MeasureTheory.measure_mono
      fun y hy hys ↦ hxs (Set.mem_singleton_iff.mp hys ▸ hy))

/-- Continuous-swap no-swap regret property for a sequence of effective bid profiles. -/
def HasNoSwapRegret (M : LinearFisherMarket B G) [DecidableEq B] (b : ℕ → B → G → ℝ) : Prop :=
  (∀ t, b t ∈ effectiveBidProfileSet M) ∧ ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)),
    ContinuousOn φ (effectiveBidSet M i) →
    Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) → ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop,
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
        (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
          associatedUtility M (b t) i)) ≤ ε

theorem hasNoSwapRegret_def (M : LinearFisherMarket B G) [DecidableEq B] (b : ℕ → B → G → ℝ) :
    HasNoSwapRegret M b = ((∀ t, b t ∈ effectiveBidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)), ContinuousOn φ (effectiveBidSet M i) →
        Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) →
        ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop, (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
            associatedUtility M (b t) i)) ≤ ε) := by rfl

@[grind =]
theorem hasNoSwapRegret_iff {M : LinearFisherMarket B G} [DecidableEq B] {b : ℕ → B → G → ℝ} :
    HasNoSwapRegret M b ↔ (∀ t, b t ∈ effectiveBidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)), ContinuousOn φ (effectiveBidSet M i) →
        Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) →
        ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop, (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
            associatedUtility M (b t) i)) ≤ ε := by rw [hasNoSwapRegret_def]

/-- Unrestricted no-swap regret quantifying over all swap maps preserving `effectiveBidSet M i`. -/
def HasFullNoSwapRegret (M : LinearFisherMarket B G) [DecidableEq B] (b : ℕ → B → G → ℝ) : Prop :=
  (∀ t, b t ∈ effectiveBidProfileSet M) ∧ ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)),
    Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) → ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop,
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
        (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
          associatedUtility M (b t) i)) ≤ ε

theorem hasFullNoSwapRegret_def (M : LinearFisherMarket B G) [DecidableEq B] (b : ℕ → B → G → ℝ) :
    HasFullNoSwapRegret M b = ((∀ t, b t ∈ effectiveBidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)),
        Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) →
        ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop, (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
            associatedUtility M (b t) i)) ≤ ε) := by rfl

@[grind =]
theorem hasFullNoSwapRegret_iff {M : LinearFisherMarket B G} [DecidableEq B] {b : ℕ → B → G → ℝ} :
    HasFullNoSwapRegret M b ↔ (∀ t, b t ∈ effectiveBidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)),
        Set.MapsTo φ (effectiveBidSet M i) (effectiveBidSet M i) →
        ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop, (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
            associatedUtility M (b t) i)) ≤ ε := by rw [hasFullNoSwapRegret_def]

/-- Unrestricted no-swap regret implies `HasNoSwapRegret`. -/
theorem HasFullNoSwapRegret.hasNoSwapRegret {M : LinearFisherMarket B G} [DecidableEq B]
    {b : ℕ → B → G → ℝ} (h : HasFullNoSwapRegret M b) : HasNoSwapRegret M b := by
  rw [hasFullNoSwapRegret_iff] at h
  exact hasNoSwapRegret_iff.mpr ⟨h.1, fun i φ _ hmaps ↦ h.2 i φ hmaps⟩

/-- Under `HasNoSwapRegret`, `T⁻¹ * ∑_{t < T} Φ(b^t)` converges to `potentialPhiMax M`. -/
theorem tendsto_avg_potentialPhi_of_hasNoSwapRegret {M : LinearFisherMarket B G} [DecidableEq B]
    {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegret M b) :
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, potentialPhi M (b t))
      Filter.atTop (nhds (potentialPhiMax M)) := by
  obtain ⟨hb_mem, hreg⟩ := hasNoSwapRegret_iff.mp hNSR
  obtain ⟨b_star, hME⟩ := exists_isMarketEquilibriumBid M
  obtain ⟨hb_star_eff, _⟩ := hME.mem_effectiveBidProfileSet
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_potentialPhiMax_sub_le_directionalPotentialSum hME (half_pos hε)
  set lam : ℝ := (2⁻¹ : ℝ) ^ k; have hlam_pos : 0 < lam := pow_pos (by norm_num) k
  have hlam_le : lam ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let denom : ℝ := (Fintype.card B : ℝ) + 1; have hdenom_pos : 0 < denom := by positivity
  let η : ℝ := lam * (ε / 2) / denom
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun i ↦
    hreg i (fun x ↦ (1 - lam) • x + lam • b_star i)
      (((continuous_id.const_smul (1 - lam)).add continuous_const).continuousOn)
      (fun x hx ↦ convex_effectiveBidSet M i hx (mem_effectiveBidProfileSet_iff.mp hb_star_eff i)
        (sub_nonneg.mpr hlam_le) hlam_pos.le (sub_add_cancel 1 lam))
      η (div_pos (mul_pos hlam_pos (half_pos hε)) hdenom_pos))
  refine ⟨max N₀ 1, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans (le_max_right N₀ 1) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupper : (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, potentialPhi M (b t)) ≤
      potentialPhiMax M := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      potentialPhi_le_potentialPhiMax M (hb_mem t)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hT_pos.ne'])
  have hdir_le : (1 / (T : ℝ)) *
      (∑ t ∈ Finset.range T, directionalPotentialSum M b_star k (b t)) < ε / 2 := by
    have hi_le : ∀ i : B, (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
        (potentialPhi M (Function.update (b t) i ((1 - lam) • b t i + lam • b_star i)) -
          potentialPhi M (b t)) / lam) ≤ η / lam := fun i ↦ by
      have hreg_i := hN₀ T (le_trans (le_max_left N₀ 1) hT) i
      simp_rw [associatedUtility_update_sub] at hreg_i; rw [← Finset.sum_div, ← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hlam_pos).mpr hreg_i
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_le i
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl
      (fun t _ ↦ (directionalPotentialSum_def M b_star k (b t)).symm),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_i
    have hη_div : (Fintype.card B : ℝ) * (η / lam) < ε / 2 := by
      dsimp [η, denom]
      have h1 : (Fintype.card B : ℝ) * (lam * (ε / 2) / ((Fintype.card B : ℝ) + 1) / lam) =
          (Fintype.card B : ℝ) * (ε / 2) / ((Fintype.card B : ℝ) + 1) := by
        field_simp [hlam_pos.ne', hdenom_pos.ne']
      rw [h1, div_lt_iff₀ hdenom_pos]; linarith
    exact hsum_i.trans_lt hη_div
  have hlower := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hk (b t) (hb_mem t))
    (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  have havg_eq : (1 / (T : ℝ)) *
      (∑ t ∈ Finset.range T, (potentialPhiMax M - potentialPhi M (b t) - ε / 2)) =
      potentialPhiMax M - (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, potentialPhi M (b t)) -
        ε / 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  rw [havg_eq] at hlower; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma exists_pos_dist_lt_of_potentialPhi_gap {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ b ∈ effectiveBidProfileSet M, potentialPhiMax M - potentialPhi M b < η →
      dist b (uniqueEquilibriumBid M hGen) < ε := by
  let b_star := uniqueEquilibriumBid M hGen
  let K : Set (B → G → ℝ) := effectiveBidProfileSet M \ Metric.ball b_star ε
  have hK_comp : IsCompact K := (isCompact_effectiveBidProfileSet M).diff Metric.isOpen_ball
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun b hb _ ↦ ?_⟩
    by_contra hnot; have hmem : b ∈ K := ⟨hb, fun hball ↦ hnot (Metric.mem_ball.mp hball)⟩
    rw [hK_empty] at hmem; exact hmem
  · obtain ⟨x₀, hx₀_K, hx₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
      (continuous_potentialPhi M).continuousOn
    have hx₀_ne : x₀ ≠ b_star := fun heq ↦ hx₀_K.2 (Metric.mem_ball.mpr (by simpa [heq] using hε))
    have hlt := potentialPhi_lt_potentialPhiMax_of_not_isMarketEquilibriumBid M hx₀_K.1
      (fun hME ↦ hx₀_ne ((eq_uniqueEquilibriumBid_iff hGen).mp hME))
    refine ⟨potentialPhiMax M - potentialPhi M x₀, sub_pos.mpr hlt, fun b hb hgap ↦ ?_⟩
    by_contra hdist
    linarith [isMaxOn_iff.mp hx₀_max b ⟨hb, fun hball ↦ hdist (Metric.mem_ball.mp hball)⟩]

/-- Cesàro-averaged bid convergence under `HasNoSwapRegret` in a generic linear Fisher market. -/
theorem tendsto_cesaro_uniqueEquilibriumBid_of_hasNoSwapRegret {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegret M b) :
    Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, b t)
      Filter.atTop (nhds (uniqueEquilibriumBid M hGen)) := by
  have hb_mem := (hasNoSwapRegret_iff.mp hNSR).1
  have hphi_avg := tendsto_avg_potentialPhi_of_hasNoSwapRegret hNSR
  let barB : ℕ → B → G → ℝ := fun T ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, b t
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, hη_dist⟩ := exists_pos_dist_lt_of_potentialPhi_gap hGen hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hphi_avg) η hη_pos
  refine ⟨max N₀ 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right N₀ 1) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  have hconv := (convex_effectiveBidProfileSet M).sum_mem (t := Finset.range T)
    (w := fun _ ↦ (T : ℝ)⁻¹) (z := b) (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w
    (fun t _ ↦ hb_mem t)
  have hj := (concaveOn_potentialPhi_nonneg M).le_map_sum (t := Finset.range T)
    (w := fun _ ↦ (T : ℝ)⁻¹) (p := b) (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w
    (fun t _ i j ↦
      (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp (hb_mem t) i)).1 j)
  rw [← Finset.smul_sum] at hconv; rw [← Finset.smul_sum, ← Finset.smul_sum] at hj
  simp only [smul_eq_mul] at hj
  have havg_near := hN₀ T (le_trans (le_max_left N₀ 1) hT)
  rw [one_div, Real.dist_eq, abs_lt] at havg_near
  exact hη_dist (barB T) hconv (by linarith)

/-- Empirical concentration of no-swap regret dynamics in a generic linear Fisher market:
`(1 / T) * ∑_{t < T} dist(b^t, b^*)` converges to zero. -/
theorem tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegret {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegret M b) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) (uniqueEquilibriumBid M hGen))
      Filter.atTop (nhds 0) := by
  have hb_mem := (hasNoSwapRegret_iff.mp hNSR).1
  have hphi_avg := tendsto_avg_potentialPhi_of_hasNoSwapRegret hNSR
  let b_star := uniqueEquilibriumBid M hGen
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall b_star).mp
    (isCompact_effectiveBidProfileSet M).isBounded
  let D : ℝ := max R 0; have hD_nn : 0 ≤ D := le_max_right R 0
  have hdist_le_D : ∀ x ∈ effectiveBidProfileSet M, dist x b_star ≤ D := fun x hx ↦
    (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, hη_dist⟩ := exists_pos_dist_lt_of_potentialPhi_gap hGen (half_pos hε)
  let C : ℝ := (D + 1) / η; have hC_pos : 0 < C := div_pos (by linarith) hη_pos
  have henv : ∀ x ∈ effectiveBidProfileSet M,
      dist x b_star ≤ ε / 2 + C * (potentialPhiMax M - potentialPhi M x) := fun x hx ↦ by
    have hgap_nn := sub_nonneg.mpr (potentialPhi_le_potentialPhiMax M hx)
    by_cases hlt : potentialPhiMax M - potentialPhi M x < η
    · linarith [hη_dist x hx hlt, mul_nonneg hC_pos.le hgap_nn]
    · have h1 : D + 1 = C * η := (div_mul_cancel₀ _ hη_pos.ne').symm
      linarith [hdist_le_D x hx, mul_le_mul_of_nonneg_left (not_lt.mp hlt) hC_pos.le]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hphi_avg) ((ε / 2) / C)
    (div_pos (half_pos hε) hC_pos)
  refine ⟨max N₀ 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right N₀ 1) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) b_star :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ dist_nonneg)
  have hsum_env := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ henv (b t) (hb_mem t))
    (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  have hrhs_eq : (1 / (T : ℝ)) *
      (∑ t ∈ Finset.range T, (ε / 2 + C * (potentialPhiMax M - potentialPhi M (b t)))) =
      ε / 2 + C * (potentialPhiMax M -
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, potentialPhi M (b t)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hT_pos.ne']
  have hphi_near := hN₀ T (le_trans (le_max_left N₀ 1) hT); rw [Real.dist_eq, abs_lt] at hphi_near
  have hlt : potentialPhiMax M - (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, potentialPhi M (b t) <
      (ε / 2) / C := by linarith
  have hgap_lt := (mul_lt_mul_of_pos_left hlt hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]; linarith [hsum_env, hrhs_eq]

end CorrelatedAndNoSwapRegret

end Papers.arxiv_2307_04108
