module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10835.MultiFeederReconfiguration

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Concrete Distribution Network Reconfiguration Witnesses

This module constructs concrete intended-domain witnesses on 4-bus networks for Section 5.2 of
*Online Dynamic Submodular Optimization* (`arXiv:2306.10835v3` by Antoine Lesage-Landry and
Julien Pallage):

* **4-bus cyclic weakly-meshed distribution network (`fourBusNetworkGraph`)**:
  connected, cyclic 4-bus network with 5 switchable branches, together with a 2-round `OSGA`
  witness `exists_fourBus_networkReconf_osga_witness` exhibiting switching round-optimal spanning
  trees (`0 < pathVariation 2 Sstar`) and the Kruskal MST dynamic regret bound.
* **4-bus, 2-feeder disconnected physical network (`exists_multiFeeder_networkReconf_witness`)**:
  witness for Algorithm 1 where the physical graph has two disconnected feeder components (`Nr =
  {0, 2}`), `multiFeederAugGraph G Nr` is connected, and removing virtual feeder edges from
  Kruskal's MST yields a radial spanning forest supplying each bus from a unique feeder.

## Main declarations

* `fourBusNetworkGraph`, `fourBusNetworkGraph_def`, `fourBusNetworkGraph_adj`,
  `fourBusNetworkGraph_connected`, `not_isAcyclic_fourBusNetworkGraph`,
  `exists_fourBus_networkReconf_osga_witness`, `exists_multiFeeder_networkReconf_witness`.

## Source correspondence

* Section 5.2 (`Real-Time Network Reconfiguration` and `Algorithm 1`):
  `fourBusNetworkGraph`, `exists_fourBus_networkReconf_osga_witness`,
  `exists_multiFeeder_networkReconf_witness`.

## Formalization notes

* Uses the active-line weakly-meshed objective `weaklyMeshedObj` in the all-switched (`Lbar = ∅`)
  setting of Section 5.2.3, where it coincides exactly with Eq. (19) of `arXiv:2306.10835v3`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

/-! ### Concrete 4-bus single-feeder and multi-feeder network witnesses -/

section NetworkWitnesses

/-- Concrete 4-bus weakly-meshed distribution network graph on `Fin 4` with 5 switchable lines
`0 ~ 1, 1 ~ 2, 2 ~ 3, 3 ~ 0, 0 ~ 2` forming two triangles sharing chord `s(0, 2)`. -/
def fourBusNetworkGraph : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Definitional formula for `fourBusNetworkGraph`. -/
theorem fourBusNetworkGraph_def :
    fourBusNetworkGraph =
      { Adj := fun u v ↦ s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(1, 2) ∨
          s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ } :=
  rfl

/-- Adjacency characterization for `fourBusNetworkGraph`. -/
@[simp]
theorem fourBusNetworkGraph_adj (u v : Fin 4) :
    fourBusNetworkGraph.Adj u v ↔
      s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2) :=
  Iff.rfl

/-- Decidable adjacency instance for `fourBusNetworkGraph`. -/
local instance instDecidableRelFourBusAdj : DecidableRel fourBusNetworkGraph.Adj := fun u v ↦
  decidable_of_iff
    (s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2))
    (fourBusNetworkGraph_adj u v).symm

/-- The 4-bus distribution network `fourBusNetworkGraph` is connected. -/
theorem fourBusNetworkGraph_connected : fourBusNetworkGraph.Connected := by
  refine SimpleGraph.connected_of_exists_adj_lt (0 : Fin 4) fun v hv ↦ ?_
  fin_cases v
  · exact absurd rfl hv
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- The 4-bus distribution network `fourBusNetworkGraph` is not acyclic. -/
theorem not_isAcyclic_fourBusNetworkGraph : ¬ fourBusNetworkGraph.IsAcyclic := by
  intro h
  have hle := h.ncard_edgeSet_add_one_le_card
  have hV : Nat.card (Fin 4) = 4 := by simp
  have he : fourBusNetworkGraph.edgeSet.ncard = 5 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  omega

private lemma isSpanningTree_fourBus_triple {e₁ e₂ e₃ : Sym2 (Fin 4)}
    (hsub : (({e₁, e₂, e₃} : Finset (Sym2 (Fin 4))) : Set _) ⊆ fourBusNetworkGraph.edgeSet)
    (hcard : ({e₁, e₂, e₃} : Finset (Sym2 (Fin 4))).card = 3)
    (hc : ∀ v : Fin 4, v ≠ 0 →
      ∃ u < v, (SimpleGraph.fromEdgeSet ({e₁, e₂, e₃} : Set _)).Adj u v) :
    fourBusNetworkGraph.IsSpanningTree ({e₁, e₂, e₃} : Finset (Sym2 (Fin 4))) := by
  refine ⟨hsub, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨SimpleGraph.connected_of_exists_adj_lt (0 : Fin 4) (by simpa using hc), ?_⟩⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsub, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card]
  simp

private def fourBusCurrent0Z (e : Sym2 (Fin 4)) : ℤ :=
  if e = s(0, 1) then 9
  else if e = s(1, 2) then 8
  else if e = s(2, 3) then 7
  else if e = s(3, 0) then 2
  else if e = s(0, 2) then 1
  else 0

private def fourBusCurrent1Z (e : Sym2 (Fin 4)) : ℤ :=
  if e = s(0, 1) then 9
  else if e = s(0, 2) then 8
  else if e = s(3, 0) then 7
  else if e = s(1, 2) then 2
  else if e = s(2, 3) then 1
  else 0

private def fourBusCurrent0 (e : Sym2 (Fin 4)) : ℝ :=
  (fourBusCurrent0Z e : ℝ)

private def fourBusCurrent1 (e : Sym2 (Fin 4)) : ℝ :=
  (fourBusCurrent1Z e : ℝ)

/-- Concrete 4-bus weakly-meshed distribution network instantiation over `T = 2` rounds:
`fourBusNetworkGraph` is connected and cyclic, Kruskal's MST produces 3-edge radial spanning
trees minimizing weakly-meshed losses at every round, the optimal tree switches between rounds
(`0 < pathVariation 2 Sstar`), and the `OSGA` dynamic regret bound holds. -/
theorem exists_fourBus_networkReconf_osga_witness :
    fourBusNetworkGraph.Connected ∧
    ¬ fourBusNetworkGraph.IsAcyclic ∧
    ∃ (Imax : ℝ) (I : Fin 2 → Sym2 (Fin 4) → ℝ)
      (τ : Fin 2 → Fin 5 ≃ ↥fourBusNetworkGraph.edgeFinset)
      (S Sstar : Fin 2 → Finset (Sym2 (Fin 4))),
      0 < Imax ∧
      (∀ (t : Fin 2) (e : Sym2 (Fin 4)), 0 ≤ I t e ∧ I t e ≤ Imax) ∧
      (∀ t : Fin 2, Monotone (fun i : Fin 5 ↦ Imax - I t (τ t i)) ∧
        Sstar t = fourBusNetworkGraph.kruskalFinset (τ t)) ∧
      (∀ t : Fin 2, fourBusNetworkGraph.IsSpanningTree (S t)) ∧
      (∀ t : Fin 2, fourBusNetworkGraph.IsSpanningTree (Sstar t) ∧ (Sstar t).card = 3) ∧
      (∀ t : Fin 2,
        IsRoundMinimizer {T' : Finset (Sym2 (Fin 4)) | fourBusNetworkGraph.IsSpanningTree T'}
          (weaklyMeshedObj (I t) ∅) (Sstar t)) ∧
      0 < pathVariation 2 Sstar ∧
      dynamicRegret 2 (fun t S' ↦ weaklyMeshedObj (I t) ∅ S') S Sstar ≤
        (weaklyMeshedObj (I 0) ∅ (S 0) - weaklyMeshedObj (I 0) ∅ (Sstar 0)) +
          (Imax * Real.sqrt (Fintype.card (Sym2 (Fin 4)) : ℝ)) * pathVariation 2 Sstar := by
  have hcardE : Fintype.card ↥fourBusNetworkGraph.edgeFinset = 5 := by
    rw [Fintype.card_coe]
    decide
  let f₀ : Fin 5 → ↥fourBusNetworkGraph.edgeFinset :=
    ![⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(2, 3), by decide⟩,
      ⟨s(3, 0), by decide⟩, ⟨s(0, 2), by decide⟩]
  let f₁ : Fin 5 → ↥fourBusNetworkGraph.edgeFinset :=
    ![⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(3, 0), by decide⟩,
      ⟨s(1, 2), by decide⟩, ⟨s(2, 3), by decide⟩]
  have hinj₀ : Function.Injective f₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f₀]
  have hinj₁ : Function.Injective f₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f₁]
  let τ₀ : Fin 5 ≃ ↥fourBusNetworkGraph.edgeFinset :=
    Equiv.ofBijective f₀
      ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hinj₀, by rw [hcardE, Fintype.card_fin]⟩)
  let τ₁ : Fin 5 ≃ ↥fourBusNetworkGraph.edgeFinset :=
    Equiv.ofBijective f₁
      ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hinj₁, by rw [hcardE, Fintype.card_fin]⟩)
  let τ : Fin 2 → Fin 5 ≃ ↥fourBusNetworkGraph.edgeFinset := fun t ↦ if t = 0 then τ₀ else τ₁
  let I : Fin 2 → Sym2 (Fin 4) → ℝ := fun t ↦ if t = 0 then fourBusCurrent0 else fourBusCurrent1
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by fin_cases t <;> simp
  have hI_bounds : ∀ (t : Fin 2) (e : Sym2 (Fin 4)), 0 ≤ I t e ∧ I t e ≤ 10 := by
    intro t e
    rcases hfin2 t with rfl | rfl
    · dsimp only [I]
      rw [ite_eq_left rfl]
      dsimp only [fourBusCurrent0, fourBusCurrent0Z]
      split_ifs <;> norm_num
    · dsimp only [I]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      dsimp only [fourBusCurrent1, fourBusCurrent1Z]
      split_ifs <;> norm_num
  have hτ : ∀ t : Fin 2, Monotone (fun i : Fin 5 ↦ (10 : ℝ) - I t (τ t i)) := by
    intro t i j hij
    dsimp only [I, τ, τ₀, τ₁, f₀, f₁]
    rcases hfin2 t with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        norm_num [fourBusCurrent0, fourBusCurrent0Z]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h10, ite_eq_right h10]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        norm_num [fourBusCurrent1, fourBusCurrent1Z]
  let Tref₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  let Tref₁ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(3, 0)}
  have hTref₀ : fourBusNetworkGraph.IsSpanningTree Tref₀ := by
    refine isSpanningTree_fourBus_triple ?_ (by decide) fun v hv ↦ ?_
    · intro e he
      rcases Finset.mem_coe.mp he |> Finset.mem_insert.mp with rfl | he
      · decide
      · rcases Finset.mem_insert.mp he with rfl | he
        · decide
        · obtain rfl := Finset.mem_singleton.mp he
          decide
    · fin_cases v
      · exact absurd rfl hv
      · exact ⟨0, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
      · exact ⟨1, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
      · exact ⟨2, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
  have hTref₁ : fourBusNetworkGraph.IsSpanningTree Tref₁ := by
    refine isSpanningTree_fourBus_triple ?_ (by decide) fun v hv ↦ ?_
    · intro e he
      rcases Finset.mem_coe.mp he |> Finset.mem_insert.mp with rfl | he
      · decide
      · rcases Finset.mem_insert.mp he with rfl | he
        · decide
        · obtain rfl := Finset.mem_singleton.mp he
          decide
    · fin_cases v
      · exact absurd rfl hv
      · exact ⟨0, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
      · exact ⟨0, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
      · exact ⟨0, by decide, by simp [SimpleGraph.fromEdgeSet_adj]⟩
  let Sstar : Fin 2 → Finset (Sym2 (Fin 4)) := fun t ↦ fourBusNetworkGraph.kruskalFinset (τ t)
  let S : Fin 2 → Finset (Sym2 (Fin 4)) := fun t ↦ if t = 0 then Tref₁ else Sstar 0
  have hS_tree : ∀ t : Fin 2, fourBusNetworkGraph.IsSpanningTree (S t) := by
    intro t
    fin_cases t
    · exact hTref₁
    · exact fourBusNetworkGraph_connected.isSpanningTree_kruskalFinset (τ 0)
  have hSstar_tree :
      ∀ t : Fin 2, fourBusNetworkGraph.IsSpanningTree (Sstar t) ∧ (Sstar t).card = 3 := fun t ↦
    ⟨fourBusNetworkGraph_connected.isSpanningTree_kruskalFinset (τ t),
      by simpa using fourBusNetworkGraph_connected.card_kruskalFinset (τ t)⟩
  have hmin :
      ∀ t : Fin 2,
        IsRoundMinimizer {T' : Finset (Sym2 (Fin 4)) | fourBusNetworkGraph.IsSpanningTree T'}
          (weaklyMeshedObj (I t) ∅) (Sstar t) := fun t ↦
    (kruskal_isRoundMinimizer_weaklyMeshed fourBusNetworkGraph_connected 10 (I t) (τ t) (hτ t)).2
  have hne_trees : Sstar 0 ≠ Sstar 1 := by
    intro heq
    have h0_le : weaklyMeshedObj (I 0) ∅ (Sstar 0) ≤ weaklyMeshedObj (I 0) ∅ Tref₀ :=
      (hmin 0).le hTref₀
    have h1_le : weaklyMeshedObj (I 1) ∅ (Sstar 1) ≤ weaklyMeshedObj (I 1) ∅ Tref₁ :=
      (hmin 1).le hTref₁
    have h0_ref : weaklyMeshedObj (I 0) ∅ Tref₀ = -24 := by
      rw [weaklyMeshedObj_def, activeLines_empty_left]
      have h12 : s(0, 1) ∉ ({s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide
      have h23 : s(1, 2) ∉ ({s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      norm_num [I, fourBusCurrent0, fourBusCurrent0Z]
    have h1_ref : weaklyMeshedObj (I 1) ∅ Tref₁ = -24 := by
      rw [weaklyMeshedObj_def, activeLines_empty_left]
      have h12 : s(0, 1) ∉ ({s(0, 2), s(3, 0)} : Finset (Sym2 (Fin 4))) := by decide
      have h23 : s(0, 2) ∉ ({s(3, 0)} : Finset (Sym2 (Fin 4))) := by decide
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      norm_num [I, fourBusCurrent1, fourBusCurrent1Z]
    have hsum_ge : 48 ≤ ∑ e ∈ Sstar 0, (I 0 e + I 1 e) := by
      have h0' : 24 ≤ ∑ e ∈ Sstar 0, I 0 e := by
        rw [weaklyMeshedObj_def, activeLines_empty_left, Finset.sum_neg_distrib] at h0_le
        linarith
      have h1' : 24 ≤ ∑ e ∈ Sstar 0, I 1 e := by
        rw [← heq, weaklyMeshedObj_def, activeLines_empty_left, Finset.sum_neg_distrib] at h1_le
        linarith
      rw [Finset.sum_add_distrib]
      linarith
    have hterm_le : ∀ e : Sym2 (Fin 4), I 0 e + I 1 e ≤ if e = s(0, 1) then 18 else 10 := by
      intro e
      have hZ := (by
        decide : ∀ e : Sym2 (Fin 4),
          fourBusCurrent0Z e + fourBusCurrent1Z e ≤ if e = s(0, 1) then 18 else 10) e
      dsimp only [I]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      dsimp only [fourBusCurrent0, fourBusCurrent1]
      split_ifs with h01
      · rw [ite_eq_left h01] at hZ
        exact_mod_cast hZ
      · rw [ite_eq_right h01] at hZ
        exact_mod_cast hZ
    have hsum_le : ∑ e ∈ Sstar 0, (I 0 e + I 1 e) ≤ 38 := by
      calc
        ∑ e ∈ Sstar 0, (I 0 e + I 1 e)
            ≤ ∑ e ∈ Sstar 0, (if e = s(0, 1) then (18 : ℝ) else 10) :=
              Finset.sum_le_sum fun e _ ↦ hterm_le e
        _ ≤ 38 := by
              by_cases h01 : s(0, 1) ∈ Sstar 0
              · rw [← Finset.add_sum_erase (Sstar 0) _ h01, ite_eq_left rfl]
                have herase_le :
                    ∑ e ∈ (Sstar 0).erase s(0, 1),
                      (if e = s(0, 1) then (18 : ℝ) else 10) ≤
                      ∑ _e ∈ (Sstar 0).erase s(0, 1), (10 : ℝ) :=
                  Finset.sum_le_sum fun e he ↦ by
                    have hne01 : e ≠ s(0, 1) := (Finset.mem_erase.mp he).1
                    rw [ite_eq_right hne01]
                have hcard_er : (((Sstar 0).erase s(0, 1)).card : ℝ) = 2 := by
                  rw [Finset.card_erase_of_mem h01, (hSstar_tree 0).2]
                  norm_num
                simp only [Finset.sum_const, nsmul_eq_mul] at herase_le
                rw [hcard_er] at herase_le
                linarith
              · have hle10 :
                    ∑ e ∈ Sstar 0, (if e = s(0, 1) then (18 : ℝ) else 10) ≤
                      ∑ _e ∈ Sstar 0, (10 : ℝ) :=
                  Finset.sum_le_sum fun e he ↦ by
                    have hne01 : e ≠ s(0, 1) := fun h ↦ h01 (h ▸ he)
                    rw [ite_eq_right hne01]
                have hcard3 : ((Sstar 0).card : ℝ) = 3 := by
                  rw [(hSstar_tree 0).2]
                  norm_num
                simp only [Finset.sum_const, nsmul_eq_mul] at hle10
                rw [hcard3] at hle10
                linarith
    linarith
  have hvar_pos : 0 < pathVariation 2 Sstar := by
    rw [pathVariation_succ, Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have hne_symm : (symmDiff (Sstar 1) (Sstar 0)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne_trees (symmDiff_eq_bot.mp hemp).symm
    have hcard_pos : (0 : ℝ) < (symmDiffCard (Sstar 1) (Sstar 0) : ℝ) := by
      rw [symmDiffCard_def]
      exact_mod_cast hne_symm.card_pos
    exact Real.sqrt_pos.mpr hcard_pos
  have hreg :=
    (networkReconf_osga_dynamicRegret_le fourBusNetworkGraph_connected 2 10 I
      (fun t e ↦ (hI_bounds t e).1) (fun t e ↦ (hI_bounds t e).2) τ hτ S Sstar
      (fun _ ↦ hTref₁) (fun t ↦ by fin_cases t; rfl) (fun _ ↦ rfl)).2
  rw [dite_eq_left (by decide : 0 < 2)] at hreg
  exact ⟨fourBusNetworkGraph_connected, not_isAcyclic_fourBusNetworkGraph,
    10, I, τ, S, Sstar, by norm_num, hI_bounds, fun t ↦ ⟨hτ t, rfl⟩,
    hS_tree, hSstar_tree, hmin, hvar_pos, hreg⟩

private def twoFeederPhysicalGraph : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private lemma twoFeederPhysicalGraph_adj (u v : Fin 4) :
    twoFeederPhysicalGraph.Adj u v ↔ s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(2, 3) :=
  Iff.rfl

private instance instDecidableRelTwoFeederAdj : DecidableRel twoFeederPhysicalGraph.Adj := fun u v ↦
  decidable_of_iff (s(u, v) = s((0 : Fin 4), 1) ∨ s(u, v) = s(2, 3))
    (twoFeederPhysicalGraph_adj u v).symm

private instance instDecidableRelTwoFeederAugAdj :
    DecidableRel (multiFeederAugGraph twoFeederPhysicalGraph {(0 : Fin 4), 2}).Adj := fun u v ↦
  decidable_of_iff
    (twoFeederPhysicalGraph.Adj u v ∨
      (u ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)) ∧
        v ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)) ∧ u ≠ v))
    (multiFeederAugGraph_adj twoFeederPhysicalGraph {(0 : Fin 4), 2} u v).symm

/-- Concrete 4-bus, 2-feeder (`Nr = {0, 2}`) witness for Algorithm 1: the physical network `G` is
disconnected across the two feeders (`¬ G.Reachable 0 2`), `multiFeederAugGraph G {0, 2}` is
connected, and removing the virtual feeder edge `s(0, 2)` from Kruskal's spanning tree leaves a
2-edge radial spanning forest of `G` supplying `{0, 1}` from feeder `0` and `{2, 3}` from
feeder `2`. -/
theorem exists_multiFeeder_networkReconf_witness :
    ∃ (G : SimpleGraph (Fin 4)) (Nr : Finset (Fin 4))
      (Imax : ℝ) (I : Sym2 (Fin 4) → ℝ)
      (S : Finset (Sym2 (Fin 4))),
      Nr.Nonempty ∧
      0 < Imax ∧
      (∀ e : Sym2 (Fin 4), 0 ≤ I e ∧ I e ≤ Imax) ∧
      (∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
        ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt) ∧
      ¬ G.Reachable 0 2 ∧
      (multiFeederAugGraph G Nr).Connected ∧
      (S : Set (Sym2 (Fin 4))) ⊆ G.edgeSet ∧
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))).IsAcyclic ∧
      G.IsSpanningForest (S : Set (Sym2 (Fin 4))) ∧
      (∀ v : Fin 4, ∃! r : Fin 4, r ∈ Nr ∧
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))).Reachable v r) ∧
      S.card + Nr.card = Fintype.card (Fin 4) := by
  let Nr : Finset (Fin 4) := {(0 : Fin 4), 2}
  have hNr : Nr.Nonempty := ⟨0, by decide⟩
  have hreach : ∀ v : Fin 4, ∃ r ∈ Nr, twoFeederPhysicalGraph.Reachable v r := by
    intro v
    fin_cases v
    · exact ⟨0, by decide, .refl 0⟩
    · exact ⟨0, by decide, SimpleGraph.Adj.reachable (Or.inl Sym2.eq_swap)⟩
    · exact ⟨2, by decide, .refl 2⟩
    · exact ⟨2, by decide, SimpleGraph.Adj.reachable (Or.inr Sym2.eq_swap)⟩
  have hsepG : ∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr, twoFeederPhysicalGraph.Reachable r₁ r₂ → r₁ = r₂ := by
    have hinv : ∀ {a b : Fin 4}, twoFeederPhysicalGraph.Walk a b →
        (a = 0 ∨ a = 1 → b = 0 ∨ b = 1) := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y _ hadj _ ih =>
        have hy : y = 0 ∨ y = 1 := by
          rcases ha with rfl | rfl <;> fin_cases y <;> simp_all [twoFeederPhysicalGraph]
        exact ih hy
    intro r₁ hr₁ r₂ hr₂ ⟨w⟩
    simp only [Nr, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · rfl
    · exact absurd (hinv w (Or.inl rfl)) (by decide)
    · exact absurd (hinv w.reverse (Or.inl rfl)) (by decide)
    · rfl
  have hnot_reach : ¬ twoFeederPhysicalGraph.Reachable 0 2 := fun h ↦
    absurd (hsepG 0 (by decide) 2 (by decide) h) (by decide)
  let I : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 2) then 100 else 5
  have hI_bounds : ∀ e : Sym2 (Fin 4), 0 ≤ I e ∧ I e ≤ 100 := fun e ↦ by
    dsimp only [I]
    split_ifs <;> norm_num
  have hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ twoFeederPhysicalGraph.edgeSet \ (feederVirtualGraph Nr).edgeSet,
      I e_phys < I e_virt := by
    intro ev hev ep hep
    have hev_eq : ev = s((0 : Fin 4), 2) := by
      induction ev using Sym2.inductionOn with | _ u v =>
        rw [mem_edgeSet_feederVirtualGraph] at hev
        simp only [Nr, Finset.mem_insert, Finset.mem_singleton] at hev
        rcases hev with ⟨rfl | rfl, rfl | rfl, huv⟩
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
    have hep_ne : ep ≠ s((0 : Fin 4), 2) := fun h ↦
      hep.2 (h ▸ (mem_edgeSet_feederVirtualGraph Nr 0 2).mpr ⟨by decide, by decide, by decide⟩)
    dsimp only [I]
    rw [ite_eq_left hev_eq, ite_eq_right hep_ne]
    norm_num
  have hcardE : Fintype.card ↥(multiFeederAugGraph twoFeederPhysicalGraph Nr).edgeFinset = 3 := by
    rw [Fintype.card_coe]
    decide
  let f : Fin 3 → ↥(multiFeederAugGraph twoFeederPhysicalGraph Nr).edgeFinset :=
    ![⟨s(0, 2), by decide⟩, ⟨s(0, 1), by decide⟩, ⟨s(2, 3), by decide⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let τ : Fin 3 ≃ ↥(multiFeederAugGraph twoFeederPhysicalGraph Nr).edgeFinset :=
    Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [hcardE, Fintype.card_fin]⟩)
  have hτ : Monotone (fun i : Fin 3 ↦ (100 : ℝ) - I (τ i)) := by
    change Monotone (fun i : Fin 3 ↦ (100 : ℝ) - I (f i).val)
    intro i j hij
    dsimp only [f, I]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  obtain ⟨hsubG, hacyc, _, huniq, hcard⟩ :=
    kruskal_removeVirtualEdges_uniqueFeeder_and_card hNr hreach 100 I hvirt τ hτ
  have hforest :=
    isSpanningForest_removeVirtualEdges_of_feederSeparated hNr hreach hsepG 100 I hvirt τ hτ
  exact ⟨twoFeederPhysicalGraph, Nr, 100, I,
    removeVirtualEdges Nr ((multiFeederAugGraph twoFeederPhysicalGraph Nr).kruskalFinset τ),
    hNr, by norm_num, hI_bounds, hvirt, hnot_reach, multiFeederAugGraph_connected hNr hreach,
    hsubG, hacyc, hforest, huniq, hcard⟩

end NetworkWitnesses

end Papers.arxiv_2306_10835

end
