module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import Papers.arxiv_2306_16628.GreedyControl

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Multi-Step $F$-CEG Cooperator-Reduction Gadgets and Equilibrium Reachability

This module formalizes the $1$-, $2$-, and $3$-cooperating-neighbor two-step $F$-CEG reduction
gadgets (`exists_step_reduce_one_coop`, `exists_step_reduce_two_coop`,
`exists_step_reduce_three_coop`) and proves uniform finite-time reachability of the equilibrium
edge configuration set $\Omega^*$ under uncontrolled CEG
(`finiteTimeReachable_equilibrium_of_convergent`) as well as uniform finite-time reachability of
total defection `{allD N M}` under singleton constant-defector control
(`finiteTimeReachable_allD_of_singleton_fixed`).

## Main declarations

* `Papers.arxiv_2306_16628.exists_step_reduce_one_coop`: two-step $F$-CEG cooperator reduction
  when a cooperator with $1$ cooperating neighbor has an unequal-payoff mixed edge.
* `Papers.arxiv_2306_16628.exists_step_reduce_two_coop`: two-step $F$-CEG cooperator reduction
  when a cooperator with $2$ cooperating neighbors has an unequal-payoff mixed edge.
* `Papers.arxiv_2306_16628.exists_step_reduce_three_coop`: two-step $F$-CEG cooperator reduction
  when a greedy-fixed configuration outside $\Omega^*$ has no $1$- or $2$-neighbor unequal-payoff
  mixed edge.
* `Papers.arxiv_2306_16628.finiteTimeReachable_equilibrium_of_convergent`: uniform finite-time
  CEG reachability of `{s | IsEquilibriumEdgeConfig pm s}` from `Set.univ` under
  `IsConvergentPayoff`.
* `Papers.arxiv_2306_16628.finiteTimeReachable_allD_of_singleton_fixed`: uniform finite-time
  `{w₀}`-CEG reachability of `{allD N M}` from `{s | s w₀ = Strategy.D}` under
  `IsConvergentPayoff` and `DisjointEdgePayoffs`.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`):
  * Section III.B (`\label{sec_proof_1}`, Steps 1–3, `\label{mrb_3}`–`\label{mrb_15}`):
    `exists_step_reduce_two_coop`, `exists_step_reduce_three_coop`,
    `finiteTimeReachable_equilibrium_of_convergent`.
  * Appendix A (`\label{sec_proof_mr2}`, Steps 1–4, `\label{mr2_1}`–`\label{mr2_16}`):
    `exists_step_reduce_one_coop`, `exists_step_reduce_two_coop`,
    `exists_step_reduce_three_coop`, `finiteTimeReachable_equilibrium_of_convergent`.
  * Section IV (`\label{Main_result_2}`, singleton constant-defection MACC case):
    `finiteTimeReachable_allD_of_singleton_fixed`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and
`Papers.arxiv_2306_16628.Convergence` for the multi-node analysis of Proposition 1.
-/

public section

namespace Papers.arxiv_2306_16628

open Finset Function
open scoped SimpleGraph

/-! ### 1. Two-Step $F$-CEG Reduction Gadgets for $1$-, $2$-, and $3$-Neighbor Cooperators -/

section ReductionGadgets

private lemma adj00_01 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 0) (0, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩

private lemma adj01_11 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 1) (1, 1) :=
  Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin N), rfl⟩

private lemma adj10_11 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (1, 0) (1, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩

private lemma adj01_m11 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 1) (-1, 1) :=
  Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) (0 : Fin N), rfl⟩

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 := by
  simpa using TauCeti.add_one_ne_self (by omega) (0 : Fin n)

private lemma fin_neg_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (-1 : Fin n) ≠ 0 :=
  TauCeti.sub_one_ne_self (by omega) (0 : Fin n)

private lemma fin_one_ne_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  simpa using TauCeti.add_one_ne_sub_one hn 0

private lemma not_adj_diag_one {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N} {y : Fin M}
    (hx : x ≠ 0) (hy : y ≠ 0) : ¬ (SimpleGraph.toroidalGridGraph N M).Adj (x, 0) (0, y) := by
  intro hadj; rw [SimpleGraph.toroidalGridGraph_adj] at hadj
  rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;>
    [exact hy (by simpa using h.symm); exact hx (by simpa using h)]

private lemma map_iso_forall_D {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hF : ∀ w ∈ F, S w = Strategy.D) :
    ∀ w' ∈ F.map φ.toEquiv.toEmbedding, (S ∘ φ.symm) w' = Strategy.D := by
  rintro w' hw'; rw [Finset.mem_map] at hw'; obtain ⟨x, hx, rfl⟩ := hw'; simpa using hF x hx

private lemma map_iso_Fmode (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    {F : Finset (Fin N × Fin M)} (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm)) :
    F.map φ.toEquiv.toEmbedding = ∅ ∨
      ((F.map φ.toEquiv.toEmbedding).card ≤ 1 ∧ DisjointEdgePayoffs pm) := by
  rcases hFmode with rfl | ⟨hc, hd⟩ <;>
    [exact Or.inl rfl; exact Or.inr ⟨(Finset.card_map _).trans_le hc, hd⟩]

private lemma exists_step_reduce_le_two_coop {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)}
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S) (hF : ∀ w ∈ F, S w = Strategy.D)
    (hFcard : F.card ≤ 1)
    (hex : ∃ u, S u = Strategy.C ∧ (coopNeighborCount S u = 1 ∨ coopNeighborCount S u = 2) ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v) : HasTwoStepReduce pm F S := by
  obtain ⟨u, huC, hk12, v₀, huv₀, hv₀D, hne⟩ := hex
  have hk_le : coopNeighborCount S u ≤ 2 := by rcases hk12 with h | h <;> omega
  have huF : u ∉ F := fun h ↦ Strategy.noConfusion (huC.symm.trans (hF u h))
  have hpay_base : pm.p3 + 3 * pm.p4 < payoff pm S u := by
    have hle := greedyFixed_payoff_le_of_adj hfix huF huC huv₀ hv₀D
    have h1v := one_le_coopNeighborCount_of_adj_coop S huv₀ huC
    have hkv : coopNeighborCount S v₀ = 1 := by
      by_contra hne1
      exact (not_lt.mpr hle) (coop_le_two_lt_defect_ge_two hpm huC hk_le hv₀D (by omega))
    exact (by rw [payoff_defect pm S v₀ hv₀D, hkv]; ring : payoff pm S v₀ = pm.p3 + 3 * pm.p4) ▸
      lt_of_le_of_ne hle hne.symm
  obtain ⟨v, w, huv, hvD, huw, hwC, hvw⟩ :=
    exists_orth_coop_defect_neighbors hN hM S u (by omega) (by omega)
  obtain ⟨N', M', _, _, hN', hM', φ, hu0, hv0, hw0⟩ :=
    exists_toroidalGridIso_frame_zero_one hN hM huv huw hvw
  refine exists_twoStep_reduce_of_iso φ ?_
  set F' := F.map φ.toEquiv.toEmbedding; set S' := S ∘ φ.symm
  have hfix' := (isGreedyFixed_map_iso pm hN hM φ F S).mpr hfix
  have hF' := map_iso_forall_D φ hF
  have hFcard' : F'.card ≤ 1 := (Finset.card_map _).trans_le hFcard
  have hφ00 : φ.symm (0, 0) = u := by rw [← hu0, φ.symm_apply_apply]
  have hφ01 : φ.symm (0, 1) = v := by rw [← hv0, φ.symm_apply_apply]
  have hφ10 : φ.symm (1, 0) = w := by rw [← hw0, φ.symm_apply_apply]
  have h00C : S' (0, 0) = Strategy.C := by simp [S', hφ00, huC]
  have h01D : S' (0, 1) = Strategy.D := by simp [S', hφ01, hvD]
  have h10C : S' (1, 0) = Strategy.C := by simp [S', hφ10, hwC]
  have hk00 : coopNeighborCount S' (0, 0) ≤ 2 := by rwa [coopNeighborCount_comp_iso_symm φ, hφ00]
  have hpay00 : pm.p3 + 3 * pm.p4 < payoff pm S' (0, 0) := by
    rwa [payoff_comp_iso_symm pm φ, hφ00]
  have h00F : (0, 0) ∉ F' := fun h ↦ Strategy.noConfusion (h00C.symm.trans (hF' _ h))
  have h10F : (1, 0) ∉ F' := fun h ↦ Strategy.noConfusion (h10C.symm.trans (hF' _ h))
  obtain ⟨hk01, hlt01⟩ :=
    defect_neighbor_coopCount_eq_one_of_le_two hpm hfix' h00F h00C hk00 hpay00 (adj00_01 hM') h01D
  have h11D : S' (1, 1) = Strategy.D := by
    have hc := coopNeighborCount_eq_four_neighbors hN' hM' S' (0, 1); rw [hk01] at hc
    cases h : S' (1, 1) with | D => rfl | C => simp [h00C, h] at hc
  by_cases hA : (0, 1) ∉ F' ∧ (1, 1) ∉ F'
  · exact twoStep_reduce_square hN' hM' hpm hfix'
      h00F h10F hA.1 hA.2 h00C h10C h01D h11D hk00 hk01 hlt01
  · have hcases : S' (0, -1) = Strategy.D ∨
        (S' (-1, 0) = Strategy.D ∧ S' (0, -1) = Strategy.C) := by
      have hc := coopNeighborCount_eq_four_neighbors hN' hM' S' (0, 0)
      cases hm10 : S' (-1, 0) <;> cases h0m1 : S' (0, -1) <;>
        simp [h10C, h01D, hm10, h0m1] at hc ⊢; omega
    rcases hcases with h0m1D | ⟨hm10D, h0m1C⟩
    · have h00_0m1 : (SimpleGraph.toroidalGridGraph N' M').Adj (0, 0) (0, -1) :=
        Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) (0 : Fin M')⟩
      obtain ⟨hk0m1, hlt0m1⟩ :=
        defect_neighbor_coopCount_eq_one_of_le_two hpm hfix' h00F h00C hk00 hpay00 h00_0m1 h0m1D
      have h1m1D : S' (1, -1) = Strategy.D := by
        have hc := coopNeighborCount_eq_four_neighbors hN' hM' S' (0, -1); rw [hk0m1] at hc
        cases h : S' (1, -1) with | D => rfl | C => simp [h00C, h] at hc; split_ifs at hc <;> omega
      have h1m1_M := fin_one_ne_neg_one hM'
      have hnotF : ∀ y : Fin N' × Fin M', y.2 = -1 → y ∉ F' := fun y hy hm ↦ hA
        ⟨fun h1 ↦ h1m1_M.symm (hy ▸ congrArg Prod.snd (Finset.card_le_one.mp hFcard' _ hm _ h1)),
         fun h2 ↦ h1m1_M.symm (hy ▸ congrArg Prod.snd (Finset.card_le_one.mp hFcard' _ hm _ h2))⟩
      let ψ := SimpleGraph.toroidalGridNegSndIso N' M'
      exact twoStep_reduce_square_of_iso hN' hM' hN' hM' hpm ψ hfix'
        (by simpa [ψ] using h00F) (by simpa [ψ] using h10F)
        (by simpa [ψ] using hnotF (0, -1) rfl) (by simpa [ψ] using hnotF (1, -1) rfl)
        (by simpa [ψ] using h00C) (by simpa [ψ] using h10C) (by simpa [ψ] using h0m1D)
        (by simpa [ψ] using h1m1D) (by simpa [ψ] using hk00) (by simpa [ψ] using hk0m1)
        (by simpa [ψ] using hlt0m1)
    · have h00_m10 : (SimpleGraph.toroidalGridGraph N' M').Adj (0, 0) (-1, 0) :=
        Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) (0 : Fin N'), rfl⟩
      obtain ⟨hkm10, hltm10⟩ :=
        defect_neighbor_coopCount_eq_one_of_le_two hpm hfix' h00F h00C hk00 hpay00 h00_m10 hm10D
      have hm1m1D : S' (-1, -1) = Strategy.D := by
        have hc := coopNeighborCount_eq_four_neighbors hN' hM' S' (-1, 0); rw [hkm10] at hc
        cases h : S' (-1, -1) with | D => rfl | C => simp [h00C, h] at hc
      have h0m1_N := (fin_neg_one_ne_zero hN').symm; have h1m1_N := fin_one_ne_neg_one hN'
      have hnotF : ∀ y : Fin N' × Fin M', y.1 = -1 → y ∉ F' := fun y hy hm ↦ hA
        ⟨fun h1 ↦ h0m1_N.symm (hy ▸ congrArg Prod.fst (Finset.card_le_one.mp hFcard' _ hm _ h1)),
         fun h2 ↦ h1m1_N.symm (hy ▸ congrArg Prod.fst (Finset.card_le_one.mp hFcard' _ hm _ h2))⟩
      have h0m1F : (0, -1) ∉ F' := fun h ↦ Strategy.noConfusion (h0m1C.symm.trans (hF' _ h))
      let ψ := (SimpleGraph.toroidalGridNegFstIso N' M').trans
        ((SimpleGraph.toroidalGridNegSndIso N' M').trans (SimpleGraph.toroidalGridSwapIso N' M'))
      exact twoStep_reduce_square_of_iso hN' hM' hM' hN' hpm ψ hfix'
        (by simpa [ψ] using h00F) (by simpa [ψ] using h0m1F)
        (by simpa [ψ] using hnotF (-1, 0) rfl) (by simpa [ψ] using hnotF (-1, -1) rfl)
        (by simpa [ψ] using h00C) (by simpa [ψ] using h0m1C) (by simpa [ψ] using hm10D)
        (by simpa [ψ] using hm1m1D) (by simpa [ψ] using hk00) (by simpa [ψ] using hkm10)
        (by simpa [ψ] using hltm10)

/-- Two-step $F$-CEG reduction gadget for $1$-cooperating-neighbor vertices (Step 2 of the
Snowdrift convergence proof): if a cooperator with $1$ cooperating neighbor has payoff different
from an adjacent defector, then two valid $F$-CEG steps strictly decrease `coopCount`. -/
theorem exists_step_reduce_one_coop {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (hF : ∀ w ∈ F, S w = Strategy.D) (hFcard : F.card ≤ 1)
    (hex : ∃ u, S u = Strategy.C ∧ coopNeighborCount S u = 1 ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v) :
    HasTwoStepReduce pm F S :=
  let ⟨u, huC, hk1, rest⟩ := hex
  exists_step_reduce_le_two_coop hN hM hpm hfix hF hFcard ⟨u, huC, Or.inl hk1, rest⟩

/-- Two-step $F$-CEG reduction gadget for $2$-cooperating-neighbor vertices (Step 2 of Prisoner's
Dilemma and Step 3 of Snowdrift): if a cooperator with $2$ cooperating neighbors has payoff
different from an adjacent defector, then two valid $F$-CEG steps strictly decrease `coopCount`. -/
theorem exists_step_reduce_two_coop {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (hF : ∀ w ∈ F, S w = Strategy.D) (hFcard : F.card ≤ 1)
    (hex : ∃ u, S u = Strategy.C ∧ coopNeighborCount S u = 2 ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v) :
    HasTwoStepReduce pm F S :=
  let ⟨u, huC, hk2, rest⟩ := hex
  exists_step_reduce_le_two_coop hN hM hpm hfix hF hFcard ⟨u, huC, Or.inr hk2, rest⟩

private lemma unique_defect_neighbor_of_coopCount_three {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) {u v v' : Fin N × Fin M} (hk3 : coopNeighborCount S u = 3)
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v) (hvD : S v = Strategy.D)
    (huv' : (SimpleGraph.toroidalGridGraph N M).Adj u v') (hv'D : S v' = Strategy.D) : v' = v := by
  by_contra hne; set s := (SimpleGraph.toroidalGridGraph N M).neighborFinset u
  set f := s.filter fun x ↦ S x = Strategy.C
  have hv_not : v ∉ f := fun h ↦ Strategy.noConfusion (hvD.symm.trans (Finset.mem_filter.mp h).2)
  have hv'_not : v' ∉ f := fun h ↦ Strategy.noConfusion (hv'D.symm.trans (Finset.mem_filter.mp h).2)
  have hsub : insert v (insert v' f) ⊆ s := Finset.insert_subset_iff.mpr
    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, Finset.insert_subset_iff.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv', Finset.filter_subset _ s⟩⟩
  have hcard : (insert v (insert v' f)).card = f.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne, hv_not]),
      Finset.card_insert_of_notMem hv'_not]
  have hs4 : s.card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.toroidalGridGraph_degree hN hM u]
  have hf3 : f.card = 3 := hk3; have hle := Finset.card_le_card hsub; omega

private lemma no12_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M)
    (hno12 : ¬ ∃ u, S u = Strategy.C ∧ (coopNeighborCount S u = 1 ∨ coopNeighborCount S u = 2) ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v) :
    ¬ ∃ u', (S ∘ φ.symm) u' = Strategy.C ∧
      (coopNeighborCount (S ∘ φ.symm) u' = 1 ∨ coopNeighborCount (S ∘ φ.symm) u' = 2) ∧
      ∃ v', (SimpleGraph.toroidalGridGraph N' M').Adj u' v' ∧ (S ∘ φ.symm) v' = Strategy.D ∧
        payoff pm (S ∘ φ.symm) u' ≠ payoff pm (S ∘ φ.symm) v' := by
  rintro ⟨u', hu'C, hk', v', hu'v', hv'D, hne'⟩
  refine hno12 ⟨φ.symm u', hu'C, ?_, φ.symm v', ?_, hv'D, ?_⟩
  · rwa [← coopNeighborCount_comp_iso_symm φ S u']
  · rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]; exact hu'v'
  · rwa [← payoff_comp_iso_symm pm φ S u', ← payoff_comp_iso_symm pm φ S v']

private lemma empty_of_equal_mixed_edge {pm : PayoffMatrix} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm))
    {c d : Fin N × Fin M} (hcF : c ∉ F) (hcC : S c = Strategy.C)
    (hcd : (SimpleGraph.toroidalGridGraph N M).Adj c d) (hdD : S d = Strategy.D)
    (heq : payoff pm S d = payoff pm S c) : F = ∅ := by
  rcases hFmode with rfl | ⟨_, hdisj⟩
  · rfl
  · exfalso; have hkc_hi := coopNeighborCount_le_three_of_adj_defect hN hM S hcd hdD
    exact mixed_edge_payoff_ne_of_disjoint hdisj hcC
      (greedyFixed_one_le_coopNeighborCount hN hpm hfix hcF hcC) hkc_hi hdD
      (one_le_coopNeighborCount_of_adj_coop S hcd hcC)
      (defect_coopCount_le_two_of_mixed_le hpm hcC hkc_hi hdD heq.le) heq.symm

private lemma exists_step_reduce_three_coop_m11C {pm : PayoffMatrix} {N M : ℕ}
    [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (hF : ∀ w ∈ F, S w = Strategy.D) (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm))
    (h00C : S (0, 0) = Strategy.C) (h10C : S (1, 0) = Strategy.C) (h01D : S (0, 1) = Strategy.D)
    (hm11C : S (-1, 1) = Strategy.C) (hk00 : coopNeighborCount S (0, 0) = 3)
    (hlt01 : payoff pm S (0, 1) < payoff pm S (0, 0)) : HasTwoStepReduce pm F S := by
  have h00F : (0, 0) ∉ F := fun h ↦ Strategy.noConfusion (h00C.symm.trans (hF _ h))
  have h10F : (1, 0) ∉ F := fun h ↦ Strategy.noConfusion (h10C.symm.trans (hF _ h))
  have hm11F : (-1, 1) ∉ F := fun h ↦ Strategy.noConfusion (hm11C.symm.trans (hF _ h))
  have hk01_le := defect_coopCount_le_two_of_mixed_le hpm h00C hk00.le h01D hlt01.le
  have h11D : S (1, 1) = Strategy.D := by
    have hc := coopNeighborCount_eq_four_neighbors hN hM S (0, 1)
    cases h1 : S (1, 1) with | D => rfl | C => simp [h00C, hm11C, h1] at hc; omega
  have h02D : S (0, (1 : Fin M) + 1) = Strategy.D := by
    have hc := coopNeighborCount_eq_four_neighbors hN hM S (0, 1)
    cases h2 : S (0, (1 : Fin M) + 1) with | D => rfl | C => simp [h00C, hm11C, h2] at hc; omega
  have h1N := fin_one_ne_zero hN; have h1M := fin_one_ne_zero hM
  have hm1N := fin_neg_one_ne_zero hN; have h1m1N := fin_one_ne_neg_one hN
  by_cases h11F : (1, 1) ∉ F
  · rcases lt_or_eq_of_le (greedyFixed_payoff_le_of_adj hfix h10F h10C (adj10_11 hM) h11D) with
        hlt11 | heq11
    · exact twoStep_flip_single_three_hub hN hM hpm hfix (1, 1) (1, 0) (0, 1) (-1, 1) (0, 0)
        h11F h00F (fun h ↦ h1N (congrArg Prod.fst h)) (fun h ↦ h1m1N (congrArg Prod.fst h))
        (fun h ↦ h1N (congrArg Prod.fst h)) (fun h ↦ hm1N (congrArg Prod.fst h))
        (adj10_11 hM).symm h10C hlt11 h01D (adj01_11 hN) (adj01_m11 hN)
        (adj00_01 hM).symm hm11C h00C
    · exact twoStep_flip_single_eq hN hM hpm hfix (0, 1) (0, 0) (1, 1) (1, 0)
        (by simp [empty_of_equal_mixed_edge
          hN hM hpm hfix hFmode h10F h10C (adj10_11 hM) h11D heq11])
        h10F (fun h ↦ h1N (congrArg Prod.fst h).symm) (adj00_01 hM).symm h01D h00C hlt01
        h11D (adj01_11 hN).symm (adj10_11 hM).symm h10C (not_adj_diag_one h1N h1M) heq11 hk01_le
  · rw [not_not] at h11F
    have hFcd : F.card ≤ 1 ∧ DisjointEdgePayoffs pm := by
      rcases hFmode with rfl | h <;> [exact False.elim (Finset.notMem_empty _ h11F); exact h]
    have hm12C : S (-1, (1 : Fin M) + 1) = Strategy.C := by
      have hk01_2 : 2 ≤ coopNeighborCount S (0, 1) := by
        rw [← Finset.card_pair (fun (h : ((0, 0) : Fin N × Fin M) = (-1, 1)) ↦
          hm1N.symm (congrArg Prod.fst h)), coopNeighborCount_def]
        refine Finset.card_le_card fun x hx ↦ ?_; rcases Finset.mem_insert.mp hx with rfl | h
        · exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (adj00_01 hM).symm, h00C⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (adj01_m11 hN), hm11C⟩
      have hkm11 : 3 ≤ coopNeighborCount S (-1, 1) := by
        by_contra hlt; exact (not_lt.mpr (greedyFixed_payoff_le_of_adj hfix hm11F hm11C
          (adj01_m11 hN).symm h01D)) (coop_le_two_lt_defect_ge_two hpm hm11C (by omega) h01D hk01_2)
      have hc := coopNeighborCount_eq_four_neighbors hN hM S (-1, 1)
      simp only [neg_add_cancel, sub_self, h01D] at hc; cases h : S (-1, (1 : Fin M) + 1) with
      | C => rfl | D => simp only [h, reduceCtorEq, ite_false] at hc; split_ifs at hc <;> omega
    have hm12F : (-1, (1 : Fin M) + 1) ∉ F :=
      fun h ↦ Strategy.noConfusion (hm12C.symm.trans (hF _ h))
    have hm12_02 :
        (SimpleGraph.toroidalGridGraph N M).Adj (-1, (1 : Fin M) + 1) (0, (1 : Fin M) + 1) :=
      Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega) (-1 : Fin N), rfl⟩
    exact twoStep_flip_single_three_hub hN hM hpm hfix
      (0, (1 : Fin M) + 1) (-1, (1 : Fin M) + 1) (0, 1) (-1, 1) (0, 0)
      (fun hm ↦ h1N (congrArg Prod.fst (Finset.card_le_one.mp hFcd.1 _ h11F _ hm))) h00F
      (fun h ↦ TauCeti.add_one_ne_self (by omega) (1 : Fin M) (congrArg Prod.snd h))
      (fun h ↦ hm1N.symm (congrArg Prod.fst h))
      (fun h ↦ fin_one_ne_neg_one hM (eq_neg_iff_add_eq_zero.mpr (congrArg Prod.snd h)))
      (fun h ↦ hm1N (congrArg Prod.fst h)) hm12_02.symm hm12C
      (lt_of_disjoint_edge hN hM hpm hfix hFcd.2 hm12F hm12C hm12_02 h02D) h01D
      (Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) (1 : Fin M)⟩)
      (adj01_m11 hN) (adj00_01 hM).symm hm11C h00C

private lemma exists_step_reduce_three_coop_m11F {pm : PayoffMatrix} {N M : ℕ}
    [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (hF : ∀ w ∈ F, S w = Strategy.D) (hFc : F.card ≤ 1) (hdisj : DisjointEdgePayoffs pm)
    (hno12 : ¬ ∃ u, S u = Strategy.C ∧ (coopNeighborCount S u = 1 ∨ coopNeighborCount S u = 2) ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v)
    (hm11_mem : (-1, 1) ∈ F) (h00C : S (0, 0) = Strategy.C) (h10C : S (1, 0) = Strategy.C)
    (hm10C : S (-1, 0) = Strategy.C) (h11D : S (1, 1) = Strategy.D)
    (hm11D : S (-1, 1) = Strategy.D) (hlt01 : payoff pm S (0, 1) < payoff pm S (0, 0))
    (hlt11 : payoff pm S (1, 1) < payoff pm S (1, 0)) : HasTwoStepReduce pm F S := by
  have h1N := fin_one_ne_zero hN; have h1M := fin_one_ne_zero hM
  have hm1N := fin_neg_one_ne_zero hN; have h1m1N := fin_one_ne_neg_one hN
  have h10F : (1, 0) ∉ F := fun h ↦ Strategy.noConfusion (h10C.symm.trans (hF _ h))
  have hm10F : (-1, 0) ∉ F := fun h ↦ Strategy.noConfusion (hm10C.symm.trans (hF _ h))
  have h01F : (0, 1) ∉ F :=
    fun hm ↦ hm1N (congrArg Prod.fst (Finset.card_le_one.mp hFc _ hm11_mem _ hm))
  have hm11_m10 : (SimpleGraph.toroidalGridGraph N M).Adj (-1, 1) (-1, 0) :=
    Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_sub_one (by omega) (1 : Fin M)⟩
  by_cases hN3 : N = 3
  · exact twoStep_flip_pair_three_hub hN hM hpm hfix (0, 1) (1, 1) (0, 0) (1, 0) (-1, 1) (-1, 0)
      (fun h ↦ h1N.symm (congrArg Prod.fst h)) h01F
      (fun hm ↦ h1m1N.symm (congrArg Prod.fst (Finset.card_le_one.mp hFc _ hm11_mem _ hm))) hm10F
      (fun h ↦ hm1N.symm (congrArg Prod.fst h)) (fun h ↦ h1m1N (congrArg Prod.fst h))
      (fun h ↦ hm1N.symm (congrArg Prod.fst h)) (fun h ↦ h1m1N (congrArg Prod.fst h))
      (adj00_01 hM).symm h00C hlt01 (adj10_11 hM).symm h10C hlt11 hm11D (adj01_m11 hN).symm
      (Or.inl ⟨⟨h1m1N.symm, Or.inr (Fin.ext (by simp [Fin.val_add, Fin.val_neg, hN3]))⟩, rfl⟩)
      hm11_m10 hm10C
  · have hgt3 : 4 ≤ N := by omega
    have h20C : S ((1 : Fin N) + 1, 0) = Strategy.C := by
      have hk10_lo := greedyFixed_one_le_coopNeighborCount hN hpm hfix h10F h10C
      have hk10_hi := coopNeighborCount_le_three_of_adj_defect hN hM S (adj10_11 hM) h11D
      have hk10_3 : coopNeighborCount S (1, 0) = 3 := by
        by_contra hne10; exact hno12 ⟨(1, 0), h10C, by omega, (1, 1), adj10_11 hM, h11D,
          mixed_edge_payoff_ne_of_disjoint hdisj h10C hk10_lo hk10_hi h11D
            (one_le_coopNeighborCount_of_adj_coop S (adj10_11 hM) h10C)
            (defect_coopCount_le_two_of_mixed_le hpm h10C hk10_hi h11D hlt11.le)⟩
      have hc := coopNeighborCount_eq_four_neighbors hN hM S (1, 0)
      rw [hk10_3] at hc; simp only [sub_self, zero_add, h00C, h11D] at hc
      cases h20 : S ((1 : Fin N) + 1, 0) with
      | C => rfl | D => simp only [h20, reduceCtorEq, ite_false] at hc; split_ifs at hc <;> omega
    have h02N : (0 : Fin N) ≠ (1 : Fin N) + 1 := fun h ↦ h1m1N (eq_neg_iff_add_eq_zero.mpr h.symm)
    have h11_21 : (SimpleGraph.toroidalGridGraph N M).Adj (1, 1) ((1 : Fin N) + 1, 1) :=
      Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) (1 : Fin N), rfl⟩
    have h21_1N : ((1 : Fin N) + 1 : Fin N) ≠ 1 :=
      TauCeti.add_one_ne_self (by omega) (1 : Fin N)
    cases h21 : S ((1 : Fin N) + 1, 1)
    · exact twoStep_flip_single_three_hub hN hM hpm hfix
        (0, 1) (0, 0) (1, 1) ((1 : Fin N) + 1, 1) (1, 0)
        h01F h10F (fun h ↦ h1N.symm (congrArg Prod.fst h)) (fun h ↦ h02N (congrArg Prod.fst h))
        (fun h ↦ h1N.symm (congrArg Prod.fst h)) (fun h ↦ h1M (congrArg Prod.snd h))
        (adj00_01 hM).symm h00C hlt01 h11D (adj01_11 hN).symm h11_21
        (adj10_11 hM).symm h21 h10C
    · have h2m1N : (1 : Fin N) + 1 ≠ -1 := fun h ↦ by
        have hv := congrArg Fin.val
          (by rw [h, neg_add_cancel] : ((1 : Fin N) + 1 + 1 : Fin N) = 0)
        have h1v : ((1 : Fin N) : ℕ) = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt (by omega))
        rw [Fin.val_add, Fin.val_add, h1v, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : 2 < N), Nat.mod_eq_of_lt (by omega : 3 < N)] at hv; omega
      have h20F : ((1 : Fin N) + 1, 0) ∉ F :=
        fun h ↦ Strategy.noConfusion (h20C.symm.trans (hF _ h))
      have h20_21 :
          (SimpleGraph.toroidalGridGraph N M).Adj ((1 : Fin N) + 1, 0) ((1 : Fin N) + 1, 1) :=
        Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩
      exact twoStep_flip_pair_three_hub hN hM hpm hfix
        (0, 1) ((1 : Fin N) + 1, 1) (0, 0) ((1 : Fin N) + 1, 0) (1, 1) (1, 0)
        (fun h ↦ h02N (congrArg Prod.fst h)) h01F
        (fun hm ↦ h2m1N.symm (congrArg Prod.fst (Finset.card_le_one.mp hFc _ hm11_mem _ hm))) h10F
        (fun h ↦ h1N.symm (congrArg Prod.fst h)) (fun h ↦ h21_1N (congrArg Prod.fst h))
        (fun h ↦ h1N.symm (congrArg Prod.fst h)) (fun h ↦ h21_1N (congrArg Prod.fst h))
        (adj00_01 hM).symm h00C hlt01 h20_21.symm h20C
        (lt_of_disjoint_edge hN hM hpm hfix hdisj h20F h20C h20_21 h21)
        h11D (adj01_11 hN).symm h11_21 (adj10_11 hM).symm h10C

private lemma exists_step_reduce_three_coop_bothD {pm : PayoffMatrix} {N M : ℕ}
    [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S)
    (hF : ∀ w ∈ F, S w = Strategy.D) (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm))
    (hno12 : ¬ ∃ u, S u = Strategy.C ∧ (coopNeighborCount S u = 1 ∨ coopNeighborCount S u = 2) ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v)
    (h00C : S (0, 0) = Strategy.C) (h10C : S (1, 0) = Strategy.C) (hm10C : S (-1, 0) = Strategy.C)
    (h01D : S (0, 1) = Strategy.D) (hm11D : S (-1, 1) = Strategy.D) (h11D : S (1, 1) = Strategy.D)
    (h00F : (0, 0) ∉ F) (h10F : (1, 0) ∉ F) (hm10F : (-1, 0) ∉ F)
    (hk00 : coopNeighborCount S (0, 0) = 3)
    (hlt01 : payoff pm S (0, 1) < payoff pm S (0, 0)) : HasTwoStepReduce pm F S := by
  have hm10_m11 : (SimpleGraph.toroidalGridGraph N M).Adj (-1, 0) (-1, 1) :=
    Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega) (0 : Fin M)⟩
  have h1N := fin_one_ne_zero hN; have h1M := fin_one_ne_zero hM
  have hm1N := fin_neg_one_ne_zero hN; have h1m1N := fin_one_ne_neg_one hN
  have hk01_le := defect_coopCount_le_two_of_mixed_le hpm h00C hk00.le h01D hlt01.le
  rcases eq_or_lt_of_le (greedyFixed_payoff_le_of_adj hfix h10F h10C (adj10_11 hM) h11D) with
      heq11 | hlt11
  · exact twoStep_flip_single_eq hN hM hpm hfix (0, 1) (0, 0) (1, 1) (1, 0)
      (by simp [empty_of_equal_mixed_edge hN hM hpm hfix hFmode h10F h10C (adj10_11 hM) h11D heq11])
      h10F (fun h ↦ h1N (congrArg Prod.fst h).symm) (adj00_01 hM).symm h01D h00C hlt01
      h11D (adj01_11 hN).symm (adj10_11 hM).symm h10C (not_adj_diag_one h1N h1M) heq11 hk01_le
  · rcases eq_or_lt_of_le (greedyFixed_payoff_le_of_adj hfix hm10F hm10C hm10_m11 hm11D) with
        heqm11 | hltm11
    · exact twoStep_flip_single_eq hN hM hpm hfix (0, 1) (0, 0) (-1, 1) (-1, 0)
        (by simp [empty_of_equal_mixed_edge
          hN hM hpm hfix hFmode hm10F hm10C hm10_m11 hm11D heqm11])
        hm10F (fun h ↦ hm1N (congrArg Prod.fst h).symm) (adj00_01 hM).symm h01D h00C hlt01
        hm11D (adj01_m11 hN).symm hm10_m11.symm hm10C (not_adj_diag_one hm1N h1M) heqm11 hk01_le
    · by_cases hboth : (-1, 1) ∉ F ∧ (1, 1) ∉ F
      · exact twoStep_flip_pair_three_hub hN hM hpm hfix (-1, 1) (1, 1) (-1, 0) (1, 0) (0, 1) (0, 0)
          (fun h ↦ h1m1N.symm (congrArg Prod.fst h)) hboth.1 hboth.2 h00F
          (fun h ↦ hm1N (congrArg Prod.fst h)) (fun h ↦ h1N (congrArg Prod.fst h))
          (fun h ↦ hm1N (congrArg Prod.fst h)) (fun h ↦ h1N (congrArg Prod.fst h))
          hm10_m11.symm hm10C hltm11 (adj10_11 hM).symm h10C hlt11
          h01D (adj01_m11 hN) (adj01_11 hN) (adj00_01 hM).symm h00C
      · have hFcd : F.card ≤ 1 ∧ DisjointEdgePayoffs pm := by
          rcases hFmode with hFe | h <;> [exact False.elim (hboth (by simp [hFe])); exact h]
        rcases (by by_contra hn; push Not at hn; exact hboth hn : (-1, 1) ∈ F ∨ (1, 1) ∈ F) with
            hm11_mem | h11_mem
        · exact exists_step_reduce_three_coop_m11F hN hM hpm hfix hF hFcd.1 hFcd.2
            hno12 hm11_mem h00C h10C hm10C h11D hm11D hlt01 hlt11
        · let ψ := SimpleGraph.toroidalGridNegFstIso N M; refine exists_twoStep_reduce_of_iso ψ ?_
          exact exists_step_reduce_three_coop_m11F hN hM hpm
            ((isGreedyFixed_map_iso pm hN hM ψ F S).mpr hfix) (map_iso_forall_D ψ hF)
            ((Finset.card_map _).trans_le hFcd.1) hFcd.2 (no12_map_iso pm ψ S hno12)
            (Finset.mem_map.mpr ⟨(1, 1), h11_mem, by simp [ψ]⟩)
            (by simpa [ψ] using h00C) (by simpa [ψ] using hm10C) (by simpa [ψ] using h10C)
            (by simpa [ψ] using hm11D) (by simpa [ψ] using h11D)
            (by rw [payoff_comp_iso_symm pm ψ, payoff_comp_iso_symm pm ψ]; simpa [ψ] using hlt01)
            (by rw [payoff_comp_iso_symm pm ψ, payoff_comp_iso_symm pm ψ]; simpa [ψ] using hltm11)

/-- Two-step $F$-CEG reduction gadget for $3$-cooperating-neighbor vertices (Step 3 of Prisoner's
Dilemma and Step 4 of Snowdrift): if `S` is greedy-fixed outside $\Omega^*$, has no unequal-payoff
mixed edge at a $1$- or $2$-neighbor cooperator, and either `F = ∅` or (`F.card ≤ 1` and
`DisjointEdgePayoffs pm`), then two valid $F$-CEG steps strictly decrease `coopCount`. -/
theorem exists_step_reduce_three_coop {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    {F : Finset (Fin N × Fin M)} {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm F S) (hF : ∀ w ∈ F, S w = Strategy.D)
    (hne_eq : S ∉ {s | IsEquilibriumEdgeConfig pm s}) (hno12 : ¬ ∃ u, S u = Strategy.C ∧
      (coopNeighborCount S u = 1 ∨ coopNeighborCount S u = 2) ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ S v = Strategy.D ∧
        payoff pm S u ≠ payoff pm S v)
    (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm)) :
    HasTwoStepReduce pm F S := by
  rw [Set.mem_ofPred_eq, isEquilibriumEdgeConfig_iff] at hne_eq; push Not at hne_eq
  obtain ⟨u', v'', hu'v', hneS, hneP⟩ := hne_eq
  obtain ⟨u, v, huv, huC, hvD, hne⟩ : ∃ u v,
      (SimpleGraph.toroidalGridGraph N M).Adj u v ∧
      S u = Strategy.C ∧ S v = Strategy.D ∧ payoff pm S u ≠ payoff pm S v := by
    cases hu' : S u' <;> cases hv' : S v'' <;> first
      | exact False.elim (hneS (hu'.trans hv'.symm))
      | exact ⟨u', v'', hu'v', hu', hv', hneP⟩ | exact ⟨v'', u', hu'v'.symm, hv', hu', hneP.symm⟩
  have huF : u ∉ F := fun h ↦ Strategy.noConfusion (huC.symm.trans (hF u h))
  have hk_lo := greedyFixed_one_le_coopNeighborCount hN hpm hfix huF huC
  have hk_hi := coopNeighborCount_le_three_of_adj_defect hN hM S huv hvD
  have hk3 : coopNeighborCount S u = 3 := by
    by_contra hne3; exact hno12 ⟨u, huC, by omega, v, huv, hvD, hne⟩
  obtain ⟨v', w, huv', hv'D, huw, hwC, hvw⟩ :=
    exists_orth_coop_defect_neighbors hN hM S u (by omega) (by omega)
  obtain rfl : v' = v := unique_defect_neighbor_of_coopCount_three hN hM S hk3 huv hvD huv' hv'D
  obtain ⟨N', M', _, _, hN', hM', φ, hu0, hv0, hw0⟩ :=
    exists_toroidalGridIso_frame_zero_one hN hM huv' huw hvw
  refine exists_twoStep_reduce_of_iso φ ?_
  set F' := F.map φ.toEquiv.toEmbedding; set S' := S ∘ φ.symm
  have hfix' := (isGreedyFixed_map_iso pm hN hM φ F S).mpr hfix
  have hF' := map_iso_forall_D φ hF; have hFmode' := map_iso_Fmode pm φ hFmode
  have hno12' := no12_map_iso pm φ S hno12
  have hφ00 : φ.symm (0, 0) = u := by rw [← hu0, φ.symm_apply_apply]
  have h00C : S' (0, 0) = Strategy.C := by simp [S', hφ00, huC]
  have h01D : S' (0, 1) = Strategy.D := by simp [S', ← hv0, hvD]
  have h10C : S' (1, 0) = Strategy.C := by simp [S', ← hw0, hwC]
  have hk00 : coopNeighborCount S' (0, 0) = 3 := by rwa [coopNeighborCount_comp_iso_symm φ, hφ00]
  have hm10C : S' (-1, 0) = Strategy.C := by
    have hc := coopNeighborCount_eq_four_neighbors hN' hM' S' (0, 0); rw [hk00] at hc
    cases h1 : S' (-1, 0) with
    | C => rfl | D => cases h2 : S' (0, -1) <;> simp [h10C, h01D, h1, h2] at hc
  have h00F : (0, 0) ∉ F' := fun h ↦ Strategy.noConfusion (h00C.symm.trans (hF' _ h))
  have h10F : (1, 0) ∉ F' := fun h ↦ Strategy.noConfusion (h10C.symm.trans (hF' _ h))
  have hm10F : (-1, 0) ∉ F' := fun h ↦ Strategy.noConfusion (hm10C.symm.trans (hF' _ h))
  have hlt01 : payoff pm S' (0, 1) < payoff pm S' (0, 0) :=
    lt_of_le_of_ne (greedyFixed_payoff_le_of_adj hfix' h00F h00C (adj00_01 hM') h01D)
      (by rw [payoff_comp_iso_symm pm φ, payoff_comp_iso_symm pm φ, hφ00, ← hv0,
            φ.symm_apply_apply]; exact hne.symm)
  cases hm11 : S' (-1, 1)
  · exact exists_step_reduce_three_coop_m11C hN' hM' hpm hfix' hF' hFmode'
      h00C h10C h01D hm11 hk00 hlt01
  · cases h11 : S' (1, 1)
    · let ψ := SimpleGraph.toroidalGridNegFstIso N' M'; refine exists_twoStep_reduce_of_iso ψ ?_
      exact exists_step_reduce_three_coop_m11C hN' hM' hpm
        ((isGreedyFixed_map_iso pm hN' hM' ψ F' S').mpr hfix')
        (map_iso_forall_D ψ hF') (map_iso_Fmode pm ψ hFmode')
        (by simpa [ψ] using h00C) (by simpa [ψ] using hm10C)
        (by simpa [ψ] using h01D) (by simpa [ψ] using h11)
        (by rw [coopNeighborCount_comp_iso_symm ψ]; simpa [ψ] using hk00)
        (by rw [payoff_comp_iso_symm pm ψ, payoff_comp_iso_symm pm ψ]; simpa [ψ] using hlt01)
    · exact exists_step_reduce_three_coop_bothD hN' hM' hpm hfix' hF' hFmode' hno12'
        h00C h10C hm10C h01D hm11 h11 h00F h10F hm10F hk00 hlt01

end ReductionGadgets

/-! ### 2. Uniform Finite-Time Reachability of $\Omega^*$ and Singleton-Fixed `{allD}` -/

section Reachability

private lemma finiteTimeReachable_of_twoStep_coopCount_lt (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) (F : Finset (Fin N × Fin M))
    (A₁ A₂ : Set (StrategyConfig N M)) (hallD : allD N M ∈ A₁)
    (hnot_allC : ∀ s ∈ A₂, s ∉ A₁ → s ≠ allC N M)
    (hinv : ∀ s ∈ A₂, ∀ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) → fixedCegStep pm F s c ∈ A₂)
    (hred : ∀ s ∈ A₂, s ∉ A₁ → IsGreedyFixed pm F s → HasTwoStepReduce pm F s) :
    FiniteTimeReachable pm F A₁ A₂ := by
  classical
  let V : StrategyConfig N M → ℕ := fun s ↦ if s ∈ A₁ then 0 else coopCount s
  have hB : 0 < N * M - 1 := by have h9 : 9 ≤ N * M := Nat.mul_le_mul hN hM; omega
  refine exists_finiteTimeReachable_of_strict_lyapunov pm hN hM F A₁ A₂ V (N * M - 1) hB
    (fun s hsA₂ ↦ by
      dsimp only [V]; split_ifs with hsA₁
      · omega
      · have := coopCount_le s
        have := (coopCount_eq_card_iff s).not.mpr (hnot_allC s hsA₂ hsA₁); omega)
    hinv fun s hsA₂ hsA₁ ↦ ?_
  have hs_pos : 0 < coopCount s := by
    have := (coopCount_eq_zero_iff s).not.mpr (by rintro rfl; exact hsA₁ hallD); omega
  have hVs_eq : V s = coopCount s := by simp [V, hsA₁]
  by_cases hfix : IsGreedyFixed pm F s
  · obtain ⟨c₀, c₁, hc₀, hc₁, hlt⟩ := hasTwoStepReduce_iff.mp (hred s hsA₂ hsA₁ hfix)
    refine ⟨2, by omega, by omega, fun t _ ↦ if t = 0 then c₀ else c₁,
      fun t _ u ↦ by by_cases ht : t = 0 <;> [simpa [ht] using hc₀ u; simpa [ht] using hc₁ u], ?_⟩
    change V (fixedCegStep pm F (fixedCegStep pm F s c₀) c₁) < V s
    rw [hVs_eq]; dsimp only [V]; split_ifs <;> omega
  · refine ⟨1, le_rfl, by omega, fun _ _ ↦ greedyDefectionControl pm s,
      fun _ _ u ↦ greedyDefectionControl_adj pm hN hM s u, ?_⟩
    change V (fixedCegStep pm F s (greedyDefectionControl pm s)) < V s
    have hlt := fixedCegStep_greedy_coopCount_lt_of_ne pm hN hM hpm F s
      (isGreedyFixed_iff.not.mp hfix)
    rw [hVs_eq]; dsimp only [V]; split_ifs <;> omega

private lemma hasTwoStepReduce_of_ne_equilibrium (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)}
    {s : StrategyConfig N M} (hfix : IsGreedyFixed pm F s) (hF : ∀ w ∈ F, s w = Strategy.D)
    (hFc : F.card ≤ 1) (hne_eq : s ∉ {s' | IsEquilibriumEdgeConfig pm s'})
    (hFmode : F = ∅ ∨ (F.card ≤ 1 ∧ DisjointEdgePayoffs pm)) : HasTwoStepReduce pm F s := by
  by_cases h1 : ∃ u, s u = Strategy.C ∧ coopNeighborCount s u = 1 ∧
      ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ s v = Strategy.D ∧
        payoff pm s u ≠ payoff pm s v
  · exact exists_step_reduce_one_coop hN hM hpm hfix hF hFc h1
  · by_cases h2 : ∃ u, s u = Strategy.C ∧ coopNeighborCount s u = 2 ∧
        ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ s v = Strategy.D ∧
          payoff pm s u ≠ payoff pm s v
    · exact exists_step_reduce_two_coop hN hM hpm hfix hF hFc h2
    · exact exists_step_reduce_three_coop hN hM hpm hfix hF hne_eq (by
        rintro ⟨u, huC, hk1 | hk2, rest⟩ <;>
          [exact h1 ⟨u, huC, hk1, rest⟩; exact h2 ⟨u, huC, hk2, rest⟩])
        hFmode

/-- Under `IsConvergentPayoff` on an $N \times M$ toroidal grid with $N, M \ge 3$, the equilibrium
edge-configuration set $\Omega^*$ (`{s | IsEquilibriumEdgeConfig pm s}`) is uniformly finite-time
reachable from all initial configurations under uncontrolled CEG (`F = ∅`). -/
theorem finiteTimeReachable_equilibrium_of_convergent (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) :
    FiniteTimeReachable pm ∅ {s : StrategyConfig N M | IsEquilibriumEdgeConfig pm s} Set.univ := by
  refine finiteTimeReachable_of_twoStep_coopCount_lt pm hN hM hpm ∅
    {s | IsEquilibriumEdgeConfig pm s} Set.univ (isEquilibriumEdgeConfig_allD pm N M)
    (by rintro _ _ hs rfl; exact hs (isEquilibriumEdgeConfig_allC pm N M))
    (fun _ _ _ _ ↦ trivial) fun s _ hs hfix ↦ ?_
  have hF : ∀ w ∈ (∅ : Finset (Fin N × Fin M)), s w = Strategy.D :=
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  exact hasTwoStepReduce_of_ne_equilibrium pm hN hM hpm hfix hF (by simp) hs (Or.inl rfl)

private lemma exists_mixed_edge_of_ne_allD {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (s : StrategyConfig N M) (w₀ : Fin N × Fin M) (hsw₀ : s w₀ = Strategy.D)
    (hne_allD : s ≠ allD N M) :
    ∃ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧ s u = Strategy.C ∧ s v = Strategy.D := by
  have hexC : ∃ u₀, s u₀ = Strategy.C := by
    by_contra hn; push Not at hn; apply hne_allD; funext x
    cases hx : s x <;> [exact False.elim (hn x hx); simp [allD_apply]]
  obtain ⟨u₀, hu₀C⟩ := hexC; obtain ⟨p⟩ := SimpleGraph.connected_toroidalGridGraph hN hM u₀ w₀
  have hex_edge : ∀ {x y : Fin N × Fin M}, (SimpleGraph.toroidalGridGraph N M).Walk x y →
      s x ≠ s y → ∃ a b, (SimpleGraph.toroidalGridGraph N M).Adj a b ∧ s a ≠ s b := by
    intro x y q; induction q with
    | nil => intro h; exact False.elim (h rfl)
    | @cons a b c hab _ ih =>
      intro hne_ac; by_cases hsb : s a = s b <;> [exact ih (hsb ▸ hne_ac); exact ⟨a, b, hab, hsb⟩]
  obtain ⟨a, b, hab, hne_ab⟩ := hex_edge p (by rw [hu₀C, hsw₀]; exact Strategy.noConfusion)
  cases ha : s a <;> cases hb : s b <;> first
    | exact False.elim (hne_ab (ha.trans hb.symm))
    | exact ⟨a, b, hab, ha, hb⟩ | exact ⟨b, a, hab.symm, hb, ha⟩

/-- Under `IsConvergentPayoff` and `DisjointEdgePayoffs` on an $N \times M$ toroidal grid with
$N, M \ge 3$, fixing a single defector `w₀` (`F = {w₀}`) makes total defection `{allD N M}`
uniformly finite-time reachable from all configurations in `{s | s w₀ = Strategy.D}`. -/
theorem finiteTimeReachable_allD_of_singleton_fixed (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) (hdisj : DisjointEdgePayoffs pm)
    (w₀ : Fin N × Fin M) :
    FiniteTimeReachable pm {w₀} {allD N M} {s | s w₀ = Strategy.D} := by
  refine finiteTimeReachable_of_twoStep_coopCount_lt pm hN hM hpm {w₀}
    {allD N M} {s | s w₀ = Strategy.D} rfl
    (by rintro s hsw₀ _ rfl; rw [Set.mem_ofPred_eq] at hsw₀
        exact Strategy.noConfusion ((allC_apply N M w₀).symm.trans hsw₀))
    (fun s hsw₀ c _ ↦ by
      rw [Set.mem_ofPred_eq] at hsw₀ ⊢
      rw [fixedCegStep_apply, ite_eq_left (Finset.mem_singleton_self w₀)]; exact hsw₀)
    fun s hsw₀ hne_allD hfix ↦ ?_
  rw [Set.mem_ofPred_eq] at hsw₀
  have hF : ∀ w ∈ ({w₀} : Finset (Fin N × Fin M)), s w = Strategy.D :=
    fun w hw ↦ (Finset.mem_singleton.mp hw) ▸ hsw₀
  have hFcard : ({w₀} : Finset (Fin N × Fin M)).card ≤ 1 := by simp
  refine hasTwoStepReduce_of_ne_equilibrium pm hN hM hpm hfix hF hFcard ?_ (Or.inr ⟨hFcard, hdisj⟩)
  rw [Set.mem_ofPred_eq, isEquilibriumEdgeConfig_iff]; intro heq
  obtain ⟨u, v, huv, huC, hvD⟩ :=
    exists_mixed_edge_of_ne_allD (by omega : 1 ≤ N) (by omega : 1 ≤ M) s w₀ hsw₀ hne_allD
  have huF : u ∉ ({w₀} : Finset (Fin N × Fin M)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact Strategy.noConfusion (huC.symm.trans hsw₀)
  have hku_hi := coopNeighborCount_le_three_of_adj_defect hN hM s huv hvD
  have heq_pay := heq u v huv (by rw [huC, hvD]; exact Strategy.noConfusion)
  exact mixed_edge_payoff_ne_of_disjoint hdisj huC
    (greedyFixed_one_le_coopNeighborCount hN hpm hfix huF huC) hku_hi
    hvD (one_le_coopNeighborCount_of_adj_coop s huv huC)
    (defect_coopCount_le_two_of_mixed_le hpm huC hku_hi hvD heq_pay.symm.le) heq_pay

end Reachability

end Papers.arxiv_2306_16628
