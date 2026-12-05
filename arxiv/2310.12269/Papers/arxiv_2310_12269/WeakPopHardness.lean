module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.SMTIHardness
public import Papers.arxiv_2310_12269.WeakPopGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of Maximum Weakly-Popular Matchings with One-Sided Ties (Section 3, Theorem 2)

Formalization of Claims 1 and 2 and Theorem 2 (`thm:NPc`, `main.tex:242-289`) of Gergely Csáji
and Frederik Glitzner, "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection
to Stable Matchings" (`arXiv:2310.12269`).

Composing the polynomial-time reduction `MaxSMTI_OneSided ≤_p MaxWeakPM_OneSided` with the
unconditional NP-hardness of `MaxSMTI_OneSided` from `SMTIHardness.lean` yields an unconditional
`Cslib.Complexity.NPHard` proof for `MaxWeakPM_OneSided` under standard Lean axioms.

This module also includes `claim1_literal_counterexample`, demonstrating that Claim 1
(`main.tex:254`) cannot be stated with exact equality $|M| = n - l$ (for $n = 1, l = 1$,
$M' = \{(u_1, z_1)\}$ is weakly-popular of size $2n - l = 1$, whereas every stable matching in
$I$ has size $1 > 0 = n - l$); the sharp inequality $|M| \ge n - l$ proved in `thm2_claim1`
matches the proof in `main.tex:257` and suffices for Theorem 2.

## Main definitions

* `Papers.arxiv_2310_12269.addZGadget`: algebraic construction $I \mapsto I'$ adding
  $(z_u, z'_u)$ gadgets for every $u \in U$ (`main.tex:249`).
* `Papers.arxiv_2310_12269.thm2Reduce`: polynomial-time computable discrete reduction
  `DiscretePrefInstance × ℕ → DiscretePrefInstance × ℕ`.

## Main results

* `Papers.arxiv_2310_12269.claim1_literal_counterexample`: refutation of exact size $n - l$
  in literal Claim 1 (`main.tex:254`).
* `Papers.arxiv_2310_12269.thm2_claim1`: Claim 1 (sharp `≥` form, `main.tex:253-269`).
* `Papers.arxiv_2310_12269.thm2_claim2`: Claim 2 (sharp `≥` form, `main.tex:271-286`).
* `Papers.arxiv_2310_12269.polyTimeReducible_maxSMTI_maxWeakPM_oneSided`:
  `MaxSMTI_OneSided ≤_p MaxWeakPM_OneSided`.
* `Papers.arxiv_2310_12269.theorem_weak_pop_npHard`: **Theorem 2** (`thm:NPc`,
  `main.tex:242-245`), unconditional NP-hardness of `MaxWeakPM_OneSided`.
-/

open Finset Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Claim 2 (`main.tex:271-286`, sharp `≥` form) -/

/-- **Claim 2 (sharp form)** (`main.tex:271-286`): If $M$ is a weakly stable matching in $I$,
then `addZGadget I` admits a weakly-popular matching $M'$ of cardinality $|M| + |U|$
(so $|M| \ge |U| - l \implies |M'| \ge 2|U| - l$). -/
theorem thm2_claim2 {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    {I : PrefInstance U W E} (hacc : I.StrictAcceptable)
    {M : Finset E} (hMstab : I.IsWeaklyStable M) :
    ∃ M' : Finset (E ⊕ U ⊕ U),
      (addZGadget I).IsWeaklyPopular M' ∧ M'.card = M.card + Fintype.card U := by
  classical
  let G' := addZGadget I
  have hM := hMstab.isMatching
  let Um : Finset U := Finset.univ.filter fun u => I.graph.MatchedU M u
  let Uu : Finset U := Finset.univ.filter fun u => ¬ I.graph.MatchedU M u
  let M' : Finset (E ⊕ U ⊕ U) :=
    M.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Um.map ⟨fun u => Sum.inr (Sum.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩ ∪
       Uu.map ⟨fun u => Sum.inr (Sum.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩)
  have hM'_mem_inl : ∀ e : E, Sum.inl e ∈ M' ↔ e ∈ M := fun e => by simp [M']
  have hM'_mem_uz : ∀ u : U, Sum.inr (Sum.inl u) ∈ M' ↔ ¬ I.graph.MatchedU M u := by
    intro u; constructor
    · intro h
      simp only [M', Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, ha, h⟩
      · cases h
      · cases h
      · have : a = u := Sum.inl.inj (Sum.inr.inj h); subst this; exact (Finset.mem_filter.1 ha).2
    · intro h
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_map.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩, rfl⟩))
  have hM'_mem_zz : ∀ u : U, Sum.inr (Sum.inr u) ∈ M' ↔ I.graph.MatchedU M u := by
    intro u; constructor
    · intro h
      simp only [M', Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨a, ha, h⟩ | ⟨_, _, h⟩
      · cases h
      · have : a = u := Sum.inr.inj (Sum.inr.inj h); subst this; exact (Finset.mem_filter.1 ha).2
      · cases h
    · intro h
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_map.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩, rfl⟩))
  have hCardM' : M'.card = M.card + Fintype.card U := by
    have hd1 : Disjoint (M.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Um.map ⟨fun u => Sum.inr (Sum.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩ ∪
         Uu.map ⟨fun u => Sum.inr (Sum.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rcases Finset.mem_map.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.1 h2 with h2 | h2 <;>
        (rcases Finset.mem_map.1 h2 with ⟨_, _, hEq⟩; cases hEq)
    have hd2 : Disjoint
        (Um.map ⟨fun u => (Sum.inr (Sum.inr u) : E ⊕ U ⊕ U),
          fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩)
        (Uu.map ⟨fun u => (Sum.inr (Sum.inl u) : E ⊕ U ⊕ U),
          fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rcases Finset.mem_map.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 h2 with ⟨_, _, hEq⟩
      cases hEq
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_map, Finset.card_map, Finset.card_map]
    have hsplit : Um.card + Uu.card = Fintype.card U := by
      simpa [Um, Uu] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset U)) (p := fun u => I.graph.MatchedU M u)
    omega
  have hM' : G'.graph.IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ hu
      rcases d₁ with e₁ | u₁ | u₁ <;> rcases d₂ with e₂ | u₂ | u₂
      · exact congrArg Sum.inl (hM.uEnd_inj e₁ ((hM'_mem_inl e₁).1 h₁) e₂ ((hM'_mem_inl e₂).1 h₂)
          (Sum.inl.inj hu))
      · exfalso
        have hEq : I.graph.uEnd e₁ = u₂ := Sum.inl.inj hu
        exact ((hM'_mem_uz u₂).1 h₂) (BipartiteGraph.matchedU_iff.2 ⟨e₁, (hM'_mem_inl e₁).1 h₁,
          hEq⟩)
      · cases hu
      · exfalso
        have hEq : I.graph.uEnd e₂ = u₁ := (Sum.inl.inj hu).symm
        exact ((hM'_mem_uz u₁).1 h₁) (BipartiteGraph.matchedU_iff.2 ⟨e₂, (hM'_mem_inl e₂).1 h₂,
          hEq⟩)
      · exact congrArg (fun u => Sum.inr (Sum.inl u)) (Sum.inl.inj hu)
      · cases hu
      · cases hu
      · cases hu
      · exact congrArg (fun u => Sum.inr (Sum.inr u)) (Sum.inr.inj hu)
    · intro d₁ h₁ d₂ h₂ hw
      rcases d₁ with e₁ | u₁ | u₁ <;> rcases d₂ with e₂ | u₂ | u₂
      · exact congrArg Sum.inl (hM.wEnd_inj e₁ ((hM'_mem_inl e₁).1 h₁) e₂ ((hM'_mem_inl e₂).1 h₂)
          (Sum.inl.inj hw))
      · cases hw
      · cases hw
      · cases hw
      · exact congrArg (fun u => Sum.inr (Sum.inl u)) (Sum.inr.inj hw)
      · exfalso
        have hEq : u₁ = u₂ := Sum.inr.inj hw
        subst hEq
        exact ((hM'_mem_uz u₁).1 h₁) ((hM'_mem_zz u₁).1 h₂)
      · cases hw
      · exfalso
        have hEq : u₁ = u₂ := Sum.inr.inj hw
        subst hEq
        exact ((hM'_mem_uz u₁).1 h₂) ((hM'_mem_zz u₁).1 h₁)
      · exact congrArg (fun u => Sum.inr (Sum.inr u)) (Sum.inr.inj hw)
  -- Partner formulas in `M'`.
  have hpU_inl_m : ∀ {u : U} {e : E}, I.graph.partnerU M u = some e →
      G'.graph.partnerU M' (.inl u) = some (.inl e) := by
    intro u e hp
    have he := (I.graph.partnerU_eq_some_iff hM).1 hp
    exact (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_mem_inl e).2 he.1, congrArg Sum.inl he.2⟩
  have hpU_inl_u : ∀ {u : U}, ¬ I.graph.MatchedU M u →
      G'.graph.partnerU M' (.inl u) = some (.inr (.inl u)) := by
    intro u hnu
    exact (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_mem_uz u).2 hnu, rfl⟩
  have hpW_inl : ∀ w : W, G'.graph.partnerW M' (.inl w) =
    Option.map Sum.inl (I.graph.partnerW M w) := by
    intro w
    cases hp : I.graph.partnerW M w with
    | none =>
      rw [Option.map_none, G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
      rintro ⟨d, hd, hdw⟩
      rcases d with e | _ | _
      · exact (I.graph.partnerW_eq_none_iff.1 hp)
          (BipartiteGraph.matchedW_iff.2 ⟨e, (hM'_mem_inl e).1 hd, Sum.inl.inj hdw⟩)
      · cases hdw
      · cases hdw
    | some e =>
      rw [Option.map_some, (G'.graph.partnerW_eq_some_iff hM')]
      have he := (I.graph.partnerW_eq_some_iff hM).1 hp
      exact ⟨(hM'_mem_inl e).2 he.1, congrArg Sum.inl he.2⟩
  -- Prove `G'.IsWeaklyPopular M'`.
  refine ⟨M', ⟨hM', fun N' hN' => ?_⟩, hCardM'⟩
  -- Split `deltaVoteWeak` into gadget votes + original `U` votes + original `W` votes.
  rw [G'.deltaVoteWeak_eq_sum_add, Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- (1) Every gadget pair `(z'_u, z_u)` contributes ≥ 0.
  have hGadget : 0 ≤ (∑ u : U, G'.voteWeakU M' N' (.inr u)) +
      (∑ u : U, G'.voteWeakW M' N' (.inr u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun u _ => ?_
    by_cases hum : I.graph.MatchedU M u
    · have hpz' : G'.graph.partnerU M' (.inr u) = some (.inr (.inr u)) :=
        (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_mem_zz u).2 hum, rfl⟩
      have hpz : G'.graph.partnerW M' (.inr u) = some (.inr (.inr u)) :=
        (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_mem_zz u).2 hum, rfl⟩
      by_cases hzz : Sum.inr (Sum.inr u) ∈ N'
      · have hnz' : G'.graph.partnerU N' (.inr u) = some (.inr (.inr u)) :=
          (G'.graph.partnerU_eq_some_iff hN').2 ⟨hzz, rfl⟩
        have hnz : G'.graph.partnerW N' (.inr u) = some (.inr (.inr u)) :=
          (G'.graph.partnerW_eq_some_iff hN').2 ⟨hzz, rfl⟩
        rw [G'.voteWeakU_eq_zero_of_eq (hpz'.trans hnz'.symm),
            G'.voteWeakW_eq_zero_of_eq (hpz.trans hnz.symm)]; omega
      · have hnz' : G'.graph.partnerU N' (.inr u) = none := by
          rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdx⟩
          rcases d with _ | _ | v <;> [cases hdx; cases hdx; (cases hdx; exact hzz hd)]
        have hvz' : G'.voteWeakU M' N' (.inr u) = 1 := by
          apply G'.voteWeakU_eq_one (by rw [hpz', hnz']; simp)
          rw [hpz', hnz', PrefInstance.valOptU_some, PrefInstance.valOptU_none]
          change (-1 : ℝ) ≤ 1; norm_num
        have hvz := G'.neg_one_le_voteWeakW M' N' (.inr u)
        omega
    · have hpz' : G'.graph.partnerU M' (.inr u) = none := by
        rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdx⟩
        rcases d with _ | _ | v
        · cases hdx
        · cases hdx
        · cases hdx; exact hum ((hM'_mem_zz u).1 hd)
      have hpz : G'.graph.partnerW M' (.inr u) = some (.inr (.inl u)) :=
        (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_mem_uz u).2 hum, rfl⟩
      by_cases huz : Sum.inr (Sum.inl u) ∈ N'
      · have hnz : G'.graph.partnerW N' (.inr u) = some (.inr (.inl u)) :=
          (G'.graph.partnerW_eq_some_iff hN').2 ⟨huz, rfl⟩
        have hnz' : G'.graph.partnerU N' (.inr u) = none := by
          rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdx⟩
          rcases d with _ | _ | v
          · cases hdx
          · cases hdx
          · cases hdx; exact Sum.inl_ne_inr (Sum.inr.inj (hN'.wEnd_inj _ huz _ hd rfl))
        rw [G'.voteWeakU_eq_zero_of_eq (hpz'.trans hnz'.symm),
            G'.voteWeakW_eq_zero_of_eq (hpz.trans hnz.symm)]; omega
      · have hvz : G'.voteWeakW M' N' (.inr u) = 1 := by
          apply G'.voteWeakW_eq_one
          · intro hEq; exact huz ((G'.graph.partnerW_eq_some_iff hN').1 (hEq.symm.trans hpz)).1
          · rw [hpz, PrefInstance.valOptW_some]
            cases hnz : G'.graph.partnerW N' (.inr u) with
            | none => rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 2; norm_num
            | some d =>
              rw [PrefInstance.valOptW_some]
              rcases d with _ | _ | _
              · have := ((G'.graph.partnerW_eq_some_iff hN').1 hnz).2; cases this
              · exact le_rfl
              · change (1 : ℝ) ≤ 2; norm_num
        have hvz' := G'.neg_one_le_voteWeakU M' N' (.inr u)
        omega
  -- Original edges `N₀` in `N'`, plus double-counting sets `A, B₁, B₂, X`.
  let N₀ : Finset E := Finset.univ.filter fun e => Sum.inl e ∈ N'
  have hN₀_mem : ∀ e, e ∈ N₀ ↔ Sum.inl e ∈ N' := fun e => by simp [N₀]
  have hN₀ : I.graph.IsMatching N₀ := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      exact Sum.inl.inj (hN'.uEnd_inj (.inl e₁) ((hN₀_mem e₁).1 h₁) (.inl e₂) ((hN₀_mem e₂).1 h₂)
        (congrArg Sum.inl hu))
    · intro e₁ h₁ e₂ h₂ hw
      exact Sum.inl.inj (hN'.wEnd_inj (.inl e₁) ((hN₀_mem e₁).1 h₁) (.inl e₂) ((hN₀_mem e₂).1 h₂)
        (congrArg Sum.inl hw))
  let A : Finset U := Finset.univ.filter fun u => I.graph.MatchedU M u ∧ Sum.inr (Sum.inl u) ∈ N'
  let B₁ : Finset E := N₀.filter fun e => I.graph.MatchedU M (I.graph.uEnd e)
  let B₂ : Finset E := N₀.filter fun e => ¬ I.graph.MatchedU M (I.graph.uEnd e)
  let X : Finset W := Finset.univ.filter fun w => I.graph.MatchedW M w ∧ ¬ I.graph.MatchedW N₀ w
  -- (2) On every edge `e ∈ N₀`, `voteWeakU (uEnd e) + voteWeakW (wEnd e) ≥ if e ∈ B₂ then 1 else
  -- 0`.
  have hEdgesN₀ : (B₂.card : ℤ) ≤
      ∑ e ∈ N₀, (G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) +
        G'.voteWeakW M' N' (.inl (I.graph.wEnd e))) := by
    have hpt : ∀ e ∈ N₀, (if e ∈ B₂ then (1 : ℤ) else 0) ≤
        G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) +
          G'.voteWeakW M' N' (.inl (I.graph.wEnd e)) := by
      intro e heN₀
      have heN' : Sum.inl e ∈ N' := (hN₀_mem e).1 heN₀
      have hnu : G'.graph.partnerU N' (.inl (I.graph.uEnd e)) = some (.inl e) :=
        (G'.graph.partnerU_eq_some_iff hN').2 ⟨heN', rfl⟩
      have hnw : G'.graph.partnerW N' (.inl (I.graph.wEnd e)) = some (.inl e) :=
        (G'.graph.partnerW_eq_some_iff hN').2 ⟨heN', rfl⟩
      by_cases heB₂ : e ∈ B₂
      · simp only [heB₂, ↓reduceIte]
        have hnuM : ¬ I.graph.MatchedU M (I.graph.uEnd e) := (Finset.mem_filter.1 heB₂).2
        have hvu : G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) = 1 := by
          apply G'.voteWeakU_eq_one
          · rw [hpU_inl_u hnuM, hnu]; simp
          · rw [hpU_inl_u hnuM, hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            exact le_of_lt (valU_lt_topValU I e)
        have hvw : 0 ≤ G'.voteWeakW M' N' (.inl (I.graph.wEnd e)) := by
          by_cases hlt : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) <
              I.valW e
          · exfalso
            have heNotM : e ∉ M := fun hm => hnuM (BipartiteGraph.matchedU_iff.2 ⟨e, hm, rfl⟩)
            apply hMstab.no_blocking e
            refine ⟨heNotM, ?_, hlt⟩
            rw [I.graph.partnerU_eq_none_iff.2 hnuM, PrefInstance.valOptU_none]
            exact hacc.1 e
          · by_cases heqW : G'.graph.partnerW M' (.inl (I.graph.wEnd e)) =
                G'.graph.partnerW N' (.inl (I.graph.wEnd e))
            · rw [G'.voteWeakW_eq_zero_of_eq heqW]
            · have h1 : G'.voteWeakW M' N' (.inl (I.graph.wEnd e)) = 1 := by
                apply G'.voteWeakW_eq_one heqW
                rw [hpW_inl, hnw, PrefInstance.valOptW_some]
                cases hpw : I.graph.partnerW M (I.graph.wEnd e) with
                | none =>
                  rw [hpw, PrefInstance.valOptW_none] at hlt
                  rw [Option.map_none, PrefInstance.valOptW_none]
                  exact le_of_not_gt hlt
                | some f =>
                  rw [hpw, PrefInstance.valOptW_some] at hlt
                  rw [Option.map_some, PrefInstance.valOptW_some]
                  exact le_of_not_gt hlt
              omega
        omega
      · simp only [heB₂, ↓reduceIte]
        have hum : I.graph.MatchedU M (I.graph.uEnd e) := by
          by_contra h; exact heB₂ (Finset.mem_filter.2 ⟨heN₀, h⟩)
        obtain ⟨eu, heuM, heuu⟩ := BipartiteGraph.matchedU_iff.1 hum
        have hpuM : I.graph.partnerU M (I.graph.uEnd e) = some eu :=
          (I.graph.partnerU_eq_some_iff hM).2 ⟨heuM, heuu⟩
        have hpuM' := hpU_inl_m hpuM
        by_cases heM : e ∈ M
        · have hEq : eu = e := hM.uEnd_inj eu heuM e heM heuu
          subst eu
          have hpwM : I.graph.partnerW M (I.graph.wEnd e) = some e :=
            (I.graph.partnerW_eq_some_iff hM).2 ⟨heM, rfl⟩
          rw [G'.voteWeakU_eq_zero_of_eq (hpuM'.trans hnu.symm),
              G'.voteWeakW_eq_zero_of_eq ((hpW_inl _).trans (by rw [hpwM, hnw]; rfl))]
          omega
        · have hneU : G'.graph.partnerU M' (.inl (I.graph.uEnd e)) ≠
              G'.graph.partnerU N' (.inl (I.graph.uEnd e)) := by
            rw [hpuM', hnu]; intro h; exact heM (Sum.inl.inj (Option.some.inj h) ▸ heuM)
          have hneW : G'.graph.partnerW M' (.inl (I.graph.wEnd e)) ≠
              G'.graph.partnerW N' (.inl (I.graph.wEnd e)) := by
            rw [hpW_inl, hnw]
            cases hpw : I.graph.partnerW M (I.graph.wEnd e) with
            | none => simp
            | some f =>
              simp only [Option.map_some, ne_eq, Option.some.injEq, Sum.inl.injEq]
              intro h; exact heM (h ▸ ((I.graph.partnerW_eq_some_iff hM).1 hpw).1)
          by_cases huLt : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) <
              I.valU e
          · by_cases hwLt : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) <
                I.valW e
            · exact False.elim (hMstab.no_blocking e ⟨heM, huLt, hwLt⟩)
            · have hvw : G'.voteWeakW M' N' (.inl (I.graph.wEnd e)) = 1 := by
                apply G'.voteWeakW_eq_one hneW
                rw [hpW_inl, hnw, PrefInstance.valOptW_some]
                cases hpw : I.graph.partnerW M (I.graph.wEnd e) with
                | none =>
                  rw [hpw, PrefInstance.valOptW_none] at hwLt
                  rw [Option.map_none, PrefInstance.valOptW_none]; exact le_of_not_gt hwLt
                | some f =>
                  rw [hpw, PrefInstance.valOptW_some] at hwLt
                  rw [Option.map_some, PrefInstance.valOptW_some]; exact le_of_not_gt hwLt
              have hvu := G'.neg_one_le_voteWeakU M' N' (.inl (I.graph.uEnd e))
              omega
          · have hvu : G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) = 1 := by
              apply G'.voteWeakU_eq_one hneU
              rw [hpuM', hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
              rw [hpuM, PrefInstance.valOptU_some] at huLt
              exact le_of_not_gt huLt
            have hvw := G'.neg_one_le_voteWeakW M' N' (.inl (I.graph.wEnd e))
            omega
    calc (B₂.card : ℤ)
        = ∑ e ∈ N₀, (if e ∈ B₂ then (1 : ℤ) else 0) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
            (Finset.filter_subset _ _)]
      _ ≤ ∑ e ∈ N₀, (G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) +
            G'.voteWeakW M' N' (.inl (I.graph.wEnd e))) := Finset.sum_le_sum hpt
  -- (3) Unmatched-in-`N₀` vertices of `U`: sum ≥ -(A.card : ℤ).
  let U_mN₀ : Finset U := N₀.image I.graph.uEnd
  let U_uN₀ : Finset U := Finset.univ.filter fun u => ¬ I.graph.MatchedU N₀ u
  have hU_mN₀_eq : U_mN₀ = Finset.univ.filter fun u => I.graph.MatchedU N₀ u := by
    ext u; simp [U_mN₀, BipartiteGraph.matchedU_iff]
  have hA_sub : A ⊆ U_uN₀ := by
    intro u hu
    obtain ⟨_, _, huz⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ u, ?_⟩
    rw [BipartiteGraph.matchedU_iff]
    rintro ⟨e, he, heu⟩
    have hEq := hN'.uEnd_inj (.inl e) ((hN₀_mem e).1 he) (.inr (.inl u)) huz (congrArg Sum.inl heu)
    cases hEq
  have hU_unm : -(A.card : ℤ) ≤ ∑ u ∈ U_uN₀, G'.voteWeakU M' N' (.inl u) := by
    have hpt : ∀ u ∈ U_uN₀, (if u ∈ A then (-1 : ℤ) else 0) ≤ G'.voteWeakU M' N' (.inl u) := by
      intro u hu
      by_cases huA : u ∈ A
      · simp only [huA, ↓reduceIte]; exact G'.neg_one_le_voteWeakU M' N' (.inl u)
      · simp only [huA, ↓reduceIte]
        have hnuN₀ : ¬ I.graph.MatchedU N₀ u := (Finset.mem_filter.1 hu).2
        by_cases hum : I.graph.MatchedU M u
        · obtain ⟨eu, heuM, heuu⟩ := BipartiteGraph.matchedU_iff.1 hum
          have hpuM' := hpU_inl_m ((I.graph.partnerU_eq_some_iff hM).2 ⟨heuM, heuu⟩)
          have hnuN' : G'.graph.partnerU N' (.inl u) = none := by
            rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdx⟩
            rcases d with f | v | _
            · exact hnuN₀ (BipartiteGraph.matchedU_iff.2 ⟨f, (hN₀_mem f).2 hd, Sum.inl.inj hdx⟩)
            · have hv : v = u := Sum.inl.inj hdx; subst v
              exact huA (Finset.mem_filter.2
                ⟨Finset.mem_univ u, BipartiteGraph.matchedU_iff.2 ⟨eu, heuM, heuu⟩, hd⟩)
            · cases hdx
          have h1 : G'.voteWeakU M' N' (.inl u) = 1 := by
            apply G'.voteWeakU_eq_one (by rw [hpuM', hnuN']; simp)
            rw [hpuM', hnuN', PrefInstance.valOptU_some, PrefInstance.valOptU_none]
            change I.emptyU u ≤ I.valU eu
            rw [← heuu]; exact le_of_lt (hacc.1 eu)
          omega
        · have hpuM' := hpU_inl_u hum
          by_cases huz : Sum.inr (Sum.inl u) ∈ N'
          · have hnuN' : G'.graph.partnerU N' (.inl u) = some (.inr (.inl u)) :=
              (G'.graph.partnerU_eq_some_iff hN').2 ⟨huz, rfl⟩
            rw [G'.voteWeakU_eq_zero_of_eq (hpuM'.trans hnuN'.symm)]
          · have hnuN' : G'.graph.partnerU N' (.inl u) = none := by
              rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdx⟩
              rcases d with f | v | _
              · exact hnuN₀ (BipartiteGraph.matchedU_iff.2 ⟨f, (hN₀_mem f).2 hd, Sum.inl.inj hdx⟩)
              · have hv : v = u := Sum.inl.inj hdx; subst hv; exact huz hd
              · cases hdx
            have h1 : G'.voteWeakU M' N' (.inl u) = 1 := by
              apply G'.voteWeakU_eq_one (by rw [hpuM', hnuN']; simp)
              rw [hpuM', hnuN', PrefInstance.valOptU_some, PrefInstance.valOptU_none]
              exact le_of_lt (lt_of_le_of_lt (I.emptyU_nonpos u) (zero_lt_topValU I))
            omega
    calc -(A.card : ℤ)
        = ∑ u ∈ U_uN₀, (if u ∈ A then (-1 : ℤ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA_sub]; simp
      _ ≤ ∑ u ∈ U_uN₀, G'.voteWeakU M' N' (.inl u) := Finset.sum_le_sum hpt
  -- (4) Unmatched-in-`N₀` vertices of `W`: sum ≥ (X.card : ℤ).
  let W_mN₀ : Finset W := N₀.image I.graph.wEnd
  let W_uN₀ : Finset W := Finset.univ.filter fun w => ¬ I.graph.MatchedW N₀ w
  have hW_mN₀_eq : W_mN₀ = Finset.univ.filter fun w => I.graph.MatchedW N₀ w := by
    ext w; simp [W_mN₀, BipartiteGraph.matchedW_iff]
  have hX_sub : X ⊆ W_uN₀ := fun w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ w, (Finset.mem_filter.1 hw).2.2⟩
  have hW_unm : (X.card : ℤ) ≤ ∑ w ∈ W_uN₀, G'.voteWeakW M' N' (.inl w) := by
    have hpt : ∀ w ∈ W_uN₀, (if w ∈ X then (1 : ℤ) else 0) ≤ G'.voteWeakW M' N' (.inl w) := by
      intro w hw
      have hnwN₀ : ¬ I.graph.MatchedW N₀ w := (Finset.mem_filter.1 hw).2
      have hnwN' : G'.graph.partnerW N' (.inl w) = none := by
        rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]; rintro ⟨d, hd, hdy⟩
        rcases d with f | _ | _
        · exact hnwN₀ (BipartiteGraph.matchedW_iff.2 ⟨f, (hN₀_mem f).2 hd, Sum.inl.inj hdy⟩)
        · cases hdy
        · cases hdy
      by_cases hwX : w ∈ X
      · simp only [hwX, ↓reduceIte]
        obtain ⟨ew, hewM, heww⟩ := BipartiteGraph.matchedW_iff.1 (Finset.mem_filter.1 hwX).2.1
        have hpwM' : G'.graph.partnerW M' (.inl w) = some (.inl ew) := by
          rw [hpW_inl, (I.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww⟩]; rfl
        have h1 : G'.voteWeakW M' N' (.inl w) = 1 := by
          apply G'.voteWeakW_eq_one (by rw [hpwM', hnwN']; simp)
          rw [hpwM', hnwN', PrefInstance.valOptW_some, PrefInstance.valOptW_none]
          change I.emptyW w ≤ I.valW ew
          rw [← heww]; exact le_of_lt (hacc.2 ew)
        omega
      · simp only [hwX, ↓reduceIte]
        have hnwM : ¬ I.graph.MatchedW M w := fun hm =>
          hwX (Finset.mem_filter.2 ⟨Finset.mem_univ w, hm, hnwN₀⟩)
        have hpwM' : G'.graph.partnerW M' (.inl w) = none := by
          rw [hpW_inl, I.graph.partnerW_eq_none_iff.2 hnwM]; rfl
        rw [G'.voteWeakW_eq_zero_of_eq (hpwM'.trans hnwN'.symm)]
    calc (X.card : ℤ)
        = ∑ w ∈ W_uN₀, (if w ∈ X then (1 : ℤ) else 0) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hX_sub]
      _ ≤ ∑ w ∈ W_uN₀, G'.voteWeakW M' N' (.inl w) := Finset.sum_le_sum hpt
  -- (5) Double counting: `A.card ≤ X.card + B₂.card`.
  have hDouble : A.card ≤ X.card + B₂.card := by
    -- (a) `M.card ≤ X.card + N₀.card`
    have hA1 : M.card ≤ X.card + N₀.card := by
      let W_mM : Finset W := M.image I.graph.wEnd
      have hWmM_card : W_mM.card = M.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hM.wEnd_inj e₁ h₁ e₂ h₂ h
      have hWmN₀_card : W_mN₀.card = N₀.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hN₀.wEnd_inj e₁ h₁ e₂ h₂ h
      have hSub : W_mM ⊆ X ∪ W_mN₀ := by
        intro w hw
        obtain ⟨e, heM, rfl⟩ := Finset.mem_image.1 hw
        by_cases hwn : I.graph.MatchedW N₀ (I.graph.wEnd e)
        · exact Finset.mem_union_right _ (hW_mN₀_eq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hwn⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2
              ⟨Finset.mem_univ _, BipartiteGraph.matchedW_iff.2 ⟨e, heM, rfl⟩, hwn⟩)
      calc M.card = W_mM.card := hWmM_card.symm
        _ ≤ (X ∪ W_mN₀).card := Finset.card_le_card hSub
        _ ≤ X.card + W_mN₀.card := Finset.card_union_le _ _
        _ = X.card + N₀.card := by rw [hWmN₀_card]
    -- (b) `N₀.card + A.card ≤ M.card + B₂.card`
    have hA2 : N₀.card + A.card ≤ M.card + B₂.card := by
      have hN₀_split : N₀.card = B₁.card + B₂.card := by
        simpa [B₁, B₂] using (Finset.card_filter_add_card_filter_not
          (s := N₀) (p := fun e => I.graph.MatchedU M (I.graph.uEnd e))).symm
      let U_mM : Finset U := M.image I.graph.uEnd
      have hUmM_card : U_mM.card = M.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hM.uEnd_inj e₁ h₁ e₂ h₂ h
      have hB₁_card : (B₁.image I.graph.uEnd).card = B₁.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h =>
          hN₀.uEnd_inj e₁ (Finset.mem_of_mem_filter _ h₁) e₂ (Finset.mem_of_mem_filter _ h₂) h
      have hDisj : Disjoint (B₁.image I.graph.uEnd) A := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        obtain ⟨e, heB₁, rfl⟩ := Finset.mem_image.1 hu1
        exact (Finset.mem_filter.1 (hA_sub hu2)).2
          (BipartiteGraph.matchedU_iff.2 ⟨e, Finset.mem_of_mem_filter _ heB₁, rfl⟩)
      have hSub : B₁.image I.graph.uEnd ∪ A ⊆ U_mM := by
        intro u hu
        rcases Finset.mem_union.1 hu with hu | hu
        · obtain ⟨e, heB₁, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨f, hfM, hfu⟩ := BipartiteGraph.matchedU_iff.1 (Finset.mem_filter.1 heB₁).2
          exact Finset.mem_image.2 ⟨f, hfM, hfu⟩
        · obtain ⟨f, hfM, hfu⟩ := BipartiteGraph.matchedU_iff.1 (Finset.mem_filter.1 hu).2.1
          exact Finset.mem_image.2 ⟨f, hfM, hfu⟩
      have hle : B₁.card + A.card ≤ M.card := by
        calc B₁.card + A.card
            = (B₁.image I.graph.uEnd).card + A.card := by rw [hB₁_card]
          _ = (B₁.image I.graph.uEnd ∪ A).card := (Finset.card_union_of_disjoint hDisj).symm
          _ ≤ U_mM.card := Finset.card_le_card hSub
          _ = M.card := hUmM_card
      omega
    omega
  -- Combine all 5 bounds!
  have hSplitU : ∑ u : U, G'.voteWeakU M' N' (.inl u) =
      (∑ e ∈ N₀, G'.voteWeakU M' N' (.inl (I.graph.uEnd e))) +
        ∑ u ∈ U_uN₀, G'.voteWeakU M' N' (.inl u) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
      (fun u => I.graph.MatchedU N₀ u) (fun u => G'.voteWeakU M' N' (.inl u))).symm
    rw [← hU_mN₀_eq] at h
    rw [h, Finset.sum_image fun e₁ h₁ e₂ h₂ hEq => hN₀.uEnd_inj e₁ h₁ e₂ h₂ hEq]
  have hSplitW : ∑ w : W, G'.voteWeakW M' N' (.inl w) =
      (∑ e ∈ N₀, G'.voteWeakW M' N' (.inl (I.graph.wEnd e))) +
        ∑ w ∈ W_uN₀, G'.voteWeakW M' N' (.inl w) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
      (fun w => I.graph.MatchedW N₀ w) (fun w => G'.voteWeakW M' N' (.inl w))).symm
    rw [← hW_mN₀_eq] at h
    rw [h, Finset.sum_image fun e₁ h₁ e₂ h₂ hEq => hN₀.wEnd_inj e₁ h₁ e₂ h₂ hEq]
  rw [hSplitU, hSplitW]
  have hSumN₀ : (∑ e ∈ N₀, G'.voteWeakU M' N' (.inl (I.graph.uEnd e))) +
      (∑ e ∈ N₀, G'.voteWeakW M' N' (.inl (I.graph.wEnd e))) =
      ∑ e ∈ N₀, (G'.voteWeakU M' N' (.inl (I.graph.uEnd e)) +
        G'.voteWeakW M' N' (.inl (I.graph.wEnd e))) :=
    (Finset.sum_add_distrib).symm
  omega

/-! ### Polynomial-time discrete reduction `thm2Reduce` and Theorem 2 (`thm:NPc`) -/

/-- Auxiliary filter-index bijection: for any list `l` and predicate `p`, the indices `i` with
`p l[i] = true` biject onto `Fin (l.filter p).length` preserving list entries. -/
private lemma exists_filter_idx_equiv {α : Type*} (l : List α) (p : α → Bool) :
    ∃ e : { idx : Fin l.length // p l[idx] = true } ≃ Fin (l.filter p).length,
      ∀ x, (l.filter p)[e x] = l[x.1] := by
  suffices h : ∀ (res : List α), res = l.filter p →
      ∃ e : { idx : Fin l.length // p l[idx] = true } ≃ Fin res.length,
        ∀ x, res[e x] = l[x.1] from h (l.filter p) rfl
  induction l with
  | nil =>
    intro res hres; rw [List.filter_nil] at hres; subst hres
    refine ⟨⟨fun x => Fin.elim0 x.1, fun i => Fin.elim0 i, fun x => Fin.elim0 x.1,
      fun i => Fin.elim0 i⟩, fun x => Fin.elim0 x.1⟩
  | cons a t ih =>
    intro res hres
    obtain ⟨e, he⟩ := ih (t.filter p) rfl
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa] at hres
      subst hres
      let toFun : { idx : Fin (a :: t).length // p (a :: t)[idx] = true } →
          Fin (a :: t.filter p).length := fun x =>
        Fin.cases (motive := fun idx => p (a :: t)[idx] = true → Fin (a :: t.filter p).length)
          (fun _ => ⟨0, Nat.succ_pos _⟩)
          (fun j hj => (e ⟨j, hj⟩).succ) x.1 x.2
      let invFun : Fin (a :: t.filter p).length →
          { idx : Fin (a :: t).length // p (a :: t)[idx] = true } := fun i =>
        Fin.cases ⟨⟨0, Nat.succ_pos _⟩, hpa⟩
          (fun j => ⟨(e.symm j).1.succ, (e.symm j).2⟩) i
      refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
      · rintro ⟨idx, hidx⟩
        refine Fin.cases (motive := fun idx => ∀ h, invFun (toFun ⟨idx, h⟩) = ⟨idx, h⟩)
          (fun _ => rfl) (fun j hj => ?_) idx hidx
        apply Subtype.ext; apply Fin.ext
        dsimp only [toFun, invFun]
        simp only [Fin.cases_succ, Equiv.symm_apply_apply]
      · intro i
        refine Fin.cases (by rfl) (fun j => ?_) i
        apply Fin.ext
        dsimp only [toFun, invFun]
        simp only [Fin.cases_succ]
        exact congrArg (fun x : Fin (t.filter p).length => x.succ.val) (e.apply_symm_apply j)
      · rintro ⟨idx, hidx⟩
        refine Fin.cases
          (motive := fun idx => ∀ h, (a :: t.filter p)[toFun ⟨idx, h⟩] = (a :: t)[idx])
          (fun _ => rfl) (fun j hj => ?_) idx hidx
        dsimp only [toFun]
        simp only [Fin.cases_succ]
        exact he ⟨j, hj⟩
    · rw [List.filter_cons_of_neg hpa] at hres
      subst hres
      let toFun : { idx : Fin (a :: t).length // p (a :: t)[idx] = true } →
          Fin (t.filter p).length := fun x =>
        Fin.cases (motive := fun idx => p (a :: t)[idx] = true → Fin (t.filter p).length)
          (fun h => False.elim (hpa h))
          (fun j hj => e ⟨j, hj⟩) x.1 x.2
      let invFun : Fin (t.filter p).length →
          { idx : Fin (a :: t).length // p (a :: t)[idx] = true } := fun i =>
        ⟨(e.symm i).1.succ, (e.symm i).2⟩
      refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
      · rintro ⟨idx, hidx⟩
        refine Fin.cases (motive := fun idx => ∀ h, invFun (toFun ⟨idx, h⟩) = ⟨idx, h⟩)
          (fun h => False.elim (hpa h)) (fun j hj => ?_) idx hidx
        apply Subtype.ext; apply Fin.ext
        dsimp only [toFun, invFun]
        simp only [Fin.cases_succ, Equiv.symm_apply_apply]
      · intro i
        dsimp only [toFun, invFun]
        simp only [Fin.cases_succ, Subtype.eta, Equiv.apply_symm_apply]
      · rintro ⟨idx, hidx⟩
        refine Fin.cases
          (motive := fun idx => ∀ h, (t.filter p)[toFun ⟨idx, h⟩] = (a :: t)[idx])
          (fun h => False.elim (hpa h)) (fun j hj => ?_) idx hidx
        dsimp only [toFun]
        simp only [Fin.cases_succ]
        exact he ⟨j, hj⟩

/-- Discrete in-bounds edge filter used by `thm2Reduce`. -/
@[expose] def thm2ValidEdges (I : DiscretePrefInstance) : List DiscreteEdge :=
  I.edges.filter fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)

/-- Strict upper bound on all valid $U$-scores in `I`. -/
@[expose] def thm2TopScore (I : DiscretePrefInstance) : ℕ :=
  ((thm2ValidEdges I).map fun e => e.2.2.1).sum + 1

/-- Gadget edges `[(i, nW + i, topScore, 2), (nU + i, nW + i, 1, 1)]` for `i < nU`. -/
@[expose] def thm2ZEdges (I : DiscretePrefInstance) : List DiscreteEdge :=
  (List.range I.nU).flatMap fun i =>
    [(i, I.nW + i, thm2TopScore I, 2), (I.nU + i, I.nW + i, 1, 1)]

/-- The augmented discrete preference instance of Theorem 2 (`main.tex:249`). -/
@[expose] def thm2Instance (I : DiscretePrefInstance) : DiscretePrefInstance :=
  ⟨I.nU + I.nU, I.nW + I.nU, thm2ValidEdges I ++ thm2ZEdges I⟩

/-- Concrete polynomial-time reduction `MaxSMTI_OneSided ≤_p MaxWeakPM_OneSided` for
**Theorem 2** (`thm:NPc`, `main.tex:246-289`). -/
@[expose] def thm2Reduce (p : DiscretePrefInstance × ℕ) : DiscretePrefInstance × ℕ :=
  (thm2Instance p.1, p.2 + p.1.nU)

private lemma thm2ZEdges_length (I : DiscretePrefInstance) :
    (thm2ZEdges I).length = 2 * I.nU := by
  unfold thm2ZEdges
  rw [List.length_flatMap]
  have hmap : ((List.range I.nU).map fun i =>
      ([(i, I.nW + i, thm2TopScore I, 2), (I.nU + i, I.nW + i, 1, 1)] : List DiscreteEdge).length) =
      List.replicate I.nU 2 := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

private lemma thm2ZEdges_getElem_even (I : DiscretePrefInstance) (i : ℕ) (hi : i < I.nU) :
    (thm2ZEdges I)[2 * i]'(by rw [thm2ZEdges_length]; omega) =
      (i, I.nW + i, thm2TopScore I, 2) := by
  suffices h : ∀ n (f : ℕ → DiscreteEdge × DiscreteEdge),
      (∀ (k : ℕ) (hk : k < n), ((List.range n).flatMap fun j => [(f j).1, (f j).2])[2 * k]'(by
        rw [List.length_flatMap]
        have : ((List.range n).map fun j => ([(f j).1, (f j).2] : List DiscreteEdge).length) =
            List.replicate n 2 := by
          apply List.ext_getElem (by simp); intro a _ _; simp
        rw [this, List.sum_replicate, smul_eq_mul]; omega) = (f k).1) by
    exact h I.nU (fun j => ((j, I.nW + j, thm2TopScore I, 2), (I.nU + j, I.nW + j, 1, 1))) i hi
  intro n f
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
      rw [List.length_flatMap]
      have : ((List.range n).map fun j => ([(f j).1, (f j).2] : List DiscreteEdge).length) =
          List.replicate n 2 := by
        apply List.ext_getElem (by simp); intro a _ _; simp
      rw [this, List.sum_replicate, smul_eq_mul]; omega
    by_cases hlt : k < n
    · rw [List.getElem_append_left (by omega)]
      exact ih k hlt
    · have hkEq : k = n := by omega
      subst hkEq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma thm2ZEdges_getElem_odd (I : DiscretePrefInstance) (i : ℕ) (hi : i < I.nU) :
    (thm2ZEdges I)[2 * i + 1]'(by rw [thm2ZEdges_length]; omega) =
      (I.nU + i, I.nW + i, 1, 1) := by
  suffices h : ∀ n (f : ℕ → DiscreteEdge × DiscreteEdge),
      (∀ (k : ℕ) (hk : k < n), ((List.range n).flatMap fun j => [(f j).1, (f j).2])[2 * k + 1]'(by
        rw [List.length_flatMap]
        have : ((List.range n).map fun j => ([(f j).1, (f j).2] : List DiscreteEdge).length) =
            List.replicate n 2 := by
          apply List.ext_getElem (by simp); intro a _ _; simp
        rw [this, List.sum_replicate, smul_eq_mul]; omega) = (f k).2) by
    exact h I.nU (fun j => ((j, I.nW + j, thm2TopScore I, 2), (I.nU + j, I.nW + j, 1, 1))) i hi
  intro n f
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
      rw [List.length_flatMap]
      have : ((List.range n).map fun j => ([(f j).1, (f j).2] : List DiscreteEdge).length) =
          List.replicate n 2 := by
        apply List.ext_getElem (by simp); intro a _ _; simp
      rw [this, List.sum_replicate, smul_eq_mul]; omega
    by_cases hlt : k < n
    · rw [List.getElem_append_left (by omega)]
      exact ih k hlt
    · have hkEq : k = n := by omega
      subst hkEq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma thm2Instance_wellFormed (I : DiscretePrefInstance) :
    (thm2Instance I).WellFormed := by
  intro e he
  change e ∈ thm2ValidEdges I ++ thm2ZEdges I at he
  rw [List.mem_append] at he
  rcases he with hv | hz
  · unfold thm2ValidEdges at hv
    rw [List.mem_filter] at hv
    have hb := hv.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    change e.1 < I.nU + I.nU ∧ e.2.1 < I.nW + I.nU
    omega
  · unfold thm2ZEdges at hz
    rw [List.mem_flatMap] at hz
    obtain ⟨i, hi, he'⟩ := hz
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    change e.1 < I.nU + I.nU ∧ e.2.1 < I.nW + I.nU
    rcases he' with rfl | rfl <;> (dsimp only; omega)

private lemma lt_thm2TopScore_of_mem {I : DiscretePrefInstance} {e : DiscreteEdge}
    (he : e ∈ thm2ValidEdges I) : e.2.2.1 < thm2TopScore I := by
  unfold thm2TopScore
  have hle : e.2.2.1 ≤ ((thm2ValidEdges I).map fun d => d.2.2.1).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  omega

/-- Index equivalence from valid edges of `I` to `Fin (thm2ValidEdges I).length`. -/
private noncomputable def thm2OrigEquiv (I : DiscretePrefInstance) :
    I.Edge ≃ Fin (thm2ValidEdges I).length :=
  let p : DiscreteEdge → Bool := fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)
  let eF := Classical.choose (exists_filter_idx_equiv I.edges p)
  { toFun := fun x => eF ⟨x.1, by simp only [p, Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩
    invFun := fun i => ⟨(eF.symm i).1, by
      have h := (eF.symm i).2; simp only [p, Bool.and_eq_true, decide_eq_true_eq] at h; exact h⟩
    left_inv := fun x => by
      apply Subtype.ext; dsimp only
      exact congrArg Subtype.val (eF.symm_apply_apply
        ⟨x.1, by simp only [p, Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩)
    right_inv := fun i => eF.apply_symm_apply i }

private lemma thm2OrigEquiv_getElem (I : DiscretePrefInstance) (x : I.Edge) :
    (thm2ValidEdges I)[thm2OrigEquiv I x] = I.edges[x.1] := by
  let p : DiscreteEdge → Bool := fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)
  exact Classical.choose_spec (exists_filter_idx_equiv I.edges p)
    ⟨x.1, by simp only [p, Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩

private lemma thm2Instance_edges_length (I : DiscretePrefInstance) :
    (thm2Instance I).edges.length = (thm2ValidEdges I).length + 2 * I.nU := by
  change (thm2ValidEdges I ++ thm2ZEdges I).length = _
  rw [List.length_append, thm2ZEdges_length]

/-- Edge bijection between `addZGadget I.toPrefInstance` and `(thm2Instance I).toPrefInstance`. -/
private noncomputable def thm2EdgeEquiv (I : DiscretePrefInstance) :
    I.Edge ⊕ Fin I.nU ⊕ Fin I.nU ≃ (thm2Instance I).Edge :=
  let eOrig := thm2OrigEquiv I
  let L₁ := (thm2ValidEdges I).length
  let hLen := thm2Instance_edges_length I
  { toFun := fun d => match d with
      | .inl x => ⟨⟨(eOrig x).val, by rw [hLen]; omega⟩,
          thm2Instance_wellFormed I _ (List.getElem_mem _)⟩
      | .inr (.inl u) => ⟨⟨L₁ + 2 * u.val, by rw [hLen]; omega⟩,
          thm2Instance_wellFormed I _ (List.getElem_mem _)⟩
      | .inr (.inr u) => ⟨⟨L₁ + 2 * u.val + 1, by rw [hLen]; omega⟩,
          thm2Instance_wellFormed I _ (List.getElem_mem _)⟩
    invFun := fun idx =>
      if h1 : idx.1.val < L₁ then .inl (eOrig.symm ⟨idx.1.val, h1⟩)
      else if (idx.1.val - L₁) % 2 = 0 then
        .inr (.inl ⟨(idx.1.val - L₁) / 2, by have := idx.1.isLt; omega⟩)
      else
        .inr (.inr ⟨(idx.1.val - L₁) / 2, by have := idx.1.isLt; omega⟩)
    left_inv := fun d => by
      rcases d with x | u | u
      · have h1 : (eOrig x).val < L₁ := (eOrig x).isLt
        simp only [h1, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      · have h1 : ¬ L₁ + 2 * u.val < L₁ := by omega
        have h2 : (L₁ + 2 * u.val - L₁) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have h1 : ¬ L₁ + 2 * u.val + 1 < L₁ := by omega
        have h2 : ¬ (L₁ + 2 * u.val + 1 - L₁) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
    right_inv := fun idx => by
      apply Subtype.ext; apply Fin.ext
      dsimp only
      split_ifs with h1 h2
      · dsimp only; rw [Equiv.apply_symm_apply]
      · dsimp only; omega
      · dsimp only; omega }

private lemma thm2EdgeEquiv_getElem_inl (I : DiscretePrefInstance) (x : I.Edge) :
    (thm2Instance I).edges[(thm2EdgeEquiv I (.inl x)).1] = I.edges[x.1] := by
  have hVal : ((thm2EdgeEquiv I (.inl x)).1 : ℕ) = (thm2OrigEquiv I x).val := rfl
  rw [Fin.getElem_fin]; simp only [hVal]
  exact (List.getElem_append_left (bs := thm2ZEdges I) (thm2OrigEquiv I x).isLt).trans
    (thm2OrigEquiv_getElem I x)

private lemma thm2EdgeEquiv_getElem_uz (I : DiscretePrefInstance) (u : Fin I.nU) :
    (thm2Instance I).edges[(thm2EdgeEquiv I (.inr (.inl u))).1] =
      (u.val, I.nW + u.val, thm2TopScore I, 2) := by
  have hVal : ((thm2EdgeEquiv I (.inr (.inl u))).1 : ℕ) =
      (thm2ValidEdges I).length + 2 * u.val := rfl
  rw [Fin.getElem_fin]; simp only [hVal]
  have h1 : (thm2ValidEdges I ++ thm2ZEdges I)[(thm2ValidEdges I).length + 2 * u.val]'(by
      rw [List.length_append, thm2ZEdges_length]; omega) =
      (thm2ZEdges I)[(thm2ValidEdges I).length + 2 * u.val - (thm2ValidEdges I).length]'(by
        rw [thm2ZEdges_length]; omega) := List.getElem_append_right (by omega)
  have hsub : (thm2ValidEdges I).length + 2 * u.val - (thm2ValidEdges I).length = 2 * u.val := by
    omega
  refine h1.trans ?_
  simp only [hsub]
  exact thm2ZEdges_getElem_even I u.val u.isLt

private lemma thm2EdgeEquiv_getElem_zz (I : DiscretePrefInstance) (u : Fin I.nU) :
    (thm2Instance I).edges[(thm2EdgeEquiv I (.inr (.inr u))).1] =
      (I.nU + u.val, I.nW + u.val, 1, 1) := by
  have hVal : ((thm2EdgeEquiv I (.inr (.inr u))).1 : ℕ) =
      (thm2ValidEdges I).length + 2 * u.val + 1 := rfl
  rw [Fin.getElem_fin]; simp only [hVal]
  have h1 : (thm2ValidEdges I ++ thm2ZEdges I)[(thm2ValidEdges I).length + 2 * u.val + 1]'(by
      rw [List.length_append, thm2ZEdges_length]; omega) =
      (thm2ZEdges I)[(thm2ValidEdges I).length + 2 * u.val + 1 - (thm2ValidEdges I).length]'(by
        rw [thm2ZEdges_length]; omega) := List.getElem_append_right (by omega)
  have hsub : (thm2ValidEdges I).length + 2 * u.val + 1 - (thm2ValidEdges I).length =
      2 * u.val + 1 := by omega
  refine h1.trans ?_
  simp only [hsub]
  exact thm2ZEdges_getElem_odd I u.val u.isLt

/-- Order-preserving isomorphism `addZGadget I.toPrefInstance ≃ (thm2Instance I).toPrefInstance`. -/
noncomputable def addZGadgetIso (I : DiscretePrefInstance) :
    PrefInstanceIso (addZGadget I.toPrefInstance) (thm2Instance I).toPrefInstance := by
  let eOrig := thm2OrigEquiv I
  have heOrig := thm2OrigEquiv_getElem I
  let eE := thm2EdgeEquiv I
  have hGet_inl := thm2EdgeEquiv_getElem_inl I
  have hGet_uz := thm2EdgeEquiv_getElem_uz I
  have hGet_zz := thm2EdgeEquiv_getElem_zz I
  exact
    { eU := finSumFinEquiv
      eW := finSumFinEquiv
      eE := eE
      uEnd_map := fun d => by
        apply Fin.ext
        rcases d with x | u | u
        · change ((thm2Instance I).edges[(eE (.inl x)).1]).1 = (I.edges[x.1]).1
          rw [hGet_inl]
        · change ((thm2Instance I).edges[(eE (.inr (.inl u))).1]).1 = u.val
          rw [hGet_uz]
        · change ((thm2Instance I).edges[(eE (.inr (.inr u))).1]).1 = I.nU + u.val
          rw [hGet_zz]
      wEnd_map := fun d => by
        apply Fin.ext
        rcases d with x | u | u
        · change ((thm2Instance I).edges[(eE (.inl x)).1]).2.1 = (I.edges[x.1]).2.1
          rw [hGet_inl]
        · change ((thm2Instance I).edges[(eE (.inr (.inl u))).1]).2.1 = I.nW + u.val
          rw [hGet_uz]
        · change ((thm2Instance I).edges[(eE (.inr (.inr u))).1]).2.1 = I.nW + u.val
          rw [hGet_zz]
      valU_lt_iff := fun d₁ d₂ hu => by
        rcases d₁ with x₁ | u₁ | u₁ <;> rcases d₂ with x₂ | u₂ | u₂
        · change ((I.edges[x₁.1]).2.2.1 : ℝ) < ((I.edges[x₂.1]).2.2.1 : ℝ) ↔
            (((thm2Instance I).edges[(eE (.inl x₁)).1]).2.2.1 : ℝ) <
              (((thm2Instance I).edges[(eE (.inl x₂)).1]).2.2.1 : ℝ)
          rw [hGet_inl, hGet_inl]
        · have h1 : I.toPrefInstance.valU x₁ < topValU I.toPrefInstance :=
            valU_lt_topValU I.toPrefInstance x₁
          have h2 : (I.edges[x₁.1]).2.2.1 < thm2TopScore I :=
            lt_thm2TopScore_of_mem (heOrig x₁ ▸ List.getElem_mem (eOrig x₁).isLt)
          change I.toPrefInstance.valU x₁ < topValU I.toPrefInstance ↔
            (((thm2Instance I).edges[(eE (.inl x₁)).1]).2.2.1 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inl u₂))).1]).2.2.1 : ℝ)
          rw [hGet_inl, hGet_uz]
          exact iff_of_true h1 (Nat.cast_lt.2 h2)
        · cases hu
        · have h1 : ¬ topValU I.toPrefInstance < I.toPrefInstance.valU x₂ :=
            not_lt.2 (le_of_lt (valU_lt_topValU I.toPrefInstance x₂))
          have h2 : ¬ thm2TopScore I < (I.edges[x₂.1]).2.2.1 :=
            not_lt.2 (le_of_lt (lt_thm2TopScore_of_mem
              (heOrig x₂ ▸ List.getElem_mem (eOrig x₂).isLt)))
          change topValU I.toPrefInstance < I.toPrefInstance.valU x₂ ↔
            (((thm2Instance I).edges[(eE (.inr (.inl u₁))).1]).2.2.1 : ℝ) <
              (((thm2Instance I).edges[(eE (.inl x₂)).1]).2.2.1 : ℝ)
          rw [hGet_uz, hGet_inl]
          exact iff_of_false h1 (by exact_mod_cast h2)
        · change topValU I.toPrefInstance < topValU I.toPrefInstance ↔
            (((thm2Instance I).edges[(eE (.inr (.inl u₁))).1]).2.2.1 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inl u₂))).1]).2.2.1 : ℝ)
          rw [hGet_uz, hGet_uz]; simp
        · cases hu
        · cases hu
        · cases hu
        · change (1 : ℝ) < 1 ↔
            (((thm2Instance I).edges[(eE (.inr (.inr u₁))).1]).2.2.1 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inr u₂))).1]).2.2.1 : ℝ)
          rw [hGet_zz, hGet_zz]; simp
      valW_lt_iff := fun d₁ d₂ hw => by
        rcases d₁ with x₁ | u₁ | u₁ <;> rcases d₂ with x₂ | u₂ | u₂
        · change ((I.edges[x₁.1]).2.2.2 : ℝ) < ((I.edges[x₂.1]).2.2.2 : ℝ) ↔
            (((thm2Instance I).edges[(eE (.inl x₁)).1]).2.2.2 : ℝ) <
              (((thm2Instance I).edges[(eE (.inl x₂)).1]).2.2.2 : ℝ)
          rw [hGet_inl, hGet_inl]
        · cases hw
        · cases hw
        · cases hw
        · change (2 : ℝ) < 2 ↔
            (((thm2Instance I).edges[(eE (.inr (.inl u₁))).1]).2.2.2 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inl u₂))).1]).2.2.2 : ℝ)
          rw [hGet_uz, hGet_uz]; simp
        · change (2 : ℝ) < 1 ↔
            (((thm2Instance I).edges[(eE (.inr (.inl u₁))).1]).2.2.2 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inr u₂))).1]).2.2.2 : ℝ)
          rw [hGet_uz, hGet_zz]; norm_num
        · cases hw
        · change (1 : ℝ) < 2 ↔
            (((thm2Instance I).edges[(eE (.inr (.inr u₁))).1]).2.2.2 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inl u₂))).1]).2.2.2 : ℝ)
          rw [hGet_zz, hGet_uz]; norm_num
        · change (1 : ℝ) < 1 ↔
            (((thm2Instance I).edges[(eE (.inr (.inr u₁))).1]).2.2.2 : ℝ) <
              (((thm2Instance I).edges[(eE (.inr (.inr u₂))).1]).2.2.2 : ℝ)
          rw [hGet_zz, hGet_zz]; simp
      emptyU_lt_iff := fun d =>
        iff_of_true ((strictAcceptable_addZGadget I.strictAcceptable_toPrefInstance).1 d)
          ((thm2Instance I).strictAcceptable_toPrefInstance.1 (eE d))
      emptyW_lt_iff := fun d =>
        iff_of_true ((strictAcceptable_addZGadget I.strictAcceptable_toPrefInstance).2 d)
          ((thm2Instance I).strictAcceptable_toPrefInstance.2 (eE d)) }

private lemma thm2Instance_simple_iff (I : DiscretePrefInstance) :
    (thm2Instance I).Simple ↔ I.Simple := by
  let φ := addZGadgetIso I
  constructor
  · intro hS e₁ e₂ hu hw
    have hEq := hS (φ.eE (.inl e₁)) (φ.eE (.inl e₂))
      (by rw [φ.uEnd_map, φ.uEnd_map]; exact congrArg φ.eU (congrArg Sum.inl hu))
      (by rw [φ.wEnd_map, φ.wEnd_map]; exact congrArg φ.eW (congrArg Sum.inl hw))
    exact Sum.inl.inj (φ.eE.injective hEq)
  · intro hS e₁ e₂ hu hw
    obtain ⟨d₁, rfl⟩ := φ.eE.surjective e₁
    obtain ⟨d₂, rfl⟩ := φ.eE.surjective e₂
    rw [φ.uEnd_map, φ.uEnd_map] at hu
    rw [φ.wEnd_map, φ.wEnd_map] at hw
    have hu' := φ.eU.injective hu
    have hw' := φ.eW.injective hw
    rcases d₁ with x₁ | u₁ | u₁ <;> rcases d₂ with x₂ | u₂ | u₂
    · exact congrArg (fun x => φ.eE (.inl x)) (hS x₁ x₂ (Sum.inl.inj hu') (Sum.inl.inj hw'))
    · cases hw'
    · cases hu'
    · cases hw'
    · exact congrArg (fun u => φ.eE (.inr (.inl u))) (Sum.inl.inj hu')
    · cases hu'
    · cases hu'
    · cases hu'
    · exact congrArg (fun u => φ.eE (.inr (.inr u))) (Sum.inr.inj hu')

private lemma thm2Instance_oneSidedTies_iff (I : DiscretePrefInstance) :
    (thm2Instance I).OneSidedTies ↔ I.OneSidedTies := by
  let φ := addZGadgetIso I
  constructor
  · intro hO e₁ e₂ hne hu hv
    apply hO (φ.eE (.inl e₁)) (φ.eE (.inl e₂))
      (fun h => hne (Sum.inl.inj (φ.eE.injective h)))
      (by rw [φ.uEnd_map, φ.uEnd_map]; exact congrArg φ.eU (congrArg Sum.inl hu))
    have hlt1 := φ.valU_lt_iff (.inl e₁) (.inl e₂) (congrArg Sum.inl hu)
    have hlt2 := φ.valU_lt_iff (.inl e₂) (.inl e₁) (congrArg Sum.inl hu.symm)
    have h1 : ¬ I.toPrefInstance.valU e₁ < I.toPrefInstance.valU e₂ := by linarith
    have h2 : ¬ I.toPrefInstance.valU e₂ < I.toPrefInstance.valU e₁ := by linarith
    have h1' : ¬ (thm2Instance I).toPrefInstance.valU (φ.eE (.inl e₁)) <
        (thm2Instance I).toPrefInstance.valU (φ.eE (.inl e₂)) := mt hlt1.2 h1
    have h2' : ¬ (thm2Instance I).toPrefInstance.valU (φ.eE (.inl e₂)) <
        (thm2Instance I).toPrefInstance.valU (φ.eE (.inl e₁)) := mt hlt2.2 h2
    linarith
  · intro hO e₁ e₂ hne hu hv
    obtain ⟨d₁, rfl⟩ := φ.eE.surjective e₁
    obtain ⟨d₂, rfl⟩ := φ.eE.surjective e₂
    rw [φ.uEnd_map, φ.uEnd_map] at hu
    have hu' := φ.eU.injective hu
    have hlt1 := φ.valU_lt_iff d₁ d₂ hu'
    have hlt2 := φ.valU_lt_iff d₂ d₁ hu'.symm
    have h1 : ¬ (addZGadget I.toPrefInstance).valU d₁ < (addZGadget I.toPrefInstance).valU d₂ :=
      mt hlt1.1 (by linarith)
    have h2 : ¬ (addZGadget I.toPrefInstance).valU d₂ < (addZGadget I.toPrefInstance).valU d₁ :=
      mt hlt2.1 (by linarith)
    rcases d₁ with x₁ | u₁ | u₁ <;> rcases d₂ with x₂ | u₂ | u₂
    · exact hO x₁ x₂ (fun h => hne (by subst h; rfl)) (Sum.inl.inj hu') (by
        change ¬ I.toPrefInstance.valU x₁ < I.toPrefInstance.valU x₂ at h1
        change ¬ I.toPrefInstance.valU x₂ < I.toPrefInstance.valU x₁ at h2
        linarith)
    · exact h1 (valU_lt_topValU I.toPrefInstance x₁)
    · cases hu'
    · exact h2 (valU_lt_topValU I.toPrefInstance x₂)
    · exact hne (congrArg (fun u => φ.eE (.inr (.inl u))) (Sum.inl.inj hu'))
    · cases hu'
    · cases hu'
    · cases hu'
    · exact hne (congrArg (fun u => φ.eE (.inr (.inr u))) (Sum.inr.inj hu'))

/-- Correctness equivalence of `thm2Reduce`. -/
theorem thm2Reduce_mem_iff (p : DiscretePrefInstance × ℕ) :
    thm2Reduce p ∈ MaxWeakPM_OneSided ↔ p ∈ MaxSMTI_OneSided := by
  rcases p with ⟨I, k⟩
  let φ := addZGadgetIso I
  change ((thm2Instance I).Simple ∧ (thm2Instance I).OneSidedTies ∧
      ∃ M' : Finset (thm2Instance I).Edge,
        (thm2Instance I).toPrefInstance.IsWeaklyPopular M' ∧ k + I.nU ≤ M'.card) ↔
      (I.Simple ∧ I.OneSidedTies ∧
      ∃ M : Finset I.Edge, I.toPrefInstance.IsWeaklyStable M ∧ k ≤ M.card)
  rw [thm2Instance_simple_iff, thm2Instance_oneSidedTies_iff]
  constructor
  · rintro ⟨hS, hO, M', hPop, hCard⟩
    refine ⟨hS, hO, ?_⟩
    have hPopG : (addZGadget I.toPrefInstance).IsWeaklyPopular (φ.symm.mapFinset M') :=
      φ.symm.isWeaklyPopular_mapFinset hPop
    obtain ⟨M, hStab, hLe⟩ := thm2_claim1 I.strictAcceptable_toPrefInstance hPopG
    rw [φ.symm.card_mapFinset, Fintype.card_fin] at hLe
    exact ⟨M, hStab, by omega⟩
  · rintro ⟨hS, hO, M, hStab, hCard⟩
    refine ⟨hS, hO, ?_⟩
    obtain ⟨M', hPopG, hCardG⟩ := thm2_claim2 I.strictAcceptable_toPrefInstance hStab
    refine ⟨φ.mapFinset M', φ.isWeaklyPopular_mapFinset hPopG, ?_⟩
    rw [φ.card_mapFinset, hCardG, Fintype.card_fin]
    omega

/-- Polynomial-time computability of `thm2Reduce`. -/
theorem computableInPolyTime_thm2Reduce :
    ComputableInPolyTime thm2Reduce (encPair encDiscretePrefInstance encNat)
      (encPair encDiscretePrefInstance encNat) := by
  let encIn := encPair encDiscretePrefInstance encNat
  have hI : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1)
      encIn encDiscretePrefInstance :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hnU : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1.nU) encIn encUnary :=
    computableInPolyTime_discretePref_nU hI
  have hnW : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1.nW) encIn encUnary :=
    computableInPolyTime_discretePref_nW hI
  have hEdges : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1.edges)
      encIn (encList encDiscreteEdge) :=
    computableInPolyTime_discretePref_edges hI
  -- Filter valid edges `thm2ValidEdges p.1`.
  have hValidE : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => thm2ValidEdges p.1)
      encIn (encList encDiscreteEdge) := by
    unfold thm2ValidEdges
    apply ComputableInPolyTime.filterWithInput hEdges
    have hp : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.1)
        (encPair encIn encDiscreteEdge) encIn :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have he : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.2)
        (encPair encIn encDiscreteEdge) encDiscreteEdge :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have he1 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.2.1)
        (encPair encIn encDiscreteEdge) encNat :=
      ComputableInPolyTime.fst' he
    have he21 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.2.2.1)
        (encPair encIn encDiscreteEdge) encNat :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he)
    have hnUB : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.1.1.nU)
        (encPair encIn encDiscreteEdge) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (hnU.comp' hp)
    have hnWB : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.1.1.nW)
        (encPair encIn encDiscreteEdge) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (hnW.comp' hp)
    have hlt1 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => decide (x.2.1 < x.1.1.nU))
        (encPair encIn encDiscreteEdge) encBool :=
      ComputableInPolyTime.binary_lt' he1 hnUB
    have hlt2 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => decide (x.2.2.1 < x.1.1.nW))
        (encPair encIn encDiscreteEdge) encBool :=
      ComputableInPolyTime.binary_lt' he21 hnWB
    have hite := ComputableInPolyTime.ite' hlt1 hlt2 (ComputableInPolyTime.const false)
    have heq : (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge =>
        if decide (x.2.1 < x.1.1.nU) = true then decide (x.2.2.1 < x.1.1.nW) else false) =
        (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge =>
          decide (x.2.1 < x.1.1.nU) && decide (x.2.2.1 < x.1.1.nW)) := by
      funext x; cases decide (x.2.1 < x.1.1.nU) <;> simp
    rwa [heq] at hite
  -- `thm2TopScore p.1 = ((thm2ValidEdges p.1).map fun e => e.2.2.1).sum + 1`.
  have hTop : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => thm2TopScore p.1)
      encIn encNat := by
    unfold thm2TopScore
    have hScores : ComputableInPolyTime
        (fun p : DiscretePrefInstance × ℕ => (thm2ValidEdges p.1).map fun e => e.2.2.1)
        encIn (encList encNat) := by
      apply ComputableInPolyTime.mapWithInput hValidE
      have he : ComputableInPolyTime
          (fun x : (DiscretePrefInstance × ℕ) × DiscreteEdge => x.2)
          (encPair encIn encDiscreteEdge) encDiscreteEdge :=
        ComputableInPolyTime.snd' ComputableInPolyTime.id'
      exact ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he))
    have hSum : ComputableInPolyTime
        (fun p : DiscretePrefInstance × ℕ => ((thm2ValidEdges p.1).map fun e => e.2.2.1).sum)
        encIn encNat :=
      ComputableInPolyTime.binary_sum.comp' hScores
    exact ComputableInPolyTime.binary_add' hSum (ComputableInPolyTime.const 1)
  -- `thm2ZEdges p.1`.
  have hZEdges : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => thm2ZEdges p.1)
      encIn (encList encDiscreteEdge) := by
    unfold thm2ZEdges
    have hRange : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => List.range p.1.nU)
        encIn (encList encUnary) :=
      ComputableInPolyTime.range.comp' hnU
    apply ComputableInPolyTime.flatMapWithInput hRange
    have hp : ComputableInPolyTime (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.1)
        (encPair encIn encUnary) encIn :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have hi : ComputableInPolyTime (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.2)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have hiB : ComputableInPolyTime (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.2)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' hi
    have hnUB : ComputableInPolyTime (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.1.1.nU)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (hnU.comp' hp)
    have hnWB : ComputableInPolyTime (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.1.1.nW)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (hnW.comp' hp)
    have hTop' : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × ℕ => thm2TopScore x.1.1)
        (encPair encIn encUnary) encNat :=
      hTop.comp' hp
    have hWAdd : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.1.1.nW + x.2)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.binary_add' hnWB hiB
    have hUAdd : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × ℕ => x.1.1.nU + x.2)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.binary_add' hnUB hiB
    have hE1 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × ℕ => (x.2, x.1.1.nW + x.2, thm2TopScore x.1.1, 2))
        (encPair encIn encUnary) encDiscreteEdge :=
      hiB.prod (hWAdd.prod (hTop'.prod (ComputableInPolyTime.const 2)))
    have hE2 : ComputableInPolyTime
        (fun x : (DiscretePrefInstance × ℕ) × ℕ => (x.1.1.nU + x.2, x.1.1.nW + x.2, 1, 1))
        (encPair encIn encUnary) encDiscreteEdge :=
      hUAdd.prod (hWAdd.prod ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.cons' hE1 (ComputableInPolyTime.cons' hE2
      (ComputableInPolyTime.const ([] : List DiscreteEdge)))
  -- Combine output instance and threshold.
  have hNewU : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1.nU + p.1.nU)
      encIn encUnary :=
    ComputableInPolyTime.unary_add' hnU hnU
  have hNewW : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.1.nW + p.1.nU)
      encIn encUnary :=
    ComputableInPolyTime.unary_add' hnW hnU
  have hNewE : ComputableInPolyTime
      (fun p : DiscretePrefInstance × ℕ => thm2ValidEdges p.1 ++ thm2ZEdges p.1)
      encIn (encList encDiscreteEdge) :=
    ComputableInPolyTime.listAppend' hValidE hZEdges
  have hInst : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => thm2Instance p.1)
      encIn encDiscretePrefInstance :=
    computableInPolyTime_discretePref_mk hNewU hNewW hNewE
  have hNewK : ComputableInPolyTime (fun p : DiscretePrefInstance × ℕ => p.2 + p.1.nU)
      encIn encNat :=
    ComputableInPolyTime.binary_add' hk (ComputableInPolyTime.unary_to_binary.comp' hnU)
  exact hInst.prod hNewK

/-- Polynomial-time many-one reduction `MaxSMTI_OneSided ≤_p MaxWeakPM_OneSided`
(`main.tex:246-289`). -/
theorem polyTimeReducible_maxSMTI_maxWeakPM_oneSided :
    PolyTimeReducible (encPair encDiscretePrefInstance encNat)
      (encPair encDiscretePrefInstance encNat) MaxSMTI_OneSided MaxWeakPM_OneSided :=
  ⟨thm2Reduce, computableInPolyTime_thm2Reduce, fun p => (thm2Reduce_mem_iff p).symm⟩

/-- **Theorem 2** (`thm:NPc`, `main.tex:242-245`): Deciding whether a simple bipartite matching
instance with one-sided ties admits a weakly-popular matching of cardinality at least $k$ is
NP-hard (unconditionally, under standard Lean axioms). -/
theorem theorem_weak_pop_npHard :
    NPHard (encPair encDiscretePrefInstance encNat) MaxWeakPM_OneSided :=
  maxSMTI_oneSided_npHard.trans polyTimeReducible_maxSMTI_maxWeakPM_oneSided

end

end Papers.arxiv_2310_12269
