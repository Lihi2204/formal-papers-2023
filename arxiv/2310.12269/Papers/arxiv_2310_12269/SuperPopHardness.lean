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

public import Papers.arxiv_2310_12269.PM0110Hardness
public import Papers.arxiv_2310_12269.SuperPopGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Enum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of Super-Popular Matchings with Two Ties of Length Two (Section 6, Theorem 6)

Formalization of the discrete polynomial-time reduction and Theorem 6 (`main.tex:553-597`) of
Gergely Csáji and Frederik Glitzner, "Weakly-Popular and Super-Popular Matchings with Ties and
Their Connection to Stable Matchings" (`arXiv:2310.12269`): deciding whether a simple bipartite
weak-preference instance admits a super-popular matching is NP-hard even when only two agents
have ties, each having a single tie of length two.

Composing the polynomial-time many-one reduction `PM0110 ≤_p SuperPM_TwoTies` (`superReduce`)
with the unconditional NP-hardness `pm0110_npHard` from `PM0110Hardness.lean` yields an
unconditional `Cslib.Complexity.NPHard` proof of Theorem 6 under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12269.PM0110Instance.checkValid`: polynomial-time decidable validator for
  `PM0110Instance.Valid`.
* `Papers.arxiv_2310_12269.superReduce`: polynomial-time discrete reduction
  `PM0110Instance → DiscretePrefInstance`.

## Main results

* `Papers.arxiv_2310_12269.super_claim11`: Claim 11 (`main.tex:583-596`).
* `Papers.arxiv_2310_12269.polyTimeReducible_PM0110_superPM_twoTies`:
  `PM0110 ≤_p SuperPM_TwoTies`.
* `Papers.arxiv_2310_12269.theorem_super_pop_npHard`: **Theorem 6** (`main.tex:557-559`),
  unconditional NP-hardness of `SuperPM_TwoTies`.
-/

open Finset Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Claim 11 (`main.tex:583-596`) -/

/-- **Claim 11** (`main.tex:583-596`): if $M$ is a popular matching in $I$ avoiding `e_xy` and
covering `t`, then `M' = M ∪ {(x, d_x), (t', d_t)}` is super-popular in
`addSuperGadget I x t e_xy`. -/
theorem super_claim11 {U W E : Type*} [Fintype U] [Fintype W] [Finite E]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    (hStrictU : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.uEnd e₁ = I.graph.uEnd e₂ →
      I.valU e₁ ≠ I.valU e₂)
    (hStrictW : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.wEnd e₁ = I.graph.wEnd e₂ →
      I.valW e₁ ≠ I.valW e₂)
    {x t : U} {e_xy : E}
    (hxy_u : I.graph.uEnd e_xy = x) (htx : t ≠ x)
    (hx_leaf : ∀ e : E, I.graph.uEnd e = x → e = e_xy)
    {M : Finset E} (hPop : I.IsPopular M) (hxy_not : e_xy ∉ M)
    (ht_cov : I.graph.MatchedU M t) :
    ∃ M' : Finset (E ⊕ Fin 4), (addSuperGadget I x t e_xy).IsSuperPopular M' := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let I' := addSuperGadget I x t e_xy
  have hM : I.graph.IsMatching M := hPop.isMatching
  let M' : Finset (E ⊕ Fin 4) :=
    insert (Sum.inr 0) (insert (Sum.inr 3) (M.map ⟨Sum.inl, Sum.inl_injective⟩))
  have hx_unmM : ¬I.graph.MatchedU M x := by
    rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM, heu⟩
    exact hxy_not (hx_leaf e heu ▸ heM)
  have hM' : I'.graph.IsMatching M' := by
    refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
    · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
      · rfl
      · rcases mem_insert.1 hb1 with rfl | hb0
        · simp [I'] at hu
        · obtain ⟨e, heM, rfl⟩ := mem_map.1 hb0
          exact False.elim (hx_unmM (BipartiteGraph.matchedU_iff.2 ⟨e, heM, Sum.inl.inj hu.symm⟩))
      · rcases mem_insert.1 ha1 with rfl | ha0
        · simp [I'] at hu
        · obtain ⟨e, heM, rfl⟩ := mem_map.1 ha0
          exact False.elim (hx_unmM (BipartiteGraph.matchedU_iff.2 ⟨e, heM, Sum.inl.inj hu⟩))
      · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
        · rfl
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0; simp [I'] at hu
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0; simp [I'] at hu
        · obtain ⟨e₁, h₁, rfl⟩ := mem_map.1 ha0; obtain ⟨e₂, h₂, rfl⟩ := mem_map.1 hb0
          exact congrArg Sum.inl (hM.uEnd_inj e₁ h₁ e₂ h₂ (Sum.inl.inj hu))
    · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
      · rfl
      · rcases mem_insert.1 hb1 with rfl | hb0
        · simp [I'] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0; simp [I'] at hw
      · rcases mem_insert.1 ha1 with rfl | ha0
        · simp [I'] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0; simp [I'] at hw
      · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
        · rfl
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0; simp [I'] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0; simp [I'] at hw
        · obtain ⟨e₁, h₁, rfl⟩ := mem_map.1 ha0; obtain ⟨e₂, h₂, rfl⟩ := mem_map.1 hb0
          exact congrArg Sum.inl (hM.wEnd_inj e₁ h₁ e₂ h₂ (Sum.inl.inj hw))
  refine ⟨M', hM', fun N' hN' => ?_⟩
  let N : Finset E := Finset.univ.filter fun e => Sum.inl e ∈ N'
  have hmemN : ∀ e : E, e ∈ N ↔ Sum.inl e ∈ N' := fun e => by simp [N]
  have hN : I.graph.IsMatching N := by
    refine ⟨fun e₁ h₁ e₂ h₂ hu => ?_, fun e₁ h₁ e₂ h₂ hw => ?_⟩
    · exact Sum.inl.inj (hN'.uEnd_inj _ ((hmemN _).1 h₁) _ ((hmemN _).1 h₂) (congrArg Sum.inl hu))
    · exact Sum.inl.inj (hN'.wEnd_inj _ ((hmemN _).1 h₁) _ ((hmemN _).1 h₂) (congrArg Sum.inl hw))
  -- Partner relations for `M'` and `N'`.
  have hpartW_M' : ∀ w : W, I'.graph.partnerW M' (Sum.inl w) = (I.graph.partnerW M w).map Sum.inl :=
    fun w => by
      cases hp : I.graph.partnerW M w with
      | none =>
        rw [Option.map_none, I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heM', hew⟩
        rcases mem_insert.1 heM' with rfl | he1
        · simp [I'] at hew
        · rcases mem_insert.1 he1 with rfl | he0
          · simp [I'] at hew
          · obtain ⟨e₀, he₀M, rfl⟩ := mem_map.1 he0
            exact (I.graph.partnerW_eq_none_iff.1 hp)
              (BipartiteGraph.matchedW_iff.2 ⟨e₀, he₀M, Sum.inl.inj hew⟩)
      | some e₀ =>
        obtain ⟨he₀M, he₀w⟩ := (I.graph.partnerW_eq_some_iff hM).1 hp
        rw [Option.map_some]
        exact (I'.graph.partnerW_eq_some_iff hM').2
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_map.2 ⟨e₀, he₀M, rfl⟩)), congrArg Sum.inl he₀w⟩
  have hpartW_N' : ∀ w : W, I'.graph.partnerW N' (Sum.inl w) = (I.graph.partnerW N w).map Sum.inl :=
    fun w => by
      cases hp : I.graph.partnerW N w with
      | none =>
        rw [Option.map_none, I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heN', hew⟩
        rcases e with e₀ | k
        · exact (I.graph.partnerW_eq_none_iff.1 hp)
            (BipartiteGraph.matchedW_iff.2 ⟨e₀, (hmemN _).2 heN', Sum.inl.inj hew⟩)
        · fin_cases k <;> simp [I'] at hew
      | some e₀ =>
        obtain ⟨he₀N, he₀w⟩ := (I.graph.partnerW_eq_some_iff hN).1 hp
        rw [Option.map_some]
        exact (I'.graph.partnerW_eq_some_iff hN').2 ⟨(hmemN _).1 he₀N, congrArg Sum.inl he₀w⟩
  have hpartU_M'_ne : ∀ u : U, u ≠ x →
      I'.graph.partnerU M' (Sum.inl u) = (I.graph.partnerU M u).map Sum.inl := fun u hux => by
    cases hp : I.graph.partnerU M u with
    | none =>
      rw [Option.map_none, I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heM', heu⟩
      rcases mem_insert.1 heM' with rfl | he1
      · exact hux (Sum.inl.inj heu.symm)
      · rcases mem_insert.1 he1 with rfl | he0
        · simp [I'] at heu
        · obtain ⟨e₀, he₀M, rfl⟩ := mem_map.1 he0
          exact (I.graph.partnerU_eq_none_iff.1 hp)
            (BipartiteGraph.matchedU_iff.2 ⟨e₀, he₀M, Sum.inl.inj heu⟩)
    | some e₀ =>
      obtain ⟨he₀M, he₀u⟩ := (I.graph.partnerU_eq_some_iff hM).1 hp
      rw [Option.map_some]
      exact (I'.graph.partnerU_eq_some_iff hM').2
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_map.2 ⟨e₀, he₀M, rfl⟩)), congrArg Sum.inl he₀u⟩
  have hpartU_N'_ne : ∀ u : U, u ≠ x → u ≠ t →
      I'.graph.partnerU N' (Sum.inl u) = (I.graph.partnerU N u).map Sum.inl := fun u hux hut => by
    cases hp : I.graph.partnerU N u with
    | none =>
      rw [Option.map_none, I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heN', heu⟩
      rcases e with e₀ | k
      · exact (I.graph.partnerU_eq_none_iff.1 hp)
          (BipartiteGraph.matchedU_iff.2 ⟨e₀, (hmemN _).2 heN', Sum.inl.inj heu⟩)
      · fin_cases k <;> simp [I', hux.symm, hut.symm] at heu
    | some e₀ =>
      obtain ⟨he₀N, he₀u⟩ := (I.graph.partnerU_eq_some_iff hN).1 hp
      rw [Option.map_some]
      exact (I'.graph.partnerU_eq_some_iff hN').2 ⟨(hmemN _).1 he₀N, congrArg Sum.inl he₀u⟩
  -- Pointwise dominance on `U` and `W`.
  have hW_eq : ∀ w : W, I.voteW M N w ≤ I'.voteSuperW M' N' (Sum.inl w) := fun w =>
    le_of_eq (voteSuperW_eq_voteW_of_strict hSA hStrictW hM hN (hpartW_M' w) (hpartW_N' w)).symm
  have hU_le : ∀ u : U, I.voteU M N u ≤ I'.voteSuperU M' N' (Sum.inl u) := fun u => by
    by_cases hux : u = x
    · subst u
      have hpM : I.graph.partnerU M x = none := I.graph.partnerU_eq_none_iff.2 hx_unmM
      have hpM' : I'.graph.partnerU M' (Sum.inl x) = some (Sum.inr 0) :=
        (I'.graph.partnerU_eq_some_iff hM').2 ⟨mem_insert_self _ _, rfl⟩
      by_cases hxyN : e_xy ∈ N
      · have hpN : I.graph.partnerU N x = some e_xy :=
          (I.graph.partnerU_eq_some_iff hN).2 ⟨hxyN, hxy_u⟩
        have hpN' : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inl e_xy) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨(hmemN _).1 hxyN, congrArg Sum.inl hxy_u⟩
        rw [I.voteU_eq_neg_one (by
          rw [hpM, hpN, PrefInstance.valOptU_none, PrefInstance.valOptU_some, ← hxy_u]
          exact hSA.u_lt e_xy),
          I'.voteSuperU_eq_neg_one (by rw [hpM', hpN']; simp)
            (by
              rw [hpM', hpN']
              simp only [PrefInstance.valOptU_some]
              change I.valU e_xy + 1 ≤ I.valU e_xy + 1; linarith)]
      · have hpN : I.graph.partnerU N x = none := by
          rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN, heu⟩; exact hxyN (hx_leaf e heu ▸ heN)
        rw [I.voteU_eq_zero_of_eq (by rw [hpM, hpN])]
        by_cases h0N' : (Sum.inr 0 : E ⊕ Fin 4) ∈ N'
        · have hpN' : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inr 0) :=
            (I'.graph.partnerU_eq_some_iff hN').2 ⟨h0N', rfl⟩
          rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpM', hpN'])]
        · have hpN' : I'.graph.partnerU N' (Sum.inl x) = none := by
            rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
            rintro ⟨e, heN', heu⟩; rcases e with e₀ | k
            · exact hxyN (hx_leaf e₀ (Sum.inl.inj heu) ▸ (hmemN _).2 heN')
            · fin_cases k <;> simp [I', htx] at heu; exact h0N' heN'
          rw [I'.voteSuperU_eq_one (by rw [hpM', hpN']; simp)
            (by
              rw [hpM', hpN']
              simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
              change I.emptyU x - 1 < I.valU e_xy + 1
              linarith [I.emptyU_nonpos x, I.valU_nonneg e_xy])]
          norm_num
    · by_cases hut : u = t
      · subst u
        by_cases h2N' : (Sum.inr 2 : E ⊕ Fin 4) ∈ N'
        · rw [BipartiteGraph.matchedU_iff] at ht_cov
          obtain ⟨et, hetM, hetu⟩ := ht_cov
          have hpM : I.graph.partnerU M t = some et :=
            (I.graph.partnerU_eq_some_iff hM).2 ⟨hetM, hetu⟩
          have hpM' : I'.graph.partnerU M' (Sum.inl t) = some (Sum.inl et) := by
            rw [hpartU_M'_ne t htx, hpM, Option.map_some]
          have hpN' : I'.graph.partnerU N' (Sum.inl t) = some (Sum.inr 2) :=
            (I'.graph.partnerU_eq_some_iff hN').2 ⟨h2N', rfl⟩
          have hpN : I.graph.partnerU N t = none := by
            rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
            rintro ⟨e, heN, heu⟩
            have := hN'.uEnd_inj _ ((hmemN _).1 heN) _ h2N' (congrArg Sum.inl heu); simp at this
          rw [I.voteU_eq_one (by
            rw [hpM, hpN, PrefInstance.valOptU_none, PrefInstance.valOptU_some, ← hetu]
            exact hSA.u_lt et),
            I'.voteSuperU_eq_one (by rw [hpM', hpN']; simp)
              (by
                rw [hpM', hpN']
                simp only [PrefInstance.valOptU_some]
                change (0 : ℝ) < I.valU et + 1; linarith [I.valU_nonneg et])]
        · have hpN'_t : I'.graph.partnerU N' (Sum.inl t) = (I.graph.partnerU N t).map Sum.inl := by
            cases hp : I.graph.partnerU N t with
            | none =>
              rw [Option.map_none, I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
              rintro ⟨e, heN', heu⟩; rcases e with e₀ | k
              · exact (I.graph.partnerU_eq_none_iff.1 hp)
                  (BipartiteGraph.matchedU_iff.2 ⟨e₀, (hmemN _).2 heN', Sum.inl.inj heu⟩)
              · fin_cases k <;> simp [I', htx.symm] at heu; exact h2N' heN'
            | some e₀ =>
              obtain ⟨he₀N, he₀u⟩ := (I.graph.partnerU_eq_some_iff hN).1 hp
              rw [Option.map_some]
              exact (I'.graph.partnerU_eq_some_iff hN').2 ⟨(hmemN _).1 he₀N, congrArg Sum.inl he₀u⟩
          exact le_of_eq (voteSuperU_eq_voteU_of_strict hSA hStrictU hM hN
            (hpartU_M'_ne t htx) hpN'_t).symm
      · exact le_of_eq (voteSuperU_eq_voteU_of_strict hSA hStrictU hM hN
          (hpartU_M'_ne u hux) (hpartU_N'_ne u hux hut)).symm
  -- Gadget pair `(x', d_x)` sums to `≥ 0` (`0` or `+1`).
  have hx'dx_nonneg : 0 ≤ I'.voteSuperU M' N' (Sum.inr 0) + I'.voteSuperW M' N' (Sum.inr 0) := by
    have hpMx' : I'.graph.partnerU M' (Sum.inr 0) = none := by
      rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heM', heu⟩
      rcases mem_insert.1 heM' with rfl | he1
      · simp [I'] at heu
      · rcases mem_insert.1 he1 with rfl | he0
        · simp [I'] at heu
        · obtain ⟨_, _, rfl⟩ := mem_map.1 he0; simp [I'] at heu
    have hpMdx : I'.graph.partnerW M' (Sum.inr 0) = some (Sum.inr 0) :=
      (I'.graph.partnerW_eq_some_iff hM').2 ⟨mem_insert_self _ _, rfl⟩
    by_cases h0N' : (Sum.inr 0 : E ⊕ Fin 4) ∈ N'
    · have h1not : (Sum.inr 1 : E ⊕ Fin 4) ∉ N' := fun h1 => by
        have := hN'.wEnd_inj _ h0N' _ h1 rfl; simp at this
      have hpNx' : I'.graph.partnerU N' (Sum.inr 0) = none := by
        rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heN', heu⟩; rcases e with e₀ | k
        · simp [I'] at heu
        · fin_cases k <;> simp [I'] at heu; exact h1not heN'
      have hpNdx : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 0) :=
        (I'.graph.partnerW_eq_some_iff hN').2 ⟨h0N', rfl⟩
      rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpMx', hpNx']),
        I'.voteSuperW_eq_zero_of_eq (by rw [hpMdx, hpNdx])]
      norm_num
    · by_cases h1N' : (Sum.inr 1 : E ⊕ Fin 4) ∈ N'
      · have hpNx' : I'.graph.partnerU N' (Sum.inr 0) = some (Sum.inr 1) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨h1N', rfl⟩
        have hpNdx : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 1) :=
          (I'.graph.partnerW_eq_some_iff hN').2 ⟨h1N', rfl⟩
        rw [I'.voteSuperU_eq_neg_one (by rw [hpMx', hpNx']; simp)
          (by
            rw [hpMx', hpNx']
            simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            change (-1 : ℝ) ≤ 1; norm_num),
          I'.voteSuperW_eq_one (by rw [hpMdx, hpNdx]; simp)
          (by
            rw [hpMdx, hpNdx]
            simp only [PrefInstance.valOptW_some]
            change (1 : ℝ) < 2; norm_num)]
        norm_num
      · have hpNx' : I'.graph.partnerU N' (Sum.inr 0) = none := by
          rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN', heu⟩; rcases e with e₀ | k
          · simp [I'] at heu
          · fin_cases k <;> simp [I'] at heu; exact h1N' heN'
        have hpNdx : I'.graph.partnerW N' (Sum.inr 0) = none := by
          rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN', hew⟩; rcases e with e₀ | k
          · simp [I'] at hew
          · fin_cases k <;> simp [I'] at hew
            · exact h0N' heN'
            · exact h1N' heN'
        rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpMx', hpNx']),
          I'.voteSuperW_eq_one (by rw [hpMdx, hpNdx]; simp)
          (by
            rw [hpMdx, hpNdx]
            simp only [PrefInstance.valOptW_none, PrefInstance.valOptW_some]
            change (-1 : ℝ) < 2; norm_num)]
        norm_num
  -- Gadget pair `(t', d_t)` sums to `≥ 0` (`0` or `+2`).
  have ht'dt_nonneg : 0 ≤ I'.voteSuperU M' N' (Sum.inr 1) + I'.voteSuperW M' N' (Sum.inr 1) := by
    have hpMt' : I'.graph.partnerU M' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerU_eq_some_iff hM').2 ⟨mem_insert_of_mem (mem_insert_self _ _), rfl⟩
    have hpMdt : I'.graph.partnerW M' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerW_eq_some_iff hM').2 ⟨mem_insert_of_mem (mem_insert_self _ _), rfl⟩
    by_cases h3N' : (Sum.inr 3 : E ⊕ Fin 4) ∈ N'
    · have hpNt' : I'.graph.partnerU N' (Sum.inr 1) = some (Sum.inr 3) :=
        (I'.graph.partnerU_eq_some_iff hN').2 ⟨h3N', rfl⟩
      have hpNdt : I'.graph.partnerW N' (Sum.inr 1) = some (Sum.inr 3) :=
        (I'.graph.partnerW_eq_some_iff hN').2 ⟨h3N', rfl⟩
      rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpMt', hpNt']),
        I'.voteSuperW_eq_zero_of_eq (by rw [hpMdt, hpNdt])]
      norm_num
    · have hpNt' : I'.graph.partnerU N' (Sum.inr 1) = none := by
        rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heN', heu⟩; rcases e with e₀ | k
        · simp [I'] at heu
        · fin_cases k <;> simp [I'] at heu; exact h3N' heN'
      have hvt' : I'.voteSuperU M' N' (Sum.inr 1) = 1 :=
        I'.voteSuperU_eq_one (by rw [hpMt', hpNt']; simp)
          (by
            rw [hpMt', hpNt']
            simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            change (-1 : ℝ) < 1; norm_num)
      have hvdt : -1 ≤ I'.voteSuperW M' N' (Sum.inr 1) := neg_one_le_voteSuperW I' M' N' _
      linarith
  have hd := hPop.delta_nonneg N hN
  rw [I.deltaVote_eq_sum_add] at hd
  rw [I'.deltaVoteSuper_eq_sum_add, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hSU : ∑ u : U, I.voteU M N u ≤ ∑ u : U, I'.voteSuperU M' N' (Sum.inl u) :=
    Finset.sum_le_sum fun u _ => hU_le u
  have hSW : ∑ w : W, I.voteW M N w ≤ ∑ w : W, I'.voteSuperW M' N' (Sum.inl w) :=
    Finset.sum_le_sum fun w _ => hW_eq w
  linarith


/-! ### Decidable polynomial-time validator for `PM0110Instance.Valid` -/

private lemma list_getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ}
    (hij : i = j) (hi : i < l.length) : l[i] = l[j]'(hij ▸ hi) := by
  subst hij; rfl

private lemma exists_filter_idx_equiv' {α : Type*} (l : List α) (p : α → Bool) :
    ∃ e : { i : Fin l.length // p l[i] = true } ≃ Fin (l.filter p).length,
      ∀ x, (l.filter p)[e x] = l[x.1] := by
  induction l with
  | nil =>
    refine ⟨⟨fun x => Fin.elim0 x.1, fun i => Fin.elim0 i,
      fun x => Fin.elim0 x.1, fun i => Fin.elim0 i⟩, fun x => Fin.elim0 x.1⟩
  | cons a t ih =>
    obtain ⟨e, he⟩ := ih
    cases hpa : p a
    · have hf : (a :: t).filter p = t.filter p := by simp [hpa]
      let eSub : { i : Fin (a :: t).length // p (a :: t)[i] = true } ≃
          { i : Fin t.length // p t[i] = true } :=
        { toFun := fun x => ⟨x.1.pred (by
            intro h0; have hx := x.2; rw [h0] at hx; simp [hpa] at hx),
            by have hx := x.2; rcases x with ⟨⟨_ | j, hj⟩, hx⟩
               · simp [hpa] at hx
               · exact hx⟩
          invFun := fun y => ⟨y.1.succ, y.2⟩
          left_inv := fun x => by
            rcases x with ⟨⟨_ | j, hj⟩, hx⟩
            · simp [hpa] at hx
            · rfl
          right_inv := fun ⟨⟨j, hj⟩, hy⟩ => rfl }
      refine ⟨eSub.trans (e.trans (finCongr (by rw [hf]))), fun x => ?_⟩
      rcases x with ⟨⟨_ | j, hj⟩, hx⟩
      · simp [hpa] at hx
      · simp only [Fin.getElem_fin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        have hEq : ((a :: t).filter p)[(e (eSub ⟨⟨j + 1, hj⟩, hx⟩)).1]'(by rw [hf]; exact (e _).2) =
            (t.filter p)[(e (eSub ⟨⟨j + 1, hj⟩, hx⟩)).1]'(e _).2 := by congr 1
        rw [hEq, ← Fin.getElem_fin, he]; rfl
    · have hf : (a :: t).filter p = a :: t.filter p := by simp [hpa]
      let eSub : { i : Fin (a :: t).length // p (a :: t)[i] = true } ≃
          Option { i : Fin t.length // p t[i] = true } :=
        { toFun := fun ⟨⟨k, hk⟩, hx⟩ => match k, hk, hx with
            | 0, _, _ => none
            | j + 1, hk, hx => some ⟨⟨j, Nat.lt_of_succ_lt_succ hk⟩, hx⟩
          invFun := fun o => match o with
            | none => ⟨⟨0, Nat.zero_lt_succ _⟩, hpa⟩
            | some y => ⟨y.1.succ, y.2⟩
          left_inv := fun x => by rcases x with ⟨⟨_ | j, hj⟩, hx⟩ <;> rfl
          right_inv := fun o => by cases o <;> rfl }
      let eFin : Option (Fin (t.filter p).length) ≃ Fin ((a :: t).filter p).length :=
        (finSuccEquiv (t.filter p).length).symm.trans
          (finCongr (by rw [hf, List.length_cons]))
      refine ⟨eSub.trans ((Equiv.optionCongr e).trans eFin), fun x => ?_⟩
      rcases x with ⟨⟨_ | j, hj⟩, hx⟩
      · have hval : ((eSub.trans ((Equiv.optionCongr e).trans eFin)) ⟨⟨0, hj⟩, hx⟩).1 = 0 := by
          simp [eSub, eFin]
        rw [Fin.getElem_fin, list_getElem_idx_eq hval]; simp [hf]
      · have hval : ((eSub.trans ((Equiv.optionCongr e).trans eFin)) ⟨⟨j + 1, hj⟩, hx⟩).1 =
            (e ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, hx⟩).1 + 1 := by
          simp [eSub, eFin]
        rw [Fin.getElem_fin, list_getElem_idx_eq hval]
        have hEq : ((a :: t).filter p)[(e ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, hx⟩).1 + 1]'(by
            rw [hf, List.length_cons]; exact Nat.succ_lt_succ (e _).2) =
            (a :: t.filter p)[(e ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, hx⟩).1 + 1]'(by
              rw [List.length_cons]; exact Nat.succ_lt_succ (e _).2) := by congr 1
        rw [hEq, List.getElem_cons_succ, ← Fin.getElem_fin, he]; rfl

/-- Indexed list of in-bounds edges `(e, idx)` of `P.inst`. -/
@[expose] def PM0110Instance.validIndexedEdges (P : PM0110Instance) : List (DiscreteEdge × ℕ) :=
  P.inst.edges.zipIdx.filter fun q => decide (q.1.1 < P.inst.nU) && decide (q.1.2.1 < P.inst.nW)

/-- Pairwise check on two indexed in-bounds edges covering simplicity, strictness, `y_prefers_z`,
and `z_prefers_y`. -/
@[expose] def PM0110Instance.pairEdgeOk (P : PM0110Instance) (q₁ q₂ : DiscreteEdge × ℕ) : Bool :=
  let e₁ := q₁.1; let e₂ := q₂.1
  let sameIdx := q₁.2 == q₂.2
  let simpleOk := sameIdx || !(e₁.1 == e₂.1 && e₁.2.1 == e₂.2.1)
  let strictUOk := sameIdx || !(e₁.1 == e₂.1) || !(e₁.2.2.1 == e₂.2.2.1)
  let strictWOk := sameIdx || !(e₁.2.1 == e₂.2.1) || !(e₁.2.2.2 == e₂.2.2.2)
  let yPrefOk := !(e₁.1 == P.x && e₁.2.1 == P.y && e₂.1 == P.z && e₂.2.1 == P.y) ||
    decide (e₁.2.2.2 < e₂.2.2.2)
  let zPrefOk := !(e₁.1 == P.z && !(e₁.2.1 == P.y) && e₂.1 == P.z && e₂.2.1 == P.y) ||
    decide (e₁.2.2.1 < e₂.2.2.1)
  simpleOk && strictUOk && strictWOk && yPrefOk && zPrefOk

/-- Decidable polynomial-time validator for `PM0110Instance.Valid`. -/
@[expose] def PM0110Instance.checkValid (P : PM0110Instance) : Bool :=
  let ies := P.validIndexedEdges
  let boundsOk := decide (P.x < P.inst.nU) && decide (P.y < P.inst.nW) &&
    decide (P.z < P.inst.nU) && decide (P.t < P.inst.nU) &&
    !(P.x == P.z) && !(P.t == P.x)
  let hasXY := ies.any fun q => q.1.1 == P.x && q.1.2.1 == P.y
  let hasZY := ies.any fun q => q.1.1 == P.z && q.1.2.1 == P.y
  let degOk := ies.all fun q =>
    (!(q.1.1 == P.x) || q.1.2.1 == P.y) &&
    (!(q.1.2.1 == P.y) || q.1.1 == P.z || q.1.1 == P.x)
  let pairOk := ies.all fun q₁ => ies.all fun q₂ => P.pairEdgeOk q₁ q₂
  boundsOk && hasXY && hasZY && degOk && pairOk

private lemma mem_validIndexedEdges_iff (P : PM0110Instance) (q : DiscreteEdge × ℕ) :
    q ∈ P.validIndexedEdges ↔
      ∃ e : P.inst.Edge, q = (P.inst.edges[e.1], e.1.1) := by
  unfold PM0110Instance.validIndexedEdges
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?]
  simp only [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨⟨hi, hget⟩, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨⟨⟨q.2, hi⟩, ?_, ?_⟩, ?_⟩
    · dsimp only [Fin.getElem_fin]; rw [hget]; exact hb.1
    · dsimp only [Fin.getElem_fin]; rw [hget]; exact hb.2
    · exact Prod.ext hget.symm rfl
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e.1.2, rfl⟩, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact e.2⟩

theorem PM0110Instance.checkValid_eq_true_iff (P : PM0110Instance) :
    P.checkValid = true ↔ P.Valid := by
  unfold PM0110Instance.checkValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, ht⟩, hxz⟩, htx⟩, ⟨qxy, hqxy, hqxy_eq⟩⟩,
      ⟨qzy, hqzy, hqzy_eq⟩⟩, hdeg⟩, hpair⟩
    obtain ⟨exy, rfl⟩ := (mem_validIndexedEdges_iff P qxy).1 hqxy
    obtain ⟨ezy, rfl⟩ := (mem_validIndexedEdges_iff P qzy).1 hqzy
    have hP : ∀ e₁ e₂ : P.inst.Edge,
        P.pairEdgeOk (P.inst.edges[e₁.1], e₁.1.1) (P.inst.edges[e₂.1], e₂.1.1) = true :=
      fun e₁ e₂ => hpair _ ((mem_validIndexedEdges_iff P _).2 ⟨e₁, rfl⟩)
        _ ((mem_validIndexedEdges_iff P _).2 ⟨e₂, rfl⟩)
    have hD : ∀ e : P.inst.Edge,
        ((P.inst.edges[e.1]).1 ≠ P.x ∨ (P.inst.edges[e.1]).2.1 = P.y) ∧
        (((P.inst.edges[e.1]).2.1 ≠ P.y ∨ (P.inst.edges[e.1]).1 = P.z) ∨
          (P.inst.edges[e.1]).1 = P.x) :=
      fun e => hdeg _ ((mem_validIndexedEdges_iff P _).2 ⟨e, rfl⟩)
    refine ⟨?_, ⟨?_, ?_⟩, hx, hy, hz, ht, hxz, htx,
      ⟨exy, Fin.ext hqxy_eq.1, Fin.ext hqxy_eq.2⟩,
      ⟨ezy, Fin.ext hqzy_eq.1, Fin.ext hqzy_eq.2⟩, ?_, ?_, ?_, ?_⟩
    · intro e₁ e₂ hu hw
      have h := hP e₁ e₂; unfold PM0110Instance.pairEdgeOk at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at h
      have hu' : (P.inst.edges[e₁.1]).1 = (P.inst.edges[e₂.1]).1 := congrArg Fin.val hu
      have hw' : (P.inst.edges[e₁.1]).2.1 = (P.inst.edges[e₂.1]).2.1 := congrArg Fin.val hw
      rcases h.1.1.1.1 with heq | (h1 | h2)
      · exact Subtype.ext (Fin.ext heq)
      · exact absurd hu' h1
      · exact absurd hw' h2
    · intro e₁ e₂ hne hu hv
      have h := hP e₁ e₂; unfold PM0110Instance.pairEdgeOk at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at h
      have hu' : (P.inst.edges[e₁.1]).1 = (P.inst.edges[e₂.1]).1 := congrArg Fin.val hu
      have hv' : (P.inst.edges[e₁.1]).2.2.1 = (P.inst.edges[e₂.1]).2.2.1 := by
        change ((P.inst.edges[e₁.1]).2.2.1 : ℝ) = ((P.inst.edges[e₂.1]).2.2.1 : ℝ) at hv
        exact_mod_cast hv
      rcases h.1.1.1.2 with (heq | h1) | h2
      · exact hne (Subtype.ext (Fin.ext heq))
      · exact h1 hu'
      · exact h2 hv'
    · intro e₁ e₂ hne hw hv
      have h := hP e₁ e₂; unfold PM0110Instance.pairEdgeOk at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at h
      have hw' : (P.inst.edges[e₁.1]).2.1 = (P.inst.edges[e₂.1]).2.1 := congrArg Fin.val hw
      have hv' : (P.inst.edges[e₁.1]).2.2.2 = (P.inst.edges[e₂.1]).2.2.2 := by
        change ((P.inst.edges[e₁.1]).2.2.2 : ℝ) = ((P.inst.edges[e₂.1]).2.2.2 : ℝ) at hv
        exact_mod_cast hv
      rcases h.1.1.2 with (heq | h1) | h2
      · exact hne (Subtype.ext (Fin.ext heq))
      · exact h1 hw'
      · exact h2 hv'
    · intro e hu
      rcases (hD e).1 with h1 | h2
      · exact absurd (congrArg Fin.val hu) h1
      · exact Fin.ext h2
    · intro e hw
      rcases (hD e).2 with (h1 | h2) | h3
      · exact absurd (congrArg Fin.val hw) h1
      · exact Or.inl (Fin.ext h2)
      · exact Or.inr (Fin.ext h3)
    · intro e₁ e₂ h1 h2 h3 h4
      have h := hP e₁ e₂; unfold PM0110Instance.pairEdgeOk at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at h
      have h1' : (P.inst.edges[e₁.1]).1 = P.x := congrArg Fin.val h1
      have h2' : (P.inst.edges[e₁.1]).2.1 = P.y := congrArg Fin.val h2
      have h3' : (P.inst.edges[e₂.1]).1 = P.z := congrArg Fin.val h3
      have h4' : (P.inst.edges[e₂.1]).2.1 = P.y := congrArg Fin.val h4
      rcases h.1.2 with (((hc | hc) | hc) | hc) | hlt
      · exact absurd h1' hc
      · exact absurd h2' hc
      · exact absurd h3' hc
      · exact absurd h4' hc
      · exact Nat.cast_lt.2 hlt
    · intro e₁ e₂ h1 h2 h3 h4
      have h := hP e₁ e₂; unfold PM0110Instance.pairEdgeOk at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at h
      have h1' : (P.inst.edges[e₁.1]).1 = P.z := congrArg Fin.val h1
      have h2' : (P.inst.edges[e₁.1]).2.1 ≠ P.y := fun he => h2 (Fin.ext he)
      have h3' : (P.inst.edges[e₂.1]).1 = P.z := congrArg Fin.val h3
      have h4' : (P.inst.edges[e₂.1]).2.1 = P.y := congrArg Fin.val h4
      rcases h.2 with (((hc | hc) | hc) | hc) | hlt
      · exact absurd h1' hc
      · exact absurd hc h2'
      · exact absurd h3' hc
      · exact absurd h4' hc
      · exact Nat.cast_lt.2 hlt
  · intro hV
    obtain ⟨exy, hxy1, hxy2⟩ := hV.exists_xy
    obtain ⟨ezy, hzy1, hzy2⟩ := hV.exists_zy
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hV.hx, hV.hy⟩, hV.hz⟩, hV.ht⟩, hV.x_ne_z⟩, hV.t_ne_x⟩,
      ⟨_, (mem_validIndexedEdges_iff P _).2 ⟨exy, rfl⟩,
        congrArg Fin.val hxy1, congrArg Fin.val hxy2⟩⟩,
      ⟨_, (mem_validIndexedEdges_iff P _).2 ⟨ezy, rfl⟩,
        congrArg Fin.val hzy1, congrArg Fin.val hzy2⟩⟩, ?_⟩, ?_⟩
    · intro q hq
      obtain ⟨e, rfl⟩ := (mem_validIndexedEdges_iff P q).1 hq
      refine ⟨?_, ?_⟩
      · by_cases hx : (P.inst.edges[e.1]).1 = P.x
        · exact Or.inr (congrArg Fin.val (hV.x_leaf e (Fin.ext hx)))
        · exact Or.inl hx
      · by_cases hy : (P.inst.edges[e.1]).2.1 = P.y
        · rcases hV.y_deg2 e (Fin.ext hy) with hz | hx
          · exact Or.inl (Or.inr (congrArg Fin.val hz))
          · exact Or.inr (congrArg Fin.val hx)
        · exact Or.inl (Or.inl hy)
    · intro q₁ hq₁ q₂ hq₂
      obtain ⟨e₁, rfl⟩ := (mem_validIndexedEdges_iff P q₁).1 hq₁
      obtain ⟨e₂, rfl⟩ := (mem_validIndexedEdges_iff P q₂).1 hq₂
      unfold PM0110Instance.pairEdgeOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases heq : e₁.1.1 = e₂.1.1
        · exact Or.inl heq
        · right; by_cases hu : (P.inst.edges[e₁.1]).1 = (P.inst.edges[e₂.1]).1
          · right; intro hw
            exact heq (congrArg (fun a : P.inst.Edge => a.1.1)
              (hV.simple e₁ e₂ (Fin.ext hu) (Fin.ext hw)))
          · exact Or.inl hu
      · by_cases heq : e₁.1.1 = e₂.1.1
        · exact Or.inl (Or.inl heq)
        · by_cases hu : (P.inst.edges[e₁.1]).1 = (P.inst.edges[e₂.1]).1
          · right; intro hv
            exact hV.strict.1 e₁ e₂ (fun h => heq (congrArg (fun a => a.1.1) h)) (Fin.ext hu)
              (by change ((P.inst.edges[e₁.1]).2.2.1 : ℝ) = _; exact congrArg Nat.cast hv)
          · exact Or.inl (Or.inr hu)
      · by_cases heq : e₁.1.1 = e₂.1.1
        · exact Or.inl (Or.inl heq)
        · by_cases hw : (P.inst.edges[e₁.1]).2.1 = (P.inst.edges[e₂.1]).2.1
          · right; intro hv
            exact hV.strict.2 e₁ e₂ (fun h => heq (congrArg (fun a => a.1.1) h)) (Fin.ext hw)
              (by change ((P.inst.edges[e₁.1]).2.2.2 : ℝ) = _; exact congrArg Nat.cast hv)
          · exact Or.inl (Or.inr hw)
      · by_cases h1 : (P.inst.edges[e₁.1]).1 = P.x
        · by_cases h2 : (P.inst.edges[e₁.1]).2.1 = P.y
          · by_cases h3 : (P.inst.edges[e₂.1]).1 = P.z
            · by_cases h4 : (P.inst.edges[e₂.1]).2.1 = P.y
              · exact Or.inr (Nat.cast_lt (α := ℝ).1
                  (hV.y_prefers_z e₁ e₂ (Fin.ext h1) (Fin.ext h2) (Fin.ext h3) (Fin.ext h4)))
              · exact Or.inl (Or.inr h4)
            · exact Or.inl (Or.inl (Or.inr h3))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · by_cases h1 : (P.inst.edges[e₁.1]).1 = P.z
        · by_cases h2 : (P.inst.edges[e₁.1]).2.1 = P.y
          · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
          · by_cases h3 : (P.inst.edges[e₂.1]).1 = P.z
            · by_cases h4 : (P.inst.edges[e₂.1]).2.1 = P.y
              · exact Or.inr (Nat.cast_lt (α := ℝ).1
                  (hV.z_prefers_y e₁ e₂ (Fin.ext h1) (fun h => h2 (congrArg Fin.val h))
                    (Fin.ext h3) (Fin.ext h4)))
              · exact Or.inl (Or.inr h4)
            · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))

/-! ### Concrete polynomial-time reduction `superReduce` and Theorem 6 -/

/-- Filtered in-bounds edges of `I`. -/
@[expose] def superValidEdges (I : DiscretePrefInstance) : List DiscreteEdge :=
  I.edges.filter fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)

/-- Score $r_U(x, y)$ of the unique edge $(x, y)$ in a valid `PM0110Instance`. -/
@[expose] def superScoreXY (P : PM0110Instance) : ℕ :=
  ((P.inst.edges.filter fun e =>
    decide (e.1 < P.inst.nU) && decide (e.2.1 < P.inst.nW) &&
    (e.1 == P.x) && (e.2.1 == P.y)).map fun e => e.2.2.1).sum

/-- Concrete discrete image of a valid `PM0110Instance` under the Section-6 gadget
(`main.tex:564-566`): all original edges have `rU` shifted by `+ 1`, followed by
`(x, d_x, rU_xy + 1, 2)`, `(x', d_x, 1, 1)`, `(t, d_t, 0, 1)`, `(t', d_t, 1, 1)`. -/
@[expose] def superReduceValid (P : PM0110Instance) : DiscretePrefInstance where
  nU := P.inst.nU + 2
  nW := P.inst.nW + 2
  edges :=
    ((superValidEdges P.inst).map fun e => (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2)) ++
    [(P.x, P.inst.nW, superScoreXY P + 1, 2),
     (P.inst.nU, P.inst.nW, 1, 1),
     (P.t, P.inst.nW + 1, 0, 1),
     (P.inst.nU + 1, P.inst.nW + 1, 1, 1)]

/-- Non-simple no-instance of `SuperPM_TwoTies` (two parallel edges `(0, 0)`). -/
@[expose] def noSuperInst : DiscretePrefInstance :=
  ⟨1, 1, [(0, 0, 0, 0), (0, 0, 0, 0)]⟩

private lemma noSuperInst_notMem : noSuperInst ∉ SuperPM_TwoTies := by
  rintro ⟨hS, _, _⟩
  have h := hS ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨1, by decide⟩, by decide⟩ rfl rfl
  simp at h

/-- Polynomial-time many-one reduction `PM0110Instance → DiscretePrefInstance` for Theorem 6
(`main.tex:557-597`). -/
@[expose] def superReduce (P : PM0110Instance) : DiscretePrefInstance :=
  if P.checkValid then superReduceValid P else noSuperInst

/-- Side-$U$ count of `superReduceValid P`. -/
@[simp] theorem superReduceValid_nU (P : PM0110Instance) :
    (superReduceValid P).nU = P.inst.nU + 2 := rfl

/-- Side-$W$ count of `superReduceValid P`. -/
@[simp] theorem superReduceValid_nW (P : PM0110Instance) :
    (superReduceValid P).nW = P.inst.nW + 2 := rfl

/-- When `P.checkValid = true`, `superReduce P` reduces to `superReduceValid P`. -/
theorem superReduce_of_valid {P : PM0110Instance} (hV : P.checkValid = true) :
    superReduce P = superReduceValid P := by
  unfold superReduce; simp [hV]

private lemma superScoreXY_eq {P : PM0110Instance} (hV : P.Valid) {e_xy : P.inst.Edge}
    (hu : P.inst.toPrefInstance.graph.uEnd e_xy = ⟨P.x, hV.hx⟩)
    (hw : P.inst.toPrefInstance.graph.wEnd e_xy = ⟨P.y, hV.hy⟩) :
    superScoreXY P = (P.inst.edges[e_xy.1]).2.2.1 := by
  let q : DiscreteEdge → Bool := fun e =>
    decide (e.1 < P.inst.nU) && decide (e.2.1 < P.inst.nW) && (e.1 == P.x) && (e.2.1 == P.y)
  obtain ⟨eF, heF⟩ := exists_filter_idx_equiv' P.inst.edges q
  have hqxy : q P.inst.edges[e_xy.1] = true := by
    simp only [q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨e_xy.2.1, e_xy.2.2⟩, congrArg Fin.val hu⟩, congrArg Fin.val hw⟩
  let x₀ : { i : Fin P.inst.edges.length // q P.inst.edges[i] = true } := ⟨e_xy.1, hqxy⟩
  have huniq : ∀ x : { i : Fin P.inst.edges.length // q P.inst.edges[i] = true }, x = x₀ := by
    intro ⟨i, hi⟩
    simp only [q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    have hEq := hV.simple ⟨i, hi.1.1.1, hi.1.1.2⟩ e_xy
      (Fin.ext (hi.1.2.trans (congrArg Fin.val hu).symm))
      (Fin.ext (hi.2.trans (congrArg Fin.val hw).symm))
    exact Subtype.ext (congrArg (fun e : P.inst.Edge => e.1) hEq)
  have hcard : (P.inst.edges.filter q).length = 1 := by
    have h1 := Fintype.card_congr eF
    rw [Fintype.card_fin] at h1
    let _ : Unique { i : Fin P.inst.edges.length // q P.inst.edges[i] = true } :=
      ⟨⟨x₀⟩, huniq⟩
    rw [Fintype.card_unique] at h1
    exact h1.symm
  have hlist : P.inst.edges.filter q = [P.inst.edges[e_xy.1]] := by
    apply List.ext_getElem (by simpa using hcard)
    intro j hj1 hj2
    have hj0 : j = 0 := by simp at hj2; omega
    subst hj0
    have hidx : eF x₀ = ⟨0, hj1⟩ := Fin.ext (by have := (eF x₀).2; omega)
    simpa [hidx] using heF x₀
  unfold superScoreXY
  change ((P.inst.edges.filter q).map fun e => e.2.2.1).sum = _
  rw [hlist]; simp

private noncomputable def superOrigEquiv (I : DiscretePrefInstance) :
    I.Edge ≃ Fin (superValidEdges I).length :=
  let p : DiscreteEdge → Bool := fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)
  let eF := Classical.choose (exists_filter_idx_equiv' I.edges p)
  { toFun := fun x => eF ⟨x.1, by simp only [p, Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩
    invFun := fun i => ⟨(eF.symm i).1, by
      have h := (eF.symm i).2; simp only [p, Bool.and_eq_true, decide_eq_true_eq] at h; exact h⟩
    left_inv := fun x => Subtype.ext (by
      have h := eF.symm_apply_apply
        ⟨x.1, by simp only [p, Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩
      exact congrArg (fun z : { i : Fin I.edges.length // p I.edges[i] = true } => z.1) h)
    right_inv := fun i => eF.apply_symm_apply i }

private lemma superOrigEquiv_getElem (I : DiscretePrefInstance) (x : I.Edge) :
    (superValidEdges I)[superOrigEquiv I x] = I.edges[x.1] :=
  Classical.choose_spec (exists_filter_idx_equiv' I.edges
    (fun e => decide (e.1 < I.nU) && decide (e.2.1 < I.nW)))
    ⟨x.1, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact x.2⟩

private lemma superReduceValid_wellFormed {P : PM0110Instance} (hV : P.Valid) :
    (superReduceValid P).WellFormed := by
  intro e he
  change e ∈ _ ++ _ at he
  rw [List.mem_append] at he
  rcases he with h1 | h2
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 h1
    unfold superValidEdges at he₀
    rw [List.mem_filter] at he₀
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he₀
    change e₀.1 < P.inst.nU + 2 ∧ e₀.2.1 < P.inst.nW + 2; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    change e.1 < P.inst.nU + 2 ∧ e.2.1 < P.inst.nW + 2
    have := hV.hx; have := hV.ht
    rcases h2 with rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- Order-preserving isomorphism between `addSuperGadget` and
`(superReduceValid P).toPrefInstance`. -/
private noncomputable def superReduceValid_iso {P : PM0110Instance} (hV : P.Valid)
    (e_xy : P.inst.Edge)
    (hxy_u : P.inst.toPrefInstance.graph.uEnd e_xy = ⟨P.x, hV.hx⟩)
    (hxy_w : P.inst.toPrefInstance.graph.wEnd e_xy = ⟨P.y, hV.hy⟩) :
    PrefInstanceIso (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy)
      (superReduceValid P).toPrefInstance := by
  let k := (superValidEdges P.inst).length
  have hlen : (superReduceValid P).edges.length = k + 4 := by
    unfold superReduceValid; simp [k]
  have hWF := superReduceValid_wellFormed hV
  let eU : Fin P.inst.nU ⊕ Fin 2 ≃ Fin (superReduceValid P).nU :=
    finSumFinEquiv.trans (Fin.castOrderIso rfl).toEquiv
  let eW : Fin P.inst.nW ⊕ Fin 2 ≃ Fin (superReduceValid P).nW :=
    finSumFinEquiv.trans (Fin.castOrderIso rfl).toEquiv
  let eE_fin : P.inst.Edge ⊕ Fin 4 ≃ Fin (superReduceValid P).edges.length :=
    (Equiv.sumCongr (superOrigEquiv P.inst) (Equiv.refl (Fin 4))).trans
      (finSumFinEquiv.trans (Fin.castOrderIso hlen.symm).toEquiv)
  let eE : P.inst.Edge ⊕ Fin 4 ≃ (superReduceValid P).Edge :=
    { toFun := fun x => ⟨eE_fin x, hWF _ (List.getElem_mem _)⟩
      invFun := fun y => eE_fin.symm y.1
      left_inv := fun x => eE_fin.symm_apply_apply x
      right_inv := fun y => Subtype.ext (eE_fin.apply_symm_apply y.1) }
  have hget : ∀ x : P.inst.Edge ⊕ Fin 4,
      (superReduceValid P).edges[(eE x).1] = match x with
      | Sum.inl e₀ =>
          let d := P.inst.edges[e₀.1]
          (d.1, d.2.1, d.2.2.1 + 1, d.2.2.2)
      | Sum.inr 0 => (P.x, P.inst.nW, (P.inst.edges[e_xy.1]).2.2.1 + 1, 2)
      | Sum.inr 1 => (P.inst.nU, P.inst.nW, 1, 1)
      | Sum.inr 2 => (P.t, P.inst.nW + 1, 0, 1)
      | Sum.inr 3 => (P.inst.nU + 1, P.inst.nW + 1, 1, 1) := by
    intro x
    rcases x with e₀ | ⟨j, hj⟩
    · have hidx : ((eE (Sum.inl e₀)).1 : ℕ) = (superOrigEquiv P.inst e₀).1 := rfl
      have hlt : (superOrigEquiv P.inst e₀).1 < ((superValidEdges P.inst).map
          fun e => (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2)).length := by
        rw [List.length_map]; exact (superOrigEquiv P.inst e₀).2
      rw [Fin.getElem_fin, list_getElem_idx_eq hidx]
      unfold superReduceValid; dsimp only
      rw [List.getElem_append_left hlt, List.getElem_map]
      simp only [← Fin.getElem_fin, superOrigEquiv_getElem]
    · have hidx : ((eE (Sum.inr ⟨j, hj⟩)).1 : ℕ) = k + j := rfl
      have hlen1 : ((superValidEdges P.inst).map
          fun e => (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2)).length = k := List.length_map _
      rw [Fin.getElem_fin, list_getElem_idx_eq hidx]
      unfold superReduceValid; dsimp only
      rw [List.getElem_append_right (by rw [hlen1]; omega)]
      have hsub : k + j - ((superValidEdges P.inst).map
          fun e => (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2)).length = j := by rw [hlen1]; omega
      rw [list_getElem_idx_eq hsub]
      interval_cases j
      · simp only [List.getElem_cons_zero, superScoreXY_eq hV hxy_u hxy_w]
      · rfl
      · rfl
      · rfl
  refine ⟨eU, eW, eE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; apply Fin.ext
    change ((superReduceValid P).edges[(eE x).1]).1 = _
    rw [hget x]; rcases x with e₀ | j
    · rfl
    · fin_cases j <;> rfl
  · intro x; apply Fin.ext
    change ((superReduceValid P).edges[(eE x).1]).2.1 = _
    rw [hget x]; rcases x with e₀ | j
    · rfl
    · fin_cases j <;> rfl
  · intro x₁ x₂ _
    have hv : ∀ x : P.inst.Edge ⊕ Fin 4,
        (superReduceValid P).toPrefInstance.valU (eE x) =
        (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU x := by
      intro x
      change (((superReduceValid P).edges[(eE x).1]).2.2.1 : ℝ) = _
      rw [hget x]; rcases x with e₀ | j
      · simp
      · fin_cases j <;> simp
    rw [hv x₁, hv x₂]
  · intro x₁ x₂ _
    have hv : ∀ x : P.inst.Edge ⊕ Fin 4,
        (superReduceValid P).toPrefInstance.valW (eE x) =
        (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW x := by
      intro x
      change (((superReduceValid P).edges[(eE x).1]).2.2.2 : ℝ) = _
      rw [hget x]; rcases x with e₀ | j
      · rfl
      · fin_cases j <;> simp
    rw [hv x₁, hv x₂]
  · intro x
    have h1 := (addSuperGadget_strictAcceptable P.inst.strictAcceptable_toPrefInstance
      ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).u_lt x
    have h2 := (superReduceValid P).strictAcceptable_toPrefInstance.u_lt (eE x)
    exact iff_of_true h1 h2
  · intro x
    have h1 := (addSuperGadget_strictAcceptable P.inst.strictAcceptable_toPrefInstance
      ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).w_lt x
    have h2 := (superReduceValid P).strictAcceptable_toPrefInstance.w_lt (eE x)
    exact iff_of_true h1 h2

private lemma superReduceValid_simple {P : PM0110Instance} (hV : P.Valid) :
    (superReduceValid P).Simple := by
  obtain ⟨e_xy, hxy_u, hxy_w⟩ := hV.exists_xy
  let φ := superReduceValid_iso hV e_xy hxy_u hxy_w
  intro a b hu hw
  obtain ⟨x, rfl⟩ := φ.eE.surjective a
  obtain ⟨y, rfl⟩ := φ.eE.surjective b
  rw [φ.uEnd_map, φ.uEnd_map] at hu; have hu' := φ.eU.injective hu
  rw [φ.wEnd_map, φ.wEnd_map] at hw; have hw' := φ.eW.injective hw
  congr 1
  rcases x with e₁ | i <;> rcases y with e₂ | j
  · exact congrArg Sum.inl (hV.simple e₁ e₂ (Sum.inl.inj hu') (Sum.inl.inj hw'))
  · fin_cases j <;> simp at hw'
  · fin_cases i <;> simp at hw'
  · fin_cases i <;> fin_cases j <;> simp [hV.t_ne_x, hV.t_ne_x.symm] at hu' hw' ⊢

private lemma superReduceValid_hasTwoTies {P : PM0110Instance} (hV : P.Valid) :
    (superReduceValid P).HasTwoAgentsSingleTie2 := by
  obtain ⟨e_xy, hxy_u, hxy_w⟩ := hV.exists_xy
  let φ := superReduceValid_iso hV e_xy hxy_u hxy_w
  let ux : Fin (superReduceValid P).nU := φ.eU (Sum.inl ⟨P.x, hV.hx⟩)
  let wdt : Fin (superReduceValid P).nW := φ.eW (Sum.inr 1)
  refine ⟨{Sum.inl ux, Sum.inr wdt},
    le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_singleton]),
    ?_, ?_, ?_, ?_⟩
  · intro u hu a b hne hua hub hv
    obtain ⟨u₀, rfl⟩ := φ.eU.surjective u
    obtain ⟨x, rfl⟩ := φ.eE.surjective a; obtain ⟨y, rfl⟩ := φ.eE.surjective b
    have hxy : x ≠ y := fun h => hne (congrArg φ.eE h)
    rw [φ.uEnd_map] at hua; have hxU := φ.eU.injective hua
    rw [φ.uEnd_map] at hub; have hyU := φ.eU.injective hub
    have hux_ne : u₀ ≠ Sum.inl ⟨P.x, hV.hx⟩ := fun h =>
      hu (by subst h; exact Finset.mem_insert_self _ _)
    have hvEq : (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU x =
        (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU y := by
      have h1 := φ.valU_lt_iff x y (hxU.trans hyU.symm)
      have h2 := φ.valU_lt_iff y x (hyU.trans hxU.symm)
      have hlt1 : ¬(addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU x <
          (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU y :=
        fun h => lt_irrefl _ (hv ▸ h1.1 h)
      have hlt2 : ¬(addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU y <
          (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valU x :=
        fun h => lt_irrefl _ (hv ▸ h2.1 h)
      exact le_antisymm (le_of_not_gt hlt2) (le_of_not_gt hlt1)
    have hEq := hxU.trans hyU.symm
    rcases x with e₁ | i <;> rcases y with e₂ | j
    · exact hV.strict.1 e₁ e₂ (fun h => hxy (congrArg Sum.inl h))
        (Sum.inl.inj hEq) (by simpa using hvEq)
    · fin_cases j
      · exact hux_ne (by simpa using hyU.symm)
      · simp at hEq
      · simp at hvEq; linarith [P.inst.toPrefInstance.valU_nonneg e₁]
      · simp at hEq
    · fin_cases i
      · exact hux_ne (by simpa using hxU.symm)
      · simp at hEq
      · simp at hvEq; linarith [P.inst.toPrefInstance.valU_nonneg e₂]
      · simp at hEq
    · fin_cases i <;> fin_cases j <;>
        simp [Fin.ext_iff, hV.t_ne_x, hV.t_ne_x.symm] at hxy hEq
  · intro w hw a b hne hwa hwb hv
    obtain ⟨w₀, rfl⟩ := φ.eW.surjective w
    obtain ⟨x, rfl⟩ := φ.eE.surjective a; obtain ⟨y, rfl⟩ := φ.eE.surjective b
    have hxy : x ≠ y := fun h => hne (congrArg φ.eE h)
    rw [φ.wEnd_map] at hwa; have hxW := φ.eW.injective hwa
    rw [φ.wEnd_map] at hwb; have hyW := φ.eW.injective hwb
    have hwdt_ne : w₀ ≠ Sum.inr 1 := fun h =>
      hw (by subst h; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hvEq : (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW x =
        (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW y := by
      have h1 := φ.valW_lt_iff x y (hxW.trans hyW.symm)
      have h2 := φ.valW_lt_iff y x (hyW.trans hxW.symm)
      have hlt1 : ¬(addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW x <
          (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW y :=
        fun h => lt_irrefl _ (hv ▸ h1.1 h)
      have hlt2 : ¬(addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW y <
          (addSuperGadget P.inst.toPrefInstance ⟨P.x, hV.hx⟩ ⟨P.t, hV.ht⟩ e_xy).valW x :=
        fun h => lt_irrefl _ (hv ▸ h2.1 h)
      exact le_antisymm (le_of_not_gt hlt2) (le_of_not_gt hlt1)
    have hEq := hxW.trans hyW.symm
    rcases x with e₁ | i <;> rcases y with e₂ | j
    · exact hV.strict.2 e₁ e₂ (fun h => hxy (congrArg Sum.inl h)) (Sum.inl.inj hEq) hvEq
    · fin_cases j <;> simp at hEq
    · fin_cases i <;> simp at hEq
    · fin_cases i <;> fin_cases j <;>
        first
        | (simp at hxy hEq hvEq; done)
        | exact hwdt_ne (by simpa using hxW.symm)
  · intro u hu
    have hux : u = ux := by
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu
      exact hu
    subst u
    refine ⟨φ.eE (Sum.inl e_xy), φ.eE (Sum.inr 0), fun a b hne hua hub _ => ?_⟩
    obtain ⟨x, rfl⟩ := φ.eE.surjective a; obtain ⟨y, rfl⟩ := φ.eE.surjective b
    have hxy : x ≠ y := fun h => hne (congrArg φ.eE h)
    have hmem : ∀ z : P.inst.Edge ⊕ Fin 4,
        (superReduceValid P).toPrefInstance.graph.uEnd (φ.eE z) = ux →
        z = Sum.inl e_xy ∨ z = Sum.inr 0 := fun z hz => by
      rw [φ.uEnd_map] at hz; have hz' := φ.eU.injective hz
      rcases z with e₀ | k
      · left; exact congrArg Sum.inl (hV.simple e₀ e_xy
          ((Sum.inl.inj hz').trans hxy_u.symm)
          ((hV.x_leaf e₀ (Sum.inl.inj hz')).trans hxy_w.symm))
      · fin_cases k <;> simp [hV.t_ne_x] at hz'
        exact Or.inr rfl
    rcases hmem x hua with rfl | rfl <;> rcases hmem y hub with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · intro w hw
    have hwdt : w = wdt := by
      simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at hw
      exact hw
    subst w
    refine ⟨φ.eE (Sum.inr 2), φ.eE (Sum.inr 3), fun a b hne hwa hwb _ => ?_⟩
    obtain ⟨x, rfl⟩ := φ.eE.surjective a; obtain ⟨y, rfl⟩ := φ.eE.surjective b
    have hxy : x ≠ y := fun h => hne (congrArg φ.eE h)
    have hmem : ∀ z : P.inst.Edge ⊕ Fin 4,
        (superReduceValid P).toPrefInstance.graph.wEnd (φ.eE z) = wdt →
        z = Sum.inr 2 ∨ z = Sum.inr 3 := fun z hz => by
      rw [φ.wEnd_map] at hz; have hz' := φ.eW.injective hz
      rcases z with e₀ | k
      · simp at hz'
      · fin_cases k <;> simp at hz'
        · exact Or.inl rfl
        · exact Or.inr rfl
    rcases hmem x hwa with rfl | rfl <;> rcases hmem y hwb with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy

/-- Exact yes-instance equivalence `superReduce P ∈ SuperPM_TwoTies ↔ P ∈ PM0110`. -/
theorem superReduce_mem_iff (P : PM0110Instance) :
    superReduce P ∈ SuperPM_TwoTies ↔ P ∈ PM0110 := by
  by_cases hv : P.checkValid = true
  · have hV : P.Valid := (P.checkValid_eq_true_iff).1 hv
    unfold superReduce; simp only [hv, ↓reduceIte]
    obtain ⟨e_xy, hxy_u, hxy_w⟩ := hV.exists_xy
    obtain ⟨e_zy, hzy_u, hzy_w⟩ := hV.exists_zy
    have hxz : (⟨P.x, hV.hx⟩ : Fin P.inst.nU) ≠ ⟨P.z, hV.hz⟩ :=
      fun h => hV.x_ne_z (congrArg Fin.val h)
    have htx : (⟨P.t, hV.ht⟩ : Fin P.inst.nU) ≠ ⟨P.x, hV.hx⟩ :=
      fun h => hV.t_ne_x (congrArg Fin.val h)
    have hx_leaf' : ∀ e : P.inst.Edge,
        P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hV.hx⟩ → e = e_xy := fun e hu =>
      hV.simple e e_xy (hu.trans hxy_u.symm) ((hV.x_leaf e hu).trans hxy_w.symm)
    have hz_pref' : ∀ e : P.inst.Edge,
        P.inst.toPrefInstance.graph.uEnd e = ⟨P.z, hV.hz⟩ → e ≠ e_zy →
        P.inst.toPrefInstance.valU e < P.inst.toPrefInstance.valU e_zy := fun e hu hne =>
      hV.z_prefers_y e e_zy hu
        (fun hw => hne (hV.simple e e_zy (hu.trans hzy_u.symm) (hw.trans hzy_w.symm))) hzy_u hzy_w
    let φ := superReduceValid_iso hV e_xy hxy_u hxy_w
    constructor
    · rintro ⟨_, _, M_out, hPopOut⟩
      have hPop' := φ.symm.isSuperPopular_mapFinset hPopOut
      obtain ⟨M, hPopM, hxy_not, ht_cov⟩ := super_claim10 P.inst.strictAcceptable_toPrefInstance
        hV.strict.1 hV.strict.2 hxy_u hxy_w hzy_u hzy_w hxz htx hx_leaf'
        (hV.y_prefers_z e_xy e_zy hxy_u hxy_w hzy_u hzy_w) hz_pref' hPop'
      refine ⟨hV, M, hPopM, fun e heM ⟨hu, hw⟩ => ?_, ht_cov⟩
      exact hxy_not ((hV.simple e e_xy (hu.trans hxy_u.symm) (hw.trans hxy_w.symm)) ▸ heM)
    · rintro ⟨_, M, hPopM, hNoXY, ht_cov⟩
      have hxy_not : e_xy ∉ M := fun h => hNoXY e_xy h ⟨hxy_u, hxy_w⟩
      obtain ⟨M', hPop'⟩ := super_claim11 P.inst.strictAcceptable_toPrefInstance
        hV.strict.1 hV.strict.2 hxy_u htx hx_leaf' hPopM hxy_not ht_cov
      exact ⟨superReduceValid_simple hV, superReduceValid_hasTwoTies hV,
        φ.mapFinset M', φ.isSuperPopular_mapFinset hPop'⟩
  · unfold superReduce; simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => absurd h noSuperInst_notMem, fun h => ?_⟩
    exact absurd ((P.checkValid_eq_true_iff).2 h.1) hv

/-! ### Polynomial-time computability of `checkValid` and `superReduce` -/

private lemma poly_boolNot {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !f x) enc encBool :=
  ComputableInPolyTime.bool_not.comp' hf

private lemma poly_boolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool := by
  have h := ComputableInPolyTime.ite' hf (ComputableInPolyTime.const true) hg
  have heq : (fun x => if f x = true then true else g x) = (fun x => f x || g x) := by
    funext x; cases f x <;> rfl
  rwa [heq] at h

private lemma computableInPolyTime_validIndexedEdges :
    ComputableInPolyTime PM0110Instance.validIndexedEdges encPM0110
      (encList (encPair encDiscreteEdge encUnary)) := by
  unfold PM0110Instance.validIndexedEdges
  have hI := computableInPolyTime_pm0110_inst ComputableInPolyTime.id'
  have hE := computableInPolyTime_discretePref_edges hI
  have hZ : ComputableInPolyTime (fun P : PM0110Instance => P.inst.edges.zipIdx)
      encPM0110 (encList (encPair encDiscreteEdge encUnary)) :=
    (ComputableInPolyTime.zipIdx encDiscreteEdge).comp' hE
  apply ComputableInPolyTime.filterWithInput hZ
  let encD := encPair encPM0110 (encPair encDiscreteEdge encUnary)
  have hP : ComputableInPolyTime (fun x : PM0110Instance × (DiscreteEdge × ℕ) => x.1)
      encD encPM0110 := ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hq : ComputableInPolyTime (fun x : PM0110Instance × (DiscreteEdge × ℕ) => x.2.1)
      encD encDiscreteEdge :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hnU := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_discretePref_nU (computableInPolyTime_pm0110_inst hP))
  have hnW := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_discretePref_nW (computableInPolyTime_pm0110_inst hP))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst' hq) hnU)
    (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hq)) hnW)

private lemma computableInPolyTime_checkValid :
    ComputableInPolyTime PM0110Instance.checkValid encPM0110 encBool := by
  unfold PM0110Instance.checkValid
  have hI := computableInPolyTime_pm0110_inst ComputableInPolyTime.id'
  have hnU := ComputableInPolyTime.unary_to_binary.comp' (computableInPolyTime_discretePref_nU hI)
  have hnW := ComputableInPolyTime.unary_to_binary.comp' (computableInPolyTime_discretePref_nW hI)
  have hx := computableInPolyTime_pm0110_x ComputableInPolyTime.id'
  have hy := computableInPolyTime_pm0110_y ComputableInPolyTime.id'
  have hz := computableInPolyTime_pm0110_z ComputableInPolyTime.id'
  have ht := computableInPolyTime_pm0110_t ComputableInPolyTime.id'
  have hB : ComputableInPolyTime (fun P : PM0110Instance =>
      decide (P.x < P.inst.nU) && decide (P.y < P.inst.nW) &&
      decide (P.z < P.inst.nU) && decide (P.t < P.inst.nU) &&
      !(P.x == P.z) && !(P.t == P.x)) encPM0110 encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.binary_lt' hx hnU)
              (ComputableInPolyTime.binary_lt' hy hnW))
            (ComputableInPolyTime.binary_lt' hz hnU))
          (ComputableInPolyTime.binary_lt' ht hnU))
        (poly_boolNot (ComputableInPolyTime.beq hx hz)))
      (poly_boolNot (ComputableInPolyTime.beq ht hx))
  have hIES := computableInPolyTime_validIndexedEdges
  let encQ := encPair encDiscreteEdge encUnary
  let encPQ := encPair encPM0110 encQ
  have hPQ_P : ComputableInPolyTime (fun x : PM0110Instance × (DiscreteEdge × ℕ) => x.1)
      encPQ encPM0110 := ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hPQ_e : ComputableInPolyTime (fun x : PM0110Instance × (DiscreteEdge × ℕ) => x.2.1)
      encPQ encDiscreteEdge :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hPQ_u := ComputableInPolyTime.fst' hPQ_e
  have hPQ_w := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hPQ_e)
  have hXY : ComputableInPolyTime (fun P : PM0110Instance =>
      P.validIndexedEdges.any fun q => q.1.1 == P.x && q.1.2.1 == P.y) encPM0110 encBool :=
    ComputableInPolyTime.anyWithInput hIES (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq hPQ_u (computableInPolyTime_pm0110_x hPQ_P))
      (ComputableInPolyTime.beq hPQ_w (computableInPolyTime_pm0110_y hPQ_P)))
  have hZY : ComputableInPolyTime (fun P : PM0110Instance =>
      P.validIndexedEdges.any fun q => q.1.1 == P.z && q.1.2.1 == P.y) encPM0110 encBool :=
    ComputableInPolyTime.anyWithInput hIES (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq hPQ_u (computableInPolyTime_pm0110_z hPQ_P))
      (ComputableInPolyTime.beq hPQ_w (computableInPolyTime_pm0110_y hPQ_P)))
  have hDeg : ComputableInPolyTime (fun P : PM0110Instance =>
      P.validIndexedEdges.all fun q =>
        (!(q.1.1 == P.x) || q.1.2.1 == P.y) &&
        (!(q.1.2.1 == P.y) || q.1.1 == P.z || q.1.1 == P.x)) encPM0110 encBool :=
    ComputableInPolyTime.allWithInput hIES (ComputableInPolyTime.bool_and'
      (poly_boolOr
        (poly_boolNot (ComputableInPolyTime.beq hPQ_u (computableInPolyTime_pm0110_x hPQ_P)))
        (ComputableInPolyTime.beq hPQ_w (computableInPolyTime_pm0110_y hPQ_P)))
      (poly_boolOr
        (poly_boolOr
          (poly_boolNot (ComputableInPolyTime.beq hPQ_w (computableInPolyTime_pm0110_y hPQ_P)))
          (ComputableInPolyTime.beq hPQ_u (computableInPolyTime_pm0110_z hPQ_P)))
        (ComputableInPolyTime.beq hPQ_u (computableInPolyTime_pm0110_x hPQ_P))))
  have hPair : ComputableInPolyTime (fun P : PM0110Instance =>
      P.validIndexedEdges.all fun q₁ => P.validIndexedEdges.all fun q₂ =>
        P.pairEdgeOk q₁ q₂) encPM0110 encBool := by
    apply ComputableInPolyTime.allWithInput hIES
    apply ComputableInPolyTime.allWithInput (hIES.comp' hPQ_P)
    let encT := encPair encPQ encQ
    have hT_P : ComputableInPolyTime
        (fun x : (PM0110Instance × (DiscreteEdge × ℕ)) × (DiscreteEdge × ℕ) => x.1.1)
        encT encPM0110 :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hT_q1 : ComputableInPolyTime
        (fun x : (PM0110Instance × (DiscreteEdge × ℕ)) × (DiscreteEdge × ℕ) => x.1.2)
        encT encQ :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hT_q2 : ComputableInPolyTime
        (fun x : (PM0110Instance × (DiscreteEdge × ℕ)) × (DiscreteEdge × ℕ) => x.2)
        encT encQ :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have he1 := ComputableInPolyTime.fst' hT_q1
    have he2 := ComputableInPolyTime.fst' hT_q2
    have hu1 := ComputableInPolyTime.fst' he1
    have hw1 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he1)
    have hrU1 :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he1))
    have hrW1 :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he1))
    have hu2 := ComputableInPolyTime.fst' he2
    have hw2 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he2)
    have hrU2 :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he2))
    have hrW2 :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he2))
    have hSame := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd' hT_q1) (ComputableInPolyTime.snd' hT_q2)
    have hPx := computableInPolyTime_pm0110_x hT_P
    have hPy := computableInPolyTime_pm0110_y hT_P
    have hPz := computableInPolyTime_pm0110_z hT_P
    unfold PM0110Instance.pairEdgeOk
    have hSimp := poly_boolOr hSame (poly_boolNot (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq hu1 hu2) (ComputableInPolyTime.beq hw1 hw2)))
    have hStrU := poly_boolOr (poly_boolOr hSame (poly_boolNot (ComputableInPolyTime.beq hu1 hu2)))
      (poly_boolNot (ComputableInPolyTime.beq hrU1 hrU2))
    have hStrW := poly_boolOr (poly_boolOr hSame (poly_boolNot (ComputableInPolyTime.beq hw1 hw2)))
      (poly_boolNot (ComputableInPolyTime.beq hrW1 hrW2))
    have hYP := poly_boolOr
      (poly_boolNot (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.beq hu1 hPx) (ComputableInPolyTime.beq hw1 hPy))
          (ComputableInPolyTime.beq hu2 hPz))
        (ComputableInPolyTime.beq hw2 hPy)))
      (ComputableInPolyTime.binary_lt' hrW1 hrW2)
    have hZP := poly_boolOr
      (poly_boolNot (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.beq hu1 hPz) (poly_boolNot (ComputableInPolyTime.beq hw1 hPy)))
          (ComputableInPolyTime.beq hu2 hPz))
        (ComputableInPolyTime.beq hw2 hPy)))
      (ComputableInPolyTime.binary_lt' hrU1 hrU2)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hSimp hStrU) hStrW) hYP) hZP
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hB hXY) hZY) hDeg) hPair

/-- `superReduce` is computable in polynomial time. -/
theorem computableInPolyTime_superReduce :
    ComputableInPolyTime superReduce encPM0110 encDiscretePrefInstance := by
  unfold superReduce
  have hI := computableInPolyTime_pm0110_inst ComputableInPolyTime.id'
  have hnU := computableInPolyTime_discretePref_nU hI
  have hnW := computableInPolyTime_discretePref_nW hI
  have hnUB := ComputableInPolyTime.unary_to_binary.comp' hnU
  have hnWB := ComputableInPolyTime.unary_to_binary.comp' hnW
  have hEdges := computableInPolyTime_discretePref_edges hI
  have hx := computableInPolyTime_pm0110_x ComputableInPolyTime.id'
  have ht := computableInPolyTime_pm0110_t ComputableInPolyTime.id'
  have hValidE : ComputableInPolyTime (fun P : PM0110Instance => superValidEdges P.inst)
      encPM0110 (encList encDiscreteEdge) := by
    unfold superValidEdges
    apply ComputableInPolyTime.filterWithInput hEdges
    let encPE := encPair encPM0110 encDiscreteEdge
    have hP : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.1)
        encPE encPM0110 := ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have he : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.2)
        encPE encDiscreteEdge := ComputableInPolyTime.snd' ComputableInPolyTime.id'
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst' he) (hnUB.comp' hP))
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he)) (hnWB.comp' hP))
  have hOrigShifted : ComputableInPolyTime
      (fun P : PM0110Instance =>
        (superValidEdges P.inst).map fun e => (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2))
      encPM0110 (encList encDiscreteEdge) := by
    apply ComputableInPolyTime.mapWithInput hValidE
    let encPE := encPair encPM0110 encDiscreteEdge
    have he : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.2)
        encPE encDiscreteEdge := ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have hu := ComputableInPolyTime.fst' he
    have hw := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he)
    have hrU := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he))
    have hrW := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he))
    exact hu.prod (hw.prod ((ComputableInPolyTime.binary_add' hrU
      (ComputableInPolyTime.const 1)).prod hrW))
  have hScoreXY : ComputableInPolyTime superScoreXY encPM0110 encNat := by
    unfold superScoreXY
    have hFilt : ComputableInPolyTime (fun P : PM0110Instance =>
        P.inst.edges.filter fun e =>
          decide (e.1 < P.inst.nU) && decide (e.2.1 < P.inst.nW) &&
          (e.1 == P.x) && (e.2.1 == P.y)) encPM0110 (encList encDiscreteEdge) := by
      apply ComputableInPolyTime.filterWithInput hEdges
      let encPE := encPair encPM0110 encDiscreteEdge
      have hP : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.1)
          encPE encPM0110 := ComputableInPolyTime.fst' ComputableInPolyTime.id'
      have he : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.2)
          encPE encDiscreteEdge := ComputableInPolyTime.snd' ComputableInPolyTime.id'
      have hu := ComputableInPolyTime.fst' he
      have hw := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' he)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.binary_lt' hu (hnUB.comp' hP))
            (ComputableInPolyTime.binary_lt' hw (hnWB.comp' hP)))
          (ComputableInPolyTime.beq hu (computableInPolyTime_pm0110_x hP)))
        (ComputableInPolyTime.beq hw (computableInPolyTime_pm0110_y hP))
    have hMap : ComputableInPolyTime (fun P : PM0110Instance =>
        (P.inst.edges.filter fun e =>
          decide (e.1 < P.inst.nU) && decide (e.2.1 < P.inst.nW) &&
          (e.1 == P.x) && (e.2.1 == P.y)).map fun e => e.2.2.1)
        encPM0110 (encList encNat) := by
      apply ComputableInPolyTime.mapWithInput hFilt
      have he : ComputableInPolyTime (fun x : PM0110Instance × DiscreteEdge => x.2)
          (encPair encPM0110 encDiscreteEdge) encDiscreteEdge :=
        ComputableInPolyTime.snd' ComputableInPolyTime.id'
      exact ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' he))
    exact ComputableInPolyTime.binary_sum.comp' hMap
  have k := @ComputableInPolyTime.const PM0110Instance ℕ encPM0110 encNat
  have mkE {f1 f2 f3 f4 : PM0110Instance → ℕ}
      (h1 : ComputableInPolyTime f1 encPM0110 encNat)
      (h2 : ComputableInPolyTime f2 encPM0110 encNat)
      (h3 : ComputableInPolyTime f3 encPM0110 encNat)
      (h4 : ComputableInPolyTime f4 encPM0110 encNat) :
      ComputableInPolyTime (fun P => (f1 P, f2 P, f3 P, f4 P)) encPM0110 encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have hg0 := mkE hx hnWB (ComputableInPolyTime.binary_add' hScoreXY (k 1)) (k 2)
  have hg1 := mkE hnUB hnWB (k 1) (k 1)
  have hg2 := mkE ht (ComputableInPolyTime.binary_add' hnWB (k 1)) (k 0) (k 1)
  have hg3 := mkE (ComputableInPolyTime.binary_add' hnUB (k 1))
    (ComputableInPolyTime.binary_add' hnWB (k 1)) (k 1) (k 1)
  have hGad := ComputableInPolyTime.cons' hg0 (ComputableInPolyTime.cons' hg1
    (ComputableInPolyTime.cons' hg2 (ComputableInPolyTime.cons' hg3
      (ComputableInPolyTime.const []))))
  have hValidOut : ComputableInPolyTime superReduceValid encPM0110 encDiscretePrefInstance := by
    unfold superReduceValid
    exact computableInPolyTime_discretePref_mk
      (ComputableInPolyTime.unary_add' hnU (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.unary_add' hnW (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.listAppend' hOrigShifted hGad)
  exact ComputableInPolyTime.ite' computableInPolyTime_checkValid
    hValidOut (ComputableInPolyTime.const noSuperInst)

/-- Polynomial-time many-one reduction `PM0110 ≤_p SuperPM_TwoTies` (`main.tex:561-597`). -/
theorem polyTimeReducible_PM0110_superPM_twoTies :
    PolyTimeReducible encPM0110 encDiscretePrefInstance PM0110 SuperPM_TwoTies :=
  ⟨superReduce, computableInPolyTime_superReduce, fun P => (superReduce_mem_iff P).symm⟩

/-- **Theorem 6** (`main.tex:557-559`): Deciding whether an instance of $\textsc{super-PM}$
admits a super-popular matching is NP-hard even with ordinary weak preferences where only two
agents have ties and both have just a single tie of length two (unconditional, under standard
Lean axioms). -/
theorem theorem_super_pop_npHard :
    NPHard encDiscretePrefInstance SuperPM_TwoTies :=
  pm0110_npHard.trans polyTimeReducible_PM0110_superPM_twoTies

end

end Papers.arxiv_2310_12269
