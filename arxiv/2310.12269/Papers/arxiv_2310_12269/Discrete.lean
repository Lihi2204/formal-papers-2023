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

public import Papers.arxiv_2310_12269.Algorithm
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Encodable Discrete Preference Instances and Order-Isomorphisms

This module defines the discrete, polynomial-time encodable representation `DiscretePrefInstance`
of finite bipartite matching instances with weak preferences, together with:
* order-preserving isomorphisms (`PrefInstanceIso`) transferring matching, stability, and
  popularity properties across representations;
* polynomial-time binary/unary encodings (`encDiscretePrefInstance`, `encDiscreteEdge`) compatible
  with `Cslib.Complexity.PolyTimeReducible` and `Turing.MultiTapeTM.ComputableInPolyTime`;
* the formal decision problems `MaxSMTI_OneSided`, `MaxWeakPM`, `MaxWeakPM_OneSided`, and
  `SuperPM_TwoTies` used in Theorems 2, 5, and 6 of `arXiv:2310.12269`.

## Main definitions

* `Papers.arxiv_2310_12269.PrefInstanceIso`: order-preserving isomorphism of `PrefInstance`s.
* `Papers.arxiv_2310_12269.DiscretePrefInstance`: finite bipartite instance with unary vertex
  counts `nU`, `nW` and a list of edges `(u, w, rU, rW)` carrying integer preference scores.
* `Papers.arxiv_2310_12269.encDiscretePrefInstance`: injective bitstring encoding into
  `List Bool`.
* `Papers.arxiv_2310_12269.MaxSMTI_OneSided`, `Papers.arxiv_2310_12269.MaxWeakPM`,
  `Papers.arxiv_2310_12269.MaxWeakPM_OneSided`, `Papers.arxiv_2310_12269.SuperPM_TwoTies`:
  formal decision problems for Sections 3, 5, and 6.
* `Papers.arxiv_2310_12269.DiscretePrefInstance.maxWeakPMCard`: exact maximum cardinality of a
  weakly-popular matching in a discrete instance.
-/

open Finset Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Order-preserving isomorphisms of `PrefInstance` -/

/-- An order-preserving isomorphism between two `PrefInstance`s: bijections on $U$, $W$, and $E$
compatible with graph incidence and preserving strict preference comparisons at every agent. -/
structure PrefInstanceIso {U₁ W₁ E₁ U₂ W₂ E₂ : Type*}
    (I₁ : PrefInstance U₁ W₁ E₁) (I₂ : PrefInstance U₂ W₂ E₂) where
  /-- Bijection on side $U$. -/
  eU : U₁ ≃ U₂
  /-- Bijection on side $W$. -/
  eW : W₁ ≃ W₂
  /-- Bijection on edges. -/
  eE : E₁ ≃ E₂
  /-- Compatibility with $U$-endpoints. -/
  uEnd_map : ∀ e, I₂.graph.uEnd (eE e) = eU (I₁.graph.uEnd e)
  /-- Compatibility with $W$-endpoints. -/
  wEnd_map : ∀ e, I₂.graph.wEnd (eE e) = eW (I₁.graph.wEnd e)
  /-- Order preservation on incident edges at each $u \in U$. -/
  valU_lt_iff : ∀ e₁ e₂, I₁.graph.uEnd e₁ = I₁.graph.uEnd e₂ →
    (I₁.valU e₁ < I₁.valU e₂ ↔ I₂.valU (eE e₁) < I₂.valU (eE e₂))
  /-- Order preservation on incident edges at each $w \in W$. -/
  valW_lt_iff : ∀ e₁ e₂, I₁.graph.wEnd e₁ = I₁.graph.wEnd e₂ →
    (I₁.valW e₁ < I₁.valW e₂ ↔ I₂.valW (eE e₁) < I₂.valW (eE e₂))
  /-- Strict acceptability preservation on side $U$. -/
  emptyU_lt_iff : ∀ e,
    I₁.emptyU (I₁.graph.uEnd e) < I₁.valU e ↔
      I₂.emptyU (I₂.graph.uEnd (eE e)) < I₂.valU (eE e)
  /-- Strict acceptability preservation on side $W$. -/
  emptyW_lt_iff : ∀ e,
    I₁.emptyW (I₁.graph.wEnd e) < I₁.valW e ↔
      I₂.emptyW (I₂.graph.wEnd (eE e)) < I₂.valW (eE e)

namespace PrefInstanceIso

variable {U₁ W₁ E₁ U₂ W₂ E₂ : Type*}
variable {I₁ : PrefInstance U₁ W₁ E₁} {I₂ : PrefInstance U₂ W₂ E₂}

/-- Inverse of a `PrefInstanceIso`. -/
def symm (φ : PrefInstanceIso I₁ I₂) : PrefInstanceIso I₂ I₁ where
  eU := φ.eU.symm
  eW := φ.eW.symm
  eE := φ.eE.symm
  uEnd_map e := by
    have h := φ.uEnd_map (φ.eE.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.eq_symm_apply _).2 h.symm
  wEnd_map e := by
    have h := φ.wEnd_map (φ.eE.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.eq_symm_apply _).2 h.symm
  valU_lt_iff e₁ e₂ h := by
    have h1 : I₁.graph.uEnd (φ.eE.symm e₁) = I₁.graph.uEnd (φ.eE.symm e₂) := by
      apply φ.eU.injective
      rw [← φ.uEnd_map, ← φ.uEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h
    have := φ.valU_lt_iff (φ.eE.symm e₁) (φ.eE.symm e₂) h1
    simpa only [Equiv.apply_symm_apply] using this.symm
  valW_lt_iff e₁ e₂ h := by
    have h1 : I₁.graph.wEnd (φ.eE.symm e₁) = I₁.graph.wEnd (φ.eE.symm e₂) := by
      apply φ.eW.injective
      rw [← φ.wEnd_map, ← φ.wEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h
    have := φ.valW_lt_iff (φ.eE.symm e₁) (φ.eE.symm e₂) h1
    simpa only [Equiv.apply_symm_apply] using this.symm
  emptyU_lt_iff e := by
    have := φ.emptyU_lt_iff (φ.eE.symm e)
    simpa only [Equiv.apply_symm_apply] using this.symm
  emptyW_lt_iff e := by
    have := φ.emptyW_lt_iff (φ.eE.symm e)
    simpa only [Equiv.apply_symm_apply] using this.symm

/-- Image of a finset of edges along `φ`. -/
def mapFinset (φ : PrefInstanceIso I₁ I₂) (M : Finset E₁) : Finset E₂ :=
  M.map φ.eE.toEmbedding

theorem mem_mapFinset_iff (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁} {e : E₂} :
    e ∈ φ.mapFinset M ↔ φ.eE.symm e ∈ M := by
  unfold mapFinset
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨φ.eE.symm e, h, by simp⟩

theorem apply_mem_mapFinset_iff (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁} {e : E₁} :
    φ.eE e ∈ φ.mapFinset M ↔ e ∈ M := by
  rw [mem_mapFinset_iff, Equiv.symm_apply_apply]

theorem card_mapFinset (φ : PrefInstanceIso I₁ I₂) (M : Finset E₁) :
    (φ.mapFinset M).card = M.card := by
  unfold mapFinset; exact Finset.card_map _

theorem symm_mapFinset_mapFinset (φ : PrefInstanceIso I₁ I₂) (M : Finset E₁) :
    φ.symm.mapFinset (φ.mapFinset M) = M := by
  ext e
  rw [mem_mapFinset_iff]
  change φ.eE e ∈ φ.mapFinset M ↔ e ∈ M
  exact φ.apply_mem_mapFinset_iff

theorem isMatching_mapFinset (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁}
    (hM : I₁.graph.IsMatching M) : I₂.graph.IsMatching (φ.mapFinset M) := by
  constructor
  · intro e₁ h₁ e₂ h₂ hu
    rw [mem_mapFinset_iff] at h₁ h₂
    have hu' : I₁.graph.uEnd (φ.eE.symm e₁) = I₁.graph.uEnd (φ.eE.symm e₂) := by
      apply φ.eU.injective
      rw [← φ.uEnd_map, ← φ.uEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hu
    exact φ.eE.symm.injective (hM.uEnd_inj _ h₁ _ h₂ hu')
  · intro e₁ h₁ e₂ h₂ hw
    rw [mem_mapFinset_iff] at h₁ h₂
    have hw' : I₁.graph.wEnd (φ.eE.symm e₁) = I₁.graph.wEnd (φ.eE.symm e₂) := by
      apply φ.eW.injective
      rw [← φ.wEnd_map, ← φ.wEnd_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hw
    exact φ.eE.symm.injective (hM.wEnd_inj _ h₁ _ h₂ hw')

theorem partnerU_mapFinset (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁}
    (hM : I₁.graph.IsMatching M) (u : U₁) :
    I₂.graph.partnerU (φ.mapFinset M) (φ.eU u) = (I₁.graph.partnerU M u).map φ.eE := by
  have hM' := φ.isMatching_mapFinset hM
  cases hp : I₁.graph.partnerU M u with
  | none =>
    simp only [Option.map_none]
    rw [I₂.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
    rintro ⟨e₂, he₂M, he₂u⟩
    rw [mem_mapFinset_iff] at he₂M
    have hu : I₁.graph.uEnd (φ.eE.symm e₂) = u := by
      apply φ.eU.injective
      rw [← φ.uEnd_map, Equiv.apply_symm_apply]; exact he₂u
    exact (I₁.graph.partnerU_eq_none_iff.1 hp) (BipartiteGraph.matchedU_iff.2 ⟨_, he₂M, hu⟩)
  | some e₁ =>
    simp only [Option.map_some]
    have ⟨he₁M, he₁u⟩ := (I₁.graph.partnerU_eq_some_iff hM).1 hp
    exact (I₂.graph.partnerU_eq_some_iff hM').2
      ⟨φ.apply_mem_mapFinset_iff.2 he₁M, by rw [φ.uEnd_map, he₁u]⟩

theorem partnerW_mapFinset (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁}
    (hM : I₁.graph.IsMatching M) (w : W₁) :
    I₂.graph.partnerW (φ.mapFinset M) (φ.eW w) = (I₁.graph.partnerW M w).map φ.eE := by
  have hM' := φ.isMatching_mapFinset hM
  cases hp : I₁.graph.partnerW M w with
  | none =>
    simp only [Option.map_none]
    rw [I₂.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
    rintro ⟨e₂, he₂M, he₂w⟩
    rw [mem_mapFinset_iff] at he₂M
    have hw : I₁.graph.wEnd (φ.eE.symm e₂) = w := by
      apply φ.eW.injective
      rw [← φ.wEnd_map, Equiv.apply_symm_apply]; exact he₂w
    exact (I₁.graph.partnerW_eq_none_iff.1 hp) (BipartiteGraph.matchedW_iff.2 ⟨_, he₂M, hw⟩)
  | some e₁ =>
    simp only [Option.map_some]
    have ⟨he₁M, he₁w⟩ := (I₁.graph.partnerW_eq_some_iff hM).1 hp
    exact (I₂.graph.partnerW_eq_some_iff hM').2
      ⟨φ.apply_mem_mapFinset_iff.2 he₁M, by rw [φ.wEnd_map, he₁w]⟩

private lemma valOptU_lt_iff_map (φ : PrefInstanceIso I₁ I₂) {u : U₁}
    {o₁ o₂ : Option E₁}
    (h1 : ∀ e, o₁ = some e → I₁.graph.uEnd e = u)
    (h2 : ∀ e, o₂ = some e → I₁.graph.uEnd e = u) :
    I₁.valOptU u o₁ < I₁.valOptU u o₂ ↔
      I₂.valOptU (φ.eU u) (o₁.map φ.eE) < I₂.valOptU (φ.eU u) (o₂.map φ.eE) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [PrefInstance.valOptU_none]
    | some e₂ =>
      simp only [Option.map_none, Option.map_some, PrefInstance.valOptU_none,
        PrefInstance.valOptU_some]
      have hu₂ := h2 e₂ rfl
      rw [← hu₂, ← φ.uEnd_map e₂]
      exact φ.emptyU_lt_iff e₂
  | some e₁ =>
    cases o₂ with
    | none =>
      simp only [Option.map_none, Option.map_some, PrefInstance.valOptU_none,
        PrefInstance.valOptU_some]
      have hL : ¬ I₁.valU e₁ < I₁.emptyU u := by linarith [I₁.valU_nonneg e₁, I₁.emptyU_nonpos u]
      have hR : ¬ I₂.valU (φ.eE e₁) < I₂.emptyU (φ.eU u) := by
        linarith [I₂.valU_nonneg (φ.eE e₁), I₂.emptyU_nonpos (φ.eU u)]
      exact iff_of_false hL hR
    | some e₂ =>
      simp only [Option.map_some, PrefInstance.valOptU_some]
      exact φ.valU_lt_iff e₁ e₂ ((h1 e₁ rfl).trans (h2 e₂ rfl).symm)

private lemma valOptW_lt_iff_map (φ : PrefInstanceIso I₁ I₂) {w : W₁}
    {o₁ o₂ : Option E₁}
    (h1 : ∀ e, o₁ = some e → I₁.graph.wEnd e = w)
    (h2 : ∀ e, o₂ = some e → I₁.graph.wEnd e = w) :
    I₁.valOptW w o₁ < I₁.valOptW w o₂ ↔
      I₂.valOptW (φ.eW w) (o₁.map φ.eE) < I₂.valOptW (φ.eW w) (o₂.map φ.eE) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [PrefInstance.valOptW_none]
    | some e₂ =>
      simp only [Option.map_none, Option.map_some, PrefInstance.valOptW_none,
        PrefInstance.valOptW_some]
      have hw₂ := h2 e₂ rfl
      rw [← hw₂, ← φ.wEnd_map e₂]
      exact φ.emptyW_lt_iff e₂
  | some e₁ =>
    cases o₂ with
    | none =>
      simp only [Option.map_none, Option.map_some, PrefInstance.valOptW_none,
        PrefInstance.valOptW_some]
      have hL : ¬ I₁.valW e₁ < I₁.emptyW w := by linarith [I₁.valW_nonneg e₁, I₁.emptyW_nonpos w]
      have hR : ¬ I₂.valW (φ.eE e₁) < I₂.emptyW (φ.eW w) := by
        linarith [I₂.valW_nonneg (φ.eE e₁), I₂.emptyW_nonpos (φ.eW w)]
      exact iff_of_false hL hR
    | some e₂ =>
      simp only [Option.map_some, PrefInstance.valOptW_some]
      exact φ.valW_lt_iff e₁ e₂ ((h1 e₁ rfl).trans (h2 e₂ rfl).symm)

theorem isWeaklyStable_mapFinset (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁}
    (hM : I₁.IsWeaklyStable M) : I₂.IsWeaklyStable (φ.mapFinset M) := by
  refine ⟨φ.isMatching_mapFinset hM.isMatching, fun e₂ ⟨hnotM, hu, hw⟩ => ?_⟩
  obtain ⟨e₁, rfl⟩ := φ.eE.surjective e₂
  have hnotM₁ : e₁ ∉ M := fun h => hnotM (φ.apply_mem_mapFinset_iff.2 h)
  rw [φ.uEnd_map, φ.partnerU_mapFinset hM.isMatching] at hu
  rw [φ.wEnd_map, φ.partnerW_mapFinset hM.isMatching] at hw
  have hu₁ : I₁.valOptU (I₁.graph.uEnd e₁) (I₁.graph.partnerU M (I₁.graph.uEnd e₁)) <
      I₁.valU e₁ := by
    have hiff := φ.valOptU_lt_iff_map (u := I₁.graph.uEnd e₁)
      (o₁ := I₁.graph.partnerU M (I₁.graph.uEnd e₁)) (o₂ := some e₁)
      (fun e he => ((I₁.graph.partnerU_eq_some_iff hM.isMatching).1 he).2)
      (fun e he => by cases he; rfl)
    simp only [Option.map_some, PrefInstance.valOptU_some] at hiff
    exact hiff.2 hu
  have hw₁ : I₁.valOptW (I₁.graph.wEnd e₁) (I₁.graph.partnerW M (I₁.graph.wEnd e₁)) <
      I₁.valW e₁ := by
    have hiff := φ.valOptW_lt_iff_map (w := I₁.graph.wEnd e₁)
      (o₁ := I₁.graph.partnerW M (I₁.graph.wEnd e₁)) (o₂ := some e₁)
      (fun e he => ((I₁.graph.partnerW_eq_some_iff hM.isMatching).1 he).2)
      (fun e he => by cases he; rfl)
    simp only [Option.map_some, PrefInstance.valOptW_some] at hiff
    exact hiff.2 hw
  exact hM.no_blocking e₁ ⟨hnotM₁, hu₁, hw₁⟩

theorem voteU_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (u : U₁) :
    I₂.voteU (φ.mapFinset M) (φ.mapFinset N) (φ.eU u) = I₁.voteU M N u := by
  have hlt1 := φ.valOptU_lt_iff_map (u := u)
    (o₁ := I₁.graph.partnerU N u) (o₂ := I₁.graph.partnerU M u)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hN).1 he).2)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hM).1 he).2)
  have hlt2 := φ.valOptU_lt_iff_map (u := u)
    (o₁ := I₁.graph.partnerU M u) (o₂ := I₁.graph.partnerU N u)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hM).1 he).2)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hN).1 he).2)
  rcases lt_trichotomy (I₁.valOptU u (I₁.graph.partnerU N u))
      (I₁.valOptU u (I₁.graph.partnerU M u)) with h1 | heq | h2
  · rw [I₁.voteU_eq_one h1, I₂.voteU_eq_one]
    rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]; exact hlt1.1 h1
  · rw [I₁.voteU_eq_zero_of_val_eq heq.symm, I₂.voteU_eq_zero_of_val_eq]
    rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]
    have h1' : ¬ I₂.valOptU (φ.eU u) ((I₁.graph.partnerU N u).map φ.eE) <
        I₂.valOptU (φ.eU u) ((I₁.graph.partnerU M u).map φ.eE) := fun h =>
      lt_irrefl _ (heq ▸ hlt1.2 h)
    have h2' : ¬ I₂.valOptU (φ.eU u) ((I₁.graph.partnerU M u).map φ.eE) <
        I₂.valOptU (φ.eU u) ((I₁.graph.partnerU N u).map φ.eE) := fun h =>
      lt_irrefl _ (heq ▸ hlt2.2 h)
    exact le_antisymm (le_of_not_gt h1') (le_of_not_gt h2')
  · rw [I₁.voteU_eq_neg_one h2, I₂.voteU_eq_neg_one]
    rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]; exact hlt2.1 h2

theorem voteW_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (w : W₁) :
    I₂.voteW (φ.mapFinset M) (φ.mapFinset N) (φ.eW w) = I₁.voteW M N w := by
  have hlt1 := φ.valOptW_lt_iff_map (w := w)
    (o₁ := I₁.graph.partnerW N w) (o₂ := I₁.graph.partnerW M w)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hN).1 he).2)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hM).1 he).2)
  have hlt2 := φ.valOptW_lt_iff_map (w := w)
    (o₁ := I₁.graph.partnerW M w) (o₂ := I₁.graph.partnerW N w)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hM).1 he).2)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hN).1 he).2)
  rcases lt_trichotomy (I₁.valOptW w (I₁.graph.partnerW N w))
      (I₁.valOptW w (I₁.graph.partnerW M w)) with h1 | heq | h2
  · rw [I₁.voteW_eq_one h1, I₂.voteW_eq_one]
    rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]; exact hlt1.1 h1
  · rw [I₁.voteW_eq_zero_of_val_eq heq.symm, I₂.voteW_eq_zero_of_val_eq]
    rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]
    have h1' : ¬ I₂.valOptW (φ.eW w) ((I₁.graph.partnerW N w).map φ.eE) <
        I₂.valOptW (φ.eW w) ((I₁.graph.partnerW M w).map φ.eE) := fun h =>
      lt_irrefl _ (heq ▸ hlt1.2 h)
    have h2' : ¬ I₂.valOptW (φ.eW w) ((I₁.graph.partnerW M w).map φ.eE) <
        I₂.valOptW (φ.eW w) ((I₁.graph.partnerW N w).map φ.eE) := fun h =>
      lt_irrefl _ (heq ▸ hlt2.2 h)
    exact le_antisymm (le_of_not_gt h1') (le_of_not_gt h2')
  · rw [I₁.voteW_eq_neg_one h2, I₂.voteW_eq_neg_one]
    rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]; exact hlt2.1 h2

theorem voteWeakU_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (u : U₁) :
    I₂.voteWeakU (φ.mapFinset M) (φ.mapFinset N) (φ.eU u) = I₁.voteWeakU M N u := by
  have hlt := φ.valOptU_lt_iff_map (u := u)
    (o₁ := I₁.graph.partnerU M u) (o₂ := I₁.graph.partnerU N u)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hM).1 he).2)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hN).1 he).2)
  by_cases heq : I₁.graph.partnerU M u = I₁.graph.partnerU N u
  · rw [I₁.voteWeakU_eq_zero_of_eq heq, I₂.voteWeakU_eq_zero_of_eq]
    rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN, heq]
  · have hne' : I₂.graph.partnerU (φ.mapFinset M) (φ.eU u) ≠
        I₂.graph.partnerU (φ.mapFinset N) (φ.eU u) := by
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]
      exact fun h => heq (Option.map_injective φ.eE.injective h)
    by_cases h1 : I₁.valOptU u (I₁.graph.partnerU M u) < I₁.valOptU u (I₁.graph.partnerU N u)
    · rw [I₁.voteWeakU_eq_neg_one heq h1, I₂.voteWeakU_eq_neg_one hne']
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]; exact hlt.1 h1
    · rw [I₁.voteWeakU_eq_one heq (le_of_not_gt h1), I₂.voteWeakU_eq_one hne']
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]
      exact le_of_not_gt (fun h => h1 (hlt.2 h))

theorem voteWeakW_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (w : W₁) :
    I₂.voteWeakW (φ.mapFinset M) (φ.mapFinset N) (φ.eW w) = I₁.voteWeakW M N w := by
  have hlt := φ.valOptW_lt_iff_map (w := w)
    (o₁ := I₁.graph.partnerW M w) (o₂ := I₁.graph.partnerW N w)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hM).1 he).2)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hN).1 he).2)
  by_cases heq : I₁.graph.partnerW M w = I₁.graph.partnerW N w
  · rw [I₁.voteWeakW_eq_zero_of_eq heq, I₂.voteWeakW_eq_zero_of_eq]
    rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN, heq]
  · have hne' : I₂.graph.partnerW (φ.mapFinset M) (φ.eW w) ≠
        I₂.graph.partnerW (φ.mapFinset N) (φ.eW w) := by
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]
      exact fun h => heq (Option.map_injective φ.eE.injective h)
    by_cases h1 : I₁.valOptW w (I₁.graph.partnerW M w) < I₁.valOptW w (I₁.graph.partnerW N w)
    · rw [I₁.voteWeakW_eq_neg_one heq h1, I₂.voteWeakW_eq_neg_one hne']
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]; exact hlt.1 h1
    · rw [I₁.voteWeakW_eq_one heq (le_of_not_gt h1), I₂.voteWeakW_eq_one hne']
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]
      exact le_of_not_gt (fun h => h1 (hlt.2 h))

theorem voteSuperU_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (u : U₁) :
    I₂.voteSuperU (φ.mapFinset M) (φ.mapFinset N) (φ.eU u) = I₁.voteSuperU M N u := by
  have hlt := φ.valOptU_lt_iff_map (u := u)
    (o₁ := I₁.graph.partnerU N u) (o₂ := I₁.graph.partnerU M u)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hN).1 he).2)
    (fun e he => ((I₁.graph.partnerU_eq_some_iff hM).1 he).2)
  by_cases heq : I₁.graph.partnerU M u = I₁.graph.partnerU N u
  · rw [I₁.voteSuperU_eq_zero_of_eq heq, I₂.voteSuperU_eq_zero_of_eq]
    rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN, heq]
  · have hne' : I₂.graph.partnerU (φ.mapFinset M) (φ.eU u) ≠
        I₂.graph.partnerU (φ.mapFinset N) (φ.eU u) := by
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]
      exact fun h => heq (Option.map_injective φ.eE.injective h)
    by_cases h1 : I₁.valOptU u (I₁.graph.partnerU N u) < I₁.valOptU u (I₁.graph.partnerU M u)
    · rw [I₁.voteSuperU_eq_one heq h1, I₂.voteSuperU_eq_one hne']
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]; exact hlt.1 h1
    · rw [I₁.voteSuperU_eq_neg_one heq (le_of_not_gt h1), I₂.voteSuperU_eq_neg_one hne']
      rw [φ.partnerU_mapFinset hM, φ.partnerU_mapFinset hN]
      exact le_of_not_gt (fun h => h1 (hlt.2 h))

theorem voteSuperW_mapFinset (φ : PrefInstanceIso I₁ I₂) {M N : Finset E₁}
    (hM : I₁.graph.IsMatching M) (hN : I₁.graph.IsMatching N) (w : W₁) :
    I₂.voteSuperW (φ.mapFinset M) (φ.mapFinset N) (φ.eW w) = I₁.voteSuperW M N w := by
  have hlt := φ.valOptW_lt_iff_map (w := w)
    (o₁ := I₁.graph.partnerW N w) (o₂ := I₁.graph.partnerW M w)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hN).1 he).2)
    (fun e he => ((I₁.graph.partnerW_eq_some_iff hM).1 he).2)
  by_cases heq : I₁.graph.partnerW M w = I₁.graph.partnerW N w
  · rw [I₁.voteSuperW_eq_zero_of_eq heq, I₂.voteSuperW_eq_zero_of_eq]
    rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN, heq]
  · have hne' : I₂.graph.partnerW (φ.mapFinset M) (φ.eW w) ≠
        I₂.graph.partnerW (φ.mapFinset N) (φ.eW w) := by
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]
      exact fun h => heq (Option.map_injective φ.eE.injective h)
    by_cases h1 : I₁.valOptW w (I₁.graph.partnerW N w) < I₁.valOptW w (I₁.graph.partnerW M w)
    · rw [I₁.voteSuperW_eq_one heq h1, I₂.voteSuperW_eq_one hne']
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]; exact hlt.1 h1
    · rw [I₁.voteSuperW_eq_neg_one heq (le_of_not_gt h1), I₂.voteSuperW_eq_neg_one hne']
      rw [φ.partnerW_mapFinset hM, φ.partnerW_mapFinset hN]
      exact le_of_not_gt (fun h => h1 (hlt.2 h))

theorem isPopular_mapFinset [Fintype U₁] [Fintype W₁] [Fintype U₂] [Fintype W₂]
    (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁} (hM : I₁.IsPopular M) :
    I₂.IsPopular (φ.mapFinset M) := by
  refine ⟨φ.isMatching_mapFinset hM.isMatching, fun N₂ hN₂ => ?_⟩
  let N₁ := φ.symm.mapFinset N₂
  have hN₁ : I₁.graph.IsMatching N₁ := φ.symm.isMatching_mapFinset hN₂
  have hN₂eq : φ.mapFinset N₁ = N₂ := φ.symm.symm_mapFinset_mapFinset N₂
  rw [← hN₂eq, I₂.deltaVote_eq_sum_add]
  have hU := Fintype.sum_equiv φ.eU (fun u => I₁.voteU M N₁ u)
    (fun u₂ => I₂.voteU (φ.mapFinset M) (φ.mapFinset N₁) u₂)
    (fun u => (φ.voteU_mapFinset hM.isMatching hN₁ u).symm)
  have hW := Fintype.sum_equiv φ.eW (fun w => I₁.voteW M N₁ w)
    (fun w₂ => I₂.voteW (φ.mapFinset M) (φ.mapFinset N₁) w₂)
    (fun w => (φ.voteW_mapFinset hM.isMatching hN₁ w).symm)
  rw [← hU, ← hW, ← I₁.deltaVote_eq_sum_add]
  exact hM.delta_nonneg N₁ hN₁

theorem isWeaklyPopular_mapFinset [Fintype U₁] [Fintype W₁] [Fintype U₂] [Fintype W₂]
    (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁} (hM : I₁.IsWeaklyPopular M) :
    I₂.IsWeaklyPopular (φ.mapFinset M) := by
  refine ⟨φ.isMatching_mapFinset hM.isMatching, fun N₂ hN₂ => ?_⟩
  let N₁ := φ.symm.mapFinset N₂
  have hN₁ : I₁.graph.IsMatching N₁ := φ.symm.isMatching_mapFinset hN₂
  have hN₂eq : φ.mapFinset N₁ = N₂ := φ.symm.symm_mapFinset_mapFinset N₂
  rw [← hN₂eq, I₂.deltaVoteWeak_eq_sum_add]
  have hU := Fintype.sum_equiv φ.eU (fun u => I₁.voteWeakU M N₁ u)
    (fun u₂ => I₂.voteWeakU (φ.mapFinset M) (φ.mapFinset N₁) u₂)
    (fun u => (φ.voteWeakU_mapFinset hM.isMatching hN₁ u).symm)
  have hW := Fintype.sum_equiv φ.eW (fun w => I₁.voteWeakW M N₁ w)
    (fun w₂ => I₂.voteWeakW (φ.mapFinset M) (φ.mapFinset N₁) w₂)
    (fun w => (φ.voteWeakW_mapFinset hM.isMatching hN₁ w).symm)
  rw [← hU, ← hW, ← I₁.deltaVoteWeak_eq_sum_add]
  exact hM.delta_nonneg N₁ hN₁

theorem isSuperPopular_mapFinset [Fintype U₁] [Fintype W₁] [Fintype U₂] [Fintype W₂]
    (φ : PrefInstanceIso I₁ I₂) {M : Finset E₁} (hM : I₁.IsSuperPopular M) :
    I₂.IsSuperPopular (φ.mapFinset M) := by
  refine ⟨φ.isMatching_mapFinset hM.isMatching, fun N₂ hN₂ => ?_⟩
  let N₁ := φ.symm.mapFinset N₂
  have hN₁ : I₁.graph.IsMatching N₁ := φ.symm.isMatching_mapFinset hN₂
  have hN₂eq : φ.mapFinset N₁ = N₂ := φ.symm.symm_mapFinset_mapFinset N₂
  rw [← hN₂eq, I₂.deltaVoteSuper_eq_sum_add]
  have hU := Fintype.sum_equiv φ.eU (fun u => I₁.voteSuperU M N₁ u)
    (fun u₂ => I₂.voteSuperU (φ.mapFinset M) (φ.mapFinset N₁) u₂)
    (fun u => (φ.voteSuperU_mapFinset hM.isMatching hN₁ u).symm)
  have hW := Fintype.sum_equiv φ.eW (fun w => I₁.voteSuperW M N₁ w)
    (fun w₂ => I₂.voteSuperW (φ.mapFinset M) (φ.mapFinset N₁) w₂)
    (fun w => (φ.voteSuperW_mapFinset hM.isMatching hN₁ w).symm)
  rw [← hU, ← hW, ← I₁.deltaVoteSuper_eq_sum_add]
  exact hM.delta_nonneg N₁ hN₁

end PrefInstanceIso

/-! ### Discrete encodable preference instances -/

/-- A discrete edge `(u, w, rU, rW)` joining $u \in \mathrm{Fin}\,n_U$ and $w \in \mathrm{Fin}\,n_W$
with non-negative integer preference scores $r_U$ (for $u$) and $r_W$ (for $w$). -/
abbrev DiscreteEdge := ℕ × ℕ × ℕ × ℕ

/-- A finite bipartite weak-preference instance represented concretely for Turing-machine
polynomial-time complexity: vertex counts `nU`, `nW` (encoded in unary, representing the lists
of agents on sides $U$ and $W$) and a list of weighted edges `(u, w, rU, rW)`. -/
@[ext]
structure DiscretePrefInstance where
  /-- Number of agents on side $U$. -/
  nU : ℕ
  /-- Number of agents on side $W$. -/
  nW : ℕ
  /-- Edge list `(u, w, rU, rW)` with integer preference scores `rU`, `rW` (higher is better). -/
  edges : List DiscreteEdge
  deriving DecidableEq, Inhabited

/-- Binary encoding of a discrete edge `(u, w, rU, rW)`. -/
@[expose] def encDiscreteEdge : DiscreteEdge ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

/-- Encoding of the underlying tuple `(nU, nW, edges)` with unary agent counts `nU`, `nW` and
framed list of binary-encoded edges. -/
@[expose] def encDiscretePrefTuple : (ℕ × ℕ × List DiscreteEdge) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encDiscreteEdge))

/-- Injective bitstring encoding of `DiscretePrefInstance`. -/
@[expose] def encDiscretePrefInstance : DiscretePrefInstance ↪ List Bool :=
  ⟨fun I => encDiscretePrefTuple (I.nU, I.nW, I.edges), fun I₁ I₂ h => by
    have h' := encDiscretePrefTuple.injective h
    rcases I₁ with ⟨a1, b1, c1⟩
    rcases I₂ with ⟨a2, b2, c2⟩
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]⟩

/-- Unpacking a `DiscretePrefInstance` into its encoded tuple is polynomial-time. -/
theorem computableInPolyTime_discretePrefToTuple :
    ComputableInPolyTime (fun I : DiscretePrefInstance => (I.nU, I.nW, I.edges))
      encDiscretePrefInstance encDiscretePrefTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Packing a tuple `(nU, nW, edges)` into a `DiscretePrefInstance` is polynomial-time. -/
theorem computableInPolyTime_discretePrefOfTuple :
    ComputableInPolyTime
      (fun t : ℕ × ℕ × List DiscreteEdge => DiscretePrefInstance.mk t.1 t.2.1 t.2.2)
      encDiscretePrefTuple encDiscretePrefInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `DiscretePrefInstance.nU` (in unary) is polynomial-time. -/
theorem computableInPolyTime_discretePref_nU {α : Type} {encIn : α ↪ List Bool}
    {f : α → DiscretePrefInstance}
    (hf : ComputableInPolyTime f encIn encDiscretePrefInstance) :
    ComputableInPolyTime (fun a => (f a).nU) encIn encUnary :=
  ComputableInPolyTime.fst' (computableInPolyTime_discretePrefToTuple.comp' hf)

/-- Reading `DiscretePrefInstance.nW` (in unary) is polynomial-time. -/
theorem computableInPolyTime_discretePref_nW {α : Type} {encIn : α ↪ List Bool}
    {f : α → DiscretePrefInstance}
    (hf : ComputableInPolyTime f encIn encDiscretePrefInstance) :
    ComputableInPolyTime (fun a => (f a).nW) encIn encUnary :=
  ComputableInPolyTime.fst'
    (ComputableInPolyTime.snd' (computableInPolyTime_discretePrefToTuple.comp' hf))

/-- Reading `DiscretePrefInstance.edges` is polynomial-time. -/
theorem computableInPolyTime_discretePref_edges {α : Type} {encIn : α ↪ List Bool}
    {f : α → DiscretePrefInstance}
    (hf : ComputableInPolyTime f encIn encDiscretePrefInstance) :
    ComputableInPolyTime (fun a => (f a).edges) encIn (encList encDiscreteEdge) :=
  ComputableInPolyTime.snd'
    (ComputableInPolyTime.snd' (computableInPolyTime_discretePrefToTuple.comp' hf))

/-- Constructing a `DiscretePrefInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_discretePref_mk {α : Type} {encIn : α ↪ List Bool}
    {fU fW : α → ℕ} {fE : α → List DiscreteEdge}
    (hU : ComputableInPolyTime fU encIn encUnary)
    (hW : ComputableInPolyTime fW encIn encUnary)
    (hE : ComputableInPolyTime fE encIn (encList encDiscreteEdge)) :
    ComputableInPolyTime (fun a => DiscretePrefInstance.mk (fU a) (fW a) (fE a))
      encIn encDiscretePrefInstance :=
  computableInPolyTime_discretePrefOfTuple.comp' (hU.prod (hW.prod hE))

namespace DiscretePrefInstance

/-- The subtype of in-bounds edge indices of a `DiscretePrefInstance`. -/
abbrev Edge (I : DiscretePrefInstance) : Type :=
  { i : Fin I.edges.length // (I.edges[i]).1 < I.nU ∧ (I.edges[i]).2.1 < I.nW }

/-- Every edge listed in `I.edges` has in-bounds endpoints. -/
@[expose] def WellFormed (I : DiscretePrefInstance) : Prop :=
  ∀ e ∈ I.edges, e.1 < I.nU ∧ e.2.1 < I.nW

/-- Canonical `PrefInstance` semantics of a `DiscretePrefInstance`: vertices `Fin I.nU` and
`Fin I.nW`, in-bounds edges `I.Edge`, non-negative integer preference scores cast to `ℝ`, and
unmatched valuation `-1`. -/
@[expose] def toPrefInstance (I : DiscretePrefInstance) :
    PrefInstance (Fin I.nU) (Fin I.nW) I.Edge where
  graph :=
    { uEnd := fun e => ⟨(I.edges[e.1]).1, e.2.1⟩
      wEnd := fun e => ⟨(I.edges[e.1]).2.1, e.2.2⟩ }
  valU e := ((I.edges[e.1]).2.2.1 : ℝ)
  valW e := ((I.edges[e.1]).2.2.2 : ℝ)
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := Nat.cast_nonneg _
  valW_nonneg e := Nat.cast_nonneg _
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num

/-- Every `DiscretePrefInstance.toPrefInstance` is strictly acceptable (`-1 < r`). -/
theorem strictAcceptable_toPrefInstance (I : DiscretePrefInstance) :
    I.toPrefInstance.StrictAcceptable :=
  ⟨fun e => by
      change (-1 : ℝ) < ((I.edges[e.1]).2.2.1 : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) (I.edges[e.1]).2.2.1],
   fun e => by
      change (-1 : ℝ) < ((I.edges[e.1]).2.2.2 : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) (I.edges[e.1]).2.2.2]⟩

/-- The $U$-endpoint of an edge in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_uEnd (I : DiscretePrefInstance) (e : I.Edge) :
    I.toPrefInstance.graph.uEnd e = ⟨(I.edges[e.1]).1, e.2.1⟩ := rfl

/-- The $W$-endpoint of an edge in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_wEnd (I : DiscretePrefInstance) (e : I.Edge) :
    I.toPrefInstance.graph.wEnd e = ⟨(I.edges[e.1]).2.1, e.2.2⟩ := rfl

/-- The $U$-valuation of an edge in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_valU (I : DiscretePrefInstance) (e : I.Edge) :
    I.toPrefInstance.valU e = ((I.edges[e.1]).2.2.1 : ℝ) := rfl

/-- The $W$-valuation of an edge in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_valW (I : DiscretePrefInstance) (e : I.Edge) :
    I.toPrefInstance.valW e = ((I.edges[e.1]).2.2.2 : ℝ) := rfl

/-- The unmatched $U$-valuation in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_emptyU (I : DiscretePrefInstance) (u : Fin I.nU) :
    I.toPrefInstance.emptyU u = -1 := rfl

/-- The unmatched $W$-valuation in `I.toPrefInstance`. -/
@[simp] theorem toPrefInstance_emptyW (I : DiscretePrefInstance) (w : Fin I.nW) :
    I.toPrefInstance.emptyW w = -1 := rfl

/-- The bipartite graph has no parallel edges. -/
@[expose] def Simple (I : DiscretePrefInstance) : Prop :=
  ∀ e₁ e₂ : I.Edge,
    I.toPrefInstance.graph.uEnd e₁ = I.toPrefInstance.graph.uEnd e₂ →
    I.toPrefInstance.graph.wEnd e₁ = I.toPrefInstance.graph.wEnd e₂ →
    e₁ = e₂

/-- One-sided ties: preferences on side $U$ are strict (ties occur on side $W$ only). -/
@[expose] def OneSidedTies (I : DiscretePrefInstance) : Prop :=
  ∀ e₁ e₂ : I.Edge, e₁ ≠ e₂ →
    I.toPrefInstance.graph.uEnd e₁ = I.toPrefInstance.graph.uEnd e₂ →
    I.toPrefInstance.valU e₁ ≠ I.toPrefInstance.valU e₂

/-- Strict preferences on both sides $U$ and $W$. -/
@[expose] def StrictPrefs (I : DiscretePrefInstance) : Prop :=
  I.OneSidedTies ∧
  ∀ e₁ e₂ : I.Edge, e₁ ≠ e₂ →
    I.toPrefInstance.graph.wEnd e₁ = I.toPrefInstance.graph.wEnd e₂ →
    I.toPrefInstance.valW e₁ ≠ I.toPrefInstance.valW e₂

/-- At most two agents have any ties, and each of those agents has at most one tie, of length two
(`main.tex:558`). -/
@[expose] def HasTwoAgentsSingleTie2 (I : DiscretePrefInstance) : Prop :=
  ∃ S : Finset (Fin I.nU ⊕ Fin I.nW), S.card ≤ 2 ∧
    (∀ u : Fin I.nU, Sum.inl u ∉ S →
      ∀ e₁ e₂ : I.Edge, e₁ ≠ e₂ →
        I.toPrefInstance.graph.uEnd e₁ = u → I.toPrefInstance.graph.uEnd e₂ = u →
        I.toPrefInstance.valU e₁ ≠ I.toPrefInstance.valU e₂) ∧
    (∀ w : Fin I.nW, Sum.inr w ∉ S →
      ∀ e₁ e₂ : I.Edge, e₁ ≠ e₂ →
        I.toPrefInstance.graph.wEnd e₁ = w → I.toPrefInstance.graph.wEnd e₂ = w →
        I.toPrefInstance.valW e₁ ≠ I.toPrefInstance.valW e₂) ∧
    (∀ u : Fin I.nU, Sum.inl u ∈ S →
      ∃ e₁ e₂ : I.Edge, ∀ a b : I.Edge, a ≠ b →
        I.toPrefInstance.graph.uEnd a = u → I.toPrefInstance.graph.uEnd b = u →
        I.toPrefInstance.valU a = I.toPrefInstance.valU b →
        (a = e₁ ∧ b = e₂) ∨ (a = e₂ ∧ b = e₁)) ∧
    (∀ w : Fin I.nW, Sum.inr w ∈ S →
      ∃ e₁ e₂ : I.Edge, ∀ a b : I.Edge, a ≠ b →
        I.toPrefInstance.graph.wEnd a = w → I.toPrefInstance.graph.wEnd b = w →
        I.toPrefInstance.valW a = I.toPrefInstance.valW b →
        (a = e₁ ∧ b = e₂) ∨ (a = e₂ ∧ b = e₁))

/-- Exact maximum cardinality of a weakly-popular matching in `I.toPrefInstance`. -/
noncomputable def maxWeakPMCard (I : DiscretePrefInstance) : ℕ := by
  classical
  exact (Finset.univ.filter fun M : Finset I.Edge => I.toPrefInstance.IsWeaklyPopular M).sup
    Finset.card

/-- There exists a weakly-popular matching achieving `maxWeakPMCard I`. -/
theorem exists_isWeaklyPopular_card_eq_maxWeakPMCard (I : DiscretePrefInstance) :
    ∃ M : Finset I.Edge, I.toPrefInstance.IsWeaklyPopular M ∧ M.card = I.maxWeakPMCard := by
  classical
  obtain ⟨M₀, hM₀, _, _, _⟩ := theorem_approx_weak_popularity I.toPrefInstance
  let S := Finset.univ.filter fun M : Finset I.Edge => I.toPrefInstance.IsWeaklyPopular M
  have hne : S.Nonempty := ⟨M₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hM₀⟩⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  exact ⟨M, (Finset.mem_filter.1 hMS).2, by unfold maxWeakPMCard; exact hmax.symm⟩

/-- Every weakly-popular matching has cardinality at most `maxWeakPMCard I`. -/
theorem card_le_maxWeakPMCard {I : DiscretePrefInstance} {M : Finset I.Edge}
    (hM : I.toPrefInstance.IsWeaklyPopular M) : M.card ≤ I.maxWeakPMCard := by
  classical
  unfold maxWeakPMCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM⟩)

/-- Characterization of `k ≤ maxWeakPMCard I`. -/
theorem le_maxWeakPMCard_iff (I : DiscretePrefInstance) (k : ℕ) :
    k ≤ I.maxWeakPMCard ↔ ∃ M : Finset I.Edge, I.toPrefInstance.IsWeaklyPopular M ∧ k ≤ M.card := by
  constructor
  · intro hk
    obtain ⟨M, hM, hcard⟩ := I.exists_isWeaklyPopular_card_eq_maxWeakPMCard
    exact ⟨M, hM, hcard ▸ hk⟩
  · rintro ⟨M, hM, hk⟩
    exact hk.trans (card_le_maxWeakPMCard hM)

/-- Characterization of `maxWeakPMCard I ≤ k`. -/
theorem maxWeakPMCard_le_iff (I : DiscretePrefInstance) (k : ℕ) :
    I.maxWeakPMCard ≤ k ↔ ∀ M : Finset I.Edge, I.toPrefInstance.IsWeaklyPopular M → M.card ≤ k := by
  constructor
  · intro hk M hM; exact (card_le_maxWeakPMCard hM).trans hk
  · intro hall
    obtain ⟨M, hM, hcard⟩ := I.exists_isWeaklyPopular_card_eq_maxWeakPMCard
    exact hcard ▸ hall M hM

end DiscretePrefInstance

/-! ### Formal decision problems (Sections 3, 5, and 6) -/

/-- $\textsc{max-SMTI}$ with one-sided ties (`main.tex:247`, Manlove et al. 2002): pairs `(I, k)`
where `I` is a simple bipartite preference instance with ties on side $W$ only admitting a weakly
stable matching of size at least `k`. -/
@[expose] def MaxSMTI_OneSided : Set (DiscretePrefInstance × ℕ) :=
  { p | p.1.Simple ∧ p.1.OneSidedTies ∧
    ∃ M : Finset p.1.Edge, p.1.toPrefInstance.IsWeaklyStable M ∧ p.2 ≤ M.card }

/-- Membership characterization for `MaxSMTI_OneSided`. -/
theorem mem_maxSMTI_oneSided_iff (p : DiscretePrefInstance × ℕ) :
    p ∈ MaxSMTI_OneSided ↔ p.1.Simple ∧ p.1.OneSidedTies ∧
      ∃ M : Finset p.1.Edge, p.1.toPrefInstance.IsWeaklyStable M ∧ p.2 ≤ M.card := Iff.rfl

/-- $\textsc{max-weak-PM}$ (`main.tex:102, 244`): pairs `(I, k)` where `I` is a simple bipartite
weak-preference instance admitting a weakly-popular matching of size at least `k`. -/
@[expose] def MaxWeakPM : Set (DiscretePrefInstance × ℕ) :=
  { p | p.1.Simple ∧
    ∃ M : Finset p.1.Edge, p.1.toPrefInstance.IsWeaklyPopular M ∧ p.2 ≤ M.card }

/-- $\textsc{max-weak-PM}$ with one-sided ties (`main.tex:244`): pairs `(I, k)` where `I` is a
simple bipartite preference instance with ties on side $W$ only admitting a weakly-popular
matching of size at least `k`. -/
@[expose] def MaxWeakPM_OneSided : Set (DiscretePrefInstance × ℕ) :=
  { p | p.1.Simple ∧ p.1.OneSidedTies ∧
    ∃ M : Finset p.1.Edge, p.1.toPrefInstance.IsWeaklyPopular M ∧ p.2 ≤ M.card }

/-- $\textsc{super-PM}$ with at most two agents having ties, each with a single tie of length two
(`main.tex:558`): simple bipartite instances admitting a super-popular matching. -/
@[expose] def SuperPM_TwoTies : Set DiscretePrefInstance :=
  { I | I.Simple ∧ I.HasTwoAgentsSingleTie2 ∧
    ∃ M : Finset I.Edge, I.toPrefInstance.IsSuperPopular M }

end

end Papers.arxiv_2310_12269
