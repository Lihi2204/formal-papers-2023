module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v1),
   https://arxiv.org/abs/2312.00904v1, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.DiscreteDefs

import all Papers.arxiv_2312_00904.DiscreteDefs

/-!
# Structure of Equilibria in Single-Period Discrete Kyle Games

Formalizes Section 3 of Kühn and Lorenz, *Insider trading in discrete time Kyle games*
(`arXiv:2312.00904v1`):

- Single-period setup (`IsSinglePeriodKyleGame`, `IsSinglePeriodBoundedSetup`), Assumption
  `24.8.2023.2` (`SinglePeriodGridAssump`, `singlePeriodGridAssump_iff_convexHull`), and
  single-period strategy, price, and probability helpers.
- `lemma_14_8_2023_1`: monotonicity of insider demand, vanishing-profit gap property, delayed
  monotonicity, and boundary persistence of equilibrium pricing (both buy and sell directions).
- `theorem_single_period_structure`: dichotomy between boundary execution at `vMax` / `vMin` and
  the uniform order-size bound `6 + 6 / ζ({±1})`.

See `SinglePeriodExamples.lean` for `example_boundary_equilibrium`, `remark_boundary_dependence`,
and `example_S_not_monotone`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

open DiscreteKyleGame

section SinglePeriodSetup

/-- A discrete Kyle game is **single-period** if `T = 1` and `ℐ₁ = ⊥`. -/
def IsSinglePeriodKyleGame (G : DiscreteKyleGame) : Prop :=
  G.T = 1 ∧ G.infoPart ⟨0, G.T_pos⟩ = ⊥

lemma isSinglePeriodKyleGame_iff {G : DiscreteKyleGame} :
    IsSinglePeriodKyleGame G ↔ G.T = 1 ∧ G.infoPart ⟨0, G.T_pos⟩ = ⊥ := by rfl

/-- Bounded single-period setup assumptions: `{-1, 1} ⊆ E_Z ⊆ [-1, 1]` and `0 ∈ E_X`. -/
def IsSinglePeriodBoundedSetup (G : DiscreteKyleGame) : Prop :=
  ({-1, 1} : Set ℝ) ⊆ (G.EZ : Set ℝ) ∧ (G.EZ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ G.EX

lemma isSinglePeriodBoundedSetup_iff {G : DiscreteKyleGame} :
    IsSinglePeriodBoundedSetup G ↔
      ({-1, 1} : Set ℝ) ⊆ (G.EZ : Set ℝ) ∧
        (G.EZ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ G.EX := by rfl

lemma IsSinglePeriodBoundedSetup.neg_one_mem_EZ {G : DiscreteKyleGame}
    (hb : IsSinglePeriodBoundedSetup G) : (-1 : ℝ) ∈ G.EZ := hb.1 (by simp)

lemma IsSinglePeriodBoundedSetup.one_mem_EZ {G : DiscreteKyleGame}
    (hb : IsSinglePeriodBoundedSetup G) : (1 : ℝ) ∈ G.EZ := hb.1 (by simp)

lemma IsSinglePeriodBoundedSetup.mem_Icc_of_mem_EZ {G : DiscreteKyleGame}
    (hb : IsSinglePeriodBoundedSetup G) {z : ℝ} (hz : z ∈ G.EZ) :
    z ∈ Set.Icc (-1 : ℝ) 1 := hb.2.1 hz

lemma IsSinglePeriodBoundedSetup.zero_mem_EX {G : DiscreteKyleGame}
    (hb : IsSinglePeriodBoundedSetup G) : (0 : ℝ) ∈ G.EX := hb.2.2

/-- **Grid compatibility assumption** (Assumption `24.8.2023.2`): for all `x₁, x₂ ∈ E_X` and
`z₁ ∈ E_Z`, `x₂ ∈ [x₁ + z₁ - 1, x₁ + z₁ + 1]` implies `∃ z₂ ∈ E_Z, x₂ + z₂ = x₁ + z₁`. -/
def SinglePeriodGridAssump (G : DiscreteKyleGame) : Prop :=
  ∀ x₁ ∈ G.EX, ∀ x₂ ∈ G.EX, ∀ z₁ ∈ G.EZ,
    x₂ ∈ Set.Icc (x₁ + z₁ - 1) (x₁ + z₁ + 1) → ∃ z₂ ∈ G.EZ, x₂ + z₂ = x₁ + z₁

lemma singlePeriodGridAssump_iff {G : DiscreteKyleGame} :
    SinglePeriodGridAssump G ↔
      ∀ x₁ ∈ G.EX, ∀ x₂ ∈ G.EX, ∀ z₁ ∈ G.EZ,
        x₂ ∈ Set.Icc (x₁ + z₁ - 1) (x₁ + z₁ + 1) → ∃ z₂ ∈ G.EZ, x₂ + z₂ = x₁ + z₁ := by rfl

private lemma convexHull_EZ_eq_Icc {G : DiscreteKyleGame} (hb : IsSinglePeriodBoundedSetup G) :
    convexHull ℝ (G.EZ : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm (convexHull_min hb.2.1 (convex_Icc (-1 : ℝ) 1)) fun t ht ↦ ?_
  have hcomb := (convex_convexHull ℝ (G.EZ : Set ℝ))
    (subset_convexHull ℝ (G.EZ : Set ℝ) hb.neg_one_mem_EZ)
    (subset_convexHull ℝ (G.EZ : Set ℝ) hb.one_mem_EZ)
    (show 0 ≤ (1 - t) / 2 by linarith [ht.2]) (show 0 ≤ (1 + t) / 2 by linarith [ht.1]) (by ring)
  rwa [show ((1 - t) / 2) • (-1 : ℝ) + ((1 + t) / 2) • (1 : ℝ) = t by
    simp only [smul_eq_mul]; ring] at hcomb

/-- Equivalence between `SinglePeriodGridAssump G` and `((E_X + E_Z) - E_X) ∩ conv(E_Z) ⊆ E_Z`. -/
theorem singlePeriodGridAssump_iff_convexHull {G : DiscreteKyleGame}
    (hb : IsSinglePeriodBoundedSetup G) :
    SinglePeriodGridAssump G ↔
      ∀ x₁ ∈ G.EX, ∀ z₁ ∈ G.EZ, ∀ x₂ ∈ G.EX,
        (x₁ + z₁) - x₂ ∈ convexHull ℝ (G.EZ : Set ℝ) → (x₁ + z₁) - x₂ ∈ G.EZ := by
  rw [singlePeriodGridAssump_iff, convexHull_EZ_eq_Icc hb]
  refine ⟨fun h x₁ hx₁ z₁ hz₁ x₂ hx₂ hI ↦ ?_, fun h x₁ hx₁ x₂ hx₂ z₁ hz₁ hI ↦ ?_⟩
  · obtain ⟨z₂, hz₂, heq⟩ := h x₁ hx₁ x₂ hx₂ z₁ hz₁ ⟨by linarith [hI.2], by linarith [hI.1]⟩
    simpa [show (x₁ + z₁) - x₂ = z₂ by linarith] using hz₂
  · exact ⟨(x₁ + z₁) - x₂, h x₁ hx₁ z₁ hz₁ x₂ hx₂ ⟨by linarith [hI.2], by linarith [hI.1]⟩,
      by ring⟩

/-- Canonical insider decision node `τ_i ∈ 𝕋_X` for fundamental state `i : Fin G.N` in round `0`. -/
def nodeOfState (G : DiscreteKyleGame) (i : Fin G.N) : TXNode G where
  t := ⟨0, G.T_pos⟩
  hist := finZeroElim
  chain := InfoChain.ofState G 1 i

private lemma partAt_zero_part {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (i : Fin G.N) : (G.partAt 0).part i = {i} := by
  rw [G.partAt_lt G.T_pos, hsp.2]
  exact Finpartition.part_eq_of_mem ⊥
    (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩) (Finset.mem_singleton_self i)

private def firstCell {G : DiscreteKyleGame} (τ : TXNode G) : Finset (Fin G.N) :=
  τ.chain.cell ⟨0, Nat.succ_pos _⟩

lemma nodeOfState_injective {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G) :
    Function.Injective (nodeOfState G) := by
  intro i j hij
  have hcell : firstCell (nodeOfState G i) = firstCell (nodeOfState G j) := congrArg firstCell hij
  change (InfoChain.ofState G 1 i).cell ⟨0, zero_lt_one⟩ =
    (InfoChain.ofState G 1 j).cell ⟨0, zero_lt_one⟩ at hcell
  rw [InfoChain.ofState_cell, InfoChain.ofState_cell, partAt_zero_part hsp,
    partAt_zero_part hsp, Finset.singleton_inj] at hcell
  exact hcell

lemma eq_nodeOfState_of_isSinglePeriod {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (τ : TXNode G) : ∃! i : Fin G.N, τ = nodeOfState G i := by
  obtain ⟨t, hist, chain⟩ := τ
  have ht : t = ⟨0, G.T_pos⟩ := Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ t.2))
  subst ht
  obtain ⟨i, hi⟩ := (G.partAt 0).nonempty_of_mem_parts (chain.mem_part ⟨0, zero_lt_one⟩)
  have hself : TXNode.mk ⟨0, G.T_pos⟩ hist chain = nodeOfState G i := by
    have hchain := chain.eq_ofState_of_mem zero_lt_one hi
    have hhist : hist = finZeroElim := funext fun k ↦ Fin.elim0 k
    subst hchain hhist; rfl
  exact ⟨i, hself, fun j hj ↦ (nodeOfState_injective hsp (hself.symm.trans hj)).symm⟩

/-- Single-period insider strategy probability `ξ(v^i, {x})` (zero off `E_X`). -/
def singlePeriodStrategy (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (i : Fin G.N) (x : ℝ) : ℝ :=
  if hx : x ∈ G.EX then ξ (nodeOfState G i) ⟨x, hx⟩ else 0

@[simp] lemma singlePeriodStrategy_apply {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G)
    (i : Fin G.N) {x : ℝ} (hx : x ∈ G.EX) :
    singlePeriodStrategy G ξ i x = ξ (nodeOfState G i) ⟨x, hx⟩ := by
  rw [singlePeriodStrategy, dite_eq_left hx]

@[simp] lemma singlePeriodStrategy_eq_zero_of_notMem {G : DiscreteKyleGame}
    (ξ : BehaviourStrategySpace G) (i : Fin G.N) {x : ℝ} (hx : x ∉ G.EX) :
    singlePeriodStrategy G ξ i x = 0 := by rw [singlePeriodStrategy, dite_eq_right hx]

lemma singlePeriodStrategy_nonneg {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ Xi G) (i : Fin G.N) (x : ℝ) : 0 ≤ singlePeriodStrategy G ξ i x := by
  by_cases hx : x ∈ G.EX
  · rw [singlePeriodStrategy_apply ξ i hx]; exact (mem_Xi_iff_forall.1 hξ (nodeOfState G i)).1 _
  · rw [singlePeriodStrategy_eq_zero_of_notMem ξ i hx]

lemma sum_singlePeriodStrategy_eq_one {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ Xi G) (i : Fin G.N) : ∑ x ∈ G.EX, singlePeriodStrategy G ξ i x = 1 := by
  rw [← Finset.sum_coe_sort G.EX (fun x ↦ singlePeriodStrategy G ξ i x)]
  exact (Finset.sum_congr rfl fun x _ ↦ singlePeriodStrategy_apply ξ i x.2).trans
    (mem_Xi_iff_forall.1 hξ (nodeOfState G i)).2

/-- Single-period market-maker price `S(y)` (zero off `E_Y`). -/
def singlePeriodPrice (G : DiscreteKyleGame) (S : PricingSpace G) (y : ℝ) : ℝ :=
  if hy : y ∈ G.EY then S ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) else 0

@[simp] lemma singlePeriodPrice_apply {G : DiscreteKyleGame} (S : PricingSpace G) {y : ℝ}
    (hy : y ∈ G.EY) : singlePeriodPrice G S y = S ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) := by
  rw [singlePeriodPrice, dite_eq_left hy]

@[simp] lemma singlePeriodPrice_eq_zero_of_notMem {G : DiscreteKyleGame} (S : PricingSpace G)
    {y : ℝ} (hy : y ∉ G.EY) : singlePeriodPrice G S y = 0 := by
  rw [singlePeriodPrice, dite_eq_right hy]

lemma singlePeriodPrice_mem_Icc {G : DiscreteKyleGame} {S : PricingSpace G}
    (hS : S ∈ PricingSet G) {y : ℝ} (hy : y ∈ G.EY) :
    singlePeriodPrice G S y ∈ Set.Icc G.vMin G.vMax := by
  rw [singlePeriodPrice_apply S hy]; exact (mem_PricingSet_iff.1 hS) ⟨0, G.T_pos⟩ _

/-- Expected execution price `∫ S(x + z) ζ(dz)` for an order size `x`. -/
def expectedNoisePrice (G : DiscreteKyleGame) (S : PricingSpace G) (x : ℝ) : ℝ :=
  ∑ z : ↥G.EZ, G.zeta z * singlePeriodPrice G S (x + z.1)

lemma expectedNoisePrice_def (G : DiscreteKyleGame) (S : PricingSpace G) (x : ℝ) :
    expectedNoisePrice G S x = ∑ z : ↥G.EZ, G.zeta z * singlePeriodPrice G S (x + z.1) := by rfl

lemma expectedNoisePrice_mem_Icc {G : DiscreteKyleGame} {S : PricingSpace G}
    (hS : S ∈ PricingSet G) {x : ℝ} (hx : x ∈ G.EX) :
    expectedNoisePrice G S x ∈ Set.Icc G.vMin G.vMax := by
  rw [expectedNoisePrice_def]
  have hmem := fun z : ↥G.EZ ↦ singlePeriodPrice_mem_Icc hS (Finset.mem_image₂_of_mem hx z.2)
  refine ⟨?_, ?_⟩
  · have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hmem z).1 (le_of_lt (G.zeta_pos z))
    rwa [← Finset.sum_mul, G.zeta_sum, one_mul] at h
  · have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hmem z).2 (le_of_lt (G.zeta_pos z))
    rwa [← Finset.sum_mul, G.zeta_sum, one_mul] at h

/-- Active insider orders `E_X^ξ := {x ∈ E_X | ∃ i, 0 < ξ(v^i, {x})}`. -/
def activeOrders (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) : Set ℝ :=
  { x ∈ G.EX | ∃ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x }

@[simp] lemma mem_activeOrders_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {x : ℝ} :
    x ∈ activeOrders G ξ ↔ x ∈ G.EX ∧ ∃ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x := by rfl

/-- Single-period market-maker marginal probability `p_Y^ξ(y)` (zero off `E_Y`). -/
def singlePeriodMarginalProb (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) (y : ℝ) : ℝ :=
  if hy : y ∈ G.EY then G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) else 0

@[simp] lemma singlePeriodMarginalProb_apply {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G)
    {y : ℝ} (hy : y ∈ G.EY) :
    singlePeriodMarginalProb G ξ y =
      G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) := by
  rw [singlePeriodMarginalProb, dite_eq_left hy]

end SinglePeriodSetup

section SinglePeriodHelpers

private lemma exists_pos_of_sum_pos_aux {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]

private def singlePeriodOmegaEquiv {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G) :
    Omega G ≃ Fin G.N × ↥G.EX × ↥G.EZ :=
  (omegaEquivStateHist G).trans
    (Equiv.prodCongr (Equiv.refl (Fin G.N))
      { toFun := fun f ↦ f ⟨0, G.T_pos⟩, invFun := fun p _ ↦ p,
        left_inv := fun f ↦ funext fun s ↦ by
          rw [show s = ⟨0, G.T_pos⟩ from Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ s.2))],
        right_inv := fun _ ↦ rfl })

private lemma omega_txNodeAt_zero {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (ω : Omega G) : ω.txNodeAt ⟨0, G.T_pos⟩ = nodeOfState G ω.state := by
  obtain ⟨i, hi, _⟩ := eq_nodeOfState_of_isSinglePeriod hsp (ω.txNodeAt ⟨0, G.T_pos⟩)
  have htc := ω.txNodeAt_chain_cell ⟨0, G.T_pos⟩ ⟨0, Nat.succ_pos _⟩
  rw [ω.chain_eq_ofState, InfoChain.ofState_cell] at htc
  have h0 : firstCell (ω.txNodeAt ⟨0, G.T_pos⟩) = (G.partAt 0).part ω.state :=
    (congrArg (ω.txNodeAt ⟨0, G.T_pos⟩).chain.cell (Fin.ext rfl)).trans htc
  have hcell : (G.partAt 0).part ω.state = (G.partAt 0).part i :=
    h0.symm.trans ((congrArg firstCell hi).trans (by simp [firstCell, nodeOfState]))
  rw [partAt_zero_part hsp, partAt_zero_part hsp, Finset.singleton_inj] at hcell
  simpa [hcell] using hi

private lemma singlePeriod_realisationProb_symm {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (ξ : BehaviourStrategySpace G)
    (i : Fin G.N) (x : ↥G.EX) (z : ↥G.EZ) :
    G.realisationProb ξ ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) =
      G.nu i * (ξ (nodeOfState G i) x * G.zeta z) := by
  have hs : ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).state = i := by
    simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  have hh : ∀ s, ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).hist s = (x, z) := fun _ ↦ by
    simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  rw [realisationProb_def, hs, Finset.prod_eq_single ⟨0, G.T_pos⟩]
  · rw [omega_txNodeAt_zero hsp, hs, hh]
  · intro s _ hne; exact absurd (Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ s.2))) hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma singlePeriod_orderFlowPrefix_coe {G : DiscreteKyleGame} (ω : Omega G)
    (s : Fin ((⟨0, G.T_pos⟩ : Fin G.T).1 + 1)) :
    (ω.orderFlowPrefix ⟨0, G.T_pos⟩ s : ℝ) =
      (ω.hist ⟨0, G.T_pos⟩).1.1 + (ω.hist ⟨0, G.T_pos⟩).2.1 := by
  rw [Omega.orderFlowPrefix_apply, coe_addEY,
    show (⟨s.1, lt_of_lt_of_le s.2 (⟨0, G.T_pos⟩ : Fin G.T).2⟩ : Fin G.T) = ⟨0, G.T_pos⟩ from
      Fin.ext (Nat.lt_one_iff.1 s.2)]

private lemma singlePeriod_payoff_symm {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (S : PricingSpace G)
    (i : Fin G.N) (x : ↥G.EX) (z : ↥G.EZ) :
    G.payoff S ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) =
      (G.v i - singlePeriodPrice G S (x.1 + z.1)) * x.1 := by
  have hs : ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).state = i := by
    simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  have hh : ∀ s, ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).hist s = (x, z) := fun _ ↦ by
    simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  rw [payoff_def, Finset.sum_eq_single ⟨0, G.T_pos⟩]
  · have hy : x.1 + z.1 ∈ G.EY := Finset.mem_image₂_of_mem x.2 z.2
    have hp : ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).orderFlowPrefix ⟨0, G.T_pos⟩ =
        fun _ ↦ ⟨x.1 + z.1, hy⟩ :=
      funext fun s ↦ Subtype.ext ((singlePeriod_orderFlowPrefix_coe _ s).trans (by rw [hh]))
    rw [hs, hh, hp, singlePeriodPrice_apply S hy]
  · intro s _ hne; exact absurd (Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ s.2))) hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma singlePeriod_expectedUtility_eq {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (ξ : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.expectedUtility ξ S = ∑ i : Fin G.N, G.nu i *
      ∑ x : ↥G.EX, ξ (nodeOfState G i) x * (x.1 * (G.v i - expectedNoisePrice G S x.1)) := by
  rw [expectedUtility_def, ← Equiv.sum_comp (singlePeriodOmegaEquiv hsp).symm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ x : ↥G.EX, ∑ z : ↥G.EZ,
      G.realisationProb ξ ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) *
        G.payoff S ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) =
      G.nu i * (ξ (nodeOfState G i) x * (x.1 * (G.v i - expectedNoisePrice G S x.1))) := fun x ↦ by
    have hz : ∑ z : ↥G.EZ, G.zeta z * (G.v i - singlePeriodPrice G S (x.1 + z.1)) =
        G.v i - expectedNoisePrice G S x.1 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, expectedNoisePrice_def]
      rw [G.zeta_sum, one_mul]
    have hsum : ∀ z : ↥G.EZ,
        G.realisationProb ξ ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) *
          G.payoff S ((singlePeriodOmegaEquiv hsp).symm (i, x, z)) =
        G.nu i * (ξ (nodeOfState G i) x * (x.1 *
          (G.zeta z * (G.v i - singlePeriodPrice G S (x.1 + z.1))))) := fun z ↦ by
      rw [singlePeriod_realisationProb_symm hsp, singlePeriod_payoff_symm hsp]; ring
    simp_rw [hsum, ← Finset.mul_sum, hz]
  simp_rw [h1, ← Finset.mul_sum]

lemma singlePeriod_optimal_iff {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (S : PricingSpace G) :
    (∀ ξ' ∈ Xi G, G.expectedUtility ξ' S ≤ G.expectedUtility ξ S) ↔
      ∀ (i : Fin G.N) (x : ℝ), x ∈ G.EX → 0 < singlePeriodStrategy G ξ i x →
        ∀ x' ∈ G.EX, x' * (G.v i - expectedNoisePrice G S x') ≤
          x * (G.v i - expectedNoisePrice G S x) := by
  let gain : Fin G.N → ↥G.EX → ℝ := fun i x ↦ x.1 * (G.v i - expectedNoisePrice G S x.1)
  refine ⟨fun hopt i x hx hpos x' hx' ↦ ?_, fun hbest ξ' hξ' ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hx_ne : (⟨x', hx'⟩ : ↥G.EX) ≠ ⟨x, hx⟩ := fun h ↦ by
      have h1 : x' = x := congrArg Subtype.val h; subst h1; exact lt_irrefl _ hlt
    let m := ξ (nodeOfState G i) ⟨x, hx⟩
    let p : ↥G.EX → ℝ := fun y ↦
      ξ (nodeOfState G i) y + (if y = ⟨x', hx'⟩ then m else 0) - (if y = ⟨x, hx⟩ then m else 0)
    have h0 := (mem_Xi_iff_forall.1 hξ (nodeOfState G i)).1
    have hsim : p ∈ probSimplex ↥G.EX := ⟨fun y ↦ by
      by_cases hy : y = ⟨x, hx⟩
      · simp [p, m, hy, hx_ne.symm]
      · dsimp [p]; split_ifs <;> linarith [h0 y, h0 ⟨x, hx⟩], by
      simp only [p, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [(mem_Xi_iff_forall.1 hξ (nodeOfState G i)).2]; ring⟩
    let ξ' := updateAtNode ξ (nodeOfState G i) p
    have hle := hopt ξ' (updateAtNode_mem_Xi hξ (nodeOfState G i) hsim)
    have hdiff : G.expectedUtility ξ' S - G.expectedUtility ξ S =
        G.nu i * (m * (gain i ⟨x', hx'⟩ - gain i ⟨x, hx⟩)) := by
      rw [singlePeriod_expectedUtility_eq hsp, singlePeriod_expectedUtility_eq hsp,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [← mul_sub]; congr 1
        have h1 : ∑ y, ξ' (nodeOfState G i) y * gain i y = ∑ y, p y * gain i y :=
          Finset.sum_congr rfl fun y _ ↦ by simp [ξ']
        have h2 : ∑ y, p y * gain i y = ∑ y, ξ (nodeOfState G i) y * gain i y +
            m * (gain i ⟨x', hx'⟩ - gain i ⟨x, hx⟩) := by
          simp only [p, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        change ∑ y, ξ' (nodeOfState G i) y * gain i y - ∑ y, ξ (nodeOfState G i) y * gain i y = _
        rw [h1, h2]; ring
      · intro j _ hj
        have hc : ∑ y, ξ' (nodeOfState G j) y * gain j y =
            ∑ y, ξ (nodeOfState G j) y * gain j y := Finset.sum_congr rfl fun y _ ↦ by
          simp [ξ', updateAtNode_ne ξ (fun h ↦ hj (nodeOfState_injective hsp h))]
        change G.nu j * _ - G.nu j * _ = 0; rw [hc, sub_self]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hxpos : 0 < m := by simpa [m, singlePeriodStrategy_apply ξ i hx] using hpos
    linarith [mul_pos (G.nu_pos i) (mul_pos hxpos (sub_pos.2 hlt))]
  · rw [singlePeriod_expectedUtility_eq hsp, singlePeriod_expectedUtility_eq hsp]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (le_of_lt (G.nu_pos i))
    have hsum1 := (mem_Xi_iff_forall.1 hξ (nodeOfState G i)).2
    obtain ⟨x₀, _, hx₀⟩ :=
      exists_pos_of_sum_pos_aux (by linarith : (0 : ℝ) < ∑ x, ξ (nodeOfState G i) x)
    have hmax : ∀ y : ↥G.EX, gain i y ≤ gain i x₀ :=
      fun y ↦ hbest i x₀.1 x₀.2 (by rwa [singlePeriodStrategy_apply ξ i x₀.2]) y.1 y.2
    have heq : ∀ x : ↥G.EX, ξ (nodeOfState G i) x * gain i x = ξ (nodeOfState G i) x * gain i x₀ :=
      fun x ↦ by
        by_cases hxpos : 0 < ξ (nodeOfState G i) x
        · rw [le_antisymm (hmax x) (hbest i x.1 x.2
            (by rwa [singlePeriodStrategy_apply ξ i x.2]) x₀.1 x₀.2)]
        · simp [le_antisymm (not_lt.1 hxpos) ((mem_Xi_iff_forall.1 hξ (nodeOfState G i)).1 x)]
    calc ∑ x, ξ' (nodeOfState G i) x * gain i x
        ≤ ∑ x, ξ' (nodeOfState G i) x * gain i x₀ := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hmax y) ((mem_Xi_iff_forall.1 hξ' (nodeOfState G i)).1 y)
      _ = (∑ x, ξ (nodeOfState G i) x) * gain i x₀ := by
        rw [← Finset.sum_mul, (mem_Xi_iff_forall.1 hξ' (nodeOfState G i)).2, hsum1]
      _ = ∑ x, ξ (nodeOfState G i) x * gain i x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (heq x).symm

lemma singlePeriod_jointProb_eq {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (ξ : BehaviourStrategySpace G) (i : Fin G.N)
    {y : ℝ} (hy : y ∈ G.EY) :
    G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) =
      G.nu i * ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y, ξ (nodeOfState G i) x * G.zeta z := by
  have hs : ∀ i x z, ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).state = i := fun _ _ _ ↦ by
    simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  have hh : ∀ i x z s, ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).hist s = (x, z) :=
    fun _ _ _ _ ↦ by simp [singlePeriodOmegaEquiv, omegaEquivStateHist]
  rw [orderFlowJointProb_def, Finset.sum_filter, ← Equiv.sum_comp (singlePeriodOmegaEquiv hsp).symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hcond : (((singlePeriodOmegaEquiv hsp).symm (i, x, z)).state = i ∧
        ((singlePeriodOmegaEquiv hsp).symm (i, x, z)).orderFlowPrefix ⟨0, G.T_pos⟩ =
          (fun _ ↦ ⟨y, hy⟩)) ↔ x.1 + z.1 = y := by
      rw [hs, eq_self_iff_true, true_and]
      refine ⟨fun hp ↦ ?_, fun ha ↦ funext fun _ ↦ Subtype.ext ?_⟩
      · have h0 := congrArg (fun f ↦ (f ⟨0, zero_lt_one⟩ : ℝ)) hp
        rwa [singlePeriod_orderFlowPrefix_coe, hh] at h0
      · rw [singlePeriod_orderFlowPrefix_coe, hh]; exact ha
    rw [ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases hadd : x.1 + z.1 = y
    · simp [hadd, singlePeriod_realisationProb_symm hsp]
    · simp [hadd]
  · intro j _ hj; refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    exact ite_eq_right_iff.2 fun h ↦ absurd (by simpa [hs] using h.1) hj
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma singlePeriod_marginalProb_eq {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (ξ : BehaviourStrategySpace G) {y : ℝ} (hy : y ∈ G.EY) :
    singlePeriodMarginalProb G ξ y = ∑ i : Fin G.N, G.nu i *
      ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y, ξ (nodeOfState G i) x * G.zeta z := by
  rw [singlePeriodMarginalProb_apply ξ hy, orderFlowMarginalProb_def]
  exact Finset.sum_congr rfl fun i _ ↦ singlePeriod_jointProb_eq hsp ξ i hy

lemma singlePeriod_rationalPrice_sub_mul {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} {S : PricingSpace G}
    (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) (c : ℝ) :
    (singlePeriodPrice G S y - c) * singlePeriodMarginalProb G ξ y =
      ∑ i : Fin G.N, G.nu i * ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y,
        ξ (nodeOfState G i) x * G.zeta z * (G.v i - c) := by
  have hm_pos : 0 < G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) := by
    rwa [singlePeriodMarginalProb_apply ξ hy] at hpos
  have hS := hrat.2 ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) hm_pos
  have hM := singlePeriod_marginalProb_eq hsp ξ hy
  rw [singlePeriodMarginalProb_apply ξ hy] at hM
  have hcond : (∑ i : Fin G.N, G.condBeliefProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) * G.v i) *
      G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) =
      ∑ i : Fin G.N, G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) * G.v i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condBeliefProb_def, mul_assoc, mul_comm (G.v i), ← mul_assoc,
      div_mul_cancel₀ _ (ne_of_gt hm_pos)]
  rw [singlePeriodPrice_apply S hy, singlePeriodMarginalProb_apply ξ hy, hS, sub_mul, hcond, hM,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singlePeriod_jointProb_eq hsp ξ i hy, mul_assoc, mul_left_comm c (G.nu i), ← mul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (G.nu i * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

private def tripleSum (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) (y : ℝ)
    (f : Fin G.N → ℝ) : ℝ :=
  ∑ i : Fin G.N, G.nu i * ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y,
    ξ (nodeOfState G i) x * G.zeta z * f i

private lemma tripleSum_neg (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) (y : ℝ)
    (f : Fin G.N → ℝ) : tripleSum G ξ y (fun i ↦ -f i) = -tripleSum G ξ y f := by
  simp only [tripleSum, mul_neg, Finset.sum_neg_distrib]

private lemma tripleSum_nonneg {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ Xi G) {y : ℝ} {f : Fin G.N → ℝ}
    (hf : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → 0 ≤ f i) : 0 ≤ tripleSum G ξ y f :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (G.nu_pos i))
    (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z hz ↦ by
      by_cases hp : 0 < ξ (nodeOfState G i) x
      · exact mul_nonneg (mul_nonneg (le_of_lt hp) (le_of_lt (G.zeta_pos z)))
          (hf i x.1 x.2 z.1 z.2 (Finset.mem_filter.1 hz).2
            (by rwa [singlePeriodStrategy_apply ξ i x.2]))
      · simp [le_antisymm (not_lt.1 hp) ((mem_Xi_iff_forall.1 hξ (nodeOfState G i)).1 x)])

private lemma tripleSum_pos {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {y : ℝ} {f : Fin G.N → ℝ}
    (hf : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → 0 ≤ f i)
    {i₀ : Fin G.N} {x₀ : ℝ} (hx₀ : x₀ ∈ G.EX) {z₀ : ℝ} (hz₀ : z₀ ∈ G.EZ)
    (hadd : x₀ + z₀ = y) (hpos : 0 < singlePeriodStrategy G ξ i₀ x₀) (hf₀ : 0 < f i₀) :
    0 < tripleSum G ξ y f := by
  have hterm : ∀ (i : Fin G.N) (x : ↥G.EX) (z : ↥G.EZ), x.1 + z.1 = y →
      0 ≤ ξ (nodeOfState G i) x * G.zeta z * f i := fun i x z h ↦ by
    by_cases hp : 0 < ξ (nodeOfState G i) x
    · exact mul_nonneg (mul_nonneg (le_of_lt hp) (le_of_lt (G.zeta_pos z)))
        (hf i x.1 x.2 z.1 z.2 h (by rwa [singlePeriodStrategy_apply ξ i x.2]))
    · simp [le_antisymm (not_lt.1 hp) ((mem_Xi_iff_forall.1 hξ (nodeOfState G i)).1 x)]
  have h1 : ξ (nodeOfState G i₀) ⟨x₀, hx₀⟩ * G.zeta ⟨z₀, hz₀⟩ * f i₀ ≤
      ∑ z : ↥G.EZ with (⟨x₀, hx₀⟩ : ↥G.EX).1 + z.1 = y,
        ξ (nodeOfState G i₀) ⟨x₀, hx₀⟩ * G.zeta z * f i₀ :=
    Finset.single_le_sum (fun z hz ↦ hterm i₀ ⟨x₀, hx₀⟩ z (Finset.mem_filter.1 hz).2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadd⟩)
  have h2 : (∑ z : ↥G.EZ with (⟨x₀, hx₀⟩ : ↥G.EX).1 + z.1 = y,
        ξ (nodeOfState G i₀) ⟨x₀, hx₀⟩ * G.zeta z * f i₀) ≤
      ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y,
        ξ (nodeOfState G i₀) x * G.zeta z * f i₀ :=
    Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun z hz ↦
      hterm i₀ x z (Finset.mem_filter.1 hz).2) (Finset.mem_univ (⟨x₀, hx₀⟩ : ↥G.EX))
  have h3 : G.nu i₀ * (∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y,
        ξ (nodeOfState G i₀) x * G.zeta z * f i₀) ≤ tripleSum G ξ y f :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (le_of_lt (G.nu_pos i))
      (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z hz ↦
        hterm i x z (Finset.mem_filter.1 hz).2)) (Finset.mem_univ i₀)
  have hp' : 0 < ξ (nodeOfState G i₀) ⟨x₀, hx₀⟩ := by
    simpa [singlePeriodStrategy_apply ξ i₀ hx₀] using hpos
  have hmul : G.nu i₀ * (ξ (nodeOfState G i₀) ⟨x₀, hx₀⟩ * G.zeta ⟨z₀, hz₀⟩ * f i₀) ≤
      tripleSum G ξ y f :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (G.nu_pos i₀))) h3
  linarith [mul_pos (G.nu_pos i₀) (mul_pos (mul_pos hp' (G.zeta_pos ⟨z₀, hz₀⟩)) hf₀)]

lemma singlePeriodMarginalProb_pos_iff {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G) (y : ℝ) :
    0 < singlePeriodMarginalProb G ξ y ↔
      ∃ x ∈ activeOrders G ξ, ∃ z ∈ G.EZ, x + z = y := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_cases hy : y ∈ G.EY
    · rw [singlePeriod_marginalProb_eq hsp ξ hy] at hpos
      obtain ⟨i, _, hi⟩ := exists_pos_of_sum_pos_aux hpos
      obtain ⟨x, _, hx⟩ := exists_pos_of_sum_pos_aux ((mul_pos_iff_of_pos_left (G.nu_pos i)).1 hi)
      obtain ⟨z, hz_mem, hz⟩ := exists_pos_of_sum_pos_aux hx
      have hξpos : 0 < ξ (nodeOfState G i) x := (mul_pos_iff_of_pos_right (G.zeta_pos z)).1 hz
      exact ⟨x.1, ⟨x.2, i, by rwa [singlePeriodStrategy_apply ξ i x.2]⟩, z.1, z.2,
        (Finset.mem_filter.1 hz_mem).2⟩
    · rw [singlePeriodMarginalProb, dite_eq_right hy] at hpos; exact absurd hpos (lt_irrefl 0)
  · rintro ⟨x, ⟨hxEX, i, hi⟩, z, hzEZ, hadd⟩
    rw [singlePeriod_marginalProb_eq hsp ξ (hadd ▸ Finset.mem_image₂_of_mem hxEX hzEZ)]
    simpa [tripleSum] using tripleSum_pos hξ (f := fun _ ↦ (1 : ℝ))
      (fun _ _ _ _ _ _ _ ↦ zero_le_one) hxEX hzEZ hadd hi zero_lt_one

private lemma singlePeriodPrice_le_of_forall_v_le {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {S : PricingSpace G} (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) {b : ℝ}
    (hb : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → G.v i ≤ b) : singlePeriodPrice G S y ≤ b := by
  have h0 := tripleSum_nonneg hξ (f := fun i ↦ b - G.v i)
    (fun i x hx z hz ha hp ↦ sub_nonneg.2 (hb i x hx z hz ha hp))
  have hid := singlePeriod_rationalPrice_sub_mul hsp hrat hy hpos b
  have hneg : tripleSum G ξ y (fun i ↦ b - G.v i) = -tripleSum G ξ y (fun i ↦ G.v i - b) := by
    rw [← tripleSum_neg]; congr 1; funext i; ring
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_left
    (by change _ = tripleSum G ξ y _ at hid; linarith) hpos)

private lemma singlePeriodPrice_lt_of_exists_lt {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {S : PricingSpace G} (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) {b : ℝ}
    (hb : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → G.v i ≤ b)
    (hlt : ∃ i₀ : Fin G.N, ∃ x₀ ∈ G.EX, ∃ z₀ ∈ G.EZ, x₀ + z₀ = y ∧
      0 < singlePeriodStrategy G ξ i₀ x₀ ∧ G.v i₀ < b) : singlePeriodPrice G S y < b := by
  obtain ⟨i₀, x₀, hx₀, z₀, hz₀, hadd₀, hpos₀, hlt₀⟩ := hlt
  have h0 := tripleSum_pos hξ (f := fun i ↦ b - G.v i)
    (fun i x hx z hz hadd hp ↦ sub_nonneg.2 (hb i x hx z hz hadd hp))
    hx₀ hz₀ hadd₀ hpos₀ (sub_pos.2 hlt₀)
  have hid := singlePeriod_rationalPrice_sub_mul hsp hrat hy hpos b
  have hneg : tripleSum G ξ y (fun i ↦ b - G.v i) = -tripleSum G ξ y (fun i ↦ G.v i - b) := by
    rw [← tripleSum_neg]; congr 1; funext i; ring
  exact sub_neg.1 (neg_of_mul_neg_left (by change _ = tripleSum G ξ y _ at hid; linarith)
    (le_of_lt hpos))

private lemma le_singlePeriodPrice_of_forall_le_v {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {S : PricingSpace G} (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) {a : ℝ}
    (ha : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → a ≤ G.v i) : a ≤ singlePeriodPrice G S y := by
  have h0 := tripleSum_nonneg hξ (f := fun i ↦ G.v i - a)
    (fun i x hx z hz hadd hp ↦ sub_nonneg.2 (ha i x hx z hz hadd hp))
  rw [tripleSum, ← singlePeriod_rationalPrice_sub_mul hsp hrat hy hpos a] at h0
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h0 hpos)

private lemma lt_singlePeriodPrice_of_exists_lt {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    {S : PricingSpace G} (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) {a : ℝ}
    (ha : ∀ i : Fin G.N, ∀ x ∈ G.EX, ∀ z ∈ G.EZ, x + z = y →
      0 < singlePeriodStrategy G ξ i x → a ≤ G.v i)
    (hlt : ∃ i₀ : Fin G.N, ∃ x₀ ∈ G.EX, ∃ z₀ ∈ G.EZ, x₀ + z₀ = y ∧
      0 < singlePeriodStrategy G ξ i₀ x₀ ∧ a < G.v i₀) : a < singlePeriodPrice G S y := by
  obtain ⟨i₀, x₀, hx₀, z₀, hz₀, hadd₀, hpos₀, hlt₀⟩ := hlt
  have h0 := tripleSum_pos hξ (f := fun i ↦ G.v i - a)
    (fun i x hx z hz hadd hp ↦ sub_nonneg.2 (ha i x hx z hz hadd hp))
    hx₀ hz₀ hadd₀ hpos₀ (sub_pos.2 hlt₀)
  rw [tripleSum, ← singlePeriod_rationalPrice_sub_mul hsp hrat hy hpos a] at h0
  exact sub_pos.1 (pos_of_mul_pos_left h0 (le_of_lt hpos))

end SinglePeriodHelpers

section DualSymmetry

private def revEquiv (N : ℕ) : Fin N ≃ Fin N := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma mem_of_mem_neg_image {s : Finset ℝ} {a : ℝ} (ha : a ∈ s.image (-·)) : -a ∈ s := by
  rcases Finset.mem_image.1 ha with ⟨w, hw, rfl⟩; simpa using hw

private lemma neg_mem_neg_image {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) : -a ∈ s.image (-·) :=
  Finset.mem_image.2 ⟨a, ha, rfl⟩

private def negSubtypeEquiv (s : Finset ℝ) : ↥(s.image (-·)) ≃ ↥s where
  toFun x := ⟨-x.1, mem_of_mem_neg_image x.2⟩
  invFun x := ⟨-x.1, neg_mem_neg_image x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

private def dualGame (G : DiscreteKyleGame) : DiscreteKyleGame where
  T := G.T; T_pos := G.T_pos; N := G.N; N_pos := G.N_pos
  v i := -G.v i.rev
  v_antitone _ _ hij := neg_le_neg (G.v_antitone (Fin.rev_le_rev.2 hij))
  EX := G.EX.image (-·); EX_nonempty := G.EX_nonempty.image (-·)
  EZ := G.EZ.image (-·); EZ_nonempty := G.EZ_nonempty.image (-·)
  infoPart _ := ⊥; infoPart_antitone _ _ _ := le_rfl
  nu i := G.nu i.rev; nu_pos i := G.nu_pos i.rev
  nu_sum := (Equiv.sum_comp (revEquiv G.N) G.nu).trans G.nu_sum
  zeta z := G.zeta ⟨-z.1, mem_of_mem_neg_image z.2⟩; zeta_pos _ := G.zeta_pos _
  zeta_sum := (Equiv.sum_comp (negSubtypeEquiv G.EZ) G.zeta).trans G.zeta_sum

private lemma dualGame_isSinglePeriod {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G) :
    IsSinglePeriodKyleGame (dualGame G) := ⟨hsp.1, rfl⟩

private lemma dualGame_isBounded {G : DiscreteKyleGame} (hb : IsSinglePeriodBoundedSetup G) :
    IsSinglePeriodBoundedSetup (dualGame G) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rcases hz with rfl | rfl
    · exact neg_mem_neg_image hb.one_mem_EZ
    · rw [show (1 : ℝ) = -(-1) by norm_num]; exact neg_mem_neg_image hb.neg_one_mem_EZ
  · have hz' := hb.mem_Icc_of_mem_EZ (mem_of_mem_neg_image hz)
    exact ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  · rw [show (0 : ℝ) = -(0 : ℝ) by norm_num]; exact neg_mem_neg_image hb.zero_mem_EX

private lemma dualGame_grid {G : DiscreteKyleGame} (hg : SinglePeriodGridAssump G) :
    SinglePeriodGridAssump (dualGame G) := fun x₁ hx₁ x₂ hx₂ z₁ hz₁ hI ↦ by
  obtain ⟨z₂, hz₂, hadd⟩ := hg (-x₁) (mem_of_mem_neg_image hx₁) (-x₂) (mem_of_mem_neg_image hx₂)
    (-z₁) (mem_of_mem_neg_image hz₁) ⟨by linarith [hI.2], by linarith [hI.1]⟩
  exact ⟨-z₂, neg_mem_neg_image hz₂, by linarith⟩

private lemma dualGame_vMax {G : DiscreteKyleGame} : (dualGame G).vMax = -G.vMin := by
  rw [vMax_def, vMin_def]
  exact congrArg (fun k ↦ -G.v k) (Fin.ext (by simp [Fin.rev]))

private lemma dualGame_vMin {G : DiscreteKyleGame} : (dualGame G).vMin = -G.vMax := by
  rw [vMin_def, vMax_def]
  change -G.v (Fin.rev ⟨G.N - 1, Nat.sub_lt G.N_pos zero_lt_one⟩) = -G.v ⟨0, G.N_pos⟩
  exact congrArg (fun k ↦ -G.v k)
    (Fin.ext (by simp only [Fin.val_rev]; have := G.N_pos; omega))

private lemma mem_EY_of_mem_dualEY {G : DiscreteKyleGame} {y : ℝ} (hy : y ∈ (dualGame G).EY) :
    -y ∈ G.EY := by
  rw [EY_def (G := dualGame G)] at hy
  rcases Finset.mem_image₂.1 hy with ⟨x, hx, z, hz, rfl⟩
  rw [EY_def, neg_add]
  exact Finset.mem_image₂_of_mem (mem_of_mem_neg_image hx) (mem_of_mem_neg_image hz)

private lemma mem_dualEY_of_mem_EY {G : DiscreteKyleGame} {y : ℝ} (hy : y ∈ G.EY) :
    -y ∈ (dualGame G).EY := by
  rw [EY_def (G := G)] at hy
  rcases Finset.mem_image₂.1 hy with ⟨x, hx, z, hz, rfl⟩
  rw [EY_def, neg_add]
  exact Finset.mem_image₂_of_mem (neg_mem_neg_image hx) (neg_mem_neg_image hz)

private def txNodeState (G : DiscreteKyleGame) (τ : TXNode G) : Fin G.N :=
  ((G.partAt 0).nonempty_of_mem_parts (τ.chain.mem_part ⟨0, Nat.succ_pos _⟩)).choose

private lemma txNodeState_dual_nodeOfState (G : DiscreteKyleGame) (i : Fin G.N) :
    txNodeState (dualGame G) (nodeOfState (dualGame G) i) = i := by
  have hmem : txNodeState (dualGame G) (nodeOfState (dualGame G) i) ∈
      ((dualGame G).partAt 0).part (i : Fin (dualGame G).N) :=
    (((dualGame G).partAt 0).nonempty_of_mem_parts
      ((nodeOfState (dualGame G) i).chain.mem_part ⟨0, Nat.succ_pos _⟩)).choose_spec
  have hpart : ((dualGame G).partAt 0).part (i : Fin (dualGame G).N) = {i} := by
    rw [(dualGame G).partAt_lt (dualGame G).T_pos]
    exact Finpartition.part_eq_of_mem ⊥
      (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩) (Finset.mem_singleton_self i)
  exact Finset.mem_singleton.1 (hpart ▸ hmem)

private def dualXi {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G) :
    BehaviourStrategySpace (dualGame G) :=
  fun τ x ↦ ξ (nodeOfState G (txNodeState (dualGame G) τ).rev) ⟨-x.1, mem_of_mem_neg_image x.2⟩

private lemma singlePeriodStrategy_dualXi {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G)
    (i : Fin G.N) (x : ℝ) :
    singlePeriodStrategy (dualGame G) (dualXi ξ) i x = singlePeriodStrategy G ξ i.rev (-x) := by
  by_cases hx : x ∈ (dualGame G).EX
  · have hnx : -x ∈ G.EX := mem_of_mem_neg_image hx
    rw [singlePeriodStrategy_apply (G := dualGame G) _ i hx,
      singlePeriodStrategy_apply (G := G) _ _ hnx]
    simp only [dualXi, txNodeState_dual_nodeOfState]; rfl
  · have hnx : -x ∉ G.EX := fun h ↦ hx (by
      have h' : -(-x) ∈ (dualGame G).EX := neg_mem_neg_image h; rwa [neg_neg] at h')
    rw [singlePeriodStrategy_eq_zero_of_notMem (G := dualGame G) _ i hx,
      singlePeriodStrategy_eq_zero_of_notMem (G := G) _ _ hnx]

private lemma dualXi_mem_Xi {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G) :
    dualXi ξ ∈ Xi (dualGame G) :=
  mem_Xi_iff_forall.2 fun τ ↦ ⟨fun _ ↦ (mem_Xi_iff_forall.1 hξ _).1 _,
    (Equiv.sum_comp (negSubtypeEquiv G.EX)
      (fun x ↦ ξ (nodeOfState G (txNodeState (dualGame G) τ).rev) x)).trans
      ((mem_Xi_iff_forall.1 hξ _).2)⟩

private def dualS {G : DiscreteKyleGame} (S : PricingSpace G) : PricingSpace (dualGame G) :=
  fun _ y ↦ -singlePeriodPrice G S (-(y ⟨0, Nat.succ_pos _⟩).1)

private lemma dualS_mem_PricingSet {G : DiscreteKyleGame} {S : PricingSpace G}
    (hS : S ∈ PricingSet G) : dualS S ∈ PricingSet (dualGame G) := fun _ y ↦ by
  have hmem := singlePeriodPrice_mem_Icc hS (mem_EY_of_mem_dualEY (y ⟨0, Nat.succ_pos _⟩).2)
  rw [dualGame_vMin, dualGame_vMax]
  exact ⟨by change -G.vMax ≤ -singlePeriodPrice G S _; linarith [hmem.2],
    by change -singlePeriodPrice G S _ ≤ -G.vMin; linarith [hmem.1]⟩

private lemma singlePeriodPrice_dualS {G : DiscreteKyleGame} (S : PricingSpace G) (y : ℝ) :
    singlePeriodPrice (dualGame G) (dualS S) y = -singlePeriodPrice G S (-y) := by
  by_cases hy : y ∈ (dualGame G).EY
  · rw [singlePeriodPrice_apply (G := dualGame G) _ hy]; rfl
  · have hny : -y ∉ G.EY := fun h ↦ hy (by simpa using mem_dualEY_of_mem_EY h)
    rw [singlePeriodPrice_eq_zero_of_notMem (G := dualGame G) _ hy,
      singlePeriodPrice_eq_zero_of_notMem (G := G) _ hny, neg_zero]

private lemma expectedNoisePrice_dualS {G : DiscreteKyleGame} (S : PricingSpace G) (x : ℝ) :
    expectedNoisePrice (dualGame G) (dualS S) x = -expectedNoisePrice G S (-x) := by
  rw [expectedNoisePrice_def, expectedNoisePrice_def, ← Finset.sum_neg_distrib,
    ← (negSubtypeEquiv G.EZ).sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change G.zeta ⟨-z.1, _⟩ * singlePeriodPrice (dualGame G) (dualS S) (x + z.1) =
    -(G.zeta ⟨-z.1, _⟩ * singlePeriodPrice G S (-x + -z.1))
  rw [singlePeriodPrice_dualS, show -(x + z.1) = -x + -z.1 by ring, mul_neg]

private lemma dual_jointProb_eq {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (ξ : BehaviourStrategySpace G) (i : Fin G.N) {y : ℝ} (hy : y ∈ (dualGame G).EY) :
    (dualGame G).orderFlowJointProb (dualXi ξ) ⟨0, (dualGame G).T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) =
      G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i.rev (fun _ ↦ ⟨-y, mem_EY_of_mem_dualEY hy⟩) := by
  rw [singlePeriod_jointProb_eq (dualGame_isSinglePeriod hsp) _ i hy,
    singlePeriod_jointProb_eq hsp _ i.rev (mem_EY_of_mem_dualEY hy)]
  congr 1; rw [← (negSubtypeEquiv G.EX).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← (negSubtypeEquiv G.EZ).sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [negSubtypeEquiv, Equiv.coe_fn_mk]
  have heq : (x.1 + z.1 = y) ↔ ((-x.1) + (-z.1) = -y) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases hadd : (-x.1) + (-z.1) = -y
  · simp only [hadd, ↓reduceIte]
    change (dualXi ξ) (nodeOfState (dualGame G) i) x * (dualGame G).zeta z =
      ξ (nodeOfState G i.rev) ⟨-x.1, _⟩ * G.zeta ⟨-z.1, _⟩
    simp only [dualXi, txNodeState_dual_nodeOfState]; rfl
  · simp [hadd]

private lemma dual_marginalProb_eq {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (ξ : BehaviourStrategySpace G) (y : ℝ) :
    singlePeriodMarginalProb (dualGame G) (dualXi ξ) y = singlePeriodMarginalProb G ξ (-y) := by
  by_cases hy : y ∈ (dualGame G).EY
  · rw [singlePeriodMarginalProb_apply (G := dualGame G) _ hy,
      singlePeriodMarginalProb_apply (G := G) _ (mem_EY_of_mem_dualEY hy),
      orderFlowMarginalProb_def, orderFlowMarginalProb_def, ← (revEquiv G.N).sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ dual_jointProb_eq hsp ξ i hy
  · have hny : -y ∉ G.EY := fun h ↦ hy (by simpa using mem_dualEY_of_mem_EY h)
    rw [singlePeriodMarginalProb, dite_eq_right hy, singlePeriodMarginalProb, dite_eq_right hny]

private lemma dual_isKyleEquilibrium {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    (dualGame G).IsKyleEquilibrium (dualXi ξ) (dualS S) := by
  have hξd := dualXi_mem_Xi heq.1
  have hSd := dualS_mem_PricingSet heq.2.1
  have hsp_d := dualGame_isSinglePeriod hsp
  refine ⟨hξd, hSd, (singlePeriod_optimal_iff hsp_d hξd (dualS S)).2 ?_, hSd, fun t y hm ↦ ?_⟩
  · change ∀ (i : Fin G.N) (x : ℝ), x ∈ (dualGame G).EX →
      0 < singlePeriodStrategy (dualGame G) (dualXi ξ) i x → ∀ x' ∈ (dualGame G).EX, _
    intro i x hx hpos x' hx'
    have hpos' : 0 < singlePeriodStrategy G ξ i.rev (-x) := by
      rwa [← singlePeriodStrategy_dualXi ξ i x]
    have hopt := (singlePeriod_optimal_iff hsp heq.1 S).1 heq.2.2.1 i.rev (-x)
      (mem_of_mem_neg_image hx) hpos' (-x') (mem_of_mem_neg_image hx')
    change x' * (-G.v i.rev - expectedNoisePrice (dualGame G) (dualS S) x') ≤
      x * (-G.v i.rev - expectedNoisePrice (dualGame G) (dualS S) x)
    rw [expectedNoisePrice_dualS, expectedNoisePrice_dualS]; linarith
  · have ht0 : t = ⟨0, (dualGame G).T_pos⟩ := Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ t.2))
    subst ht0
    let y₀ := (y ⟨0, zero_lt_one⟩).1
    have hy₀ : y₀ ∈ (dualGame G).EY := (y ⟨0, zero_lt_one⟩).2
    have hy_eq : y = fun _ ↦ ⟨y₀, hy₀⟩ := funext fun s ↦ by
      rw [show s = ⟨0, zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.1 s.2)]
    rw [hy_eq] at hm ⊢
    have hm_eq : (dualGame G).orderFlowMarginalProb (dualXi ξ) ⟨0, (dualGame G).T_pos⟩
          (fun _ ↦ ⟨y₀, hy₀⟩) =
        G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨-y₀, mem_EY_of_mem_dualEY hy₀⟩) := by
      have hd := dual_marginalProb_eq hsp ξ y₀
      rwa [singlePeriodMarginalProb_apply (G := dualGame G) _ hy₀,
        singlePeriodMarginalProb_apply (G := G) _ (mem_EY_of_mem_dualEY hy₀)] at hd
    have hrat := heq.2.2.2.2 ⟨0, G.T_pos⟩ (fun _ ↦ ⟨-y₀, mem_EY_of_mem_dualEY hy₀⟩) (hm_eq ▸ hm)
    change -singlePeriodPrice G S (-y₀) =
      ∑ i : Fin (dualGame G).N, (dualGame G).condBeliefProb (dualXi ξ) ⟨0, (dualGame G).T_pos⟩
        i (fun _ ↦ ⟨y₀, hy₀⟩) * (dualGame G).v i
    rw [singlePeriodPrice_apply S (mem_EY_of_mem_dualEY hy₀), hrat, ← Finset.sum_neg_distrib]
    change (∑ i : Fin G.N, -(G.condBeliefProb ξ ⟨0, G.T_pos⟩ i _ * G.v i)) =
      ∑ i : Fin G.N, _ * (-G.v i.rev)
    rw [← (revEquiv G.N).sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -(G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i.rev _ /
        G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ _ * G.v i.rev) =
      ((dualGame G).orderFlowJointProb (dualXi ξ) ⟨0, (dualGame G).T_pos⟩ i _ /
        (dualGame G).orderFlowMarginalProb (dualXi ξ) ⟨0, (dualGame G).T_pos⟩ _) * (-G.v i.rev)
    rw [dual_jointProb_eq hsp ξ i hy₀, hm_eq]; ring

end DualSymmetry

section Lemma_14_8_2023_1

private lemma strategy_eq_zero_of_lt {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {i j : Fin G.N} {x x' : ℝ} (hx : x ∈ G.EX) (hx' : x' ∈ G.EX)
    (hpos : 0 < singlePeriodStrategy G ξ i x) (hv : G.v i < G.v j) (hlt : x' < x) :
    singlePeriodStrategy G ξ j x' = 0 := by
  by_contra hne
  have hjpos := lt_of_le_of_ne (singlePeriodStrategy_nonneg heq.1 j x') (Ne.symm hne)
  have hopt := (singlePeriod_optimal_iff hsp heq.1 S).1 heq.2.2.1
  linarith [hopt i x hx hpos x' hx', hopt j x' hx' hjpos x hx,
    mul_pos (sub_pos.2 hlt) (sub_pos.2 hv)]

/-- Lemma 14.8.2023.1 (i), positive direction: higher values do not place mass below `x`. -/
lemma lemma_14_8_2023_1_i_pos {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {i j : Fin G.N} {x : ℝ} (hx : x ∈ G.EX) (hpos : 0 < singlePeriodStrategy G ξ i x)
    (hv : G.v i < G.v j) : ∑ x' ∈ G.EX with x ≤ x', singlePeriodStrategy G ξ j x' = 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not G.EX (fun x' ↦ x ≤ x')
    (fun x' ↦ singlePeriodStrategy G ξ j x')
  have h0 : ∑ x' ∈ G.EX with ¬x ≤ x', singlePeriodStrategy G ξ j x' = 0 := Finset.sum_eq_zero
    fun x' hx' ↦ strategy_eq_zero_of_lt hsp heq hx (Finset.mem_filter.1 hx').1 hpos hv
      (lt_of_not_ge (Finset.mem_filter.1 hx').2)
  linarith [sum_singlePeriodStrategy_eq_one heq.1 j]

private lemma strategy_eq_zero_of_gt {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {i j : Fin G.N} {x x' : ℝ} (hx : x ∈ G.EX) (hx' : x' ∈ G.EX)
    (hpos : 0 < singlePeriodStrategy G ξ i x) (hv : G.v j < G.v i) (hgt : x < x') :
    singlePeriodStrategy G ξ j x' = 0 := by
  by_contra hne
  exact absurd (strategy_eq_zero_of_lt hsp heq hx' hx
    (lt_of_le_of_ne (singlePeriodStrategy_nonneg heq.1 j x') (Ne.symm hne)) hv hgt) (ne_of_gt hpos)

/-- Lemma 14.8.2023.1 (i), negative direction: lower values do not place mass above `x`. -/
lemma lemma_14_8_2023_1_i_neg {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {i j : Fin G.N} {x : ℝ} (hx : x ∈ G.EX) (hpos : 0 < singlePeriodStrategy G ξ i x)
    (hv : G.v j < G.v i) : ∑ x' ∈ G.EX with x' ≤ x, singlePeriodStrategy G ξ j x' = 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not G.EX (fun x' ↦ x' ≤ x)
    (fun x' ↦ singlePeriodStrategy G ξ j x')
  have h0 : ∑ x' ∈ G.EX with ¬x' ≤ x, singlePeriodStrategy G ξ j x' = 0 := Finset.sum_eq_zero
    fun x' hx' ↦ strategy_eq_zero_of_gt hsp heq hx (Finset.mem_filter.1 hx').1 hpos hv
      (lt_of_not_ge (Finset.mem_filter.1 hx').2)
  linarith [sum_singlePeriodStrategy_eq_one heq.1 j]

private lemma lemma_ii_pos_aux {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    ∀ (k : ℕ) (x₁ : ℝ), x₁ ∈ G.EX → 0 < x₁ → (G.EX.filter (fun y ↦ x₁ ≤ y)).card ≤ k →
      (∀ i : Fin G.N, ∑ y ∈ G.EX with y ∈ Set.Ico (x₁ - 2) x₁,
        singlePeriodStrategy G ξ i y = 0) →
      ∀ x' ∈ G.EX, x₁ ≤ x' → ∀ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x' →
        expectedNoisePrice G S x' = G.v i := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x₁ hx₁ hx₁_pos hk hgap
    have hgap_pt : ∀ y ∈ G.EX, y ∈ Set.Ico (x₁ - 2) x₁ →
        ∀ i : Fin G.N, singlePeriodStrategy G ξ i y = 0 := fun y hy hyI i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ singlePeriodStrategy_nonneg heq.1 i a)).1
        (hgap i) y (Finset.mem_filter.2 ⟨hy, hyI⟩)
    let S₁ := G.EX.filter (fun y ↦ x₁ ≤ y ∧ y ∈ activeOrders G ξ)
    by_cases hS₁ : S₁.Nonempty
    · let x₂ := S₁.min' hS₁
      have hx₂_mem := Finset.mem_filter.1 (S₁.min'_mem hS₁)
      have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₂_mem.2.1
      have hno_gap₂ : ∀ y ∈ G.EX, y ∈ Set.Ico (x₂ - 2) x₂ →
          ∀ j : Fin G.N, singlePeriodStrategy G ξ j y = 0 := fun y hy hyI j ↦ by
        by_cases hyx₁ : y < x₁
        · exact hgap_pt y hy ⟨by linarith [hyI.1], hyx₁⟩ j
        · by_contra hne
          have hj := lt_of_le_of_ne (singlePeriodStrategy_nonneg heq.1 j y) (Ne.symm hne)
          exact not_le_of_gt hyI.2
            (S₁.min'_le y (Finset.mem_filter.2 ⟨hy, le_of_not_gt hyx₁, hy, j, hj⟩))
      let I₂ := Finset.univ.filter (fun i : Fin G.N ↦ 0 < singlePeriodStrategy G ξ i x₂)
      have hI₂ : I₂.Nonempty :=
        let ⟨_, i, hi⟩ := hx₂_mem.2.2; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      let i_star := I₂.max' hI₂
      have hi_star := (Finset.mem_filter.1 (I₂.max'_mem hI₂)).2
      let v_star := G.v i_star
      have hv_star_min : ∀ j : Fin G.N, 0 < singlePeriodStrategy G ξ j x₂ → v_star ≤ G.v j :=
        fun j hj ↦ G.v_antitone (I₂.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
      let S₃ := G.EX.filter
        (fun y ↦ ∃ i : Fin G.N, G.v i = v_star ∧ 0 < singlePeriodStrategy G ξ i y)
      have hS₃ : S₃.Nonempty := ⟨x₂, Finset.mem_filter.2 ⟨hx₂_mem.1, i_star, rfl, hi_star⟩⟩
      let x₃ := S₃.max' hS₃
      have hx₃_mem := Finset.mem_filter.1 (S₃.max'_mem hS₃)
      obtain ⟨i₃, hi₃_v, hi₃_pos⟩ := hx₃_mem.2
      have hx₂x₃ : x₂ ≤ x₃ := S₃.le_max' x₂ (Finset.mem_filter.2 ⟨hx₂_mem.1, i_star, rfl, hi_star⟩)
      have hv_ge : ∀ y ∈ G.EX, x₂ ≤ y → ∀ j : Fin G.N, 0 < singlePeriodStrategy G ξ j y →
          v_star ≤ G.v j := fun y hy hxy j hj ↦ by
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact hv_star_min j hj
        · exact not_lt.1 fun hv ↦ absurd (strategy_eq_zero_of_lt hsp heq hy hx₂_mem.1 hj hv hlt)
            (ne_of_gt hi_star)
      have hopt := (singlePeriod_optimal_iff hsp heq.1 S).1 heq.2.2.1
      have hE_le : ∀ y ∈ G.EX, x₂ ≤ y → y ≤ x₃ → ∀ j : Fin G.N,
          0 < singlePeriodStrategy G ξ j y → expectedNoisePrice G S y ≤ v_star := by
        intro y hy hxy hyx₃ j hj
        rcases eq_or_lt_of_le (hv_ge y hy hxy j hj) with hveq | hvlt
        · have h0 := hopt j y hy hj 0 hb.zero_mem_EX; rw [← hveq] at h0
          nlinarith [lt_of_lt_of_le hx₂_pos hxy]
        · have hy_eq : y = x₃ := le_antisymm hyx₃ (not_lt.1 fun hlt ↦ absurd
            (strategy_eq_zero_of_lt hsp heq hx₃_mem.1 hy hi₃_pos (hi₃_v ▸ hvlt) hlt) (ne_of_gt hj))
          have h0 := hopt i₃ x₃ hx₃_mem.1 hi₃_pos 0 hb.zero_mem_EX; rw [hi₃_v] at h0
          rw [hy_eq]; nlinarith [lt_of_lt_of_le hx₂_pos hx₂x₃]
      have hS_ge : ∀ y ∈ G.EX, x₂ ≤ y → y ≤ x₃ → y ∈ activeOrders G ξ → ∀ z ∈ G.EZ,
          v_star ≤ singlePeriodPrice G S (y + z) := fun y hy hxy hyx₃ hyact z hz ↦ by
        refine le_singlePeriodPrice_of_forall_le_v hsp heq.1 heq.2.2.2
          (Finset.mem_image₂_of_mem hy hz)
          ((singlePeriodMarginalProb_pos_iff hsp heq.1 (y + z)).2 ⟨y, hyact, z, hz, rfl⟩)
          fun j w hw u hu hadd hjw ↦ ?_
        have hzw := (hb.mem_Icc_of_mem_EZ hz).1; have huw := (hb.mem_Icc_of_mem_EZ hu).2
        exact hv_ge w hw (not_lt.1 fun hwlt ↦
          absurd (hno_gap₂ w hw ⟨by linarith, hwlt⟩ j) (ne_of_gt hjw)) j hjw
      have hseg : ∀ y ∈ G.EX, x₂ ≤ y → y ≤ x₃ → ∀ j : Fin G.N,
          0 < singlePeriodStrategy G ξ j y → expectedNoisePrice G S y = v_star ∧ G.v j = v_star ∧
            ∀ z ∈ G.EZ, singlePeriodPrice G S (y + z) = v_star := fun y hy hxy hyx₃ j hj ↦ by
        have hyact : y ∈ activeOrders G ξ := ⟨hy, j, hj⟩
        have hElb : v_star ≤ expectedNoisePrice G S y := by
          have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
            mul_le_mul_of_nonneg_left (hS_ge y hy hxy hyx₃ hyact z.1 z.2) (le_of_lt (G.zeta_pos z))
          rwa [← Finset.sum_mul, G.zeta_sum, one_mul] at h
        have hEeq := le_antisymm (hE_le y hy hxy hyx₃ j hj) hElb
        have hS_eq : ∀ z ∈ G.EZ, singlePeriodPrice G S (y + z) = v_star := fun z hz ↦
          le_antisymm (not_lt.1 fun hlt ↦ by
            have hle_w := Finset.single_le_sum (fun w _ ↦ mul_nonneg (le_of_lt (G.zeta_pos w))
              (sub_nonneg.2 (hS_ge y hy hxy hyx₃ hyact w.1 w.2))) (Finset.mem_univ ⟨z, hz⟩)
            have hzero : ∑ w : ↥G.EZ, G.zeta w * (singlePeriodPrice G S (y + w.1) - v_star) = 0 :=
              by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
                 rw [G.zeta_sum, one_mul, ← expectedNoisePrice_def, hEeq, sub_self]
            linarith [mul_pos (G.zeta_pos ⟨z, hz⟩) (sub_pos.2 hlt)])
            (hS_ge y hy hxy hyx₃ hyact z hz)
        have hvj_eq : G.v j = v_star := le_antisymm (not_lt.1 fun hvlt ↦ by
          have hltS := lt_singlePeriodPrice_of_exists_lt hsp heq.1 heq.2.2.2
            (Finset.mem_image₂_of_mem hy hb.one_mem_EZ) ((singlePeriodMarginalProb_pos_iff hsp
              heq.1 (y + 1)).2 ⟨y, hyact, 1, hb.one_mem_EZ, rfl⟩)
            (fun m w hw u hu hadd hm ↦ by
              have huw := (hb.mem_Icc_of_mem_EZ hu).2
              exact hv_ge w hw (not_lt.1 fun hwlt ↦
                absurd (hno_gap₂ w hw ⟨by linarith, hwlt⟩ m) (ne_of_gt hm)) m hm)
            ⟨j, y, hy, 1, hb.one_mem_EZ, rfl, hj, hvlt⟩
          linarith [hS_eq 1 hb.one_mem_EZ]) (hv_ge y hy hxy j hj)
        exact ⟨hEeq, hvj_eq, hS_eq⟩
      let S₄ := G.EX.filter
        (fun y ↦ ∃ i : Fin G.N, v_star < G.v i ∧ 0 < singlePeriodStrategy G ξ i y)
      intro x' hx' hxx' i hi
      by_cases hx'₃ : x' ≤ x₃
      · have hs := hseg x' hx' (S₁.min'_le x' (Finset.mem_filter.2 ⟨hx', hxx', hx', i, hi⟩))
          hx'₃ i hi
        rw [hs.1, hs.2.1]
      · have hx₃x' : x₃ < x' := lt_of_not_ge hx'₃
        have hv_le := hv_ge x' hx' (le_trans hx₂x₃ (le_of_lt hx₃x')) i hi
        have hv_ne : G.v i ≠ v_star := fun hv_eq ↦
          not_le_of_gt hx₃x' (S₃.le_max' x' (Finset.mem_filter.2 ⟨hx', i, hv_eq, hi⟩))
        have hS₄ : S₄.Nonempty := ⟨x', Finset.mem_filter.2
          ⟨hx', i, lt_of_le_of_ne hv_le hv_ne.symm, hi⟩⟩
        let x₄ := S₄.min' hS₄
        have hx₄_mem := Finset.mem_filter.1 (S₄.min'_mem hS₄)
        obtain ⟨i₄, hi₄_v, hi₄_pos⟩ := hx₄_mem.2
        have hx₃x₄ : x₃ < x₄ := by
          by_contra hle; rcases eq_or_lt_of_le (not_lt.1 hle) with heq₄ | hlt
          · exact absurd (hseg x₄ hx₄_mem.1 (heq₄ ▸ hx₂x₃) (heq₄ ▸ le_rfl) i₄ hi₄_pos).2.1
              (ne_of_gt hi₄_v)
          · exact absurd (strategy_eq_zero_of_lt hsp heq hx₃_mem.1 hx₄_mem.1 hi₃_pos
              (hi₃_v ▸ hi₄_v) hlt) (ne_of_gt hi₄_pos)
        have hx₃_gap : x₃ + 2 < x₄ := by
          by_contra hle
          obtain ⟨z', hz', hadd⟩ := hgrid x₃ hx₃_mem.1 x₄ hx₄_mem.1 1 hb.one_mem_EZ
            ⟨by linarith, by linarith⟩
          have hltS := lt_singlePeriodPrice_of_exists_lt hsp heq.1 heq.2.2.2
            (Finset.mem_image₂_of_mem hx₃_mem.1 hb.one_mem_EZ)
            ((singlePeriodMarginalProb_pos_iff hsp heq.1 (x₃ + 1)).2
              ⟨x₃, ⟨hx₃_mem.1, i₃, hi₃_pos⟩, 1, hb.one_mem_EZ, rfl⟩)
            (fun m w hw u hu hadd' hm ↦ by
              have huw := (hb.mem_Icc_of_mem_EZ hu).2; exact hv_ge w hw (by linarith) m hm)
            ⟨i₄, x₄, hx₄_mem.1, z', hz', hadd, hi₄_pos, hi₄_v⟩
          linarith [(hseg x₃ hx₃_mem.1 hx₂x₃ le_rfl i₃ hi₃_pos).2.2 1 hb.one_mem_EZ]
        have hgap₄ : ∀ j : Fin G.N, ∑ y ∈ G.EX with y ∈ Set.Ico (x₄ - 2) x₄,
            singlePeriodStrategy G ξ j y = 0 := fun j ↦ Finset.sum_eq_zero fun y hy ↦ by
          have hy_mem := Finset.mem_filter.1 hy; by_contra hne
          have hji := lt_of_le_of_ne (singlePeriodStrategy_nonneg heq.1 j y) (Ne.symm hne)
          have hx₃y : x₃ < y := by linarith [hy_mem.2.1]
          have hv_le' := hv_ge y hy_mem.1 (le_trans hx₂x₃ (le_of_lt hx₃y)) j hji
          have hv_ne' : G.v j ≠ v_star := fun hv_eq ↦
            not_le_of_gt hx₃y (S₃.le_max' y (Finset.mem_filter.2 ⟨hy_mem.1, j, hv_eq, hji⟩))
          exact not_le_of_gt hy_mem.2.2 (S₄.min'_le y
            (Finset.mem_filter.2 ⟨hy_mem.1, j, lt_of_le_of_ne hv_le' hv_ne'.symm, hji⟩))
        have hcard : (G.EX.filter (fun y ↦ x₄ ≤ y)).card < k := lt_of_lt_of_le
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨fun y hy ↦ let ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
              Finset.mem_filter.2 ⟨hy1, by linarith⟩, fun heq_set ↦ by
              have hx₂_in : x₂ ∈ G.EX.filter (fun y ↦ x₄ ≤ y) :=
                heq_set ▸ Finset.mem_filter.2 ⟨hx₂_mem.1, hx₂_mem.2.1⟩
              linarith [(Finset.mem_filter.1 hx₂_in).2]⟩)) hk
        exact ih _ hcard x₄ hx₄_mem.1 (by linarith) le_rfl hgap₄ x' hx'
          (S₄.min'_le x' (Finset.mem_filter.2 ⟨hx', i, lt_of_le_of_ne hv_le hv_ne.symm, hi⟩)) i hi
    · exact fun x' hx' hxx' i hi ↦ absurd ⟨x', Finset.mem_filter.2 ⟨hx', hxx', hx', i, hi⟩⟩ hS₁

/-- Lemma 14.8.2023.1 (ii), positive direction (`x > 0`). -/
lemma lemma_14_8_2023_1_ii_pos {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {x : ℝ} (hx : x ∈ G.EX) (hx_pos : 0 < x)
    (hgap : ∀ i : Fin G.N, ∑ x' ∈ G.EX with x' ∈ Set.Ico (x - 2) x,
      singlePeriodStrategy G ξ i x' = 0) :
    ∀ x' ∈ G.EX, x ≤ x' → ∀ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x' →
      expectedNoisePrice G S x' = G.v i :=
  lemma_ii_pos_aux hsp hb hgrid heq _ x hx hx_pos le_rfl hgap

/-- Lemma 14.8.2023.1 (ii), negative direction (`x < 0`). -/
lemma lemma_14_8_2023_1_ii_neg {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {x : ℝ} (hx : x ∈ G.EX) (hx_neg : x < 0)
    (hgap : ∀ i : Fin G.N, ∑ x' ∈ G.EX with x' ∈ Set.Ioc x (x + 2),
      singlePeriodStrategy G ξ i x' = 0) :
    ∀ x' ∈ G.EX, x' ≤ x → ∀ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x' →
      expectedNoisePrice G S x' = G.v i := by
  have hgap_d : ∀ i : Fin G.N, ∑ y ∈ (dualGame G).EX with y ∈ Set.Ico (-x - 2) (-x),
      singlePeriodStrategy (dualGame G) (dualXi ξ) i y = 0 := fun i ↦ by
    have h0 := hgap i.rev
    rw [Finset.sum_filter, ← Finset.sum_coe_sort, ← (negSubtypeEquiv G.EX).sum_comp] at h0
    rw [Finset.sum_filter, ← Finset.sum_coe_sort]
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans h0
    have hI : (y.1 ∈ Set.Ico (-x - 2) (-x)) ↔ (-y.1 ∈ Set.Ioc x (x + 2)) :=
      ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
       fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    exact ite_congr (propext hI) (fun _ ↦ singlePeriodStrategy_dualXi ξ i y.1) (fun _ ↦ rfl)
  intro x' hx' hx'x i hi
  have hpos := lemma_14_8_2023_1_ii_pos (dualGame_isSinglePeriod hsp) (dualGame_isBounded hb)
    (dualGame_grid hgrid) (dual_isKyleEquilibrium hsp heq) (neg_mem_neg_image hx)
    (neg_pos.2 hx_neg) hgap_d (-x') (neg_mem_neg_image hx') (neg_le_neg hx'x) i.rev
    (by simpa [singlePeriodStrategy_dualXi] using hi)
  change expectedNoisePrice (dualGame G) (dualS S) (-x') = -G.v i.rev.rev at hpos
  rw [expectedNoisePrice_dualS, neg_neg, Fin.rev_rev] at hpos; linarith

/-- Lemma 14.8.2023.1 (iii): delayed monotonicity of rational pricing (`y₁ + 2 ≤ y₂`). -/
lemma lemma_14_8_2023_1_iii {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) {ξ : BehaviourStrategySpace G} {S : PricingSpace G}
    (heq : G.IsKyleEquilibrium ξ S) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ G.EY) (hy₂ : y₂ ∈ G.EY)
    (hp₁ : 0 < singlePeriodMarginalProb G ξ y₁) (hp₂ : 0 < singlePeriodMarginalProb G ξ y₂)
    (hle : y₁ + 2 ≤ y₂) : singlePeriodPrice G S y₁ ≤ singlePeriodPrice G S y₂ := by
  classical
  let A₁ := G.EX.filter (fun x ↦ x ∈ activeOrders G ξ ∧ ∃ z ∈ G.EZ, x + z = y₁)
  have hA₁ : A₁.Nonempty :=
    let ⟨x, hx, z, hz, ha⟩ := (singlePeriodMarginalProb_pos_iff hsp heq.1 y₁).1 hp₁
    ⟨x, Finset.mem_filter.2 ⟨hx.1, hx, z, hz, ha⟩⟩
  let x₁ := A₁.max' hA₁
  have hx₁_mem := Finset.mem_filter.1 (A₁.max'_mem hA₁)
  obtain ⟨_, i₀, hi₀⟩ := hx₁_mem.2.1
  obtain ⟨z₁, hz₁, hadd₁⟩ := hx₁_mem.2.2
  let denom := ∑ i : Fin G.N, G.nu i * singlePeriodStrategy G ξ i x₁
  have hdenom : 0 < denom := by
    linarith [Finset.single_le_sum (fun i _ ↦ mul_nonneg (le_of_lt (G.nu_pos i))
      (singlePeriodStrategy_nonneg heq.1 i x₁)) (Finset.mem_univ i₀), mul_pos (G.nu_pos i₀) hi₀]
  let c := (∑ i : Fin G.N, G.nu i * singlePeriodStrategy G ξ i x₁ * G.v i) / denom
  have hzero : ∑ i : Fin G.N, G.nu i * singlePeriodStrategy G ξ i x₁ * (G.v i - c) = 0 := by
    have h1 : ∑ i : Fin G.N, G.nu i * singlePeriodStrategy G ξ i x₁ * (G.v i - c) =
        (∑ i, G.nu i * singlePeriodStrategy G ξ i x₁ * G.v i) - denom * c := by
      simp [denom, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1]; dsimp [c]; rw [mul_div_cancel₀ _ (ne_of_gt hdenom), sub_self]
  have hv_le_c : ∀ i : Fin G.N, ∀ x ∈ G.EX, x < x₁ → 0 < singlePeriodStrategy G ξ i x →
      G.v i ≤ c := fun i x hx hlt hpos ↦ by
    by_contra hltv
    have hex : ∃ j : Fin G.N, 0 < singlePeriodStrategy G ξ j x₁ ∧ G.v j < G.v i := by
      by_contra hno; push Not at hno
      have hterm : ∀ j, 0 ≤ G.nu j * singlePeriodStrategy G ξ j x₁ * (G.v j - c) := fun j ↦ by
        by_cases hj : 0 < singlePeriodStrategy G ξ j x₁
        · exact mul_nonneg (mul_nonneg (le_of_lt (G.nu_pos j)) (le_of_lt hj))
            (sub_nonneg.2 (le_of_lt (lt_of_lt_of_le (not_le.1 hltv) (hno j hj))))
        · simp [le_antisymm (not_lt.1 hj) (singlePeriodStrategy_nonneg heq.1 j x₁)]
      linarith [Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i₀),
        mul_pos (mul_pos (G.nu_pos i₀) hi₀)
          (sub_pos.2 (lt_of_lt_of_le (not_le.1 hltv) (hno i₀ hi₀)))]
    obtain ⟨j, hjpos, hjv⟩ := hex
    exact absurd (strategy_eq_zero_of_lt hsp heq hx₁_mem.1 hx hjpos hjv hlt) (ne_of_gt hpos)
  have hc_le_v : ∀ i : Fin G.N, ∀ x ∈ G.EX, x₁ < x → 0 < singlePeriodStrategy G ξ i x →
      c ≤ G.v i := fun i x hx hgt hpos ↦ by
    by_contra hltv
    have hex : ∃ j : Fin G.N, 0 < singlePeriodStrategy G ξ j x₁ ∧ G.v i < G.v j := by
      by_contra hno; push Not at hno
      have hterm : ∀ j, 0 ≤ -(G.nu j * singlePeriodStrategy G ξ j x₁ * (G.v j - c)) := fun j ↦ by
        by_cases hj : 0 < singlePeriodStrategy G ξ j x₁
        · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (le_of_lt (G.nu_pos j)) (le_of_lt hj))
            (sub_nonpos.2 (le_of_lt (lt_of_le_of_lt (hno j hj) (not_le.1 hltv)))))
        · simp [le_antisymm (not_lt.1 hj) (singlePeriodStrategy_nonneg heq.1 j x₁)]
      have hle_neg := Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i₀)
      rw [Finset.sum_neg_distrib, hzero, neg_zero] at hle_neg
      linarith [mul_neg_of_pos_of_neg (mul_pos (G.nu_pos i₀) hi₀)
        (sub_neg.2 (lt_of_le_of_lt (hno i₀ hi₀) (not_le.1 hltv)))]
    obtain ⟨j, hjpos, hjv⟩ := hex
    exact absurd (strategy_eq_zero_of_gt hsp heq hx₁_mem.1 hx hjpos hjv hgt) (ne_of_gt hpos)
  have hswap : ∀ y ∈ G.EY, 0 < singlePeriodMarginalProb G ξ y →
      (singlePeriodPrice G S y - c) * singlePeriodMarginalProb G ξ y =
        ∑ x : ↥G.EX, ∑ i : Fin G.N, ∑ z : ↥G.EZ with x.1 + z.1 = y,
          G.nu i * (ξ (nodeOfState G i) x * G.zeta z * (G.v i - c)) := fun y hy hp ↦ by
    rw [singlePeriod_rationalPrice_sub_mul hsp heq.2.2.2 hy hp c]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hmid : ∀ y : ℝ, ∀ x : ↥G.EX, x.1 = x₁ →
      ∑ i : Fin G.N, ∑ z : ↥G.EZ with x.1 + z.1 = y,
        G.nu i * (ξ (nodeOfState G i) x * G.zeta z * (G.v i - c)) = 0 := fun y x hx ↦ by
    have h1 : ∀ i : Fin G.N, (∑ z : ↥G.EZ with x.1 + z.1 = y,
          G.nu i * (ξ (nodeOfState G i) x * G.zeta z * (G.v i - c))) =
        (∑ z : ↥G.EZ with x.1 + z.1 = y, G.zeta z) *
          (G.nu i * singlePeriodStrategy G ξ i x₁ * (G.v i - c)) := fun i ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hs : singlePeriodStrategy G ξ i x₁ = ξ (nodeOfState G i) x := by
        have hx1 : x = ⟨x₁, hx₁_mem.1⟩ := Subtype.ext hx
        rw [hx1, singlePeriodStrategy_apply ξ i hx₁_mem.1]
      rw [hs]; ring
    simp_rw [h1, ← Finset.mul_sum, hzero, mul_zero]
  have hS₁ : singlePeriodPrice G S y₁ ≤ c := by
    have hle0 : (singlePeriodPrice G S y₁ - c) * singlePeriodMarginalProb G ξ y₁ ≤ 0 := by
      rw [hswap y₁ hy₁ hp₁]
      refine Finset.sum_nonpos fun x _ ↦ ?_
      rcases lt_trichotomy x.1 x₁ with hlt | heqx | hgt
      · refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun z _ ↦ ?_
        by_cases hp : 0 < ξ (nodeOfState G i) x
        · have hv := hv_le_c i x.1 x.2 hlt (by rwa [singlePeriodStrategy_apply ξ i x.2])
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (G.nu_pos i))
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hp) (le_of_lt (G.zeta_pos z)))
              (sub_nonpos.2 hv))
        · have h0 := le_antisymm (not_lt.1 hp) ((mem_Xi_iff_forall.1 heq.1 (nodeOfState G i)).1 x)
          simp [h0]
      · exact le_of_eq (hmid y₁ x heqx)
      · refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun z hz ↦ ?_
        by_contra hpos
        have hnz : ξ (nodeOfState G i) x ≠ 0 := fun h ↦ by simp [h] at hpos
        have hxpos := lt_of_le_of_ne ((mem_Xi_iff_forall.1 heq.1 (nodeOfState G i)).1 x) hnz.symm
        have hxmem : x.1 ∈ A₁ := Finset.mem_filter.2 ⟨x.2, ⟨x.2, i,
          by rwa [singlePeriodStrategy_apply ξ i x.2]⟩, z.1, z.2, (Finset.mem_filter.1 hz).2⟩
        exact not_le_of_gt hgt (A₁.le_max' x.1 hxmem)
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_left hle0 hp₁)
  have hS₂ : c ≤ singlePeriodPrice G S y₂ := by
    have hge0 : 0 ≤ (singlePeriodPrice G S y₂ - c) * singlePeriodMarginalProb G ξ y₂ := by
      rw [hswap y₂ hy₂ hp₂]
      refine Finset.sum_nonneg fun x _ ↦ ?_
      rcases lt_trichotomy x.1 x₁ with hlt | heqx | hgt
      · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z hz ↦ ?_
        have hadd₂ := (Finset.mem_filter.1 hz).2
        have hz₁_lo := (hb.mem_Icc_of_mem_EZ hz₁).1
        have hz_hi := (hb.mem_Icc_of_mem_EZ z.2).2
        linarith
      · exact le_of_eq (hmid y₂ x heqx).symm
      · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z _ ↦ ?_
        by_cases hp : 0 < ξ (nodeOfState G i) x
        · have hv := hc_le_v i x.1 x.2 hgt (by rwa [singlePeriodStrategy_apply ξ i x.2])
          exact mul_nonneg (le_of_lt (G.nu_pos i))
            (mul_nonneg (mul_nonneg (le_of_lt hp) (le_of_lt (G.zeta_pos z))) (sub_nonneg.2 hv))
        · have h0 := le_antisymm (not_lt.1 hp) ((mem_Xi_iff_forall.1 heq.1 (nodeOfState G i)).1 x)
          simp [h0]
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left hge0 hp₂)
  exact le_trans hS₁ hS₂

/-- Lemma 14.8.2023.1 (iv), upper boundary (`vMax`). -/
lemma lemma_14_8_2023_1_iv_vMax {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ G.EY) (hy₂ : y₂ ∈ G.EY)
    (hp₁ : 0 < singlePeriodMarginalProb G ξ y₁) (hp₂ : 0 < singlePeriodMarginalProb G ξ y₂)
    (hle : y₁ ≤ y₂) (hmax : singlePeriodPrice G S y₁ = G.vMax) :
    singlePeriodPrice G S y₂ = G.vMax := by
  refine le_antisymm (singlePeriodPrice_mem_Icc heq.2.1 hy₂).2 (not_lt.1 fun hlt ↦ ?_)
  have hex₂ : ∃ j : Fin G.N, ∃ x₂ ∈ G.EX, ∃ z₂ ∈ G.EZ, x₂ + z₂ = y₂ ∧
      0 < singlePeriodStrategy G ξ j x₂ ∧ G.v j < G.vMax := by
    by_contra hno; push Not at hno
    linarith [le_singlePeriodPrice_of_forall_le_v hsp heq.1 heq.2.2.2 hy₂ hp₂ hno]
  obtain ⟨j, x₂, hx₂, z₂, hz₂, hadd₂, hjpos, hjv⟩ := hex₂
  obtain ⟨x₁, ⟨hx₁, i, hipos⟩, z₁, hz₁, hadd₁⟩ :=
    (singlePeriodMarginalProb_pos_iff hsp heq.1 y₁).1 hp₁
  have hvi : G.v i = G.vMax := le_antisymm (G.v_le_vMax i) (not_lt.1 fun hvlt ↦ by
    linarith [singlePeriodPrice_lt_of_exists_lt hsp heq.1 heq.2.2.2 hy₁ hp₁
      (fun k _ _ _ _ _ _ ↦ G.v_le_vMax k) ⟨i, x₁, hx₁, z₁, hz₁, hadd₁, hipos, hvlt⟩])
  by_cases hx₁₂ : x₁ < x₂
  · exact absurd (strategy_eq_zero_of_gt hsp heq hx₁ hx₂ hipos (hvi ▸ hjv) hx₁₂) (ne_of_gt hjpos)
  · obtain ⟨z', hz', hadd'⟩ := hgrid x₁ hx₁ x₂ hx₂ z₁ hz₁
      ⟨by linarith [(hb.mem_Icc_of_mem_EZ hz₂).2], by linarith [(hb.mem_Icc_of_mem_EZ hz₁).1]⟩
    linarith [singlePeriodPrice_lt_of_exists_lt hsp heq.1 heq.2.2.2 hy₁ hp₁
      (fun k _ _ _ _ _ _ ↦ G.v_le_vMax k) ⟨j, x₂, hx₂, z', hz', hadd₁ ▸ hadd', hjpos, hjv⟩]

/-- Lemma 14.8.2023.1 (iv), lower boundary (`vMin`). -/
lemma lemma_14_8_2023_1_iv_vMin {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ G.EY) (hy₂ : y₂ ∈ G.EY)
    (hp₁ : 0 < singlePeriodMarginalProb G ξ y₁) (hp₂ : 0 < singlePeriodMarginalProb G ξ y₂)
    (hle : y₁ ≤ y₂) (hmin : singlePeriodPrice G S y₂ = G.vMin) :
    singlePeriodPrice G S y₁ = G.vMin := by
  have hres := lemma_14_8_2023_1_iv_vMax (dualGame_isSinglePeriod hsp) (dualGame_isBounded hb)
    (dualGame_grid hgrid) (dual_isKyleEquilibrium hsp heq)
    (mem_dualEY_of_mem_EY hy₂) (mem_dualEY_of_mem_EY hy₁)
    (by rwa [dual_marginalProb_eq hsp, neg_neg]) (by rwa [dual_marginalProb_eq hsp, neg_neg])
    (neg_le_neg hle) (by rw [singlePeriodPrice_dualS, neg_neg, hmin, dualGame_vMax])
  rw [singlePeriodPrice_dualS, neg_neg, dualGame_vMax] at hres; linarith

/-- **Lemma 14.8.2023.1**: Structural properties of single-period discrete Kyle equilibria. -/
theorem lemma_14_8_2023_1 {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    ((∀ i j : Fin G.N, ∀ x ∈ G.EX, 0 < singlePeriodStrategy G ξ i x → G.v i < G.v j →
        ∑ x' ∈ G.EX with x ≤ x', singlePeriodStrategy G ξ j x' = 1) ∧
      (∀ i j : Fin G.N, ∀ x ∈ G.EX, 0 < singlePeriodStrategy G ξ i x → G.v j < G.v i →
        ∑ x' ∈ G.EX with x' ≤ x, singlePeriodStrategy G ξ j x' = 1)) ∧
    ((∀ x ∈ G.EX, 0 < x →
        (∀ i : Fin G.N, ∑ x' ∈ G.EX with x' ∈ Set.Ico (x - 2) x,
          singlePeriodStrategy G ξ i x' = 0) →
        ∀ x' ∈ G.EX, x ≤ x' → ∀ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x' →
          expectedNoisePrice G S x' = G.v i) ∧
      (∀ x ∈ G.EX, x < 0 →
        (∀ i : Fin G.N, ∑ x' ∈ G.EX with x' ∈ Set.Ioc x (x + 2),
          singlePeriodStrategy G ξ i x' = 0) →
        ∀ x' ∈ G.EX, x' ≤ x → ∀ i : Fin G.N, 0 < singlePeriodStrategy G ξ i x' →
          expectedNoisePrice G S x' = G.v i)) ∧
    (∀ y₁ ∈ G.EY, ∀ y₂ ∈ G.EY,
      0 < singlePeriodMarginalProb G ξ y₁ → 0 < singlePeriodMarginalProb G ξ y₂ →
      y₁ + 2 ≤ y₂ → singlePeriodPrice G S y₁ ≤ singlePeriodPrice G S y₂) ∧
    ((∀ y₁ ∈ G.EY, ∀ y₂ ∈ G.EY,
        0 < singlePeriodMarginalProb G ξ y₁ → 0 < singlePeriodMarginalProb G ξ y₂ →
        y₁ ≤ y₂ → singlePeriodPrice G S y₁ = G.vMax → singlePeriodPrice G S y₂ = G.vMax) ∧
      (∀ y₁ ∈ G.EY, ∀ y₂ ∈ G.EY,
        0 < singlePeriodMarginalProb G ξ y₁ → 0 < singlePeriodMarginalProb G ξ y₂ →
        y₁ ≤ y₂ → singlePeriodPrice G S y₂ = G.vMin → singlePeriodPrice G S y₁ = G.vMin)) :=
  ⟨⟨fun _ _ _ hx hp hv ↦ lemma_14_8_2023_1_i_pos hsp heq hx hp hv,
    fun _ _ _ hx hp hv ↦ lemma_14_8_2023_1_i_neg hsp heq hx hp hv⟩,
   ⟨fun _ hx hp hgap ↦ lemma_14_8_2023_1_ii_pos hsp hb hgrid heq hx hp hgap,
    fun _ hx hn hgap ↦ lemma_14_8_2023_1_ii_neg hsp hb hgrid heq hx hn hgap⟩,
   fun _ hy₁ _ hy₂ hp₁ hp₂ hle ↦ lemma_14_8_2023_1_iii hsp hb heq hy₁ hy₂ hp₁ hp₂ hle,
   ⟨fun _ hy₁ _ hy₂ hp₁ hp₂ hle hm ↦
      lemma_14_8_2023_1_iv_vMax hsp hb hgrid heq hy₁ hy₂ hp₁ hp₂ hle hm,
    fun _ hy₁ _ hy₂ hp₁ hp₂ hle hm ↦
      lemma_14_8_2023_1_iv_vMin hsp hb hgrid heq hy₁ hy₂ hp₁ hp₂ hle hm⟩⟩

end Lemma_14_8_2023_1

section Theorem_SinglePeriodStructure

/-- **Theorem (`theorem:single_period_structure`), buy-side**: either all positive insider orders
execute at `vMax` for every noise realization, or all active positive orders lie strictly below
`6 + 6 / ζ({1})`. -/
theorem theorem_single_period_structure_buy {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    (∀ x ∈ G.EX, 0 < x → ∀ z ∈ G.EZ, singlePeriodPrice G S (x + z) = G.vMax) ∨
      (∀ x ∈ activeOrders G ξ, 0 < x → x < 6 + 6 / G.zeta ⟨1, hb.one_mem_EZ⟩) := by
  classical
  let A := G.EX.filter (fun x ↦
    0 < x ∧ (∃ i : Fin G.N, G.v i = G.vMax ∧ 0 < singlePeriodStrategy G ξ i x) ∧
      expectedNoisePrice G S x < G.vMax)
  have hopt := (singlePeriod_optimal_iff hsp heq.1 S).1 heq.2.2.1
  by_cases hA : A.Nonempty
  · right
    let x₁ := A.max' hA
    have hx₁_mem := Finset.mem_filter.1 (A.max'_mem hA)
    have hx₁EX : x₁ ∈ G.EX := hx₁_mem.1
    obtain ⟨i₁, hi₁_v, hi₁_pos⟩ := hx₁_mem.2.2.1
    have hactive_le : ∀ x ∈ activeOrders G ξ, 0 < x → x ≤ x₁ := fun x ⟨hxEX, j, hj⟩ hx_pos ↦ by
      by_contra hlt
      rcases eq_or_lt_of_le (G.v_le_vMax j) with hv_eq | hv_lt
      · have hgain := hopt j x hxEX hj x₁ hx₁EX; rw [hv_eq] at hgain
        have hpos₁ := mul_pos hx₁_mem.2.1 (sub_pos.2 hx₁_mem.2.2.2)
        exact not_le_of_gt (lt_of_not_ge hlt) (A.le_max' x
          (Finset.mem_filter.2 ⟨hxEX, hx_pos, ⟨j, hv_eq, hj⟩, by nlinarith⟩))
      · exact absurd (strategy_eq_zero_of_gt hsp heq hx₁EX hxEX hi₁_pos
          (hi₁_v ▸ hv_lt) (lt_of_not_ge hlt)) (ne_of_gt hj)
    have hx₁_ub : x₁ < 6 + 6 / G.zeta ⟨1, hb.one_mem_EZ⟩ := by
      have hζ₁_pos : 0 < G.zeta ⟨1, hb.one_mem_EZ⟩ := G.zeta_pos _
      by_cases hx₁_6 : x₁ < 6
      · linarith [div_pos (by norm_num : (0 : ℝ) < 6) hζ₁_pos]
      · have hx₁_ge6 : 6 ≤ x₁ := le_of_not_gt hx₁_6
        let I₁ := Finset.univ.filter (fun i : Fin G.N ↦ 0 < singlePeriodStrategy G ξ i x₁)
        have hI₁ : I₁.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hi₁_pos⟩⟩
        let i_star := I₁.max' hI₁
        have hi_star := (Finset.mem_filter.1 (I₁.max'_mem hI₁)).2
        let v_star := G.v i_star
        have hv_star_min : ∀ j : Fin G.N, 0 < singlePeriodStrategy G ξ j x₁ → v_star ≤ G.v j :=
          fun j hj ↦ G.v_antitone (I₁.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
        have hE_x₁_le : expectedNoisePrice G S x₁ ≤ v_star := by
          have h0 := hopt i_star x₁ hx₁EX hi_star 0 hb.zero_mem_EX; nlinarith [hx₁_mem.2.1]
        have hex₂ : ∃ x₂ ∈ activeOrders G ξ, x₁ - 6 ≤ x₂ ∧ x₂ < x₁ - 4 := by
          by_contra hno; push Not at hno
          let S_star := G.EX.filter (fun x ↦ x₁ - 4 ≤ x)
          have hS_star : S_star.Nonempty := ⟨x₁, Finset.mem_filter.2 ⟨hx₁EX, by linarith⟩⟩
          let x_star := S_star.min' hS_star
          have hx_star_mem := Finset.mem_filter.1 (S_star.min'_mem hS_star)
          have hgap : ∀ i : Fin G.N, ∑ y ∈ G.EX with y ∈ Set.Ico (x_star - 2) x_star,
              singlePeriodStrategy G ξ i y = 0 := fun i ↦ Finset.sum_eq_zero fun y hy ↦ by
            have hy_mem := Finset.mem_filter.1 hy; by_contra hne
            have hi := lt_of_le_of_ne (singlePeriodStrategy_nonneg heq.1 i y) (Ne.symm hne)
            have hy_lt : y < x₁ - 4 := lt_of_not_ge fun hle ↦
              not_le_of_gt hy_mem.2.2 (S_star.min'_le y (Finset.mem_filter.2 ⟨hy_mem.1, hle⟩))
            exact absurd hy_lt
              (not_lt.2 (hno y ⟨hy_mem.1, i, hi⟩ (by linarith [hy_mem.2.1, hx_star_mem.2])))
          have heq_E := lemma_14_8_2023_1_ii_pos hsp hb hgrid heq hx_star_mem.1
            (by linarith [hx_star_mem.2]) hgap x₁ hx₁EX
            (S_star.min'_le x₁ (Finset.mem_filter.2 ⟨hx₁EX, by linarith⟩)) i₁ hi₁_pos
          linarith [hx₁_mem.2.2.2, hi₁_v]
        obtain ⟨x₂, hx₂_act, hx₂_ge, hx₂_lt⟩ := hex₂
        have hiii : ∀ x' ∈ activeOrders G ξ, ∀ z' ∈ G.EZ, ∀ x'' ∈ activeOrders G ξ, ∀ z'' ∈ G.EZ,
            x' + z' + 2 ≤ x'' + z'' →
            singlePeriodPrice G S (x' + z') ≤ singlePeriodPrice G S (x'' + z'') :=
          fun x' hx' z' hz' x'' hx'' z'' hz'' hle ↦ lemma_14_8_2023_1_iii hsp hb heq
            (Finset.mem_image₂_of_mem hx'.1 hz') (Finset.mem_image₂_of_mem hx''.1 hz'')
            ((singlePeriodMarginalProb_pos_iff hsp heq.1 _).2 ⟨x', hx', z', hz', rfl⟩)
            ((singlePeriodMarginalProb_pos_iff hsp heq.1 _).2 ⟨x'', hx'', z'', hz'', rfl⟩) hle
        have hS_x₂_le : ∀ z ∈ G.EZ,
            singlePeriodPrice G S (x₂ + z) ≤ singlePeriodPrice G S (x₁ + z) :=
          fun z hz ↦ hiii x₂ hx₂_act z hz x₁ ⟨hx₁EX, i₁, hi₁_pos⟩ z hz (by linarith)
        have hS_x₁_ge : ∀ z ∈ G.EZ,
            singlePeriodPrice G S (x₂ + 1) ≤ singlePeriodPrice G S (x₁ + z) :=
          fun z hz ↦ hiii x₂ hx₂_act 1 hb.one_mem_EZ x₁ ⟨hx₁EX, i₁, hi₁_pos⟩ z hz
            (by linarith [(hb.mem_Icc_of_mem_EZ hz).1])
        have hs_lt : singlePeriodPrice G S (x₂ + 1) < v_star := by
          rcases eq_or_lt_of_le (hi₁_v ▸ hv_star_min i₁ hi₁_pos) with hveq | hvlt
          · have hle_E : singlePeriodPrice G S (x₂ + 1) ≤ expectedNoisePrice G S x₁ := by
              have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
                mul_le_mul_of_nonneg_left (hS_x₁_ge z.1 z.2) (le_of_lt (G.zeta_pos z))
              rwa [← Finset.sum_mul, G.zeta_sum, one_mul] at h
            linarith [hx₁_mem.2.2.2]
          · have hex_low : ∃ j : Fin G.N, ∃ x' ∈ G.EX, ∃ z' ∈ G.EZ, ∃ z₁ ∈ G.EZ,
                x' + z' = x₁ + z₁ ∧ 0 < singlePeriodStrategy G ξ j x' ∧ G.v j < v_star := by
              by_contra hno; push Not at hno
              have hlt_all : ∀ z ∈ G.EZ, v_star < singlePeriodPrice G S (x₁ + z) := fun z hz ↦
                lt_singlePeriodPrice_of_exists_lt hsp heq.1 heq.2.2.2
                  (Finset.mem_image₂_of_mem hx₁EX hz) ((singlePeriodMarginalProb_pos_iff hsp
                    heq.1 _).2 ⟨x₁, ⟨hx₁EX, i₁, hi₁_pos⟩, z, hz, rfl⟩)
                  (fun k x' hx' z' hz' hadd hk ↦ hno k x' hx' z' hz' z hz hadd hk)
                  ⟨i₁, x₁, hx₁EX, z, hz, rfl, hi₁_pos, hi₁_v.symm ▸ hvlt⟩
              have hlt_E : v_star < expectedNoisePrice G S x₁ := by
                have h : ∑ z : ↥G.EZ, G.zeta z * v_star <
                    ∑ z : ↥G.EZ, G.zeta z * singlePeriodPrice G S (x₁ + z.1) :=
                  Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left
                      (le_of_lt (hlt_all z.1 z.2)) (le_of_lt (G.zeta_pos z)))
                    ⟨⟨1, hb.one_mem_EZ⟩, Finset.mem_univ _,
                      mul_lt_mul_of_pos_left (hlt_all 1 hb.one_mem_EZ) hζ₁_pos⟩
                rwa [← Finset.sum_mul, G.zeta_sum, one_mul] at h
              linarith
            obtain ⟨j, x', hx', z', hz', z₁, hz₁, _, hj_pos, hj_lt⟩ := hex_low
            have hx'_ge : x₁ - 2 ≤ x' := by
              linarith [(hb.mem_Icc_of_mem_EZ hz₁).1, (hb.mem_Icc_of_mem_EZ hz').2]
            have hS₂_le : singlePeriodPrice G S (x₂ + 1) ≤ G.v j := by
              refine singlePeriodPrice_le_of_forall_v_le hsp heq.1 heq.2.2.2
                (Finset.mem_image₂_of_mem hx₂_act.1 hb.one_mem_EZ)
                ((singlePeriodMarginalProb_pos_iff hsp heq.1 _).2
                  ⟨x₂, hx₂_act, 1, hb.one_mem_EZ, rfl⟩) fun k w hw u hu hadd' hk ↦ ?_
              have hw_lt : w < x' := by linarith [(hb.mem_Icc_of_mem_EZ hu).1]
              exact not_lt.1 fun hkv ↦
                absurd (strategy_eq_zero_of_lt hsp heq hx' hw hj_pos hkv hw_lt) (ne_of_gt hk)
            linarith
        have hS₁_ge : v_star ≤ singlePeriodPrice G S (x₁ + 1) := by
          refine le_singlePeriodPrice_of_forall_le_v hsp heq.1 heq.2.2.2
            (Finset.mem_image₂_of_mem hx₁EX hb.one_mem_EZ) ((singlePeriodMarginalProb_pos_iff hsp
              heq.1 _).2 ⟨x₁, ⟨hx₁EX, i₁, hi₁_pos⟩, 1, hb.one_mem_EZ, rfl⟩)
            fun k w hw u hu hadd hk ↦ ?_
          have hw_ge : x₁ ≤ w := by linarith [(hb.mem_Icc_of_mem_EZ hu).2]
          rcases eq_or_lt_of_le hw_ge with rfl | hltw
          · exact hv_star_min k hk
          · exact not_lt.1 fun hkv ↦
              absurd (strategy_eq_zero_of_gt hsp heq hx₁EX hw hi_star hkv hltw) (ne_of_gt hk)
        let s := singlePeriodPrice G S (x₂ + 1)
        have hs_lt_E : s < expectedNoisePrice G S x₁ := by
          have h1 := Finset.single_le_sum (fun z _ ↦ mul_nonneg (le_of_lt (G.zeta_pos z))
            (sub_nonneg.2 (hS_x₁_ge z.1 z.2))) (Finset.mem_univ ⟨1, hb.one_mem_EZ⟩)
          have hsum_eq : ∑ z : ↥G.EZ, G.zeta z * (singlePeriodPrice G S (x₁ + z.1) - s) =
              expectedNoisePrice G S x₁ - s := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [G.zeta_sum, one_mul, expectedNoisePrice_def]
          linarith [mul_pos hζ₁_pos (by linarith : 0 < singlePeriodPrice G S (x₁ + 1) - s)]
        by_cases hx₂_pos : x₂ ≤ 0
        · linarith [div_pos (by norm_num : (0 : ℝ) < 6) hζ₁_pos]
        · have hx₂_gt0 : 0 < x₂ := lt_of_not_ge hx₂_pos
          have hΔ := sub_nonneg.2 (hopt i_star x₁ hx₁EX hi_star x₂ hx₂_act.1)
          have hE_diff : expectedNoisePrice G S x₂ - expectedNoisePrice G S x₁ ≤
              G.zeta ⟨1, hb.one_mem_EZ⟩ * (s - v_star) := by
            have hsub : expectedNoisePrice G S x₂ - expectedNoisePrice G S x₁ =
                ∑ z : ↥G.EZ, G.zeta z *
                  (singlePeriodPrice G S (x₂ + z.1) - singlePeriodPrice G S (x₁ + z.1)) := by
              simp [expectedNoisePrice_def, ← Finset.sum_sub_distrib, ← mul_sub]
            rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨1, hb.one_mem_EZ⟩)]
            have hnonpos : ∑ z ∈ Finset.univ.erase ⟨1, hb.one_mem_EZ⟩, G.zeta z *
                (singlePeriodPrice G S (x₂ + z.1) - singlePeriodPrice G S (x₁ + z.1)) ≤ 0 :=
              Finset.sum_nonpos fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos
                (le_of_lt (G.zeta_pos z)) (sub_nonpos.2 (hS_x₂_le z.1 z.2))
            have h1_le := mul_le_mul_of_nonneg_left (by linarith :
              singlePeriodPrice G S (x₂ + 1) - singlePeriodPrice G S (x₁ + 1) ≤ s - v_star)
              (le_of_lt hζ₁_pos)
            linarith
          have hstrict1 := mul_lt_mul_of_pos_left (by linarith :
            v_star - expectedNoisePrice G S x₁ < v_star - s) (by linarith : 0 < x₁ - x₂)
          have hle2 := mul_le_mul_of_nonneg_right (by linarith : x₁ - x₂ ≤ 6)
            (sub_nonneg.2 (le_of_lt hs_lt))
          have hprod_pos : 0 < (v_star - s) * (6 - x₂ * G.zeta ⟨1, hb.one_mem_EZ⟩) := by
            have hmul := mul_le_mul_of_nonneg_left hE_diff (le_of_lt hx₂_gt0)
            linarith [show x₁ * (v_star - expectedNoisePrice G S x₁) -
              x₂ * (v_star - expectedNoisePrice G S x₂) =
              (x₁ - x₂) * (v_star - expectedNoisePrice G S x₁) +
                x₂ * (expectedNoisePrice G S x₂ - expectedNoisePrice G S x₁) by ring,
              show (v_star - s) * (6 - x₂ * G.zeta ⟨1, hb.one_mem_EZ⟩) =
              6 * (v_star - s) + x₂ * (G.zeta ⟨1, hb.one_mem_EZ⟩ * (s - v_star)) by ring]
          have hx₂_lt_div : x₂ < 6 / G.zeta ⟨1, hb.one_mem_EZ⟩ := (lt_div_iff₀ hζ₁_pos).2 (by
            linarith [pos_of_mul_pos_right hprod_pos (sub_nonneg.2 (le_of_lt hs_lt))])
          linarith
    exact fun x hx hx_pos ↦ lt_of_le_of_lt (hactive_le x hx hx_pos) hx₁_ub
  · left
    have hE_all : ∀ x ∈ G.EX, 0 < x → expectedNoisePrice G S x = G.vMax := fun x hx hx_pos ↦ by
      by_cases hex_i : ∃ i : Fin G.N, G.v i = G.vMax ∧ 0 < singlePeriodStrategy G ξ i x
      · obtain ⟨i, hi_v, hi_pos⟩ := hex_i
        exact le_antisymm (expectedNoisePrice_mem_Icc heq.2.1 hx).2
          (not_lt.1 fun hlt ↦ hA ⟨x, Finset.mem_filter.2 ⟨hx, hx_pos, ⟨i, hi_v, hi_pos⟩, hlt⟩⟩)
      · obtain ⟨x₀, hx₀EX, hx₀_pos⟩ := exists_pos_of_sum_pos_aux
          (by linarith [sum_singlePeriodStrategy_eq_one heq.1 ⟨0, G.N_pos⟩] :
            (0 : ℝ) < ∑ y ∈ G.EX, singlePeriodStrategy G ξ ⟨0, G.N_pos⟩ y)
        have hgain0 : x₀ * (G.vMax - expectedNoisePrice G S x₀) ≤ 0 := by
          rcases le_or_gt x₀ 0 with hx₀_le | hx₀_gt
          · exact mul_nonpos_of_nonpos_of_nonneg hx₀_le
              (sub_nonneg.2 (expectedNoisePrice_mem_Icc heq.2.1 hx₀EX).2)
          · have hEx₀ : expectedNoisePrice G S x₀ = G.vMax := le_antisymm
              (expectedNoisePrice_mem_Icc heq.2.1 hx₀EX).2 (not_lt.1 fun hlt ↦
                hA ⟨x₀, Finset.mem_filter.2
                  ⟨hx₀EX, hx₀_gt, ⟨⟨0, G.N_pos⟩, G.vMax_def.symm, hx₀_pos⟩, hlt⟩⟩)
            rw [hEx₀, sub_self, mul_zero]
        have hopt0 := hopt ⟨0, G.N_pos⟩ x₀ hx₀EX hx₀_pos x hx; rw [← vMax_def] at hopt0
        exact le_antisymm (expectedNoisePrice_mem_Icc heq.2.1 hx).2
          (sub_nonpos.1 (nonpos_of_mul_nonpos_right (le_trans hopt0 hgain0) hx_pos))
    intro x hx hx_pos z hz
    refine le_antisymm (singlePeriodPrice_mem_Icc heq.2.1 (Finset.mem_image₂_of_mem hx hz)).2
      (not_lt.1 fun hlt ↦ ?_)
    have hle_w := Finset.single_le_sum (fun w _ ↦ mul_nonneg (le_of_lt (G.zeta_pos w))
      (sub_nonneg.2 (singlePeriodPrice_mem_Icc heq.2.1 (Finset.mem_image₂_of_mem hx w.2)).2))
      (Finset.mem_univ ⟨z, hz⟩)
    have hzero : ∑ w : ↥G.EZ, G.zeta w * (G.vMax - singlePeriodPrice G S (x + w.1)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [G.zeta_sum, one_mul, ← expectedNoisePrice_def, hE_all x hx hx_pos, sub_self]
    linarith [mul_pos (G.zeta_pos ⟨z, hz⟩) (sub_pos.2 hlt)]

/-- **Theorem (`theorem:single_period_structure`), sell-side**: either all negative insider orders
execute at `vMin` for every noise realization, or all active negative orders lie strictly above
`-(6 + 6 / ζ({-1}))`. -/
theorem theorem_single_period_structure_sell {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    (∀ x ∈ G.EX, x < 0 → ∀ z ∈ G.EZ, singlePeriodPrice G S (x + z) = G.vMin) ∨
      (∀ x ∈ activeOrders G ξ, x < 0 → -(6 + 6 / G.zeta ⟨-1, hb.neg_one_mem_EZ⟩) < x) := by
  rcases theorem_single_period_structure_buy (dualGame_isSinglePeriod hsp) (dualGame_isBounded hb)
      (dualGame_grid hgrid) (dual_isKyleEquilibrium hsp heq) with hleft | hright
  · left; intro x hx hx_neg z hz
    have h := hleft (-x) (neg_mem_neg_image hx) (neg_pos.2 hx_neg) (-z) (neg_mem_neg_image hz)
    rw [show (-x) + (-z) = -(x + z) by ring, singlePeriodPrice_dualS, neg_neg, dualGame_vMax] at h
    linarith
  · right; intro x ⟨hxEX, i, hi⟩ hx_neg
    have h := hright (-x)
      ⟨neg_mem_neg_image hxEX, i.rev, by simpa [singlePeriodStrategy_dualXi] using hi⟩
      (neg_pos.2 hx_neg)
    have hζ : (dualGame G).zeta ⟨1, (dualGame_isBounded hb).one_mem_EZ⟩ =
        G.zeta ⟨-1, hb.neg_one_mem_EZ⟩ := rfl
    rw [hζ] at h; linarith

/-- **Theorem (`theorem:single_period_structure`)**: structural dichotomy for both buy and sell
orders in single-period discrete Kyle games under `SinglePeriodGridAssump`. -/
theorem theorem_single_period_structure {G : DiscreteKyleGame} (hsp : IsSinglePeriodKyleGame G)
    (hb : IsSinglePeriodBoundedSetup G) (hgrid : SinglePeriodGridAssump G)
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} (heq : G.IsKyleEquilibrium ξ S) :
    ((∀ x ∈ G.EX, 0 < x → ∀ z ∈ G.EZ, singlePeriodPrice G S (x + z) = G.vMax) ∨
        (∀ x ∈ activeOrders G ξ, 0 < x → x < 6 + 6 / G.zeta ⟨1, hb.one_mem_EZ⟩)) ∧
      ((∀ x ∈ G.EX, x < 0 → ∀ z ∈ G.EZ, singlePeriodPrice G S (x + z) = G.vMin) ∨
        (∀ x ∈ activeOrders G ξ, x < 0 → -(6 + 6 / G.zeta ⟨-1, hb.neg_one_mem_EZ⟩) < x)) :=
  ⟨theorem_single_period_structure_buy hsp hb hgrid heq,
   theorem_single_period_structure_sell hsp hb hgrid heq⟩

end Theorem_SinglePeriodStructure

end Papers.arxiv_2312_00904
