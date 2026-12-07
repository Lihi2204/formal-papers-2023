module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Kakutani
public import Papers.arxiv_2312_00904.DiscreteDefs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed Strategies, Kuhn's Theorem, and Best-Reply Characterisation (`F^m`)

This file formalizes Remark `25.6.2024.3` and Equation `27.6.2024.1` (Section 2.4) of Kühn and
Lorenz, *Insider trading in discrete time Kyle games* (`arXiv:2312.00904v2`):

- Mixed strategies `MixedStrategySet` (`Ξ^m`), pure-to-behaviour embeddings `pureToBehaviour`,
  mixed realisation probabilities `mixedRealisationProb`, mixed expected utility
  `mixedExpectedUtility`, rational pricing assuming a mixed strategy `IsRationalPricingMixed`,
  and the mixed best-reply/rational-pricing correspondence `mixedBestReplyCorr` (`F^m`).
- Conversion from behaviour strategies to mixed strategies (`behaviourToMixedStrategy`) and
  realisation equivalence `realisationProb_behaviourToMixedStrategy`.
- Kuhn's theorem for the Kyle game tree (`mixedToBehaviourStrategy` and
  `exists_behaviourStrategy_realisationEquiv`): every mixed strategy admits a realisation
  equivalent behaviour strategy.
- Exact equivalence between Kyle equilibria and fixed points of `F^m`
  (`kyleEquilibrium_iff_fixedPoint_mixedBestReply`).

## Source correspondence

- `\label{25.6.2024.3}`, `\label{27.6.2024.1}`: `PureBehaviourStrategy`, `MixedStrategySet`,
  `mixedRealisationProb`, `mixedExpectedUtility`, `IsRationalPricingMixed`, `mixedBestReplyCorr`,
  `behaviourToMixedStrategy`, `realisationProb_behaviourToMixedStrategy`,
  `exists_behaviourStrategy_realisationEquiv`, `isKyleEquilibrium_of_fixedPoint_mixedBestReply`,
  `fixedPoint_mixedBestReply_of_isKyleEquilibrium`, `kyleEquilibrium_iff_fixedPoint_mixedBestReply`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2312_00904

namespace DiscreteKyleGame

section NodeIncidence

lemma txNodeAt_eq_iff {G : DiscreteKyleGame} {ω : Omega G} {s : Fin G.T} {τ : TXNode G} :
    ω.txNodeAt s = τ ↔ s = τ.t ∧ ω.AfterTX τ := by
  constructor
  · intro h
    have ht : s = τ.t := by simpa only [Omega.txNodeAt_t] using congrArg TXNode.t h
    rcases τ with ⟨t, hist, chain⟩
    dsimp only at ht
    subst ht
    rw [Omega.txNodeAt_eq] at h
    simp only [TXNode.mk.injEq, heq_eq_eq, true_and] at h
    refine ⟨rfl, (Omega.afterTX_iff ω ⟨s, hist, chain⟩).2 ⟨fun k ↦ congrFun h.1 k, fun k ↦ ?_⟩⟩
    simpa only [InfoChain.take_cell] using
      congrArg (fun c : InfoChain G (s.1 + 1) ↦ c.cell k) h.2
  · rintro ⟨rfl, ha⟩
    rcases (Omega.afterTX_iff ω τ).1 ha with ⟨hh, hc⟩
    rw [Omega.txNodeAt_eq]
    rcases τ with ⟨t, hist, chain⟩
    dsimp only at hh hc ⊢
    congr 1
    · funext k; exact hh k
    · exact InfoChain.ext (funext fun k ↦ by simp only [InfoChain.take_cell]; exact hc k)

lemma txNodeAt_inj {G : DiscreteKyleGame} (ω : Omega G) : Function.Injective ω.txNodeAt := by
  intro s₁ s₂ h
  simpa only [Omega.txNodeAt_t] using congrArg TXNode.t h

end NodeIncidence

section MixedStrategies

variable (G : DiscreteKyleGame)

/-- Pure behaviour strategies assigning one action in `E_X` to each insider node `τ ∈ 𝕋_X`. -/
abbrev PureBehaviourStrategy : Type := TXNode G → ↥G.EX

/-- Ambient vector space `ℝ^{E_X^{𝕋_X}}` for mixed strategies. -/
abbrev MixedStrategySpace : Type := PureBehaviourStrategy G → ℝ

/-- Set of mixed strategies `Ξ^m = Δ(E_X^{𝕋_X})` (Remark `25.6.2024.3`). -/
def MixedStrategySet : Set (MixedStrategySpace G) :=
  probSimplex (PureBehaviourStrategy G)

lemma mem_mixedStrategySet_iff {G : DiscreteKyleGame} {m : MixedStrategySpace G} :
    m ∈ G.MixedStrategySet ↔ m ∈ probSimplex (PureBehaviourStrategy G) := by rfl

/-- Embed a pure behaviour strategy `σ` into `BehaviourStrategySpace G` via Dirac measures. -/
def pureToBehaviour (σ : PureBehaviourStrategy G) : BehaviourStrategySpace G :=
  fun τ ↦ diracSimplex (σ τ)

@[simp]
lemma pureToBehaviour_apply (σ : PureBehaviourStrategy G) (τ : TXNode G) (x : ↥G.EX) :
    G.pureToBehaviour σ τ x = if x = σ τ then 1 else 0 := by
  change diracSimplex (σ τ) x = _
  rw [diracSimplex_apply]

lemma pureToBehaviour_mem_Xi (σ : PureBehaviourStrategy G) : G.pureToBehaviour σ ∈ Xi G :=
  mem_Xi_iff.2 fun τ ↦ diracSimplex_mem_probSimplex (σ τ)

/-- Realisation probability `p^m(ω)` induced by a mixed strategy `m`. -/
def mixedRealisationProb (m : MixedStrategySpace G) (ω : Omega G) : ℝ :=
  ∑ σ : PureBehaviourStrategy G, m σ * G.realisationProb (G.pureToBehaviour σ) ω

lemma mixedRealisationProb_def (m : MixedStrategySpace G) (ω : Omega G) :
    G.mixedRealisationProb m ω =
      ∑ σ : PureBehaviourStrategy G, m σ * G.realisationProb (G.pureToBehaviour σ) ω := by rfl

/-- Expected utility `u(m, S)` of a mixed strategy `m` given pricing system `S`. -/
def mixedExpectedUtility (m : MixedStrategySpace G) (S : PricingSpace G) : ℝ :=
  ∑ ω : Omega G, G.mixedRealisationProb m ω * G.payoff S ω

lemma mixedExpectedUtility_def (m : MixedStrategySpace G) (S : PricingSpace G) :
    G.mixedExpectedUtility m S =
      ∑ ω : Omega G, G.mixedRealisationProb m ω * G.payoff S ω := by rfl

/-- Joint order-flow probability `p_Y^m(i, y₁, ..., y_{t+1})` assuming mixed strategy `m`. -/
def mixedOrderFlowJointProb (m : MixedStrategySpace G) (t : Fin G.T) (i : Fin G.N)
    (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  ∑ ω : Omega G with ω.state = i ∧ ω.orderFlowPrefix t = y, G.mixedRealisationProb m ω

lemma mixedOrderFlowJointProb_def (m : MixedStrategySpace G) (t : Fin G.T) (i : Fin G.N)
    (y : Fin (t.1 + 1) → ↥G.EY) :
    G.mixedOrderFlowJointProb m t i y =
      ∑ ω : Omega G with ω.state = i ∧ ω.orderFlowPrefix t = y,
        G.mixedRealisationProb m ω := by rfl

/-- Marginal order-flow probability `p_Y^m(y₁, ..., y_{t+1})` assuming mixed strategy `m`. -/
def mixedOrderFlowMarginalProb (m : MixedStrategySpace G) (t : Fin G.T)
    (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  ∑ i : Fin G.N, G.mixedOrderFlowJointProb m t i y

lemma mixedOrderFlowMarginalProb_def (m : MixedStrategySpace G) (t : Fin G.T)
    (y : Fin (t.1 + 1) → ↥G.EY) :
    G.mixedOrderFlowMarginalProb m t y = ∑ i : Fin G.N, G.mixedOrderFlowJointProb m t i y := by
  rfl

/-- Conditional probability `p_Y^m(i ∣ y₁, ..., y_{t+1})` assuming mixed strategy `m`. -/
def mixedCondBeliefProb (m : MixedStrategySpace G) (t : Fin G.T) (i : Fin G.N)
    (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  G.mixedOrderFlowJointProb m t i y / G.mixedOrderFlowMarginalProb m t y

lemma mixedCondBeliefProb_def (m : MixedStrategySpace G) (t : Fin G.T) (i : Fin G.N)
    (y : Fin (t.1 + 1) → ↥G.EY) :
    G.mixedCondBeliefProb m t i y =
      G.mixedOrderFlowJointProb m t i y / G.mixedOrderFlowMarginalProb m t y := by rfl

/-- Rational pricing `S ∈ 𝒮` assuming mixed strategy `m` (Remark `25.6.2024.3`). -/
def IsRationalPricingMixed (m : MixedStrategySpace G) (S : PricingSpace G) : Prop :=
  S ∈ PricingSet G ∧
    ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
      0 < G.mixedOrderFlowMarginalProb m t y →
      S t y = ∑ i : Fin G.N, G.mixedCondBeliefProb m t i y * G.v i

lemma isRationalPricingMixed_iff {G : DiscreteKyleGame} {m : MixedStrategySpace G}
    {S : PricingSpace G} :
    G.IsRationalPricingMixed m S ↔
      S ∈ PricingSet G ∧
        ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
          0 < G.mixedOrderFlowMarginalProb m t y →
          S t y = ∑ i : Fin G.N, G.mixedCondBeliefProb m t i y * G.v i := by rfl

/-- Mixed-strategy best-reply and rational-pricing self-correspondence `F^m`
(Equation `27.6.2024.1`). -/
def mixedBestReplyCorr :
    MixedStrategySpace G × PricingSpace G → Set (MixedStrategySpace G × PricingSpace G) :=
  fun p ↦
    GameTheory.argmaxOn G.MixedStrategySet (fun S m' ↦ G.mixedExpectedUtility m' S) p.2 ×ˢ
      { S' ∈ PricingSet G | G.IsRationalPricingMixed p.1 S' }

lemma mem_mixedBestReplyCorr_iff {G : DiscreteKyleGame}
    {p p' : MixedStrategySpace G × PricingSpace G} :
    p' ∈ G.mixedBestReplyCorr p ↔
      (p'.1 ∈ G.MixedStrategySet ∧
        ∀ m' ∈ G.MixedStrategySet,
          G.mixedExpectedUtility m' p.2 ≤ G.mixedExpectedUtility p'.1 p.2) ∧
      p'.2 ∈ PricingSet G ∧ G.IsRationalPricingMixed p.1 p'.2 := by
  simp [mixedBestReplyCorr]

/-- Mixed strategy induced by a behaviour strategy `ξ` via the product distribution
`σ ↦ ∏ τ, ξ τ (σ τ)` (González-Díaz et al. Definition 3.2.3). -/
def behaviourToMixedStrategy (ξ : BehaviourStrategySpace G) : MixedStrategySpace G :=
  fun σ ↦ ∏ τ : TXNode G, ξ τ (σ τ)

lemma behaviourToMixedStrategy_apply (ξ : BehaviourStrategySpace G)
    (σ : PureBehaviourStrategy G) :
    G.behaviourToMixedStrategy ξ σ = ∏ τ : TXNode G, ξ τ (σ τ) := by rfl

lemma behaviourToMixedStrategy_mem_mixedStrategySet {G : DiscreteKyleGame}
    {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G) :
    G.behaviourToMixedStrategy ξ ∈ G.MixedStrategySet := by
  refine mem_mixedStrategySet_iff.2 (mem_probSimplex_iff.2 ⟨fun σ ↦ ?_, ?_⟩)
  · exact Finset.prod_nonneg fun τ _ ↦ ((mem_Xi_iff_forall.1 hξ) τ).1 (σ τ)
  · simp_rw [behaviourToMixedStrategy_apply]
    rw [← Fintype.prod_sum (fun τ x ↦ ξ τ x)]
    exact Finset.prod_eq_one fun τ _ ↦ ((mem_Xi_iff_forall.1 hξ) τ).2

/-- Realisation equivalence of `behaviourToMixedStrategy ξ` with `ξ ∈ Ξ`. -/
theorem realisationProb_behaviourToMixedStrategy {G : DiscreteKyleGame}
    {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G) (ω : Omega G) :
    G.mixedRealisationProb (G.behaviourToMixedStrategy ξ) ω = G.realisationProb ξ ω := by
  classical
  let w : TXNode G → ↥G.EX → ℝ := fun τ x ↦
    if ω.AfterTX τ then (if x = (ω.hist τ.t).1 then ξ τ x else 0) else ξ τ x
  have hterm : ∀ σ : PureBehaviourStrategy G,
      (∏ τ : TXNode G, ξ τ (σ τ)) *
          ∏ s : Fin G.T, (if (ω.hist s).1 = σ (ω.txNodeAt s) then (1 : ℝ) else 0) =
        ∏ τ : TXNode G, w τ (σ τ) := by
    intro σ
    have hw_mul : ∀ τ : TXNode G,
        w τ (σ τ) = ξ τ (σ τ) *
          (if ω.AfterTX τ then (if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0) else (1 : ℝ)) := by
      intro τ
      dsimp [w]
      split_ifs <;> ring
    simp_rw [hw_mul, Finset.prod_mul_distrib]
    have hfilt1 : (∏ τ : TXNode G,
        if ω.AfterTX τ then (if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0) else (1 : ℝ)) =
        ∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ),
          if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : TXNode G ↦ ω.AfterTX τ)]
      have h1 : (∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ),
          if ω.AfterTX τ then (if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0) else (1 : ℝ)) =
          ∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ),
            if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0 :=
        Finset.prod_congr rfl fun τ hτ ↦ by simp [(Finset.mem_filter.1 hτ).2]
      have h2 : (∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ¬ ω.AfterTX τ),
          if ω.AfterTX τ then (if σ τ = (ω.hist τ.t).1 then (1 : ℝ) else 0) else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun τ hτ ↦ by simp [(Finset.mem_filter.1 hτ).2]
      rw [h1, h2, mul_one]
    rw [hfilt1]
    refine congrArg ((∏ τ : TXNode G, ξ τ (σ τ)) * ·)
      (Finset.prod_bij (fun s _ ↦ ω.txNodeAt s)
        (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (txNodeAt_eq_iff.1 rfl).2⟩)
        (fun _ _ _ _ h ↦ txNodeAt_inj ω h) ?_ ?_)
    · intro τ hτ
      exact ⟨τ.t, Finset.mem_univ _, txNodeAt_eq_iff.2 ⟨rfl, (Finset.mem_filter.1 hτ).2⟩⟩
    · intro s _
      have hhist : (ω.hist (ω.txNodeAt s).t).1 = (ω.hist s).1 := by
        rw [Omega.txNodeAt_t]
      rw [hhist]
      simp only [eq_comm]
  have hsum_w : ∑ σ : PureBehaviourStrategy G, ∏ τ : TXNode G, w τ (σ τ) =
      ∏ s : Fin G.T, ξ (ω.txNodeAt s) (ω.hist s).1 := by
    rw [← Fintype.prod_sum w]
    have hrow : ∀ τ : TXNode G,
        ∑ x : ↥G.EX, w τ x = if ω.AfterTX τ then ξ τ (ω.hist τ.t).1 else 1 := by
      intro τ
      by_cases hτ : ω.AfterTX τ
      · simp [w, hτ]
      · simp only [w, hτ, ↓reduceIte]
        exact ((mem_Xi_iff_forall.1 hξ) τ).2
    have hfilt2 : (∏ τ : TXNode G, if ω.AfterTX τ then ξ τ (ω.hist τ.t).1 else (1 : ℝ)) =
        ∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ), ξ τ (ω.hist τ.t).1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : TXNode G ↦ ω.AfterTX τ)]
      have h1 : (∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ),
          if ω.AfterTX τ then ξ τ (ω.hist τ.t).1 else (1 : ℝ)) =
          ∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ω.AfterTX τ), ξ τ (ω.hist τ.t).1 :=
        Finset.prod_congr rfl fun τ hτ ↦ by simp [(Finset.mem_filter.1 hτ).2]
      have h2 : (∏ τ ∈ Finset.univ.filter (fun τ : TXNode G ↦ ¬ ω.AfterTX τ),
          if ω.AfterTX τ then ξ τ (ω.hist τ.t).1 else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun τ hτ ↦ by simp [(Finset.mem_filter.1 hτ).2]
      rw [h1, h2, mul_one]
    simp_rw [hrow]
    rw [hfilt2]
    refine (Finset.prod_bij (fun s _ ↦ ω.txNodeAt s)
      (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (txNodeAt_eq_iff.1 rfl).2⟩)
      (fun _ _ _ _ h ↦ txNodeAt_inj ω h) ?_ ?_).symm
    · intro τ hτ
      exact ⟨τ.t, Finset.mem_univ _, txNodeAt_eq_iff.2 ⟨rfl, (Finset.mem_filter.1 hτ).2⟩⟩
    · intro s _
      have hhist : (ω.hist (ω.txNodeAt s).t).1 = (ω.hist s).1 := by
        rw [Omega.txNodeAt_t]
      rw [hhist]
  rw [mixedRealisationProb_def, realisationProb_def]
  have hpure : ∀ σ : PureBehaviourStrategy G,
      G.realisationProb (G.pureToBehaviour σ) ω =
        (G.nu ω.state * ∏ s : Fin G.T, G.zeta (ω.hist s).2) *
          ∏ s : Fin G.T, (if (ω.hist s).1 = σ (ω.txNodeAt s) then (1 : ℝ) else 0) := by
    intro σ
    rw [realisationProb_def]
    simp_rw [pureToBehaviour_apply]
    rw [Finset.prod_mul_distrib]
    ring
  calc
    ∑ σ : PureBehaviourStrategy G,
        G.behaviourToMixedStrategy ξ σ * G.realisationProb (G.pureToBehaviour σ) ω
      = ∑ σ : PureBehaviourStrategy G,
          (G.nu ω.state * ∏ s : Fin G.T, G.zeta (ω.hist s).2) * ∏ τ : TXNode G, w τ (σ τ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [behaviourToMixedStrategy_apply, hpure, ← hterm]
        ring
    _ = (G.nu ω.state * ∏ s : Fin G.T, G.zeta (ω.hist s).2) *
          ∑ σ : PureBehaviourStrategy G, ∏ τ : TXNode G, w τ (σ τ) := by
        rw [← Finset.mul_sum]
    _ = G.nu ω.state * ∏ s : Fin G.T, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
        rw [hsum_w, Finset.prod_mul_distrib]
        ring

/-- Earlier insider node along the history of `τ : TXNode G` at round `s < τ.t`. -/
def TXNode.prefixAt {G : DiscreteKyleGame} (τ : TXNode G) (s : Fin τ.t.1) : TXNode G where
  t := ⟨s.1, lt_trans s.2 τ.t.2⟩
  hist k := τ.hist ⟨k.1, lt_trans k.2 s.2⟩
  chain := τ.chain.take (Nat.succ_le_of_lt (Nat.lt_succ_of_lt s.2))

/-- Total mass under `m` of pure strategies compatible with reaching insider node `τ`. -/
def reachProb (m : MixedStrategySpace G) (τ : TXNode G) : ℝ :=
  ∑ σ : PureBehaviourStrategy G with (∀ s : Fin τ.t.1, σ (τ.prefixAt s) = (τ.hist s).1), m σ

/-- Behaviour strategy constructed from a mixed strategy `m` via conditional probabilities
at each insider node `τ` (Kuhn's theorem). -/
def mixedToBehaviourStrategy (m : MixedStrategySpace G) : BehaviourStrategySpace G :=
  fun τ x ↦
    if 0 < G.reachProb m τ then
      (∑ σ : PureBehaviourStrategy G with
          (∀ s : Fin τ.t.1, σ (τ.prefixAt s) = (τ.hist s).1) ∧ σ τ = x, m σ) /
        G.reachProb m τ
    else diracSimplex (Classical.arbitrary ↥G.EX) x

lemma mixedToBehaviourStrategy_mem_Xi {G : DiscreteKyleGame} {m : MixedStrategySpace G}
    (hm : m ∈ G.MixedStrategySet) : G.mixedToBehaviourStrategy m ∈ Xi G := by
  classical
  have hm0 : ∀ σ, 0 ≤ m σ := (mem_probSimplex_iff.1 (mem_mixedStrategySet_iff.1 hm)).1
  refine mem_Xi_iff.2 fun τ ↦ ?_
  by_cases hpos : 0 < G.reachProb m τ
  · refine mem_probSimplex_iff.2 ⟨fun x ↦ ?_, ?_⟩
    · simp only [mixedToBehaviourStrategy, hpos, ↓reduceIte]
      exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ hm0 σ) hpos.le
    · simp only [mixedToBehaviourStrategy, hpos, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, div_eq_one_iff_eq hpos.ne']
      let S : Finset (PureBehaviourStrategy G) :=
        Finset.univ.filter fun σ ↦ ∀ s : Fin τ.t.1, σ (τ.prefixAt s) = (τ.hist s).1
      have hfib : ∑ x : ↥G.EX, ∑ σ ∈ S.filter (fun σ ↦ σ τ = x), m σ = ∑ σ ∈ S, m σ := by
        simpa using Finset.sum_fiberwise_of_maps_to
          (s := S) (t := (Finset.univ : Finset ↥G.EX)) (g := fun σ ↦ σ τ)
          (fun _ _ ↦ Finset.mem_univ _) m
      have hfilt : ∀ x : ↥G.EX,
          (Finset.univ.filter fun σ : PureBehaviourStrategy G ↦
            (∀ s : Fin τ.t.1, σ (τ.prefixAt s) = (τ.hist s).1) ∧ σ τ = x) =
            S.filter (fun σ ↦ σ τ = x) := by
        intro x; ext σ; simp [S]
      simpa only [hfilt, reachProb, S] using hfib
  · refine mem_probSimplex_iff.2 ⟨fun x ↦ ?_, ?_⟩
    · simp only [mixedToBehaviourStrategy, hpos, ↓reduceIte]
      exact (mem_probSimplex_iff.1 (diracSimplex_mem_probSimplex (Classical.arbitrary ↥G.EX))).1 x
    · simp only [mixedToBehaviourStrategy, hpos, ↓reduceIte]
      exact (mem_probSimplex_iff.1 (diracSimplex_mem_probSimplex (Classical.arbitrary ↥G.EX))).2

/-- **Kuhn's theorem for finite Kyle games** (Remark `25.6.2024.3`): every mixed strategy
`m ∈ Ξ^m` admits a realisation equivalent behaviour strategy `ξ ∈ Ξ`. -/
theorem exists_behaviourStrategy_realisationEquiv {G : DiscreteKyleGame}
    {m : MixedStrategySpace G} (hm : m ∈ G.MixedStrategySet) :
    ∃ ξ ∈ Xi G, ∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω := by
  classical
  refine ⟨G.mixedToBehaviourStrategy m, mixedToBehaviourStrategy_mem_Xi hm, fun ω ↦ ?_⟩
  have hm_nonneg : ∀ σ, 0 ≤ m σ := (mem_probSimplex_iff.1 (mem_mixedStrategySet_iff.1 hm)).1
  have hm_sum : ∑ σ : PureBehaviourStrategy G, m σ = 1 :=
    (mem_probSimplex_iff.1 (mem_mixedStrategySet_iff.1 hm)).2
  let prefixProb : ℕ → ℝ := fun k ↦
    ∑ σ : PureBehaviourStrategy G with (∀ s : Fin G.T, s.1 < k → σ (ω.txNodeAt s) = (ω.hist s).1),
      m σ
  have hpref0 : prefixProb 0 = 1 := by
    simpa [prefixProb] using hm_sum
  have hcompat_iff : ∀ (k : ℕ) (hk : k < G.T) (σ : PureBehaviourStrategy G),
      (∀ s : Fin (ω.txNodeAt ⟨k, hk⟩).t.1,
        σ ((ω.txNodeAt ⟨k, hk⟩).prefixAt s) = ((ω.txNodeAt ⟨k, hk⟩).hist s).1) ↔
        (∀ s : Fin G.T, s.1 < k → σ (ω.txNodeAt s) = (ω.hist s).1) := by
    intro k hk σ
    let t : Fin G.T := ⟨k, hk⟩
    let τ₀ : TXNode G :=
      ⟨t, fun r ↦ ω.hist ⟨r.1, lt_trans r.2 t.2⟩,
        ω.chain.take (Nat.succ_le_of_lt (Nat.lt_succ_of_lt t.2))⟩
    have hτ : ω.txNodeAt t = τ₀ := Omega.txNodeAt_eq ω t
    have hpref_node : ∀ (s : Fin τ₀.t.1),
        τ₀.prefixAt s = ω.txNodeAt ⟨s.1, lt_trans s.2 hk⟩ := fun s ↦
      (txNodeAt_eq_iff.2 ⟨Fin.ext rfl, (Omega.afterTX_iff ω _).2 ⟨fun _ ↦ rfl, fun r ↦ by
        dsimp only [TXNode.prefixAt, τ₀] at r ⊢
        simp only [InfoChain.take_cell]⟩⟩).symm
    change (∀ s : Fin (ω.txNodeAt t).t.1,
        σ ((ω.txNodeAt t).prefixAt s) = ((ω.txNodeAt t).hist s).1) ↔
      (∀ s : Fin G.T, s.1 < k → σ (ω.txNodeAt s) = (ω.hist s).1)
    rw [hτ]
    constructor
    · intro h s hsk
      let s' : Fin τ₀.t.1 := ⟨s.1, hsk⟩
      have hact : (τ₀.hist s').1 = (ω.hist s).1 := rfl
      simpa only [hpref_node s', hact] using h s'
    · intro h s
      let s' : Fin G.T := ⟨s.1, lt_trans s.2 hk⟩
      have hact : (τ₀.hist s).1 = (ω.hist s').1 := rfl
      simpa only [hpref_node s, hact] using h s' s.2
  have hstep : ∀ (k : ℕ) (hk : k < G.T),
      prefixProb (k + 1) =
        prefixProb k * G.mixedToBehaviourStrategy m (ω.txNodeAt ⟨k, hk⟩) (ω.hist ⟨k, hk⟩).1 := by
    intro k hk
    let t : Fin G.T := ⟨k, hk⟩
    have htval : t.1 = k := rfl
    have hreach : G.reachProb m (ω.txNodeAt t) = prefixProb k := by
      simp only [reachProb, prefixProb]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hcompat_iff k hk σ
    have hfilt_succ :
        (Finset.univ.filter fun σ : PureBehaviourStrategy G ↦
          ∀ s : Fin G.T, s.1 < k + 1 → σ (ω.txNodeAt s) = (ω.hist s).1) =
        (Finset.univ.filter fun σ : PureBehaviourStrategy G ↦
          (∀ s : Fin (ω.txNodeAt t).t.1,
            σ ((ω.txNodeAt t).prefixAt s) = ((ω.txNodeAt t).hist s).1) ∧
            σ (ω.txNodeAt t) = (ω.hist t).1) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show ((∀ s : Fin (ω.txNodeAt t).t.1,
            σ ((ω.txNodeAt t).prefixAt s) = ((ω.txNodeAt t).hist s).1)) ↔
          (∀ s : Fin G.T, s.1 < k → σ (ω.txNodeAt s) = (ω.hist s).1) from hcompat_iff k hk σ]
      constructor
      · intro h
        exact ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self k)⟩
      · rintro ⟨h1, h2⟩ s hs
        by_cases hsk : s.1 < k
        · exact h1 s hsk
        · have heq : s = t := Fin.ext (by omega)
          simpa only [heq] using h2
    by_cases hpos : 0 < G.reachProb m (ω.txNodeAt t)
    · have hnum :
          prefixProb (k + 1) =
            ∑ σ : PureBehaviourStrategy G with
              (∀ s : Fin (ω.txNodeAt t).t.1,
                σ ((ω.txNodeAt t).prefixAt s) = ((ω.txNodeAt t).hist s).1) ∧
                σ (ω.txNodeAt t) = (ω.hist t).1, m σ := by
        simp only [prefixProb, hfilt_succ]
      rw [mixedToBehaviourStrategy, ite_eq_left hpos, hreach, ← hnum,
        mul_div_cancel₀ _ (hreach ▸ hpos.ne')]
    · have hle0 : prefixProb k ≤ 0 := hreach ▸ not_lt.1 hpos
      have hge0 : 0 ≤ prefixProb k := Finset.sum_nonneg fun σ _ ↦ hm_nonneg σ
      have hk0 : prefixProb k = 0 := le_antisymm hle0 hge0
      have hsub :
          (Finset.univ.filter fun σ : PureBehaviourStrategy G ↦
            ∀ s : Fin G.T, s.1 < k + 1 → σ (ω.txNodeAt s) = (ω.hist s).1) ⊆
          (Finset.univ.filter fun σ : PureBehaviourStrategy G ↦
            ∀ s : Fin G.T, s.1 < k → σ (ω.txNodeAt s) = (ω.hist s).1) := by
        intro σ hσ
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun s hs ↦ (Finset.mem_filter.1 hσ).2 s (Nat.lt_succ_of_lt hs)⟩
      have hle_succ : prefixProb (k + 1) ≤ prefixProb k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ ↦ hm_nonneg σ
      have hge_succ : 0 ≤ prefixProb (k + 1) := Finset.sum_nonneg fun σ _ ↦ hm_nonneg σ
      have hk1 : prefixProb (k + 1) = 0 := le_antisymm (hle_succ.trans hk0.le) hge_succ
      rw [hk0, hk1, zero_mul]
  have hprod : ∀ k ≤ G.T, prefixProb k =
      ∏ s ∈ Finset.univ.filter (fun s : Fin G.T ↦ s.1 < k),
        G.mixedToBehaviourStrategy m (ω.txNodeAt s) (ω.hist s).1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun s : Fin G.T ↦ s.1 < 0) = ∅ := by
        ext s; simp
      rw [hpref0, hempty, Finset.prod_empty]
    | succ k ih =>
      intro hk
      have hk_lt : k < G.T := Nat.lt_of_succ_le hk
      have hpart : Finset.univ.filter (fun s : Fin G.T ↦ s.1 < k + 1) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun s : Fin G.T ↦ s.1 < k)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact Nat.lt_succ_iff_lt_or_eq.trans
          (or_comm.trans (or_congr (by simp [Fin.ext_iff]) Iff.rfl))
      have hnot : (⟨k, hk_lt⟩ : Fin G.T) ∉ Finset.univ.filter (fun s : Fin G.T ↦ s.1 < k) := by
        simp
      rw [hstep k hk_lt, ih hk_lt.le, hpart, Finset.prod_insert hnot, mul_comm]
  have hT : prefixProb G.T =
      ∏ s : Fin G.T, G.mixedToBehaviourStrategy m (ω.txNodeAt s) (ω.hist s).1 := by
    have hall : Finset.univ.filter (fun s : Fin G.T ↦ s.1 < G.T) = Finset.univ := by
      ext s; simp
    simpa [hall] using hprod G.T le_rfl
  have hmix : G.mixedRealisationProb m ω =
      (G.nu ω.state * ∏ s : Fin G.T, G.zeta (ω.hist s).2) * prefixProb G.T := by
    have hpure : ∀ σ : PureBehaviourStrategy G,
        G.realisationProb (G.pureToBehaviour σ) ω =
          if ∀ s : Fin G.T, s.1 < G.T → σ (ω.txNodeAt s) = (ω.hist s).1 then
            G.nu ω.state * ∏ s : Fin G.T, G.zeta (ω.hist s).2
          else 0 := by
      intro σ
      rw [realisationProb_def]
      simp_rw [pureToBehaviour_apply]
      split_ifs with h
      · have hprod1 : ∏ s : Fin G.T, (if (ω.hist s).1 = σ (ω.txNodeAt s) then (1 : ℝ) else 0) *
            G.zeta (ω.hist s).2 = ∏ s : Fin G.T, G.zeta (ω.hist s).2 := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [ite_eq_left (h s s.2).symm, one_mul]
        rw [hprod1]
      · push Not at h
        rcases h with ⟨s, _, hs⟩
        have hzero : ∏ s' : Fin G.T,
            (if (ω.hist s').1 = σ (ω.txNodeAt s') then (1 : ℝ) else 0) * G.zeta (ω.hist s').2 =
            0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          rw [ite_eq_right (fun heq ↦ hs heq.symm), zero_mul]
        rw [hzero, mul_zero]
    rw [mixedRealisationProb_def]
    dsimp only [prefixProb]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hpure σ]
    split_ifs <;> ring
  rw [hmix, hT, realisationProb_def, Finset.prod_mul_distrib]
  ring

private lemma expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv
    {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} {m : MixedStrategySpace G}
    (heq : ∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω)
    (S : PricingSpace G) :
    G.expectedUtility ξ S = G.mixedExpectedUtility m S := by
  simp only [expectedUtility_def, mixedExpectedUtility_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [heq ω]

private lemma isRationalPricing_iff_isRationalPricingMixed_of_realisationEquiv
    {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} {m : MixedStrategySpace G}
    (heq : ∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω)
    (S : PricingSpace G) :
    G.IsRationalPricing ξ S ↔ G.IsRationalPricingMixed m S := by
  have hjoint : ∀ t i y, G.orderFlowJointProb ξ t i y = G.mixedOrderFlowJointProb m t i y := by
    intro t i y
    simp only [orderFlowJointProb_def, mixedOrderFlowJointProb_def]
    exact Finset.sum_congr rfl fun ω _ ↦ heq ω
  have hmarg : ∀ t y, G.orderFlowMarginalProb ξ t y = G.mixedOrderFlowMarginalProb m t y := by
    intro t y
    simp only [orderFlowMarginalProb_def, mixedOrderFlowMarginalProb_def]
    exact Finset.sum_congr rfl fun i _ ↦ hjoint t i y
  have hcond : ∀ t i y, G.condBeliefProb ξ t i y = G.mixedCondBeliefProb m t i y := by
    intro t i y
    simp only [condBeliefProb_def, mixedCondBeliefProb_def, hjoint, hmarg]
  simp only [isRationalPricing_iff, isRationalPricingMixed_iff, hmarg, hcond]

/-- Every fixed point `(m, S)` of `F^m` induces a Kyle equilibrium `(ξ, S)` where `ξ` is
realisation equivalent to `m` (Remark `25.6.2024.3`, forward direction). -/
theorem isKyleEquilibrium_of_fixedPoint_mixedBestReply {G : DiscreteKyleGame}
    {m : MixedStrategySpace G} {S : PricingSpace G}
    (hfix : (m, S) ∈ G.mixedBestReplyCorr (m, S)) :
    m ∈ G.MixedStrategySet ∧ ∃ ξ : BehaviourStrategySpace G,
      (∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω) ∧
      G.IsKyleEquilibrium ξ S := by
  rcases mem_mixedBestReplyCorr_iff.1 hfix with ⟨⟨hm, hmax⟩, hS, hrat⟩
  obtain ⟨ξ, hξ, heq⟩ := exists_behaviourStrategy_realisationEquiv hm
  refine ⟨hm, ξ, heq, isKyleEquilibrium_iff.2 ⟨hξ, hS, fun ξ' hξ' ↦ ?_, ?_⟩⟩
  · let m' : MixedStrategySpace G := G.behaviourToMixedStrategy ξ'
    have hm' : m' ∈ G.MixedStrategySet := behaviourToMixedStrategy_mem_mixedStrategySet hξ'
    have heq' : ∀ ω : Omega G, G.mixedRealisationProb m' ω = G.realisationProb ξ' ω :=
      realisationProb_behaviourToMixedStrategy hξ'
    calc
      G.expectedUtility ξ' S = G.mixedExpectedUtility m' S :=
        expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv (fun ω ↦ (heq' ω).symm) S
      _ ≤ G.mixedExpectedUtility m S := hmax m' hm'
      _ = G.expectedUtility ξ S :=
        (expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv heq S).symm
  · exact (isRationalPricing_iff_isRationalPricingMixed_of_realisationEquiv heq S).2 hrat

/-- Every Kyle equilibrium `(ξ, S)` induces a fixed point `(m, S)` of `F^m` via
`m := behaviourToMixedStrategy ξ` (Remark `25.6.2024.3`, converse direction). -/
theorem fixedPoint_mixedBestReply_of_isKyleEquilibrium {G : DiscreteKyleGame}
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G}
    (heq : G.IsKyleEquilibrium ξ S) :
    let m := G.behaviourToMixedStrategy ξ
    m ∈ G.MixedStrategySet ∧
      (∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω) ∧
      (m, S) ∈ G.mixedBestReplyCorr (m, S) := by
  rcases isKyleEquilibrium_iff.1 heq with ⟨hξ, hS, hmax, hrat⟩
  let m : MixedStrategySpace G := G.behaviourToMixedStrategy ξ
  have hm : m ∈ G.MixedStrategySet := behaviourToMixedStrategy_mem_mixedStrategySet hξ
  have hreal : ∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω := fun ω ↦
    (realisationProb_behaviourToMixedStrategy hξ ω).symm
  refine ⟨hm, hreal, mem_mixedBestReplyCorr_iff.2 ⟨⟨hm, fun m' hm' ↦ ?_⟩, hS, ?_⟩⟩
  · obtain ⟨ξ', hξ', hreal'⟩ := exists_behaviourStrategy_realisationEquiv hm'
    calc
      G.mixedExpectedUtility m' S = G.expectedUtility ξ' S :=
        (expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv hreal' S).symm
      _ ≤ G.expectedUtility ξ S := hmax ξ' hξ'
      _ = G.mixedExpectedUtility m S :=
        expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv hreal S
  · exact (isRationalPricing_iff_isRationalPricingMixed_of_realisationEquiv hreal S).1 hrat

/-- **Semi-explicit characterisation of Kyle equilibria** (Remark `25.6.2024.3`):
`(m, S)` is a fixed point of `F^m` if and only if `m ∈ Ξ^m` and there exists a
realisation-equivalent behaviour strategy `ξ` forming a Kyle equilibrium `(ξ, S)`. -/
theorem kyleEquilibrium_iff_fixedPoint_mixedBestReply {G : DiscreteKyleGame}
    {m : MixedStrategySpace G} {S : PricingSpace G} :
    (m, S) ∈ G.mixedBestReplyCorr (m, S) ↔
      m ∈ G.MixedStrategySet ∧ ∃ ξ : BehaviourStrategySpace G,
        (∀ ω : Omega G, G.realisationProb ξ ω = G.mixedRealisationProb m ω) ∧
        G.IsKyleEquilibrium ξ S := by
  constructor
  · exact isKyleEquilibrium_of_fixedPoint_mixedBestReply
  · rintro ⟨hm, ξ, hreal, heq⟩
    rcases isKyleEquilibrium_iff.1 heq with ⟨_, hS, hmax, hrat⟩
    refine mem_mixedBestReplyCorr_iff.2 ⟨⟨hm, fun m' hm' ↦ ?_⟩, hS, ?_⟩
    · obtain ⟨ξ', hξ', hreal'⟩ := exists_behaviourStrategy_realisationEquiv hm'
      calc
        G.mixedExpectedUtility m' S = G.expectedUtility ξ' S :=
          (expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv hreal' S).symm
        _ ≤ G.expectedUtility ξ S := hmax ξ' hξ'
        _ = G.mixedExpectedUtility m S :=
          expectedUtility_eq_mixedExpectedUtility_of_realisationEquiv hreal S
    · exact (isRationalPricing_iff_isRationalPricingMixed_of_realisationEquiv hreal S).1 hrat

end MixedStrategies

end DiscreteKyleGame

end Papers.arxiv_2312_00904
