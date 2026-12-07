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
public import Papers.arxiv_2312_00904.MixedStrategies

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sequential Kyle Equilibrium and Existence of Discrete Kyle Equilibria

This file formalizes Section 2.4 and the equilibrium existence theorems of Section 2.3 (together
with the mixed-strategy characterisation in `MixedStrategies`) from Kühn and Lorenz,
*Insider trading in discrete time Kyle games* (`arXiv:2312.00904v2`):

- Continuity of realisation probabilities, subgame utilities, and Bayesian beliefs, plus
  linearity in single-node perturbations and purification `bestReplyNode_eq_simplexEps_argmax`.
- Uniqueness of consistent beliefs on `Ξ⁰` and `Ξ^ε` (`consistentBeliefSet_eq_singleton`), and
  existence of fixed points for `F^ε` (`lemma_fixed_point`) via `GameTheory.kakutani_fixed_point`.
- Backward induction for subgame optimality in `Ξ^ε` (`lemma_subgame_optimal`).
- Limit extraction (`lemma_sequential_equilibrium_limit`), existence of sequential Kyle equilibria
  (`theorem_sequential_Kyle_equilibrium`), and existence of Kyle equilibria
  (`theorem_discrete_trade`).

## Source correspondence

- `\label{lemma:fixed_point}`: `lemma_fixed_point`, `bestReplyNode_eq_simplexEps_argmax`,
  `consistentBeliefSet_eq_singleton`.
- `\label{lemma:subgame_optimal}`: `lemma_subgame_optimal`.
- Unnumbered limit lemma (Section 2.4): `lemma_sequential_equilibrium_limit`.
- `\label{theorem:sequential_Kyle_equilibrium}`: `theorem_sequential_Kyle_equilibrium`.
- `\label{theorem:discrete_trade}`: `theorem_discrete_trade`.
- `\label{25.6.2024.3}`, `\label{27.6.2024.1}`: publicly re-exported via `MixedStrategies`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

namespace DiscreteKyleGame

private lemma filter_le_eq_insert_filter_lt (G : DiscreteKyleGame) (t : Fin G.T) :
    Finset.univ.filter (fun s : Fin G.T ↦ t.1 ≤ s.1) =
      insert t (Finset.univ.filter (fun s : Fin G.T ↦ t.1 < s.1)) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt.trans (or_congr (by simp [Fin.ext_iff, eq_comm]) Iff.rfl)

section ContinuityAndLocalReplies

variable (G : DiscreteKyleGame)

private lemma continuous_realisationProb (ω : Omega G) :
    Continuous (fun ξ : BehaviourStrategySpace G ↦ G.realisationProb ξ ω) := by
  simp_rw [realisationProb_def]
  exact continuous_const.mul (continuous_finsetProd Finset.univ fun s _ ↦ by fun_prop)

private lemma continuous_subgameRealisationProbV (τ : TVNode G) (ω : Omega G) :
    Continuous (fun ξ : BehaviourStrategySpace G ↦ G.subgameRealisationProbV τ ξ ω) := by
  cases τ with
  | root => simpa only [subgameRealisationProbV_root] using G.continuous_realisationProb ω
  | afterNoise t hist chain =>
    simp_rw [subgameRealisationProbV_afterNoise]
    exact continuous_const.mul (continuous_finsetProd _ fun s _ ↦ by fun_prop)

private lemma continuous_subgameRealisationProbX (τ : TXNode G) (ω : Omega G) :
    Continuous (fun ξ : BehaviourStrategySpace G ↦ G.subgameRealisationProbX τ ξ ω) := by
  simp_rw [subgameRealisationProbX_def]
  exact continuous_const.mul (continuous_finsetProd _ fun s _ ↦ by fun_prop)

private lemma continuous_payoff_pricingOfBelief (ω : Omega G) :
    Continuous (fun μ : BeliefSpace G ↦ G.payoff (G.pricingOfBelief μ) ω) := by
  simp_rw [payoff_def, pricingOfBelief_apply]
  exact continuous_finsetSum Finset.univ fun t _ ↦
    (continuous_const.sub (continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)).mul
      continuous_const

/-- Joint continuity of `(ξ, μ) ↦ G.subgameUtilityV τ ξ (G.pricingOfBelief μ)`. -/
lemma continuous_subgameUtilityV_pricingOfBelief (τ : TVNode G) :
    Continuous (fun p : BehaviourStrategySpace G × BeliefSpace G ↦
      G.subgameUtilityV τ p.1 (G.pricingOfBelief p.2)) := by
  simp_rw [subgameUtilityV_def]
  exact continuous_finsetSum _ fun ω _ ↦
    ((G.continuous_subgameRealisationProbV τ ω).comp continuous_fst).mul
      ((G.continuous_payoff_pricingOfBelief ω).comp continuous_snd)

/-- Joint continuity of `(ξ, μ) ↦ G.subgameUtilityX τ ξ (G.pricingOfBelief μ)`. -/
lemma continuous_subgameUtilityX_pricingOfBelief (τ : TXNode G) :
    Continuous (fun p : BehaviourStrategySpace G × BeliefSpace G ↦
      G.subgameUtilityX τ p.1 (G.pricingOfBelief p.2)) := by
  simp_rw [subgameUtilityX_def]
  exact continuous_finsetSum _ fun ω _ ↦
    ((G.continuous_subgameRealisationProbX τ ω).comp continuous_fst).mul
      ((G.continuous_payoff_pricingOfBelief ω).comp continuous_snd)

private lemma continuous_updateAtNode_pricingOfBelief (τ : TXNode G) :
    Continuous (fun p : (BehaviourStrategySpace G × BeliefSpace G) × (↥G.EX → ℝ) ↦
      G.subgameUtilityX τ (updateAtNode p.1.1 τ p.2) (G.pricingOfBelief p.1.2)) := by
  refine (G.continuous_subgameUtilityX_pricingOfBelief τ).comp
    ((continuous_pi fun τ' ↦ continuous_pi fun x ↦ ?_).prodMk (continuous_snd.comp continuous_fst))
  by_cases h : τ' = τ
  · subst h; simp_rw [updateAtNode_self]; exact (continuous_apply x).comp continuous_snd
  · simp_rw [updateAtNode_ne _ h]; fun_prop

/-- Continuity of `ξ ↦ G.orderFlowJointProb ξ t i y`. -/
lemma continuous_orderFlowJointProb (t : Fin G.T) (i : Fin G.N)
    (y : Fin (t.1 + 1) → ↥G.EY) :
    Continuous (fun ξ : BehaviourStrategySpace G ↦ G.orderFlowJointProb ξ t i y) := by
  simp_rw [orderFlowJointProb_def]
  exact continuous_finsetSum _ fun ω _ ↦ G.continuous_realisationProb ω

/-- Continuity of `ξ ↦ G.orderFlowMarginalProb ξ t y`. -/
lemma continuous_orderFlowMarginalProb (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) :
    Continuous (fun ξ : BehaviourStrategySpace G ↦ G.orderFlowMarginalProb ξ t y) := by
  simp_rw [orderFlowMarginalProb_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ G.continuous_orderFlowJointProb t i y

/-- Continuity of Bayes conditional beliefs `ξ ↦ G.condBeliefProb ξ t i y` wherever the
order-flow marginal probability is strictly positive. -/
lemma continuousAt_condBeliefProb {ξ : BehaviourStrategySpace G} {t : Fin G.T} {i : Fin G.N}
    {y : Fin (t.1 + 1) → ↥G.EY} (hy : 0 < G.orderFlowMarginalProb ξ t y) :
    ContinuousAt (fun ξ' : BehaviourStrategySpace G ↦ G.condBeliefProb ξ' t i y) ξ := by
  simp_rw [condBeliefProb_def]
  exact (G.continuous_orderFlowJointProb t i y).continuousAt.div
    (G.continuous_orderFlowMarginalProb t y).continuousAt hy.ne'

/-- Bayesian belief system induced by a strategy `ξ` via conditional probabilities. -/
def bayesBelief (ξ : BehaviourStrategySpace G) : BeliefSpace G :=
  fun t y i ↦ G.condBeliefProb ξ t i y

@[simp]
lemma bayesBelief_apply (ξ : BehaviourStrategySpace G) (t : Fin G.T)
    (y : Fin (t.1 + 1) → ↥G.EY) (i : Fin G.N) :
    G.bayesBelief ξ t y i = G.condBeliefProb ξ t i y := by rfl

/-- Set of optimal pure actions `Ê_X(ξ, μ, τ)` at insider node `τ`. -/
def optimalPureActions (τ : TXNode G) (ξ : BehaviourStrategySpace G)
    (μ : BeliefSpace G) : Set ↥G.EX :=
  { x : ↥G.EX |
    ∀ x' : ↥G.EX,
      G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x')) (G.pricingOfBelief μ) ≤
        G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x)) (G.pricingOfBelief μ) }

lemma mem_optimalPureActions_iff {G : DiscreteKyleGame} {τ : TXNode G}
    {ξ : BehaviourStrategySpace G} {μ : BeliefSpace G} {x : ↥G.EX} :
    x ∈ G.optimalPureActions τ ξ μ ↔
      ∀ x' : ↥G.EX,
        G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x')) (G.pricingOfBelief μ) ≤
          G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x)) (G.pricingOfBelief μ) := by
  rfl

private lemma bestReplyNode_eq_argmaxOn (ε : ℝ) (τ : TXNode G) :
    G.bestReplyNode ε τ = GameTheory.argmaxOn (simplexEps G ε)
      (fun p q ↦ G.subgameUtilityX τ (updateAtNode p.1 τ q) (G.pricingOfBelief p.2)) := by
  ext p q; exact mem_bestReplyNode_iff

private lemma hasClosedGraphOn_bestReplyNode (ε : ℝ) (τ : TXNode G) :
    GameTheory.HasClosedGraphOn (XiEps G ε ×ˢ BeliefSet G) (simplexEps G ε)
      (G.bestReplyNode ε τ) := by
  rw [G.bestReplyNode_eq_argmaxOn ε τ]
  exact GameTheory.hasClosedGraphOn_argmaxOn
    (G.continuous_updateAtNode_pricingOfBelief τ).continuousOn

private lemma nonempty_bestReplyNode {ε : ℝ} (hε : ε * (Fintype.card ↥G.EX : ℝ) ≤ 1)
    (hε0 : 0 ≤ ε) (τ : TXNode G) (p : BehaviourStrategySpace G × BeliefSpace G) :
    (G.bestReplyNode ε τ p).Nonempty := by
  rw [G.bestReplyNode_eq_argmaxOn ε τ]
  exact GameTheory.nonempty_argmaxOn (nonempty_simplexEps hε hε0) (isCompact_simplexEps G ε)
    ((G.continuous_updateAtNode_pricingOfBelief τ).comp
      (continuous_const.prodMk continuous_id)).continuousOn

end ContinuityAndLocalReplies

section LinearityAndPurification

variable (G : DiscreteKyleGame)

private lemma subgameRealisationProbX_updateAtNode_of_afterTX {ω : Omega G} {τ : TXNode G}
    (hω : ω.AfterTX τ) (ξ : BehaviourStrategySpace G) (p : ↥G.EX → ℝ) :
    G.subgameRealisationProbX τ (updateAtNode ξ τ p) ω =
      p (ω.hist τ.t).1 *
        ((G.nu ω.state / ∑ j ∈ τ.chain.cell ⟨τ.t.1, Nat.lt_succ_self τ.t.1⟩, G.nu j) *
          G.zeta (ω.hist τ.t).2 *
          ∏ s ∈ Finset.univ.filter (fun s : Fin G.T ↦ τ.t.1 < s.1),
            ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2) := by
  rw [subgameRealisationProbX_def]
  have hprod_ne :
      ∏ s ∈ Finset.univ.filter (fun s : Fin G.T ↦ τ.t.1 < s.1),
        updateAtNode ξ τ p (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 =
      ∏ s ∈ Finset.univ.filter (fun s : Fin G.T ↦ τ.t.1 < s.1),
        ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hne : ω.txNodeAt s ≠ τ := fun heq ↦
      (Finset.mem_filter.1 hs).2.ne' (congrArg Fin.val (txNodeAt_eq_iff.1 heq).1)
    rw [updateAtNode_ne _ hne]
  rw [G.filter_le_eq_insert_filter_lt τ.t, Finset.prod_insert (by simp),
    txNodeAt_eq_iff.2 ⟨rfl, hω⟩, updateAtNode_self, hprod_ne]
  ring

/-- Linearity of `subgameRealisationProbX` in single-node perturbation `p` on paths past `τ`. -/
lemma subgameRealisationProbX_updateAtNode_linear {ω : Omega G} {τ : TXNode G}
    (hω : ω.AfterTX τ) (ξ : BehaviourStrategySpace G) (a b : ℝ) (p q : ↥G.EX → ℝ) :
    G.subgameRealisationProbX τ (updateAtNode ξ τ (a • p + b • q)) ω =
      a * G.subgameRealisationProbX τ (updateAtNode ξ τ p) ω +
        b * G.subgameRealisationProbX τ (updateAtNode ξ τ q) ω := by
  simp only [G.subgameRealisationProbX_updateAtNode_of_afterTX hω, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Linearity of `realisationProb` in single-node perturbation `p` on paths past `τ`. -/
lemma realisationProb_updateAtNode_of_afterTX {ω : Omega G} {τ : TXNode G}
    (hω : ω.AfterTX τ) (ξ : BehaviourStrategySpace G) (a b : ℝ) (p q : ↥G.EX → ℝ) :
    G.realisationProb (updateAtNode ξ τ (a • p + b • q)) ω =
      a * G.realisationProb (updateAtNode ξ τ p) ω +
        b * G.realisationProb (updateAtNode ξ τ q) ω := by
  have hnode : ∀ r : ↥G.EX → ℝ, G.realisationProb (updateAtNode ξ τ r) ω =
      r (ω.hist τ.t).1 * (G.nu ω.state * G.zeta (ω.hist τ.t).2 *
        ∏ s ∈ Finset.univ.erase τ.t, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2) := by
    intro r
    rw [realisationProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ.t)]
    have hprod_ne :
        ∏ s ∈ Finset.univ.erase τ.t,
          updateAtNode ξ τ r (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 =
        ∏ s ∈ Finset.univ.erase τ.t,
          ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hne : ω.txNodeAt s ≠ τ := fun heq ↦ (Finset.mem_erase.1 hs).1 (txNodeAt_eq_iff.1 heq).1
      rw [updateAtNode_ne _ hne]
    rw [txNodeAt_eq_iff.2 ⟨rfl, hω⟩, updateAtNode_self, hprod_ne]
    ring
  simp only [hnode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linearity of `subgameUtilityX` in the single-node perturbation `p : ↥G.EX → ℝ`. -/
lemma subgameUtilityX_updateAtNode_linear (τ : TXNode G) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) (a b : ℝ) (p q : ↥G.EX → ℝ) :
    G.subgameUtilityX τ (updateAtNode ξ τ (a • p + b • q)) S =
      a * G.subgameUtilityX τ (updateAtNode ξ τ p) S +
        b * G.subgameUtilityX τ (updateAtNode ξ τ q) S := by
  simp only [subgameUtilityX_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [G.subgameRealisationProbX_updateAtNode_linear (Finset.mem_filter.1 hω).2]
  ring

private lemma subgameUtilityX_updateAtNode_eq_sum_dirac (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) (p : ↥G.EX → ℝ) :
    G.subgameUtilityX τ (updateAtNode ξ τ p) S =
      ∑ x : ↥G.EX, p x * G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x)) S := by
  classical
  simp only [subgameUtilityX_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  have hprob : G.subgameRealisationProbX τ (updateAtNode ξ τ p) ω =
      ∑ x : ↥G.EX, p x * G.subgameRealisationProbX τ (updateAtNode ξ τ (diracSimplex x)) ω := by
    simp_rw [G.subgameRealisationProbX_updateAtNode_of_afterTX (Finset.mem_filter.1 hω).2,
      diracSimplex_apply]
    simp [mul_assoc]
  rw [hprob, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma convex_bestReplyNode (ε : ℝ) (τ : TXNode G)
    (p : BehaviourStrategySpace G × BeliefSpace G) :
    Convex ℝ (G.bestReplyNode ε τ p) := by
  rw [G.bestReplyNode_eq_argmaxOn ε τ]
  refine GameTheory.convex_argmaxOn fun c q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_
  refine ⟨convex_simplexEps G ε hq₁.1 hq₂.1 ha hb hab, ?_⟩
  change c ≤ G.subgameUtilityX τ (updateAtNode p.1 τ (a • q₁ + b • q₂)) (G.pricingOfBelief p.2)
  rw [G.subgameUtilityX_updateAtNode_linear]
  calc
    c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * G.subgameUtilityX τ (updateAtNode p.1 τ q₁) (G.pricingOfBelief p.2) +
          b * G.subgameUtilityX τ (updateAtNode p.1 τ q₂) (G.pricingOfBelief p.2) :=
      add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)

/-- Purification characterisation of local best replies in `ΔE_X^ε`
(Equation `equation:purification`): optimal strategies assign the minimal mass `ε` to every
strictly suboptimal pure action. -/
lemma bestReplyNode_eq_simplexEps_argmax {ε : ℝ} (hε : 0 ≤ ε) (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (μ : BeliefSpace G) :
    G.bestReplyNode ε τ (ξ, μ) =
      { p ∈ simplexEps G ε | ∀ x : ↥G.EX, x ∉ G.optimalPureActions τ ξ μ → p x = ε } := by
  let u : ↥G.EX → ℝ :=
    fun x ↦ G.subgameUtilityX τ (updateAtNode ξ τ (diracSimplex x)) (G.pricingOfBelief μ)
  obtain ⟨xStar, _, hxStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset ↥G.EX) u
    ⟨Classical.arbitrary ↥G.EX, Finset.mem_univ _⟩
  have hM_nonneg : ∀ x : ↥G.EX, 0 ≤ u xStar - u x := fun x ↦
    sub_nonneg.2 (hxStar_max x (Finset.mem_univ x))
  have hu_diff : ∀ p : ↥G.EX → ℝ, ∑ x : ↥G.EX, p x = 1 →
      u xStar - G.subgameUtilityX τ (updateAtNode ξ τ p) (G.pricingOfBelief μ) =
        ∑ x : ↥G.EX, p x * (u xStar - u x) := by
    intro p hp1
    rw [G.subgameUtilityX_updateAtNode_eq_sum_dirac]
    change u xStar - ∑ x : ↥G.EX, p x * u x = _
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  ext p
  rw [mem_bestReplyNode_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, fun x hx_not ↦ ?_⟩
    have hK_le : ε * (Fintype.card ↥G.EX : ℝ) ≤ 1 := by
      calc
        ε * (Fintype.card ↥G.EX : ℝ) = ∑ _ : ↥G.EX, ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y : ↥G.EX, p y := Finset.sum_le_sum fun y _ ↦ (mem_simplexEps_iff.1 hp).2 y
        _ = 1 := (mem_probSimplex_iff.1 (mem_simplexEps_iff.1 hp).1).2
    classical
    let qStar : ↥G.EX → ℝ :=
      fun y ↦ ε + if y = xStar then 1 - ε * (Fintype.card ↥G.EX : ℝ) else 0
    have hqStar_mem : qStar ∈ simplexEps G ε := by
      refine mem_simplexEps_iff.2 ⟨mem_probSimplex_iff.2 ⟨fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
      · dsimp [qStar]; split_ifs <;> linarith
      · simp only [qStar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · dsimp [qStar]; split_ifs <;> linarith
    have hsum_le : ∑ y : ↥G.EX, p y * (u xStar - u y) ≤ ∑ y : ↥G.EX, qStar y * (u xStar - u y) := by
      rw [← hu_diff p (mem_probSimplex_iff.1 (mem_simplexEps_iff.1 hp).1).2,
        ← hu_diff qStar (mem_probSimplex_iff.1 (mem_simplexEps_iff.1 hqStar_mem).1).2]
      exact sub_le_sub_left (hmax qStar hqStar_mem) (u xStar)
    have hqStar_val : ∑ y : ↥G.EX, qStar y * (u xStar - u y) =
        ∑ y : ↥G.EX, ε * (u xStar - u y) :=
      Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y = xStar <;> simp [qStar, hy]
    rw [hqStar_val, ← sub_nonpos, ← Finset.sum_sub_distrib] at hsum_le
    have hterm_nonneg : ∀ y ∈ (Finset.univ : Finset ↥G.EX),
        0 ≤ p y * (u xStar - u y) - ε * (u xStar - u y) := fun y _ ↦ by
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.2 ((mem_simplexEps_iff.1 hp).2 y)) (hM_nonneg y)
    have hterm_zero : p x * (u xStar - u x) - ε * (u xStar - u x) = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum hterm_nonneg (Finset.mem_univ x)) hsum_le)
        (hterm_nonneg x (Finset.mem_univ x))
    have hpos_diff : 0 < u xStar - u x := by
      rw [sub_pos]; by_contra hle
      exact hx_not (mem_optimalPureActions_iff.2 fun x' ↦
        (hxStar_max x' (Finset.mem_univ x')).trans (not_lt.1 hle))
    rw [← sub_mul, mul_eq_zero] at hterm_zero
    exact sub_eq_zero.1 (hterm_zero.resolve_right hpos_diff.ne')
  · rintro ⟨hp, hsubopt⟩
    refine ⟨hp, fun q' hq' ↦ ?_⟩
    suffices h : ∑ y : ↥G.EX, p y * (u xStar - u y) ≤ ∑ y : ↥G.EX, q' y * (u xStar - u y) by
      rw [← hu_diff p (mem_probSimplex_iff.1 (mem_simplexEps_iff.1 hp).1).2,
        ← hu_diff q' (mem_probSimplex_iff.1 (mem_simplexEps_iff.1 hq').1).2] at h
      linarith
    have hp_eps : ∑ y : ↥G.EX, p y * (u xStar - u y) = ∑ y : ↥G.EX, ε * (u xStar - u y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ G.optimalPureActions τ ξ μ
      · have heq : u xStar - u y = 0 :=
          le_antisymm (sub_nonpos.2 ((mem_optimalPureActions_iff.1 hy) xStar)) (hM_nonneg y)
        simp [heq]
      · rw [hsubopt y hy]
    rw [hp_eps]
    exact Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_right ((mem_simplexEps_iff.1 hq').2 y) (hM_nonneg y)

end LinearityAndPurification

section PerturbedFixedPoint

variable (G : DiscreteKyleGame)

/-- Any belief system consistent with `ξ` is rational assuming `ξ`. -/
lemma isRationalBelief_of_isConsistentBelief {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} (hcons : G.IsConsistentBelief ξ μ) :
    G.IsRationalBelief ξ μ := by
  rcases isConsistentBelief_iff.1 hcons with ⟨_, hμ, ξs, μs, _, hrat, hlim⟩
  refine isRationalBelief_iff.2 ⟨hμ, fun t y i hy ↦ ?_⟩
  have hξ_lim : Tendsto ξs atTop (𝓝 ξ) := continuous_fst.continuousAt.tendsto.comp hlim
  have hμ_lim : Tendsto μs atTop (𝓝 μ) := continuous_snd.continuousAt.tendsto.comp hlim
  have hev_pos : ∀ᶠ n in atTop, 0 < G.orderFlowMarginalProb (ξs n) t y :=
    ((G.continuous_orderFlowMarginalProb t y).continuousAt.tendsto.comp hξ_lim).eventually
      (lt_mem_nhds hy)
  have hev_eq : ∀ᶠ n in atTop, μs n t y i = G.condBeliefProb (ξs n) t i y :=
    hev_pos.mono fun n hn ↦ (isRationalBelief_iff.1 (hrat n)).2 t y i hn
  have hlim_lhs : Tendsto (fun n ↦ μs n t y i) atTop (𝓝 (μ t y i)) := by
    have hcont : Continuous (fun μ' : BeliefSpace G ↦ μ' t y i) := by fun_prop
    exact (hcont.continuousAt.tendsto).comp hμ_lim
  have hlim_rhs : Tendsto (fun n ↦ G.condBeliefProb (ξs n) t i y) atTop
      (𝓝 (G.condBeliefProb ξ t i y)) :=
    (G.continuousAt_condBeliefProb hy).tendsto.comp hξ_lim
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hev_eq.mono fun _ h ↦ h.symm))

private lemma realisationProb_nonneg_of_mem_Xi {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (ω : Omega G) : 0 ≤ G.realisationProb ξ ω := by
  rw [realisationProb_def]
  refine mul_nonneg (G.nu_pos _).le (Finset.prod_nonneg fun s _ ↦ ?_)
  exact mul_nonneg (((mem_Xi_iff_forall.1 hξ) _).1 _) (G.zeta_pos _).le

private lemma realisationProb_pos_of_mem_XiZero {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ XiZero G) (ω : Omega G) : 0 < G.realisationProb ξ ω := by
  rw [realisationProb_def]
  refine mul_pos (G.nu_pos _) (Finset.prod_pos fun s _ ↦ ?_)
  exact mul_pos ((mem_XiZero_iff.1 hξ).2 _ _) (G.zeta_pos _)

/-- Under any completely mixed strategy `ξ ∈ Ξ⁰`, every order-flow prefix has strictly positive
marginal probability. -/
lemma orderFlowMarginalProb_pos_of_mem_XiZero {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ XiZero G)
    (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) : 0 < G.orderFlowMarginalProb ξ t y := by
  have hξ_mem : ξ ∈ Xi G := (mem_XiZero_iff.1 hξ).1
  have hex : ∀ s : Fin (t.1 + 1), ∃ (x : ↥G.EX) (z : ↥G.EZ), G.addEY x z = y s := by
    intro s
    have hmem : (y s).1 ∈ Finset.image₂ (· + ·) G.EX G.EZ := by rw [← G.EY_def]; exact (y s).2
    rcases Finset.mem_image₂.1 hmem with ⟨x, hx, z, hz, hxz⟩
    exact ⟨⟨x, hx⟩, ⟨z, hz⟩, Subtype.ext (by simp [hxz])⟩
  choose xs zs hxz using hex
  let hist : Fin G.T → ↥G.EX × ↥G.EZ := fun s ↦
    if hs : s.1 ≤ t.1 then (xs ⟨s.1, Nat.lt_succ_of_le hs⟩, zs ⟨s.1, Nat.lt_succ_of_le hs⟩)
    else (Classical.arbitrary ↥G.EX, Classical.arbitrary ↥G.EZ)
  let i₀ : Fin G.N := ⟨0, G.N_pos⟩
  let ω : Omega G := Omega.ofStateHist G i₀ hist
  have hω_pref : ω.orderFlowPrefix t = y := by
    ext s
    simp only [ω, Omega.orderFlowPrefix_apply, Omega.hist_ofStateHist, hist,
      dite_eq_left (Nat.le_of_lt_succ s.2)]
    exact congrArg Subtype.val (hxz s)
  have hjoint_pos : 0 < G.orderFlowJointProb ξ t i₀ y := by
    rw [orderFlowJointProb_def]
    exact Finset.sum_pos' (fun ω' _ ↦ G.realisationProb_nonneg_of_mem_Xi hξ_mem ω')
      ⟨ω, Finset.mem_filter.2 ⟨Finset.mem_univ ω, Omega.state_ofStateHist G i₀ hist, hω_pref⟩,
        G.realisationProb_pos_of_mem_XiZero hξ ω⟩
  rw [orderFlowMarginalProb_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hjoint_pos⟩
  rw [orderFlowJointProb_def]
  exact Finset.sum_nonneg fun ω' _ ↦ G.realisationProb_nonneg_of_mem_Xi hξ_mem ω'

private lemma bayesBelief_mem_BeliefSet {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ XiZero G) :
    G.bayesBelief ξ ∈ BeliefSet G := by
  have hξ_mem : ξ ∈ Xi G := (mem_XiZero_iff.1 hξ).1
  refine mem_BeliefSet_iff.2 fun t y ↦ mem_probSimplex_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · rw [bayesBelief_apply, condBeliefProb_def]
    refine div_nonneg ?_ (G.orderFlowMarginalProb_pos_of_mem_XiZero hξ t y).le
    rw [orderFlowJointProb_def]
    exact Finset.sum_nonneg fun ω _ ↦ G.realisationProb_nonneg_of_mem_Xi hξ_mem ω
  · simp only [bayesBelief_apply, condBeliefProb_def, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← orderFlowMarginalProb_def, ← div_eq_mul_inv]
    exact div_self (G.orderFlowMarginalProb_pos_of_mem_XiZero hξ t y).ne'

private lemma isRationalBelief_bayesBelief {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ XiZero G) :
    G.IsRationalBelief ξ (G.bayesBelief ξ) :=
  isRationalBelief_iff.2 ⟨G.bayesBelief_mem_BeliefSet hξ, fun _ _ _ _ ↦ rfl⟩

/-- On `Ξ⁰` (and in particular on `Ξ^ε` for `ε > 0`), the unique consistent belief system is
Bayes' conditional probability `bayesBelief G ξ`. -/
lemma consistentBeliefSet_eq_singleton_of_mem_XiZero {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ XiZero G) : G.consistentBeliefSet ξ = {G.bayesBelief ξ} := by
  ext μ; rw [mem_consistentBeliefSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, hcons⟩
    have hrat := G.isRationalBelief_of_isConsistentBelief hcons
    ext t y i
    exact (isRationalBelief_iff.1 hrat).2 t y i (G.orderFlowMarginalProb_pos_of_mem_XiZero hξ t y)
  · rintro rfl
    exact ⟨G.bayesBelief_mem_BeliefSet hξ, isConsistentBelief_iff.2 ⟨(mem_XiZero_iff.1 hξ).1,
      G.bayesBelief_mem_BeliefSet hξ, fun _ ↦ ξ, fun _ ↦ G.bayesBelief ξ,
      fun _ ↦ hξ, fun _ ↦ G.isRationalBelief_bayesBelief hξ, tendsto_const_nhds⟩⟩

/-- On `Ξ^ε` (`ε > 0`), `consistentBeliefSet G ξ` is the singleton `{G.bayesBelief ξ}`. -/
lemma consistentBeliefSet_eq_singleton {ε : ℝ} (hε : 0 < ε) {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ XiEps G ε) : G.consistentBeliefSet ξ = {G.bayesBelief ξ} :=
  G.consistentBeliefSet_eq_singleton_of_mem_XiZero (XiEps_subset_XiZero hε hξ)

private lemma hasClosedGraphOn_consistentBeliefSet {ε : ℝ} (hε : 0 < ε) :
    GameTheory.HasClosedGraphOn (XiEps G ε ×ˢ BeliefSet G) (BeliefSet G)
      (fun p ↦ G.consistentBeliefSet p.1) := by
  have hcont_bayes : ContinuousOn G.bayesBelief (XiEps G ε) := fun ξ hξ ↦
    (continuousAt_pi.2 fun t ↦ continuousAt_pi.2 fun y ↦ continuousAt_pi.2 fun i ↦
      G.continuousAt_condBeliefProb
        (G.orderFlowMarginalProb_pos_of_mem_XiZero
          (XiEps_subset_XiZero hε hξ) t y)).continuousWithinAt
  have hclosed_base : GameTheory.HasClosedGraphOn (XiEps G ε) (BeliefSet G)
      G.consistentBeliefSet := by
    rw [GameTheory.hasClosedGraphOn_iff]
    have heq : {p : ↥(XiEps G ε) × ↥(BeliefSet G) |
        (p.2 : BeliefSpace G) ∈ G.consistentBeliefSet (p.1 : BehaviourStrategySpace G)} =
        {p : ↥(XiEps G ε) × ↥(BeliefSet G) |
          (p.2 : BeliefSpace G) = G.bayesBelief (p.1 : BehaviourStrategySpace G)} := by
      ext p; simp only [Set.mem_ofPred_eq]
      rw [G.consistentBeliefSet_eq_singleton hε p.1.2, Set.mem_singleton_iff]
    rw [heq]
    exact isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((continuousOn_iff_continuous_domRestrict.1 hcont_bayes).comp continuous_fst)
  exact hclosed_base.comp_continuousOn continuousOn_fst (fun _ hp ↦ hp.1)

/-- **Perturbed fixed-point existence** (Lemma `lemma:fixed_point`): for every
`ε ∈ (0, 1 / |E_X|)`, `F^ε` admits a fixed point in `Ξ^ε × ℳ`. -/
theorem lemma_fixed_point {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε * (Fintype.card ↥G.EX : ℝ) < 1) :
    ∃ p ∈ XiEps G ε ×ˢ BeliefSet G, p ∈ G.perturbedCorr ε p := by
  have hXiEps_pi : XiEps G ε = Set.pi Set.univ fun _ : TXNode G ↦ simplexEps G ε := by
    ext ξ
    simp only [mem_XiEps_iff, mem_Xi_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_simplexEps_iff]
    exact forall_and.symm
  have hcorr : G.perturbedCorr ε = fun p ↦
      (Set.pi Set.univ fun τ ↦ G.bestReplyNode ε τ p) ×ˢ G.consistentBeliefSet p.1 := by
    ext p q; simp [mem_perturbedCorr_iff]
  refine GameTheory.kakutani_fixed_point
    ((nonempty_XiEps hε1.le hε0.le).prod (nonempty_BeliefSet G))
    ((isCompact_XiEps G ε).prod (isCompact_BeliefSet G))
    ((convex_XiEps G ε).prod (convex_BeliefSet G)) ?_ ?_ ?_ ?_
  · intro p _ q hq
    rcases mem_perturbedCorr_iff.1 hq with ⟨hq1, hq2⟩
    exact ⟨mem_XiEps_iff.2 ⟨mem_Xi_iff.2 fun τ ↦
      (mem_simplexEps_iff.1 (mem_bestReplyNode_iff.1 (hq1 τ)).1).1,
      fun τ x ↦ (mem_simplexEps_iff.1 (mem_bestReplyNode_iff.1 (hq1 τ)).1).2 x⟩,
      (mem_consistentBeliefSet_iff.1 hq2).1⟩
  · intro p hp
    rw [hcorr]
    choose q hq using fun τ ↦ G.nonempty_bestReplyNode hε1.le hε0.le τ p
    refine Set.Nonempty.prod ⟨q, fun τ _ ↦ hq τ⟩ ?_
    rw [G.consistentBeliefSet_eq_singleton hε0 hp.1]
    exact Set.singleton_nonempty _
  · intro p hp
    rw [hcorr]
    refine (convex_pi fun τ _ ↦ G.convex_bestReplyNode ε τ p).prod ?_
    rw [G.consistentBeliefSet_eq_singleton hε0 hp.1]
    exact convex_singleton _
  · have hpi : GameTheory.HasClosedGraphOn (XiEps G ε ×ˢ BeliefSet G)
        (Set.pi Set.univ fun _ : TXNode G ↦ simplexEps G ε)
        (fun p ↦ Set.pi Set.univ fun τ ↦ G.bestReplyNode ε τ p) :=
      GameTheory.HasClosedGraphOn.pi fun τ ↦ G.hasClosedGraphOn_bestReplyNode ε τ
    rw [← hXiEps_pi] at hpi
    rw [hcorr]
    exact hpi.prod (G.hasClosedGraphOn_consistentBeliefSet hε0)

end PerturbedFixedPoint

section SubgameOptimality

variable (G : DiscreteKyleGame)

private def tvLevel : TVNode G → ℕ
  | .root => 0
  | .afterNoise t _ _ => t.1 + 1

private lemma subgameUtilityX_eq_sum_subgameUtilityV (τ : TXNode G)
    (η : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.subgameUtilityX τ η S =
      ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
        η τ x * G.zeta z *
          G.subgameUtilityV (.afterNoise τ.t (Fin.snoc τ.hist (x, z)) τ.chain) η S := by
  classical
  have hAfter_iff : ∀ (ω : Omega G) (x : ↥G.EX) (z : ↥G.EZ),
      ω.AfterTV (.afterNoise τ.t (Fin.snoc τ.hist (x, z)) τ.chain) ↔
        ω.AfterTX τ ∧ ω.hist τ.t = (x, z) := by
    intro ω x z
    rw [Omega.afterTV_afterNoise, Omega.afterTX_iff]
    constructor
    · rintro ⟨hh, hc⟩
      exact ⟨⟨fun s ↦ by simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hh s.castSucc,
        hc⟩, by simpa only [Fin.val_last, Fin.snoc_last] using hh (Fin.last τ.t.1)⟩
    · rintro ⟨⟨hh, hc⟩, hlast⟩
      refine ⟨fun s ↦ ?_, hc⟩
      by_cases hs : s.1 < τ.t.1
      · have hcast : Fin.castSucc (⟨s.1, hs⟩ : Fin τ.t.1) = s := Fin.ext rfl
        rw [← hcast, Fin.snoc_castSucc]; exact hh ⟨s.1, hs⟩
      · have hseq : s.1 = τ.t.1 := by omega
        have hlast_s : s = Fin.last τ.t.1 := Fin.ext hseq
        have hidx : (⟨s.1, Nat.lt_of_lt_of_le s.2 τ.t.2⟩ : Fin G.T) = τ.t := Fin.ext hseq
        rw [hidx, hlast_s, Fin.snoc_last]; exact hlast
  have hprob_eq : ∀ (ω : Omega G) (x : ↥G.EX) (z : ↥G.EZ),
      ω.AfterTV (.afterNoise τ.t (Fin.snoc τ.hist (x, z)) τ.chain) →
      G.subgameRealisationProbX τ η ω =
        η τ x * G.zeta z *
          G.subgameRealisationProbV (.afterNoise τ.t (Fin.snoc τ.hist (x, z)) τ.chain) η ω := by
    intro ω x z hω
    obtain ⟨hωX, hlast⟩ := (hAfter_iff ω x z).1 hω
    rw [subgameRealisationProbX_def, subgameRealisationProbV_afterNoise,
      G.filter_le_eq_insert_filter_lt τ.t, Finset.prod_insert (by simp),
      txNodeAt_eq_iff.2 ⟨rfl, hωX⟩, hlast]
    ring
  rw [subgameUtilityX_def, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun ω : Omega G ↦ ω.AfterTX τ)
    (t := (Finset.univ : Finset (↥G.EX × ↥G.EZ)))
    (g := fun ω ↦ ω.hist τ.t) (fun _ _ ↦ Finset.mem_univ _)
    (fun ω ↦ G.subgameRealisationProbX τ η ω * G.payoff S ω), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [subgameUtilityV_def, Finset.mul_sum, show
    (Finset.univ.filter fun ω : Omega G ↦ ω.AfterTX τ).filter (fun ω ↦ ω.hist τ.t = (x, z)) =
      Finset.univ.filter fun ω ↦
        ω.AfterTV (.afterNoise τ.t (Fin.snoc τ.hist (x, z)) τ.chain) from by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hAfter_iff ω x z).symm]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [hprob_eq ω x z (Finset.mem_filter.1 hω).2]; ring

private lemma subgameUtilityV_afterNoise_updateAtNode_self (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (p : ↥G.EX → ℝ) (xz : ↥G.EX × ↥G.EZ) (S : PricingSpace G) :
    G.subgameUtilityV (.afterNoise τ.t (Fin.snoc τ.hist xz) τ.chain)
        (updateAtNode ξ τ p) S =
      G.subgameUtilityV (.afterNoise τ.t (Fin.snoc τ.hist xz) τ.chain) ξ S := by
  simp only [subgameUtilityV_def]
  refine Finset.sum_congr rfl fun ω _ ↦ congrArg (· * G.payoff S ω) ?_
  simp only [subgameRealisationProbV_afterNoise]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hne : ω.txNodeAt s ≠ τ := fun heq ↦
    (Finset.mem_filter.1 hs).2.ne' (congrArg Fin.val (txNodeAt_eq_iff.1 heq).1)
  rw [updateAtNode_ne _ hne]

private lemma subgameUtilityV_root_eq_sum_subgameUtilityX (η : BehaviourStrategySpace G)
    (S : PricingSpace G) :
    G.subgameUtilityV .root η S =
      ∑ chain₁ : InfoChain G 1,
        G.probV .root (chain₁.cell ⟨0, zero_lt_one⟩) *
          G.subgameUtilityX ⟨⟨0, G.T_pos⟩, finZeroElim, chain₁⟩ η S := by
  classical
  have hAfter_iff : ∀ (ω : Omega G) (chain₁ : InfoChain G 1),
      ω.AfterTX ⟨⟨0, G.T_pos⟩, finZeroElim, chain₁⟩ ↔
        ω.chain.take (Nat.succ_le_of_lt (Nat.succ_pos G.T)) = chain₁ := by
    intro ω chain₁; rw [Omega.afterTX_iff]; constructor
    · rintro ⟨_, hc⟩
      exact InfoChain.ext (funext fun s ↦ by simpa only [InfoChain.take_cell] using hc s)
    · rintro rfl; exact ⟨fun s ↦ Fin.elim0 s, fun s ↦ by simp only [InfoChain.take_cell]⟩
  have hprob_eq : ∀ (ω : Omega G) (chain₁ : InfoChain G 1),
      G.realisationProb η ω =
        G.probV .root (chain₁.cell ⟨0, zero_lt_one⟩) *
          G.subgameRealisationProbX ⟨⟨0, G.T_pos⟩, finZeroElim, chain₁⟩ η ω := by
    intro ω chain₁
    have hcell_pos : 0 < ∑ j ∈ chain₁.cell ⟨0, zero_lt_one⟩, G.nu j :=
      G.nu_pos_of_mem_part 0 (chain₁.mem_part ⟨0, zero_lt_one⟩)
    rw [realisationProb_def, probV_root, subgameRealisationProbX_def,
      show Finset.univ.filter (fun s : Fin G.T ↦ (0 : ℕ) ≤ s.1) = Finset.univ from by ext; simp]
    dsimp only; rw [← mul_assoc, mul_div_cancel₀ _ hcell_pos.ne']
  rw [subgameUtilityV_root, expectedUtility_def, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Omega G))) (t := (Finset.univ : Finset (InfoChain G 1)))
    (g := fun ω ↦ ω.chain.take (Nat.succ_le_of_lt (Nat.succ_pos G.T)))
    (fun _ _ ↦ Finset.mem_univ _) (fun ω ↦ G.realisationProb η ω * G.payoff S ω)]
  refine Finset.sum_congr rfl fun chain₁ _ ↦ ?_
  rw [subgameUtilityX_def, Finset.mul_sum, show
    Finset.univ.filter (fun ω : Omega G ↦
      ω.chain.take (Nat.succ_le_of_lt (Nat.succ_pos G.T)) = chain₁) =
    Finset.univ.filter (fun ω : Omega G ↦ ω.AfterTX ⟨⟨0, G.T_pos⟩, finZeroElim, chain₁⟩)
    from by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hAfter_iff ω chain₁).symm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hprob_eq ω chain₁]; ring

private lemma subgameUtilityV_afterNoise_eq_sum_subgameUtilityX {t : Fin G.T}
    (ht : t.1 + 1 < G.T) (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ)
    (chain : InfoChain G (t.1 + 1)) (η : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.subgameUtilityV (.afterNoise t hist chain) η S =
      ∑ chain' : InfoChain G (t.1 + 2) with chain'.take (Nat.le_succ (t.1 + 1)) = chain,
        G.probV (.afterNoise t hist chain) (chain'.cell ⟨t.1 + 1, Nat.lt_succ_self (t.1 + 1)⟩) *
          G.subgameUtilityX ⟨⟨t.1 + 1, ht⟩, hist, chain'⟩ η S := by
  classical
  have htake_le : t.1 + 2 ≤ G.T + 1 := by omega
  have hAfter_iff : ∀ (ω : Omega G) (chain' : InfoChain G (t.1 + 2)),
      chain'.take (Nat.le_succ (t.1 + 1)) = chain ∧
        ω.AfterTX ⟨⟨t.1 + 1, ht⟩, hist, chain'⟩ ↔
        ω.AfterTV (.afterNoise t hist chain) ∧ ω.chain.take htake_le = chain' := by
    intro ω chain'; rw [Omega.afterTX_iff, Omega.afterTV_afterNoise]; constructor
    · rintro ⟨rfl, hh, hc⟩
      exact ⟨⟨hh, fun s ↦ by
        simpa only [InfoChain.take_cell] using hc ⟨s.1, Nat.lt_succ_of_lt s.2⟩⟩,
        InfoChain.ext (funext fun s ↦ by simpa only [InfoChain.take_cell] using hc s)⟩
    · rintro ⟨⟨hh, hc⟩, rfl⟩
      exact ⟨InfoChain.ext (funext fun s ↦ by simpa only [InfoChain.take_cell] using hc s),
        hh, fun s ↦ by simp⟩
  have hprob_eq : ∀ (ω : Omega G) (chain' : InfoChain G (t.1 + 2)),
      G.subgameRealisationProbV (.afterNoise t hist chain) η ω =
        G.probV (.afterNoise t hist chain) (chain'.cell ⟨t.1 + 1, Nat.lt_succ_self (t.1 + 1)⟩) *
          G.subgameRealisationProbX ⟨⟨t.1 + 1, ht⟩, hist, chain'⟩ η ω := by
    intro ω chain'
    have hcell_pos : 0 < ∑ j ∈ chain'.cell ⟨t.1 + 1, Nat.lt_succ_self (t.1 + 1)⟩, G.nu j :=
      G.nu_pos_of_mem_part (t.1 + 1) (chain'.mem_part ⟨t.1 + 1, Nat.lt_succ_self (t.1 + 1)⟩)
    rw [subgameRealisationProbV_afterNoise, probV_afterNoise, subgameRealisationProbX_def,
      show Finset.univ.filter (fun s : Fin G.T ↦ t.1 < s.1) =
        Finset.univ.filter (fun s : Fin G.T ↦ t.1 + 1 ≤ s.1) from by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    dsimp only; rw [← mul_assoc, mul_comm _ (G.nu ω.state / _), div_mul_div_cancel₀ hcell_pos.ne']
  rw [subgameUtilityV_def]
  let S₀ : Finset (Omega G) := Finset.univ.filter fun ω ↦ ω.AfterTV (.afterNoise t hist chain)
  have hmaps : ∀ ω ∈ S₀, ω.chain.take htake_le ∈
      Finset.univ.filter fun chain' : InfoChain G (t.1 + 2) ↦
        chain'.take (Nat.le_succ (t.1 + 1)) = chain := fun ω hω ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, InfoChain.ext (funext fun s ↦ by
      simpa only [InfoChain.take_cell] using
        ((Omega.afterTV_afterNoise ω t hist chain).1 (Finset.mem_filter.1 hω).2).2 s)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω ↦ ω.chain.take htake_le) hmaps
    (fun ω ↦ G.subgameRealisationProbV (.afterNoise t hist chain) η ω * G.payoff S ω)]
  refine Finset.sum_congr rfl fun chain' hchain' ↦ ?_
  have htake : chain'.take (Nat.le_succ (t.1 + 1)) = chain := (Finset.mem_filter.1 hchain').2
  rw [subgameUtilityX_def, Finset.mul_sum, show
    S₀.filter (fun ω : Omega G ↦ ω.chain.take htake_le = chain') =
      Finset.univ.filter (fun ω : Omega G ↦ ω.AfterTX ⟨⟨t.1 + 1, ht⟩, hist, chain'⟩) from by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀]
      exact ⟨fun ⟨h1, h2⟩ ↦ ((hAfter_iff ω chain').2 ⟨h1, h2⟩).2,
        fun hω ↦ (hAfter_iff ω chain').1 ⟨htake, hω⟩⟩]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hprob_eq ω chain']; ring

/-- **Subgame optimality of perturbed fixed points** (Lemma `lemma:subgame_optimal`, stated for
arbitrary `ε : ℝ`): any fixed point `(ξ^ε, μ^ε) ∈ Ξ^ε × ℳ` of `F^ε` makes `ξ^ε` subgame
optimal in `Ξ^ε` given `S^{μ^ε}`. -/
theorem lemma_subgame_optimal {ε : ℝ} {p : BehaviourStrategySpace G × BeliefSpace G}
    (hp : p ∈ XiEps G ε ×ˢ BeliefSet G) (hfix : p ∈ G.perturbedCorr ε p) :
    G.IsSubgameOptimalOn (XiEps G ε) p.1 (G.pricingOfBelief p.2) := by
  rcases p with ⟨ξStar, μStar⟩
  set S : PricingSpace G := G.pricingOfBelief μStar
  have hloc : ∀ τ : TXNode G, ξStar τ ∈ G.bestReplyNode ε τ (ξStar, μStar) :=
    (mem_perturbedCorr_iff.1 hfix).1
  refine isSubgameOptimalOn_iff.2 ⟨hp.1, fun τ ξ hξ ↦ ?_⟩
  have hξ_mem : ξ ∈ Xi G := XiEps_subset_Xi G ε hξ
  have hstep : ∀ (m : ℕ) (τ₀ : TVNode G), G.T - G.tvLevel τ₀ ≤ m →
      G.subgameUtilityV τ₀ ξ S ≤ G.subgameUtilityV τ₀ ξStar S := by
    intro m
    induction m with
    | zero =>
      intro τ₀ hm
      cases τ₀ with
      | root =>
        simp only [tvLevel, Nat.sub_zero, Nat.le_zero] at hm
        exact absurd hm G.T_pos.ne'
      | afterNoise t hist chain =>
        simp only [tvLevel, Nat.le_zero] at hm
        have hempty : Finset.univ.filter (fun s : Fin G.T ↦ t.1 < s.1) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun s _ ↦ by omega
        simp only [subgameUtilityV_def, subgameRealisationProbV_afterNoise, hempty,
          Finset.prod_empty, mul_one, le_rfl]
    | succ m ih =>
      intro τ₀ hm
      by_cases hm' : G.T - G.tvLevel τ₀ ≤ m
      · exact ih τ₀ hm'
      have hX_le : ∀ τ' : TXNode G, τ'.t.1 = G.tvLevel τ₀ →
          G.subgameUtilityX τ' ξ S ≤ G.subgameUtilityX τ' ξStar S := by
        intro τ' hτ'
        have hV_le : ∀ xz : ↥G.EX × ↥G.EZ,
            G.subgameUtilityV (.afterNoise τ'.t (Fin.snoc τ'.hist xz) τ'.chain) ξ S ≤
              G.subgameUtilityV (.afterNoise τ'.t (Fin.snoc τ'.hist xz) τ'.chain) ξStar S :=
          fun xz ↦ ih _ (by simp only [tvLevel]; omega)
        have hstep1a :
            G.subgameUtilityX τ' ξ S ≤ G.subgameUtilityX τ' (updateAtNode ξStar τ' (ξ τ')) S := by
          rw [G.subgameUtilityX_eq_sum_subgameUtilityV,
            G.subgameUtilityX_eq_sum_subgameUtilityV]
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
          rw [G.subgameUtilityV_afterNoise_updateAtNode_self, updateAtNode_self]
          exact mul_le_mul_of_nonneg_left (hV_le (x, z))
            (mul_nonneg (((mem_Xi_iff_forall.1 hξ_mem) τ').1 x) (G.zeta_pos z).le)
        have hstep1b :
            G.subgameUtilityX τ' (updateAtNode ξStar τ' (ξ τ')) S ≤
              G.subgameUtilityX τ' ξStar S := by
          have hq : ξ τ' ∈ simplexEps G ε :=
            mem_simplexEps_iff.2 ⟨(mem_Xi_iff.1 hξ_mem) τ', (mem_XiEps_iff.1 hξ).2 τ'⟩
          have hself : updateAtNode ξStar τ' (ξStar τ') = ξStar := by
            ext τ'' x; by_cases h : τ'' = τ' <;> simp [h]
          simpa only [hself] using (mem_bestReplyNode_iff.1 (hloc τ')).2 (ξ τ') hq
        exact hstep1a.trans hstep1b
      cases τ₀ with
      | root =>
        rw [G.subgameUtilityV_root_eq_sum_subgameUtilityX,
          G.subgameUtilityV_root_eq_sum_subgameUtilityX]
        exact Finset.sum_le_sum fun chain₁ _ ↦ mul_le_mul_of_nonneg_left (hX_le _ rfl)
          (G.probV_pos_of_mem .root _ (chain₁.last_nonempty zero_lt_one)).le
      | afterNoise t hist chain =>
        have ht : t.1 + 1 < G.T := by simp only [tvLevel] at hm hm'; omega
        rw [G.subgameUtilityV_afterNoise_eq_sum_subgameUtilityX ht,
          G.subgameUtilityV_afterNoise_eq_sum_subgameUtilityX ht]
        exact Finset.sum_le_sum fun chain' _ ↦ mul_le_mul_of_nonneg_left (hX_le _ rfl)
          (G.probV_pos_of_mem _ _ (chain'.last_nonempty (Nat.succ_pos (t.1 + 1)))).le
  exact hstep G.T τ (Nat.sub_le _ _)

end SubgameOptimality

section SequentialAndKyleEquilibrium

variable (G : DiscreteKyleGame)

/-- **Limit extraction for sequential Kyle equilibrium** (unnumbered Lemma in Section 2.4):
extracting a subsequence of perturbed fixed points `(ξ^{ε_n}, μ^{ε_n})` with `ε_n ↓ 0`
converging to a sequential Kyle equilibrium `(ξ⋆, μ⋆)`. -/
theorem lemma_sequential_equilibrium_limit :
    ∃ (ε : ℕ → ℝ) (ξs : ℕ → BehaviourStrategySpace G) (μs : ℕ → BeliefSpace G)
      (ξStar : BehaviourStrategySpace G) (μStar : BeliefSpace G),
      (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, (ξs n, μs n) ∈ XiEps G (ε n) ×ˢ BeliefSet G) ∧
      (∀ n, (ξs n, μs n) ∈ G.perturbedCorr (ε n) (ξs n, μs n)) ∧
      Tendsto (fun n ↦ (ξs n, μs n)) atTop (𝓝 (ξStar, μStar)) ∧
      G.IsSequentialKyleEquilibrium ξStar μStar := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + (Fintype.card ↥G.EX : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ n : ℕ, δ n * (Fintype.card ↥G.EX : ℝ) < 1 := fun n ↦ by
    dsimp [δ]; rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose pts hpts_mem hpts_fix using fun n : ℕ ↦ G.lemma_fixed_point (hδ_pos n) (hδ_lt n)
  obtain ⟨⟨ξStar, μStar⟩, ⟨hξStar, hμStar⟩, φ, hφ_mono, hlim⟩ :=
    ((isCompact_Xi G).prod (isCompact_BeliefSet G)).tendsto_subseq
      (fun n ↦ ⟨XiEps_subset_Xi G (δ n) (hpts_mem n).1, (hpts_mem n).2⟩)
  let ε : ℕ → ℝ := fun k ↦ δ (φ k)
  let ξs : ℕ → BehaviourStrategySpace G := fun k ↦ (pts (φ k)).1
  let μs : ℕ → BeliefSpace G := fun k ↦ (pts (φ k)).2
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ hδ_pos (φ k)
  have hε_anti : Antitone ε := fun a b hab ↦ one_div_le_one_div_of_le (by positivity)
    (by linarith [show (φ a : ℝ) ≤ (φ b : ℝ) from by exact_mod_cast hφ_mono.monotone hab])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (squeeze_zero (fun n ↦ (hδ_pos n).le)
      (fun n ↦ one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ↥G.EX)]))
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
  have hcons : G.IsConsistentBelief ξStar μStar := by
    refine isConsistentBelief_iff.2 ⟨hξStar, hμStar, ξs, μs,
      fun k ↦ XiEps_subset_XiZero (hε_pos k) (hpts_mem (φ k)).1, fun k ↦ ?_, hlim⟩
    have hmem_cb : μs k ∈ G.consistentBeliefSet (ξs k) :=
      (mem_perturbedCorr_iff.1 (hpts_fix (φ k))).2
    rw [G.consistentBeliefSet_eq_singleton (hε_pos k) (hpts_mem (φ k)).1,
      Set.mem_singleton_iff] at hmem_cb
    rw [hmem_cb]
    exact G.isRationalBelief_bayesBelief (XiEps_subset_XiZero (hε_pos k) (hpts_mem (φ k)).1)
  have hsub : G.IsSubgameOptimal ξStar (G.pricingOfBelief μStar) := by
    refine isSubgameOptimal_iff.2 (isSubgameOptimalOn_iff.2 ⟨hξStar, fun τ ξTilde hξTilde ↦ ?_⟩)
    let K : ℝ := (Fintype.card ↥G.EX : ℝ)
    let ξTildes : ℕ → BehaviourStrategySpace G :=
      fun k τ' x ↦ ε k + (1 - K * ε k) * ξTilde τ' x
    have hξTildes_mem : ∀ k, ξTildes k ∈ XiEps G (ε k) := by
      intro k
      have hk_lt : K * ε k < 1 := by simpa [K, ε, mul_comm] using hδ_lt (φ k)
      have hterm : ∀ τ' x, 0 ≤ (1 - K * ε k) * ξTilde τ' x := fun τ' x ↦
        mul_nonneg (sub_nonneg.2 hk_lt.le) (((mem_Xi_iff_forall.1 hξTilde) τ').1 x)
      refine mem_XiEps_iff.2 ⟨mem_Xi_iff.2 fun τ' ↦ mem_probSimplex_iff.2
        ⟨fun x ↦ add_nonneg (hε_pos k).le (hterm τ' x), ?_⟩,
        fun τ' x ↦ le_add_of_nonneg_right (hterm τ' x)⟩
      simp only [ξTildes, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, ((mem_Xi_iff_forall.1 hξTilde) τ').2, mul_one]
      change K * ε k + (1 - K * ε k) = 1; ring
    have hle_k : ∀ k, G.subgameUtilityV τ (ξTildes k) (G.pricingOfBelief (μs k)) ≤
        G.subgameUtilityV τ (ξs k) (G.pricingOfBelief (μs k)) := fun k ↦
      (isSubgameOptimalOn_iff.1
        (G.lemma_subgame_optimal (hpts_mem (φ k)) (hpts_fix (φ k)))).2 τ (ξTildes k)
        (hξTildes_mem k)
    have hξTildes_lim : Tendsto ξTildes atTop (𝓝 ξTilde) := by
      rw [tendsto_pi_nhds]; intro τ'; rw [tendsto_pi_nhds]; intro x
      simpa using hε_lim.add (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := K)).mul hε_lim)).mul (tendsto_const_nhds (x := ξTilde τ' x)))
    have hlim_lhs : Tendsto (fun k ↦ G.subgameUtilityV τ (ξTildes k) (G.pricingOfBelief (μs k)))
        atTop (𝓝 (G.subgameUtilityV τ ξTilde (G.pricingOfBelief μStar))) :=
      (G.continuous_subgameUtilityV_pricingOfBelief τ).continuousAt.tendsto.comp
        (hξTildes_lim.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hlim))
    have hlim_rhs : Tendsto (fun k ↦ G.subgameUtilityV τ (ξs k) (G.pricingOfBelief (μs k)))
        atTop (𝓝 (G.subgameUtilityV τ ξStar (G.pricingOfBelief μStar))) :=
      (G.continuous_subgameUtilityV_pricingOfBelief τ).continuousAt.tendsto.comp hlim
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_k)
  refine ⟨ε, ξs, μs, ξStar, μStar, hε_pos, hε_anti, hε_lim, fun k ↦ hpts_mem (φ k),
    fun k ↦ hpts_fix (φ k), hlim, isSequentialKyleEquilibrium_iff.2 ⟨hξStar, hμStar, hsub, hcons⟩⟩

/-- **Existence of sequential Kyle equilibria** (Theorem `theorem:sequential_Kyle_equilibrium`):
every finite discrete-time Kyle game has a sequential Kyle equilibrium. -/
theorem theorem_sequential_Kyle_equilibrium :
    ∃ (ξStar : BehaviourStrategySpace G) (μStar : BeliefSpace G),
      G.IsSequentialKyleEquilibrium ξStar μStar := by
  obtain ⟨_, _, _, ξStar, μStar, _, _, _, _, _, _, hseq⟩ := G.lemma_sequential_equilibrium_limit
  exact ⟨ξStar, μStar, hseq⟩

/-- Every sequential Kyle equilibrium `(ξ⋆, μ⋆)` induces a Kyle equilibrium `(ξ⋆, S^{μ⋆})`. -/
theorem isKyleEquilibrium_of_isSequentialKyleEquilibrium {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} (hseq : G.IsSequentialKyleEquilibrium ξ μ) :
    G.IsKyleEquilibrium ξ (G.pricingOfBelief μ) := by
  rcases isSequentialKyleEquilibrium_iff.1 hseq with ⟨hξ, hμ, hsub, hcons⟩
  have hS : G.pricingOfBelief μ ∈ PricingSet G := pricingOfBelief_mem_PricingSet hμ
  have hrat : G.IsRationalBelief ξ μ := G.isRationalBelief_of_isConsistentBelief hcons
  refine isKyleEquilibrium_iff.2 ⟨hξ, hS, fun ξ' hξ' ↦ ?_, isRationalPricing_iff.2 ⟨hS, ?_⟩⟩
  · simpa only [subgameUtilityV_root] using
      (isSubgameOptimalOn_iff.1 (isSubgameOptimal_iff.1 hsub)).2 .root ξ' hξ'
  · intro t y hy
    simp only [pricingOfBelief_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(isRationalBelief_iff.1 hrat).2 t y i hy]

/-- **Existence of Kyle equilibria** (Theorem `theorem:discrete_trade`): every finite
discrete-time Kyle game has a Kyle equilibrium. -/
theorem theorem_discrete_trade :
    ∃ (ξStar : BehaviourStrategySpace G) (SStar : PricingSpace G),
      G.IsKyleEquilibrium ξStar SStar := by
  obtain ⟨ξStar, μStar, hseq⟩ := G.theorem_sequential_Kyle_equilibrium
  exact ⟨ξStar, G.pricingOfBelief μStar, G.isKyleEquilibrium_of_isSequentialKyleEquilibrium hseq⟩

end SequentialAndKyleEquilibrium

end DiscreteKyleGame

end Papers.arxiv_2312_00904
