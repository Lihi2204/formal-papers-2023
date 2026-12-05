module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.SimplexMethod
public import Papers.arxiv_2309_14034.PolicyIteration

import Mathlib.Tactic.Linarith

/-!
# Linear Programming Formulation and Policy-Iteration-to-Simplex Connection

This module formalizes the reduction from finite bipartite-graph Markov decision processes (`MDP`)
to standard-form linear programs and proves Theorem 5 from Disser
and Mosis (`arXiv:2309.14034v1`, Section 2, `main_arXiv.tex:239-255`), under standard Lean axioms.

## Main declarations

* `randTransientMatrix`, `randToAgentMatrix`, `isAbsorbingBlock_randTransientMatrix`,
  `randAbsorptionMatrix`, `randAbsorptionMatrix_nonneg`, `randAbsorptionMatrix_row_sum`,
  `policyValue_inr_eq_randAbsorption_mulVec`.
* `NonSinkVA`, `NonSinkEdge`, `card_nonSinkVA`, `card_nonSinkVA_le`, `card_nonSinkEdge_le`,
  `mdpMatrix`, `mdpRhs`, `mdpCost`.
* `policyBasis`, `policyBasis_injective`, `isLPBasis_policyBasis`,
  `isNondegenerateBasis_policyBasis`, `simplexDual_policyBasis`, `simplexReducedCost_policyBasis`,
  `dotProduct_basicSolution_policyBasis`.
* `exists_weakUnichain_of_isFeasibleBasis`, `isNondegenerateBasis_of_isFeasibleBasis`.
* `isEnteringVar_policyBasis_iff`, `isSimplexPivot_policyBasis_iff`,
  `isBlandSimplexPivot_policyBasis_iff`, `isDantzigSimplexPivot_policyBasis_iff`,
  `isLargestIncreaseSimplexPivot_policyBasis_iff`, `isCombinedSimplexPivot_policyBasis_iff`,
  `mdp_piRun_to_simplexRun`, `simplexRun_to_mdp_piRun`, `mdp_piRun_combined_to_simplexRun`.

## Source correspondence

* `main_arXiv.tex` (`\label{thm:the connection}`, lines 239-255):
  LP formulation eliminating randomization vertices, nondegeneracy of all feasible bases, reduced
  cost and objective equivalence, and 1-to-1 correspondence between policy iteration and simplex
  pivots and runs for Bland, Dantzig, Largest Increase, and Combined pivot rules.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory Filter Set TauCeti.Probability
open scoped BigOperators Matrix

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Eliminating Randomization Vertices -/

section RandElimination

variable {VA VR : Type*} [Fintype VA] [Fintype VR]

/-- Transition submatrix `Q_R` between randomization vertices `VR`. -/
def randTransientMatrix (G : MDP VA VR) : Matrix VR VR ℝ :=
  Matrix.of fun r₁ r₂ ↦ G.prob r₁ (Sum.inr r₂)

/-- Definitional equality for `randTransientMatrix`. -/
theorem randTransientMatrix_def (G : MDP VA VR) :
    randTransientMatrix G = Matrix.of fun r₁ r₂ ↦ G.prob r₁ (Sum.inr r₂) := by
  rfl

/-- Entrywise evaluation of `randTransientMatrix`. -/
@[simp, grind =]
theorem randTransientMatrix_apply (G : MDP VA VR) (r₁ r₂ : VR) :
    randTransientMatrix G r₁ r₂ = G.prob r₁ (Sum.inr r₂) := by
  rfl

/-- Transition matrix `R_R` from randomization vertices `VR` to agent vertices `VA`. -/
def randToAgentMatrix (G : MDP VA VR) : Matrix VR VA ℝ :=
  Matrix.of fun r w ↦ G.prob r (Sum.inl w)

/-- Definitional equality for `randToAgentMatrix`. -/
theorem randToAgentMatrix_def (G : MDP VA VR) :
    randToAgentMatrix G = Matrix.of fun r w ↦ G.prob r (Sum.inl w) := by
  rfl

/-- Entrywise evaluation of `randToAgentMatrix`. -/
@[simp, grind =]
theorem randToAgentMatrix_apply (G : MDP VA VR) (r : VR) (w : VA) :
    randToAgentMatrix G r w = G.prob r (Sum.inl w) := by
  rfl

/-- The absorption probability matrix `(1 - Q_R)⁻¹ * R_R` from randomization vertices to agent
vertices. -/
noncomputable def randAbsorptionMatrix [DecidableEq VR] (G : MDP VA VR) : Matrix VR VA ℝ :=
  (1 - randTransientMatrix G)⁻¹ * randToAgentMatrix G

/-- Definitional equality for `randAbsorptionMatrix`. -/
theorem randAbsorptionMatrix_def [DecidableEq VR] (G : MDP VA VR) :
    randAbsorptionMatrix G = (1 - randTransientMatrix G)⁻¹ * randToAgentMatrix G := by
  rfl

private lemma randTransientMatrix_pow_le_policyMatrix_pow [DecidableEq VA] [DecidableEq VR]
    (G : MDP VA VR) (π : Policy G) (t : ℕ) (r₁ r₂ : VR) :
    ((randTransientMatrix G) ^ t) r₁ r₂ ≤ ((G.policyMatrix π) ^ t) (Sum.inr r₁) (Sum.inr r₂) := by
  induction t generalizing r₁ with
  | zero =>
    by_cases h : r₁ = r₂ <;> simp [h]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    have hnonneg : 0 ≤ ∑ w : VA, G.policyMatrix π (Sum.inr r₁) (Sum.inl w) *
        ((G.policyMatrix π) ^ t) (Sum.inl w) (Sum.inr r₂) :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg
        ((G.isStochasticMatrix_policyMatrix π).nonneg _ _)
        ((Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π) t).nonneg _ _)
    refine le_add_of_nonneg_of_le hnonneg (Finset.sum_le_sum fun r' _ ↦ ?_)
    rw [randTransientMatrix_apply, MDP.policyMatrix_inr]
    exact mul_le_mul_of_nonneg_left (ih r') (G.prob_nonneg r₁ (Sum.inr r'))

/-- Whenever `G` admits a weak unichain policy, `(randTransientMatrix G, randToAgentMatrix G)`
is a canonical `Matrix.IsAbsorbingBlock`. -/
theorem isAbsorbingBlock_randTransientMatrix [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR}
    (h_ex : ∃ π : Policy G, G.IsWeakUnichain π) :
    Matrix.IsAbsorbingBlock (randTransientMatrix G) (randToAgentMatrix G) := by
  obtain ⟨π, hπ⟩ := h_ex
  obtain ⟨s, _, hreach⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  refine (Matrix.isAbsorbingBlock_iff _ _).mpr ⟨?_, fun r ↦ ?_⟩
  · refine (Matrix.isStochasticMatrix_fromBlocks_iff _ _).mpr
      ⟨fun _ _ ↦ G.prob_nonneg _ _, fun _ _ ↦ G.prob_nonneg _ _, fun r ↦ ?_⟩
    have hsum := G.prob_sum_one r
    rw [Fintype.sum_sum_type] at hsum
    simpa [add_comm] using hsum
  · obtain ⟨t, ht⟩ := hreach (Sum.inr r)
    refine ⟨t, ?_⟩
    have hpow_st := Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π) t
    have hsum_all := hpow_st.row_sum (Sum.inr r)
    rw [Fintype.sum_sum_type] at hsum_all
    have hs_le : ((G.policyMatrix π) ^ t) (Sum.inr r) (Sum.inl s) ≤
        ∑ w : VA, ((G.policyMatrix π) ^ t) (Sum.inr r) (Sum.inl w) :=
      Finset.single_le_sum (fun w _ ↦ hpow_st.nonneg _ _) (Finset.mem_univ s)
    have hle : ∑ r' : VR, ((randTransientMatrix G) ^ t) r r' ≤
        ∑ r' : VR, ((G.policyMatrix π) ^ t) (Sum.inr r) (Sum.inr r') :=
      Finset.sum_le_sum fun r' _ ↦ randTransientMatrix_pow_le_policyMatrix_pow G π t r r'
    linarith

/-- Every entry of `randAbsorptionMatrix G` is nonnegative when `G` admits a weak unichain
policy. -/
theorem randAbsorptionMatrix_nonneg [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR}
    (h_ex : ∃ π : Policy G, G.IsWeakUnichain π) (r : VR) (w : VA) :
    0 ≤ randAbsorptionMatrix G r w :=
  (isAbsorbingBlock_randTransientMatrix h_ex).inv_one_sub_mul_nonneg r w

/-- Every row of `randAbsorptionMatrix G` sums to `1` when `G` admits a weak unichain policy. -/
theorem randAbsorptionMatrix_row_sum [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR}
    (h_ex : ∃ π : Policy G, G.IsWeakUnichain π) (r : VR) :
    ∑ w : VA, randAbsorptionMatrix G r w = 1 := by
  have h1 := congrFun (isAbsorbingBlock_randTransientMatrix h_ex).inv_one_sub_mul_mulVec_one r
  simpa [randAbsorptionMatrix_def, Matrix.mulVec, dotProduct] using h1

/-- Randomization-vertex policy values equal `randAbsorptionMatrix G` times agent-vertex policy
values for every weak unichain policy `π`. -/
theorem policyValue_inr_eq_randAbsorption_mulVec [DecidableEq VA] [DecidableEq VR]
    {G : MDP VA VR} {π : Policy G} (hπ : G.IsWeakUnichain π) :
    (fun r ↦ G.policyValue π (Sum.inr r)) =
      randAbsorptionMatrix G *ᵥ (fun w ↦ G.policyValue π (Sum.inl w)) := by
  have hQR := isAbsorbingBlock_randTransientMatrix ⟨π, hπ⟩
  have hbell := G.satisfiesBellman_policyValue hπ
  let valR : VR → ℝ := fun r ↦ G.policyValue π (Sum.inr r)
  let valA : VA → ℝ := fun w ↦ G.policyValue π (Sum.inl w)
  have hsys : (1 - randTransientMatrix G) *ᵥ valR = randToAgentMatrix G *ᵥ valA := by
    ext r
    have hrand : valR r = ∑ v ∈ G.outNeighbors (Sum.inr r), G.prob r v * G.policyValue π v :=
      hbell.rand_eq r
    have hsum_all : ∑ v ∈ G.outNeighbors (Sum.inr r), G.prob r v * G.policyValue π v =
        ∑ v : VA ⊕ VR, G.prob r v * G.policyValue π v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      rw [G.mem_outNeighbors_inr] at hv
      simp [G.prob_eq_zero_of_notMem r v hv]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, randToAgentMatrix_apply, randTransientMatrix_apply]
    have hvalR : valR r = ∑ w : VA, G.prob r (Sum.inl w) * valA w +
        ∑ r' : VR, G.prob r (Sum.inr r') * valR r' := by
      simpa [Fintype.sum_sum_type, valA, valR] using hrand.trans hsum_all
    rw [hvalR]
    ring
  calc valR = ((1 - randTransientMatrix G)⁻¹ * (1 - randTransientMatrix G)) *ᵥ valR := by
        rw [hQR.inv_mul_one_sub, Matrix.one_mulVec]
    _ = (1 - randTransientMatrix G)⁻¹ *ᵥ ((1 - randTransientMatrix G) *ᵥ valR) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = randAbsorptionMatrix G *ᵥ valA := by
        rw [hsys, Matrix.mulVec_mulVec, randAbsorptionMatrix_def]

end RandElimination

/-! ### Part 2: LP Data (`NonSinkVA`, `NonSinkEdge`, `mdpMatrix`, `mdpRhs`, `mdpCost`) -/

section LPData

/-- Agent vertices other than the sink `s`. -/
@[expose] def NonSinkVA (VA : Type*) (s : VA) : Type _ :=
  {u : VA // u ≠ s}

/-- Definitional equality for `NonSinkVA`. -/
theorem nonSinkVA_def (VA : Type*) (s : VA) :
    NonSinkVA VA s = {u : VA // u ≠ s} := by
  rfl

instance instFintypeNonSinkVA {VA : Type*} [Fintype VA] [DecidableEq VA] (s : VA) :
    Fintype (NonSinkVA VA s) :=
  inferInstanceAs (Fintype {u : VA // u ≠ s})

instance instDecidableEqNonSinkVA {VA : Type*} [DecidableEq VA] (s : VA) :
    DecidableEq (NonSinkVA VA s) :=
  inferInstanceAs (DecidableEq {u : VA // u ≠ s})

/-- Exact cardinality of `NonSinkVA VA s`. -/
theorem card_nonSinkVA {VA : Type*} [Fintype VA] [DecidableEq VA] (s : VA) :
    Fintype.card (NonSinkVA VA s) = Fintype.card VA - 1 := by
  have hcard : Fintype.card (NonSinkVA VA s) = (Finset.univ.erase s).card :=
    Finset.card_bij (fun (u : NonSinkVA VA s) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]

/-- Upper bound on the number of LP rows. -/
theorem card_nonSinkVA_le {VA : Type*} [Fintype VA] [DecidableEq VA] (s : VA) :
    Fintype.card (NonSinkVA VA s) ≤ Fintype.card VA := by
  rw [card_nonSinkVA]
  exact Nat.sub_le _ _

/-- Agent edges whose source vertex is not the sink `s`. -/
@[expose] def NonSinkEdge {VA VR : Type*} [Fintype VA] [Fintype VR] (G : MDP VA VR)
    (s : VA) : Type _ :=
  {e : G.AgentEdge // e.1.1 ≠ s}

/-- Definitional equality for `NonSinkEdge`. -/
theorem nonSinkEdge_def {VA VR : Type*} [Fintype VA] [Fintype VR] (G : MDP VA VR) (s : VA) :
    NonSinkEdge G s = {e : G.AgentEdge // e.1.1 ≠ s} := by
  rfl

noncomputable instance instFintypeNonSinkEdge {VA VR : Type*} [Fintype VA] [Fintype VR]
    [DecidableEq VA] (G : MDP VA VR) (s : VA) : Fintype (NonSinkEdge G s) :=
  inferInstanceAs (Fintype {e : G.AgentEdge // e.1.1 ≠ s})

instance instDecidableEqNonSinkEdge {VA VR : Type*} [Fintype VA] [Fintype VR]
    [DecidableEq VA] [DecidableEq VR] (G : MDP VA VR) (s : VA) :
    DecidableEq (NonSinkEdge G s) :=
  inferInstanceAs (DecidableEq {e : G.AgentEdge // e.1.1 ≠ s})

/-- Upper bound on the number of LP variables. -/
theorem card_nonSinkEdge_le {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (s : VA) :
    Fintype.card (NonSinkEdge G s) ≤ Fintype.card G.AgentEdge :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Right-hand side vector `b = 1` of the MDP linear program. -/
def mdpRhs (VA : Type*) (s : VA) : NonSinkVA VA s → ℝ :=
  fun _ ↦ 1

/-- Definitional equality for `mdpRhs`. -/
theorem mdpRhs_def (VA : Type*) (s : VA) :
    mdpRhs VA s = fun _ ↦ 1 := by
  rfl

/-- Entrywise evaluation of `mdpRhs`. -/
@[simp, grind =]
theorem mdpRhs_apply (VA : Type*) (s : VA) (i : NonSinkVA VA s) :
    mdpRhs VA s i = 1 := by
  rfl

/-- Objective coefficient vector `c` of the MDP linear program, assigning reward `r(e)` to each
non-sink agent edge `e`. -/
def mdpCost {VA VR : Type*} [Fintype VA] [Fintype VR] (G : MDP VA VR) (s : VA) :
    NonSinkEdge G s → ℝ :=
  fun e ↦ G.reward e.1.1.1 e.1.1.2

/-- Definitional equality for `mdpCost`. -/
theorem mdpCost_def {VA VR : Type*} [Fintype VA] [Fintype VR] (G : MDP VA VR) (s : VA) :
    mdpCost G s = fun e ↦ G.reward e.1.1.1 e.1.1.2 := by
  rfl

/-- Entrywise evaluation of `mdpCost`. -/
@[simp, grind =]
theorem mdpCost_apply {VA VR : Type*} [Fintype VA] [Fintype VR] (G : MDP VA VR) (s : VA)
    (e : NonSinkEdge G s) :
    mdpCost G s e = G.reward e.1.1.1 e.1.1.2 := by
  rfl

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- Constraint matrix `A` of the MDP linear program after eliminating randomization vertices. -/
noncomputable def mdpMatrix (G : MDP VA VR) (s : VA) :
    Matrix (NonSinkVA VA s) (NonSinkEdge G s) ℝ :=
  Matrix.of fun i e ↦
    (if i.1 = e.1.1.1 then (1 : ℝ) else 0) -
      match e.1.1.2 with
      | Sum.inl w => if i.1 = w then (1 : ℝ) else 0
      | Sum.inr r => randAbsorptionMatrix G r i.1

/-- Definitional equality for `mdpMatrix`. -/
theorem mdpMatrix_def (G : MDP VA VR) (s : VA) :
    mdpMatrix G s = Matrix.of fun i e ↦
      (if i.1 = e.1.1.1 then (1 : ℝ) else 0) -
        match e.1.1.2 with
        | Sum.inl w => if i.1 = w then (1 : ℝ) else 0
        | Sum.inr r => randAbsorptionMatrix G r i.1 := by
  rfl

/-- Entrywise evaluation of `mdpMatrix`. -/
@[simp, grind =]
theorem mdpMatrix_apply (G : MDP VA VR) (s : VA) (i : NonSinkVA VA s) (e : NonSinkEdge G s) :
    mdpMatrix G s i e =
      (if i.1 = e.1.1.1 then (1 : ℝ) else 0) -
        match e.1.1.2 with
        | Sum.inl w => if i.1 = w then (1 : ℝ) else 0
        | Sum.inr r => randAbsorptionMatrix G r i.1 := by
  rfl

end LPData

/-! ### Part 3: Policy Basis, Nondegeneracy, Dual Multipliers, and Reduced Costs -/

section PolicyBasis

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

private lemma sum_nonSinkVA_add (s : VA) (f : VA → ℝ) :
    (∑ u : NonSinkVA VA s, f u.1) + f s = ∑ w : VA, f w := by
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ s)]
  congr 1
  refine Finset.sum_bij (fun (u : NonSinkVA VA s) _ ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- LP basis `B(π)` corresponding to a policy `π`, consisting of the outgoing edges `(u, π u)`
at all non-sink agent vertices `u ≠ s`. -/
noncomputable def policyBasis (G : MDP VA VR) (s : VA) (π : Policy G) :
    Finset (NonSinkEdge G s) :=
  Finset.univ.filter fun e ↦ e.1.1.2 = π e.1.1.1

/-- Definitional equality for `policyBasis`. -/
theorem policyBasis_def (G : MDP VA VR) (s : VA) (π : Policy G) :
    policyBasis G s π = Finset.univ.filter fun e ↦ e.1.1.2 = π e.1.1.1 := by
  rfl

/-- Membership characterization for `policyBasis`. -/
@[simp, grind =]
theorem mem_policyBasis_iff (G : MDP VA VR) (s : VA) (π : Policy G) (e : NonSinkEdge G s) :
    e ∈ policyBasis G s π ↔ e.1.1.2 = π e.1.1.1 := by
  simp [policyBasis]

private def edgeTail {G : MDP VA VR} {s : VA} (e : NonSinkEdge G s) : NonSinkVA VA s :=
  ⟨e.1.1.1, e.2⟩

private def policyBasisEdge {G : MDP VA VR} {s : VA} (π : Policy G) (u : NonSinkVA VA s) :
    NonSinkEdge G s :=
  ⟨⟨(u.1, π u.1), π.mem_agentEdges u.1⟩, u.2⟩

private lemma policyBasisEdge_mem {G : MDP VA VR} {s : VA} (π : Policy G) (u : NonSinkVA VA s) :
    policyBasisEdge π u ∈ policyBasis G s π :=
  (mem_policyBasis_iff G s π _).mpr rfl

private def policyBasisEquiv {G : MDP VA VR} {s : VA} (π : Policy G) :
    NonSinkVA VA s ≃ policyBasis G s π where
  toFun u := ⟨policyBasisEdge π u, policyBasisEdge_mem π u⟩
  invFun e := edgeTail e.1
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl ((mem_policyBasis_iff G s π e.1).mp e.2).symm

/-- When `s` is a sink of `G`, the map `π ↦ policyBasis G s π` is injective. -/
theorem policyBasis_injective {G : MDP VA VR} {s : VA} (hs : G.IsSink s) :
    Function.Injective (policyBasis G s) := by
  intro π₁ π₂ hEq
  ext w
  by_cases hws : w = s
  · subst hws
    rw [π₁.apply_sink hs, π₂.apply_sink hs]
  · let e : NonSinkEdge G s := ⟨⟨(w, π₁ w), π₁.mem_agentEdges w⟩, hws⟩
    have hm₁ : e ∈ policyBasis G s π₁ := (mem_policyBasis_iff G s π₁ e).mpr rfl
    have hm₂ : e ∈ policyBasis G s π₂ := hEq ▸ hm₁
    exact (mem_policyBasis_iff G s π₂ e).mp hm₂

private noncomputable def agentReducedMatrix (G : MDP VA VR) (s : VA) (π : Policy G) :
    Matrix (NonSinkVA VA s) (NonSinkVA VA s) ℝ :=
  Matrix.of fun u v ↦
    match π u.1 with
    | Sum.inl w => if w = v.1 then 1 else 0
    | Sum.inr r => randAbsorptionMatrix G r v.1

private noncomputable def agentSinkColMatrix (G : MDP VA VR) (s : VA) (π : Policy G) :
    Matrix (NonSinkVA VA s) Unit ℝ :=
  Matrix.of fun u _ ↦
    match π u.1 with
    | Sum.inl w => if w = s then 1 else 0
    | Sum.inr r => randAbsorptionMatrix G r s

private lemma isAbsorbingBlock_agentReducedMatrix {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) :
    Matrix.IsAbsorbingBlock (agentReducedMatrix G s π) (agentSinkColMatrix G s π) := by
  let Q_A := agentReducedMatrix G s π
  let R_A := agentSinkColMatrix G s π
  let M : Matrix (NonSinkVA VA s ⊕ Unit) (NonSinkVA VA s ⊕ Unit) ℝ :=
    Matrix.fromBlocks Q_A R_A 0 1
  have hStoch : IsStochasticMatrix M := by
    refine (Matrix.isStochasticMatrix_fromBlocks_iff Q_A R_A).mpr ⟨fun u v ↦ ?_, fun u _ ↦ ?_,
        fun u ↦ ?_⟩
    · dsimp only [Q_A, agentReducedMatrix, Matrix.of_apply]
      cases hπu : π u.1 with
      | inl w => dsimp only; split_ifs <;> norm_num
      | inr r => exact randAbsorptionMatrix_nonneg ⟨π, hπ⟩ r v.1
    · dsimp only [R_A, agentSinkColMatrix, Matrix.of_apply]
      cases hπu : π u.1 with
      | inl w => dsimp only; split_ifs <;> norm_num
      | inr r => exact randAbsorptionMatrix_nonneg ⟨π, hπ⟩ r s
    · simp only [Fintype.sum_unique, Q_A, R_A, agentReducedMatrix, agentSinkColMatrix,
        Matrix.of_apply]
      cases hπu : π u.1 with
      | inl w =>
        by_cases hws : w = s
        · rw [hws]
          have hzero : ∑ v : NonSinkVA VA s, (if s = v.1 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm v.2]
          simp [hzero]
        · have huniq : ∑ v : NonSinkVA VA s, (if w = v.1 then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨w, hws⟩]
            · simp
            · intro v _ hv
              have hne : w ≠ v.1 := fun h ↦ hv (Subtype.ext h.symm)
              simp [hne]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          simp [hws, huniq]
      | inr r =>
        rw [sum_nonSinkVA_add s (fun w ↦ randAbsorptionMatrix G r w)]
        exact randAbsorptionMatrix_row_sum ⟨π, hπ⟩ r
  have hM_nn : ∀ t x y, 0 ≤ (M ^ t) x y := fun t x y ↦
    (Matrix.isStochasticMatrix_pow hStoch t).nonneg x y
  let ReachS : VA → Prop := fun w ↦
    w = s ∨ ∃ v : NonSinkVA VA s, v.1 = w ∧ ∃ t : ℕ, 0 < (M ^ t) (Sum.inl v) (Sum.inr ())
  have hQR := isAbsorbingBlock_randTransientMatrix ⟨π, hπ⟩
  have hH_rec (r : VR) (w : VA) :
      randAbsorptionMatrix G r w = randToAgentMatrix G r w +
        ∑ r' : VR, randTransientMatrix G r r' * randAbsorptionMatrix G r' w := by
    have hinv : (1 - randTransientMatrix G)⁻¹ =
        1 + randTransientMatrix G * (1 - randTransientMatrix G)⁻¹ :=
      hQR.absorbingFundamental_eq_one_add_mul
    have hmul : randAbsorptionMatrix G = randToAgentMatrix G +
        randTransientMatrix G * randAbsorptionMatrix G := by
      rw [randAbsorptionMatrix_def]
      nth_rw 1 [hinv]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    simpa [Matrix.add_apply, Matrix.mul_apply] using congrFun (congrFun hmul r) w
  have hH_self_ge (r : VR) (w : VA) : randToAgentMatrix G r w ≤ randAbsorptionMatrix G r w := by
    rw [hH_rec]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun r' _ ↦ ?_)
    exact mul_nonneg (hQR.q_nonneg r r') (randAbsorptionMatrix_nonneg ⟨π, hπ⟩ r' w)
  have hstep_from_agent (u : NonSinkVA VA s) (w : VA)
      (hw_step : match π u.1 with
        | Sum.inl w' => w' = w
        | Sum.inr r => 0 < randAbsorptionMatrix G r w)
      (hw : ReachS w) : ReachS u.1 := by
    right
    refine ⟨u, rfl, ?_⟩
    rcases hw with rfl | ⟨v, hvw, t, ht⟩
    · refine ⟨1, ?_⟩
      have hpos : 0 < R_A u () := by
        simp only [R_A, agentSinkColMatrix, Matrix.of_apply]
        cases hπu : π u.1 with
        | inl w' => rw [hπu] at hw_step; simp [hw_step]
        | inr r => rw [hπu] at hw_step; exact hw_step
      have h1 : (M ^ 1) (Sum.inl u) (Sum.inr ()) = R_A u () := by
        simp [M, Matrix.fromBlocks_apply₁₂]
      exact h1.symm ▸ hpos
    · refine ⟨1 + t, ?_⟩
      subst hvw
      have hpos : 0 < Q_A u v := by
        simp only [Q_A, agentReducedMatrix, Matrix.of_apply]
        cases hπu : π u.1 with
        | inl w' => rw [hπu] at hw_step; simp [hw_step]
        | inr r => rw [hπu] at hw_step; exact hw_step
      rw [pow_add, Matrix.mul_apply]
      have h1 : (M ^ 1) (Sum.inl u) (Sum.inl v) = Q_A u v := by
        simp [M, Matrix.fromBlocks_apply₁₁]
      exact lt_of_lt_of_le (mul_pos (h1.symm ▸ hpos) ht)
        (Finset.single_le_sum
          (fun z _ ↦ mul_nonneg (hM_nn 1 (Sum.inl u) z) (hM_nn t z (Sum.inr ())))
          (Finset.mem_univ (Sum.inl v : NonSinkVA VA s ⊕ Unit)))
  have hstrong : ∀ n : ℕ, ∀ x : VA ⊕ VR,
      0 < ((G.policyMatrix π) ^ n) x (Sum.inl s) →
        match x with
        | Sum.inl w => ReachS w
        | Sum.inr r => ∃ w : VA, 0 < randAbsorptionMatrix G r w ∧ ReachS w := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases n with
      | zero =>
        rcases x with w | r
        · by_cases hws : w = s
          · left; exact hws
          · simp [hws] at hx
        · simp at hx
      | succ m =>
        rcases x with w | r
        · by_cases hws : w = s
          · left; exact hws
          · have hx' : 0 < ((G.policyMatrix π) ^ m) (π w) (Sum.inl s) := by
              rw [pow_succ', Matrix.mul_apply] at hx
              simpa [MDP.policyMatrix_inl] using hx
            have hih := ih m (Nat.lt_succ_self m) (π w) hx'
            cases hπw : π w with
            | inl w' =>
              rw [hπw] at hih
              exact hstep_from_agent ⟨w, hws⟩ w' (by simp [hπw]) hih
            | inr r' =>
              rw [hπw] at hih
              obtain ⟨w', hw'_pos, hw'_reach⟩ := hih
              exact hstep_from_agent ⟨w, hws⟩ w' (by simp [hπw, hw'_pos]) hw'_reach
        · rw [pow_succ', Matrix.mul_apply] at hx
          have ⟨y, hy⟩ : ∃ y : VA ⊕ VR,
              0 < G.prob r y * ((G.policyMatrix π) ^ m) y (Sum.inl s) := by
            by_contra hno
            push Not at hno
            have hle : ∑ y : VA ⊕ VR, G.policyMatrix π (Sum.inr r) y *
                ((G.policyMatrix π) ^ m) y (Sum.inl s) ≤ 0 :=
              Finset.sum_nonpos fun y _ ↦ by simpa [MDP.policyMatrix_inr] using hno y
            linarith
          have hy_pos : 0 < G.prob r y ∧ 0 < ((G.policyMatrix π) ^ m) y (Sum.inl s) := by
            have hprob_nn := G.prob_nonneg r y
            have hpow_nn := (Matrix.isStochasticMatrix_pow
              (G.isStochasticMatrix_policyMatrix π) m).nonneg y (Sum.inl s)
            rcases eq_or_lt_of_le hprob_nn with h0 | h1
            · simp [← h0] at hy
            · rcases eq_or_lt_of_le hpow_nn with h2 | h3
              · simp [← h2] at hy
              · exact ⟨h1, h3⟩
          have hih := ih m (Nat.lt_succ_self m) y hy_pos.2
          rcases y with w' | r'
          · refine ⟨w', lt_of_lt_of_le hy_pos.1 (hH_self_ge r w'), hih⟩
          · obtain ⟨w', hw'_pos, hw'_reach⟩ := hih
            refine ⟨w', ?_, hw'_reach⟩
            rw [hH_rec]
            refine lt_of_lt_of_le (mul_pos hy_pos.1 hw'_pos) ?_
            refine le_add_of_nonneg_of_le (G.prob_nonneg r (Sum.inl w')) ?_
            exact Finset.single_le_sum (fun r'' _ ↦
              mul_nonneg (hQR.q_nonneg r r'') (randAbsorptionMatrix_nonneg ⟨π, hπ⟩ r'' w'))
              (Finset.mem_univ r')
  obtain ⟨s', hs', hreach_s'⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  rw [hs'.eq hs] at hreach_s'
  refine (Matrix.isAbsorbingBlock_iff Q_A R_A).mpr ⟨hStoch, fun u ↦ ?_⟩
  obtain ⟨n, hn⟩ := hreach_s' (Sum.inl u.1)
  rcases hstrong n (Sum.inl u.1) hn with hu_eq | ⟨v, hvu, t, ht⟩
  · exact absurd hu_eq u.2
  · have hv_eq : v = u := Subtype.ext hvu
    rw [hv_eq] at ht
    refine ⟨t, ?_⟩
    have hpow_st := Matrix.isStochasticMatrix_pow hStoch t
    have hrow := hpow_st.row_sum (Sum.inl u)
    rw [Matrix.fromBlocks_pow, Fintype.sum_sum_type] at hrow
    rw [Matrix.fromBlocks_pow] at ht
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Fintype.sum_unique]
      at hrow ht
    linarith

private lemma mdpMatrix_policyBasisEdge {G : MDP VA VR} (s : VA) (π : Policy G)
    (i u : NonSinkVA VA s) :
    mdpMatrix G s i (policyBasisEdge π u) = (1 - agentReducedMatrix G s π)ᵀ i u := by
  rw [mdpMatrix_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply]
  dsimp only [policyBasisEdge, agentReducedMatrix]
  rw [Matrix.of_apply]
  have h1 : (i.1 = u.1) ↔ (u = i) := ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ h ▸ rfl⟩
  cases π u.1 with
  | inl w =>
    have h2 : (i.1 = w) ↔ (w = i.1) := eq_comm
    simp only [h1, h2]
  | inr r => simp only [h1]

/-- For every weak unichain policy `π`, `policyBasis G s π` is an LP basis for `mdpMatrix G s`. -/
theorem isLPBasis_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s) {π : Policy G}
    (hπ : G.IsWeakUnichain π) :
    LinearProgramming.IsLPBasis (mdpMatrix G s) (policyBasis G s π) := by
  rw [LinearProgramming.isLPBasis_iff]
  have hQR := isAbsorbingBlock_agentReducedMatrix hs hπ
  let Q_A := agentReducedMatrix G s π
  let toVec (v : policyBasis G s π → ℝ) : NonSinkVA VA s → ℝ :=
    fun u ↦ v ⟨policyBasisEdge π u, policyBasisEdge_mem π u⟩
  have hmap (v : policyBasis G s π → ℝ) :
      LinearProgramming.basisMap (mdpMatrix G s) (policyBasis G s π) v =
        (1 - Q_A)ᵀ *ᵥ toVec v := by
    ext i
    rw [LinearProgramming.basisMap_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    symm
    refine Fintype.sum_equiv (policyBasisEquiv π) _
      (fun j : policyBasis G s π ↦ (mdpMatrix G s).submatrix id Subtype.val i j * v j)
      fun u ↦ ?_
    rw [Matrix.submatrix_apply, id_eq]
    have he_eq : ((policyBasisEquiv π) u).1 = policyBasisEdge π u := rfl
    rw [he_eq, mdpMatrix_policyBasisEdge]
    rfl
  have hinvL : ((1 - Q_A)⁻¹)ᵀ * (1 - Q_A)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hQR.one_sub_mul_inv, Matrix.transpose_one]
  have hinvR : (1 - Q_A)ᵀ * ((1 - Q_A)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hQR.inv_mul_one_sub, Matrix.transpose_one]
  refine ⟨fun v₁ v₂ hxy ↦ ?_, fun y ↦ ?_⟩
  · have hxy' : (1 - Q_A)ᵀ *ᵥ toVec v₁ = (1 - Q_A)ᵀ *ᵥ toVec v₂ := by
      rwa [← hmap v₁, ← hmap v₂]
    have hto : toVec v₁ = toVec v₂ := by
      have hmul := congrArg (((1 - Q_A)⁻¹)ᵀ *ᵥ ·) hxy'
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec,
        Matrix.one_mulVec] at hmul
      exact hmul
    ext j
    have hj : (⟨policyBasisEdge π (edgeTail j.1),
        policyBasisEdge_mem π (edgeTail j.1)⟩ : policyBasis G s π) = j := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact Prod.ext rfl ((mem_policyBasis_iff G s π j.1).mp j.2).symm
    simpa [toVec, hj] using congrFun hto (edgeTail j.1)
  · let x : NonSinkVA VA s → ℝ := ((1 - Q_A)⁻¹)ᵀ *ᵥ y
    refine ⟨fun j ↦ x (edgeTail j.1), ?_⟩
    rw [hmap]
    have hto : toVec (fun j ↦ x (edgeTail j.1)) = x := rfl
    rw [hto, Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]

private lemma one_le_inv_one_sub_diag_block {T A : Type*} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : Matrix.IsAbsorbingBlock Q R) (i : T) : 1 ≤ (1 - Q)⁻¹ i i := by
  have hrec := congrFun (congrFun hQR.absorbingFundamental_eq_one_add_mul i) i
  rw [Matrix.absorbingFundamental_def] at hrec
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply] at hrec
  have hnn : 0 ≤ ∑ j : T, Q i j * (1 - Q)⁻¹ j i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQR.q_nonneg i j) (hQR.inv_one_sub_nonneg j i)
  linarith

/-- Every basic variable of `policyBasis G s π` is at least `1` (hence strictly positive). -/
theorem one_le_basicSolution_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) {e : NonSinkEdge G s}
    (he : e ∈ policyBasis G s π) :
    1 ≤ LinearProgramming.basicSolution (mdpMatrix G s) (mdpRhs VA s) (policyBasis G s π) e := by
  have hB := isLPBasis_policyBasis hs hπ
  have hQR := isAbsorbingBlock_agentReducedMatrix hs hπ
  let Q_A := agentReducedMatrix G s π
  let x₀ : NonSinkVA VA s → ℝ := ((1 - Q_A)⁻¹)ᵀ *ᵥ (1 : NonSinkVA VA s → ℝ)
  let x : NonSinkEdge G s → ℝ := fun e' ↦
    if e' ∈ policyBasis G s π then x₀ (edgeTail e') else 0
  have hx_supp : ∀ j ∉ policyBasis G s π, x j = 0 := fun j hj ↦ by
    simp only [x, hj, ↓reduceIte]
  have hx_mul : mdpMatrix G s *ᵥ x = mdpRhs VA s := by
    ext i
    rw [Matrix.mulVec, dotProduct, mdpRhs_apply]
    have hsub : ∑ j : NonSinkEdge G s, mdpMatrix G s i j * x j =
        ∑ j ∈ policyBasis G s π, mdpMatrix G s i j * x₀ (edgeTail j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (policyBasis G s π)) fun j _ hj ↦ by
        rw [hx_supp j hj, mul_zero]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [x, hj, ↓reduceIte]
    rw [hsub, ← Finset.sum_coe_sort (policyBasis G s π)
      fun j ↦ mdpMatrix G s i j * x₀ (edgeTail j)]
    have hcomp := (Fintype.sum_equiv (policyBasisEquiv π)
      (fun u ↦ (1 - Q_A)ᵀ i u * x₀ u)
      (fun j : policyBasis G s π ↦ mdpMatrix G s i j.1 * x₀ (edgeTail j.1))
      fun u ↦ by
        have he_eq : ((policyBasisEquiv π) u).1 = policyBasisEdge π u := rfl
        have ht_eq : edgeTail (policyBasisEdge π u) = u := rfl
        rw [he_eq, ht_eq, mdpMatrix_policyBasisEdge]).symm
    rw [hcomp, ← dotProduct, ← Matrix.mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      hQR.inv_mul_one_sub, Matrix.transpose_one, Matrix.one_mulVec, Pi.one_apply]
  have hx_eq : x = LinearProgramming.basicSolution (mdpMatrix G s) (mdpRhs VA s)
      (policyBasis G s π) :=
    hB.eq_basicSolution_of_support hx_mul hx_supp
  rw [← hx_eq]
  simp only [x, he, ↓reduceIte, x₀, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact (one_le_inv_one_sub_diag_block hQR (edgeTail e)).trans
    (Finset.single_le_sum (fun i _ ↦ hQR.inv_one_sub_nonneg i (edgeTail e)) (Finset.mem_univ _))

/-- For every weak unichain policy `π`, `policyBasis G s π` is a nondegenerate LP basis. -/
theorem isNondegenerateBasis_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) :
    LinearProgramming.IsNondegenerateBasis (mdpMatrix G s) (mdpRhs VA s)
      (policyBasis G s π) := by
  have hB := isLPBasis_policyBasis hs hπ
  refine LinearProgramming.isNondegenerateBasis_iff.mpr
    ⟨LinearProgramming.isFeasibleBasis_iff.mpr ⟨hB, fun e ↦ ?_⟩, fun e he ↦ ?_⟩
  · by_cases heB : e ∈ policyBasis G s π
    · exact zero_le_one.trans (one_le_basicSolution_policyBasis hs hπ heB)
    · rw [LinearProgramming.basicSolution_eq_zero_of_notMem _ _ heB]
  · exact zero_lt_one.trans_le (one_le_basicSolution_policyBasis hs hπ he)

private lemma transpose_mdpMatrix_mulVec_policyValue {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) (e : NonSinkEdge G s) :
    ((mdpMatrix G s)ᵀ *ᵥ (fun u : NonSinkVA VA s ↦ G.policyValue π (Sum.inl u.1))) e =
      G.policyValue π (Sum.inl e.1.1.1) - G.policyValue π e.1.1.2 := by
  rw [Matrix.mulVec, dotProduct]
  have htr : ∑ i : NonSinkVA VA s,
        (mdpMatrix G s)ᵀ e i * G.policyValue π (Sum.inl i.1) =
      ∑ i : NonSinkVA VA s,
        ((if i.1 = e.1.1.1 then (1 : ℝ) else 0) * G.policyValue π (Sum.inl i.1) -
          (match e.1.1.2 with
            | Sum.inl w => if i.1 = w then (1 : ℝ) else 0
            | Sum.inr r => randAbsorptionMatrix G r i.1) * G.policyValue π (Sum.inl i.1)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_apply, mdpMatrix_apply]
      exact sub_mul _ _ _
  rw [htr, Finset.sum_sub_distrib]
  have h1 : ∑ i : NonSinkVA VA s, (if i.1 = e.1.1.1 then (1 : ℝ) else 0) *
      G.policyValue π (Sum.inl i.1) = G.policyValue π (Sum.inl e.1.1.1) := by
    rw [Finset.sum_eq_single (edgeTail e)]
    · simp [edgeTail]
    · intro i _ hi
      have hne : i.1 ≠ e.1.1.1 := fun h ↦ hi (Subtype.ext h)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have h2 : ∑ i : NonSinkVA VA s,
      (match e.1.1.2 with
        | Sum.inl w => if i.1 = w then (1 : ℝ) else 0
        | Sum.inr r => randAbsorptionMatrix G r i.1) * G.policyValue π (Sum.inl i.1) =
      G.policyValue π e.1.1.2 := by
    cases hv : e.1.1.2 with
    | inl w =>
      by_cases hws : w = s
      · rw [hws, G.policyValue_sink π hs]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [i.2]
      · rw [Finset.sum_eq_single ⟨w, hws⟩]
        · simp
        · intro i _ hi
          have hne : i.1 ≠ w := fun h ↦ hi (Subtype.ext h)
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
    | inr r =>
      have hinr := congrFun (policyValue_inr_eq_randAbsorption_mulVec hπ) r
      rw [Matrix.mulVec, dotProduct] at hinr
      have hpart := sum_nonSinkVA_add s
        (fun w ↦ randAbsorptionMatrix G r w * G.policyValue π (Sum.inl w))
      simp only [G.policyValue_sink π hs, mul_zero, add_zero] at hpart
      rw [hpart, hinr]
  rw [h1, h2]

/-- The simplex dual multiplier at `policyBasis G s π` equals `G.policyValue π` on `NonSinkVA`. -/
theorem simplexDual_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s) {π : Policy G}
    (hπ : G.IsWeakUnichain π) (u : NonSinkVA VA s) :
    LinearProgramming.simplexDual (mdpMatrix G s) (mdpCost G s) (policyBasis G s π) u =
      G.policyValue π (Sum.inl u.1) := by
  have hB := isLPBasis_policyBasis hs hπ
  have hbell := G.satisfiesBellman_policyValue hπ
  have heq : (fun v : NonSinkVA VA s ↦ G.policyValue π (Sum.inl v.1)) =
      LinearProgramming.simplexDual (mdpMatrix G s) (mdpCost G s) (policyBasis G s π) := by
    refine hB.eq_simplexDual fun e he ↦ ?_
    rw [transpose_mdpMatrix_mulVec_policyValue hs hπ e, mdpCost_apply]
    have hpe := (mem_policyBasis_iff G s π e).mp he
    have hb := hbell.agent_eq e.1.1.1
    rw [← hpe] at hb
    linarith
  exact (congrFun heq u).symm

/-- The simplex reduced cost of edge `e` at `policyBasis G s π` equals `G.reducedCost π` on
`e`. -/
theorem simplexReducedCost_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) (e : NonSinkEdge G s) :
    LinearProgramming.simplexReducedCost (mdpMatrix G s) (mdpCost G s)
      (policyBasis G s π) e = G.reducedCost π e.1.1.1 e.1.1.2 := by
  rw [LinearProgramming.simplexReducedCost_apply, mdpCost_apply]
  have hdual : LinearProgramming.simplexDual (mdpMatrix G s) (mdpCost G s) (policyBasis G s π) =
      fun u : NonSinkVA VA s ↦ G.policyValue π (Sum.inl u.1) :=
    funext (simplexDual_policyBasis hs hπ)
  rw [hdual, transpose_mdpMatrix_mulVec_policyValue hs hπ e, MDP.reducedCost_def]
  ring

/-- The LP objective value at `policyBasis G s π` equals the sum of agent vertex values
`∑ w : VA, G.policyValue π (Sum.inl w)`. -/
theorem dotProduct_basicSolution_policyBasis {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) :
    mdpCost G s ⬝ᵥ
        LinearProgramming.basicSolution (mdpMatrix G s) (mdpRhs VA s) (policyBasis G s π) =
      ∑ w : VA, G.policyValue π (Sum.inl w) := by
  have hB := isLPBasis_policyBasis hs hπ
  rw [hB.dotProduct_basicSolution_eq (mdpRhs VA s) (mdpCost G s), dotProduct]
  simp_rw [mdpRhs_apply, one_mul, simplexDual_policyBasis hs hπ]
  have hpart := sum_nonSinkVA_add s (fun w ↦ G.policyValue π (Sum.inl w))
  rw [G.policyValue_sink π hs, add_zero] at hpart
  exact hpart

end PolicyBasis

/-! ### Part 4: Surjectivity on Feasible Bases -/

section BasisSurjectivity

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

private lemma randAbsorptionMatrix_eq_zero_of_closed {G : MDP VA VR}
    (h_ex : ∃ π : Policy G, G.IsWeakUnichain π) {U : Set (VA ⊕ VR)}
    (hU_prob : ∀ r : VR, Sum.inr r ∈ U → ∀ y ∉ U, G.prob r y = 0)
    (w : VA) (hw : Sum.inl w ∉ U) (r : VR) (hr : Sum.inr r ∈ U) :
    randAbsorptionMatrix G r w = 0 := by
  let decU_R : DecidablePred (fun r' : VR ↦ Sum.inr r' ∈ U) := Classical.decPred _
  let hQR := isAbsorbingBlock_randTransientMatrix h_ex
  let U_R : Finset VR := @Finset.filter _ _ decU_R Finset.univ
  have hmem_UR (r' : VR) : r' ∈ U_R ↔ Sum.inr r' ∈ U := by
    rw [@Finset.mem_filter _ _ decU_R]
    exact and_iff_right (Finset.mem_univ r')
  have hr_mem : r ∈ U_R := (hmem_UR r).mpr hr
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Finset.exists_max_image U_R
    (fun r' ↦ randAbsorptionMatrix G r' w) ⟨r, hr_mem⟩
  have hr₀_U : Sum.inr r₀ ∈ U := (hmem_UR r₀).mp hr₀_mem
  obtain ⟨t, ht⟩ := hQR.2 r₀
  have hpow_closed : ∀ (k : ℕ) (r₁ : VR), Sum.inr r₁ ∈ U →
      (∀ r₂ : VR, Sum.inr r₂ ∉ U → ((randTransientMatrix G) ^ k) r₁ r₂ = 0) ∧
        (((randTransientMatrix G) ^ k) * randToAgentMatrix G) r₁ w = 0 := by
    intro k
    induction k with
    | zero =>
      intro r₁ hr₁
      refine ⟨fun r₂ hr₂ ↦ ?_, ?_⟩
      · have hne : r₁ ≠ r₂ := fun h ↦ hr₂ (h ▸ hr₁)
        simp [hne]
      · simpa using hU_prob r₁ hr₁ (Sum.inl w) hw
    | succ k ih =>
      intro r₁ hr₁
      refine ⟨fun r₂ hr₂ ↦ ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases hr' : Sum.inr r' ∈ U
        · rw [(ih r' hr').1 r₂ hr₂, mul_zero]
        · rw [randTransientMatrix_apply, hU_prob r₁ hr₁ (Sum.inr r') hr', zero_mul]
      · rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases hr' : Sum.inr r' ∈ U
        · rw [(ih r' hr').2, mul_zero]
        · rw [randTransientMatrix_apply, hU_prob r₁ hr₁ (Sum.inr r') hr', zero_mul]
  have hsum_id (N : ℕ) : (∑ k ∈ Finset.range N, (randTransientMatrix G) ^ k) *
      (1 - randTransientMatrix G) = 1 - (randTransientMatrix G) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
      abel
  have hmul_H : (1 - randTransientMatrix G) * randAbsorptionMatrix G = randToAgentMatrix G := by
    simpa [randAbsorptionMatrix_def, Matrix.absorbingFundamental_def] using
      hQR.one_sub_mul_absorbingFundamental_mul_right
  have hid : (∑ k ∈ Finset.range t, (randTransientMatrix G) ^ k) * randToAgentMatrix G =
      randAbsorptionMatrix G - (randTransientMatrix G) ^ t * randAbsorptionMatrix G := by
    calc (∑ k ∈ Finset.range t, (randTransientMatrix G) ^ k) * randToAgentMatrix G
        = (∑ k ∈ Finset.range t, (randTransientMatrix G) ^ k) *
            ((1 - randTransientMatrix G) * randAbsorptionMatrix G) := by rw [hmul_H]
      _ = ((∑ k ∈ Finset.range t, (randTransientMatrix G) ^ k) *
            (1 - randTransientMatrix G)) * randAbsorptionMatrix G :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (1 - (randTransientMatrix G) ^ t) * randAbsorptionMatrix G := by rw [hsum_id t]
      _ = randAbsorptionMatrix G - (randTransientMatrix G) ^ t * randAbsorptionMatrix G := by
          rw [Matrix.sub_mul, Matrix.one_mul]
  have hev := congrFun (congrFun hid r₀) w
  have hlhs0 : ((∑ k ∈ Finset.range t, (randTransientMatrix G) ^ k) *
      randToAgentMatrix G) r₀ w = 0 := by
    rw [Matrix.sum_mul, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ (hpow_closed k r₀ hr₀_U).2
  rw [hlhs0, Matrix.sub_apply] at hev
  have hev' : randAbsorptionMatrix G r₀ w =
      ((randTransientMatrix G) ^ t * randAbsorptionMatrix G) r₀ w := by linarith
  rw [Matrix.mul_apply] at hev'
  have hle_max : randAbsorptionMatrix G r₀ w ≤
      (∑ r' : VR, ((randTransientMatrix G) ^ t) r₀ r') * randAbsorptionMatrix G r₀ w := by
    rw [Finset.sum_mul]
    calc randAbsorptionMatrix G r₀ w
        = ∑ r' : VR, ((randTransientMatrix G) ^ t) r₀ r' * randAbsorptionMatrix G r' w := hev'
      _ ≤ ∑ r' : VR, ((randTransientMatrix G) ^ t) r₀ r' * randAbsorptionMatrix G r₀ w := by
          refine Finset.sum_le_sum fun r' _ ↦ ?_
          by_cases hr' : Sum.inr r' ∈ U
          · exact mul_le_mul_of_nonneg_left (hr₀_max r' ((hmem_UR r').mpr hr'))
              (hQR.pow_q_nonneg t r₀ r')
          · rw [(hpow_closed t r₀ hr₀_U).1 r' hr', zero_mul, zero_mul]
  have hr₀_0 : randAbsorptionMatrix G r₀ w = 0 := by
    have hnn := randAbsorptionMatrix_nonneg h_ex r₀ w
    nlinarith
  have hr_le := hr₀_max r hr_mem
  have hr_nn := randAbsorptionMatrix_nonneg h_ex r w
  linarith

/-- Every feasible basis of `(mdpMatrix G s, mdpRhs VA s)` equals `policyBasis G s π` for a
unique weak unichain policy `π`. -/
theorem exists_weakUnichain_of_isFeasibleBasis {G : MDP VA VR}
    (h_ex : ∃ π₀ : Policy G, G.IsWeakUnichain π₀) {s : VA} (hs : G.IsSink s)
    {B : Finset (NonSinkEdge G s)}
    (hB : LinearProgramming.IsFeasibleBasis (mdpMatrix G s) (mdpRhs VA s) B) :
    ∃! π : Policy G, G.IsWeakUnichain π ∧ B = policyBasis G s π := by
  let x := LinearProgramming.basicSolution (mdpMatrix G s) (mdpRhs VA s) B
  have hx_mul : mdpMatrix G s *ᵥ x = mdpRhs VA s := hB.isLPBasis.mulVec_basicSolution _
  have hx_nn : ∀ e, 0 ≤ x e := hB.basicSolution_nonneg
  have hx_supp : ∀ e ∉ B, x e = 0 := fun e he ↦
    LinearProgramming.basicSolution_eq_zero_of_notMem _ _ he
  let outSet (u : NonSinkVA VA s) : Finset (NonSinkEdge G s) :=
    B.filter fun e ↦ e.1.1.1 = u.1
  have hrow_ge_one (u : NonSinkVA VA s) : 1 ≤ ∑ e ∈ outSet u, x e := by
    have hu := congrFun hx_mul u
    rw [Matrix.mulVec, dotProduct, mdpRhs_apply] at hu
    have hsumB : ∑ e : NonSinkEdge G s, mdpMatrix G s u e * x e =
        ∑ e ∈ B, mdpMatrix G s u e * x e :=
      (Finset.sum_subset (Finset.subset_univ B) fun e _ he ↦ by simp [hx_supp e he]).symm
    rw [hsumB] at hu
    have hsplit : ∑ e ∈ B, mdpMatrix G s u e * x e =
        (∑ e ∈ outSet u, x e) - ∑ e ∈ B, (match e.1.1.2 with
          | Sum.inl w => if u.1 = w then (1 : ℝ) else 0
          | Sum.inr r => randAbsorptionMatrix G r u.1) * x e := by
      simp_rw [mdpMatrix_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not B (fun e : NonSinkEdge G s ↦ e.1.1.1 = u.1)]
      have h0 : ∑ e ∈ B.filter (fun e : NonSinkEdge G s ↦ ¬ e.1.1.1 = u.1),
          (if u.1 = e.1.1.1 then (1 : ℝ) else 0) * x e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hne : u.1 ≠ e.1.1.1 := Ne.symm (Finset.mem_filter.mp he).2
          simp [hne]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heq : u.1 = e.1.1.1 := (Finset.mem_filter.mp he).2.symm
      simp [heq]
    have hsub_nn : 0 ≤ ∑ e ∈ B, (match e.1.1.2 with
        | Sum.inl w => if u.1 = w then (1 : ℝ) else 0
        | Sum.inr r => randAbsorptionMatrix G r u.1) * x e := by
      refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ (hx_nn e)
      cases e.1.1.2 with
      | inl w => dsimp only; split_ifs <;> norm_num
      | inr r => exact randAbsorptionMatrix_nonneg h_ex r u.1
    linarith
  have hout_pos (u : NonSinkVA VA s) : 1 ≤ (outSet u).card := by
    by_contra hlt
    have h0 : (outSet u).card = 0 := by omega
    have hge := hrow_ge_one u
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hge
    linarith
  have hsum_cards : ∑ u : NonSinkVA VA s, (outSet u).card = B.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := edgeTail (G := G) (s := s))
      (s := B) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card ?_
    ext e
    simp only [outSet, Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hcard_eq_one (u : NonSinkVA VA s) : (outSet u).card = 1 := by
    by_contra hne
    have hgt : 1 < (outSet u).card := lt_of_le_of_ne (hout_pos u) (Ne.symm hne)
    have hlt : ∑ v : NonSinkVA VA s, 1 < ∑ v : NonSinkVA VA s, (outSet v).card :=
      Finset.sum_lt_sum (fun v _ ↦ hout_pos v) ⟨u, Finset.mem_univ u, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum_cards,
      hB.isLPBasis.card_eq] at hlt
    exact lt_irrefl _ hlt
  have huniq (u : NonSinkVA VA s) : ∃! e, e ∈ outSet u := Finset.card_eq_one.mp (hcard_eq_one u) |>
    fun ⟨e, he⟩ ↦ ⟨e, he ▸ Finset.mem_singleton_self e, fun e' he' ↦
      Finset.mem_singleton.mp (he ▸ he')⟩
  let pick (u : NonSinkVA VA s) : NonSinkEdge G s := (huniq u).choose
  have hpick_spec (u : NonSinkVA VA s) : pick u ∈ B ∧ (pick u).1.1.1 = u.1 :=
    Finset.mem_filter.mp (huniq u).choose_spec.1
  let π : Policy G :=
    { toFun := fun w ↦ if hw : w = s then Sum.inl s else (pick ⟨w, hw⟩).1.1.2
      mem_agentEdges := fun w ↦ by
        by_cases hw : w = s
        · rw [hw]
          simp only [↓reduceDIte]
          exact (hs.mem_agentEdges_iff (Sum.inl s)).mpr rfl
        · have hm := (pick ⟨w, hw⟩).1.2
          rw [← Prod.mk.eta (p := (pick ⟨w, hw⟩).1.1), (hpick_spec ⟨w, hw⟩).2] at hm
          simp only [hw, ↓reduceDIte]
          exact hm }
  have hπ_val (v : NonSinkVA VA s) : π v.1 = (pick v).1.1.2 := by
    simp only [π, v.2, ↓reduceDIte]
    rfl
  have hB_eq : B = policyBasis G s π := by
    ext e
    rw [mem_policyBasis_iff]
    let u := edgeTail e
    change e ∈ B ↔ e.1.1.2 = π u.1
    constructor
    · intro heB
      have he_eq : e = pick u := (huniq u).choose_spec.2 e (Finset.mem_filter.mpr ⟨heB, rfl⟩)
      rw [hπ_val u, he_eq]
    · intro heπ
      rw [hπ_val u] at heπ
      have he_eq : e = pick u := Subtype.ext (Subtype.ext (Prod.ext (hpick_spec u).2.symm heπ))
      rw [he_eq]
      exact (hpick_spec u).1
  have hwu : G.IsWeakUnichain π := by
    by_contra hnot_wu
    have hnot_reach : ¬ ∀ z : VA ⊕ VR, ∃ t : ℕ, 0 < ((G.policyMatrix π) ^ t) z (Sum.inl s) :=
      fun hall ↦ hnot_wu ((G.isWeakUnichain_iff_exists_sink_pow_pos π).mpr ⟨s, hs, hall⟩)
    let U : Set (VA ⊕ VR) := {z | ¬ ∃ t : ℕ, 0 < ((G.policyMatrix π) ^ t) z (Sum.inl s)}
    have hU_nonempty : U.Nonempty := by
      push Not at hnot_reach
      obtain ⟨z₀, hz₀⟩ := hnot_reach
      exact ⟨z₀, fun ⟨t, ht⟩ ↦ not_le_of_gt ht (hz₀ t)⟩
    have hs_notU : Sum.inl s ∉ U := fun hsU ↦ hsU ⟨0, by simp⟩
    have hU_closed : ∀ z ∈ U, ∀ y ∉ U, G.policyMatrix π z y = 0 := by
      intro z hz y hy
      by_contra hne
      have hpos : 0 < G.policyMatrix π z y :=
        lt_of_le_of_ne ((G.isStochasticMatrix_policyMatrix π).nonneg z y) (Ne.symm hne)
      have hy' : ∃ t : ℕ, 0 < ((G.policyMatrix π) ^ t) y (Sum.inl s) := by
        by_contra hno; exact hy hno
      obtain ⟨t, ht⟩ := hy'
      refine hz ⟨1 + t, ?_⟩
      have h1 : 0 < ((G.policyMatrix π) ^ 1) z y := by simpa using hpos
      rw [pow_add, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos h1 ht) ?_
      exact Finset.single_le_sum
        (fun w _ ↦ mul_nonneg
          ((Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π) 1).nonneg z w)
          ((Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π) t).nonneg
            w (Sum.inl s)))
        (Finset.mem_univ y)
    have hU_prob : ∀ r : VR, Sum.inr r ∈ U → ∀ y ∉ U, G.prob r y = 0 :=
      fun r hr y hy ↦ by simpa [MDP.policyMatrix_inr] using hU_closed (Sum.inr r) hr y hy
    let decU_A : DecidablePred (fun u : NonSinkVA VA s ↦ Sum.inl u.1 ∈ U) := Classical.decPred _
    let U_A : Finset (NonSinkVA VA s) := @Finset.filter _ _ decU_A Finset.univ
    have hmem_UA (u : NonSinkVA VA s) : u ∈ U_A ↔ Sum.inl u.1 ∈ U := by
      rw [@Finset.mem_filter _ _ decU_A]
      exact and_iff_right (Finset.mem_univ u)
    by_cases hUA : U_A.Nonempty
    · have hsum_pos : (0 : ℝ) < U_A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hUA)
      have hsum_eq : ∑ u ∈ U_A, (mdpMatrix G s *ᵥ x) u = (U_A.card : ℝ) := by
        simp [congrFun hx_mul]
      have hsum_le : ∑ u ∈ U_A, (mdpMatrix G s *ᵥ x) u ≤ 0 := by
        simp_rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_nonpos fun e _ ↦ ?_
        by_cases heB : e ∈ B
        · have he_pi : e.1.1.2 = π e.1.1.1 := by rw [hB_eq, mem_policyBasis_iff] at heB; exact heB
          have hcol_le : ∑ u ∈ U_A, mdpMatrix G s u e ≤ 0 := by
            have hcol_eq : ∑ u ∈ U_A, mdpMatrix G s u e =
                (∑ u ∈ U_A, (if u.1 = e.1.1.1 then (1 : ℝ) else 0)) -
                  ∑ u ∈ U_A, (match e.1.1.2 with
                    | Sum.inl w => if u.1 = w then (1 : ℝ) else 0
                    | Sum.inr r => randAbsorptionMatrix G r u.1) :=
              (Finset.sum_congr rfl fun u _ ↦ mdpMatrix_apply G s u e).trans
                (Finset.sum_sub_distrib _ _)
            by_cases heU : Sum.inl e.1.1.1 ∈ U
            · have h1 : ∑ u ∈ U_A, (if u.1 = e.1.1.1 then (1 : ℝ) else 0) = 1 := by
                rw [Finset.sum_eq_single (edgeTail e)]
                · simp [edgeTail]
                · intro u _ hu
                  have hne : u.1 ≠ e.1.1.1 := fun h ↦ hu (Subtype.ext h)
                  simp [hne]
                · intro habs; exact absurd ((hmem_UA (edgeTail e)).mpr heU) habs
              have hπ_mem : π e.1.1.1 ∈ U := by
                by_contra hnot
                have h0 := hU_closed (Sum.inl e.1.1.1) heU (π e.1.1.1) hnot
                simp [MDP.policyMatrix_inl] at h0
              have h2 : ∑ u ∈ U_A, (match e.1.1.2 with
                  | Sum.inl w => if u.1 = w then (1 : ℝ) else 0
                  | Sum.inr r => randAbsorptionMatrix G r u.1) = 1 := by
                rw [he_pi]
                cases hπe : π e.1.1.1 with
                | inl w =>
                  rw [hπe] at hπ_mem
                  have hws : w ≠ s := fun h ↦ hs_notU (h ▸ hπ_mem)
                  rw [Finset.sum_eq_single ⟨w, hws⟩]
                  · simp
                  · intro u _ hu
                    have hne : u.1 ≠ w := fun h ↦ hu (Subtype.ext h)
                    simp [hne]
                  · intro habs; exact absurd ((hmem_UA ⟨w, hws⟩).mpr hπ_mem) habs
                | inr r =>
                  rw [hπe] at hπ_mem
                  have hpart : ∑ u ∈ U_A, randAbsorptionMatrix G r u.1 =
                      ∑ w : VA, randAbsorptionMatrix G r w := by
                    have hsub : ∑ u ∈ U_A, randAbsorptionMatrix G r u.1 =
                        ∑ u : NonSinkVA VA s, randAbsorptionMatrix G r u.1 := by
                      rw [← Finset.sum_subset (Finset.subset_univ U_A)]
                      intro u _ hu
                      have hu_notU : Sum.inl u.1 ∉ U := fun h ↦ hu ((hmem_UA u).mpr h)
                      exact randAbsorptionMatrix_eq_zero_of_closed h_ex hU_prob u.1 hu_notU r hπ_mem
                    rw [hsub]
                    have hpart2 := sum_nonSinkVA_add s (fun w ↦ randAbsorptionMatrix G r w)
                    have hs_zero : randAbsorptionMatrix G r s = 0 :=
                      randAbsorptionMatrix_eq_zero_of_closed h_ex hU_prob s hs_notU r hπ_mem
                    rw [hs_zero, add_zero] at hpart2
                    exact hpart2
                  rw [hpart]
                  exact randAbsorptionMatrix_row_sum h_ex r
              rw [hcol_eq, h1, h2, sub_self]
            · have h1 : ∑ u ∈ U_A, (if u.1 = e.1.1.1 then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun u hu ↦ by
                  have hne : u.1 ≠ e.1.1.1 := fun h ↦ heU (h ▸ (hmem_UA u).mp hu)
                  simp [hne]
              have h2 : 0 ≤ ∑ u ∈ U_A, (match e.1.1.2 with
                  | Sum.inl w => if u.1 = w then (1 : ℝ) else 0
                  | Sum.inr r => randAbsorptionMatrix G r u.1) := by
                refine Finset.sum_nonneg fun u _ ↦ ?_
                cases e.1.1.2 with
                | inl w => dsimp only; split_ifs <;> norm_num
                | inr r => exact randAbsorptionMatrix_nonneg h_ex r u.1
              rw [hcol_eq, h1, zero_sub, neg_nonpos]
              exact h2
          simp_rw [← Finset.sum_mul]
          exact mul_nonpos_of_nonpos_of_nonneg hcol_le (hx_nn e)
        · simp [hx_supp e heB]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hUA
      obtain ⟨z₀, hz₀⟩ := hU_nonempty
      rcases z₀ with w₀ | r₀
      · by_cases hws : w₀ = s
        · exact hs_notU (hws ▸ hz₀)
        · have hmem : (⟨w₀, hws⟩ : NonSinkVA VA s) ∈ U_A := (hmem_UA ⟨w₀, hws⟩).mpr hz₀
          rw [hUA] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      · have hnotA : ∀ w : VA, Sum.inl w ∉ U := fun w hw ↦ by
          by_cases hws : w = s
          · exact hs_notU (hws ▸ hw)
          · have hmem : (⟨w, hws⟩ : NonSinkVA VA s) ∈ U_A := (hmem_UA ⟨w, hws⟩).mpr hw
            rw [hUA] at hmem
            exact absurd hmem (Finset.notMem_empty _)
        have hsum0 : ∑ w : VA, randAbsorptionMatrix G r₀ w = 0 :=
          Finset.sum_eq_zero fun w _ ↦
            randAbsorptionMatrix_eq_zero_of_closed h_ex hU_prob w (hnotA w) r₀ hz₀
        linarith [randAbsorptionMatrix_row_sum h_ex r₀]
  refine ⟨π, ⟨hwu, hB_eq⟩, fun π' ⟨_, hB'⟩ ↦ ?_⟩
  exact (policyBasis_injective hs (hB'.symm.trans hB_eq))

/-- Every feasible basis of `(mdpMatrix G s, mdpRhs VA s)` is nondegenerate. -/
theorem isNondegenerateBasis_of_isFeasibleBasis {G : MDP VA VR}
    (h_ex : ∃ π₀ : Policy G, G.IsWeakUnichain π₀) {s : VA} (hs : G.IsSink s)
    {B : Finset (NonSinkEdge G s)}
    (hB : LinearProgramming.IsFeasibleBasis (mdpMatrix G s) (mdpRhs VA s) B) :
    LinearProgramming.IsNondegenerateBasis (mdpMatrix G s) (mdpRhs VA s) B := by
  obtain ⟨π, ⟨hπ, rfl⟩, _⟩ := exists_weakUnichain_of_isFeasibleBasis h_ex hs hB
  exact isNondegenerateBasis_policyBasis hs hπ

end BasisSurjectivity

/-! ### Part 5: Pivot and Run Correspondence (Theorem 5) -/

section PivotAndRunCorrespondence

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- Entering LP variables at `policyBasis G s π` coincide with improving switches for `π`. -/
theorem isEnteringVar_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) (e : NonSinkEdge G s) :
    LinearProgramming.IsEnteringVar (mdpMatrix G s) (mdpCost G s) (policyBasis G s π) e ↔
      G.IsImprovingSwitch π e.1.1.1 e.1.1.2 := by
  rw [LinearProgramming.isEnteringVar_iff, simplexReducedCost_policyBasis hs hπ e,
    MDP.isImprovingSwitch_iff]
  exact ⟨fun hpos ↦ ⟨e.1.2, hpos⟩, fun ⟨_, hpos⟩ ↦ hpos⟩

private lemma policyBasis_applySwitch_eq {G : MDP VA VR} {s : VA} (π : Policy G)
    (e : NonSinkEdge G s) :
    policyBasis G s (G.applySwitch π e.1.1.1 e.1.1.2 e.1.2) =
      insert e ((policyBasis G s π).erase ⟨⟨(e.1.1.1, π e.1.1.1), π.mem_agentEdges _⟩, e.2⟩) := by
  ext e'
  let l₀ : NonSinkEdge G s := ⟨⟨(e.1.1.1, π e.1.1.1), π.mem_agentEdges _⟩, e.2⟩
  change e' ∈ policyBasis G s (G.applySwitch π e.1.1.1 e.1.1.2 e.1.2) ↔
    e' ∈ insert e ((policyBasis G s π).erase l₀)
  rw [Finset.mem_insert, Finset.mem_erase, mem_policyBasis_iff, mem_policyBasis_iff,
    MDP.applySwitch_apply]
  by_cases he' : e'.1.1.1 = e.1.1.1
  · simp only [he', ↓reduceIte]
    constructor
    · intro h2
      left
      exact Subtype.ext (Subtype.ext (Prod.ext he' h2))
    · rintro (rfl | ⟨hne, h2⟩)
      · rfl
      · exfalso
        exact hne (Subtype.ext (Subtype.ext (Prod.ext he' h2)))
  · simp only [he', ↓reduceIte]
    constructor
    · intro h2
      right
      have hl₀ : l₀.1.1.1 = e.1.1.1 := rfl
      exact ⟨fun heq ↦ he' ((congrArg (fun z : NonSinkEdge G s ↦ z.1.1.1) heq).trans hl₀), h2⟩
    · rintro (rfl | ⟨_, h2⟩)
      · exact absurd rfl he'
      · exact h2

/-- **Single-pivot correspondence.** Under the weak unichain assumption and existence of a weak
unichain optimal policy, simplex pivots out of `policyBasis G s π` along `e` correspond 1-to-1 to
applying an improving switch along `e` on `π`. -/
theorem isSimplexPivot_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (e : NonSinkEdge G s) (B' : Finset (NonSinkEdge G s)) :
    LinearProgramming.IsSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (policyBasis G s π) e B' ↔
      ∃ h : G.IsImprovingSwitch π e.1.1.1 e.1.1.2,
        B' = policyBasis G s (G.applySwitch π e.1.1.1 e.1.1.2 h.mem_agentEdges) := by
  constructor
  · intro hpiv
    have himp : G.IsImprovingSwitch π e.1.1.1 e.1.1.2 :=
      (isEnteringVar_policyBasis_iff hs hπ e).mp hpiv.isEnteringVar
    have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
    let l₀ : NonSinkEdge G s := ⟨⟨(e.1.1.1, π e.1.1.1), π.mem_agentEdges _⟩, e.2⟩
    have hl₀ : l₀ ∈ policyBasis G s π := (mem_policyBasis_iff G s π l₀).mpr rfl
    have hB₁_eq : policyBasis G s (G.applySwitch π e.1.1.1 e.1.1.2 himp.mem_agentEdges) =
        insert e ((policyBasis G s π).erase l₀) :=
      policyBasis_applySwitch_eq π e
    have hB' := LinearProgramming.eq_of_isSimplexPivot_of_isNondegenerateBasis
      (isNondegenerateBasis_policyBasis hs hπ) hl₀ hB₁_eq
      (isNondegenerateBasis_policyBasis hs hπ') hpiv
    exact ⟨himp, hB'⟩
  · rintro ⟨himp, rfl⟩
    have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
    let l₀ : NonSinkEdge G s := ⟨⟨(e.1.1.1, π e.1.1.1), π.mem_agentEdges _⟩, e.2⟩
    refine LinearProgramming.isSimplexPivot_iff.mpr
      ⟨(isNondegenerateBasis_policyBasis hs hπ).isFeasibleBasis,
        (isEnteringVar_policyBasis_iff hs hπ e).mpr himp,
        l₀, (mem_policyBasis_iff G s π l₀).mpr rfl,
        policyBasis_applySwitch_eq π e,
        (isNondegenerateBasis_policyBasis hs hπ').isFeasibleBasis⟩

private lemma nonSinkEdge_of_isImprovingSwitch {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR}
    (himp : G.IsImprovingSwitch π u v) : u ≠ s := fun h ↦ by
  subst h
  exact G.not_isImprovingSwitch_sink hπ hs v himp

/-- Bland's simplex pivot rule on `mdpLP` at `policyBasis G s π` coincides 1-to-1 with Bland's
policy iteration rule at `π`. -/
theorem isBlandSimplexPivot_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (order : G.AgentEdge → ℕ) (B' : Finset (NonSinkEdge G s)) :
    LinearProgramming.IsBlandSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (fun e ↦ order e.1) (policyBasis G s π) B' ↔
      ∃ π' : Policy G, G.IsBlandStep order π π' ∧ B' = policyBasis G s π' := by
  rw [LinearProgramming.isBlandSimplexPivot_iff]
  constructor
  · rintro ⟨e, hpiv, hmin⟩
    obtain ⟨himp, rfl⟩ := (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e B').mp hpiv
    refine ⟨G.applySwitch π e.1.1.1 e.1.1.2 himp.mem_agentEdges,
      (G.isBlandStep_iff order π _).mpr ⟨e.1.1.1, e.1.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩, rfl⟩
    let e' : NonSinkEdge G s := ⟨⟨(u', v'), h'.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ h'⟩
    exact hmin e' ((isEnteringVar_policyBasis_iff hs hπ e').mpr h')
  · rintro ⟨π', hstep, rfl⟩
    obtain ⟨u, v, himp, rfl, hmin⟩ := (G.isBlandStep_iff order π π').mp hstep
    let e : NonSinkEdge G s := ⟨⟨(u, v), himp.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ himp⟩
    refine ⟨e, (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e _).mpr ⟨himp, rfl⟩,
      fun e' he' ↦ ?_⟩
    exact hmin e'.1.1.1 e'.1.1.2 ((isEnteringVar_policyBasis_iff hs hπ e').mp he')

/-- Dantzig's simplex pivot rule on `mdpLP` at `policyBasis G s π` coincides 1-to-1 with
Dantzig's policy iteration rule at `π`. -/
theorem isDantzigSimplexPivot_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (B' : Finset (NonSinkEdge G s)) :
    LinearProgramming.IsDantzigSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (policyBasis G s π) B' ↔
      ∃ π' : Policy G, G.IsDantzigStep π π' ∧ B' = policyBasis G s π' := by
  rw [LinearProgramming.isDantzigSimplexPivot_iff]
  constructor
  · rintro ⟨e, hpiv, hmax⟩
    obtain ⟨himp, rfl⟩ := (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e B').mp hpiv
    refine ⟨G.applySwitch π e.1.1.1 e.1.1.2 himp.mem_agentEdges,
      (G.isDantzigStep_iff π _).mpr ⟨e.1.1.1, e.1.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩, rfl⟩
    let e' : NonSinkEdge G s := ⟨⟨(u', v'), h'.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ h'⟩
    have hle := hmax e' ((isEnteringVar_policyBasis_iff hs hπ e').mpr h')
    rw [simplexReducedCost_policyBasis hs hπ e', simplexReducedCost_policyBasis hs hπ e] at hle
    exact hle
  · rintro ⟨π', hstep, rfl⟩
    obtain ⟨u, v, himp, rfl, hmax⟩ := (G.isDantzigStep_iff π π').mp hstep
    let e : NonSinkEdge G s := ⟨⟨(u, v), himp.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ himp⟩
    refine ⟨e, (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e _).mpr ⟨himp, rfl⟩,
      fun e' he' ↦ ?_⟩
    rw [simplexReducedCost_policyBasis hs hπ e', simplexReducedCost_policyBasis hs hπ e]
    exact hmax e'.1.1.1 e'.1.1.2 ((isEnteringVar_policyBasis_iff hs hπ e').mp he')

/-- The Largest Increase simplex pivot rule on `mdpLP` at `policyBasis G s π` coincides 1-to-1
with the Largest Increase policy iteration rule at `π`. -/
theorem isLargestIncreaseSimplexPivot_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (B' : Finset (NonSinkEdge G s)) :
    LinearProgramming.IsLargestIncreaseSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (policyBasis G s π) B' ↔
      ∃ π' : Policy G, G.IsLargestIncreaseStep π π' ∧ B' = policyBasis G s π' := by
  rw [LinearProgramming.isLargestIncreaseSimplexPivot_iff]
  constructor
  · rintro ⟨⟨e, hpiv⟩, hmax⟩
    obtain ⟨himp, rfl⟩ := (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e B').mp hpiv
    let π' := G.applySwitch π e.1.1.1 e.1.1.2 himp.mem_agentEdges
    have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
    refine ⟨π', (G.isLargestIncreaseStep_iff π π').mpr
      ⟨e.1.1.1, e.1.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩, rfl⟩
    let e'' : NonSinkEdge G s := ⟨⟨(u', v'), h'.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ h'⟩
    let π'' := G.applySwitch π u' v' h'.mem_agentEdges
    have hπ'' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex h'
    have hpiv'' : LinearProgramming.IsSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (policyBasis G s π) e'' (policyBasis G s π'') :=
      (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e'' _).mpr ⟨h', rfl⟩
    have hle := hmax e'' (policyBasis G s π'') hpiv''
    rwa [dotProduct_basicSolution_policyBasis hs hπ'',
      dotProduct_basicSolution_policyBasis hs hπ'] at hle
  · rintro ⟨π', hstep, rfl⟩
    obtain ⟨u, v, himp, rfl, hmax⟩ := (G.isLargestIncreaseStep_iff π π').mp hstep
    let e : NonSinkEdge G s := ⟨⟨(u, v), himp.mem_agentEdges⟩,
      nonSinkEdge_of_isImprovingSwitch hs hπ himp⟩
    let π' := G.applySwitch π u v himp.mem_agentEdges
    have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
    refine ⟨⟨e, (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e _).mpr ⟨himp, rfl⟩⟩,
      fun e'' B'' hpiv'' ↦ ?_⟩
    obtain ⟨h'', rfl⟩ := (isSimplexPivot_policyBasis_iff hs hπ hopt_ex e'' B'').mp hpiv''
    have hπ'' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex h''
    rw [dotProduct_basicSolution_policyBasis hs hπ'', dotProduct_basicSolution_policyBasis hs hπ']
    exact hmax e''.1.1.1 e''.1.1.2 h''

/-- The Combined simplex pivot rule (Bland, Dantzig, or Largest Increase) on `mdpLP` at
`policyBasis G s π` coincides 1-to-1 with `G.IsCombinedStep order π`. -/
theorem isCombinedSimplexPivot_policyBasis_iff {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π : Policy G} (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (order : G.AgentEdge → ℕ) (B' : Finset (NonSinkEdge G s)) :
    LinearProgramming.IsCombinedSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
        (fun e ↦ order e.1) (policyBasis G s π) B' ↔
      ∃ π' : Policy G, G.IsCombinedStep order π π' ∧ B' = policyBasis G s π' := by
  rw [LinearProgramming.isCombinedSimplexPivot_iff,
    isBlandSimplexPivot_policyBasis_iff hs hπ hopt_ex order B',
    isDantzigSimplexPivot_policyBasis_iff hs hπ hopt_ex B',
    isLargestIncreaseSimplexPivot_policyBasis_iff hs hπ hopt_ex B']
  constructor
  · rintro (⟨π', h, rfl⟩ | ⟨π', h, rfl⟩ | ⟨π', h, rfl⟩)
    · exact ⟨π', (G.isCombinedStep_iff order π π').mpr (Or.inl h), rfl⟩
    · exact ⟨π', (G.isCombinedStep_iff order π π').mpr (Or.inr (Or.inl h)), rfl⟩
    · exact ⟨π', (G.isCombinedStep_iff order π π').mpr (Or.inr (Or.inr h)), rfl⟩
  · rintro ⟨π', h, rfl⟩
    rcases (G.isCombinedStep_iff order π π').mp h with h | h | h
    · exact Or.inl ⟨π', h, rfl⟩
    · exact Or.inr (Or.inl ⟨π', h, rfl⟩)
    · exact Or.inr (Or.inr ⟨π', h, rfl⟩)

/-- **Theorem 5, forward direction.** Any terminating PolicyIteration
run `trace` starting at a weak unichain policy `π₀` in an MDP `G` with sink `s` and a weak
unichain optimal policy translates directly to a terminating nondegenerate simplex run
`trace.map (policyBasis G s)` of identical length and linear LP dimensions. -/
theorem mdp_piRun_to_simplexRun {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π₀ : Policy G} (hπ₀ : G.IsWeakUnichain π₀)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    {step_pi : Policy G → Policy G → Prop}
    {step_lp : Finset (NonSinkEdge G s) → Finset (NonSinkEdge G s) → Prop}
    (hstep : ∀ π : Policy G, G.IsWeakUnichain π → ∀ π' : Policy G,
      G.IsPIStep π π' ∧ step_pi π π' → step_lp (policyBasis G s π) (policyBasis G s π'))
    {trace : List (Policy G)} (hrun : G.IsPIRun step_pi π₀ trace) :
    let simplexTrace := trace.map (policyBasis G s)
    LinearProgramming.IsSimplexRun (mdpMatrix G s) (mdpCost G s) step_lp
        (policyBasis G s π₀) simplexTrace ∧
      simplexTrace.length = trace.length ∧
      simplexTrace.Nodup ∧
      (∀ B ∈ simplexTrace,
        LinearProgramming.IsNondegenerateBasis (mdpMatrix G s) (mdpRhs VA s) B) ∧
      Fintype.card (NonSinkVA VA s) ≤ Fintype.card VA ∧
      Fintype.card (NonSinkEdge G s) ≤ Fintype.card G.AgentEdge := by
  have hvisit := G.policyIteration_visits_weakUnichain_and_optimal hπ₀ hopt_ex hrun
  obtain ⟨hwu, hnodup, _, _, _⟩ := hvisit
  obtain ⟨hne, hhead, hchain, hlast⟩ := (G.isPIRun_iff step_pi π₀ trace).mp hrun
  have hmap_ne : trace.map (policyBasis G s) ≠ [] := by simp [hne]
  have hmap_head : (trace.map (policyBasis G s)).head hmap_ne = policyBasis G s π₀ := by
    rw [List.head_map, hhead]
  have hmap_chain : (trace.map (policyBasis G s)).IsChain step_lp := by
    rw [List.isChain_map]
    exact hchain.imp_of_mem_imp fun π₁ π₂ h₁ _ hstep₁₂ ↦ hstep π₁ (hwu π₁ h₁) π₂ hstep₁₂
  have hmap_last : ∀ e, ¬ LinearProgramming.IsEnteringVar (mdpMatrix G s) (mdpCost G s)
      ((trace.map (policyBasis G s)).getLast hmap_ne) e := by
    intro e he
    rw [List.getLast_map] at he
    have hlast_wu := hwu _ (List.getLast_mem hne)
    exact hlast ⟨e.1.1.1, e.1.1.2, (isEnteringVar_policyBasis_iff hs hlast_wu e).mp he⟩
  refine ⟨(LinearProgramming.isSimplexRun_iff).mpr ⟨hmap_ne, hmap_head, hmap_chain, hmap_last⟩,
    List.length_map _, hnodup.map (policyBasis_injective hs), fun B hB ↦ ?_,
    card_nonSinkVA_le s, card_nonSinkEdge_le G s⟩
  obtain ⟨π, hπ_mem, rfl⟩ := List.mem_map.mp hB
  exact isNondegenerateBasis_policyBasis hs (hwu π hπ_mem)

/-- **Theorem 5, trace lifting.** Any terminating simplex run on
`(mdpMatrix G s, mdpRhs VA s, mdpCost G s)` starting at `policyBasis G s π₀` lifts uniquely to a
terminating PolicyIteration run `trace` with `simplexTrace = trace.map (policyBasis G s)`. -/
theorem simplexRun_to_mdp_piRun {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π₀ : Policy G} (hπ₀ : G.IsWeakUnichain π₀)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    {step_pi : Policy G → Policy G → Prop}
    {step_lp : Finset (NonSinkEdge G s) → Finset (NonSinkEdge G s) → Prop}
    (hstep : ∀ π : Policy G, G.IsWeakUnichain π → ∀ B' : Finset (NonSinkEdge G s),
      step_lp (policyBasis G s π) B' →
        ∃ π' : Policy G, G.IsPIStep π π' ∧ step_pi π π' ∧ B' = policyBasis G s π')
    {simplexTrace : List (Finset (NonSinkEdge G s))}
    (hrun : LinearProgramming.IsSimplexRun (mdpMatrix G s) (mdpCost G s) step_lp
      (policyBasis G s π₀) simplexTrace) :
    ∃ trace : List (Policy G), G.IsPIRun step_pi π₀ trace ∧
      simplexTrace = trace.map (policyBasis G s) := by
  have hrec : ∀ (l : List (Finset (NonSinkEdge G s))) (π : Policy G), G.IsWeakUnichain π →
      ∀ (hne : l ≠ []), l.head hne = policyBasis G s π → l.IsChain step_lp →
        (∀ e, ¬ LinearProgramming.IsEnteringVar (mdpMatrix G s) (mdpCost G s)
          (l.getLast hne) e) →
        ∃ trace : List (Policy G), G.IsPIRun step_pi π trace ∧ l = trace.map (policyBasis G s) := by
    intro l
    induction l with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons B₀ tl ih =>
      intro π hπ _ hhead hchain hlast
      have hB₀ : B₀ = policyBasis G s π := hhead
      subst hB₀
      cases tl with
      | nil =>
        refine ⟨[π], (G.isPIRun_iff step_pi π [π]).mpr
          ⟨List.cons_ne_nil _ _, rfl, List.isChain_singleton _, ?_⟩, rfl⟩
        rintro ⟨u, v, himp⟩
        have hu : u ≠ s := nonSinkEdge_of_isImprovingSwitch hs hπ himp
        let e : NonSinkEdge G s := ⟨⟨(u, v), himp.mem_agentEdges⟩, hu⟩
        exact hlast e ((isEnteringVar_policyBasis_iff hs hπ e).mpr himp)
      | cons B₁ tl' =>
        rw [List.isChain_cons_cons] at hchain
        obtain ⟨π₁, hpi₁, hst₁, hB₁⟩ := hstep π hπ B₁ hchain.1
        obtain ⟨u, v, himp, rfl⟩ := (G.isPIStep_iff π π₁).mp hpi₁
        have hπ₁ := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
        have hlast' : ∀ e, ¬ LinearProgramming.IsEnteringVar (mdpMatrix G s) (mdpCost G s)
            ((B₁ :: tl').getLast (List.cons_ne_nil _ _)) e := by
          simpa [List.getLast_cons (List.cons_ne_nil B₁ tl')] using hlast
        obtain ⟨trace', hrun', hl'⟩ := ih _ hπ₁ (List.cons_ne_nil _ _) hB₁ hchain.2 hlast'
        obtain ⟨hne', hhead', hchain', hlast''⟩ := (G.isPIRun_iff step_pi _ trace').mp hrun'
        refine ⟨π :: trace', (G.isPIRun_iff step_pi π (π :: trace')).mpr
          ⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩, ?_⟩
        · refine hchain'.cons fun y hy ↦ ?_
          have hy_eq : y = G.applySwitch π u v himp.mem_agentEdges := by
            rw [List.head?_eq_some_head hne'] at hy
            exact (Option.mem_some_iff.mp hy).symm.trans hhead'
          subst hy_eq
          exact ⟨(G.isPIStep_iff π _).mpr ⟨u, v, himp, rfl⟩, hst₁⟩
        · simpa [List.getLast_cons hne'] using hlast''
        · simp [hl']
  obtain ⟨hne, hhead, hchain, hlast⟩ := (LinearProgramming.isSimplexRun_iff).mp hrun
  exact hrec simplexTrace π₀ hπ₀ hne hhead hchain hlast

/-- Combined-rule specialization of Theorem 5: PolicyIteration runs under Bland, Dantzig,
Largest Increase, or any combination correspond to simplex runs of equal length. -/
theorem mdp_piRun_combined_to_simplexRun {G : MDP VA VR} {s : VA} (hs : G.IsSink s)
    {π₀ : Policy G} (hπ₀ : G.IsWeakUnichain π₀)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (order : G.AgentEdge → ℕ) {trace : List (Policy G)}
    (hrun : G.IsPIRun (G.IsCombinedStep order) π₀ trace) :
    let simplexTrace := trace.map (policyBasis G s)
    LinearProgramming.IsSimplexRun (mdpMatrix G s) (mdpCost G s)
        (LinearProgramming.IsCombinedSimplexPivot (mdpMatrix G s) (mdpRhs VA s) (mdpCost G s)
          (fun e ↦ order e.1))
        (policyBasis G s π₀) simplexTrace ∧
      simplexTrace.length = trace.length ∧
      simplexTrace.Nodup ∧
      (∀ B ∈ simplexTrace,
        LinearProgramming.IsNondegenerateBasis (mdpMatrix G s) (mdpRhs VA s) B) ∧
      Fintype.card (NonSinkVA VA s) ≤ Fintype.card VA ∧
      Fintype.card (NonSinkEdge G s) ≤ Fintype.card G.AgentEdge :=
  mdp_piRun_to_simplexRun hs hπ₀ hopt_ex
    (fun _ hπ π' ⟨_, hcomb⟩ ↦
      (isCombinedSimplexPivot_policyBasis_iff hs hπ hopt_ex order _).mpr ⟨π', hcomb, rfl⟩)
    hrun

end PivotAndRunCorrespondence

end Papers.arxiv_2309_14034
