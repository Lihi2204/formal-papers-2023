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

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2309_14034.MDPDefs

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Bellman Equations, Policy Values, and Switch Monotonicity for MDPs

This module formalizes expected total rewards, the Bellman equations (`MDP.SatisfiesBellman`),
canonical policy values via absorbing fundamental matrices (`MDP.policyValue`), reduced costs
(`MDP.reducedCost`), single policy switches (`MDP.applySwitch`), monotonicity, and exact
value-sum identities from Disser and Mosis (`arXiv:2309.14034v1`, Section 2 and Section 4),
under standard Lean axioms.

## Main declarations

* `MDP.policyStepReward`, `MDP.policyHorizonReward`, `MDP.expectedTotalReward`.
* `MDP.SatisfiesBellman`, `MDP.policyValue`, `MDP.satisfiesBellman_policyValue`,
  `MDP.eq_policyValue_of_satisfiesBellman`, `MDP.tendsto_policyHorizonReward_policyValue`,
  `MDP.expectedTotalReward_eq_policyValue`, `MDP.IsOptimalPolicy`,
  `MDP.isOptimalPolicy_of_reducedCost_nonpos`.
* `MDP.reducedCost`, `MDP.IsImprovingSwitch`, `MDP.IsImprovingSwitch.mem_agentEdges`,
  `MDP.IsImprovingSwitch.reducedCost_pos`, `MDP.applySwitch`,
  `MDP.applySwitch_residual`, `MDP.policyValue_applySwitch_sub`,
  `MDP.policyValue_le_applySwitch`, `MDP.policyValue_add_reducedCost_le_applySwitch`,
  `MDP.policyValue_lt_applySwitch`, `MDP.reducedCost_le_sum_policyValue_sub`,
  `MDP.sum_policyValue_sub_eq_reducedCost`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2309_14034

/-! ### Part 3: Bellman Equations, Policy Values, and Expected Total Reward Optimality -/

section StepReward

variable {VA VR : Type*} [Fintype VA] [Fintype VR]

/-- One-step reward vector `r_π` on `VA ⊕ VR` (`G.reward u (π u)` at `Sum.inl u`, `0` at
`Sum.inr u`). -/
def MDP.policyStepReward (G : MDP VA VR) (π : Policy G) : VA ⊕ VR → ℝ
  | Sum.inl u => G.reward u (π u)
  | Sum.inr _ => 0

/-- Definitional equality for `MDP.policyStepReward`. -/
theorem MDP.policyStepReward_def (G : MDP VA VR) (π : Policy G) :
    G.policyStepReward π = fun x ↦ match x with
      | Sum.inl u => G.reward u (π u)
      | Sum.inr _ => 0 := by
  rfl

/-- Evaluation of `MDP.policyStepReward` on an agent vertex. -/
@[simp, grind =]
theorem MDP.policyStepReward_inl (G : MDP VA VR) (π : Policy G) (u : VA) :
    G.policyStepReward π (Sum.inl u) = G.reward u (π u) := by
  rfl

/-- Evaluation of `MDP.policyStepReward` on a randomization vertex. -/
@[simp, grind =]
theorem MDP.policyStepReward_inr (G : MDP VA VR) (π : Policy G) (u : VR) :
    G.policyStepReward π (Sum.inr u) = 0 := by
  rfl

/-- Applying the single switch `(u, v) ∈ G.agentEdges` to `π` produces the policy `π^{(u,v)}`. -/
def MDP.applySwitch [DecidableEq VA] (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR)
    (he : (u, v) ∈ G.agentEdges) : Policy G where
  toFun w := if w = u then v else π w
  mem_agentEdges w := by
    by_cases hw : w = u
    · subst hw; simpa using he
    · simpa [hw] using π.mem_agentEdges w

/-- Pointwise evaluation of `MDP.applySwitch`. -/
@[simp, grind =]
theorem MDP.applySwitch_apply [DecidableEq VA] (G : MDP VA VR) (π : Policy G) (u : VA)
    (v : VA ⊕ VR) (he : (u, v) ∈ G.agentEdges) (w : VA) :
    G.applySwitch π u v he w = if w = u then v else π w := by
  rfl

end StepReward

section ValueAndOptimality

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- The `N`-step expected cumulative reward vector `∑_{t < N} P_π^t r_π`. -/
def MDP.policyHorizonReward (G : MDP VA VR) (π : Policy G) (N : ℕ) : VA ⊕ VR → ℝ :=
  ∑ t ∈ Finset.range N, ((G.policyMatrix π) ^ t) *ᵥ G.policyStepReward π

/-- Definitional equality for `MDP.policyHorizonReward`. -/
theorem MDP.policyHorizonReward_def (G : MDP VA VR) (π : Policy G) (N : ℕ) :
    G.policyHorizonReward π N =
      ∑ t ∈ Finset.range N, ((G.policyMatrix π) ^ t) *ᵥ G.policyStepReward π := by
  rfl

/-- Pointwise evaluation of `MDP.policyHorizonReward`. -/
@[simp, grind =]
theorem MDP.policyHorizonReward_apply (G : MDP VA VR) (π : Policy G) (N : ℕ) (u : VA ⊕ VR) :
    G.policyHorizonReward π N u =
      ∑ t ∈ Finset.range N, (((G.policyMatrix π) ^ t) *ᵥ G.policyStepReward π) u := by
  simp [policyHorizonReward]

/-- Expected total reward `liminf_{N → ∞} ∑_{t < N} (P_π^t r_π)(u)` in `EReal`. -/
noncomputable def MDP.expectedTotalReward (G : MDP VA VR) (π : Policy G) (u : VA ⊕ VR) : EReal :=
  Filter.liminf (fun N : ℕ ↦ (G.policyHorizonReward π N u : EReal)) Filter.atTop

/-- Definitional equality for `MDP.expectedTotalReward`. -/
theorem MDP.expectedTotalReward_def (G : MDP VA VR) (π : Policy G) (u : VA ⊕ VR) :
    G.expectedTotalReward π u =
      Filter.liminf (fun N : ℕ ↦ (G.policyHorizonReward π N u : EReal)) Filter.atTop := by
  rfl

/-- The Bellman equations for a policy `π` on `G`, together with `val (Sum.inl s) = 0` at any
sink `s`. -/
def MDP.SatisfiesBellman (G : MDP VA VR) (π : Policy G) (val : VA ⊕ VR → ℝ) : Prop :=
  (∀ u : VA, val (Sum.inl u) = G.reward u (π u) + val (π u)) ∧
    (∀ u : VR, val (Sum.inr u) = ∑ v ∈ G.outNeighbors (Sum.inr u), G.prob u v * val v) ∧
    (∀ s : VA, G.IsSink s → val (Sum.inl s) = 0)

/-- Definitional equality for `MDP.SatisfiesBellman`. -/
theorem MDP.satisfiesBellman_def (G : MDP VA VR) (π : Policy G) (val : VA ⊕ VR → ℝ) :
    G.SatisfiesBellman π val =
      ((∀ u : VA, val (Sum.inl u) = G.reward u (π u) + val (π u)) ∧
        (∀ u : VR, val (Sum.inr u) = ∑ v ∈ G.outNeighbors (Sum.inr u), G.prob u v * val v) ∧
        (∀ s : VA, G.IsSink s → val (Sum.inl s) = 0)) := by
  rfl

/-- Unfolding equivalence for `MDP.SatisfiesBellman`. -/
@[simp, grind =]
theorem MDP.satisfiesBellman_iff (G : MDP VA VR) (π : Policy G) (val : VA ⊕ VR → ℝ) :
    G.SatisfiesBellman π val ↔
      ((∀ u : VA, val (Sum.inl u) = G.reward u (π u) + val (π u)) ∧
        (∀ u : VR, val (Sum.inr u) = ∑ v ∈ G.outNeighbors (Sum.inr u), G.prob u v * val v) ∧
        (∀ s : VA, G.IsSink s → val (Sum.inl s) = 0)) := by
  exact Iff.rfl

/-- Agent-vertex Bellman equation projection. -/
theorem MDP.SatisfiesBellman.agent_eq {G : MDP VA VR} {π : Policy G} {val : VA ⊕ VR → ℝ}
    (h : G.SatisfiesBellman π val) (u : VA) :
    val (Sum.inl u) = G.reward u (π u) + val (π u) :=
  h.1 u

/-- Randomization-vertex Bellman equation projection. -/
theorem MDP.SatisfiesBellman.rand_eq {G : MDP VA VR} {π : Policy G} {val : VA ⊕ VR → ℝ}
    (h : G.SatisfiesBellman π val) (u : VR) :
    val (Sum.inr u) = ∑ v ∈ G.outNeighbors (Sum.inr u), G.prob u v * val v :=
  h.2.1 u

/-- Sink value projection for a Bellman solution. -/
theorem MDP.SatisfiesBellman.sink_eq {G : MDP VA VR} {π : Policy G} {val : VA ⊕ VR → ℝ}
    (h : G.SatisfiesBellman π val) {s : VA} (hs : G.IsSink s) :
    val (Sum.inl s) = 0 :=
  h.2.2 s hs

/-- Matrix form of the Bellman equations: `val = r_π + P_π *ᵥ val` and `val (Sum.inl s) = 0`
at any sink `s`. -/
theorem MDP.satisfiesBellman_iff_mulVec (G : MDP VA VR) (π : Policy G) (val : VA ⊕ VR → ℝ) :
    G.SatisfiesBellman π val ↔
      val = G.policyStepReward π + G.policyMatrix π *ᵥ val ∧
        ∀ s : VA, G.IsSink s → val (Sum.inl s) = 0 := by
  rw [satisfiesBellman_iff]
  constructor
  · rintro ⟨ha, hr, hs⟩
    refine ⟨funext fun x ↦ ?_, hs⟩
    rcases x with u | u
    · simpa [G.policyMatrix_mulVec_inl] using ha u
    · simpa [G.policyMatrix_mulVec_inr] using hr u
  · rintro ⟨heq, hs⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, hs⟩
    · simpa [G.policyMatrix_mulVec_inl] using congrFun heq (Sum.inl u)
    · simpa [G.policyMatrix_mulVec_inr] using congrFun heq (Sum.inr u)

/-- The canonical policy value function `Val_{π,G} : VA ⊕ VR → ℝ`, defined via the absorbing
fundamental matrix `(1 - Q_π)⁻¹` on non-sink states whenever `π` is weak unichain (and `0`
otherwise). -/
noncomputable def MDP.policyValue (G : MDP VA VR) (π : Policy G) : VA ⊕ VR → ℝ := by
  classical
  exact if h : ∃ s : VA, G.IsSink s ∧ G.IsWeakUnichain π then
    let s := h.choose
    fun u ↦
      if hu : u = Sum.inl s then 0
      else ((1 - G.transientMatrix π s)⁻¹ *ᵥ (fun i ↦ G.policyStepReward π i.1)) ⟨u, hu⟩
  else 0

/-- Definitional equality for `MDP.policyValue`. -/
theorem MDP.policyValue_def (G : MDP VA VR) (π : Policy G) :
    G.policyValue π = by
      classical
      exact if h : ∃ s : VA, G.IsSink s ∧ G.IsWeakUnichain π then
        let s := h.choose
        fun u ↦
          if hu : u = Sum.inl s then 0
          else ((1 - G.transientMatrix π s)⁻¹ *ᵥ (fun i ↦ G.policyStepReward π i.1)) ⟨u, hu⟩
      else 0 := by
  rfl

/-- At a sink `s`, `G.policyValue π (Sum.inl s) = 0` for every policy `π`. -/
@[simp, grind =]
theorem MDP.policyValue_sink (G : MDP VA VR) (π : Policy G) {s : VA} (hs : G.IsSink s) :
    G.policyValue π (Sum.inl s) = 0 := by
  dsimp only [MDP.policyValue]
  split_ifs with h
  · have hss : h.choose = s := h.choose_spec.1.eq hs
    dsimp only
    split_ifs with hu
    · rfl
    · exact absurd (congrArg Sum.inl hss.symm) hu
  · rfl

/-- Explicit fundamental-matrix formula for `G.policyValue π` on non-sink states when `π` is weak
unichain with sink `s`. -/
theorem MDP.policyValue_of_ne_sink {G : MDP VA VR} {π : Policy G} (hπ : G.IsWeakUnichain π)
    {s : VA} (hs : G.IsSink s) {u : VA ⊕ VR} (hu : u ≠ Sum.inl s) :
    G.policyValue π u =
      ((1 - G.transientMatrix π s)⁻¹ *ᵥ (fun i ↦ G.policyStepReward π i.1)) ⟨u, hu⟩ := by
  have hex : ∃ s' : VA, G.IsSink s' ∧ G.IsWeakUnichain π := ⟨s, hs, hπ⟩
  dsimp only [MDP.policyValue]
  split_ifs
  have hss : hex.choose = s := hex.choose_spec.1.eq hs
  dsimp only
  split_ifs with hu'
  · exact absurd (hss ▸ hu') hu
  · subst hss
    rfl

/-- For every weak unichain policy `π`, `G.policyValue π` satisfies the Bellman equations. -/
theorem MDP.satisfiesBellman_policyValue {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) : G.SatisfiesBellman π (G.policyValue π) := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hblock := hπ.isAbsorbingBlock hs
  rw [G.satisfiesBellman_iff_mulVec]
  refine ⟨funext fun x ↦ ?_, fun s' hs' ↦ G.policyValue_sink π hs'⟩
  rw [Pi.add_apply]
  by_cases hx : x = Sum.inl s
  · subst hx
    rw [G.policyValue_sink π hs, G.policyStepReward_inl, π.apply_sink hs, hs.reward_self,
      G.policyMatrix_mulVec_inl, π.apply_sink hs, G.policyValue_sink π hs, add_zero]
  · let i : {u : VA ⊕ VR // u ≠ Sum.inl s} := ⟨x, hx⟩
    have hval_res : (fun j : {u : VA ⊕ VR // u ≠ Sum.inl s} ↦ G.policyValue π j.1) =
        (1 - G.transientMatrix π s)⁻¹ *ᵥ (fun j ↦ G.policyStepReward π j.1) := by
      ext j
      exact G.policyValue_of_ne_sink hπ hs j.2
    have hmul : ((1 - G.transientMatrix π s) *ᵥ (fun j ↦ G.policyValue π j.1)) i =
        G.policyStepReward π x := by
      rw [hval_res, Matrix.mulVec_mulVec, hblock.one_sub_mul_inv, Matrix.one_mulVec]
    rw [G.one_sub_transient_mulVec_restrict (π := π) hs (G.policyValue_sink π hs) i] at hmul
    change G.policyValue π x - (G.policyMatrix π *ᵥ G.policyValue π) x = G.policyStepReward π x
      at hmul
    linarith

/-- **Uniqueness of Bellman solutions.** For any weak unichain policy `π`, every solution of
`G.SatisfiesBellman π val` equals `G.policyValue π`. -/
theorem MDP.eq_policyValue_of_satisfiesBellman {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {val : VA ⊕ VR → ℝ} (hval : G.SatisfiesBellman π val) :
    val = G.policyValue π := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hblock := hπ.isAbsorbingBlock hs
  obtain ⟨heq, hzero⟩ := (G.satisfiesBellman_iff_mulVec π val).mp hval
  have hs0 : val (Sum.inl s) = 0 := hzero s hs
  let v_res : {u : VA ⊕ VR // u ≠ Sum.inl s} → ℝ := fun i ↦ val i.1
  let r_res : {u : VA ⊕ VR // u ≠ Sum.inl s} → ℝ := fun i ↦ G.policyStepReward π i.1
  have hsys : (1 - G.transientMatrix π s) *ᵥ v_res = r_res := by
    ext i
    have h1 := G.one_sub_transient_mulVec_restrict (π := π) hs hs0 i
    change ((1 - G.transientMatrix π s) *ᵥ v_res) i = val i.1 - (G.policyMatrix π *ᵥ val) i.1
      at h1
    rw [h1]
    have hi := congrFun heq i.1
    rw [Pi.add_apply] at hi
    dsimp only [r_res]
    linarith
  have hsol : v_res = (1 - G.transientMatrix π s)⁻¹ *ᵥ r_res := by
    have h1 : ((1 - G.transientMatrix π s)⁻¹ * (1 - G.transientMatrix π s)) *ᵥ v_res = v_res := by
      rw [hblock.inv_mul_one_sub, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hsys] at h1
    exact h1.symm
  ext x
  by_cases hx : x = Sum.inl s
  · subst hx; rw [hs0, G.policyValue_sink π hs]
  · rw [G.policyValue_of_ne_sink hπ hs hx]
    exact congrFun hsol ⟨x, hx⟩

private lemma sum_pow_mulVec_sub (P : Matrix (VA ⊕ VR) (VA ⊕ VR) ℝ) (val : VA ⊕ VR → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (P ^ t) *ᵥ (val - P *ᵥ val) = val - (P ^ N) *ᵥ val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For a weak unichain policy `π`, finite-horizon expected rewards converge to
`G.policyValue π`. -/
theorem MDP.tendsto_policyHorizonReward_policyValue {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) (u : VA ⊕ VR) :
    Tendsto (fun N : ℕ ↦ G.policyHorizonReward π N u) atTop (𝓝 (G.policyValue π u)) := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hblock := hπ.isAbsorbingBlock hs
  have hbell := (G.satisfiesBellman_iff_mulVec π (G.policyValue π)).mp
    (G.satisfiesBellman_policyValue hπ)
  have hr_eq : G.policyStepReward π = G.policyValue π - G.policyMatrix π *ᵥ G.policyValue π := by
    ext x
    have hx := congrFun hbell.1 x
    rw [Pi.add_apply] at hx
    simp only [Pi.sub_apply]
    linarith
  have htele (N : ℕ) :
      G.policyHorizonReward π N u =
        G.policyValue π u - (((G.policyMatrix π) ^ N) *ᵥ G.policyValue π) u := by
    have hsum := congrFun (sum_pow_mulVec_sub (G.policyMatrix π) (G.policyValue π) N) u
    simpa [policyHorizonReward, hr_eq] using hsum
  simp_rw [htele]
  suffices hzero : Tendsto (fun N : ℕ ↦ (((G.policyMatrix π) ^ N) *ᵥ G.policyValue π) u)
      atTop (𝓝 0) by
    simpa [sub_zero] using tendsto_const_nhds.sub hzero
  by_cases hu : u = Sum.inl s
  · subst hu
    have hconst (N : ℕ) : (((G.policyMatrix π) ^ N) *ᵥ G.policyValue π) (Sum.inl s) = 0 := by
      have habs := G.isAbsorbingState_policyMatrix_sink hs π
      simp [Matrix.mulVec, dotProduct, habs.pow_apply (G.isStochasticMatrix_policyMatrix π),
        G.policyValue_sink π hs]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hrew (N : ℕ) : (((G.policyMatrix π) ^ N) *ᵥ G.policyValue π) u =
        ∑ j : {x : VA ⊕ VR // x ≠ Sum.inl s},
          ((G.transientMatrix π s) ^ N) ⟨u, hu⟩ j * G.policyValue π j.1 := by
      let e := MDP.sinkPartitionEquiv VA VR s
      have hsum :
          (((G.policyMatrix π) ^ N) *ᵥ G.policyValue π) u =
            ∑ x : {x : VA ⊕ VR // x ≠ Sum.inl s} ⊕ Unit,
              ((G.policyMatrix π) ^ N) u (e x) * G.policyValue π (e x) := by
        simpa [Matrix.mulVec, dotProduct] using
          (e.sum_comp fun v ↦ ((G.policyMatrix π) ^ N) u v * G.policyValue π v).symm
      rw [hsum, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, e, MDP.sinkPartitionEquiv_inl, MDP.sinkPartitionEquiv_inr,
        G.policyValue_sink π hs, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.transientMatrix_pow_apply hs π N ⟨u, hu⟩ j]
    simp_rw [hrew]
    refine tendsto_sum_zero Finset.univ fun j _ ↦ ?_
    simpa using (hblock.tendsto_pow_apply_zero ⟨u, hu⟩ j).mul_const (G.policyValue π j.1)

/-- For a weak unichain policy `π`, the expected total reward equals
`(G.policyValue π u : EReal)`. -/
theorem MDP.expectedTotalReward_eq_policyValue {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) (u : VA ⊕ VR) :
    G.expectedTotalReward π u = (G.policyValue π u : EReal) := by
  rw [expectedTotalReward_def]
  exact (EReal.tendsto_coe.mpr (G.tendsto_policyHorizonReward_policyValue hπ u)).liminf_eq

/-- A policy `π` is **optimal** (with respect to the expected total reward criterion) if its
expected total reward dominates every policy `π'` from every agent vertex `v : VA`. -/
def MDP.IsOptimalPolicy (G : MDP VA VR) (π : Policy G) : Prop :=
  ∀ (π' : Policy G) (v : VA),
    G.expectedTotalReward π' (Sum.inl v) ≤ G.expectedTotalReward π (Sum.inl v)

/-- Definitional equality for `MDP.IsOptimalPolicy`. -/
theorem MDP.isOptimalPolicy_def (G : MDP VA VR) (π : Policy G) :
    G.IsOptimalPolicy π =
      ∀ (π' : Policy G) (v : VA),
        G.expectedTotalReward π' (Sum.inl v) ≤ G.expectedTotalReward π (Sum.inl v) := by
  rfl

/-- Unfolding equivalence for `MDP.IsOptimalPolicy`. -/
@[simp, grind =]
theorem MDP.isOptimalPolicy_iff (G : MDP VA VR) (π : Policy G) :
    G.IsOptimalPolicy π ↔
      ∀ (π' : Policy G) (v : VA),
        G.expectedTotalReward π' (Sum.inl v) ≤ G.expectedTotalReward π (Sum.inl v) := by
  exact Iff.rfl

/-- For two weak unichain policies, expected total reward comparison agrees with `policyValue`. -/
theorem MDP.expectedTotalReward_le_iff_policyValue_le {G : MDP VA VR} {π π' : Policy G}
    (hπ : G.IsWeakUnichain π) (hπ' : G.IsWeakUnichain π') :
    (∀ v : VA, G.expectedTotalReward π' (Sum.inl v) ≤ G.expectedTotalReward π (Sum.inl v)) ↔
      ∀ v : VA, G.policyValue π' (Sum.inl v) ≤ G.policyValue π (Sum.inl v) := by
  simp_rw [G.expectedTotalReward_eq_policyValue hπ, G.expectedTotalReward_eq_policyValue hπ',
    EReal.coe_le_coe_iff]

/-- Reduced cost `z_{π,G}(u, v) = r(u, v) + Val_π(v) - Val_π(u)` of an agent edge `(u, v)`. -/
noncomputable def MDP.reducedCost (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR) : ℝ :=
  G.reward u v + G.policyValue π v - G.policyValue π (Sum.inl u)

/-- Definitional equality for `MDP.reducedCost`. -/
theorem MDP.reducedCost_def (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR) :
    G.reducedCost π u v = G.reward u v + G.policyValue π v - G.policyValue π (Sum.inl u) := by
  rfl

/-- For a weak unichain policy `π`, every active edge `(u, π u)` has reduced cost `0`. -/
@[simp, grind =]
theorem MDP.reducedCost_self {G : MDP VA VR} {π : Policy G} (hπ : G.IsWeakUnichain π) (u : VA) :
    G.reducedCost π u (π u) = 0 := by
  have hbell := (G.satisfiesBellman_policyValue hπ).agent_eq u
  rw [reducedCost_def]
  linarith

/-- An agent edge `(u, v) ∈ G.agentEdges` is an **improving switch** for `π` if its reduced cost
is strictly positive. -/
def MDP.IsImprovingSwitch (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR) : Prop :=
  (u, v) ∈ G.agentEdges ∧ 0 < G.reducedCost π u v

/-- Definitional equality for `MDP.IsImprovingSwitch`. -/
theorem MDP.isImprovingSwitch_def (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR) :
    G.IsImprovingSwitch π u v = ((u, v) ∈ G.agentEdges ∧ 0 < G.reducedCost π u v) := by
  rfl

/-- Unfolding equivalence for `MDP.IsImprovingSwitch`. -/
@[simp, grind =]
theorem MDP.isImprovingSwitch_iff (G : MDP VA VR) (π : Policy G) (u : VA) (v : VA ⊕ VR) :
    G.IsImprovingSwitch π u v ↔ (u, v) ∈ G.agentEdges ∧ 0 < G.reducedCost π u v := by
  exact Iff.rfl

/-- Edge membership projection for an improving switch. -/
theorem MDP.IsImprovingSwitch.mem_agentEdges {G : MDP VA VR} {π : Policy G} {u : VA}
    {v : VA ⊕ VR} (h : G.IsImprovingSwitch π u v) : (u, v) ∈ G.agentEdges :=
  h.1

/-- Positive reduced-cost projection for an improving switch. -/
theorem MDP.IsImprovingSwitch.reducedCost_pos {G : MDP VA VR} {π : Policy G} {u : VA}
    {v : VA ⊕ VR} (h : G.IsImprovingSwitch π u v) : 0 < G.reducedCost π u v :=
  h.2

/-- No improving switch can originate at a sink `s` of a weak unichain policy. -/
theorem MDP.not_isImprovingSwitch_sink {G : MDP VA VR} {π : Policy G} (hπ : G.IsWeakUnichain π)
    {s : VA} (hs : G.IsSink s) (v : VA ⊕ VR) : ¬ G.IsImprovingSwitch π s v := by
  let _ := hπ
  rintro ⟨he, hpos⟩
  have hv : v = Sum.inl s := (hs.mem_agentEdges_iff v).mp he
  subst hv
  rw [reducedCost_def, hs.reward_self, G.policyValue_sink π hs] at hpos
  linarith

/-- **Sufficient condition for global optimality.** If `π` is weak unichain, has nonnegative value
function, and admits no improving switch, then `G.expectedTotalReward π' x ≤ G.policyValue π x`
for every policy `π'` and every vertex `x`, and in particular `G.IsOptimalPolicy π`. -/
theorem MDP.expectedTotalReward_le_policyValue_of_reducedCost_nonpos {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) (hnonneg : ∀ x : VA ⊕ VR, 0 ≤ G.policyValue π x)
    (hno : ∀ (u : VA) (v : VA ⊕ VR), (u, v) ∈ G.agentEdges → G.reducedCost π u v ≤ 0)
    (π' : Policy G) (x : VA ⊕ VR) :
    G.expectedTotalReward π' x ≤ (G.policyValue π x : EReal) := by
  have hbell := G.satisfiesBellman_policyValue hπ
  have hstep_le : ∀ y : VA ⊕ VR,
      G.policyStepReward π' y ≤ (G.policyValue π - G.policyMatrix π' *ᵥ G.policyValue π) y := by
    intro y
    rw [Pi.sub_apply]
    rcases y with u | u
    · rw [policyStepReward_inl, G.policyMatrix_mulVec_inl]
      have hrc := hno u (π' u) (π'.mem_agentEdges u)
      rw [reducedCost_def] at hrc
      linarith
    · rw [policyStepReward_inr, G.policyMatrix_mulVec_inr, hbell.rand_eq u, sub_self]
  have hhor_le (N : ℕ) : G.policyHorizonReward π' N x ≤ G.policyValue π x := by
    have hpow_le (t : ℕ) :
        (((G.policyMatrix π') ^ t) *ᵥ G.policyStepReward π') x ≤
          (((G.policyMatrix π') ^ t) *ᵥ (G.policyValue π - G.policyMatrix π' *ᵥ G.policyValue π))
            x := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hstep_le y) ?_
      exact (Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π') t).nonneg x y
    have hsum_le : G.policyHorizonReward π' N x ≤
        (G.policyValue π - ((G.policyMatrix π') ^ N) *ᵥ G.policyValue π) x := by
      rw [policyHorizonReward_apply, ← sum_pow_mulVec_sub]
      simpa using Finset.sum_le_sum fun t _ ↦ hpow_le t
    have hrem_nonneg : 0 ≤ (((G.policyMatrix π') ^ N) *ᵥ G.policyValue π) x := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_ (hnonneg y)
      exact (Matrix.isStochasticMatrix_pow (G.isStochasticMatrix_policyMatrix π') N).nonneg x y
    rw [Pi.sub_apply] at hsum_le
    linarith
  rw [expectedTotalReward_def]
  exact Filter.liminf_le_of_frequently_le'
    (Filter.Eventually.of_forall fun N ↦ EReal.coe_le_coe_iff.mpr (hhor_le N)).frequently

/-- **Optimality from nonpositive reduced costs and nonnegative values.** -/
theorem MDP.isOptimalPolicy_of_reducedCost_nonpos {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) (hnonneg : ∀ x : VA ⊕ VR, 0 ≤ G.policyValue π x)
    (hno : ∀ (u : VA) (v : VA ⊕ VR), (u, v) ∈ G.agentEdges → G.reducedCost π u v ≤ 0) :
    G.IsOptimalPolicy π := fun π' v ↦ by
  rw [G.expectedTotalReward_eq_policyValue hπ]
  exact G.expectedTotalReward_le_policyValue_of_reducedCost_nonpos hπ hnonneg hno π' (Sum.inl v)

end ValueAndOptimality

/-! ### Part 4: Policy-Switch Difference Identity, Value Monotonicity, and Sum Bounds -/

section SwitchMonotonicity

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- Residual of `G.policyValue π` under the switched policy `π' = G.applySwitch π u v he`:
it equals `G.reducedCost π u v` at `Sum.inl u` and `0` everywhere else. -/
theorem MDP.applySwitch_residual {G : MDP VA VR} {π : Policy G} (hπ : G.IsWeakUnichain π)
    (u : VA) (v : VA ⊕ VR) (he : (u, v) ∈ G.agentEdges) (x : VA ⊕ VR) :
    let π' := G.applySwitch π u v he
    G.policyStepReward π' x + (G.policyMatrix π' *ᵥ G.policyValue π) x - G.policyValue π x =
      if x = Sum.inl u then G.reducedCost π u v else 0 := by
  dsimp only
  have hbell := G.satisfiesBellman_policyValue hπ
  rcases x with w | w
  · rw [policyStepReward_inl, G.policyMatrix_mulVec_inl, applySwitch_apply]
    by_cases hwu : w = u
    · subst hwu; simp [reducedCost_def]
    · simp only [hwu, ↓reduceIte, Sum.inl.injEq]
      have hb := hbell.agent_eq w
      linarith
  · rw [policyStepReward_inr, G.policyMatrix_mulVec_inr, hbell.rand_eq w]
    simp

/-- **Exact policy-switch value difference identity.** For weak unichain `π` and
`π' = G.applySwitch π u v he` with sink `s` and `u ≠ s`, the change in value at any non-sink
vertex `x` equals `(1 - Q_{π'})⁻¹_{x, u} * z_π(u, v)`. -/
theorem MDP.policyValue_applySwitch_sub {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (he : (u, v) ∈ G.agentEdges)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v he)) {s : VA} (hs : G.IsSink s) (hus : u ≠ s)
    {x : VA ⊕ VR} (hx : x ≠ Sum.inl s) :
    let π' := G.applySwitch π u v he
    G.policyValue π' x - G.policyValue π x =
      (1 - G.transientMatrix π' s)⁻¹ ⟨x, hx⟩ ⟨Sum.inl u, by simpa using hus⟩ *
        G.reducedCost π u v := by
  dsimp only
  let π' := G.applySwitch π u v he
  have hblock' := hπ'.isAbsorbingBlock hs
  have hbell' := (G.satisfiesBellman_iff_mulVec π' (G.policyValue π')).mp
    (G.satisfiesBellman_policyValue hπ')
  let d : VA ⊕ VR → ℝ := G.policyValue π' - G.policyValue π
  have hd_zero : d (Sum.inl s) = 0 := by
    simp [d, G.policyValue_sink _ hs]
  let d_res : {y : VA ⊕ VR // y ≠ Sum.inl s} → ℝ := fun i ↦ d i.1
  let rhs : {y : VA ⊕ VR // y ≠ Sum.inl s} → ℝ :=
    fun i ↦ if i = ⟨Sum.inl u, by simpa using hus⟩ then G.reducedCost π u v else 0
  have hsys : (1 - G.transientMatrix π' s) *ᵥ d_res = rhs := by
    ext i
    have h1 := G.one_sub_transient_mulVec_restrict (π := π') hs hd_zero i
    change ((1 - G.transientMatrix π' s) *ᵥ d_res) i = d i.1 - (G.policyMatrix π' *ᵥ d) i.1 at h1
    rw [h1]
    have hres := G.applySwitch_residual hπ u v he i.1
    change G.policyStepReward π' i.1 + (G.policyMatrix π' *ᵥ G.policyValue π) i.1 -
      G.policyValue π i.1 = if i.1 = Sum.inl u then G.reducedCost π u v else 0 at hres
    have hb' := congrFun hbell'.1 i.1
    rw [Pi.add_apply] at hb'
    have hlin : (G.policyMatrix π' *ᵥ d) i.1 =
        (G.policyMatrix π' *ᵥ G.policyValue π') i.1 -
          (G.policyMatrix π' *ᵥ G.policyValue π) i.1 := by
      simpa [d] using congrFun (Matrix.mulVec_sub (G.policyMatrix π') (G.policyValue π')
        (G.policyValue π)) i.1
    have hcond : (i.1 = Sum.inl u) ↔ (i = ⟨Sum.inl u, by simpa using hus⟩) := by
      simp [Subtype.ext_iff]
    have hd_app : d i.1 = G.policyValue π' i.1 - G.policyValue π i.1 := rfl
    rw [hd_app, hlin]
    dsimp only [rhs]
    by_cases hi : i = ⟨Sum.inl u, by simpa using hus⟩
    · have hi1 : i.1 = Sum.inl u := hcond.mpr hi
      simp only [hi, ↓reduceIte]
      simp only [hi1, ↓reduceIte] at hres
      rw [hi1] at hb'
      linarith
    · have hi1 : i.1 ≠ Sum.inl u := fun h ↦ hi (hcond.mp h)
      simp only [hi, ↓reduceIte]
      simp only [hi1, ↓reduceIte] at hres
      linarith
  have hsol : d_res = (1 - G.transientMatrix π' s)⁻¹ *ᵥ rhs := by
    have h1 : ((1 - G.transientMatrix π' s)⁻¹ * (1 - G.transientMatrix π' s)) *ᵥ d_res = d_res := by
      rw [hblock'.inv_mul_one_sub, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hsys] at h1
    exact h1.symm
  have hval := congrFun hsol ⟨x, hx⟩
  simpa [d_res, d, rhs, Matrix.mulVec, dotProduct] using hval

/-- Every diagonal entry of `(1 - Q_π)⁻¹` is at least `1`. -/
private lemma one_le_inv_one_sub_diag {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A]
    [DecidableEq A] {Q : Matrix T T ℝ} {R : Matrix T A ℝ} (hQR : Matrix.IsAbsorbingBlock Q R)
    (i : T) : 1 ≤ (1 - Q)⁻¹ i i := by
  rw [hQR.inv_one_sub_apply_eq_tsum i i]
  have hle := (hQR.summable_pow_apply i i).sum_le_tsum (Finset.range 1)
    fun t _ ↦ hQR.pow_q_nonneg t i i
  simpa using hle

/-- **Monotonicity of policy values under an improving switch.** Applying an improving switch
never decreases any vertex value. -/
theorem MDP.policyValue_le_applySwitch {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges)) (x : VA ⊕ VR) :
    G.policyValue π x ≤ G.policyValue (G.applySwitch π u v himp.mem_agentEdges) x := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hus : u ≠ s := fun h ↦ by
    subst h; exact G.not_isImprovingSwitch_sink hπ hs v himp
  by_cases hx : x = Sum.inl s
  · subst hx; simp [G.policyValue_sink _ hs]
  · have hdiff := G.policyValue_applySwitch_sub hπ himp.mem_agentEdges hπ' hs hus hx
    have hnn := (hπ'.isAbsorbingBlock hs).inv_one_sub_nonneg ⟨x, hx⟩
      ⟨Sum.inl u, by simpa using hus⟩
    have hprod : 0 ≤ (1 - G.transientMatrix (G.applySwitch π u v himp.mem_agentEdges) s)⁻¹ ⟨x, hx⟩
        ⟨Sum.inl u, by simpa using hus⟩ * G.reducedCost π u v :=
      mul_nonneg hnn himp.reducedCost_pos.le
    linarith

/-- **Quantitative increase at the switched vertex.** Applying an improving switch `(u, v)`
increases `Val(u)` by at least `z_π(u, v)`. -/
theorem MDP.policyValue_add_reducedCost_le_applySwitch {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges)) :
    G.policyValue π (Sum.inl u) + G.reducedCost π u v ≤
      G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl u) := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hus : u ≠ s := fun h ↦ by
    subst h; exact G.not_isImprovingSwitch_sink hπ hs v himp
  have hu_ne : (Sum.inl u : VA ⊕ VR) ≠ Sum.inl s := by simpa using hus
  have hdiff := G.policyValue_applySwitch_sub hπ himp.mem_agentEdges hπ' hs hus hu_ne
  have hdiag : 1 ≤ (1 - G.transientMatrix (G.applySwitch π u v himp.mem_agentEdges) s)⁻¹
      ⟨Sum.inl u, hu_ne⟩ ⟨Sum.inl u, hu_ne⟩ :=
    one_le_inv_one_sub_diag (hπ'.isAbsorbingBlock hs) ⟨Sum.inl u, hu_ne⟩
  nlinarith [himp.reducedCost_pos]

/-- **Strict increase at the switched vertex.** -/
theorem MDP.policyValue_lt_applySwitch {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges)) :
    G.policyValue π (Sum.inl u) <
      G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl u) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ himp.reducedCost_pos)
    (G.policyValue_add_reducedCost_le_applySwitch hπ himp hπ')

/-- **General value-sum lower bound.** The increase in `∑ w : VA, Val(w)` induced by an
improving switch `(u, v)` is always at least `z_π(u, v)`. -/
theorem MDP.reducedCost_le_sum_policyValue_sub {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges)) :
    G.reducedCost π u v ≤
      (∑ w : VA, G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl w)) -
        ∑ w : VA, G.policyValue π (Sum.inl w) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : G.reducedCost π u v ≤
      G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl u) -
        G.policyValue π (Sum.inl u) := by
    linarith [G.policyValue_add_reducedCost_le_applySwitch hπ himp hπ']
  refine hterm.trans (Finset.single_le_sum
    (f := fun w ↦ G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl w) -
      G.policyValue π (Sum.inl w))
    (fun w _ ↦ ?_) (Finset.mem_univ u))
  linarith [G.policyValue_le_applySwitch hπ himp hπ' (Sum.inl w)]

/-- **Exact value-sum increase when no incoming transitions enter `u`.** If no active agent edge
or positive-probability randomization edge in `π' = G.applySwitch π u v himp.mem_agentEdges`
enters `Sum.inl u`, then `∑ w : VA, Val_{π'}(w) - ∑ w : VA, Val_π(w) = z_π(u, v)`. -/
theorem MDP.sum_policyValue_sub_eq_reducedCost {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v)
    (hπ' : G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges))
    (hno_agent : ∀ w : VA, G.applySwitch π u v himp.mem_agentEdges w ≠ Sum.inl u)
    (hno_rand : ∀ r : VR, G.prob r (Sum.inl u) = 0) :
    (∑ w : VA, G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl w)) -
        ∑ w : VA, G.policyValue π (Sum.inl w) =
      G.reducedCost π u v := by
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hus : u ≠ s := fun h ↦ by
    subst h; exact G.not_isImprovingSwitch_sink hπ hs v himp
  have hu_ne : (Sum.inl u : VA ⊕ VR) ≠ Sum.inl s := by simpa using hus
  let π' := G.applySwitch π u v himp.mem_agentEdges
  have hcol_zero : ∀ y : VA ⊕ VR, G.policyMatrix π' y (Sum.inl u) = 0 := by
    rintro (w | r)
    · rw [MDP.policyMatrix_inl]
      have hne : Sum.inl u ≠ π' w := Ne.symm (hno_agent w)
      simp [hne]
    · rw [MDP.policyMatrix_inr]
      exact hno_rand r
  have hQ_col_zero : ∀ j : {y : VA ⊕ VR // y ≠ Sum.inl s},
      G.transientMatrix π' s j ⟨Sum.inl u, hu_ne⟩ = 0 := fun j ↦ by
    rw [MDP.transientMatrix_apply]
    exact hcol_zero j.1
  have hQ_pow_col_zero : ∀ (t : ℕ) (i : {y : VA ⊕ VR // y ≠ Sum.inl s}),
      ((G.transientMatrix π' s) ^ (t + 1)) i ⟨Sum.inl u, hu_ne⟩ = 0 := fun t i ↦ by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hQ_col_zero j, mul_zero]
  have hblock' := hπ'.isAbsorbingBlock hs
  have hinv_col : ∀ i : {y : VA ⊕ VR // y ≠ Sum.inl s},
      (1 - G.transientMatrix π' s)⁻¹ i ⟨Sum.inl u, hu_ne⟩ =
        if i = ⟨Sum.inl u, hu_ne⟩ then 1 else 0 := fun i ↦ by
    rw [hblock'.inv_one_sub_apply_eq_tsum, tsum_eq_single 0]
    · simp [Matrix.one_apply]
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      exact hQ_pow_col_zero k i
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · have hdiff := G.policyValue_applySwitch_sub hπ himp.mem_agentEdges hπ' hs hus hu_ne
    simpa [π', hinv_col] using hdiff
  · intro w _ hwu
    by_cases hws : w = s
    · subst hws; simp [G.policyValue_sink _ hs]
    · have hw_ne : (Sum.inl w : VA ⊕ VR) ≠ Sum.inl s := by simpa using hws
      have hdiff := G.policyValue_applySwitch_sub hπ himp.mem_agentEdges hπ' hs hus hw_ne
      have hne : (⟨Sum.inl w, hw_ne⟩ : {y : VA ⊕ VR // y ≠ Sum.inl s}) ≠ ⟨Sum.inl u, hu_ne⟩ := by
        simp [hwu]
      simpa [π', hinv_col, hne] using hdiff
  · intro hu_abs; exact absurd (Finset.mem_univ u) hu_abs

end SwitchMonotonicity

end Papers.arxiv_2309_14034
