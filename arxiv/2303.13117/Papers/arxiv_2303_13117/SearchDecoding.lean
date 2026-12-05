module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching Pui Wan, Tung Li, and Jason Min Wang,
   "RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research",
   arXiv:2303.13117 (v1), https://arxiv.org/abs/2303.13117v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2303_13117.AttentionArch
public import Papers.arxiv_2303_13117.PolicyGradient
public import Papers.arxiv_2303_13117.RoutingEnv

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inference Search Strategies and Exact Branch-and-Bound in RLOR

Formalizes the autoregressive inference decoding and test-time search strategies of RLOR
(`arXiv:2303.13117v1`, Sections 6, 8, and Appendices A.1 and A.4):

1. **Greedy action & logit-argmax invariance (`Section 6`, `Appendix A.4`)**:
   `greedyFeasibleAction`, feasibility/maximality specs, strict-monotone transform invariance, and
   greedy equivalence across `maskedSoftmax`, `clippedDotScore`, and unclipped `scaledDotScore`.
2. **Greedy and POMO Multi-Greedy on Euclidean TSP (`Sections 6 & 8`)**:
   `forcedStartGreedyTSPSeq`, `forcedStartGreedyTSPPerm`, `greedyTSPPerm`, `multiGreedyTSPPerm`,
   `multiGreedyTSPLength`, universal Multi-Greedy dominance (`multiGreedyTSPLength_le`), and an
   explicit planar 4-city witness `multiGreedyWitnessLoc` separating `multiGreedyTSPLength` (`22`)
   from single-start city-0 greedy decoding (`26`) while attaining `tspOptLength`.
3. **Best-of-`N` sampling inference (`Appendix A.4`)**: `bestSampledCost`, `bestSampledRollout`,
   sample-size monotonicity, and exact miss-probability `(1 - pOpt) ^ N → 0`.
4. **Beam Search and Active Search (`Appendices A.1 & A.4`)**: `beamExpand`, `beamSearchAt`,
   inductive log-score invariant (`mem_beamSearchAt_spec`), wide-beam optimality
   (`beamSearch_exact_of_wide`), `activeSearchIncumbent` monotonicity, and first-order strict
   descent of `expectedCost` (`exists_strict_descent_expectedCost`).
5. **Depth-First Branch-and-Bound exactness (`Appendix A.4`)**: `dfBnB` exactness under admissible
   partial cost (`dfBnB_exact_of_monotone_partialCost`), instantiations on Euclidean TSP and
   admissible CVRP (`dfBnB_tsp_exact`, `dfBnB_cvrp_exact`), and hypothesis sharpness via a
   2-step negative-edge counterexample (`exists_dfBnB_suboptimal_of_nonmonotone`).

## Main declarations

- Greedy decoding: `Papers.arxiv_2303_13117.unmaskedFinset`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction_not_mask`,
  `Papers.arxiv_2303_13117.le_greedyFeasibleAction`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction_comp_strictMonoOn`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction_maskedSoftmax`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction_maskedSoftmax_clippedDotScore`,
  `Papers.arxiv_2303_13117.greedyFeasibleAction_actorDist`.
- TSP greedy / Multi-Greedy: `Papers.arxiv_2303_13117.forcedStartGreedyTSPSeq`,
  `Papers.arxiv_2303_13117.forcedStartGreedyTSPPerm`,
  `Papers.arxiv_2303_13117.forcedStartGreedyTSPPerm_zero`,
  `Papers.arxiv_2303_13117.greedyTSPPerm`, `Papers.arxiv_2303_13117.multiGreedyTSPPerm`,
  `Papers.arxiv_2303_13117.multiGreedyTSPLength`,
  `Papers.arxiv_2303_13117.tspOptLength_le_multiGreedyTSPLength`,
  `Papers.arxiv_2303_13117.multiGreedyTSPLength_le`,
  `Papers.arxiv_2303_13117.optimalityGap_multiGreedyTSPLength_le`,
  `Papers.arxiv_2303_13117.multiGreedyWitnessLoc`,
  `Papers.arxiv_2303_13117.multiGreedyWitness_strict_separation`.
- Sampling, Beam, Active Search: `Papers.arxiv_2303_13117.bestSampledCost`,
  `Papers.arxiv_2303_13117.bestSampledRollout`,
  `Papers.arxiv_2303_13117.bestSampledCost_mono`,
  `Papers.arxiv_2303_13117.sum_prod_miss_eq_one_sub_pow`,
  `Papers.arxiv_2303_13117.tendsto_sum_prod_miss_zero`, `Papers.arxiv_2303_13117.beamExpand`,
  `Papers.arxiv_2303_13117.beamSearchAt`,
  `Papers.arxiv_2303_13117.mem_beamSearchAt_spec`, `Papers.arxiv_2303_13117.beamSearchBest`,
  `Papers.arxiv_2303_13117.beamSearch_exact_of_wide`,
  `Papers.arxiv_2303_13117.activeSearchIncumbent`,
  `Papers.arxiv_2303_13117.activeSearchIncumbent_antitone`,
  `Papers.arxiv_2303_13117.exists_strict_descent_expectedCost`.
- Branch-and-Bound: `Papers.arxiv_2303_13117.dfBnBStep`, `Papers.arxiv_2303_13117.dfBnB`,
  `Papers.arxiv_2303_13117.dfBnB_exact_of_monotone_partialCost`,
  `Papers.arxiv_2303_13117.tspPartialCost_le_total`,
  `Papers.arxiv_2303_13117.dfBnB_tsp_exact`, `Papers.arxiv_2303_13117.cvrpPartialCost_le_total`,
  `Papers.arxiv_2303_13117.dfBnB_cvrp_exact`,
  `Papers.arxiv_2303_13117.exists_dfBnB_suboptimal_of_nonmonotone`.

## Source correspondence

In `main.tex` (`arXiv:2303.13117v1`):
- Sections 6 & 8, Appendix A.4 (`GreedyRollout`): `greedyFeasibleAction`,
  `forcedStartGreedyTSPPerm`, `multiGreedyTSPLength`, `multiGreedyWitness_strict_separation`.
- Appendix A.4 (`SampleRollout`, `Beam Search`): `bestSampledCost`, `sum_prod_miss_eq_one_sub_pow`,
  `beamExpand`, `beamSearchAt`, `mem_beamSearchAt_spec`, `beamSearch_exact_of_wide`.
- Appendices A.1 & A.4 (`Active Search`): `activeSearchIncumbent`,
  `activeSearchIncumbent_antitone`, `exists_strict_descent_expectedCost`.
- Appendix A.4 (`DepthFirstBranchAndBound`): `dfBnB`, `dfBnB_exact_of_monotone_partialCost`,
  `dfBnB_tsp_exact`, `dfBnB_cvrp_exact`, `exists_dfBnB_suboptimal_of_nonmonotone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13117

open PaperLib PaperLib.Optimization
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Deterministic Tie-Broken Feasible Greedy Action & Logit-Argmax Equivalence -/

section GreedyAction

variable {n d : ℕ}

/-- Finset of permitted (`mask j = false`) indices in `Fin n`. -/
def unmaskedFinset (mask : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun j ↦ !mask j
lemma unmaskedFinset_def (mask : Fin n → Bool) :
    unmaskedFinset mask = Finset.univ.filter fun j ↦ !mask j := rfl
@[simp, grind =] theorem mem_unmaskedFinset_iff (mask : Fin n → Bool) (j : Fin n) :
    j ∈ unmaskedFinset mask ↔ mask j = false := by simp [unmaskedFinset_def]
theorem unmaskedFinset_nonempty {mask : Fin n → Bool} (h : ∃ j, mask j = false) :
    (unmaskedFinset mask).Nonempty := by
  rcases h with ⟨j, hj⟩; exact ⟨j, (mem_unmaskedFinset_iff mask j).mpr hj⟩
/-- Deterministic tie-broken feasible greedy action: picks the smallest index `j : Fin n` with
`mask j = false` attaining the maximum score over all unmasked indices. -/
noncomputable def greedyFeasibleAction (mask : Fin n → Bool) (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) : Fin n := by
  classical
  let S := unmaskedFinset mask
  have hS : S.Nonempty := unmaskedFinset_nonempty h
  let M : ℝ := S.sup' hS p
  let argmaxSet : Finset (Fin n) := S.filter fun j ↦ p j = M
  have hArg : argmaxSet.Nonempty := by
    obtain ⟨j₀, hj₀, hM⟩ := Finset.exists_mem_eq_sup' hS p
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hM.symm⟩⟩
  exact argmaxSet.min' hArg
theorem greedyFeasibleAction_def (mask : Fin n → Bool) (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) :
    greedyFeasibleAction mask h p =
      (by classical
          exact ((unmaskedFinset mask).filter
            fun j ↦ p j = (unmaskedFinset mask).sup' (unmaskedFinset_nonempty h) p).min'
            (let ⟨j₀, hj₀, hM⟩ := Finset.exists_mem_eq_sup' (unmaskedFinset_nonempty h) p
             ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hM.symm⟩⟩)) := rfl
private lemma greedyFeasibleAction_mem_argmaxSet (mask : Fin n → Bool) (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) :
    let j := greedyFeasibleAction mask h p
    j ∈ unmaskedFinset mask ∧ p j = (unmaskedFinset mask).sup' (unmaskedFinset_nonempty h) p := by
  classical
  let A := (unmaskedFinset mask).filter
    fun j ↦ p j = (unmaskedFinset mask).sup' (unmaskedFinset_nonempty h) p
  have hA : A.Nonempty :=
    let ⟨j₀, hj₀, hM⟩ := Finset.exists_mem_eq_sup' (unmaskedFinset_nonempty h) p
    ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hM.symm⟩⟩
  simpa [greedyFeasibleAction_def, A] using Finset.mem_filter.mp (Finset.min'_mem A hA)
/-- `greedyFeasibleAction` always selects an unmasked (`mask j = false`) action. -/
theorem greedyFeasibleAction_not_mask (mask : Fin n → Bool) (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) : mask (greedyFeasibleAction mask h p) = false :=
  (mem_unmaskedFinset_iff mask _).mp (greedyFeasibleAction_mem_argmaxSet mask h p).1
/-- Score value attained by `greedyFeasibleAction` equals the unmasked supremum. -/
theorem apply_greedyFeasibleAction_eq_sup' (mask : Fin n → Bool) (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) :
    p (greedyFeasibleAction mask h p) =
      (unmaskedFinset mask).sup' (unmaskedFinset_nonempty h) p :=
  (greedyFeasibleAction_mem_argmaxSet mask h p).2
/-- Optimality of `greedyFeasibleAction`: every unmasked action has score at most that of the
chosen greedy action. -/
theorem le_greedyFeasibleAction {mask : Fin n → Bool} (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) {j : Fin n} (hj : mask j = false) :
    p j ≤ p (greedyFeasibleAction mask h p) := by
  rw [apply_greedyFeasibleAction_eq_sup' mask h p]
  exact Finset.le_sup' p ((mem_unmaskedFinset_iff mask j).mpr hj)
/-- Deterministic tie-breaking property: any unmasked action attaining the same maximal score has
index at least `greedyFeasibleAction`. -/
theorem greedyFeasibleAction_le_of_eq_sup' {mask : Fin n → Bool} (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) {j : Fin n} (hj : mask j = false)
    (hmax : p j = p (greedyFeasibleAction mask h p)) : greedyFeasibleAction mask h p ≤ j := by
  classical
  let S := unmaskedFinset mask
  have hS : S.Nonempty := unmaskedFinset_nonempty h
  let M : ℝ := S.sup' hS p
  let argmaxSet : Finset (Fin n) := S.filter fun k ↦ p k = M
  have hj_arg : j ∈ argmaxSet := Finset.mem_filter.mpr
    ⟨(mem_unmaskedFinset_iff mask j).mpr hj,
      hmax.trans (apply_greedyFeasibleAction_eq_sup' mask h p)⟩
  exact Finset.min'_le argmaxSet j hj_arg
/-- Uniqueness characterization of `greedyFeasibleAction` via feasibility, maximality, and
smallest-index tie-breaking. -/
theorem greedyFeasibleAction_eq_iff {mask : Fin n → Bool} (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) (i : Fin n) :
    greedyFeasibleAction mask h p = i ↔
      mask i = false ∧ (∀ j, mask j = false → p j ≤ p i) ∧
        (∀ j, mask j = false → p j = p i → i ≤ j) := by
  refine ⟨fun hi ↦ ?_, fun ⟨hi_mask, hi_max, hi_min⟩ ↦ ?_⟩
  · subst hi
    exact ⟨greedyFeasibleAction_not_mask mask h p, fun j hj ↦ le_greedyFeasibleAction h p hj,
      fun j hj hEq ↦ greedyFeasibleAction_le_of_eq_sup' h p hj hEq⟩
  · refine le_antisymm (greedyFeasibleAction_le_of_eq_sup' h p hi_mask (le_antisymm
      (le_greedyFeasibleAction h p hi_mask) (hi_max _ (greedyFeasibleAction_not_mask mask h p)))) ?_
    exact hi_min _ (greedyFeasibleAction_not_mask mask h p)
      (le_antisymm (hi_max _ (greedyFeasibleAction_not_mask mask h p))
        (le_greedyFeasibleAction h p hi_mask))
/-- **Monotone Transformation Invariance**: composing scores with any function `f : ℝ → ℝ`
strictly increasing on the image of unmasked scores leaves `greedyFeasibleAction` invariant. -/
theorem greedyFeasibleAction_comp_strictMonoOn {mask : Fin n → Bool} (h : ∃ j, mask j = false)
    (p : Fin n → ℝ) {f : ℝ → ℝ} (hf : StrictMonoOn f (p '' {j : Fin n | mask j = false})) :
    greedyFeasibleAction mask h (fun j ↦ f (p j)) = greedyFeasibleAction mask h p := by
  set i := greedyFeasibleAction mask h p; have hi_mask := greedyFeasibleAction_not_mask mask h p
  have hi_mem : p i ∈ p '' {j : Fin n | mask j = false} := ⟨i, hi_mask, rfl⟩
  rw [greedyFeasibleAction_eq_iff]
  refine ⟨hi_mask, fun j hj ↦ hf.monotoneOn ⟨j, hj, rfl⟩ hi_mem (le_greedyFeasibleAction h p hj),
    fun j hj hEq ↦ greedyFeasibleAction_le_of_eq_sup' h p hj ?_⟩
  have hj_mem : p j ∈ p '' {j : Fin n | mask j = false} := ⟨j, hj, rfl⟩
  rcases lt_trichotomy (p j) (p i) with hlt | heq | hgt
  · exact absurd hEq (hf hj_mem hi_mem hlt).ne
  · exact heq
  · exact absurd hEq (hf hi_mem hj_mem hgt).ne'
/-- Equivalence when unmasked scores are strictly order-equivalent (`q i < q j ↔ p i < p j`). -/
theorem greedyFeasibleAction_eq_of_lt_iff {mask : Fin n → Bool} (h : ∃ j, mask j = false)
    {p q : Fin n → ℝ}
    (hlt : ∀ ⦃i j : Fin n⦄, mask i = false → mask j = false → (q i < q j ↔ p i < p j)) :
    greedyFeasibleAction mask h q = greedyFeasibleAction mask h p := by
  set i := greedyFeasibleAction mask h p; have hi_mask := greedyFeasibleAction_not_mask mask h p
  rw [greedyFeasibleAction_eq_iff]
  refine ⟨hi_mask, fun j hj ↦ not_lt.mp fun hgt ↦
      ((hlt hi_mask hj).mp hgt).not_ge (le_greedyFeasibleAction h p hj),
    fun j hj hEq ↦ greedyFeasibleAction_le_of_eq_sup' h p hj ?_⟩
  rcases lt_trichotomy (p j) (p i) with hlt' | heq | hgt'
  · exact absurd hEq ((hlt hj hi_mask).mpr hlt').ne
  · exact heq
  · exact absurd hEq ((hlt hi_mask hj).mpr hgt').ne'
/-- **Logit-Argmax Equivalence for `maskedSoftmax`**: greedy decoding over Attention Model
probabilities `maskedSoftmax mask u` selects the exact same index as greedy decoding directly
over raw logits `u`. -/
@[simp, grind =] theorem greedyFeasibleAction_maskedSoftmax (mask : Fin n → Bool)
    (h : ∃ j, mask j = false) (u : Fin n → ℝ) :
    greedyFeasibleAction mask h (maskedSoftmax mask u) = greedyFeasibleAction mask h u := by
  refine greedyFeasibleAction_eq_of_lt_iff h fun i j hi hj ↦ ?_
  have hZ : 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ !mask l), Real.exp (u l) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩⟩
  rw [maskedSoftmax_of_not_mask u hi, maskedSoftmax_of_not_mask u hj,
    div_lt_div_iff_of_pos_right hZ, Real.exp_lt_exp]
/-- **Clipped vs Unclipped Logit-Argmax Equivalence (`Appendix B.2`, `Section 6`)**: for any
`0 < C`, greedy decoding from `maskedSoftmax` applied to `C * tanh`-clipped dot-product scores
agrees identically with greedy decoding directly over unclipped `scaledDotScore q (K j)`. -/
theorem greedyFeasibleAction_maskedSoftmax_clippedDotScore {C : ℝ} (hC : 0 < C)
    (mask : Fin n → Bool) (h : ∃ j, mask j = false) (q : Fin d → ℝ) (K : Fin n → Fin d → ℝ) :
    greedyFeasibleAction mask h (maskedSoftmax mask fun l ↦ clippedDotScore C q (K l)) =
      greedyFeasibleAction mask h (fun j ↦ scaledDotScore q (K j)) := by
  rw [greedyFeasibleAction_maskedSoftmax]
  exact greedyFeasibleAction_eq_of_lt_iff h fun _ _ _ _ ↦
    clippedDotScore_lt_clippedDotScore_iff hC _ _ _ _
/-- For the refactored Attention Model Actor distribution (`actorDist`) with positive clipping
bound `0 < W.clipBound`, greedy decoding selects the exact argmax of unclipped glimpse-key
compatibility `scaledDotScore q_gl (W.decoder.wKLogit * h_j)`. -/
theorem greedyFeasibleAction_actorDist
    {numHeads dStatic dModel dCtx dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads dStatic dModel dCtx dKey dVal dHidden dCritic)
    (hC : 0 < W.clipBound) (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) (h : ∃ j, mask j = false) :
    greedyFeasibleAction mask h (actorDist W act xStatic qCtx mask) =
      greedyFeasibleAction mask h fun j ↦
        scaledDotScore (decoderGlimpse W.decoder (backboneEncode W act xStatic) qCtx mask)
          (W.decoder.wKLogit.mulVec (backboneEncode W act xStatic j)) := by
  rw [actorDist_def, decoderProbs_def]
  exact greedyFeasibleAction_maskedSoftmax_clippedDotScore hC mask h _ _

end GreedyAction

/-! ### 2. Greedy & POMO Multi-Greedy Decoding on Euclidean TSP (`Sections 6 & 8`) -/

section GreedyMultiGreedyTSP
lemma exists_tspMask_false_of_card_lt {n : ℕ} (st : TSPState n)
    (hcard : st.visited.card < n) : ∃ j : Fin n, tspMask st j = false := by
  by_contra hall; push Not at hall
  have huniv : st.visited = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true]
    exact (tspMask_eq_true_iff st j).mp (Bool.eq_true_of_not_eq_false (hall j))
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; exact lt_irrefl n hcard
/-- Return subtype bundling a `k`-step greedy TSP action prefix with its cardinality and mask
invariants starting from `st₀`. -/
abbrev GreedyTSPRet (n : ℕ) (scoreStep : TSPState n → Fin n → ℝ)
    (st₀ : TSPState n) (k : ℕ) :=
  { u : ℕ → Fin n // ∀ t, t < k →
    let st := Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) st₀ u t
    (st.visited.card = st₀.visited.card + t) ∧ (∃ j, tspMask st j = false) ∧
    (∀ h : ∃ j, tspMask st j = false, u t = greedyFeasibleAction (tspMask st) h (scoreStep st)) ∧
    (tspNextState st (u t)).visited.card = st₀.visited.card + (t + 1) }

/-- Auxiliary bounded recursion constructing a `k`-step greedy TSP sequence from `st₀`. -/
noncomputable def greedyTSPSeqAux {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (st₀ : TSPState n) (k : ℕ) :
    k + st₀.visited.card ≤ n → GreedyTSPRet n scoreStep st₀ k :=
  Nat.recOn (motive := fun k ↦ k + st₀.visited.card ≤ n → GreedyTSPRet n scoreStep st₀ k) k
    (fun _ ↦ ⟨fun _ ↦ 0, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩)
    (fun k prevFn hk ↦
      let prev := prevFn (by omega)
      let stK := Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) st₀ prev.1 k
      have hcardK : stK.visited.card = st₀.visited.card + k := by
        cases k with
        | zero => simp [stK, Dynamics.stateRollout_zero]
        | succ k' =>
          simpa [stK, Dynamics.stateRollout_succ] using (prev.2 k' (Nat.lt_succ_self k')).2.2.2
      have hExK : ∃ j, tspMask stK j = false := exists_tspMask_false_of_card_lt stK (by omega)
      let aK := greedyFeasibleAction (tspMask stK) hExK (scoreStep stK)
      let u : ℕ → Fin n := fun t ↦ if t < k then prev.1 t else aK
      have hroll : ∀ t ≤ k, Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) st₀ u t =
          Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) st₀ prev.1 t := fun t ht ↦ by
        induction t with
        | zero => simp [Dynamics.stateRollout_zero]
        | succ t' ih =>
          have ht' : t' < k := ht
          rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, ih ht'.le,
            show u t' = prev.1 t' from ite_eq_left_iff.mpr fun hge ↦ absurd ht' hge]
      ⟨u, fun t ht ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · have hst := hroll t hlt.le; have hp := prev.2 t hlt
          have hu_t : u t = prev.1 t := ite_eq_left_iff.mpr fun hge ↦ absurd hlt hge
          exact ⟨by simpa [hst] using hp.1, by simpa [hst] using hp.2.1,
            fun _ ↦ by rw [hu_t]; simp_rw [hst]; exact hp.2.2.1 _,
            by simpa [hst, hu_t] using hp.2.2.2⟩
        · have hst := hroll t le_rfl
          have hu_k : u t = aK := ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' (lt_irrefl t)
          have haK_not : aK ∉ stK.visited :=
            (tspMask_eq_false_iff stK aK).mp (greedyFeasibleAction_not_mask (tspMask stK) hExK _)
          have hcard_next : (tspNextState stK aK).visited.card = st₀.visited.card + (t + 1) := by
            rw [tspNextState_visited, Finset.card_insert_of_notMem haK_not, hcardK]; ring
          exact ⟨by rwa [hst], by rw [hst]; exact hExK,
            fun _ ↦ by rw [hu_k]; simp_rw [hst]; rfl, by rw [hst, hu_k]; exact hcard_next⟩⟩)
/-- Infinite greedy action sequence starting from `tspInitState n` using score `scoreStep`. -/
noncomputable def greedyTSPSeq {n : ℕ} [NeZero n] (scoreStep : TSPState n → Fin n → ℝ) :
    ℕ → Fin n := (greedyTSPSeqAux scoreStep (tspInitState n) n (by simp)).1
/-- Greedy action sequence with forced initial city `v₀` at step `0`, followed by `n - 1`
greedy selections from `tspNextState (tspInitState n) v₀`. -/
noncomputable def forcedStartGreedyTSPSeq {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) : ℕ → Fin n :=
  let st₁ := tspNextState (tspInitState n) v₀
  let uTail := (greedyTSPSeqAux scoreStep st₁ (n - 1)
    (by simp [st₁, tspNextState_visited]; have := NeZero.pos n; omega)).1
  fun t ↦ if t = 0 then v₀ else uTail (t - 1)
theorem greedyTSPSeq_spec {n : ℕ} [NeZero n] (scoreStep : TSPState n → Fin n → ℝ)
    {t : ℕ} (ht : t < n) :
    (tspRolloutState n (greedyTSPSeq scoreStep) t).visited.card = t ∧
    (∃ j, tspMask (tspRolloutState n (greedyTSPSeq scoreStep) t) j = false) ∧
    (∀ h : ∃ j, tspMask (tspRolloutState n (greedyTSPSeq scoreStep) t) j = false,
      greedyTSPSeq scoreStep t = greedyFeasibleAction
        (tspMask (tspRolloutState n (greedyTSPSeq scoreStep) t)) h
        (scoreStep (tspRolloutState n (greedyTSPSeq scoreStep) t))) := by
  have h := (greedyTSPSeqAux scoreStep (tspInitState n) n (by simp)).2 t ht
  rw [tspRolloutState_def, greedyTSPSeq]; exact ⟨by simpa using h.1, h.2.1, h.2.2.1⟩
private lemma tspRolloutState_forcedStart_succ {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) (t : ℕ) :
    tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) (t + 1) =
      Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspNextState (tspInitState n) v₀)
        (greedyTSPSeqAux scoreStep (tspNextState (tspInitState n) v₀) (n - 1)
          (by simp [tspNextState_visited]; have := NeZero.pos n; omega)).1 t := by
  induction t with
  | zero => rw [tspRolloutState_succ, tspRolloutState_zero, Dynamics.stateRollout_zero]
            simp [forcedStartGreedyTSPSeq]
  | succ t ih =>
    rw [tspRolloutState_succ, Dynamics.stateRollout_succ, ih]; simp [forcedStartGreedyTSPSeq]
theorem forcedStartGreedyTSPSeq_zero {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) :
    forcedStartGreedyTSPSeq scoreStep v₀ 0 = v₀ := by simp [forcedStartGreedyTSPSeq]
theorem forcedStartGreedyTSPSeq_spec {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) {t : ℕ} (ht0 : 0 < t) (ht : t < n) :
    (tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) t).visited.card = t ∧
    (∃ j, tspMask (tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) t) j = false) ∧
    (∀ h : ∃ j, tspMask (tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) t) j = false,
      forcedStartGreedyTSPSeq scoreStep v₀ t = greedyFeasibleAction
        (tspMask (tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) t)) h
        (scoreStep (tspRolloutState n (forcedStartGreedyTSPSeq scoreStep v₀) t))) := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  let st₁ := tspNextState (tspInitState n) v₀
  have hst₁ : st₁.visited.card = 1 := by simp [st₁, tspNextState_visited]
  have haux := (greedyTSPSeqAux scoreStep st₁ (n - 1)
    (by simp [st₁, tspNextState_visited]; have := NeZero.pos n; omega)).2 r (by omega)
  have hroll := tspRolloutState_forcedStart_succ scoreStep v₀ r
  have hu_eq : forcedStartGreedyTSPSeq scoreStep v₀ (r + 1) = (greedyTSPSeqAux scoreStep st₁ (n - 1)
      (by simp [st₁, tspNextState_visited]; have := NeZero.pos n; omega)).1 r := by
    simp [forcedStartGreedyTSPSeq, st₁]
  refine ⟨by rw [hroll]; linarith [haux.1, hst₁], by rw [hroll]; exact haux.2.1, fun _ ↦ ?_⟩
  rw [hu_eq]; simp_rw [hroll]; exact haux.2.2.1 _
lemma tspRolloutState_visited_eq_image {n : ℕ} [NeZero n] (u : ℕ → Fin n) (k : ℕ) :
    (tspRolloutState n u k).visited = (Finset.range k).image u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tspRolloutState_succ, tspNextState_visited, ih, Finset.range_add_one, Finset.image_insert]
lemma injective_of_tspRolloutState_card {n : ℕ} [NeZero n] (u : ℕ → Fin n)
    (hcard : ∀ t < n, (tspRolloutState n u (t + 1)).visited.card = t + 1) :
    Function.Injective (fun t : Fin n ↦ u t.val) := by
  have hlt_imp : ∀ i j : Fin n, i.val < j.val → u i.val ≠ u j.val := fun i j hlt hij ↦ by
    have hmem : u j.val ∈ (tspRolloutState n u j.val).visited := by
      rw [← hij, tspRolloutState_visited_eq_image]
      exact Finset.mem_image_of_mem u (Finset.mem_range.mpr hlt)
    have hsub :
        (tspRolloutState n u (j.val + 1)).visited = (tspRolloutState n u j.val).visited := by
      rw [tspRolloutState_succ, tspNextState_visited, Finset.insert_eq_of_mem hmem]
    have hc1 := hcard j.val j.isLt
    have hc0 : (tspRolloutState n u j.val).visited.card = j.val := by
      cases hj0 : j.val with | zero => omega | succ r => simpa [hj0] using hcard r (by omega)
    rw [hsub, hc0] at hc1; omega
  intro i j hij; rcases lt_trichotomy i.val j.val with h1 | h2 | h3
  · exact absurd hij (hlt_imp i j h1)
  · exact Fin.ext h2
  · exact absurd hij.symm (hlt_imp j i h3)
/-- Construct an `Equiv.Perm (Fin n)` from any rollout `u : ℕ → Fin n` whose first `n` actions
always avoid previously visited cities. -/
noncomputable def tspPermOfDistinctRollout {n : ℕ} [NeZero n] (u : ℕ → Fin n)
    (hunmasked : ∀ t < n, tspMask (tspRolloutState n u t) (u t) = false) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun t : Fin n ↦ u t.val) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_of_tspRolloutState_card u fun t ht ↦ by
      induction t with
      | zero => simp [tspRolloutState_succ, tspRolloutState_zero, tspNextState_visited]
      | succ t ih =>
        have hnot : u (t + 1) ∉ (tspRolloutState n u (t + 1)).visited :=
          (tspMask_eq_false_iff _ _).mp (hunmasked (t + 1) ht)
        rw [tspRolloutState_succ, tspNextState_visited, Finset.card_insert_of_notMem hnot,
          ih (Nat.lt_of_succ_lt ht)], rfl⟩
@[simp] theorem tspPermOfDistinctRollout_apply {n : ℕ} [NeZero n] (u : ℕ → Fin n)
    (hunmasked : ∀ t < n, tspMask (tspRolloutState n u t) (u t) = false) (t : Fin n) :
    tspPermOfDistinctRollout u hunmasked t = u t.val := rfl
/-- Genuine Hamiltonian tour `Equiv.Perm (Fin n)` produced by autoregressive greedy decoding from
`tspInitState n` (`Appendix A.4`, `GreedyRollout`). -/
noncomputable def greedyTSPPerm {n : ℕ} [NeZero n] (scoreStep : TSPState n → Fin n → ℝ) :
    Equiv.Perm (Fin n) :=
  tspPermOfDistinctRollout (greedyTSPSeq scoreStep) fun t ht ↦ by
    obtain ⟨_, hEx, hEq⟩ := greedyTSPSeq_spec scoreStep ht
    rw [hEq hEx]; exact greedyFeasibleAction_not_mask _ hEx _
@[simp] theorem greedyTSPPerm_apply {n : ℕ} [NeZero n] (scoreStep : TSPState n → Fin n → ℝ)
    (t : Fin n) : greedyTSPPerm scoreStep t = greedyTSPSeq scoreStep t.val := rfl
/-- Genuine Hamiltonian tour `Equiv.Perm (Fin n)` produced by forced-start greedy decoding starting
at city `v₀` (`Section 6` & `Section 8`, POMO Multi-Greedy rollout). -/
noncomputable def forcedStartGreedyTSPPerm {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) : Equiv.Perm (Fin n) :=
  tspPermOfDistinctRollout (forcedStartGreedyTSPSeq scoreStep v₀) fun t ht ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [tspRolloutState_zero]
    · obtain ⟨_, hEx, hEq⟩ := forcedStartGreedyTSPSeq_spec scoreStep v₀ ht0 ht
      rw [hEq hEx]; exact greedyFeasibleAction_not_mask _ hEx _
@[simp] theorem forcedStartGreedyTSPPerm_apply {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ t : Fin n) :
    forcedStartGreedyTSPPerm scoreStep v₀ t = forcedStartGreedyTSPSeq scoreStep v₀ t.val := rfl
/-- Every forced-start greedy tour begins at the requested city `v₀`. -/
@[grind =] theorem forcedStartGreedyTSPPerm_zero {n : ℕ} [NeZero n]
    (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) :
    forcedStartGreedyTSPPerm scoreStep v₀ 0 = v₀ := by
  simp [forcedStartGreedyTSPPerm_apply, forcedStartGreedyTSPSeq_zero]
/-- POMO Multi-Greedy decoding (`Section 6` line 294 & `Section 8` line 368): selects a start
node `v₀ : Fin n` minimizing `tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀)`. -/
noncomputable def multiGreedyTSPPerm {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) :
    Equiv.Perm (Fin n) :=
  forcedStartGreedyTSPPerm scoreStep (greedyFeasibleAction (fun _ : Fin n ↦ false) ⟨0, rfl⟩
    fun v₀ ↦ -tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀))
/-- Minimum tour length achieved across all `n` forced-start greedy rollouts (`Multi-Greedy`). -/
noncomputable def multiGreedyTSPLength {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun v₀ ↦ tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀)
theorem multiGreedyTSPLength_def {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) :
    multiGreedyTSPLength loc scoreStep = Finset.univ.inf' Finset.univ_nonempty
      fun v₀ ↦ tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀) := rfl
/-- `multiGreedyTSPPerm` attains `multiGreedyTSPLength`. -/
@[simp, grind =] theorem tspTourLength_multiGreedyTSPPerm {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) :
    tspTourLength loc (multiGreedyTSPPerm loc scoreStep) = multiGreedyTSPLength loc scoreStep := by
  set negLen : Fin n → ℝ := fun v₀ ↦ -tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀)
  set vStar := greedyFeasibleAction (fun _ : Fin n ↦ false) ⟨0, rfl⟩ negLen
  refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ vStar))
  rw [multiGreedyTSPLength_def, Finset.le_inf'_iff]; intro v₀ _
  have h := le_greedyFeasibleAction (mask := fun _ : Fin n ↦ false) ⟨0, rfl⟩ negLen (j := v₀) rfl
  dsimp only [negLen] at h
  change -tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀) ≤
    -tspTourLength loc (multiGreedyTSPPerm loc scoreStep) at h; linarith
/-- Optimal TSP tour length is a lower bound on `multiGreedyTSPLength`. -/
theorem tspOptLength_le_multiGreedyTSPLength {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) :
    tspOptLength loc ≤ multiGreedyTSPLength loc scoreStep := by
  rw [← tspTourLength_multiGreedyTSPPerm loc scoreStep]; exact tspOptLength_le loc _
/-- **Multi-Greedy Dominance (`Sections 6 & 8`)**: for every starting city `v₀ : Fin n`,
`multiGreedyTSPLength` is at most the single-start greedy tour length from `v₀`. -/
theorem multiGreedyTSPLength_le {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n) :
    multiGreedyTSPLength loc scoreStep ≤
      tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀) :=
  Finset.inf'_le _ (Finset.mem_univ v₀)
/-- Optimality gap of Multi-Greedy never exceeds the optimality gap of any single-start greedy
rollout when `0 < tspOptLength loc`. -/
theorem optimalityGap_multiGreedyTSPLength_le {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (scoreStep : TSPState n → Fin n → ℝ) (v₀ : Fin n)
    (hopt : 0 < tspOptLength loc) :
    optimalityGap (multiGreedyTSPLength loc scoreStep) (tspOptLength loc) ≤
      optimalityGap (tspTourLength loc (forcedStartGreedyTSPPerm scoreStep v₀))
        (tspOptLength loc) :=
  optimalityGap_mono_left hopt (multiGreedyTSPLength_le loc scoreStep v₀)
/-- Planar 4-city Euclidean TSP witness separating POMO Multi-Greedy from single-start city-0
greedy nearest-neighbor decoding (`Section 6` line 294, `Section 8` line 368):
cities `0 ↦ (0, 0)`, `1 ↦ (-2, 0)`, `2 ↦ (3, 0)`, `3 ↦ (-8, 0)` on the horizontal axis. -/
noncomputable def multiGreedyWitnessLoc : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![-2, 0]
  | 2 => WithLp.toLp 2 ![3, 0]
  | 3 => WithLp.toLp 2 ![-8, 0]
/-- Nearest-neighbor step score `-dist (loc st.lastNode) (loc j)` on `TSPState n`. -/
noncomputable def tspNearestScore {n : ℕ} (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (st : TSPState n) (j : Fin n) : ℝ := -dist (loc st.lastNode) (loc j)
private lemma dist_toLp2_eq {x₁ y₁ x₂ y₂ d : ℝ} (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) = d := by
  rw [← sq_eq_sq₀ dist_nonneg hd, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simpa [Real.dist_eq] using hsq
private lemma multiGreedyWitness_dists :
    dist (multiGreedyWitnessLoc 0) (multiGreedyWitnessLoc 1) = 2 ∧
    dist (multiGreedyWitnessLoc 0) (multiGreedyWitnessLoc 2) = 3 ∧
    dist (multiGreedyWitnessLoc 0) (multiGreedyWitnessLoc 3) = 8 ∧
    dist (multiGreedyWitnessLoc 1) (multiGreedyWitnessLoc 2) = 5 ∧
    dist (multiGreedyWitnessLoc 1) (multiGreedyWitnessLoc 3) = 6 ∧
    dist (multiGreedyWitnessLoc 2) (multiGreedyWitnessLoc 3) = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact dist_toLp2_eq (by norm_num) (by norm_num)
private lemma forcedStartGreedyTSPSeq_fin4_step (sc : TSPState 4 → Fin 4 → ℝ)
    (v₀ : Fin 4) {t : ℕ} (ht0 : 0 < t) (ht : t < 4) (st : TSPState 4)
    (hst : tspRolloutState 4 (forcedStartGreedyTSPSeq sc v₀) t = st) {i : Fin 4}
    (hi : tspMask st i = false)
    (hstrict : ∀ j : Fin 4, tspMask st j = false → j ≠ i → sc st j < sc st i) :
    forcedStartGreedyTSPSeq sc v₀ t = i := by
  obtain ⟨_, hEx, hEq⟩ := forcedStartGreedyTSPSeq_spec sc v₀ ht0 ht
  rw [hEq hEx]; simp only [hst] at hEx ⊢
  refine (greedyFeasibleAction_eq_iff hEx _ i).mpr ⟨hi,
    fun j hj ↦ if hji : j = i then hji ▸ le_rfl else (hstrict j hj hji).le,
    fun j hj hne ↦ if hji : j = i then hji ▸ le_rfl else absurd hne (hstrict j hj hji).ne⟩
private lemma tspTourLength_fin4_formula (loc : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin 4)) : tspTourLength loc π =
      dist (loc (π 0)) (loc (π 1)) + dist (loc (π 1)) (loc (π 2)) +
        dist (loc (π 2)) (loc (π 3)) + dist (loc (π 3)) (loc (π 0)) := by
  rw [tspTourLength_def, Fin.sum_univ_four]; rfl
/-- **Strict Multi-Greedy Separation Witness (`Sections 6 & 8`)**: on `multiGreedyWitnessLoc`,
nearest-neighbor greedy decoding from city `0` takes the suboptimal tour `(0, 1, 2, 3)` of length
`26` (gap `2 / 11`), whereas Multi-Greedy (from start city `3`) discovers the optimal tour
`(3, 1, 0, 2)` of length `22 = tspOptLength multiGreedyWitnessLoc` (gap `0`). -/
theorem multiGreedyWitness_strict_separation :
    let sc := tspNearestScore multiGreedyWitnessLoc
    tspOptLength multiGreedyWitnessLoc = 22 ∧
    tspTourLength multiGreedyWitnessLoc (forcedStartGreedyTSPPerm sc 0) = 26 ∧
    multiGreedyTSPLength multiGreedyWitnessLoc sc = 22 ∧
    multiGreedyTSPLength multiGreedyWitnessLoc sc <
      tspTourLength multiGreedyWitnessLoc (forcedStartGreedyTSPPerm sc 0) ∧
    optimalityGap (multiGreedyTSPLength multiGreedyWitnessLoc sc)
      (tspOptLength multiGreedyWitnessLoc) = 0 ∧
    optimalityGap (tspTourLength multiGreedyWitnessLoc (forcedStartGreedyTSPPerm sc 0))
      (tspOptLength multiGreedyWitnessLoc) = 2 / 11 := by
  intro sc
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := multiGreedyWitness_dists
  have d10 := (dist_comm _ _).trans d01; have d30 := (dist_comm _ _).trans d03
  have d31 := (dist_comm _ _).trans d13; have d32 := (dist_comm _ _).trans d23
  have hopt22 : tspOptLength multiGreedyWitnessLoc = 22 := by
    have htri := two_mul_dist_le_tspOptLength multiGreedyWitnessLoc 2 3
    let optPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 2 3
    have hlen : tspTourLength multiGreedyWitnessLoc optPerm = 22 := by
      rw [tspTourLength_fin4_formula, show optPerm 0 = 3 by decide, show optPerm 1 = 1 by decide,
        show optPerm 2 = 0 by decide, show optPerm 3 = 2 by decide, d31, d10, d02, d23]; norm_num
    rw [d23] at htri
    linarith [(tspOptLength_le multiGreedyWitnessLoc optPerm).trans_eq hlen]
  have h0_st1 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 0) 1 = ⟨{0}, 0, 0, false⟩ := by
    simp [tspRolloutState_succ, tspRolloutState_zero, forcedStartGreedyTSPSeq_zero,
      tspNextState_def, tspInitState_def]
  have h01 : forcedStartGreedyTSPSeq sc 0 1 = 1 :=
    forcedStartGreedyTSPSeq_fin4_step sc 0 (by omega) (by omega) _ h0_st1 (by decide)
      fun j hj hne ↦ by
        fin_cases j
        · exact absurd hj (by decide)
        · exact absurd rfl hne
        · dsimp [sc, tspNearestScore]; linarith [d01, d02]
        · dsimp [sc, tspNearestScore]; linarith [d01, d03]
  have h0_st2 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 0) 2 = ⟨{1, 0}, 0, 1, false⟩ := by
    rw [tspRolloutState_succ, h0_st1, h01]; simp [tspNextState_def]
  have h02 : forcedStartGreedyTSPSeq sc 0 2 = 2 :=
    forcedStartGreedyTSPSeq_fin4_step sc 0 (by omega) (by omega) _ h0_st2 (by decide)
      fun j hj hne ↦ by
        fin_cases j
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · exact absurd rfl hne
        · dsimp [sc, tspNearestScore]; linarith [d12, d13]
  have h0_st3 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 0) 3 = ⟨{2, 1, 0}, 0, 2, false⟩ := by
    rw [tspRolloutState_succ, h0_st2, h02]; simp [tspNextState_def]
  have h03 : forcedStartGreedyTSPSeq sc 0 3 = 3 :=
    forcedStartGreedyTSPSeq_fin4_step sc 0 (by omega) (by omega) _ h0_st3 (by decide)
      fun j hj hne ↦ by
        fin_cases j <;> first | exact absurd rfl hne | exact absurd hj (by decide)
  have hlen0 : tspTourLength multiGreedyWitnessLoc (forcedStartGreedyTSPPerm sc 0) = 26 := by
    rw [tspTourLength_fin4_formula, forcedStartGreedyTSPPerm_zero, forcedStartGreedyTSPPerm_apply,
      forcedStartGreedyTSPPerm_apply, forcedStartGreedyTSPPerm_apply, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, h01, h02, h03, d01, d12, d23, d30]; norm_num
  have h3_st1 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 3) 1 = ⟨{3}, 3, 3, false⟩ := by
    simp [tspRolloutState_succ, tspRolloutState_zero, forcedStartGreedyTSPSeq_zero,
      tspNextState_def, tspInitState_def]
  have h31 : forcedStartGreedyTSPSeq sc 3 1 = 1 :=
    forcedStartGreedyTSPSeq_fin4_step sc 3 (by omega) (by omega) _ h3_st1 (by decide)
      fun j hj hne ↦ by
        fin_cases j
        · dsimp [sc, tspNearestScore]; linarith [d30, d31]
        · exact absurd rfl hne
        · dsimp [sc, tspNearestScore]; linarith [d31, d32]
        · exact absurd hj (by decide)
  have h3_st2 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 3) 2 = ⟨{1, 3}, 3, 1, false⟩ := by
    rw [tspRolloutState_succ, h3_st1, h31]; simp [tspNextState_def]
  have h32 : forcedStartGreedyTSPSeq sc 3 2 = 0 :=
    forcedStartGreedyTSPSeq_fin4_step sc 3 (by omega) (by omega) _ h3_st2 (by decide)
      fun j hj hne ↦ by
        fin_cases j
        · exact absurd rfl hne
        · exact absurd hj (by decide)
        · dsimp [sc, tspNearestScore]; linarith [d10, d12]
        · exact absurd hj (by decide)
  have h3_st3 : tspRolloutState 4 (forcedStartGreedyTSPSeq sc 3) 3 = ⟨{0, 1, 3}, 3, 0, false⟩ := by
    rw [tspRolloutState_succ, h3_st2, h32]; simp [tspNextState_def]
  have h33 : forcedStartGreedyTSPSeq sc 3 3 = 2 :=
    forcedStartGreedyTSPSeq_fin4_step sc 3 (by omega) (by omega) _ h3_st3 (by decide)
      fun j hj hne ↦ by
        fin_cases j <;> first | exact absurd rfl hne | exact absurd hj (by decide)
  have hlen3 : tspTourLength multiGreedyWitnessLoc (forcedStartGreedyTSPPerm sc 3) = 22 := by
    rw [tspTourLength_fin4_formula, forcedStartGreedyTSPPerm_zero, forcedStartGreedyTSPPerm_apply,
      forcedStartGreedyTSPPerm_apply, forcedStartGreedyTSPPerm_apply, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, h31, h32, h33, d31, d10, d02, d23]; norm_num
  have hmg : multiGreedyTSPLength multiGreedyWitnessLoc sc = 22 :=
    le_antisymm ((multiGreedyTSPLength_le multiGreedyWitnessLoc sc 3).trans_eq hlen3)
      (hopt22 ▸ tspOptLength_le_multiGreedyTSPLength multiGreedyWitnessLoc sc)
  refine ⟨hopt22, hlen0, hmg, by linarith, ?_, ?_⟩
  · rw [hmg, hopt22, optimalityGap_self]
  · rw [hlen0, hopt22, optimalityGap_def]; norm_num

end GreedyMultiGreedyTSP

/-! ### 3. Best-of-`N` Sampling Inference (`Appendix A.4`) -/

section BestOfNSampling

variable {Ω : Type*}

/-- Minimum cost among `N + 1` sampled rollouts `π : Fin (N + 1) → Ω` (`Appendix A.4`,
line 570). -/
noncomputable def bestSampledCost {N : ℕ} (L : Ω → ℝ) (π : Fin (N + 1) → Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ L (π i)
lemma bestSampledCost_def {N : ℕ} (L : Ω → ℝ) (π : Fin (N + 1) → Ω) :
    bestSampledCost L π = Finset.univ.inf' Finset.univ_nonempty fun i ↦ L (π i) := rfl
/-- Deterministic argmin witness achieving `bestSampledCost L π`. -/
noncomputable def bestSampledRollout {N : ℕ} (L : Ω → ℝ) (π : Fin (N + 1) → Ω) : Ω :=
  π (greedyFeasibleAction (fun _ : Fin (N + 1) ↦ false) ⟨0, rfl⟩ fun i ↦ -L (π i))
theorem apply_bestSampledRollout {N : ℕ} (L : Ω → ℝ) (π : Fin (N + 1) → Ω) :
    L (bestSampledRollout L π) = bestSampledCost L π := by
  set negL : Fin (N + 1) → ℝ := fun i ↦ -L (π i)
  set iStar := greedyFeasibleAction (fun _ : Fin (N + 1) ↦ false) ⟨0, rfl⟩ negL
  refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ iStar))
  rw [bestSampledCost_def, Finset.le_inf'_iff]; intro i _
  have hle := le_greedyFeasibleAction (mask := fun _ : Fin (N + 1) ↦ false) ⟨0, rfl⟩ negL
    (j := i) rfl
  simp only [negL] at hle; change L (π iStar) ≤ L (π i); linarith
theorem bestSampledCost_le {N : ℕ} (L : Ω → ℝ) (π : Fin (N + 1) → Ω) (i : Fin (N + 1)) :
    bestSampledCost L π ≤ L (π i) := Finset.inf'_le _ (Finset.mem_univ i)
/-- Prefix extension monotonicity: drawing more samples (`N₁ ≤ N₂`) lowers `bestSampledCost`. -/
theorem bestSampledCost_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) (L : Ω → ℝ) (π : Fin (N₂ + 1) → Ω) :
    bestSampledCost L π ≤ bestSampledCost L (fun i : Fin (N₁ + 1) ↦ π ⟨i.val, by omega⟩) := by
  rw [bestSampledCost_def, bestSampledCost_def, Finset.le_inf'_iff]
  exact fun i _ ↦ bestSampledCost_le L π ⟨i.val, by omega⟩
/-- Exact product miss-probability identity (`Appendix A.4`): if `p` sums to `1` on `[Fintype Ω]`
and `Opt : Finset Ω` is a target set of rollouts with total probability `pOpt = ∑ ω ∈ Opt, p ω`,
then the product probability that `N` i.i.d. rollouts all miss `Opt` equals `(1 - pOpt) ^ N`. -/
theorem sum_prod_miss_eq_one_sub_pow [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ)
    (hnorm : ∑ ω : Ω, p ω = 1) (Opt : Finset Ω) (N : ℕ) :
    ∑ π ∈ Finset.univ.filter (fun π : Fin N → Ω ↦ ∀ i : Fin N, π i ∉ Opt),
        ∏ i : Fin N, p (π i) = (1 - ∑ ω ∈ Opt, p ω) ^ N := by
  classical
  have hsplit : (∑ π ∈ Finset.univ.filter (fun π : Fin N → Ω ↦ ∀ i : Fin N, π i ∉ Opt),
      ∏ i : Fin N, p (π i)) =
      ∑ π : (Fin N → Ω), ∏ i : Fin N, (if π i ∈ Opt then (0 : ℝ) else p (π i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Fin N → Ω ↦ ∀ i : Fin N, π i ∉ Opt)]
    have h0 : (∑ π ∈ Finset.univ.filter (fun π : Fin N → Ω ↦ ¬∀ i : Fin N, π i ∉ Opt),
        ∏ i : Fin N, (if π i ∈ Opt then (0 : ℝ) else p (π i))) = 0 :=
      Finset.sum_eq_zero fun π hπ ↦ by
        obtain ⟨i, hi⟩ : ∃ i : Fin N, π i ∈ Opt := by
          simpa [not_forall] using (Finset.mem_filter.mp hπ).2
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left_iff.mpr fun h ↦ absurd hi h)
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun π hπ ↦ Finset.prod_congr rfl fun i _ ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h ((Finset.mem_filter.mp hπ).2 i)).symm
  rw [hsplit, ← Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) ↦ if ω ∈ Opt then (0 : ℝ) else p ω),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsum_miss : (∑ ω : Ω, if ω ∈ Opt then (0 : ℝ) else p ω) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ω ∈ Opt), p ω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ ω ∈ Opt),
      Finset.sum_eq_zero (fun ω hω ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_filter.mp hω).2 h), zero_add]
    exact Finset.sum_congr rfl fun ω hω ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hω).2
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ ω ∈ Opt) p
  have hopt_eq : (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ω ∈ Opt), p ω) = ∑ ω ∈ Opt, p ω := by
    congr 1; ext ω; simp
  linarith [hnorm, hsum_miss, hpart, hopt_eq]
/-- **Exponential Miss-Probability Decay**: whenever a target set `Opt` has positive probability
`0 < ∑ ω ∈ Opt, p ω` under a distribution `p` (`∀ ω, 0 ≤ p ω`, `∑ ω, p ω = 1`), the miss
probability of `N` i.i.d. samples tends to `0` as `N → ∞`. -/
theorem tendsto_sum_prod_miss_zero [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω : Ω, p ω = 1) (Opt : Finset Ω)
    (hOpt : 0 < ∑ ω ∈ Opt, p ω) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ π ∈ Finset.univ.filter
        (fun π : Fin N → Ω ↦ ∀ i : Fin N, π i ∉ Opt), ∏ i : Fin N, p (π i))
      Filter.atTop (nhds 0) := by
  simp_rw [sum_prod_miss_eq_one_sub_pow p hnorm Opt]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [hnorm, Finset.sum_le_univ_sum_of_nonneg (s := Opt) hp]) (by linarith)

end BestOfNSampling

/-! ### 4. Beam Search & Active Search (`Appendices A.1 & A.4`) -/
private lemma fin_snoc_prefix_eq {B : Type*} {t : ℕ} (pref : Fin t → B) (a : B)
    (h : ∀ k : Fin t, k.val < t + 1) :
    (fun k : Fin t ↦ (Fin.snoc pref a : Fin (t + 1) → B) ⟨k.val, h k⟩) = pref :=
  funext fun k ↦ @Fin.snoc_castSucc t (fun _ ↦ B) a pref k
private lemma fin_snoc_subprefix_eq {B : Type*} {t m : ℕ} (pref : Fin t → B) (a : B)
    (hm : m ≤ t) (h : ∀ k : Fin m, k.val < t + 1) :
    (fun k : Fin m ↦ (Fin.snoc pref a : Fin (t + 1) → B) ⟨k.val, h k⟩) =
      fun k : Fin m ↦ pref ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ :=
  funext fun k ↦ @Fin.snoc_castSucc t (fun _ ↦ B) a pref ⟨k.val, lt_of_lt_of_le k.isLt hm⟩

section BeamAndActiveSearch

variable {A : Type*}

/-- Causal prefix probability `∏ k < t, stepProb k (prefix[0:k]) (prefix k)` up to step `t`. -/
def prefixRolloutProb {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) :
    (t : ℕ) → t ≤ T → (Fin t → A) → ℝ
  | 0, _, _ => 1
  | t + 1, ht, pref =>
    prefixRolloutProb stepProb t (Nat.le_of_succ_le ht) (fun k ↦ pref ⟨k.val, by omega⟩) *
      stepProb ⟨t, ht⟩ (fun k ↦ pref ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (pref (Fin.last t))
@[simp] theorem prefixRolloutProb_zero {T : ℕ}
    (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) (h0 : 0 ≤ T) (pref : Fin 0 → A) :
    prefixRolloutProb stepProb 0 h0 pref = 1 := rfl
@[simp] theorem prefixRolloutProb_succ {T : ℕ}
    (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) {t : ℕ} (ht : t + 1 ≤ T)
    (pref : Fin (t + 1) → A) :
    prefixRolloutProb stepProb (t + 1) ht pref =
      prefixRolloutProb stepProb t (Nat.le_of_succ_le ht) (fun k ↦ pref ⟨k.val, by omega⟩) *
        stepProb ⟨t, ht⟩ (fun k ↦ pref ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (pref (Fin.last t)) := rfl
/-- At `t = T`, `prefixRolloutProb` coincides with `Papers.arxiv_2303_13117.rolloutProb`. -/
theorem prefixRolloutProb_full {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (π : Fin T → A) : prefixRolloutProb stepProb T le_rfl π = rolloutProb stepProb π := by
  have hgen : ∀ (t : ℕ) (ht : t ≤ T),
      prefixRolloutProb stepProb t ht (fun k ↦ π ⟨k.val, lt_of_lt_of_le k.isLt ht⟩) =
        ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t),
          stepProb s (fun k ↦ π ⟨k.val, lt_trans k.isLt s.isLt⟩) (π s) := fun t ↦ by
    induction t with
    | zero => intro _; simp [prefixRolloutProb_zero]
    | succ t ih =>
      intro ht; rw [prefixRolloutProb_succ, ih (Nat.le_of_succ_le ht)]
      have hset : Finset.univ.filter (fun s : Fin T ↦ s.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin T ↦ s.val < t)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.prod_insert (by simp), mul_comm]; rfl
  have hT := hgen T le_rfl
  rw [show (fun k : Fin T ↦ π ⟨k.val, lt_of_lt_of_le k.isLt le_rfl⟩) = π by ext k; rfl] at hT
  rw [hT, rolloutProb_apply]; congr 1; ext s; simp
/-- One Beam Search expansion step (`Appendix A.4`, lines 579–586): extends each `(pref, score)`
in the current beam over all positive-probability actions `0 < stepProb ⟨t, ht⟩ pref a`, updates
log-score by `score + Real.log (stepProb ⟨t, ht⟩ pref a)`, and retains at most the top `w` entries
under a provided top-`w` selector `topK`. -/
noncomputable def beamExpand {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ) (t : ℕ)
    (topK : ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ))
    (ht : t < T) (beam : List ((Fin t → A) × ℝ)) : List ((Fin (t + 1) → A) × ℝ) :=
  topK w <| beam.flatMap fun (pref, score) ↦
    (actions.filter fun a ↦ by classical exact decide (0 < stepProb ⟨t, ht⟩ pref a)).map
      fun a ↦ (Fin.snoc pref a, score + Real.log (stepProb ⟨t, ht⟩ pref a))
/-- Beam Search iterates `beamExpand` from `([], 0)` across steps `0, …, t` (`t ≤ T`). -/
noncomputable def beamSearchAt {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ)) :
    ∀ t : ℕ, t ≤ T → List ((Fin t → A) × ℝ)
  | 0, _ => [(Fin.elim0, 0)]
  | t + 1, ht =>
    beamExpand stepProb actions w t (topK t) ht
      (beamSearchAt stepProb actions w topK t (Nat.le_of_succ_le ht))
theorem beamSearchAt_zero {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ)) (h0 : 0 ≤ T) :
    beamSearchAt stepProb actions w topK 0 h0 = [(Fin.elim0, 0)] := rfl
theorem beamSearchAt_succ {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ))
    {t : ℕ} (ht : t + 1 ≤ T) :
    beamSearchAt stepProb actions w topK (t + 1) ht =
      beamExpand stepProb actions w t (topK t) ht
        (beamSearchAt stepProb actions w topK t (Nat.le_of_succ_le ht)) := rfl
/-- **Beam Search Log-Score & Positive-Probability Invariant (`Appendix A.4`)**: if `topK` returns
a subset of `expansion`, then at every step `t ≤ T`, every `(pref, score)` in `beamSearchAt` has
strictly positive `prefixRolloutProb` and `score = Real.log (prefixRolloutProb ...)`.
In particular, at `t = T`, `score = rolloutLogProb stepProb π = Real.log (rolloutProb stepProb π)`.
-/
theorem mem_beamSearchAt_spec {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ))
    (htop_sub : ∀ t k xs e, e ∈ topK t k xs → e ∈ xs)
    {t : ℕ} (ht : t ≤ T) {pref : Fin t → A} {score : ℝ}
    (hmem : (pref, score) ∈ beamSearchAt stepProb actions w topK t ht) :
    0 < prefixRolloutProb stepProb t ht pref ∧
      score = Real.log (prefixRolloutProb stepProb t ht pref) := by
  classical induction t generalizing score with
  | zero =>
    rw [beamSearchAt_zero, List.mem_singleton] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem; simp [prefixRolloutProb_zero]
  | succ t ih =>
    rw [beamSearchAt_succ] at hmem; have hexp := htop_sub t w _ _ hmem
    dsimp only [beamExpand] at hexp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hexp
    rcases hexp with ⟨⟨pref₀, score₀⟩, hprev, a, ⟨_, ha_pos⟩, hpair⟩
    obtain ⟨hpref_eq, hscore_eq⟩ := Prod.mk.inj hpair; subst hpref_eq hscore_eq
    obtain ⟨hprob₀, hlog₀⟩ := ih (Nat.le_of_succ_le ht) hprev
    rw [prefixRolloutProb_succ, fin_snoc_prefix_eq pref₀ a, Fin.snoc_last]
    exact ⟨mul_pos hprob₀ ha_pos, by rw [hlog₀, Real.log_mul hprob₀.ne' ha_pos.ne']⟩
/-- Exact log-likelihood identity on completed trajectories in `beamSearchAt stepProb ... T`. -/
theorem mem_beamSearchAt_full_logProb {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (w : ℕ)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ))
    (htop_sub : ∀ t k xs e, e ∈ topK t k xs → e ∈ xs)
    {π : Fin T → A} {score : ℝ}
    (hmem : (π, score) ∈ beamSearchAt stepProb actions w topK T le_rfl) :
    0 < rolloutProb stepProb π ∧ score = Real.log (rolloutProb stepProb π) := by
  have hspec := mem_beamSearchAt_spec stepProb actions w topK htop_sub le_rfl hmem
  rwa [prefixRolloutProb_full] at hspec
/-- Cost-minimizing member of a nonempty final beam list (`Appendix A.4`, line 587). -/
noncomputable def beamSearchBest {T : ℕ} (L : (Fin T → A) → ℝ)
    (finalBeam : List ((Fin T → A) × ℝ)) (hne : finalBeam ≠ []) : Fin T → A :=
  let m := finalBeam.length
  let iStar := greedyFeasibleAction (fun _ : Fin m ↦ false)
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, rfl⟩ fun i ↦ -L (finalBeam[i.val].1)
  finalBeam[iStar.val].1
theorem beamSearchBest_mem {T : ℕ} (L : (Fin T → A) → ℝ)
    (finalBeam : List ((Fin T → A) × ℝ)) (hne : finalBeam ≠ []) :
    ∃ s, (beamSearchBest L finalBeam hne, s) ∈ finalBeam := by
  dsimp only [beamSearchBest]
  set iStar := greedyFeasibleAction (fun _ : Fin finalBeam.length ↦ false)
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, rfl⟩ fun i ↦ -L (finalBeam[i.val].1)
  exact ⟨finalBeam[iStar.val].2, List.getElem_mem iStar.isLt⟩
theorem beamSearchBest_le {T : ℕ} (L : (Fin T → A) → ℝ)
    (finalBeam : List ((Fin T → A) × ℝ)) (hne : finalBeam ≠ [])
    {π : Fin T → A} {s : ℝ} (hmem : (π, s) ∈ finalBeam) :
    L (beamSearchBest L finalBeam hne) ≤ L π := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  dsimp only [beamSearchBest]
  have hle := le_greedyFeasibleAction (mask := fun _ : Fin finalBeam.length ↦ false)
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, rfl⟩ (fun i ↦ -L (finalBeam[i.val].1))
    (j := ⟨k, hk⟩) rfl
  have hLk : L (finalBeam[k].1) = L π := congrArg (fun p ↦ L p.1) hget
  dsimp only at hle; linarith
/-- **Exhaustive-Width Beam Search Optimality**: when `actions` covers `[Fintype A]`, every
step probability is nonnegative, and `w ≥ |A|^T` so `topK` retains the entire expansion whenever
`xs.length ≤ w`, every positive-probability trajectory survives in the final beam and
`beamSearchBest` attains the global minimum of `L` over `{π | 0 < rolloutProb stepProb π}`. -/
theorem beamSearch_exact_of_wide [Fintype A] {T : ℕ}
    (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (actions : List A) (hacts : ∀ a : A, a ∈ actions) (hNodup : actions.Nodup)
    (w : ℕ) (hw : (Fintype.card A) ^ T ≤ w)
    (topK : ∀ t, ℕ → List ((Fin (t + 1) → A) × ℝ) → List ((Fin (t + 1) → A) × ℝ))
    (htop_sub : ∀ t k xs e, e ∈ topK t k xs → e ∈ xs)
    (htop_wide : ∀ t k xs, xs.length ≤ k → ∀ e, e ∈ xs → e ∈ topK t k xs)
    (htop_len : ∀ t k xs, (topK t k xs).length ≤ xs.length)
    (hnn : ∀ t h a, 0 ≤ stepProb t h a)
    (hposEx : ∃ π : Fin T → A, 0 < rolloutProb stepProb π) (L : (Fin T → A) → ℝ) :
    let finalBeam := beamSearchAt stepProb actions w topK T le_rfl
    (∀ π : Fin T → A, 0 < rolloutProb stepProb π → ∃ s, (π, s) ∈ finalBeam) ∧
    (∃ hne : finalBeam ≠ [], 0 < rolloutProb stepProb (beamSearchBest L finalBeam hne) ∧
      ∀ π : Fin T → A, 0 < rolloutProb stepProb π →
        L (beamSearchBest L finalBeam hne) ≤ L π) := by
  intro finalBeam
  have hCardActs : actions.length ≤ Fintype.card A := by
    classical
    exact (List.toFinset_card_of_nodup hNodup).symm.trans_le
      ((Finset.card_le_univ _).trans_eq Finset.card_univ)
  have hflat_bound : ∀ (t : ℕ) (ht : t < T) (beam : List ((Fin t → A) × ℝ)),
      (beam.flatMap fun (p : (Fin t → A) × ℝ) ↦
        (actions.filter fun a ↦ by classical exact decide (0 < stepProb ⟨t, ht⟩ p.1 a)).map
          fun a : A ↦ (@Fin.snoc t (fun _ ↦ A) p.1 a,
            p.2 + Real.log (stepProb ⟨t, ht⟩ p.1 a))).length ≤ beam.length * Fintype.card A := by
    intro t ht beam; induction beam with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      linarith [((List.length_map _).trans_le ((List.length_filter_le _ _).trans hCardActs) :
        ((actions.filter fun a ↦ by classical exact decide (0 < stepProb ⟨t, ht⟩ hd.1 a)).map
          fun a : A ↦ (@Fin.snoc t (fun _ ↦ A) hd.1 a,
            hd.2 + Real.log (stepProb ⟨t, ht⟩ hd.1 a))).length ≤ Fintype.card A)]
  have hlenBound : ∀ (t : ℕ) (ht : t ≤ T),
      (beamSearchAt stepProb actions w topK t ht).length ≤ (Fintype.card A) ^ t := fun t ↦ by
    induction t with
    | zero => intro ht; simp [beamSearchAt_zero]
    | succ t ih =>
      intro ht; rw [beamSearchAt_succ]
      refine (htop_len t w _).trans ((hflat_bound t ht _).trans ?_)
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le ht))
  have hpref_nn : ∀ (t : ℕ) (ht : t ≤ T) (pref : Fin t → A),
      0 ≤ prefixRolloutProb stepProb t ht pref := fun t ↦ by
    induction t with
    | zero => intro _ _; simp [prefixRolloutProb_zero]
    | succ t ih => intro _ _; exact mul_nonneg (ih _ _) (hnn _ _ _)
  have hcomplete : ∀ (t : ℕ) (ht : t ≤ T) (pref : Fin t → A),
      0 < prefixRolloutProb stepProb t ht pref →
      ∃ s, (pref, s) ∈ beamSearchAt stepProb actions w topK t ht := fun t ↦ by
    induction t with
    | zero =>
      intro _ _ _; refine ⟨0, ?_⟩
      rw [beamSearchAt_zero, List.mem_singleton]
      exact Prod.ext (funext fun k ↦ Fin.elim0 k) rfl
    | succ t ih =>
      intro ht pref hpos
      let pref₀ : Fin t → A := fun k ↦ pref ⟨k.val, by omega⟩; let a : A := pref (Fin.last t)
      have hs : 0 < prefixRolloutProb stepProb t (Nat.le_of_succ_le ht) pref₀ *
          stepProb ⟨t, ht⟩ pref₀ a := by simpa [prefixRolloutProb_succ, pref₀, a] using hpos
      obtain ⟨s₀, hs₀⟩ := ih (Nat.le_of_succ_le ht) pref₀ (pos_of_mul_pos_left hs (hnn _ _ _))
      have hsnoc : Fin.snoc pref₀ a = pref := funext fun k ↦
        Fin.lastCases (@Fin.snoc_last t (fun _ ↦ A) a pref₀)
          (fun j ↦ @Fin.snoc_castSucc t (fun _ ↦ A) a pref₀ j) k
      refine ⟨s₀ + Real.log (stepProb ⟨t, ht⟩ pref₀ a), ?_⟩; rw [beamSearchAt_succ]
      refine htop_wide t w _ ((hflat_bound t ht _).trans ((Nat.mul_le_mul_right _
        (hlenBound t (Nat.le_of_succ_le ht))).trans (by
          rw [← pow_succ]
          exact (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨a⟩) ht).trans hw)))
        (pref, s₀ + Real.log (stepProb ⟨t, ht⟩ pref₀ a)) ?_
      classical
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(pref₀, s₀), hs₀, a, ⟨hacts a, pos_of_mul_pos_right hs (hpref_nn _ _ _)⟩,
        Prod.ext hsnoc rfl⟩
  have hfull : ∀ π : Fin T → A, 0 < rolloutProb stepProb π → ∃ s, (π, s) ∈ finalBeam :=
    fun π hpos ↦ hcomplete T le_rfl π (by rwa [prefixRolloutProb_full])
  rcases hposEx with ⟨π₀, hπ₀⟩; obtain ⟨_, hs₀⟩ := hfull π₀ hπ₀
  have hne : finalBeam ≠ [] := List.ne_nil_of_mem hs₀
  refine ⟨hfull, hne, ?_, fun π hpos ↦ ?_⟩
  · obtain ⟨_, hsBest⟩ := beamSearchBest_mem L finalBeam hne
    exact (mem_beamSearchAt_full_logProb stepProb actions w topK htop_sub hsBest).1
  · obtain ⟨_, hs⟩ := hfull π hpos; exact beamSearchBest_le L finalBeam hne hs
/-- Active Search epoch-wise best rollout incumbent (`Appendix A.4`, lines 601–606): given `t`
test-time REINFORCE fine-tuning epochs producing candidate rollouts `samples : ℕ → Ω`, returns the
minimum-cost rollout encountered across epochs `0, …, t` starting from `init`. -/
noncomputable def activeSearchIncumbent {Ω : Type*} (L : Ω → ℝ) (init : Ω)
    (samples : ℕ → Ω) : ℕ → Ω
  | 0 => init
  | t + 1 =>
    let prev := activeSearchIncumbent L init samples t
    if L (samples t) < L prev then samples t else prev
@[simp] theorem activeSearchIncumbent_zero {Ω : Type*} (L : Ω → ℝ) (init : Ω)
    (samples : ℕ → Ω) : activeSearchIncumbent L init samples 0 = init := rfl
theorem activeSearchIncumbent_succ {Ω : Type*} (L : Ω → ℝ) (init : Ω)
    (samples : ℕ → Ω) (t : ℕ) :
    activeSearchIncumbent L init samples (t + 1) =
      let prev := activeSearchIncumbent L init samples t
      if L (samples t) < L prev then samples t else prev := rfl
/-- Active Search incumbent cost is monotone non-increasing (`Antitone`) across fine-tuning
epochs. -/
theorem activeSearchIncumbent_antitone {Ω : Type*} (L : Ω → ℝ) (init : Ω)
    (samples : ℕ → Ω) : Antitone (fun t ↦ L (activeSearchIncumbent L init samples t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [activeSearchIncumbent_succ]; dsimp only; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]
/-- Active Search incumbent cost is at most `L (samples k)` for every epoch `k < t` and at most
`L init`. -/
theorem activeSearchIncumbent_le {Ω : Type*} (L : Ω → ℝ) (init : Ω) (samples : ℕ → Ω) (t : ℕ) :
    L (activeSearchIncumbent L init samples t) ≤ L init ∧
      ∀ k < t, L (activeSearchIncumbent L init samples t) ≤ L (samples k) := by
  induction t with
  | zero => exact ⟨le_rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ t ih =>
    have hstep := activeSearchIncumbent_antitone L init samples (Nat.le_succ t)
    refine ⟨hstep.trans ih.1, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hstep.trans (ih.2 k hlt)
    · rw [activeSearchIncumbent_succ]; dsimp only
      split_ifs with hlt2 <;> [exact le_rfl; exact le_of_not_gt hlt2]
/-- **Single-Step Active Search Expected-Cost Descent (`Appendices A.1 & A.4`)**: on any Hilbert
parameter space `E`, if `expectedCost p C` has Fréchet derivative `g ≠ 0` at `θ` (given by its
Riesz gradient vector `grad = (InnerProductSpace.toDual ℝ E).symm g`), then for sufficiently small
step sizes `η > 0`, gradient descent `θ - η • grad` strictly lowers `expectedCost p C`. -/
theorem exists_strict_descent_expectedCost {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype Ω]
    {p : E → Ω → ℝ} {C : Ω → ℝ} {θ : E} {g : E →L[ℝ] ℝ}
    (hdiff : HasFDerivAt (expectedCost p C) g θ) (hg : g ≠ 0) :
    let grad : E := (InnerProductSpace.toDual ℝ E).symm g
    ∃ δ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) δ,
      expectedCost p C (θ - η • grad) < expectedCost p C θ := by
  intro grad
  have hgrad_ne : grad ≠ 0 := fun h0 ↦ hg <| by
    have h1 := (InnerProductSpace.toDual ℝ E).apply_symm_apply g
    change (InnerProductSpace.toDual ℝ E) grad = g at h1; rw [h0, map_zero] at h1; exact h1.symm
  have hg_val : g grad = ‖grad‖ ^ 2 := by
    have h1 : ⟪grad, grad⟫ = g grad := InnerProductSpace.toDual_symm_apply
    simpa [real_inner_self_eq_norm_sq] using h1.symm
  have hline : HasDerivAt (fun η : ℝ ↦ expectedCost p C (θ - η • grad)) (-‖grad‖ ^ 2) 0 := by
    have hpath : HasDerivAt (fun η : ℝ ↦ θ - η • grad) (-grad) 0 := by
      have h1 : HasDerivAt (fun η : ℝ ↦ η • grad) ((1 : ℝ) • grad) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const grad
      have h2 : HasDerivAt (fun η : ℝ ↦ θ - η • grad) (0 - (1 : ℝ) • grad) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).sub h1
      simpa using h2
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hdiff) hpath
    rwa [map_neg, hg_val] at hcomp
  have htend : Filter.Tendsto
      (fun η : ℝ ↦ (expectedCost p C (θ - η • grad) - expectedCost p C θ) / η)
      (nhdsWithin 0 {0}ᶜ) (nhds (-‖grad‖ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hline).congr
      (fun η ↦ by simp [slope_def_field, sub_zero, div_eq_inv_mul])
  have hev := htend.eventually
    (gt_mem_nhds (neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hball⟩ := hev
  refine ⟨δ, hδpos, fun η hη ↦ not_le.mp fun hle ↦ ?_⟩
  linarith [hball (by simpa [Real.dist_eq, abs_of_pos hη.1] using hη.2) hη.1.ne',
    div_nonneg (sub_nonneg.mpr hle) hη.1.le]

end BeamAndActiveSearch

/-! ### 5. Depth-First Branch-and-Bound Exactness & TSP/CVRP Instantiation (`Appendix A.4`) -/

section DepthFirstBranchAndBound

variable {A : Type*}

/-- Feasibility of a complete horizon-`T` trajectory `π : Fin T → A` given prefix feasibility
predicates `Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop`. -/
def IsFeasibleTrajectory {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (π : Fin T → A) : Prop :=
  ∀ t : Fin T, Feasible t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)
/-- Prefix extension relation: `π : Fin T → A` extends prefix `pref : Fin t → A` (`ht : t ≤ T`). -/
def ExtendsPrefix {T : ℕ} {t : ℕ} (ht : t ≤ T) (pref : Fin t → A) (π : Fin T → A) : Prop :=
  ∀ k : Fin t, π ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ = pref k
/-- Admissibility / monotonicity of `partialCost` with respect to `fullCost`: every feasible
complete extension `π` of a prefix `pref` satisfies `partialCost t ht pref ≤ fullCost π`. -/
def IsMonotonePartialCost {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ) (fullCost : (Fin T → A) → ℝ) : Prop :=
  ∀ (t : ℕ) (ht : t ≤ T) (pref : Fin t → A) (π : Fin T → A),
    IsFeasibleTrajectory Feasible π → ExtendsPrefix ht pref π →
      partialCost t ht pref ≤ fullCost π
/-- Incumbent pruning test `c < bound` against `inc : Option ((Fin T → A) × ℝ)` (`none` means
`bound = +∞`). -/
noncomputable def incumbentLt {T : ℕ} (c : ℝ) : Option ((Fin T → A) × ℝ) → Bool
  | none => true
  | some (_, b) => by classical exact decide (c < b)
lemma incumbentLt_eq_true_iff {T : ℕ} (c : ℝ) (inc : Option ((Fin T → A) × ℝ)) :
    incumbentLt c inc = true ↔ ∀ p, inc = some p → c < p.2 := by
  cases inc with | none => simp [incumbentLt] | some p =>
    classical simp only [incumbentLt, decide_eq_true_eq, Option.some.injEq]
    exact ⟨fun h q hq ↦ by subst hq; exact h, fun h ↦ h p rfl⟩
lemma incumbentLt_eq_false_iff {T : ℕ} (c : ℝ) (inc : Option ((Fin T → A) × ℝ)) :
    incumbentLt c inc = false ↔ ∃ p, inc = some p ∧ p.2 ≤ c := by
  cases inc with | none => simp [incumbentLt] | some p =>
    classical simp only [incumbentLt, decide_eq_false_iff_not, not_lt, Option.some.injEq]
    exact ⟨fun h ↦ ⟨p, rfl, h⟩, fun ⟨q, hq, hle⟩ ↦ by subst hq; exact hle⟩
/-- Leaf incumbent update rule (`if L(π|s) < bound: bound = L(π|s); solution = π`). -/
noncomputable def updateIncumbent {T : ℕ} (π : Fin T → A) (c : ℝ)
    (inc : Option ((Fin T → A) × ℝ)) : Option ((Fin T → A) × ℝ) :=
  if incumbentLt c inc then some (π, c) else inc
/-- Recursive Depth-First Branch-and-Bound (`Appendix A.4`, lines 612–635):
- Prunes prefix `pref` if `bound ≤ partialCost t ht pref`.
- At leaf `t = T`, updates `(bound, solution)` if `fullCost pref < bound`.
- At internal node `t < T`, filters `branchOrder ⟨t, hlt⟩ pref` to feasible actions and recurses. -/
noncomputable def dfBnBStep {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ) (fullCost : (Fin T → A) → ℝ)
    (branchOrder : (t : Fin T) → (Fin t.val → A) → List A) :
    (t : ℕ) → (ht : t ≤ T) → (Fin t → A) → Option ((Fin T → A) × ℝ) → Option ((Fin T → A) × ℝ)
  | t, ht, pref, inc =>
    if incumbentLt (partialCost t ht pref) inc then
      if hlt : t < T then
        ((branchOrder ⟨t, hlt⟩ pref).filter
          fun a ↦ by classical exact decide (Feasible ⟨t, hlt⟩ pref a)).foldl
          (fun cur a ↦ dfBnBStep Feasible partialCost fullCost branchOrder (t + 1) hlt
            (Fin.snoc pref a) cur) inc
      else
        let hEq : t = T := le_antisymm ht (not_lt.mp hlt)
        let π : Fin T → A := fun k ↦ pref ⟨k.val, hEq.symm ▸ k.isLt⟩
        updateIncumbent π (fullCost π) inc
    else inc
termination_by t _ _ _ => T - t
theorem dfBnBStep_eq {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ) (fullCost : (Fin T → A) → ℝ)
    (branchOrder : (t : Fin T) → (Fin t.val → A) → List A)
    (t : ℕ) (ht : t ≤ T) (pref : Fin t → A) (inc : Option ((Fin T → A) × ℝ)) :
    dfBnBStep Feasible partialCost fullCost branchOrder t ht pref inc =
      if incumbentLt (partialCost t ht pref) inc then
        if hlt : t < T then
          ((branchOrder ⟨t, hlt⟩ pref).filter
            fun a ↦ by classical exact decide (Feasible ⟨t, hlt⟩ pref a)).foldl
            (fun cur a ↦ dfBnBStep Feasible partialCost fullCost branchOrder (t + 1) hlt
              (Fin.snoc pref a) cur) inc
        else
          let hEq : t = T := le_antisymm ht (not_lt.mp hlt)
          let π : Fin T → A := fun k ↦ pref ⟨k.val, hEq.symm ▸ k.isLt⟩
          updateIncumbent π (fullCost π) inc
      else inc := by rw [dfBnBStep]
/-- Top-level `DepthFirstBranchAndBound` initialized at empty prefix `Fin.elim0` and `none`
(`bound = ∞`, `solution = None`). -/
noncomputable def dfBnB {T : ℕ}
    (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ)
    (fullCost : (Fin T → A) → ℝ)
    (branchOrder : (t : Fin T) → (Fin t.val → A) → List A) : Option (Fin T → A) :=
  (dfBnBStep Feasible partialCost fullCost branchOrder 0 (Nat.zero_le T) Fin.elim0 none).map
    Prod.fst
private def IncumbentInvariant {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (fullCost : (Fin T → A) → ℝ) (inc : Option ((Fin T → A) × ℝ)) : Prop :=
  ∀ p, inc = some p → IsFeasibleTrajectory Feasible p.1 ∧ p.2 = fullCost p.1
private lemma extendsPrefix_snoc {T t : ℕ} {ht : t + 1 ≤ T} {pref : Fin t → A}
    {a : A} {π : Fin T → A}
    (hExt : ExtendsPrefix (Nat.le_of_succ_le ht) pref π) (ha : π ⟨t, ht⟩ = a) :
    ExtendsPrefix ht (Fin.snoc pref a) π := fun k ↦
  Fin.lastCases (by rw [Fin.snoc_last]; exact ha)
    (fun j ↦ by rw [@Fin.snoc_castSucc t (fun _ ↦ A) a pref j]; exact hExt j) k
private abbrev BnBNodeOK {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (fullCost : (Fin T → A) → ℝ) {t : ℕ} (ht : t ≤ T) (pref : Fin t → A)
    (inc₀ out : Option ((Fin T → A) × ℝ)) : Prop :=
  IncumbentInvariant Feasible fullCost out ∧
  (∀ p₀, inc₀ = some p₀ → ∃ p₁, out = some p₁ ∧ p₁.2 ≤ p₀.2) ∧
  (∀ π, IsFeasibleTrajectory Feasible π → ExtendsPrefix ht pref π →
    ∃ p₁, out = some p₁ ∧ p₁.2 ≤ fullCost π)

private lemma dfBnB_pruned_ok {T : ℕ} (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ) (fullCost : (Fin T → A) → ℝ)
    (hMono : IsMonotonePartialCost Feasible partialCost fullCost) {t : ℕ} (ht : t ≤ T)
    (pref : Fin t → A) (inc₀ : Option ((Fin T → A) × ℝ))
    (hinc₀ : IncumbentInvariant Feasible fullCost inc₀)
    (hfalse : incumbentLt (partialCost t ht pref) inc₀ = false) :
    BnBNodeOK Feasible fullCost ht pref inc₀ inc₀ := by
  refine ⟨hinc₀, fun p₀ hp₀ ↦ ⟨p₀, hp₀, le_rfl⟩, fun π hπ hExt ↦ ?_⟩
  obtain ⟨p₀, hp₀, hp₀_le⟩ := (incumbentLt_eq_false_iff _ _).mp hfalse
  exact ⟨p₀, hp₀, hp₀_le.trans (hMono t ht pref π hπ hExt)⟩

private lemma foldl_dfBnBStep_spec {T : ℕ}
    (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ)
    (fullCost : (Fin T → A) → ℝ) (branchOrder : (t : Fin T) → (Fin t.val → A) → List A)
    {t : ℕ} (hlt : t < T) (pref : Fin t → A)
    (hstep : ∀ a inc₀, Feasible ⟨t, hlt⟩ pref a → IncumbentInvariant Feasible fullCost inc₀ →
      BnBNodeOK Feasible fullCost hlt (Fin.snoc pref a) inc₀
        (dfBnBStep Feasible partialCost fullCost branchOrder (t + 1) hlt (Fin.snoc pref a) inc₀))
    (cands : List A) (hcands : ∀ a ∈ cands, Feasible ⟨t, hlt⟩ pref a)
    (inc₀ : Option ((Fin T → A) × ℝ)) (hinc₀ : IncumbentInvariant Feasible fullCost inc₀) :
    let out := cands.foldl (fun cur a ↦ dfBnBStep Feasible partialCost fullCost branchOrder
      (t + 1) hlt (Fin.snoc pref a) cur) inc₀
    IncumbentInvariant Feasible fullCost out ∧
    (∀ p₀, inc₀ = some p₀ → ∃ p₁, out = some p₁ ∧ p₁.2 ≤ p₀.2) ∧
    (∀ a ∈ cands, ∀ π, IsFeasibleTrajectory Feasible π → ExtendsPrefix hlt (Fin.snoc pref a) π →
      ∃ p₁, out = some p₁ ∧ p₁.2 ≤ fullCost π) := by
  induction cands generalizing inc₀ with
  | nil => exact ⟨hinc₀, fun p₀ hp₀ ↦ ⟨p₀, hp₀, le_rfl⟩, fun _ ha ↦ absurd ha List.not_mem_nil⟩
  | cons a rest ih =>
    obtain ⟨hinv1, hmono1, hcov1⟩ := hstep a inc₀ (hcands a List.mem_cons_self) hinc₀
    obtain ⟨hinv2, hmono2, hcov2⟩ := ih (fun b hb ↦ hcands b (List.mem_cons_of_mem a hb)) _ hinv1
    refine ⟨hinv2, fun p₀ hp₀ ↦ ?_, fun b hb π hπ hExt ↦ ?_⟩
    · obtain ⟨p₁, hp₁, hle₁⟩ := hmono1 p₀ hp₀; obtain ⟨p₂, hp₂, hle₂⟩ := hmono2 p₁ hp₁
      exact ⟨p₂, hp₂, hle₂.trans hle₁⟩
    · rcases List.mem_cons.mp hb with rfl | hb_rest
      · obtain ⟨p₁, hp₁, hle₁⟩ := hcov1 π hπ hExt; obtain ⟨p₂, hp₂, hle₂⟩ := hmono2 p₁ hp₁
        exact ⟨p₂, hp₂, hle₂.trans hle₁⟩
      · exact hcov2 b hb_rest π hπ hExt

private lemma dfBnBStep_spec {T : ℕ}
    (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ)
    (fullCost : (Fin T → A) → ℝ) (branchOrder : (t : Fin T) → (Fin t.val → A) → List A)
    (hMono : IsMonotonePartialCost Feasible partialCost fullCost)
    (hOrder : ∀ (t : Fin T) (pref : Fin t.val → A) (a : A),
      Feasible t pref a → a ∈ branchOrder t pref) :
    ∀ (k t : ℕ) (ht : t ≤ T), T - t = k → ∀ (pref : Fin t → A),
      (∀ s : Fin t, Feasible ⟨s.val, lt_of_lt_of_le s.isLt ht⟩
        (fun i ↦ pref ⟨i.val, lt_trans i.isLt s.isLt⟩) (pref s)) →
      ∀ inc₀, IncumbentInvariant Feasible fullCost inc₀ →
      BnBNodeOK Feasible fullCost ht pref inc₀
        (dfBnBStep Feasible partialCost fullCost branchOrder t ht pref inc₀) := by
  intro k; induction k with
  | zero =>
    intro t ht hk pref hpref_feas inc₀ hinc₀; have ht_eq : t = T := by omega
    dsimp only [BnBNodeOK]; rw [dfBnBStep_eq]
    by_cases hbound : incumbentLt (partialCost t ht pref) inc₀ = true
    · simp only [hbound, ↓reduceIte, show ¬ t < T by omega, ↓reduceDIte]; subst ht_eq
      set π₀ : Fin t → A := fun k ↦ pref ⟨k.val, k.isLt⟩
      have hπ₀_feas : IsFeasibleTrajectory Feasible π₀ := fun s ↦ by simpa [π₀] using hpref_feas s
      refine ⟨fun p hp ↦ ?_, fun p₀ hp₀ ↦ ?_, fun π _ hExt ↦ ?_⟩
      · dsimp only [updateIncumbent] at hp; split_ifs at hp
        · cases hp; exact ⟨hπ₀_feas, rfl⟩
        · exact hinc₀ p hp
      · dsimp only [updateIncumbent]; split_ifs with hlt2
        · exact ⟨(π₀, fullCost π₀), rfl, ((incumbentLt_eq_true_iff _ _).mp hlt2 p₀ hp₀).le⟩
        · exact ⟨p₀, hp₀, le_rfl⟩
      · have hπ_eq : π = π₀ := funext fun s ↦ by simpa [π₀] using hExt s
        subst hπ_eq
        dsimp only [updateIncumbent]; split_ifs with hlt2
        · exact ⟨(π₀, fullCost π₀), rfl, le_rfl⟩
        · exact (incumbentLt_eq_false_iff _ _).mp (Bool.eq_false_of_not_eq_true hlt2)
    · have hf := Bool.eq_false_of_not_eq_true hbound
      simpa [hf, BnBNodeOK] using
        dfBnB_pruned_ok Feasible partialCost fullCost hMono ht pref inc₀ hinc₀ hf
  | succ k ih =>
    intro t ht hk pref hpref_feas inc₀ hinc₀; have hlt : t < T := by omega
    dsimp only [BnBNodeOK]; rw [dfBnBStep_eq]
    by_cases hbound : incumbentLt (partialCost t ht pref) inc₀ = true
    · simp only [hbound, ↓reduceIte, hlt, ↓reduceDIte]; classical
      obtain ⟨hinv_f, hmono_f, hcov_f⟩ := foldl_dfBnBStep_spec Feasible partialCost fullCost
        branchOrder hlt pref (fun a inc₁ ha_feas hinc₁ ↦
          ih (t + 1) hlt (by omega) (Fin.snoc pref a) (fun s ↦ Fin.lastCases
            (by simpa [fin_snoc_prefix_eq pref a, Fin.snoc_last] using ha_feas)
            (fun j ↦ by simpa [fin_snoc_subprefix_eq pref a j.isLt.le,
              @Fin.snoc_castSucc t (fun _ ↦ A) a pref j] using hpref_feas j) s) inc₁ hinc₁)
        ((branchOrder ⟨t, hlt⟩ pref).filter fun a ↦ decide (Feasible ⟨t, hlt⟩ pref a))
        (fun a ha ↦ decide_eq_true_eq.mp (List.mem_filter.mp ha).2) inc₀ hinc₀
      refine ⟨hinv_f, hmono_f, fun π hπ hExt ↦ ?_⟩
      have ha_feas : Feasible ⟨t, hlt⟩ pref (π ⟨t, hlt⟩) := by
        simpa [show (fun i : Fin t ↦ π ⟨i.val, lt_trans i.isLt hlt⟩) = pref from
          funext fun i ↦ hExt i] using hπ ⟨t, hlt⟩
      exact hcov_f (π ⟨t, hlt⟩) (List.mem_filter.mpr
        ⟨hOrder ⟨t, hlt⟩ pref _ ha_feas, decide_eq_true ha_feas⟩) π hπ (extendsPrefix_snoc hExt rfl)
    · have hf := Bool.eq_false_of_not_eq_true hbound
      simpa [hf, BnBNodeOK] using
        dfBnB_pruned_ok Feasible partialCost fullCost hMono ht pref inc₀ hinc₀ hf
/-- **Main Depth-First Branch-and-Bound Exactness Theorem (`Appendix A.4`, lines 610–635)**:
if `partialCost` is monotone/admissible (`partialCost ≤ fullCost` along every feasible completion),
`branchOrder` enumerates all feasible next actions, and at least one feasible complete trajectory
exists, then for **any** heuristic ordering `branchOrder`, `dfBnB` outputs `some π*` which is
feasible and globally minimizes `fullCost` over all feasible trajectories. -/
theorem dfBnB_exact_of_monotone_partialCost {T : ℕ}
    (Feasible : (t : Fin T) → (Fin t.val → A) → A → Prop)
    (partialCost : (t : ℕ) → t ≤ T → (Fin t → A) → ℝ) (fullCost : (Fin T → A) → ℝ)
    (branchOrder : (t : Fin T) → (Fin t.val → A) → List A)
    (hMono : IsMonotonePartialCost Feasible partialCost fullCost)
    (hOrder : ∀ (t : Fin T) (pref : Fin t.val → A) (a : A),
      Feasible t pref a → a ∈ branchOrder t pref)
    (hNonempty : ∃ π : Fin T → A, IsFeasibleTrajectory Feasible π) :
    ∃ πStar : Fin T → A,
      dfBnB Feasible partialCost fullCost branchOrder = some πStar ∧
      IsFeasibleTrajectory Feasible πStar ∧
      ∀ π : Fin T → A, IsFeasibleTrajectory Feasible π → fullCost πStar ≤ fullCost π := by
  have hspec := dfBnBStep_spec Feasible partialCost fullCost branchOrder hMono hOrder
    T 0 (Nat.zero_le T) (by simp) Fin.elim0 (fun s ↦ Fin.elim0 s) none (fun _ hp ↦ by cases hp)
  rcases hNonempty with ⟨π₀, hπ₀⟩
  obtain ⟨⟨πStar, cStar⟩, hsome, _⟩ := hspec.2.2 π₀ hπ₀ (fun k ↦ Fin.elim0 k)
  obtain ⟨hfeasStar, hcostStar⟩ := hspec.1 (πStar, cStar) hsome
  refine ⟨πStar, by simp [dfBnB, hsome], hfeasStar, fun π hπ ↦ ?_⟩
  obtain ⟨_, hp₁, hp₁_le⟩ := hspec.2.2 π hπ (fun k ↦ Fin.elim0 k)
  rw [← hcostStar, Option.some.inj (hsome.symm.trans hp₁)]; exact hp₁_le

/-! #### Instantiation on Euclidean TSP (`RoutingEnv.lean`) -/
/-- State reached along TSP prefix `pref : Fin t → Fin n` (`t ≤ n`). -/
def tspPrefixState (n : ℕ) [NeZero n] (t : ℕ) (pref : Fin t → Fin n) : TSPState n :=
  Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspInitState n)
    (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else 0) t
/-- Cumulative Euclidean TSP partial cost over prefix `pref : Fin t → Fin n`. -/
noncomputable def tspPartialCost {n : ℕ} [NeZero n] (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (_ht : t ≤ n) (pref : Fin t → Fin n) : ℝ :=
  ∑ s : Fin t, tspStepCost loc
    (Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspInitState n)
      (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else 0) s.val) (pref s)
/-- Feasibility predicate `tspMask st a = false` at TSP step `t`. -/
def tspStepFeasible (n : ℕ) [NeZero n] : (t : Fin n) → (Fin t.val → Fin n) → Fin n → Prop :=
  fun t pref a ↦ tspMask (tspPrefixState n t.val pref) a = false
private lemma stateRollout_prefix_eq {S B : Type*} (step : ℕ → S → B → S) (s₀ : S)
    {t₁ : ℕ} (u₁ u₂ : ℕ → B) (hagree : ∀ k < t₁, u₁ k = u₂ k) (s : ℕ) (hs : s ≤ t₁) :
    Dynamics.stateRollout step s₀ u₁ s = Dynamics.stateRollout step s₀ u₂ s := by
  induction s with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ s ih =>
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, ih (Nat.le_of_succ_le hs),
      hagree s hs]
private lemma sum_stepCost_prefix_le_total {S B : Type*} (b₀ : B) (step : ℕ → S → B → S)
    (s₀ : S) (cost : S → B → ℝ) (hnn : ∀ st b, 0 ≤ cost st b) {T t : ℕ} (ht : t ≤ T)
    (pref : Fin t → B) (π : Fin T → B) (hExt : ExtendsPrefix ht pref π) :
    (∑ s : Fin t, cost (Dynamics.stateRollout step s₀
      (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else b₀) s.val) (pref s)) ≤
    ∑ s : Fin T, cost (Dynamics.stateRollout step s₀
      (fun k ↦ if hk : k < T then π ⟨k, hk⟩ else b₀) s.val) (π s) := by
  have hsub : (∑ s : Fin t, cost (Dynamics.stateRollout step s₀
      (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else b₀) s.val) (pref s)) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t), cost (Dynamics.stateRollout step s₀
        (fun k ↦ if hk : k < T then π ⟨k, hk⟩ else b₀) s.val) (π s) :=
    Finset.sum_bij (fun s _ ↦ ⟨s.val, lt_of_lt_of_le s.isLt ht⟩)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s hs ↦ ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun s _ ↦ by
        have hst : Dynamics.stateRollout step s₀
            (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else b₀) s.val =
            Dynamics.stateRollout step s₀
              (fun k ↦ if hk : k < T then π ⟨k, hk⟩ else b₀) s.val :=
          stateRollout_prefix_eq step s₀ (t₁ := s.val) _ _ (fun k hk ↦ by
            have hkt : k < t := lt_trans hk s.isLt
            have hkT : k < T := lt_of_lt_of_le hkt ht
            simp only [hkt, hkT, ↓reduceDIte]; exact (hExt ⟨k, hkt⟩).symm) s.val le_rfl
        rw [hst, hExt s])
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hnn _ _
/-- **TSP Partial-Cost Admissibility**: because `tspStepCost ≥ 0` at every step, cumulative
prefix cost never exceeds the complete trajectory cost on any extension `π` of `pref`. -/
theorem tspPartialCost_le_total {n : ℕ} [NeZero n] (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsMonotonePartialCost (tspStepFeasible n) (tspPartialCost loc)
      (fun π ↦ tspPartialCost loc n le_rfl π) := fun _ ht pref π _ hExt ↦
  sum_stepCost_prefix_le_total (0 : Fin n) (fun _ st a ↦ tspNextState st a) (tspInitState n)
    (tspStepCost loc) (tspStepCost_nonneg loc) ht pref π hExt
/-- **Exactness of `dfBnB` on Euclidean TSP**: every policy-guided `branchOrder` covering
unmasked cities causes `dfBnB` to return a feasible TSP trajectory attaining `tspOptLength loc`! -/
theorem dfBnB_tsp_exact {n : ℕ} [NeZero n]
    (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (branchOrder : (t : Fin n) → (Fin t.val → Fin n) → List (Fin n))
    (hOrder : ∀ (t : Fin n) (pref : Fin t.val → Fin n) (a : Fin n),
      tspStepFeasible n t pref a → a ∈ branchOrder t pref) :
    ∃ πStar : Fin n → Fin n,
      dfBnB (tspStepFeasible n) (tspPartialCost loc)
        (fun π ↦ tspPartialCost loc n le_rfl π) branchOrder = some πStar ∧
      IsFeasibleTrajectory (tspStepFeasible n) πStar ∧
      tspPartialCost loc n le_rfl πStar ≤ tspOptLength loc ∧
      ∀ π : Fin n → Fin n, IsFeasibleTrajectory (tspStepFeasible n) π →
        tspPartialCost loc n le_rfl πStar ≤ tspPartialCost loc n le_rfl π := by
  have hFeasPerm : ∀ π : Equiv.Perm (Fin n), IsFeasibleTrajectory (tspStepFeasible n) π :=
    fun π t ↦ by
      rw [tspStepFeasible, tspPrefixState,
        show Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspInitState n)
          (fun k ↦ if hk : k < t.val then π ⟨k, lt_trans hk t.isLt⟩ else 0) t.val =
          tspRolloutState n (fun k ↦ if hk : k < n then π ⟨k, hk⟩ else 0) t.val from by
          rw [tspRolloutState_def]
          exact stateRollout_prefix_eq _ _ _ _
            (fun k hk ↦ by simp [hk, lt_trans hk t.isLt]) _ le_rfl]
      exact tspMask_tspRolloutState_perm_eq_false (π := π)
        (u := fun k ↦ if hk : k < n then π ⟨k, hk⟩ else 0) (fun s ↦ by simp [s.isLt]) t
  obtain ⟨πStar, hdf, hfeas, hmin⟩ := dfBnB_exact_of_monotone_partialCost
    (tspStepFeasible n) (tspPartialCost loc) (fun π ↦ tspPartialCost loc n le_rfl π)
    branchOrder (tspPartialCost_le_total loc) hOrder ⟨(1 : Equiv.Perm (Fin n)), hFeasPerm 1⟩
  obtain ⟨πOpt, hπOpt⟩ := exists_tspTourLength_eq_tspOptLength loc
  have hcostOpt : tspPartialCost loc n le_rfl πOpt = tspOptLength loc := by
    rw [← hπOpt, ← sum_tspStepCost_eq_tspTourLength loc πOpt
      (u := fun k ↦ if hk : k < n then πOpt ⟨k, hk⟩ else 0) (fun s ↦ by simp [s.isLt])]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [tspRolloutState_def]
  exact ⟨πStar, hdf, hfeas, (hmin πOpt (hFeasPerm πOpt)).trans_eq hcostOpt, hmin⟩

/-! #### Instantiation on Admissible Euclidean CVRP (`RoutingEnv.lean`) -/
/-- State reached along CVRP prefix `pref : Fin t → Fin (n + 1)` (`t ≤ 2 * n`). -/
def cvrpPrefixState {n : ℕ} (inst : CVRPInstance n) (t : ℕ) (pref : Fin t → Fin (n + 1)) :
    CVRPState n :=
  Dynamics.stateRollout (fun _ st a ↦ cvrpNextState inst st a) (cvrpInitState inst)
    (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else 0) t
/-- Cumulative Euclidean CVRP partial route cost over prefix `pref : Fin t → Fin (n + 1)`. -/
noncomputable def cvrpPartialCost {n : ℕ} (inst : CVRPInstance n)
    (t : ℕ) (_ht : t ≤ 2 * n) (pref : Fin t → Fin (n + 1)) : ℝ :=
  ∑ s : Fin t, cvrpStepCost inst
    (Dynamics.stateRollout (fun _ st a ↦ cvrpNextState inst st a) (cvrpInitState inst)
      (fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else 0) s.val) (pref s)
/-- Feasibility predicate `cvrpMask st a = false` at CVRP step `t`. -/
def cvrpStepFeasible {n : ℕ} (inst : CVRPInstance n) :
    (t : Fin (2 * n)) → (Fin t.val → Fin (n + 1)) → Fin (n + 1) → Prop :=
  fun t pref a ↦ cvrpMask (cvrpPrefixState inst t.val pref) a = false
/-- **CVRP Partial-Cost Admissibility**: because `cvrpStepCost ≥ 0` at every step, cumulative
CVRP prefix cost never exceeds total route length on any extension `π` of `pref`. -/
theorem cvrpPartialCost_le_total {n : ℕ} (inst : CVRPInstance n) :
    IsMonotonePartialCost (cvrpStepFeasible inst) (cvrpPartialCost inst)
      (fun π ↦ cvrpPartialCost inst (2 * n) le_rfl π) := fun _ ht pref π _ hExt ↦
  sum_stepCost_prefix_le_total (0 : Fin (n + 1)) (fun _ st a ↦ cvrpNextState inst st a)
    (cvrpInitState inst) (cvrpStepCost inst) (cvrpStepCost_nonneg inst) ht pref π hExt
private lemma exists_feasible_cvrp_trajectory {n : ℕ} {inst : CVRPInstance n}
    (hAdm : inst.IsAdmissible) :
    ∃ π : Fin (2 * n) → Fin (n + 1), IsFeasibleTrajectory (cvrpStepFeasible inst) π := by
  have hstep : ∀ (t : ℕ), ∃ u : Fin t → Fin (n + 1),
      (∀ s : Fin t, cvrpMask (cvrpPrefixState inst s.val
        (fun k ↦ u ⟨k.val, lt_trans k.isLt s.isLt⟩)) (u s) = false) ∧
      inst.IsFeasibleState (cvrpPrefixState inst t u) := fun t ↦ by
    induction t with
    | zero => exact ⟨Fin.elim0, fun s ↦ Fin.elim0 s, by
        simpa [cvrpPrefixState, Dynamics.stateRollout_zero] using
          isFeasibleState_cvrpInitState hAdm⟩
    | succ t ih =>
      obtain ⟨u, hu_mask, hu_feas⟩ := ih
      obtain ⟨a, ha_mask⟩ := exists_unmasked_cvrpAction hAdm hu_feas
      refine ⟨Fin.snoc u a, fun s ↦ Fin.lastCases
          (by simpa [fin_snoc_prefix_eq u a, Fin.snoc_last] using ha_mask)
          (fun j ↦ by simpa [fin_snoc_subprefix_eq u a j.isLt.le,
            @Fin.snoc_castSucc t (fun _ ↦ Fin (n + 1)) a u j] using hu_mask j) s, ?_⟩
      have heq_pre : Dynamics.stateRollout (fun _ st b ↦ cvrpNextState inst st b)
          (cvrpInitState inst) (fun k ↦ if hk : k < t + 1 then
            (Fin.snoc u a : Fin (t + 1) → Fin (n + 1)) ⟨k, hk⟩ else 0) t =
          cvrpPrefixState inst t u :=
        stateRollout_prefix_eq _ _ (t₁ := t) _ _ (fun k hk ↦ by
          simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceDIte]
          exact @Fin.snoc_castSucc t (fun _ ↦ Fin (n + 1)) a u ⟨k, hk⟩) t le_rfl
      have hlast : (if hk : t < t + 1 then
          (Fin.snoc u a : Fin (t + 1) → Fin (n + 1)) ⟨t, hk⟩ else 0) = a := by
        simp only [Nat.lt_succ_self t, ↓reduceDIte]
        exact @Fin.snoc_last t (fun _ ↦ Fin (n + 1)) a u
      rw [show cvrpPrefixState inst (t + 1) (Fin.snoc u a) =
          cvrpNextState inst (cvrpPrefixState inst t u) a from by
        dsimp only [cvrpPrefixState]; rw [Dynamics.stateRollout_succ, heq_pre, hlast]; rfl]
      exact isFeasibleState_cvrpNextState hAdm hu_feas ha_mask
  exact let ⟨π, hmask, _⟩ := hstep (2 * n); ⟨π, hmask⟩
/-- **Exactness of `dfBnB` on Admissible Euclidean CVRP**: for every admissible CVRP instance
and any heuristic `branchOrder` listing all unmasked nodes, `dfBnB` returns a feasible `2 * n`-step
CVRP rollout that finishes serving all customers and globally minimizes total Euclidean route
length. -/
theorem dfBnB_cvrp_exact {n : ℕ} {inst : CVRPInstance n} (hAdm : inst.IsAdmissible)
    (branchOrder : (t : Fin (2 * n)) → (Fin t.val → Fin (n + 1)) → List (Fin (n + 1)))
    (hOrder : ∀ (t : Fin (2 * n)) (pref : Fin t.val → Fin (n + 1)) (a : Fin (n + 1)),
      cvrpStepFeasible inst t pref a → a ∈ branchOrder t pref) :
    ∃ πStar : Fin (2 * n) → Fin (n + 1),
      dfBnB (cvrpStepFeasible inst) (cvrpPartialCost inst)
        (fun π ↦ cvrpPartialCost inst (2 * n) le_rfl π) branchOrder = some πStar ∧
      IsFeasibleTrajectory (cvrpStepFeasible inst) πStar ∧
      cvrpAllFinished (cvrpPrefixState inst (2 * n) πStar) = true ∧
      ∀ π : Fin (2 * n) → Fin (n + 1), IsFeasibleTrajectory (cvrpStepFeasible inst) π →
        cvrpPartialCost inst (2 * n) le_rfl πStar ≤
          cvrpPartialCost inst (2 * n) le_rfl π := by
  obtain ⟨πStar, hdf, hfeas, hmin⟩ := dfBnB_exact_of_monotone_partialCost
    (cvrpStepFeasible inst) (cvrpPartialCost inst) (fun π ↦ cvrpPartialCost inst (2 * n) le_rfl π)
    branchOrder (cvrpPartialCost_le_total inst) hOrder (exists_feasible_cvrp_trajectory hAdm)
  let uStar : ℕ → Fin (n + 1) := fun k ↦ if hk : k < 2 * n then πStar ⟨k, hk⟩ else 0
  refine ⟨πStar, hdf, hfeas, cvrpAllFinished_cvrpRolloutState inst (fun t ht _ ↦ ?_) le_rfl, hmin⟩
  rw [show cvrpRolloutState inst uStar t =
      cvrpPrefixState inst t (fun k ↦ πStar ⟨k.val, lt_trans k.isLt ht⟩) from by
    rw [cvrpRolloutState_def, cvrpPrefixState]
    exact stateRollout_prefix_eq _ _ _ _ (fun k hk ↦ by simp [uStar, hk, lt_trans hk ht]) _ le_rfl,
    show (if hk : t < 2 * n then πStar ⟨t, hk⟩ else 0) = πStar ⟨t, ht⟩ from by simp [ht]]
  exact hfeas ⟨t, ht⟩

/-! #### Hypothesis Sharpness Counterexample (`IsMonotonePartialCost` Is Necessary) -/
/-- Two-step (`T = 2`, binary actions `Bool`) partial-cost function violating monotonicity via a
negative second-step edge cost `(-5)` on `[true, true]`. -/
def nonmonotonePartialCost : (t : ℕ) → t ≤ 2 → (Fin t → Bool) → ℝ
  | 0, _, _ => 0
  | 1, _, pref => if pref 0 then 2 else 1
  | 2, _, pref => if pref 0 then (if pref 1 then -3 else 2) else 1
  | _ + 3, ht, _ => False.elim (by omega)
/-- Leaf cost matching `nonmonotonePartialCost` at `t = 2`: `![true, true] ↦ -3` is the unique
global minimum, strictly below `![false, false] ↦ 1`. -/
def nonmonotoneFullCost (π : Fin 2 → Bool) : ℝ := nonmonotonePartialCost 2 le_rfl π
/-- **Hypothesis Sharpness Counterexample**: without partial-cost monotonicity
(`IsMonotonePartialCost`), depth-first branch-and-bound exploring `false` before `true` at step
`0` sets `bound = 1`, then prunes prefix `[true]` (whose partial cost `2 ≥ 1` exceeds the
incumbent) and misses the unique global minimum `![true, true]` of total cost `-3`! -/
theorem exists_dfBnB_suboptimal_of_nonmonotone :
    let Feasible : (t : Fin 2) → (Fin t.val → Bool) → Bool → Prop := fun _ _ _ ↦ True
    let branchOrder : (t : Fin 2) → (Fin t.val → Bool) → List Bool := fun _ _ ↦ [false, true]
    ∃ πSub πBetter : Fin 2 → Bool,
      dfBnB Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder = some πSub ∧
      IsFeasibleTrajectory Feasible πBetter ∧
      nonmonotoneFullCost πBetter < nonmonotoneFullCost πSub := by
  intro Feasible branchOrder; let ff : Fin 2 → Bool := fun _ ↦ false
  have hff_eq : (fun k : Fin 2 ↦ (Fin.snoc (Fin.snoc Fin.elim0 false) false : Fin 2 → Bool)
      ⟨k.val, k.isLt⟩) = ff := funext fun k ↦ by fin_cases k <;> rfl
  have hleaf_ff : dfBnBStep Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder
      (0 + 1 + 1) le_rfl (Fin.snoc (Fin.snoc Fin.elim0 false) false) none = some (ff, 1) := by
    rw [dfBnBStep_eq]; have hfc : nonmonotoneFullCost ff = 1 := by
      simp [nonmonotoneFullCost, nonmonotonePartialCost, ff]
    simp only [show incumbentLt (T := 2) (A := Bool) (nonmonotonePartialCost (0 + 1 + 1) le_rfl
      (Fin.snoc (Fin.snoc Fin.elim0 false) false)) none = true from rfl, ↓reduceIte,
      Nat.lt_irrefl 2, ↓reduceDIte]; rw [hff_eq]; simp [updateIncumbent, incumbentLt, hfc]
  have hleaf_ft : dfBnBStep Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder
      (0 + 1 + 1) le_rfl (Fin.snoc (Fin.snoc Fin.elim0 false) true) (some (ff, 1)) =
      some (ff, 1) := by
    rw [dfBnBStep_eq]; have hpc : nonmonotonePartialCost (0 + 1 + 1) le_rfl
        (Fin.snoc (Fin.snoc Fin.elim0 false) true) = 1 := by simp [nonmonotonePartialCost, Fin.snoc]
    simp [(incumbentLt_eq_false_iff _ _).mpr ⟨(ff, 1), rfl, by linarith⟩]
  have hstep1_f : dfBnBStep Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder (0 + 1)
      (by omega) (Fin.snoc Fin.elim0 false) none = some (ff, 1) := by
    rw [dfBnBStep_eq]; simp only [show incumbentLt (T := 2) (A := Bool) (nonmonotonePartialCost
      (0 + 1) (by omega) (Fin.snoc Fin.elim0 false)) none = true from rfl, ↓reduceIte,
      show (0 + 1 : ℕ) < 2 by omega, ↓reduceDIte, branchOrder, Feasible, decide_true,
      List.filter_cons, List.filter_nil, List.foldl_cons, List.foldl_nil]
    rw [hleaf_ff]; exact hleaf_ft
  have hstep1_t : dfBnBStep Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder (0 + 1)
      (by omega) (Fin.snoc Fin.elim0 true) (some (ff, 1)) = some (ff, 1) := by
    rw [dfBnBStep_eq]; have hpc : nonmonotonePartialCost (0 + 1) (by omega)
        (Fin.snoc Fin.elim0 true) = 2 := by simp [nonmonotonePartialCost, Fin.snoc]
    simp [(incumbentLt_eq_false_iff _ _).mpr ⟨(ff, 1), rfl, by linarith⟩]
  have hstep0 : dfBnBStep Feasible nonmonotonePartialCost nonmonotoneFullCost branchOrder 0
      (Nat.zero_le 2) Fin.elim0 none = some (ff, 1) := by
    rw [dfBnBStep_eq]; simp only [show incumbentLt (T := 2) (A := Bool) (nonmonotonePartialCost 0
      (Nat.zero_le 2) Fin.elim0) none = true from rfl, ↓reduceIte, show (0 : ℕ) < 2 by omega,
      ↓reduceDIte, branchOrder, Feasible, decide_true, List.filter_cons, List.filter_nil,
      List.foldl_cons, List.foldl_nil]; rw [hstep1_f, hstep1_t]
  refine ⟨ff, fun _ ↦ true, by simp [dfBnB, hstep0], fun _ ↦ trivial, ?_⟩
  simp [nonmonotoneFullCost, nonmonotonePartialCost, ff]; norm_num

end DepthFirstBranchAndBound

end Papers.arxiv_2303_13117

