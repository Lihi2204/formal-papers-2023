module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import Papers.arxiv_2306_00196.UniformizedRelaxation

/-!
# Continuous-Time Leader-and-Follower Synchronization and Rate Invariance

This module formalizes the continuous-time coupled arm transition kernel, the continuous-time
leader-and-follower Markov generator and uniformized Markov chain, rate-independent expected
synchronization times (proved invariant across all valid uniformization rates $\gamma \ge 2
g_{\max}$, $\gamma > 0$), the continuous-time generator Poisson equation, geometric block survival
tail bounds (`\eqref{eq:synctime-tail-bd-cont}`), and unconditional finiteness of CT
synchronization times under the unichain MDP condition
(Lemma 5) and under intersecting recurrent classes
(Appendix D) from `arXiv:2306.00196v1`:

1. **Coupled transitions and leader-and-follower generator**: `ctCoupledArmStep`,
   `sum_real_ctCoupledArmStep_eq`, `sum_virtual_ctCoupledArmStep_eq`, `ctSyncSet`, `ctSyncSteps`,
   `ctLeaderFollowerGenerator`, `isMarkovGenerator_ctLeaderFollowerGenerator`,
   `departureRate_ctLeaderFollowerGenerator_le`, `ctLeaderFollowerMatrix`,
   `ctLeaderFollowerMatrix_eq_uniformizedChain`, `ctLeaderFollowerKernel`, `ctMeanSyncStepsAt`, and
   `ctRealMeanSyncStepsAt`.
2. **Rate-independent synchronization time and Poisson equations**: `ctCanonicalSyncRate`,
   `HasCTFiniteSyncTime`, `ctRealMeanSyncTime`, `ctMaxMeanSyncTime`,
   `hasCTFiniteSyncTime_iff_at_rate`, `ctRealMeanSyncTime_eq_at_rate`,
   `ctMaxMeanSyncTime_eq_at_rate`, `add_sum_ctLeaderFollowerGenerator_ctRealMeanSyncTime`, and
   `eq_ctRealMeanSyncTime_of_generator_poisson`.
3. **Geometric survival decay (`\eqref{eq:synctime-tail-bd-cont}`) and unconditional synchronization
   (Lemma 5)**: `markovChainLaw_ctSyncSteps_ge_mul_le_pow`,
   `ctMeanSyncStepsAt_le_mul_inv_one_sub`, `hasCTFiniteSyncTime_of_inter_closedClass`, and
   `hasCTFiniteSyncTime_of_isCTUnichainMDP`.

## Main declarations

* `Papers.arxiv_2306_00196.ctCoupledArmStep`,
  `Papers.arxiv_2306_00196.sum_real_ctCoupledArmStep_eq`,
  `Papers.arxiv_2306_00196.sum_virtual_ctCoupledArmStep_eq`,
  `Papers.arxiv_2306_00196.ctSyncSet`, `Papers.arxiv_2306_00196.ctSyncSteps`
* `Papers.arxiv_2306_00196.ctLeaderFollowerGenerator`,
  `Papers.arxiv_2306_00196.isMarkovGenerator_ctLeaderFollowerGenerator`,
  `Papers.arxiv_2306_00196.departureRate_ctLeaderFollowerGenerator_le`,
  `Papers.arxiv_2306_00196.ctLeaderFollowerMatrix`,
  `Papers.arxiv_2306_00196.ctLeaderFollowerMatrix_eq_uniformizedChain`,
  `Papers.arxiv_2306_00196.ctLeaderFollowerKernel`,
  `Papers.arxiv_2306_00196.ctMeanSyncStepsAt`,
  `Papers.arxiv_2306_00196.ctRealMeanSyncStepsAt`
* `Papers.arxiv_2306_00196.ctCanonicalSyncRate`,
  `Papers.arxiv_2306_00196.HasCTFiniteSyncTime`,
  `Papers.arxiv_2306_00196.ctRealMeanSyncTime`,
  `Papers.arxiv_2306_00196.ctMaxMeanSyncTime`,
  `Papers.arxiv_2306_00196.hasCTFiniteSyncTime_iff_at_rate`,
  `Papers.arxiv_2306_00196.ctRealMeanSyncTime_eq_at_rate`,
  `Papers.arxiv_2306_00196.ctMaxMeanSyncTime_eq_at_rate`,
  `Papers.arxiv_2306_00196.add_sum_ctLeaderFollowerGenerator_ctRealMeanSyncTime`,
  `Papers.arxiv_2306_00196.eq_ctRealMeanSyncTime_of_generator_poisson`
* `Papers.arxiv_2306_00196.markovChainLaw_ctSyncSteps_ge_mul_le_pow`,
  `Papers.arxiv_2306_00196.ctMeanSyncStepsAt_le_mul_inv_one_sub`,
  `Papers.arxiv_2306_00196.hasCTFiniteSyncTime_of_inter_closedClass`,
  `Papers.arxiv_2306_00196.hasCTFiniteSyncTime_of_isCTUnichainMDP`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  `\label{sec:cont-rb}`, `\label{thm:main-alg-cont}`.
* `CT-proof-neurips23f.tex`:
  `\label{lem:follow-and-merge-cont}`, `\eqref{eq:synctime-tail-bd-cont}`.
* `unichain-neurips23f.tex`:
  `\label{sec:relax-unichain}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Coupled Transitions, Leader-and-Follower Generator, and Uniformized Chain -/

section CTCoupledStep
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Single-arm uniformized coupled real-and-virtual transition step at uniformization rate `γ`:
when `(s, a) = (sHat, aHat)`, the real and virtual states transition identically via
`uniformizedKernel G γ s a`; otherwise, at most one of the real state or virtual state transitions
at a decision epoch. -/
noncomputable def ctCoupledArmStep (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) : ℝ :=
  if s = sHat ∧ a = aHat then if s' = sHat' then uniformizedKernel G γ s a s' else 0
  else if s' = s ∧ sHat' = sHat then 1 - (ctExitRate G s a + ctExitRate G sHat aHat) / γ
  else if s' ≠ s ∧ sHat' = sHat then G s a s' / γ
  else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / γ else 0

lemma ctCoupledArmStep_def (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) : ctCoupledArmStep G γ s a sHat aHat =
      fun s' sHat' ↦
        if s = sHat ∧ a = aHat then if s' = sHat' then uniformizedKernel G γ s a s' else 0
        else if s' = s ∧ sHat' = sHat then 1 - (ctExitRate G s a + ctExitRate G sHat aHat) / γ
        else if s' ≠ s ∧ sHat' = sHat then G s a s' / γ
        else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / γ else 0 := rfl

@[simp, grind =]
lemma ctCoupledArmStep_apply (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    ctCoupledArmStep G γ s a sHat aHat s' sHat' =
      if s = sHat ∧ a = aHat then if s' = sHat' then uniformizedKernel G γ s a s' else 0
      else if s' = s ∧ sHat' = sHat then 1 - (ctExitRate G s a + ctExitRate G sHat aHat) / γ
      else if s' ≠ s ∧ sHat' = sHat then G s a s' / γ
      else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / γ else 0 := rfl

/-- `ctCoupledArmStep G γ` is entrywise nonnegative whenever `0 < γ` and `2 * maxExitRate G ≤ γ`.
-/
theorem ctCoupledArmStep_nonneg {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    0 ≤ ctCoupledArmStep G γ s a sHat aHat s' sHat' := by
  have hmax_nn : 0 ≤ maxExitRate G := maxExitRate_nonneg G
  rw [ctCoupledArmStep_apply]; split_ifs with h1 h2 h3 h4 h5
  · exact (hG.isMDPTransitionKernel_uniformizedKernel hγ_pos (by linarith)).nonneg s a s'
  · exact le_rfl
  · have hsum_le : ctExitRate G s a + ctExitRate G sHat aHat ≤ γ := by
      linarith [ctExitRate_le_maxExitRate G s a, ctExitRate_le_maxExitRate G sHat aHat]
    linarith [(div_le_one hγ_pos).mpr hsum_le]
  · exact div_nonneg (hG.nonneg_of_ne s a h4.1) hγ_pos.le
  · exact div_nonneg (hG.nonneg_of_ne sHat aHat h5.2) hγ_pos.le
  · exact le_rfl

/-- Summing `ctCoupledArmStep G γ s a sHat aHat s' sHat'` over the real next state `s'` yields
`uniformizedKernel G γ sHat aHat sHat'`. -/
theorem sum_real_ctCoupledArmStep_eq (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (sHat' : S) :
    ∑ s' : S, ctCoupledArmStep G γ s a sHat aHat s' sHat' =
      uniformizedKernel G γ sHat aHat sHat' := by
  simp_rw [ctCoupledArmStep_apply]
  by_cases hsync : s = sHat ∧ a = aHat
  · rcases hsync with ⟨rfl, rfl⟩; simp
  · simp only [hsync, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    rcases eq_or_ne sHat' sHat with rfl | hv
    · have herase : (∑ x ∈ Finset.univ.erase s,
          if x = s ∧ sHat' = sHat' then 1 - (ctExitRate G s a + ctExitRate G sHat' aHat) / γ
          else if x ≠ s ∧ sHat' = sHat' then G s a x / γ
          else if x = s ∧ sHat' ≠ sHat' then G sHat' aHat sHat' / γ else 0) =
          ctExitRate G s a / γ := by
        rw [ctExitRate_def, Finset.sum_div]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [herase, uniformizedKernel_apply]; simp only [and_self, ↓reduceIte, add_div]; ring
    · have herase : (∑ x ∈ Finset.univ.erase s,
          if x = s ∧ sHat' = sHat then 1 - (ctExitRate G s a + ctExitRate G sHat aHat) / γ
          else if x ≠ s ∧ sHat' = sHat then G s a x / γ
          else if x = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / γ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx, hv]
      rw [herase, add_zero, uniformizedKernel_apply]; simp [hv]

/-- Summing `ctCoupledArmStep G γ s a sHat aHat s' sHat'` over the virtual next state `sHat'`
yields `uniformizedKernel G γ s a s'`. -/
theorem sum_virtual_ctCoupledArmStep_eq (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' : S) :
    ∑ sHat' : S, ctCoupledArmStep G γ s a sHat aHat s' sHat' =
      uniformizedKernel G γ s a s' := by
  simp_rw [ctCoupledArmStep_apply]
  by_cases hsync : s = sHat ∧ a = aHat
  · simp [hsync]
  · simp only [hsync, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sHat)]
    rcases eq_or_ne s' s with rfl | hu
    · have herase : (∑ y ∈ Finset.univ.erase sHat,
          if s' = s' ∧ y = sHat then 1 - (ctExitRate G s' a + ctExitRate G sHat aHat) / γ
          else if s' ≠ s' ∧ y = sHat then G s' a s' / γ
          else if s' = s' ∧ y ≠ sHat then G sHat aHat y / γ else 0) =
          ctExitRate G sHat aHat / γ := by
        rw [ctExitRate_def G sHat aHat, Finset.sum_div]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
      rw [herase, uniformizedKernel_apply]; simp only [and_self, ↓reduceIte, add_div]; ring
    · have herase : (∑ y ∈ Finset.univ.erase sHat,
          if s' = s ∧ y = sHat then 1 - (ctExitRate G s a + ctExitRate G sHat aHat) / γ
          else if s' ≠ s ∧ y = sHat then G s a s' / γ
          else if s' = s ∧ y ≠ sHat then G sHat aHat y / γ else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [Finset.ne_of_mem_erase hy, hu]
      rw [herase, add_zero, uniformizedKernel_apply]; simp [hu]

/-- Total transition mass of `ctCoupledArmStep G γ s a sHat aHat` over `S × S` equals `1`. -/
theorem sum_ctCoupledArmStep_eq_one {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) (γ : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    ∑ s' : S, ∑ sHat' : S, ctCoupledArmStep G γ s a sHat aHat s' sHat' = 1 := by
  simp_rw [sum_virtual_ctCoupledArmStep_eq, hG.uniformizedKernel_eq_ite_add_div,
    Finset.sum_add_distrib, ← Finset.sum_div, hG.sum_eq_zero s a, zero_div, add_zero]; simp
end CTCoupledStep

section CTSyncSetDefs
/-- State-synchronized diagonal target set $\{(s, \widehat{s}) \in \mathbb{S} \times \mathbb{S} :
s = \widehat{s}\}$ for the continuous-time leader-and-follower system. -/
def ctSyncSet (S : Type*) : Set (S × S) := {p | p.1 = p.2}

lemma ctSyncSet_def (S : Type*) : ctSyncSet S = {p : S × S | p.1 = p.2} := rfl

@[simp, grind =]
lemma mem_ctSyncSet_iff {S : Type*} (p : S × S) : p ∈ ctSyncSet S ↔ p.1 = p.2 := Iff.rfl

/-- Pathwise step-count synchronization stopping time of a uniformized continuous-time
leader-and-follower trajectory `ω : ℕ → S × S`. -/
noncomputable def ctSyncSteps (S : Type*) (ω : ℕ → S × S) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n w ↦ w n) (ctSyncSet S) 0 ω

lemma ctSyncSteps_def (S : Type*) :
    ctSyncSteps S = MeasureTheory.hittingAfter (fun n (w : ℕ → S × S) ↦ w n) (ctSyncSet S) 0 := rfl

@[simp, grind =]
lemma ctSyncSteps_apply {S : Type*} (ω : ℕ → S × S) :
    ctSyncSteps S ω = MeasureTheory.hittingAfter (fun n w ↦ w n) (ctSyncSet S) 0 ω := rfl

/-- `ctSyncSteps S` is a stopping time with respect to the coordinate filtration `Filtration.piLE`.
-/
theorem isStoppingTime_ctSyncSteps {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) (ctSyncSteps S) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S))
end CTSyncSetDefs

section CTLeaderFollowerGeneratorAndMatrix
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time Markov generator matrix of the leader-and-follower system on `S × S`: on the
diagonal `p.1 = p.2`, both arms evolve together under `ctPolicyGenerator G π`; off the diagonal
`p.1 ≠ p.2`, the leader samples `aHat ~ π(p.2, ·)`, the follower applies the same action `aHat`,
and the two arms transition independently without simultaneous jumps. -/
def ctLeaderFollowerGenerator (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    Matrix (S × S) (S × S) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = p.2 then
      if q.1 = q.2 then ∑ aHat : Fin 2, π p.2 aHat * G p.1 aHat q.1 else 0
    else
      ∑ aHat : Fin 2, π p.2 aHat *
        ((if q.2 = p.2 then G p.1 aHat q.1 else 0) +
          (if q.1 = p.1 then G p.2 aHat q.2 else 0))

omit [Fintype S] in
lemma ctLeaderFollowerGenerator_def (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    ctLeaderFollowerGenerator G π =
      Matrix.of fun p q ↦
        if p.1 = p.2 then
          if q.1 = q.2 then ∑ aHat : Fin 2, π p.2 aHat * G p.1 aHat q.1 else 0
        else
          ∑ aHat : Fin 2, π p.2 aHat *
            ((if q.2 = p.2 then G p.1 aHat q.1 else 0) +
              (if q.1 = p.1 then G p.2 aHat q.2 else 0)) := rfl

omit [Fintype S] in
@[simp, grind =]
lemma ctLeaderFollowerGenerator_apply (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (p q : S × S) : ctLeaderFollowerGenerator G π p q =
      if p.1 = p.2 then
        if q.1 = q.2 then ∑ aHat : Fin 2, π p.2 aHat * G p.1 aHat q.1 else 0
      else
        ∑ aHat : Fin 2, π p.2 aHat *
          ((if q.2 = p.2 then G p.1 aHat q.1 else 0) +
            (if q.1 = p.1 then G p.2 aHat q.2 else 0)) := rfl

/-- `ctLeaderFollowerGenerator G π` is a Markov generator whenever `hG : IsCTMDPRateKernel G` and
`hπ : IsStochasticMatrix π`. -/
theorem isMarkovGenerator_ctLeaderFollowerGenerator {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    (ctLeaderFollowerGenerator G π).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · rw [ctLeaderFollowerGenerator_apply]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte]
      by_cases hq : q.1 = q.2
      · simp only [hq, ↓reduceIte]
        refine Finset.sum_nonneg fun aHat _ ↦ mul_nonneg (hπ.nonneg p.2 aHat) ?_
        exact hG.nonneg_of_ne p.2 aHat fun h2 ↦
          hpq (Prod.ext (hp.trans (h2.symm.trans hq.symm)) h2.symm)
      · simp only [hq, ↓reduceIte, le_rfl]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_nonneg fun aHat _ ↦ mul_nonneg (hπ.nonneg p.2 aHat) (add_nonneg ?_ ?_)
      · split_ifs with h2
        · exact hG.nonneg_of_ne p.1 aHat fun h1 ↦ hpq (Prod.ext h1.symm h2.symm)
        · exact le_rfl
      · split_ifs with h1
        · exact hG.nonneg_of_ne p.2 aHat fun h2 ↦ hpq (Prod.ext h1.symm h2.symm)
        · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [ctLeaderFollowerGenerator_apply]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hG.sum_eq_zero, mul_zero, Finset.sum_const_zero]
    · simp only [hp, ↓reduceIte]
      have hswap : ∑ u : S, ∑ v : S, ∑ aHat : Fin 2, π p.2 aHat *
            ((if v = p.2 then G p.1 aHat u else 0) + (if u = p.1 then G p.2 aHat v else 0)) =
          ∑ aHat : Fin 2, π p.2 aHat * ∑ u : S, ∑ v : S,
            ((if v = p.2 then G p.1 aHat u else 0) + (if u = p.1 then G p.2 aHat v else 0)) := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hswap]
      refine Finset.sum_eq_zero fun aHat _ ↦ ?_
      have hinner : (∑ u : S, ∑ v : S,
          ((if v = p.2 then G p.1 aHat u else 0) + (if u = p.1 then G p.2 aHat v else 0))) = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hG.sum_eq_zero p.1 aHat, hG.sum_eq_zero p.2 aHat, add_zero]
      rw [hinner, mul_zero]

/-- At every state pair `p : S × S`, the departure rate of `ctLeaderFollowerGenerator G π` is at
most `2 * maxExitRate G`. -/
theorem departureRate_ctLeaderFollowerGenerator_le {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (p : S × S) :
    Matrix.departureRate (ctLeaderFollowerGenerator G π) p ≤ 2 * maxExitRate G := by
  rw [(isMarkovGenerator_ctLeaderFollowerGenerator hG hπ).departureRate_eq_neg_diag p,
    ctLeaderFollowerGenerator_apply]
  by_cases hp : p.1 = p.2
  · simp only [hp, ↓reduceIte, hG.diag_eq_neg_ctExitRate, mul_neg, Finset.sum_neg_distrib, neg_neg]
    calc ∑ aHat : Fin 2, π p.2 aHat * ctExitRate G p.2 aHat
        ≤ ∑ aHat : Fin 2, π p.2 aHat * maxExitRate G :=
          Finset.sum_le_sum fun aHat _ ↦
            mul_le_mul_of_nonneg_left (ctExitRate_le_maxExitRate G p.2 aHat) (hπ.nonneg p.2 aHat)
      _ = (∑ aHat : Fin 2, π p.2 aHat) * maxExitRate G := (Finset.sum_mul _ _ _).symm
      _ = maxExitRate G := by rw [hπ.row_sum p.2, one_mul]
      _ ≤ 2 * maxExitRate G := by linarith [maxExitRate_nonneg G]
  · simp only [hp, ↓reduceIte, hG.diag_eq_neg_ctExitRate]
    have hneg : -(∑ aHat : Fin 2, π p.2 aHat * (-ctExitRate G p.1 aHat + -ctExitRate G p.2 aHat)) =
        ∑ aHat : Fin 2, π p.2 aHat * (ctExitRate G p.1 aHat + ctExitRate G p.2 aHat) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun aHat _ ↦ by ring
    rw [hneg]
    calc ∑ aHat : Fin 2, π p.2 aHat * (ctExitRate G p.1 aHat + ctExitRate G p.2 aHat)
        ≤ ∑ aHat : Fin 2, π p.2 aHat * (2 * maxExitRate G) :=
          Finset.sum_le_sum fun aHat _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [ctExitRate_le_maxExitRate G p.1 aHat,
              ctExitRate_le_maxExitRate G p.2 aHat]) (hπ.nonneg p.2 aHat)
      _ = (∑ aHat : Fin 2, π p.2 aHat) * (2 * maxExitRate G) := (Finset.sum_mul _ _ _).symm
      _ = 2 * maxExitRate G := by rw [hπ.row_sum p.2, one_mul]

/-- Uniformized transition matrix of the continuous-time leader-and-follower system on `S × S` at
uniformization rate `γ`. -/
noncomputable def ctLeaderFollowerMatrix (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ : ℝ) : Matrix (S × S) (S × S) ℝ :=
  Matrix.of fun p q ↦ ∑ aHat : Fin 2, π p.2 aHat * ctCoupledArmStep G γ p.1 aHat p.2 aHat q.1 q.2

lemma ctLeaderFollowerMatrix_def (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (γ : ℝ) :
    ctLeaderFollowerMatrix G π γ = Matrix.of fun p q ↦
      ∑ aHat : Fin 2, π p.2 aHat * ctCoupledArmStep G γ p.1 aHat p.2 aHat q.1 q.2 := rfl

@[simp, grind =]
lemma ctLeaderFollowerMatrix_apply (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (γ : ℝ)
    (p q : S × S) : ctLeaderFollowerMatrix G π γ p q =
      ∑ aHat : Fin 2, π p.2 aHat * ctCoupledArmStep G γ p.1 aHat p.2 aHat q.1 q.2 := rfl

/-- Exact uniformization bridge: for any `hG : IsCTMDPRateKernel G`, `hπ : IsStochasticMatrix π`,
and rate `γ : ℝ` (in particular any `γ ≠ 0`), `ctLeaderFollowerMatrix G π γ` equals
`Matrix.uniformizedChain (ctLeaderFollowerGenerator G π) γ`. -/
theorem ctLeaderFollowerMatrix_eq_uniformizedChain {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (γ : ℝ) :
    ctLeaderFollowerMatrix G π γ = Matrix.uniformizedChain (ctLeaderFollowerGenerator G π) γ := by
  ext ⟨s, sHat⟩ ⟨s', sHat'⟩
  rw [ctLeaderFollowerMatrix_apply, Matrix.uniformizedChain_apply, ctLeaderFollowerGenerator_apply,
    Matrix.one_apply]
  by_cases hp : s = sHat
  · subst hp
    by_cases hq : s' = sHat'
    · subst hq
      simp only [ctCoupledArmStep_apply, and_self, ↓reduceIte, hG.uniformizedKernel_eq_ite_add_div,
        mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.row_sum s, one_mul, div_eq_inv_mul]
      rw [Finset.mul_sum]
      rcases eq_or_ne s s' with rfl | hne
      · simp only [↓reduceIte]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [hne, Ne.symm hne, Prod.mk.injEq, and_self, ↓reduceIte]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hpq : (s, s) ≠ (s', sHat') := fun h ↦ hq ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      simp [ctCoupledArmStep_apply, hq, hpq]
  · simp only [ctCoupledArmStep_apply, hp, false_and, ↓reduceIte]
    by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat
    · have hpq : (s, sHat) = (s', sHat') := Prod.ext h1.symm h2.symm
      simp only [h1, h2, and_self, ↓reduceIte, hpq, hG.diag_eq_neg_ctExitRate, mul_sub,
        Finset.sum_sub_distrib, mul_one, hπ.row_sum sHat, div_eq_inv_mul]
      rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun aHat _ ↦ ?_
      ring
    · simp only [h1, h2, and_false, ↓reduceIte, zero_add, div_eq_inv_mul, Finset.mul_sum]
      rw [ite_eq_right (fun h ↦ h2 (Prod.mk.inj h).2.symm), zero_add]
      refine Finset.sum_congr rfl fun aHat _ ↦ ?_
      simp [h2]; ring
    · simp only [h1, h2, false_and, ↓reduceIte, div_eq_inv_mul, Finset.mul_sum]
      rw [ite_eq_right (fun h ↦ h1 (Prod.mk.inj h).1.symm), zero_add]
      refine Finset.sum_congr rfl fun aHat _ ↦ ?_
      simp [h1]; ring
    · have hpq : (s, sHat) ≠ (s', sHat') := fun h ↦ h1 (Prod.mk.inj h).1.symm
      simp [h1, h2, hpq]

/-- `ctLeaderFollowerMatrix G π γ` is row-stochastic whenever `hG : IsCTMDPRateKernel G`,
`hπ : IsStochasticMatrix π`, `0 < γ`, and `2 * maxExitRate G ≤ γ`. -/
theorem isStochasticMatrix_ctLeaderFollowerMatrix {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) :
    IsStochasticMatrix (ctLeaderFollowerMatrix G π γ) := by
  rw [ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ γ]
  exact Matrix.isStochasticMatrix_uniformizedChain
    (isMarkovGenerator_ctLeaderFollowerGenerator hG hπ) hγ_pos
    fun p ↦ (departureRate_ctLeaderFollowerGenerator_le hG hπ p).trans hγ

/-- Once the leader-and-follower chain enters `ctSyncSet S`, the probability of transitioning
outside `ctSyncSet S` is zero. -/
theorem ctLeaderFollowerMatrix_eq_zero_of_mem_ctSyncSet_of_notMem
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (γ : ℝ) {p q : S × S}
    (hp : p ∈ ctSyncSet S) (hq : q ∉ ctSyncSet S) : ctLeaderFollowerMatrix G π γ p q = 0 := by
  rw [mem_ctSyncSet_iff] at hp hq; rw [ctLeaderFollowerMatrix_apply]
  exact Finset.sum_eq_zero fun aHat _ ↦ by simp [ctCoupledArmStep_apply, hp, hq]

/-- For `s ≠ sHat` and `sHat' ≠ sHat`, the probability that the leader transitions from `sHat` to
`sHat'` while the follower remains at `s` equals
`mdpPolicyTransitionMatrix (uniformizedKernel G γ) π sHat sHat'`. -/
theorem ctLeaderFollowerMatrix_leader_step (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ : ℝ) {s sHat sHat' : S} (hne : s ≠ sHat) (hstep : sHat' ≠ sHat) :
    ctLeaderFollowerMatrix G π γ (s, sHat) (s, sHat') =
      mdpPolicyTransitionMatrix (uniformizedKernel G γ) π sHat sHat' := by
  rw [ctLeaderFollowerMatrix_apply, mdpPolicyTransitionMatrix_apply]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [ctCoupledArmStep_apply, uniformizedKernel_apply]; simp [hne, hstep, mul_comm]

/-- For `s ≠ sHat` and `s' ≠ s`, the probability that the follower transitions from `s` to `s'`
while the leader remains at `sHat` is at least `π sHat a₀` times the action-`a₀` uniformized
transition probability from `s` to `s'`. -/
theorem ctLeaderFollowerMatrix_follower_step_ge {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) {s sHat s' : S} (hne : s ≠ sHat) (hstep : s' ≠ s) (a₀ : Fin 2) :
    π sHat a₀ *
        mdpPolicyTransitionMatrix (uniformizedKernel G γ)
          (deterministicPolicyMatrix fun _ ↦ a₀) s s' ≤
      ctLeaderFollowerMatrix G π γ (s, sHat) (s', sHat) := by
  rw [ctLeaderFollowerMatrix_apply, mdpPolicyTransitionMatrix_apply]
  have hdet : ∑ a : Fin 2,
      uniformizedKernel G γ s a s' * deterministicPolicyMatrix (fun _ : S ↦ a₀) s a =
      G s a₀ s' / γ := by
    rw [Finset.sum_eq_single a₀]
    · simp [uniformizedKernel_apply, hstep]
    · intro b _ hb; simp [deterministicPolicyMatrix_apply, hb.symm]
    · intro ha₀; exact (ha₀ (Finset.mem_univ a₀)).elim
  rw [hdet]
  have hterm (a : Fin 2) : ctCoupledArmStep G γ s a sHat a s' sHat = G s a s' / γ := by
    rw [ctCoupledArmStep_apply]; simp [hne, hstep]
  simp_rw [hterm]
  exact Finset.single_le_sum
    (fun a _ ↦ mul_nonneg (hπ.nonneg sHat a) (div_nonneg (hG.nonneg_of_ne s a hstep) hγ_pos.le))
    (Finset.mem_univ a₀)
end CTLeaderFollowerGeneratorAndMatrix

section CTLeaderFollowerKernelAndStepsAt
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Markov kernel on `S × S` induced by `ctLeaderFollowerMatrix G π γ` at valid rate `γ`. -/
noncomputable def ctLeaderFollowerKernel {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) : Kernel (S × S) (S × S) :=
  Matrix.rowStochastic.toKernel
    (isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ).toRowStochastic

lemma ctLeaderFollowerKernel_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) : ctLeaderFollowerKernel hG hπ hγ_pos hγ =
      Matrix.rowStochastic.toKernel
        (isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ).toRowStochastic := rfl

/-- `ctLeaderFollowerKernel hG hπ hγ_pos hγ` is a Markov kernel. -/
instance isMarkovKernel_ctLeaderFollowerKernel {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) :
    IsMarkovKernel (ctLeaderFollowerKernel hG hπ hγ_pos hγ) := by
  rw [ctLeaderFollowerKernel_def]; infer_instance

/-- Singleton transition mass of `ctLeaderFollowerKernel` equals
`ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q)`. -/
@[simp, grind =]
theorem ctLeaderFollowerKernel_apply_singleton {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p q : S × S) :
    ctLeaderFollowerKernel hG hπ hγ_pos hγ p {q} =
      ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q) := by
  rw [ctLeaderFollowerKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]; rfl

/-- `ctSyncSet S` is an absorbing closed set under `ctLeaderFollowerKernel`. -/
theorem isClosedSet_ctSyncSet_ctLeaderFollowerKernel {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) :
    (ctLeaderFollowerKernel hG hπ hγ_pos hγ).IsClosedSet (ctSyncSet S) := by
  rw [Kernel.isClosedSet_def]; intro p hp
  rw [measure_null_iff_singleton (Set.to_countable (ctSyncSet S)ᶜ)]; intro q hq
  rw [ctLeaderFollowerKernel_apply_singleton,
    ctLeaderFollowerMatrix_eq_zero_of_mem_ctSyncSet_of_notMem G π γ hp hq, ENNReal.ofReal_zero]

/-- Expected number of uniformized decision steps until synchronization at clock rate `γ`, valued in
`ℝ≥0∞`. -/
noncomputable def ctMeanSyncStepsAt {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) : ℝ≥0∞ :=
  (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime (ctSyncSet S) p

lemma ctMeanSyncStepsAt_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) : ctMeanSyncStepsAt hG hπ hγ_pos hγ =
      (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime (ctSyncSet S) := rfl

@[simp, grind =]
lemma ctMeanSyncStepsAt_apply {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) : ctMeanSyncStepsAt hG hπ hγ_pos hγ p =
      (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime (ctSyncSet S) p := rfl

/-- Real-valued expected number of uniformized decision steps until synchronization at rate `γ`. -/
noncomputable def ctRealMeanSyncStepsAt {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) : ℝ :=
  (ctMeanSyncStepsAt hG hπ hγ_pos hγ p).toReal

lemma ctRealMeanSyncStepsAt_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) : ctRealMeanSyncStepsAt hG hπ hγ_pos hγ =
      fun p ↦ (ctMeanSyncStepsAt hG hπ hγ_pos hγ p).toReal := rfl

@[simp, grind =]
lemma ctRealMeanSyncStepsAt_apply {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) :
    ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p = (ctMeanSyncStepsAt hG hπ hγ_pos hγ p).toReal := rfl

/-- `ctRealMeanSyncStepsAt` is always nonnegative. -/
theorem ctRealMeanSyncStepsAt_nonneg {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) :
    0 ≤ ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p := ENNReal.toReal_nonneg

/-- Starting inside `ctSyncSet S`, `ctMeanSyncStepsAt` vanishes. -/
theorem ctMeanSyncStepsAt_eq_zero_of_mem {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) {p : S × S} (hp : p ∈ ctSyncSet S) :
    ctMeanSyncStepsAt hG hπ hγ_pos hγ p = 0 :=
  (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime_eq_zero_of_mem
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hp

/-- Starting inside `ctSyncSet S`, `ctRealMeanSyncStepsAt` vanishes. -/
theorem ctRealMeanSyncStepsAt_eq_zero_of_mem {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (hγ_pos : 0 < γ)
    (hγ : 2 * maxExitRate G ≤ γ) {p : S × S} (hp : p ∈ ctSyncSet S) :
    ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p = 0 := by
  rw [ctRealMeanSyncStepsAt_apply, ctMeanSyncStepsAt_eq_zero_of_mem hG hπ hγ_pos hγ hp,
    ENNReal.toReal_zero]

private lemma lintegral_ctLeaderFollowerKernel_eq_sum {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) (g : S × S → ℝ≥0∞) (p : S × S) :
    ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ_pos hγ p) =
      ∑ q : S × S, ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q) * g q := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [ctLeaderFollowerKernel_apply_singleton, mul_comm]

/-- First-step Poisson equation for `ctMeanSyncStepsAt` outside `ctSyncSet S`. -/
theorem ctMeanSyncStepsAt_eq_one_add_sum_of_notMem {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) {p : S × S} (hp : p ∉ ctSyncSet S) :
    ctMeanSyncStepsAt hG hπ hγ_pos hγ p =
      1 + ∑ q : S × S,
        ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q) *
          ctMeanSyncStepsAt hG hπ hγ_pos hγ q := by
  rw [ctMeanSyncStepsAt_apply,
    (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime_eq_one_add_lintegral
      (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hp,
    lintegral_ctLeaderFollowerKernel_eq_sum, ctMeanSyncStepsAt_def]

/-- Real-valued first-step Poisson equation for `ctRealMeanSyncStepsAt` outside `ctSyncSet S` when
all expected step counts at rate `γ` are finite. -/
theorem ctRealMeanSyncStepsAt_eq_one_add_sum_of_notMem {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ)
    (hfin : ∀ q : S × S, ctMeanSyncStepsAt hG hπ hγ_pos hγ q < ⊤)
    {p : S × S} (hp : p ∉ ctSyncSet S) :
    ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p =
      1 + ∑ q : S × S,
        ctLeaderFollowerMatrix G π γ p q * ctRealMeanSyncStepsAt hG hπ hγ_pos hγ q := by
  have hterm_ne_top (q : S × S) :
      ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q) *
        ctMeanSyncStepsAt hG hπ hγ_pos hγ q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin q).ne
  have hsum_ne_top :
      (∑ q : S × S, ENNReal.ofReal (ctLeaderFollowerMatrix G π γ p q) *
        ctMeanSyncStepsAt hG hπ hγ_pos hγ q) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun q _ ↦ (hterm_ne_top q).lt_top).ne
  rw [ctRealMeanSyncStepsAt_apply, ctMeanSyncStepsAt_eq_one_add_sum_of_notMem hG hπ hγ_pos hγ hp,
    ENNReal.toReal_add ENNReal.one_ne_top hsum_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum fun q _ ↦ hterm_ne_top q]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ).nonneg p q),
    ctRealMeanSyncStepsAt_apply]
end CTLeaderFollowerKernelAndStepsAt

/-! ### Part 2: Rate-Independent Synchronization Time and Uniformization-Rate Invariance -/

section CanonicalSyncRate
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical strictly dominating synchronization uniformization rate $2 g_{\max} + 1$. -/
noncomputable def ctCanonicalSyncRate (G : S → Fin 2 → S → ℝ) : ℝ := 2 * maxExitRate G + 1

lemma ctCanonicalSyncRate_def (G : S → Fin 2 → S → ℝ) :
    ctCanonicalSyncRate G = 2 * maxExitRate G + 1 := rfl

/-- `ctCanonicalSyncRate G` is strictly positive. -/
theorem ctCanonicalSyncRate_pos (G : S → Fin 2 → S → ℝ) : 0 < ctCanonicalSyncRate G := by
  linarith [ctCanonicalSyncRate_def G, maxExitRate_nonneg G]

/-- `ctCanonicalSyncRate G` is nonzero. -/
theorem ctCanonicalSyncRate_ne_zero (G : S → Fin 2 → S → ℝ) : ctCanonicalSyncRate G ≠ 0 :=
  (ctCanonicalSyncRate_pos G).ne'

/-- `2 * maxExitRate G` is strictly less than `ctCanonicalSyncRate G`. -/
theorem two_mul_maxExitRate_lt_ctCanonicalSyncRate (G : S → Fin 2 → S → ℝ) :
    2 * maxExitRate G < ctCanonicalSyncRate G := by
  linarith [ctCanonicalSyncRate_def G]

/-- `2 * maxExitRate G` is at most `ctCanonicalSyncRate G`. -/
theorem two_mul_maxExitRate_le_ctCanonicalSyncRate (G : S → Fin 2 → S → ℝ) :
    2 * maxExitRate G ≤ ctCanonicalSyncRate G :=
  (two_mul_maxExitRate_lt_ctCanonicalSyncRate G).le
end CanonicalSyncRate

section RateIndependentSyncTimeAndInvariance
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Rate-independent continuous-time finite synchronization time property for a single-armed policy
`π` under rate kernel `G`. -/
def HasCTFiniteSyncTime {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) : Prop :=
  ∀ p : S × S,
    ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
      (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p < ⊤

lemma hasCTFiniteSyncTime_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) :
    HasCTFiniteSyncTime hG hπ =
      (∀ p : S × S,
        ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
          (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p < ⊤) := rfl

@[simp, grind =]
lemma hasCTFiniteSyncTime_iff {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) :
    HasCTFiniteSyncTime hG hπ ↔
      ∀ p : S × S,
        ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
          (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p < ⊤ := Iff.rfl

/-- Rate-independent continuous-time expected synchronization time
$\mathbb{E}[\tau^{\mathrm{sync}}(s, \widehat{s})]$ from state pair `p : S × S`. -/
noncomputable def ctRealMeanSyncTime {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (p : S × S) : ℝ :=
  ctRealMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
    (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p / ctCanonicalSyncRate G

lemma ctRealMeanSyncTime_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) :
    ctRealMeanSyncTime hG hπ = fun p ↦
      ctRealMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
        (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p / ctCanonicalSyncRate G := rfl

@[simp, grind =]
lemma ctRealMeanSyncTime_apply {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (p : S × S) :
    ctRealMeanSyncTime hG hπ p =
      ctRealMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
        (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p / ctCanonicalSyncRate G := rfl

/-- `ctRealMeanSyncTime hG hπ p` is always nonnegative. -/
theorem ctRealMeanSyncTime_nonneg {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) (p : S × S) :
    0 ≤ ctRealMeanSyncTime hG hπ p :=
  div_nonneg (ctRealMeanSyncStepsAt_nonneg _ _ _ _ p) (ctCanonicalSyncRate_pos G).le

/-- Starting inside `ctSyncSet S`, `ctRealMeanSyncTime hG hπ p = 0`. -/
theorem ctRealMeanSyncTime_eq_zero_of_mem {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) {p : S × S} (hp : p ∈ ctSyncSet S) :
    ctRealMeanSyncTime hG hπ p = 0 := by
  rw [ctRealMeanSyncTime_apply, ctRealMeanSyncStepsAt_eq_zero_of_mem _ _ _ _ hp, zero_div]

/-- Rate-independent worst-case continuous-time expected synchronization time
$\overline{\tau}^{\mathrm{sync}}_{\max} = \max_{s, \widehat{s} \in \mathbb{S}}
\mathbb{E}[\tau^{\mathrm{sync}}(s, \widehat{s})]$. -/
noncomputable def ctMaxMeanSyncTime {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) : ℝ :=
  (⨆ p : S × S, ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
    (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p).toReal / ctCanonicalSyncRate G

lemma ctMaxMeanSyncTime_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) :
    ctMaxMeanSyncTime hG hπ =
      (⨆ p : S × S, ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
        (two_mul_maxExitRate_le_ctCanonicalSyncRate G) p).toReal / ctCanonicalSyncRate G := rfl

/-- `ctMaxMeanSyncTime hG hπ` is always nonnegative. -/
theorem ctMaxMeanSyncTime_nonneg {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π) : 0 ≤ ctMaxMeanSyncTime hG hπ :=
  div_nonneg ENNReal.toReal_nonneg (ctCanonicalSyncRate_pos G).le

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctLeaderFollowerMatrix_convex_comb_of_le {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) (p q : S × S) :
    ctLeaderFollowerMatrix G π γ₂ p q =
      (1 - γ₁ / γ₂) * (if p = q then 1 else 0) +
        (γ₁ / γ₂) * ctLeaderFollowerMatrix G π γ₁ p q := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hle
  rw [ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ γ₁,
    ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ γ₂,
    Matrix.uniformizedChain_apply, Matrix.uniformizedChain_apply, Matrix.one_apply]
  have hmul : (γ₁ / γ₂) * γ₁⁻¹ = γ₂⁻¹ := by field_simp [hγ₁.ne', hγ₂.ne']
  rcases eq_or_ne p q with rfl | hpq
  · simp only [↓reduceIte]; rw [mul_add, mul_one, ← mul_assoc, hmul]; ring
  · simp only [hpq, ↓reduceIte, mul_zero, zero_add, ← mul_assoc, hmul]

private lemma lintegral_ctLeaderFollowerKernel_of_le {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ₁ γ₂ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁ : 2 * maxExitRate G ≤ γ₁) (hle : γ₁ ≤ γ₂)
    (g : S × S → ℝ≥0∞) (p : S × S) :
    ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ (hγ₁_pos.trans_le hle) (hγ₁.trans hle) p) =
      (1 - ENNReal.ofReal (γ₁ / γ₂)) * g p +
        ENNReal.ofReal (γ₁ / γ₂) * ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ p) := by
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans_le hle
  have hc_pos : 0 < γ₁ / γ₂ := div_pos hγ₁_pos hγ₂_pos
  have hc_le : γ₁ / γ₂ ≤ 1 := (div_le_one hγ₂_pos).mpr hle
  have h1c_nn : 0 ≤ 1 - γ₁ / γ₂ := sub_nonneg.mpr hc_le
  rw [lintegral_ctLeaderFollowerKernel_eq_sum, lintegral_ctLeaderFollowerKernel_eq_sum]
  have hterm (q : S × S) :
      ENNReal.ofReal (ctLeaderFollowerMatrix G π γ₂ p q) * g q =
        (1 - ENNReal.ofReal (γ₁ / γ₂)) * (if p = q then g q else 0) +
          ENNReal.ofReal (γ₁ / γ₂) *
            (ENNReal.ofReal (ctLeaderFollowerMatrix G π γ₁ p q) * g q) := by
    have hP₁_nn := (isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ₁_pos hγ₁).nonneg p q
    have hite_nn : 0 ≤ (if p = q then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rw [ctLeaderFollowerMatrix_convex_comb_of_le hG hπ hγ₁_pos hle,
      ENNReal.ofReal_add (mul_nonneg h1c_nn hite_nn) (mul_nonneg hc_pos.le hP₁_nn),
      ENNReal.ofReal_mul h1c_nn, ENNReal.ofReal_mul hc_pos.le,
      ENNReal.ofReal_sub 1 hc_pos.le, ENNReal.ofReal_one, add_mul]
    rcases eq_or_ne p q with rfl | hpq
    · simp [mul_assoc]
    · simp [hpq, mul_assoc]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma ctMeanSyncStepsAt_le_inv_mul_of_le {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ₁ γ₂ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁ : 2 * maxExitRate G ≤ γ₁) (hle : γ₁ ≤ γ₂)
    (p : S × S) :
    ctMeanSyncStepsAt hG hπ (hγ₁_pos.trans_le hle) (hγ₁.trans hle) p ≤
      (ENNReal.ofReal (γ₁ / γ₂))⁻¹ * ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ p := by
  set α : ℝ≥0∞ := ENNReal.ofReal (γ₁ / γ₂)
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans_le hle
  have hα0 : α ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hγ₁_pos hγ₂_pos)).ne'
  have hαtop : α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hαle : α ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one hγ₂_pos).mpr hle)
  let g : S × S → ℝ≥0∞ := fun q ↦ α⁻¹ * ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ q
  refine (ctLeaderFollowerKernel hG hπ hγ₂_pos
      (hγ₁.trans hle)).meanSetHittingTime_le_of_superharmonic
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) (measurable_of_countable g)
    (fun x hx ↦ ?_) p
  rw [lintegral_ctLeaderFollowerKernel_of_le hG hπ hγ₁_pos hγ₁ hle g x]
  have hlint : ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) =
      α⁻¹ * ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ q
        ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) :=
    lintegral_const_mul α⁻¹ (measurable_of_countable _)
  have hstep₁ : ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ x =
      1 + ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ q
        ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) :=
    (ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁).meanSetHittingTime_eq_one_add_lintegral
      (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hx
  have hcancel : ∀ z : ℝ≥0∞, α * (α⁻¹ * z) = z := fun z ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hα0 hαtop, one_mul]
  refine le_of_le_of_eq le_rfl ?_
  calc 1 + ((1 - α) * g x +
        α * ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x))
      = 1 + ((1 - α) * g x +
          ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ q
            ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x)) := by rw [hlint, hcancel]
    _ = (1 - α) * g x + (1 + ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ q
          ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x)) := by ac_rfl
    _ = (1 - α) * g x + ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ x := by rw [← hstep₁]
    _ = (1 - α) * g x + α * g x := by dsimp only [g]; rw [hcancel]
    _ = ((1 - α) + α) * g x := (add_mul _ _ _).symm
    _ = g x := by rw [tsub_add_cancel_of_le hαle, one_mul]

private lemma ofReal_div_mul_ctMeanSyncStepsAt_eq_of_le {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ₁ γ₂ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁ : 2 * maxExitRate G ≤ γ₁) (hle : γ₁ ≤ γ₂)
    (hfin₂ : ∀ q : S × S, ctMeanSyncStepsAt hG hπ (hγ₁_pos.trans_le hle) (hγ₁.trans hle) q < ⊤)
    (p : S × S) :
    ENNReal.ofReal (γ₁ / γ₂) *
        ctMeanSyncStepsAt hG hπ (hγ₁_pos.trans_le hle) (hγ₁.trans hle) p =
      ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ p := by
  set α : ℝ≥0∞ := ENNReal.ofReal (γ₁ / γ₂)
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans_le hle
  have hγ₂ : 2 * maxExitRate G ≤ γ₂ := hγ₁.trans hle
  have hαtop : α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hαle : α ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one hγ₂_pos).mpr hle)
  let g : S × S → ℝ≥0∞ := fun q ↦ α * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ q
  have hpoisson : ∀ x ∉ ctSyncSet S,
      g x = 1 + ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) := fun x hx ↦ by
    have hstep₂ : ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x =
        1 + ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ q
          ∂(ctLeaderFollowerKernel hG hπ hγ₂_pos hγ₂ x) :=
      (ctLeaderFollowerKernel hG hπ hγ₂_pos hγ₂).meanSetHittingTime_eq_one_add_lintegral
        (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hx
    rw [lintegral_ctLeaderFollowerKernel_of_le hG hπ hγ₁_pos hγ₁ hle] at hstep₂
    have hsplit : ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x =
        (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x + g x := by
      dsimp only [g]
      rw [← add_mul, tsub_add_cancel_of_le hαle, one_mul]
    have hlint : α * ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ q
        ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) =
        ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x) :=
      (lintegral_const_mul α (measurable_of_countable _)).symm
    have hlhs : (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x + g x =
        (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x +
          (1 + ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x)) := by
      calc (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x + g x
          = ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x := hsplit.symm
        _ = 1 + ((1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x +
              α * ∫⁻ q, ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ q
                ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x)) := hstep₂
        _ = (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x +
              (1 + ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁ x)) := by
            rw [hlint]; ac_rfl
    have hne_top : (1 - α) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ x ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (hfin₂ x).ne
    exact (ENNReal.add_right_inj hne_top).mp hlhs
  have hle_g : ∀ x : S × S, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ x ≤ g x :=
    (ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁).meanSetHittingTime_le_of_superharmonic
      (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) (measurable_of_countable g)
      fun x hx ↦ (hpoisson x hx).symm.le
  have hg_lt_top : ∀ x : S × S, g x < ⊤ :=
    fun x ↦ ENNReal.mul_lt_top hαtop.lt_top (hfin₂ x)
  have hM_ne_top : (⨆ x : S × S, g x) ≠ ⊤ := by
    have : Nonempty (S × S) := ⟨p⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max g
    exact ((iSup_le hx₀).trans_lt (hg_lt_top x₀)).ne
  have hhit : ∀ x : S × S,
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁),
        hittingAfter (fun n ω ↦ ω n) (ctSyncSet S) 0 ω ≠ ⊤ := fun x ↦ by
    have hlt : ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ x < ⊤ := (hle_g x).trans_lt (hg_lt_top x)
    have hmeas : Measurable fun ω : ℕ → S × S ↦ ENat.toENNReal (ctSyncSteps S ω) :=
      ((measurable_of_countable (α := WithTop ℕ) (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_ctSyncSteps (S := S)).measurable')
    filter_upwards [ae_lt_top hmeas
      (by simpa only [ctMeanSyncStepsAt_apply, Kernel.meanSetHittingTime_def, ctSyncSteps_apply]
        using hlt.ne)] with ω hω htop
    rw [ctSyncSteps_apply, htop] at hω
    exact hω.ne ENat.toENNReal_top
  exact (ctLeaderFollowerKernel hG hπ hγ₁_pos hγ₁).eq_meanSetHittingTime_of_bounded
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) (measurable_of_countable g)
    hM_ne_top (le_iSup g)
    (fun x hx ↦ by dsimp only [g]; rw [ctMeanSyncStepsAt_eq_zero_of_mem _ _ _ _ hx, mul_zero])
    hpoisson hhit p

private lemma ctMeanSyncStepsAt_lt_top_iff_of_le {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ₁ γ₂ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁ : 2 * maxExitRate G ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    (∀ p : S × S, ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ p < ⊤) ↔
      (∀ p : S × S, ctMeanSyncStepsAt hG hπ (hγ₁_pos.trans_le hle) (hγ₁.trans hle) p < ⊤) := by
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans_le hle
  have hα0 : ENNReal.ofReal (γ₁ / γ₂) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hγ₁_pos hγ₂_pos)).ne'
  constructor
  · intro hfin₁ p
    refine (ctMeanSyncStepsAt_le_inv_mul_of_le hG hπ hγ₁_pos hγ₁ hle p).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hα0)) (hfin₁ p)
  · intro hfin₂ p
    rw [← ofReal_div_mul_ctMeanSyncStepsAt_eq_of_le hG hπ hγ₁_pos hγ₁ hle hfin₂ p]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin₂ p)

/-- Rate invariance of `HasCTFiniteSyncTime`: for every valid uniformization rate `γ > 0` with
`2 * maxExitRate G ≤ γ`, `HasCTFiniteSyncTime hG hπ` holds if and only if
`∀ p : S × S, ctMeanSyncStepsAt hG hπ hγ_pos hγ p < ⊤`. -/
theorem hasCTFiniteSyncTime_iff_at_rate {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) :
    HasCTFiniteSyncTime hG hπ ↔ ∀ p : S × S, ctMeanSyncStepsAt hG hπ hγ_pos hγ p < ⊤ := by
  rw [hasCTFiniteSyncTime_iff]
  rcases le_total (ctCanonicalSyncRate G) γ with hle | hge
  · exact ctMeanSyncStepsAt_lt_top_iff_of_le hG hπ (ctCanonicalSyncRate_pos G)
      (two_mul_maxExitRate_le_ctCanonicalSyncRate G) hle
  · exact (ctMeanSyncStepsAt_lt_top_iff_of_le hG hπ hγ_pos hγ hge).symm

/-- Exact rescaling law for `ctMeanSyncStepsAt` across any two valid uniformization rates
`γ₁, γ₂ > 0` with `2 * maxExitRate G ≤ γ₁, γ₂` under `HasCTFiniteSyncTime hG hπ`. -/
theorem ctMeanSyncStepsAt_eq_ofReal_div_mul {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    {γ₁ γ₂ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁ : 2 * maxExitRate G ≤ γ₁)
    (hγ₂_pos : 0 < γ₂) (hγ₂ : 2 * maxExitRate G ≤ γ₂) (p : S × S) :
    ctMeanSyncStepsAt hG hπ hγ₁_pos hγ₁ p =
      ENNReal.ofReal (γ₁ / γ₂) * ctMeanSyncStepsAt hG hπ hγ₂_pos hγ₂ p := by
  rcases le_total γ₁ γ₂ with hle | hge
  · exact (ofReal_div_mul_ctMeanSyncStepsAt_eq_of_le hG hπ hγ₁_pos hγ₁ hle
      ((hasCTFiniteSyncTime_iff_at_rate hG hπ hγ₂_pos hγ₂).mp hSync) p).symm
  · have heq := ofReal_div_mul_ctMeanSyncStepsAt_eq_of_le hG hπ hγ₂_pos hγ₂ hge
      ((hasCTFiniteSyncTime_iff_at_rate hG hπ hγ₁_pos hγ₁).mp hSync) p
    rw [← heq, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hγ₁_pos.le hγ₂_pos.le),
      div_mul_div_cancel₀ hγ₂_pos.ne', div_self hγ₁_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Rate invariance of `ctRealMeanSyncTime`: under `HasCTFiniteSyncTime hG hπ`, for every valid
uniformization rate `γ > 0` with `2 * maxExitRate G ≤ γ`,
`ctRealMeanSyncTime hG hπ p = ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p / γ`. -/
theorem ctRealMeanSyncTime_eq_at_rate {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) :
    ctRealMeanSyncTime hG hπ p = ctRealMeanSyncStepsAt hG hπ hγ_pos hγ p / γ := by
  have h0_pos := ctCanonicalSyncRate_pos G
  have h0_le := two_mul_maxExitRate_le_ctCanonicalSyncRate G
  rw [ctRealMeanSyncTime_apply, ctRealMeanSyncStepsAt_apply,
    ctMeanSyncStepsAt_eq_ofReal_div_mul hSync h0_pos h0_le hγ_pos hγ p,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg h0_pos.le hγ_pos.le),
    ← ctRealMeanSyncStepsAt_apply]
  field_simp [h0_pos.ne', hγ_pos.ne']

/-- Rate invariance of `ctMaxMeanSyncTime`: under `HasCTFiniteSyncTime hG hπ`, for every valid
uniformization rate `γ > 0` with `2 * maxExitRate G ≤ γ`,
`ctMaxMeanSyncTime hG hπ = (⨆ p, ctMeanSyncStepsAt hG hπ hγ_pos hγ p).toReal / γ`. -/
theorem ctMaxMeanSyncTime_eq_at_rate {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) :
    ctMaxMeanSyncTime hG hπ =
      (⨆ p : S × S, ctMeanSyncStepsAt hG hπ hγ_pos hγ p).toReal / γ := by
  have h0_pos := ctCanonicalSyncRate_pos G
  have h0_le := two_mul_maxExitRate_le_ctCanonicalSyncRate G
  rw [ctMaxMeanSyncTime_def]
  simp_rw [ctMeanSyncStepsAt_eq_ofReal_div_mul hSync h0_pos h0_le hγ_pos hγ]
  rw [← ENNReal.mul_iSup, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg h0_pos.le hγ_pos.le)]
  field_simp [h0_pos.ne', hγ_pos.ne']

/-- Under `HasCTFiniteSyncTime hG hπ`, `ctRealMeanSyncTime hG hπ p ≤ ctMaxMeanSyncTime hG hπ` for
every state pair `p : S × S`. -/
theorem ctRealMeanSyncTime_le_ctMaxMeanSyncTime {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    (p : S × S) : ctRealMeanSyncTime hG hπ p ≤ ctMaxMeanSyncTime hG hπ := by
  have htop : (⨆ q : S × S, ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
      (two_mul_maxExitRate_le_ctCanonicalSyncRate G) q) < ⊤ := by
    have : Nonempty (S × S) := ⟨p⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_max (ctMeanSyncStepsAt hG hπ (ctCanonicalSyncRate_pos G)
      (two_mul_maxExitRate_le_ctCanonicalSyncRate G))
    exact (iSup_le hq₀).trans_lt (hSync q₀)
  rw [ctRealMeanSyncTime_apply, ctMaxMeanSyncTime_def, ctRealMeanSyncStepsAt_apply]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono htop.ne (le_iSup _ p))
    (ctCanonicalSyncRate_pos G).le

/-- Continuous-time generator Poisson equation for `ctRealMeanSyncTime`: under
`HasCTFiniteSyncTime hG hπ`, for every unsynchronized state pair `p ∉ ctSyncSet S`,
`1 + ∑ q : S × S, ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q = 0`. -/
theorem add_sum_ctLeaderFollowerGenerator_ctRealMeanSyncTime {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π}
    (hSync : HasCTFiniteSyncTime hG hπ) {p : S × S} (hp : p ∉ ctSyncSet S) :
    1 + ∑ q : S × S, ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q = 0 := by
  set γ₀ : ℝ := ctCanonicalSyncRate G
  have h0_pos : 0 < γ₀ := ctCanonicalSyncRate_pos G
  have h0_le : 2 * maxExitRate G ≤ γ₀ := two_mul_maxExitRate_le_ctCanonicalSyncRate G
  have hstep := ctRealMeanSyncStepsAt_eq_one_add_sum_of_notMem hG hπ h0_pos h0_le hSync hp
  have hmul_time (q : S × S) :
      ctRealMeanSyncStepsAt hG hπ h0_pos h0_le q = γ₀ * ctRealMeanSyncTime hG hπ q := by
    rw [ctRealMeanSyncTime_apply]; exact (mul_div_cancel₀ _ h0_pos.ne').symm
  simp_rw [hmul_time, ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ γ₀,
    Matrix.uniformizedChain_apply, Matrix.one_apply] at hstep
  have hsplit : ∑ q : S × S,
        ((if p = q then (1 : ℝ) else 0) + γ₀⁻¹ * ctLeaderFollowerGenerator G π p q) *
          (γ₀ * ctRealMeanSyncTime hG hπ q) =
      γ₀ * ctRealMeanSyncTime hG hπ p +
        ∑ q : S × S, ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · have hite (q : S × S) :
          (if p = q then (1 : ℝ) else 0) * (γ₀ * ctRealMeanSyncTime hG hπ q) =
            if p = q then γ₀ * ctRealMeanSyncTime hG hπ q else 0 := by split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      calc γ₀⁻¹ * ctLeaderFollowerGenerator G π p q * (γ₀ * ctRealMeanSyncTime hG hπ q)
          = (γ₀⁻¹ * γ₀) * (ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q) := by
            ring
        _ = ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q := by
            rw [inv_mul_cancel₀ h0_pos.ne', one_mul]
  linarith

/-- Uniqueness of nonnegative solutions to the continuous-time generator Poisson boundary-value
problem: under `HasCTFiniteSyncTime hG hπ`, any nonnegative function `f : S × S → ℝ` vanishing on
`ctSyncSet S` and satisfying `1 + ∑ q, ctLeaderFollowerGenerator G π p q * f q = 0` outside
`ctSyncSet S` equals `ctRealMeanSyncTime hG hπ`. -/
theorem eq_ctRealMeanSyncTime_of_generator_poisson {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π}
    (hSync : HasCTFiniteSyncTime hG hπ) {f : S × S → ℝ} (hf_nn : ∀ q : S × S, 0 ≤ f q)
    (hf_zero : ∀ q ∈ ctSyncSet S, f q = 0)
    (hf_eq : ∀ q ∉ ctSyncSet S, 1 + ∑ r : S × S, ctLeaderFollowerGenerator G π q r * f r = 0)
    (p : S × S) : f p = ctRealMeanSyncTime hG hπ p := by
  set γ₀ : ℝ := ctCanonicalSyncRate G
  have h0_pos : 0 < γ₀ := ctCanonicalSyncRate_pos G
  have h0_le : 2 * maxExitRate G ≤ γ₀ := two_mul_maxExitRate_le_ctCanonicalSyncRate G
  let g : S × S → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (γ₀ * f q)
  have hM_ne_top : (⨆ q : S × S, g q) ≠ ⊤ := by
    have : Nonempty (S × S) := ⟨p⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_max g
    exact ((iSup_le hq₀).trans_lt ENNReal.ofReal_lt_top).ne
  have hhit : ∀ x : S × S,
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (ctLeaderFollowerKernel hG hπ h0_pos h0_le),
        hittingAfter (fun n ω ↦ ω n) (ctSyncSet S) 0 ω ≠ ⊤ := fun x ↦ by
    have hmeas : Measurable fun ω : ℕ → S × S ↦ ENat.toENNReal (ctSyncSteps S ω) :=
      ((measurable_of_countable (α := WithTop ℕ) (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_ctSyncSteps (S := S)).measurable')
    filter_upwards [ae_lt_top hmeas
      (by simpa only [ctMeanSyncStepsAt_apply, Kernel.meanSetHittingTime_def, ctSyncSteps_apply]
        using (hSync x).ne)] with ω hω htop
    rw [ctSyncSteps_apply, htop] at hω
    exact hω.ne ENat.toENNReal_top
  have hg_step : ∀ x ∉ ctSyncSet S,
      g x = 1 + ∫⁻ q, g q ∂(ctLeaderFollowerKernel hG hπ h0_pos h0_le x) := fun x hx ↦ by
    rw [lintegral_ctLeaderFollowerKernel_eq_sum]
    have hP_nn := (isStochasticMatrix_ctLeaderFollowerMatrix hG hπ h0_pos h0_le).nonneg
    have hsum_real :
        ∑ q : S × S, ctLeaderFollowerMatrix G π γ₀ x q * (γ₀ * f q) = γ₀ * f x - 1 := by
      simp_rw [ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ γ₀,
        Matrix.uniformizedChain_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ q : S × S, (if x = q then (1 : ℝ) else 0) * (γ₀ * f q) = γ₀ * f x := by
        have hite (q : S × S) : (if x = q then (1 : ℝ) else 0) * (γ₀ * f q) =
            if x = q then γ₀ * f q else 0 := by split_ifs <;> ring
        simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ q : S × S, γ₀⁻¹ * ctLeaderFollowerGenerator G π x q * (γ₀ * f q) =
          ∑ q : S × S, ctLeaderFollowerGenerator G π x q * f q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        calc γ₀⁻¹ * ctLeaderFollowerGenerator G π x q * (γ₀ * f q)
            = (γ₀⁻¹ * γ₀) * (ctLeaderFollowerGenerator G π x q * f q) := by ring
          _ = ctLeaderFollowerGenerator G π x q * f q := by rw [inv_mul_cancel₀ h0_pos.ne', one_mul]
      linarith [hf_eq x hx]
    have hsum_ofReal : (∑ q : S × S, ENNReal.ofReal (ctLeaderFollowerMatrix G π γ₀ x q) * g q) =
        ENNReal.ofReal (γ₀ * f x - 1) := by
      dsimp only [g]
      simp_rw [← ENNReal.ofReal_mul (hP_nn x _)]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun q _ ↦ mul_nonneg (hP_nn x q) (mul_nonneg h0_pos.le (hf_nn q))), hsum_real]
    rw [hsum_ofReal]
    have hge1 : 1 ≤ γ₀ * f x := by
      have hsum_nn : 0 ≤ ∑ q : S × S, ctLeaderFollowerMatrix G π γ₀ x q * (γ₀ * f q) :=
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (hP_nn x q) (mul_nonneg h0_pos.le (hf_nn q))
      linarith
    have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal (γ₀ * f x - 1) = ENNReal.ofReal (γ₀ * f x) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hge1),
        add_sub_cancel]
    exact h1.symm
  have hgeq := (ctLeaderFollowerKernel hG hπ h0_pos h0_le).eq_meanSetHittingTime_of_bounded
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) (measurable_of_countable g)
    hM_ne_top (le_iSup g)
    (fun x hx ↦ by dsimp only [g]; rw [hf_zero x hx, mul_zero, ENNReal.ofReal_zero])
    hg_step hhit p
  have hreal := congrArg ENNReal.toReal hgeq
  dsimp only [g] at hreal
  rw [ENNReal.toReal_ofReal (mul_nonneg h0_pos.le (hf_nn p)), ← ctMeanSyncStepsAt_apply,
    ← ctRealMeanSyncStepsAt_apply] at hreal
  rw [ctRealMeanSyncTime_apply, ← hreal, mul_div_cancel_left₀ _ h0_pos.ne']
end RateIndependentSyncTimeAndInvariance

/-! ### Part 3: Geometric Block Decay (`\eqref{eq:synctime-tail-bd-cont}`) and Unconditional
Synchronization (Lemma 5) -/

section TailBoundsAndUnconditionalSync
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Geometric block survival bound for `ctSyncSteps`: for any initial state pair `p : S × S`, block
length `m : ℕ`, and multiplier `k : ℕ`, the probability of surviving `k * m` uniformized steps
without synchronizing is at most `maxHittingTail (ctSyncSet S) m ^ k`. -/
theorem markovChainLaw_ctSyncSteps_ge_mul_le_pow {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) (p : S × S) (m k : ℕ) :
    markovChainLaw (Measure.dirac p) (ctLeaderFollowerKernel hG hπ hγ_pos hγ)
        {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω} ≤
      (ctLeaderFollowerKernel hG hπ hγ_pos hγ).maxHittingTail (ctSyncSet S) m ^ k :=
  ((ctLeaderFollowerKernel hG hπ hγ_pos hγ).le_maxHittingTail (ctSyncSet S) (k * m) p).trans
    ((ctLeaderFollowerKernel hG hπ hγ_pos hγ).maxHittingTail_mul_le
      (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) k m)

/-- Geometric series upper bound on `ctMeanSyncStepsAt`: if `maxHittingTail (ctSyncSet S) m < 1` at
some positive block horizon `m > 0`, then `ctMeanSyncStepsAt` is bounded above by
`m * (1 - maxHittingTail (ctSyncSet S) m)⁻¹`. -/
theorem ctMeanSyncStepsAt_le_mul_inv_one_sub {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) {m : ℕ} (hm : 0 < m)
    (hq : (ctLeaderFollowerKernel hG hπ hγ_pos hγ).maxHittingTail (ctSyncSet S) m < 1)
    (p : S × S) :
    ctMeanSyncStepsAt hG hπ hγ_pos hγ p ≤
      (m : ℝ≥0∞) *
        (1 - (ctLeaderFollowerKernel hG hπ hγ_pos hγ).maxHittingTail (ctSyncSet S) m)⁻¹ :=
  (ctLeaderFollowerKernel hG hπ hγ_pos hγ).meanSetHittingTime_le_of_maxHittingTail_lt_one
    (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hm hq p

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma matrix_pow_pos_trans {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : Matrix Ω Ω ℝ}
    (hM : IsStochasticMatrix M) {x y z : Ω} {m n : ℕ}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg ((hM.pow m).nonneg x w) ((hM.pow n).nonneg w z))
    ⟨y, Finset.mem_univ y, mul_pos hxy hyz⟩

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma exists_pow_ctLeaderFollowerMatrix_pos_leader_move {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) (s : S) :
    ∀ (k : ℕ) {u v : S},
      0 < (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π ^ k) u v →
        (∃ n : ℕ, ∃ w : S, 0 < (ctLeaderFollowerMatrix G π γ ^ n) (s, u) (w, w)) ∨
          (∃ n : ℕ, 0 < (ctLeaderFollowerMatrix G π γ ^ n) (s, u) (s, v))
  | 0, u, v, huv => by
    rw [pow_zero, Matrix.one_apply] at huv
    by_cases h : u = v
    · subst h; exact Or.inr ⟨0, by simp⟩
    · simp [h] at huv
  | k + 1, u, v, huv => by
    have hM := isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ
    have hP := isStochasticMatrix_mdpPolicyTransitionMatrix
      (hG.isMDPTransitionKernel_uniformizedKernel hγ_pos
        (by linarith [maxExitRate_nonneg G])) hπ
    rw [pow_succ, Matrix.mul_apply] at huv
    obtain ⟨u', _, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero huv.ne'
    have hu'_pos : 0 < (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π ^ k) u u' *
        mdpPolicyTransitionMatrix (uniformizedKernel G γ) π u' v :=
      lt_of_le_of_ne (mul_nonneg ((hP.pow k).nonneg u u') (hP.nonneg u' v)) (Ne.symm hu')
    have h1 := pos_of_mul_pos_left hu'_pos (hP.nonneg u' v)
    have h2 := pos_of_mul_pos_right hu'_pos ((hP.pow k).nonneg u u')
    rcases exists_pow_ctLeaderFollowerMatrix_pos_leader_move hG hπ hγ_pos hγ s k h1 with
      hSync | ⟨n, hn⟩
    · exact Or.inl hSync
    · by_cases hsu' : s = u'
      · subst hsu'; exact Or.inl ⟨n, s, hn⟩
      · by_cases hvu' : v = u'
        · subst hvu'; exact Or.inr ⟨n, hn⟩
        · refine Or.inr ⟨n + 1, matrix_pow_pos_trans hM hn ?_⟩
          rwa [pow_one, ctLeaderFollowerMatrix_leader_step G π γ hsu' hvu']

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma exists_pow_ctLeaderFollowerMatrix_pos_follower_move {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) {sA : S} {a₀ : Fin 2}
    (ha₀ : 0 < π sA a₀) :
    ∀ (k : ℕ) {s v : S},
      0 < (mdpPolicyTransitionMatrix (uniformizedKernel G γ)
            (deterministicPolicyMatrix fun _ ↦ a₀) ^ k) s v →
        (∃ n : ℕ, ∃ w : S, 0 < (ctLeaderFollowerMatrix G π γ ^ n) (s, sA) (w, w)) ∨
          (∃ n : ℕ, 0 < (ctLeaderFollowerMatrix G π γ ^ n) (s, sA) (v, sA))
  | 0, s, v, hsv => by
    rw [pow_zero, Matrix.one_apply] at hsv
    by_cases h : s = v
    · subst h; exact Or.inr ⟨0, by simp⟩
    · simp [h] at hsv
  | k + 1, s, v, hsv => by
    have hM := isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ
    have hPa₀ := isStochasticMatrix_mdpPolicyTransitionMatrix
      (hG.isMDPTransitionKernel_uniformizedKernel hγ_pos
        (by linarith [maxExitRate_nonneg G]))
      (isStochasticMatrix_deterministicPolicyMatrix fun _ ↦ a₀)
    rw [pow_succ, Matrix.mul_apply] at hsv
    obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsv.ne'
    have hs'_pos : 0 < (mdpPolicyTransitionMatrix (uniformizedKernel G γ)
          (deterministicPolicyMatrix fun _ ↦ a₀) ^ k) s s' *
        mdpPolicyTransitionMatrix (uniformizedKernel G γ)
          (deterministicPolicyMatrix fun _ ↦ a₀) s' v :=
      lt_of_le_of_ne (mul_nonneg ((hPa₀.pow k).nonneg s s') (hPa₀.nonneg s' v)) (Ne.symm hs')
    have h1 := pos_of_mul_pos_left hs'_pos (hPa₀.nonneg s' v)
    have h2 := pos_of_mul_pos_right hs'_pos ((hPa₀.pow k).nonneg s s')
    rcases exists_pow_ctLeaderFollowerMatrix_pos_follower_move hG hπ hγ_pos hγ ha₀ k h1 with
      hSync | ⟨n, hn⟩
    · exact Or.inl hSync
    · by_cases hs'A : s' = sA
      · subst hs'A; exact Or.inl ⟨n, s', hn⟩
      · by_cases hvs' : v = s'
        · subst hvs'; exact Or.inr ⟨n, hn⟩
        · refine Or.inr ⟨n + 1, matrix_pow_pos_trans hM hn ?_⟩
          rw [pow_one]
          exact (mul_pos ha₀ h2).trans_le
            (ctLeaderFollowerMatrix_follower_step_ge hG hπ hγ_pos hs'A hvs' a₀)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Three-stage synchronization accessibility: if `π` and the constant-`a₀` policy are unichain in
continuous time with intersecting recurrent classes, and `π` plays `a₀` with positive probability
at some state `sA` in its recurrent class, then `ctSyncSet S` is accessible in finite steps from
every initial pair `p : S × S` at any valid uniformization rate `γ`. -/
theorem exists_pow_ctLeaderFollowerMatrix_pos_sync_of_inter {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : 2 * maxExitRate G ≤ γ) {a₀ : Fin 2}
    (hUπ : IsCTUnichainPolicy G π)
    (hUa₀ : IsCTUnichainPolicy G (deterministicPolicyMatrix fun _ ↦ a₀))
    {sA : S} (hsA : sA ∈ ctUniqueClosedClass hUπ) (ha₀ : 0 < π sA a₀)
    (hInter : (ctUniqueClosedClass hUπ ∩ ctUniqueClosedClass hUa₀).Nonempty)
    (p : S × S) : ∃ n : ℕ, ∃ w : S, 0 < (ctLeaderFollowerMatrix G π γ ^ n) p (w, w) := by
  have hγ_single : maxExitRate G ≤ γ := by linarith [maxExitRate_nonneg G]
  let hPπ := (isCTUnichainPolicy_iff_isUnichain_uniformized hG hπ hγ_pos hγ_single).mp hUπ
  let hPa₀ := (isCTUnichainPolicy_iff_isUnichain_uniformized hG
    (isStochasticMatrix_deterministicPolicyMatrix fun _ ↦ a₀) hγ_pos hγ_single).mp hUa₀
  obtain ⟨sB, hsB_π, hsB_a₀⟩ := hInter
  rw [ctUniqueClosedClass_eq_uniqueClosedClass hG hπ hγ_pos hγ_single hUπ] at hsA hsB_π
  rw [ctUniqueClosedClass_eq_uniqueClosedClass hG
    (isStochasticMatrix_deterministicPolicyMatrix fun _ ↦ a₀) hγ_pos hγ_single hUa₀] at hsB_a₀
  have hM := isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hγ_pos hγ
  obtain ⟨k₁, hk₁⟩ := hPπ.forall_pow_pos_of_mem_uniqueClosedClass p.2 hsA
  rcases exists_pow_ctLeaderFollowerMatrix_pos_leader_move hG hπ hγ_pos hγ p.1 k₁ hk₁ with
    ⟨n₁, w, hw⟩ | ⟨n₁, hn₁⟩
  · exact ⟨n₁, w, hw⟩
  · obtain ⟨k₂, hk₂⟩ := hPa₀.forall_pow_pos_of_mem_uniqueClosedClass p.1 hsB_a₀
    rcases exists_pow_ctLeaderFollowerMatrix_pos_follower_move hG hπ hγ_pos hγ ha₀ k₂ hk₂ with
      ⟨n₂, w, hw⟩ | ⟨n₂, hn₂⟩
    · exact ⟨n₁ + n₂, w, matrix_pow_pos_trans hM hn₁ hw⟩
    · have hn₁₂ := matrix_pow_pos_trans hM hn₁ hn₂
      obtain ⟨k₃, hk₃⟩ := hPπ.forall_pow_pos_of_mem_uniqueClosedClass sA hsB_π
      rcases exists_pow_ctLeaderFollowerMatrix_pos_leader_move hG hπ hγ_pos hγ sB k₃ hk₃ with
        ⟨n₃, w, hw⟩ | ⟨n₃, hn₃⟩
      · exact ⟨n₁ + n₂ + n₃, w, matrix_pow_pos_trans hM hn₁₂ hw⟩
      · exact ⟨n₁ + n₂ + n₃, sB, matrix_pow_pos_trans hM hn₁₂ hn₃⟩

/-- Intersecting-recurrent-classes synchronization theorem (without all-policy `IsCTUnichainMDP G`):
if `π` and a constant-`a₀` policy are unichain in continuous time with intersecting recurrent
classes and `π` plays `a₀` with positive probability at some state `sA` in its recurrent class,
then `HasCTFiniteSyncTime hG hπ` holds. -/
theorem hasCTFiniteSyncTime_of_inter_closedClass {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {a₀ : Fin 2} (hUπ : IsCTUnichainPolicy G π)
    (hUa₀ : IsCTUnichainPolicy G (deterministicPolicyMatrix fun _ ↦ a₀))
    {sA : S} (hsA : sA ∈ ctUniqueClosedClass hUπ) (ha₀ : 0 < π sA a₀)
    (hInter : (ctUniqueClosedClass hUπ ∩ ctUniqueClosedClass hUa₀).Nonempty) :
    HasCTFiniteSyncTime hG hπ := by
  have h0_pos := ctCanonicalSyncRate_pos G
  have h0_le := two_mul_maxExitRate_le_ctCanonicalSyncRate G
  have hM := isStochasticMatrix_ctLeaderFollowerMatrix hG hπ h0_pos h0_le
  have hreach : ∀ p : S × S,
      ∃ n : ℕ, 0 < ((ctLeaderFollowerKernel hG hπ h0_pos h0_le) ^ n) p (ctSyncSet S) := fun p ↦ by
    obtain ⟨n, w, hw⟩ := exists_pow_ctLeaderFollowerMatrix_pos_sync_of_inter hG hπ h0_pos h0_le
      hUπ hUa₀ hsA ha₀ hInter p
    refine ⟨n, ?_⟩
    have hsing : 0 < ((ctLeaderFollowerKernel hG hπ h0_pos h0_le) ^ n) p {(w, w)} := by
      rw [ctLeaderFollowerKernel_def, ← Matrix.rowStochastic.toKernel_pow,
        Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
        ENNReal.coe_pos, ← NNReal.coe_pos, IsStochasticMatrix.coe_toRowStochastic_pow_apply hM]
      exact hw
    exact hsing.trans_le (measure_mono (Set.singleton_subset_iff.mpr rfl))
  have htop : (⨆ p : S × S, ctMeanSyncStepsAt hG hπ h0_pos h0_le p) < ⊤ :=
    (ctLeaderFollowerKernel hG hπ h0_pos h0_le).iSup_meanSetHittingTime_lt_top_of_finite
      (DiscreteMeasurableSpace.forall_measurableSet (ctSyncSet S)) hreach
  exact fun p ↦ (le_iSup (ctMeanSyncStepsAt hG hπ h0_pos h0_le) p).trans_lt htop

/-- Unconditional finiteness of continuous-time expected synchronization time under the unichain
MDP condition: for any continuous-time unichain MDP `hU : IsCTUnichainMDP G` and any row-stochastic
single-armed policy `hπ : IsStochasticMatrix π`, `HasCTFiniteSyncTime hU.1 hπ` holds without any
additional synchronization or positive-budget assumption. -/
theorem hasCTFiniteSyncTime_of_isCTUnichainMDP {G : S → Fin 2 → S → ℝ}
    (hU : IsCTUnichainMDP G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    HasCTFiniteSyncTime hU.1 hπ := by
  let hUπ := hU.isCTUnichainPolicy hπ
  by_cases hex1 : ∃ sA ∈ ctUniqueClosedClass hUπ, 0 < π sA 1
  · obtain ⟨sA, hsA, h1⟩ := hex1
    exact hasCTFiniteSyncTime_of_inter_closedClass hU.1 hπ hUπ
      (hU.isCTUnichainPolicy_deterministic fun _ ↦ 1) hsA h1
      (nonempty_inter_ctUniqueClosedClass_of_isCTUnichainMDP hU hπ
        (isStochasticMatrix_deterministicPolicyMatrix fun _ ↦ 1))
  · push Not at hex1
    obtain ⟨sA, hsA⟩ := nonempty_ctUniqueClosedClass hUπ
    have hrow : π sA 0 + π sA 1 = 1 := by simpa only [Fin.sum_univ_two] using hπ.row_sum sA
    have h0 : 0 < π sA 0 := by linarith [hex1 sA hsA, hπ.nonneg sA 1]
    exact hasCTFiniteSyncTime_of_inter_closedClass hU.1 hπ hUπ
      (hU.isCTUnichainPolicy_deterministic fun _ ↦ 0) hsA h0
      (nonempty_inter_ctUniqueClosedClass_of_isCTUnichainMDP hU hπ
        (isStochasticMatrix_deterministicPolicyMatrix fun _ ↦ 0))
end TailBoundsAndUnconditionalSync

end Papers.arxiv_2306_00196
