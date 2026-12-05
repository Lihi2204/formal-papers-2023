module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCPhase
public import Papers.arxiv_2311_10924.MPCStep
public import Papers.arxiv_2311_10924.MPCTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MPCLocalStep
import Papers.arxiv_2311_10924.Sampling
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Phase-Internal Supermartingale Analysis for MPC Machine 0

Establishes monotone vertex-set shrinking, the `6 / n⁶` active one-step failure bound, and the
phase-internal `ℝ≥0∞` supermartingale inequality for Machine 0's coupled local Algorithm 4
execution (`mpcLocalTraceRunPMF`).

## Main results

* `Papers.arxiv_2311_10924.mpcLocalTraceStepPMF_subset`, `mpcLocalTraceRunPMF_subset`:
  monotone vertex-set shrinking along local transitions.
* `Papers.arxiv_2311_10924.mpc_local_step_fail_le`: active one-step failure bound `≤ 6 / n⁶`.
* `Papers.arxiv_2311_10924.mpc_local_run_potential_le`: phase-internal `ℝ≥0∞` supermartingale
  bound over `k ≤ maxPeelSteps n ε` local steps.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section MPCLocalRunAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a : α, s.indicator (fun x ↦ μ x) a
      ≤ ∑' a : α, μ a := tsum_le_tsum fun a ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) a
    _ = 1 := PMF.tsum_coe μ

private theorem toOuterMeasure_bind_split {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (G_set : Set α) (Bad : Set β) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (h1 : (μ.toOuterMeasure G_setᶜ).toReal ≤ p₁)
    (h2 : ∀ a ∈ μ.support, a ∈ G_set → ((f a).toOuterMeasure Bad).toReal ≤ p₂) :
    ((μ.bind f).toOuterMeasure Bad).toReal ≤ p₁ + p₂ := by
  classical
  have h1e : μ.toOuterMeasure G_setᶜ ≤ ENNReal.ofReal p₁ := by
    have hne : μ.toOuterMeasure G_setᶜ ≠ ⊤ :=
      ne_of_lt ((pmf_toOuterMeasure_le_one μ _).trans_lt ENNReal.one_lt_top)
    rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal h1
  have h2e : ∀ a ∈ μ.support, a ∈ G_set → (f a).toOuterMeasure Bad ≤ ENNReal.ofReal p₂ := by
    intro a ha hG
    have hne : (f a).toOuterMeasure Bad ≠ ⊤ :=
      ne_of_lt ((pmf_toOuterMeasure_le_one (f a) _).trans_lt ENNReal.one_lt_top)
    rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal (h2 a ha hG)
  have hbind : (μ.bind f).toOuterMeasure Bad = ∑' a : α, μ a * (f a).toOuterMeasure Bad := by
    rw [PMF.toOuterMeasure_apply]
    have hpt : ∀ b : β, Bad.indicator (fun y ↦ (μ.bind f) y) b =
        ∑' a : α, μ a * Bad.indicator (fun y ↦ f a y) b := fun b ↦ by
      by_cases hb : b ∈ Bad
      · simp only [Set.indicator_of_mem hb, PMF.bind_apply]
      · simp only [Set.indicator_of_notMem hb, mul_zero, tsum_zero]
    simp_rw [hpt]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  have hterm : ∀ a : α, μ a * (f a).toOuterMeasure Bad ≤
      G_setᶜ.indicator (fun x ↦ μ x) a + μ a * ENNReal.ofReal p₂ := fun a ↦ by
    by_cases ha : a ∈ μ.support
    · by_cases hG : a ∈ G_set
      · rw [Set.indicator_of_notMem (by simp [hG]), zero_add]
        exact mul_le_mul_right (h2e a ha hG) (μ a)
      · rw [Set.indicator_of_mem (show a ∈ G_setᶜ from hG)]
        calc μ a * (f a).toOuterMeasure Bad
            ≤ μ a * 1 := mul_le_mul_right (pmf_toOuterMeasure_le_one (f a) Bad) (μ a)
          _ = μ a := mul_one _
          _ ≤ μ a + μ a * ENNReal.ofReal p₂ := le_self_add
    · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul]; exact zero_le
  have hsum : (μ.bind f).toOuterMeasure Bad ≤ ENNReal.ofReal (p₁ + p₂) := by
    rw [hbind]
    calc ∑' a : α, μ a * (f a).toOuterMeasure Bad
        ≤ ∑' a : α, (G_setᶜ.indicator (fun x ↦ μ x) a + μ a * ENNReal.ofReal p₂) :=
          tsum_le_tsum hterm
      _ = μ.toOuterMeasure G_setᶜ + ENNReal.ofReal p₂ := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ENNReal.ofReal p₁ + ENNReal.ofReal p₂ := add_le_add h1e le_rfl
      _ = ENNReal.ofReal (p₁ + p₂) := (ENNReal.ofReal_add hp₁ hp₂).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans
    (le_of_eq (ENNReal.toReal_ofReal (add_nonneg hp₁ hp₂)))

/-- Every reachable outcome of `mpcLocalTraceStepPMF` shrinks `(S, T)` monotonically. -/
theorem mpcLocalTraceStepPMF_subset (c ε : ℝ) (n_cap : ℕ) (lt : MPCLocalTrace V) :
    ∀ lt' ∈ (mpcLocalTraceStepPMF c ε n_cap lt).support,
      lt'.cs.S ⊆ lt.cs.S ∧ lt'.cs.T ⊆ lt.cs.T := by
  intro lt' hlt'
  by_cases hh : lt.cs.halted ∨ lt.cs.paused
  · rw [mpcLocalTraceStepPMF_of_halted_or_paused c ε n_cap hh, PMF.mem_support_pure_iff] at hlt'
    subst hlt'; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  · by_cases hemp : lt.cs.S = ∅ ∨ lt.cs.T = ∅
    · rw [mpcLocalTraceStepPMF_of_empty c ε n_cap hh hemp, PMF.mem_support_pure_iff] at hlt'
      subst hlt'; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    · by_cases hbud : lt.cs.remBudget ≤ lt.cs.E_rem.card
      · by_cases hlt : lt.cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε
        · rw [mpcLocalTraceStepPMF_of_lt_batch c ε n_cap hh hemp hbud hlt,
            PMF.mem_support_map_iff] at hlt'
          rcases hlt' with ⟨_, _, rfl⟩
          exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
        · rw [mpcLocalTraceStepPMF_of_ge_batch c ε n_cap hh hemp hbud hlt,
            PMF.mem_support_bind_iff] at hlt'
          rcases hlt' with ⟨E_A, _, hstep⟩
          by_cases hrem1 : lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤
              (lt.cs.E_rem \ E_A).card
          · rw [dite_eq_left hrem1] at hstep
            by_cases h2xi : ((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ) <
                2 * threshold (Fintype.card V) ε
            · rw [ite_eq_left h2xi, PMF.mem_support_map_iff] at hstep
              rcases hstep with ⟨_, _, rfl⟩
              exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
            · rw [ite_eq_right h2xi] at hstep
              set s_est := (1 - ε) *
                (((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ) /
                  (mpcBatchSize n_cap (Fintype.card V) ε : ℝ)) * (lt.cs.E_rem.card : ℝ) +
                (lt.cs.E'.card : ℝ)
              set p_raw := (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) * s_est)
              by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
              · rw [dite_eq_left hp] at hstep
                simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep
                rcases hstep with ⟨H₁, _, x, _, s₁, _, rfl⟩
                by_cases htk : x ≤ ((s₁.take (lt.cs.remBudget -
                    mpcBatchSize n_cap (Fintype.card V) ε)).filter fun e ↦
                      decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).length
                · rw [ite_eq_left htk]
                  exact vsetsUpdate_subset _ c ε lt.cs.S lt.cs.T
                · rw [ite_eq_right htk]
                  exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
              · rw [dite_eq_right hp, PMF.mem_support_map_iff] at hstep
                rcases hstep with ⟨_, _, rfl⟩
                exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
          · rw [dite_eq_right hrem1, PMF.mem_support_pure_iff] at hstep; subst hstep
            exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
      · rw [mpcLocalTraceStepPMF_of_not_le c ε n_cap hh hemp hbud, PMF.mem_support_pure_iff] at hlt'
        subst hlt'; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Every reachable outcome of `mpcLocalTraceRunPMF` shrinks `(S, T)` monotonically. -/
theorem mpcLocalTraceRunPMF_subset (c ε : ℝ) (n_cap : ℕ) (lt₀ : MPCLocalTrace V) (k : ℕ) :
    ∀ lt ∈ (mpcLocalTraceRunPMF c ε n_cap lt₀ k).support,
      lt.cs.S ⊆ lt₀.cs.S ∧ lt.cs.T ⊆ lt₀.cs.T := by
  induction k with
  | zero =>
    intro lt hlt; simp only [mpcLocalTraceRunPMF_zero, PMF.mem_support_pure_iff] at hlt; subst hlt
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ k ih =>
    intro lt' hlt'
    rw [mpcLocalTraceRunPMF_succ, PMF.mem_support_bind_iff] at hlt'
    rcases hlt' with ⟨lt, hlt, hstep⟩
    have h1 := ih lt hlt
    have h2 := mpcLocalTraceStepPMF_subset c ε n_cap lt lt' hstep
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Private helper: Branch 1 deterministic pause preserves `GoodMPCLocalTrace`. -/
private theorem mpc_local_step_branch1_good (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hnAL_le : mpcBatchSize n_cap (Fintype.card V) ε + L ≤
      fetchCap - t * (mpcBatchSize n_cap (Fintype.card V) ε + L))
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G) (hnp : lt.cs.paused = false)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (hlt : lt.cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε)
    {U : Finset (V × V)} (hU_sub : U ⊆ lt.cs.E_rem) (hU_card : U.card = lt.cs.remBudget) :
    GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
      { lt with
        cs :=
          { lt.cs with
            E' := lt.cs.E' ∪ (U.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T)
            E_rem := lt.cs.E_rem \ U
            remBudget := 0
            peakLocalEdges := max lt.cs.peakLocalEdges (lt.cs.E'.card + lt.cs.remBudget)
            paused := true }
        randSteps := lt.randSteps + 1 } := by
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, _, _, _, hother, hErem0, _, _,
    hE'sub, hdisj, hpart, _, _, _, _, _, hE'card, _, hprog, _⟩
  set cs := lt.cs
  set n := Fintype.card V
  set E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
  have h1ε : 0 < 1 - ε := by linarith
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hEadd_sub : E_add ⊆ edgesBetween G cs.S cs.T := fun e he ↦ by
    rcases Finset.mem_filter.1 he with ⟨heU, h1, h2⟩
    exact mem_edgesBetween.2 ⟨h1, h2, mem_edgeFinset.1 (hErem_subG (hU_sub heU))⟩
  have hdisj_new : Disjoint (cs.E' ∪ E_add) (cs.E_rem \ U) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_sdiff.1 h2 with ⟨heR, heU⟩
    rcases Finset.mem_union.1 h1 with hE' | hEa
    · exact Finset.disjoint_left.1 hdisj hE' heR
    · exact heU (Finset.mem_filter.1 hEa).1
  have hpart_new : (cs.E' ∪ E_add) ∪ ((cs.E_rem \ U) ∩ edgesBetween G cs.S cs.T) =
      edgesBetween G cs.S cs.T := by
    refine Finset.Subset.antisymm
      (Finset.union_subset (Finset.union_subset hE'sub hEadd_sub) Finset.inter_subset_right) ?_
    intro e he
    rw [← hpart, Finset.mem_union] at he
    rcases he with hE' | hA
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hE')
    · rcases Finset.mem_inter.1 hA with ⟨heR, heST⟩
      by_cases heU : e ∈ U
      · rcases mem_edgesBetween.1 heST with ⟨h1, h2, _⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heU, h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨heR, heU⟩, heST⟩)
  have hErem_card : (cs.E_rem \ U).card = remOther := by
    rw [Finset.card_sdiff_of_subset hU_sub, hU_card]; exact hother
  have hE'new_card : ((cs.E' ∪ E_add).card : ℝ) ≤
      ((lt.randSteps + 1 : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
    have hle_nat : (cs.E' ∪ E_add).card ≤ cs.E'.card + mpcBatchSize n_cap n ε := by
      have h1 := Finset.card_union_le cs.E' E_add
      have h2 : E_add.card ≤ U.card := Finset.card_filter_le _ _
      dsimp only [cs, n] at h1 h2 hU_card hlt ⊢; omega
    have hle_r : ((cs.E' ∪ E_add).card : ℝ) ≤
        (cs.E'.card : ℝ) + (mpcBatchSize n_cap n ε : ℝ) := by exact_mod_cast hle_nat
    have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega)
    have h4div : 4 * (n : ℝ) * threshold n ε ≤ 12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
      have hsq : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith only [hε0])
      have hnn : 0 ≤ (n : ℝ) * threshold n ε := mul_nonneg (Nat.cast_nonneg _) hxi_nn
      nlinarith only [hsq, hnn]
    push_cast; linarith only [hE'card, hle_r, hnA_le4, h4div]
  have htarget : (((cs.E_rem \ U) ∩ edgesBetween G cs.S cs.T).card : ℝ) ≤ targetM := by
    rcases hprog with hleft | ⟨_, hbud_t⟩
    · exact (Nat.cast_le.2 (Finset.card_le_card
        (Finset.inter_subset_inter Finset.sdiff_subset Finset.Subset.rfl))).trans hleft
    · exfalso; dsimp only [cs, n] at hbud_t hnAL_le hlt; omega
  exact goodMPCLocalTrace_pause G hgood_copy hE_rel0_sub hnp
    (Finset.union_subset hE'sub hEadd_sub) hdisj_new hpart_new Finset.sdiff_subset
    hErem_card hE'new_card hpeak_step htarget

/-- Private helper: Branches 2 and 3 deterministic pause preserves `GoodMPCLocalTrace` whenever
the remaining relevant edges `A_t = cs.E_rem ∩ edgesBetween G cs.S cs.T` satisfy both
`A_t.card ≤ 8 n ξ / (1 - ε)²` and `A_t.card ≤ targetM`. -/
private theorem mpc_local_step_branch23_good (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G) (hnp : lt.cs.paused = false)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (hnA_le_bud : mpcBatchSize n_cap (Fintype.card V) ε ≤ lt.cs.remBudget)
    {E_A U : Finset (V × V)}
    (hEA_sub : E_A ⊆ lt.cs.E_rem) (hEA_card : E_A.card = mpcBatchSize n_cap (Fintype.card V) ε)
    (hU_sub : U ⊆ lt.cs.E_rem \ E_A)
    (hU_card : U.card = lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε)
    (hAt_8 : ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) ≤
      8 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2)
    (hAt_target : ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) ≤ targetM) :
    let cs := lt.cs
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
    let E_rem1 := cs.E_rem \ E_A
    let E'_1 := cs.E' ∪ E_A_rel
    let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
    GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
      { lt with
        cs :=
          { cs with
            E' := E'_1 ∪ E_add
            E_rem := E_rem1 \ U
            remBudget := 0
            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
            paused := true }
        randSteps := lt.randSteps + 1 } := by
  intro cs E_A_rel E_rem1 E'_1 E_add
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, _, _, _, hother, hErem0, _, _,
    hE'sub, hdisj, hpart, _, _, _, _, _, hE'card, _, _, _⟩
  set n := Fintype.card V
  set n_A := mpcBatchSize n_cap n ε
  set A_t := cs.E_rem ∩ edgesBetween G cs.S cs.T
  have h1ε : 0 < 1 - ε := by linarith
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hEA_rel_sub : E_A_rel ⊆ edgesBetween G cs.S cs.T := fun e he ↦ by
    rcases Finset.mem_filter.1 he with ⟨heA, h1, h2⟩
    exact mem_edgesBetween.2 ⟨h1, h2, mem_edgeFinset.1 (hErem_subG (hEA_sub heA))⟩
  have hEadd_sub_At : E_add ⊆ A_t := fun e he ↦ by
    rcases Finset.mem_filter.1 he with ⟨heU, h1, h2⟩
    have heR : e ∈ cs.E_rem := (Finset.mem_sdiff.1 (hU_sub heU)).1
    exact Finset.mem_inter.2 ⟨heR, mem_edgesBetween.2 ⟨h1, h2, mem_edgeFinset.1 (hErem_subG heR)⟩⟩
  have hEadd_sub : E_add ⊆ edgesBetween G cs.S cs.T := hEadd_sub_At.trans Finset.inter_subset_right
  have hdisj_new : Disjoint (E'_1 ∪ E_add) (E_rem1 \ U) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_sdiff.1 h2 with ⟨he1, heU⟩
    rcases Finset.mem_sdiff.1 he1 with ⟨heR, heA⟩
    rcases Finset.mem_union.1 h1 with hE1 | hEa
    · rcases Finset.mem_union.1 hE1 with hE' | hEAr
      · exact Finset.disjoint_left.1 hdisj hE' heR
      · exact heA (Finset.mem_filter.1 hEAr).1
    · exact heU (Finset.mem_filter.1 hEa).1
  have hpart_new : (E'_1 ∪ E_add) ∪ ((E_rem1 \ U) ∩ edgesBetween G cs.S cs.T) =
      edgesBetween G cs.S cs.T := by
    refine Finset.Subset.antisymm (Finset.union_subset
      (Finset.union_subset (Finset.union_subset hE'sub hEA_rel_sub) hEadd_sub)
      Finset.inter_subset_right) ?_
    intro e he
    rw [← hpart, Finset.mem_union] at he
    rcases he with hE' | hA
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hE'))
    · rcases Finset.mem_inter.1 hA with ⟨heR, heST⟩
      rcases mem_edgesBetween.1 heST with ⟨h1, h2, _⟩
      by_cases heA : e ∈ E_A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heA, h1, h2⟩)))
      · by_cases heU : e ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨heU, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨heR, heA⟩, heU⟩, heST⟩)
  have hErem_card : (E_rem1 \ U).card = remOther := by
    rw [Finset.card_sdiff_of_subset hU_sub, hU_card]
    have h1 : E_rem1.card = cs.E_rem.card - n_A := by
      rw [Finset.card_sdiff_of_subset hEA_sub, hEA_card]
    have hU_le : cs.remBudget - n_A ≤ E_rem1.card := hU_card ▸ Finset.card_le_card hU_sub
    dsimp only [E_rem1, cs, n, n_A] at h1 hother hnA_le_bud hU_le ⊢; omega
  have hE'new_card : ((E'_1 ∪ E_add).card : ℝ) ≤
      ((lt.randSteps + 1 : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
    have hle_nat : (E'_1 ∪ E_add).card ≤ cs.E'.card + n_A + A_t.card := by
      have h1 := Finset.card_union_le E'_1 E_add
      have h2 := Finset.card_union_le cs.E' E_A_rel
      have h3 : E_A_rel.card ≤ E_A.card := Finset.card_filter_le _ _
      have h4 : E_add.card ≤ A_t.card := Finset.card_le_card hEadd_sub_At
      dsimp only [E'_1, cs, n, n_A] at h1 h2 h3 h4 hEA_card ⊢; omega
    have hle_r : ((E'_1 ∪ E_add).card : ℝ) ≤
        (cs.E'.card : ℝ) + (n_A : ℝ) + (A_t.card : ℝ) := by exact_mod_cast hle_nat
    have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega)
    have h4div : 4 * (n : ℝ) * threshold n ε ≤ 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hxi_nn)
        (pow_le_one₀ h1ε.le (by linarith only [hε0]))
    have hadd12 : 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 +
        8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
        12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
    push_cast; linarith only [hE'card, hle_r, hnA_le4, hAt_8, h4div, hadd12]
  have htarget : (((E_rem1 \ U) ∩ edgesBetween G cs.S cs.T).card : ℝ) ≤ targetM :=
    (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter
      (Finset.sdiff_subset.trans Finset.sdiff_subset) Finset.Subset.rfl))).trans hAt_target
  exact goodMPCLocalTrace_pause G hgood_copy hE_rel0_sub hnp
    (Finset.union_subset (Finset.union_subset hE'sub hEA_rel_sub) hEadd_sub)
    hdisj_new hpart_new (Finset.sdiff_subset.trans Finset.sdiff_subset)
    hErem_card hE'new_card hpeak_step htarget

/-- Private helper: given a good sample batch `E_A` in `mpc_local_step_fail_le`, the conditional
failure probability across Branches 2, 3, and 4 is at most `4 / n⁶ + 1 / n⁷`. -/
private theorem mpc_local_step_given_goodEA (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hcap1 : 1 ≤ n_cap) (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hL_pos : 0 < L)
    (hnAL_le : mpcBatchSize n_cap (Fintype.card V) ε + L ≤
      fetchCap - t * (mpcBatchSize n_cap (Fintype.card V) ε + L))
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hE_rel0_cap : E_rel0.card ≤ n_cap * n_cap)
    (hfetch_lt_rem : fetchCap < remOther)
    (htarget_fetch : (2 * fetchCap : ℝ) ≤ targetM)
    (htarget_prog :
      4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (L : ℝ)) *
        (E_rel0.card : ℝ) ≤ targetM)
    (hnp : lt.cs.paused = false) (hnh : lt.cs.halted = false)
    (hSne : lt.cs.S.Nonempty) (hTne : lt.cs.T.Nonempty)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (hpA_fetch : 2 * (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (ε * (1 - ε)) ≤
      (fetchCap : ℝ))
    (h4cap : 4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2 ≤ (2 * fetchCap : ℝ))
    (hnA_le_bud : mpcBatchSize n_cap (Fintype.card V) ε ≤ lt.cs.remBudget)
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ lt.cs.E_rem)
    (hEA_card : E_A.card = mpcBatchSize n_cap (Fintype.card V) ε)
    (hnot_sm : ¬ (((E_A ∩ (lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T)).card : ℝ) <
        2 * threshold (Fintype.card V) ε ∧
        2 * (1 + ε) * threshold (Fintype.card V) ε /
          ((mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (lt.cs.E_rem.card : ℝ)) <
        ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ)))
    (hnot_lg : ¬ (2 * threshold (Fintype.card V) ε ≤
        ((E_A ∩ (lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T)).card : ℝ) ∧
        (((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) <
            (1 - ε) * ((E_A ∩ (lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T)).card : ℝ) /
              ((mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (lt.cs.E_rem.card : ℝ)) ∨
          (1 + ε) * ((E_A ∩ (lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T)).card : ℝ) /
              ((mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (lt.cs.E_rem.card : ℝ)) <
            ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ)))) :
    let cs := lt.cs
    let n := Fintype.card V
    let ξ := threshold n ε
    let n_A := mpcBatchSize n_cap n ε
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
    let E_rem1 := cs.E_rem \ E_A
    let remB1 := cs.remBudget - n_A
    let E'_1 := cs.E' ∪ E_A_rel
    ((if hrem1 : remB1 ≤ E_rem1.card then
        if (E_A_rel.card : ℝ) < 2 * ξ then
          (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
            let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
            { lt with
              cs :=
                { cs with
                  E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                  paused := true }
              randSteps := lt.randSteps + 1 }
        else
          let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
            (cs.E'.card : ℝ)
          let p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
          if hp : p_raw < 1 ∧ 0 ≤ p_raw then
            let p : I := ⟨p_raw, hp.2, hp.1.le⟩
            let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
            let est := s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
            let best := if est > cs.bestEst then (cs.S, cs.T, est)
              else (cs.bestS, cs.bestT, cs.bestEst)
            (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
              (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                (uniformStreamPMF E_rem1).map fun s₁ ↦
                  if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                    let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                    let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                    let H := H₁ ∪ H₂
                    let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                    let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
                    { cs :=
                        { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                          bestEst := best.2.2,
                          E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                          E_rem := sp.2.toFinset, remBudget := remB1 - sp.1.length,
                          peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                          paused := false, halted := false }
                      histLen := lt.histLen + 1, histS := hist.1, histT := hist.2,
                      localPeelCount := lt.localPeelCount + 1, randSteps := lt.randSteps + 1 }
                  else
                    let E_add := ((s₁.take remB1).filter fun e ↦
                      decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                    { lt with
                      cs :=
                        { cs with
                          E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
                          peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                          paused := true }
                      randSteps := lt.randSteps + 1 }
          else
            (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
              let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              { lt with
                cs :=
                  { cs with
                    E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := true }
                randSteps := lt.randSteps + 1 }
      else PMF.pure lt).toOuterMeasure
        {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
            lt'}).toReal ≤
      4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro cs n ξ n_A E_A_rel E_rem1 remB1 E'_1
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, _, _, hbud, _, hErem0, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  set A_t := cs.E_rem ∩ edgesBetween G cs.S cs.T
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hxi_ge30 : 30 ≤ ξ := by
    dsimp only [ξ]; rw [threshold_eq]
    have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hnA_pos : 0 < n_A := mpcBatchSize_pos n_cap n ε
  have hnA_le : n_A ≤ cs.E_rem.card := hnA_le_bud.trans hbud
  have hErem_pos : (0 : ℝ) < (cs.E_rem.card : ℝ) := Nat.cast_pos.2 (hnA_pos.trans_le hnA_le)
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hrel : E_A_rel = E_A ∩ A_t := by
    ext e; simp only [E_A_rel, A_t, Finset.mem_filter, Finset.mem_inter, mem_edgesBetween]
    exact ⟨fun ⟨heA, h1, h2⟩ ↦ ⟨heA, hEA_sub heA, h1, h2,
      mem_edgeFinset.1 (hErem_subG (hEA_sub heA))⟩,
      fun ⟨heA, _, h1, h2, _⟩ ↦ ⟨heA, h1, h2⟩⟩
  have hrem1 : remB1 ≤ E_rem1.card := by
    dsimp only [remB1, E_rem1]; rw [Finset.card_sdiff_of_subset hEA_sub, hEA_card]
    dsimp only [cs, n, n_A] at hbud hnA_le_bud ⊢; omega
  rw [dite_eq_left hrem1]
  have hbp_nn : (0 : ℝ) ≤ 4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 :=
    add_nonneg (div_nonneg (by norm_num) (pow_nonneg hn_pos.le 6))
      (div_nonneg (by norm_num) (pow_nonneg hn_pos.le 7))
  by_cases h2xi : (E_A_rel.card : ℝ) < 2 * ξ
  · rw [ite_eq_left h2xi]
    have hAt_le : (A_t.card : ℝ) ≤ 2 * (1 + ε) * ξ / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) := by
      by_contra hgt; exact hnot_sm ⟨hrel ▸ h2xi, lt_of_not_ge hgt⟩
    have hAt_4cap : (A_t.card : ℝ) ≤ 4 * (n_cap : ℝ) := by
      have hnA_ge : (n_cap : ℝ) * ξ ≤ (n_A : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
      have hErem_sq : (cs.E_rem.card : ℝ) ≤ (n_cap : ℝ) ^ 2 := by
        have h1 : cs.E_rem.card ≤ n_cap * n_cap :=
          (Finset.card_le_card hErem0).trans hE_rel0_cap
        rw [sq]; exact_mod_cast h1
      have hcap_pos : (0 : ℝ) < (n_cap : ℝ) := Nat.cast_pos.2 hcap1
      have hxi_pos : 0 < ξ := by linarith only [hxi_ge30]
      calc (A_t.card : ℝ)
          ≤ 2 * (1 + ε) * ξ / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) := hAt_le
        _ = 2 * (1 + ε) * ξ * (cs.E_rem.card : ℝ) / (n_A : ℝ) := by rw [div_div_eq_mul_div]
        _ ≤ 4 * ξ * (n_cap : ℝ) ^ 2 / ((n_cap : ℝ) * ξ) := by
            refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hxi_pos.le) (sq_nonneg _))
              ?_ (mul_pos hcap_pos hxi_pos) hnA_ge
            have h1 : 2 * (1 + ε) * ξ ≤ 4 * ξ := by nlinarith only [hε1, hxi_pos]
            exact mul_le_mul h1 hErem_sq (Nat.cast_nonneg _)
              (mul_nonneg (by norm_num) hxi_pos.le)
        _ = 4 * (n_cap : ℝ) := by
            rw [sq, show 4 * ξ * ((n_cap : ℝ) * (n_cap : ℝ)) = 4 * (n_cap : ℝ) * ((n_cap : ℝ) * ξ)
              by ring, mul_div_cancel_right₀ _ (mul_pos hcap_pos hxi_pos).ne']
    have hAt_8 : (A_t.card : ℝ) ≤ 8 * (n : ℝ) * ξ / (1 - ε) ^ 2 := by
      have hcap_r : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
      have hsq : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith only [hε0])
      have h1 : 4 * (n_cap : ℝ) ≤ 8 * (n : ℝ) * ξ := by nlinarith only [hcap_r, hxi_ge30, hn_pos]
      have h2 : 8 * (n : ℝ) * ξ ≤ 8 * (n : ℝ) * ξ / (1 - ε) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
        exact mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (by norm_num) hn_pos.le) (by linarith only [hxi_ge30])) hsq
      linarith only [hAt_4cap, h1, h2]
    have hAt_target : (A_t.card : ℝ) ≤ targetM := by
      have h1 : 4 * (n_cap : ℝ) ≤ 4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
        have hsq : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith only [hε0])
        nlinarith only [hsq, hxi_ge30, show (0 : ℝ) ≤ (n_cap : ℝ) from Nat.cast_nonneg _]
      linarith only [hAt_4cap, h1, h4cap, htarget_fetch]
    have hdisj0 : Disjoint ((uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
        let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        ({ lt with
          cs :=
            { cs with
              E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
              paused := true }
          randSteps := lt.randSteps + 1 } : MPCLocalTrace V)).support
        {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
          lt'} := by
      rw [Set.disjoint_left]
      intro lt' hlt' hbad
      rw [PMF.mem_support_map_iff] at hlt'
      rcases hlt' with ⟨U, hU, rfl⟩
      rcases (mem_support_uniformSubsetPMF hrem1).1 hU with ⟨hU_sub, hU_card⟩
      exact hbad (mpc_local_step_branch23_good G hε0 hε1 hn2 hgood_copy hE_rel0_sub hnp
        hpeak_step hnA_le4 hnA_le_bud hEA_sub hEA_card hU_sub hU_card hAt_8 hAt_target)
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj0, ENNReal.toReal_zero]
    exact hbp_nn
  · rw [ite_eq_right h2xi]
    have hge2xi : 2 * ξ ≤ (E_A_rel.card : ℝ) := not_lt.1 h2xi
    have hAt_bounds : (1 - ε) * (E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) ≤
          (A_t.card : ℝ) ∧
        (A_t.card : ℝ) ≤ (1 + ε) * (E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) := by
      have hnot_or : ¬ ((A_t.card : ℝ) < (1 - ε) * ((E_A ∩ A_t).card : ℝ) /
            ((n_A : ℝ) / (cs.E_rem.card : ℝ)) ∨
          (1 + ε) * ((E_A ∩ A_t).card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) <
            (A_t.card : ℝ)) :=
        fun h ↦ hnot_lg ⟨hrel ▸ hge2xi, h⟩
      rw [not_or, not_lt, not_lt, ← hrel] at hnot_or
      exact hnot_or
    set s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
      (cs.E'.card : ℝ)
    set p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
    by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
    · rw [dite_eq_left hp]
      exact mpc_local_branch4_fail_le G hc hε0 hε1 hn2 hcap1 hcap2n hL_pos hnAL_le
        hgood_copy hE_rel0_sub hnp hnh hSne hTne hpeak_step hfetch_lt_rem hnA_le4 hpA_fetch
        htarget_prog hEA_sub hEA_card hnA_le_bud hrem1 hge2xi hAt_bounds.1 hAt_bounds.2 hp
    · rw [dite_eq_right hp]
      have hs_pos : 0 < s_est := by
        have ha_pos : (0 : ℝ) < (E_A_rel.card : ℝ) := by linarith only [hge2xi, hxi_ge30]
        have h1 : 0 < (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) :=
          mul_pos (mul_pos h1ε (div_pos ha_pos (Nat.cast_pos.2 hnA_pos))) hErem_pos
        have h2 : (0 : ℝ) ≤ (cs.E'.card : ℝ) := Nat.cast_nonneg _
        dsimp only [s_est]; linarith only [h1, h2]
      have hp_nn : 0 ≤ p_raw :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hxi_ge30]))
          (mul_nonneg h1ε.le hs_pos.le)
      have hp_ge1 : 1 ≤ p_raw := not_lt.1 (fun hlt1 ↦ hp ⟨hlt1, hp_nn⟩)
      have hs_le : s_est ≤ (n_cap : ℝ) * ξ / (1 - ε) := by
        have h1 : (1 - ε) * s_est ≤ (n_cap : ℝ) * ξ := (one_le_div (mul_pos h1ε hs_pos)).1 hp_ge1
        rw [le_div_iff₀ h1ε]; linarith only [h1]
      have hAt_le_s : ((1 - ε) / (1 + ε)) * (A_t.card : ℝ) ≤ s_est := by
        have h1 : ((1 - ε) / (1 + ε)) * (A_t.card : ℝ) ≤
            (1 - ε) * ((E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ))) := by
          have hm := mul_le_mul_of_nonneg_left hAt_bounds.2 (div_nonneg h1ε.le h1p.le)
          have heq : (1 - ε) / (1 + ε) *
              ((1 + ε) * (E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ))) =
              (1 - ε) * ((E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ))) := by
            rw [mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ h1p.ne', mul_div_assoc]
          linarith only [hm, heq]
        have h2 : (1 - ε) * ((E_A_rel.card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ))) =
            (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) := by
          rw [div_div_eq_mul_div, mul_div_right_comm, ← mul_assoc]
        have h3 : (0 : ℝ) ≤ (cs.E'.card : ℝ) := Nat.cast_nonneg _
        dsimp only [s_est]; linarith only [h1, h2, h3]
      have hAt_2cap : (A_t.card : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
        have h1 : (A_t.card : ℝ) ≤ ((1 + ε) / (1 - ε)) * s_est := by
          have hm := mul_le_mul_of_nonneg_left hAt_le_s (div_nonneg h1p.le h1ε.le)
          have heq : (1 + ε) / (1 - ε) * ((1 - ε) / (1 + ε) * (A_t.card : ℝ)) =
              (A_t.card : ℝ) := by
            rw [← mul_assoc, div_mul_div_cancel₀ h1ε.ne', div_self h1p.ne', one_mul]
          linarith only [hm, heq]
        have h2 : ((1 + ε) / (1 - ε)) * s_est ≤ (1 + ε) * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
          calc ((1 + ε) / (1 - ε)) * s_est
              ≤ ((1 + ε) / (1 - ε)) * ((n_cap : ℝ) * ξ / (1 - ε)) :=
                mul_le_mul_of_nonneg_left hs_le (div_nonneg h1p.le h1ε.le)
            _ = (1 + ε) * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
                rw [div_mul_div_comm, ← sq, mul_assoc]
        have h3 : (1 + ε) * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 ≤
            2 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have hnn : 0 ≤ (n_cap : ℝ) * ξ :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith only [hxi_ge30])
          nlinarith only [hε1, hnn]
        linarith only [h1, h2, h3]
      have hAt_8 : (A_t.card : ℝ) ≤ 8 * (n : ℝ) * ξ / (1 - ε) ^ 2 := by
        have hcap_r : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
        have h1 : 2 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 ≤ 8 * (n : ℝ) * ξ / (1 - ε) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith only [hcap_r, hxi_ge30, hn_pos]
        linarith only [hAt_2cap, h1]
      have hAt_target : (A_t.card : ℝ) ≤ targetM := by
        have h1 : 2 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 ≤ 4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith only [hxi_ge30, show (0 : ℝ) ≤ (n_cap : ℝ) from Nat.cast_nonneg _]
        linarith only [hAt_2cap, h1, h4cap, htarget_fetch]
      have hdisj0 : Disjoint ((uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
          let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
          ({ lt with
            cs :=
              { cs with
                E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                paused := true }
            randSteps := lt.randSteps + 1 } : MPCLocalTrace V)).support
          {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
            lt'} := by
        rw [Set.disjoint_left]
        intro lt' hlt' hbad
        rw [PMF.mem_support_map_iff] at hlt'
        rcases hlt' with ⟨U, hU, rfl⟩
        rcases (mem_support_uniformSubsetPMF hrem1).1 hU with ⟨hU_sub, hU_card⟩
        exact hbad (mpc_local_step_branch23_good G hε0 hε1 hn2 hgood_copy hE_rel0_sub hnp
          hpeak_step hnA_le4 hnA_le_bud hEA_sub hEA_card hU_sub hU_card hAt_8 hAt_target)
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj0, ENNReal.toReal_zero]
      exact hbp_nn

/-- **Active One-Step Local Failure Bound**: on any active good local state (`¬ paused`,
`¬ halted`, `S, T` nonempty, `t < maxPeelSteps n ε`), every outcome increments `randSteps` by `1`
and fails `GoodMPCLocalTrace ... (t + 1)` with probability at most `6 / n⁶`. -/
theorem mpc_local_step_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther R r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hcap1 : 1 ≤ n_cap) (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hmem : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ))
    (hrR : r < R) (htK : t < maxPeelSteps (Fintype.card V) ε)
    (hL_eq : L = fetchCap / maxPeelSteps (Fintype.card V) ε -
      mpcBatchSize n_cap (Fintype.card V) ε)
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hE_rel0_cap : E_rel0.card ≤ n_cap * n_cap)
    (hremOther_eq : remOther = E_rel0.card - fetchCap)
    (hfetch_lt_rem : fetchCap < remOther)
    (htarget_fetch : (2 * fetchCap : ℝ) ≤ targetM)
    (htarget_prog :
      4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (L : ℝ)) *
        (E_rel0.card : ℝ) ≤ targetM)
    (hnp : lt.cs.paused = false) (hnh : lt.cs.halted = false)
    (hSne : lt.cs.S.Nonempty) (hTne : lt.cs.T.Nonempty) :
    let n := Fintype.card V
    ((mpcLocalTraceStepPMF c ε n_cap lt).toOuterMeasure
      {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
          lt'}).toReal ≤ 6 / (n : ℝ) ^ 6 ∧
    ∀ lt' ∈ (mpcLocalTraceStepPMF c ε n_cap lt).support, lt'.randSteps = lt.randSteps + 1 := by
  intro n
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, hprod, hrand, hbud, hother, hErem0, _, _,
    _, _, _, _, _, _, _, _, hE'card, _, _, _⟩
  set cs := lt.cs
  set K := maxPeelSteps n ε
  set n_A := mpcBatchSize n_cap n ε
  set A_t := cs.E_rem ∩ edgesBetween G cs.S cs.T
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hxi_ge30 : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  rcases mpc_mem_step_bounds hn2 hε0 hε1 hcap1 hcap2n hmem with
    ⟨hnA_le4, _, hL_pos_raw, hKnAL_raw, _, hpA_fetch, h4cap⟩
  have hL_pos : 0 < L := hL_eq ▸ hL_pos_raw
  have hKnAL : K * (n_A + L) ≤ fetchCap := hL_eq ▸ hKnAL_raw
  have hnAL_le : n_A + L ≤ fetchCap - t * (n_A + L) := by
    have h1 : (t + 1) * (n_A + L) ≤ K * (n_A + L) := Nat.mul_le_mul_right _ htK
    have h2 : (t + 1) * (n_A + L) = t * (n_A + L) + (n_A + L) := by ring
    omega
  have hpeel_lt_K : lt.localPeelCount < K := by
    by_contra hge
    have hge' : K ≤ lt.localPeelCount := not_lt.1 hge
    have hK_pos : 0 < K := maxPeelSteps_pos n ε
    rcases hprod with h0 | hlt_prod
    · omega
    · rcases empty_of_prod_lt_pow hε0 hge' hlt_prod with hS0 | hT0
      · exact hSne.ne_empty hS0
      · exact hTne.ne_empty hT0
  have hrand_lt : lt.randSteps < K + R := by
    simp only [hnp, Bool.false_eq_true, ↓reduceIte, add_zero] at hrand
    omega
  have hE'_le_fetch : cs.E'.card ≤ fetchCap := by
    have h1 : (cs.E'.card : ℝ) ≤ (fetchCap : ℝ) := by
      have hrl : (lt.randSteps : ℝ) ≤ ((K + R : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      calc (cs.E'.card : ℝ)
          ≤ (lt.randSteps : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := hE'card
        _ ≤ ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_right hrl
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn_pos.le) (by linarith))
                (sq_nonneg _))
        _ ≤ (fetchCap : ℝ) := hmem
    exact_mod_cast h1
  have hbud_le_fetch : cs.remBudget ≤ fetchCap := by
    have h1 : cs.E_rem.card ≤ E_rel0.card := Finset.card_le_card hErem0
    omega
  have hpeak_step : cs.E'.card + cs.remBudget ≤ 3 * fetchCap := by omega
  have hact1 : ¬ (cs.halted = true ∨ cs.paused = true) := by simp [hnp, hnh]
  have hact2 : ¬ (cs.S = ∅ ∨ cs.T = ∅) := by simp [hSne.ne_empty, hTne.ne_empty]
  by_cases hlt : cs.remBudget < n_A
  · rw [mpcLocalTraceStepPMF_of_lt_batch c ε n_cap hact1 hact2 hbud hlt]
    constructor
    · have hdisj0 : Disjoint ((uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
          let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
          ({ lt with
            cs :=
              { cs with
                E' := cs.E' ∪ E_add, E_rem := cs.E_rem \ U, remBudget := 0,
                peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                paused := true }
            randSteps := lt.randSteps + 1 } : MPCLocalTrace V)).support
          {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
            lt'} := by
        rw [Set.disjoint_left]
        intro lt' hlt' hbad
        rw [PMF.mem_support_map_iff] at hlt'
        rcases hlt' with ⟨U, hU, rfl⟩
        rcases (mem_support_uniformSubsetPMF hbud).1 hU with ⟨hU_sub, hU_card⟩
        exact hbad (mpc_local_step_branch1_good G hε0 hε1 hn2 hnAL_le hgood_copy hE_rel0_sub hnp
          hpeak_step hnA_le4 hlt hU_sub hU_card)
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj0, ENNReal.toReal_zero]
      exact div_nonneg (by norm_num) (pow_nonneg hn_pos.le 6)
    · intro lt' hlt'
      rw [PMF.mem_support_map_iff] at hlt'
      rcases hlt' with ⟨_, _, rfl⟩; rfl
  · rw [mpcLocalTraceStepPMF_of_ge_batch c ε n_cap hact1 hact2 hbud hlt]
    have hnA_le_bud : n_A ≤ cs.remBudget := le_of_not_gt hlt
    have hnA_le : n_A ≤ cs.E_rem.card := hnA_le_bud.trans hbud
    have hnA_pos : 0 < n_A := mpcBatchSize_pos n_cap n ε
    have hAt_sub : A_t ⊆ cs.E_rem := Finset.inter_subset_left
    constructor
    · let B_small : Set (Finset (V × V)) :=
        {E_A | ((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε ∧
          2 * (1 + ε) * threshold n ε / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) < (A_t.card : ℝ)}
      let B_large : Set (Finset (V × V)) :=
        {E_A | 2 * threshold n ε ≤ ((E_A ∩ A_t).card : ℝ) ∧
          ((A_t.card : ℝ) < (1 - ε) * ((E_A ∩ A_t).card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) ∨
            (1 + ε) * ((E_A ∩ A_t).card : ℝ) / ((n_A : ℝ) / (cs.E_rem.card : ℝ)) < (A_t.card : ℝ))}
      let GoodEA : Set (Finset (V × V)) := (B_small ∪ B_large)ᶜ
      have hfail_EA : ((uniformSubsetPMF cs.E_rem n_A hnA_le).toOuterMeasure GoodEAᶜ).toReal ≤
          3 / (n : ℝ) ^ 7 := by
        rw [compl_compl]
        have hu := toOuterMeasure_union_toReal_le (uniformSubsetPMF cs.E_rem n_A hnA_le)
          B_small B_large
        have h1 : ((uniformSubsetPMF cs.E_rem n_A hnA_le).toOuterMeasure B_small).toReal ≤
            1 / (n : ℝ) ^ 7 :=
          uniformSubset_inter_small_fail_le hAt_sub hnA_pos hnA_le hn2 hε0 hε1
        have h2 : ((uniformSubsetPMF cs.E_rem n_A hnA_le).toOuterMeasure B_large).toReal ≤
            2 / (n : ℝ) ^ 7 :=
          uniformSubset_inter_large_fail_le hAt_sub hnA_pos hnA_le hn2 hε0 hε1
        have hadd : (1 : ℝ) / (n : ℝ) ^ 7 + 2 / (n : ℝ) ^ 7 = 3 / (n : ℝ) ^ 7 := by ring
        linarith only [hu, h1, h2, hadd]
      have h4le2 : (4 : ℝ) / (n : ℝ) ^ 7 ≤ 2 / (n : ℝ) ^ 6 := by
        rw [div_le_div_iff₀ (pow_pos hn_pos 7) (pow_pos hn_pos 6)]
        have hpow : (n : ℝ) ^ 7 = (n : ℝ) ^ 6 * (n : ℝ) := by ring
        rw [hpow]
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith only [hn2r, pow_pos hn_pos 6]
      have hsum_le : (3 : ℝ) / (n : ℝ) ^ 7 + (4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7) ≤
          6 / (n : ℝ) ^ 6 := by
        have hadd : (3 : ℝ) / (n : ℝ) ^ 7 + (4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7) =
            4 / (n : ℝ) ^ 6 + 4 / (n : ℝ) ^ 7 := by ring
        have hadd2 : (4 : ℝ) / (n : ℝ) ^ 6 + 2 / (n : ℝ) ^ 6 = 6 / (n : ℝ) ^ 6 := by ring
        linarith only [h4le2, hadd, hadd2]
      refine (toOuterMeasure_bind_split (uniformSubsetPMF cs.E_rem n_A hnA_le) _ GoodEA
        {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1) lt'}
        (p₁ := 3 / (n : ℝ) ^ 7) (p₂ := 4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7)
        (div_nonneg (by norm_num) (pow_nonneg hn_pos.le 7))
        (add_nonneg (div_nonneg (by norm_num) (pow_nonneg hn_pos.le 6))
          (div_nonneg (by norm_num) (pow_nonneg hn_pos.le 7)))
        hfail_EA (by
          intro E_A hEA_supp hEA_good
          rcases (mem_support_uniformSubsetPMF hnA_le).1 hEA_supp with ⟨hEA_sub, hEA_card⟩
          exact mpc_local_step_given_goodEA G hc hε0 hε1 hn2 hcap1 hcap2n hL_pos hnAL_le
            hgood_copy hE_rel0_sub hE_rel0_cap hfetch_lt_rem htarget_fetch htarget_prog
            hnp hnh hSne hTne hpeak_step hnA_le4 hpA_fetch h4cap hnA_le_bud hEA_sub hEA_card
            (fun h ↦ hEA_good (Or.inl h)) (fun h ↦ hEA_good (Or.inr h)))).trans hsum_le
    · intro lt' hlt'
      rw [PMF.mem_support_bind_iff] at hlt'
      rcases hlt' with ⟨E_A, hEA_supp, hstep⟩
      rcases (mem_support_uniformSubsetPMF hnA_le).1 hEA_supp with ⟨hEA_sub, hEA_card⟩
      have hrem1 : cs.remBudget - n_A ≤ (cs.E_rem \ E_A).card := by
        rw [Finset.card_sdiff_of_subset hEA_sub, hEA_card]; omega
      rw [dite_eq_left hrem1] at hstep
      by_cases h2xi : ((E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T).card : ℝ) < 2 * threshold n ε
      · rw [ite_eq_left h2xi, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨_, _, rfl⟩; rfl
      · rw [ite_eq_right h2xi] at hstep
        set s_est := (1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T).card : ℝ) /
          (n_A : ℝ)) * (cs.E_rem.card : ℝ) + (cs.E'.card : ℝ)
        set p_raw := (n_cap : ℝ) * threshold n ε / ((1 - ε) * s_est)
        by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
        · rw [dite_eq_left hp] at hstep
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨H₁, _, x, _, s₁, _, rfl⟩
          split_ifs <;> rfl
        · rw [dite_eq_right hp, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨_, _, rfl⟩; rfl

/-- **Phase-Internal Supermartingale Bound**: running `k ≤ maxPeelSteps n ε` local steps inside
phase `r` does not increase the expected `ℝ≥0∞` local potential. -/
theorem mpc_local_run_potential_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther R r : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    [∀ t, DecidablePred (GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t)]
    (lt₀ : MPCLocalTrace V)
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hcap1 : 1 ≤ n_cap) (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hmem : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ))
    (hMδ : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (6 / (Fintype.card V : ℝ) ^ 6) ≤ 1)
    (hrR : r < R)
    (hL_eq : L = fetchCap / maxPeelSteps (Fintype.card V) ε -
      mpcBatchSize n_cap (Fintype.card V) ε)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hE_rel0_cap : E_rel0.card ≤ n_cap * n_cap)
    (hremOther_eq : remOther = E_rel0.card - fetchCap)
    (hfetch_lt_rem : fetchCap < remOther)
    (htarget_fetch : (2 * fetchCap : ℝ) ≤ targetM)
    (htarget_prog :
      4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (L : ℝ)) *
        (E_rel0.card : ℝ) ≤ targetM)
    (k : ℕ) (hk : k ≤ maxPeelSteps (Fintype.card V) ε) :
    let n := Fintype.card V
    let M := maxPeelSteps n ε + R
    let δ := ENNReal.ofReal (6 / (n : ℝ) ^ 6)
    let Φ : ℕ → MPCLocalTrace V → ℝ≥0∞ := fun t lt ↦
      if GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt then
        ((M - lt.randSteps : ℕ) : ℝ≥0∞) * δ
      else 1
    ∑' lt : MPCLocalTrace V, (mpcLocalTraceRunPMF c ε n_cap lt₀ k) lt * Φ k lt ≤ Φ 0 lt₀ := by
  intro n M δ Φ
  have hΦ_le1 : ∀ t lt, Φ t lt ≤ 1 := fun t lt ↦ by
    dsimp only [Φ]
    split_ifs
    · have hsub : M - lt.randSteps ≤ M := Nat.sub_le _ _
      calc ((M - lt.randSteps : ℕ) : ℝ≥0∞) * δ
          ≤ (M : ℝ≥0∞) * δ := mul_le_mul_left (Nat.cast_le.2 hsub) δ
        _ = ENNReal.ofReal ((M : ℝ) * (6 / (n : ℝ) ^ 6)) := by
            dsimp only [δ]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hMδ
        _ = 1 := ENNReal.ofReal_one
    · exact le_rfl
  induction k with
  | zero =>
    simp only [mpcLocalTraceRunPMF_zero]
    rw [tsum_eq_single lt₀]
    · simp only [PMF.pure_apply_self, one_mul, le_rfl]
    · intro lt hne; simp only [PMF.pure_apply, ite_eq_right hne, zero_mul]
  | succ t ih =>
    have htK : t < maxPeelSteps n ε := Nat.lt_of_succ_le hk
    rw [mpcLocalTraceRunPMF_succ]
    refine (pmf_bind_potential_le _ _ (Φ t) (Φ (t + 1)) ?_).trans (ih (Nat.le_of_succ_le hk))
    intro lt _
    by_cases hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt
    · by_cases hh : lt.cs.halted ∨ lt.cs.paused
      · have hstep : mpcLocalTraceStepPMF c ε n_cap lt = PMF.pure lt :=
          mpcLocalTraceStepPMF_of_halted_or_paused c ε n_cap hh
        rw [hstep, tsum_eq_single lt (fun y hne ↦ by simp [PMF.pure_apply, hne]),
          PMF.pure_apply_self, one_mul]
        have hgood' : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM
            (t + 1) lt := by
          rcases hgood with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
            a16, a17, a18, a19, a20, a21, a22, hprog, _⟩
          refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, ?_, fun hnp hnh _ _ ↦ by rcases hh with h1 | h2 <;> simp_all⟩
          rcases hprog with hL | ⟨hnp, hbud⟩
          · exact Or.inl hL
          · exact Or.inr ⟨hnp, (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.le_succ t))
              fetchCap).trans hbud⟩
        dsimp only [Φ]; rw [ite_eq_left hgood', ite_eq_left hgood]
      · push Not at hh
        have hnh : lt.cs.halted = false := Bool.eq_false_iff.2 hh.1
        have hnp : lt.cs.paused = false := Bool.eq_false_iff.2 hh.2
        by_cases hemp : lt.cs.S = ∅ ∨ lt.cs.T = ∅
        · let lt' : MPCLocalTrace V := { lt with cs := { lt.cs with halted := true } }
          have hstep : mpcLocalTraceStepPMF c ε n_cap lt = PMF.pure lt' :=
            mpcLocalTraceStepPMF_of_empty c ε n_cap (by simp [hnh, hnp]) hemp
          rw [hstep, tsum_eq_single lt' (fun y hne ↦ by simp [PMF.pure_apply, hne]),
            PMF.pure_apply_self, one_mul]
          have hgood' : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM
              (t + 1) lt' := by
            rcases hgood with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
              a16, a17, _, a19, a20, a21, a22, hprog, _⟩
            refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
              fun _ ↦ hemp, a19, a20, a21, a22, ?_, (fun _ h ↦ by cases h)⟩
            rcases hprog with hL | ⟨hnp', hbud⟩
            · exact Or.inl hL
            · exact Or.inr ⟨hnp', (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.le_succ t))
                fetchCap).trans hbud⟩
          dsimp only [Φ]; rw [ite_eq_left hgood', ite_eq_left hgood]
        · push Not at hemp
          have hSne : lt.cs.S.Nonempty := hemp.1
          have hTne : lt.cs.T.Nonempty := hemp.2
          rcases mpc_local_step_fail_le G hc hε0 hε1 hn2 hcap1 hcap2n hmem hrR htK hL_eq
            hgood hE_rel0_sub hE_rel0_cap hremOther_eq hfetch_lt_rem htarget_fetch htarget_prog
            hnp hnh hSne hTne with ⟨hfail_r, hinc⟩
          have hfail_e : (mpcLocalTraceStepPMF c ε n_cap lt).toOuterMeasure
              {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
                lt'} ≤ δ := by
            have hne := ne_of_lt ((pmf_toOuterMeasure_le_one
              (mpcLocalTraceStepPMF c ε n_cap lt)
              {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
                lt'}).trans_lt ENNReal.one_lt_top)
            rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hfail_r
          have hrand_lt : lt.randSteps < M := by
            have hpeel_lt : lt.localPeelCount < maxPeelSteps n ε := by
              by_contra hge
              have hge' : maxPeelSteps n ε ≤ lt.localPeelCount := not_lt.1 hge
              have hK_pos : 0 < maxPeelSteps n ε := maxPeelSteps_pos n ε
              rcases hgood.2.2.2.2.2.1 with h0 | hlt_prod
              · omega
              · rcases empty_of_prod_lt_pow hε0 hge' hlt_prod with hS0 | hT0
                · exact hSne.ne_empty hS0
                · exact hTne.ne_empty hT0
            have hrand := hgood.2.2.2.2.2.2.1
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, add_zero] at hrand
            dsimp only [M]; omega
          dsimp only [Φ]
          rw [ite_eq_left hgood]
          exact pmf_potential_step_le hrand_lt hfail_e fun lt' hlt' _ ↦ by
            rw [hinc lt' hlt']
    · dsimp only [Φ]; rw [ite_eq_right hgood]
      calc ∑' lt', mpcLocalTraceStepPMF c ε n_cap lt lt' * Φ (t + 1) lt'
          ≤ ∑' lt', mpcLocalTraceStepPMF c ε n_cap lt lt' * 1 :=
            tsum_le_tsum fun lt' ↦ mul_le_mul_right (hΦ_le1 (t + 1) lt') _
        _ = 1 := by simp only [mul_one, PMF.tsum_coe]

end MPCLocalRunAnalysis

end Papers.arxiv_2311_10924

end
