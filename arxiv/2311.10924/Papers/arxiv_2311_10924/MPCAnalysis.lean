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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MPCLocalRun
import Papers.arxiv_2311_10924.MPCLocalStep
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Unified Cross-Phase Supermartingale Analysis for MPC Theorems 5.1 and 5.2

Assembles the phase-internal supermartingale (`MPCLocalRun.lean`) and trace coupling
(`MPCTrace.lean`) into the cross-phase `ℝ≥0∞` supermartingale and unified joint guarantee
`mpc_joint_guarantee` for Theorems 5.1 and 5.2 of `arXiv:2311.10924`.

## Main results

* `Papers.arxiv_2311_10924.mpc_phase_step_potential_le`: cross-phase `ℝ≥0∞` supermartingale
  bound for `mpcPhaseTraceStepPMF`.
* `Papers.arxiv_2311_10924.mpc_joint_guarantee`: unified joint approximation, local-memory,
  round-count, and termination guarantee on `mpcRunPMF`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section MPCPhaseAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pmf_toOuterMeasure_le_one' {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a : α, s.indicator (fun x ↦ μ x) a
      ≤ ∑' a : α, μ a := tsum_le_tsum fun a ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) a
    _ = 1 := PMF.tsum_coe μ

omit [Fintype V] [DecidableEq V] in
private theorem maxDensityWithin_empty_left' (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) :
    maxDensityWithin G ∅ T = 0 := by
  have hspec := bestSubgraphWithin_spec G ∅ T
  rw [← hspec.2.2, Finset.subset_empty.1 hspec.1, density_empty_left]

omit [Fintype V] [DecidableEq V] in
private theorem maxDensityWithin_empty_right' (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    maxDensityWithin G S ∅ = 0 := by
  have hspec := bestSubgraphWithin_spec G S ∅
  rw [← hspec.2.2, Finset.subset_empty.1 hspec.2.1, density_empty_right]

/-- Private helper: deterministic pre-step (`useTwoSided` optional two-sided exact peel + history
extension) shared by `mpc_phase_step_potential_le` and `mpc_phase_final_good`. -/
private theorem mpc_phase_prestep_props (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap r : ℕ} {edgeBound : ℕ → ℝ} {tr : MPCTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgood : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound r tr)
    (hnh : tr.halted = false) :
    let pre := if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
      else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (tr.bestS, tr.bestT, tr.bestEst)
    let mid := twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)
    let h1 := appendHist tr.histLen tr.histS tr.histT mid.1 mid.2
    let h2 := appendHist (tr.histLen + 1) h1.1 h1.2 S₀ T₀
    let histLen₀ := if useTwoSided then tr.histLen + 2 else tr.histLen
    let histS₀ := if useTwoSided then h2.1 else tr.histS
    let histT₀ := if useTwoSided then h2.2 else tr.histT
    let E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    S₀ ⊆ tr.S ∧ T₀ ⊆ tr.T ∧
    0 ≤ best₀.2.2 ∧ tr.bestEst ≤ best₀.2.2 ∧ best₀.2.2 ≤ density G best₀.1 best₀.2.1 ∧
    histS₀ 0 = Finset.univ ∧ histT₀ 0 = Finset.univ ∧
    histS₀ histLen₀ = S₀ ∧ histT₀ histLen₀ = T₀ ∧
    (∀ j < histLen₀, histS₀ (j + 1) ⊆ histS₀ j ∧ histT₀ (j + 1) ⊆ histT₀ j) ∧
    (∀ j < histLen₀,
      (histT₀ (j + 1) = histT₀ j ∧
        ∀ u ∈ histS₀ j, u ∉ histS₀ (j + 1) →
          Real.sqrt c * (outDegIn G u (histT₀ j) : ℝ) ≤
            ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best₀.2.2) ∨
      (histS₀ (j + 1) = histS₀ j ∧
        ∀ v ∈ histT₀ j, v ∉ histT₀ (j + 1) →
          (1 / Real.sqrt c) * (inDegIn G (histS₀ j) v : ℝ) ≤
            ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best₀.2.2)) ∧
    E'₀ ⊆ edgesBetween G S₀ T₀ ∧ E_rel0 ⊆ edgesBetween G S₀ T₀ ∧
    Disjoint E'₀ E_rel0 ∧ E'₀ ∪ E_rel0 = edgesBetween G S₀ T₀ ∧
    (useTwoSided = true → S₀.Nonempty → T₀.Nonempty →
      ((S₀.card + T₀.card : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (1 + ε) ^ (r + 1)) := by
  intro pre S₀ T₀ d_pre best₀ mid h1 h2 histLen₀ histS₀ histT₀ E'₀ E_rel0
  rcases hgood with ⟨_, h0S, h0T, hEndS, hEndT, hsub, _, _, hE'sub, _, hdisj, hpart_f,
    hbest0, hbest_le, _, hdeg, _, _, _, _, hST_bound⟩
  have hpart := hpart_f hnh
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hγ_ge : 1 + ε ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 := by
    rw [le_div_iff₀ (pow_pos h1ε 3)]
    have h1 : (1 - ε) ^ 3 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + ε) ^ 4 := one_le_pow₀ (by linarith)
    have h3 : (1 + ε) ^ 5 = (1 + ε) * (1 + ε) ^ 4 := by ring
    nlinarith
  have hS0_sub : S₀ ⊆ tr.S := by
    cases useTwoSided
    · exact Finset.Subset.refl _
    · exact (mpcTwoSidedExactPeel_spec G hc hε0 tr.S tr.T (tr.bestS, tr.bestT)).1
  have hT0_sub : T₀ ⊆ tr.T := by
    cases useTwoSided
    · exact Finset.Subset.refl _
    · exact (mpcTwoSidedExactPeel_spec G hc hε0 tr.S tr.T (tr.bestS, tr.bestT)).2.1
  have hE'0_sub : E'₀ ⊆ edgesBetween G S₀ T₀ := fun e he ↦ by
    rcases Finset.mem_filter.1 he with ⟨h1, h2, h3⟩
    exact mem_edgesBetween.2 ⟨h2, h3, (mem_edgesBetween.1 (hE'sub h1)).2.2⟩
  have hdisj0 : Disjoint E'₀ E_rel0 :=
    hdisj.mono (Finset.filter_subset _ _) Finset.inter_subset_left
  have hpart0 : E'₀ ∪ E_rel0 = edgesBetween G S₀ T₀ := by
    refine Finset.Subset.antisymm (Finset.union_subset hE'0_sub Finset.inter_subset_right) ?_
    intro e he
    rcases mem_edgesBetween.1 he with ⟨h1, h2, h3⟩
    have he' : e ∈ edgesBetween G tr.S tr.T := mem_edgesBetween.2 ⟨hS0_sub h1, hT0_sub h2, h3⟩
    rw [← hpart, Finset.mem_union] at he'
    rcases he' with hE' | hEr
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hE', h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hEr, he⟩)
  have hbest_ge_old : tr.bestEst ≤ best₀.2.2 := by dsimp only [best₀]; split_ifs <;> linarith
  have hbest_le0 : best₀.2.2 ≤ density G best₀.1 best₀.2.1 := by
    dsimp only [best₀]; split_ifs
    · exact le_rfl
    · exact hbest_le
  refine ⟨hS0_sub, hT0_sub, hbest0.trans hbest_ge_old, hbest_ge_old, hbest_le0, ?_, ?_, ?_, ?_,
    ?_, ?_, hE'0_sub, Finset.inter_subset_right, hdisj0, hpart0, ?_⟩
  · cases useTwoSided
    · exact h0S
    · simp only [histS₀, h2, h1, ↓reduceIte, appendHist_fst_zero, h0S]
  · cases useTwoSided
    · exact h0T
    · simp only [histT₀, h2, h1, ↓reduceIte, appendHist_snd_zero, h0T]
  · cases useTwoSided
    · exact hEndS
    · simp only [histS₀, histLen₀, h2, ↓reduceIte, appendHist_fst_self]
  · cases useTwoSided
    · exact hEndT
    · simp only [histT₀, histLen₀, h2, ↓reduceIte, appendHist_snd_self]
  · cases useTwoSided
    · exact hsub
    · intro j hj
      have hspec := mpcTwoSidedExactPeel_spec G hc hε0 tr.S tr.T (tr.bestS, tr.bestT)
      have hmid : mid.1 ⊆ tr.S ∧ mid.2 ⊆ tr.T ∧ S₀ ⊆ mid.1 ∧ T₀ ⊆ mid.2 := by
        have hch := hspec.2.2.2.2.choose_spec.choose_spec
        dsimp only [mid]; rw [twoSidedMid_eq_of_pos G hc hε0]
        exact ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩
      have hj_lt : j < tr.histLen + 2 := by simpa only [histLen₀, ↓reduceIte] using hj
      simp only [histS₀, histT₀, h2, h1, ↓reduceIte]
      by_cases hj1 : j < tr.histLen
      · rw [appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
          appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
          appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega),
          appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega)]
        exact hsub j hj1
      · by_cases hj2 : j = tr.histLen
        · subst hj2
          rw [appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_self,
            appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
            appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_self,
            appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega),
            hEndS, hEndT]
          exact ⟨hmid.1, hmid.2.1⟩
        · have hj3 : j = tr.histLen + 1 := by omega
          subst hj3
          rw [appendHist_fst_self, appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_self,
            appendHist_snd_self, appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_self]
          exact ⟨hmid.2.2.1, hmid.2.2.2⟩
  · cases useTwoSided
    · intro j hj
      have heq : best₀.2.2 = tr.bestEst := by simp [best₀]
      rw [heq]; exact hdeg j hj
    · intro j hj
      have hspec := mpcTwoSidedExactPeel_spec G hc hε0 tr.S tr.T (tr.bestS, tr.bestT)
      have hch := hspec.2.2.2.2.choose_spec.choose_spec
      have hmid_eq : mid = (hspec.2.2.2.2.choose, hspec.2.2.2.2.choose_spec.choose) := by
        dsimp only [mid]; rw [twoSidedMid_eq_of_pos G hc hε0]
      have hd_le_best : d_pre ≤ best₀.2.2 := by
        dsimp only [best₀]
        by_cases hgt : d_pre > tr.bestEst
        · have hcnd : (true = true ∧ d_pre > tr.bestEst) := ⟨rfl, hgt⟩
          rw [ite_eq_left hcnd]
        · have hcnd : ¬ (true = true ∧ d_pre > tr.bestEst) := fun h ↦ hgt h.2
          rw [ite_eq_right hcnd]; linarith
      have h1_le_γ : (1 + ε) * d_pre ≤ ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best₀.2.2 :=
        calc (1 + ε) * d_pre ≤ (1 + ε) * best₀.2.2 := mul_le_mul_of_nonneg_left hd_le_best h1p.le
          _ ≤ ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best₀.2.2 :=
              mul_le_mul_of_nonneg_right hγ_ge (hbest0.trans hbest_ge_old)
      have hj_lt : j < tr.histLen + 2 := by simpa only [histLen₀, ↓reduceIte] using hj
      simp only [histS₀, histT₀, h2, h1, ↓reduceIte]
      by_cases hj1 : j < tr.histLen
      · rw [appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
          appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
          appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega),
          appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega)]
        have hfac_nn : 0 ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 :=
          div_nonneg (pow_nonneg h1p.le 5) (pow_nonneg h1ε.le 3)
        rcases hdeg j hj1 with ⟨hTeq, hu⟩ | ⟨hSeq, hv⟩
        · exact Or.inl ⟨hTeq, fun u hu1 hu2 ↦
            (hu u hu1 hu2).trans (mul_le_mul_of_nonneg_left hbest_ge_old hfac_nn)⟩
        · exact Or.inr ⟨hSeq, fun v hv1 hv2 ↦
            (hv v hv1 hv2).trans (mul_le_mul_of_nonneg_left hbest_ge_old hfac_nn)⟩
      · by_cases hj2 : j = tr.histLen
        · subst hj2
          have h12 : tr.histLen + 1 ≠ tr.histLen + 2 := by omega
          have h02 : tr.histLen ≠ tr.histLen + 2 := by omega
          have h01 : tr.histLen ≠ tr.histLen + 1 := by omega
          simp only [appendHist_fst_of_ne _ _ _ _ _ h12, appendHist_fst_of_ne _ _ _ _ _ h02,
            appendHist_fst_of_ne _ _ _ _ _ h01, appendHist_snd_of_ne _ _ _ _ _ h12,
            appendHist_snd_of_ne _ _ _ _ _ h02, appendHist_snd_of_ne _ _ _ _ _ h01,
            appendHist_fst_self, appendHist_snd_self, hEndS, hEndT, hmid_eq]
          rcases hch.2.2.2.2.1 with ⟨hTeq, hu⟩ | ⟨hSeq, hv⟩
          · exact Or.inl ⟨hTeq, fun u hu1 hu2 ↦ (hu u hu1 hu2).trans h1_le_γ⟩
          · exact Or.inr ⟨hSeq, fun v hv1 hv2 ↦ (hv v hv1 hv2).trans h1_le_γ⟩
        · have hj3 : j = tr.histLen + 1 := by omega
          subst hj3
          have h12 : tr.histLen + 1 ≠ tr.histLen + 2 := by omega
          simp only [appendHist_fst_of_ne _ _ _ _ _ h12, appendHist_snd_of_ne _ _ _ _ _ h12,
            appendHist_fst_self, appendHist_snd_self, hmid_eq]
          rcases hch.2.2.2.2.2 with ⟨hTeq, hu⟩ | ⟨hSeq, hv⟩
          · exact Or.inl ⟨hTeq, fun u hu1 hu2 ↦ (hu u hu1 hu2).trans h1_le_γ⟩
          · exact Or.inr ⟨hSeq, fun v hv1 hv2 ↦ (hv v hv1 hv2).trans h1_le_γ⟩
  · intro htwo hS0ne hT0ne
    subst htwo
    have hdrop := (mpcTwoSidedExactPeel_spec G hc hε0 tr.S tr.T (tr.bestS, tr.bestT)).2.2.2.1
      hS0ne hT0ne
    have hprev := hST_bound rfl hnh
    calc ((S₀.card + T₀.card : ℕ) : ℝ)
        ≤ ((tr.S.card + tr.T.card : ℕ) : ℝ) / (1 + ε) := hdrop.le
      _ ≤ (2 * (Fintype.card V : ℝ) / (1 + ε) ^ r) / (1 + ε) :=
          div_le_div_of_nonneg_right hprev h1p.le
      _ = 2 * (Fintype.card V : ℝ) / (1 + ε) ^ (r + 1) := by rw [div_div, ← pow_succ]

omit [Fintype V] in
/-- Private helper: Case A (`E_rel0.card ≤ 2 * fetchCap`) deterministic solve gives
`maxDensityWithin G S₀ T₀ ≤ bestFin.2.2`. -/
private theorem mpc_caseA_maxDensity_le (G : Digraph V) [DecidableRel G.Adj]
    {S₀ T₀ : Finset V} {E'₀ E_rel0 : Finset (V × V)}
    (hpart : E'₀ ∪ E_rel0 = edgesBetween G S₀ T₀) :
    let E'_fin := E'₀ ∪ E_rel0
    let sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
    density (digraphOfEdges E'_fin) sol.1 sol.2 = density G sol.1 sol.2 ∧
    maxDensityWithin G S₀ T₀ ≤ density (digraphOfEdges E'_fin) sol.1 sol.2 := by
  intro E'_fin sol
  have hdens_eq : ∀ A B : Finset V, A ⊆ S₀ → B ⊆ T₀ →
      density (digraphOfEdges E'_fin) A B = density G A B := fun A B hA hB ↦ by
    rw [density_eq_div, density_eq_div]
    have hE : edgesBetween (digraphOfEdges E'_fin) A B = edgesBetween G A B := by
      ext ⟨u, v⟩
      simp only [mem_edgesBetween, digraphOfEdges_adj, E'_fin, hpart]
      exact ⟨fun ⟨hu, hv, _, _, hG⟩ ↦ ⟨hu, hv, hG⟩,
        fun ⟨hu, hv, hG⟩ ↦ ⟨hu, hv, hA hu, hB hv, hG⟩⟩
    rw [hE]
  have hspec := bestSubgraphWithin_spec (digraphOfEdges E'_fin) S₀ T₀
  refine ⟨hdens_eq sol.1 sol.2 hspec.1 hspec.2.1, ?_⟩
  rw [hspec.2.2]
  have hspecG := bestSubgraphWithin_spec G S₀ T₀
  rw [← hspecG.2.2, ← hdens_eq _ _ hspecG.1 hspecG.2.1]
  exact density_le_maxDensityWithin hspecG.1 hspecG.2.1

/-- Private helper: Case B post-phase extraction from `GoodMPCLocalTrace ... K lt` to
`GoodMPCTrace ... (r + 1) tr'`. -/
private theorem mpc_phase_caseB_post_good (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap n_cap L remOther r : ℕ} {edgeBound : ℕ → ℝ}
    {S₀ T₀ : Finset V} {E_rel0 : Finset (V × V)} {rounds0 : ℕ}
    (hε0 : 0 < ε) (hrounds_prev : rounds0 ≤ (if useTwoSided then 13 else 5) * r)
    (hST0 : useTwoSided = true →
      ((S₀.card + T₀.card : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (1 + ε) ^ (r + 1))
    {lt : MPCLocalTrace V} {s : List (V × V)}
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0
      (max (edgeBound (r + 1)) (2 * (fetchCap : ℝ))) (maxPeelSteps (Fintype.card V) ε) lt)
    (hSsub : lt.cs.S ⊆ S₀) (hTsub : lt.cs.T ⊆ T₀)
    (hsf : s.toFinset = lt.cs.E_rem) :
    GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (r + 1)
      { S := lt.cs.S, T := lt.cs.T, bestS := lt.cs.bestS, bestT := lt.cs.bestT,
        bestEst := lt.cs.bestEst, E' := lt.cs.E',
        E_rel := (s.drop lt.cs.remBudget).toFinset ∩ edgesBetween G lt.cs.S lt.cs.T,
        roundsUsed := rounds0 + (if useTwoSided then 13 else 5),
        peakLocalEdges := lt.cs.peakLocalEdges, halted := lt.cs.halted,
        histLen := lt.histLen, histS := lt.histS, histT := lt.histT,
        localPeelCount := lt.localPeelCount, randSteps := lt.randSteps, phaseCount := r + 1 } := by
  rcases hgood with ⟨h0S, h0T, hEndS, hEndT, hsub, hprod, hrand, _, _, _, _, _,
    hE'sub, hdisj, hpart, hbest0, hbest_le, hhalt, hpaused, hdeg, hE'card, hpeak, hprog, hKpeel⟩
  have hdrop_sub : (s.drop lt.cs.remBudget).toFinset ⊆ lt.cs.E_rem := fun e he ↦
    hsf ▸ List.mem_toFinset.2 (List.mem_of_mem_drop (List.mem_toFinset.1 he))
  have hrand' : lt.randSteps ≤ lt.localPeelCount + (r + 1) := by
    split_ifs at hrand <;> omega
  have hrounds' : rounds0 + (if useTwoSided then 13 else 5) ≤
      (if useTwoSided then 13 else 5) * (r + 1) := by
    cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds_prev ⊢ <;> omega
  have hcase_nh : lt.cs.halted = false → lt.cs.paused = true ∨ (lt.cs.S = ∅ ∨ lt.cs.T = ∅) := by
    intro hnh
    by_cases hp : lt.cs.paused = true
    · exact Or.inl hp
    · right
      have hnp : lt.cs.paused = false := Bool.eq_false_iff.2 hp
      by_contra hne; push Not at hne
      have hK_le : maxPeelSteps (Fintype.card V) ε ≤ lt.localPeelCount :=
        hKpeel hnp hnh hne.1 hne.2
      have hK_pos : 0 < maxPeelSteps (Fintype.card V) ε := maxPeelSteps_pos _ _
      rcases hprod with h0 | hlt_prod
      · omega
      · rcases empty_of_prod_lt_pow hε0 hK_le hlt_prod with hS0 | hT0
        · exact hne.1.ne_empty hS0
        · exact hne.2.ne_empty hT0
  refine ⟨rfl, h0S, h0T, hEndS, hEndT, hsub, hprod, hrand', hE'sub, Finset.inter_subset_right,
    hdisj.mono_right (Finset.inter_subset_left.trans hdrop_sub), ?_, hbest0, hbest_le, ?_, hdeg,
    fun _ ↦ hE'card, hpeak, hrounds', ?_, ?_⟩
  · intro hnh
    rcases hcase_nh hnh with hp | hemp
    · rw [hpaused hp, List.drop_zero, hsf]; exact hpart
    · have he : edgesBetween G lt.cs.S lt.cs.T = ∅ := by
        rcases hemp with hS0 | hT0
        · rw [hS0, edgesBetween_empty_left]
        · rw [hT0, edgesBetween_empty_right]
      rw [he] at hE'sub ⊢
      rw [Finset.subset_empty.1 hE'sub, Finset.inter_empty, Finset.union_empty]
  · intro hh
    rcases hhalt hh with hS0 | hT0
    · rw [hS0, maxDensityWithin_empty_left']; exact hbest0
    · rw [hT0, maxDensityWithin_empty_right']; exact hbest0
  · intro hnh
    rcases hcase_nh hnh with hp | hemp
    · rw [hpaused hp, List.drop_zero, hsf]
      rcases hprog with hle | ⟨hnp, _⟩
      · rcases le_max_iff.1 hle with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by exact_mod_cast h2)
      · rw [hp] at hnp; cases hnp
    · right
      have he : edgesBetween G lt.cs.S lt.cs.T = ∅ := by
        rcases hemp with hS0 | hT0
        · rw [hS0, edgesBetween_empty_left]
        · rw [hT0, edgesBetween_empty_right]
      rw [he, Finset.inter_empty, Finset.card_empty]; exact Nat.zero_le _
  · intro htwo _
    have hle : ((lt.cs.S.card + lt.cs.T.card : ℕ) : ℝ) ≤ ((S₀.card + T₀.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add (Finset.card_le_card hSsub) (Finset.card_le_card hTsub)
    exact hle.trans (hST0 htwo)

/-- Private helper: Case A (`E_rel0.card ≤ 2 * fetchCap`) deterministic good-trace transition
shared between `mpc_phase_step_potential_le` and `mpc_phase_final_good`. -/
private theorem mpc_phase_caseA_good (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap r : ℕ} {edgeBound : ℕ → ℝ} {tr : MPCTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgood : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound r tr)
    (hnh : tr.halted = false)
    (hE'_le_fetch : tr.E'.card ≤ fetchCap)
    (hsmall : (tr.E_rel ∩ edgesBetween G
      (if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
        else ((tr.S, tr.T), (tr.bestS, tr.bestT))).1.1
      (if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
        else ((tr.S, tr.T), (tr.bestS, tr.bestT))).1.2).card ≤ 2 * fetchCap) :
    let pre := if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
      else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (tr.bestS, tr.bestT, tr.bestEst)
    let mid := twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)
    let h1 := appendHist tr.histLen tr.histS tr.histT mid.1 mid.2
    let h2 := appendHist (tr.histLen + 1) h1.1 h1.2 S₀ T₀
    let histLen₀ := if useTwoSided then tr.histLen + 2 else tr.histLen
    let histS₀ := if useTwoSided then h2.1 else tr.histS
    let histT₀ := if useTwoSided then h2.2 else tr.histT
    let E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    let E'_fin := E'₀ ∪ E_rel0
    let sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
    let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
    let bestFin := if d_sol > best₀.2.2 then (sol.1, sol.2, d_sol) else best₀
    GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (r + 1)
      { S := S₀, T := T₀, bestS := bestFin.1, bestT := bestFin.2.1, bestEst := bestFin.2.2,
        E' := E'_fin, E_rel := ∅,
        roundsUsed := tr.roundsUsed + (if useTwoSided then 13 else 5),
        peakLocalEdges := max tr.peakLocalEdges (E'₀.card + E_rel0.card),
        halted := true, histLen := histLen₀, histS := histS₀, histT := histT₀,
        localPeelCount := tr.localPeelCount, randSteps := tr.randSteps,
        phaseCount := tr.phaseCount + 1 } := by
  intro pre S₀ T₀ d_pre best₀ mid h1 h2 histLen₀ histS₀ histT₀ E'₀ E_rel0 E'_fin sol d_sol bestFin
  have hgood_copy := hgood
  rcases hgood with ⟨hph, _, _, _, _, _, hprod, hrand, _, _, _, _, _, _, _, _, _, hpeak,
    hrounds, _, _⟩
  rcases mpc_phase_prestep_props G useTwoSided hc hε0 hε1 hgood_copy hnh with
    ⟨hS0_sub, hT0_sub, hbest0', _, hbest_le0, h0S0, h0T0, hEndS0, hEndT0, hsub0, hdeg0,
      _, _, _, hpart0, _⟩
  rcases mpc_caseA_maxDensity_le G hpart0 with ⟨hsol_dens, hsol_max⟩
  have hE'0_le : E'₀.card ≤ tr.E'.card := Finset.card_filter_le _ _
  have hprod0 : tr.localPeelCount = 0 ∨
      ((S₀.card * T₀.card : ℕ) : ℝ) <
        (Fintype.card V : ℝ) ^ 2 / (1 + ε) ^ tr.localPeelCount :=
    hprod.imp_right fun hlt ↦
      (Nat.cast_le.2 (Nat.mul_le_mul (Finset.card_le_card hS0_sub)
        (Finset.card_le_card hT0_sub))).trans_lt hlt
  have hbf_ge : best₀.2.2 ≤ bestFin.2.2 := by dsimp only [bestFin]; split_ifs <;> linarith
  have hbf_sol : d_sol ≤ bestFin.2.2 := by dsimp only [bestFin]; split_ifs <;> linarith
  have hbf_le : bestFin.2.2 ≤ density G bestFin.1 bestFin.2.1 := by
    dsimp only [bestFin]; split_ifs
    · exact hsol_dens.le
    · exact hbest_le0
  have hdegFin : ∀ j < histLen₀,
      (histT₀ (j + 1) = histT₀ j ∧ ∀ u ∈ histS₀ j, u ∉ histS₀ (j + 1) →
        Real.sqrt c * (outDegIn G u (histT₀ j) : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * bestFin.2.2) ∨
      (histS₀ (j + 1) = histS₀ j ∧ ∀ v ∈ histT₀ j, v ∉ histT₀ (j + 1) →
        (1 / Real.sqrt c) * (inDegIn G (histS₀ j) v : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * bestFin.2.2) := fun j hj ↦ by
    have hfac_nn : 0 ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 :=
      div_nonneg (pow_nonneg (by linarith) 5) (pow_nonneg (by linarith) 3)
    rcases hdeg0 j hj with ⟨ha, hu⟩ | ⟨ha, hv⟩
    · exact Or.inl ⟨ha, fun u hu1 hu2 ↦
        (hu u hu1 hu2).trans (mul_le_mul_of_nonneg_left hbf_ge hfac_nn)⟩
    · exact Or.inr ⟨ha, fun v hv1 hv2 ↦
        (hv v hv1 hv2).trans (mul_le_mul_of_nonneg_left hbf_ge hfac_nn)⟩
  refine ⟨by dsimp only; omega, h0S0, h0T0, hEndS0, hEndT0, hsub0, hprod0,
    by dsimp only; omega, hpart0.subset, Finset.empty_subset _, Finset.disjoint_empty_right _,
    (fun h ↦ by cases h), hbest0'.trans hbf_ge, hbf_le, fun _ ↦ hsol_max.trans hbf_sol, hdegFin,
    (fun h ↦ by cases h),
    max_le hpeak ((Nat.add_le_add (hE'0_le.trans hE'_le_fetch) hsmall).trans (by omega)), ?_,
    (fun h ↦ by cases h),
    (fun _ h ↦ by cases h)⟩
  dsimp only
  cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega

/-- **Cross-Phase Supermartingale Bound**: one distributed MPC phase does not increase the
expected `ℝ≥0∞` global potential. -/
theorem mpc_phase_step_potential_le (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap R r : ℕ} {edgeBound : ℕ → ℝ}
    [∀ k, DecidablePred (GoodMPCTrace G useTwoSided c ε fetchCap edgeBound k)]
    (tr : MPCTrace V)
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) (hrR : r < R)
    (hmem : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ))
    (hMδ : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (6 / (Fintype.card V : ℝ) ^ 6) ≤ 1)
    (he_step :
      let capBound : ℝ := if useTwoSided then 2 * (Fintype.card V : ℝ) / (1 + ε) ^ (r + 1)
        else (Fintype.card V : ℝ)
      (12 * (maxPeelSteps (Fintype.card V) ε : ℝ) * capBound *
        threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r ≤
        edgeBound (r + 1)) :
    let n := Fintype.card V
    let M := maxPeelSteps n ε + R
    let δ := ENNReal.ofReal (6 / (n : ℝ) ^ 6)
    let Φ : ℕ → MPCTrace V → ℝ≥0∞ := fun k tr' ↦
      if GoodMPCTrace G useTwoSided c ε fetchCap edgeBound k tr' then
        ((M - tr'.randSteps : ℕ) : ℝ≥0∞) * δ
      else 1
    ∑' tr' : MPCTrace V, mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * Φ (r + 1) tr' ≤
      Φ r tr := by
  classical
  intro n M δ Φ
  have hΦ_le1 : ∀ k tr', Φ k tr' ≤ 1 := fun k tr' ↦ by
    dsimp only [Φ]
    split_ifs
    · calc ((M - tr'.randSteps : ℕ) : ℝ≥0∞) * δ
          ≤ (M : ℝ≥0∞) * δ := mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le _ _)) δ
        _ = ENNReal.ofReal ((M : ℝ) * (6 / (n : ℝ) ^ 6)) := by
            dsimp only [δ]; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hMδ
        _ = 1 := ENNReal.ofReal_one
    · exact le_rfl
  by_cases hgood : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound r tr
  · have hgood_copy := hgood
    rcases hgood with ⟨hph, h0S, h0T, hEndS, hEndT, hsub, hprod, hrand, hE'sub, hErel_sub,
      hdisj, _, hbest0, hbest_le, hmax_end, hdeg, hE'card_f, hpeak, hrounds, hErel_bd_f, _⟩
    by_cases hh : tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅
    · rw [mpcPhaseTraceStepPMF_of_halted_or_empty G useTwoSided c ε fetchCap hh]
      let tr' : MPCTrace V := { tr with halted := true, phaseCount := tr.phaseCount + 1 }
      rw [tsum_eq_single tr' (fun y hne ↦ by rw [PMF.pure_apply, ite_eq_right hne, zero_mul]),
        PMF.pure_apply_self, one_mul]
      have hgood' : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (r + 1) tr' := by
        refine ⟨by simp [tr', hph], h0S, h0T, hEndS, hEndT, hsub, hprod,
          by dsimp only [tr']; omega, hE'sub, hErel_sub, hdisj, (fun h ↦ by cases h), hbest0,
          hbest_le, ?_, hdeg, (fun h ↦ by cases h), hpeak,
          hrounds.trans (Nat.mul_le_mul_left _ (Nat.le_succ r)),
          (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
        intro _
        rcases hh with hh1 | hS0 | hT0
        · exact hmax_end hh1
        · rw [hS0, maxDensityWithin_empty_left']; exact hbest0
        · rw [hT0, maxDensityWithin_empty_right']; exact hbest0
      dsimp only [Φ]; rw [ite_eq_left hgood', ite_eq_left hgood_copy]
    · rw [mpcPhaseTraceStepPMF_of_active G useTwoSided c ε fetchCap hh]
      push Not at hh
      have hnh : tr.halted = false := Bool.eq_false_iff.2 hh.1
      have hSne : tr.S.Nonempty := hh.2.1
      have hTne : tr.T.Nonempty := hh.2.2
      have hE'_le_fetch : tr.E'.card ≤ fetchCap := by
        have hpeel_lt : tr.localPeelCount < maxPeelSteps n ε := by
          by_contra hge
          have hge' : maxPeelSteps n ε ≤ tr.localPeelCount := not_lt.1 hge
          have hK_pos : 0 < maxPeelSteps n ε := maxPeelSteps_pos n ε
          rcases hprod with h0 | hlt_prod
          · omega
          · rcases empty_of_prod_lt_pow hε0 hge' hlt_prod with hS0 | hT0
            · exact hSne.ne_empty hS0
            · exact hTne.ne_empty hT0
        have h1 : (tr.E'.card : ℝ) ≤ (fetchCap : ℝ) := by
          have hrl : (tr.randSteps : ℝ) ≤ ((maxPeelSteps n ε + R : ℕ) : ℝ) :=
            Nat.cast_le.2 (by omega)
          calc (tr.E'.card : ℝ)
              ≤ (tr.randSteps : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := hE'card_f hnh
            _ ≤ ((maxPeelSteps n ε + R : ℕ) : ℝ) *
                  (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
                mul_le_mul_of_nonneg_right hrl (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                  (Nat.cast_nonneg _)) (threshold_nonneg (by omega))) (sq_nonneg _))
            _ ≤ (fetchCap : ℝ) := hmem
        exact_mod_cast h1
      rcases mpc_phase_prestep_props G useTwoSided hc hε0 hε1 hgood_copy hnh with
        ⟨hS0_sub, hT0_sub, hbest0', _, hbest_le0, h0S0, h0T0, hEndS0, hEndT0, hsub0, hdeg0,
          hE'0_sub, hErel0_sub, hdisj0, hpart0, hST0⟩
      set pre := if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
        else ((tr.S, tr.T), (tr.bestS, tr.bestT))
      set S₀ := pre.1.1
      set T₀ := pre.1.2
      set d_pre := density G pre.2.1 pre.2.2
      set best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
        else (tr.bestS, tr.bestT, tr.bestEst)
      set mid := twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)
      set h1 := appendHist tr.histLen tr.histS tr.histT mid.1 mid.2
      set h2 := appendHist (tr.histLen + 1) h1.1 h1.2 S₀ T₀
      set histLen₀ := if useTwoSided then tr.histLen + 2 else tr.histLen
      set histS₀ := if useTwoSided then h2.1 else tr.histS
      set histT₀ := if useTwoSided then h2.2 else tr.histT
      set E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
      set E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
      have hE'0_le : E'₀.card ≤ tr.E'.card := Finset.card_filter_le _ _
      have hprod0 : tr.localPeelCount = 0 ∨
          ((S₀.card * T₀.card : ℕ) : ℝ) < (n : ℝ) ^ 2 / (1 + ε) ^ tr.localPeelCount :=
        hprod.imp_right fun hlt ↦
          (Nat.cast_le.2 (Nat.mul_le_mul (Finset.card_le_card hS0_sub)
            (Finset.card_le_card hT0_sub))).trans_lt hlt
      by_cases hemp : S₀ = ∅ ∨ T₀ = ∅
      · rw [ite_eq_left hemp]
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
        have hgood' : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (r + 1)
            { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
              E' := E'₀, E_rel := E_rel0,
              roundsUsed := tr.roundsUsed + (if useTwoSided then 8 else 0),
              peakLocalEdges := max tr.peakLocalEdges E'₀.card, halted := true,
              histLen := histLen₀, histS := histS₀, histT := histT₀,
              localPeelCount := tr.localPeelCount, randSteps := tr.randSteps,
              phaseCount := tr.phaseCount + 1 } := by
          refine ⟨by dsimp only; omega, h0S0, h0T0, hEndS0, hEndT0, hsub0, hprod0,
            by dsimp only; omega, hE'0_sub, hErel0_sub, hdisj0, (fun h ↦ by cases h), hbest0',
            hbest_le0, ?_, hdeg0, (fun h ↦ by cases h),
            max_le hpeak ((hE'0_le.trans hE'_le_fetch).trans (by omega)), ?_,
            (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
          · intro _
            dsimp only
            rcases hemp with hS0 | hT0
            · rw [hS0, maxDensityWithin_empty_left']; exact hbest0'
            · rw [hT0, maxDensityWithin_empty_right']; exact hbest0'
          · dsimp only
            cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega
        dsimp only [Φ]; rw [ite_eq_left hgood', ite_eq_left hgood_copy]
      · rw [ite_eq_right hemp]
        push Not at hemp
        have hS0ne : S₀.Nonempty := hemp.1
        have hT0ne : T₀.Nonempty := hemp.2
        by_cases hsmall : E_rel0.card ≤ 2 * fetchCap
        · rw [ite_eq_left hsmall]
          simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
          have hgood' := mpc_phase_caseA_good G useTwoSided hc hε0 hε1 hgood_copy hnh
            hE'_le_fetch hsmall
          dsimp only [Φ]; rw [ite_eq_left hgood', ite_eq_left hgood_copy]
        · rw [ite_eq_right hsmall]
          set n_cap := if useTwoSided then S₀.card + T₀.card else n
          set L := fetchCap / maxPeelSteps n ε - mpcBatchSize n_cap n ε
          set remOther := E_rel0.card - fetchCap
          set targetM := max (edgeBound (r + 1)) (2 * (fetchCap : ℝ))
          have hcap1 : 1 ≤ n_cap := by
            cases useTwoSided
            · simp only [n_cap, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [n_cap, ↓reduceIte]
              exact Nat.le_add_right_of_le hS0ne.card_pos
          have hcap2n : n_cap ≤ 2 * n := by
            cases useTwoSided
            · simp only [n_cap, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [n_cap, ↓reduceIte]
              have hS := Finset.card_le_univ S₀; have hT := Finset.card_le_univ T₀; omega
          have hErel0_subG : E_rel0 ⊆ edgeFinset G :=
            hErel0_sub.trans (edgesBetween_subset_edgeFinset G S₀ T₀)
          have hS0_le_cap : S₀.card ≤ n_cap := by
            cases useTwoSided
            · exact Finset.card_le_univ S₀
            · exact Nat.le_add_right _ _
          have hT0_le_cap : T₀.card ≤ n_cap := by
            cases useTwoSided
            · exact Finset.card_le_univ T₀
            · exact Nat.le_add_left _ _
          have hErel0_cap : E_rel0.card ≤ n_cap * n_cap := by
            have h1 : E_rel0.card ≤ (edgesBetween G S₀ T₀).card := Finset.card_le_card hErel0_sub
            have h2 : (edgesBetween G S₀ T₀).card ≤ S₀.card * T₀.card := by
              have hsub_p : edgesBetween G S₀ T₀ ⊆ S₀ ×ˢ T₀ := fun e he ↦ by
                rcases mem_edgesBetween.1 he with ⟨ha, hb, _⟩; exact Finset.mem_product.2 ⟨ha, hb⟩
              exact (Finset.card_le_card hsub_p).trans_eq (Finset.card_product S₀ T₀)
            exact (h1.trans h2).trans (Nat.mul_le_mul hS0_le_cap hT0_le_cap)
          have hErel0_bd : (E_rel0.card : ℝ) ≤ edgeBound r := by
            have h1 : E_rel0.card ≤ tr.E_rel.card := Finset.card_le_card Finset.inter_subset_left
            rcases hErel_bd_f hnh with hle | h2f
            · exact (Nat.cast_le.2 h1).trans hle
            · exfalso; omega
          rcases mpc_mem_step_bounds hn2 hε0 hε1 hcap1 hcap2n hmem with
            ⟨_, _, hL_pos, _, hL_lb, _, _⟩
          have hcap_le_bd : (n_cap : ℝ) ≤
              if useTwoSided then 2 * (n : ℝ) / (1 + ε) ^ (r + 1) else (n : ℝ) := by
            cases useTwoSided
            · simp only [n_cap, Bool.false_eq_true, ↓reduceIte, le_rfl]
            · simp only [n_cap, ↓reduceIte]
              exact hST0 rfl hS0ne hT0ne
          have htarget_prog : 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) *
              (E_rel0.card : ℝ) ≤ targetM := by
            have h1ε : 0 < 1 - ε := by linarith
            have hK_pos : (0 : ℝ) < (maxPeelSteps n ε : ℝ) :=
              Nat.cast_pos.2 (maxPeelSteps_pos n ε)
            have hf_pos : (0 : ℝ) < (fetchCap : ℝ) := by
              have : 0 < fetchCap := by
                have hL0 : 0 < fetchCap / maxPeelSteps n ε := by dsimp only [n]; omega
                exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hL0
              exact Nat.cast_pos.2 this
            have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
            have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega)
            have h1 : 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) ≤
                12 * (maxPeelSteps n ε : ℝ) * (n_cap : ℝ) * threshold n ε /
                  ((1 - ε) ^ 2 * (fetchCap : ℝ)) := by
              have hden_le : (1 - ε) ^ 2 * ((fetchCap : ℝ) / (3 * (maxPeelSteps n ε : ℝ))) ≤
                  (1 - ε) ^ 2 * (L : ℝ) := mul_le_mul_of_nonneg_left hL_lb (sq_nonneg _)
              have hdiv := div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (Nat.cast_nonneg n_cap))
                  hxi_nn)
                (mul_pos (sq_pos_of_pos h1ε)
                  (div_pos hf_pos (mul_pos (by norm_num) hK_pos))) hden_le
              have heq : 4 * (n_cap : ℝ) * threshold n ε /
                  ((1 - ε) ^ 2 * ((fetchCap : ℝ) / (3 * (maxPeelSteps n ε : ℝ)))) =
                  12 * (maxPeelSteps n ε : ℝ) * (n_cap : ℝ) * threshold n ε /
                    ((1 - ε) ^ 2 * (fetchCap : ℝ)) := by
                field_simp [h1ε.ne', hf_pos.ne', hK_pos.ne']; ring
              linarith only [hdiv, heq]
            have h2 : 12 * (maxPeelSteps n ε : ℝ) * (n_cap : ℝ) * threshold n ε /
                ((1 - ε) ^ 2 * (fetchCap : ℝ)) ≤
                12 * (maxPeelSteps n ε : ℝ) *
                  (if useTwoSided then 2 * (n : ℝ) / (1 + ε) ^ (r + 1) else (n : ℝ)) *
                  threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) hf_pos.le)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcap_le_bd (mul_nonneg (by norm_num) hK_pos.le)) hxi_nn
            have h3 : (12 * (maxPeelSteps n ε : ℝ) *
                (if useTwoSided then 2 * (n : ℝ) / (1 + ε) ^ (r + 1) else (n : ℝ)) *
                threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))) * (E_rel0.card : ℝ) ≤
                edgeBound (r + 1) := by
              have hcoeff_nn : 0 ≤ 12 * (maxPeelSteps n ε : ℝ) *
                  (if useTwoSided then 2 * (n : ℝ) / (1 + ε) ^ (r + 1) else (n : ℝ)) *
                  threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ)) :=
                (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hxi_nn)
                  (mul_nonneg (sq_nonneg _) hL_pos_r.le)).trans (h1.trans h2)
              exact (mul_le_mul_of_nonneg_left hErel0_bd hcoeff_nn).trans he_step
            have h4 : 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) *
                (E_rel0.card : ℝ) ≤ edgeBound (r + 1) :=
              (mul_le_mul_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg _)).trans h3
            exact h4.trans (le_max_left _ _)
          let lt₀ : MPCLocalTrace V :=
            { cs :=
                { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
                  E' := E'₀, E_rem := E_rel0, remBudget := fetchCap,
                  peakLocalEdges := max tr.peakLocalEdges (E'₀.card + fetchCap),
                  paused := false, halted := false }
              histLen := histLen₀, histS := histS₀, histT := histT₀,
              localPeelCount := tr.localPeelCount, randSteps := tr.randSteps }
          let Φ_loc : ℕ → MPCLocalTrace V → ℝ≥0∞ := fun t lt ↦
            if GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt then
              ((M - lt.randSteps : ℕ) : ℝ≥0∞) * δ
            else 1
          have hlt0_good : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0
              targetM 0 lt₀ := by
            refine ⟨h0S0, h0T0, hEndS0, hEndT0, hsub0, hprod0, by simp [lt₀, hrand],
              by dsimp only [lt₀]; omega, rfl, Finset.Subset.refl _, hS0_le_cap, hT0_le_cap,
              hE'0_sub, hdisj0, by rw [Finset.inter_eq_left.2 hErel0_sub]; exact hpart0,
              hbest0', hbest_le0, (fun h ↦ by cases h), (fun h ↦ by cases h), hdeg0,
              (Nat.cast_le.2 hE'0_le).trans (hE'card_f hnh),
              max_le hpeak (by omega),
              Or.inr ⟨rfl, by simp [lt₀]⟩, fun _ _ _ _ ↦ Nat.zero_le _⟩
          have hrun := mpc_local_run_potential_le G lt₀ hc hε0 hε1 hn2 hcap1 hcap2n hmem hMδ hrR
            rfl hErel0_subG hErel0_cap rfl (by omega) (le_max_right _ _) htarget_prog
            (maxPeelSteps n ε) le_rfl
          let fPost : MPCLocalTrace V → List (V × V) → MPCTrace V := fun lt s ↦
            { S := lt.cs.S, T := lt.cs.T, bestS := lt.cs.bestS, bestT := lt.cs.bestT,
              bestEst := lt.cs.bestEst, E' := lt.cs.E',
              E_rel := (s.drop lt.cs.remBudget).toFinset ∩ edgesBetween G lt.cs.S lt.cs.T,
              roundsUsed := tr.roundsUsed + (if useTwoSided then 13 else 5),
              peakLocalEdges := lt.cs.peakLocalEdges, halted := lt.cs.halted,
              histLen := lt.histLen, histS := lt.histS, histT := lt.histT,
              localPeelCount := lt.localPeelCount, randSteps := lt.randSteps,
              phaseCount := tr.phaseCount + 1 }
          have hbind := pmf_bind_potential_le
            (mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps n ε))
            (fun lt ↦ (uniformStreamPMF lt.cs.E_rem).map (fPost lt))
            (Φ_loc (maxPeelSteps n ε)) (Φ (r + 1)) (by
              intro lt hlt_supp
              by_cases hlt_good : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0
                  targetM (maxPeelSteps n ε) lt
              · have hsub_lt := mpcLocalTraceRunPMF_subset c ε n_cap lt₀ (maxPeelSteps n ε)
                  lt hlt_supp
                have hmap : ∀ tr' ∈ ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)).support,
                    Φ (r + 1) tr' ≤ Φ_loc (maxPeelSteps n ε) lt := by
                  intro tr' htr'
                  rw [PMF.mem_support_map_iff] at htr'
                  rcases htr' with ⟨s, hs, rfl⟩
                  rcases (mem_support_uniformStreamPMF lt.cs.E_rem).1 hs with ⟨_, hsf⟩
                  have hg' := mpc_phase_caseB_post_good G useTwoSided hε0 hrounds
                    (fun htwo ↦ hST0 htwo hS0ne hT0ne) hlt_good hsub_lt.1 hsub_lt.2 hsf
                  dsimp only [Φ, Φ_loc, fPost]
                  simp only [hph]
                  rw [ite_eq_left hg', ite_eq_left hlt_good]
                calc ∑' tr', ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)) tr' * Φ (r + 1) tr'
                    ≤ ∑' tr', ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)) tr' *
                        Φ_loc (maxPeelSteps n ε) lt := by
                      refine tsum_le_tsum fun tr' ↦ ?_
                      by_cases hmem' : tr' ∈
                          ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)).support
                      · exact mul_le_mul_right (hmap tr' hmem') _
                      · rw [(PMF.apply_eq_zero_iff _ _).2 hmem', zero_mul, zero_mul]
                  _ = Φ_loc (maxPeelSteps n ε) lt := by
                      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              · dsimp only [Φ_loc]; rw [ite_eq_right hlt_good]
                calc ∑' tr', ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)) tr' * Φ (r + 1) tr'
                    ≤ ∑' tr', ((uniformStreamPMF lt.cs.E_rem).map (fPost lt)) tr' * 1 :=
                      tsum_le_tsum fun tr' ↦ mul_le_mul_right (hΦ_le1 (r + 1) tr') _
                  _ = 1 := by simp only [mul_one, PMF.tsum_coe])
          calc ∑' tr', ((mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps n ε)).bind
                  fun lt ↦ (uniformStreamPMF lt.cs.E_rem).map (fPost lt)) tr' * Φ (r + 1) tr'
              ≤ ∑' lt, (mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps n ε)) lt *
                  Φ_loc (maxPeelSteps n ε) lt := hbind
            _ ≤ Φ_loc 0 lt₀ := hrun
            _ = Φ r tr := by
                dsimp only [Φ_loc, Φ, lt₀]; rw [ite_eq_left hlt0_good, ite_eq_left hgood_copy]
  · dsimp only [Φ]; rw [ite_eq_right hgood]
    calc ∑' tr', mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * Φ (r + 1) tr'
        ≤ ∑' tr', mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * 1 :=
          tsum_le_tsum fun tr' ↦ mul_le_mul_right (hΦ_le1 (r + 1) tr') _
      _ = 1 := by simp only [mul_one, PMF.tsum_coe]

/-- Private helper: once `edgeBound (R - 1) ≤ 2 * fetchCap`, the final phase `R - 1 → R` is
deterministic on any `GoodMPCTrace` and guarantees `GoodMPCTrace ... R tr' ∧ tr'.halted = true`. -/
private theorem mpc_phase_final_good (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap R : ℕ} {edgeBound : ℕ → ℝ} {tr : MPCTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) (hR1 : 1 ≤ R)
    (hmem : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ))
    (he_end : edgeBound (R - 1) ≤ (2 * fetchCap : ℝ))
    (hgood : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (R - 1) tr) :
    ∀ tr' ∈ (mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr).support,
      GoodMPCTrace G useTwoSided c ε fetchCap edgeBound R tr' ∧ tr'.halted = true := by
  intro tr' htr'
  have hR_eq : (R - 1) + 1 = R := by omega
  have hgood_copy := hgood
  rcases hgood with ⟨hph, h0S, h0T, hEndS, hEndT, hsub, hprod, hrand, hE'sub, hErel_sub,
    hdisj, _, hbest0, hbest_le, hmax_end, hdeg, hE'card_f, hpeak, hrounds, hErel_bd_f, _⟩
  set n := Fintype.card V
  by_cases hh : tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅
  · rw [mpcPhaseTraceStepPMF_of_halted_or_empty G useTwoSided c ε fetchCap hh,
      PMF.mem_support_pure_iff] at htr'; subst htr'
    refine ⟨⟨by dsimp only; omega, h0S, h0T, hEndS, hEndT, hsub, hprod, by dsimp only; omega,
      hE'sub, hErel_sub, hdisj, (fun h ↦ by cases h), hbest0, hbest_le, ?_, hdeg,
      (fun h ↦ by cases h), hpeak, hrounds.trans (Nat.mul_le_mul_left _ (by omega)),
      (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩, rfl⟩
    intro _
    dsimp only
    rcases hh with hh1 | hS0 | hT0
    · exact hmax_end hh1
    · rw [hS0, maxDensityWithin_empty_left']; exact hbest0
    · rw [hT0, maxDensityWithin_empty_right']; exact hbest0
  · rw [mpcPhaseTraceStepPMF_of_active G useTwoSided c ε fetchCap hh] at htr'
    push Not at hh
    have hnh : tr.halted = false := Bool.eq_false_iff.2 hh.1
    have hSne : tr.S.Nonempty := hh.2.1
    have hTne : tr.T.Nonempty := hh.2.2
    have hE'_le_fetch : tr.E'.card ≤ fetchCap := by
      have hpeel_lt : tr.localPeelCount < maxPeelSteps n ε := by
        by_contra hge
        have hge' : maxPeelSteps n ε ≤ tr.localPeelCount := not_lt.1 hge
        have hK_pos : 0 < maxPeelSteps n ε := maxPeelSteps_pos n ε
        rcases hprod with h0 | hlt_prod
        · omega
        · rcases empty_of_prod_lt_pow hε0 hge' hlt_prod with hS0 | hT0
          · exact hSne.ne_empty hS0
          · exact hTne.ne_empty hT0
      have h1 : (tr.E'.card : ℝ) ≤ (fetchCap : ℝ) := by
        have hrl : (tr.randSteps : ℝ) ≤ ((maxPeelSteps n ε + R : ℕ) : ℝ) :=
          Nat.cast_le.2 (by omega)
        calc (tr.E'.card : ℝ)
            ≤ (tr.randSteps : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := hE'card_f hnh
          _ ≤ ((maxPeelSteps n ε + R : ℕ) : ℝ) *
                (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
              mul_le_mul_of_nonneg_right hrl (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (Nat.cast_nonneg _)) (threshold_nonneg (by omega))) (sq_nonneg _))
          _ ≤ (fetchCap : ℝ) := hmem
      exact_mod_cast h1
    rcases mpc_phase_prestep_props G useTwoSided hc hε0 hε1 hgood_copy hnh with
      ⟨hS0_sub, hT0_sub, hbest0', _, hbest_le0, h0S0, h0T0, hEndS0, hEndT0, hsub0, hdeg0,
        hE'0_sub, hErel0_sub, hdisj0, _, _⟩
    set pre := if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
      else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    set S₀ := pre.1.1
    set T₀ := pre.1.2
    set E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    set E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    have hE'0_le : E'₀.card ≤ tr.E'.card := Finset.card_filter_le _ _
    have hprod0 : tr.localPeelCount = 0 ∨
        ((S₀.card * T₀.card : ℕ) : ℝ) < (n : ℝ) ^ 2 / (1 + ε) ^ tr.localPeelCount :=
      hprod.imp_right fun hlt ↦
        (Nat.cast_le.2 (Nat.mul_le_mul (Finset.card_le_card hS0_sub)
          (Finset.card_le_card hT0_sub))).trans_lt hlt
    by_cases hemp : S₀ = ∅ ∨ T₀ = ∅
    · rw [ite_eq_left hemp, PMF.mem_support_pure_iff] at htr'; subst htr'
      refine ⟨⟨by dsimp only; omega, h0S0, h0T0, hEndS0, hEndT0, hsub0, hprod0,
        by dsimp only; omega, hE'0_sub, hErel0_sub, hdisj0, (fun h ↦ by cases h), hbest0',
        hbest_le0, ?_, hdeg0, (fun h ↦ by cases h),
        max_le hpeak ((hE'0_le.trans hE'_le_fetch).trans (by omega)), ?_,
        (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩, rfl⟩
      · intro _
        change maxDensityWithin G S₀ T₀ ≤ _
        rcases hemp with hS0 | hT0
        · rw [hS0, maxDensityWithin_empty_left']; exact hbest0'
        · rw [hT0, maxDensityWithin_empty_right']; exact hbest0'
      · dsimp only
        cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega
    · rw [ite_eq_right hemp] at htr'
      have hsmall : E_rel0.card ≤ 2 * fetchCap := by
        have h1 : E_rel0.card ≤ tr.E_rel.card := Finset.card_le_card Finset.inter_subset_left
        rcases hErel_bd_f hnh with hbd | h2f
        · have h2 : (tr.E_rel.card : ℝ) ≤ (2 * fetchCap : ℝ) := hbd.trans he_end
          have h2n : tr.E_rel.card ≤ 2 * fetchCap := by exact_mod_cast h2
          omega
        · omega
      rw [ite_eq_left hsmall, PMF.mem_support_pure_iff] at htr'; subst htr'
      have hgood' := mpc_phase_caseA_good G useTwoSided hc hε0 hε1 hgood_copy hnh
        hE'_le_fetch hsmall
      rw [hR_eq] at hgood'
      exact ⟨hgood', rfl⟩

/-- **Unified MPC Joint Guarantee (Theorems 5.1 & 5.2)**:
Under the single memory budget `(K + R) · (12 n ξ / (1 - ε)²) ≤ fetchCap` and the phase edge-decay
schedule `edgeBound`, running `mpcRunPMF G useTwoSided c ε fetchCap R` fails the joint
approximation, local-memory (`≤ 3 * fetchCap`), round-count (`≤ (13 or 5) * R`), and termination
guarantee with probability at most `(K + R) · (6 / n⁶)`. -/
theorem mpc_joint_guarantee (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap R : ℕ} {edgeBound : ℕ → ℝ}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) (hR1 : 1 ≤ R)
    (hmem : ((maxPeelSteps (Fintype.card V) ε + R : ℕ) : ℝ) *
      (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ))
    (he0 : ((Fintype.card V : ℕ) : ℝ) ^ 2 ≤ edgeBound 0)
    (he_step : ∀ r < R,
      let capBound : ℝ := if useTwoSided then 2 * (Fintype.card V : ℝ) / (1 + ε) ^ (r + 1)
        else (Fintype.card V : ℝ)
      (12 * (maxPeelSteps (Fintype.card V) ε : ℝ) * capBound *
        threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r ≤
        edgeBound (r + 1))
    (he_end : edgeBound (R - 1) ≤ (2 * fetchCap : ℝ)) :
    let n := Fintype.card V
    let K := maxPeelSteps n ε
    ((mpcRunPMF G useTwoSided c ε fetchCap R).toOuterMeasure
      {st | ¬ (
        0 ≤ st.bestEst ∧
        st.bestEst ≤ density G st.bestS st.bestT ∧
        (∀ {δ : ℝ}, 1 ≤ δ → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
          c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) →
          (St.card : ℝ) / (Tt.card : ℝ) ≤ c * δ →
          density G St Tt ≤
            2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst) ∧
        st.peakLocalEdges ≤ 3 * fetchCap ∧
        st.roundsUsed ≤ (if useTwoSided then 13 else 5) * R ∧
        st.halted = true)}).toReal ≤
      ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) := by
  classical
  intro n K
  by_cases hMδ : ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) ≤ 1
  · set M := K + R
    set δ := ENNReal.ofReal (6 / (n : ℝ) ^ 6)
    let Φ : ℕ → MPCTrace V → ℝ≥0∞ := fun r tr ↦
      if GoodMPCTrace G useTwoSided c ε fetchCap edgeBound r tr then
        ((M - tr.randSteps : ℕ) : ℝ≥0∞) * δ
      else 1
    have hrun_prev : ∀ r ≤ R - 1,
        ∑' tr : MPCTrace V, (mpcTraceRunPMF G useTwoSided c ε fetchCap r) tr * Φ r tr ≤
          (M : ℝ≥0∞) * δ := by
      intro r hr
      induction r with
      | zero =>
        rw [mpcTraceRunPMF_zero, tsum_eq_single (mpcTraceInit G) (fun y hne ↦ by
          simp [PMF.pure_apply, hne]), PMF.pure_apply_self, one_mul]
        have hg0 := goodMPCTrace_init G useTwoSided (c := c) (ε := ε) (fetchCap := fetchCap) he0
        dsimp only [Φ]; rw [ite_eq_left hg0]; simp
      | succ k ih =>
        rw [mpcTraceRunPMF_succ]
        refine (pmf_bind_potential_le _ _ (Φ k) (Φ (k + 1)) fun tr _ ↦
          mpc_phase_step_potential_le G useTwoSided tr hc hε0 hε1 hn2 (by omega) hmem hMδ
            (he_step k (by omega))).trans (ih (by omega))
    let Φ_fin : MPCTrace V → ℝ≥0∞ := fun tr ↦
      if GoodMPCTrace G useTwoSided c ε fetchCap edgeBound R tr ∧ tr.halted = true then 0 else 1
    have hR_eq : R = (R - 1) + 1 := by omega
    have hfin_exp :
        ∑' tr : MPCTrace V, (mpcTraceRunPMF G useTwoSided c ε fetchCap R) tr * Φ_fin tr ≤
          (M : ℝ≥0∞) * δ := by
      conv_lhs => rw [hR_eq, mpcTraceRunPMF_succ]
      refine (pmf_bind_potential_le _ _ (Φ (R - 1)) Φ_fin ?_).trans (hrun_prev (R - 1) le_rfl)
      intro tr _
      by_cases hg : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound (R - 1) tr
      · have h0 : ∑' tr', mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * Φ_fin tr' =
            0 := by
          refine tsum_eq_zero_iff.2 fun tr' ↦ ?_
          by_cases hmem' : tr' ∈ (mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr).support
          · have hfg := mpc_phase_final_good G useTwoSided hc hε0 hε1 hn2 hR1 hmem he_end hg tr'
              hmem'
            dsimp only [Φ_fin]; rw [ite_eq_left hfg, mul_zero]
          · rw [(PMF.apply_eq_zero_iff _ _).2 hmem', zero_mul]
        rw [h0]; exact zero_le
      · dsimp only [Φ]; rw [ite_eq_right hg]
        calc ∑' tr', mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * Φ_fin tr'
            ≤ ∑' tr', mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr tr' * 1 := by
              refine tsum_le_tsum fun tr' ↦ mul_le_mul_right ?_ _
              dsimp only [Φ_fin]; split_ifs <;> simp
          _ = 1 := by simp only [mul_one, PMF.tsum_coe]
    have hbad_tr : (mpcTraceRunPMF G useTwoSided c ε fetchCap R).toOuterMeasure
        {tr | ¬ (GoodMPCTrace G useTwoSided c ε fetchCap edgeBound R tr ∧ tr.halted = true)} ≤
        (M : ℝ≥0∞) * δ :=
      (pmf_toOuterMeasure_le_of_potential _ _ Φ_fin fun tr _ hbad ↦ by
        dsimp only [Φ_fin]; rw [ite_eq_right hbad]).trans hfin_exp
    have hbad_tr_r : ((mpcTraceRunPMF G useTwoSided c ε fetchCap R).toOuterMeasure
        {tr | ¬ (GoodMPCTrace G useTwoSided c ε fetchCap edgeBound R tr ∧
          tr.halted = true)}).toReal ≤ ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) := by
      have hMd_eq : (M : ℝ≥0∞) * δ = ENNReal.ofReal (((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6)) := by
        dsimp only [M, δ]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hMd_eq] at hbad_tr
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_tr).trans
        (le_of_eq (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 6)))))
    rw [← mpcTraceRunPMF_map_toState G useTwoSided c ε fetchCap R, PMF.toOuterMeasure_map_apply]
    refine (toOuterMeasure_toReal_le_of_support_subset _ fun tr _ hbad ↦ ?_).trans hbad_tr_r
    intro ⟨hgood, hhalt⟩
    apply hbad
    rcases goodMPCTrace_implies_bounds G useTwoSided hc hε0 hε1 hgood hhalt with
      ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, hhalt⟩
  · have hle := pmf_toOuterMeasure_le_one' (mpcRunPMF G useTwoSided c ε fetchCap R)
      {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
        (∀ {δ : ℝ}, 1 ≤ δ → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
          c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ c * δ →
          density G St Tt ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst) ∧
        st.peakLocalEdges ≤ 3 * fetchCap ∧
        st.roundsUsed ≤ (if useTwoSided then 13 else 5) * R ∧ st.halted = true)}
    have h1 := (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    linarith [not_le.1 hMδ]

end MPCPhaseAnalysis

end Papers.arxiv_2311_10924

end
