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
public import Papers.arxiv_2311_10924.MPC
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCPhase
public import Papers.arxiv_2311_10924.SinglePassResult
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MPCAnalysis
import Papers.arxiv_2311_10924.SinglePassCore

/-!
# MPC Parallel Aspect-Ratio Grid Search: Result 2

Formalizes Result 2 (`main.tex:203-209`) of `arXiv:2311.10924`: parallel geometric aspect-ratio
grid search removing the assumption that `c_opt = |S*| / |T*|` is known in both the super-linear
and near-linear MPC memory regimes, outputting a `(2 + ε)`-approximate directed densest subgraph
with high probability.

## Main definitions

* `Papers.arxiv_2311_10924.mpcGridPMF`: parallel MPC execution over the geometric aspect-ratio
  grid `c_i = δ_grid^i / n`.
* `Papers.arxiv_2311_10924.bestMPCGridState`: selector choosing the grid instance with maximum
  certified density lower bound `bestEst`.

## Main results

* `Papers.arxiv_2311_10924.bestMPCGridState_spec`: specification of `bestMPCGridState`.
* `Papers.arxiv_2311_10924.result_mpc_superlinear`: Result 2 in the super-linear memory regime.
* `Papers.arxiv_2311_10924.result_mpc_nearlylinear`: Result 2 in the near-linear memory regime.
* `Papers.arxiv_2311_10924.result_mpc`: combined statement of Result 2 (`main.tex:203-209`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section MPCGridResult

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parallel MPC execution over the geometric aspect-ratio grid `c_i = δ_grid^i / n`
(`0 ≤ i < cGridCount |V| δ_grid`), removing the assumption that `c_opt` is known. -/
@[expose] noncomputable def mpcGridPMF (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (δ_grid ε : ℝ) (fetchCap R : ℕ) :
    PMF (Fin (cGridCount (Fintype.card V) δ_grid) → MPCState V) :=
  pmfPi fun i ↦ mpcRunPMF G useTwoSided (cGrid (Fintype.card V) δ_grid i.1) ε fetchCap R

/-- Selecting the parallel MPC grid instance attaining the maximum certified density lower bound
`bestEst`. -/
noncomputable def bestMPCGridState {M : ℕ} (hM : 0 < M) (f : Fin M → MPCState V) : MPCState V :=
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  f (Finset.exists_max_image Finset.univ (fun i ↦ (f i).bestEst) hne).choose

omit [Fintype V] [DecidableEq V] in
/-- `bestMPCGridState` equals `f i` for some `i` and attains the maximum `bestEst` over all `j`. -/
theorem bestMPCGridState_spec {M : ℕ} (hM : 0 < M) (f : Fin M → MPCState V) :
    (∃ i : Fin M, bestMPCGridState hM f = f i) ∧
    ∀ j : Fin M, (f j).bestEst ≤ (bestMPCGridState hM f).bestEst := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let hex := Finset.exists_max_image Finset.univ (fun i ↦ (f i).bestEst) hne
  exact ⟨⟨hex.choose, rfl⟩, fun j ↦ hex.choose_spec.2 j (Finset.mem_univ j)⟩

/-- Helper: shared algebraic grid bounds for Result 2 (`δ_grid = 1 + ε / 8`, `ε' = ε / 36`). -/
private theorem result_mpc_grid_params {n : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δg := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δg
    (M : ℝ) ≤ 36 * Real.log (n : ℝ) / ε ∧
    2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg ≤ 2 + ε ∧
    Real.logb (1 + ε') (n : ℝ) ≤ 72 * Real.logb (1 + ε) (n : ℝ) := by
  intro δg ε' M
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hM_le : (M : ℝ) ≤ 36 * Real.log (n : ℝ) / ε := by
    have h1 := cGridCount_le (δ := δg) hn2 (by dsimp only [δg]; linarith)
      (by dsimp only [δg]; linarith)
    have hd : δg - 1 = ε / 8 := by dsimp only [δg]; ring
    rw [hd] at h1
    have h4 : 4 * Real.log (n : ℝ) / (ε / 8) = 32 * Real.log (n : ℝ) / ε := by ring
    have h2 : (2 : ℝ) ≤ 4 * Real.log (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    have h36 : 32 * Real.log (n : ℝ) / ε + 4 * Real.log (n : ℝ) / ε =
        36 * Real.log (n : ℝ) / ε := by ring
    dsimp only [M] at h1 ⊢; linarith
  have happrox : 2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg ≤ 2 + ε := by
    have h1 := singlePass_rescale_factor_le (ε := ε / 3) (by linarith) (by linarith)
    have heq : ε / 3 / 12 = ε' := by dsimp only [ε']; ring
    rw [heq] at h1
    have hsq : Real.sqrt δg ≤ 1 + ε / 16 := by
      rw [Real.sqrt_le_left (by linarith)]; dsimp only [δg]; nlinarith
    have hprod := mul_le_mul h1 hsq (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hlogb : Real.logb (1 + ε') (n : ℝ) ≤ 72 * Real.logb (1 + ε) (n : ℝ) := by
    rw [Real.logb, Real.logb]
    have hlogn : 0 ≤ Real.log (n : ℝ) := by linarith
    have h1 : Real.log (n : ℝ) / Real.log (1 + ε') ≤ Real.log (n : ℝ) / (ε / 72) := by
      have hlog_lb : ε' / 2 ≤ Real.log (1 + ε') :=
        half_le_log_one_add (by dsimp only [ε']; linarith) (by dsimp only [ε']; linarith)
      exact div_le_div_of_nonneg_left hlogn (by positivity)
        (by dsimp only [ε'] at hlog_lb ⊢; linarith)
    have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
      div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith))
        (by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith)
    have heq : Real.log (n : ℝ) / (ε / 72) = 72 * (Real.log (n : ℝ) / ε) := by ring
    linarith
  exact ⟨hM_le, happrox, hlogb⟩

/-- **Result 2 — Super-Linear Memory Regime (`main.tex:203-206`)**:
Without prior knowledge of `c_opt`, running `M = cGridCount n (1 + ε / 8)` parallel super-linear
MPC instances at exponent `δ / 2` and selecting `bestMPCGridState`:
1. outputs a `(2 + ε)`-approximate directed densest subgraph,
2. runs every instance in at most `5 (⌈8 / δ⌉ + 2) = O(1 / δ)` synchronous MPC rounds,
3. uses total local memory across all `M` parallel instances at most `n^(1 + δ)`,
with probability at least `1 - log_{1+ε} n / n²`. -/
theorem result_mpc_superlinear (G : Digraph V) [DecidableRel G.Adj]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hdom : 10 ^ 9 * (Real.log (Fintype.card V : ℝ)) ^ 2 / ε ^ 3 ≤
      (Fintype.card V : ℝ) ^ (δ / 4)) :
    let n := Fintype.card V
    let δg := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δg
    let fetchCap := mpcSuperlinearFetchCap n (δ / 2)
    let R := mpcSuperlinearPhases (δ / 2)
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((mpcGridPMF G false δg ε' fetchCap R).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 5 * R) ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + δ)}).toReal := by
  intro n δg ε' M fetchCap R
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hδg1 : 1 < δg := by dsimp only [δg]; linarith
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have hδ'0 : 0 < δ / 2 := by linarith
  have hδ'1 : δ / 2 ≤ 1 := by linarith
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  rcases result_mpc_grid_params hn2 hε0 hε1 with ⟨hM_le, happrox, hlogb_cmp⟩
  have hdom' : 10000 * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ≤
      (n : ℝ) ^ (δ / 2 / 2) := by
    have h1m : (35 : ℝ) / 36 ≤ 1 - ε' := by dsimp only [ε']; linarith
    have hsq : (1 : ℝ) / 2 ≤ (1 - ε') ^ 2 := by nlinarith
    have hcmp : 10000 * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ≤
        10 ^ 9 * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hε'0 3) (sq_pos_of_pos (by linarith)))
        (pow_pos hε0 3)]
      have h36 : ε' ^ 3 = ε ^ 3 / 46656 := by dsimp only [ε']; ring
      rw [h36]
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 * ε ^ 3 := by positivity
      nlinarith
    have hdeq : δ / 2 / 2 = δ / 4 := by ring
    rw [hdeq]; exact hcmp.trans hdom
  rcases mpc_superlinear_params hn2 hε'0 hε'1 hδ'0 hδ'1 hdom' with
    ⟨hnd4_ge, hn_big, _, hmem, he_step, he_end, hfail⟩
  have hdeq : δ / 2 / 2 = δ / 4 := by ring
  rw [hdeq] at hnd4_ge
  have hM_le_nd4 : (M : ℝ) ≤ (n : ℝ) ^ (δ / 4) := by
    have h1 : 36 * Real.log (n : ℝ) / ε ≤ 10 ^ 9 * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
      rw [div_le_div_iff₀ hε0 (pow_pos hε0 3)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hlog2 : Real.log (n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hnn : 0 ≤ Real.log (n : ℝ) * ε ^ 3 := by positivity
      calc 36 * Real.log (n : ℝ) * ε ^ 3
          ≤ 36 * (2 * (Real.log (n : ℝ)) ^ 2) * (1 * ε) := by
            have h3 : ε ^ 3 ≤ 1 * ε := by
              have : ε ^ 3 = ε ^ 2 * ε := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right hε2 hε0.le
            exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
        _ ≤ 10 ^ 9 * (Real.log (n : ℝ)) ^ 2 * ε := by nlinarith [sq_nonneg (Real.log (n : ℝ))]
    exact hM_le.trans (h1.trans hdom)
  have htot_mem : (M : ℝ) * (3 * (fetchCap : ℝ)) ≤ (n : ℝ) ^ (1 + δ) := by
    have hcl := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (1 + δ / 2) by positivity)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 + δ / 2) := Real.one_le_rpow hn_ge1 (by linarith)
    have h3f : 3 * (fetchCap : ℝ) ≤ 6 * (n : ℝ) ^ (1 + δ / 2) := by
      dsimp only [fetchCap]; rw [mpcSuperlinearFetchCap_eq]; linarith
    have h6_le : 6 * (M : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
      have hsq : (n : ℝ) ^ (δ / 4) * (n : ℝ) ^ (δ / 4) = (n : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [← hsq]
      exact mul_le_mul (by linarith) hM_le_nd4 (Nat.cast_nonneg _) (by positivity)
    calc (M : ℝ) * (3 * (fetchCap : ℝ))
        ≤ (M : ℝ) * (6 * (n : ℝ) ^ (1 + δ / 2)) :=
          mul_le_mul_of_nonneg_left h3f (Nat.cast_nonneg _)
      _ = (6 * (M : ℝ)) * (n : ℝ) ^ (1 + δ / 2) := by ring
      _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 + δ / 2) :=
          mul_le_mul_of_nonneg_right h6_le (by positivity)
      _ = (n : ℝ) ^ (1 + δ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  obtain ⟨Sopt, Topt, hopt⟩ := exists_isDensestSubgraph G
  obtain ⟨i0, hi0_lt, hc_lo, hc_hi⟩ :=
    exists_cGrid_approx hn1 hδg1 hopt.1.card_pos (Finset.card_le_univ _)
      hopt.2.1.card_pos (Finset.card_le_univ _)
  let iStar : Fin M := ⟨i0, hi0_lt⟩
  let Bad : Fin M → Set (Fin M → MPCState V) := fun i ↦
    {f | ¬ (0 ≤ (f i).bestEst ∧ (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
      (f i).peakLocalEdges ≤ 3 * fetchCap ∧ (f i).roundsUsed ≤ 5 * R ∧
      (i = iStar → density G Sopt Topt ≤
        2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * (f i).bestEst))}
  have hfail_sub : ∀ f ∈ (mpcGridPMF G false δg ε' fetchCap R).support,
      f ∉ {f | let st := bestMPCGridState (cGridCount_pos n δg) f
        IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
        (∀ i : Fin M, (f i).roundsUsed ≤ 5 * R) ∧
        ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + δ)} →
      f ∈ {f | ∃ i : Fin M, f ∈ Bad i} := by
    intro f _ hbad
    by_contra hnone
    have hok : ∀ i : Fin M, 0 ≤ (f i).bestEst ∧
        (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
        (f i).peakLocalEdges ≤ 3 * fetchCap ∧ (f i).roundsUsed ≤ 5 * R ∧
        (i = iStar → density G Sopt Topt ≤
          2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * (f i).bestEst) := fun i ↦
      not_not.1 fun hi ↦ hnone ⟨i, hi⟩
    apply hbad
    set st := bestMPCGridState (cGridCount_pos n δg) f
    rcases bestMPCGridState_spec (cGridCount_pos n δg) f with ⟨⟨iMax, hiMax⟩, hmax_est⟩
    refine ⟨?_, fun i ↦ (hok i).2.2.2.1, ?_⟩
    · rw [isApproxDensest_iff]; rw [← hopt.density_eq_maxDensity]
      have h1 := (hok iStar).2.2.2.2 rfl
      have h2 : (f iStar).bestEst ≤ st.bestEst := hmax_est iStar
      have h3 : st.bestEst ≤ density G st.bestS st.bestT := by
        dsimp only [st]; rw [hiMax]; exact (hok iMax).2.1
      exact h1.trans (mul_le_mul happrox (h2.trans h3) (hok iStar).1 (by linarith))
    · push_cast
      calc ∑ i : Fin M, ((f i).peakLocalEdges : ℝ)
          ≤ ∑ _i : Fin M, (3 * (fetchCap : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ by exact_mod_cast (hok i).2.2.1
        _ = (M : ℝ) * (3 * (fetchCap : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (1 + δ) := htot_mem
  have hR1 : 1 ≤ R := mpcSuperlinearPhases_pos _
  have heach : ∀ i : Fin M,
      ((mpcGridPMF G false δg ε' fetchCap R).toOuterMeasure (Bad i)).toReal ≤
        3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
    intro i
    have hpre : Bad i = (fun f : Fin M → MPCState V ↦ f i) ⁻¹'
        {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 5 * R ∧
          (i = iStar → density G Sopt Topt ≤
            2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, mpcGridPMF, pmfPi_map_eval]
    have hc := cGrid_pos hn1 hδg1 i.1
    have hjoint := mpc_joint_guarantee G false hc hε'0 hε'1 hn2 hR1 hmem
      (edgeBound := fun r ↦ (n : ℝ) ^ 2 / ((n : ℝ) ^ (δ / 2 / 2)) ^ r) (by simp [n])
      (fun r hr ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using he_step r hr) he_end
    have hsub : ∀ st ∈ (mpcRunPMF G false (cGrid n δg i.1) ε' fetchCap R).support,
        st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 5 * R ∧
          (i = iStar → density G Sopt Topt ≤
            2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} →
        st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            cGrid n δg i.1 / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ cGrid n δg i.1 * η →
            density G St Tt ≤
              2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 5 * R ∧ st.halted = true)} := by
      intro st _ hbad hok; apply hbad
      refine ⟨hok.1, hok.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun hi_eq ↦ ?_⟩
      subst hi_eq
      have hδg_pos : 0 < δg := by linarith
      have hc_lo' : cGrid n δg iStar.1 / δg ≤ (Sopt.card : ℝ) / (Topt.card : ℝ) :=
        (div_le_iff₀ hδg_pos).2 (by linarith [hc_hi])
      have hc_hi' : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ cGrid n δg iStar.1 * δg := by
        have := (div_le_iff₀ hδg_pos).1 hc_lo; linarith
      exact hok.2.2.1 hδg1.le Sopt Topt hopt.1 hopt.2.1 hc_lo' hc_hi'
    refine ((toOuterMeasure_toReal_le_of_support_subset _ hsub).trans (hjoint.trans hfail)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum := (toOuterMeasure_exists_toReal_le (mpcGridPMF G false δg ε' fetchCap R) Bad).trans
    (Finset.sum_le_sum fun i _ ↦ heach i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) :=
    hM_le_nd4.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : δ / 4 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) := Real.logb_nonneg (by linarith) hn_ge1
  have htot_fail : (M : ℝ) * (3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) ≤
      Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
    have h1 : (M : ℝ) * (3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) ≤
        3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 5 := by
      calc (M : ℝ) * (3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6)
          ≤ (n : ℝ) * (3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right hM_le_n (by positivity)
        _ = 3888 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 5 := by field_simp [hn_pos.ne']
    refine h1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hn_pos 5) (pow_pos hn_pos 2)]
    have hpow : (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by ring
    have h3888 : (3888 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
      calc (3888 : ℝ) ≤ 100 ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn100 3
    rw [hpow]
    calc 3888 * Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2
        = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * 3888 := by ring
      _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h3888 (by positivity)
      _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 3) := by ring
  exact one_sub_le_toOuterMeasure_toReal _ hfail_sub (hsum.trans htot_fail)

/-- **Result 2 — Near-Linear Memory Regime (`main.tex:203-208`)**:
Without prior knowledge of `c_opt`, for ALL `n ≥ 2` and `ε ∈ (0, 1)`, running
`M = cGridCount n (1 + ε / 8)` parallel near-linear MPC instances at `ε' = ε / 36` and selecting
`bestMPCGridState`:
1. outputs a `(2 + ε)`-approximate directed densest subgraph,
2. runs every instance in at most `13 mpcNearlyLinearPhases n (ε / 36) = O(√(log_{1+ε} n))`
   synchronous MPC rounds,
3. uses total local memory across all `M` parallel instances at most
   `10¹² · n (log n)³ / ε⁴ = O(n poly(log(n) / ε))`,
with probability at least `1 - log_{1+ε} n / n²`. -/
theorem result_mpc_nearlylinear (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let δg := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δg
    let fetchCap := mpcNearlyLinearFetchCap n ε'
    let R := mpcNearlyLinearPhases n ε'
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((mpcGridPMF G true δg ε' fetchCap R).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 13 * R) ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤
            10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4}).toReal := by
  intro n δg ε' M fetchCap R
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hδg1 : 1 < δg := by dsimp only [δg]; linarith
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) := Real.logb_nonneg (by linarith) hn_ge1
  by_cases htriv : 1 ≤ Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2
  · exact (show 1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤ 0 by linarith).trans
      ENNReal.toReal_nonneg
  · have hlogb_lt : Real.logb (1 + ε) (n : ℝ) < (n : ℝ) ^ 2 :=
      (div_lt_one (pow_pos hn_pos 2)).1 (lt_of_not_ge htriv)
    rcases result_mpc_grid_params hn2 hε0 hε1 with ⟨hM_le, happrox, hlogb_cmp⟩
    have htot_mem : (M : ℝ) * (3 * (fetchCap : ℝ)) ≤
        10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := by
      have h1m : (35 : ℝ) / 36 ≤ 1 - ε' := by dsimp only [ε']; linarith
      have hsq : (1 : ℝ) / 2 ≤ (1 - ε') ^ 2 := by nlinarith
      have hcl := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) by positivity)
      have hdiv_le : 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ≤
          2 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
        rw [div_le_div_iff₀ (mul_pos (pow_pos hε'0 3) (sq_pos_of_pos (by linarith)))
          (pow_pos hε0 3)]
        have h36 : ε' ^ 3 = ε ^ 3 / 46656 := by dsimp only [ε']; ring
        rw [h36]
        have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * ε ^ 3 := by positivity
        nlinarith
      have h1_le : (1 : ℝ) ≤ 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
        rw [one_le_div (pow_pos hε0 3)]
        have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      have h3f : 3 * (fetchCap : ℝ) ≤
          7 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
        have hterm_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by positivity
        have hcomb : 3 * (2 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 +
            4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) ≤
            7 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
          have ha : 3 * (2 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 +
              4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) =
              (6 * 10 ^ 9 + 12) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by ring
          have hb : 7 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 =
              7 * 10 ^ 9 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by ring
          rw [ha, hb]; nlinarith
        dsimp only [fetchCap]; rw [mpcNearlyLinearFetchCap_eq]; linarith
      calc (M : ℝ) * (3 * (fetchCap : ℝ))
          ≤ (36 * Real.log (n : ℝ) / ε) *
              (7 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) :=
            mul_le_mul hM_le h3f (by positivity) (by positivity)
        _ = 252 * 10 ^ 9 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := by
              field_simp [hε0.ne']; ring
        _ ≤ 10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 :=
            div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg hn_pos.le (pow_nonneg (by linarith : 0 ≤
                Real.log (n : ℝ)) 3)])
              (by positivity)
    obtain ⟨Sopt, Topt, hopt⟩ := exists_isDensestSubgraph G
    obtain ⟨i0, hi0_lt, hc_lo, hc_hi⟩ :=
      exists_cGrid_approx hn1 hδg1 hopt.1.card_pos (Finset.card_le_univ _)
        hopt.2.1.card_pos (Finset.card_le_univ _)
    let iStar : Fin M := ⟨i0, hi0_lt⟩
    let Bad : Fin M → Set (Fin M → MPCState V) := fun i ↦
      {f | ¬ (0 ≤ (f i).bestEst ∧ (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
        (f i).peakLocalEdges ≤ 3 * fetchCap ∧ (f i).roundsUsed ≤ 13 * R ∧
        (i = iStar → density G Sopt Topt ≤
          2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * (f i).bestEst))}
    have hfail_sub : ∀ f ∈ (mpcGridPMF G true δg ε' fetchCap R).support,
        f ∉ {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 13 * R) ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤
            10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4} →
        f ∈ {f | ∃ i : Fin M, f ∈ Bad i} := by
      intro f _ hbad
      by_contra hnone
      have hok : ∀ i : Fin M, 0 ≤ (f i).bestEst ∧
          (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
          (f i).peakLocalEdges ≤ 3 * fetchCap ∧ (f i).roundsUsed ≤ 13 * R ∧
          (i = iStar → density G Sopt Topt ≤
            2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * (f i).bestEst) := fun i ↦
        not_not.1 fun hi ↦ hnone ⟨i, hi⟩
      apply hbad
      set st := bestMPCGridState (cGridCount_pos n δg) f
      rcases bestMPCGridState_spec (cGridCount_pos n δg) f with ⟨⟨iMax, hiMax⟩, hmax_est⟩
      refine ⟨?_, fun i ↦ (hok i).2.2.2.1, ?_⟩
      · rw [isApproxDensest_iff]; rw [← hopt.density_eq_maxDensity]
        have h1 := (hok iStar).2.2.2.2 rfl
        have h2 : (f iStar).bestEst ≤ st.bestEst := hmax_est iStar
        have h3 : st.bestEst ≤ density G st.bestS st.bestT := by
          dsimp only [st]; rw [hiMax]; exact (hok iMax).2.1
        exact h1.trans (mul_le_mul happrox (h2.trans h3) (hok iStar).1 (by linarith))
      · push_cast
        calc ∑ i : Fin M, ((f i).peakLocalEdges : ℝ)
            ≤ ∑ _i : Fin M, (3 * (fetchCap : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ by exact_mod_cast (hok i).2.2.1
          _ = (M : ℝ) * (3 * (fetchCap : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := htot_mem
    have hR1 : 1 ≤ R := mpcNearlyLinearPhases_pos _ _
    rcases mpc_nearlylinear_params hn2 hε'0 hε'1 with ⟨_, hmem, he_step, he_end, hfail, _⟩
    by_cases hn_sm : n ≤ 100000
    · have hsm : (edgeFinset G).card ≤ 2 * fetchCap := by
        have h1 : 100000 * (n : ℝ) ≤ 2 * (fetchCap : ℝ) := by
          have hden_le : ε' ^ 3 * (1 - ε') ^ 2 ≤ 1 / 46656 := by
            have h36 : ε' ^ 3 = ε ^ 3 / 46656 := by dsimp only [ε']; ring
            have ha : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
            have hb : (1 - ε') ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [hε'1])
              (by linarith only [hε'0])
            have hc0 : 0 ≤ ε ^ 3 := pow_nonneg hε0.le 3
            rw [h36]; nlinarith only [ha, hb, hc0]
          have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_n]
          have hfc : 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ≤
              (fetchCap : ℝ) := Nat.le_ceil _
          have h2 : 50000 * (n : ℝ) ≤ 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 /
              (ε' ^ 3 * (1 - ε') ^ 2) := by
            rw [le_div_iff₀ (mul_pos (pow_pos hε'0 3) (sq_pos_of_pos (by linarith only [hε'1])))]
            nlinarith only [hden_le, hlog2, hn_pos]
          linarith only [hfc, h2]
        have hsq : n ^ 2 ≤ 2 * fetchCap := by
          have h2 : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 * fetchCap : ℕ) : ℝ) := by
            push_cast; have hn_r : (n : ℝ) ≤ 100000 := by exact_mod_cast hn_sm
            nlinarith only [h1, hn_r, hn_pos]
          exact_mod_cast h2
        exact (card_edgeFinset_le_sq G).trans hsq
      have heach0 : ∀ i : Fin M,
          ((mpcGridPMF G true δg ε' fetchCap R).toOuterMeasure (Bad i)).toReal = 0 := by
        intro i
        have hpre : Bad i = (fun f : Fin M → MPCState V ↦ f i) ⁻¹'
            {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 13 * R ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, mpcGridPMF, pmfPi_map_eval]
        have hc := cGrid_pos hn1 hδg1 i.1
        have hdisj : Disjoint (mpcRunPMF G true (cGrid n δg i.1) ε' fetchCap R).support
            {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 13 * R ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} := by
          rw [Set.disjoint_left]; intro st hst hbad; apply hbad
          rcases mpcRunPMF_small_exact G true hc hε'0 hR1 hsm st hst with
            ⟨h0, hle, happ, hpk, hrd, _⟩
          refine ⟨h0, hle, by omega, hrd, fun hi_eq ↦ ?_⟩
          subst hi_eq
          have hδg_pos : 0 < δg := by linarith
          have hc_lo' : cGrid n δg iStar.1 / δg ≤ (Sopt.card : ℝ) / (Topt.card : ℝ) :=
            (div_le_iff₀ hδg_pos).2 (by linarith [hc_hi])
          have hc_hi' : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ cGrid n δg iStar.1 * δg := by
            have := (div_le_iff₀ hδg_pos).1 hc_lo; linarith
          have h1 := happ hδg1.le Sopt Topt hopt.1 hopt.2.1 hc_lo' hc_hi'
          have hγ : 1 + ε' ≤ (1 + ε') ^ 5 / (1 - ε') ^ 3 := by
            rw [le_div_iff₀ (pow_pos (by linarith only [hε'1] : 0 < 1 - ε') 3)]
            have ha : (1 - ε') ^ 3 ≤ 1 := pow_le_one₀ (by linarith only [hε'1])
              (by linarith only [hε'0])
            have hb : (1 : ℝ) ≤ (1 + ε') ^ 4 := one_le_pow₀ (by linarith only [hε'0])
            have hc' : (1 + ε') ^ 5 = (1 + ε') * (1 + ε') ^ 4 := by ring
            nlinarith only [ha, hb, hc', hε'0]
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) h0)
        rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj, ENNReal.toReal_zero]
      have hsum := toOuterMeasure_exists_toReal_le (mpcGridPMF G true δg ε' fetchCap R) Bad
      simp_rw [heach0, Finset.sum_const_zero] at hsum
      exact one_sub_le_toOuterMeasure_toReal _ hfail_sub (hsum.trans (by positivity))
    · have heach : ∀ i : Fin M,
          ((mpcGridPMF G true δg ε' fetchCap R).toOuterMeasure (Bad i)).toReal ≤
            5184 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
        intro i
        have hpre : Bad i = (fun f : Fin M → MPCState V ↦ f i) ⁻¹'
            {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 13 * R ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, mpcGridPMF, pmfPi_map_eval]
        have hc := cGrid_pos hn1 hδg1 i.1
        have hjoint := mpc_joint_guarantee G true hc hε'0 hε'1 hn2 hR1 hmem
          (edgeBound := fun r ↦ (n : ℝ) ^ 2 / (1 + ε') ^ (r * (r + 1) / 2)) (by simp [n])
          (fun r hr ↦ by simpa only [↓reduceIte] using he_step r hr) he_end
        have hsub : ∀ st ∈ (mpcRunPMF G true (cGrid n δg i.1) ε' fetchCap R).support,
            st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 13 * R ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δg * st.bestEst))} →
            st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
                cGrid n δg i.1 / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
                (St.card : ℝ) / (Tt.card : ℝ) ≤ cGrid n δg i.1 * η →
                density G St Tt ≤
                  2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt η * st.bestEst) ∧
              st.peakLocalEdges ≤ 3 * fetchCap ∧ st.roundsUsed ≤ 13 * R ∧ st.halted = true)} := by
          intro st _ hbad hok; apply hbad
          refine ⟨hok.1, hok.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun hi_eq ↦ ?_⟩
          subst hi_eq
          have hδg_pos : 0 < δg := by linarith
          have hc_lo' : cGrid n δg iStar.1 / δg ≤ (Sopt.card : ℝ) / (Topt.card : ℝ) :=
            (div_le_iff₀ hδg_pos).2 (by linarith [hc_hi])
          have hc_hi' : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ cGrid n δg iStar.1 * δg := by
            have := (div_le_iff₀ hδg_pos).1 hc_lo; linarith
          exact hok.2.2.1 hδg1.le Sopt Topt hopt.1 hopt.2.1 hc_lo' hc_hi'
        refine ((toOuterMeasure_toReal_le_of_support_subset _ hsub).trans
          (hjoint.trans hfail)).trans ?_
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hM_le_n2 : (M : ℝ) ≤ 36 * (n : ℝ) ^ 2 := by
        have hlog_le : Real.log (n : ℝ) / ε ≤ Real.logb (1 + ε) (n : ℝ) := by
          rw [Real.logb]
          exact div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith))
            (by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith)
        have h1 : 36 * Real.log (n : ℝ) / ε = 36 * (Real.log (n : ℝ) / ε) := by ring
        linarith [hM_le, hlog_le, hlogb_lt, h1]
      have hsum :=
        (toOuterMeasure_exists_toReal_le (mpcGridPMF G true δg ε' fetchCap R) Bad).trans
          (Finset.sum_le_sum fun i _ ↦ heach i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have htot_fail : (M : ℝ) * (5184 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) ≤
          Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
        have h1 : (M : ℝ) * (5184 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) ≤
            186624 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
          calc (M : ℝ) * (5184 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6)
              ≤ (36 * (n : ℝ) ^ 2) * (5184 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) :=
                mul_le_mul_of_nonneg_right hM_le_n2 (by positivity)
            _ = 186624 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
                field_simp [hn_pos.ne']; ring
        refine h1.trans ?_
        rw [div_le_div_iff₀ (pow_pos hn_pos 4) (pow_pos hn_pos 2)]
        have hpow : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
        have hn_big : (100001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100001 ≤ n)
        have h186 : (186624 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
        rw [hpow]
        calc 186624 * Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2
            = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * 186624 := by ring
          _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h186 (by positivity)
          _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) := by ring
      exact one_sub_le_toOuterMeasure_toReal _ hfail_sub (hsum.trans htot_fail)

/-- **Result 2 (`main.tex:203-209`, Summarizing Theorems 5.1 & 5.2)**:
Given an `n`-vertex directed graph (`n ≥ 2`) and `ε ∈ (0, 1)`, there exist MPC algorithms that
output a `(2 + ε)`-approximate directed densest subgraph with probability at least
`1 - log_{1+ε} n / n²` without knowing `c_opt`:
1. in the super-linear memory regime (`S_mem = n^(1 + δ)`, `δ ∈ (0, 1]`), running in
   `≤ 5 (⌈8 / δ⌉ + 2) = O(1 / δ)` synchronous rounds;
2. in the near-linear memory regime (`S_mem = O(n poly(log(n) / ε))`), running in
   `≤ 13 (⌈2 √(log_{1+ε/36} n)⌉ + 2) = O(√(log_{1+ε} n))` synchronous rounds. -/
theorem result_mpc (G : Digraph V) [DecidableRel G.Adj]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hdom : 10 ^ 9 * (Real.log (Fintype.card V : ℝ)) ^ 2 / ε ^ 3 ≤
      (Fintype.card V : ℝ) ^ (δ / 4)) :
    let n := Fintype.card V
    let δg := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δg
    (1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((mpcGridPMF G false δg ε' (mpcSuperlinearFetchCap n (δ / 2))
          (mpcSuperlinearPhases (δ / 2))).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 5 * mpcSuperlinearPhases (δ / 2)) ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + δ)}).toReal) ∧
    (1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((mpcGridPMF G true δg ε' (mpcNearlyLinearFetchCap n ε')
          (mpcNearlyLinearPhases n ε')).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 13 * mpcNearlyLinearPhases n ε') ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤
            10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4}).toReal) :=
  ⟨result_mpc_superlinear G hε0 hε1 hδ0 hδ1 hn2 hdom,
   result_mpc_nearlylinear G hε0 hε1 hn2⟩

end MPCGridResult

end Papers.arxiv_2311_10924

end
