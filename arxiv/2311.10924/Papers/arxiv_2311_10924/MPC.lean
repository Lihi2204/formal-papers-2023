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
# MPC Algorithms: Theorems 5.1 and 5.2

Formalizes Section 5 (`main.tex:638-768`) of `arXiv:2311.10924`:
* **Theorem 5.1 (`theorem:MPC-superlinear`, `main.tex:669-726`)**: `O(1 / δ)`-round MPC algorithm
  in the super-linear `n^(1 + δ)` memory regime, succeeding with probability
  `≥ 1 - log_{1+ε} n / n⁴`.
* **Theorem 5.2 (`theorem:MPC-nearlylinear`, `main.tex:743-768`)**: `O(√(log_{1+ε} n))`-round MPC
  algorithm in the near-linear `O(n (log n)² / ε³)` memory regime (using the repaired two-sided
  exact peeling step `mpcTwoSidedExactPeel`), succeeding with probability `≥ 1 - log_{1+ε} n / n⁴`
  for all `n ≥ 2` and `ε ∈ (0, 1)`.

## Main definitions

* `Papers.arxiv_2311_10924.mpcSuperlinearFetchCap`, `mpcSuperlinearPhases`,
  `mpcSuperlinearPMF`: super-linear MPC algorithm parameters and distribution.
* `Papers.arxiv_2311_10924.mpcNearlyLinearFetchCap`, `mpcNearlyLinearPhases`,
  `mpcNearlyLinearPMF`: near-linear MPC algorithm parameters and distribution.

## Main results

* `Papers.arxiv_2311_10924.theorem_mpc_superlinear_unrescaled`, `theorem_mpc_superlinear`:
  Theorem 5.1 (`theorem:MPC-superlinear`).
* `Papers.arxiv_2311_10924.theorem_mpc_nearlylinear_unrescaled`, `theorem_mpc_nearlylinear`:
  Theorem 5.2 (`theorem:MPC-nearlylinear`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section MPCMainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Small-graph deterministic exactness of `mpcRunPMF` whenever `|E_G| ≤ 2 * fetchCap` and
`1 ≤ R`: phase 0 solves the graph directly (or after one two-sided exact peel), halting
deterministically with a `2 (1 + ε) √η`-approximation and `peakLocalEdges ≤ 2 * fetchCap`. -/
theorem mpcRunPMF_small_exact [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) {c ε : ℝ} {fetchCap R : ℕ}
    (hc : 0 < c) (hε0 : 0 < ε) (hR1 : 1 ≤ R)
    (hsmall : (edgeFinset G).card ≤ 2 * fetchCap) :
    ∀ st ∈ (mpcRunPMF G useTwoSided c ε fetchCap R).support,
      0 ≤ st.bestEst ∧
      st.bestEst ≤ density G st.bestS st.bestT ∧
      (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
        c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
        (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
        density G St Tt ≤ 2 * (1 + ε) * Real.sqrt η * st.bestEst) ∧
      st.peakLocalEdges ≤ 2 * fetchCap ∧
      st.roundsUsed ≤ (if useTwoSided then 13 else 5) * R ∧
      st.halted = true := by
  have h1_det : ∃ st₁ : MPCState V,
      mpcPhaseStepPMF G useTwoSided c ε fetchCap (mpcInit G) = PMF.pure st₁ ∧
      0 ≤ st₁.bestEst ∧
      st₁.bestEst ≤ density G st₁.bestS st₁.bestT ∧
      (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
        c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
        (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
        density G St Tt ≤ 2 * (1 + ε) * Real.sqrt η * st₁.bestEst) ∧
      st₁.peakLocalEdges ≤ 2 * fetchCap ∧
      st₁.roundsUsed ≤ (if useTwoSided then 13 else 5) ∧
      st₁.halted = true := by
    have hnh : ¬ ((mpcInit G).halted = true ∨ (mpcInit G).S = ∅ ∨ (mpcInit G).T = ∅) := by
      simp [Finset.univ_nonempty.ne_empty]
    rw [mpcPhaseStepPMF_of_active G useTwoSided c ε fetchCap hnh]
    simp only [mpcInit_S, mpcInit_T, mpcInit_bestS, mpcInit_bestT, mpcInit_bestEst, mpcInit_E',
      mpcInit_E_rel, mpcInit_roundsUsed, mpcInit_peakLocalEdges]
    set pre := if useTwoSided then
        mpcTwoSidedExactPeel G c ε (Finset.univ : Finset V) Finset.univ (Finset.univ, Finset.univ)
      else ((Finset.univ, Finset.univ), (Finset.univ, Finset.univ))
    set S₀ := pre.1.1
    set T₀ := pre.1.2
    set d_pre := density G pre.2.1 pre.2.2
    set best₀ := if useTwoSided ∧ d_pre > 0 then (pre.2.1, pre.2.2, d_pre)
      else (Finset.univ, Finset.univ, (0 : ℝ))
    set E_rel0 := edgeFinset G ∩ edgesBetween G S₀ T₀
    have hErel0_eq : E_rel0 = edgesBetween G S₀ T₀ :=
      Finset.inter_eq_right.2 (edgesBetween_subset_edgeFinset G S₀ T₀)
    have hErel0_le : E_rel0.card ≤ 2 * fetchCap :=
      (Finset.card_le_card Finset.inter_subset_left).trans hsmall
    have hbest0_nn : 0 ≤ best₀.2.2 := by dsimp only [best₀]; split_ifs <;> linarith
    have hbest0_le : best₀.2.2 ≤ density G best₀.1 best₀.2.1 := by
      dsimp only [best₀]; split_ifs
      · exact le_rfl
      · exact density_nonneg G _ _
    have happrox_of_max : ∀ ρ : ℝ, 0 ≤ ρ → best₀.2.2 ≤ ρ → maxDensityWithin G S₀ T₀ ≤ ρ →
        (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
          c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
          (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
          density G St Tt ≤ 2 * (1 + ε) * Real.sqrt η * ρ) := by
      intro ρ hρ0 hρ_ge hmax_le η hη St Tt hSt hTt hc_lo hc_hi
      cases useTwoSided
      · have hS0_u : S₀ = Finset.univ := rfl
        have hT0_u : T₀ = Finset.univ := rfl
        have hd_le : density G St Tt ≤ ρ :=
          (density_le_maxDensityWithin (Finset.subset_univ St) (Finset.subset_univ Tt)).trans
            (by rwa [hS0_u, hT0_u] at hmax_le)
        have hsq : 1 ≤ Real.sqrt η := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hη
        have hfac : 1 ≤ 2 * (1 + ε) * Real.sqrt η := by nlinarith
        nlinarith
      · have hspec := mpcTwoSidedExactPeel_spec G hc hε0 (Finset.univ : Finset V) Finset.univ
          (Finset.univ, Finset.univ)
        rcases hspec.2.2.2.2 with ⟨Sm, Tm, hSm, hTm, hS0m, hT0m, hdeg1, hdeg2⟩
        have hd_le_ρ : d_pre ≤ ρ := by
          have hd_le0 : d_pre ≤ best₀.2.2 := by
            dsimp only [best₀]
            by_cases hgt : d_pre > 0
            · rw [ite_eq_left ⟨rfl, hgt⟩]
            · rw [ite_eq_right (fun h ↦ hgt h.2)]; linarith
          exact hd_le0.trans hρ_ge
        let histS : ℕ → Finset V := fun i ↦ if i = 0 then Finset.univ else if i = 1 then Sm else S₀
        let histT : ℕ → Finset V := fun i ↦ if i = 0 then Finset.univ else if i = 1 then Tm else T₀
        have hhend : maxDensityWithin G (histS 2) (histT 2) ≤ (1 + ε) * ρ := by
          dsimp only [histS, histT]
          have h1 : ρ ≤ (1 + ε) * ρ := by nlinarith
          exact hmax_le.trans h1
        refine peeling_trace_approx G hc hη (by linarith) hρ0 2 histS histT rfl rfl
          (fun t ht ↦ by
            interval_cases t
            · exact hSm
            · exact hS0m)
          (fun t ht ↦ by
            interval_cases t
            · exact hTm
            · exact hT0m)
          (fun t ht ↦ by
            interval_cases t
            · dsimp only [histS, histT]
              rcases hdeg1 with ⟨h1, hu⟩ | ⟨h1, hv⟩
              · exact Or.inl ⟨h1, fun u hu1 hu2 ↦
                  (hu u hu1 hu2).trans (mul_le_mul_of_nonneg_left hd_le_ρ (by linarith))⟩
              · exact Or.inr ⟨h1, fun v hv1 hv2 ↦
                  (hv v hv1 hv2).trans (mul_le_mul_of_nonneg_left hd_le_ρ (by linarith))⟩
            · dsimp only [histS, histT]
              rcases hdeg2 with ⟨h1, hu⟩ | ⟨h1, hv⟩
              · exact Or.inl ⟨h1, fun u hu1 hu2 ↦
                  (hu u hu1 hu2).trans (mul_le_mul_of_nonneg_left hd_le_ρ (by linarith))⟩
              · exact Or.inr ⟨h1, fun v hv1 hv2 ↦
                  (hv v hv1 hv2).trans (mul_le_mul_of_nonneg_left hd_le_ρ (by linarith))⟩)
          hhend hSt hTt hc_lo (hc_hi.trans_eq (mul_comm c η))
    by_cases hemp : S₀ = ∅ ∨ T₀ = ∅
    · rw [ite_eq_left hemp]
      have hmax0 : maxDensityWithin G S₀ T₀ = 0 := by
        have hsp := bestSubgraphWithin_spec G S₀ T₀
        rcases hemp with hS0 | hT0
        · have hsub := hsp.1; rw [hS0] at hsub
          rw [← hsp.2.2, hS0, Finset.subset_empty.1 hsub, density_empty_left]
        · have hsub := hsp.2.1; rw [hT0] at hsub
          rw [← hsp.2.2, hT0, Finset.subset_empty.1 hsub, density_empty_right]
      refine ⟨_, rfl, hbest0_nn, hbest0_le,
        happrox_of_max best₀.2.2 hbest0_nn le_rfl (hmax0.symm ▸ hbest0_nn),
        by simp, ?_, rfl⟩
      cases useTwoSided <;> simp
    · rw [ite_eq_right hemp, dite_eq_left hErel0_le]
      set E'_fin := ((∅ : Finset (V × V)).filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀) ∪ E_rel0
      have hEfin_eq : E'_fin = edgesBetween G S₀ T₀ := by
        dsimp only [E'_fin]; rw [Finset.filter_empty, Finset.empty_union, hErel0_eq]
      have hdens_eq : ∀ A B : Finset V, A ⊆ S₀ → B ⊆ T₀ →
          density (digraphOfEdges E'_fin) A B = density G A B := fun A B hA hB ↦ by
        rw [density_eq_div, density_eq_div]
        have hE : edgesBetween (digraphOfEdges E'_fin) A B = edgesBetween G A B := by
          ext ⟨u, v⟩
          simp only [mem_edgesBetween, digraphOfEdges_adj, hEfin_eq]
          exact ⟨fun ⟨hu, hv, _, _, hG⟩ ↦ ⟨hu, hv, hG⟩,
            fun ⟨hu, hv, hG⟩ ↦ ⟨hu, hv, hA hu, hB hv, hG⟩⟩
        rw [hE]
      set sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
      set d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
      set bestFin := if d_sol > best₀.2.2 then (sol.1, sol.2, d_sol) else best₀
      have hsol_sp := bestSubgraphWithin_spec (digraphOfEdges E'_fin) S₀ T₀
      have hsol_dens : d_sol = density G sol.1 sol.2 := hdens_eq sol.1 sol.2 hsol_sp.1 hsol_sp.2.1
      have hsol_max : maxDensityWithin G S₀ T₀ ≤ d_sol := by
        dsimp only [d_sol]; rw [hsol_sp.2.2]
        have hspG := bestSubgraphWithin_spec G S₀ T₀
        rw [← hspG.2.2, ← hdens_eq _ _ hspG.1 hspG.2.1]
        exact density_le_maxDensityWithin hspG.1 hspG.2.1
      have hbf_ge : best₀.2.2 ≤ bestFin.2.2 := by dsimp only [bestFin]; split_ifs <;> linarith
      have hbf_sol : d_sol ≤ bestFin.2.2 := by dsimp only [bestFin]; split_ifs <;> linarith
      have hbf_le : bestFin.2.2 ≤ density G bestFin.1 bestFin.2.1 := by
        dsimp only [bestFin]; split_ifs
        · exact hsol_dens.le
        · exact hbest0_le
      refine ⟨_, rfl, hbest0_nn.trans hbf_ge, hbf_le,
        happrox_of_max bestFin.2.2 (hbest0_nn.trans hbf_ge) hbf_ge (hsol_max.trans hbf_sol),
        by simpa only [Finset.filter_empty, Finset.card_empty, zero_add, Nat.zero_max]
          using hErel0_le,
        by simp, rfl⟩
  rcases h1_det with ⟨st₁, hstep1, h0, hle, happ, hpk, hrd, hhalt⟩
  have hfix : mpcPhaseStepPMF G useTwoSided c ε fetchCap st₁ = PMF.pure st₁ := by
    rw [mpcPhaseStepPMF_of_halted_or_empty G useTwoSided c ε fetchCap (Or.inl hhalt)]
    have : ({ st₁ with halted := true } : MPCState V) = st₁ := by
      cases st₁; simp_all
    rw [this]
  have hrun : ∀ k, 1 ≤ k → mpcRunPMF G useTwoSided c ε fetchCap k = PMF.pure st₁ := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rw [mpcRunPMF_succ, mpcRunPMF_zero, PMF.pure_bind, hstep1]
      | succ m => rw [mpcRunPMF_succ, ih (by omega), PMF.pure_bind, hfix]
  intro st hst
  rw [hrun R hR1, PMF.mem_support_pure_iff] at hst; subst hst
  refine ⟨h0, hle, happ, hpk, ?_, hhalt⟩
  exact hrd.trans (Nat.le_mul_of_pos_right _ hR1)

/-! ### Super-Linear Memory Regime (Theorem 5.1, `main.tex:669-726`) -/

/-- Super-linear MPC per-phase fetch capacity `⌈n^(1 + δ)⌉` (`main.tex:685`). -/
@[expose] noncomputable def mpcSuperlinearFetchCap (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ (1 + δ))

/-- Formula characterization of `mpcSuperlinearFetchCap`. -/
theorem mpcSuperlinearFetchCap_eq (n : ℕ) (δ : ℝ) :
    mpcSuperlinearFetchCap n δ = Nat.ceil ((n : ℝ) ^ (1 + δ)) := rfl

/-- Super-linear MPC phase budget `⌈4 / δ⌉ + 2` (`O(1 / δ)`, `main.tex:718`). -/
@[expose] noncomputable def mpcSuperlinearPhases (δ : ℝ) : ℕ :=
  Nat.ceil (4 / δ) + 2

/-- `mpcSuperlinearPhases δ` is always at least `1`. -/
theorem mpcSuperlinearPhases_pos (δ : ℝ) : 1 ≤ mpcSuperlinearPhases δ := by
  unfold mpcSuperlinearPhases; omega

/-- Super-linear MPC algorithm distribution (`main.tex:678-690`). -/
@[expose] noncomputable def mpcSuperlinearPMF (G : Digraph V) [DecidableRel G.Adj]
    (c ε δ : ℝ) : PMF (MPCState V) :=
  mpcRunPMF G false c ε (mpcSuperlinearFetchCap (Fintype.card V) δ) (mpcSuperlinearPhases δ)

/-- Parameter and edge-decay verification for Theorem 5.1. -/
theorem mpc_superlinear_params {n : ℕ} {ε δ : ℝ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdom : 10000 * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤ (n : ℝ) ^ (δ / 2)) :
    let K := maxPeelSteps n ε
    let R := mpcSuperlinearPhases δ
    let fetchCap := mpcSuperlinearFetchCap n δ
    let edgeBound : ℕ → ℝ := fun r ↦ (n : ℝ) ^ 2 / ((n : ℝ) ^ (δ / 2)) ^ r
    2500 ≤ (n : ℝ) ^ (δ / 2) ∧
    (6250000 : ℝ) ≤ (n : ℝ) ∧
    R ≤ 2 * K ∧
    ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ) ∧
    (∀ r < R, (12 * (K : ℝ) * (n : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))) *
      edgeBound r ≤ edgeBound (r + 1)) ∧
    edgeBound (R - 1) ≤ (2 * fetchCap : ℝ) ∧
    ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) ≤ 54 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
  intro K R fetchCap edgeBound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1ε : 0 < 1 - ε := by linarith
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hden_lt1 : ε ^ 3 * (1 - ε) ^ 2 ≤ 1 := by
    have h1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    have h2 : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
    nlinarith [pow_nonneg hε0.le 3]
  have hnd2_ge : (2500 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have h1 : (2500 : ℝ) ≤ 10000 * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
      rw [le_div_iff₀ (mul_pos (pow_pos hε0 3) (sq_pos_of_pos h1ε))]
      nlinarith
    exact h1.trans hdom
  have hn_big : (6250000 : ℝ) ≤ (n : ℝ) := by
    have hle_half : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hsq : (2500 : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hnd2_ge.trans hle_half) 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hn_pos.le] at hsq
    norm_num at hsq; exact_mod_cast hsq
  have hK_le_3 : (K : ℝ) ≤ 3 * Real.logb (1 + ε) (n : ℝ) :=
    maxPeelSteps_le_three_logb hn2 hε0 hε1.le
  have hK_le_6 : (K : ℝ) ≤ 6 * Real.log (n : ℝ) / ε :=
    maxPeelSteps_le_six_log_div hn2 hε0 hε1.le
  have hlog2500 : (1 : ℝ) ≤ Real.log 2500 := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) (by norm_num))
  have h4divδ : 4 / δ ≤ 2 * Real.log (n : ℝ) := by
    have hlog_pow : Real.log 2500 ≤ (δ / 2) * Real.log (n : ℝ) := by
      have h1 : Real.log 2500 ≤ Real.log ((n : ℝ) ^ (δ / 2)) :=
        Real.log_le_log (by norm_num) hnd2_ge
      rwa [Real.log_rpow hn_pos] at h1
    rw [div_le_iff₀ hδ0]; linarith
  have h2log_lt_K : 2 * Real.log (n : ℝ) < (K : ℝ) := by
    have hlog1p_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog1p_le : Real.log (1 + ε) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε)).trans (by linarith)
    have h1 : 2 * Real.log (n : ℝ) ≤ 2 * Real.logb (1 + ε) (n : ℝ) := by
      rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog1p_pos]; nlinarith
    have h2 : 2 * Real.logb (1 + ε) (n : ℝ) < (K : ℝ) := two_mul_logb_lt_maxPeelSteps n ε
    exact h1.trans_lt h2
  have hK_ge2 : 2 ≤ K := by
    have h1 : (1 : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast h1
  have hR_le_2K : R ≤ 2 * K := by
    have hc : Nat.ceil (4 / δ) ≤ K := Nat.ceil_le.2 (h4divδ.trans h2log_lt_K.le)
    unfold R mpcSuperlinearPhases; omega
  have hfetch_ge : (n : ℝ) ^ (1 + δ) ≤ (fetchCap : ℝ) := Nat.le_ceil _
  have hpow_split : (n : ℝ) ^ (1 + δ) = (n : ℝ) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) := by
    rw [← Real.rpow_add hn_pos, show δ / 2 + δ / 2 = δ by ring,
      ← Real.rpow_one_add' hn_pos.le (by linarith)]
  have hKR_le_3K : ((K + R : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by
    have : K + R ≤ 3 * K := by omega
    exact_mod_cast this
  have hmem : ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
    (fetchCap : ℝ) := by
    have hxi_eq : threshold n ε = 60 * Real.log (n : ℝ) / ε ^ 2 := rfl
    have h1 : ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
        12960 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
      calc ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2)
          ≤ (3 * (6 * Real.log (n : ℝ) / ε)) *
              (12 * (n : ℝ) * (60 * Real.log (n : ℝ) / ε ^ 2) / (1 - ε) ^ 2) := by
            rw [hxi_eq]
            exact mul_le_mul_of_nonneg_right (hKR_le_3K.trans (by linarith)) (by positivity)
        _ = 12960 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
              field_simp [hε0.ne', h1ε.ne']; ring
    have h2 : 12960 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
        2 * (n : ℝ) * (n : ℝ) ^ (δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hdom
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hn_pos.le)
      have heq : 2 * (n : ℝ) * (10000 * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) =
          20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by ring
      have hcmp : 12960 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
          20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) :=
        div_le_div_of_nonneg_right
          (by nlinarith [mul_nonneg hn_pos.le (sq_nonneg (Real.log (n : ℝ)))])
          (by positivity)
      linarith
    have h3 : 2 * (n : ℝ) * (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ (1 + δ) := by
      rw [hpow_split]; nlinarith [mul_nonneg hn_pos.le (Real.rpow_nonneg hn_pos.le (δ / 2))]
    exact h1.trans (h2.trans (h3.trans hfetch_ge))
  have he_step : ∀ r < R, (12 * (K : ℝ) * (n : ℝ) * threshold n ε /
      ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r ≤ edgeBound (r + 1) := by
    intro r _
    have hnd2_pos : 0 < (n : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hn_pos _
    have hcoeff : 12 * (K : ℝ) * (n : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ)) ≤
        1 / (n : ℝ) ^ (δ / 2) := by
      have hnum : 12 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤
          (n : ℝ) * (n : ℝ) ^ (δ / 2) := by
        have hxi_eq : threshold n ε = 60 * Real.log (n : ℝ) / ε ^ 2 := rfl
        have h1 : 12 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤
            4320 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
          calc 12 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2
              ≤ 12 * (6 * Real.log (n : ℝ) / ε) * (n : ℝ) * (60 * Real.log (n : ℝ) / ε ^ 2) /
                  (1 - ε) ^ 2 := by
                rw [hxi_eq]
                refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le) (by positivity)
            _ = 4320 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
                  field_simp [hε0.ne', h1ε.ne']; ring
        have h2 : 4320 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
            (n : ℝ) * (10000 * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) := by
          have heq : (n : ℝ) * (10000 * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) =
              10000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right
            (by nlinarith [mul_nonneg hn_pos.le (sq_nonneg (Real.log (n : ℝ)))]) (by positivity)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hdom hn_pos.le))
      have hf_pos : (0 : ℝ) < (fetchCap : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hfetch_ge
      calc 12 * (K : ℝ) * (n : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))
          = (12 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) / (fetchCap : ℝ) := by
              rw [div_div]
        _ ≤ ((n : ℝ) * (n : ℝ) ^ (δ / 2)) / ((n : ℝ) ^ (1 + δ)) :=
              div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hn_pos _) hfetch_ge
        _ = 1 / (n : ℝ) ^ (δ / 2) := by
              rw [hpow_split]; field_simp [hn_pos.ne', hnd2_pos.ne']
    have he_nn : 0 ≤ edgeBound r := by dsimp only [edgeBound]; positivity
    calc (12 * (K : ℝ) * (n : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r
        ≤ (1 / (n : ℝ) ^ (δ / 2)) * edgeBound r := mul_le_mul_of_nonneg_right hcoeff he_nn
      _ = edgeBound (r + 1) := by
          dsimp only [edgeBound]; rw [pow_succ]; ring
  have he_end : edgeBound (R - 1) ≤ (2 * fetchCap : ℝ) := by
    have hR1 : (4 / δ : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (4 / δ) ≤ R - 1 := by unfold R mpcSuperlinearPhases; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
    have hpow : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (δ / 2)) ^ (R - 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)), ← Real.rpow_mul hn_pos.le]
      have h2 : (2 : ℝ) ≤ (δ / 2) * ((R - 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ δ / 2)
        have heq : (δ / 2) * (4 / δ) = 2 := by field_simp [hδ0.ne']; ring
        linarith
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ (n : ℝ) ^ ((δ / 2) * ((R - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 h2
    have h1 : edgeBound (R - 1) ≤ 1 :=
      (div_le_one (pow_pos (Real.rpow_pos_of_pos hn_pos _) _)).2 hpow
    have h2 : (1 : ℝ) ≤ (fetchCap : ℝ) :=
      (Real.one_le_rpow hn_ge1 (by linarith)).trans hfetch_ge
    linarith
  have hfail : ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) ≤
      54 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
    calc ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6)
        ≤ (3 * (3 * Real.logb (1 + ε) (n : ℝ))) * (6 / (n : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right (hKR_le_3K.trans (by linarith)) (by positivity)
      _ = 54 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by ring
  exact ⟨hnd2_ge, hn_big, hR_le_2K, hmem, he_step, he_end, hfail⟩

/-- **Theorem 5.1 (Direct / Unrescaled Form, `theorem:MPC-superlinear`, `main.tex:669-726`)**:
Running `mpcSuperlinearPMF G c ε δ` uses at most `5 (⌈4 / δ⌉ + 2) = O(1 / δ)` synchronous MPC
rounds and at most `3 ⌈n^(1 + δ)⌉` local edges on Machine 0, and outputs a
`2 ((1 + ε)⁵ / (1 - ε)³) √η`-approximation for every `(St, Tt)` with aspect ratio within `η ≥ 1`
of `c`, with probability at least `1 - log_{1+ε} n / n⁴`. -/
theorem theorem_mpc_superlinear_unrescaled (G : Digraph V) [DecidableRel G.Adj]
    {c ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hdom : 10000 * (Real.log (Fintype.card V : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
      (Fintype.card V : ℝ) ^ (δ / 2)) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((mpcSuperlinearPMF G c ε δ).toOuterMeasure
        {st | 0 ≤ st.bestEst ∧
          st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcSuperlinearFetchCap n δ ∧
          st.roundsUsed ≤ 5 * mpcSuperlinearPhases δ ∧
          st.halted = true}).toReal := by
  intro n
  rcases mpc_superlinear_params hn2 hε0 hε1 hδ0 hδ1 hdom with
    ⟨_, hn_big, _, hmem, he_step, he_end, hfail⟩
  have hR1 : 1 ≤ mpcSuperlinearPhases δ := by unfold mpcSuperlinearPhases; omega
  have hjoint := mpc_joint_guarantee G false hc hε0 hε1 hn2 hR1 hmem
    (edgeBound := fun r ↦ (n : ℝ) ^ 2 / ((n : ℝ) ^ (δ / 2)) ^ r) (by simp [n])
    (fun r hr ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using he_step r hr) he_end
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
  have h54 : 54 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 ≤
      Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
    have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
    have h54le : (54 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [hpow]
    calc 54 * Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4
        = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * 54 := by ring
      _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h54le (by positivity)
      _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 4 * (n : ℝ) ^ 2) := by ring
  exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) (hjoint.trans (hfail.trans h54))

/-- **Theorem 5.1 (`theorem:MPC-superlinear`, `main.tex:669-726`)**:
For every directed graph `G` on `n ≥ 2` vertices with super-linear memory `S_mem ≥ 4 ⌈n^(1+δ)⌉`,
`ε ∈ (0, 1)`, `δ ∈ (0, 1]`, and optimal aspect ratio `c = |S*| / |T*|`, running
`mpcSuperlinearPMF G c (ε / 12) δ`:
1. outputs a `2 (1 + ε)`-approximate directed densest subgraph,
2. finishes in at most `5 (⌈4 / δ⌉ + 2) = O(1 / δ)` valid synchronous `MPCRound N S_mem` rounds
   with a valid distributed shard partition `MPCPartition V N S_mem st.E_rel` and
   `peakLocalEdges ≤ 3 ⌈n^(1 + δ)⌉ ≤ S_mem`,
with probability at least `1 - log_{1+ε} n / n⁴`. -/
theorem theorem_mpc_superlinear (G : Digraph V) [DecidableRel G.Adj]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hdom : 10000 * (Real.log (Fintype.card V : ℝ)) ^ 2 /
      ((ε / 12) ^ 3 * (1 - ε / 12) ^ 2) ≤ (Fintype.card V : ℝ) ^ (δ / 2))
    {Sopt Topt : Finset V} (hopt : IsDensestSubgraph G Sopt Topt)
    {N S_mem : ℕ} (hN : 0 < N) (hS_bc : 2 * Fintype.card V + N ≤ S_mem)
    (P₀ : MPCPartition V N S_mem (edgeFinset G)) :
    let n := Fintype.card V
    let c := (Sopt.card : ℝ) / (Topt.card : ℝ)
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((mpcSuperlinearPMF G c (ε / 12) δ).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT ∧
          st.peakLocalEdges ≤ 3 * mpcSuperlinearFetchCap n δ ∧
          st.roundsUsed ≤ 5 * mpcSuperlinearPhases δ ∧
          Nonempty (Fin st.roundsUsed → MPCRound N S_mem) ∧
          Nonempty (MPCPartition V N S_mem st.E_rel)}).toReal := by
  intro n c
  have hε'0 : 0 < ε / 12 := by linarith
  have hε'1 : ε / 12 < 1 := by linarith
  have hc : 0 < c := div_pos (Nat.cast_pos.2 hopt.1.card_pos) (Nat.cast_pos.2 hopt.2.1.card_pos)
  have hfac := singlePass_rescale_factor_le hε0 hε1
  rcases mpc_superlinear_params hn2 hε'0 hε'1 hδ0 hδ1 hdom with
    ⟨_, hn_big, _, hmem, he_step, he_end, hfail⟩
  have hR1 : 1 ≤ mpcSuperlinearPhases δ := by unfold mpcSuperlinearPhases; omega
  have hjoint := mpc_joint_guarantee G false hc hε'0 hε'1 hn2 hR1 hmem
    (edgeBound := fun r ↦ (n : ℝ) ^ 2 / ((n : ℝ) ^ (δ / 2)) ^ r) (by simp [n])
    (fun r hr ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using he_step r hr) he_end
  have hcert := mpcRunPMF_rounds_certificate G false c (ε / 12)
    (mpcSuperlinearFetchCap n δ) (mpcSuperlinearPhases δ) N S_mem hN hS_bc P₀
  have hcov : ∀ st ∈ (mpcSuperlinearPMF G c (ε / 12) δ).support,
      st ∉ {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT ∧
          st.peakLocalEdges ≤ 3 * mpcSuperlinearFetchCap n δ ∧
          st.roundsUsed ≤ 5 * mpcSuperlinearPhases δ ∧
          Nonempty (Fin st.roundsUsed → MPCRound N S_mem) ∧
          Nonempty (MPCPartition V N S_mem st.E_rel)} →
      st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcSuperlinearFetchCap n δ ∧
          st.roundsUsed ≤ 5 * mpcSuperlinearPhases δ ∧ st.halted = true)} := by
    intro st hst hbad hok
    apply hbad
    rcases hcert st hst with ⟨hrd_c, hpart_c⟩
    refine ⟨?_, hok.2.2.2.1, hok.2.2.2.2.1, hrd_c, hpart_c⟩
    rw [isApproxDensest_iff]
    rw [← hopt.density_eq_maxDensity]
    have h1 := hok.2.2.1 le_rfl Sopt Topt hopt.1 hopt.2.1 (by simp [c]) (by simp [c])
    simp only [Real.sqrt_one, mul_one] at h1
    exact h1.trans (mul_le_mul (by linarith) hok.2.1 hok.1 (by positivity))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogb_cmp : Real.logb (1 + ε / 12) (n : ℝ) ≤ 24 * Real.logb (1 + ε) (n : ℝ) := by
    rw [Real.logb, Real.logb]
    have h1 : Real.log (n : ℝ) / Real.log (1 + ε / 12) ≤ Real.log (n : ℝ) / (ε / 24) :=
      div_le_div_of_nonneg_left hlogn (by positivity)
        (by have := half_le_log_one_add hε'0.le hε'1.le; linarith)
    have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
      div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith))
        (by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith)
    have heq : Real.log (n : ℝ) / (ε / 24) = 24 * (Real.log (n : ℝ) / ε) := by ring
    linarith
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
  have h54 : 54 * Real.logb (1 + ε / 12) (n : ℝ) / (n : ℝ) ^ 6 ≤
      Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
    have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
    have h1296 : (1296 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [hpow]
    calc 54 * Real.logb (1 + ε / 12) (n : ℝ) * (n : ℝ) ^ 4
        ≤ 54 * (24 * Real.logb (1 + ε) (n : ℝ)) * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * 1296 := by ring
      _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1296 (by positivity)
      _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 4 * (n : ℝ) ^ 2) := by ring
  exact one_sub_le_toOuterMeasure_toReal _ hcov (hjoint.trans (hfail.trans h54))

/-! ### Near-Linear Memory Regime (Theorem 5.2, `main.tex:743-768`) -/

/-- Near-linear MPC per-phase fetch capacity `⌈20000 n (log n)² / (ε³ (1 - ε)²)⌉`. -/
@[expose] noncomputable def mpcNearlyLinearFetchCap (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2))

/-- Formula characterization of `mpcNearlyLinearFetchCap`. -/
theorem mpcNearlyLinearFetchCap_eq (n : ℕ) (ε : ℝ) :
    mpcNearlyLinearFetchCap n ε =
      Nat.ceil (20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) := rfl

/-- Near-linear MPC phase budget `⌈2 √(log_{1+ε} n)⌉ + 2` (`O(√(log_{1+ε} n))`, `main.tex:764`). -/
@[expose] noncomputable def mpcNearlyLinearPhases (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.sqrt (Real.logb (1 + ε) (n : ℝ))) + 2

/-- `mpcNearlyLinearPhases n ε` is always at least `1`. -/
theorem mpcNearlyLinearPhases_pos (n : ℕ) (ε : ℝ) : 1 ≤ mpcNearlyLinearPhases n ε := by
  unfold mpcNearlyLinearPhases; omega

/-- Near-linear MPC algorithm distribution with repaired two-sided exact peeling
(`main.tex:750-755`). -/
@[expose] noncomputable def mpcNearlyLinearPMF (G : Digraph V) [DecidableRel G.Adj]
    (c ε : ℝ) : PMF (MPCState V) :=
  mpcRunPMF G true c ε (mpcNearlyLinearFetchCap (Fintype.card V) ε)
    (mpcNearlyLinearPhases (Fintype.card V) ε)

/-- Parameter and edge-decay verification for Theorem 5.2 (all `n ≥ 2`, `ε ∈ (0, 1)`). -/
theorem mpc_nearlylinear_params {n : ℕ} {ε : ℝ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let K := maxPeelSteps n ε
    let R := mpcNearlyLinearPhases n ε
    let fetchCap := mpcNearlyLinearFetchCap n ε
    let edgeBound : ℕ → ℝ := fun r ↦ (n : ℝ) ^ 2 / (1 + ε) ^ (r * (r + 1) / 2)
    R ≤ 3 * K ∧
    ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ) ∧
    (∀ r < R, (12 * (K : ℝ) * (2 * (n : ℝ) / (1 + ε) ^ (r + 1)) * threshold n ε /
      ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r ≤ edgeBound (r + 1)) ∧
    edgeBound (R - 1) ≤ (2 * fetchCap : ℝ) ∧
    ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) ≤ 72 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 ∧
    (n ≤ 10000 → n ^ 2 ≤ 2 * fetchCap) := by
  intro K R fetchCap edgeBound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) := Real.logb_nonneg (by linarith) hn_ge1
  have hK_le_3 : (K : ℝ) ≤ 3 * Real.logb (1 + ε) (n : ℝ) :=
    maxPeelSteps_le_three_logb hn2 hε0 hε1.le
  have hK_le_6 : (K : ℝ) ≤ 6 * Real.log (n : ℝ) / ε :=
    maxPeelSteps_le_six_log_div hn2 hε0 hε1.le
  have hK_ge2 : 2 ≤ K := by
    have hlog1p_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog1p_le : Real.log (1 + ε) ≤ ε := by
      have := Real.log_le_sub_one_of_pos h1p; linarith
    have h1 : (1 : ℝ) ≤ 2 * Real.logb (1 + ε) (n : ℝ) := by
      rw [Real.logb, mul_div_assoc', one_le_div hlog1p_pos]; nlinarith
    have h2 : 2 * Real.logb (1 + ε) (n : ℝ) < (K : ℝ) := two_mul_logb_lt_maxPeelSteps n ε
    have h3 : (1 : ℝ) < (K : ℝ) := h1.trans_lt h2
    exact_mod_cast h3
  have hR_le_3K : R ≤ 3 * K := by
    have hsqrt_le : 2 * Real.sqrt (Real.logb (1 + ε) (n : ℝ)) ≤
        2 * Real.logb (1 + ε) (n : ℝ) + 1 := by
      have hsq : 0 ≤ (Real.sqrt (Real.logb (1 + ε) (n : ℝ)) - 1 / 2) ^ 2 := sq_nonneg _
      have hs := Real.sq_sqrt hlogb_nn
      nlinarith
    have hK_gt : 2 * Real.logb (1 + ε) (n : ℝ) < (K : ℝ) := two_mul_logb_lt_maxPeelSteps n ε
    have hc : Nat.ceil (2 * Real.sqrt (Real.logb (1 + ε) (n : ℝ))) ≤ K + 1 :=
      Nat.ceil_le.2 (by push_cast; linarith)
    unfold R mpcNearlyLinearPhases; omega
  have hKR_le_4K : ((K + R : ℕ) : ℝ) ≤ 4 * (K : ℝ) := by
    have : K + R ≤ 4 * K := by omega
    exact_mod_cast this
  have hfetch_ge : 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
      (fetchCap : ℝ) := Nat.le_ceil _
  have hmem : ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
      (fetchCap : ℝ) := by
    have hxi_eq : threshold n ε = 60 * Real.log (n : ℝ) / ε ^ 2 := rfl
    have h1 : ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
        17280 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
      calc ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2)
          ≤ (4 * (6 * Real.log (n : ℝ) / ε)) *
              (12 * (n : ℝ) * (60 * Real.log (n : ℝ) / ε ^ 2) / (1 - ε) ^ 2) := by
            rw [hxi_eq]
            exact mul_le_mul_of_nonneg_right (hKR_le_4K.trans (by linarith)) (by positivity)
        _ = 17280 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
              field_simp [hε0.ne', h1ε.ne']; ring
    have h2 : 17280 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
        20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) :=
      div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hn_pos.le (sq_nonneg (Real.log (n : ℝ)))]) (by positivity)
    exact h1.trans (h2.trans hfetch_ge)
  have he_step : ∀ r < R, (12 * (K : ℝ) * (2 * (n : ℝ) / (1 + ε) ^ (r + 1)) * threshold n ε /
      ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r ≤ edgeBound (r + 1) := by
    intro r _
    have hf_pos : (0 : ℝ) < (fetchCap : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) hn_pos)
        (sq_pos_of_pos (by linarith))) (mul_pos (pow_pos hε0 3) (sq_pos_of_pos h1ε))) hfetch_ge
    have hcoeff : 12 * (K : ℝ) * (2 * (n : ℝ) / (1 + ε) ^ (r + 1)) * threshold n ε /
        ((1 - ε) ^ 2 * (fetchCap : ℝ)) ≤ 1 / (1 + ε) ^ (r + 1) := by
      have hnum : 24 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤ (fetchCap : ℝ) := by
        have hxi_eq : threshold n ε = 60 * Real.log (n : ℝ) / ε ^ 2 := rfl
        have h1 : 24 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤
            8640 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
          calc 24 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2
              ≤ 24 * (6 * Real.log (n : ℝ) / ε) * (n : ℝ) * (60 * Real.log (n : ℝ) / ε ^ 2) /
                  (1 - ε) ^ 2 := by
                rw [hxi_eq]
                refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le) (by positivity)
            _ = 8640 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
                  field_simp [hε0.ne', h1ε.ne']; ring
        have h2 : 8640 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
            20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) :=
          div_le_div_of_nonneg_right
            (by nlinarith [mul_nonneg hn_pos.le (sq_nonneg (Real.log (n : ℝ)))]) (by positivity)
        exact h1.trans (h2.trans hfetch_ge)
      have heq : 12 * (K : ℝ) * (2 * (n : ℝ) / (1 + ε) ^ (r + 1)) * threshold n ε /
          ((1 - ε) ^ 2 * (fetchCap : ℝ)) =
          ((24 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) / (fetchCap : ℝ)) *
            (1 / (1 + ε) ^ (r + 1)) := by
        field_simp [h1ε.ne', hf_pos.ne', (pow_pos h1p (r + 1)).ne']; ring
      rw [heq]
      have hle1 : (24 * (K : ℝ) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) / (fetchCap : ℝ) ≤ 1 :=
        (div_le_one hf_pos).2 hnum
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (by positivity)
    have htri : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
      have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
      rcases heven with ⟨q, hq⟩
      have h1 : (r + 1) * (r + 1 + 1) = 2 * (q + (r + 1)) := by linarith
      rw [h1, hq, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    have he_nn : 0 ≤ edgeBound r := by dsimp only [edgeBound]; positivity
    calc (12 * (K : ℝ) * (2 * (n : ℝ) / (1 + ε) ^ (r + 1)) * threshold n ε /
            ((1 - ε) ^ 2 * (fetchCap : ℝ))) * edgeBound r
        ≤ (1 / (1 + ε) ^ (r + 1)) * edgeBound r := mul_le_mul_of_nonneg_right hcoeff he_nn
      _ = edgeBound (r + 1) := by
          dsimp only [edgeBound]; rw [htri, pow_add]; field_simp [h1p.ne']; ring
  have he_end : edgeBound (R - 1) ≤ (2 * fetchCap : ℝ) := by
    have hR_ge : 2 * Real.sqrt (Real.logb (1 + ε) (n : ℝ)) ≤ ((R - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (2 * Real.sqrt (Real.logb (1 + ε) (n : ℝ))) ≤ R - 1 := by
        unfold R mpcNearlyLinearPhases; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
    have htri_ge : 2 * Real.logb (1 + ε) (n : ℝ) ≤ (((R - 1) * (R - 1 + 1) / 2 : ℕ) : ℝ) := by
      have hsq_nat : (R - 1) ^ 2 ≤ 2 * ((R - 1) * (R - 1 + 1) / 2) := by
        have heven : 2 ∣ (R - 1) * (R - 1 + 1) := Nat.even_mul_succ_self (R - 1) |>.two_dvd
        rw [Nat.mul_div_cancel' heven, sq]
        exact Nat.mul_le_mul_left (R - 1) (Nat.le_succ _)
      have hsq_r : (((R - 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (((R - 1) * (R - 1 + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hsq_nat
      have h4 : 4 * Real.logb (1 + ε) (n : ℝ) ≤ ((R - 1 : ℕ) : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hR_ge 2
        rw [mul_pow, Real.sq_sqrt hlogb_nn] at h1; norm_num at h1; exact h1
      linarith
    have hpow : (n : ℝ) ^ 2 ≤ (1 + ε) ^ ((R - 1) * (R - 1 + 1) / 2) := by
      rw [← Real.rpow_natCast (1 + ε)]
      have hn2_eq : (n : ℝ) ^ 2 = (1 + ε) ^ (2 * Real.logb (1 + ε) (n : ℝ)) := by
        rw [mul_comm, Real.rpow_mul h1p.le, Real.rpow_logb h1p (by linarith) hn_pos, Real.rpow_two]
      rw [hn2_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) htri_ge
    have h1 : edgeBound (R - 1) ≤ 1 := (div_le_one (pow_pos h1p _)).2 hpow
    have h2 : (1 : ℝ) ≤ (fetchCap : ℝ) := by
      have hden_le1 : ε ^ 3 * (1 - ε) ^ 2 ≤ 1 := by
        have ha : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
        have hb : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
        nlinarith [pow_nonneg hε0.le 3]
      have hnum_ge : (1 : ℝ) ≤
        20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
        rw [one_le_div (mul_pos (pow_pos hε0 3) (sq_pos_of_pos h1ε))]
        have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        nlinarith
      exact hnum_ge.trans hfetch_ge
    linarith
  have hfail : ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6) ≤
      72 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
    calc ((K + R : ℕ) : ℝ) * (6 / (n : ℝ) ^ 6)
        ≤ (4 * (3 * Real.logb (1 + ε) (n : ℝ))) * (6 / (n : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right (hKR_le_4K.trans (by linarith)) (by positivity)
      _ = 72 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by ring
  have hsmall_n : n ≤ 10000 → n ^ 2 ≤ 2 * fetchCap := by
    intro hn10
    have hden_le1 : ε ^ 3 * (1 - ε) ^ 2 ≤ 1 := by
      have ha : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
      have hb : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
      nlinarith [pow_nonneg hε0.le 3]
    have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h5000 : 5000 * (n : ℝ) ≤ (fetchCap : ℝ) := by
      have h1 : 5000 * (n : ℝ) ≤ 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 /
          (ε ^ 3 * (1 - ε) ^ 2) := by
        rw [le_div_iff₀ (mul_pos (pow_pos hε0 3) (sq_pos_of_pos h1ε))]
        nlinarith
      exact h1.trans hfetch_ge
    have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 * fetchCap : ℕ) : ℝ) := by
      push_cast; have hn10r : (n : ℝ) ≤ 10000 := by exact_mod_cast hn10
      nlinarith
    exact_mod_cast hsq
  exact ⟨hR_le_3K, hmem, he_step, he_end, hfail, hsmall_n⟩

/-- **Theorem 5.2 (Direct / Unrescaled Form, `theorem:MPC-nearlylinear`, `main.tex:743-768`)**:
For every directed graph `G` on `n ≥ 2` vertices, `c > 0`, and `ε ∈ (0, 1)`, running
`mpcNearlyLinearPMF G c ε` uses at most `13 (⌈2 √(log_{1+ε} n)⌉ + 2) = O(√(log_{1+ε} n))`
synchronous MPC rounds and at most `3 mpcNearlyLinearFetchCap n ε` local edges on Machine 0, and
outputs a `2 ((1 + ε)⁵ / (1 - ε)³) √η`-approximation for every `(St, Tt)` with aspect ratio within
`η ≥ 1` of `c`, with probability at least `1 - log_{1+ε} n / n⁴`. -/
theorem theorem_mpc_nearlylinear_unrescaled (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((mpcNearlyLinearPMF G c ε).toOuterMeasure
        {st | 0 ≤ st.bestEst ∧
          st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcNearlyLinearFetchCap n ε ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n ε ∧
          st.halted = true}).toReal := by
  intro n
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1ε : 0 < 1 - ε := by linarith
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
  rcases mpc_nearlylinear_params hn2 hε0 hε1 with ⟨_, hmem, he_step, he_end, hfail, hsmall_n⟩
  have hR1 : 1 ≤ mpcNearlyLinearPhases n ε := by unfold mpcNearlyLinearPhases; omega
  by_cases hn10 : n ≤ 10000
  · have hsm : (edgeFinset G).card ≤ 2 * mpcNearlyLinearFetchCap n ε :=
      (card_edgeFinset_le_sq G).trans (hsmall_n hn10)
    have hdisj : Disjoint (mpcNearlyLinearPMF G c ε).support
        {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcNearlyLinearFetchCap n ε ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n ε ∧ st.halted = true)} := by
      rw [Set.disjoint_left]
      intro st hst hbad; apply hbad
      rcases mpcRunPMF_small_exact G true hc hε0 hR1 hsm st hst with
        ⟨h0, hle, happ, hpk, hrd, hhalt⟩
      refine ⟨h0, hle, fun hη St Tt hSt hTt hlo hhi ↦ ?_, by omega, hrd, hhalt⟩
      have h1 := happ hη St Tt hSt hTt hlo hhi
      have hγ : 1 + ε ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 := by
        rw [le_div_iff₀ (pow_pos h1ε 3)]
        have ha : (1 - ε) ^ 3 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
        have hb : (1 : ℝ) ≤ (1 + ε) ^ 4 := one_le_pow₀ (by linarith)
        have hc' : (1 + ε) ^ 5 = (1 + ε) * (1 + ε) ^ 4 := by ring
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) h0)
    have hfail0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h)
      (by rw [hfail0, ENNReal.toReal_zero]; positivity)
  · have hjoint := mpc_joint_guarantee G true hc hε0 hε1 hn2 hR1 hmem
      (edgeBound := fun r ↦ (n : ℝ) ^ 2 / (1 + ε) ^ (r * (r + 1) / 2)) (by simp [n])
      (fun r hr ↦ by simpa only [↓reduceIte] using he_step r hr) he_end
    have h72 : 72 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
      have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
      have hn_big : (10001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10001 ≤ n)
      have h72le : (72 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hpow]
      calc 72 * Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4
          = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * 72 := by ring
        _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h72le (by positivity)
        _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 4 * (n : ℝ) ^ 2) := by ring
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) (hjoint.trans (hfail.trans h72))

/-- **Theorem 5.2 (`theorem:MPC-nearlylinear`, `main.tex:743-768`)**:
For every directed graph `G` on `n ≥ 2` vertices, `ε ∈ (0, 1)`, and optimal aspect ratio
`c = |S*| / |T*|`, running `mpcNearlyLinearPMF G c (ε / 12)`:
1. outputs a `2 (1 + ε)`-approximate directed densest subgraph,
2. finishes in at most `13 mpcNearlyLinearPhases n (ε / 12) = O(√(log_{1+ε} n))` valid
   synchronous `MPCRound N S_mem` rounds with a valid distributed shard partition
   `MPCPartition V N S_mem st.E_rel`,
3. stores at most `3 mpcNearlyLinearFetchCap n (ε / 12) ≤ 3 · 10⁸ · n (log n)² / ε³` local edges
   on Machine 0 uniformly for all `ε ∈ (0, 1)`,
with probability at least `1 - log_{1+ε} n / n⁴`. -/
theorem theorem_mpc_nearlylinear (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    {Sopt Topt : Finset V} (hopt : IsDensestSubgraph G Sopt Topt)
    {N S_mem : ℕ} (hN : 0 < N) (hS_bc : 2 * Fintype.card V + N ≤ S_mem)
    (P₀ : MPCPartition V N S_mem (edgeFinset G)) :
    let n := Fintype.card V
    let c := (Sopt.card : ℝ) / (Topt.card : ℝ)
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((mpcNearlyLinearPMF G c (ε / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT ∧
          (st.peakLocalEdges : ℝ) ≤ 3 * 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n (ε / 12) ∧
          Nonempty (Fin st.roundsUsed → MPCRound N S_mem) ∧
          Nonempty (MPCPartition V N S_mem st.E_rel)}).toReal := by
  intro n c
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hε'0 : 0 < ε / 12 := by linarith
  have hε'1 : ε / 12 < 1 := by linarith
  have hc : 0 < c := div_pos (Nat.cast_pos.2 hopt.1.card_pos) (Nat.cast_pos.2 hopt.2.1.card_pos)
  have hfac := singlePass_rescale_factor_le hε0 hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
  have hmem_unif : (3 * mpcNearlyLinearFetchCap n (ε / 12) : ℝ) ≤
      3 * 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
    have h1m : (11 : ℝ) / 12 ≤ 1 - ε / 12 := by linarith
    have hsq : (1 : ℝ) / 2 ≤ (1 - ε / 12) ^ 2 := by nlinarith
    have hcl := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((ε / 12) ^ 3 * (1 - ε / 12) ^ 2) by positivity)
    have hdiv_le : 20000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((ε / 12) ^ 3 * (1 - ε / 12) ^ 2) ≤
        7 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hε'0 3) (sq_pos_of_pos (by linarith))) (pow_pos hε0 3)]
      have h12 : (ε / 12) ^ 3 = ε ^ 3 / 1728 := by ring
      rw [h12]
      have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * ε ^ 3 := by positivity
      nlinarith
    have h1_le : (1 : ℝ) ≤ 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
      rw [one_le_div (pow_pos hε0 3)]
      have hlog2 : (1 : ℝ) / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hfc_le : (mpcNearlyLinearFetchCap n (ε / 12) : ℝ) ≤
        10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
      have hterm_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by positivity
      have ha : 7 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 +
          4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 ≤
          10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
        have hrew : 7 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 +
            4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 =
            (7 * 10 ^ 7 + 4) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by ring
        have hrew2 : 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 =
            10 ^ 8 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by ring
        rw [hrew, hrew2]; nlinarith
      unfold mpcNearlyLinearFetchCap; linarith
    have h3 : 3 * (10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) =
        3 * 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by ring
    linarith
  have hcert := mpcRunPMF_rounds_certificate G true c (ε / 12)
    (mpcNearlyLinearFetchCap n (ε / 12)) (mpcNearlyLinearPhases n (ε / 12)) N S_mem hN hS_bc P₀
  rcases mpc_nearlylinear_params hn2 hε'0 hε'1 with ⟨_, hmem, he_step, he_end, hfail, hsmall_n⟩
  have hR1 : 1 ≤ mpcNearlyLinearPhases n (ε / 12) := by unfold mpcNearlyLinearPhases; omega
  have hcov : ∀ st ∈ (mpcNearlyLinearPMF G c (ε / 12)).support,
      st ∉ {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT ∧
          (st.peakLocalEdges : ℝ) ≤ 3 * 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n (ε / 12) ∧
          Nonempty (Fin st.roundsUsed → MPCRound N S_mem) ∧
          Nonempty (MPCPartition V N S_mem st.E_rel)} →
      st ∈ {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcNearlyLinearFetchCap n (ε / 12) ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n (ε / 12) ∧ st.halted = true)} := by
    intro st hst hbad hok
    apply hbad
    rcases hcert st hst with ⟨hrd_c, hpart_c⟩
    refine ⟨?_, (Nat.cast_le.2 hok.2.2.2.1).trans (by push_cast; exact hmem_unif),
      hok.2.2.2.2.1, hrd_c, hpart_c⟩
    rw [isApproxDensest_iff]
    rw [← hopt.density_eq_maxDensity]
    have h1 := hok.2.2.1 le_rfl Sopt Topt hopt.1 hopt.2.1 (by simp [c]) (by simp [c])
    simp only [Real.sqrt_one, mul_one] at h1
    exact h1.trans (mul_le_mul (by linarith) hok.2.1 hok.1 (by positivity))
  by_cases hn10 : n ≤ 10000
  · have hsm : (edgeFinset G).card ≤ 2 * mpcNearlyLinearFetchCap n (ε / 12) :=
      (card_edgeFinset_le_sq G).trans (hsmall_n hn10)
    have hdisj : Disjoint (mpcNearlyLinearPMF G c (ε / 12)).support
        {st | ¬ (0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          (∀ {η : ℝ}, 1 ≤ η → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
            c / η ≤ (St.card : ℝ) / (Tt.card : ℝ) →
            (St.card : ℝ) / (Tt.card : ℝ) ≤ c * η →
            density G St Tt ≤
              2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt η * st.bestEst) ∧
          st.peakLocalEdges ≤ 3 * mpcNearlyLinearFetchCap n (ε / 12) ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n (ε / 12) ∧ st.halted = true)} := by
      rw [Set.disjoint_left]
      intro st hst hbad; apply hbad
      rcases mpcRunPMF_small_exact G true hc hε'0 hR1 hsm st hst with
        ⟨h0, hle, happ, hpk, hrd, hhalt⟩
      refine ⟨h0, hle, fun hη St Tt hSt hTt hlo hhi ↦ ?_, by omega, hrd, hhalt⟩
      have h1 := happ hη St Tt hSt hTt hlo hhi
      have hγ : 1 + ε / 12 ≤ (1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3 := by
        rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 - ε / 12) 3)]
        have ha : (1 - ε / 12) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hb : (1 : ℝ) ≤ (1 + ε / 12) ^ 4 := one_le_pow₀ (by linarith)
        have hc' : (1 + ε / 12) ^ 5 = (1 + ε / 12) * (1 + ε / 12) ^ 4 := by ring
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) h0)
    have hfail0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 hdisj
    refine one_sub_le_toOuterMeasure_toReal _ hcov ?_
    rw [hfail0, ENNReal.toReal_zero]; positivity
  · have hjoint := mpc_joint_guarantee G true hc hε'0 hε'1 hn2 hR1 hmem
      (edgeBound := fun r ↦ (n : ℝ) ^ 2 / (1 + ε / 12) ^ (r * (r + 1) / 2)) (by simp [n])
      (fun r hr ↦ by simpa only [↓reduceIte] using he_step r hr) he_end
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogb_cmp : Real.logb (1 + ε / 12) (n : ℝ) ≤ 24 * Real.logb (1 + ε) (n : ℝ) := by
      rw [Real.logb, Real.logb]
      have h1 : Real.log (n : ℝ) / Real.log (1 + ε / 12) ≤ Real.log (n : ℝ) / (ε / 24) :=
        div_le_div_of_nonneg_left hlogn (by positivity)
          (by have := half_le_log_one_add hε'0.le hε'1.le; linarith)
      have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
        div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith))
          (by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith)
      have heq : Real.log (n : ℝ) / (ε / 24) = 24 * (Real.log (n : ℝ) / ε) := by ring
      linarith
    have h72 : 72 * Real.logb (1 + ε / 12) (n : ℝ) / (n : ℝ) ^ 6 ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
      have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
      have hn_big : (10001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10001 ≤ n)
      have h1728 : (1728 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hpow]
      calc 72 * Real.logb (1 + ε / 12) (n : ℝ) * (n : ℝ) ^ 4
          ≤ 72 * (24 * Real.logb (1 + ε) (n : ℝ)) * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * 1728 := by ring
        _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h1728 (by positivity)
        _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 4 * (n : ℝ) ^ 2) := by ring
    exact one_sub_le_toOuterMeasure_toReal _ hcov (hjoint.trans (hfail.trans h72))

end MPCMainTheorems

end Papers.arxiv_2311_10924

end
