module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.RuntimeBound
public import Papers.arxiv_2302_13414.Infeasibility

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness and Optimality of Algorithm 1 (Theorem 10)

Optimality and equivalence proofs completing Theorem 10 (`algoTrace_optimal_param`,
`algoTrace_optimal_isOptimalDeviation`, `algoTrace_feasible_iff`, `algoTrace_iff`) for
Algorithm 1 on `(SPEC-LU)` subproblems, from Section 3.4 of Kristóf Bérczi, Lydia Mirabel
Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II: weighted span
objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.algoTrace_optimal_param`: when `algoTrace` exits via `.optimal d D`
  under `IsSpecInterval b`, `d ≤ δ` holds for every feasible canonical pair `(δ, Δ)` inside the
  `(SPEC-LU)` intervals.
- `Papers.arxiv_2302_13414.algoTrace_feasible_iff`: under `IsSpecInterval b` and
  `HasIntReciprocalWeights w`, `algoTrace` terminates within `algoIterBound w hw` steps with exact
  feasibility/infeasibility characterization.
- `Papers.arxiv_2302_13414.algoTrace_optimal_isOptimalDeviation`: under `IsSpecLU b F*` and
  `b.S₀ = ∅ ∨ (b.uout ≤ 0 ∧ 0 ≤ b.lin)`, an `.optimal d D` exit yields an optimal deviation
  vector `canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D`.
- `Papers.arxiv_2302_13414.algoTrace_iff`: complete Theorem 10 statement combining polynomial-time
  termination, `.optimal` / feasibility equivalence, `.infeasible` / infeasibility equivalence, and
  optimality of the returned canonical deviation vector.

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`,
  , lines 846–1240).

## Formalization Notes

- When `b.S₀ ≠ ∅`, `algoTrace` minimizes the parameter shift `d` rather than `weightedSpan` unless
  `b.uout ≤ 0` and `0 ≤ b.lin` (for the general bound-constrained reduction, `solveWeightedSpan`
  bounds `weightedSpan` of the reconstructed `liftDev` vector via `algoTrace_optimal_param`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

section Correctness

variable {S : Type*} [DecidableEq S]

private lemma algoTrace_optimal_extract {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {q1 : ℕ} {d D : ℝ},
      algoTrace oracle b FStar c w q1 = .optimal d D →
      ∃ (q : ℕ) (stq : AlgoState S), q < q1 ∧
        algoTrace oracle b FStar c w q = .running stq ∧
        algoStep oracle b FStar c w stq = .optimal d D ∧ d = stq.d ∧ D = stq.D
  | 0, _, _, h => by
    rw [algoTrace_zero] at h
    cases h
  | k + 1, d, D, h => by
    rw [algoTrace_succ] at h
    cases ht : algoTrace oracle b FStar c w k with
    | optimal d' D' =>
      rw [ht] at h
      dsimp only at h
      rw [AlgoRunState.optimal.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨q, stq, hqk, hq, hs, hd, hD⟩ := algoTrace_optimal_extract ht
      exact ⟨q, stq, hqk.trans (Nat.lt_succ_self k), hq, hs, hd, hD⟩
    | infeasible =>
      rw [ht] at h
      cases h
    | running st =>
      rw [ht] at h
      dsimp only at h
      cases hs : algoStep oracle b FStar c w st with
      | cont _ _ _ _ => rw [hs] at h; cases h
      | infeasible _ => rw [hs] at h; cases h
      | optimal d' D' =>
        rw [hs] at h
        dsimp only at h
        rw [AlgoRunState.optimal.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨_, hd, hD⟩ := algoStep_optimal_iff.mp hs
        exact ⟨k, st, Nat.lt_succ_self k, ht, hs, hd, hD⟩

omit [DecidableEq S] in
private lemma initDelta_le_of_inBound {b : SpecLUBounds S} {δ Δ : ℝ} (hδ : 0 ≤ δ)
    (hin : inBound b.lin b.uin (δ + Δ)) (hout : inBound b.lout b.uout Δ) :
    initDelta b ≤ δ := by
  rw [initDelta_def]
  cases hlin : b.lin with
  | bot => exact hδ
  | coe lin =>
    cases huout : b.uout with
    | top => exact hδ
    | coe uout =>
      have h1 : lin ≤ δ + Δ := by simpa [hlin] using hin.1
      have h2 : Δ ≤ uout := by simpa [huout] using hout.2
      exact max_le (by linarith) hδ

private lemma exists_crossing_step {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} (f : AlgoState S → ℝ) (r : ℝ)
    (h0 : f (algoInit oracle b FStar c w) ≤ r) :
    ∀ {q : ℕ} {stq : AlgoState S},
      algoTrace oracle b FStar c w q = .running stq → r < f stq →
      ∃ (q' : ℕ) (st next : AlgoState S) (case : AlgoCase) (δ' Δ' : ℝ),
        q' < q ∧
        algoTrace oracle b FStar c w q' = .running st ∧
        algoStep oracle b FStar c w st = .cont case δ' Δ' next ∧
        f st ≤ r ∧ r < f next
  | 0, _, hq, hlt => by
    rw [algoTrace_zero, AlgoRunState.running.injEq] at hq
    subst hq
    exact absurd hlt (not_lt_of_ge h0)
  | k + 1, st1, hk1, hlt => by
    rw [algoTrace_succ] at hk1
    cases htk : algoTrace oracle b FStar c w k with
    | optimal _ _ => rw [htk] at hk1; cases hk1
    | infeasible => rw [htk] at hk1; cases hk1
    | running stk =>
      rw [htk] at hk1
      dsimp only at hk1
      cases hs : algoStep oracle b FStar c w stk with
      | optimal _ _ => rw [hs] at hk1; cases hk1
      | infeasible _ => rw [hs] at hk1; cases hk1
      | cont case δ' Δ' next =>
        rw [hs] at hk1
        dsimp only at hk1
        rw [AlgoRunState.running.injEq] at hk1
        subst hk1
        by_cases hstk : f stk ≤ r
        · exact ⟨k, stk, next, case, δ', Δ', Nat.lt_succ_self k, htk, hs, hstk, hlt⟩
        · obtain ⟨q', st', next', case', δ'', Δ'', hqk, hq', hs', h1, h2⟩ :=
            exists_crossing_step f r h0 htk (lt_of_not_ge hstk)
          exact ⟨q', st', next', case', δ'', Δ'', hqk.trans (Nat.lt_succ_self k), hq', hs', h1, h2⟩

private lemma ineq_le_zero_of_eq {ℱ : Set (Finset S)} {b : SpecLUBounds S} {FStar F : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) {d1 D1 δ Δ : ℝ}
    (hin1 : inBound b.lin b.uin (d1 + D1)) (hout1 : inBound b.lout b.uout D1)
    (hin2 : inBound b.lin b.uin (δ + Δ)) (hout2 : inBound b.lout b.uout Δ)
    (hF : F ∈ ℱ)
    (hfeas : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
      (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ))
    (heq : setCost (curCost b FStar c w d1 D1) FStar =
      setCost (curCost b FStar c w d1 D1) F) :
    (d1 - δ) * mu w b.S₀ (FStar \ F) + (D1 - Δ) * (mu w b.S₀ FStar - mu w b.S₀ F) ≤ 0 := by
  have h1 : setCost (curCost b FStar c w δ Δ) FStar -
      setCost (curCost b FStar c w δ Δ) F ≤ 0 := by
    have hopt := hfeas.1.2 F hF
    change setCost (curCost b FStar c w δ Δ) FStar ≤ setCost (curCost b FStar c w δ Δ) F at hopt
    exact sub_nonpos.mpr hopt
  have hstep := setCost_curCost_sub_step FStar F c hw hin2 hout2 hin1 hout1 (b := b)
  rw [heq, sub_self] at hstep
  linarith

private lemma ineq_pos_of_mu_eq {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {d1 D1 δ Δ : ℝ} (hd : δ < d1) (hmu : mu w S₀ F = mu w S₀ FStar) (hne : F \ S₀ ≠ FStar \ S₀)
    (hle : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) ≤ 0) :
    False := by
  have hpos := mul_pos (sub_pos.mpr hd) (mu_sdiff_pos_of_ne_of_mu_eq hw hmu hne)
  rw [hmu, sub_self, mul_zero, add_zero] at hle
  linarith

private lemma ineq_pos_of_uout {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {d1 D1 δ Δ uout : ℝ} (hd : δ < d1) (hD1 : D1 = uout) (hΔ : Δ ≤ uout)
    (hmu : mu w S₀ F < mu w S₀ FStar)
    (hle : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) ≤ 0) :
    False := by
  have h1 : 0 < (d1 - δ) * mu w S₀ (FStar \ F) :=
    mul_pos (sub_pos.mpr hd) (mu_sdiff_pos_of_mu_lt hw hmu)
  have h2 : 0 ≤ (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) :=
    mul_nonneg (sub_nonneg.mpr (hD1 ▸ hΔ)) (sub_nonneg.mpr hmu.le)
  linarith

private lemma ineq_pos_of_uin {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {d1 D1 δ Δ uin : ℝ} (hd : δ < d1) (hsum1 : d1 + D1 = uin) (hsum2 : δ + Δ ≤ uin)
    (hmu : mu w S₀ F < mu w S₀ FStar) (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀))
    (hle : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) ≤ 0) :
    False := by
  have hid : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) =
      ((d1 + D1) - (δ + Δ)) * (mu w S₀ FStar - mu w S₀ F) + (d1 - δ) * mu w S₀ (F \ FStar) := by
    rw [mu_sub_mu w S₀ FStar F]
    ring
  have h1 : 0 ≤ ((d1 + D1) - (δ + Δ)) * (mu w S₀ FStar - mu w S₀ F) :=
    mul_nonneg (sub_nonneg.mpr (hsum1 ▸ hsum2)) (sub_nonneg.mpr hmu.le)
  have h2 : 0 < (d1 - δ) * mu w S₀ (F \ FStar) :=
    mul_pos (sub_pos.mpr hd) (mu_sdiff_pos_of_not_subset hw hsub)
  linarith

private lemma ineq_pos_of_lout {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {d1 D1 δ Δ lout : ℝ} (hd : δ < d1) (hD1 : D1 = lout) (hΔ : lout ≤ Δ)
    (hmu : mu w S₀ FStar < mu w S₀ F) (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀))
    (hle : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) ≤ 0) :
    False := by
  have h1 : 0 < (d1 - δ) * mu w S₀ (FStar \ F) :=
    mul_pos (sub_pos.mpr hd) (mu_sdiff_pos_of_not_subset hw hsub)
  have h2 : 0 ≤ (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hD1 ▸ hΔ)) (sub_nonpos.mpr hmu.le)
  linarith

private lemma ineq_pos_of_lin {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {d1 D1 δ Δ lin : ℝ} (hd : δ < d1) (hsum1 : d1 + D1 = lin) (hsum2 : lin ≤ δ + Δ)
    (hmu : mu w S₀ FStar < mu w S₀ F)
    (hle : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) ≤ 0) :
    False := by
  have hid : (d1 - δ) * mu w S₀ (FStar \ F) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ F) =
      ((δ + Δ) - (d1 + D1)) * (mu w S₀ F - mu w S₀ FStar) + (d1 - δ) * mu w S₀ (F \ FStar) := by
    have hmu_eq : mu w S₀ FStar = mu w S₀ F + mu w S₀ (FStar \ F) - mu w S₀ (F \ FStar) := by
      linarith [mu_sub_mu w S₀ FStar F]
    rw [hmu_eq]
    ring
  have h1 : 0 ≤ ((δ + Δ) - (d1 + D1)) * (mu w S₀ F - mu w S₀ FStar) :=
    mul_nonneg (sub_nonneg.mpr (hsum1 ▸ hsum2)) (sub_nonneg.mpr hmu.le)
  have h2 : 0 < (d1 - δ) * mu w S₀ (F \ FStar) :=
    mul_pos (sub_pos.mpr hd) (mu_sdiff_pos_of_mu_gt hw hmu)
  linarith

private lemma ineq_pos_of_pair {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar A B : Finset S}
    {d1 D1 δ Δ : ℝ} (hd : δ < d1) (hA : mu w S₀ A < mu w S₀ FStar)
    (hB : mu w S₀ FStar < mu w S₀ B)
    (hleA : (d1 - δ) * mu w S₀ (FStar \ A) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ A) ≤ 0)
    (hleB : (d1 - δ) * mu w S₀ (FStar \ B) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ B) ≤ 0) :
    False := by
  have hα : 0 < mu w S₀ B - mu w S₀ FStar := sub_pos.mpr hB
  have hβ : 0 < mu w S₀ FStar - mu w S₀ A := sub_pos.mpr hA
  have hsum :
      (mu w S₀ B - mu w S₀ FStar) *
          ((d1 - δ) * mu w S₀ (FStar \ A) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ A)) +
        (mu w S₀ FStar - mu w S₀ A) *
          ((d1 - δ) * mu w S₀ (FStar \ B) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ B)) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le hleA)
      (mul_nonpos_of_nonneg_of_nonpos hβ.le hleB)
  have hid :
      (mu w S₀ B - mu w S₀ FStar) *
          ((d1 - δ) * mu w S₀ (FStar \ A) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ A)) +
        (mu w S₀ FStar - mu w S₀ A) *
          ((d1 - δ) * mu w S₀ (FStar \ B) + (D1 - Δ) * (mu w S₀ FStar - mu w S₀ B)) =
      (d1 - δ) * ((mu w S₀ B - mu w S₀ FStar) * mu w S₀ (FStar \ A) +
        (mu w S₀ FStar - mu w S₀ A) * mu w S₀ (FStar \ B)) := by ring
  have h1 : 0 < (mu w S₀ B - mu w S₀ FStar) * mu w S₀ (FStar \ A) :=
    mul_pos hα (mu_sdiff_pos_of_mu_lt hw hA)
  have h2 : 0 ≤ (mu w S₀ FStar - mu w S₀ A) * mu w S₀ (FStar \ B) :=
    mul_nonneg hβ.le (mu_nonneg hw _ _)
  have hpos : 0 < (d1 - δ) * ((mu w S₀ B - mu w S₀ FStar) * mu w S₀ (FStar \ A) +
      (mu w S₀ FStar - mu w S₀ A) * mu w S₀ (FStar \ B)) :=
    mul_pos (sub_pos.mpr hd) (by linarith)
  linarith

/-- Whenever `algoTrace` terminates with `.optimal d D` under `IsSpecInterval b`, we have `d ≤ δ`
for any feasible canonical vector `canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ`
with `0 ≤ δ`, `δ + Δ ∈ [b.lin, b.uin]`, and `Δ ∈ [b.lout, b.uout]`. -/
theorem algoTrace_optimal_param {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {q1 : ℕ} {d D : ℝ} (htrace : algoTrace oracle b FStar c w q1 = .optimal d D)
    {δ Δ : ℝ} (hδ : 0 ≤ δ) (hin : inBound b.lin b.uin (δ + Δ)) (hout : inBound b.lout b.uout Δ)
    (hfeas : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
      (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ)) :
    d ≤ δ := by
  obtain ⟨q, stq, _, hq, _, rfl, _⟩ := algoTrace_optimal_extract htrace
  by_contra hlt
  rw [not_le] at hlt
  have h0 : (algoInit oracle b FStar c w).d ≤ δ := initDelta_le_of_inBound hδ hin hout
  obtain ⟨q', st, next, case, δ', Δ', _, hq', hstep, _, hlt_next⟩ :=
    exists_crossing_step (fun s : AlgoState S ↦ s.d) δ h0 hq hlt
  have hinv := (algoTrace_invariant hb hw hor q').1 st hq'
  have hq1' : algoTrace oracle b FStar c w (q' + 1) = .running next := by
    rw [algoTrace_succ_running hq', hstep]
  have hinv' := (algoTrace_invariant hb hw hor (q' + 1)).1 next hq1'
  have hstF_mem : st.F ∈ ℱ := by rw [hinv.2.2.2.1]; exact (hor _).1
  have hcor := lemma_inv_min_cost_span_correction hb hw hor hq' hstep
  have hineqF := ineq_le_zero_of_eq hw hinv'.1 hinv'.2.1 hin hout hstF_mem hfeas hcor
  have hsp := algoStep_cont_spec hstep
  have hneq := algoStep_cont_next_eq hstep
  have hdelta_ne : δ' ≠ 0 := by linarith [hneq.2.1]
  have hbd := (lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval
    hb hw hor hq').2.2 hstep
  cases case with
  | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
  | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hsp
  | c1_1 | c1_2_1 =>
    exact ineq_pos_of_mu_eq hw hlt_next hsp.1 hsp.2.1 hineqF
  | c2_1_1 =>
    exact hdelta_ne ((claim_inv_min_cost_span_nonneg_of_delta hb hw hor hq' hstep).2.2.1.mpr
      (Or.inl rfl))
  | c4_1_1 =>
    exact hdelta_ne ((claim_inv_min_cost_span_nonneg_of_delta hb hw hor hq' hstep).2.2.1.mpr
      (Or.inr rfl))
  | c2_2_1 =>
    rcases hsp with ⟨hmu, _, uout, huout, _, _, rfl, _⟩
    have hΔ' : Δ ≤ uout := by simpa [huout] using hout.2
    exact ineq_pos_of_uout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hineqF
  | c3_2_1 =>
    rcases hsp with ⟨hmu, _, _, uout, huout, _, _, rfl, _⟩
    have hΔ' : Δ ≤ uout := by simpa [huout] using hout.2
    exact ineq_pos_of_uout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hineqF
  | c2_1_2_1 =>
    rcases hsp with ⟨hmu, _, _, uin, huin, _, hsub, _⟩
    have hsum1 : next.d + next.D = uin :=
      WithTop.coe_injective ((hbd.2.2.1 (Or.inl rfl)).trans huin)
    have hsum2 : δ + Δ ≤ uin := by simpa [huin] using hin.2
    exact ineq_pos_of_uin hw hlt_next hsum1 hsum2 hmu hsub hineqF
  | c2_2_2_1 =>
    rcases hsp with ⟨hmu, _, _, uin, _, huin, _, _, hsub, _⟩
    have hsum1 : next.d + next.D = uin :=
      WithTop.coe_injective ((hbd.2.2.1 (Or.inr (Or.inl rfl))).trans huin)
    have hsum2 : δ + Δ ≤ uin := by simpa [huin] using hin.2
    exact ineq_pos_of_uin hw hlt_next hsum1 hsum2 hmu hsub hineqF
  | c3_1_2_1 =>
    rcases hsp with ⟨hmu, _, _, _, uin, huin, _, hsub, _⟩
    have hsum1 : next.d + next.D = uin :=
      WithTop.coe_injective ((hbd.2.2.1 (Or.inr (Or.inr (Or.inl rfl)))).trans huin)
    have hsum2 : δ + Δ ≤ uin := by simpa [huin] using hin.2
    exact ineq_pos_of_uin hw hlt_next hsum1 hsum2 hmu hsub hineqF
  | c3_2_2_1 =>
    rcases hsp with ⟨hmu, _, _, uout, uin, _, huin, _, _, hsub, _⟩
    have hsum1 : next.d + next.D = uin :=
      WithTop.coe_injective ((hbd.2.2.1 (Or.inr (Or.inr (Or.inr rfl)))).trans huin)
    have hsum2 : δ + Δ ≤ uin := by simpa [huin] using hin.2
    exact ineq_pos_of_uin hw hlt_next hsum1 hsum2 hmu hsub hineqF
  | c3_1_1 =>
    rcases hsp with ⟨hmu, Z, _, _, _, _, _, _, _, hZ'⟩
    obtain ⟨hZmem, hZmu, hZeq⟩ := hinv'.2.2.2.2.2.2 Z hZ'
    have hineqZ := ineq_le_zero_of_eq hw hinv'.1 hinv'.2.1 hin hout hZmem hfeas hZeq
    exact ineq_pos_of_pair hw hlt_next hmu hZmu hineqF hineqZ
  | c4_1_2_1 =>
    rcases hsp with ⟨hmu, _, _, lout, hlout, _, hsub, _, rfl, _⟩
    have hΔ' : lout ≤ Δ := by simpa [hlout] using hout.1
    exact ineq_pos_of_lout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hsub hineqF
  | c4_2_2_1 =>
    rcases hsp with ⟨hmu, _, _, lout, _, hlout, _, _, hsub, _, rfl, _⟩
    have hΔ' : lout ≤ Δ := by simpa [hlout] using hout.1
    exact ineq_pos_of_lout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hsub hineqF
  | c5_1_2_1 =>
    rcases hsp with ⟨hmu, _, _, _, lout, hlout, _, hsub, _, rfl, _⟩
    have hΔ' : lout ≤ Δ := by simpa [hlout] using hout.1
    exact ineq_pos_of_lout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hsub hineqF
  | c5_2_2_1 =>
    rcases hsp with ⟨hmu, _, _, lin, lout, _, hlout, _, _, hsub, _, rfl, _⟩
    have hΔ' : lout ≤ Δ := by simpa [hlout] using hout.1
    exact ineq_pos_of_lout hw hlt_next (by rw [hneq.2.2.1]; ring) hΔ' hmu hsub hineqF
  | c4_2_1 =>
    rcases hsp with ⟨hmu, _, lin, hlin, _⟩
    have hsum1 : next.d + next.D = lin :=
      WithBot.coe_injective ((hbd.2.2.2 (Or.inl rfl)).trans hlin)
    have hsum2 : lin ≤ δ + Δ := by simpa [hlin] using hin.1
    exact ineq_pos_of_lin hw hlt_next hsum1 hsum2 hmu hineqF
  | c5_2_1 =>
    rcases hsp with ⟨hmu, _, _, lin, hlin, _⟩
    have hsum1 : next.d + next.D = lin :=
      WithBot.coe_injective ((hbd.2.2.2 (Or.inr rfl)).trans hlin)
    have hsum2 : lin ≤ δ + Δ := by simpa [hlin] using hin.1
    exact ineq_pos_of_lin hw hlt_next hsum1 hsum2 hmu hineqF
  | c5_1_1 =>
    rcases hsp with ⟨hmu, X, _, _, _, _, _, hX', _⟩
    obtain ⟨hXmem, hXmu, hXeq⟩ := hinv'.2.2.2.2.1 X hX'
    have hineqX := ineq_le_zero_of_eq hw hinv'.1 hinv'.2.1 hin hout hXmem hfeas hXeq
    exact ineq_pos_of_pair hw hlt_next hXmu hmu hineqX hineqF

private lemma feasible_mem_S₀_eq_zero {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ}
    {b : SpecLUBounds S} {w qv : S → ℝ}
    (hqv : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) qv)
    {s : S} (hs : s ∈ b.S₀) : qv s = 0 := by
  have hqs := hqv.2 s
  simp only [SpecLUBounds.lower_of_mem_S₀ _ _ _ hs, SpecLUBounds.upper_of_mem_S₀ _ _ _ hs,
    inBound_iff, botLe_coe, leTop_coe] at hqs
  exact le_antisymm hqs.2 hqs.1

private lemma setCost_eq_sum_sdiff_of_feasible {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : S → ℝ} {b : SpecLUBounds S} {w qv : S → ℝ}
    (hqv : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) qv)
    (A : Finset S) : setCost qv A = ∑ s ∈ A \ b.S₀, qv s := by
  have hdisj : Disjoint (A ∩ b.S₀) (A \ b.S₀) :=
    Finset.disjoint_left.mpr fun s ha hb' ↦
      (Finset.mem_sdiff.mp hb').2 (Finset.mem_inter.mp ha).2
  have hun : (A ∩ b.S₀) ∪ (A \ b.S₀) = A := by
    ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  conv_lhs => rw [setCost_def, ← hun, Finset.sum_union hdisj]
  have h0 : ∑ s ∈ A ∩ b.S₀, qv s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ feasible_mem_S₀_eq_zero hqv (Finset.mem_inter.mp hs).2
  rw [h0, zero_add]

private lemma feasible_D_le_of_empty_FStar_sdiff [Fintype S] [Nonempty S]
    {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    (hempty : FStar \ b.S₀ = ∅) (h2 : ((Finset.univ \ FStar) \ b.S₀).Nonempty)
    (huout : b.uout ≤ (0 : WithTop ℝ))
    {q1 : ℕ} {d D : ℝ} (htrace : algoTrace oracle b FStar c w q1 = .optimal d D)
    {qv : S → ℝ} (hqv : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) qv) :
    let Δq := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * qv s)
    Δq ≤ D := by
  classical
  intro Δq
  obtain ⟨q0, stq, _, hq0, _, _, rfl⟩ := algoTrace_optimal_extract htrace
  obtain ⟨s2, hs2⟩ := h2
  have hs2₀ : s2 ∉ b.S₀ := (Finset.mem_sdiff.mp hs2).2
  have hs2F : s2 ∉ FStar := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs2).1).2
  have hΔ_le_uout : leTop Δq b.uout := by
    have hq2 := (hqv.2 s2).2
    rw [SpecLUBounds.upper_of_notMem _ _ _ hs2₀ hs2F, leTop_scaleTop_iff (inv_pos.mpr (hw s2)),
      div_inv_eq_mul, mul_comm] at hq2
    exact leTop.le_trans hq2 (Finset.inf'_le (fun s ↦ w s * qv s) (Finset.mem_univ s2))
  have hD0_ge : -(algoInit oracle b FStar c w).D ≤ -Δq := by
    rw [neg_le_neg_iff, algoInit_D, initDeltaShift_def]
    cases hu : b.uout with
    | top => rw [hu] at huout; exact absurd huout (by simp)
    | coe uout => simpa [hu] using hΔ_le_uout
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q', st, next, case, δ', Δ', _, hq', hstep, _, hlt_next⟩ :=
    exists_crossing_step (fun s : AlgoState S ↦ -s.D) (-Δq) hD0_ge hq0 (neg_lt_neg hlt)
  have hlt_next' : next.D < Δq := by linarith
  have hinv := (algoTrace_invariant hb.isSpecInterval hw hor q').1 st hq'
  have hq1' : algoTrace oracle b FStar c w (q' + 1) = .running next := by
    rw [algoTrace_succ_running hq', hstep]
  have hinv' := (algoTrace_invariant hb.isSpecInterval hw hor (q' + 1)).1 next hq1'
  have hstF_mem : st.F ∈ ℱ := by rw [hinv.2.2.2.1]; exact (hor _).1
  have hcor := lemma_inv_min_cost_span_correction hb.isSpecInterval hw hor hq' hstep
  have hsp := algoStep_cont_spec hstep
  have hmuF_zero : mu w b.S₀ FStar = 0 := by
    rwa [mu_eq_zero_iff hw, ← Finset.sdiff_eq_empty_iff_subset]
  have hsub_triv : FStar \ b.S₀ ⊆ st.F \ b.S₀ := by rw [hempty]; exact Finset.empty_subset _
  have hmu_stF : mu w b.S₀ FStar < mu w b.S₀ st.F := by
    cases case with
    | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hsp
    | c1_1 | c1_2_1 =>
      have hne : st.F \ b.S₀ ≠ FStar \ b.S₀ := hsp.2.1
      have hm0 : mu w b.S₀ st.F = 0 := hsp.1.trans hmuF_zero
      rw [mu_eq_zero_iff hw, ← Finset.sdiff_eq_empty_iff_subset] at hm0
      exact absurd (hm0.trans hempty.symm) hne
    | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      exact absurd hsp.1 (not_lt_of_ge (hmuF_zero ▸ mu_nonneg hw b.S₀ st.F))
    | c4_1_1 | c4_2_1 => exact hsp.1
    | c4_1_2_1 =>
      rcases hsp with ⟨_, _, _, _, _, _, hns, _⟩
      exact absurd hsub_triv hns
    | c4_2_2_1 =>
      rcases hsp with ⟨_, _, _, _, _, _, _, _, hns, _⟩
      exact absurd hsub_triv hns
    | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      rcases hsp with ⟨_, X, hX, _⟩
      have hXmu := (hinv.2.2.2.2.1 X hX).2.1
      exact absurd hXmu (not_lt_of_ge (hmuF_zero ▸ mu_nonneg hw b.S₀ X))
  have hmFF : mu w b.S₀ (FStar \ st.F) = 0 := by
    rw [mu_eq_zero_iff hw]
    intro s hs
    by_contra hns
    have hm : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hns⟩
    rw [hempty] at hm; simp at hm
  have hc_eq : setCost c FStar - setCost c st.F = -next.D * mu w b.S₀ st.F := by
    have hs := setCost_curCost_sub FStar st.F c hw hinv'.1 hinv'.2.1 (b := b)
    rw [hcor, sub_self, hmFF, mul_zero, sub_zero, hmuF_zero, zero_sub] at hs
    linarith
  have hq_ineq : setCost c FStar - setCost c st.F + Δq * mu w b.S₀ st.F ≤ 0 := by
    have hopt := hqv.1.2 st.F hstF_mem
    simp only [setCost_sub] at hopt
    have hq_sub : setCost qv FStar - setCost qv st.F =
        setCost qv (FStar \ st.F) - setCost qv (st.F \ FStar) := setCost_sub_setCost qv FStar st.F
    have hq_0 : setCost qv (FStar \ st.F) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ feasible_mem_S₀_eq_zero hqv ?_
      by_contra hn
      have hm : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hn⟩
      rw [hempty] at hm; simp at hm
    have hq_lb : Δq * mu w b.S₀ (st.F \ FStar) ≤ setCost qv (st.F \ FStar) := by
      rw [setCost_eq_sum_sdiff_of_feasible hqv _, mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hqs : Δq ≤ w s * qv s := Finset.inf'_le (fun z ↦ w z * qv z) (Finset.mem_univ s)
      rw [mul_comm Δq (w s)⁻¹, ← div_eq_inv_mul, div_le_iff₀ (hw s)]
      linarith
    have hmu_eq' : mu w b.S₀ (st.F \ FStar) = mu w b.S₀ st.F := by
      have hm := mu_sub_mu w b.S₀ FStar st.F
      rw [hmuF_zero, hmFF, zero_sub, zero_sub] at hm
      linarith
    rw [hq_0, zero_sub] at hq_sub
    rw [hmu_eq'] at hq_lb
    linarith
  have hprod : 0 < (Δq - next.D) * mu w b.S₀ st.F :=
    mul_pos (sub_pos.mpr hlt_next') (by linarith)
  linarith

private lemma feasible_sum_le_of_empty_compl_sdiff [Fintype S] [Nonempty S]
    {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    (hempty : (Finset.univ \ FStar) \ b.S₀ = ∅) (h1 : (FStar \ b.S₀).Nonempty)
    (hlin : ((0 : ℝ) : WithBot ℝ) ≤ b.lin) (huout : b.uout ≤ (0 : WithTop ℝ))
    {q1 : ℕ} {d D : ℝ} (htrace : algoTrace oracle b FStar c w q1 = .optimal d D)
    {qv : S → ℝ} (hqv : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) qv) :
    let xq := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * qv s)
    d + D ≤ xq := by
  classical
  intro xq
  obtain ⟨q0, stq, _, hq0, _, rfl, rfl⟩ := algoTrace_optimal_extract htrace
  obtain ⟨s1, hs1⟩ := h1
  have hs1F : s1 ∈ FStar := (Finset.mem_sdiff.mp hs1).1
  have hs1₀ : s1 ∉ b.S₀ := (Finset.mem_sdiff.mp hs1).2
  have hlin_le_xq : botLe b.lin xq := by
    have hq1 := (hqv.2 s1).1
    rw [SpecLUBounds.lower_of_mem_FStar _ _ _ hs1₀ hs1F, botLe_scaleBot_iff (inv_pos.mpr (hw s1)),
      div_inv_eq_mul, mul_comm] at hq1
    exact botLe.trans_le hq1 (Finset.le_sup' (fun s ↦ w s * qv s) (Finset.mem_univ s1))
  have hx0_le : (algoInit oracle b FStar c w).d + (algoInit oracle b FStar c w).D ≤ xq := by
    rw [algoInit_d, algoInit_D, initDelta_def, initDeltaShift_def]
    cases hl : b.lin with
    | bot => rw [hl] at hlin; exact absurd hlin (by simp)
    | coe lin =>
      cases hu : b.uout with
      | top => rw [hu] at huout; exact absurd huout (by simp)
      | coe uout =>
        dsimp only
        have hl0 : 0 ≤ lin := by simpa [hl] using hlin
        have hu0 : uout ≤ 0 := by simpa [hu] using huout
        have hlin_xq : lin ≤ xq := by simpa [hl] using hlin_le_xq
        rw [max_eq_left (by linarith)]
        linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q', st, next, case, δ', Δ', _, hq', hstep, _, hlt_next⟩ :=
    exists_crossing_step (fun s : AlgoState S ↦ s.d + s.D) xq hx0_le hq0 hlt
  have hinv := (algoTrace_invariant hb.isSpecInterval hw hor q').1 st hq'
  have hq1' : algoTrace oracle b FStar c w (q' + 1) = .running next := by
    rw [algoTrace_succ_running hq', hstep]
  have hinv' := (algoTrace_invariant hb.isSpecInterval hw hor (q' + 1)).1 next hq1'
  have hstF_mem : st.F ∈ ℱ := by rw [hinv.2.2.2.1]; exact (hor _).1
  have hcor := lemma_inv_min_cost_span_correction hb.isSpecInterval hw hor hq' hstep
  have hsp := algoStep_cont_spec hstep
  have hsub_compl : ∀ A : Finset S, A \ b.S₀ ⊆ FStar \ b.S₀ := by
    intro A s hs
    obtain ⟨_, hs₀⟩ := Finset.mem_sdiff.mp hs
    refine Finset.mem_sdiff.mpr ⟨?_, hs₀⟩
    by_contra hn
    have hm : s ∈ (Finset.univ \ FStar) \ b.S₀ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hn⟩, hs₀⟩
    rw [hempty] at hm; simp at hm
  have hmu_le_all : ∀ A : Finset S, mu w b.S₀ A ≤ mu w b.S₀ FStar :=
    fun A ↦ invWeightSum_le_of_subset hw (hsub_compl A)
  have hmu_stF : mu w b.S₀ st.F < mu w b.S₀ FStar := by
    cases case with
    | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hsp
    | c1_1 | c1_2_1 =>
      have hne := hsp.2.1
      have hm0 : mu w b.S₀ (st.F \ FStar) = 0 := by
        rw [mu_eq_zero_iff hw]
        intro s hs
        by_contra hn₀
        have hm := hsub_compl st.F (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hn₀⟩)
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hm).1
      have hzero : mu w b.S₀ (FStar \ st.F) = 0 := by
        linarith [mu_sub_mu w b.S₀ FStar st.F, hsp.1]
      rw [mu_eq_zero_iff hw] at hzero
      have hsub1 : FStar \ b.S₀ ⊆ st.F \ b.S₀ := by
        intro s hs
        by_contra hns
        have hn₀ := (Finset.mem_sdiff.mp hs).2
        have hst : s ∉ st.F := fun hF ↦ hns (Finset.mem_sdiff.mpr ⟨hF, hn₀⟩)
        exact hn₀ (hzero (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hst⟩))
      exact absurd (Finset.Subset.antisymm (hsub_compl st.F) hsub1) hne
    | c2_1_1 | c2_2_1 => exact hsp.1
    | c2_1_2_1 =>
      rcases hsp with ⟨_, _, _, uin, _, _, hns, _⟩
      exact absurd (hsub_compl st.F) hns
    | c2_2_2_1 =>
      rcases hsp with ⟨_, _, _, _, _, _, _, _, hns, _⟩
      exact absurd (hsub_compl st.F) hns
    | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      rcases hsp with ⟨_, Z, hZ, _⟩
      exact absurd (hinv.2.2.2.2.2.2 Z hZ).2.1 (not_lt_of_ge (hmu_le_all Z))
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      exact absurd hsp.1 (not_lt_of_ge (hmu_le_all st.F))
  have hmFF : mu w b.S₀ (st.F \ FStar) = 0 := by
    rw [mu_eq_zero_iff hw]
    intro s hs
    by_contra hn
    have hmem := hsub_compl st.F (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hn⟩)
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hmem).1
  have hmu_eq' : mu w b.S₀ FStar - mu w b.S₀ st.F = mu w b.S₀ (FStar \ st.F) := by
    linarith [mu_sub_mu w b.S₀ FStar st.F]
  have hc_eq : setCost c FStar - setCost c st.F = (next.d + next.D) * mu w b.S₀ (FStar \ st.F) := by
    have hs := setCost_curCost_sub FStar st.F c hw hinv'.1 hinv'.2.1 (b := b)
    rw [hcor, sub_self, hmu_eq'] at hs
    linarith
  have hq_ineq : setCost c FStar - setCost c st.F - xq * mu w b.S₀ (FStar \ st.F) ≤ 0 := by
    have hopt := hqv.1.2 st.F hstF_mem
    simp only [setCost_sub] at hopt
    have hq_sub : setCost qv FStar - setCost qv st.F =
        setCost qv (FStar \ st.F) - setCost qv (st.F \ FStar) := setCost_sub_setCost qv FStar st.F
    have hq_0 : setCost qv (st.F \ FStar) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ feasible_mem_S₀_eq_zero hqv ?_
      by_contra hn
      have hm := hsub_compl st.F (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hn⟩)
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hm).1
    have hq_ub : setCost qv (FStar \ st.F) ≤ xq * mu w b.S₀ (FStar \ st.F) := by
      rw [setCost_eq_sum_sdiff_of_feasible hqv _, mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hqs : w s * qv s ≤ xq := Finset.le_sup' (fun z ↦ w z * qv z) (Finset.mem_univ s)
      rw [mul_comm xq (w s)⁻¹, ← div_eq_inv_mul, le_div_iff₀ (hw s)]
      linarith
    rw [hq_0, sub_zero] at hq_sub
    linarith
  have hprod : 0 < ((next.d + next.D) - xq) * mu w b.S₀ (FStar \ st.F) :=
    mul_pos (sub_pos.mpr hlt_next) (mu_sdiff_pos_of_mu_lt hw hmu_stF)
  linarith

omit [DecidableEq S] in
private lemma weightedSpan_zero_of_const [Fintype S] [Nonempty S] (w p : S → ℝ) (v : ℝ)
    (hc : ∀ s, w s * p s = v) : weightedSpan w p = 0 := by
  have hs := weightedSpan_le_of_bounds (w := w) (p := p) (fun s ↦ (hc s).ge) (fun s ↦ (hc s).le)
  linarith [weightedSpan_nonneg w p]

private lemma weightedSpan_canonDev_of_empty_FStar_sdiff [Fintype S] [Nonempty S]
    {b : SpecLUBounds S} {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hempty : FStar \ b.S₀ = ∅) {d D : ℝ}
    (hout : inBound b.lout b.uout D) (huout : b.uout ≤ (0 : WithTop ℝ)) :
    weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) ≤ -D := by
  have hD0 : D ≤ 0 := WithTop.coe_le_coe.mp (hout.2.trans huout)
  rw [← zero_sub D]
  refine weightedSpan_le_of_bounds (lo := D) (hi := 0) (fun s ↦ ?_) (fun s ↦ ?_)
  · by_cases hs₀ : s ∈ b.S₀
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, mul_zero]; exact hD0
    · have hsF : s ∉ FStar := fun h ↦ by
        have hm : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨h, hs₀⟩
        rw [hempty] at hm; simp at hm
      have hsU : s ∉ FStar ∪ b.S₀ := by rw [Finset.mem_union]; tauto
      rw [canonDev_specLU_of_notMem hw hout hsU, mul_div_cancel₀ _ (hw s).ne']
  · by_cases hs₀ : s ∈ b.S₀
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, mul_zero]
    · have hsF : s ∉ FStar := fun h ↦ by
        have hm : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨h, hs₀⟩
        rw [hempty] at hm; simp at hm
      have hsU : s ∉ FStar ∪ b.S₀ := by rw [Finset.mem_union]; tauto
      rw [canonDev_specLU_of_notMem hw hout hsU, mul_div_cancel₀ _ (hw s).ne']
      exact hD0

private lemma weightedSpan_canonDev_of_empty_compl_sdiff [Fintype S] [Nonempty S]
    {b : SpecLUBounds S} {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hempty : (Finset.univ \ FStar) \ b.S₀ = ∅) {d D : ℝ}
    (hin : inBound b.lin b.uin (d + D)) (hlin : ((0 : ℝ) : WithBot ℝ) ≤ b.lin) :
    weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) ≤ d + D := by
  have hx0 : 0 ≤ d + D := WithBot.coe_le_coe.mp (hlin.trans hin.1)
  rw [← sub_zero (d + D)]
  refine weightedSpan_le_of_bounds (lo := 0) (hi := d + D) (fun s ↦ ?_) (fun s ↦ ?_)
  · by_cases hs₀ : s ∈ b.S₀
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, mul_zero]
    · have hsF : s ∈ FStar := by
        by_contra hn
        have hm : s ∈ (Finset.univ \ FStar) \ b.S₀ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hn⟩, hs₀⟩
        rw [hempty] at hm; simp at hm
      rw [canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀⟩),
        mul_div_cancel₀ _ (hw s).ne']
      exact hx0
  · by_cases hs₀ : s ∈ b.S₀
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, mul_zero]; exact hx0
    · have hsF : s ∈ FStar := by
        by_contra hn
        have hm : s ∈ (Finset.univ \ FStar) \ b.S₀ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hn⟩, hs₀⟩
        rw [hempty] at hm; simp at hm
      rw [canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀⟩),
        mul_div_cancel₀ _ (hw s).ne']

/-- Optimality of the canonical deviation vector returned by `algoTrace` when `.optimal d D`
is reached under `IsSpecLU b FStar` and `b.S₀ = ∅ ∨ (b.uout ≤ 0 ∧ 0 ≤ b.lin)`. -/
theorem algoTrace_optimal_isOptimalDeviation [Fintype S] [Nonempty S]
    {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    (hFStar : FStar ∈ ℱ)
    (hS₀ : b.S₀ = ∅ ∨ (b.uout ≤ (0 : WithTop ℝ) ∧ ((0 : ℝ) : WithBot ℝ) ≤ b.lin))
    {q1 : ℕ} {d D : ℝ} (htrace : algoTrace oracle b FStar c w q1 = .optimal d D) :
    IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w)
      (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) := by
  have hinv := (algoTrace_invariant hb.isSpecInterval hw hor q1).2 d D htrace
  obtain ⟨hin, hout, hd0, hfeas⟩ := hinv
  have hd_nn : 0 ≤ d := (initDelta_nonneg b).trans hd0
  refine ⟨hfeas hFStar, fun qv hqv ↦ ?_⟩
  have hS₀_cond : b.S₀.Nonempty → D ≤ 0 ∧ 0 ≤ d + D := fun hne ↦ by
    rcases hS₀ with hE | ⟨hu, hl⟩
    · exact absurd hne (by simp [hE])
    · exact ⟨WithTop.coe_le_coe.mp (hout.2.trans hu),
        WithBot.coe_le_coe.mp (hl.trans hin.1)⟩
  have hspan_le_d : weightedSpan w
      (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) ≤ d :=
    weightedSpan_canonDev_specLU_le hw hd_nn hin hout hS₀_cond
  by_cases h1 : (FStar \ b.S₀).Nonempty
  · by_cases h2 : ((Finset.univ \ FStar) \ b.S₀).Nonempty
    · obtain ⟨δ, Δ, hδ, hout', hin', hopt⟩ :=
        lemma_inv_min_cost_span_opt_dev_vector_v2 hw hb ⟨qv, hqv⟩
      have hd_le_δ := algoTrace_optimal_param hb.isSpecInterval hw hor htrace hδ hin' hout' hopt.1
      have hS₀' : b.S₀.Nonempty → Δ ≤ 0 ∧ 0 ≤ δ + Δ := fun hne ↦ by
        rcases hS₀ with hE | ⟨hu, hl⟩
        · exact absurd hne (by simp [hE])
        · exact ⟨WithTop.coe_le_coe.mp (hout'.2.trans hu),
            WithBot.coe_le_coe.mp (hl.trans hin'.1)⟩
      have hspan_eq : weightedSpan w
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) = δ :=
        weightedSpan_canonDev_specLU_eq hw h1 h2 hδ hin' hout' hS₀'
      exact hspan_le_d.trans (hd_le_δ.trans (hspan_eq ▸ hopt.2 qv hqv))
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      by_cases hbS₀ : b.S₀ = ∅
      · have hall : ∀ s : S, s ∈ FStar := fun s ↦ by
          by_contra hn
          have hm : s ∈ (Finset.univ \ FStar) \ b.S₀ := by
            rw [hbS₀]
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hn⟩, by simp⟩
          rw [h2] at hm; simp at hm
        have hspan0 := weightedSpan_zero_of_const w
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) (d + D) fun s ↦ by
          rw [canonDev_specLU_of_mem_FStar hw hin
            (by rw [hbS₀]; exact Finset.mem_sdiff.mpr ⟨hall s, by simp⟩),
            mul_div_cancel₀ _ (hw s).ne']
        exact hspan0 ▸ weightedSpan_nonneg w qv
      · obtain ⟨hu, hl⟩ : b.uout ≤ (0 : WithTop ℝ) ∧ ((0 : ℝ) : WithBot ℝ) ≤ b.lin := by
          rcases hS₀ with hE | h
          · exact absurd hE hbS₀
          · exact h
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbS₀
        have hq0 : w s₀ * qv s₀ = 0 := by
          rw [feasible_mem_S₀_eq_zero hqv hs₀, mul_zero]
        have hle_sum := weightedSpan_canonDev_of_empty_compl_sdiff hw h2 hin hl
        have hsum_le_xq := feasible_sum_le_of_empty_compl_sdiff hb hw hor h2 h1 hl hu htrace hqv
        dsimp only at hsum_le_xq
        have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * qv s) ≤ 0 := by
          rw [← hq0]
          exact Finset.inf'_le (fun s ↦ w s * qv s) (Finset.mem_univ s₀)
        have hspan_q := weightedSpan_def w qv
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    by_cases h2 : ((Finset.univ \ FStar) \ b.S₀).Nonempty
    · by_cases hbS₀ : b.S₀ = ∅
      · have hnone : ∀ s : S, s ∉ FStar ∪ b.S₀ := fun s hm ↦ by
          rw [hbS₀, Finset.union_empty] at hm
          have hm' : s ∈ FStar \ b.S₀ := by rw [hbS₀]; simpa using hm
          rw [h1] at hm'; simp at hm'
        have hspan0 := weightedSpan_zero_of_const w
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) D fun s ↦ by
          rw [canonDev_specLU_of_notMem hw hout (hnone s), mul_div_cancel₀ _ (hw s).ne']
        exact hspan0 ▸ weightedSpan_nonneg w qv
      · obtain ⟨hu, _⟩ : b.uout ≤ (0 : WithTop ℝ) ∧ ((0 : ℝ) : WithBot ℝ) ≤ b.lin := by
          rcases hS₀ with hE | h
          · exact absurd hE hbS₀
          · exact h
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbS₀
        have hq0 : w s₀ * qv s₀ = 0 := by
          rw [feasible_mem_S₀_eq_zero hqv hs₀, mul_zero]
        have hle_negD := weightedSpan_canonDev_of_empty_FStar_sdiff (d := d) hw h1 hout hu
        have hΔ_le_D := feasible_D_le_of_empty_FStar_sdiff hb hw hor h1 h2 hu htrace hqv
        dsimp only at hΔ_le_D
        have h0_le_sup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * qv s) := by
          rw [← hq0]
          exact Finset.le_sup' (fun s ↦ w s * qv s) (Finset.mem_univ s₀)
        have hspan_q := weightedSpan_def w qv
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      have hspan0 := weightedSpan_zero_of_const w
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D) 0 fun s ↦ by
        have hs₀ : s ∈ b.S₀ := by
          by_contra hn₀
          by_cases hsF : s ∈ FStar
          · have hm : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨hsF, hn₀⟩
            rw [h1] at hm; simp at hm
          · have hm : s ∈ (Finset.univ \ FStar) \ b.S₀ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩, hn₀⟩
            rw [h2] at hm; simp at hm
        rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, mul_zero]
      exact hspan0 ▸ weightedSpan_nonneg w qv

/-- Subproblem feasibility characterization under `IsSpecInterval b` and
`HasIntReciprocalWeights w`: within `algoIterBound w hw` steps, `algoTrace` terminates and
accurately decides `IsFeasibleProblem`. -/
theorem algoTrace_feasible_iff [Fintype S] {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : HasIntReciprocalWeights w)
    (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ) :
    let N := algoIterBound w hw
    algoOracleCalls oracle b FStar c w N ≤ N + 1 ∧
      ((∃ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D) ∨
        algoTrace oracle b FStar c w N = .infeasible) ∧
      ((∃ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D) ↔
        IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)) ∧
      (algoTrace oracle b FStar c w N = .infeasible ↔
        ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)) := by
  intro N
  have hw_pos := pos_of_hasIntReciprocalWeights hw
  have hterm := algoTrace_terminates (oracle := oracle) (b := b) (FStar := FStar) (c := c)
    hb hw hor
  have hopt_iff : (∃ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D) ↔
      IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
    constructor
    · rintro ⟨d, D, hopt⟩
      exact ⟨canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D,
        ((algoTrace_invariant hb hw_pos hor N).2 d D hopt).2.2.2 hFStar⟩
    · intro hfeas
      rcases hterm with h | hinf
      · exact h
      · exact absurd hfeas (not_isFeasibleProblem_of_algoTrace_infeasible hb hw_pos hor hinf)
  refine ⟨algoOracleCalls_le oracle b FStar c w N, hterm, hopt_iff, ?_⟩
  constructor
  · exact not_isFeasibleProblem_of_algoTrace_infeasible hb hw_pos hor
  · intro hnfeas
    rcases hterm with hopt | hinf
    · exact absurd (hopt_iff.mp hopt) hnfeas
    · exact hinf

/-- Under `IsSpecLU b FStar`, `HasIntReciprocalWeights w`, `IsMinOracle ℱ oracle`, `FStar ∈ ℱ`,
and `b.S₀ = ∅ ∨ (b.uout ≤ 0 ∧ 0 ≤ b.lin)`, `algoTrace` terminates within
`algoIterBound w hw = 8 * (‖w‖₋₁ + 1)^6 + 1` steps (making at most `algoIterBound w hw + 1`
oracle calls), exits via `.optimal` iff the problem is feasible, exits via `.infeasible` iff it is
infeasible, and returns an optimal deviation vector `canonDev` on any `.optimal d D` exit. -/
theorem algoTrace_iff [Fintype S] [Nonempty S]
    {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecLU b FStar) (hw : HasIntReciprocalWeights w)
    (hor : IsMinOracle ℱ oracle) (hFStar : FStar ∈ ℱ)
    (hS₀ : b.S₀ = ∅ ∨ (b.uout ≤ (0 : WithTop ℝ) ∧ ((0 : ℝ) : WithBot ℝ) ≤ b.lin)) :
    let N := algoIterBound w hw
    algoOracleCalls oracle b FStar c w N ≤ N + 1 ∧
      ((∃ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D) ∨
        algoTrace oracle b FStar c w N = .infeasible) ∧
      ((∃ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D) ↔
        IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)) ∧
      (∀ d D : ℝ, algoTrace oracle b FStar c w N = .optimal d D →
        IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D)) ∧
      (algoTrace oracle b FStar c w N = .infeasible ↔
        ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)) := by
  have hf := algoTrace_feasible_iff (oracle := oracle) (b := b) (FStar := FStar) (c := c)
    hb.isSpecInterval hw hor hFStar
  exact ⟨hf.1, hf.2.1, hf.2.2.1,
    fun d D h ↦ algoTrace_optimal_isOptimalDeviation hb (pos_of_hasIntReciprocalWeights hw) hor
      hFStar hS₀ h,
    hf.2.2.2⟩

end Correctness

end Papers.arxiv_2302_13414
