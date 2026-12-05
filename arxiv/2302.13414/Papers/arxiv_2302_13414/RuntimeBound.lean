module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.AlgorithmClaims

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Termination Bound for Algorithm 1 (Theorem 10)

Proof that Algorithm 1 terminates in at most `8 * (‖w‖₋₁ + 1) ^ 6 + 1` iterations when all
reciprocal weights `1 / w(s)` are positive integers (`HasIntReciprocalWeights w`) and `b`
satisfies `IsSpecInterval b`, from Theorem 10 (`Time complexity` part) of Kristóf Bérczi, Lydia
Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II:
weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.algoIterBound`: explicit `O(‖w‖₋₁^6)` iteration bound
  `8 * (wNormInvNat w hw + 1) ^ 6 + 1`.
- `Papers.arxiv_2302_13414.algoTrace_not_running_at_bound`: `algoTrace` is never `.running` at
  step `algoIterBound w hw`.
- `Papers.arxiv_2302_13414.algoTrace_terminates`: at `algoIterBound w hw`, `algoTrace` has
  already terminated at `.optimal d D` or `.infeasible`.

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`,
  , lines 846–854).

## Formalization Notes

- None in the iteration bound itself; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

section RuntimeBound

variable {S : Type*}

/-- Explicit `8 * (wNormInvNat w hw + 1) ^ 6 + 1` upper bound on the iteration count of
`algoTrace` under `HasIntReciprocalWeights w`. -/
noncomputable def algoIterBound [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w) : ℕ :=
  8 * (wNormInvNat w hw + 1) ^ 6 + 1

lemma algoIterBound_def [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w) :
    algoIterBound w hw = 8 * (wNormInvNat w hw + 1) ^ 6 + 1 := rfl

private lemma algoTrace_running_of_le [DecidableEq S] {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} :
    ∀ {k j : ℕ}, k ≤ j → ∀ {stj : AlgoState S},
      algoTrace oracle b FStar c w j = .running stj →
      ∃ stk : AlgoState S, algoTrace oracle b FStar c w k = .running stk
  | k, 0, hkj, stj, hj => by
    obtain rfl : k = 0 := Nat.le_zero.mp hkj
    exact ⟨stj, hj⟩
  | k, j + 1, hkj, stj, hj => by
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact ⟨stj, hj⟩
    · rw [algoTrace_succ] at hj
      cases ht : algoTrace oracle b FStar c w j with
      | optimal _ _ => rw [ht] at hj; simp at hj
      | infeasible => rw [ht] at hj; simp at hj
      | running _ => exact algoTrace_running_of_le (Nat.lt_succ_iff.mp hlt) ht

private lemma algoTrace_step_running' [DecidableEq S] {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {sti stnext : AlgoState S}
    (hi : algoTrace oracle b FStar c w i = .running sti)
    (hi1 : algoTrace oracle b FStar c w (i + 1) = .running stnext) :
    ∃ case δ Δ, algoStep oracle b FStar c w sti = .cont case δ Δ stnext := by
  rw [algoTrace_succ_running hi] at hi1
  cases hs : algoStep oracle b FStar c w sti with
  | optimal _ _ => rw [hs] at hi1; simp at hi1
  | infeasible _ => rw [hs] at hi1; simp at hi1
  | cont case δ Δ next =>
    rw [hs] at hi1
    dsimp only at hi1
    rw [AlgoRunState.running.injEq] at hi1
    subst hi1
    exact ⟨case, δ, Δ, rfl⟩

private noncomputable def muNat [Fintype S] [DecidableEq S] (w : S → ℝ)
    (hw : HasIntReciprocalWeights w) (S₀ A : Finset S) : ℕ :=
  Classical.choose (exists_nat_invWeightSum_eq w hw (A \ S₀))

private lemma muNat_spec [Fintype S] [DecidableEq S] (w : S → ℝ) (hw : HasIntReciprocalWeights w)
    (S₀ A : Finset S) :
    (muNat w hw S₀ A : ℝ) = mu w S₀ A ∧ muNat w hw S₀ A < wNormInvNat w hw + 1 := by
  have h := Classical.choose_spec (exists_nat_invWeightSum_eq w hw (A \ S₀))
  rw [mu_def]
  exact ⟨h.1.symm, Nat.lt_succ_of_le h.2⟩

private lemma muNat_eq_iff_mu_eq [Fintype S] [DecidableEq S] (w : S → ℝ)
    (hw : HasIntReciprocalWeights w) (S₀ A B : Finset S) :
    muNat w hw S₀ A = muNat w hw S₀ B ↔ mu w S₀ A = mu w S₀ B := by
  have hA := (muNat_spec w hw S₀ A).1
  have hB := (muNat_spec w hw S₀ B).1
  constructor
  · intro h; rw [← hA, ← hB, h]
  · intro h; exact Nat.cast_injective (R := ℝ) (hA.trans (h.trans hB.symm))

private noncomputable def runStateAt [DecidableEq S] (oracle : (S → ℝ) → Finset S)
    (b : SpecLUBounds S) (FStar : Finset S) (c w : S → ℝ) (i : ℕ) : AlgoState S :=
  match algoTrace oracle b FStar c w i with
  | .running st => st
  | _ => algoInit oracle b FStar c w

private lemma algoTrace_eq_running_runStateAt [DecidableEq S] {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} {N : ℕ} {stN : AlgoState S}
    (hN : algoTrace oracle b FStar c w N = .running stN) {i : ℕ} (hi : i ≤ N) :
    algoTrace oracle b FStar c w i = .running (runStateAt oracle b FStar c w i) := by
  obtain ⟨st, hst⟩ := algoTrace_running_of_le hi hN
  rw [hst]
  congr 1
  simp only [runStateAt, hst]

private noncomputable def stepCaseAt [DecidableEq S] (oracle : (S → ℝ) → Finset S)
    (b : SpecLUBounds S) (FStar : Finset S) (c w : S → ℝ) (i : ℕ) : Option AlgoCase := by
  classical
  exact match algoTrace oracle b FStar c w i with
  | .running st =>
    match algoStep oracle b FStar c w st with
    | .cont case _ _ _ => some case
    | _ => none
  | _ => none

private lemma stepCaseAt_eq_some_iff [DecidableEq S] {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {st : AlgoState S}
    (hi : algoTrace oracle b FStar c w i = .running st) {case : AlgoCase} :
    stepCaseAt oracle b FStar c w i = some case ↔
      ∃ δ Δ next, algoStep oracle b FStar c w st = .cont case δ Δ next := by
  classical
  dsimp only [stepCaseAt]
  rw [hi]
  dsimp only
  constructor
  · intro h
    cases hs : algoStep oracle b FStar c w st with
    | optimal _ _ => rw [hs] at h; cases h
    | infeasible _ => rw [hs] at h; cases h
    | cont case' δ Δ next =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨δ, Δ, next, rfl⟩
  · rintro ⟨δ, Δ, next, hs⟩
    rw [hs]

private lemma card_le_of_injOn_finset {α β : Type*}
    {s : Finset α} {t : Finset β} (f : α → β)
    (hmem : ∀ x ∈ s, f x ∈ t) (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    s.card ≤ t.card := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmem)

private lemma range_card_le_of_gap_le (T : Finset ℕ) (M : ℕ) :
    ∀ N : ℕ, (∀ a b, b ≤ N → (∀ k ∈ Finset.Ico a b, k ∉ T) → b - a ≤ M) →
      N ≤ T.card * (M + 1) + M := by
  intro N
  induction N using Nat.strong_induction_on generalizing T with
  | ind N ih =>
    intro hgap
    by_cases hNM : N ≤ M
    · exact hNM.trans (Nat.le_add_left _ _)
    · have hlt : M + 1 ≤ N := Nat.not_le.mp hNM
      by_contra hnot
      have hdisj : ∃ t ∈ T, N - (M + 1) ≤ t ∧ t < N := by
        by_contra hnone
        push Not at hnone
        have hsub : ∀ k ∈ Finset.Ico (N - (M + 1)) N, k ∉ T := by
          intro k hk hkT
          rw [Finset.mem_Ico] at hk
          exact (hnone k hkT hk.1).not_gt hk.2
        have hbd := hgap (N - (M + 1)) N le_rfl hsub
        omega
      obtain ⟨t, htT, htl, htr⟩ := hdisj
      let T' := T.filter (· < t)
      have hT'_sub : T' ⊂ T := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨t, htT, by simp⟩
      have hT'_card : T'.card + 1 ≤ T.card := Finset.card_lt_card hT'_sub
      have hgap' : ∀ a b, b ≤ t → (∀ k ∈ Finset.Ico a b, k ∉ T') → b - a ≤ M := by
        intro a b hb hno
        refine hgap a b (hb.trans htr.le) fun k hk hkT ↦ hno k hk ?_
        rw [Finset.mem_filter]
        exact ⟨hkT, (Finset.mem_Ico.mp hk).2.trans_le hb⟩
      have iht := ih t htr T' hgap'
      have h1 : N ≤ t + (M + 1) := by omega
      have h2 : t + (M + 1) ≤ (T'.card + 1) * (M + 1) + M := by
        rw [Nat.add_mul, one_mul]
        omega
      have h3 : (T'.card + 1) * (M + 1) + M ≤ T.card * (M + 1) + M :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hT'_card) M
      exact hnot (h1.trans (h2.trans h3))

private lemma gap_pure_case2_or_case4 [DecidableEq S] {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} {p q : ℕ}
    (hgap : ∀ k ∈ Finset.Ico p q,
      ∃ case δ Δ,
        algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
          .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) ∧
        (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1 ∨
         case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1)) :
    p < q →
      (∀ k ∈ Finset.Ico p q,
        ∃ case δ Δ,
          algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
            .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) ∧
          (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1)) ∨
      (∀ k ∈ Finset.Ico p q,
        ∃ case δ Δ,
          algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
            .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) ∧
          (case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1)) := by
  intro hpq
  have hp_mem : p ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩
  obtain ⟨case0, δ0, Δ0, hstep0, hcs0⟩ := hgap p hp_mem
  have hnext2 : ∀ {k : ℕ} {case : AlgoCase} {δ Δ : ℝ},
      algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
        .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) →
      (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1) →
      (runStateAt oracle b FStar c w (k + 1)).X = some (runStateAt oracle b FStar c w k).F ∧
        (runStateAt oracle b FStar c w (k + 1)).Z = none := by
    intro k case δ Δ hstep hc
    have hsp := algoStep_cont_spec hstep
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
  have hnext4 : ∀ {k : ℕ} {case : AlgoCase} {δ Δ : ℝ},
      algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
        .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) →
      (case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) →
      (runStateAt oracle b FStar c w (k + 1)).X = none ∧
        (runStateAt oracle b FStar c w (k + 1)).Z = some (runStateAt oracle b FStar c w k).F := by
    intro k case δ Δ hstep hc
    have hsp := algoStep_cont_spec hstep
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
    · rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hX, _, hZ⟩; exact ⟨hX, hZ⟩
  have hsplit : ∀ {case : AlgoCase},
      (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1 ∨
       case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) →
      (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1) ∨
      (case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) := by
    intro case hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hsplit hcs0 with hcs2 | hcs4
  · left
    have hrec : ∀ t : ℕ, p + t < q →
        ∃ case δ Δ,
          algoStep oracle b FStar c w (runStateAt oracle b FStar c w (p + t)) =
            .cont case δ Δ (runStateAt oracle b FStar c w (p + t + 1)) ∧
          (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1) ∧
          (runStateAt oracle b FStar c w (p + t + 1)).X ≠ none := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨case0, δ0, Δ0, hstep0, hcs2, ?_⟩
        rw [(hnext2 hstep0 hcs2).1]; simp
      | succ t ih =>
        intro hpt
        obtain ⟨_, _, _, _, _, hXt⟩ := ih (Nat.lt_of_succ_lt hpt)
        obtain ⟨case', δ', Δ', hstep', hcs'⟩ :=
          hgap (p + t + 1) (Finset.mem_Ico.mpr ⟨by omega, hpt⟩)
        rcases hsplit hcs' with hc2 | hc4
        · refine ⟨case', δ', Δ', hstep', hc2, ?_⟩
          rw [← Nat.add_assoc p t 1, (hnext2 hstep' hc2).1]; simp
        · exfalso
          have hsp' := algoStep_cont_spec hstep'
          rcases hc4 with rfl | rfl | rfl | rfl <;> exact hXt hsp'.2.1
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨case, δ, Δ, hstep, hc2, _⟩ := hrec (k - p) (by omega)
    rw [show p + (k - p) = k by omega] at hstep
    exact ⟨case, δ, Δ, hstep, hc2⟩
  · right
    have hrec : ∀ t : ℕ, p + t < q →
        ∃ case δ Δ,
          algoStep oracle b FStar c w (runStateAt oracle b FStar c w (p + t)) =
            .cont case δ Δ (runStateAt oracle b FStar c w (p + t + 1)) ∧
          (case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) ∧
          (runStateAt oracle b FStar c w (p + t + 1)).Z ≠ none := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨case0, δ0, Δ0, hstep0, hcs4, ?_⟩
        rw [(hnext4 hstep0 hcs4).2]; simp
      | succ t ih =>
        intro hpt
        obtain ⟨_, _, _, _, _, hZt⟩ := ih (Nat.lt_of_succ_lt hpt)
        obtain ⟨case', δ', Δ', hstep', hcs'⟩ :=
          hgap (p + t + 1) (Finset.mem_Ico.mpr ⟨by omega, hpt⟩)
        rcases hsplit hcs' with hc2 | hc4
        · exfalso
          have hsp' := algoStep_cont_spec hstep'
          rcases hc2 with rfl | rfl | rfl | rfl <;> exact hZt hsp'.2.1
        · refine ⟨case', δ', Δ', hstep', hc4, ?_⟩
          rw [← Nat.add_assoc p t 1, (hnext4 hstep' hc4).2]; simp
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨case, δ, Δ, hstep, hc4, _⟩ := hrec (k - p) (by omega)
    rw [show p + (k - p) = k by omega] at hstep
    exact ⟨case, δ, Δ, hstep, hc4⟩

private lemma pure_case2_mono_sum [DecidableEq S] {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {N : ℕ} {stN : AlgoState S} (hN : algoTrace oracle b FStar c w N = .running stN)
    {k : ℕ} (hkN : k < N) {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
      .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)))
    (hc2 : case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1) :
    (runStateAt oracle b FStar c w k).d + (runStateAt oracle b FStar c w k).D ≤
      (runStateAt oracle b FStar c w (k + 1)).d + (runStateAt oracle b FStar c w (k + 1)).D ∧
    mu w b.S₀ (runStateAt oracle b FStar c w k).F < mu w b.S₀ FStar := by
  have hk := algoTrace_eq_running_runStateAt hN hkN.le (i := k)
  have hinv := (algoTrace_invariant hb hw hor k).1 _ hk
  have hinv' := (algoTrace_invariant hb hw hor (k + 1)).1 _
    (algoTrace_eq_running_runStateAt hN hkN (i := k + 1))
  have hsp := algoStep_cont_spec hstep
  have hneq := algoStep_cont_next_eq hstep
  rcases hc2 with rfl | rfl | rfl | rfl
  · have hclaim := (claim_inv_min_cost_span_nonneg_of_delta hb hw hor hk hstep).2.2.2.1 rfl
    rcases hsp with ⟨hmu, _, rfl, _⟩
    exact ⟨by rw [hneq.2.1, hneq.2.2.1]; linarith, hmu⟩
  · have hbd := (lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval
      hb hw hor hk).2.2 hstep |>.2.2.1 (Or.inl rfl)
    rcases hsp with ⟨hmu, _, _, uin, huin, _⟩
    have hsum : (runStateAt oracle b FStar c w (k + 1)).d +
        (runStateAt oracle b FStar c w (k + 1)).D = uin := by
      apply WithTop.coe_injective
      rw [hbd, huin]
    have hle : (runStateAt oracle b FStar c w k).d + (runStateAt oracle b FStar c w k).D ≤ uin := by
      have ht := hinv.1.2
      rwa [huin, leTop_coe] at ht
    exact ⟨hsum ▸ hle, hmu⟩
  · have hδ0 := (claim_inv_min_cost_span_nonneg_of_delta hb hw hor hk hstep).2.1
    rcases hsp with ⟨hmu, _, uout, huout, _, _, rfl, _⟩
    have hD_le : (runStateAt oracle b FStar c w k).D ≤ uout := by
      have ht := hinv.2.1.2
      rwa [huout, leTop_coe] at ht
    have hDeq : (runStateAt oracle b FStar c w (k + 1)).D = uout := by
      rw [hneq.2.2.1]; ring
    exact ⟨by rw [hneq.2.1, hDeq]; linarith, hmu⟩
  · have hbd := (lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval
      hb hw hor hk).2.2 hstep |>.2.2.1 (Or.inr (Or.inl rfl))
    rcases hsp with ⟨hmu, _, _, uin, _, huin, _⟩
    have hsum : (runStateAt oracle b FStar c w (k + 1)).d +
        (runStateAt oracle b FStar c w (k + 1)).D = uin := by
      apply WithTop.coe_injective
      rw [hbd, huin]
    have hle : (runStateAt oracle b FStar c w k).d + (runStateAt oracle b FStar c w k).D ≤ uin := by
      have ht := hinv.1.2
      rwa [huin, leTop_coe] at ht
    exact ⟨hsum ▸ hle, hmu⟩

private lemma pure_case4_anti_D [DecidableEq S] {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {N : ℕ} {stN : AlgoState S} (hN : algoTrace oracle b FStar c w N = .running stN)
    {k : ℕ} (hkN : k < N) {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
      .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)))
    (hc4 : case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) :
    (runStateAt oracle b FStar c w (k + 1)).D ≤ (runStateAt oracle b FStar c w k).D ∧
    mu w b.S₀ FStar < mu w b.S₀ (runStateAt oracle b FStar c w k).F := by
  have hk := algoTrace_eq_running_runStateAt hN hkN.le (i := k)
  have hinv := (algoTrace_invariant hb hw hor k).1 _ hk
  have hsp := algoStep_cont_spec hstep
  have hneq := algoStep_cont_next_eq hstep
  rcases hc4 with rfl | rfl | rfl | rfl
  · have hΔ := (claim_inv_min_cost_span_nonneg_of_delta hb hw hor hk hstep).2.2.2.2 rfl
    exact ⟨by rw [hneq.2.2.1]; linarith, hsp.1⟩
  · rcases hsp with ⟨hmu, _, _, lout, hlout, _, _, _, rfl, _⟩
    have hD_ge : lout ≤ (runStateAt oracle b FStar c w k).D := by
      have hb' := hinv.2.1.1
      rwa [hlout, botLe_coe] at hb'
    have hDeq : (runStateAt oracle b FStar c w (k + 1)).D = lout := by
      rw [hneq.2.2.1]; ring
    exact ⟨hDeq ▸ hD_ge, hmu⟩
  · rcases hsp with ⟨hmu, _, lin, hlin, _, _, rfl, _⟩
    have hpos : 0 < mu w b.S₀ ((runStateAt oracle b FStar c w k).F \ FStar) :=
      mu_sdiff_pos_of_mu_gt hw hmu
    have hlin_le : lin ≤ (runStateAt oracle b FStar c w k).d +
        (runStateAt oracle b FStar c w k).D := by
      have hb' := hinv.1.1
      rwa [hlin, botLe_coe] at hb'
    have hf10 : f10 w b.S₀ FStar lin
        (curCost b FStar c w (runStateAt oracle b FStar c w k).d
          (runStateAt oracle b FStar c w k).D)
        (runStateAt oracle b FStar c w k).d (runStateAt oracle b FStar c w k).D
        (runStateAt oracle b FStar c w k).F ≤ 0 := by
      rw [f10_def]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
      have h1 : setCost (curCost b FStar c w (runStateAt oracle b FStar c w k).d
            (runStateAt oracle b FStar c w k).D) (runStateAt oracle b FStar c w k).F -
          setCost (curCost b FStar c w (runStateAt oracle b FStar c w k).d
            (runStateAt oracle b FStar c w k).D) FStar < 0 := sub_neg.mpr hneq.1
      have h2 : (lin - (runStateAt oracle b FStar c w k).d -
            (runStateAt oracle b FStar c w k).D) *
          mu w b.S₀ (FStar \ (runStateAt oracle b FStar c w k).F) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (mu_nonneg hw _ _)
      linarith
    exact ⟨by rw [hneq.2.2.1]; linarith, hmu⟩
  · rcases hsp with ⟨hmu, _, lin, lout, _, hlout, _, _, _, _, rfl, _⟩
    have hD_ge : lout ≤ (runStateAt oracle b FStar c w k).D := by
      have hb' := hinv.2.1.1
      rwa [hlout, botLe_coe] at hb'
    have hDeq : (runStateAt oracle b FStar c w (k + 1)).D = lout := by
      rw [hneq.2.2.1]; ring
    exact ⟨hDeq ▸ hD_ge, hmu⟩

private lemma gap_pair_ne_of_lt [DecidableEq S] {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {N : ℕ} {stN : AlgoState S} (hN : algoTrace oracle b FStar c w N = .running stN)
    {p q : ℕ} (hq : q ≤ N)
    (hgap : ∀ k ∈ Finset.Ico p q,
      ∃ case δ Δ,
        algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
          .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) ∧
        (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1 ∨
         case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1))
    {k j : ℕ} (hk : p ≤ k) (hkj : k < j) (hj : j < q) :
    mu w b.S₀ (runStateAt oracle b FStar c w k).F ≠
        mu w b.S₀ (runStateAt oracle b FStar c w j).F ∨
      mu w b.S₀ ((runStateAt oracle b FStar c w k).F ∩ FStar) ≠
        mu w b.S₀ ((runStateAt oracle b FStar c w j).F ∩ FStar) := by
  by_contra hcon
  rw [not_or, not_ne_iff, not_ne_iff] at hcon
  rcases hcon with ⟨hmuEq, hIntEq⟩
  let stk := runStateAt oracle b FStar c w k
  let stk1 := runStateAt oracle b FStar c w (k + 1)
  let stj := runStateAt oracle b FStar c w j
  have htk := algoTrace_eq_running_runStateAt hN (i := k) (by omega)
  have htk1 := algoTrace_eq_running_runStateAt hN (i := k + 1) (by omega)
  have htj := algoTrace_eq_running_runStateAt hN (i := j) (by omega)
  have hinvk := (algoTrace_invariant hb hw hor k).1 stk htk
  have hinvj := (algoTrace_invariant hb hw hor j).1 stj htj
  have hk_opt : setCost (curCost b FStar c w stk.d stk.D) stk.F ≤
      setCost (curCost b FStar c w stk.d stk.D) stj.F := by
    rw [hinvk.2.2.2.1]; exact (hor _).2 _ (by rw [hinvj.2.2.2.1]; exact (hor _).1)
  have hj_opt : setCost (curCost b FStar c w stj.d stj.D) stj.F ≤
      setCost (curCost b FStar c w stj.d stj.D) stk.F := by
    rw [hinvj.2.2.2.1]; exact (hor _).2 _ (by rw [hinvk.2.2.2.1]; exact (hor _).1)
  have htel_kj := algoTrace_setCost_sub hb hw hor htk htj stk.F stj.F
  rw [hmuEq, hIntEq, sub_self, mul_zero, sub_self, mul_zero, sub_zero, sub_zero] at htel_kj
  have hck_eq : setCost (curCost b FStar c w stk.d stk.D) stk.F -
      setCost (curCost b FStar c w stk.d stk.D) stj.F = 0 := by linarith
  have htel_kk1 := algoTrace_setCost_sub hb hw hor htk htk1 stk.F stj.F
  rw [hmuEq, hIntEq, sub_self, mul_zero, sub_self, mul_zero, sub_zero, sub_zero, hck_eq]
    at htel_kk1
  obtain ⟨_, _, _, hstepk, _⟩ := hgap k (Finset.mem_Ico.mpr ⟨hk, hkj.trans hj⟩)
  obtain ⟨_, _, _, hstepj, _⟩ := hgap j (Finset.mem_Ico.mpr ⟨hk.trans hkj.le, hj⟩)
  have hcor := lemma_inv_min_cost_span_correction hb hw hor htk hstepk
  have hltj : setCost (curCost b FStar c w stj.d stj.D) stj.F <
      setCost (curCost b FStar c w stj.d stj.D) FStar := (algoStep_cont_next_eq hstepj).1
  have htel := algoTrace_setCost_sub hb hw hor htk1 htj FStar stj.F
  have hck1_eq : setCost (curCost b FStar c w stk1.d stk1.D) FStar -
      setCost (curCost b FStar c w stk1.d stk1.D) stj.F = 0 := by linarith
  have hmu_sdiff : mu w b.S₀ (FStar ∩ FStar) - mu w b.S₀ (stj.F ∩ FStar) =
      mu w b.S₀ (FStar \ stj.F) := by
    rw [Finset.inter_self, Finset.inter_comm]
    linarith [mu_inter_add_sdiff w b.S₀ FStar stj.F]
  rw [hck1_eq, zero_sub, hmu_sdiff] at htel
  have hneg : (stj.d - stk1.d) * mu w b.S₀ (FStar \ stj.F) +
      (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stj.F) < 0 := by linarith
  have hd_mono : stk1.d ≤ stj.d := algoTrace_mono_d hb hw hor (Nat.succ_le_of_lt hkj) htk1 htj
  have hmu_nn : 0 ≤ mu w b.S₀ (FStar \ stj.F) := mu_nonneg hw _ _
  rcases gap_pure_case2_or_case4 hgap (hk.trans_lt (hkj.trans hj)) with h2 | h4
  · have hsum_mono : ∀ m, k + 1 ≤ m → m ≤ j →
        stk1.d + stk1.D ≤ (runStateAt oracle b FStar c w m).d +
          (runStateAt oracle b FStar c w m).D := by
      intro m hkm hmj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have hstep_m := h2 (k + 1 + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rcases hstep_m with ⟨case_m, δ_m, Δ_m, hsm, hc2_m⟩
        have hinc := (pure_case2_mono_sum hb hw hor hN (by omega) hsm hc2_m).1
        exact (ih (by omega) (by omega)).trans hinc
    have hsum_kj := hsum_mono j hkj le_rfl
    obtain ⟨case_j, δ_j, Δ_j, hsj, hc2_j⟩ := h2 j (Finset.mem_Ico.mpr ⟨hk.trans hkj.le, hj⟩)
    have hmu_lt : mu w b.S₀ stj.F < mu w b.S₀ FStar :=
      (pure_case2_mono_sum hb hw hor hN (by omega) hsj hc2_j).2
    have hD_lt : stj.D < stk1.D := by
      have h1 : 0 ≤ (stj.d - stk1.d) * mu w b.S₀ (FStar \ stj.F) :=
        mul_nonneg (sub_nonneg.mpr hd_mono) hmu_nn
      have h2' : (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stj.F) < 0 := by linarith
      have hsubD : stj.D - stk1.D < 0 :=
        neg_of_mul_neg_left h2' (sub_pos.mpr hmu_lt).le
      linarith
    have hrewrite : (stj.d - stk1.d) * mu w b.S₀ (FStar \ stj.F) +
          (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stj.F) =
        ((stj.d + stj.D) - (stk1.d + stk1.D)) * mu w b.S₀ (FStar \ stj.F) +
          (stk1.D - stj.D) * mu w b.S₀ (stj.F \ FStar) := by
      rw [mu_sub_mu w b.S₀ FStar stj.F]
      ring
    have hrhs_nn : 0 ≤ ((stj.d + stj.D) - (stk1.d + stk1.D)) * mu w b.S₀ (FStar \ stj.F) +
        (stk1.D - stj.D) * mu w b.S₀ (stj.F \ FStar) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hsum_kj) hmu_nn)
        (mul_nonneg (sub_nonneg.mpr hD_lt.le) (mu_nonneg hw _ _))
    linarith
  · have hD_anti : ∀ m, k + 1 ≤ m → m ≤ j →
        (runStateAt oracle b FStar c w m).D ≤ stk1.D := by
      intro m hkm hmj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have hstep_m := h4 (k + 1 + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rcases hstep_m with ⟨case_m, δ_m, Δ_m, hsm, hc4_m⟩
        have hdec := (pure_case4_anti_D hb hw hor hN (by omega) hsm hc4_m).1
        exact hdec.trans (ih (by omega) (by omega))
    have hD_kj := hD_anti j hkj le_rfl
    obtain ⟨case_j, δ_j, Δ_j, hsj, hc4_j⟩ := h4 j (Finset.mem_Ico.mpr ⟨hk.trans hkj.le, hj⟩)
    have hmu_gt : mu w b.S₀ FStar < mu w b.S₀ stj.F :=
      (pure_case4_anti_D hb hw hor hN (by omega) hsj hc4_j).2
    have hpos1 : 0 ≤ (stj.d - stk1.d) * mu w b.S₀ (FStar \ stj.F) :=
      mul_nonneg (sub_nonneg.mpr hd_mono) hmu_nn
    have hpos2 : 0 ≤ (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stj.F) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hD_kj) (sub_nonpos.mpr hmu_gt.le)
    linarith

/-- Polynomial-time termination bound: under `IsSpecInterval b` and `HasIntReciprocalWeights w`,
`algoTrace` is never still `.running` at step
`algoIterBound w hw = 8 * (wNormInvNat w hw + 1) ^ 6 + 1`. -/
theorem algoTrace_not_running_at_bound [Fintype S] [DecidableEq S]
    {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S}
    {c w : S → ℝ} (hb : IsSpecInterval b) (hw : HasIntReciprocalWeights w)
    (hor : IsMinOracle ℱ oracle) {stN : AlgoState S} :
    algoTrace oracle b FStar c w (algoIterBound w hw) ≠ .running stN := by
  classical
  intro hN
  have hw_pos := pos_of_hasIntReciprocalWeights hw
  let N := algoIterBound w hw
  let W := wNormInvNat w hw
  let R := Finset.range (W + 1)
  have hR_card : R.card = W + 1 := Finset.card_range (W + 1)
  let isC1 : Option AlgoCase → Bool
    | some .c1_1 | some .c1_2_1 => true
    | _ => false
  let isC3 : Option AlgoCase → Bool
    | some .c3_1_1 | some .c3_1_2_1 | some .c3_2_1 | some .c3_2_2_1 => true
    | _ => false
  let isC5 : Option AlgoCase → Bool
    | some .c5_1_1 | some .c5_1_2_1 | some .c5_2_1 | some .c5_2_2_1 => true
    | _ => false
  let T1 := (Finset.range N).filter fun i ↦ isC1 (stepCaseAt oracle b FStar c w i)
  let T3 := (Finset.range N).filter fun i ↦ isC3 (stepCaseAt oracle b FStar c w i)
  let T5 := (Finset.range N).filter fun i ↦ isC5 (stepCaseAt oracle b FStar c w i)
  have hT1_card : T1.card ≤ W + 1 := by
    let f1m : ℕ → ℕ := fun i ↦ muNat w hw b.S₀ ((runStateAt oracle b FStar c w i).F ∩ FStar)
    calc
      T1.card ≤ R.card := by
        refine card_le_of_injOn_finset f1m (fun i _ ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        · rw [Finset.mem_range]; exact (muNat_spec w hw b.S₀ _).2
        · by_contra hne
          rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
          have hstep_at : ∀ {i}, i < N → isC1 (stepCaseAt oracle b FStar c w i) = true →
              ∃ case δ Δ, algoStep oracle b FStar c w (runStateAt oracle b FStar c w i) =
                .cont case δ Δ (runStateAt oracle b FStar c w (i + 1)) ∧
                (case = .c1_1 ∨ case = .c1_2_1) ∧
                (runStateAt oracle b FStar c w (i + 1)).Y =
                  some (runStateAt oracle b FStar c w i).F := by
            intro i hiN hmem
            have hi' := algoTrace_eq_running_runStateAt hN hiN.le (i := i)
            have hi1 := algoTrace_eq_running_runStateAt hN hiN (i := i + 1)
            cases hsc : stepCaseAt oracle b FStar c w i with
            | none => rw [hsc] at hmem; contradiction
            | some case =>
              obtain ⟨δ, Δ, next, hst⟩ := (stepCaseAt_eq_some_iff hi').mp hsc
              have hnext : next = runStateAt oracle b FStar c w (i + 1) := by
                have hs1 : algoTrace oracle b FStar c w (i + 1) = .running next := by
                  rw [algoTrace_succ_running hi', hst]
                rw [hs1, AlgoRunState.running.injEq] at hi1; exact hi1
              subst hnext
              have hsp := algoStep_cont_spec hst
              rw [hsc] at hmem
              cases case with
              | c1_1 => exact ⟨.c1_1, δ, Δ, hst, Or.inl rfl, hsp.2.2.2.2.2.2.1⟩
              | c1_2_1 =>
                rcases hsp with ⟨_, _, _, _, _, _, _, _, _, hY, _⟩
                exact ⟨.c1_2_1, δ, Δ, hst, Or.inr rfl, hY⟩
              | _ => cases hmem
          obtain ⟨_, _, _, hs1, hc1, hY1⟩ := hstep_at hi₁.1 hi₁.2
          obtain ⟨_, _, _, hs2, hc2, hY2⟩ := hstep_at hi₂.1 hi₂.2
          have hmu_eq : mu w b.S₀ ((runStateAt oracle b FStar c w i₁).F ∩ FStar) =
              mu w b.S₀ ((runStateAt oracle b FStar c w i₂).F ∩ FStar) :=
            (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm := lemma_step1 hb hw_pos hor hlt
              (algoTrace_eq_running_runStateAt hN hi₁.1.le (i := i₁))
              (algoTrace_eq_running_runStateAt hN hi₂.1.le (i := i₂)) hs1 hs2 hc1 hc2 hY1 hY2
            exact absurd hmu_eq hm.ne
          · have hm := lemma_step1 hb hw_pos hor hgt
              (algoTrace_eq_running_runStateAt hN hi₂.1.le (i := i₂))
              (algoTrace_eq_running_runStateAt hN hi₁.1.le (i := i₁)) hs2 hs1 hc2 hc1 hY2 hY1
            exact absurd hmu_eq.symm hm.ne
      _ = W + 1 := hR_card
  let R4 := R ×ˢ (R ×ˢ (R ×ˢ R))
  have hR4_card : R4.card = (W + 1) ^ 4 := by
    simp only [R4, Finset.card_product, hR_card]; ring
  have hT3_card : T3.card ≤ (W + 1) ^ 4 := by
    let f3m : ℕ → ℕ × ℕ × ℕ × ℕ := fun i ↦
      let st := runStateAt oracle b FStar c w i
      let Z := st.Z.getD ∅
      (muNat w hw b.S₀ st.F, muNat w hw b.S₀ Z,
        muNat w hw b.S₀ (st.F ∩ FStar), muNat w hw b.S₀ (Z ∩ FStar))
    calc
      T3.card ≤ R4.card := by
        refine card_le_of_injOn_finset f3m (fun i _ ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        · simp only [R4, R, Finset.mem_product, Finset.mem_range, f3m]
          exact ⟨(muNat_spec w hw b.S₀ _).2, (muNat_spec w hw b.S₀ _).2,
            (muNat_spec w hw b.S₀ _).2, (muNat_spec w hw b.S₀ _).2⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
          have hinfo : ∀ {i}, i < N → isC3 (stepCaseAt oracle b FStar c w i) = true →
              setCost (curCost b FStar c w (runStateAt oracle b FStar c w i).d
                  (runStateAt oracle b FStar c w i).D)
                  (runStateAt oracle b FStar c w i).F <
                setCost (curCost b FStar c w (runStateAt oracle b FStar c w i).d
                  (runStateAt oracle b FStar c w i).D) FStar ∧
              mu w b.S₀ (runStateAt oracle b FStar c w i).F < mu w b.S₀ FStar ∧
              ∃ Z, (runStateAt oracle b FStar c w i).Z = some Z := by
            intro i hiN hmem
            have hi' := algoTrace_eq_running_runStateAt hN hiN.le (i := i)
            cases hsc : stepCaseAt oracle b FStar c w i with
            | none => rw [hsc] at hmem; contradiction
            | some case =>
              obtain ⟨δ, Δ, next, hst⟩ := (stepCaseAt_eq_some_iff hi').mp hsc
              have hsp := algoStep_cont_spec hst
              rw [hsc] at hmem
              cases case with
              | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
                obtain ⟨Z, hZ, _⟩ := hsp.2
                exact ⟨(algoStep_cont_next_eq hst).1, hsp.1, Z, hZ⟩
              | _ => cases hmem
          obtain ⟨hlt1, hmu1, Z₁, hZ1⟩ := hinfo hi₁.1 hi₁.2
          obtain ⟨hlt2, hmu2, Z₂, hZ2⟩ := hinfo hi₂.1 hi₂.2
          have hZ1d : (runStateAt oracle b FStar c w i₁).Z.getD ∅ = Z₁ := by rw [hZ1]; rfl
          have hZ2d : (runStateAt oracle b FStar c w i₂).Z.getD ∅ = Z₂ := by rw [hZ2]; rfl
          simp only [f3m, hZ1d, hZ2d, Prod.mk.injEq] at heq
          have e1 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.1
          have e2 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.1
          have e3 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.2.1
          have e4 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.2.2
          exact (lemma_step2 (FStar := FStar) (c := c) hb hw_pos hor
            (mu w b.S₀ (runStateAt oracle b FStar c w i₂).F)
            (mu w b.S₀ Z₂)
            (mu w b.S₀ ((runStateAt oracle b FStar c w i₂).F ∩ FStar))
            (mu w b.S₀ (Z₂ ∩ FStar))).1
            (algoTrace_eq_running_runStateAt hN hi₁.1.le (i := i₁))
            (algoTrace_eq_running_runStateAt hN hi₂.1.le (i := i₂)) hlt1 hlt2 hmu1 hmu2 hZ1 hZ2
            (by simp [e1, e2, e3, e4]) rfl
      _ = (W + 1) ^ 4 := hR4_card
  have hT5_card : T5.card ≤ (W + 1) ^ 4 := by
    let f5m : ℕ → ℕ × ℕ × ℕ × ℕ := fun i ↦
      let st := runStateAt oracle b FStar c w i
      let X := st.X.getD ∅
      (muNat w hw b.S₀ X, muNat w hw b.S₀ st.F,
        muNat w hw b.S₀ (X ∩ FStar), muNat w hw b.S₀ (st.F ∩ FStar))
    calc
      T5.card ≤ R4.card := by
        refine card_le_of_injOn_finset f5m (fun i _ ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        · simp only [R4, R, Finset.mem_product, Finset.mem_range, f5m]
          exact ⟨(muNat_spec w hw b.S₀ _).2, (muNat_spec w hw b.S₀ _).2,
            (muNat_spec w hw b.S₀ _).2, (muNat_spec w hw b.S₀ _).2⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
          have hinfo : ∀ {i}, i < N → isC5 (stepCaseAt oracle b FStar c w i) = true →
              setCost (curCost b FStar c w (runStateAt oracle b FStar c w i).d
                  (runStateAt oracle b FStar c w i).D)
                  (runStateAt oracle b FStar c w i).F <
                setCost (curCost b FStar c w (runStateAt oracle b FStar c w i).d
                  (runStateAt oracle b FStar c w i).D) FStar ∧
              mu w b.S₀ FStar < mu w b.S₀ (runStateAt oracle b FStar c w i).F ∧
              ∃ X, (runStateAt oracle b FStar c w i).X = some X := by
            intro i hiN hmem
            have hi' := algoTrace_eq_running_runStateAt hN hiN.le (i := i)
            cases hsc : stepCaseAt oracle b FStar c w i with
            | none => rw [hsc] at hmem; contradiction
            | some case =>
              obtain ⟨δ, Δ, next, hst⟩ := (stepCaseAt_eq_some_iff hi').mp hsc
              have hsp := algoStep_cont_spec hst
              rw [hsc] at hmem
              cases case with
              | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
                obtain ⟨X, hX, _⟩ := hsp.2
                exact ⟨(algoStep_cont_next_eq hst).1, hsp.1, X, hX⟩
              | _ => cases hmem
          obtain ⟨hlt1, hmu1, X₁, hX1⟩ := hinfo hi₁.1 hi₁.2
          obtain ⟨hlt2, hmu2, X₂, hX2⟩ := hinfo hi₂.1 hi₂.2
          have hX1d : (runStateAt oracle b FStar c w i₁).X.getD ∅ = X₁ := by rw [hX1]; rfl
          have hX2d : (runStateAt oracle b FStar c w i₂).X.getD ∅ = X₂ := by rw [hX2]; rfl
          simp only [f5m, hX1d, hX2d, Prod.mk.injEq] at heq
          have e1 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.1
          have e2 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.1
          have e3 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.2.1
          have e4 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2.2.2
          exact (lemma_step2 (FStar := FStar) (c := c) hb hw_pos hor
            (mu w b.S₀ X₂)
            (mu w b.S₀ (runStateAt oracle b FStar c w i₂).F)
            (mu w b.S₀ (X₂ ∩ FStar))
            (mu w b.S₀ ((runStateAt oracle b FStar c w i₂).F ∩ FStar))).2
            (algoTrace_eq_running_runStateAt hN hi₁.1.le (i := i₁))
            (algoTrace_eq_running_runStateAt hN hi₂.1.le (i := i₂)) hlt1 hlt2 hmu1 hmu2 hX1 hX2
            (by simp [e1, e2, e3, e4]) rfl
      _ = (W + 1) ^ 4 := hR4_card
  let T := T1 ∪ T3 ∪ T5
  have hT_card : T.card ≤ 3 * (W + 1) ^ 4 := by
    have h1 : W + 1 ≤ (W + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have h2 : T.card ≤ T1.card + T3.card + T5.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  let R2 := R ×ˢ R
  have hR2_card : R2.card = (W + 1) ^ 2 := by
    simp only [R2, Finset.card_product, hR_card, sq]
  have hgap_bound : ∀ p q, q ≤ N → (∀ k ∈ Finset.Ico p q, k ∉ T) → q - p ≤ (W + 1) ^ 2 := by
    intro p q hq hnoT
    have hgap : ∀ k ∈ Finset.Ico p q,
        ∃ case δ Δ,
          algoStep oracle b FStar c w (runStateAt oracle b FStar c w k) =
            .cont case δ Δ (runStateAt oracle b FStar c w (k + 1)) ∧
          (case = .c2_1_1 ∨ case = .c2_1_2_1 ∨ case = .c2_2_1 ∨ case = .c2_2_2_1 ∨
           case = .c4_1_1 ∨ case = .c4_1_2_1 ∨ case = .c4_2_1 ∨ case = .c4_2_2_1) := by
      intro k hk
      have hkN : k < N := (Finset.mem_Ico.mp hk).2.trans_le hq
      have htk := algoTrace_eq_running_runStateAt hN hkN.le (i := k)
      have htk1 := algoTrace_eq_running_runStateAt hN hkN (i := k + 1)
      obtain ⟨case, δ, Δ, hstep⟩ := algoTrace_step_running' htk htk1
      have hsc : stepCaseAt oracle b FStar c w k = some case :=
        (stepCaseAt_eq_some_iff htk).mpr ⟨δ, Δ, _, hstep⟩
      have hnot := hnoT k hk
      have hsp := algoStep_cont_spec hstep
      refine ⟨case, δ, Δ, hstep, ?_⟩
      cases case with
      | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
      | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hsp
      | c1_1 | c1_2_1 =>
        exfalso; apply hnot
        simp only [T, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        exact Or.inl (Or.inl ⟨hkN, by simp [isC1, hsc]⟩)
      | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
        exfalso; apply hnot
        simp only [T, T3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        exact Or.inl (Or.inr ⟨hkN, by simp [isC3, hsc]⟩)
      | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
        exfalso; apply hnot
        simp only [T, T5, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        exact Or.inr ⟨hkN, by simp [isC5, hsc]⟩
      | c2_1_1 => exact Or.inl rfl
      | c2_1_2_1 => exact Or.inr (Or.inl rfl)
      | c2_2_1 => exact Or.inr (Or.inr (Or.inl rfl))
      | c2_2_2_1 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | c4_1_1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | c4_1_2_1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | c4_2_1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | c4_2_2_1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    let f2m : ℕ → ℕ × ℕ := fun k ↦
      let st := runStateAt oracle b FStar c w k
      (muNat w hw b.S₀ st.F, muNat w hw b.S₀ (st.F ∩ FStar))
    rw [← Nat.card_Ico p q, ← hR2_card]
    refine card_le_of_injOn_finset f2m (fun k _ ↦ ?_) (fun k hk j hj heq ↦ ?_)
    · simp only [R2, R, Finset.mem_product, Finset.mem_range, f2m]
      exact ⟨(muNat_spec w hw b.S₀ _).2, (muNat_spec w hw b.S₀ _).2⟩
    · rw [Finset.mem_Ico] at hk hj
      simp only [f2m, Prod.mk.injEq] at heq
      have e1 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.1
      have e2 := (muNat_eq_iff_mu_eq w hw b.S₀ _ _).mp heq.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases gap_pair_ne_of_lt hb hw_pos hor hN hq hgap hk.1 hlt hj.2 with hne1 | hne2
        · exact hne1 e1
        · exact hne2 e2
      · rcases gap_pair_ne_of_lt hb hw_pos hor hN hq hgap hj.1 hgt hk.2 with hne1 | hne2
        · exact hne1 e1.symm
        · exact hne2 e2.symm
  have hN_le : N ≤ T.card * ((W + 1) ^ 2 + 1) + (W + 1) ^ 2 :=
    range_card_le_of_gap_le T ((W + 1) ^ 2) N hgap_bound
  have h1 : 1 ≤ (W + 1) ^ 2 := Nat.one_le_pow 2 (W + 1) (Nat.succ_pos W)
  have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 :=
    Nat.pow_le_pow_right (Nat.succ_pos W) (by decide)
  have hpow : (W + 1) ^ 4 * ((W + 1) ^ 2 + 1) ≤ (W + 1) ^ 4 * (2 * (W + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul : T.card * ((W + 1) ^ 2 + 1) ≤ 3 * (W + 1) ^ 4 * (2 * (W + 1) ^ 2) :=
    (Nat.mul_le_mul_right _ hT_card).trans
      (by simpa only [mul_assoc] using Nat.mul_le_mul_left 3 hpow)
  have halg : 3 * (W + 1) ^ 4 * (2 * (W + 1) ^ 2) = 6 * (W + 1) ^ 6 := by ring
  have hN_eq : N = 8 * (W + 1) ^ 6 + 1 := rfl
  omega

/-- Under `IsSpecInterval b` and `HasIntReciprocalWeights w`, `algoTrace` terminates within
`algoIterBound w hw` steps at either `.optimal d D` or `.infeasible`. -/
theorem algoTrace_terminates [Fintype S] [DecidableEq S] {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : HasIntReciprocalWeights w) (hor : IsMinOracle ℱ oracle) :
    (∃ d D : ℝ, algoTrace oracle b FStar c w (algoIterBound w hw) = .optimal d D) ∨
      algoTrace oracle b FStar c w (algoIterBound w hw) = .infeasible := by
  cases h : algoTrace oracle b FStar c w (algoIterBound w hw) with
  | running stN => exact absurd h (algoTrace_not_running_at_bound hb hw hor)
  | optimal d D => exact Or.inl ⟨d, D, rfl⟩
  | infeasible => exact Or.inr rfl

end RuntimeBound

end Papers.arxiv_2302_13414
