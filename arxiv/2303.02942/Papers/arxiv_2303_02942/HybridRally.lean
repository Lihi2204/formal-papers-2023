module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.HybridRallyModel

/-!
# Hybrid Rally Scoring Markov Chain (`arXiv:2303.02942`, Section 5)

Formalization of pickleball doubles under hybrid rally scoring (modified rally scoring combined
with traditional doubles server rotation) to $n \ge 3$ points from DeFord and Ethier, *"Does the
first-serving team have a structural advantage in pickleball?"* (`arXiv:2303.02942`, Section 5):

1. **Transient state space (`HybridRallyState`, `card_hybridRallyState`)**: `HybridRallyState n :=
   GameScore n × DoublesServer` of cardinality $4n^2 + 8$ for $n \ge 1$, together with the
   team-swap involution `HybridRallyState.swap` and initial states `hrInitA` (`(0, 0, 2)`) and
   `hrInitB` (`(0, 0, 4)`).
2. **One-step transition maps and block matrices (`hrWinTarget`, `hrLoseTarget`, `hrQ`, `hrS`)**:
   exact Section 5 transition rules across all score regimes ($i, j \le n - 2$; $j = n - 1$ split
   over $i \le n - 4$, $i = n - 3$, $i = n - 2$; $i = n - 1$ split over $j \le n - 4$,
   $j = n - 3$, $j = n - 2$; and $(n - 1, n - 1)$, $(n - 1, n)$, $(n, n - 1)$), polynomial lifts
   `hrQPoly` and `hrSPoly` over `MvPolynomial (Fin 2) ℝ`, row-stochasticity, team-swap equivariance
   `hr_submatrix_swap`, and absorbing-block verification `isAbsorbingBlock_hr` on
   $[0, 1]^2 \setminus \{(0, 0)\}$ for $n \ge 3$.
3. **First-serving team's advantage (`thm_windiff_hr`)**: Markov-chain win probabilities
   `hrWinProb`, `hrWinProbAFirst`, `hrWinProbBFirst`, `hrFirstServeWinProb`, and advantage
   `hrAdvantage`, proving that `hrAdvantage n hn` is a symmetric rational function on
   $[0, 1]^2 \setminus \{(0, 0)\}$ and reduces to
   $2 \cdot \mathrm{P}(\text{first-serving team wins}) - 1$ when $p_A = p_B = x \in (0, 1]$, plus
   Section 5 `n = 21` state-space cardinality benchmarks (`card_hybridRallyState_twentyOne`,
   `card_hrTotalState_twentyOne`).

## Main declarations

* `Papers.arxiv_2303_02942.HybridRallyState`,
  `Papers.arxiv_2303_02942.card_hybridRallyState`,
  `Papers.arxiv_2303_02942.card_hrTotalState`,
  `Papers.arxiv_2303_02942.HybridRallyState.swap`, `Papers.arxiv_2303_02942.hrInitA`,
  `Papers.arxiv_2303_02942.hrInitB`.
* `Papers.arxiv_2303_02942.hrWinTarget`, `Papers.arxiv_2303_02942.hrLoseTarget`,
  `Papers.arxiv_2303_02942.hrWinTarget_ne_loseTarget`,
  `Papers.arxiv_2303_02942.hrQ`, `Papers.arxiv_2303_02942.hrS`,
  `Papers.arxiv_2303_02942.hrQPoly`, `Papers.arxiv_2303_02942.hrSPoly`.
* `Papers.arxiv_2303_02942.isStochasticMatrix_fromBlocks_hr`,
  `Papers.arxiv_2303_02942.isAbsorbingBlock_hr`,
  `Papers.arxiv_2303_02942.not_isAbsorbingBlock_hr_zero_zero`,
  `Papers.arxiv_2303_02942.hr_submatrix_swap`.
* `Papers.arxiv_2303_02942.hrWinProb`, `Papers.arxiv_2303_02942.hrWinProbAFirst`,
  `Papers.arxiv_2303_02942.hrWinProbBFirst`, `Papers.arxiv_2303_02942.hrFirstServeWinProb`,
  `Papers.arxiv_2303_02942.hrAdvantage`, `Papers.arxiv_2303_02942.thm_windiff_hr`,
  `Papers.arxiv_2303_02942.card_hybridRallyState_twentyOne`,
  `Papers.arxiv_2303_02942.card_hrTotalState_twentyOne`.

## Source correspondence

* `pickleball_math_2.tex` (`arXiv:2303.02942`):
  Section 5 (lines 423–548, ).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Matrix PaperLib.Matrix

namespace Papers.arxiv_2303_02942

section AbsorbingBlock

private def hrRankA (n : ℕ) (s : GameScore n) : ℕ :=
  if s.ptsA + 1 < n then (n - s.ptsA) + 2
  else if s.ptsA = n - 1 then
    if s.ptsB = n then 2 else if s.ptsB = n - 1 then 1 else 0
  else 0

private lemma hrRankA_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA + 1 < n) :
    hrRankA n s = (n - s.ptsA) + 2 := by
  dsimp only [hrRankA]; split_ifs; rfl

private lemma hrRankA_pred_lt {n : ℕ} (s : GameScore n) (hAe : s.ptsA = n - 1)
    (hB : s.ptsB + 1 < n) : hrRankA n s = 0 := by
  dsimp only [hrRankA]; split_ifs <;> omega

private lemma hrRankA_deuce {n : ℕ} (hn : 1 ≤ n) (s : GameScore n) (hAe : s.ptsA = n - 1)
    (hBe : s.ptsB = n - 1) : hrRankA n s = 1 := by
  dsimp only [hrRankA]; split_ifs <;> omega

private lemma hrRankA_advB {n : ℕ} (hn : 1 ≤ n) : hrRankA n (GameScore.advB n) = 2 := by
  dsimp only [hrRankA]; rw [GameScore.ptsA_advB, GameScore.ptsB_advB]; split_ifs <;> omega

private lemma hrRankA_advA {n : ℕ} (hn : 1 ≤ n) : hrRankA n (GameScore.advA n) = 0 := by
  dsimp only [hrRankA]; rw [GameScore.ptsA_advA]; split_ifs <;> omega

private lemma hrRankA_step_lt {n : ℕ} (hn : 1 ≤ n) (s s' : GameScore n)
    (hA : s.ptsA + 1 < n) (hs'A : s'.ptsA = s.ptsA + 1) (hs'B : s'.ptsB = s.ptsB) :
    hrRankA n s' < hrRankA n s := by
  rw [hrRankA_lt s hA]
  by_cases hA' : s'.ptsA + 1 < n
  · rw [hrRankA_lt s' hA']; omega
  · have hB : s.ptsB < n := by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hAe' : s'.ptsA = n - 1 := by omega
    by_cases hB1 : s'.ptsB + 1 < n
    · rw [hrRankA_pred_lt s' hAe' hB1]; omega
    · rw [hrRankA_deuce hn s' hAe' (by omega)]; omega

private lemma canReach_hr_teamA_of_a {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (hpA : 0 < pA) (s : GameScore n) (k : DoublesServer)
    (hk : k = .a1 ∨ k = .a2) :
    ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
          (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, k)) (Sum.inr .teamA) := by
  have hstoch := isStochasticMatrix_fromBlocks_hr (n := n) hp
  obtain ⟨hQ, hS, _⟩ := (Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch
  have hprob (t : GameScore n) : hrServeProb n pA pB (t, k) = pA := by
    rcases hk with rfl | rfl <;> rfl
  have hwin_eq (t : GameScore n) :
      hrWinTarget n (t, k) = Sum.map (·, k) id (hrWinScoreA t) := by
    rcases hk with rfl | rfl <;> rfl
  suffices h : ∀ r : ℕ, ∀ s : GameScore n, hrRankA n s = r →
      ∃ m : ℕ, 0 < m ∧
        0 < ((Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
            (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
          (Sum.inl (s, k)) (Sum.inr .teamA) from
    h (hrRankA n s) s rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s hr
    by_cases hA : s.ptsA + 1 < n
    · obtain ⟨hB, hsA⟩ := hrWinScoreA_lt s hA
      let s' : GameScore n := GameScore.box (s.ptsA + 1) s.ptsB hA hB
      have hwin : hrWinTarget n (s, k) = Sum.inl (s', k) := by
        rw [hwin_eq s, hsA]; rfl
      have hQpos : 0 < hrQ n pA pB (s, k) (s', k) := by
        rw [hrQ_of_winTarget pA pB hwin, hprob s]; exact hpA
      obtain ⟨m, _, hm⟩ := ih (hrRankA n s') (hr ▸ hrRankA_step_lt hn s s' hA rfl rfl) s' rfl
      exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
    · by_cases hAe : s.ptsA = n - 1
      · by_cases hB : s.ptsB + 1 < n
        · have hwin : hrWinTarget n (s, k) = Sum.inr .teamA := by
            rw [hwin_eq s, hrWinScoreA_pred_lt s hAe hB]; rfl
          have hSpos : 0 < hrS n pA pB (s, k) .teamA := by
            rw [hrS_of_winTarget pA pB hwin, hprob s]; exact hpA
          exact ⟨1, Nat.one_pos, canReach_one_of_pos_S hSpos⟩
        · by_cases hBe : s.ptsB = n - 1
          · let s' : GameScore n := GameScore.advA n
            have hwin : hrWinTarget n (s, k) = Sum.inl (s', k) := by
              rw [hwin_eq s, hrWinScoreA_deuce s hAe hBe]; rfl
            have hQpos : 0 < hrQ n pA pB (s, k) (s', k) := by
              rw [hrQ_of_winTarget pA pB hwin, hprob s]; exact hpA
            have hr' : hrRankA n s' < r := by
              rw [← hr, hrRankA_deuce hn s hAe hBe, hrRankA_advA hn]; omega
            obtain ⟨m, _, hm⟩ := ih (hrRankA n s') hr' s' rfl
            exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
          · have hs_advB : s = GameScore.advB n := by
              rcases s.spec with ⟨_, hB'⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact absurd hB' (by omega)
              · exact GameScore.ext h1 h2
              · exact absurd h2 hBe
            let s' : GameScore n := GameScore.box (n - 1) (n - 1)
              (Nat.sub_lt hn Nat.zero_lt_one) (Nat.sub_lt hn Nat.zero_lt_one)
            have hwin : hrWinTarget n (s, k) = Sum.inl (s', k) := by
              rw [hwin_eq s, hs_advB, hrWinScoreA_advB hn]; rfl
            have hQpos : 0 < hrQ n pA pB (s, k) (s', k) := by
              rw [hrQ_of_winTarget pA pB hwin, hprob s]; exact hpA
            have hr' : hrRankA n s' < r := by
              rw [← hr, hs_advB, hrRankA_advB hn, hrRankA_deuce hn s' rfl rfl]; omega
            obtain ⟨m, _, hm⟩ := ih (hrRankA n s') hr' s' rfl
            exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
      · have hs_advA : s = GameScore.advA n := by
          rcases s.spec with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd h1 (by omega)
          · exact absurd h1 hAe
          · exact GameScore.ext h1 h2
        have hwin : hrWinTarget n (s, k) = Sum.inr .teamA := by
          rw [hwin_eq s, hs_advA, hrWinScoreA_advA hn]; rfl
        have hSpos : 0 < hrS n pA pB (s, k) .teamA := by
          rw [hrS_of_winTarget pA pB hwin, hprob s]; exact hpA
        exact ⟨1, Nat.one_pos, canReach_one_of_pos_S hSpos⟩

private lemma canReach_hr_teamA_of_pos_lt {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (hpA : 0 < pA) (hpB : pB < 1) (x : HybridRallyState n) :
    ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
          (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl x) (Sum.inr .teamA) := by
  rcases x with ⟨s, k⟩
  have hstoch := isStochasticMatrix_fromBlocks_hr (n := n) hp
  obtain ⟨hQ, hS, _⟩ := (Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch
  have hb2 (t : GameScore n) : ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
          (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (t, .b2)) (Sum.inr .teamA) := by
    let t' := hrLoseScoreB t
    obtain ⟨m, _, hm⟩ := canReach_hr_teamA_of_a hn hp hpA t' .a1 (Or.inl rfl)
    have hlose : hrLoseTarget n (t, .b2) = Sum.inl (t', .a1) := rfl
    have hQpos : 0 < hrQ n pA pB (t, .b2) (t', .a1) := by
      rw [hrQ_of_loseTarget pA pB hlose]
      simp only [hrServeProb_b2]
      linarith
    exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
  cases k with
  | a1 => exact canReach_hr_teamA_of_a hn hp hpA s .a1 (Or.inl rfl)
  | a2 => exact canReach_hr_teamA_of_a hn hp hpA s .a2 (Or.inr rfl)
  | b2 => exact hb2 s
  | b1 =>
    let s' := hrLoseScoreB s
    obtain ⟨m, _, hm⟩ := hb2 s'
    have hlose : hrLoseTarget n (s, .b1) = Sum.inl (s', .b2) := rfl
    have hQpos : 0 < hrQ n pA pB (s, .b1) (s', .b2) := by
      rw [hrQ_of_loseTarget pA pB hlose]
      simp only [hrServeProb_b1]
      linarith
    exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩

private lemma canReach_hr_swap_teamB {n : ℕ} {pA pB : ℝ} {x : HybridRallyState n} {m : ℕ}
    (h : 0 < ((Matrix.fromBlocks (hrQ n pB pA) (hrS n pB pA)
        (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
      (Sum.inl (HybridRallyState.swap n x)) (Sum.inr .teamA)) :
    0 < ((Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
        (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
      (Sum.inl x) (Sum.inr .teamB) := by
  have hsub := fromBlocks_pow_submatrix (HybridRallyState.swap n) Outcome.swap
    (hrQ n pB pA) (hrS n pB pA) m x .teamB
  rw [hrQ_submatrix_swap, hrS_submatrix_swap] at hsub
  simp only [outcome_swap_teamB] at hsub
  rw [hsub]
  exact h

/-- Absorbing-block condition `Matrix.IsAbsorbingBlock` for hybrid rally scoring to `n ≥ 3` on
`validParamDomain pA pB` (`pA, pB ∈ [0, 1]` with `pA + pB > 0`). -/
theorem isAbsorbingBlock_hr {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ} (hp : validParamDomain pA pB) :
    Matrix.IsAbsorbingBlock (hrQ n pA pB) (hrS n pA pB) := by
  have hn1 : 1 ≤ n := by omega
  refine (Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mpr
    ⟨isStochasticMatrix_fromBlocks_hr hp, fun x ↦ ?_⟩
  rcases lt_or_ge 0 pA with hpA | hpA0
  · rcases lt_or_ge pB 1 with hpB1 | hpB1
    · obtain ⟨m, hm0, hm⟩ := canReach_hr_teamA_of_pos_lt hn1 hp hpA hpB1 x
      exact ⟨m, hm0, .teamA, hm⟩
    · have hpB : 0 < pB := by linarith
      rcases x with ⟨s, k⟩
      cases k with
      | a1 =>
        obtain ⟨m, hm0, hm⟩ := canReach_hr_teamA_of_a hn1 hp hpA s .a1 (Or.inl rfl)
        exact ⟨m, hm0, .teamA, hm⟩
      | a2 =>
        obtain ⟨m, hm0, hm⟩ := canReach_hr_teamA_of_a hn1 hp hpA s .a2 (Or.inr rfl)
        exact ⟨m, hm0, .teamA, hm⟩
      | b1 =>
        obtain ⟨m, hm0, hm⟩ := canReach_hr_teamA_of_a hn1 hp.swap hpB
          (GameScore.swap n s) (DoublesServer.swap .b1) (Or.inl rfl)
        exact ⟨m, hm0, .teamB, canReach_hr_swap_teamB hm⟩
      | b2 =>
        obtain ⟨m, hm0, hm⟩ := canReach_hr_teamA_of_a hn1 hp.swap hpB
          (GameScore.swap n s) (DoublesServer.swap .b2) (Or.inr rfl)
        exact ⟨m, hm0, .teamB, canReach_hr_swap_teamB hm⟩
  · have hpAeq : pA = 0 := le_antisymm hpA0 hp.1
    have hpB : 0 < pB := by linarith [hp.2.2.2.2]
    have hpA1 : pA < 1 := by linarith
    obtain ⟨m, hm0, hm⟩ :=
      canReach_hr_teamA_of_pos_lt hn1 hp.swap hpB hpA1 (HybridRallyState.swap n x)
    exact ⟨m, hm0, .teamB, canReach_hr_swap_teamB hm⟩

/-- When `pA = 0` and `pB = 0`, the hybrid rally transition matrix is stochastic but has no
positive absorption edges, so the absorbing-block property fails (`pickleball_math_2.tex`,
Section 5). -/
theorem not_isAbsorbingBlock_hr_zero_zero (n : ℕ) (hn : 1 ≤ n) :
    ¬ Matrix.IsAbsorbingBlock (hrQ n (0 : ℝ) 0) (hrS n (0 : ℝ) 0) := by
  have hS0 : hrS n (0 : ℝ) 0 = 0 := by
    ext x a
    simp only [hrS_apply, Matrix.zero_apply]
    split_ifs with h1 h2
    · rcases x with ⟨s, k⟩; cases k <;> rfl
    · rcases x with ⟨s, k⟩; cases k <;> cases h2
    · rfl
  intro h
  obtain ⟨m, _, a, ha⟩ :=
    ((Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mp h).2 (hrInitA hn)
  rw [Matrix.fromBlocks_pow, hS0, Matrix.mul_zero] at ha
  change 0 < (0 : Matrix (HybridRallyState n) Outcome ℝ) (hrInitA hn) a at ha
  simp at ha

end AbsorbingBlock

section AdvantageTheorem

/-- Markov-chain win probability for outcome `a` in hybrid rally scoring to `n ≥ 3`, starting from
transient state `init`, on `validParamDomain pA pB` (totalized to `0` outside). -/
noncomputable def hrWinProb {n : ℕ} (hn : 3 ≤ n) (pA pB : ℝ)
    (init : HybridRallyState n) (a : Outcome) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    (markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_hr hn hp))).real
      {ω : ℕ → HybridRallyState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr a}
  else 0

/-- Evaluation of `hrWinProb` on `validParamDomain pA pB`. -/
theorem hrWinProb_of_valid {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (init : HybridRallyState n) (a : Outcome) :
    hrWinProb hn pA pB init a =
      (markovChainLaw (Measure.dirac (Sum.inl init))
          (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_hr hn hp))).real
        {ω : ℕ → HybridRallyState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr a} := by
  dsimp only [hrWinProb]; split_ifs; rfl

/-- Fundamental-matrix formula `((1 - Q)⁻¹ * S) init a` for `hrWinProb`. -/
theorem hrWinProb_eq_fund_mul {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (init : HybridRallyState n) (a : Outcome) :
    hrWinProb hn pA pB init a = ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) init a := by
  rw [hrWinProb_of_valid hn hp]
  exact Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real
    (isAbsorbingBlock_hr hn hp) init a

/-- Probability that Team A wins a hybrid rally game to `n` when Team A serves first from
`(0, 0, 2)`. -/
noncomputable def hrWinProbAFirst (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  hrWinProb hn pA pB (hrInitA (by omega)) .teamA

/-- Definitional equality for `hrWinProbAFirst`. -/
theorem hrWinProbAFirst_def (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) :
    hrWinProbAFirst n hn pA pB = hrWinProb hn pA pB (hrInitA (by omega)) .teamA := rfl

/-- Probability that Team A wins a hybrid rally game to `n` when Team B serves first from
`(0, 0, 4)`. -/
noncomputable def hrWinProbBFirst (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  hrWinProb hn pA pB (hrInitB (by omega)) .teamA

/-- Definitional equality for `hrWinProbBFirst`. -/
theorem hrWinProbBFirst_def (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) :
    hrWinProbBFirst n hn pA pB = hrWinProb hn pA pB (hrInitB (by omega)) .teamA := rfl

/-- Probability that the first-serving team wins a hybrid rally game to `n` when both teams win a
rally on their own serve with probability `x`. -/
noncomputable def hrFirstServeWinProb (n : ℕ) (hn : 3 ≤ n) (x : ℝ) : ℝ :=
  hrWinProbAFirst n hn x x

/-- Definitional equality for `hrFirstServeWinProb`. -/
theorem hrFirstServeWinProb_def (n : ℕ) (hn : 3 ≤ n) (x : ℝ) :
    hrFirstServeWinProb n hn x = hrWinProbAFirst n hn x x := rfl

/-- First-serving team's advantage `f_n^∘(pA, pB)` under hybrid rally scoring to `n`. -/
noncomputable def hrAdvantage (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  hrWinProbAFirst n hn pA pB - hrWinProbBFirst n hn pA pB

/-- Definitional equality for `hrAdvantage`. -/
theorem hrAdvantage_def (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) :
    hrAdvantage n hn pA pB = hrWinProbAFirst n hn pA pB - hrWinProbBFirst n hn pA pB := rfl

/-- Team-swap equivariance for hybrid rally Markov-chain win probabilities. -/
theorem hrWinProb_swap {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (x : HybridRallyState n) (a : Outcome) :
    hrWinProb hn pB pA x a =
      hrWinProb hn pA pB (HybridRallyState.swap n x) (Outcome.swap a) := by
  rw [hrWinProb_eq_fund_mul hn hp.swap x a,
    hrWinProb_eq_fund_mul hn hp (HybridRallyState.swap n x) (Outcome.swap a)]
  have hQ := (isAbsorbingBlock_hr hn hp).isUnit_one_sub
  have heq := Matrix.inv_one_sub_mul_equiv (S := hrS n pA pB)
    (HybridRallyState.swap n) Outcome.swap hQ
  rw [hrQ_submatrix_swap, hrS_submatrix_swap] at heq
  exact congrArg (fun M : Matrix (HybridRallyState n) Outcome ℝ ↦ M x a) heq

/-- The two absorption probabilities from any transient state sum to `1`. -/
theorem hrWinProb_add_compl {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (x : HybridRallyState n) :
    hrWinProb hn pA pB x .teamA + hrWinProb hn pA pB x .teamB = 1 := by
  rw [hrWinProb_eq_fund_mul hn hp x .teamA, hrWinProb_eq_fund_mul hn hp x .teamB]
  have hsum :
      ∑ a : Outcome, ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) x a = 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (isAbsorbingBlock_hr hn hp).inv_one_sub_mul_mulVec_one x
  have hsplit : ∑ a : Outcome, ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) x a =
      ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) x .teamA +
        ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) x .teamB := by
    rw [Fintype.sum_equiv outcomeEquivBool _ (fun b ↦
      ((1 - hrQ n pA pB)⁻¹ * hrS n pA pB) x (outcomeEquivBool.symm b))
      (fun a ↦ by simp), Fintype.sum_bool, add_comm]
    rfl
  rw [← hsplit]
  exact hsum

/-- Rationality of `hrWinProb` on `validParamDomain` via Cramer's rule and `hrQPoly`/`hrSPoly`. -/
theorem isRationalOnValidDomain_hrWinProb {n : ℕ} (hn : 3 ≤ n)
    (init : HybridRallyState n) (a : Outcome) :
    IsRationalOnValidDomain (fun pA pB ↦ hrWinProb hn pA pB init a) := by
  refine ⟨((1 - hrQPoly n).adjugate * hrSPoly n) init a,
    (1 - hrQPoly n).det, fun pA pB hp ↦ ?_⟩
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval ![pA, pB]
  have hblock : Matrix.IsAbsorbingBlock ((hrQPoly n).map φ) ((hrSPoly n).map φ) := by
    rw [hrQPoly_map, hrSPoly_map]
    exact isAbsorbingBlock_hr hn hp
  obtain ⟨hdet, hdiv⟩ :=
    Matrix.inv_one_sub_mul_eq_adjugate_div_det φ (hrQPoly n) (hrSPoly n) hblock init a
  refine ⟨hdet, ?_⟩
  dsimp only
  rw [hrWinProb_eq_fund_mul hn hp init a, ← hrQPoly_map n pA pB, ← hrSPoly_map n pA pB]
  exact hdiv

/-- Symmetry of `hrAdvantage` on `validParamDomain`. -/
theorem hrAdvantage_symm {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ} (hp : validParamDomain pA pB) :
    hrAdvantage n hn pA pB = hrAdvantage n hn pB pA := by
  have hA : hrWinProb hn pA pB (hrInitA (by omega)) .teamA =
      1 - hrWinProb hn pB pA (hrInitB (by omega)) .teamA := by
    have h1 := hrWinProb_add_compl hn hp (hrInitA (by omega))
    have h2 := hrWinProb_swap hn hp (hrInitB (by omega)) .teamA
    simp only [hybridRallyState_swap_initB, outcome_swap_teamA] at h2
    linarith
  have hB : hrWinProb hn pA pB (hrInitB (by omega)) .teamA =
      1 - hrWinProb hn pB pA (hrInitA (by omega)) .teamA := by
    have h1 := hrWinProb_add_compl hn hp (hrInitB (by omega))
    have h2 := hrWinProb_swap hn hp (hrInitA (by omega)) .teamA
    simp only [hybridRallyState_swap_initA, outcome_swap_teamA] at h2
    linarith
  simp only [hrAdvantage_def, hrWinProbAFirst_def, hrWinProbBFirst_def, hA, hB]
  ring

/-- `hrAdvantage n hn` is a symmetric rational function on `[0, 1]^2 \ {(0, 0)}`. -/
theorem isSymmetricRationalOn_hrAdvantage (n : ℕ) (hn : 3 ≤ n) :
    IsSymmetricRationalOn (hrAdvantage n hn) :=
  ⟨(isRationalOnValidDomain_hrWinProb hn (hrInitA (by omega)) .teamA).sub
      (isRationalOnValidDomain_hrWinProb hn (hrInitB (by omega)) .teamA),
    fun _ _ hp ↦ hrAdvantage_symm hn hp⟩

/-- Equal-skill specialization (`pA = pB = x ∈ (0, 1]`): Team A winning when serving first equals
Team B winning when Team B serves first, and `f_n^∘(x, x) = 2 * P(first-serving team wins) - 1`.
-/
theorem hrAdvantage_diag_eq (n : ℕ) (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    hrFirstServeWinProb n hn x = hrWinProb hn x x (hrInitB (by omega)) .teamB ∧
      hrAdvantage n hn x x = 2 * hrFirstServeWinProb n hn x - 1 := by
  have hp : validParamDomain x x := validParamDomain_diag hx0 hx1
  have hfirst :
      hrFirstServeWinProb n hn x = hrWinProb hn x x (hrInitB (by omega)) .teamB := by
    have h := hrWinProb_swap hn hp (hrInitA (by omega)) .teamA
    simpa [hrFirstServeWinProb_def, hrWinProbAFirst_def, hybridRallyState_swap_initA,
      outcome_swap_teamA] using h
  have hB :
      hrWinProb hn x x (hrInitB (by omega)) .teamA = 1 - hrFirstServeWinProb n hn x := by
    have h1 := hrWinProb_add_compl hn hp (hrInitB (by omega))
    linarith
  refine ⟨hfirst, ?_⟩
  simp only [hrAdvantage_def, hrWinProbAFirst_def, hrWinProbBFirst_def, hrFirstServeWinProb_def,
    hrWinProbAFirst_def] at hB ⊢
  linarith

/-- First-serving team's advantage theorem for hybrid rally scoring to `n ≥ 3` points:
`hrAdvantage n hn` is a symmetric rational function on `[0, 1] × [0, 1] \ {(0, 0)}`, and when
`pA = pB = x ∈ (0, 1]` it equals `2 * hrFirstServeWinProb n hn x - 1`. -/
theorem thm_windiff_hr (n : ℕ) (hn : 3 ≤ n) :
    IsSymmetricRationalOn (hrAdvantage n hn) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        hrAdvantage n hn x x = 2 * hrFirstServeWinProb n hn x - 1 :=
  ⟨isSymmetricRationalOn_hrAdvantage n hn, fun _ hx0 hx1 ↦
    (hrAdvantage_diag_eq n hn hx0 hx1).2⟩

end AdvantageTheorem

section Benchmarks

/-- Benchmark transient state count for hybrid rally scoring to `21` (`1772` transient states,
matching Section 5's `1774` total states with the two absorbing outcomes). -/
theorem card_hybridRallyState_twentyOne : Fintype.card (HybridRallyState 21) = 1772 := by
  rw [card_hybridRallyState (by decide)]
  norm_num

/-- Benchmark total state count for hybrid rally scoring to `21` (`1774` states including the two
absorbing outcomes). -/
theorem card_hrTotalState_twentyOne : Fintype.card (HybridRallyState 21 ⊕ Outcome) = 1774 := by
  rw [card_hrTotalState (by decide)]
  norm_num

end Benchmarks

end Papers.arxiv_2303_02942
