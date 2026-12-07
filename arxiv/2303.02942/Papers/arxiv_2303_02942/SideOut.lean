module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.SideOutModel

/-!
# Side-Out Scoring Markov Chain (`arXiv:2303.02942`, Section 3)

Formalization of pickleball doubles under conventional side-out scoring to $n \ge 1$ points from
DeFord and Ethier, *"Does the first-serving team have a structural advantage in pickleball?"*
(`arXiv:2303.02942`, Section 3):

1. **Transient state space (`SideOutState`, `card_sideOutState`)**: `SideOutState n := GameScore n
   × DoublesServer` of cardinality $4n^2 + 8$ for $n \ge 1$, together with the team-swap involution
   `SideOutState.swap` and initial states `sideOutInitA` (`(0, 0, 2)`) and `sideOutInitB`
   (`(0, 0, 4)`).
2. **One-step transition matrices (`sideOutWinTarget`, `sideOutLoseTarget`, `sideOutQ`,
   `sideOutS`)**: exact Section 3 transition rules for winning or losing a rally (for all $n \ge 1$,
   including $n = 1$), polynomial lifts `sideOutQPoly`/`sideOutSPoly` over `MvPolynomial (Fin 2) ℝ`,
   row-stochasticity, team-swap equivariance `sideOut_submatrix_swap`, and absorbing-block
   verification `isAbsorbingBlock_sideOut` on $[0, 1]^2 \setminus \{(0, 0)\}$.
3. **First-serving team's advantage (`thm_windiff_so`)**: Markov-chain win probabilities
   `sideOutWinProb`, `sideOutWinProbAFirst`, `sideOutWinProbBFirst`, and difference
   `sideOutAdvantage`, proving that `sideOutAdvantage n hn` is a symmetric rational function on
   $[0, 1]^2 \setminus \{(0, 0)\}$ and reduces to
   $2 \cdot \mathrm{P}(\text{first-serving team wins}) - 1$ when $p_A = p_B = x \in (0, 1]$.

## Main declarations

* `Papers.arxiv_2303_02942.SideOutState`, `Papers.arxiv_2303_02942.card_sideOutState`,
  `Papers.arxiv_2303_02942.SideOutState.swap`, `Papers.arxiv_2303_02942.sideOutInitA`,
  `Papers.arxiv_2303_02942.sideOutInitB`.
* `Papers.arxiv_2303_02942.sideOutWinTarget`, `Papers.arxiv_2303_02942.sideOutLoseTarget`,
  `Papers.arxiv_2303_02942.sideOutWinTarget_ne_loseTarget`,
  `Papers.arxiv_2303_02942.sideOutQ`, `Papers.arxiv_2303_02942.sideOutS`,
  `Papers.arxiv_2303_02942.sideOutQPoly`, `Papers.arxiv_2303_02942.sideOutSPoly`,
  `Papers.arxiv_2303_02942.sideOutMatrix_lt_lt`,
  `Papers.arxiv_2303_02942.sideOutMatrix_lt_pred`,
  `Papers.arxiv_2303_02942.sideOutMatrix_pred_lt`,
  `Papers.arxiv_2303_02942.sideOutMatrix_deuce`,
  `Papers.arxiv_2303_02942.sideOutMatrix_advB`,
  `Papers.arxiv_2303_02942.sideOutMatrix_advA`.
* `Papers.arxiv_2303_02942.isStochasticMatrix_fromBlocks_sideOut`,
  `Papers.arxiv_2303_02942.isAbsorbingBlock_sideOut`,
  `Papers.arxiv_2303_02942.not_isAbsorbingBlock_sideOut_zero_zero`,
  `Papers.arxiv_2303_02942.sideOut_submatrix_swap`.
* `Papers.arxiv_2303_02942.sideOutWinProb`,
  `Papers.arxiv_2303_02942.sideOutWinProbAFirst`,
  `Papers.arxiv_2303_02942.sideOutWinProbBFirst`,
  `Papers.arxiv_2303_02942.sideOutAdvantage`,
  `Papers.arxiv_2303_02942.thm_windiff_so`.

## Source correspondence

* `pickleball_math_2.tex` (`arXiv:2303.02942`):
  Section 3.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Matrix PaperLib.Matrix

namespace Papers.arxiv_2303_02942

section AbsorbingBlock

/-- Row-stochasticity of the block transition matrix `Matrix.fromBlocks (sideOutQ n pA pB)
(sideOutS n pA pB) 0 1` on `validParamDomain pA pB`. -/
theorem isStochasticMatrix_fromBlocks_sideOut {n : ℕ} {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    IsStochasticMatrix
      (Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
        (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) := by
  refine isStochasticMatrix_fromBlocks_twoBranch (sideOutServeProb n pA pB)
    (sideOutWinTarget n) (sideOutLoseTarget n) ?_ ?_ (sideOutWinTarget_ne_loseTarget n)
  · intro x
    rw [sideOutServeProb_apply]
    rcases x with ⟨s, k⟩
    cases k <;> simp [hp.1, hp.2.2.1]
  · intro x
    rw [sideOutServeProb_apply]
    rcases x with ⟨s, k⟩
    cases k <;> simp [hp.2.1, hp.2.2.2.1]

private def rankA (n : ℕ) (s : GameScore n) : ℕ :=
  if s.ptsA + 1 < n then (n - s.ptsA) + 2
  else if s.ptsA = n - 1 then
    if s.ptsB = n then 2 else if s.ptsB = n - 1 then 1 else 0
  else 0

private lemma rankA_box_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA + 1 < n) (hB : s.ptsB < n) :
    rankA n (GameScore.box (s.ptsA + 1) s.ptsB hA hB) < rankA n s := by
  have h1 : (GameScore.box (s.ptsA + 1) s.ptsB hA hB).ptsA = s.ptsA + 1 := rfl
  have h2 : (GameScore.box (s.ptsA + 1) s.ptsB hA hB).ptsB = s.ptsB := rfl
  dsimp only [rankA]
  rw [h1, h2]
  split_ifs <;> omega

private lemma rankA_advA_lt {n : ℕ} (hn : 1 ≤ n) (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB = n - 1) :
    rankA n (GameScore.advA n) < rankA n s := by
  have h1 : (GameScore.advA n).ptsA = n := rfl
  dsimp only [rankA]
  rw [h1, hA, hB]
  split_ifs <;> omega

private lemma rankA_deuce_lt_advB {n : ℕ} (hn : 1 ≤ n) :
    rankA n (GameScore.box (n - 1) (n - 1)
        (Nat.sub_lt hn Nat.zero_lt_one) (Nat.sub_lt hn Nat.zero_lt_one)) <
      rankA n (GameScore.advB n) := by
  have h1 : (GameScore.box (n - 1) (n - 1)
      (Nat.sub_lt hn Nat.zero_lt_one) (Nat.sub_lt hn Nat.zero_lt_one)).ptsA = n - 1 := rfl
  have h2 : (GameScore.box (n - 1) (n - 1)
      (Nat.sub_lt hn Nat.zero_lt_one) (Nat.sub_lt hn Nat.zero_lt_one)).ptsB = n - 1 := rfl
  have h3 : (GameScore.advB n).ptsA = n - 1 := rfl
  have h4 : (GameScore.advB n).ptsB = n := rfl
  dsimp only [rankA]
  rw [h1, h2, h3, h4]
  split_ifs <;> omega

private lemma sideOutQ_pos_of_win {n : ℕ} {pA pB : ℝ} (hpA : 0 < pA)
    {x y : SideOutState n} (hk : x.2 = .a1 ∨ x.2 = .a2)
    (hwin : sideOutWinTarget n x = Sum.inl y) :
    0 < sideOutQ n pA pB x y := by
  have hprob : sideOutServeProb n pA pB x = pA := by
    rcases hk with h | h <;> simp [h]
  change 0 < if Sum.inl y = sideOutWinTarget n x then sideOutServeProb n pA pB x
    else if Sum.inl y = sideOutLoseTarget n x then 1 - sideOutServeProb n pA pB x else 0
  rw [ite_eq_left_iff.mpr fun hw ↦ absurd hwin.symm hw, hprob]
  exact hpA

private lemma sideOutS_pos_of_win {n : ℕ} {pA pB : ℝ} (hpA : 0 < pA)
    {x : SideOutState n} {a : Outcome} (hk : x.2 = .a1 ∨ x.2 = .a2)
    (hwin : sideOutWinTarget n x = Sum.inr a) :
    0 < sideOutS n pA pB x a := by
  have hprob : sideOutServeProb n pA pB x = pA := by
    rcases hk with h | h <;> simp [h]
  change 0 < if Sum.inr a = sideOutWinTarget n x then sideOutServeProb n pA pB x
    else if Sum.inr a = sideOutLoseTarget n x then 1 - sideOutServeProb n pA pB x else 0
  rw [ite_eq_left_iff.mpr fun hw ↦ absurd hwin.symm hw, hprob]
  exact hpA

private lemma sideOutQ_pos_of_lose {n : ℕ} {pA pB : ℝ} (hpB1 : pB < 1)
    {x y : SideOutState n} (hk : x.2 = .b1 ∨ x.2 = .b2)
    (hlose : sideOutLoseTarget n x = Sum.inl y) :
    0 < sideOutQ n pA pB x y := by
  have hprob : sideOutServeProb n pA pB x = pB := by
    rcases hk with h | h <;> simp [h]
  have hne : Sum.inl y ≠ sideOutWinTarget n x := by
    rw [← hlose]
    exact (sideOutWinTarget_ne_loseTarget n x).symm
  change 0 < if Sum.inl y = sideOutWinTarget n x then sideOutServeProb n pA pB x
    else if Sum.inl y = sideOutLoseTarget n x then 1 - sideOutServeProb n pA pB x else 0
  rw [ite_eq_right_iff.mpr fun hw ↦ absurd hw hne,
    ite_eq_left_iff.mpr fun hl ↦ absurd hlose.symm hl, hprob]
  linarith

private lemma canReach_teamA_of_a {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (hpA : 0 < pA) (s : GameScore n) (k : DoublesServer)
    (hk : k = .a1 ∨ k = .a2) :
    ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
          (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, k)) (Sum.inr .teamA) := by
  have hstoch := isStochasticMatrix_fromBlocks_sideOut (n := n) hp
  obtain ⟨hQ, hS, _⟩ := (Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch
  suffices h : ∀ r : ℕ, ∀ s : GameScore n, rankA n s = r →
      ∃ m : ℕ, 0 < m ∧
        0 < ((Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
            (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
          (Sum.inl (s, k)) (Sum.inr .teamA) from
    h (rankA n s) s rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s hr
    have hwin_eq : sideOutWinTarget n (s, k) = Sum.map (·, k) id (sideOutWinScoreA s) := by
      rcases hk with rfl | rfl <;> rfl
    by_cases hA : s.ptsA + 1 < n
    · obtain ⟨hB, hsA⟩ := sideOutWinScoreA_lt s hA
      let s' := GameScore.box (s.ptsA + 1) s.ptsB hA hB
      have hwin : sideOutWinTarget n (s, k) = Sum.inl (s', k) := by
        rw [hwin_eq, hsA]; rfl
      have hQpos : 0 < sideOutQ n pA pB (s, k) (s', k) :=
        sideOutQ_pos_of_win hpA hk hwin
      have hr' : rankA n s' < r := by
        subst hr; exact rankA_box_lt s hA hB
      obtain ⟨m, _, hm⟩ := ih (rankA n s') hr' s' rfl
      exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
    · by_cases hAe : s.ptsA = n - 1
      · by_cases hB : s.ptsB + 1 < n
        · have hsA := sideOutWinScoreA_pred_lt s hAe hB
          have hwin : sideOutWinTarget n (s, k) = Sum.inr .teamA := by
            rw [hwin_eq, hsA]; rfl
          have hSpos : 0 < sideOutS n pA pB (s, k) .teamA :=
            sideOutS_pos_of_win hpA hk hwin
          exact ⟨1, Nat.one_pos, canReach_one_of_pos_S hSpos⟩
        · by_cases hBe : s.ptsB = n - 1
          · have hsA := sideOutWinScoreA_deuce s hAe hBe
            let s' := GameScore.advA n
            have hwin : sideOutWinTarget n (s, k) = Sum.inl (s', k) := by
              rw [hwin_eq, hsA]; rfl
            have hQpos : 0 < sideOutQ n pA pB (s, k) (s', k) :=
              sideOutQ_pos_of_win hpA hk hwin
            have hr' : rankA n s' < r := by
              subst hr; exact rankA_advA_lt hn s hAe hBe
            obtain ⟨m, _, hm⟩ := ih (rankA n s') hr' s' rfl
            exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
          · have hs_advB : s = GameScore.advB n := by
              rcases s.spec with ⟨_, hB'⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
              · exact absurd hB' (by omega)
              · exact GameScore.ext h1 h2
              · exact absurd h2 hBe
            subst hs_advB
            have hsA := sideOutWinScoreA_advB hn
            let s' := GameScore.box (n - 1) (n - 1)
              (Nat.sub_lt hn Nat.zero_lt_one) (Nat.sub_lt hn Nat.zero_lt_one)
            have hwin : sideOutWinTarget n (GameScore.advB n, k) = Sum.inl (s', k) := by
              rw [hwin_eq, hsA]; rfl
            have hQpos : 0 < sideOutQ n pA pB (GameScore.advB n, k) (s', k) :=
              sideOutQ_pos_of_win hpA hk hwin
            have hr' : rankA n s' < r := by
              subst hr; exact rankA_deuce_lt_advB hn
            obtain ⟨m, _, hm⟩ := ih (rankA n s') hr' s' rfl
            exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
      · have hs_advA : s = GameScore.advA n := by
          rcases s.spec with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd h1 (by omega)
          · exact absurd h1 hAe
          · exact GameScore.ext h1 h2
        have hsA : sideOutWinScoreA s = Sum.inr .teamA := by
          rw [hs_advA]; exact sideOutWinScoreA_advA hn
        have hwin : sideOutWinTarget n (s, k) = Sum.inr .teamA := by
          rw [hwin_eq, hsA]; rfl
        have hSpos : 0 < sideOutS n pA pB (s, k) .teamA :=
          sideOutS_pos_of_win hpA hk hwin
        exact ⟨1, Nat.one_pos, canReach_one_of_pos_S hSpos⟩

private lemma canReach_teamA_of_pos_lt {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (hpA : 0 < pA) (hpB : pB < 1) (x : SideOutState n) :
    ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
          (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl x) (Sum.inr .teamA) := by
  rcases x with ⟨s, k⟩
  have hstoch := isStochasticMatrix_fromBlocks_sideOut (n := n) hp
  obtain ⟨hQ, hS, _⟩ := (Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch
  have hb2 : ∃ m : ℕ, 0 < m ∧
      0 < ((Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
          (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, .b2)) (Sum.inr .teamA) := by
    obtain ⟨m, _, hm⟩ := canReach_teamA_of_a hn hp hpA s .a1 (Or.inl rfl)
    have hQpos : 0 < sideOutQ n pA pB (s, .b2) (s, .a1) :=
      sideOutQ_pos_of_lose hpB (Or.inr rfl) rfl
    exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩
  cases k with
  | a1 => exact canReach_teamA_of_a hn hp hpA s .a1 (Or.inl rfl)
  | a2 => exact canReach_teamA_of_a hn hp hpA s .a2 (Or.inr rfl)
  | b2 => exact hb2
  | b1 =>
    obtain ⟨m, _, hm⟩ := hb2
    have hQpos : 0 < sideOutQ n pA pB (s, .b1) (s, .b2) :=
      sideOutQ_pos_of_lose hpB (Or.inl rfl) rfl
    exact ⟨m + 1, Nat.succ_pos m, canReach_step_of_pos hQ hS hQpos hm⟩

private lemma canReach_swap_teamB {n : ℕ} {pA pB : ℝ} {x : SideOutState n} {m : ℕ}
    (h : 0 < ((Matrix.fromBlocks (sideOutQ n pB pA) (sideOutS n pB pA)
        (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
      (Sum.inl (SideOutState.swap n x)) (Sum.inr .teamA)) :
    0 < ((Matrix.fromBlocks (sideOutQ n pA pB) (sideOutS n pA pB)
        (0 : Matrix Outcome (SideOutState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
      (Sum.inl x) (Sum.inr .teamB) := by
  have hsub := fromBlocks_pow_submatrix (SideOutState.swap n) Outcome.swap
    (sideOutQ n pB pA) (sideOutS n pB pA) m x .teamB
  rw [sideOutQ_submatrix_swap, sideOutS_submatrix_swap] at hsub
  simp only [outcome_swap_teamB] at hsub
  rw [hsub]
  exact h

/-- Absorbing-block condition `Matrix.IsAbsorbingBlock` for side-out scoring to `n ≥ 1` on
`validParamDomain pA pB` (`pA, pB ∈ [0, 1]` with `pA + pB > 0`). -/
theorem isAbsorbingBlock_sideOut {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    Matrix.IsAbsorbingBlock (sideOutQ n pA pB) (sideOutS n pA pB) := by
  refine (Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mpr
    ⟨isStochasticMatrix_fromBlocks_sideOut hp, fun x ↦ ?_⟩
  rcases lt_or_ge 0 pA with hpA | hpA0
  · rcases lt_or_ge pB 1 with hpB1 | hpB1
    · obtain ⟨m, hm0, hm⟩ := canReach_teamA_of_pos_lt hn hp hpA hpB1 x
      exact ⟨m, hm0, .teamA, hm⟩
    · have hpB : 0 < pB := by linarith
      rcases x with ⟨s, k⟩
      cases k with
      | a1 =>
        obtain ⟨m, hm0, hm⟩ := canReach_teamA_of_a hn hp hpA s .a1 (Or.inl rfl)
        exact ⟨m, hm0, .teamA, hm⟩
      | a2 =>
        obtain ⟨m, hm0, hm⟩ := canReach_teamA_of_a hn hp hpA s .a2 (Or.inr rfl)
        exact ⟨m, hm0, .teamA, hm⟩
      | b1 =>
        obtain ⟨m, hm0, hm⟩ := canReach_teamA_of_a hn hp.swap hpB (GameScore.swap n s)
          (DoublesServer.swap .b1) (Or.inl rfl)
        exact ⟨m, hm0, .teamB, canReach_swap_teamB hm⟩
      | b2 =>
        obtain ⟨m, hm0, hm⟩ := canReach_teamA_of_a hn hp.swap hpB (GameScore.swap n s)
          (DoublesServer.swap .b2) (Or.inr rfl)
        exact ⟨m, hm0, .teamB, canReach_swap_teamB hm⟩
  · have hpB : 0 < pB := by linarith [hp.2.2.2.2]
    have hpA1 : pA < 1 := by linarith [hp.1]
    obtain ⟨m, hm0, hm⟩ :=
      canReach_teamA_of_pos_lt hn hp.swap hpB hpA1 (SideOutState.swap n x)
    exact ⟨m, hm0, .teamB, canReach_swap_teamB hm⟩

/-- When `pA = 0` and `pB = 0`, the side-out transition matrix is stochastic but has no positive
absorption edges, so the absorbing-block property fails (`pickleball_math_2.tex`, Section 3). -/
theorem not_isAbsorbingBlock_sideOut_zero_zero (n : ℕ) (hn : 1 ≤ n) :
    ¬ Matrix.IsAbsorbingBlock (sideOutQ n (0 : ℝ) 0) (sideOutS n (0 : ℝ) 0) := by
  have hS0 : sideOutS n (0 : ℝ) 0 = 0 := by
    ext x a
    simp only [sideOutS_apply, Matrix.zero_apply]
    split_ifs with h1 h2
    · rcases x with ⟨s, k⟩; cases k <;> rfl
    · simp at h2
    · rfl
  intro h
  obtain ⟨m, _, a, ha⟩ :=
    ((Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mp h).2 (sideOutInitA hn)
  rw [Matrix.fromBlocks_pow, hS0, Matrix.mul_zero] at ha
  change 0 < (0 : Matrix (SideOutState n) Outcome ℝ) (sideOutInitA hn) a at ha
  simp at ha

end AbsorbingBlock

section AdvantageTheorem

/-- Markov-chain win probability for outcome `a` in conventional side-out scoring to `n ≥ 1`,
starting from transient state `init`, on `validParamDomain pA pB` (totalized to `0` outside). -/
noncomputable def sideOutWinProb {n : ℕ} (hn : 1 ≤ n) (pA pB : ℝ)
    (init : SideOutState n) (a : Outcome) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    (markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))).real
      {ω : ℕ → SideOutState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr a}
  else 0

/-- Evaluation of `sideOutWinProb` on `validParamDomain pA pB`. -/
theorem sideOutWinProb_of_valid {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (init : SideOutState n) (a : Outcome) :
    sideOutWinProb hn pA pB init a =
      (markovChainLaw (Measure.dirac (Sum.inl init))
          (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))).real
        {ω : ℕ → SideOutState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr a} := by
  dsimp only [sideOutWinProb]
  rw [dite_eq_left_of_eq_true (eq_true hp)]

/-- Fundamental-matrix formula `((1 - Q)⁻¹ * S) init a` for `sideOutWinProb`. -/
theorem sideOutWinProb_eq_fund_mul {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (init : SideOutState n) (a : Outcome) :
    sideOutWinProb hn pA pB init a =
      ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) init a := by
  rw [sideOutWinProb_of_valid hn hp]
  exact (methodology_absorption (isAbsorbingBlock_sideOut hn hp) init a).2.1

/-- Probability that Team A wins a side-out game to `n` when Team A serves first from
`(0, 0, 2)`. -/
noncomputable def sideOutWinProbAFirst (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ :=
  sideOutWinProb hn pA pB (sideOutInitA hn) .teamA

/-- Definitional equality for `sideOutWinProbAFirst`. -/
theorem sideOutWinProbAFirst_def (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) :
    sideOutWinProbAFirst n hn pA pB = sideOutWinProb hn pA pB (sideOutInitA hn) .teamA :=
  rfl

/-- Probability that Team A wins a side-out game to `n` when Team B serves first from
`(0, 0, 4)`. -/
noncomputable def sideOutWinProbBFirst (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ :=
  sideOutWinProb hn pA pB (sideOutInitB hn) .teamA

/-- Definitional equality for `sideOutWinProbBFirst`. -/
theorem sideOutWinProbBFirst_def (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) :
    sideOutWinProbBFirst n hn pA pB = sideOutWinProb hn pA pB (sideOutInitB hn) .teamA :=
  rfl

/-- First-serving team's advantage `f_n(pA, pB)` under conventional side-out scoring to `n`. -/
noncomputable def sideOutAdvantage (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ :=
  sideOutWinProbAFirst n hn pA pB - sideOutWinProbBFirst n hn pA pB

/-- Definitional equality for `sideOutAdvantage`. -/
theorem sideOutAdvantage_def (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) :
    sideOutAdvantage n hn pA pB =
      sideOutWinProbAFirst n hn pA pB - sideOutWinProbBFirst n hn pA pB :=
  rfl

/-- Team-swap equivariance for side-out Markov-chain win probabilities. -/
theorem sideOutWinProb_swap {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (x : SideOutState n) (a : Outcome) :
    sideOutWinProb hn pB pA x a =
      sideOutWinProb hn pA pB (SideOutState.swap n x) (Outcome.swap a) := by
  rw [sideOutWinProb_eq_fund_mul hn hp.swap x a,
    sideOutWinProb_eq_fund_mul hn hp (SideOutState.swap n x) (Outcome.swap a)]
  have hQ := (isAbsorbingBlock_sideOut hn hp).isUnit_one_sub
  have heq :=
    Matrix.inv_one_sub_mul_equiv (SideOutState.swap n) Outcome.swap (S := sideOutS n pA pB) hQ
  rw [sideOutQ_submatrix_swap, sideOutS_submatrix_swap] at heq
  exact congrArg (fun M : Matrix (SideOutState n) Outcome ℝ ↦ M x a) heq

/-- The two absorption probabilities from any transient state sum to `1`. -/
theorem sideOutWinProb_add_compl {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) (x : SideOutState n) :
    sideOutWinProb hn pA pB x .teamA + sideOutWinProb hn pA pB x .teamB = 1 := by
  rw [sideOutWinProb_eq_fund_mul hn hp x .teamA, sideOutWinProb_eq_fund_mul hn hp x .teamB]
  have hsum :
      ∑ a : Outcome, ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) x a = 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (isAbsorbingBlock_sideOut hn hp).inv_one_sub_mul_mulVec_one x
  have hsplit : ∑ a : Outcome, ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) x a =
      ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) x .teamA +
        ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) x .teamB := by
    rw [Fintype.sum_equiv outcomeEquivBool _ (fun b ↦
      ((1 - sideOutQ n pA pB)⁻¹ * sideOutS n pA pB) x (outcomeEquivBool.symm b))
      (fun a ↦ by simp), Fintype.sum_bool, add_comm]
    rfl
  rw [← hsplit]
  exact hsum

/-- Rationality of `sideOutWinProb` on `validParamDomain` via Cramer's rule and `sideOutQPoly`/
`sideOutSPoly`. -/
theorem isRationalOnValidDomain_sideOutWinProb {n : ℕ} (hn : 1 ≤ n)
    (init : SideOutState n) (a : Outcome) :
    IsRationalOnValidDomain (fun pA pB ↦ sideOutWinProb hn pA pB init a) := by
  refine ⟨((1 - sideOutQPoly n).adjugate * sideOutSPoly n) init a,
    (1 - sideOutQPoly n).det, fun pA pB hp ↦ ?_⟩
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval ![pA, pB]
  have hblock : Matrix.IsAbsorbingBlock ((sideOutQPoly n).map φ) ((sideOutSPoly n).map φ) := by
    rw [sideOutQPoly_map, sideOutSPoly_map]
    exact isAbsorbingBlock_sideOut hn hp
  obtain ⟨hdet, hdiv⟩ :=
    Matrix.inv_one_sub_mul_eq_adjugate_div_det φ (sideOutQPoly n) (sideOutSPoly n) hblock init a
  rw [sideOutQPoly_map, sideOutSPoly_map] at hdiv
  exact ⟨hdet, (sideOutWinProb_eq_fund_mul hn hp init a).trans hdiv⟩

/-- Symmetry of `sideOutAdvantage` on `validParamDomain`. -/
theorem sideOutAdvantage_symm {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    sideOutAdvantage n hn pA pB = sideOutAdvantage n hn pB pA := by
  have hA : sideOutWinProb hn pA pB (sideOutInitA hn) .teamA =
      1 - sideOutWinProb hn pB pA (sideOutInitB hn) .teamA := by
    have h1 := sideOutWinProb_add_compl hn hp (sideOutInitA hn)
    have h2 := sideOutWinProb_swap hn hp (sideOutInitB hn) .teamA
    simp only [sideOutState_swap_initB, outcome_swap_teamA] at h2
    linarith
  have hB : sideOutWinProb hn pA pB (sideOutInitB hn) .teamA =
      1 - sideOutWinProb hn pB pA (sideOutInitA hn) .teamA := by
    have h1 := sideOutWinProb_add_compl hn hp (sideOutInitB hn)
    have h2 := sideOutWinProb_swap hn hp (sideOutInitA hn) .teamA
    simp only [sideOutState_swap_initA, outcome_swap_teamA] at h2
    linarith
  simp only [sideOutAdvantage_def, sideOutWinProbAFirst_def, sideOutWinProbBFirst_def, hA, hB]
  ring

/-- `sideOutAdvantage n hn` is a symmetric rational function on `[0, 1]^2 \ {(0, 0)}`. -/
theorem isSymmetricRationalOn_sideOutAdvantage (n : ℕ) (hn : 1 ≤ n) :
    IsSymmetricRationalOn (sideOutAdvantage n hn) :=
  ⟨(isRationalOnValidDomain_sideOutWinProb hn (sideOutInitA hn) .teamA).sub
      (isRationalOnValidDomain_sideOutWinProb hn (sideOutInitB hn) .teamA),
    fun _ _ hp ↦ sideOutAdvantage_symm hn hp⟩

/-- Equal-skill specialization (`pA = pB = x ∈ (0, 1]`): the first-serving team's win probability
is identical regardless of whether Team A or Team B serves first, and `f_n(x, x) = 2 * P_1 - 1`. -/
theorem sideOutAdvantage_diag_eq (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    sideOutWinProb hn x x (sideOutInitA hn) .teamA =
        sideOutWinProb hn x x (sideOutInitB hn) .teamB ∧
      sideOutAdvantage n hn x x = 2 * sideOutWinProb hn x x (sideOutInitA hn) .teamA - 1 := by
  have hp : validParamDomain x x := validParamDomain_diag hx0 hx1
  have hfirst :
      sideOutWinProb hn x x (sideOutInitA hn) .teamA =
        sideOutWinProb hn x x (sideOutInitB hn) .teamB := by
    have h := sideOutWinProb_swap hn hp (sideOutInitA hn) .teamA
    simpa [sideOutState_swap_initA, outcome_swap_teamA] using h
  have hB :
      sideOutWinProb hn x x (sideOutInitB hn) .teamA =
        1 - sideOutWinProb hn x x (sideOutInitA hn) .teamA := by
    have h1 := sideOutWinProb_add_compl hn hp (sideOutInitB hn)
    linarith
  refine ⟨hfirst, ?_⟩
  simp only [sideOutAdvantage_def, sideOutWinProbAFirst_def, sideOutWinProbBFirst_def, hB]
  ring

/-- First-serving team's advantage under conventional side-out scoring to `n ≥ 1` points:
`sideOutAdvantage n hn` is a symmetric rational function on `[0, 1] × [0, 1] \ {(0, 0)}`, and when
`pA = pB = x ∈ (0, 1]` it satisfies `sideOutAdvantage n hn x x = 2 * P(first-serving team wins)
- 1`. -/
theorem thm_windiff_so (n : ℕ) (hn : 1 ≤ n) :
    IsSymmetricRationalOn (sideOutAdvantage n hn) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        sideOutWinProb hn x x (sideOutInitA hn) .teamA =
          sideOutWinProb hn x x (sideOutInitB hn) .teamB ∧
        sideOutAdvantage n hn x x = 2 * sideOutWinProb hn x x (sideOutInitA hn) .teamA - 1 :=
  ⟨isSymmetricRationalOn_sideOutAdvantage n hn, fun _ hx0 hx1 ↦
    sideOutAdvantage_diag_eq n hn hx0 hx1⟩

end AdvantageTheorem

section Benchmarks

/-- Benchmark transient state count for conventional side-out scoring to `11` (`492` transient
states, matching `494` total states with the two absorbing outcomes). -/
theorem card_sideOutState_eleven : Fintype.card (SideOutState 11) = 492 := by
  rw [card_sideOutState (by decide)]
  norm_num

/-- Benchmark transient state count for conventional side-out scoring to `15` (`908` transient
states, matching `910` total states with the two absorbing outcomes). -/
theorem card_sideOutState_fifteen : Fintype.card (SideOutState 15) = 908 := by
  rw [card_sideOutState (by decide)]
  norm_num

/-- Sanity check at `n = 1` and `pA = pB = 1`: Team A always wins when serving first, so the
first-serving team's advantage equals `1`. -/
theorem sideOutAdvantage_one_one_one : sideOutAdvantage 1 (le_refl 1) 1 1 = 1 := by
  have hp : validParamDomain 1 1 := validParamDomain_diag zero_lt_one le_rfl
  have h := isAbsorbingBlock_sideOut (n := 1) (le_refl 1) hp
  let Q : Matrix (SideOutState 1) (SideOutState 1) ℝ := sideOutQ 1 1 1
  let S : Matrix (SideOutState 1) Outcome ℝ := sideOutS 1 1 1
  have hmul : (1 - Q) * ((1 - Q)⁻¹ * S) = S := by
    rw [← Matrix.mul_assoc, h.one_sub_mul_inv, Matrix.one_mul]
  let x0 : SideOutState 1 := sideOutInitA (le_refl 1)
  let x1 : SideOutState 1 := (GameScore.advA 1, .a2)
  let P : Matrix (SideOutState 1) Outcome ℝ := (1 - Q)⁻¹ * S
  have hx0_win : sideOutWinTarget 1 x0 = Sum.inl x1 := by
    change Sum.map (·, .a2) id (sideOutWinScoreA (GameScore.zero (le_refl 1))) = Sum.inl x1
    have hs : sideOutWinScoreA (GameScore.zero (le_refl 1)) = Sum.inl (GameScore.advA 1) :=
      sideOutWinScoreA_deuce (GameScore.zero (le_refl 1)) rfl rfl
    rw [hs]
    rfl
  have hx1_win : sideOutWinTarget 1 x1 = Sum.inr .teamA := by
    change Sum.map (·, .a2) id (sideOutWinScoreA (GameScore.advA 1)) = Sum.inr .teamA
    rw [sideOutWinScoreA_advA (le_refl 1)]
    rfl
  have hQ0 (y : SideOutState 1) : Q x0 y = if y = x1 then 1 else 0 := by
    change sideOutQ 1 (1 : ℝ) 1 x0 y = if y = x1 then 1 else 0
    rw [sideOutQ_apply, hx0_win]
    have hprob : sideOutServeProb 1 (1 : ℝ) 1 x0 = 1 := rfl
    rw [hprob, sub_self]
    by_cases hy : y = x1
    · subst hy; simp
    · have hne1 : Sum.inl y ≠ (Sum.inl x1 : SideOutState 1 ⊕ Outcome) := by
        intro heq; exact hy (Sum.inl.inj heq)
      simp only [hne1, hy, ite_false]
      split_ifs <;> rfl
  have hS0 : S x0 .teamA = 0 := by
    change sideOutS 1 (1 : ℝ) 1 x0 .teamA = 0
    rw [sideOutS_apply, hx0_win]
    simp
  have hQ1 (y : SideOutState 1) : Q x1 y = 0 := by
    change sideOutQ 1 (1 : ℝ) 1 x1 y = 0
    rw [sideOutQ_apply, hx1_win]
    have hprob : sideOutServeProb 1 (1 : ℝ) 1 x1 = 1 := rfl
    rw [hprob, sub_self]
    simp only [Sum.inl_ne_inr, ite_false]
    split_ifs <;> rfl
  have hS1 : S x1 .teamA = 1 := by
    change sideOutS 1 (1 : ℝ) 1 x1 .teamA = 1
    rw [sideOutS_apply, hx1_win]
    have hprob : sideOutServeProb 1 (1 : ℝ) 1 x1 = 1 := rfl
    rw [hprob]
    simp
  have row0 := congrArg (fun M : Matrix (SideOutState 1) Outcome ℝ ↦ M x0 .teamA) hmul
  have row1 := congrArg (fun M : Matrix (SideOutState 1) Outcome ℝ ↦ M x1 .teamA) hmul
  have hP1 : P x1 .teamA = 1 := by
    rw [Matrix.mul_apply, hS1] at row1
    change ∑ y : SideOutState 1, (1 - Q) x1 y * P y .teamA = 1 at row1
    have hsum1 : ∑ y : SideOutState 1, (1 - Q) x1 y * P y .teamA = P x1 .teamA := by
      rw [Fintype.sum_eq_single x1 fun y hy ↦ by
        simp [Matrix.sub_apply, hy.symm, hQ1 y]]
      simp [Matrix.sub_apply, hQ1 x1]
    linarith
  have hP0 : P x0 .teamA = 1 := by
    rw [Matrix.mul_apply, hS0] at row0
    change ∑ y : SideOutState 1, (1 - Q) x0 y * P y .teamA = 0 at row0
    have hne : x0 ≠ x1 := by
      intro heq
      have hp0 := congrArg (fun x : SideOutState 1 ↦ GameScore.ptsA x.1) heq
      change 0 = 1 at hp0
      omega
    have hsum0 : ∑ y : SideOutState 1, (1 - Q) x0 y * P y .teamA =
        P x0 .teamA - P x1 .teamA := by
      have hterm (y : SideOutState 1) :
          (1 - Q) x0 y * P y .teamA =
            (if y = x0 then P x0 .teamA else 0) - (if y = x1 then P x1 .teamA else 0) := by
        by_cases hy0 : y = x0 <;> by_cases hy1 : y = x1
        · subst hy0; exact absurd hy1 hne
        · subst hy0; simp [Matrix.sub_apply, hQ0 x0, hy1]
        · subst hy1; simp [Matrix.sub_apply, hQ0 x1, hy0, hne]
        · simp [Matrix.sub_apply, hQ0 y, hy0, hy1, Ne.symm hy0]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    linarith
  have hwin0 : sideOutWinProb (le_refl 1) 1 1 (sideOutInitA (le_refl 1)) .teamA = 1 := by
    rw [sideOutWinProb_eq_fund_mul (le_refl 1) hp]
    exact hP0
  have hdiag := (sideOutAdvantage_diag_eq 1 (le_refl 1) zero_lt_one le_rfl).2
  rw [hwin0] at hdiag
  linarith

end Benchmarks

end Papers.arxiv_2303_02942
