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

public import Papers.arxiv_2303_02942.ModifiedRallyModel

/-!
# Modified Rally Scoring (`arXiv:2303.02942`, Section 4)

Formalization of Section 4 ("Modified rally scoring") of DeFord and Ethier, *"Does the
first-serving team have a structural advantage in pickleball?"* (`arXiv:2303.02942`), building on
the transient state space and transition block matrices in `ModifiedRallyModel`:

1. **Absorbing Markov chain (`isAbsorbingBlock_mr`, `not_isAbsorbingBlock_mr_zero_zero`)**:
   finite-step absorption reachability on `[0, 1]^2 \ {(0, 0)}` (and failure of absorption at
   `(0, 0)`).
2. **Win probabilities and first-server advantage (`mrWinProb`, `mrWinProbFromA`,
   `mrWinProbFromB`, `mrFirstServeWinProb`, `mrAdvantage`, `thm_windiff_mr`)**: Markov-chain
   eventual absorption probabilities via `markovChainLaw`, fundamental-matrix characterization,
   and proof that `mrAdvantage n hn` is a symmetric rational function on `[0, 1]^2 \ {(0, 0)}`
   satisfying `mrAdvantage n hn x x = 2 * mrFirstServeWinProb n hn x - 1` on `(0, 1]`.

## Main declarations

* `Papers.arxiv_2303_02942.isAbsorbingBlock_mr`,
  `Papers.arxiv_2303_02942.not_isAbsorbingBlock_mr_zero_zero`.
* `Papers.arxiv_2303_02942.mrWinProb`, `Papers.arxiv_2303_02942.mrWinProbFromA`,
  `Papers.arxiv_2303_02942.mrWinProbFromB`, `Papers.arxiv_2303_02942.mrFirstServeWinProb`,
  `Papers.arxiv_2303_02942.mrAdvantage`, `Papers.arxiv_2303_02942.thm_windiff_mr`.

## Source correspondence

* `pickleball_math_2.tex` (`arXiv:2303.02942`):
  Section 4, absorbing-block verification and proof.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Matrix PaperLib.Matrix

namespace Papers.arxiv_2303_02942

section AbsorbingBlockProof

private lemma mrQ_win_pos_a {n : ℕ} {pA pB : ℝ} (hpA : 0 < pA)
    {s t : GameScore n} (hwin : mrWinTarget n (s, .a) = Sum.inl (t, .a)) :
    0 < mrQ n pA pB (s, .a) (t, .a) := by
  rw [mrQ_of_winTarget pA pB hwin]
  exact hpA

private lemma mrS_win_pos_a {n : ℕ} {pA pB : ℝ} (hpA : 0 < pA)
    {s : GameScore n} {a : Outcome} (hwin : mrWinTarget n (s, .a) = Sum.inr a) :
    0 < mrS n pA pB (s, .a) a := by
  rw [mrS_of_winTarget pA pB hwin]
  exact hpA

private lemma canReach_teamA_of_pos_pA {n : ℕ} (hn : 3 ≤ n)
    {pA pB : ℝ} (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hpA : 0 < pA) (s : GameScore n) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, .a)) (Sum.inr a) := by
  have hstoch := isStochasticMatrix_fromBlocks_mr n hpA0 hpA1 hpB0 hpB1
  have hQ : ∀ u v, 0 ≤ mrQ n pA pB u v :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).1
  have hS : ∀ u a, 0 ≤ mrS n pA pB u a :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).2.1
  have hadvA :
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ 1)
        (Sum.inl (GameScore.advA n, .a)) (Sum.inr .teamA) :=
    canReach_one_of_pos_S (mrS_win_pos_a hpA mrWinTarget_advA_a)
  have hdeuce :
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ 2)
        (Sum.inl (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .a)) (Sum.inr .teamA) :=
    canReach_step_of_pos hQ hS (mrQ_win_pos_a hpA (mrWinTarget_deuce_a hn)) hadvA
  have hreach_ge : ∀ d : ℕ, ∀ t : GameScore n, (n - 1) - t.ptsA = d →
      ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
        0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
            (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
          (Sum.inl (t, .a)) (Sum.inr a) := by
    intro d
    induction d with
    | zero =>
      intro t htd
      rcases t.spec with ⟨htA, htB⟩ | ⟨htA, htB⟩ | ⟨htA, htB⟩
      · have hAeq : t.ptsA = n - 1 := by omega
        by_cases hBeq : t.ptsB = n - 1
        · have hteq : t = GameScore.box (n - 1) (n - 1) (by omega) (by omega) := by
            apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box] <;> omega
          rw [hteq]
          exact ⟨2, by omega, .teamA, hdeuce⟩
        · have hBj : t.ptsB ≤ n - 2 := by omega
          have hteq : t = GameScore.box (n - 1) t.ptsB (by omega) htB := by
            apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
          rw [hteq]
          exact ⟨1, Nat.zero_lt_one, .teamA,
            canReach_one_of_pos_S (mrS_win_pos_a hpA (mrWinTarget_sub_one_left_a hn hBj))⟩
      · have hteq : t = GameScore.advB n := by
          apply GameScore.ext <;> simp only [GameScore.ptsA_advB, GameScore.ptsB_advB] <;> omega
        rw [hteq]
        exact ⟨3, by omega, .teamA,
          canReach_step_of_pos hQ hS (mrQ_win_pos_a hpA (mrWinTarget_advB_a hn)) hdeuce⟩
      · have hteq : t = GameScore.advA n := by
          apply GameScore.ext <;> simp only [GameScore.ptsA_advA, GameScore.ptsB_advA] <;> omega
        rw [hteq]
        exact ⟨1, Nat.zero_lt_one, .teamA, hadvA⟩
    | succ k ih =>
      intro t htd
      rcases t.spec with ⟨htA, htB⟩ | ⟨htA, htB⟩ | ⟨htA, htB⟩
      · have htA1 : t.ptsA < n - 1 := by omega
        let t' : GameScore n := GameScore.box (t.ptsA + 1) t.ptsB (by omega) htB
        have ht'_diff : (n - 1) - t'.ptsA = k := by
          dsimp only [t']
          rw [GameScore.ptsA_box]
          omega
        obtain ⟨m, _, a, hreach⟩ := ih t' ht'_diff
        have hwin : mrWinTarget n (t, .a) = Sum.inl (t', .a) := by
          by_cases hB1 : t.ptsB = n - 1
          · have h1 := mrWinTarget_sub_one_right_a hn (i := t.ptsA) (by omega)
            have hbox1 : GameScore.box t.ptsA (n - 1) (by omega) (by omega) = t := by
              apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
            have hbox2 : GameScore.box (t.ptsA + 1) (n - 1) (by omega) (by omega) = t' := by
              apply GameScore.ext <;> simp only [t', GameScore.ptsA_box, GameScore.ptsB_box]; omega
            rwa [hbox1, hbox2] at h1
          · have h1 := mrWinTarget_box_a hn (i := t.ptsA) (j := t.ptsB) (by omega) (by omega)
            have hbox1 : GameScore.box t.ptsA t.ptsB (by omega) (by omega) = t := by
              apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]
            rwa [hbox1] at h1
        exact ⟨m + 1, Nat.succ_pos m, a,
          canReach_step_of_pos hQ hS (mrQ_win_pos_a hpA hwin) hreach⟩
      · omega
      · omega
  exact hreach_ge ((n - 1) - s.ptsA) s rfl

private lemma canReach_teamB_of_pos_pB {n : ℕ} (hn : 3 ≤ n)
    {pA pB : ℝ} (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hpB : 0 < pB) (s : GameScore n) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, .b)) (Sum.inr a) := by
  obtain ⟨m, hm, a, hreach⟩ :=
    canReach_teamA_of_pos_pA hn hpB0 hpB1 hpA0 hpA1 hpB (GameScore.swap n s)
  refine ⟨m, hm, Outcome.swap a, ?_⟩
  have h1 := fromBlocks_pow_submatrix (ModifiedRallyState.swap n) Outcome.swap
    (mrQ n pB pA) (mrS n pB pA) m (s, .b) (Outcome.swap a)
  rw [mrQ_submatrix_swap (by omega), mrS_submatrix_swap (by omega)] at h1
  have hsw : ModifiedRallyState.swap n (s, .b) = (GameScore.swap n s, .a) := by
    apply ModifiedRallyState.ext <;> rfl
  rw [h1, hsw, outcome_swap_swap]
  exact hreach

private lemma canReach_of_lose_to_a {n : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB < 1)
    (s : GameScore n)
    (hreach : ∀ t : GameScore n, ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (t, .a)) (Sum.inr a)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, .b)) (Sum.inr a) := by
  have hstoch := isStochasticMatrix_fromBlocks_mr n hpA0 hpA1 hpB0 hpB1.le
  have hQ : ∀ u v, 0 ≤ mrQ n pA pB u v :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).1
  have hS : ∀ u a, 0 ≤ mrS n pA pB u a :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).2.1
  obtain ⟨y, hy, hysnd⟩ := mrLoseTarget_inl (n := n) (s, .b)
  have hy_eq : y = (y.1, .a) := ModifiedRallyState.ext rfl hysnd
  rw [hy_eq] at hy
  have hQpos : 0 < mrQ n pA pB (s, .b) (y.1, .a) := by
    rw [mrQ_of_loseTarget pA pB hy]
    change 0 < 1 - pB
    linarith
  obtain ⟨m, _, a, ha⟩ := hreach y.1
  exact ⟨m + 1, Nat.succ_pos m, a, canReach_step_of_pos hQ hS hQpos ha⟩

private lemma canReach_of_lose_to_b {n : ℕ} {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA < 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (s : GameScore n)
    (hreach : ∀ t : GameScore n, ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (t, .b)) (Sum.inr a)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Outcome,
      0 < ((Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
          (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) ^ m)
        (Sum.inl (s, .a)) (Sum.inr a) := by
  have hstoch := isStochasticMatrix_fromBlocks_mr n hpA0 hpA1.le hpB0 hpB1
  have hQ : ∀ u v, 0 ≤ mrQ n pA pB u v :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).1
  have hS : ∀ u a, 0 ≤ mrS n pA pB u a :=
    ((Matrix.isStochasticMatrix_fromBlocks_iff _ _).mp hstoch).2.1
  obtain ⟨y, hy, hysnd⟩ := mrLoseTarget_inl (n := n) (s, .a)
  have hy_eq : y = (y.1, .b) := ModifiedRallyState.ext rfl hysnd
  rw [hy_eq] at hy
  have hQpos : 0 < mrQ n pA pB (s, .a) (y.1, .b) := by
    rw [mrQ_of_loseTarget pA pB hy]
    change 0 < 1 - pA
    linarith
  obtain ⟨m, _, a, ha⟩ := hreach y.1
  exact ⟨m + 1, Nat.succ_pos m, a, canReach_step_of_pos hQ hS hQpos ha⟩

/-- The modified rally scoring transition blocks `(mrQ n pA pB, mrS n pA pB)` form an absorbing
Markov chain on the entire domain `(pA, pB) ∈ [0, 1]^2 \ {(0, 0)}` for every `3 ≤ n`. -/
theorem isAbsorbingBlock_mr {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ} (hp : validParamDomain pA pB) :
    Matrix.IsAbsorbingBlock (mrQ n pA pB) (mrS n pA pB) := by
  rcases hp with ⟨hpA0, hpA1, hpB0, hpB1, hpSum⟩
  refine (Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mpr
    ⟨isStochasticMatrix_fromBlocks_mr n hpA0 hpA1 hpB0 hpB1, fun x ↦ ?_⟩
  rcases x with ⟨s, k⟩
  have hpos : 0 < pA ∨ 0 < pB := by
    by_contra hnone
    push Not at hnone
    linarith
  rcases hpos with hpA | hpB
  · cases k
    · exact canReach_teamA_of_pos_pA hn hpA0 hpA1 hpB0 hpB1 hpA s
    · rcases eq_or_lt_of_le hpB1 with rfl | hpB_lt
      · exact canReach_teamB_of_pos_pB hn hpA0 hpA1 hpB0 hpB1 zero_lt_one s
      · exact canReach_of_lose_to_a hpA0 hpA1 hpB0 hpB_lt s
          (canReach_teamA_of_pos_pA hn hpA0 hpA1 hpB0 hpB1 hpA)
  · cases k
    · rcases eq_or_lt_of_le hpA1 with rfl | hpA_lt
      · exact canReach_teamA_of_pos_pA hn hpA0 hpA1 hpB0 hpB1 zero_lt_one s
      · exact canReach_of_lose_to_b hpA0 hpA_lt hpB0 hpB1 s
          (canReach_teamB_of_pos_pB hn hpA0 hpA1 hpB0 hpB1 hpB)
    · exact canReach_teamB_of_pos_pB hn hpA0 hpA1 hpB0 hpB1 hpB s

/-- When `pA = 0` and `pB = 0`, the modified rally transition matrix is stochastic but has no
positive absorption edges, so the absorbing-block property fails. -/
theorem not_isAbsorbingBlock_mr_zero_zero (n : ℕ) (hn : 1 ≤ n) :
    ¬ Matrix.IsAbsorbingBlock (mrQ n 0 0) (mrS n 0 0) := by
  have hS0 : mrS n (0 : ℝ) 0 = 0 := by
    ext x a
    simp only [mrS_apply, Matrix.zero_apply]
    split_ifs with h1 h2
    · rcases x with ⟨s, k⟩; cases k <;> rfl
    · obtain ⟨y, hy, _⟩ := mrLoseTarget_inl (n := n) x
      rw [hy] at h2
      cases h2
    · rfl
  intro h
  obtain ⟨m, _, a, ha⟩ := ((Matrix.isAbsorbingBlock_iff_exists_pos_pow _ _).mp h).2 (mrInitA hn)
  rw [Matrix.fromBlocks_pow, hS0, Matrix.mul_zero] at ha
  change 0 < (0 : Matrix (ModifiedRallyState n) Outcome ℝ) (mrInitA hn) a at ha
  simp at ha

end AbsorbingBlockProof

section MainTheorem

/-- Eventual probability that the modified rally scoring Markov chain started from transient
state `init` is absorbed into outcome `a`, defined on `validParamDomain` and `0` outside. -/
noncomputable def mrWinProb (n : ℕ) (hn : 3 ≤ n) (init : ModifiedRallyState n)
    (a : Outcome) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    (markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))).real
      {ω : ℕ → ModifiedRallyState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr a}
  else 0

/-- Eventual probability that Team A wins when Team A serves first at `(0, 0, 1)`. -/
noncomputable def mrWinProbFromA (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  mrWinProb n hn (mrInitA (by omega)) .teamA pA pB

/-- Eventual probability that Team A wins when Team B serves first at `(0, 0, 2)`. -/
noncomputable def mrWinProbFromB (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  mrWinProb n hn (mrInitB (by omega)) .teamA pA pB

/-- First-serving team's win probability in an evenly matched game (`pA = pB = x`). -/
noncomputable def mrFirstServeWinProb (n : ℕ) (hn : 3 ≤ n) (x : ℝ) : ℝ :=
  mrWinProbFromA n hn x x

/-- First-serving team's advantage `f_n^*(pA, pB)` under modified rally scoring to `n` points. -/
noncomputable def mrAdvantage (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  mrWinProbFromA n hn pA pB - mrWinProbFromB n hn pA pB

/-- Characterization of `mrWinProb` in terms of the fundamental matrix `(1 - mrQ)⁻¹ * mrS`. -/
theorem mrWinProb_eq_inv_one_sub_mul {n : ℕ} (hn : 3 ≤ n) (init : ModifiedRallyState n)
    (a : Outcome) {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrWinProb n hn init a pA pB = ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init a := by
  classical
  dsimp only [mrWinProb]
  split_ifs
  exact Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real
    (isAbsorbingBlock_mr hn hp) init a

/-- Characterization of `mrAdvantage` in terms of `(1 - mrQ)⁻¹ * mrS`. -/
theorem mrAdvantage_eq_inv_one_sub_mul {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrAdvantage n hn pA pB =
      ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) (mrInitA (by omega)) .teamA -
        ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) (mrInitB (by omega)) .teamA := by
  rw [mrAdvantage, mrWinProbFromA, mrWinProbFromB,
    mrWinProb_eq_inv_one_sub_mul hn _ _ hp, mrWinProb_eq_inv_one_sub_mul hn _ _ hp]

/-- Rationality of `mrWinProb n hn init a` on `validParamDomain`. -/
theorem isRationalOnValidDomain_mrWinProb {n : ℕ} (hn : 3 ≤ n)
    (init : ModifiedRallyState n) (a : Outcome) :
    IsRationalOnValidDomain (mrWinProb n hn init a) := by
  refine ⟨((1 - mrQPoly n).adjugate * mrSPoly n) init a, (1 - mrQPoly n).det,
    fun pA pB hp ↦ ?_⟩
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB]
  have hblock : Matrix.IsAbsorbingBlock ((mrQPoly n).map φ) ((mrSPoly n).map φ) := by
    rw [mrQPoly_map_eval, mrSPoly_map_eval]
    exact isAbsorbingBlock_mr hn hp
  have hcramer := Matrix.inv_one_sub_mul_eq_adjugate_div_det φ (mrQPoly n) (mrSPoly n)
    hblock init a
  rw [mrQPoly_map_eval, mrSPoly_map_eval] at hcramer
  have hφ : ∀ p : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval ![pA, pB] p = φ p := fun _ ↦ rfl
  simp only [hφ]
  refine ⟨hcramer.1, ?_⟩
  rw [mrWinProb_eq_inv_one_sub_mul hn init a hp]
  exact hcramer.2

/-- Complementarity between Team A and Team B absorption probabilities from any transient state. -/
theorem mrWinProb_teamA_add_teamB {n : ℕ} (hn : 3 ≤ n) (init : ModifiedRallyState n)
    {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrWinProb n hn init .teamA pA pB + mrWinProb n hn init .teamB pA pB = 1 := by
  rw [mrWinProb_eq_inv_one_sub_mul hn init .teamA hp,
    mrWinProb_eq_inv_one_sub_mul hn init .teamB hp]
  have hsum :
      ∑ a : Outcome, ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init a = 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (isAbsorbingBlock_mr hn hp).inv_one_sub_mul_mulVec_one init
  have hsum2 : ∑ a : Outcome, ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init a =
      ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init .teamA +
        ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init .teamB := by
    rw [Fintype.sum_equiv outcomeEquivBool _
      (fun b ↦ ((1 - mrQ n pA pB)⁻¹ * mrS n pA pB) init (outcomeEquivBool.symm b))
      (fun a ↦ by cases a <;> rfl), Fintype.sum_bool, add_comm]
    rfl
  linarith

/-- Team-swap identity for `mrWinProb` under swapping `(pA, pB)` and `(init, a)`. -/
theorem mrWinProb_swap {n : ℕ} (hn : 3 ≤ n) (init : ModifiedRallyState n) (a : Outcome)
    {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrWinProb n hn (ModifiedRallyState.swap n init) (Outcome.swap a) pA pB =
      mrWinProb n hn init a pB pA := by
  rw [mrWinProb_eq_inv_one_sub_mul hn _ _ hp, mrWinProb_eq_inv_one_sub_mul hn _ _ hp.swap]
  have heq := Matrix.inv_one_sub_mul_equiv (ModifiedRallyState.swap n) Outcome.swap
    (S := mrS n pA pB) (isAbsorbingBlock_mr hn hp).isUnit_one_sub
  rw [mrQ_submatrix_swap (by omega), mrS_submatrix_swap (by omega)] at heq
  have hentry := congrArg (fun M ↦ M init a) heq
  simpa [Matrix.submatrix_apply] using hentry.symm

/-- Symmetry of `mrAdvantage n hn` on `validParamDomain`. -/
theorem mrAdvantage_symm {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrAdvantage n hn pA pB = mrAdvantage n hn pB pA := by
  have hA : mrWinProbFromA n hn pB pA = 1 - mrWinProb n hn (mrInitB (by omega)) .teamA pA pB := by
    have hsw := mrWinProb_swap hn (mrInitB (by omega)) .teamB hp.swap
    simp only [modifiedRallyState_swap_mrInitB, outcome_swap_teamB] at hsw
    have hsum := mrWinProb_teamA_add_teamB hn (mrInitB (by omega)) hp
    rw [mrWinProbFromA, hsw]
    linarith
  have hB : mrWinProbFromB n hn pB pA = 1 - mrWinProb n hn (mrInitA (by omega)) .teamA pA pB := by
    have hsw := mrWinProb_swap hn (mrInitA (by omega)) .teamB hp.swap
    simp only [modifiedRallyState_swap_mrInitA, outcome_swap_teamB] at hsw
    have hsum := mrWinProb_teamA_add_teamB hn (mrInitA (by omega)) hp
    rw [mrWinProbFromB, hsw]
    linarith
  dsimp only [mrAdvantage]
  rw [hA, hB]
  dsimp only [mrWinProbFromA, mrWinProbFromB]
  ring

/-- In an evenly matched game (`pA = pB = x ∈ (0, 1]`), Team B winning when Team B serves first has
the same probability as Team A winning when Team A serves first. -/
theorem mrWinProb_diag_symm {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    mrWinProb n hn (mrInitB (by omega)) .teamB x x = mrFirstServeWinProb n hn x := by
  have hp := validParamDomain_diag hx0 hx1
  have hsw := mrWinProb_swap hn (mrInitB (by omega)) .teamB hp
  simpa [mrFirstServeWinProb, mrWinProbFromA] using hsw.symm

/-- **Theorem** for modified rally scoring to `n ≥ 3` points:
1. `mrAdvantage n hn` is a symmetric rational function on `[0, 1]^2 \ {(0, 0)}`.
2. When `pA = pB = x ∈ (0, 1]`, `mrAdvantage n hn x x = 2 * mrFirstServeWinProb n hn x - 1`. -/
theorem thm_windiff_mr {n : ℕ} (hn : 3 ≤ n) :
    IsSymmetricRationalOn (mrAdvantage n hn) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        mrAdvantage n hn x x = 2 * mrFirstServeWinProb n hn x - 1 := by
  refine ⟨⟨?_, fun pA pB hp ↦ mrAdvantage_symm hn hp⟩, fun x hx0 hx1 ↦ ?_⟩
  · exact (isRationalOnValidDomain_mrWinProb hn (mrInitA (by omega)) .teamA).sub
      (isRationalOnValidDomain_mrWinProb hn (mrInitB (by omega)) .teamA)
  · have hp := validParamDomain_diag hx0 hx1
    have hsum := mrWinProb_teamA_add_teamB hn (mrInitB (by omega)) hp
    have hdiag := mrWinProb_diag_symm hn hx0 hx1
    have hB : mrWinProbFromB n hn x x = 1 - mrFirstServeWinProb n hn x := by
      rw [mrWinProbFromB]
      linarith
    rw [mrAdvantage, hB]
    dsimp only [mrWinProbFromA, mrFirstServeWinProb]
    ring

end MainTheorem

end Papers.arxiv_2303_02942
