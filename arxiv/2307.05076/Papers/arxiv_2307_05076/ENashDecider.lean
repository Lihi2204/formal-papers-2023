module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ENashDeciderBase
import Mathlib.Tactic.Linarith

/-!
# Correctness of the Executable Double-Exponential E-Nash Decider

Proves that at the double-exponential unary budget `M = 2 ^ (2 ^ enashDoubleLogBound G Υ)`,
every finite automaton, punishment parity game, Zielonka step bound, product-graph size, and
threshold table fits unclamped within `M`, and establishes the exact decision equivalence
`decideENash ((G, Υ), M) = true ↔ HasENashLasso G Υ`.

## Main results

* `Papers.arxiv_2307_05076.decideENash_eq_true_iff`: exact correctness of `decideENash` at budget
  `2 ^ (2 ^ enashDoubleLogBound G Υ)`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Arithmetic and Automaton Agreement Helpers -/

private lemma finRange_map_getD (n : ℕ) (f : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    ((List.finRange n).map f).getD k 0 = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

private lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

private lemma foldl_max_ge_mem (l : List ℕ) (a : ℕ) : ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => intro _ h; cases h
  | cons y rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a x).trans (foldl_max_ge_init rest (max a x))
    · exact ih (max a y) x hmem

private lemma foldl_max_map_ge_init {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a (f x)).trans (ih (max a (f x)))

private lemma foldl_max_map_ge_mem {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    ∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => intro _ h; cases h
  | cons y rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a (f x)).trans (foldl_max_map_ge_init f rest (max a (f x)))
    · exact ih (max a (f y)) x hmem

private lemma profileCount_le_pow (cs : List ℕ) (b : ℕ) (hb : ∀ a ∈ cs, a ≤ b) :
    profileCount cs ≤ (b + 1) ^ cs.length := by
  induction cs with
  | nil => simp [profileCount_nil]
  | cons a rest ih =>
    simp only [profileCount_cons, List.length_cons, pow_succ']
    have ha : a + 1 ≤ b + 1 := Nat.succ_le_succ (hb a (List.mem_cons_self ..))
    have hr := ih fun x hx => hb x (List.mem_cons_of_mem a hx)
    exact Nat.mul_le_mul ha hr

private lemma list_prod_le_pow (l : List ℕ) (b : ℕ) (hb : ∀ x ∈ l, x ≤ b) :
    l.prod ≤ b ^ l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hb x (List.mem_cons_self ..))
      (ih fun y hy => hb y (List.mem_cons_of_mem x hy))

private lemma pitermanNumStates_le_two_pow_two_pow {B N : ℕ} (hB : 1 ≤ B)
    (hN : N ≤ 2 ^ (2 * B)) :
    pitermanNumStates N ≤ 2 ^ (2 ^ (4 * B + 4)) := by
  rw [pitermanNumStates_eq]
  have h1 : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
  have h2B1 : 2 ^ (2 * B + 1) = 2 * 2 ^ (2 * B) := by rw [pow_succ]; ring
  have h2B2 : 2 ^ (2 * B + 2) = 4 * 2 ^ (2 * B) := by rw [pow_add]; ring
  have h2N2 : 2 * N + 2 ≤ 2 ^ (2 * B + 2) := by omega
  have hN1 : N + 1 ≤ 2 ^ (2 * B + 1) := by omega
  have h2N1 : 2 * N + 1 ≤ 2 ^ (2 * B + 2) := by omega
  have hpow : (N + 1) ^ (2 * N + 1) ≤ 2 ^ (2 ^ (4 * B + 3)) := by
    calc (N + 1) ^ (2 * N + 1)
        ≤ (2 ^ (2 * B + 1)) ^ (2 * N + 1) := Nat.pow_le_pow_left hN1 _
      _ = 2 ^ ((2 * B + 1) * (2 * N + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ (2 * B + 1) * 2 ^ (2 * B + 2)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          exact Nat.mul_le_mul Nat.lt_two_pow_self.le h2N1
      _ = 2 ^ (2 ^ (4 * B + 3)) := by
          rw [← pow_add, show 2 * B + 1 + (2 * B + 2) = 4 * B + 3 by omega]
  calc (2 * N + 2) * (N + 1) ^ (2 * N + 1)
      ≤ 2 ^ (2 * B + 2) * 2 ^ (2 ^ (4 * B + 3)) := Nat.mul_le_mul h2N2 hpow
    _ = 2 ^ (2 * B + 2 + 2 ^ (4 * B + 3)) := by rw [← pow_add]
    _ ≤ 2 ^ (2 ^ (4 * B + 4)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hlin : 2 * B + 2 ≤ 2 ^ (4 * B + 3) :=
          (show 2 * B + 2 ≤ 4 * B + 3 by omega).trans Nat.lt_two_pow_self.le
        have hsucc : 2 ^ (4 * B + 4) = 2 * 2 ^ (4 * B + 3) := by
          rw [show 4 * B + 4 = (4 * B + 3) + 1 by omega, pow_succ]; ring
        omega

private lemma bitAt_mask_of_pred (n : ℕ) (W : Fin n → Bool) :
    ∃ m < 2 ^ n, ∀ i : Fin n, bitAt m i.val = W i := by
  induction n with
  | zero => exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m', hm'Lt, hm'⟩ := ih (fun j => W j.succ)
    let b : ℕ := if W 0 = true then 1 else 0
    have hbLt : b < 2 := by dsimp only [b]; split_ifs <;> omega
    refine ⟨b + 2 * m', by rw [pow_succ']; omega, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · rw [Fin.val_zero, bitAt_zero]
      cases hW0 : W 0 <;> simp [b, hW0]
    · intro j
      have hbit : bitAt (b + 2 * m') (j.val + 1) = bitAt m' j.val := by
        rw [bitAt_succ]
        have hdiv : (b + 2 * m') / 2 = m' := by
          rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hbLt, Nat.zero_add]
        rw [hdiv]
      simpa only [Fin.val_succ, hbit] using hm' j

private lemma gameNBW_eq_ltlToNBW (G : FinGame) (φ : LTL ℕ) :
    gameNBW G φ =
      ltlToNBW (G.statesMinusOne + 1)
        (fun a p => (G.labelTable.getD a.val []).getD (p % (G.propsMinusOne + 1)) false) φ := by
  have hval : gameVal G =
      fun a p => (G.labelTable.getD a.val []).getD (p % (G.propsMinusOne + 1)) false := by
    funext s p; exact gameVal_eq G s p
  rw [gameNBW_eq, hval]

private lemma gameDPW_eq_rawToDPW (G : FinGame) (φ : LTL ℕ) {M : ℕ}
    (hPow : 2 ^ φ.size ≤ M) (hPit : pitermanNumStates (gameNBW G φ).numStates ≤ M) :
    let R := ltlToRawNBW (G.statesMinusOne + 1) (G.propsMinusOne + 1) G.labelTable φ M
    let D := rawNBWToRawDPW (G.statesMinusOne + 1) R M
    ∃ hQ : 0 < D.numStates, D.toDPW (G.statesMinusOne + 1) hQ = gameDPW G φ := by
  intro R D
  have hR : R.toNBW (G.statesMinusOne + 1) = gameNBW G φ := by
    rw [gameNBW_eq_ltlToNBW]
    exact ltlToRawNBW_toNBW (G.statesMinusOne + 1) (G.propsMinusOne + 1) G.labelTable φ hPow
  have hRnum : R.numStates = (gameNBW G φ).numStates := congrArg NBW.numStates hR
  have hPitR : pitermanNumStates R.numStates ≤ M := hRnum ▸ hPit
  have hQ : 0 < D.numStates := by
    rw [rawNBWToRawDPW_numStates_eq _ R hPitR]
    exact pitermanNumStates_pos _
  refine ⟨hQ, ?_⟩
  rw [rawNBWToRawDPW_toDPW _ R hPitR, hR]

private lemma rawDPW_eq_fields {A : ℕ} {R : RawDPW} {hQ : 0 < R.numStates} {D : DPW A}
    (h : R.toDPW A hQ = D) :
    R.numStates = D.numStates ∧
    (R.init % R.numStates = D.init.val) ∧
    (∀ (q : Fin D.numStates), R.prio.getD q.val 0 = D.prio q) ∧
    (∀ (q : Fin D.numStates) (a : Fin A),
      ((R.step.getD q.val []).getD a.val 0) % R.numStates = (D.step q a).val) := by
  subst h
  exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

private lemma punGame_congr_dpw (G : FinGame) (i : Fin G.actionCounts.length)
    {D₁ D₂ : DPW (G.statesMinusOne + 1)} (hD : D₁ = D₂)
    (hQ₁ : 0 < D₁.numStates) (hQ₂ : 0 < D₂.numStates) :
    punGame G D₁ i hQ₁ = punGame G D₂ i hQ₂ := by
  subst hD; rfl

private lemma parityGame_prio_eq_of_eq {PG₁ PG₂ : ParityGame} (h : PG₁ = PG₂)
    (u : Fin PG₁.numVerts) (v : Fin PG₂.numVerts) (hval : u.val = v.val) :
    PG₁.prio u = PG₂.prio v := by
  subst h; cases Fin.ext hval; rfl

private lemma parityGame_zielonkaWin0_iff_of_eq {PG₁ PG₂ : ParityGame} (h : PG₁ = PG₂)
    (u : Fin PG₁.numVerts) (v : Fin PG₂.numVerts) (hval : u.val = v.val) :
    u ∈ PG₁.zielonkaWin0 Finset.univ ↔ v ∈ PG₂.zielonkaWin0 Finset.univ := by
  subst h; cases Fin.ext hval; rfl

/-- Single-agent punishment table agreement isolated in a small proof context. -/
private lemma punWin0_agree_single (G : FinGame) (i : Fin G.actionCounts.length)
    (Di : RawDPW) (M : ℕ)
    (hQi : 0 < Di.numStates)
    (hDEq : Di.toDPW (G.statesMinusOne + 1) hQi = gameDPW G (gameAgentGoal G i))
    (hPunLe : punNumVerts G (gameDPW G (gameAgentGoal G i)) ≤ M)
    (hStepsLe : 3 * (punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1) ^
      (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ≤ M)
    (s : Fin (G.statesMinusOne + 1)) (q : Fin (gameDPW G (gameAgentGoal G i)).numStates) :
    (!(solveParityGameRaw (buildRawPunGame G Di i.val M) M).getD
        (s.val * Di.numStates + q.val) false) =
      isPunished G (gameDPW G (gameAgentGoal G i)) i (pitermanNumStates_pos _) s q := by
  have hDnum : Di.numStates = (gameDPW G (gameAgentGoal G i)).numStates :=
    (rawDPW_eq_fields hDEq).1
  have hPunLe' : punNumVerts G (Di.toDPW (G.statesMinusOne + 1) hQi) ≤ M := by
    rw [hDEq]; exact hPunLe
  have hPG : (buildRawPunGame G Di i.val M).toParityGame =
      punGame G (gameDPW G (gameAgentGoal G i)) i (pitermanNumStates_pos _) :=
    (buildRawPunGame_toParityGame G Di i hQi hPunLe').trans
      (punGame_congr_dpw G i hDEq hQi (pitermanNumStates_pos _))
  have hVeqPG : (buildRawPunGame G Di i.val M).numVerts =
      punNumVerts G (gameDPW G (gameAgentGoal G i)) := congrArg ParityGame.numVerts hPG
  have hCardPrio :
      ((Finset.univ : Finset (Fin (buildRawPunGame G Di i.val M).numVerts)).image
        (buildRawPunGame G Di i.val M).toParityGame.prio).card ≤
        2 * (gameNBW G (gameAgentGoal G i)).numStates + 2 := by
    have hsub : (Finset.univ : Finset (Fin (buildRawPunGame G Di i.val M).numVerts)).image
        (buildRawPunGame G Di i.val M).toParityGame.prio ⊆
        Finset.range (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) := by
      intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_range]
      let u' : Fin (punNumVerts G (gameDPW G (gameAgentGoal G i))) := ⟨u.val, hVeqPG ▸ u.isLt⟩
      rw [parityGame_prio_eq_of_eq hPG u u' rfl]
      exact gameDPW_prio_lt G (gameAgentGoal G i) _
    exact (Finset.card_le_card hsub).trans (by simp)
  have hSteps : 3 * ((buildRawPunGame G Di i.val M).numVerts + 1) ^
      (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ≤ M := by
    rw [hVeqPG]; exact hStepsLe
  let uFull : Fin (buildRawPunGame G Di i.val M).numVerts :=
    ⟨(fullVert G (gameDPW G (gameAgentGoal G i)) s q).val, hVeqPG.symm ▸ (fullVert _ _ s q).isLt⟩
  have hSolve := solveParityGameRaw_getD_eq (buildRawPunGame G Di i.val M) hCardPrio hSteps uFull
  have huVal : uFull.val = s.val * Di.numStates + q.val := by
    rw [hDnum]
    exact fullVert_val G (gameDPW G (gameAgentGoal G i)) s q
  rw [← huVal, hSolve]
  have hMemIff := parityGame_zielonkaWin0_iff_of_eq hPG uFull
    (fullVert G (gameDPW G (gameAgentGoal G i)) s q) rfl
  have hPunIff := isPunished_eq_true_iff G (gameDPW G (gameAgentGoal G i)) i
    (pitermanNumStates_pos _) s q
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', decide_eq_false_iff_not, hPunIff, Finset.mem_sdiff]
  simp [hMemIff]

/-- Threshold-check equivalence isolated in a small proof context. -/
private lemma rawCheckThreshold_iff (G : FinGame) (Υ : LTL ℕ)
    (V : ℕ) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (dims thDims : List ℕ) (adj : List (List Bool)) (stemReach : List Bool)
    (wMask thIdx : ℕ)
    (toIdx : ProdVert G Υ → Fin V) (ofIdx : Fin V → ProdVert G Υ)
    (hOfTo : ∀ v, ofIdx (toIdx v) = v)
    (hAdjEq : ∀ u v : Fin V,
      (adj.getD u.val []).getD v.val false = true ↔
        prodEdge G Υ (fun i => bitAt wMask i.val) (ofIdx u) (ofIdx v))
    (hReachTransfer : ∀ (allowed : List Bool) (Ppred : ProdVert G Υ → Prop),
      (∀ u : Fin V, allowed.getD u.val false = true ↔ Ppred (ofIdx u)) →
      ∀ a b : Fin V,
        (rawReachIn V adj allowed a.val).getD b.val false = true ↔
          ReachIn (prodEdge G Υ (fun i => bitAt wMask i.val)) Ppred (ofIdx a) (ofIdx b))
    (hStemEq : ∀ u : Fin V,
      stemReach.getD u.val false = true ↔
        ReachIn (prodEdge G Υ (fun i => bitAt wMask i.val)) (fun _ => True)
          (prodInit G Υ) (ofIdx u))
    (hPrioGoalEq : ∀ u : Fin V,
      DΥ.prio.getD ((rawUnpackMixed dims u.val).getD 1 0) 0 = (gameDPW G Υ).prio (ofIdx u).qGoal)
    (hPrioAgEq : ∀ (u : Fin V) (i : Fin G.actionCounts.length),
      (agentDPWs.getD i.val defaultRawDPW).prio.getD
        ((rawUnpackMixed dims u.val).getD (i.val + 2) 0) 0 =
      (gameDPW G (gameAgentGoal G i)).prio ((ofIdx u).qAgent i)) :
    let W : Fin G.actionCounts.length → Bool := fun i => bitAt wMask i.val
    let ks := rawUnpackMixed thDims thIdx
    let eGoal := 2 * ks.getD 0 0
    let eAgent : Fin G.actionCounts.length → ℕ := fun i => 2 * ks.getD (i.val + 1) 0
    rawCheckThreshold V G.actionCounts.length DΥ agentDPWs dims thDims adj stemReach wMask thIdx =
        true ↔
      ∃ vStar : ProdVert G Υ,
        ReachIn (prodEdge G Υ W) (fun _ => True) (prodInit G Υ) vStar ∧
        prodSafe G Υ W eGoal eAgent vStar ∧
        (∃ u, prodSafe G Υ W eGoal eAgent u ∧ prodEdge G Υ W vStar u ∧
          ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) u vStar) ∧
        (∃ w, prodSafe G Υ W eGoal eAgent w ∧
          (gameDPW G Υ).prio w.qGoal = eGoal ∧
          ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
          ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar) ∧
        (∀ i, W i = true →
          ∃ w, prodSafe G Υ W eGoal eAgent w ∧
            (gameDPW G (gameAgentGoal G i)).prio (w.qAgent i) = eAgent i ∧
            ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
            ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar) := by
  set n := G.actionCounts.length
  set W : Fin n → Bool := fun i => bitAt wMask i.val
  set ks := rawUnpackMixed thDims thIdx
  set eGoal := 2 * ks.getD 0 0
  set eAgent : Fin n → ℕ := fun i => 2 * ks.getD (i.val + 1) 0
  rw [rawCheckThreshold_eq]
  dsimp only
  set safeMask := (List.range V).map fun u =>
    let uDigits := rawUnpackMixed dims u
    decide (eGoal ≤ DΥ.prio.getD (uDigits.getD 1 0) 0) &&
      (List.range n).all fun i =>
        !bitAt wMask i ||
          decide (2 * ks.getD (i + 1) 0 ≤
            (agentDPWs.getD i defaultRawDPW).prio.getD (uDigits.getD (i + 2) 0) 0)
  have hSafeMaskEq : ∀ u : Fin V,
      safeMask.getD u.val false = true ↔ prodSafe G Υ W eGoal eAgent (ofIdx u) := by
    intro u
    have hget : safeMask.getD u.val false =
        (decide (eGoal ≤ DΥ.prio.getD ((rawUnpackMixed dims u.val).getD 1 0) 0) &&
          (List.range n).all fun i =>
            !bitAt wMask i ||
              decide (2 * ks.getD (i + 1) 0 ≤
                (agentDPWs.getD i defaultRawDPW).prio.getD
                  ((rawUnpackMixed dims u.val).getD (i + 2) 0) 0)) := by
      conv_lhs =>
        rw [List.getD_eq_getElem?_getD]
        simp only [safeMask, List.getElem?_map, List.getElem?_range u.isLt, Option.map_some,
          Option.getD_some]
    rw [hget, hPrioGoalEq u]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', prodSafe_iff]
    constructor
    · rintro ⟨hG, hA⟩
      refine ⟨hG, fun i hWi => ?_⟩
      rcases hA i.val i.isLt with hfl | hle
      · change bitAt wMask i.val = true at hWi
        rw [hfl] at hWi; cases hWi
      · rwa [hPrioAgEq u i] at hle
    · rintro ⟨hG, hA⟩
      refine ⟨hG, fun i hi => ?_⟩
      by_cases hWi : bitAt wMask i = true
      · right; rw [hPrioAgEq u ⟨i, hi⟩]; exact hA ⟨i, hi⟩ hWi
      · left; exact Bool.eq_false_iff.mpr hWi
  have hSafeReach := hReachTransfer safeMask (prodSafe G Υ W eGoal eAgent) hSafeMaskEq
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨vStar, hvLt, ⟨hSt, hSm⟩,
      ⟨⟨u, huLt, ⟨huSm, hEdge⟩, hBack⟩,
        ⟨wG, hwGLt, ⟨⟨hwGSm, hwGPrio⟩, hwGTo⟩, hwGBack⟩⟩, hAgAll⟩
    let vS : Fin V := ⟨vStar, hvLt⟩
    refine ⟨ofIdx vS, (hStemEq vS).mp hSt, (hSafeMaskEq vS).mp hSm,
      ⟨ofIdx ⟨u, huLt⟩, (hSafeMaskEq ⟨u, huLt⟩).mp huSm,
        (hAdjEq vS ⟨u, huLt⟩).mp hEdge, (hSafeReach ⟨u, huLt⟩ vS).mp hBack⟩,
      ⟨ofIdx ⟨wG, hwGLt⟩, (hSafeMaskEq ⟨wG, hwGLt⟩).mp hwGSm,
        (hPrioGoalEq ⟨wG, hwGLt⟩).symm.trans hwGPrio,
        (hSafeReach vS ⟨wG, hwGLt⟩).mp hwGTo, (hSafeReach ⟨wG, hwGLt⟩ vS).mp hwGBack⟩,
      fun i hWi => ?_⟩
    rcases hAgAll i.val i.isLt with hfl | ⟨wI, hwILt, ⟨⟨hwISm, hwIPrio⟩, hwITo⟩, hwIBack⟩
    · change bitAt wMask i.val = true at hWi
      rw [hfl] at hWi; cases hWi
    · exact ⟨ofIdx ⟨wI, hwILt⟩, (hSafeMaskEq ⟨wI, hwILt⟩).mp hwISm,
        (hPrioAgEq ⟨wI, hwILt⟩ i).symm.trans hwIPrio,
        (hSafeReach vS ⟨wI, hwILt⟩).mp hwITo, (hSafeReach ⟨wI, hwILt⟩ vS).mp hwIBack⟩
  · rintro ⟨vStar, hSt, hSm, ⟨u, huSm, hEdge, hBack⟩, ⟨wG, hwGSm, hwGPrio, hwGTo, hwGBack⟩,
      hAgAll⟩
    refine ⟨(toIdx vStar).val, (toIdx vStar).isLt, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact (hStemEq (toIdx vStar)).mpr (by rwa [hOfTo])
    · exact (hSafeMaskEq (toIdx vStar)).mpr (by rwa [hOfTo])
    · refine ⟨(toIdx u).val, (toIdx u).isLt, ⟨?_, ?_⟩, ?_⟩
      · exact (hSafeMaskEq (toIdx u)).mpr (by rwa [hOfTo])
      · exact (hAdjEq (toIdx vStar) (toIdx u)).mpr (by rwa [hOfTo, hOfTo])
      · exact (hSafeReach (toIdx u) (toIdx vStar)).mpr (by rwa [hOfTo, hOfTo])
    · refine ⟨(toIdx wG).val, (toIdx wG).isLt, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact (hSafeMaskEq (toIdx wG)).mpr (by rwa [hOfTo])
      · rw [hPrioGoalEq (toIdx wG), hOfTo]; exact hwGPrio
      · exact (hSafeReach (toIdx vStar) (toIdx wG)).mpr (by rwa [hOfTo, hOfTo])
      · exact (hSafeReach (toIdx wG) (toIdx vStar)).mpr (by rwa [hOfTo, hOfTo])
    · intro i hi
      by_cases hWi : bitAt wMask i = true
      · right
        obtain ⟨wI, hwISm, hwIPrio, hwITo, hwIBack⟩ := hAgAll ⟨i, hi⟩ hWi
        refine ⟨(toIdx wI).val, (toIdx wI).isLt, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact (hSafeMaskEq (toIdx wI)).mpr (by rwa [hOfTo])
        · rw [hPrioAgEq (toIdx wI) ⟨i, hi⟩, hOfTo]; exact hwIPrio
        · exact (hSafeReach (toIdx vStar) (toIdx wI)).mpr (by rwa [hOfTo, hOfTo])
        · exact (hSafeReach (toIdx wI) (toIdx vStar)).mpr (by rwa [hOfTo, hOfTo])
      · left; exact Bool.eq_false_iff.mpr hWi

/-- Budget inequalities for any abstract budget `M ≥ 2 ^ (2 ^ (10 * B ^ 2))`. -/
private lemma enash_budget_bounds (G : FinGame) (Υ : LTL ℕ) (B M : ℕ)
    (hB : B = (G.statesMinusOne + 1) + G.actionCounts.length +
      G.actionCounts.foldl max 0 +
      max (ltlRawSize Υ)
        ((G.goals.take G.actionCounts.length).foldl (fun acc φ => max acc (ltlRawSize φ)) 2) + 4)
    (hMEq' : 2 ^ (2 ^ (10 * B ^ 2)) ≤ M) :
    7 ≤ B ∧
    G.statesMinusOne + 1 ≤ B ∧
    G.actionCounts.length ≤ B ∧
    2 ^ Υ.size ≤ M ∧
    (gameNBW G Υ).numStates ≤ 2 ^ (2 * B) ∧
    pitermanNumStates (gameNBW G Υ).numStates ≤ 2 ^ (2 ^ (4 * B + 4)) ∧
    pitermanNumStates (gameNBW G Υ).numStates ≤ M ∧
    profileCount G.actionCounts ≤ M ∧
    2 ^ G.actionCounts.length ≤ M ∧
    (∀ i : Fin G.actionCounts.length,
      2 ^ (gameAgentGoal G i).size ≤ M ∧
      (gameNBW G (gameAgentGoal G i)).numStates ≤ 2 ^ (2 * B) ∧
      pitermanNumStates (gameNBW G (gameAgentGoal G i)).numStates ≤ 2 ^ (2 ^ (4 * B + 4)) ∧
      pitermanNumStates (gameNBW G (gameAgentGoal G i)).numStates ≤ M ∧
      punNumVerts G (gameDPW G (gameAgentGoal G i)) ≤ M ∧
      3 * (punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1) ^
        (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ≤ M) := by
  set S := G.statesMinusOne + 1
  set n := G.actionCounts.length
  set aMax := G.actionCounts.foldl max 0
  set sMax := max (ltlRawSize Υ)
    ((G.goals.take n).foldl (fun acc φ => max acc (ltlRawSize φ)) 2)
  have hBdef : B = S + n + aMax + sMax + 4 := hB
  have hsMaxGe2 : 2 ≤ sMax :=
    le_trans (foldl_max_map_ge_init ltlRawSize (G.goals.take n) 2) (le_max_right _ _)
  have hBge7 : 7 ≤ B := by omega
  have hSLeB : S ≤ B := by omega
  have hnLeB : n ≤ B := by omega
  have haMaxLeB : aMax + 1 ≤ B := by omega
  have hΥSize : Υ.size + 1 ≤ B := by
    have h1 : ltlRawSize Υ ≤ sMax := le_max_left _ _
    rw [ltlRawSize_eq] at h1
    omega
  have hAgentSize : ∀ i : Fin n, (gameAgentGoal G i).size + 1 ≤ B := by
    intro i
    rw [gameAgentGoal_eq]
    by_cases hlt : i.val < G.goals.length
    · have hmem : G.goals.getD i.val .top ∈ G.goals.take n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hiTake : i.val < (G.goals.take n).length := by simp [hlt, i.isLt]
        have heq : (G.goals.take n)[i.val]'hiTake = G.goals[i.val] := List.getElem_take
        rw [← heq]
        exact List.getElem_mem hiTake
      have h1 : ltlRawSize (G.goals.getD i.val .top) ≤ sMax :=
        (foldl_max_map_ge_mem ltlRawSize (G.goals.take n) 2 _ hmem).trans (le_max_right _ _)
      rw [ltlRawSize_eq] at h1
      omega
    · have htop : G.goals.getD i.val .top = .top := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [htop]
      have hsz : LTL.size (LTL.top : LTL ℕ) = 1 := LTL.size_top
      omega
  have hExpFor : ∀ φ : LTL ℕ, φ.size + 1 ≤ B →
      2 ^ φ.size ≤ M ∧
      (gameNBW G φ).numStates ≤ 2 ^ (2 * B) ∧
      pitermanNumStates (gameNBW G φ).numStates ≤ 2 ^ (2 ^ (4 * B + 4)) ∧
      pitermanNumStates (gameNBW G φ).numStates ≤ M := by
    intro φ hφ
    have hPow2B : 2 ^ φ.size ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hNle : (gameNBW G φ).numStates ≤ 2 ^ (2 * B) := by
      change 2 ^ φ.size * (φ.size + 1) ≤ 2 ^ (2 * B)
      rw [show 2 * B = B + B by omega, pow_add]
      exact Nat.mul_le_mul hPow2B (hφ.trans Nat.lt_two_pow_self.le)
    have hPit4 : pitermanNumStates (gameNBW G φ).numStates ≤ 2 ^ (2 ^ (4 * B + 4)) :=
      pitermanNumStates_le_two_pow_two_pow (by omega) hNle
    have h4B : 4 * B + 4 ≤ 10 * B ^ 2 := by nlinarith only [hBge7]
    have hPitM : pitermanNumStates (gameNBW G φ).numStates ≤ M :=
      (hPit4.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) h4B))).trans hMEq'
    have hPowM : 2 ^ φ.size ≤ M :=
      (hPow2B.trans (Nat.pow_le_pow_right (by norm_num)
        ((show B ≤ 10 * B ^ 2 by nlinarith only [hBge7]).trans Nat.lt_two_pow_self.le))).trans hMEq'
    exact ⟨hPowM, hNle, hPit4, hPitM⟩
  have hP4 : profileCount G.actionCounts ≤ 2 ^ (B ^ 2) := by
    calc profileCount G.actionCounts
        ≤ (aMax + 1) ^ n := profileCount_le_pow G.actionCounts aMax
          (foldl_max_ge_mem G.actionCounts 0)
      _ ≤ B ^ B := (Nat.pow_le_pow_left haMaxLeB n).trans (Nat.pow_le_pow_right (by omega) hnLeB)
      _ ≤ (2 ^ B) ^ B := Nat.pow_le_pow_left Nat.lt_two_pow_self.le B
      _ = 2 ^ (B ^ 2) := by rw [← pow_mul, sq]
  have hPM : profileCount G.actionCounts ≤ M :=
    (hP4.trans (Nat.pow_le_pow_right (by norm_num)
      ((show B ^ 2 ≤ 10 * B ^ 2 by nlinarith only [hBge7]).trans Nat.lt_two_pow_self.le))).trans
      hMEq'
  have h2nM : 2 ^ n ≤ M :=
    ((Nat.pow_le_pow_right (by norm_num) hnLeB).trans
      (Nat.pow_le_pow_right (by norm_num)
        ((show B ≤ 10 * B ^ 2 by nlinarith only [hBge7]).trans Nat.lt_two_pow_self.le))).trans hMEq'
  obtain ⟨hPowΥ, hNΥ, hQΥ4, hPitΥ⟩ := hExpFor Υ hΥSize
  refine ⟨hBge7, hSLeB, hnLeB, hPowΥ, hNΥ, hQΥ4, hPitΥ, hPM, h2nM, fun i => ?_⟩
  obtain ⟨hPowI, hNi, hQi4, hPitI⟩ := hExpFor (gameAgentGoal G i) (hAgentSize i)
  have h4B : 4 * B + 4 ≤ B ^ 2 + 1 := by nlinarith only [hBge7]
  have hS4 : S ≤ 2 ^ (2 ^ (B ^ 2 + 1)) :=
    hSLeB.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num)
        ((show B ≤ B ^ 2 + 1 by nlinarith only [hBge7]).trans Nat.lt_two_pow_self.le)))
  have hQ4' : (gameDPW G (gameAgentGoal G i)).numStates ≤ 2 ^ (2 ^ (B ^ 2 + 1)) := by
    change pitermanNumStates (gameNBW G (gameAgentGoal G i)).numStates ≤ _
    exact hQi4.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h4B))
  have h1P : 1 + profileCount G.actionCounts ≤ 2 ^ (2 ^ (B ^ 2 + 1)) := by
    have h1 : 1 + profileCount G.actionCounts ≤ 2 ^ (B ^ 2 + 1) := by
      have hpos : 1 ≤ 2 ^ (B ^ 2) := Nat.one_le_two_pow
      have hsq : 2 ^ (B ^ 2 + 1) = 2 * 2 ^ (B ^ 2) := by rw [pow_succ]; ring
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  have hVpun : punNumVerts G (gameDPW G (gameAgentGoal G i)) ≤ 2 ^ (2 ^ (B ^ 2 + 3)) := by
    rw [punNumVerts_eq]
    calc S * (gameDPW G (gameAgentGoal G i)).numStates * (1 + profileCount G.actionCounts)
        ≤ 2 ^ (2 ^ (B ^ 2 + 1)) * 2 ^ (2 ^ (B ^ 2 + 1)) * 2 ^ (2 ^ (B ^ 2 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hS4 hQ4') h1P
      _ = 2 ^ (3 * 2 ^ (B ^ 2 + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 ^ (B ^ 2 + 3)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h4 : 2 ^ (B ^ 2 + 3) = 4 * 2 ^ (B ^ 2 + 1) := by
            rw [show B ^ 2 + 3 = (B ^ 2 + 1) + 2 by omega, pow_add]; ring
          omega
  have hVpun1 : punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1 ≤ 2 ^ (2 ^ (B ^ 2 + 4)) := by
    have hpos : 1 ≤ 2 ^ (2 ^ (B ^ 2 + 3)) := Nat.one_le_two_pow
    have hsucc1 : 2 ^ (2 ^ (B ^ 2 + 3) + 1) = 2 * 2 ^ (2 ^ (B ^ 2 + 3)) := by rw [pow_succ]; ring
    have hsucc2 : 2 ^ (B ^ 2 + 4) = 2 * 2 ^ (B ^ 2 + 3) := by
      rw [show B ^ 2 + 4 = (B ^ 2 + 3) + 1 by omega, pow_succ]; ring
    have hp : 1 ≤ 2 ^ (B ^ 2 + 3) := Nat.one_le_two_pow
    calc punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1
        ≤ 2 ^ (2 ^ (B ^ 2 + 3) + 1) := by omega
      _ ≤ 2 ^ (2 ^ (B ^ 2 + 4)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2N2 : 2 * (gameNBW G (gameAgentGoal G i)).numStates + 2 ≤ 2 ^ (2 * B + 2) := by
    have hp : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
    have h4 : 2 ^ (2 * B + 2) = 4 * 2 ^ (2 * B) := by rw [pow_add]; ring
    omega
  have hSteps : 3 * (punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1) ^
      (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ≤ M := by
    have hExpLe : B ^ 2 + 2 * B + 7 ≤ 10 * B ^ 2 := by nlinarith only [hBge7]
    have hsucc3 : 2 ^ (B ^ 2 + 2 * B + 7) = 2 * 2 ^ (B ^ 2 + 2 * B + 6) := by
      rw [show B ^ 2 + 2 * B + 7 = (B ^ 2 + 2 * B + 6) + 1 by omega, pow_succ]; ring
    have h2le : 2 ≤ 2 ^ (B ^ 2 + 2 * B + 6) :=
      (show 2 ≤ B ^ 2 + 2 * B + 6 by omega).trans Nat.lt_two_pow_self.le
    calc 3 * (punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1) ^
          (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2)
        ≤ 2 ^ 2 * (2 ^ (2 ^ (B ^ 2 + 4))) ^ (2 ^ (2 * B + 2)) := by
          refine Nat.mul_le_mul (by norm_num) ?_
          exact (Nat.pow_le_pow_left hVpun1 _).trans (Nat.pow_le_pow_right (by norm_num) h2N2)
      _ = 2 ^ (2 + 2 ^ (B ^ 2 + 4) * 2 ^ (2 * B + 2)) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (2 + 2 ^ (B ^ 2 + 2 * B + 6)) := by
          rw [← pow_add, show B ^ 2 + 4 + (2 * B + 2) = B ^ 2 + 2 * B + 6 by omega]
      _ ≤ 2 ^ (2 ^ (B ^ 2 + 2 * B + 7)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (2 ^ (10 * B ^ 2)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hExpLe)
      _ ≤ M := hMEq'
  have hPunM : punNumVerts G (gameDPW G (gameAgentGoal G i)) ≤ M :=
    (hVpun.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hBge7])))).trans hMEq'
  exact ⟨hPowI, hNi, hQi4, hPitI, hPunM, hSteps⟩

/-- Core correctness theorem parameterized by an abstract budget `M : ℕ` so kernel reduction
never unfolds `2 ^ (2 ^ _)`. -/
private theorem decideENash_eq_true_iff_of_bounds (G : FinGame) (Υ : LTL ℕ) (B M : ℕ)
    (hBge7 : 7 ≤ B)
    (hSLeB : G.statesMinusOne + 1 ≤ B)
    (hnLeB : G.actionCounts.length ≤ B)
    (hMEq : 2 ^ (2 ^ (10 * B ^ 2)) ≤ M)
    (hPowΥ : 2 ^ Υ.size ≤ M)
    (hNΥLe : (gameNBW G Υ).numStates ≤ 2 ^ (2 * B))
    (hQΥ4 : pitermanNumStates (gameNBW G Υ).numStates ≤ 2 ^ (2 ^ (4 * B + 4)))
    (hPitΥ : pitermanNumStates (gameNBW G Υ).numStates ≤ M)
    (hPM : profileCount G.actionCounts ≤ M)
    (h2nM : 2 ^ G.actionCounts.length ≤ M)
    (hAgBnd : ∀ i : Fin G.actionCounts.length,
      2 ^ (gameAgentGoal G i).size ≤ M ∧
      (gameNBW G (gameAgentGoal G i)).numStates ≤ 2 ^ (2 * B) ∧
      pitermanNumStates (gameNBW G (gameAgentGoal G i)).numStates ≤ 2 ^ (2 ^ (4 * B + 4)) ∧
      pitermanNumStates (gameNBW G (gameAgentGoal G i)).numStates ≤ M ∧
      punNumVerts G (gameDPW G (gameAgentGoal G i)) ≤ M ∧
      3 * (punNumVerts G (gameDPW G (gameAgentGoal G i)) + 1) ^
        (2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ≤ M) :
    decideENash ((G, Υ), M) = true ↔ HasENashLasso G Υ := by
  set S := G.statesMinusOne + 1
  set Pr := G.propsMinusOne + 1
  set n := G.actionCounts.length
  rw [decideENash_eq]
  dsimp only
  set RΥ := ltlToRawNBW S Pr G.labelTable Υ M
  set DΥ := rawNBWToRawDPW S RΥ M
  set agentNBWs := (List.range n).map fun i =>
    ltlToRawNBW S Pr G.labelTable (G.goals.getD i .top) M
  set agentDPWs := agentNBWs.map fun R => rawNBWToRawDPW S R M
  set punWin0 := (List.range n).map fun i =>
    solveParityGameRaw (buildRawPunGame G (agentDPWs.getD i defaultRawDPW) i M) M
  set dims := S :: DΥ.numStates :: agentDPWs.map RawDPW.numStates
  set V := rawProdList dims M
  set initIdx := rawPackMixed dims (0 :: DΥ.init :: agentDPWs.map RawDPW.init) M
  set thDims := (RΥ.numStates + 1) :: agentNBWs.map (fun R => R.numStates + 1)
  set thCount := rawProdList thDims M
  -- Agreement of `RΥ`, `DΥ`, `agentNBWs`, `agentDPWs`:
  have hRΥ : RΥ.toNBW S = gameNBW G Υ := by
    rw [gameNBW_eq_ltlToNBW]; exact ltlToRawNBW_toNBW S Pr G.labelTable Υ hPowΥ
  have hRΥNum : RΥ.numStates = (gameNBW G Υ).numStates := congrArg NBW.numStates hRΥ
  obtain ⟨hQΥPos', hDΥEq'⟩ := gameDPW_eq_rawToDPW G Υ hPowΥ hPitΥ
  have hQΥPos : 0 < DΥ.numStates := hQΥPos'
  have hDΥEq : DΥ.toDPW S hQΥPos = gameDPW G Υ := hDΥEq'
  obtain ⟨hDΥNum, hDΥInit, hDΥPrio, hDΥStep⟩ := rawDPW_eq_fields hDΥEq
  have hAgLen : agentDPWs.length = n := by simp [agentDPWs, agentNBWs]
  have hAgNLen : agentNBWs.length = n := by simp [agentNBWs]
  have hAgGet : ∀ i : Fin n,
      agentNBWs.getD i.val ⟨0, [], [], []⟩ =
        ltlToRawNBW S Pr G.labelTable (gameAgentGoal G i) M ∧
      agentDPWs.getD i.val defaultRawDPW =
        rawNBWToRawDPW S (ltlToRawNBW S Pr G.labelTable (gameAgentGoal G i) M) M := by
    intro i
    exact ⟨by simp [agentNBWs, List.getD_eq_getElem?_getD, i.isLt],
      by simp [agentDPWs, agentNBWs, List.getD_eq_getElem?_getD, i.isLt]⟩
  have hAgMatch : ∀ i : Fin n,
      (agentNBWs.getD i.val ⟨0, [], [], []⟩).numStates = (gameNBW G (gameAgentGoal G i)).numStates ∧
      ∃ hQi : 0 < (agentDPWs.getD i.val defaultRawDPW).numStates,
        (agentDPWs.getD i.val defaultRawDPW).toDPW S hQi = gameDPW G (gameAgentGoal G i) := by
    intro i
    obtain ⟨hPowI, _, _, hPitI, _, _⟩ := hAgBnd i
    rw [(hAgGet i).1, (hAgGet i).2]
    refine ⟨?_, gameDPW_eq_rawToDPW G (gameAgentGoal G i) hPowI hPitI⟩
    have h1 : (ltlToRawNBW S Pr G.labelTable (gameAgentGoal G i) M).toNBW S =
        gameNBW G (gameAgentGoal G i) := by
      rw [gameNBW_eq_ltlToNBW]; exact ltlToRawNBW_toNBW S Pr G.labelTable _ hPowI
    exact congrArg NBW.numStates h1
  -- Dimensions of product graph and thresholds:
  have hDimsLen : dims.length = n + 2 := by simp [dims, hAgLen]
  have hDimsPos : ∀ d ∈ dims, 0 < d := by
    intro d hd
    simp only [dims, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | rfl | ⟨D, hD, rfl⟩
    · exact Nat.succ_pos _
    · exact hQΥPos
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hD
      rw [hAgLen] at hk
      obtain ⟨_, hQi, _⟩ := hAgMatch ⟨k, hk⟩
      have hget : agentDPWs.getD k defaultRawDPW = agentDPWs[k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hAgLen, hk]
      rwa [← hget]
  have hDimsProdLeM : dims.prod ≤ M := by
    have hEach : ∀ d ∈ dims, d ≤ 2 ^ (2 ^ (4 * B + 4)) := by
      intro d hd
      simp only [dims, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | rfl | ⟨D, hD, rfl⟩
      · exact hSLeB.trans (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by norm_num)
            ((show B ≤ 4 * B + 4 by omega).trans Nat.lt_two_pow_self.le)))
      · rw [hDΥNum]; exact hQΥ4
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hD
        rw [hAgLen] at hk
        obtain ⟨_, _, hDEq⟩ := hAgMatch ⟨k, hk⟩
        have hget : agentDPWs.getD k defaultRawDPW = agentDPWs[k]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, hAgLen, hk]
        rw [← hget, (rawDPW_eq_fields hDEq).1]
        exact (hAgBnd ⟨k, hk⟩).2.2.1
    calc dims.prod
        ≤ (2 ^ (2 ^ (4 * B + 4))) ^ dims.length := list_prod_le_pow dims _ hEach
      _ = 2 ^ ((n + 2) * 2 ^ (4 * B + 4)) := by rw [hDimsLen, ← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ (B + 2) * 2 ^ (4 * B + 4)) := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_)
          exact (show n + 2 ≤ B + 2 by omega).trans Nat.lt_two_pow_self.le
      _ = 2 ^ (2 ^ (5 * B + 6)) := by
          rw [← pow_add, show B + 2 + (4 * B + 4) = 5 * B + 6 by omega]
      _ ≤ 2 ^ (2 ^ (10 * B ^ 2)) := Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
      _ ≤ M := hMEq
  have hVeq : V = dims.prod := rawProdList_eq dims hDimsPos hDimsProdLeM
  have hThDimsLen : thDims.length = n + 1 := by simp [thDims, hAgNLen]
  have hThDimsPos : ∀ d ∈ thDims, 0 < d := by
    intro d hd
    simp only [thDims, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨R, _, rfl⟩ <;> omega
  have hThDimsProdLeM : thDims.prod ≤ M := by
    have hEach : ∀ d ∈ thDims, d ≤ 2 ^ (2 * B + 1) := by
      intro d hd
      have hp : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
      have hsucc : 2 ^ (2 * B + 1) = 2 * 2 ^ (2 * B) := by rw [pow_succ]; ring
      simp only [thDims, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | ⟨R, hR, rfl⟩
      · rw [hRΥNum]; omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hR
        rw [hAgNLen] at hk
        have hget : agentNBWs.getD k ⟨0, [], [], []⟩ = agentNBWs[k]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, hAgNLen, hk]
        rw [← hget, (hAgMatch ⟨k, hk⟩).1]
        have hNk := (hAgBnd ⟨k, hk⟩).2.1
        omega
    calc thDims.prod
        ≤ (2 ^ (2 * B + 1)) ^ thDims.length := list_prod_le_pow thDims _ hEach
      _ = 2 ^ ((2 * B + 1) * (n + 1)) := by rw [hThDimsLen, ← pow_mul]
      _ ≤ 2 ^ ((2 * B + 1) * (B + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 2 ^ (2 ^ (10 * B ^ 2)) := Nat.pow_le_pow_right (by norm_num)
          ((show (2 * B + 1) * (B + 1) ≤ 10 * B ^ 2 by nlinarith).trans Nat.lt_two_pow_self.le)
      _ ≤ M := hMEq
  have hThCountEq : thCount = thDims.prod :=
    rawProdList_eq thDims hThDimsPos hThDimsProdLeM
  have hPeq : rawProfileCount G.actionCounts M = profileCount G.actionCounts :=
    rawProfileCount_eq G.actionCounts hPM
  -- Punishment table agreement via factored lemma:
  have hPunWin0Eq : ∀ (i : Fin n) (s : Fin S) (q : Fin (gameDPW G (gameAgentGoal G i)).numStates),
      (!((punWin0.getD i.val []).getD
        (s.val * (agentDPWs.getD i.val defaultRawDPW).numStates + q.val) false)) =
      isPunished G (gameDPW G (gameAgentGoal G i)) i (pitermanNumStates_pos _) s q := by
    intro i s q
    obtain ⟨_, hQi, hDEq⟩ := hAgMatch i
    obtain ⟨_, _, _, _, hPunLe, hStepsLe⟩ := hAgBnd i
    have hget : punWin0.getD i.val [] =
        solveParityGameRaw (buildRawPunGame G (agentDPWs.getD i.val defaultRawDPW) i.val M) M := by
      simp [punWin0, List.getD_eq_getElem?_getD, i.isLt]
    rw [hget]
    exact punWin0_agree_single G i _ M hQi hDEq hPunLe hStepsLe s q
  -- Bijection between `ProdVert G Υ` and `Fin V`:
  have hVertDigitsOk : ∀ v : ProdVert G Υ,
      (v.s.val :: v.qGoal.val :: (List.finRange n).map fun i => (v.qAgent i).val).length =
        dims.length ∧
      ∀ (j : ℕ) (hj : j < dims.length),
        (v.s.val :: v.qGoal.val :: (List.finRange n).map fun i => (v.qAgent i).val).getD j 0 <
          dims[j] := by
    intro v
    refine ⟨by simp [hDimsLen], fun j hj => ?_⟩
    cases j with
    | zero => exact v.s.isLt
    | succ j =>
      cases j with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, dims, List.getElem_cons_succ,
          List.getElem_cons_zero]
        rw [hDΥNum]
        exact v.qGoal.isLt
      | succ j =>
        have hjLt : j < n := by omega
        have hgetD : dims[j + 2]'hj = (agentDPWs.getD j defaultRawDPW).numStates := by
          simp [dims, List.getD_eq_getElem?_getD, hAgLen, hjLt]
        rw [hgetD, (rawDPW_eq_fields (hAgMatch ⟨j, hjLt⟩).2.choose_spec).1]
        simp only [List.getD_cons_succ]
        rw [finRange_map_getD n _ hjLt]
        exact (v.qAgent ⟨j, hjLt⟩).isLt
  let toIdx : ProdVert G Υ → Fin V := fun v =>
    ⟨rawPackMixed dims
      (v.s.val :: v.qGoal.val :: (List.finRange n).map fun i => (v.qAgent i).val) M,
      by rw [hVeq]; exact rawPackMixed_lt (hVertDigitsOk v).1 (hVertDigitsOk v).2 hDimsProdLeM⟩
  let ofIdx : Fin V → ProdVert G Υ := fun u =>
    let ds := rawUnpackMixed dims u.val
    { s := ⟨ds.getD 0 0, rawUnpackMixed_getD_lt dims u.val hDimsPos (j := 0) (by omega)⟩
      qGoal := ⟨ds.getD 1 0, by
        have hlt := rawUnpackMixed_getD_lt dims u.val hDimsPos (j := 1) (by omega)
        have hdims1 : dims[1]'(by omega) = (gameDPW G Υ).numStates := by
          simp only [dims, List.getElem_cons_succ, List.getElem_cons_zero, hDΥNum]
        rw [hdims1] at hlt
        exact hlt⟩
      qAgent := fun i => ⟨ds.getD (i.val + 2) 0, by
        have hlt := rawUnpackMixed_getD_lt dims u.val hDimsPos (j := i.val + 2) (by omega)
        have hgetD :
            dims[i.val + 2]'(by omega) = (agentDPWs.getD i.val defaultRawDPW).numStates := by
          simp only [dims, List.getElem_cons_succ, List.getElem_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : i.val < agentDPWs.length), Option.getD_some]
        rw [hgetD, (rawDPW_eq_fields (hAgMatch i).2.choose_spec).1] at hlt
        exact hlt⟩ }
  have hUnpTo : ∀ v : ProdVert G Υ,
      rawUnpackMixed dims (toIdx v).val =
        v.s.val :: v.qGoal.val :: (List.finRange n).map fun i => (v.qAgent i).val := fun v =>
    rawUnpackMixed_rawPackMixed (hVertDigitsOk v).1 (hVertDigitsOk v).2 hDimsProdLeM
  have hOfTo : ∀ v : ProdVert G Υ, ofIdx (toIdx v) = v := by
    intro v
    apply ProdVert.ext
    · apply Fin.ext; simp [ofIdx, hUnpTo v]
    · apply Fin.ext; simp [ofIdx, hUnpTo v]
    · funext i; apply Fin.ext
      simp only [ofIdx, hUnpTo v, List.getD_cons_succ]
      exact finRange_map_getD n _ i.isLt
  have hToOf : ∀ u : Fin V, toIdx (ofIdx u) = u := by
    intro u
    apply Fin.ext
    have hlist :
        ((ofIdx u).s.val :: (ofIdx u).qGoal.val ::
          (List.finRange n).map fun i => ((ofIdx u).qAgent i).val) =
        rawUnpackMixed dims u.val := by
      apply List.ext_getElem
      · simp [rawUnpackMixed_length, hDimsLen]
      · intro j hj _
        cases j with
        | zero => simp [ofIdx, List.getD_eq_getElem?_getD, rawUnpackMixed_length, hDimsLen]
        | succ j =>
          cases j with
          | zero => simp [ofIdx, List.getD_eq_getElem?_getD, rawUnpackMixed_length, hDimsLen]
          | succ j =>
            have hjLt : j < n := by simp at hj; omega
            simp [ofIdx, List.getD_eq_getElem?_getD, rawUnpackMixed_length, hDimsLen, hjLt]
    change rawPackMixed dims _ M = u.val
    rw [hlist]
    exact rawPackMixed_rawUnpackMixed hDimsPos (hVeq ▸ u.isLt) hDimsProdLeM
  -- Initial vertex agreement:
  have hInitEq : initIdx = (toIdx (prodInit G Υ)).val := by
    have hDΥInitEq : DΥ.init = (gameDPW G Υ).init.val := by
      rw [← Nat.mod_eq_of_lt (rawNBWToRawDPW_init_lt S RΥ (hRΥNum ▸ hPitΥ))]
      exact hDΥInit
    have hAgInitEq : agentDPWs.map RawDPW.init =
        (List.finRange n).map fun i => ((prodInit G Υ).qAgent i).val := by
      apply List.ext_getElem
      · simp [hAgLen]
      · intro k hk _
        rw [List.length_map, hAgLen] at hk
        simp only [List.getElem_map]
        have hget : agentDPWs[k]'(by omega) = agentDPWs.getD k defaultRawDPW := by
          simp [List.getD_eq_getElem?_getD, hAgLen, hk]
        rw [hget]
        have hltInit : (agentDPWs.getD k defaultRawDPW).init <
            (agentDPWs.getD k defaultRawDPW).numStates := by
          rw [(hAgGet ⟨k, hk⟩).2]
          have hRiNum : (ltlToRawNBW S Pr G.labelTable (gameAgentGoal G ⟨k, hk⟩) M).numStates =
              (gameNBW G (gameAgentGoal G ⟨k, hk⟩)).numStates := by
            rw [← (hAgGet ⟨k, hk⟩).1]; exact (hAgMatch ⟨k, hk⟩).1
          exact rawNBWToRawDPW_init_lt S _ (hRiNum.symm ▸ (hAgBnd ⟨k, hk⟩).2.2.2.1)
        rw [← Nat.mod_eq_of_lt hltInit, List.getElem_finRange, prodInit_qAgent]
        exact (rawDPW_eq_fields (hAgMatch ⟨k, hk⟩).2.choose_spec).2.1
    change rawPackMixed dims (0 :: DΥ.init :: agentDPWs.map RawDPW.init) M =
      rawPackMixed dims ((prodInit G Υ).s.val :: (prodInit G Υ).qGoal.val ::
        (List.finRange n).map fun i => ((prodInit G Υ).qAgent i).val) M
    rw [hDΥInitEq, hAgInitEq, prodInit_s, prodInit_qGoal]
    rfl
  -- Step agreement:
  have hStepEq : ∀ (v : ProdVert G Υ) (α : Fin (profileCount G.actionCounts)),
      rawProdStep G DΥ agentDPWs dims M (toIdx v).val α.val = (toIdx (prodStep G Υ v α)).val := by
    intro v α
    rw [rawProdStep_eq]
    dsimp only
    rw [hUnpTo v]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    change rawPackMixed dims _ M = rawPackMixed dims _ M
    congr 1
    simp only [prodStep_s, prodStep_qGoal, prodStep_qAgent]
    congr 1
    congr 1
    · exact hDΥStep v.qGoal v.s
    · apply List.ext_getElem
      · simp [n]
      · intro k hk _
        simp only [List.length_map, List.length_range] at hk
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getElem_finRange]
        have hget : ((List.finRange n).map fun i => (v.qAgent i).val).getD k 0 =
            (v.qAgent ⟨k, hk⟩).val := finRange_map_getD n _ hk
        rw [hget]
        exact (rawDPW_eq_fields (hAgMatch ⟨k, hk⟩).2.choose_spec).2.2.2 (v.qAgent ⟨k, hk⟩) v.s
  -- Safe-action agreement:
  have hSafeEq : ∀ (wMask : ℕ) (v : ProdVert G Υ) (α : Fin (profileCount G.actionCounts)),
      rawSafeAction G agentDPWs punWin0 dims M wMask (toIdx v).val α.val =
        safeAction G Υ (fun i => bitAt wMask i.val) v α := by
    intro wMask v α
    apply Bool.eq_iff_iff.mpr
    rw [safeAction_eq_true_iff, rawSafeAction_eq]
    dsimp only
    rw [hUnpTo v]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    constructor
    · intro h i hWi a
      rcases h i.val i.isLt with hbit | hall
      · rw [hbit] at hWi; cases hWi
      · have hAc : G.actionCounts.getD i.val 0 = G.actionCounts[i] := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        have ha := hall a.val (by rw [hAc]; exact a.isLt)
        have hqget : ((List.finRange n).map fun j => (v.qAgent j).val).getD i.val 0 =
            (v.qAgent i).val := finRange_map_getD n _ i.isLt
        rw [hqget, rawSetActionIdx_eq G.actionCounts α.val i.val a.val hPM,
          (rawDPW_eq_fields (hAgMatch i).2.choose_spec).2.2.2 (v.qAgent i) v.s] at ha
        simpa only [hPunWin0Eq i
          ⟨G.transRaw v.s.val (setActionIdx G.actionCounts α.val i.val a.val), G.transRaw_lt _ _⟩
          ((gameDPW G (gameAgentGoal G i)).step (v.qAgent i) v.s)] using ha
    · intro h i hi
      by_cases hbit : bitAt wMask i = true
      · exact Or.inl hbit
      · right
        have hfalse : bitAt wMask i = false := Bool.eq_false_iff.mpr hbit
        intro a ha
        have hAc : G.actionCounts.getD i 0 = G.actionCounts[i] := by
          simp [List.getD_eq_getElem?_getD, hi]
        have haLt : a < G.actionCounts[i] + 1 := by rwa [← hAc]
        have hqget : ((List.finRange n).map fun j => (v.qAgent j).val).getD i 0 =
            (v.qAgent ⟨i, hi⟩).val := finRange_map_getD n _ hi
        rw [hqget, rawSetActionIdx_eq G.actionCounts α.val i a hPM,
          (rawDPW_eq_fields (hAgMatch ⟨i, hi⟩).2.choose_spec).2.2.2 (v.qAgent ⟨i, hi⟩) v.s]
        rw [hPunWin0Eq ⟨i, hi⟩ ⟨G.transRaw v.s.val (setActionIdx G.actionCounts α.val i a),
          G.transRaw_lt _ _⟩ ((gameDPW G (gameAgentGoal G ⟨i, hi⟩)).step (v.qAgent ⟨i, hi⟩) v.s)]
        exact h ⟨i, hi⟩ hfalse ⟨a, haLt⟩
  -- Mask-level equivalence:
  have hMaskEquiv : ∀ wMask : ℕ,
      let W : Fin n → Bool := fun i => bitAt wMask i.val
      rawCheckMask G DΥ agentDPWs punWin0 dims thDims V (rawProfileCount G.actionCounts M)
          initIdx thCount M wMask = true ↔
        ∃ (eGoal : ℕ) (eAgent : Fin n → ℕ) (vStar : ProdVert G Υ),
          Even eGoal ∧ eGoal < 2 * (gameNBW G Υ).numStates + 2 ∧
          (∀ i, W i = true → Even (eAgent i) ∧
            eAgent i < 2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ∧
          ReachIn (prodEdge G Υ W) (fun _ => True) (prodInit G Υ) vStar ∧
          prodSafe G Υ W eGoal eAgent vStar ∧
          (∃ u, prodSafe G Υ W eGoal eAgent u ∧ prodEdge G Υ W vStar u ∧
            ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) u vStar) ∧
          (∃ w, prodSafe G Υ W eGoal eAgent w ∧
            (gameDPW G Υ).prio w.qGoal = eGoal ∧
            ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
            ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar) ∧
          (∀ i, W i = true →
            ∃ w, prodSafe G Υ W eGoal eAgent w ∧
              (gameDPW G (gameAgentGoal G i)).prio (w.qAgent i) = eAgent i ∧
              ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
              ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar) := by
    intro wMask
    set W : Fin n → Bool := fun i => bitAt wMask i.val
    rw [rawCheckMask_eq]
    dsimp only
    set adj := (List.range V).map fun u =>
      (List.range V).map fun v =>
        (List.range (rawProfileCount G.actionCounts M)).any fun α =>
          rawSafeAction G agentDPWs punWin0 dims M wMask u α &&
            (rawProdStep G DΥ agentDPWs dims M u α == v)
    set stemReach := rawReachIn V adj (bvAll V) initIdx
    have hAdjEq : ∀ u v : Fin V,
        (adj.getD u.val []).getD v.val false = true ↔ prodEdge G Υ W (ofIdx u) (ofIdx v) := by
      intro u v
      simp only [adj, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range u.isLt, List.getElem?_range v.isLt, Option.map_some, Option.getD_some,
        List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, prodEdge_iff, hPeq]
      constructor
      · rintro ⟨α, hαLt, hsafe, hstep⟩
        refine ⟨⟨α, hαLt⟩, ?_, ?_⟩
        · have h1 := hSafeEq wMask (ofIdx u) ⟨α, hαLt⟩
          rw [hToOf u] at h1
          exact h1.symm.trans hsafe
        · have h1 := hStepEq (ofIdx u) ⟨α, hαLt⟩
          rw [hToOf u] at h1
          have h2 : toIdx (prodStep G Υ (ofIdx u) ⟨α, hαLt⟩) = v := Fin.ext (h1.symm.trans hstep)
          rw [← hOfTo (prodStep G Υ (ofIdx u) ⟨α, hαLt⟩), h2]
      · rintro ⟨α, hsafe, hstep⟩
        refine ⟨α.val, α.isLt, ?_, ?_⟩
        · have h1 := hSafeEq wMask (ofIdx u) α
          rw [hToOf u] at h1
          exact h1.trans hsafe
        · have h1 := hStepEq (ofIdx u) α
          rw [hToOf u, hstep, hToOf v] at h1
          exact h1
    have hReachTransfer : ∀ (allowed : List Bool) (Ppred : ProdVert G Υ → Prop),
        (∀ u : Fin V, allowed.getD u.val false = true ↔ Ppred (ofIdx u)) →
        ∀ a b : Fin V,
          (rawReachIn V adj allowed a.val).getD b.val false = true ↔
            ReachIn (prodEdge G Υ W) Ppred (ofIdx a) (ofIdx b) := by
      intro allowed Ppred hPred a b
      rw [rawReachIn_getD_eq adj allowed a b]
      constructor
      · intro hR
        induction hR with
        | refl hu => exact ReachIn.refl ((hPred _).mp hu)
        | step hu he _ ih => exact ReachIn.step ((hPred _).mp hu) ((hAdjEq _ _).mp he) ih
      · intro hR
        have hgen : ∀ x y, ReachIn (prodEdge G Υ W) Ppred x y →
            ReachIn (fun u v : Fin V => (adj.getD u.val []).getD v.val false = true)
              (fun u : Fin V => allowed.getD u.val false = true) (toIdx x) (toIdx y) := by
          intro x y hxy
          induction hxy with
          | refl hx => exact ReachIn.refl ((hPred (toIdx _)).mpr (by rwa [hOfTo]))
          | step hx he _ ih =>
            exact ReachIn.step ((hPred (toIdx _)).mpr (by rwa [hOfTo]))
              ((hAdjEq (toIdx _) (toIdx _)).mpr (by rwa [hOfTo, hOfTo])) ih
        have := hgen (ofIdx a) (ofIdx b) hR
        rwa [hToOf a, hToOf b] at this
    have hStemEq : ∀ u : Fin V,
        stemReach.getD u.val false = true ↔
          ReachIn (prodEdge G Υ W) (fun _ => True) (prodInit G Υ) (ofIdx u) := by
      intro u
      have h1 := hReachTransfer (bvAll V) (fun _ => True)
        (fun x => by rw [bvAll_getD V x.isLt]; simp) (toIdx (prodInit G Υ)) u
      rw [hOfTo, ← hInitEq] at h1
      exact h1
    have hPrioGoalEq : ∀ u : Fin V,
        DΥ.prio.getD ((rawUnpackMixed dims u.val).getD 1 0) 0 =
          (gameDPW G Υ).prio (ofIdx u).qGoal := fun u => hDΥPrio (ofIdx u).qGoal
    have hPrioAgEq : ∀ (u : Fin V) (i : Fin n),
        (agentDPWs.getD i.val defaultRawDPW).prio.getD
          ((rawUnpackMixed dims u.val).getD (i.val + 2) 0) 0 =
        (gameDPW G (gameAgentGoal G i)).prio ((ofIdx u).qAgent i) := fun u i =>
      (rawDPW_eq_fields (hAgMatch i).2.choose_spec).2.2.1 ((ofIdx u).qAgent i)
    have hThEq : ∀ thIdx,
        rawCheckThreshold V n DΥ agentDPWs dims thDims adj stemReach wMask thIdx = true ↔ _ :=
      fun thIdx => rawCheckThreshold_iff G Υ V DΥ agentDPWs dims thDims adj stemReach wMask thIdx
        toIdx ofIdx hOfTo hAdjEq hReachTransfer hStemEq hPrioGoalEq hPrioAgEq
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨thIdx, _, hcheck⟩
      obtain ⟨vStar, h1, h2, h3, h4, h5⟩ := (hThEq thIdx).mp hcheck
      set ks := rawUnpackMixed thDims thIdx
      refine ⟨2 * ks.getD 0 0, fun i => 2 * ks.getD (i.val + 1) 0, vStar,
        ⟨ks.getD 0 0, by omega⟩, ?_, fun i _ => ⟨⟨ks.getD (i.val + 1) 0, by dsimp only; omega⟩, ?_⟩,
        h1, h2, h3, h4, h5⟩
      · have hlt : ks.getD 0 0 < thDims[0]'(by omega) :=
          rawUnpackMixed_getD_lt thDims thIdx hThDimsPos (j := 0) (by omega)
        simp only [thDims, List.getElem_cons_zero, hRΥNum] at hlt
        omega
      · have hlt : ks.getD (i.val + 1) 0 < thDims[i.val + 1]'(by omega) :=
          rawUnpackMixed_getD_lt thDims thIdx hThDimsPos (j := i.val + 1) (by omega)
        have hget :
            thDims[i.val + 1]'(by omega) = (gameNBW G (gameAgentGoal G i)).numStates + 1 := by
          simp only [thDims, List.getElem_cons_succ, List.getElem_map]
          have hgetN : agentNBWs[i.val]'(by omega) = agentNBWs.getD i.val ⟨0, [], [], []⟩ := by
            simp [List.getD_eq_getElem?_getD, hAgNLen, i.isLt]
          rw [hgetN, (hAgMatch i).1]
        rw [hget] at hlt
        dsimp only
        omega
    · rintro ⟨eGoal, eAgent, vStar, heGoalEv, heGoalLt, hAgEv, h1, h2, h3, h4, h5⟩
      obtain ⟨k0, hk0⟩ := heGoalEv
      have hk0Lt : k0 < RΥ.numStates + 1 := by rw [hRΥNum]; omega
      let kAg : Fin n → ℕ := fun i => if W i = true then eAgent i / 2 else 0
      have hkAgLt : ∀ i : Fin n, kAg i < (gameNBW G (gameAgentGoal G i)).numStates + 1 := by
        intro i; dsimp only [kAg]; split_ifs with hWi
        · have := (hAgEv i hWi).2; omega
        · omega
      let ds := k0 :: (List.finRange n).map kAg
      have hdsLen : ds.length = thDims.length := by simp [ds, hThDimsLen]
      have hdsBnd : ∀ (j : ℕ) (hj : j < thDims.length), ds.getD j 0 < thDims[j] := by
        intro j hj
        cases j with
        | zero => simp [ds, thDims, hk0Lt]
        | succ j =>
          have hjLt : j < n := by omega
          have hget :
              thDims[j + 1]'hj = (gameNBW G (gameAgentGoal G ⟨j, hjLt⟩)).numStates + 1 := by
            simp only [thDims, List.getElem_cons_succ, List.getElem_map]
            have hgetN : agentNBWs[j]'(by omega) = agentNBWs.getD j ⟨0, [], [], []⟩ := by
              simp [List.getD_eq_getElem?_getD, hAgNLen, hjLt]
            rw [hgetN, (hAgMatch ⟨j, hjLt⟩).1]
          rw [hget]
          simp only [ds, List.getD_cons_succ]
          rw [finRange_map_getD n kAg hjLt]
          exact hkAgLt ⟨j, hjLt⟩
      let thIdx := rawPackMixed thDims ds M
      have hthLt : thIdx < thCount := by
        rw [hThCountEq]; exact rawPackMixed_lt hdsLen hdsBnd hThDimsProdLeM
      have hunpTh : rawUnpackMixed thDims thIdx = ds :=
        rawUnpackMixed_rawPackMixed hdsLen hdsBnd hThDimsProdLeM
      refine ⟨thIdx, hthLt, (hThEq thIdx).mpr ?_⟩
      have he0 : 2 * (rawUnpackMixed thDims thIdx).getD 0 0 = eGoal := by
        rw [hunpTh]; simp [ds]; omega
      have heA : ∀ i : Fin n, W i = true →
          2 * (rawUnpackMixed thDims thIdx).getD (i.val + 1) 0 = eAgent i := by
        intro i hWi
        rw [hunpTh]
        have hget : ds.getD (i.val + 1) 0 = kAg i := by
          simp only [ds, List.getD_cons_succ]
          exact finRange_map_getD n kAg i.isLt
        rw [hget]
        simp only [kAg, hWi, ↓reduceIte]
        obtain ⟨m, hm⟩ := (hAgEv i hWi).1
        omega
      have hSafeFun : prodSafe G Υ W (2 * (rawUnpackMixed thDims thIdx).getD 0 0)
            (fun i => 2 * (rawUnpackMixed thDims thIdx).getD (i.val + 1) 0) =
          prodSafe G Υ W eGoal eAgent := by
        funext x; apply propext; rw [prodSafe_iff, prodSafe_iff, he0]
        constructor
        · rintro ⟨hg, ha⟩
          exact ⟨hg, fun i hWi => by rw [← heA i hWi]; exact ha i hWi⟩
        · rintro ⟨hg, ha⟩
          exact ⟨hg, fun i hWi => by rw [heA i hWi]; exact ha i hWi⟩
      rw [hSafeFun]
      refine ⟨vStar, h1, h2, h3, ?_, ?_⟩
      · obtain ⟨w, hw1, hw2, hw3, hw4⟩ := h4
        exact ⟨w, hw1, he0.symm ▸ hw2, hw3, hw4⟩
      · intro i hWi
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := h5 i hWi
        exact ⟨w, hw1, by dsimp only; rw [heA i hWi]; exact hw2, hw3, hw4⟩
  -- Connect existential over `wMask < pow2Bounded n M` to `W : Fin n → Bool`:
  rw [pow2Bounded_eq_two_pow h2nM, List.any_eq_true]
  constructor
  · rintro ⟨wMask, _, hMsk⟩
    exact ⟨fun i => bitAt wMask i.val, (hMaskEquiv wMask).mp hMsk⟩
  · rintro ⟨W, hW⟩
    obtain ⟨wMask, hwLt, hwEq⟩ := bitAt_mask_of_pred n W
    have hfun : (fun i : Fin n => bitAt wMask i.val) = W := funext hwEq
    refine ⟨wMask, List.mem_range.mpr hwLt, (hMaskEquiv wMask).mpr ?_⟩
    simpa only [hwEq, hfun] using hW

/-- **Exact Correctness Theorem**: at the double-exponential unary budget
`M = 2 ^ (2 ^ enashDoubleLogBound G Υ)`, `decideENash ((G, Υ), M) = true` iff
`HasENashLasso G Υ`. -/
theorem decideENash_eq_true_iff (G : FinGame) (Υ : LTL ℕ) :
    decideENash ((G, Υ), 2 ^ (2 ^ enashDoubleLogBound G Υ)) = true ↔ HasENashLasso G Υ := by
  generalize hB :
      (G.statesMinusOne + 1) + G.actionCounts.length +
        G.actionCounts.foldl max 0 +
        max (ltlRawSize Υ)
          ((G.goals.take G.actionCounts.length).foldl
            (fun acc φ => max acc (ltlRawSize φ)) 2) + 4 = B
  have hLog : enashDoubleLogBound G Υ = 10 * B ^ 2 := by
    rw [enashDoubleLogBound_eq, hB]
  have hMEq : 2 ^ (2 ^ (10 * B ^ 2)) ≤ 2 ^ (2 ^ enashDoubleLogBound G Υ) := by
    rw [hLog]
  obtain ⟨hBge7, hSLeB, hnLeB, hPowΥ, hNΥLe, hQΥ4, hPitΥ, hPM, h2nM, hAgBnd⟩ :=
    enash_budget_bounds G Υ B (2 ^ (2 ^ enashDoubleLogBound G Υ)) hB.symm hMEq
  exact decideENash_eq_true_iff_of_bounds G Υ B (2 ^ (2 ^ enashDoubleLogBound G Υ))
    hBge7 hSLeB hnLeB hMEq hPowΥ hNΥLe hQΥ4 hPitΥ hPM h2nM hAgBnd

end

end Papers.arxiv_2307_05076
