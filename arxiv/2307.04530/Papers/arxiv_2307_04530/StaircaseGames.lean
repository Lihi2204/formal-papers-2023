module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.StaircaseGameEngine

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Player Staircase Games and Computable Winning Strategies

This module formalizes the two-player staircase games and the two winning-strategy lemmas from
Section 3 of Nikolay Vereshchagin's *"On information content in certain objects"*
(`arXiv:2307.04530v1`), building on the parameterized staircase game engine in
`Papers.arxiv_2307_04530.StaircaseGameEngine`.

## Main declarations

* `GenGameInvariant`, `stepGenGame_invariant`, `genGame_wins`: invariant preservation and
  unified winning-strategy theorem for the parameterized staircase game.
* `RedGameParams`, `IsValidAliceRedPlay`, `RedGameState`, `playRedGame`,
  `BobWithinRedBudget`, `limitRedCell`, `BobWinsRedGame`: definitions for the standard
  axis-parallel staircase game where Alice declares red cells and makes vertical/horizontal
  shifts, and Bob makes vertical/horizontal shifts.
* `redBobStrategy`, `redBobStrategy_computable`, `bobWinsRedGame_of_le`: Bob's computable
  staircase-avoidance strategy and proof that it wins within budget whenever
  `kh / f - mv ≥ √(r * p^3 / f)` and `kv - mv - mh / f ≥ 2 * √(r * p^3 / f)` for `0 < f`.
* `DiagRedGameParams`, `IsValidAliceDiagPlay`, `DiagRedGameState`, `playDiagGame`,
  `BobWithinDiagRedBudget`, `limitDiagCell`, `BobWinsDiagRedGame`: definitions for the
  diagonal-move staircase game where Bob makes horizontal and diagonal `(1, 1)` shifts.
* `diagBobStrategy`, `diagBobStrategy_computable`, `bobWinsDiagRedGame_of_le`: Bob's computable
  diagonal staircase-avoidance strategy and proof that it wins within budget whenever
  `kh / f - mv ≥ √(r * p^3 / f)` and `kd - 2 * mv - 2 * mh / f ≥ 4 * √(r * p^3 / f)` for `1 < f`.

## Source correspondence

* Standard staircase game and Lemma 1: formalized by `RedGameParams`,
  `BobWinsRedGame`, `redBobStrategy`, and `bobWinsRedGame_of_le` (`main-eng.tex`, lines 426–536).
* Diagonal-move staircase game and Lemma 2: formalized by `DiagRedGameParams`,
  `BobWinsDiagRedGame`, `diagBobStrategy`, and `bobWinsDiagRedGame_of_le` (`main-eng.tex`,
  lines 594–678).

## Formalization Notes

None. (Note: the source prose states that Alice makes strictly fewer than `p` red-cell
declarations; our formalization allows up to `p` declarations, which strictly strengthens the
sufficient conditions for Bob to win.)
-/

@[expose] public section

namespace Papers.arxiv_2307_04530

/-! ### Unified Game Invariant and Step Preservation -/

private def GenGameInvariant (useDiag : Bool) (r p f : ℕ) (s : GenGameState) : Prop :=
  let c := if useDiag then 2 else 1
  let Δ := Nat.sqrt (r * p / f) + 1
  s.pos.1 = s.aliceRight + s.bobHoriz + (if useDiag then s.bobVert else 0) ∧
  s.pos.2 = s.aliceUp + s.bobVert ∧
  (dedupCells s.redCells).length ≤ s.declCount * r ∧
  s.pos ∉ s.redCells ∧
  match s.anchor with
  | none => s.bobVert = 0 ∧ s.bobHoriz = 0 ∧ s.declCount = 0 ∧ s.redCells = []
  | some (ax, ay) =>
    0 < s.declCount ∧
    ax ≤ s.pos.1 ∧
    let reds := dedupCells s.redCells
    let i := s.pos.1 - ax
    let j := bestStaircase reds ax ay f Δ
    j < Δ ∧
    s.pos.2 = ay + i / f + j ∧
    s.bobHoriz ≤
      (s.declCount - 1) * (r * p / Δ) + redCountBelow reds ax ay f j i + s.aliceUp * f ∧
    ∃ prevBobVert prevBobHoriz prevAliceRight : ℕ,
      prevBobVert ≤ s.bobVert ∧
      prevBobHoriz ≤ s.bobHoriz ∧
      prevAliceRight ≤ s.aliceRight ∧
      prevBobVert ≤
        (c * (prevBobHoriz + prevAliceRight)) / f + c * ((s.declCount - 1) * (Δ - 1)) ∧
      ay ≤ prevBobVert + s.aliceUp ∧
      ax = prevBobHoriz + prevAliceRight + (if useDiag then prevBobVert else 0)

private theorem genGameInvariant_bobHoriz_le {useDiag : Bool} {r p f mv : ℕ} {s : GenGameState}
    (hinv : GenGameInvariant useDiag r p f s) (hdecl : s.declCount ≤ p)
    (halice : s.aliceUp ≤ mv) :
    s.bobHoriz ≤ p * (r * p / (Nat.sqrt (r * p / f) + 1)) + mv * f := by
  rcases hinv with ⟨_, _, hlen, _, hanc⟩
  set Δ := Nat.sqrt (r * p / f) + 1
  have hΔ : 0 < Δ := Nat.succ_pos _
  cases h : s.anchor with
  | none =>
    rw [h] at hanc
    omega
  | some anc =>
    rcases anc with ⟨ax, ay⟩
    rw [h] at hanc
    rcases hanc with ⟨hdecl_pos, _, _, _, hbh, _⟩
    set reds := dedupCells s.redCells
    set i := s.pos.1 - ax
    set j := bestStaircase reds ax ay f Δ
    have hmin : ∀ j' < Δ, staircaseRedCount reds ax ay f j ≤ staircaseRedCount reds ax ay f j' :=
      (bestStaircase_lt_and_le reds ax ay f Δ hΔ).2
    have hcnt_le : redCountBelow reds ax ay f j i ≤ r * p / Δ := by
      calc redCountBelow reds ax ay f j i
          ≤ staircaseRedCount reds ax ay f j := redCountBelow_le_staircaseRedCount reds ax ay f j i
        _ ≤ (dedupCells reds).length / Δ := staircaseRedCount_le_card_div reds ax ay f Δ j hΔ hmin
        _ = reds.length / Δ := by rw [length_dedupCells_dedupCells]
        _ ≤ (s.declCount * r) / Δ := Nat.div_le_div_right hlen
        _ ≤ (p * r) / Δ := Nat.div_le_div_right (Nat.mul_le_mul_right _ hdecl)
        _ = r * p / Δ := by rw [Nat.mul_comm]
    have hmul_le : (s.declCount - 1) * (r * p / Δ) + (r * p / Δ) ≤ p * (r * p / Δ) := by
      have h1 : (s.declCount - 1) * (r * p / Δ) + 1 * (r * p / Δ) =
          ((s.declCount - 1) + 1) * (r * p / Δ) := (Nat.add_mul _ _ _).symm
      rw [Nat.one_mul, Nat.sub_add_cancel hdecl_pos] at h1
      rw [h1]
      exact Nat.mul_le_mul_right _ hdecl
    have halice_mul : s.aliceUp * f ≤ mv * f := Nat.mul_le_mul_right f halice
    omega

private theorem genGameInvariant_bobVert_le {useDiag : Bool} {r p f : ℕ} {s : GenGameState}
    (hinv : GenGameInvariant useDiag r p f s) (hf : (if useDiag then 1 else 0) < f) :
    s.bobVert ≤ ((if useDiag then 2 else 1) * (s.bobHoriz + s.aliceRight)) / f +
      (if useDiag then 2 else 1) * (s.declCount * Nat.sqrt (r * p / f)) := by
  have hf0 : 0 < f := by cases useDiag <;> omega
  rcases hinv with ⟨hpos1, hpos2, _, _, hanc⟩
  set Δ := Nat.sqrt (r * p / f) + 1
  cases h : s.anchor with
  | none =>
    rw [h] at hanc
    simp [hanc.1]
  | some anc =>
    rcases anc with ⟨ax, ay⟩
    rw [h] at hanc
    rcases hanc with ⟨hdecl_pos, hax_le, hj_lt, hpos2_eq, _,
      prevBobVert, prevBobHoriz, prevAliceRight, hbv_ge, hbh_ge, har_ge, hprev_vert,
      hay_le, hax_eq⟩
    set i := s.pos.1 - ax
    set j := bestStaircase (dedupCells s.redCells) ax ay f Δ
    have hΔ_sub : Δ - 1 = Nat.sqrt (r * p / f) := Nat.add_sub_cancel _ 1
    have hj_le : j ≤ Nat.sqrt (r * p / f) := by omega
    have hmul_le : (s.declCount - 1) * (Δ - 1) + j ≤ s.declCount * Nat.sqrt (r * p / f) := by
      rw [hΔ_sub]
      calc (s.declCount - 1) * Nat.sqrt (r * p / f) + j
          ≤ (s.declCount - 1) * Nat.sqrt (r * p / f) + 1 * Nat.sqrt (r * p / f) := by omega
        _ = ((s.declCount - 1) + 1) * Nat.sqrt (r * p / f) := (Nat.add_mul _ _ _).symm
        _ = s.declCount * Nat.sqrt (r * p / f) := by rw [Nat.sub_add_cancel hdecl_pos]
    have hδV_le : s.bobVert - prevBobVert ≤ i / f + j := by omega
    cases useDiag
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.add_zero]
        at hprev_vert hpos1 hax_eq ⊢
      have hdiv_le : (prevBobHoriz + prevAliceRight) / f + i / f ≤
          (s.bobHoriz + s.aliceRight) / f := by
        calc (prevBobHoriz + prevAliceRight) / f + i / f
            ≤ (prevBobHoriz + prevAliceRight + i) / f := div_add_div_le_div _ _ f hf0
          _ = (s.bobHoriz + s.aliceRight) / f := by
                have heq : prevBobHoriz + prevAliceRight + i = s.bobHoriz + s.aliceRight := by
                  dsimp [i]
                  omega
                rw [heq]
      omega
    · simp only [↓reduceIte] at hprev_vert hpos1 hax_eq ⊢
      have hf2 : 1 < f := by simpa using hf
      set δV := s.bobVert - prevBobVert
      set δH := s.bobHoriz - prevBobHoriz
      set δA := s.aliceRight - prevAliceRight
      have hi_eq : i = δH + δV + δA := by dsimp [i, δV, δH, δA]; omega
      have hstep : δV ≤ (2 * (δH + δA)) / f + 2 * j :=
        diag_step_bound hf2 (hi_eq ▸ hδV_le)
      have hdiv_le : (2 * (prevBobHoriz + prevAliceRight)) / f + (2 * (δH + δA)) / f ≤
          (2 * (s.bobHoriz + s.aliceRight)) / f := by
        calc (2 * (prevBobHoriz + prevAliceRight)) / f + (2 * (δH + δA)) / f
            ≤ (2 * (prevBobHoriz + prevAliceRight) + 2 * (δH + δA)) / f :=
              div_add_div_le_div _ _ f hf0
          _ = (2 * (s.bobHoriz + s.aliceRight)) / f := by
              have heq : 2 * (prevBobHoriz + prevAliceRight) + 2 * (δH + δA) =
                  2 * (s.bobHoriz + s.aliceRight) := by dsimp [δH, δA]; omega
              rw [heq]
      omega

private theorem stepGenGame_invariant {useDiag : Bool} {r p f : ℕ}
    (hf : (if useDiag then 1 else 0) < f) (hp : 0 < p) (hr : 0 < r)
    (aliceMove : AliceRedMove) (hcard : ∀ S, aliceMove.redDecl = some S → S.card ≤ r)
    {s : GenGameState}
    (hdecl_le : s.declCount + (if aliceMove.redDecl.isSome then 1 else 0) ≤ p)
    (hinv : GenGameInvariant useDiag r p f s) :
    GenGameInvariant useDiag r p f
      (stepGenGame useDiag aliceMove (genBobStrategy useDiag r p f) s) := by
  have htriv : ¬(p = 0 ∨ r = 0 ∨ f ≤ (if useDiag then 1 else 0)) := by omega
  have hinv_orig := hinv
  rcases hinv with ⟨hpos1, hpos2, hlen, hnotmem, hanc⟩
  set Δ := Nat.sqrt (r * p / f) + 1
  have hΔ : 0 < Δ := Nat.succ_pos _
  rw [stepGenGame_def]
  set pos1 := applyAliceShift s.pos aliceMove.shift
  set red1 := match aliceMove.redDecl with
    | none => s.redCells
    | some S => dedupCells (S.toList ++ s.redCells)
  set anchor1 := if aliceMove.redDecl.isSome then some pos1 else s.anchor
  let sMid : GenGameState :=
    { pos := pos1, prevPos := s.pos, redCells := red1, anchor := anchor1
      declThisTurn := aliceMove.redDecl.isSome, lastAliceShift := aliceMove.shift
      bobVert := s.bobVert, bobHoriz := s.bobHoriz
      aliceUp := s.aliceUp + if aliceMove.shift = some true then 1 else 0
      aliceRight := s.aliceRight + if aliceMove.shift = some false then 1 else 0
      declCount := s.declCount + if aliceMove.redDecl.isSome then 1 else 0 }
  set moves := genBobStrategy useDiag r p f sMid
  have hsMid_pos :
      sMid.pos.1 = sMid.aliceRight + sMid.bobHoriz + (if useDiag then sMid.bobVert else 0) ∧
      sMid.pos.2 = sMid.aliceUp + sMid.bobVert := by
    dsimp only [sMid, pos1]
    rcases aliceMove.shift with _ | b
    · simp; omega
    · cases b <;> simp <;> omega
  have hsMid_au_ge : s.aliceUp ≤ sMid.aliceUp := Nat.le_add_right _ _
  have hsMid_ar_ge : s.aliceRight ≤ sMid.aliceRight := Nat.le_add_right _ _
  have hpos_end := applyGenBobMoves_eq_add_count useDiag sMid.pos moves
  have hpos_end1 : (applyGenBobMoves useDiag pos1 moves).1 =
      (s.aliceRight + if aliceMove.shift = some false then 1 else 0) +
        (s.bobHoriz + moves.count false) +
        (if useDiag then s.bobVert + moves.count true else 0) := by
    have h1 := congrArg Prod.fst hpos_end
    dsimp only [sMid, pos1] at h1 ⊢
    rw [h1]
    rcases aliceMove.shift with _ | b
    · cases useDiag <;> simp [hpos1] <;> omega
    · cases b <;> cases useDiag <;> simp [hpos1] <;> omega
  have hpos_end2 : (applyGenBobMoves useDiag pos1 moves).2 =
      (s.aliceUp + if aliceMove.shift = some true then 1 else 0) +
        (s.bobVert + moves.count true) := by
    have h2 := congrArg Prod.snd hpos_end
    dsimp only [sMid, pos1] at h2 ⊢
    rw [h2]
    rcases aliceMove.shift with _ | b
    · simp; omega
    · cases b <;> simp <;> omega
  have hlen_new : (dedupCells red1).length ≤ sMid.declCount * r := by
    cases hdecl : aliceMove.redDecl with
    | none => simpa [sMid, red1, hdecl] using hlen
    | some S =>
      have hScard := hcard S hdecl
      have h1 : (dedupCells red1).length = (dedupCells (S.toList ++ s.redCells)).length := by
        simp [red1, hdecl, length_dedupCells_dedupCells]
      have h2 := length_dedupCells_append_le S s.redCells
      have hdc : sMid.declCount = s.declCount + 1 := by simp [sMid, hdecl]
      rw [h1, hdc, Nat.add_mul, Nat.one_mul]
      omega
  have hmain : applyGenBobMoves useDiag sMid.pos moves ∉ red1 ∧
      match anchor1 with
      | none =>
        sMid.bobVert + moves.count true = 0 ∧
        sMid.bobHoriz + moves.count false = 0 ∧
        sMid.declCount = 0 ∧
        red1 = []
      | some (ax, ay) =>
        0 < sMid.declCount ∧
        ax ≤ (applyGenBobMoves useDiag sMid.pos moves).1 ∧
        let reds := dedupCells red1
        let i := (applyGenBobMoves useDiag sMid.pos moves).1 - ax
        let j := bestStaircase reds ax ay f Δ
        j < Δ ∧
        (applyGenBobMoves useDiag sMid.pos moves).2 = ay + i / f + j ∧
        sMid.bobHoriz + moves.count false ≤
          (sMid.declCount - 1) * (r * p / Δ) + redCountBelow reds ax ay f j i + sMid.aliceUp * f ∧
        ∃ prevBobVert prevBobHoriz prevAliceRight : ℕ,
          prevBobVert ≤ sMid.bobVert + moves.count true ∧
          prevBobHoriz ≤ sMid.bobHoriz + moves.count false ∧
          prevAliceRight ≤ sMid.aliceRight ∧
          prevBobVert ≤ ((if useDiag then 2 else 1) * (prevBobHoriz + prevAliceRight)) / f +
            (if useDiag then 2 else 1) * ((sMid.declCount - 1) * (Δ - 1)) ∧
          ay ≤ prevBobVert + sMid.aliceUp ∧
          ax = prevBobHoriz + prevAliceRight + (if useDiag then prevBobVert else 0) := by
    cases hdecl : aliceMove.redDecl with
    | none =>
      have hred1_eq : red1 = s.redCells := by simp [red1, hdecl]
      have hanc1_eq : anchor1 = s.anchor := by simp [anchor1, hdecl]
      have hdcMid : sMid.declCount = s.declCount := by simp [sMid, hdecl]
      rw [hred1_eq, hanc1_eq]
      cases hanc_s : s.anchor with
      | none =>
        rw [hanc_s] at hanc
        rcases hanc with ⟨hbv0, hbh0, hdc0, hreds0⟩
        have hmoves0 : moves = [] := by
          simp [moves, genBobStrategy_def, htriv, sMid, anchor1, hdecl, hanc_s]
        simp [hmoves0, hreds0, hbv0, hbh0, hdc0, sMid, hdecl]
      | some anc =>
        rcases anc with ⟨ax, ay⟩
        rw [hanc_s] at hanc
        rcases hanc with ⟨hdecl_pos, hax_le, hj_lt, hpos2_eq, hbh_le,
          prevBobVert, prevBobHoriz, prevAliceRight, hbv_ge, hbh_ge, har_ge, hprev_vert,
          hay_le, hax_eq⟩
        set reds := dedupCells s.redCells
        set i₀ := s.pos.1 - ax
        set j := bestStaircase reds ax ay f Δ
        have hs_pos_eq : s.pos = (ax + i₀, ay + i₀ / f + j) := by
          ext <;> dsimp [i₀] <;> omega
        have hmoves_eq : moves = genContBranch useDiag f sMid (ax, ay) := by
          simp [moves, genBobStrategy_def, htriv, genAnchorAux_def, sMid, anchor1, hdecl, hanc_s]
        rw [genContBranch_def] at hmoves_eq
        have hi₀_mid : sMid.prevPos.1 - ax = i₀ := rfl
        have hj_mid : sMid.prevPos.2 - ay - (sMid.prevPos.1 - ax) / f = j := by
          dsimp [sMid]
          rw [hi₀_mid, hpos2_eq]
          omega
        set ret := genReturnMoves useDiag f i₀ aliceMove.shift
        set avoid := genAvoidMoves useDiag reds ax ay f j (maxFst reds + 1) ret.1
        have hmoves_eq' : moves = ret.2 ++ avoid.2 := by
          rw [hmoves_eq]
          dsimp only [reds, sMid, ret, avoid]
          rw [hred1_eq, hi₀_mid, hj_mid]
        rcases genReturnMoves_spec useDiag ax ay f j i₀ aliceMove.shift hf with
          ⟨hi₀_ret, hret_cnt, hret_pos⟩
        rcases genAvoidMoves_spec useDiag reds ax ay f j (maxFst reds + 1) ret.1 hf (by omega) with
          ⟨hret_avoid, havoid_notmem, havoid_cnt, havoid_pos⟩
        have hfinal_pos : applyGenBobMoves useDiag sMid.pos moves =
            (ax + avoid.1, ay + avoid.1 / f + j) := by
          rw [hmoves_eq', applyGenBobMoves_append]
          dsimp only [sMid, pos1]
          rw [hs_pos_eq, hret_pos, havoid_pos]
        refine ⟨?_, ?_⟩
        · rw [hfinal_pos, ← mem_dedupCells]
          exact havoid_notmem
        · rw [hdcMid]
          refine ⟨hdecl_pos, by rw [hfinal_pos]; omega, ?_⟩
          have hi_end : (applyGenBobMoves useDiag sMid.pos moves).1 - ax = avoid.1 := by
            rw [hfinal_pos]; omega
          rw [hi_end]
          refine ⟨hj_lt, by rw [hfinal_pos], ?_, ?_⟩
          · have hcnt_moves : moves.count false = ret.2.count false + avoid.2.count false := by
              rw [hmoves_eq', List.count_append]
            have hmono1 : redCountBelow reds ax ay f j i₀ ≤ redCountBelow reds ax ay f j ret.1 :=
              redCountBelow_mono hi₀_ret
            have hmono2 : redCountBelow reds ax ay f j ret.1 ≤
                redCountBelow reds ax ay f j avoid.1 :=
              redCountBelow_mono hret_avoid
            have halice_mul : sMid.aliceUp * f =
                s.aliceUp * f + (if aliceMove.shift = some true then f else 0) := by
              dsimp [sMid]
              split_ifs <;> simp [Nat.add_mul]
            have havoid_sub : avoid.2.count false ≤
                redCountBelow reds ax ay f j avoid.1 - redCountBelow reds ax ay f j i₀ := by
              dsimp only [avoid]
              omega
            have hle_rc : redCountBelow reds ax ay f j i₀ ≤
                redCountBelow reds ax ay f j avoid.1 := le_trans hmono1 hmono2
            calc sMid.bobHoriz + moves.count false
                = s.bobHoriz + (ret.2.count false + avoid.2.count false) := by
                    rw [hcnt_moves]
              _ ≤ ((s.declCount - 1) * (r * p / Δ) + redCountBelow reds ax ay f j i₀ +
                    s.aliceUp * f) +
                  ((if aliceMove.shift = some true then f else 0) +
                    (redCountBelow reds ax ay f j avoid.1 - redCountBelow reds ax ay f j i₀)) :=
                  Nat.add_le_add hbh_le (Nat.add_le_add hret_cnt havoid_sub)
              _ = (s.declCount - 1) * (r * p / Δ) +
                    (redCountBelow reds ax ay f j i₀ +
                      (redCountBelow reds ax ay f j avoid.1 - redCountBelow reds ax ay f j i₀)) +
                    (s.aliceUp * f + (if aliceMove.shift = some true then f else 0)) := by
                  ac_rfl
              _ = (s.declCount - 1) * (r * p / Δ) + redCountBelow reds ax ay f j avoid.1 +
                    sMid.aliceUp * f := by
                  rw [Nat.add_sub_of_le hle_rc, halice_mul]
          · exact ⟨prevBobVert, prevBobHoriz, prevAliceRight,
              le_trans hbv_ge (Nat.le_add_right _ _),
              le_trans hbh_ge (Nat.le_add_right _ _),
              le_trans har_ge hsMid_ar_ge, hprev_vert,
              le_trans hay_le (Nat.add_le_add_left hsMid_au_ge _), hax_eq⟩
    | some S =>
      have hanc1_eq : anchor1 = some pos1 := by simp [anchor1, hdecl]
      have hdcMid : sMid.declCount = s.declCount + 1 := by simp [sMid, hdecl]
      rw [hanc1_eq]
      set ax := pos1.1
      set ay := pos1.2
      set reds1 := dedupCells red1
      set j := bestStaircase reds1 ax ay f Δ
      have hj_lt : j < Δ := (bestStaircase_lt_and_le reds1 ax ay f Δ hΔ).1
      have hmoves_eq : moves = genDeclBranch useDiag r p f sMid (ax, ay) := by
        simp [moves, genBobStrategy_def, htriv, genAnchorAux_def, sMid, anchor1, hdecl, ax, ay]
      rw [genDeclBranch_def] at hmoves_eq
      set entry := genEntrySteps useDiag f j
      set i₀ := genEntryIdx useDiag f j
      set avoid := genAvoidMoves useDiag reds1 ax ay f j (maxFst reds1 + 1) i₀
      have hmoves_eq' : moves = List.replicate entry true ++ avoid.2 := hmoves_eq
      rcases genAvoidMoves_spec useDiag reds1 ax ay f j (maxFst reds1 + 1) i₀ hf (by omega) with
        ⟨_, havoid_notmem, havoid_cnt, havoid_pos⟩
      have hrep_pos : applyGenBobMoves useDiag pos1 (List.replicate entry true) =
          (ax + i₀, ay + i₀ / f + j) :=
        genEntry_pos useDiag ax ay f j hf
      have hfinal_pos : applyGenBobMoves useDiag sMid.pos moves =
          (ax + avoid.1, ay + avoid.1 / f + j) := by
        rw [hmoves_eq', applyGenBobMoves_append]
        dsimp only [sMid]
        rw [hrep_pos, havoid_pos]
      have hs_decl_le : s.declCount ≤ p := by omega
      have hs_bh_prev : s.bobHoriz ≤ s.declCount * (r * p / Δ) + s.aliceUp * f := by
        cases hanc_s : s.anchor with
        | none =>
          rw [hanc_s] at hanc
          omega
        | some anc₀ =>
          rcases anc₀ with ⟨ax₀, ay₀⟩
          rw [hanc_s] at hanc
          rcases hanc with ⟨_, _, _, _, hbh₀, _⟩
          set reds₀ := dedupCells s.redCells
          set i₀' := s.pos.1 - ax₀
          set j₀ := bestStaircase reds₀ ax₀ ay₀ f Δ
          have hmin₀ : ∀ j' < Δ, staircaseRedCount reds₀ ax₀ ay₀ f j₀ ≤
              staircaseRedCount reds₀ ax₀ ay₀ f j' :=
            (bestStaircase_lt_and_le reds₀ ax₀ ay₀ f Δ hΔ).2
          have hcnt₀ : redCountBelow reds₀ ax₀ ay₀ f j₀ i₀' ≤ r * p / Δ := by
            calc redCountBelow reds₀ ax₀ ay₀ f j₀ i₀'
                ≤ staircaseRedCount reds₀ ax₀ ay₀ f j₀ :=
                    redCountBelow_le_staircaseRedCount reds₀ ax₀ ay₀ f j₀ i₀'
              _ ≤ (dedupCells reds₀).length / Δ :=
                    staircaseRedCount_le_card_div reds₀ ax₀ ay₀ f Δ j₀ hΔ hmin₀
              _ = reds₀.length / Δ := by rw [length_dedupCells_dedupCells]
              _ ≤ (s.declCount * r) / Δ := Nat.div_le_div_right hlen
              _ ≤ (p * r) / Δ := Nat.div_le_div_right (Nat.mul_le_mul_right _ hs_decl_le)
              _ = r * p / Δ := by rw [Nat.mul_comm]
          have hmul₀ :
              (s.declCount - 1) * (r * p / Δ) + (r * p / Δ) = s.declCount * (r * p / Δ) := by
            have h1 : (s.declCount - 1) * (r * p / Δ) + 1 * (r * p / Δ) =
                ((s.declCount - 1) + 1) * (r * p / Δ) := (Nat.add_mul _ _ _).symm
            rw [Nat.one_mul, Nat.sub_add_cancel (by omega)] at h1
            exact h1
          omega
      have hs_bv_prev : s.bobVert ≤
          ((if useDiag then 2 else 1) * (s.bobHoriz + sMid.aliceRight)) / f +
            (if useDiag then 2 else 1) * (s.declCount * (Δ - 1)) := by
        have hΔ_sub : Δ - 1 = Nat.sqrt (r * p / f) := Nat.add_sub_cancel _ 1
        rw [hΔ_sub]
        have h1 := genGameInvariant_bobVert_le hinv_orig hf
        have h2 : ((if useDiag then 2 else 1) * (s.bobHoriz + s.aliceRight)) / f ≤
            ((if useDiag then 2 else 1) * (s.bobHoriz + sMid.aliceRight)) / f :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsMid_ar_ge _))
        omega
      refine ⟨?_, ?_⟩
      · rw [hfinal_pos, ← mem_dedupCells]
        exact havoid_notmem
      · rw [hdcMid]
        dsimp only
        refine ⟨Nat.succ_pos _, by rw [hfinal_pos]; omega, ?_⟩
        have hi_end : (applyGenBobMoves useDiag sMid.pos moves).1 - ax = avoid.1 := by
          rw [hfinal_pos]; omega
        rw [hi_end]
        refine ⟨hj_lt, by rw [hfinal_pos], ?_, ?_⟩
        · have hcnt_moves : moves.count false = avoid.2.count false := by
            rw [hmoves_eq', List.count_append, List.count_replicate]
            simp
          have halice_le : s.aliceUp * f ≤ sMid.aliceUp * f :=
            Nat.mul_le_mul_right f hsMid_au_ge
          have havoid_le : avoid.2.count false ≤ redCountBelow reds1 ax ay f j avoid.1 := by
            dsimp only [avoid]
            exact le_trans havoid_cnt (Nat.sub_le _ _)
          simp only [Nat.add_sub_cancel]
          calc sMid.bobHoriz + moves.count false
              = s.bobHoriz + avoid.2.count false := by rw [hcnt_moves]
            _ ≤ (s.declCount * (r * p / Δ) + s.aliceUp * f) +
                  redCountBelow reds1 ax ay f j avoid.1 :=
                Nat.add_le_add hs_bh_prev havoid_le
            _ = s.declCount * (r * p / Δ) + redCountBelow reds1 ax ay f j avoid.1 +
                  s.aliceUp * f := by ac_rfl
            _ ≤ s.declCount * (r * p / Δ) + redCountBelow reds1 ax ay f j avoid.1 +
                  sMid.aliceUp * f := Nat.add_le_add_left halice_le _
        · refine ⟨s.bobVert, s.bobHoriz, sMid.aliceRight, Nat.le_add_right _ _,
            Nat.le_add_right _ _, le_rfl, ?_,
            by dsimp [sMid, ax, ay] at hsMid_pos ⊢; omega,
            by dsimp [sMid, ax, ay] at hsMid_pos ⊢; omega⟩
          simpa only [Nat.add_sub_cancel] using hs_bv_prev
  exact ⟨hpos_end1, hpos_end2, hlen_new, hmain.1, hmain.2⟩

private theorem playGenGame_alice_le (useDiag : Bool) {mv mh r p : ℕ}
    {alice : ℕ → AliceRedMove} (hvalid : IsValidAliceMoves mv mh r p alice)
    (strat : GenGameState → List Bool) (t : ℕ) :
    (playGenGame useDiag alice strat t).declCount ≤ p ∧
      (playGenGame useDiag alice strat t).aliceUp ≤ mv ∧
      (playGenGame useDiag alice strat t).aliceRight ≤ mh := by
  have hcounts :
      (playGenGame useDiag alice strat t).declCount =
        ((Finset.range t).filter fun k ↦ (alice k).redDecl.isSome).card ∧
      (playGenGame useDiag alice strat t).aliceUp =
        ((Finset.range t).filter fun k ↦ (alice k).shift = some true).card ∧
      (playGenGame useDiag alice strat t).aliceRight =
        ((Finset.range t).filter fun k ↦ (alice k).shift = some false).card := by
    induction t with
    | zero => simp [playGenGame_zero, initGenGameState_def]
    | succ t ih =>
      rw [playGenGame_succ, stepGenGame_def]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), ih.1]
        · rw [ih.1]; simp
      · rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), ih.2.1]
        · rw [ih.2.1]; simp
      · rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), ih.2.2]
        · rw [ih.2.2]; simp
  exact ⟨hcounts.1 ▸ hvalid.2.1 t, hcounts.2.1 ▸ hvalid.2.2.1 t, hcounts.2.2 ▸ hvalid.2.2.2 t⟩

private theorem mem_playGenGame_redCells_of_lt {useDiag : Bool}
    {alice : ℕ → AliceRedMove} {strat : GenGameState → List Bool}
    {t₀ : ℕ} {S : Finset (ℕ × ℕ)} (hdecl : (alice t₀).redDecl = some S)
    {c : ℕ × ℕ} (hc : c ∈ S) {t : ℕ} (ht : t₀ < t) :
    c ∈ (playGenGame useDiag alice strat t).redCells := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero =>
    rw [Nat.add_zero, playGenGame_succ, stepGenGame_def]
    dsimp only
    rw [hdecl, mem_dedupCells, List.mem_append]
    exact Or.inl (Finset.mem_toList.2 hc)
  | succ d ih =>
    rw [Nat.add_succ, playGenGame_succ, stepGenGame_def]
    dsimp only
    cases (alice (t₀ + 1 + d)).redDecl with
    | none => exact ih
    | some S' =>
      rw [mem_dedupCells, List.mem_append]
      exact Or.inr ih

/-- Unified winning-strategy theorem for both the axis-parallel (`useDiag = false`) and
diagonal-move (`useDiag = true`) staircase games. -/
theorem genGame_wins (useDiag : Bool) (mv mh kv kh r p f : ℕ)
    (hf : (if useDiag then 1 else 0) < f)
    (hkh : (kh : ℝ) / f - mv ≥ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f))
    (hkv : (kv : ℝ) - (if useDiag then 2 else 1) * mv -
      (if useDiag then 2 else 1) * (mh : ℝ) / f ≥
      (if useDiag then 4 else 2) * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f)) :
    ∀ alice, IsValidAliceMoves mv mh r p alice →
      (∀ t, (playGenGame useDiag alice (genBobStrategy useDiag r p f) t).bobVert ≤ kv ∧
        (playGenGame useDiag alice (genBobStrategy useDiag r p f) t).bobHoriz ≤ kh) ∧
      ∃ c T, (∀ t ≥ T, (playGenGame useDiag alice (genBobStrategy useDiag r p f) t).pos = c) ∧
        c ∉ allRedCells alice := by
  intro alice hvalid
  let strat := genBobStrategy useDiag r p f
  have hmono : ∀ t,
      (playGenGame useDiag alice strat t).pos.1 ≤
        (playGenGame useDiag alice strat (t + 1)).pos.1 ∧
      (playGenGame useDiag alice strat t).pos.2 ≤
        (playGenGame useDiag alice strat (t + 1)).pos.2 := by
    intro t
    rw [playGenGame_succ, stepGenGame_def]
    dsimp only
    rw [applyGenBobMoves_eq_add_count]
    rcases (alice t).shift with _ | b
    · simp; omega
    · cases b <;> simp <;> omega
  by_cases htriv : p = 0 ∨ r = 0
  · have hstrat0 : ∀ s, strat s = [] := fun s ↦ by
      dsimp [strat]
      rw [genBobStrategy_def]
      split_ifs <;> simp_all
    have hstate : ∀ t,
        (playGenGame useDiag alice strat t).bobVert = 0 ∧
        (playGenGame useDiag alice strat t).bobHoriz = 0 ∧
        (playGenGame useDiag alice strat t).pos =
          ((playGenGame useDiag alice strat t).aliceRight,
           (playGenGame useDiag alice strat t).aliceUp) := by
      intro t
      induction t with
      | zero => simp [playGenGame_zero, initGenGameState_def]
      | succ t ih =>
        rw [playGenGame_succ, stepGenGame_def]
        dsimp only
        rw [hstrat0]
        simp only [applyGenBobMoves_nil, List.count_nil, Nat.add_zero]
        rcases ih with ⟨h1, h2, h3⟩
        rw [h1, h2, h3]
        rcases (alice t).shift with _ | b
        · simp
        · cases b <;> simp
    have hbudget : ∀ t, (playGenGame useDiag alice strat t).bobVert ≤ kv ∧
        (playGenGame useDiag alice strat t).bobHoriz ≤ kh := fun t ↦ by
      rw [(hstate t).1, (hstate t).2.1]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    have hbdd : ∀ t, (playGenGame useDiag alice strat t).pos.1 ≤ mh ∧
        (playGenGame useDiag alice strat t).pos.2 ≤ mv := fun t ↦ by
      rw [(hstate t).2.2]
      exact ⟨(playGenGame_alice_le useDiag hvalid _ t).2.2,
        (playGenGame_alice_le useDiag hvalid _ t).2.1⟩
    obtain ⟨T, hT⟩ := monotone_prod_stabilizes _ mh mv hmono hbdd
    refine ⟨hbudget, (playGenGame useDiag alice strat T).pos, T, hT, ?_⟩
    rintro ⟨t, S, hdecl, hc⟩
    have hcard := hvalid.1 t S hdecl
    rcases htriv with hp0 | hr0
    · have h1 := hvalid.2.1 (t + 1)
      have hmem : t ∈ (Finset.range (t + 1)).filter fun k ↦ (alice k).redDecl.isSome := by
        simp [hdecl]
      have hpos := Finset.card_pos.2 ⟨t, hmem⟩
      omega
    · rw [hr0, Nat.le_zero, Finset.card_eq_zero] at hcard
      subst hcard
      exact Finset.notMem_empty _ hc
  · push Not at htriv
    have hp : 0 < p := Nat.pos_of_ne_zero htriv.1
    have hr : 0 < r := Nat.pos_of_ne_zero htriv.2
    have hinv_all : ∀ t, GenGameInvariant useDiag r p f (playGenGame useDiag alice strat t) := by
      intro t
      induction t with
      | zero => simp [playGenGame_zero, GenGameInvariant, initGenGameState_def]
      | succ t ih =>
        have hdecl_le : (playGenGame useDiag alice strat t).declCount +
            (if (alice t).redDecl.isSome then 1 else 0) ≤ p := by
          have h1 := playGenGame_alice_le useDiag hvalid strat (t + 1)
          have h2 : (playGenGame useDiag alice strat (t + 1)).declCount =
              (playGenGame useDiag alice strat t).declCount +
                if (alice t).redDecl.isSome then 1 else 0 := rfl
          omega
        exact stepGenGame_invariant hf hp hr (alice t) (hvalid.1 t) hdecl_le ih
    have hbudget : ∀ t, (playGenGame useDiag alice strat t).bobVert ≤ kv ∧
        (playGenGame useDiag alice strat t).bobHoriz ≤ kh := fun t ↦ by
      have halice := playGenGame_alice_le useDiag hvalid strat t
      have hbh := genGameInvariant_bobHoriz_le (hinv_all t) halice.1 halice.2.1
      have hbv := genGameInvariant_bobVert_le (hinv_all t) hf
      have h1 : ((if useDiag then 2 else 1) *
          ((playGenGame useDiag alice strat t).bobHoriz +
            (playGenGame useDiag alice strat t).aliceRight)) / f ≤
          ((if useDiag then 2 else 1) *
            ((playGenGame useDiag alice strat t).bobHoriz + mh)) / f :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left halice.2.2 _))
      have h2 : (if useDiag then 2 else 1) *
          ((playGenGame useDiag alice strat t).declCount * Nat.sqrt (r * p / f)) ≤
          (if useDiag then 2 else 1) * (p * Nat.sqrt (r * p / f)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ halice.1)
      have hbv' : (playGenGame useDiag alice strat t).bobVert ≤
          ((if useDiag then 2 else 1) * ((playGenGame useDiag alice strat t).bobHoriz + mh)) / f +
            (if useDiag then 2 else 1) * (p * Nat.sqrt (r * p / f)) :=
        le_trans hbv (Nat.add_le_add h1 h2)
      exact red_bob_budget_real_bound useDiag r p f mv mh kv kh
        (playGenGame useDiag alice strat t).bobHoriz (playGenGame useDiag alice strat t).bobVert
        (by cases useDiag <;> omega) hr hp hbh hbv' hkh hkv
    have hbdd : ∀ t,
        (playGenGame useDiag alice strat t).pos.1 ≤ mh + kh + kv ∧
        (playGenGame useDiag alice strat t).pos.2 ≤ mv + kv := fun t ↦ by
      rcases hinv_all t with ⟨hpos1, hpos2, _⟩
      have halice := playGenGame_alice_le useDiag hvalid strat t
      have hbud := hbudget t
      cases useDiag <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos1 <;> omega
    obtain ⟨T_stab, hT_stab⟩ :=
      monotone_prod_stabilizes _ (mh + kh + kv) (mv + kv) hmono hbdd
    obtain ⟨T_decl, hT_decl⟩ := exists_eventually_not_of_filter_card_le
      (fun k ↦ (alice k).redDecl.isSome) p hvalid.2.1
    set T := max T_stab (T_decl + 1)
    refine ⟨hbudget, (playGenGame useDiag alice strat T_stab).pos, T_stab, hT_stab, ?_⟩
    have hpos_T : (playGenGame useDiag alice strat T).pos =
        (playGenGame useDiag alice strat T_stab).pos :=
      hT_stab T (le_max_left _ _)
    rintro ⟨t₀, S, hdecl, hc⟩
    have ht₀_lt : t₀ < T_decl := by
      by_contra hge
      have hnot := hT_decl t₀ (not_lt.1 hge)
      simp [hdecl] at hnot
    have hmem_T : (playGenGame useDiag alice strat T_stab).pos ∈
        (playGenGame useDiag alice strat T).redCells :=
      mem_playGenGame_redCells_of_lt hdecl hc (by omega)
    rw [← hpos_T] at hmem_T
    exact (hinv_all T).2.2.2.1 hmem_T

/-! ### Standard Axis-Parallel Staircase Game (Lemma 1) -/

/-- Parameters for the standard axis-parallel staircase game: Alice's vertical/horizontal
shift budgets `mv, mh`, Bob's vertical/horizontal shift budgets `kv, kh`, maximum cells `r`
per red declaration, and declaration bound `p`. -/
structure RedGameParams where
  /-- Maximum vertical (up) shifts allowed to Alice. -/
  mv : ℕ
  /-- Maximum horizontal (right) shifts allowed to Alice. -/
  mh : ℕ
  /-- Maximum vertical (up) shifts allowed to Bob. -/
  kv : ℕ
  /-- Maximum horizontal (right) shifts allowed to Bob. -/
  kh : ℕ
  /-- Maximum number of cells declared red per announcement by Alice. -/
  r : ℕ
  /-- Maximum number of red-cell announcements by Alice. -/
  p : ℕ
  deriving DecidableEq, Repr

/-- Validity of Alice's play in the standard staircase game with parameters `params`. -/
def IsValidAliceRedPlay (params : RedGameParams) (alice : ℕ → AliceRedMove) : Prop :=
  IsValidAliceMoves params.mv params.mh params.r params.p alice

theorem isValidAliceRedPlay_def (params : RedGameParams) (alice : ℕ → AliceRedMove) :
    IsValidAliceRedPlay params alice ↔
      IsValidAliceMoves params.mv params.mh params.r params.p alice :=
  Iff.rfl

/-- Observable game state in the standard staircase game passed to Bob's strategy. -/
structure RedGameState where
  /-- Current token cell `(x, y)`. -/
  pos : ℕ × ℕ
  /-- Token cell before Alice's shift on the current turn. -/
  prevPos : ℕ × ℕ
  /-- Accumulated red cells declared so far. -/
  redCells : List (ℕ × ℕ)
  /-- Anchor cell `(ax, ay)` of the active staircase family, or `none` before first declaration. -/
  anchor : Option (ℕ × ℕ)
  /-- Whether Alice made a red declaration on the current turn. -/
  declThisTurn : Bool
  /-- Alice's shift on the current turn (`none` = pass, `some true` = up, `some false` = right). -/
  lastAliceShift : Option Bool
  /-- Total up shifts made by Bob so far. -/
  bobUp : ℕ
  /-- Total right shifts made by Bob so far. -/
  bobRight : ℕ
  /-- Total up shifts made by Alice so far. -/
  aliceUp : ℕ
  /-- Total right shifts made by Alice so far. -/
  aliceRight : ℕ
  /-- Total red declarations made by Alice so far. -/
  declCount : ℕ
  deriving DecidableEq

/-- Embed `RedGameState` into `GenGameState`. -/
def redToGen (s : RedGameState) : GenGameState where
  pos := s.pos
  prevPos := s.prevPos
  redCells := s.redCells
  anchor := s.anchor
  declThisTurn := s.declThisTurn
  lastAliceShift := s.lastAliceShift
  bobVert := s.bobUp
  bobHoriz := s.bobRight
  aliceUp := s.aliceUp
  aliceRight := s.aliceRight
  declCount := s.declCount

/-- Equivalence between `RedGameState` and `GenGameState`. -/
def redToGenEquiv : RedGameState ≃ GenGameState where
  toFun := redToGen
  invFun s :=
    { pos := s.pos, prevPos := s.prevPos, redCells := s.redCells, anchor := s.anchor
      declThisTurn := s.declThisTurn, lastAliceShift := s.lastAliceShift
      bobUp := s.bobVert, bobRight := s.bobHoriz, aliceUp := s.aliceUp
      aliceRight := s.aliceRight, declCount := s.declCount }
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

/-- Equivalence between `RedGameState` and `RedGameStateTuple`. -/
def redGameStateEquiv : RedGameState ≃ RedGameStateTuple :=
  redToGenEquiv.trans genGameStateEquiv

instance : Primcodable RedGameState :=
  Primcodable.ofEquiv GenGameState redToGenEquiv

/-- Initial state at the start of the standard staircase game. -/
def initRedGameState : RedGameState where
  pos := (0, 0)
  prevPos := (0, 0)
  redCells := []
  anchor := none
  declThisTurn := false
  lastAliceShift := none
  bobUp := 0
  bobRight := 0
  aliceUp := 0
  aliceRight := 0
  declCount := 0

/-- Apply Bob's sequence of axis-parallel shifts (`true` = up, `false` = right). -/
def applyBobRedMoves (pos : ℕ × ℕ) (moves : List Bool) : ℕ × ℕ :=
  moves.foldl (fun p b ↦ if b then (p.1, p.2 + 1) else (p.1 + 1, p.2)) pos

@[simp, grind =]
theorem applyBobRedMoves_nil (pos : ℕ × ℕ) : applyBobRedMoves pos [] = pos := rfl

@[simp, grind =]
theorem applyBobRedMoves_cons (pos : ℕ × ℕ) (b : Bool) (ms : List Bool) :
    applyBobRedMoves pos (b :: ms) =
      applyBobRedMoves (if b then (pos.1, pos.2 + 1) else (pos.1 + 1, pos.2)) ms := rfl

theorem applyBobRedMoves_append (pos : ℕ × ℕ) (ms₁ ms₂ : List Bool) :
    applyBobRedMoves pos (ms₁ ++ ms₂) = applyBobRedMoves (applyBobRedMoves pos ms₁) ms₂ :=
  List.foldl_append

/-- Advance the standard staircase game by one full turn (Alice's move then Bob's response). -/
noncomputable def stepRedGame (aliceMove : AliceRedMove) (strat : RedGameState → List Bool)
    (s : RedGameState) : RedGameState :=
  let pos1 := applyAliceShift s.pos aliceMove.shift
  let red1 := match aliceMove.redDecl with
    | none => s.redCells
    | some S => dedupCells (S.toList ++ s.redCells)
  let anchor1 := if aliceMove.redDecl.isSome then some pos1 else s.anchor
  let sMid : RedGameState :=
    { pos := pos1, prevPos := s.pos, redCells := red1, anchor := anchor1
      declThisTurn := aliceMove.redDecl.isSome, lastAliceShift := aliceMove.shift
      bobUp := s.bobUp, bobRight := s.bobRight
      aliceUp := s.aliceUp + if aliceMove.shift = some true then 1 else 0
      aliceRight := s.aliceRight + if aliceMove.shift = some false then 1 else 0
      declCount := s.declCount + if aliceMove.redDecl.isSome then 1 else 0 }
  let moves := strat sMid
  { sMid with
    pos := applyBobRedMoves sMid.pos moves
    bobUp := sMid.bobUp + moves.count true
    bobRight := sMid.bobRight + moves.count false }

/-- Execute the standard staircase game for `t` turns under Alice play `alice` and Bob strategy
`strat`. -/
noncomputable def playRedGame (_params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) : ℕ → RedGameState
  | 0 => initRedGameState
  | t + 1 => stepRedGame (alice t) strat (playRedGame _params alice strat t)

@[simp, grind =]
theorem playRedGame_zero (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) :
    playRedGame params alice strat 0 = initRedGameState := rfl

@[simp, grind =]
theorem playRedGame_succ (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) (t : ℕ) :
    playRedGame params alice strat (t + 1) =
      stepRedGame (alice t) strat (playRedGame params alice strat t) := rfl

/-- Bob stays within his vertical (`kv`) and horizontal (`kh`) shift budgets throughout the play. -/
def BobWithinRedBudget (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) : Prop :=
  ∀ t : ℕ,
    (playRedGame params alice strat t).bobUp ≤ params.kv ∧
    (playRedGame params alice strat t).bobRight ≤ params.kh

theorem bobWithinRedBudget_def (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) :
    BobWithinRedBudget params alice strat ↔
      ∀ t : ℕ,
        (playRedGame params alice strat t).bobUp ≤ params.kv ∧
        (playRedGame params alice strat t).bobRight ≤ params.kh :=
  Iff.rfl

/-- Limit token cell of a play in the standard staircase game (stabilized position when bounded). -/
noncomputable def limitRedCell (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) : ℕ × ℕ := by
  classical
  exact if h : ∃ c : ℕ × ℕ, ∃ T : ℕ, ∀ t ≥ T, (playRedGame params alice strat t).pos = c
    then Classical.choose h else (0, 0)

theorem limitRedCell_eq_of_eventually_eq (params : RedGameParams) (alice : ℕ → AliceRedMove)
    (strat : RedGameState → List Bool) (c : ℕ × ℕ) (T : ℕ)
    (hT : ∀ t ≥ T, (playRedGame params alice strat t).pos = c) :
    limitRedCell params alice strat = c := by
  classical
  change (if h : ∃ c' : ℕ × ℕ, ∃ T' : ℕ, ∀ t ≥ T', (playRedGame params alice strat t).pos = c'
      then Classical.choose h else (0, 0)) = c
  split_ifs with h
  · obtain ⟨T', hT'⟩ := Classical.choose_spec h
    exact (hT' (max T T') (le_max_right T T')).symm.trans (hT (max T T') (le_max_left T T'))
  · exact False.elim (h ⟨c, T, hT⟩)

/-- Bob wins the standard staircase game if there exists a computable strategy keeping him within
budget `(kv, kh)` and ensuring the limit token cell is never declared red. -/
def BobWinsRedGame (params : RedGameParams) : Prop :=
  ∃ strat : RedGameState → List Bool, Computable strat ∧
    ∀ alice, IsValidAliceRedPlay params alice →
      BobWithinRedBudget params alice strat ∧ limitRedCell params alice strat ∉ allRedCells alice

theorem bobWinsRedGame_def (params : RedGameParams) :
    BobWinsRedGame params ↔
      ∃ strat : RedGameState → List Bool, Computable strat ∧
        ∀ alice, IsValidAliceRedPlay params alice →
          BobWithinRedBudget params alice strat ∧
            limitRedCell params alice strat ∉ allRedCells alice :=
  Iff.rfl

/-- Bob's computable winning strategy for the standard staircase game with parameter `f`. -/
def redBobStrategy (params : RedGameParams) (f : ℕ) (s : RedGameState) : List Bool :=
  genBobStrategy false params.r params.p f (redToGen s)

/-- Bob's strategy `redBobStrategy params f` is computable for all `params` and `f`. -/
theorem redBobStrategy_computable (params : RedGameParams) (f : ℕ) :
    Computable (redBobStrategy params f) := by
  apply Primrec.to_comp
  have h1 : Primrec redToGen :=
    @Primrec.of_equiv GenGameState _ RedGameState redToGenEquiv
  exact (primrec_genBobStrategy false params.r params.p f).comp h1

private theorem redToGen_playRedGame (params : RedGameParams) (f : ℕ)
    (alice : ℕ → AliceRedMove) (t : ℕ) :
    redToGen (playRedGame params alice (redBobStrategy params f) t) =
      playGenGame false alice (genBobStrategy false params.r params.p f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [playRedGame_succ, playGenGame_succ, ← ih]
    rfl

/-- Lemma 1: Bob wins the standard axis-parallel staircase game whenever there
exists `f > 0` such that `kh / f - mv ≥ √(r * p^3 / f)` and
`kv - mv - mh / f ≥ 2 * √(r * p^3 / f)`. -/
theorem bobWinsRedGame_of_le (params : RedGameParams) (f : ℕ) (hf : 0 < f)
    (hkh : (params.kh : ℝ) / f - params.mv ≥
      Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f))
    (hkv : (params.kv : ℝ) - params.mv - (params.mh : ℝ) / f ≥
      2 * Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f)) :
    BobWinsRedGame params := by
  refine ⟨redBobStrategy params f, redBobStrategy_computable params f, fun alice hvalid ↦ ?_⟩
  have hkv' : (params.kv : ℝ) - (if false then 2 else 1) * params.mv -
      (if false then 2 else 1) * (params.mh : ℝ) / f ≥
      (if false then 4 else 2) * Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f) := by
    simpa using hkv
  obtain ⟨hbud, c, T, hT, hnot⟩ :=
    genGame_wins false params.mv params.mh params.kv params.kh params.r params.p f hf hkh hkv'
      alice hvalid
  refine ⟨fun t ↦ ?_, ?_⟩
  · have ht := hbud t
    rw [← redToGen_playRedGame] at ht
    exact ht
  · have hT' : ∀ t ≥ T,
        (playRedGame params alice (redBobStrategy params f) t).pos = c := fun t ht ↦ by
      have h1 := hT t ht
      rw [← redToGen_playRedGame] at h1
      exact h1
    rw [limitRedCell_eq_of_eventually_eq params alice (redBobStrategy params f) c T hT']
    exact hnot

/-! ### Diagonal-Move Staircase Game (Lemma 2) -/

/-- Parameters for the diagonal-move staircase game: Alice's vertical/horizontal shift budgets
`mv, mh`, Bob's diagonal/horizontal shift budgets `kd, kh`, maximum cells `r` per red
declaration, and declaration bound `p`. -/
structure DiagRedGameParams where
  /-- Maximum vertical (up) shifts allowed to Alice. -/
  mv : ℕ
  /-- Maximum horizontal (right) shifts allowed to Alice. -/
  mh : ℕ
  /-- Maximum diagonal `(1, 1)` shifts allowed to Bob. -/
  kd : ℕ
  /-- Maximum horizontal (right) shifts allowed to Bob. -/
  kh : ℕ
  /-- Maximum number of cells declared red per announcement by Alice. -/
  r : ℕ
  /-- Maximum number of red-cell announcements by Alice. -/
  p : ℕ
  deriving DecidableEq, Repr

/-- Validity of Alice's play in the diagonal-move staircase game with parameters `params`. -/
def IsValidAliceDiagPlay (params : DiagRedGameParams) (alice : ℕ → AliceRedMove) : Prop :=
  IsValidAliceMoves params.mv params.mh params.r params.p alice

theorem isValidAliceDiagPlay_def (params : DiagRedGameParams) (alice : ℕ → AliceRedMove) :
    IsValidAliceDiagPlay params alice ↔
      IsValidAliceMoves params.mv params.mh params.r params.p alice :=
  Iff.rfl

/-- Observable game state in the diagonal-move staircase game passed to Bob's strategy. -/
structure DiagRedGameState where
  /-- Current token cell `(x, y)`. -/
  pos : ℕ × ℕ
  /-- Token cell before Alice's shift on the current turn. -/
  prevPos : ℕ × ℕ
  /-- Accumulated red cells declared so far. -/
  redCells : List (ℕ × ℕ)
  /-- Anchor cell `(ax, ay)` of the active staircase family, or `none` before first declaration. -/
  anchor : Option (ℕ × ℕ)
  /-- Whether Alice made a red declaration on the current turn. -/
  declThisTurn : Bool
  /-- Alice's shift on the current turn (`none` = pass, `some true` = up, `some false` = right). -/
  lastAliceShift : Option Bool
  /-- Total diagonal `(1, 1)` shifts made by Bob so far. -/
  bobDiag : ℕ
  /-- Total horizontal `(1, 0)` shifts made by Bob so far. -/
  bobHoriz : ℕ
  /-- Total up shifts made by Alice so far. -/
  aliceUp : ℕ
  /-- Total right shifts made by Alice so far. -/
  aliceRight : ℕ
  /-- Total red declarations made by Alice so far. -/
  declCount : ℕ
  deriving DecidableEq

/-- Embed `DiagRedGameState` into `GenGameState`. -/
def diagToGen (s : DiagRedGameState) : GenGameState where
  pos := s.pos
  prevPos := s.prevPos
  redCells := s.redCells
  anchor := s.anchor
  declThisTurn := s.declThisTurn
  lastAliceShift := s.lastAliceShift
  bobVert := s.bobDiag
  bobHoriz := s.bobHoriz
  aliceUp := s.aliceUp
  aliceRight := s.aliceRight
  declCount := s.declCount

/-- Equivalence between `DiagRedGameState` and `GenGameState`. -/
def diagToGenEquiv : DiagRedGameState ≃ GenGameState where
  toFun := diagToGen
  invFun s :=
    { pos := s.pos, prevPos := s.prevPos, redCells := s.redCells, anchor := s.anchor
      declThisTurn := s.declThisTurn, lastAliceShift := s.lastAliceShift
      bobDiag := s.bobVert, bobHoriz := s.bobHoriz, aliceUp := s.aliceUp
      aliceRight := s.aliceRight, declCount := s.declCount }
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

/-- Equivalence between `DiagRedGameState` and `RedGameStateTuple`. -/
def diagRedGameStateEquiv : DiagRedGameState ≃ RedGameStateTuple :=
  diagToGenEquiv.trans genGameStateEquiv

instance : Primcodable DiagRedGameState :=
  Primcodable.ofEquiv GenGameState diagToGenEquiv

/-- Initial state at the start of the diagonal-move staircase game. -/
def initDiagRedGameState : DiagRedGameState where
  pos := (0, 0)
  prevPos := (0, 0)
  redCells := []
  anchor := none
  declThisTurn := false
  lastAliceShift := none
  bobDiag := 0
  bobHoriz := 0
  aliceUp := 0
  aliceRight := 0
  declCount := 0

/-- Apply Bob's sequence of diagonal (`true` = `(1, 1)`) and horizontal (`false` = `(1, 0)`)
shifts. -/
def applyBobDiagMoves (pos : ℕ × ℕ) (moves : List Bool) : ℕ × ℕ :=
  moves.foldl (fun p b ↦ if b then (p.1 + 1, p.2 + 1) else (p.1 + 1, p.2)) pos

@[simp, grind =]
theorem applyBobDiagMoves_nil (pos : ℕ × ℕ) : applyBobDiagMoves pos [] = pos := rfl

@[simp, grind =]
theorem applyBobDiagMoves_cons (pos : ℕ × ℕ) (b : Bool) (ms : List Bool) :
    applyBobDiagMoves pos (b :: ms) =
      applyBobDiagMoves (if b then (pos.1 + 1, pos.2 + 1) else (pos.1 + 1, pos.2)) ms := rfl

theorem applyBobDiagMoves_append (pos : ℕ × ℕ) (ms₁ ms₂ : List Bool) :
    applyBobDiagMoves pos (ms₁ ++ ms₂) = applyBobDiagMoves (applyBobDiagMoves pos ms₁) ms₂ :=
  List.foldl_append

/-- Advance the diagonal-move staircase game by one full turn (Alice's move then Bob's response). -/
noncomputable def stepDiagGame (aliceMove : AliceRedMove) (strat : DiagRedGameState → List Bool)
    (s : DiagRedGameState) : DiagRedGameState :=
  let pos1 := applyAliceShift s.pos aliceMove.shift
  let red1 := match aliceMove.redDecl with
    | none => s.redCells
    | some S => dedupCells (S.toList ++ s.redCells)
  let anchor1 := if aliceMove.redDecl.isSome then some pos1 else s.anchor
  let sMid : DiagRedGameState :=
    { pos := pos1, prevPos := s.pos, redCells := red1, anchor := anchor1
      declThisTurn := aliceMove.redDecl.isSome, lastAliceShift := aliceMove.shift
      bobDiag := s.bobDiag, bobHoriz := s.bobHoriz
      aliceUp := s.aliceUp + if aliceMove.shift = some true then 1 else 0
      aliceRight := s.aliceRight + if aliceMove.shift = some false then 1 else 0
      declCount := s.declCount + if aliceMove.redDecl.isSome then 1 else 0 }
  let moves := strat sMid
  { sMid with
    pos := applyBobDiagMoves sMid.pos moves
    bobDiag := sMid.bobDiag + moves.count true
    bobHoriz := sMid.bobHoriz + moves.count false }

/-- Execute the diagonal-move staircase game for `t` turns under Alice play `alice` and Bob
strategy `strat`. -/
noncomputable def playDiagGame (_params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) : ℕ → DiagRedGameState
  | 0 => initDiagRedGameState
  | t + 1 => stepDiagGame (alice t) strat (playDiagGame _params alice strat t)

@[simp, grind =]
theorem playDiagGame_zero (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) :
    playDiagGame params alice strat 0 = initDiagRedGameState := rfl

@[simp, grind =]
theorem playDiagGame_succ (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) (t : ℕ) :
    playDiagGame params alice strat (t + 1) =
      stepDiagGame (alice t) strat (playDiagGame params alice strat t) := rfl

/-- Bob stays within his diagonal (`kd`) and horizontal (`kh`) shift budgets throughout the play. -/
def BobWithinDiagRedBudget (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) : Prop :=
  ∀ t : ℕ,
    (playDiagGame params alice strat t).bobDiag ≤ params.kd ∧
    (playDiagGame params alice strat t).bobHoriz ≤ params.kh

theorem bobWithinDiagRedBudget_def (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) :
    BobWithinDiagRedBudget params alice strat ↔
      ∀ t : ℕ,
        (playDiagGame params alice strat t).bobDiag ≤ params.kd ∧
        (playDiagGame params alice strat t).bobHoriz ≤ params.kh :=
  Iff.rfl

/-- Limit token cell of a play in the diagonal-move staircase game (stabilized position when
bounded). -/
noncomputable def limitDiagCell (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) : ℕ × ℕ := by
  classical
  exact if h : ∃ c : ℕ × ℕ, ∃ T : ℕ, ∀ t ≥ T, (playDiagGame params alice strat t).pos = c
    then Classical.choose h else (0, 0)

theorem limitDiagCell_eq_of_eventually_eq (params : DiagRedGameParams) (alice : ℕ → AliceRedMove)
    (strat : DiagRedGameState → List Bool) (c : ℕ × ℕ) (T : ℕ)
    (hT : ∀ t ≥ T, (playDiagGame params alice strat t).pos = c) :
    limitDiagCell params alice strat = c := by
  classical
  change (if h : ∃ c' : ℕ × ℕ, ∃ T' : ℕ, ∀ t ≥ T', (playDiagGame params alice strat t).pos = c'
      then Classical.choose h else (0, 0)) = c
  split_ifs with h
  · obtain ⟨T', hT'⟩ := Classical.choose_spec h
    exact (hT' (max T T') (le_max_right T T')).symm.trans (hT (max T T') (le_max_left T T'))
  · exact False.elim (h ⟨c, T, hT⟩)

/-- Bob wins the diagonal-move staircase game if there exists a computable strategy keeping him
within budget `(kd, kh)` and ensuring the limit token cell is never declared red. -/
def BobWinsDiagRedGame (params : DiagRedGameParams) : Prop :=
  ∃ strat : DiagRedGameState → List Bool, Computable strat ∧
    ∀ alice, IsValidAliceDiagPlay params alice →
      BobWithinDiagRedBudget params alice strat ∧
        limitDiagCell params alice strat ∉ allRedCells alice

theorem bobWinsDiagRedGame_def (params : DiagRedGameParams) :
    BobWinsDiagRedGame params ↔
      ∃ strat : DiagRedGameState → List Bool, Computable strat ∧
        ∀ alice, IsValidAliceDiagPlay params alice →
          BobWithinDiagRedBudget params alice strat ∧
            limitDiagCell params alice strat ∉ allRedCells alice :=
  Iff.rfl

/-- Bob's computable winning strategy for the diagonal-move staircase game with parameter `f`. -/
def diagBobStrategy (params : DiagRedGameParams) (f : ℕ) (s : DiagRedGameState) : List Bool :=
  genBobStrategy true params.r params.p f (diagToGen s)

/-- Bob's strategy `diagBobStrategy params f` is computable for all `params` and `f`. -/
theorem diagBobStrategy_computable (params : DiagRedGameParams) (f : ℕ) :
    Computable (diagBobStrategy params f) := by
  apply Primrec.to_comp
  have h1 : Primrec diagToGen :=
    @Primrec.of_equiv GenGameState _ DiagRedGameState diagToGenEquiv
  exact (primrec_genBobStrategy true params.r params.p f).comp h1

private theorem diagToGen_playDiagGame (params : DiagRedGameParams) (f : ℕ)
    (alice : ℕ → AliceRedMove) (t : ℕ) :
    diagToGen (playDiagGame params alice (diagBobStrategy params f) t) =
      playGenGame true alice (genBobStrategy true params.r params.p f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [playDiagGame_succ, playGenGame_succ, ← ih]
    rfl

/-- Lemma 2: Bob wins the diagonal-move staircase game whenever there exists
`f > 1` such that `kh / f - mv ≥ √(r * p^3 / f)` and
`kd - 2 * mv - 2 * mh / f ≥ 4 * √(r * p^3 / f)`. -/
theorem bobWinsDiagRedGame_of_le (params : DiagRedGameParams) (f : ℕ) (hf : 1 < f)
    (hkh : (params.kh : ℝ) / f - params.mv ≥
      Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f))
    (hkd : (params.kd : ℝ) - 2 * params.mv - 2 * (params.mh : ℝ) / f ≥
      4 * Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f)) :
    BobWinsDiagRedGame params := by
  refine ⟨diagBobStrategy params f, diagBobStrategy_computable params f, fun alice hvalid ↦ ?_⟩
  have hkd' : (params.kd : ℝ) - (if true then 2 else 1) * params.mv -
      (if true then 2 else 1) * (params.mh : ℝ) / f ≥
      (if true then 4 else 2) * Real.sqrt ((params.r : ℝ) * (params.p : ℝ) ^ 3 / f) := by
    simpa using hkd
  obtain ⟨hbud, c, T, hT, hnot⟩ :=
    genGame_wins true params.mv params.mh params.kd params.kh params.r params.p f hf hkh hkd'
      alice hvalid
  refine ⟨fun t ↦ ?_, ?_⟩
  · have ht := hbud t
    rw [← diagToGen_playDiagGame] at ht
    exact ht
  · have hT' : ∀ t ≥ T,
        (playDiagGame params alice (diagBobStrategy params f) t).pos = c := fun t ht ↦ by
      have h1 := hT t ht
      rw [← diagToGen_playDiagGame] at h1
      exact h1
    rw [limitDiagCell_eq_of_eventually_eq params alice (diagBobStrategy params f) c T hT']
    exact hnot

end Papers.arxiv_2307_04530
