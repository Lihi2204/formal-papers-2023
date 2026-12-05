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

public import Papers.arxiv_2307_04530.GameSimEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Simulation Indexing, Regime Budgets, and Staircase Potential Helpers

This module provides the foundational lemmas supporting invariant preservation for the parallel
game simulation engine `runSim` in `Papers.arxiv_2307_04530.GameSimEngine`:

* `simGameAt`: per-game state accessor at global step `t` with step recurrences and parameter
  invariance.
* `simMv`, `simMh`, `simKv`, `simKh`, `simRegime_game_bounds`: exact budget and power-of-2
  slack inequalities across all four regimes (`.nn`, `.hh`, `.hn`, `.nh`).
* `freshWord_mem_and_not_mem`, `aliceCWWords`, `aliceEmitWords`: cardinality and freshness bounds
  on Alice's `cW` and emitted-word sources.
* `SimGhost`, `stairPotH`, and the interruptible staircase potential and `bobVert` transition
  lemmas.

## Source correspondence

* Section 3 (`main-eng.tex`, lines 340–695): budget inequalities and interruptible staircase
  potential accounting for parallel games $G_{n, c}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-! ## Per-Game State Accessor and Step Recurrences -/

/-- State of game `k` after `t` global steps of `runSim reg cW cT`. -/
def simGameAt (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) : SimGameData :=
  (runSim reg cW cT t).games.getD k (initSimGameData reg k)

theorem simGameAt_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    simGameAt reg cW cT k t =
      (runSim reg cW cT t).games.getD k (initSimGameData reg k) := by rfl

@[simp, grind =]
theorem simGameAt_zero (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    simGameAt reg cW cT k 0 = initSimGameData reg k := by
  rw [simGameAt_def, runSim_zero, initSimState_def]
  simp

theorem simGameAt_of_le (reg : SimRegime) (cW cT : Nat.Partrec.Code) {k t : ℕ} (hk : t ≤ k) :
    simGameAt reg cW cT k t = initSimGameData reg k := by
  rw [simGameAt_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simpa [length_games_runSim] using hk), Option.getD_none]

private lemma stepGames1_getD_unpair (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    ((runSim reg cW cT t).games ++
      [initSimGameData reg (runSim reg cW cT t).games.length]).getD
        t.unpair.1 (initSimGameData reg t.unpair.1) = simGameAt reg cW cT t.unpair.1 t := by
  have hlen : (runSim reg cW cT t).games.length = t := length_games_runSim reg cW cT t
  have hk_le : t.unpair.1 ≤ t := Nat.unpair_left_le t
  rw [simGameAt_def]
  rcases Nat.lt_or_eq_of_le hk_le with hlt | heq
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen, heq, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_eq_none (by omega), Option.getD_none]

theorem simGameAt_succ_self (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simGameAt reg cW cT t.unpair.1 (t + 1) =
      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1 := by
  have hstep : (runSim reg cW cT t).step = t := runSim_step reg cW cT t
  have hlen : (runSim reg cW cT t).games.length = t := length_games_runSim reg cW cT t
  have hk_lt : t.unpair.1 <
      ((runSim reg cW cT t).games ++
        [initSimGameData reg (runSim reg cW cT t).games.length]).length := by
    rw [List.length_append, List.length_singleton, hlen]
    exact Nat.lt_succ_of_le (Nat.unpair_left_le t)
  rw [simGameAt_def, runSim_succ, stepSim_def]
  dsimp only
  rw [hstep, stepGames1_getD_unpair, ← simEmitU_def, ← simEmitV_def]
  have htake : (((runSim reg cW cT t).games ++
      [initSimGameData reg (runSim reg cW cT t).games.length]).take t.unpair.1).length =
      t.unpair.1 := List.length_take_of_le (Nat.le_of_lt hk_lt)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htake, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

theorem simGameAt_succ_ne (reg : SimRegime) (cW cT : Nat.Partrec.Code) {k t : ℕ}
    (hk : k ≠ t.unpair.1) :
    simGameAt reg cW cT k (t + 1) = simGameAt reg cW cT k t := by
  have hstep : (runSim reg cW cT t).step = t := runSim_step reg cW cT t
  have hlen : (runSim reg cW cT t).games.length = t := length_games_runSim reg cW cT t
  have hm_le : t.unpair.1 ≤ t := Nat.unpair_left_le t
  have hlen1 : ((runSim reg cW cT t).games ++
      [initSimGameData reg (runSim reg cW cT t).games.length]).length = t + 1 := by
    simp [hlen]
  have hm_lt : t.unpair.1 < ((runSim reg cW cT t).games ++
      [initSimGameData reg (runSim reg cW cT t).games.length]).length := by omega
  have htake : (((runSim reg cW cT t).games ++
      [initSimGameData reg (runSim reg cW cT t).games.length]).take t.unpair.1).length =
      t.unpair.1 := List.length_take_of_le (Nat.le_of_lt hm_lt)
  rw [simGameAt_def, runSim_succ, stepSim_def]
  dsimp only
  rw [hstep]
  change (List.take t.unpair.1 ((runSim reg cW cT t).games ++
    [initSimGameData reg (runSim reg cW cT t).games.length]) ++
      (stepGameAtom reg cW cT t
        (((runSim reg cW cT t).games ++
          [initSimGameData reg (runSim reg cW cT t).games.length]).getD t.unpair.1
            (initSimGameData reg t.unpair.1))
        (runSim reg cW cT t).emitU (runSim reg cW cT t).emitV).1 ::
        List.drop (t.unpair.1 + 1) ((runSim reg cW cT t).games ++
          [initSimGameData reg (runSim reg cW cT t).games.length])).getD k
            (initSimGameData reg k) =
    (runSim reg cW cT t).games.getD k (initSimGameData reg k)
  rcases lt_trichotomy k t.unpair.1 with hkm | rfl | hmk
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hkm, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  · exact absurd rfl hk
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), htake]
    cases hkm1 : k - t.unpair.1 with
    | zero => omega
    | succ d =>
      rw [List.getElem?_cons_succ, List.getElem?_drop,
        show t.unpair.1 + 1 + d = k by omega]
      rcases lt_or_ge k t with hkt | hkt
      · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      · rw [← simGameAt_def, simGameAt_of_le reg cW cT hkt]
        rcases eq_or_lt_of_le hkt with rfl | hk_gt
        · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
        · rw [List.getElem?_eq_none (by simp [hlen]; omega), Option.getD_none]

theorem simEmitU_succ (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitU reg cW cT (t + 1) = simEmitU reg cW cT t ++
      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.1 := by
  have hstep : (runSim reg cW cT t).step = t := runSim_step reg cW cT t
  rw [simEmitU_def, runSim_succ, stepSim_def]
  dsimp only
  rw [hstep, stepGames1_getD_unpair, ← simEmitU_def, ← simEmitV_def]

theorem simEmitV_succ (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitV reg cW cT (t + 1) = simEmitV reg cW cT t ++
      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.2 := by
  have hstep : (runSim reg cW cT t).step = t := runSim_step reg cW cT t
  rw [simEmitV_def, runSim_succ, stepSim_def]
  dsimp only
  rw [hstep, stepGames1_getD_unpair, ← simEmitU_def, ← simEmitV_def]

private lemma addYWord_ncs (reg : SimRegime) (g : SimGameData) (w : List Bool) :
    (addYWord reg g w).n = g.n ∧ (addYWord reg g w).c = g.c ∧
      (addYWord reg g w).s = g.s := by
  rw [addYWord_def]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private lemma addXWord_ncs (reg : SimRegime) (g : SimGameData) (w : List Bool) :
    (addXWord reg g w).n = g.n ∧ (addXWord reg g w).c = g.c ∧
      (addXWord reg g w).s = g.s := by
  rw [addXWord_def]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private lemma stepBobMove_ncs (reg : SimRegime) (g : SimGameData) (b : Bool) :
    (stepBobMove reg g b).1.n = g.n ∧ (stepBobMove reg g b).1.c = g.c ∧
      (stepBobMove reg g b).1.s = g.s := by
  rw [stepBobMove_def]
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private lemma stepCScanner_ncs (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) (eU eV : List (List Bool × List Bool)) :
    (stepCScanner reg cW cT t g eU eV).n = g.n ∧
      (stepCScanner reg cW cT t g eU eV).c = g.c ∧
      (stepCScanner reg cW cT t g eU eV).s = g.s := by
  rw [stepCScanner_def]
  dsimp only
  split_ifs
  · rw [stepCScannerYCW_def]; dsimp only
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · rcases evalPlainStep _ _ _ _ with _ | w
      · exact ⟨rfl, rfl, rfl⟩
      · exact addYWord_ncs reg _ w
  · rw [stepCScannerXCW_def]; dsimp only
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases evalPlainStep _ _ _ _ with _ | w
      · exact ⟨rfl, rfl, rfl⟩
      · exact addXWord_ncs reg _ w
  · rw [stepCScannerYEmit_def]; dsimp only
    split_ifs
    · exact addYWord_ncs reg _ _
    · exact ⟨rfl, rfl, rfl⟩
  · rw [stepCScannerXEmit_def]; dsimp only
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact addXWord_ncs reg _ _
    · exact ⟨rfl, rfl, rfl⟩
    · exact addXWord_ncs reg _ _
    · exact ⟨rfl, rfl, rfl⟩
  · rw [stepCScannerRed_def]; dsimp only
    rcases List.find? _ _ with _ | q <;> exact ⟨rfl, rfl, rfl⟩

theorem simGameAt_params (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    (simGameAt reg cW cT k t).n = reg.nAt k ∧
      (simGameAt reg cW cT k t).c = reg.cAt k ∧
      (simGameAt reg cW cT k t).s = reg.sOf (reg.nAt k) := by
  induction t with
  | zero => simp [initSimGameData_def]
  | succ t ih =>
    by_cases hk : k = t.unpair.1
    · subst hk
      rw [simGameAt_succ_self, stepGameAtom_def]
      dsimp only
      split_ifs
      · simpa using ih
      · simpa using ih
      · rcases oneStepBobMove _ _ _ _ _ _ with _ | b
        · have h := stepCScanner_ncs reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
            (simEmitU reg cW cT t) (simEmitV reg cW cT t)
          exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩
        · have h := stepBobMove_ncs reg (simGameAt reg cW cT t.unpair.1 t) b
          exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩
    · rw [simGameAt_succ_ne reg cW cT hk]
      exact ih

/-! ## Regime Parameters, Separation, and Exact Budget Arithmetic -/

theorem SimRegime.nAt_ge (reg : SimRegime) (k : ℕ) :
    (match reg with | .nn | .hh => 53 | .hn | .nh => 52) ≤ reg.nAt k := by
  rw [nAt_def, d_def, mod3_def]
  have h := sparseFirst_ge 7 (match reg with | .nn | .hh => 2 | .hn | .nh => 1) k
  cases reg <;> simp at h ⊢ <;> omega

theorem SimRegime.nAt_mod3 (reg : SimRegime) (k : ℕ) :
    (reg.nAt k) % 3 = reg.mod3 := by
  rw [nAt_def, d_def]
  refine sparseFirst_mod_three 7 reg.mod3 k ?_
  rw [mod3_def]
  cases reg <;> decide

theorem SimRegime.nAt_strictMono (reg : SimRegime) : StrictMono reg.nAt := by
  intro a b hab
  rw [nAt_def, nAt_def]
  exact sparseFirst_strictMono reg.d reg.mod3 hab

theorem SimRegime.nAt_add_cAt_add_le (reg : SimRegime) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    reg.nAt k₁ + reg.cAt k₁ + 23 ≤ reg.nAt k₂ := by
  rw [nAt_def, nAt_def, d_def, cAt_def]
  have hsep := sparseFirst_step_sep 7 reg.mod3 k₁
  have hmono := (sparseFirst_strictMono 7 reg.mod3).monotone hk
  cases reg <;> simp at * <;> omega

/-- Alice's vertical move budget in game `k`. -/
def simMv (reg : SimRegime) (k : ℕ) : ℕ :=
  2 ^ (reg.nAt k - reg.e) + 2 ^ (reg.nAt k - reg.e)

theorem simMv_def (reg : SimRegime) (k : ℕ) :
    simMv reg k = 2 ^ (reg.nAt k - reg.e) + 2 ^ (reg.nAt k - reg.e) := by rfl

/-- Alice's horizontal move budget in game `k`. -/
def simMh (reg : SimRegime) (k : ℕ) : ℕ :=
  2 ^ (reg.nAt k + reg.cAt k - reg.e) + 2 ^ (reg.nAt k + reg.cAt k - reg.e)

theorem simMh_def (reg : SimRegime) (k : ℕ) :
    simMh reg k = 2 ^ (reg.nAt k + reg.cAt k - reg.e) +
      2 ^ (reg.nAt k + reg.cAt k - reg.e) := by rfl

/-- Bob's vertical/diagonal move budget in game `k`. -/
def simKv (reg : SimRegime) (k : ℕ) : ℕ :=
  match reg with
  | .nn | .hh => 2 ^ (reg.nAt k - 1) - 2 ^ (reg.nAt k - 1 - 6)
  | .hn => 78 * 2 ^ (reg.nAt k - 8)
  | .nh =>
    if reg.cAt k = 0 then 78 * 2 ^ (reg.nAt k - 8)
    else 2 ^ (reg.nAt k - 1) - 2 ^ (reg.nAt k - 1 - 7)

theorem simKv_def (reg : SimRegime) (k : ℕ) :
    simKv reg k =
      match reg with
      | .nn | .hh => 2 ^ (reg.nAt k - 1) - 2 ^ (reg.nAt k - 1 - 6)
      | .hn => 78 * 2 ^ (reg.nAt k - 8)
      | .nh =>
        if reg.cAt k = 0 then 78 * 2 ^ (reg.nAt k - 8)
        else 2 ^ (reg.nAt k - 1) - 2 ^ (reg.nAt k - 1 - 7) := by rfl

/-- Bob's horizontal move budget in game `k`. -/
def simKh (reg : SimRegime) (k : ℕ) : ℕ :=
  match reg with
  | .nn | .hh => 2 ^ (reg.nAt k + reg.cAt k - 1) - 2 ^ (reg.nAt k + reg.cAt k - 1 - 6)
  | .hn => 3 * 2 ^ (reg.nAt k + reg.cAt k - 4)
  | .nh =>
    if reg.cAt k = 0 then 3 * 2 ^ (reg.nAt k + reg.cAt k - 4)
    else 2 ^ (reg.nAt k + reg.cAt k - 1) - 2 ^ (reg.nAt k + reg.cAt k - 1 - 7)

theorem simKh_def (reg : SimRegime) (k : ℕ) :
    simKh reg k =
      match reg with
      | .nn | .hh => 2 ^ (reg.nAt k + reg.cAt k - 1) - 2 ^ (reg.nAt k + reg.cAt k - 1 - 6)
      | .hn => 3 * 2 ^ (reg.nAt k + reg.cAt k - 4)
      | .nh =>
        if reg.cAt k = 0 then 3 * 2 ^ (reg.nAt k + reg.cAt k - 4)
        else 2 ^ (reg.nAt k + reg.cAt k - 1) - 2 ^ (reg.nAt k + reg.cAt k - 1 - 7) := by rfl


private lemma pow_two_add_sub_lt {a b c d : ℕ} (ha : a < d - 1) (hb : b = d - 1) :
    2 ^ a + (2 ^ b - 2 ^ c) < 2 ^ d := by
  have hd : d = (d - 1) + 1 := by omega
  have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    conv_lhs => rw [hd, pow_succ]
    ring
  have h1 : 2 ^ a < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by decide) ha
  have h2 : 2 ^ b - 2 ^ c ≤ 2 ^ (d - 1) := by
    rw [hb]
    exact Nat.sub_le _ _
  omega

/-- Combined regime budget and length-slack bounds for all `reg : SimRegime` and `k : ℕ`. -/
theorem simRegime_game_bounds (reg : SimRegime) (k : ℕ) :
    let n := reg.nAt k
    let c := reg.cAt k
    let s := reg.sOf n
    let f := reg.fOf c
    let useDiag := reg.useDiag c
    let mv := simMv reg k
    let mh := simMh reg k
    let kv := simKv reg k
    let kh := simKh reg k
    (if useDiag then 1 else 0) < f ∧
    (kh : ℝ) / f - mv ≥ Real.sqrt ((2 ^ (n + c) : ℝ) * (2 ^ s : ℝ) ^ 3 / f) ∧
    (kv : ℝ) - (if useDiag then 2 else 1) * mv -
      (if useDiag then 2 else 1) * (mh : ℝ) / f ≥
      (if useDiag then 4 else 2) * Real.sqrt ((2 ^ (n + c) : ℝ) * (2 ^ s : ℝ) ^ 3 / f) ∧
    kv ≤ (freeProgs reg.e (n - 1)).length ∧
    kh + (if useDiag then kv else 0) ≤ (freeProgs reg.e (n + c - 1)).length ∧
    (reg.isTransp c = true → kh + kv < (freeProgs reg.e (n - 1)).length) ∧
    mv + kv < 2 ^ n ∧
    mh + kh + (if useDiag then kv else 0) < 2 ^ (n + c) ∧
    (reg.isTransp c = true → mv + kh + kv < 2 ^ (n + 1)) ∧
    mv + kh + kv < 2 ^ (n + c + 1) := by
  intro n c s f useDiag mv mh kv kh
  cases reg
  · have hn := SimRegime.nAt_ge .nn k
    dsimp only at hn
    have hmod : n % 3 = 2 := by simpa [SimRegime.mod3_def] using SimRegime.nAt_mod3 .nn k
    have hb := redGame6_bounds n c (by omega) hmod
    have he : SimRegime.nn.e = 6 := SimRegime.e_def .nn
    have hfreey : (freeProgs SimRegime.nn.e (n - 1)).length =
        2 ^ (n - 1) - 2 ^ (n - 1 - 6) := by
      rw [length_freeProgs_of_le (by omega), he]
    have hfreex : (freeProgs SimRegime.nn.e (n + c - 1)).length =
        2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 6) := by
      rw [length_freeProgs_of_le (by omega), he]
    have heq_s : s = (n - 5) / 3 := SimRegime.sOf_def .nn n
    have heq_f : f = 2 ^ c := SimRegime.fOf_def .nn c
    have heq_mv : mv = 2 ^ (n - 6) + 2 ^ (n - 6) := by simp [mv, n, simMv_def, he]
    have heq_mh : mh = 2 ^ (n + c - 6) + 2 ^ (n + c - 6) := by simp [mh, n, c, simMh_def, he]
    have heq_kv : kv = 2 ^ (n - 1) - 2 ^ (n - 1 - 6) := simKv_def .nn k
    have heq_kh : kh = 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 6) := simKh_def .nn k
    have hud : useDiag = false := SimRegime.useDiag_def .nn c
    have htr : SimRegime.nn.isTransp c = false := SimRegime.isTransp_def .nn c
    have hmv_lt : mv + kv < 2 ^ n := by
      rw [heq_mv, heq_kv, show 2 ^ (n - 6) + 2 ^ (n - 6) = 2 ^ (n - 5) by
        rw [show n - 5 = (n - 6) + 1 by omega, pow_succ]; ring]
      exact pow_two_add_sub_lt (by omega) rfl
    have hmh_lt : mh + kh < 2 ^ (n + c) := by
      rw [heq_mh, heq_kh, show 2 ^ (n + c - 6) + 2 ^ (n + c - 6) = 2 ^ (n + c - 5) by
        rw [show n + c - 5 = (n + c - 6) + 1 by omega, pow_succ]; ring]
      exact pow_two_add_sub_lt (by omega) rfl
    have htot_lt : mv + kh + kv < 2 ^ (n + c + 1) := by
      have h1 : 2 ^ n ≤ 2 ^ (n + c) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : kh ≤ 2 ^ (n + c) := by
        rw [heq_kh]
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ']
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmv_lt, ?_, ?_, htot_lt⟩
    · simp [hud, heq_f]
    · simpa [heq_s, heq_f, heq_mv, heq_kh] using hb.2.1
    · simpa [hud, heq_s, heq_f, heq_mv, heq_mh, heq_kv] using hb.2.2.1
    · rw [heq_kv, hfreey]
    · simp [hud, heq_kh, hfreex]
    · intro h; simp [htr] at h
    · simpa [hud] using hmh_lt
    · intro h; simp [htr] at h
  · have hn := SimRegime.nAt_ge .hh k
    dsimp only at hn
    have hmod : n % 3 = 2 := by simpa [SimRegime.mod3_def] using SimRegime.nAt_mod3 .hh k
    have hb := redGame6_bounds n c (by omega) hmod
    have he : SimRegime.hh.e = 6 := SimRegime.e_def .hh
    have hfreey : (freeProgs SimRegime.hh.e (n - 1)).length =
        2 ^ (n - 1) - 2 ^ (n - 1 - 6) := by
      rw [length_freeProgs_of_le (by omega), he]
    have hfreex : (freeProgs SimRegime.hh.e (n + c - 1)).length =
        2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 6) := by
      rw [length_freeProgs_of_le (by omega), he]
    have heq_s : s = (n - 5) / 3 := SimRegime.sOf_def .hh n
    have heq_f : f = 2 ^ c := SimRegime.fOf_def .hh c
    have heq_mv : mv = 2 ^ (n - 6) + 2 ^ (n - 6) := by simp [mv, n, simMv_def, he]
    have heq_mh : mh = 2 ^ (n + c - 6) + 2 ^ (n + c - 6) := by simp [mh, n, c, simMh_def, he]
    have heq_kv : kv = 2 ^ (n - 1) - 2 ^ (n - 1 - 6) := simKv_def .hh k
    have heq_kh : kh = 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 6) := simKh_def .hh k
    have hud : useDiag = false := SimRegime.useDiag_def .hh c
    have htr : SimRegime.hh.isTransp c = false := SimRegime.isTransp_def .hh c
    have hmv_lt : mv + kv < 2 ^ n := by
      rw [heq_mv, heq_kv, show 2 ^ (n - 6) + 2 ^ (n - 6) = 2 ^ (n - 5) by
        rw [show n - 5 = (n - 6) + 1 by omega, pow_succ]; ring]
      exact pow_two_add_sub_lt (by omega) rfl
    have hmh_lt : mh + kh < 2 ^ (n + c) := by
      rw [heq_mh, heq_kh, show 2 ^ (n + c - 6) + 2 ^ (n + c - 6) = 2 ^ (n + c - 5) by
        rw [show n + c - 5 = (n + c - 6) + 1 by omega, pow_succ]; ring]
      exact pow_two_add_sub_lt (by omega) rfl
    have htot_lt : mv + kh + kv < 2 ^ (n + c + 1) := by
      have h1 : 2 ^ n ≤ 2 ^ (n + c) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : kh ≤ 2 ^ (n + c) := by
        rw [heq_kh]
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ']
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmv_lt, ?_, ?_, htot_lt⟩
    · simp [hud, heq_f]
    · simpa [heq_s, heq_f, heq_mv, heq_kh] using hb.2.1
    · simpa [hud, heq_s, heq_f, heq_mv, heq_mh, heq_kv] using hb.2.2.1
    · rw [heq_kv, hfreey]
    · simp [hud, heq_kh, hfreex]
    · intro h; simp [htr] at h
    · simpa [hud] using hmh_lt
    · intro h; simp [htr] at h
  · have hn := SimRegime.nAt_ge .hn k
    dsimp only at hn
    have hmod : n % 3 = 1 := by simpa [SimRegime.mod3_def] using SimRegime.nAt_mod3 .hn k
    have hb := diagGame7_bounds n c (by omega) hmod
    have he : SimRegime.hn.e = 7 := SimRegime.e_def .hn
    have hfreey : (freeProgs SimRegime.hn.e (n - 1)).length =
        2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
      rw [length_freeProgs_of_le (by omega), he]
    have hfreex : (freeProgs SimRegime.hn.e (n + c - 1)).length =
        2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) := by
      rw [length_freeProgs_of_le (by omega), he]
    have heq_s : s = (n - 7) / 3 := SimRegime.sOf_def .hn n
    have heq_f : f = 2 ^ (c + 1) := SimRegime.fOf_def .hn c
    have heq_mv : mv = 2 ^ (n - 7) + 2 ^ (n - 7) := by simp [mv, n, simMv_def, he]
    have heq_mh : mh = 2 ^ (n + c - 7) + 2 ^ (n + c - 7) := by simp [mh, n, c, simMh_def, he]
    have heq_kv : kv = 78 * 2 ^ (n - 8) := simKv_def .hn k
    have heq_kh : kh = 3 * 2 ^ (n + c - 4) := simKh_def .hn k
    have hud : useDiag = true := SimRegime.useDiag_def .hn c
    have htr : SimRegime.hn.isTransp c = false := SimRegime.isTransp_def .hn c
    have hmv_lt : mv + kv < 2 ^ n := by
      have hn_eq : n = (n - 8) + 8 := by omega
      have h7_eq : n - 7 = (n - 8) + 1 := by omega
      have hpow2 : 2 ^ n = 256 * 2 ^ (n - 8) := by
        conv_lhs => rw [hn_eq, pow_add]
        ring
      have hmv2 : mv = 4 * 2 ^ (n - 8) := by rw [heq_mv, h7_eq, pow_succ]; ring
      have : 0 < 2 ^ (n - 8) := Nat.pow_pos (by decide)
      omega
    have hmh_lt : mh + kh + kv < 2 ^ (n + c) := by
      have hfree_lt : mh + (2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7)) < 2 ^ (n + c) := by
        rw [heq_mh, show 2 ^ (n + c - 7) + 2 ^ (n + c - 7) = 2 ^ (n + c - 6) by
          rw [show n + c - 6 = (n + c - 7) + 1 by omega, pow_succ]; ring]
        exact pow_two_add_sub_lt (by omega) rfl
      have hkh_kv : 3 * 2 ^ (n + c - 4) + 78 * 2 ^ (n - 8) ≤
          2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) := hb.2.2.2.1
      omega
    have htot_lt : mv + kh + kv < 2 ^ (n + c + 1) := by
      have h1 : 2 ^ n ≤ 2 ^ (n + c) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmv_lt, ?_, ?_, htot_lt⟩
    · simp [hud, heq_f]
    · simpa [heq_s, heq_f, heq_mv, heq_kh] using hb.2.1
    · simpa [hud, heq_s, heq_f, heq_mv, heq_mh, heq_kv] using hb.2.2.1
    · rw [heq_kv, hfreey]
      exact hb.2.2.2.2.1
    · simp only [hud, ↓reduceIte, hfreex, heq_kh, heq_kv]
      exact hb.2.2.2.1
    · intro h; simp [htr] at h
    · simpa [hud] using hmh_lt
    · intro h; simp [htr] at h
  · have hn := SimRegime.nAt_ge .nh k
    dsimp only at hn
    have hmod : n % 3 = 1 := by simpa [SimRegime.mod3_def] using SimRegime.nAt_mod3 .nh k
    have he : SimRegime.nh.e = 7 := SimRegime.e_def .nh
    have hfreey : (freeProgs SimRegime.nh.e (n - 1)).length =
        2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
      rw [length_freeProgs_of_le (by omega), he]
    have hfreex : (freeProgs SimRegime.nh.e (n + c - 1)).length =
        2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) := by
      rw [length_freeProgs_of_le (by omega), he]
    have heq_s : s = (n - 7) / 3 := SimRegime.sOf_def .nh n
    have heq_mv : mv = 2 ^ (n - 7) + 2 ^ (n - 7) := by simp [mv, n, simMv_def, he]
    have heq_mh : mh = 2 ^ (n + c - 7) + 2 ^ (n + c - 7) := by simp [mh, n, c, simMh_def, he]
    by_cases hc0 : c = 0
    · have hc_at : SimRegime.nh.cAt k = 0 := hc0
      have hb := diagGame7_bounds n 0 (by omega) hmod
      have heq_f : f = 2 ^ (0 + 1) := by simp [f, c, SimRegime.fOf_def, hc_at]
      have hud : useDiag = true := by simp [useDiag, c, SimRegime.useDiag_def, hc_at]
      have htr : SimRegime.nh.isTransp c = true := by simp [c, SimRegime.isTransp_def, hc_at]
      have heq_kv : kv = 78 * 2 ^ (n - 8) := by simp [kv, n, simKv_def, hc_at]
      have heq_kh : kh = 3 * 2 ^ (n + 0 - 4) := by simp [kh, n, simKh_def, hc_at]
      have hkh_kv_lt : kh + kv < 2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
        rw [heq_kh, heq_kv, show n + 0 - 4 = (n - 8) + 4 by omega,
          show n - 1 - 7 = n - 8 by omega, show n - 1 = (n - 8) + 7 by omega, pow_add, pow_add]
        have : 0 < 2 ^ (n - 8) := Nat.pow_pos (by decide)
        omega
      have hmv_lt : mv + kv < 2 ^ n := by
        have hn_eq : n = (n - 8) + 8 := by omega
        have h7_eq : n - 7 = (n - 8) + 1 := by omega
        have hpow2 : 2 ^ n = 256 * 2 ^ (n - 8) := by
          conv_lhs => rw [hn_eq, pow_add]
          ring
        have hmv2 : mv = 4 * 2 ^ (n - 8) := by rw [heq_mv, h7_eq, pow_succ]; ring
        have : 0 < 2 ^ (n - 8) := Nat.pow_pos (by decide)
        omega
      have hmv_kh_kv : mv + kh + kv < 2 ^ n := by
        have hfree_lt : mv + (2 ^ (n - 1) - 2 ^ (n - 1 - 7)) < 2 ^ n := by
          rw [heq_mv, show 2 ^ (n - 7) + 2 ^ (n - 7) = 2 ^ (n - 6) by
            rw [show n - 6 = (n - 7) + 1 by omega, pow_succ]; ring]
          exact pow_two_add_sub_lt (by omega) rfl
        omega
      have hmv_kh_kv_n1 : mv + kh + kv < 2 ^ (n + 1) :=
        lt_trans hmv_kh_kv (Nat.pow_lt_pow_right (by decide) (by omega))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmv_lt, ?_, ?_, ?_⟩
      · simp [hud, heq_f]
      · simpa [hc0, heq_s, heq_f, heq_mv, heq_kh] using hb.2.1
      · simpa [hc0, hud, heq_s, heq_f, heq_mv, heq_mh, heq_kv] using hb.2.2.1
      · rw [heq_kv, hfreey]
        exact hb.2.2.2.2.1
      · simp only [hud, ↓reduceIte]
        have hlen : (freeProgs SimRegime.nh.e
            (SimRegime.nh.nAt k + SimRegime.nh.cAt k - 1)).length =
            2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
          simpa [c, hc0, n] using hfreex
        rw [hlen]
        exact le_of_lt hkh_kv_lt
      · intro _
        have hlen : (freeProgs SimRegime.nh.e (SimRegime.nh.nAt k - 1)).length =
            2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
          simpa [n] using hfreey
        rw [hlen]
        exact hkh_kv_lt
      · simpa [hud, hc0, Nat.add_zero, heq_mh, heq_mv] using hmv_kh_kv
      · intro _; exact hmv_kh_kv_n1
      · simpa [hc0, Nat.add_zero] using hmv_kh_kv_n1
    · have hc_at : SimRegime.nh.cAt k ≠ 0 := hc0
      have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have hb := redGame7_bounds n c (by omega) hc_pos hmod
      have heq_f : f = 2 ^ c := by simp [f, c, SimRegime.fOf_def, hc_at]
      have hud : useDiag = false := by simp [useDiag, c, SimRegime.useDiag_def, hc_at]
      have htr : SimRegime.nh.isTransp c = false := by simp [c, SimRegime.isTransp_def, hc_at]
      have heq_kv : kv = 2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by simp [kv, n, simKv_def, hc_at]
      have heq_kh : kh = 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) := by
        simp [kh, n, c, simKh_def, hc_at]
      have hmv_lt : mv + kv < 2 ^ n := by
        rw [heq_mv, heq_kv, show 2 ^ (n - 7) + 2 ^ (n - 7) = 2 ^ (n - 6) by
          rw [show n - 6 = (n - 7) + 1 by omega, pow_succ]; ring]
        exact pow_two_add_sub_lt (by omega) rfl
      have hmh_lt : mh + kh < 2 ^ (n + c) := by
        rw [heq_mh, heq_kh, show 2 ^ (n + c - 7) + 2 ^ (n + c - 7) = 2 ^ (n + c - 6) by
          rw [show n + c - 6 = (n + c - 7) + 1 by omega, pow_succ]; ring]
        exact pow_two_add_sub_lt (by omega) rfl
      have htot_lt : mv + kh + kv < 2 ^ (n + c + 1) := by
        have h1 : 2 ^ n ≤ 2 ^ (n + c) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : kh ≤ 2 ^ (n + c) := by
          rw [heq_kh]
          exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
        rw [pow_succ']
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmv_lt, ?_, ?_, htot_lt⟩
      · simp [hud, heq_f]
      · simpa [heq_s, heq_f, heq_mv, heq_kh] using hb.2.1
      · simpa [hud, heq_s, heq_f, heq_mv, heq_mh, heq_kv] using hb.2.2.1
      · rw [heq_kv, hfreey]
      · simp [hud, heq_kh, hfreex]
      · intro h; simp [htr] at h
      · simpa [hud] using hmh_lt
      · intro h; simp [htr] at h

/-! ## `freshWord` and Alice Word-List Cardinality Bounds -/

theorem length_freshWord (len : ℕ) (used : List (List Bool)) :
    (freshWord len used).length = len := by
  rw [freshWord_def]
  cases h : (wordsOfLength len).find? fun w ↦ !decide (w ∈ used) with
  | none => simp [length_natAsString]
  | some w =>
    simp only [Option.getD_some]
    exact mem_wordsOfLength.mp (List.mem_of_find?_eq_some h)

theorem freshWord_mem_and_not_mem {len : ℕ} {used : List (List Bool)}
    (hlen : used.length < 2 ^ len) :
    freshWord len used ∈ wordsOfLength len ∧ freshWord len used ∉ used := by
  classical
  have hfind_ne : ((wordsOfLength len).find? fun w ↦ !decide (w ∈ used)) ≠ none := by
    intro hnone
    have hsub : (wordsOfLength len).toFinset ⊆ used.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      have hfalse := List.find?_eq_none.mp hnone w hw
      simpa using hfalse
    have hcard : 2 ^ len ≤ used.length := by
      calc 2 ^ len
          = (wordsOfLength len).length := (length_wordsOfLength len).symm
        _ = (wordsOfLength len).toFinset.card :=
            (List.toFinset_card_of_nodup (nodup_wordsOfLength len)).symm
        _ ≤ used.toFinset.card := Finset.card_le_card hsub
        _ ≤ used.length := List.toFinset_card_le used
    omega
  rcases hfind : (wordsOfLength len).find? fun w ↦ !decide (w ∈ used) with _ | w
  · exact absurd hfind hfind_ne
  · rw [freshWord_def, hfind, Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩

/-- Words produced within `t` steps by programs of `cW` of length `< bound`. -/
def aliceCWWords (cW : Nat.Partrec.Code) (bound t : ℕ) : List (List Bool) :=
  (progsLengthLt bound).filterMap fun q ↦ evalPlainStep cW q [] t

theorem aliceCWWords_def (cW : Nat.Partrec.Code) (bound t : ℕ) :
    aliceCWWords cW bound t =
      (progsLengthLt bound).filterMap fun q ↦ evalPlainStep cW q [] t := by rfl

theorem mem_aliceCWWords_mono {cW : Nat.Partrec.Code} {bound t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {w : List Bool} (hw : w ∈ aliceCWWords cW bound t₁) :
    w ∈ aliceCWWords cW bound t₂ := by
  rw [aliceCWWords_def, List.mem_filterMap] at hw ⊢
  rcases hw with ⟨q, hq, hstep⟩
  exact ⟨q, hq, evalPlainStep_mono ht hstep⟩

theorem length_aliceCWWords_le (cW : Nat.Partrec.Code) (bound t : ℕ) :
    (aliceCWWords cW bound t).length ≤ 2 ^ bound - 1 := by
  rw [aliceCWWords_def]
  exact (List.length_filterMap_le _ _).trans_eq (length_progsLengthLt bound)

/-- Words emitted with program length `< n - 7` in stream `emit`. -/
def aliceEmitWords (emit : List (List Bool × List Bool)) (n : ℕ) : List (List Bool) :=
  (emit.filter fun px ↦ decide (px.1.length < n - 7)).map Prod.snd

theorem aliceEmitWords_def (emit : List (List Bool × List Bool)) (n : ℕ) :
    aliceEmitWords emit n =
      (emit.filter fun px ↦ decide (px.1.length < n - 7)).map Prod.snd := by rfl

theorem mem_aliceEmitWords_of_prefix {emit₁ emit₂ : List (List Bool × List Bool)}
    (hpref : emit₁ <+: emit₂) {n : ℕ} {w : List Bool}
    (hw : w ∈ aliceEmitWords emit₁ n) : w ∈ aliceEmitWords emit₂ n := by
  simp only [aliceEmitWords_def, List.mem_map, List.mem_filter] at hw ⊢
  rcases hw with ⟨px, ⟨hmem, hlen⟩, rfl⟩
  exact ⟨px, ⟨hpref.mem hmem, hlen⟩, rfl⟩

theorem length_aliceEmitWords_le {emit : List (List Bool × List Bool)}
    (hnodup : (emit.map Prod.fst).Nodup) (n : ℕ) :
    (aliceEmitWords emit n).length ≤ 2 ^ (n - 7) - 1 := by
  classical
  let filt := emit.filter fun px ↦ decide (px.1.length < n - 7)
  have hsublist : filt.Sublist emit := List.filter_sublist
  have hnodup_filt : (filt.map Prod.fst).Nodup :=
    (hnodup.sublist (hsublist.map Prod.fst))
  have hsub : (filt.map Prod.fst).toFinset ⊆ stringsLengthLt (n - 7) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨px, hpx, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at hpx
    exact mem_stringsLengthLt.mpr hpx.2
  calc (aliceEmitWords emit n).length
      = filt.length := by simp [aliceEmitWords_def, filt]
    _ = (filt.map Prod.fst).length := (List.length_map Prod.fst).symm
    _ = (filt.map Prod.fst).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup_filt).symm
    _ ≤ (stringsLengthLt (n - 7)).card := Finset.card_le_card hsub
    _ = 2 ^ (n - 7) - 1 := card_stringsLengthLt (n - 7)

/-! ## Ghost Counters and Interruptible Staircase Potential -/

/-- Auxiliary ghost counters tracking Alice vs. Bob moves and Bob-emitted word lists for game
`k`. -/
structure SimGhost where
  /-- Total Alice up shifts (Case B or non-`H` `addYWord`). -/
  aliceUp : ℕ
  /-- Total Alice right shifts (Case A, `addXWord`, or transposed `addYWord`). -/
  aliceRight : ℕ
  /-- Total Bob horizontal shifts. -/
  bobHoriz : ℕ
  /-- Total Bob vertical/diagonal shifts. -/
  bobVert : ℕ
  /-- Snapshot of `bobVert` at the most recent red declaration. -/
  prevBobVert : ℕ
  /-- Snapshot of `bobHoriz` at the most recent red declaration. -/
  prevBobHoriz : ℕ
  /-- Snapshot of `aliceRight` at the most recent red declaration. -/
  prevAliceRight : ℕ
  /-- Words inserted into `xWords` by `stepBobMove`. -/
  bobXWords : List (List Bool)
  /-- Words inserted into `yWords` by `stepBobMove`. -/
  bobYWords : List (List Bool)

/-- Initial ghost counters before game `k` starts. -/
def initSimGhost : SimGhost where
  aliceUp := 0
  aliceRight := 0
  bobHoriz := 0
  bobVert := 0
  prevBobVert := 0
  prevBobHoriz := 0
  prevAliceRight := 0
  bobXWords := []
  bobYWords := []

theorem initSimGhost_def :
    initSimGhost =
      { aliceUp := 0, aliceRight := 0, bobHoriz := 0, bobVert := 0
        prevBobVert := 0, prevBobHoriz := 0, prevAliceRight := 0
        bobXWords := [], bobYWords := [] } := by rfl

/-- Interruptible horizontal potential measuring Bob horizontal shifts already "owed" when `y` lies
strictly above `yTarget = ay + (x - ax) / f + curJ`. -/
def stairPotH (f x y ax ay curJ : ℕ) : ℕ :=
  let yT := ay + (x - ax) / f + curJ
  if y ≤ yT then 0 else (y - yT) * f - (x - ax) % f

theorem stairPotH_def (f x y ax ay curJ : ℕ) :
    stairPotH f x y ax ay curJ =
      let yT := ay + (x - ax) / f + curJ
      if y ≤ yT then 0 else (y - yT) * f - (x - ax) % f := by rfl

theorem stairPotH_eq_zero_of_le {f x y ax ay curJ : ℕ}
    (h : y ≤ ay + (x - ax) / f + curJ) :
    stairPotH f x y ax ay curJ = 0 := by
  simp [stairPotH_def, h]

private lemma add_one_div_mod {i f : ℕ} (hf : 0 < f) :
    ((i + 1) / f = i / f ∧ (i + 1) % f = i % f + 1) ∨
      ((i + 1) / f = i / f + 1 ∧ (i + 1) % f = 0 ∧ i % f + 1 = f) := by
  have hmod_lt : i % f < f := Nat.mod_lt i hf
  have hdm : f * (i / f) + i % f = i := Nat.div_add_mod i f
  by_cases hwrap : i % f + 1 = f
  · right
    have hmul : i + 1 = (i / f + 1) * f := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ f]
      omega
    exact ⟨by rw [hmul, Nat.mul_div_left _ hf], by rw [hmul, Nat.mul_mod_left], hwrap⟩
  · left
    have hrem : i % f + 1 < f := by omega
    have h1 : i + 1 = f * (i / f) + (i % f + 1) := by omega
    exact ⟨by rw [h1, Nat.mul_add_div hf, Nat.div_eq_of_lt hrem, Nat.add_zero],
      by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]⟩

theorem stairPotH_aliceRight {f x y ax ay curJ : ℕ} (hf : 0 < f) (hax : ax ≤ x) :
    stairPotH f (x + 1) y ax ay curJ ≤ stairPotH f x y ax ay curJ := by
  rw [stairPotH_def, stairPotH_def]
  dsimp only
  have hsub : x + 1 - ax = (x - ax) + 1 := by omega
  rw [hsub]
  rcases add_one_div_mod hf (i := x - ax) with ⟨hd, hm⟩ | ⟨hd, hm, hwrap⟩
  · rw [hd, hm]
    split_ifs with h1
    · exact Nat.zero_le _
    · omega
  · rw [hd, hm]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · have hmul : (y - (ay + ((x - ax) / f + 1) + curJ)) * f + f =
          (y - (ay + (x - ax) / f + curJ)) * f := by
        rw [show y - (ay + (x - ax) / f + curJ) =
          (y - (ay + ((x - ax) / f + 1) + curJ)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hm' := Nat.mod_lt (x - ax) hf
      omega

theorem stairPotH_aliceUp (f x y ax ay curJ : ℕ) :
    stairPotH f x (y + 1) ax ay curJ ≤ stairPotH f x y ax ay curJ + f := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [stairPotH_def]
  · have hpos : 0 < f := Nat.pos_of_ne_zero hf0
    rw [stairPotH_def, stairPotH_def]
    dsimp only
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have hy1 : y + 1 - (ay + (x - ax) / f + curJ) = 1 := by omega
      rw [hy1, Nat.one_mul, Nat.zero_add]
      exact Nat.sub_le _ _
    · rw [show y + 1 - (ay + (x - ax) / f + curJ) =
        (y - (ay + (x - ax) / f + curJ)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have : (x - ax) % f ≤ (y - (ay + (x - ax) / f + curJ)) * f := by
        have hm' := Nat.mod_lt (x - ax) hpos
        have hge : 1 ≤ y - (ay + (x - ax) / f + curJ) := by omega
        calc (x - ax) % f ≤ f := le_of_lt hm'
          _ ≤ (y - (ay + (x - ax) / f + curJ)) * f := Nat.le_mul_of_pos_left f hge
      omega

theorem stairPotH_bobRight_of_lt {f x y ax ay curJ : ℕ} (hf : 0 < f) (hax : ax ≤ x)
    (hlt : ay + (x - ax) / f + curJ < y) :
    1 + stairPotH f (x + 1) y ax ay curJ = stairPotH f x y ax ay curJ := by
  rw [stairPotH_def, stairPotH_def]
  dsimp only
  have hsub : x + 1 - ax = (x - ax) + 1 := by omega
  rw [hsub]
  have hnot : ¬ y ≤ ay + (x - ax) / f + curJ := by omega
  rcases add_one_div_mod hf (i := x - ax) with ⟨hd, hm⟩ | ⟨hd, hm, hwrap⟩
  · rw [hd, hm]
    simp only [hnot, ↓reduceIte]
    have hm1 : (x - ax) % f + 1 < f := by
      have hmlt := Nat.mod_lt (x - ax) hf
      by_contra hge
      have hwr : (x - ax) % f + 1 = f := by omega
      have hdm : f * ((x - ax) / f) + (x - ax) % f = x - ax := Nat.div_add_mod (x - ax) f
      have hmul : (x - ax) + 1 = ((x - ax) / f + 1) * f := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ f]
        omega
      have hdiv : ((x - ax) + 1) / f = (x - ax) / f + 1 := by rw [hmul, Nat.mul_div_left _ hf]
      omega
    have hle : (x - ax) % f + 1 ≤ (y - (ay + (x - ax) / f + curJ)) * f := by
      have : 1 ≤ y - (ay + (x - ax) / f + curJ) := by omega
      calc (x - ax) % f + 1 ≤ f := le_of_lt hm1
        _ ≤ _ := Nat.le_mul_of_pos_left f this
    omega
  · rw [hd, hm]
    simp only [hnot, ↓reduceIte]
    have hmod_le : (x - ax) % f ≤ (y - (ay + (x - ax) / f + curJ)) * f := by
      have h1 : 1 ≤ y - (ay + (x - ax) / f + curJ) := by omega
      have : (x - ax) % f ≤ f := le_of_lt (Nat.mod_lt _ hf)
      exact this.trans (Nat.le_mul_of_pos_left f h1)
    split_ifs with h1
    · have hy : y - (ay + (x - ax) / f + curJ) = 1 := by omega
      rw [hy, Nat.one_mul]
      omega
    · have hy_mul : (y - (ay + (x - ax) / f + curJ)) * f =
          (y - (ay + ((x - ax) / f + 1) + curJ)) * f + f := by
        rw [show y - (ay + (x - ax) / f + curJ) =
          (y - (ay + ((x - ax) / f + 1) + curJ)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega

theorem stairPotH_bobVert {f x y ax ay curJ dx : ℕ} (hax : ax ≤ x)
    (hlt : y < ay + (x - ax) / f + curJ) :
    y + 1 ≤ ay + (x + dx - ax) / f + curJ := by
  have hdiv : (x - ax) / f ≤ (x + dx - ax) / f := Nat.div_le_div_right (by omega)
  omega

theorem bobVert_step_of_decl {useDiag : Bool} {f Δ declCount : ℕ}
    {ax xPos bobHoriz bobVert aliceRight prevBobVert prevBobHoriz prevAliceRight curJ : ℕ}
    (hf : (if useDiag then 1 else 0) < f)
    (hdecl_pos : 0 < declCount)
    (hcurJ_lt : curJ < Δ)
    (hpos1 : xPos = aliceRight + bobHoriz + (if useDiag then bobVert else 0))
    (hax_le : ax ≤ xPos)
    (hbv_ge : prevBobVert ≤ bobVert)
    (hbh_ge : prevBobHoriz ≤ bobHoriz)
    (har_ge : prevAliceRight ≤ aliceRight)
    (hprev_vert : prevBobVert ≤
      ((if useDiag then 2 else 1) * (prevBobHoriz + prevAliceRight)) / f +
        (if useDiag then 2 else 1) * ((declCount - 1) * (Δ - 1)))
    (hax_eq : ax = prevBobHoriz + prevAliceRight + (if useDiag then prevBobVert else 0))
    (hbv_diff : bobVert - prevBobVert ≤ (xPos - ax) / f + curJ) :
    bobVert ≤ ((if useDiag then 2 else 1) * (bobHoriz + aliceRight)) / f +
      (if useDiag then 2 else 1) * (declCount * (Δ - 1)) := by
  have hf0 : 0 < f := by cases useDiag <;> omega
  have hmul_le : (declCount - 1) * (Δ - 1) + curJ ≤ declCount * (Δ - 1) := by
    calc (declCount - 1) * (Δ - 1) + curJ
        ≤ (declCount - 1) * (Δ - 1) + 1 * (Δ - 1) := by omega
      _ = ((declCount - 1) + 1) * (Δ - 1) := (Nat.add_mul _ _ _).symm
      _ = declCount * (Δ - 1) := by rw [Nat.sub_add_cancel hdecl_pos]
  cases useDiag
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.add_zero]
      at hprev_vert hpos1 hax_eq ⊢
    have hdiv_le : (prevBobHoriz + prevAliceRight) / f + (xPos - ax) / f ≤
        (bobHoriz + aliceRight) / f := by
      calc (prevBobHoriz + prevAliceRight) / f + (xPos - ax) / f
          ≤ (prevBobHoriz + prevAliceRight + (xPos - ax)) / f := div_add_div_le_div _ _ f hf0
        _ = (bobHoriz + aliceRight) / f := by
              rw [show prevBobHoriz + prevAliceRight + (xPos - ax) = bobHoriz + aliceRight by omega]
    omega
  · simp only [↓reduceIte] at hf hprev_vert hpos1 hax_eq ⊢
    set δV := bobVert - prevBobVert
    set δH := bobHoriz - prevBobHoriz
    set δA := aliceRight - prevAliceRight
    have hi_eq : xPos - ax = δH + δV + δA := by dsimp [δV, δH, δA]; omega
    have hstep : δV ≤ (2 * (δH + δA)) / f + 2 * curJ := diag_step_bound hf (hi_eq ▸ hbv_diff)
    have hdiv_le : (2 * (prevBobHoriz + prevAliceRight)) / f + (2 * (δH + δA)) / f ≤
        (2 * (bobHoriz + aliceRight)) / f := by
      calc (2 * (prevBobHoriz + prevAliceRight)) / f + (2 * (δH + δA)) / f
          ≤ (2 * (prevBobHoriz + prevAliceRight) + 2 * (δH + δA)) / f :=
            div_add_div_le_div _ _ f hf0
        _ = (2 * (bobHoriz + aliceRight)) / f := by
            rw [show 2 * (prevBobHoriz + prevAliceRight) + 2 * (δH + δA) =
              2 * (bobHoriz + aliceRight) by dsimp [δH, δA]; omega]
    omega

end Papers.arxiv_2307_04530
