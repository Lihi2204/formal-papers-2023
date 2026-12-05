module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.TwoWayDFT
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.TakeDrop

/-!
# Prefix Regular Lookahead Elimination for Two-Way Transducers

This module proves that every total deterministic two-way finite transducer with prefix DFA
lookahead (`Prefix2DFT`) can be simulated with identical origin-tracked outputs by a plain
`TwoWayDFT`. The proof proceeds by induction on the state cardinality `Fintype.card QL`, peeling
off a permutation-reset DFA that avoids the true DFA state at every position.

## Main results

* `Papers.arxiv_2301_09234.Prefix2DFT.exists_twoWayDFT_of_isPermReset`: elimination of a
  permutation-reset prefix DFA.
* `Papers.arxiv_2301_09234.Prefix2DFT.exists_twoWayDFT`: elimination of an arbitrary finite
  prefix DFA while preserving exact origins.
-/

public section

namespace Papers.arxiv_2301_09234

namespace Prefix2DFT

variable {Q QL Γ Δ : Type*}

/-- **Permutation-Reset Elimination**: Any `Prefix2DFT` whose lookahead DFA is permutation-reset
can be simulated with identical origin-tracked outputs by a plain `TwoWayDFT`. -/
theorem exists_twoWayDFT_of_isPermReset [Finite Q] [Finite QL]
    (T : Prefix2DFT Q QL Γ Δ) (hpr : T.look.IsPermReset) (htot : T.IsTotal) :
    ∃ (Q' : Type) (_ : Fintype Q') (U : TwoWayDFT Q' Γ Δ),
      U.IsTotal ∧ ∀ w k res, T.runAux w k (T.start, 0) = some res → U.evalOrigin w = res := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  let isPerm (c : Γ) : Bool := decide (Function.Bijective (fun q => T.look.step q c))
  let permOf (c : Γ) (hc : isPerm c = true) : Equiv.Perm QL :=
    Equiv.ofBijective (fun q => T.look.step q c) (of_decide_eq_true hc)
  have hreset : ∀ c, isPerm c = false → ∃ r : QL, ∀ q, T.look.step q c = r := by
    intro c hc
    have hnb : ¬ Function.Bijective (fun q => T.look.step q c) := of_decide_eq_false hc
    exact (hpr c).resolve_left hnb
  let resetVal (c : Γ) (hc : isPerm c = false) : QL := (hreset c hc).choose
  have hresetVal (c : Γ) (hc : isPerm c = false) (q : QL) :
      T.look.step q c = resetVal c hc := (hreset c hc).choose_spec q
  let S := (Q × QL) ⊕ (Q × QL) ⊕ (Q × Equiv.Perm QL) ⊕ (Q × QL)
  let normal (q : Q) (a : QL) : S := Sum.inl (q, a)
  let arriveL (q : Q) (a : QL) : S := Sum.inr (Sum.inl (q, a))
  let scanL (q : Q) (π : Equiv.Perm QL) : S := Sum.inr (Sum.inr (Sum.inl (q, π)))
  let retR (q : Q) (a : QL) : S := Sum.inr (Sum.inr (Sum.inr (q, a)))
  let U : TwoWayDFT S Γ Δ :=
    { start := normal T.start T.look.start
      deltaLeft := fun s =>
        match s with
        | .inl (q, _) =>
          match T.deltaLeft q with
          | .halt => .halt
          | .step q' .left => .halt
          | .step q' .stay => .step (normal q' T.look.start) .stay
          | .step q' .right => .step (normal q' T.look.start) .right
        | .inr (.inl (q, _)) => .step (normal q T.look.start) .stay
        | .inr (.inr (.inl (q, π))) => .step (retR q (π T.look.start)) .right
        | .inr (.inr (.inr _)) => .halt
      deltaSym := fun s c =>
        match s with
        | .inl (q, a) =>
          match T.deltaSym q c a with
          | .halt => .halt
          | .step q' .stay out => .step (normal q' a) .stay out
          | .step q' .right out => .step (normal q' (T.look.step a c)) .right out
          | .step q' .left out => .step (arriveL q' a) .left out
        | .inr (.inl (q, a)) =>
          if hc : isPerm c = true then
            .step (normal q ((permOf c hc).symm a)) .stay []
          else
            .step (scanL q (Equiv.refl QL)) .left []
        | .inr (.inr (.inl (q, π))) =>
          if hc : isPerm c = true then
            .step (scanL q ((permOf c hc).trans π)) .left []
          else
            let hcf : isPerm c = false := Bool.eq_false_iff.2 hc
            .step (retR q (π (resetVal c hcf))) .right []
        | .inr (.inr (.inr (q, a))) =>
          if isPerm c = true then
            .step (retR q a) .right []
          else
            .step (normal q a) .stay []
      deltaRight := fun s =>
        match s with
        | .inl (q, a) =>
          match T.deltaRight q a with
          | .halt => .halt
          | .step q' .right => .halt
          | .step q' .stay => .step (normal q' a) .stay
          | .step q' .left => .step (arriveL q' a) .left
        | _ => .halt }
  have hretR : ∀ (w : List Γ) (q : Q) (a : QL) (j : ℕ) (hj : j < w.length)
      (hresj : isPerm w[j] = false) {k : ℕ} {res : List (Δ × Fin w.length)},
      U.runAux w k (normal q a, ⟨j + 1, by omega⟩) = some res →
      ∀ (d m : ℕ) (hm : m ≤ j), j - m = d →
      (∀ t, m ≤ t → (ht : t < j) → isPerm (w[t]'(by omega)) = true) →
      ∃ k', U.runAux w k' (retR q a, ⟨m + 1, by omega⟩) = some res := by
    intro w q a j hj hresj k res hrun d
    induction d with
    | zero =>
      intro m hm hd _
      have hmj : m = j := by omega
      subst hmj
      let jm : Fin w.length := ⟨m, hj⟩
      have hst : U.stepCfg w (retR q a, ⟨jm.1 + 1, by omega⟩) =
          some (normal q a, ⟨m + 1, by omega⟩, []) := by
        rw [U.stepCfg_sym]
        have hds : U.deltaSym (retR q a) w[jm] = .step (normal q a) .stay [] := by
          simp [U, retR, jm, hresj]
        rw [hds]; dsimp only; rw [movePos_stay]; rfl
      refine ⟨k + 1, ?_⟩
      change U.runAux w (k + 1) (retR q a, ⟨jm.1 + 1, by omega⟩) = some res
      rw [TwoWayDFT.runAux_succ, hst]; simp [hrun]
    | succ d ih =>
      intro m hm hd hperm
      have hlt : m < j := by omega
      have hpm : isPerm (w[m]'(by omega)) = true := hperm m (le_refl m) hlt
      obtain ⟨k', hk'⟩ := ih (m + 1) (by omega) (by omega)
        (fun t ht1 ht2 => hperm t (by omega) ht2)
      let jm : Fin w.length := ⟨m, by omega⟩
      have hst : U.stepCfg w (retR q a, ⟨jm.1 + 1, by omega⟩) =
          some (retR q a, ⟨m + 1 + 1, by omega⟩, []) := by
        rw [U.stepCfg_sym]
        have hds : U.deltaSym (retR q a) w[jm] = .step (retR q a) .right [] := by
          simp [U, retR, jm, hpm]
        rw [hds]; dsimp only
        rw [movePos_right_of_lt (show jm.1 + 1 + 1 < w.length + 2 by simp [jm]; omega)]
        rfl
      refine ⟨k' + 1, ?_⟩
      change U.runAux w (k' + 1) (retR q a, ⟨jm.1 + 1, by omega⟩) = some res
      rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
  have hscanL : ∀ (w : List Γ) (q : Q) (j : ℕ) (hj : j < w.length)
      (hresj : isPerm w[j] = false) {k : ℕ} {res : List (Δ × Fin w.length)},
      U.runAux w k (normal q (T.look.run (w.take j)), ⟨j + 1, by omega⟩) = some res →
      ∀ (r : ℕ) (hr : r ≤ j) (π : Equiv.Perm QL),
      (∀ t, r ≤ t → (ht : t < j) → isPerm (w[t]'(by omega)) = true) →
      π (T.look.run (w.take r)) = T.look.run (w.take j) →
      ∃ k', U.runAux w k' (scanL q π, ⟨r, by omega⟩) = some res := by
    intro w q j hj hresj k res hrun r
    induction r with
    | zero =>
      intro _ π hperm hπ
      have ha : π T.look.start = T.look.run (w.take j) := by simpa using hπ
      obtain ⟨k', hk'⟩ := hretR w q (T.look.run (w.take j)) j hj hresj hrun j 0
        (Nat.zero_le j) (by omega) hperm
      have h0 : (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 := rfl
      have hst : U.stepCfg w (scanL q π, 0) =
          some (retR q (T.look.run (w.take j)), ⟨1, by omega⟩, []) := by
        rw [U.stepCfg_left]
        have hdl : U.deltaLeft (scanL q π) = .step (retR q (T.look.run (w.take j))) .right := by
          simp [U, scanL, ha]
        rw [hdl]; dsimp only
        rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)]; rfl
      refine ⟨k' + 1, ?_⟩
      rw [h0, TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hk']; rfl
    | succ r ih =>
      intro hr π hperm hπ
      have hrlt : r < w.length := by omega
      let jr : Fin w.length := ⟨r, hrlt⟩
      by_cases hpr_r : isPerm w[r] = true
      · have hπ' : ((permOf w[r] hpr_r).trans π) (T.look.run (w.take r)) =
            T.look.run (w.take j) := by
          simp only [Equiv.trans_apply, permOf, Equiv.ofBijective_apply]
          rw [← T.look.run_append_singleton, ← list_take_succ_eq w hrlt, hπ]
        have hperm' : ∀ t, r ≤ t → (ht : t < j) → isPerm (w[t]'(by omega)) = true := by
          intro t ht1 ht2
          rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt'
          · exact hpr_r
          · exact hperm t hlt' ht2
        obtain ⟨k', hk'⟩ := ih (by omega) ((permOf w[r] hpr_r).trans π) hperm' hπ'
        have hst : U.stepCfg w (scanL q π, ⟨jr.1 + 1, by omega⟩) =
            some (scanL q ((permOf w[r] hpr_r).trans π), ⟨r, by omega⟩, []) := by
          rw [U.stepCfg_sym]
          have hds : U.deltaSym (scanL q π) w[jr] =
              .step (scanL q ((permOf w[r] hpr_r).trans π)) .left [] := by
            simp [U, scanL, jr, hpr_r]
          rw [hds]; dsimp only
          rw [movePos_left_of_pos (show 0 < jr.1 + 1 by omega)]
          simp [jr]
        refine ⟨k' + 1, ?_⟩
        change U.runAux w (k' + 1) (scanL q π, ⟨jr.1 + 1, by omega⟩) = some res
        rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
      · have hrf : isPerm w[r] = false := Bool.eq_false_iff.2 hpr_r
        have hval : π (resetVal w[r] hrf) = T.look.run (w.take j) := by
          rw [list_take_succ_eq w hrlt, SimpleDFA.run_append_singleton, hresetVal w[r] hrf] at hπ
          exact hπ
        obtain ⟨k', hk'⟩ := hretR w q (T.look.run (w.take j)) j hj hresj hrun (j - (r + 1)) (r + 1)
          hr rfl hperm
        have hst : U.stepCfg w (scanL q π, ⟨jr.1 + 1, by omega⟩) =
            some (retR q (T.look.run (w.take j)), ⟨r + 1 + 1, by omega⟩, []) := by
          rw [U.stepCfg_sym]
          have hds : U.deltaSym (scanL q π) w[jr] =
              .step (retR q (T.look.run (w.take j))) .right [] := by
            simp [U, scanL, jr, hpr_r, hval]
          rw [hds]; dsimp only
          rw [movePos_right_of_lt (show jr.1 + 1 + 1 < w.length + 2 by simp [jr]; omega)]
          rfl
        refine ⟨k' + 1, ?_⟩
        change U.runAux w (k' + 1) (scanL q π, ⟨jr.1 + 1, by omega⟩) = some res
        rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
  have harriveL : ∀ (w : List Γ) (q : Q) (i : ℕ) (hi : i + 1 < w.length + 2)
      {k : ℕ} {res : List (Δ × Fin w.length)},
      U.runAux w k (normal q (T.look.stateAt w ⟨i, by omega⟩), ⟨i, by omega⟩) = some res →
      ∃ k', U.runAux w k' (arriveL q (T.look.stateAt w ⟨i + 1, hi⟩), ⟨i, by omega⟩) = some res := by
    intro w q i hi k res hrun
    cases i with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 := rfl
      have hst : U.stepCfg w (arriveL q (T.look.stateAt w ⟨1, hi⟩), 0) =
          some (normal q T.look.start, 0, []) := by
        rw [U.stepCfg_left]
        have hdl : U.deltaLeft (arriveL q (T.look.stateAt w ⟨1, hi⟩)) =
            .step (normal q T.look.start) .stay := rfl
        rw [hdl]; dsimp only; rw [movePos_stay]; rfl
      refine ⟨k + 1, ?_⟩
      rw [h0, TwoWayDFT.runAux_succ, hst]
      simpa [h0, SimpleDFA.stateAt_zero] using hrun
    | succ j =>
      have hj : j < w.length := by omega
      let jj : Fin w.length := ⟨j, hj⟩
      have hsucc : T.look.stateAt w ⟨j + 2, hi⟩ =
          T.look.step (T.look.stateAt w ⟨j + 1, by omega⟩) w[j] :=
        T.look.stateAt_succ_of_lt w hj
      by_cases hpj : isPerm w[j] = true
      · have hinv : (permOf w[j] hpj).symm (T.look.stateAt w ⟨j + 2, hi⟩) =
            T.look.stateAt w ⟨j + 1, by omega⟩ := by
          rw [hsucc]
          exact (permOf w[j] hpj).symm_apply_apply _
        have hst : U.stepCfg w (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩), ⟨jj.1 + 1, by omega⟩) =
            some (normal q (T.look.stateAt w ⟨j + 1, by omega⟩), ⟨j + 1, by omega⟩, []) := by
          rw [U.stepCfg_sym]
          have hds : U.deltaSym (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩)) w[jj] =
              .step (normal q (T.look.stateAt w ⟨j + 1, by omega⟩)) .stay [] := by
            simp [U, arriveL, jj, hpj, hinv]
          rw [hds]; dsimp only; rw [movePos_stay]; rfl
        refine ⟨k + 1, ?_⟩
        change U.runAux w (k + 1)
          (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩), ⟨jj.1 + 1, by omega⟩) = some res
        rw [TwoWayDFT.runAux_succ, hst]; simp [hrun]
      · have hrf : isPerm w[j] = false := Bool.eq_false_iff.2 hpj
        have hstj : T.look.stateAt w ⟨j + 1, by omega⟩ = T.look.run (w.take j) := by
          simp [SimpleDFA.stateAt_eq_ite]
        rw [hstj] at hrun
        obtain ⟨k', hk'⟩ := hscanL w q j hj hrf hrun j (le_refl j) (Equiv.refl QL)
          (fun t ht1 ht2 => by omega) rfl
        have hst : U.stepCfg w (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩), ⟨jj.1 + 1, by omega⟩) =
            some (scanL q (Equiv.refl QL), ⟨j, by omega⟩, []) := by
          rw [U.stepCfg_sym]
          have hds : U.deltaSym (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩)) w[jj] =
              .step (scanL q (Equiv.refl QL)) .left [] := by
            simp [U, arriveL, jj, hpj]
          rw [hds]; dsimp only
          rw [movePos_left_of_pos (show 0 < jj.1 + 1 by omega)]
          simp [jj]
        refine ⟨k' + 1, ?_⟩
        change U.runAux w (k' + 1)
          (arriveL q (T.look.stateAt w ⟨j + 2, hi⟩), ⟨jj.1 + 1, by omega⟩) = some res
        rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T.runAux w k (q, p) = some res →
      ∃ k', U.runAux w k' (normal q (T.look.stateAt w p), p) = some res := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [Prefix2DFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [Prefix2DFT.runAux_succ] at h
      by_cases h0 : p.1 = 0
      · have hp0 : p = 0 := Fin.ext h0
        subst hp0
        rw [T.stepCfg_left] at h
        cases hd : T.deltaLeft q with
        | halt =>
          rw [hd] at h; cases h
          refine ⟨1, ?_⟩
          have hst : U.stepCfg w (normal q (T.look.stateAt w 0), 0) = none := by
            rw [U.stepCfg_left]; simp [U, normal, hd]
          rw [TwoWayDFT.runAux_succ, hst]
        | step q' m =>
          rw [hd] at h; dsimp only at h
          cases m with
          | left =>
            rw [movePos_left_zero] at h; cases h
            refine ⟨1, ?_⟩
            have hst : U.stepCfg w (normal q (T.look.stateAt w 0), 0) = none := by
              rw [U.stepCfg_left]; simp [U, normal, hd]
            rw [TwoWayDFT.runAux_succ, hst]
          | stay =>
            rw [movePos_stay] at h
            simp only [Option.map_some, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hk'⟩ := ih q' 0 res' hres'
            have hst : U.stepCfg w (normal q (T.look.stateAt w 0), 0) =
                some (normal q' T.look.start, 0, []) := by
              rw [U.stepCfg_left]
              have hdl : U.deltaLeft (normal q (T.look.stateAt w 0)) =
                  .step (normal q' T.look.start) .stay := by simp [U, normal, hd]
              rw [hdl]; dsimp only; rw [movePos_stay]; rfl
            refine ⟨k' + 1, ?_⟩
            rw [TwoWayDFT.runAux_succ, hst]
            simpa [SimpleDFA.stateAt_zero] using hk'
          | right =>
            rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)] at h
            simp only [Option.map_some, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hk'⟩ := ih q' ⟨1, by omega⟩ res' hres'
            rw [SimpleDFA.stateAt_one] at hk'
            have hst : U.stepCfg w (normal q (T.look.stateAt w 0), 0) =
                some (normal q' T.look.start, ⟨1, by omega⟩, []) := by
              rw [U.stepCfg_left]
              have hdl : U.deltaLeft (normal q (T.look.stateAt w 0)) =
                  .step (normal q' T.look.start) .right := by simp [U, normal, hd]
              rw [hdl]; dsimp only
              rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)]; rfl
            refine ⟨k' + 1, ?_⟩
            rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hk']; rfl
      · by_cases h1 : p.1 ≤ w.length
        · obtain ⟨j, hp_eq⟩ : ∃ j : Fin w.length,
              p = ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ :=
            ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
          subst hp_eq
          rw [T.stepCfg_sym] at h
          cases hd : T.deltaSym q w[j] (T.look.stateAt w ⟨j.1 + 1, by omega⟩) with
          | halt =>
            rw [hd] at h; cases h
            refine ⟨1, ?_⟩
            have hst : U.stepCfg w (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                ⟨j.1 + 1, by omega⟩) = none := by
              rw [U.stepCfg_sym]
              have hds : U.deltaSym (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) w[j] =
                  .halt := by dsimp only [U, normal]; rw [hd]
              rw [hds]
            rw [TwoWayDFT.runAux_succ, hst]
          | step q' m out =>
            rw [hd] at h; dsimp only at h
            cases m with
            | stay =>
              rw [movePos_stay] at h
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q' ⟨j.1 + 1, by omega⟩ res' hres'
              have hst : U.stepCfg w (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                  ⟨j.1 + 1, by omega⟩) =
                  some (normal q' (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                    ⟨j.1 + 1, by omega⟩, out.map (·, j)) := by
                rw [U.stepCfg_sym]
                have hds : U.deltaSym (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) w[j] =
                    .step (normal q' (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) .stay out := by
                  dsimp only [U, normal]; rw [hd]
                rw [hds]; dsimp only; rw [movePos_stay]; rfl
              refine ⟨k' + 1, ?_⟩
              rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
            | right =>
              rw [movePos_right_of_lt (show j.1 + 1 + 1 < w.length + 2 by omega)] at h
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q' ⟨j.1 + 2, by omega⟩ res' hres'
              rw [T.look.stateAt_succ_of_lt w j.isLt] at hk'
              have hst : U.stepCfg w (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                  ⟨j.1 + 1, by omega⟩) =
                  some (normal q' (T.look.step (T.look.stateAt w ⟨j.1 + 1, by omega⟩) w[j]),
                    ⟨j.1 + 2, by omega⟩, out.map (·, j)) := by
                rw [U.stepCfg_sym]
                have hds : U.deltaSym (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) w[j] =
                    .step (normal q' (T.look.step (T.look.stateAt w ⟨j.1 + 1, by omega⟩) w[j]))
                      .right out := by
                  dsimp only [U, normal]; rw [hd]
                rw [hds]; dsimp only
                rw [movePos_right_of_lt (show j.1 + 1 + 1 < w.length + 2 by omega)]; rfl
              refine ⟨k' + 1, ?_⟩
              rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
            | left =>
              rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)] at h
              simp only [Nat.add_sub_cancel, Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q' ⟨j.1, by omega⟩ res' hres'
              obtain ⟨k'', hk''⟩ := harriveL w q' j.1 (by omega) hk'
              have hst : U.stepCfg w (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                  ⟨j.1 + 1, by omega⟩) =
                  some (arriveL q' (T.look.stateAt w ⟨j.1 + 1, by omega⟩),
                    ⟨j.1, by omega⟩, out.map (·, j)) := by
                rw [U.stepCfg_sym]
                have hds : U.deltaSym (normal q (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) w[j] =
                    .step (arriveL q' (T.look.stateAt w ⟨j.1 + 1, by omega⟩)) .left out := by
                  dsimp only [U, normal]; rw [hd]
                rw [hds]; dsimp only
                rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)]; simp
              refine ⟨k'' + 1, ?_⟩
              rw [TwoWayDFT.runAux_succ, hst]; simp [hk'']
        · have hp_last : p = Fin.last (w.length + 1) :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          subst hp_last
          rw [T.stepCfg_right] at h
          cases hd : T.deltaRight q (T.look.stateAt w (Fin.last (w.length + 1))) with
          | halt =>
            rw [hd] at h; cases h
            refine ⟨1, ?_⟩
            have hst : U.stepCfg w (normal q (T.look.stateAt w (Fin.last (w.length + 1))),
                Fin.last (w.length + 1)) = none := by
              rw [U.stepCfg_right]; simp [U, normal, hd]
            rw [TwoWayDFT.runAux_succ, hst]
          | step q' m =>
            rw [hd] at h; dsimp only at h
            cases m with
            | right =>
              rw [movePos_right_last] at h; cases h
              refine ⟨1, ?_⟩
              have hst : U.stepCfg w (normal q (T.look.stateAt w (Fin.last (w.length + 1))),
                  Fin.last (w.length + 1)) = none := by
                rw [U.stepCfg_right]; simp [U, normal, hd]
              rw [TwoWayDFT.runAux_succ, hst]
            | stay =>
              rw [movePos_stay] at h
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q' (Fin.last (w.length + 1)) res' hres'
              have hst : U.stepCfg w (normal q (T.look.stateAt w (Fin.last (w.length + 1))),
                  Fin.last (w.length + 1)) =
                  some (normal q' (T.look.stateAt w (Fin.last (w.length + 1))),
                    Fin.last (w.length + 1), []) := by
                rw [U.stepCfg_right]
                have hdr : U.deltaRight (normal q (T.look.stateAt w (Fin.last (w.length + 1)))) =
                    .step (normal q' (T.look.stateAt w (Fin.last (w.length + 1)))) .stay := by
                  simp [U, normal, hd]
                rw [hdr]; dsimp only; rw [movePos_stay]; rfl
              refine ⟨k' + 1, ?_⟩
              rw [TwoWayDFT.runAux_succ, hst]; simp [hk']
            | left =>
              rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)] at h
              simp only [Fin.val_last, Nat.add_sub_cancel, Option.map_some,
                Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q' ⟨w.length, by omega⟩ res' hres'
              obtain ⟨k'', hk''⟩ := harriveL w q' w.length (by omega) hk'
              have hlast_eq : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) =
                  Fin.last (w.length + 1) := Fin.ext rfl
              rw [hlast_eq] at hk''
              have hst : U.stepCfg w (normal q (T.look.stateAt w (Fin.last (w.length + 1))),
                  Fin.last (w.length + 1)) =
                  some (arriveL q' (T.look.stateAt w (Fin.last (w.length + 1))),
                    ⟨w.length, by omega⟩, []) := by
                rw [U.stepCfg_right]
                have hdr : U.deltaRight (normal q (T.look.stateAt w (Fin.last (w.length + 1)))) =
                    .step (arriveL q' (T.look.stateAt w (Fin.last (w.length + 1)))) .left := by
                  simp [U, normal, hd]
                rw [hdr]; dsimp only
                rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]; simp
              refine ⟨k'' + 1, ?_⟩
              rw [TwoWayDFT.runAux_succ, hst]; simp [hk'']
  let e := Fintype.equivFin S
  let U0 : TwoWayDFT (Fin (Fintype.card S)) Γ Δ :=
    { start := e U.start
      deltaLeft := fun q =>
        match U.deltaLeft (e.symm q) with
        | .halt => .halt
        | .step q' m => .step (e q') m
      deltaSym := fun q c =>
        match U.deltaSym (e.symm q) c with
        | .halt => .halt
        | .step q' m out => .step (e q') m out
      deltaRight := fun q =>
        match U.deltaRight (e.symm q) with
        | .halt => .halt
        | .step q' m => .step (e q') m }
  have hU0 : ∀ w k s p, U0.runAux w k (e s, p) = U.runAux w k (s, p) := by
    intro w k
    induction k with
    | zero => intro s p; rfl
    | succ k ih =>
      intro s p
      rw [TwoWayDFT.runAux_succ, TwoWayDFT.runAux_succ]
      have hst : U0.stepCfg w (e s, p) =
          (U.stepCfg w (s, p)).map fun r => (e r.1, r.2.1, r.2.2) := by
        by_cases h0 : p.1 = 0
        · have hp0 : p = 0 := Fin.ext h0; subst hp0
          rw [U0.stepCfg_left, U.stepCfg_left]
          have hdl : U0.deltaLeft (e s) =
              match U.deltaLeft s with
              | .halt => .halt
              | .step q' m => .step (e q') m := by simp [U0]
          rw [hdl]
          cases U.deltaLeft s with
          | halt => rfl
          | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
        · by_cases h1 : p.1 ≤ w.length
          · obtain ⟨j, hp_eq⟩ : ∃ j : Fin w.length,
                p = ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ :=
              ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
            subst hp_eq
            rw [U0.stepCfg_sym, U.stepCfg_sym]
            have hds : U0.deltaSym (e s) w[j] =
                match U.deltaSym s w[j] with
                | .halt => .halt
                | .step q' m out => .step (e q') m out := by simp [U0]
            rw [hds]
            cases U.deltaSym s w[j] with
            | halt => rfl
            | step q' m out =>
              dsimp only; cases movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl
          · have hp_last : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hp_last
            rw [U0.stepCfg_right, U.stepCfg_right]
            have hdr : U0.deltaRight (e s) =
                match U.deltaRight s with
                | .halt => .halt
                | .step q' m => .step (e q') m := by simp [U0]
            rw [hdr]
            cases U.deltaRight s with
            | halt => rfl
            | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [hst]
      cases U.stepCfg w (s, p) with
      | none => rfl
      | some r => simp [ih]
  refine ⟨Fin (Fintype.card S), inferInstance, U0, ?_, ?_⟩
  · intro w
    obtain ⟨k, hk⟩ := htot w
    rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
    obtain ⟨k', hk'⟩ := hsim w k T.start 0 res hres
    refine ⟨k', ?_⟩
    have hrun0 : U0.runAux w k' (U0.start, 0) = some res := by
      change U0.runAux w k' (e U.start, 0) = some res
      rw [hU0]
      simpa [U, SimpleDFA.stateAt_zero] using hk'
    simp [hrun0]
  · intro w k res hres
    obtain ⟨k', hk'⟩ := hsim w k T.start 0 res hres
    have hrun0 : U0.runAux w k' (U0.start, 0) = some res := by
      change U0.runAux w k' (e U.start, 0) = some res
      rw [hU0]
      simpa [U, SimpleDFA.stateAt_zero] using hk'
    exact U0.evalOrigin_eq_of_runAux w hrun0

private theorem exists_twoWayDFT_type0.{u, v} {Δ : Type v} (n : ℕ) :
    ∀ {Q QL : Type} [Finite Q] [Fintype QL] {Γ' : Type u} (T : Prefix2DFT Q QL Γ' Δ),
      Fintype.card QL ≤ n → T.IsTotal →
      ∃ (Q' : Type) (_ : Fintype Q') (U : TwoWayDFT Q' Γ' Δ),
        U.IsTotal ∧ ∀ w k res, T.runAux w k (T.start, 0) = some res → U.evalOrigin w = res := by
  classical
  induction n with
  | zero =>
    intro Q QL _ _ Γ' T hcard _
    have : IsEmpty QL := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hcard)
    exact IsEmpty.elim this T.look.start
  | succ n ih =>
    intro Q QL _ _ Γ' T hcard htot
    have := Fintype.ofFinite Q
    by_cases hle1 : Fintype.card QL ≤ 1
    · have : Subsingleton QL := Fintype.card_le_one_iff_subsingleton.1 hle1
      refine T.exists_twoWayDFT_of_isPermReset (fun _ => Or.inr ⟨T.look.start, fun _ =>
        Subsingleton.elim _ _⟩) htot
    · have hex : ∃ a₀ : QL, a₀ ≠ T.look.start := by
        by_contra hall
        push Not at hall
        have : Subsingleton QL := ⟨fun x y => by rw [hall x, hall y]⟩
        have := Fintype.card_le_one_iff_subsingleton.2 this
        omega
      obtain ⟨a₀, ha₀⟩ := hex
      have hmiss : ∀ c : Γ', ¬ Function.Bijective (fun q => T.look.step q c) →
          ∃ r : QL, ∀ q, T.look.step q c ≠ r := by
        intro c hnb
        have hns : ¬ Function.Surjective (fun q => T.look.step q c) := fun hs =>
          hnb ⟨Finite.injective_iff_surjective.2 hs, hs⟩
        simp only [Function.Surjective, not_forall, not_exists] at hns
        exact hns
      let A : SimpleDFA QL Γ' :=
        { start := a₀
          step := fun a c =>
            if h : Function.Bijective (fun q => T.look.step q c) then T.look.step a c
            else (hmiss c h).choose }
      have hApr : A.IsPermReset := by
        intro c
        by_cases h : Function.Bijective (fun q => T.look.step q c)
        · left; simp only [A, h, ↓reduceDIte]
        · right; exact ⟨(hmiss c h).choose, fun _ => by simp only [A, h, ↓reduceDIte]⟩
      have hAne : ∀ w : List Γ', A.run w ≠ T.look.run w := by
        intro w
        induction w using List.reverseRecOn with
        | nil => exact ha₀
        | append_singleton u c ihu =>
          rw [SimpleDFA.run_append_singleton, SimpleDFA.run_append_singleton]
          by_cases h : Function.Bijective (fun q => T.look.step q c)
          · simp only [A, h, ↓reduceDIte]
            exact fun heq => ihu (h.1 heq)
          · simp only [A, h, ↓reduceDIte]
            exact ((hmiss c h).choose_spec (T.look.run u)).symm
      let m := Fintype.card QL - 1
      have hm_le : m ≤ n := by omega
      have hcard_sub : ∀ a : QL, Fintype.card {q : QL // q ≠ a} = m := by
        intro a
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      let enc (a : QL) : {q : QL // q ≠ a} ≃ Fin m :=
        (Fintype.equivFin {q : QL // q ≠ a}).trans (finCongr (hcard_sub a))
      let b₀ : Fin m := enc a₀ ⟨T.look.start, ha₀.symm⟩
      let stepB : Fin m → Γ' × QL → Fin m := fun b ca =>
        let q := ((enc ca.2).symm b).1
        let q' := T.look.step q ca.1
        let a' := A.step ca.2 ca.1
        if hne : q' ≠ a' then enc a' ⟨q', hne⟩ else b₀
      let B : SimpleDFA (Fin m) (Γ' × QL) := ⟨b₀, stepB⟩
      have hB_inv : ∀ w : List Γ',
          ((enc (A.run w)).symm (B.run (A.enrich w))).1 = T.look.run w := by
        intro w
        induction w using List.reverseRecOn with
        | nil =>
          have hnil : A.enrich [] = [] := rfl
          rw [hnil, SimpleDFA.run_nil, SimpleDFA.run_nil, SimpleDFA.run_nil]
          change ((enc a₀).symm (enc a₀ ⟨T.look.start, ha₀.symm⟩)).1 = T.look.start
          simp
        | append_singleton u c ihu =>
          have hen : A.enrich (u ++ [c]) = A.enrich u ++ [(c, A.run u)] := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            rw [SimpleDFA.getElem_enrich A (u ++ [c]) (by simpa using hi1)]
            by_cases hiu : i < u.length
            · rw [List.getElem_append_left hiu, List.getElem_append_left (by simpa using hiu),
                SimpleDFA.getElem_enrich A u hiu, List.take_append_of_le_length (by omega)]
            · have hi_eq : i = u.length := by simp at hi1; omega
              subst hi_eq
              have hlenA : (A.enrich u).length = u.length := SimpleDFA.length_enrich A u
              rw [List.getElem_append_right (le_refl _),
                List.getElem_append_right (by rw [hlenA])]
              simp [hlenA]
          rw [hen, SimpleDFA.run_append_singleton B, SimpleDFA.run_append_singleton A,
            SimpleDFA.run_append_singleton T.look]
          have hne : T.look.step (T.look.run u) c ≠ A.step (A.run u) c := by
            simpa [SimpleDFA.run_append_singleton] using (hAne (u ++ [c])).symm
          change ((enc (A.step (A.run u) c)).symm (stepB (B.run (A.enrich u)) (c, A.run u))).1 =
            T.look.step (T.look.run u) c
          dsimp only [stepB]
          rw [ihu]
          simp [hne]
      let QB := Option QL ⊕ Unit ⊕ Q ⊕ Q ⊕ (Q × QL)
      let chk (o : Option QL) : QB := Sum.inl o
      let rewind : QB := Sum.inr (Sum.inl ())
      let sim (q : Q) : QB := Sum.inr (Sum.inr (Sum.inl q))
      let fetch (q : Q) : QB := Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
      let atRight (q : Q) (a : QL) : QB := Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, a))))
      let TB : Prefix2DFT QB (Fin m) (Γ' × QL) Δ :=
        { look := B
          start := chk none
          deltaLeft := fun s =>
            match s with
            | .inl none => .step (chk (some a₀)) .right
            | .inr (.inl ()) => .step (sim T.start) .stay
            | .inr (.inr (.inl q)) =>
              match T.deltaLeft q with
              | .halt => .halt
              | .step q' dir => .step (sim q') dir
            | .inr (.inr (.inr (.inl q))) => .step (atRight q a₀) .right
            | _ => .halt
          deltaSym := fun s ca b =>
            match s with
            | .inl (some a) =>
              if ca.2 = a then .step (chk (some (A.step a ca.1))) .right [] else .halt
            | .inr (.inl ()) => .step rewind .left []
            | .inr (.inr (.inl q)) =>
              let qL := ((enc ca.2).symm b).1
              match T.deltaSym q ca.1 qL with
              | .halt => .halt
              | .step q' dir out => .step (sim q') dir out
            | .inr (.inr (.inr (.inl q))) =>
              .step (atRight q (A.step ca.2 ca.1)) .right []
            | _ => .halt
          deltaRight := fun s b =>
            match s with
            | .inl (some _) => .step rewind .left
            | .inr (.inr (.inl q)) => .step (fetch q) .left
            | .inr (.inr (.inr (.inr (q, aEnd)))) =>
              let qL := ((enc aEnd).symm b).1
              match T.deltaRight q qL with
              | .halt => .halt
              | .step q' dir => .step (sim q') dir
            | _ => .halt }
      have hrewind : ∀ (v : List (Γ' × QL)) {k : ℕ} {res : List (Δ × Fin v.length)},
          TB.runAux v k (sim T.start, 0) = some res →
          ∀ (i : ℕ) (hi : i ≤ v.length),
          ∃ k', TB.runAux v k' (rewind, ⟨i, by omega⟩) = some res := by
        intro v k res hsim0 i
        induction i with
        | zero =>
          intro _
          have h0 : (⟨0, by omega⟩ : Fin (v.length + 2)) = 0 := rfl
          have hst : TB.stepCfg v (rewind, 0) = some (sim T.start, 0, []) := by
            rw [TB.stepCfg_left]; rfl
          refine ⟨k + 1, ?_⟩
          rw [h0, Prefix2DFT.runAux_succ, hst]; simp [hsim0]
        | succ i ihi =>
          intro hi
          obtain ⟨k', hk'⟩ := ihi (by omega)
          let ji : Fin v.length := ⟨i, by omega⟩
          have hst : TB.stepCfg v (rewind, ⟨ji.1 + 1, by omega⟩) =
              some (rewind, ⟨i, by omega⟩, []) := by
            rw [TB.stepCfg_sym]
            have hds : TB.deltaSym rewind v[ji] (TB.look.stateAt v ⟨ji.1 + 1, by omega⟩) =
                .step rewind .left [] := rfl
            rw [hds]; dsimp only
            rw [movePos_left_of_pos (show 0 < ji.1 + 1 by omega)]; simp [ji]
          refine ⟨k' + 1, ?_⟩
          change TB.runAux v (k' + 1) (rewind, ⟨ji.1 + 1, by omega⟩) = some res
          rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
      have hchk_pass : ∀ (w : List Γ') {k : ℕ} {res : List (Δ × Fin (A.enrich w).length)},
          TB.runAux (A.enrich w) k (rewind, ⟨(A.enrich w).length, by omega⟩) = some res →
          ∀ (d i : ℕ) (hi : i ≤ w.length), w.length - i = d →
          ∃ k', TB.runAux (A.enrich w) k' (chk (some (A.run (w.take i))),
            ⟨i + 1, by simp; omega⟩) = some res := by
        intro w k res hrew d
        induction d with
        | zero =>
          intro i hi hd
          have hiw : i = w.length := by omega
          subst hiw
          have hlast : (⟨w.length + 1, by simp⟩ : Fin ((A.enrich w).length + 2)) =
              Fin.last ((A.enrich w).length + 1) := Fin.ext (by simp)
          have hst : TB.stepCfg (A.enrich w) (chk (some (A.run (w.take w.length))),
              Fin.last ((A.enrich w).length + 1)) =
              some (rewind, ⟨(A.enrich w).length, by omega⟩, []) := by
            rw [TB.stepCfg_right]
            have hdr : TB.deltaRight (chk (some (A.run (w.take w.length))))
                (TB.look.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1))) =
                .step rewind .left := rfl
            rw [hdr]; dsimp only
            rw [movePos_left_of_pos (show 0 < (Fin.last ((A.enrich w).length + 1)).1 by simp)]
            simp
          refine ⟨k + 1, ?_⟩
          rw [hlast, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hrew]; rfl
        | succ d ihd =>
          intro i hi hd
          have hilt : i < w.length := by omega
          obtain ⟨k', hk'⟩ := ihd (i + 1) (by omega) (by omega)
          have hstep : A.step (A.run (w.take i)) w[i] = A.run (w.take (i + 1)) := by
            rw [list_take_succ_eq w hilt, SimpleDFA.run_append_singleton]
          let ji : Fin (A.enrich w).length := ⟨i, by rw [SimpleDFA.length_enrich]; exact hilt⟩
          have hget : (A.enrich w)[ji] = (w[i], A.run (w.take i)) :=
            SimpleDFA.getElem_enrich A w hilt
          have hst : TB.stepCfg (A.enrich w)
              (chk (some (A.run (w.take i))), ⟨ji.1 + 1, by omega⟩) =
              some (chk (some (A.run (w.take (i + 1)))), ⟨i + 1 + 1, by simp; omega⟩, []) := by
            rw [TB.stepCfg_sym]
            have hds : TB.deltaSym (chk (some (A.run (w.take i)))) (A.enrich w)[ji]
                (TB.look.stateAt (A.enrich w) ⟨ji.1 + 1, by omega⟩) =
                .step (chk (some (A.run (w.take (i + 1))))) .right [] := by
              rw [hget]; simp [TB, chk, hstep]
            rw [hds]; dsimp only
            rw [movePos_right_of_lt (show ji.1 + 1 + 1 < (A.enrich w).length + 2 by
              simp [ji]; omega)]
            rfl
          refine ⟨k' + 1, ?_⟩
          change TB.runAux (A.enrich w) (k' + 1)
            (chk (some (A.run (w.take i))), ⟨ji.1 + 1, by omega⟩) = some res
          rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
      have hsimTB : ∀ (w : List Γ') (k : ℕ) (q : Q) (p : Fin (w.length + 2))
          (res : List (Δ × Fin w.length)),
          T.runAux w k (q, p) = some res →
          ∃ k', TB.runAux (A.enrich w) k' (sim q, p.cast (by simp)) =
            some (res.map fun x => (x.1, x.2.cast (by simp))) := by
        intro w k
        have hcast : w.length + 2 = (A.enrich w).length + 2 := by simp
        induction k with
        | zero => intro q p res h; simp [Prefix2DFT.runAux_zero] at h
        | succ k ihk =>
          intro q p res h
          rw [Prefix2DFT.runAux_succ] at h
          by_cases h0 : p.1 = 0
          · have hp0 : p = 0 := Fin.ext h0
            subst hp0
            rw [T.stepCfg_left] at h
            have h0c : (0 : Fin (w.length + 2)).cast hcast = 0 := rfl
            cases hd : T.deltaLeft q with
            | halt =>
              rw [hd] at h; cases h
              refine ⟨1, ?_⟩
              have hst : TB.stepCfg (A.enrich w) (sim q, 0) = none := by
                rw [TB.stepCfg_left]; simp [TB, sim, hd]
              rw [h0c, Prefix2DFT.runAux_succ, hst]; rfl
            | step q' dir =>
              rw [hd] at h; dsimp only at h
              have hmc := movePos_cast hcast (0 : Fin (w.length + 2)) dir
              cases hm : movePos (0 : Fin (w.length + 2)) dir with
              | none =>
                rw [hm] at h hmc; cases h
                refine ⟨1, ?_⟩
                have hst : TB.stepCfg (A.enrich w) (sim q, 0) = none := by
                  rw [TB.stepCfg_left]
                  have hdl : TB.deltaLeft (sim q) = .step (sim q') dir := by simp [TB, sim, hd]
                  rw [hdl]; dsimp only; rw [← h0c, hmc]; rfl
                rw [h0c, Prefix2DFT.runAux_succ, hst]; rfl
              | some p' =>
                rw [hm] at h hmc
                simp only [Option.map_some, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨k', hk'⟩ := ihk q' p' res' hres'
                have hst : TB.stepCfg (A.enrich w) (sim q, 0) =
                    some (sim q', p'.cast hcast, []) := by
                  rw [TB.stepCfg_left]
                  have hdl : TB.deltaLeft (sim q) = .step (sim q') dir := by simp [TB, sim, hd]
                  rw [hdl]; dsimp only; rw [← h0c, hmc]; rfl
                refine ⟨k' + 1, ?_⟩
                rw [h0c, Prefix2DFT.runAux_succ, hst]; simp [hk']
          · by_cases h1 : p.1 ≤ w.length
            · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
              let j' : Fin (A.enrich w).length := j.cast (by simp)
              have hp_eq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
              have hpc_eq : p.cast hcast = ⟨j'.1 + 1, by omega⟩ :=
                Fin.ext (by simp [j', j]; omega)
              have hTst := (congrArg (fun x => T.stepCfg w (q, x)) hp_eq).trans
                (T.stepCfg_sym w q j)
              rw [hTst] at h
              have hgetj : (A.enrich w)[j'] = (w[j], A.run (w.take j.1)) :=
                SimpleDFA.getElem_enrich A w j.isLt
              have hqL : ((enc (A.run (w.take j.1))).symm
                  (TB.look.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩)).1 =
                  T.look.stateAt w ⟨j.1 + 1, by omega⟩ := by
                have htk : (A.enrich w).take j.1 = A.enrich (w.take j.1) := by
                  refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
                  simp only [List.length_take, SimpleDFA.length_enrich] at hr1
                  have hrj : r < j.1 := by omega
                  have hrw : r < w.length := by omega
                  rw [List.getElem_take, SimpleDFA.getElem_enrich A w hrw,
                    SimpleDFA.getElem_enrich A (w.take j.1) (by simp; omega)]
                  simp [List.take_take, Nat.min_eq_left (le_of_lt hrj)]
                have hstB : B.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩ =
                    B.run (A.enrich (w.take j.1)) := by
                  simp only [SimpleDFA.stateAt_eq_ite, Nat.succ_ne_zero, ↓reduceIte,
                    Nat.add_sub_cancel,
                    j', Fin.val_cast, htk]
                have hstT : T.look.stateAt w ⟨j.1 + 1, by omega⟩ = T.look.run (w.take j.1) := by
                  simp only [SimpleDFA.stateAt_eq_ite, Nat.succ_ne_zero, ↓reduceIte,
                    Nat.add_sub_cancel]
                change ((enc (A.run (w.take j.1))).symm
                  (B.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩)).1 = _
                rw [hstB, hstT]
                exact hB_inv (w.take j.1)
              cases hd : T.deltaSym q w[j] (T.look.stateAt w ⟨j.1 + 1, by omega⟩) with
              | halt =>
                rw [hd] at h; cases h
                refine ⟨1, ?_⟩
                have hst : TB.stepCfg (A.enrich w) (sim q, p.cast hcast) = none := by
                  rw [hpc_eq, TB.stepCfg_sym]
                  have hds : TB.deltaSym (sim q) (A.enrich w)[j']
                      (TB.look.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩) = .halt := by
                    rw [hgetj]; dsimp only [TB, sim]; rw [hqL, hd]
                  rw [hds]
                rw [Prefix2DFT.runAux_succ, hst]; rfl
              | step q' dir out =>
                rw [hd] at h; dsimp only at h
                have hmc := movePos_cast hcast ⟨j.1 + 1, by omega⟩ dir
                cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir with
                | none =>
                  rw [hm] at h hmc; cases h
                  refine ⟨1, ?_⟩
                  have hst : TB.stepCfg (A.enrich w) (sim q, p.cast hcast) = none := by
                    rw [hpc_eq, TB.stepCfg_sym]
                    have hds : TB.deltaSym (sim q) (A.enrich w)[j']
                        (TB.look.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩) =
                        .step (sim q') dir out := by
                      rw [hgetj]; dsimp only [TB, sim]; rw [hqL, hd]
                    rw [hds]; dsimp only
                    have hcastj : (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).cast hcast =
                        ⟨j'.1 + 1, by omega⟩ := Fin.ext rfl
                    rw [← hcastj, hmc]; rfl
                  rw [Prefix2DFT.runAux_succ, hst]; rfl
                | some p' =>
                  rw [hm] at h hmc
                  simp only [Option.map_some, Option.map_eq_some_iff] at h
                  rcases h with ⟨res', hres', rfl⟩
                  obtain ⟨k', hk'⟩ := ihk q' p' res' hres'
                  have hst : TB.stepCfg (A.enrich w) (sim q, p.cast hcast) =
                      some (sim q', p'.cast hcast, out.map (·, j')) := by
                    rw [hpc_eq, TB.stepCfg_sym]
                    have hds : TB.deltaSym (sim q) (A.enrich w)[j']
                        (TB.look.stateAt (A.enrich w) ⟨j'.1 + 1, by omega⟩) =
                        .step (sim q') dir out := by
                      rw [hgetj]; dsimp only [TB, sim]; rw [hqL, hd]
                    rw [hds]; dsimp only
                    have hcastj : (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).cast hcast =
                        ⟨j'.1 + 1, by omega⟩ := Fin.ext rfl
                    rw [← hcastj, hmc]; rfl
                  refine ⟨k' + 1, ?_⟩
                  rw [Prefix2DFT.runAux_succ, hst]
                  simp only [hk', Option.map_some, Option.some.injEq, List.map_append, List.map_map]
                  rfl
            · have hp_last : p = Fin.last (w.length + 1) :=
                Fin.ext (by simp only [Fin.val_last]; omega)
              subst hp_last
              rw [T.stepCfg_right] at h
              have hlastc : (Fin.last (w.length + 1)).cast hcast =
                  Fin.last ((A.enrich w).length + 1) := Fin.ext (by simp)
              have hqL_end : ((enc (A.run w)).symm
                  (TB.look.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1)))).1 =
                  T.look.stateAt w (Fin.last (w.length + 1)) := by
                change ((enc (A.run w)).symm
                  (B.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1)))).1 = _
                rw [SimpleDFA.stateAt_last, SimpleDFA.stateAt_last]
                exact hB_inv w
              have hstep_atRight : ∃ k1,
                  TB.runAux (A.enrich w) k1 (atRight q (A.run w),
                    Fin.last ((A.enrich w).length + 1)) =
                  some (res.map fun x => (x.1, x.2.cast (by simp))) := by
                cases hd : T.deltaRight q (T.look.stateAt w (Fin.last (w.length + 1))) with
                | halt =>
                  rw [hd] at h; cases h
                  refine ⟨1, ?_⟩
                  have hst : TB.stepCfg (A.enrich w)
                      (atRight q (A.run w), Fin.last ((A.enrich w).length + 1)) = none := by
                    rw [TB.stepCfg_right]; simp [TB, atRight, hqL_end, hd]
                  rw [Prefix2DFT.runAux_succ, hst]; rfl
                | step q' dir =>
                  rw [hd] at h; dsimp only at h
                  have hmc := movePos_cast hcast (Fin.last (w.length + 1)) dir
                  cases hm : movePos (Fin.last (w.length + 1)) dir with
                  | none =>
                    rw [hm] at h hmc; cases h
                    refine ⟨1, ?_⟩
                    have hst : TB.stepCfg (A.enrich w)
                        (atRight q (A.run w), Fin.last ((A.enrich w).length + 1)) = none := by
                      rw [TB.stepCfg_right]
                      have hdr : TB.deltaRight (atRight q (A.run w))
                          (TB.look.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1))) =
                          .step (sim q') dir := by simp [TB, atRight, hqL_end, hd]
                      rw [hdr]; dsimp only; rw [← hlastc, hmc]; rfl
                    rw [Prefix2DFT.runAux_succ, hst]; rfl
                  | some p' =>
                    rw [hm] at h hmc
                    simp only [Option.map_some, Option.map_eq_some_iff] at h
                    rcases h with ⟨res', hres', rfl⟩
                    obtain ⟨k', hk'⟩ := ihk q' p' res' hres'
                    have hst : TB.stepCfg (A.enrich w)
                        (atRight q (A.run w), Fin.last ((A.enrich w).length + 1)) =
                        some (sim q', p'.cast hcast, []) := by
                      rw [TB.stepCfg_right]
                      have hdr : TB.deltaRight (atRight q (A.run w))
                          (TB.look.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1))) =
                          .step (sim q') dir := by simp [TB, atRight, hqL_end, hd]
                      rw [hdr]; dsimp only; rw [← hlastc, hmc]; rfl
                    refine ⟨k' + 1, ?_⟩
                    rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
              obtain ⟨k1, hk1⟩ := hstep_atRight
              have hstep_fetch : ∃ k2,
                  TB.runAux (A.enrich w) k2 (fetch q, ⟨(A.enrich w).length, by omega⟩) =
                  some (res.map fun x => (x.1, x.2.cast (by simp))) := by
                by_cases hw0 : w.length = 0
                · have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw0
                  have hrun0 : A.run w = a₀ := by rw [hwnil]; rfl
                  have h0 : (⟨(A.enrich w).length, by omega⟩ : Fin ((A.enrich w).length + 2)) =
                      0 := Fin.ext (by simp [hw0])
                  have hlast0 : (⟨1, by simp⟩ : Fin ((A.enrich w).length + 2)) =
                      Fin.last ((A.enrich w).length + 1) := Fin.ext (by simp [hw0])
                  have hst : TB.stepCfg (A.enrich w) (fetch q, 0) =
                      some (atRight q (A.run w), Fin.last ((A.enrich w).length + 1), []) := by
                    rw [TB.stepCfg_left]
                    have hdl : TB.deltaLeft (fetch q) = .step (atRight q (A.run w)) .right := by
                      rw [hrun0]
                    rw [hdl]; dsimp only
                    rw [movePos_right_of_lt (p := (0 : Fin ((A.enrich w).length + 2))) (by simp)]
                    rw [← hlast0]; rfl
                  refine ⟨k1 + 1, ?_⟩
                  rw [h0, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk1]; rfl
                · let ulen := w.length - 1
                  have hult : ulen < w.length := by omega
                  let ju : Fin (A.enrich w).length :=
                    ⟨ulen, by rw [SimpleDFA.length_enrich]; exact hult⟩
                  have hget : (A.enrich w)[ju] = (w[ulen], A.run (w.take ulen)) :=
                    SimpleDFA.getElem_enrich A w hult
                  have hrun_eq : A.step (A.run (w.take ulen)) w[ulen] = A.run w := by
                    rw [← SimpleDFA.run_append_singleton, ← list_take_succ_eq w hult]
                    have heq : ulen + 1 = w.length := by omega
                    rw [heq, List.take_length]
                  have hpos : (⟨(A.enrich w).length, by omega⟩ :
                      Fin ((A.enrich w).length + 2)) = ⟨ju.1 + 1, by omega⟩ :=
                    Fin.ext (by simp [ju, ulen]; omega)
                  have hlast_u : (⟨ju.1 + 1 + 1, by simp [ju, ulen]; omega⟩ :
                      Fin ((A.enrich w).length + 2)) =
                      Fin.last ((A.enrich w).length + 1) := Fin.ext (by simp [ju, ulen]; omega)
                  have hst : TB.stepCfg (A.enrich w) (fetch q, ⟨ju.1 + 1, by omega⟩) =
                      some (atRight q (A.run w), Fin.last ((A.enrich w).length + 1), []) := by
                    rw [TB.stepCfg_sym]
                    have hds : TB.deltaSym (fetch q) (A.enrich w)[ju]
                        (TB.look.stateAt (A.enrich w) ⟨ju.1 + 1, by omega⟩) =
                        .step (atRight q (A.run w)) .right [] := by
                      rw [hget]; simp [TB, fetch, hrun_eq]
                    rw [hds]; dsimp only
                    rw [movePos_right_of_lt (show ju.1 + 1 + 1 < (A.enrich w).length + 2 by
                      simp [ju, ulen]; omega)]
                    simp [hlast_u]
                  refine ⟨k1 + 1, ?_⟩
                  rw [hpos, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk1]; rfl
              obtain ⟨k2, hk2⟩ := hstep_fetch
              have hst : TB.stepCfg (A.enrich w) (sim q, Fin.last ((A.enrich w).length + 1)) =
                  some (fetch q, ⟨(A.enrich w).length, by omega⟩, []) := by
                rw [TB.stepCfg_right]
                have hdr : TB.deltaRight (sim q)
                    (TB.look.stateAt (A.enrich w) (Fin.last ((A.enrich w).length + 1))) =
                    .step (fetch q) .left := rfl
                rw [hdr]; dsimp only
                rw [movePos_left_of_pos (show 0 < (Fin.last ((A.enrich w).length + 1)).1 by simp)]
                simp
              refine ⟨k2 + 1, ?_⟩
              rw [hlastc, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk2]; rfl
      have hTB_start_step : ∀ v : List (Γ' × QL),
          TB.stepCfg v (TB.start, 0) = some (chk (some a₀), ⟨1, by omega⟩, []) := by
        intro v
        rw [TB.stepCfg_left]
        have hdl : TB.deltaLeft TB.start = .step (chk (some a₀)) .right := rfl
        rw [hdl]; dsimp only
        rw [movePos_right_of_lt (p := (0 : Fin (v.length + 2))) (by simp)]; rfl
      have hTB_tot : TB.IsTotal := by
        intro v
        let w := v.map Prod.fst
        by_cases hv : v = A.enrich w
        · obtain ⟨k0, hk0⟩ := htot w
          rcases Option.isSome_iff_exists.1 hk0 with ⟨res, hres⟩
          obtain ⟨k1, hk1⟩ := hsimTB w k0 T.start 0 res hres
          obtain ⟨k2, hk2⟩ := hrewind (A.enrich w) hk1 (A.enrich w).length (le_refl _)
          obtain ⟨k3, hk3⟩ := hchk_pass w hk2 w.length 0 (Nat.zero_le _) (by omega)
          have hk3' : TB.runAux (A.enrich w) k3 (chk (some a₀), ⟨1, by omega⟩) =
              some (res.map fun x => (x.1, x.2.cast (by simp))) := by
            simpa [A, SimpleDFA.run_nil] using hk3
          refine ⟨k3 + 1, ?_⟩
          rw [hv, Prefix2DFT.runAux_succ, hTB_start_step]; dsimp only; rw [hk3']; rfl
        · have hex_bad : ∃ j : ℕ, ∃ hj : j < v.length, v[j].2 ≠ A.run (w.take j) := by
            by_contra hall
            push Not at hall
            apply hv
            refine List.ext_getElem (by simp [w]) fun i hi1 hi2 => ?_
            have hiw : i < w.length := by simpa [w] using hi1
            rw [SimpleDFA.getElem_enrich A w hiw]
            exact Prod.ext (by simp [w]) (hall i hi1)
          let j := Nat.find hex_bad
          obtain ⟨hj, hbad⟩ := Nat.find_spec hex_bad
          have hgood : ∀ t < j, ∃ ht : t < v.length, v[t].2 = A.run (w.take t) := by
            intro t ht
            have hnt := Nat.find_min hex_bad ht
            push Not at hnt
            exact ⟨by omega, hnt (by omega)⟩
          have hwalk : ∀ (d i : ℕ) (hi : i ≤ j), j - i = d →
              ∃ k, (TB.runAux v k (chk (some (A.run (w.take i))), ⟨i + 1, by omega⟩)).isSome := by
            intro d
            induction d with
            | zero =>
              intro i hi hd
              have hij : i = j := by omega
              subst hij
              let jj : Fin v.length := ⟨j, hj⟩
              have hbad' : v[jj].2 ≠ A.run (w.take j) := hbad
              have hst : TB.stepCfg v
                  (chk (some (A.run (w.take j))), ⟨jj.1 + 1, by omega⟩) = none := by
                rw [TB.stepCfg_sym]
                have hds : TB.deltaSym (chk (some (A.run (w.take j)))) v[jj]
                    (TB.look.stateAt v ⟨jj.1 + 1, by omega⟩) = .halt := by
                  dsimp only [TB, chk]; simp only [hbad', ↓reduceIte]
                rw [hds]
              refine ⟨1, ?_⟩
              change (TB.runAux v 1 (chk (some (A.run (w.take j))), ⟨jj.1 + 1, by omega⟩)).isSome
              rw [Prefix2DFT.runAux_succ, hst]; rfl
            | succ d ihd =>
              intro i hi hd
              have hilt : i < j := by omega
              obtain ⟨hiv, hvi⟩ := hgood i hilt
              obtain ⟨k', hk'⟩ := ihd (i + 1) (by omega) (by omega)
              have hstep : A.step (A.run (w.take i)) v[i].1 = A.run (w.take (i + 1)) := by
                have hiw : i < w.length := by simpa [w] using hiv
                rw [list_take_succ_eq w hiw, SimpleDFA.run_append_singleton]
                simp [w]
              let ji : Fin v.length := ⟨i, hiv⟩
              have hst : TB.stepCfg v
                  (chk (some (A.run (w.take i))), ⟨ji.1 + 1, by omega⟩) =
                  some (chk (some (A.run (w.take (i + 1)))), ⟨i + 1 + 1, by omega⟩, []) := by
                rw [TB.stepCfg_sym]
                have hds : TB.deltaSym (chk (some (A.run (w.take i)))) v[ji]
                    (TB.look.stateAt v ⟨ji.1 + 1, by omega⟩) =
                    .step (chk (some (A.run (w.take (i + 1))))) .right [] := by
                  simp [TB, chk, ji, hvi, hstep]
                rw [hds]; dsimp only
                rw [movePos_right_of_lt (show ji.1 + 1 + 1 < v.length + 2 by simp [ji]; omega)]
                rfl
              refine ⟨k' + 1, ?_⟩
              change (TB.runAux v (k' + 1)
                (chk (some (A.run (w.take i))), ⟨ji.1 + 1, by omega⟩)).isSome
              rw [Prefix2DFT.runAux_succ, hst]
              simpa using hk'
          obtain ⟨k', hk'⟩ := hwalk j 0 (Nat.zero_le j) (by omega)
          refine ⟨k' + 1, ?_⟩
          rw [Prefix2DFT.runAux_succ, hTB_start_step]
          simpa [A, SimpleDFA.run_nil] using hk'
      obtain ⟨Q1, _, U1, hU1_tot, hU1_eq⟩ := ih TB (by simpa [Fintype.card_fin] using hm_le) hTB_tot
      let T_A : Prefix2DFT Q1 QL Γ' Δ := ofEnrichedTwoWayDFT A U1
      have hTA_eq : ∀ w k res, T.runAux w k (T.start, 0) = some res →
          ∃ k', T_A.runAux w k' (T_A.start, 0) = some res := by
        intro w k res hres
        obtain ⟨k1, hk1⟩ := hsimTB w k T.start 0 res hres
        obtain ⟨k2, hk2⟩ := hrewind (A.enrich w) hk1 (A.enrich w).length (le_refl _)
        obtain ⟨k3, hk3⟩ := hchk_pass w hk2 w.length 0 (Nat.zero_le _) (by omega)
        have hTB_run : TB.runAux (A.enrich w) (k3 + 1) (TB.start, 0) =
            some (res.map fun x => (x.1, x.2.cast (by simp))) := by
          rw [Prefix2DFT.runAux_succ, hTB_start_step]; dsimp only
          have hk3' : TB.runAux (A.enrich w) k3 (chk (some a₀), ⟨1, by omega⟩) =
              some (res.map fun x => (x.1, x.2.cast (by simp))) := by
            simpa [A, SimpleDFA.run_nil] using hk3
          rw [hk3']; rfl
        have hU1_eval := hU1_eq (A.enrich w) (k3 + 1) _ hTB_run
        have hU1_card := U1.runAux_card_isSome (A.enrich w) (hU1_tot (A.enrich w))
        rcases Option.isSome_iff_exists.1 hU1_card with ⟨r1, hr1⟩
        have hr1_eq : r1 = res.map fun x => (x.1, x.2.cast (by simp)) := by
          rw [← U1.evalOrigin_eq_of_runAux (A.enrich w) hr1, hU1_eval]
        subst hr1_eq
        refine ⟨Fintype.card Q1 * ((A.enrich w).length + 2), ?_⟩
        change (ofEnrichedTwoWayDFT A U1).runAux w _ (U1.start, 0) = some res
        rw [runAux_ofEnrichedTwoWayDFT A U1 w _ U1.start 0]
        change (U1.runAux (A.enrich w) _ (U1.start, 0)).map _ = some res
        rw [hr1]
        simp [Function.comp_def]
      have hTA_tot : T_A.IsTotal := by
        intro w
        obtain ⟨k, hk⟩ := htot w
        rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
        obtain ⟨k', hk'⟩ := hTA_eq w k res hres
        exact ⟨k', by simp [hk']⟩
      obtain ⟨Q2, _, U2, hU2_tot, hU2_eq⟩ := T_A.exists_twoWayDFT_of_isPermReset hApr hTA_tot
      refine ⟨Q2, inferInstance, U2, hU2_tot, fun w k res hres => ?_⟩
      obtain ⟨k', hk'⟩ := hTA_eq w k res hres
      exact hU2_eq w k' res hk'

/-- **General Prefix Regular Lookahead Elimination**: Any total `Prefix2DFT` with an arbitrary
finite prefix DFA can be simulated with identical origin-tracked outputs by a plain `TwoWayDFT`,
proved by induction on `Fintype.card QL` via permutation-reset decomposition. -/
theorem exists_twoWayDFT [Finite Q] [Finite QL]
    (T : Prefix2DFT Q QL Γ Δ) (htot : T.IsTotal) :
    ∃ (Q' : Type) (_ : Fintype Q') (U : TwoWayDFT Q' Γ Δ),
      U.IsTotal ∧ ∀ w k res, T.runAux w k (T.start, 0) = some res → U.evalOrigin w = res := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  let eQ := Fintype.equivFin Q
  let eL := Fintype.equivFin QL
  let D0 : SimpleDFA (Fin (Fintype.card QL)) Γ :=
    { start := eL T.look.start
      step := fun q c => eL (T.look.step (eL.symm q) c) }
  have hD0_run : ∀ w : List Γ, D0.run w = eL (T.look.run w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, SimpleDFA.run_append_singleton, ih]
      simp [D0]
  have hD0_st : ∀ w p, D0.stateAt w p = eL (T.look.stateAt w p) := by
    intro w p
    simp only [SimpleDFA.stateAt_eq_ite]
    split_ifs
    · rfl
    · exact hD0_run _
  let T0 : Prefix2DFT (Fin (Fintype.card Q)) (Fin (Fintype.card QL)) Γ Δ :=
    { look := D0
      start := eQ T.start
      deltaLeft := fun q =>
        match T.deltaLeft (eQ.symm q) with
        | .halt => .halt
        | .step q' m => .step (eQ q') m
      deltaSym := fun q c a =>
        match T.deltaSym (eQ.symm q) c (eL.symm a) with
        | .halt => .halt
        | .step q' m out => .step (eQ q') m out
      deltaRight := fun q a =>
        match T.deltaRight (eQ.symm q) (eL.symm a) with
        | .halt => .halt
        | .step q' m => .step (eQ q') m }
  have hT0 : ∀ w k q p, T0.runAux w k (eQ q, p) = T.runAux w k (q, p) := by
    intro w k
    induction k with
    | zero => intro q p; rfl
    | succ k ih =>
      intro q p
      rw [Prefix2DFT.runAux_succ, Prefix2DFT.runAux_succ]
      have hst : T0.stepCfg w (eQ q, p) =
          (T.stepCfg w (q, p)).map fun r => (eQ r.1, r.2.1, r.2.2) := by
        by_cases h0 : p.1 = 0
        · have hp0 : p = 0 := Fin.ext h0; subst hp0
          rw [T0.stepCfg_left, T.stepCfg_left]
          have hdl : T0.deltaLeft (eQ q) =
              match T.deltaLeft q with
              | .halt => .halt
              | .step q' m => .step (eQ q') m := by simp [T0]
          rw [hdl]
          cases T.deltaLeft q with
          | halt => rfl
          | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
        · by_cases h1 : p.1 ≤ w.length
          · obtain ⟨j, hp_eq⟩ : ∃ j : Fin w.length,
                p = ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ :=
              ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
            subst hp_eq
            rw [T0.stepCfg_sym, T.stepCfg_sym]
            have hds : T0.deltaSym (eQ q) w[j] (T0.look.stateAt w ⟨j.1 + 1, by omega⟩) =
                match T.deltaSym q w[j] (T.look.stateAt w ⟨j.1 + 1, by omega⟩) with
                | .halt => .halt
                | .step q' m out => .step (eQ q') m out := by
              change T0.deltaSym (eQ q) w[j] (D0.stateAt w ⟨j.1 + 1, by omega⟩) = _
              rw [hD0_st]; simp [T0]
            rw [hds]
            cases T.deltaSym q w[j] (T.look.stateAt w ⟨j.1 + 1, by omega⟩) with
            | halt => rfl
            | step q' m out =>
              dsimp only; cases movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl
          · have hp_last : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hp_last
            rw [T0.stepCfg_right, T.stepCfg_right]
            have hdr : T0.deltaRight (eQ q) (T0.look.stateAt w (Fin.last (w.length + 1))) =
                match T.deltaRight q (T.look.stateAt w (Fin.last (w.length + 1))) with
                | .halt => .halt
                | .step q' m => .step (eQ q') m := by
              change T0.deltaRight (eQ q) (D0.stateAt w (Fin.last (w.length + 1))) = _
              rw [hD0_st]; simp [T0]
            rw [hdr]
            cases T.deltaRight q (T.look.stateAt w (Fin.last (w.length + 1))) with
            | halt => rfl
            | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [hst]
      cases T.stepCfg w (q, p) with
      | none => rfl
      | some r => simp [ih]
  have hT0_tot : T0.IsTotal := fun w => by
    obtain ⟨k, hk⟩ := htot w
    exact ⟨k, by change (T0.runAux w k (eQ T.start, 0)).isSome; rw [hT0]; exact hk⟩
  obtain ⟨Q', hQ', U, hU_tot, hU_eq⟩ :=
    exists_twoWayDFT_type0 (Δ := Δ) (Fintype.card QL) T0 (by simp) hT0_tot
  refine ⟨Q', hQ', U, hU_tot, fun w k res hres => ?_⟩
  exact hU_eq w k res (by change T0.runAux w k (eQ T.start, 0) = some res; rw [hT0]; exact hres)

end Prefix2DFT

end Papers.arxiv_2301_09234
