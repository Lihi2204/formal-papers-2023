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

public import Papers.arxiv_2301_09234.PrefixLookahead
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Full Prefix and Suffix Regular Lookahead Elimination

This module eliminates simultaneous prefix and suffix regular lookahead (`Lookahead2DFT`) into a
plain `TwoWayDFT` preserving exact origin-tracked outputs, by combining
`Prefix2DFT.exists_twoWayDFT` with reversal symmetry (`Lookahead2DFT.exists_twoWayDFT_of_reverse`).

## Main results

* `Papers.arxiv_2301_09234.Lookahead2DFT.exists_twoWayDFT`: origin-preserving elimination of
  both prefix and suffix regular lookahead.
-/

public section

namespace Papers.arxiv_2301_09234

namespace Lookahead2DFT

variable {Q QL QR Γ Δ : Type*}

/-- **Full Prefix + Suffix Regular Lookahead Elimination**: Any total `Lookahead2DFT` can be
simulated with identical origin-tracked outputs by a plain `TwoWayDFT`. -/
theorem exists_twoWayDFT [Finite Q] [Finite QL] [Finite QR]
    (T : Lookahead2DFT Q QL QR Γ Δ) (htot : T.IsTotal) :
    ∃ (Q' : Type) (_ : Fintype Q') (U : TwoWayDFT Q' Γ Δ),
      U.IsTotal ∧ ∀ w k res, T.runAux w k (T.start, 0) = some res → U.evalOrigin w = res := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  have := Fintype.ofFinite QR
  let enrichR (w : List Γ) : List (Γ × QR) :=
    List.ofFn fun i : Fin w.length => (w[i], T.lookR.run (w.drop (i.1 + 1)).reverse)
  have hlen_eR (w : List Γ) : (enrichR w).length = w.length := by simp [enrichR]
  have hget_eR (w : List Γ) {i : ℕ} (hi : i < w.length) :
      (enrichR w)[i]'(by simpa [enrichR] using hi) =
        (w[i], T.lookR.run (w.drop (i + 1)).reverse) := by
    simp [enrichR]
  let QP := Unit ⊕ QR ⊕ Q ⊕ Q ⊕ (Q × QR)
  let toEnd : QP := Sum.inl ()
  let chkR (r : QR) : QP := Sum.inr (Sum.inl r)
  let sim (q : Q) : QP := Sum.inr (Sum.inr (Sum.inl q))
  let fetchL (q : Q) : QP := Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
  let atLeft (q : Q) (r : QR) : QP := Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, r))))
  let lookL' : SimpleDFA QL (Γ × QR) := ⟨T.lookL.start, fun a cr => T.lookL.step a cr.1⟩
  have hlookL'_run : ∀ v : List (Γ × QR), lookL'.run v = T.lookL.run (v.map Prod.fst) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton u x ih =>
      simp [lookL', ih]
  let TP : Prefix2DFT QP QL (Γ × QR) Δ :=
    { look := lookL'
      start := toEnd
      deltaLeft := fun s =>
        match s with
        | .inl () => .step toEnd .right
        | .inr (.inl _) => .step (sim T.start) .stay
        | .inr (.inr (.inl q)) => .step (fetchL q) .right
        | .inr (.inr (.inr (.inr (q, rAll)))) =>
          match T.deltaLeft q rAll with
          | .halt => .halt
          | .step q' m => .step (sim q') m
        | _ => .halt
      deltaSym := fun s cr qL =>
        match s with
        | .inl () => .step toEnd .right []
        | .inr (.inl r) =>
          if cr.2 = r then .step (chkR (T.lookR.step r cr.1)) .left [] else .halt
        | .inr (.inr (.inl q)) =>
          match T.deltaSym q cr.1 qL cr.2 with
          | .halt => .halt
          | .step q' m out => .step (sim q') m out
        | .inr (.inr (.inr (.inl q))) =>
          .step (atLeft q (T.lookR.step cr.2 cr.1)) .left []
        | _ => .halt
      deltaRight := fun s qL =>
        match s with
        | .inl () => .step (chkR T.lookR.start) .left
        | .inr (.inr (.inl q)) =>
          match T.deltaRight q qL with
          | .halt => .halt
          | .step q' m => .step (sim q') m
        | .inr (.inr (.inr (.inl q))) =>
          .step (atLeft q T.lookR.start) .left
        | _ => .halt }
  have htoEnd : ∀ (v : List (Γ × QR)) {k : ℕ} {res : List (Δ × Fin v.length)},
      TP.runAux v k (chkR T.lookR.start, ⟨v.length, by omega⟩) = some res →
      ∀ (d i : ℕ) (hi : i ≤ v.length + 1), v.length + 1 - i = d →
      ∃ k', TP.runAux v k' (toEnd, ⟨i, by omega⟩) = some res := by
    intro v k res hchk d
    induction d with
    | zero =>
      intro i hi hd
      have hi_eq : i = v.length + 1 := by omega
      subst hi_eq
      refine ⟨k + 1, ?_⟩
      have hlast : (⟨v.length + 1, by omega⟩ : Fin (v.length + 2)) = Fin.last (v.length + 1) :=
        Fin.ext rfl
      have hst : TP.stepCfg v (toEnd, Fin.last (v.length + 1)) =
          some (chkR T.lookR.start, ⟨v.length, by omega⟩, []) := by
        rw [TP.stepCfg_right]
        have hdr : TP.deltaRight toEnd (TP.look.stateAt v (Fin.last (v.length + 1))) =
            .step (chkR T.lookR.start) .left := rfl
        rw [hdr]; dsimp only
        rw [movePos_left_of_pos (show 0 < (Fin.last (v.length + 1)).1 by simp)]
        simp
      rw [hlast, Prefix2DFT.runAux_succ, hst]; simp [hchk]
    | succ d ihd =>
      intro i hi hd
      obtain ⟨k', hk'⟩ := ihd (i + 1) (by omega) (by omega)
      refine ⟨k' + 1, ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : (⟨0, by omega⟩ : Fin (v.length + 2)) = 0 := rfl
        have hst : TP.stepCfg v (toEnd, 0) = some (toEnd, ⟨1, by omega⟩, []) := by
          rw [TP.stepCfg_left]
          have hdl : TP.deltaLeft toEnd = .step toEnd .right := rfl
          rw [hdl]; dsimp only
          rw [movePos_right_of_lt (p := (0 : Fin (v.length + 2))) (by simp)]; rfl
        rw [h0, Prefix2DFT.runAux_succ, hst]; simpa using hk'
      · let j : Fin v.length := ⟨i - 1, by omega⟩
        have hj : (⟨i, by omega⟩ : Fin (v.length + 2)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by simp [j]; omega)
        have hst : TP.stepCfg v (toEnd, ⟨j.1 + 1, by omega⟩) =
            some (toEnd, ⟨i + 1, by omega⟩, []) := by
          rw [TP.stepCfg_sym]
          have hds : TP.deltaSym toEnd v[j] (TP.look.stateAt v ⟨j.1 + 1, by omega⟩) =
              .step toEnd .right [] := rfl
          rw [hds]; dsimp only
          rw [movePos_right_of_lt (show j.1 + 1 + 1 < v.length + 2 by simp [j]; omega)]
          simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq, true_and,
            and_true]
          exact Fin.ext (by simp [j]; omega)
        rw [hj, Prefix2DFT.runAux_succ, hst]; simp [hk']
  have hchkR_pass : ∀ (w : List Γ) {k : ℕ} {res : List (Δ × Fin (enrichR w).length)},
      TP.runAux (enrichR w) k (sim T.start, 0) = some res →
      ∀ (i : ℕ) (hi : i ≤ w.length),
      ∃ k', TP.runAux (enrichR w) k' (chkR (T.lookR.run (w.drop i).reverse),
        ⟨i, by rw [hlen_eR]; omega⟩) = some res := by
    intro w k res hsim0 i
    induction i with
    | zero =>
      intro _
      refine ⟨k + 1, ?_⟩
      have h0 : (⟨0, by rw [hlen_eR]; omega⟩ : Fin ((enrichR w).length + 2)) = 0 := rfl
      have hst : TP.stepCfg (enrichR w) (chkR (T.lookR.run (w.drop 0).reverse), 0) =
          some (sim T.start, 0, []) := by
        rw [TP.stepCfg_left]; rfl
      rw [h0, Prefix2DFT.runAux_succ, hst]; simp [hsim0]
    | succ i ihi =>
      intro hi
      obtain ⟨k', hk'⟩ := ihi (by omega)
      have hlt : i < w.length := by omega
      have hdrop : (w.drop i).reverse = (w.drop (i + 1)).reverse ++ [w[i]] := by
        rw [← List.cons_getElem_drop_succ (h := hlt), List.reverse_cons]
      have hstep : T.lookR.step (T.lookR.run (w.drop (i + 1)).reverse) w[i] =
          T.lookR.run (w.drop i).reverse := by
        rw [hdrop, SimpleDFA.run_append_singleton]
      let j : Fin (enrichR w).length := ⟨i, by rw [hlen_eR]; exact hlt⟩
      have hj_get : (enrichR w)[j] = (w[i], T.lookR.run (w.drop (i + 1)).reverse) :=
        hget_eR w hlt
      have hst : TP.stepCfg (enrichR w)
          (chkR (T.lookR.run (w.drop (i + 1)).reverse), ⟨j.1 + 1, by omega⟩) =
          some (chkR (T.lookR.run (w.drop i).reverse), ⟨i, by rw [hlen_eR]; omega⟩, []) := by
        rw [TP.stepCfg_sym]
        have hds : TP.deltaSym (chkR (T.lookR.run (w.drop (i + 1)).reverse)) (enrichR w)[j]
            (TP.look.stateAt (enrichR w) ⟨j.1 + 1, by omega⟩) =
            .step (chkR (T.lookR.run (w.drop i).reverse)) .left [] := by
          rw [hj_get]; simp [TP, chkR, hstep]
        rw [hds]; dsimp only
        rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)]
        simp [j]
      refine ⟨k' + 1, ?_⟩
      change TP.runAux (enrichR w) (k' + 1)
        (chkR (T.lookR.run (w.drop (i + 1)).reverse), ⟨j.1 + 1, by omega⟩) = some res
      rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
  have hsimTP : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T.runAux w k (q, p) = some res →
      ∃ k', TP.runAux (enrichR w) k' (sim q, p.cast (by rw [hlen_eR])) =
        some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := by
    intro w k
    have hcast : w.length + 2 = (enrichR w).length + 2 := by rw [hlen_eR]
    have hmap_fst : (enrichR w).map Prod.fst = w := by
      refine List.ext_getElem (by simp [enrichR]) fun i hi1 hi2 => ?_
      simp [enrichR]
    have hqL_eq : ∀ p' : Fin (w.length + 2),
        lookL'.stateAt (enrichR w) (p'.cast hcast) = T.lookL.stateAt w p' := by
      intro p'
      simp only [SimpleDFA.stateAt_eq_ite, Fin.val_cast]
      split_ifs with h0
      · rfl
      · rw [hlookL'_run, List.map_take, hmap_fst]
    induction k with
    | zero => intro q p res h; simp [Lookahead2DFT.runAux_zero] at h
    | succ k ihk =>
      intro q p res h
      rw [Lookahead2DFT.runAux_succ] at h
      by_cases h0 : p.1 = 0
      · have hp0 : p = 0 := Fin.ext h0
        subst hp0
        rw [T.stepCfg_left] at h
        have hstep_atLeft : ∃ k1,
            TP.runAux (enrichR w) k1 (atLeft q (rightStateAt T.lookR w 0), 0) =
            some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := by
          cases hd : T.deltaLeft q (rightStateAt T.lookR w 0) with
          | halt =>
            rw [hd] at h; cases h
            refine ⟨1, ?_⟩
            have hst : TP.stepCfg (enrichR w) (atLeft q (rightStateAt T.lookR w 0), 0) = none := by
              rw [TP.stepCfg_left]; simp [TP, atLeft, hd]
            rw [Prefix2DFT.runAux_succ, hst]; rfl
          | step q' m =>
            rw [hd] at h; dsimp only at h
            have hmc := movePos_cast hcast (0 : Fin (w.length + 2)) m
            cases hm : movePos (0 : Fin (w.length + 2)) m with
            | none =>
              rw [hm] at h hmc; cases h
              refine ⟨1, ?_⟩
              have hst : TP.stepCfg (enrichR w)
                  (atLeft q (rightStateAt T.lookR w 0), 0) = none := by
                rw [TP.stepCfg_left]
                have hdl : TP.deltaLeft (atLeft q (rightStateAt T.lookR w 0)) =
                    .step (sim q') m := by simp [TP, atLeft, hd]
                rw [hdl]; dsimp only
                have h0c : ((0 : Fin (w.length + 2)).cast hcast) = 0 := rfl
                rw [← h0c, hmc]; rfl
              rw [Prefix2DFT.runAux_succ, hst]; rfl
            | some p' =>
              rw [hm] at h hmc
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ihk q' p' res' hres'
              refine ⟨k' + 1, ?_⟩
              have hst : TP.stepCfg (enrichR w) (atLeft q (rightStateAt T.lookR w 0), 0) =
                  some (sim q', p'.cast hcast, []) := by
                rw [TP.stepCfg_left]
                have hdl : TP.deltaLeft (atLeft q (rightStateAt T.lookR w 0)) =
                    .step (sim q') m := by simp [TP, atLeft, hd]
                rw [hdl]; dsimp only
                have h0c : ((0 : Fin (w.length + 2)).cast hcast) = 0 := rfl
                rw [← h0c, hmc]; rfl
              rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
        obtain ⟨k1, hk1⟩ := hstep_atLeft
        have hr0 : rightStateAt T.lookR w 0 = T.lookR.run w.reverse := by simp [rightStateAt_eq_ite]
        rw [hr0] at hk1
        have hstep_fetch : ∃ k2,
            TP.runAux (enrichR w) k2 (fetchL q, ⟨1, by omega⟩) =
            some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := by
          by_cases hw0 : w.length = 0
          · have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw0
            have hrun0 : T.lookR.run w.reverse = T.lookR.start := by rw [hwnil]; rfl
            have h1last : (⟨1, by omega⟩ : Fin ((enrichR w).length + 2)) =
                Fin.last ((enrichR w).length + 1) := Fin.ext (by simp [hlen_eR, hw0])
            have hst : TP.stepCfg (enrichR w) (fetchL q, Fin.last ((enrichR w).length + 1)) =
                some (atLeft q (T.lookR.run w.reverse), 0, []) := by
              rw [TP.stepCfg_right]
              have hdr : TP.deltaRight (fetchL q)
                  (TP.look.stateAt (enrichR w) (Fin.last ((enrichR w).length + 1))) =
                  .step (atLeft q (T.lookR.run w.reverse)) .left := by rw [hrun0]
              rw [hdr]; dsimp only
              rw [movePos_left_of_pos (show 0 < (Fin.last ((enrichR w).length + 1)).1 by simp)]
              simp [hlen_eR, hw0]
            refine ⟨k1 + 1, ?_⟩
            rw [h1last, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk1]; rfl
          · have h0lt : 0 < w.length := by omega
            let j0 : Fin (enrichR w).length := ⟨0, by rw [hlen_eR]; exact h0lt⟩
            have hget0 : (enrichR w)[j0] = (w[0], T.lookR.run (w.drop 1).reverse) := by
              simpa [j0] using hget_eR w h0lt
            have hstep0 : T.lookR.step (T.lookR.run (w.drop 1).reverse) w[0] =
                T.lookR.run w.reverse := by
              have hcons : w[0] :: w.drop 1 = w := by
                simpa using List.cons_getElem_drop_succ (l := w) (n := 0) (h := h0lt)
              rw [← SimpleDFA.run_append_singleton, ← List.reverse_cons, hcons]
            have hst : TP.stepCfg (enrichR w) (fetchL q, ⟨j0.1 + 1, by omega⟩) =
                some (atLeft q (T.lookR.run w.reverse), 0, []) := by
              rw [TP.stepCfg_sym]
              have hds : TP.deltaSym (fetchL q) (enrichR w)[j0]
                  (TP.look.stateAt (enrichR w) ⟨j0.1 + 1, by omega⟩) =
                  .step (atLeft q (T.lookR.run w.reverse)) .left [] := by
                rw [hget0]; dsimp only [TP, fetchL]; rw [hstep0]
              rw [hds]; dsimp only
              rw [movePos_left_of_pos (show 0 < j0.1 + 1 by omega)]
              simp [j0]
            refine ⟨k1 + 1, ?_⟩
            change TP.runAux (enrichR w) (k1 + 1) (fetchL q, ⟨j0.1 + 1, by omega⟩) = _
            rw [Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk1]; rfl
        obtain ⟨k2, hk2⟩ := hstep_fetch
        refine ⟨k2 + 1, ?_⟩
        have h0c : (0 : Fin (w.length + 2)).cast hcast = 0 := rfl
        have hst : TP.stepCfg (enrichR w) (sim q, 0) = some (fetchL q, ⟨1, by omega⟩, []) := by
          rw [TP.stepCfg_left]
          have hdl : TP.deltaLeft (sim q) = .step (fetchL q) .right := rfl
          rw [hdl]; dsimp only
          rw [movePos_right_of_lt (p := (0 : Fin ((enrichR w).length + 2))) (by simp)]; rfl
        rw [h0c, Prefix2DFT.runAux_succ, hst]; dsimp only; rw [hk2]; rfl
      · by_cases h1 : p.1 ≤ w.length
        · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
          let j' : Fin (enrichR w).length := j.cast (by rw [hlen_eR])
          have hp_eq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          have hpc_eq : p.cast hcast = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by simp [j', j]; omega)
          have hTst := (congrArg (fun x => T.stepCfg w (q, x)) hp_eq).trans (T.stepCfg_sym w q j)
          rw [hTst] at h
          have hgetj : (enrichR w)[j'] = (w[j], rightStateAt T.lookR w ⟨j.1 + 1, by omega⟩) := by
            have hrj : rightStateAt T.lookR w ⟨j.1 + 1, by omega⟩ =
                T.lookR.run (w.drop (j.1 + 1)).reverse := by
              simp [rightStateAt_eq_ite, show j.1 + 1 ≤ w.length by omega]
            rw [hrj]
            simpa [j'] using hget_eR w j.isLt
          have hLj : TP.look.stateAt (enrichR w) ⟨j'.1 + 1, by omega⟩ =
              T.lookL.stateAt w ⟨j.1 + 1, by omega⟩ := by
            rw [← hpc_eq, ← hp_eq]
            exact hqL_eq p
          cases hd : T.deltaSym q w[j] (T.lookL.stateAt w ⟨j.1 + 1, by omega⟩)
              (rightStateAt T.lookR w ⟨j.1 + 1, by omega⟩) with
          | halt =>
            rw [hd] at h; cases h
            refine ⟨1, ?_⟩
            have hst : TP.stepCfg (enrichR w) (sim q, p.cast hcast) = none := by
              rw [hpc_eq, TP.stepCfg_sym]
              have hds : TP.deltaSym (sim q) (enrichR w)[j']
                  (TP.look.stateAt (enrichR w) ⟨j'.1 + 1, by omega⟩) = .halt := by
                rw [hgetj, hLj]; dsimp only [TP, sim]; rw [hd]
              rw [hds]
            rw [Prefix2DFT.runAux_succ, hst]; rfl
          | step q' dir out =>
            rw [hd] at h; dsimp only at h
            have hmc := movePos_cast hcast ⟨j.1 + 1, by omega⟩ dir
            cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir with
            | none =>
              rw [hm] at h hmc; cases h
              refine ⟨1, ?_⟩
              have hst : TP.stepCfg (enrichR w) (sim q, p.cast hcast) = none := by
                rw [hpc_eq, TP.stepCfg_sym]
                have hds : TP.deltaSym (sim q) (enrichR w)[j']
                    (TP.look.stateAt (enrichR w) ⟨j'.1 + 1, by omega⟩) =
                    .step (sim q') dir out := by
                  rw [hgetj, hLj]; dsimp only [TP, sim]; rw [hd]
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
              refine ⟨k' + 1, ?_⟩
              have hst : TP.stepCfg (enrichR w) (sim q, p.cast hcast) =
                  some (sim q', p'.cast hcast, out.map (·, j')) := by
                rw [hpc_eq, TP.stepCfg_sym]
                have hds : TP.deltaSym (sim q) (enrichR w)[j']
                    (TP.look.stateAt (enrichR w) ⟨j'.1 + 1, by omega⟩) =
                    .step (sim q') dir out := by
                  rw [hgetj, hLj]; dsimp only [TP, sim]; rw [hd]
                rw [hds]; dsimp only
                have hcastj : (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).cast hcast =
                    ⟨j'.1 + 1, by omega⟩ := Fin.ext rfl
                rw [← hcastj, hmc]; rfl
              rw [Prefix2DFT.runAux_succ, hst]
              simp only [hk', Option.map_some, Option.some.injEq, List.map_append, List.map_map]
              rfl
        · have hp_last : p = Fin.last (w.length + 1) :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          subst hp_last
          rw [T.stepCfg_right] at h
          have hlastc : (Fin.last (w.length + 1)).cast hcast =
              Fin.last ((enrichR w).length + 1) := Fin.ext (by simp [hlen_eR])
          have hLend : TP.look.stateAt (enrichR w) (Fin.last ((enrichR w).length + 1)) =
              T.lookL.stateAt w (Fin.last (w.length + 1)) := by
            rw [← hlastc]; exact hqL_eq _
          cases hd : T.deltaRight q (T.lookL.stateAt w (Fin.last (w.length + 1))) with
          | halt =>
            rw [hd] at h; cases h
            refine ⟨1, ?_⟩
            have hst : TP.stepCfg (enrichR w) (sim q, (Fin.last (w.length + 1)).cast hcast) =
                none := by
              rw [hlastc, TP.stepCfg_right]
              have hdr : TP.deltaRight (sim q)
                  (TP.look.stateAt (enrichR w) (Fin.last ((enrichR w).length + 1))) = .halt := by
                rw [hLend]; simp [TP, sim, hd]
              rw [hdr]
            rw [Prefix2DFT.runAux_succ, hst]; rfl
          | step q' dir =>
            rw [hd] at h; dsimp only at h
            have hmc := movePos_cast hcast (Fin.last (w.length + 1)) dir
            cases hm : movePos (Fin.last (w.length + 1)) dir with
            | none =>
              rw [hm] at h hmc; cases h
              refine ⟨1, ?_⟩
              have hst : TP.stepCfg (enrichR w) (sim q, (Fin.last (w.length + 1)).cast hcast) =
                  none := by
                rw [hlastc, TP.stepCfg_right]
                have hdr : TP.deltaRight (sim q)
                    (TP.look.stateAt (enrichR w) (Fin.last ((enrichR w).length + 1))) =
                    .step (sim q') dir := by
                  rw [hLend]; simp [TP, sim, hd]
                rw [hdr]; dsimp only
                rw [← hlastc, hmc]; rfl
              rw [Prefix2DFT.runAux_succ, hst]; rfl
            | some p' =>
              rw [hm] at h hmc
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ihk q' p' res' hres'
              refine ⟨k' + 1, ?_⟩
              have hst : TP.stepCfg (enrichR w) (sim q, (Fin.last (w.length + 1)).cast hcast) =
                  some (sim q', p'.cast hcast, []) := by
                rw [hlastc, TP.stepCfg_right]
                have hdr : TP.deltaRight (sim q)
                    (TP.look.stateAt (enrichR w) (Fin.last ((enrichR w).length + 1))) =
                    .step (sim q') dir := by
                  rw [hLend]; simp [TP, sim, hd]
                rw [hdr]; dsimp only
                rw [← hlastc, hmc]; rfl
              rw [Prefix2DFT.runAux_succ, hst]; simp [hk']
  have hTP_tot : TP.IsTotal := by
    intro v
    let w := v.map Prod.fst
    by_cases hv : v = enrichR w
    · rw [hv]
      obtain ⟨k0, hk0⟩ := htot w
      rcases Option.isSome_iff_exists.1 hk0 with ⟨res, hres⟩
      obtain ⟨k1, hk1⟩ := hsimTP w k0 T.start 0 res hres
      obtain ⟨k2, hk2⟩ := hchkR_pass w hk1 w.length (le_refl _)
      rw [List.drop_length, List.reverse_nil, SimpleDFA.run_nil] at hk2
      have hk2' : TP.runAux (enrichR w) k2 (chkR T.lookR.start, ⟨(enrichR w).length, by omega⟩) =
          some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := by
        simpa [hlen_eR] using hk2
      obtain ⟨k3, hk3⟩ := htoEnd (enrichR w) hk2' ((enrichR w).length + 1) 0 (Nat.zero_le _)
        (by omega)
      refine ⟨k3, ?_⟩
      change (TP.runAux (enrichR w) k3 (toEnd, ⟨0, by omega⟩)).isSome
      rw [hk3]; rfl
    · have hex_bad : ∃ d : ℕ, ∃ hd : d < v.length,
          (v[v.length - 1 - d]'(by omega)).2 ≠
            T.lookR.run (w.drop (v.length - d)).reverse := by
        by_contra hall
        push Not at hall
        apply hv
        refine List.ext_getElem (by simp [enrichR, w]) fun i hi1 hi2 => ?_
        have hiw : i < w.length := by simpa [w] using hi1
        rw [hget_eR w hiw]
        have hbad_i := hall (v.length - 1 - i) (by omega)
        have heq1 : v.length - 1 - (v.length - 1 - i) = i := by omega
        have heq2 : v.length - (v.length - 1 - i) = i + 1 := by omega
        refine Prod.ext (by simp [w]) ?_
        simpa [heq1, heq2] using hbad_i
      let d := Nat.find hex_bad
      obtain ⟨hd, hbad⟩ := Nat.find_spec hex_bad
      have hgood : ∀ s < d,
          (v[v.length - 1 - s]'(by omega)).2 =
            T.lookR.run (w.drop (v.length - s)).reverse := by
        intro s hs
        have hns := Nat.find_min hex_bad hs
        push Not at hns
        exact hns (by omega)
      have hwalkL : ∀ (t s : ℕ), s ≤ d → d - s = t →
          ∃ k, (TP.runAux v k (chkR (T.lookR.run (w.drop (v.length - s)).reverse),
            ⟨v.length - s, by omega⟩)).isSome := by
        intro t
        induction t with
        | zero =>
          intro s hs ht
          have hsd : s = d := by omega
          subst hsd
          let j : Fin v.length := ⟨v.length - 1 - d, by omega⟩
          have hbad' : v[j].2 ≠ T.lookR.run (w.drop (v.length - d)).reverse := hbad
          have hj : (⟨v.length - d, by omega⟩ : Fin (v.length + 2)) = ⟨j.1 + 1, by omega⟩ :=
            Fin.ext (by simp [j]; omega)
          have hst : TP.stepCfg v
              (chkR (T.lookR.run (w.drop (v.length - d)).reverse), ⟨j.1 + 1, by omega⟩) = none := by
            rw [TP.stepCfg_sym]
            have hds : TP.deltaSym (chkR (T.lookR.run (w.drop (v.length - d)).reverse)) v[j]
                (TP.look.stateAt v ⟨j.1 + 1, by omega⟩) = .halt := by
              dsimp only [TP, chkR]; simp only [hbad', ↓reduceIte]
            rw [hds]
          refine ⟨1, ?_⟩
          rw [hj, Prefix2DFT.runAux_succ, hst]; rfl
        | succ t iht =>
          intro s hs ht
          have hslt : s < d := by omega
          have hvs := hgood s hslt
          obtain ⟨k', hk'⟩ := iht (s + 1) (by omega) (by omega)
          let j : Fin v.length := ⟨v.length - 1 - s, by omega⟩
          have hvs' : v[j].2 = T.lookR.run (w.drop (v.length - s)).reverse := hvs
          have hj : (⟨v.length - s, by omega⟩ : Fin (v.length + 2)) = ⟨j.1 + 1, by omega⟩ :=
            Fin.ext (by simp [j]; omega)
          have hltw : v.length - 1 - s < w.length := by simp [w]; omega
          have hstep : T.lookR.step (T.lookR.run (w.drop (v.length - s)).reverse) v[j].1 =
              T.lookR.run (w.drop (v.length - (s + 1))).reverse := by
            have hdrop : (w.drop (v.length - 1 - s)).reverse =
                (w.drop (v.length - 1 - s + 1)).reverse ++ [w[v.length - 1 - s]] := by
              rw [← List.cons_getElem_drop_succ (h := hltw), List.reverse_cons]
            have h1 : v.length - (s + 1) = v.length - 1 - s := by omega
            have h2 : v.length - 1 - s + 1 = v.length - s := by omega
            rw [h1, hdrop, h2, SimpleDFA.run_append_singleton]
            simp [w, j]
          have hst : TP.stepCfg v
              (chkR (T.lookR.run (w.drop (v.length - s)).reverse), ⟨j.1 + 1, by omega⟩) =
              some (chkR (T.lookR.run (w.drop (v.length - (s + 1))).reverse),
                ⟨v.length - (s + 1), by omega⟩, []) := by
            rw [TP.stepCfg_sym]
            have hds : TP.deltaSym (chkR (T.lookR.run (w.drop (v.length - s)).reverse)) v[j]
                (TP.look.stateAt v ⟨j.1 + 1, by omega⟩) =
                .step (chkR (T.lookR.run (w.drop (v.length - (s + 1))).reverse)) .left [] := by
              dsimp only [TP, chkR]; simp only [hvs', ↓reduceIte]; rw [hstep]
            rw [hds]; dsimp only
            rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)]
            simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq, true_and,
              and_true]
            exact Fin.ext (by simp [j]; omega)
          refine ⟨k' + 1, ?_⟩
          rw [hj, Prefix2DFT.runAux_succ, hst]
          simpa using hk'
      obtain ⟨k', hk'⟩ := hwalkL d 0 (Nat.zero_le d) (by omega)
      rcases Option.isSome_iff_exists.1 hk' with ⟨res, hres⟩
      have hwlen : w.length = v.length := by simp [w]
      have hres' : TP.runAux v k' (chkR T.lookR.start, ⟨v.length, by omega⟩) = some res := by
        have hdrop0 : T.lookR.run (w.drop v.length).reverse = T.lookR.start := by
          rw [← hwlen, List.drop_length, List.reverse_nil, SimpleDFA.run_nil]
        simpa [hdrop0] using hres
      obtain ⟨k'', hk''⟩ := htoEnd v hres' (v.length + 1) 0 (Nat.zero_le _) (by omega)
      refine ⟨k'', ?_⟩
      change (TP.runAux v k'' (toEnd, ⟨0, by omega⟩)).isSome
      rw [hk'']; rfl
  obtain ⟨Q1, _, U1, hU1_tot, hU1_eq⟩ := TP.exists_twoWayDFT hTP_tot
  obtain ⟨Q2, _, U2, hU2_tot, hU2_eq⟩ := exists_twoWayDFT_of_reverse U1 hU1_tot
  have hrev_enrich : ∀ w : List Γ, (enrichR w).reverse = T.lookR.enrich w.reverse := by
    intro w
    refine List.ext_getElem (by simp [enrichR]) fun i hi1 hi2 => ?_
    have hlen := hlen_eR w
    have hiw : i < w.length := by rw [List.length_reverse, hlen] at hi1; exact hi1
    rw [List.getElem_reverse]
    have hidx : (enrichR w).length - 1 - i = w.length - 1 - i := by rw [hlen]
    have hgetL : (enrichR w)[(enrichR w).length - 1 - i]'(by omega) =
        (w[w.length - 1 - i]'(by omega), T.lookR.run (w.drop (w.length - 1 - i + 1)).reverse) := by
      simpa only [hidx] using hget_eR w (show w.length - 1 - i < w.length by omega)
    rw [hgetL, SimpleDFA.getElem_enrich T.lookR w.reverse (by simpa using hiw)]
    have h1 : w.reverse[i]'(by simpa using hiw) = w[w.length - 1 - i]'(by omega) :=
      List.getElem_reverse (i := i) (h := by simpa using hiw)
    have h2 : (w.drop (w.length - 1 - i + 1)).reverse = w.reverse.take i := by
      rw [List.reverse_drop, show w.length - (w.length - 1 - i + 1) = i by omega]
    rw [h1, h2]
  let T2 : Prefix2DFT Q2 QR Γ Δ := Prefix2DFT.ofEnrichedTwoWayDFT T.lookR U2
  have hT2_tot : T2.IsTotal := by
    intro u
    have hc := U2.runAux_card_isSome (T.lookR.enrich u) (hU2_tot (T.lookR.enrich u))
    rcases Option.isSome_iff_exists.1 hc with ⟨r, hr⟩
    refine ⟨Fintype.card Q2 * ((T.lookR.enrich u).length + 2), ?_⟩
    change ((Prefix2DFT.ofEnrichedTwoWayDFT T.lookR U2).runAux u _ (U2.start, 0)).isSome
    rw [Prefix2DFT.runAux_ofEnrichedTwoWayDFT]
    change ((U2.runAux (T.lookR.enrich u) _ (U2.start, 0)).map _).isSome
    rw [hr]; rfl
  obtain ⟨Q3, _, U3, hU3_tot, hU3_eq⟩ := T2.exists_twoWayDFT hT2_tot
  obtain ⟨Q4, _, U4, hU4_tot, hU4_eq⟩ := exists_twoWayDFT_of_reverse U3 hU3_tot
  refine ⟨Q4, inferInstance, U4, hU4_tot, fun w k res hres => ?_⟩
  obtain ⟨k1, hk1⟩ := hsimTP w k T.start 0 res hres
  obtain ⟨k2, hk2⟩ := hchkR_pass w hk1 w.length (le_refl _)
  rw [List.drop_length, List.reverse_nil, SimpleDFA.run_nil] at hk2
  have hk2' : TP.runAux (enrichR w) k2 (chkR T.lookR.start, ⟨(enrichR w).length, by omega⟩) =
      some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := by
    simpa [hlen_eR] using hk2
  obtain ⟨k3, hk3⟩ := htoEnd (enrichR w) hk2' ((enrichR w).length + 1) 0 (Nat.zero_le _) (by omega)
  have hk3' : TP.runAux (enrichR w) k3 (TP.start, 0) =
      some (res.map fun x => (x.1, x.2.cast (by rw [hlen_eR]))) := hk3
  have h1 : U1.evalOrigin (enrichR w) = res.map fun x => (x.1, x.2.cast (by rw [hlen_eR])) :=
    hU1_eq (enrichR w) k3 _ hk3'
  have h2_aux : ∀ (v1 v2 : List (Γ × QR)) (heq : v1.reverse = v2),
      U2.evalOrigin v1 =
        (U1.evalOrigin v2).map fun x => (x.1, x.2.rev.cast (by rw [← heq, List.length_reverse])) :=
    by rintro v1 _ rfl; exact hU2_eq v1
  have h2 : U2.evalOrigin (T.lookR.enrich w.reverse) =
      (U1.evalOrigin (enrichR w)).map fun x => (x.1, x.2.rev.cast (by simp [enrichR])) :=
    h2_aux (T.lookR.enrich w.reverse) (enrichR w) (by rw [← hrev_enrich w, List.reverse_reverse])
  have h3 : U3.evalOrigin w.reverse =
      (U2.evalOrigin (T.lookR.enrich w.reverse)).map
        fun x => (x.1, x.2.cast (by simp)) := by
    have hc := U2.runAux_card_isSome (T.lookR.enrich w.reverse) (hU2_tot _)
    rcases Option.isSome_iff_exists.1 hc with ⟨r, hr⟩
    have hr_eq := U2.evalOrigin_eq_of_runAux (T.lookR.enrich w.reverse) hr
    have hT2_run : T2.runAux w.reverse (Fintype.card Q2 * ((T.lookR.enrich w.reverse).length + 2))
        (T2.start, 0) =
        some (r.map fun x => (x.1, x.2.cast (by simp))) := by
      change (Prefix2DFT.ofEnrichedTwoWayDFT T.lookR U2).runAux w.reverse _ (U2.start, 0) = _
      rw [Prefix2DFT.runAux_ofEnrichedTwoWayDFT]
      change (U2.runAux (T.lookR.enrich w.reverse) _ (U2.start, 0)).map _ = _
      rw [hr]; rfl
    rw [hU3_eq w.reverse _ _ hT2_run, hr_eq]
  rw [hU4_eq w, h3, h2, h1, List.map_map, List.map_map, List.map_map]
  conv_rhs => rw [← List.map_id res]
  refine List.map_congr_left fun x _ => ?_
  refine Prod.ext rfl (Fin.ext ?_)
  dsimp only [Function.comp_apply, id_eq]
  simp only [Fin.val_cast, Fin.val_rev, List.length_reverse, hlen_eR]
  omega

end Lookahead2DFT

end Papers.arxiv_2301_09234
