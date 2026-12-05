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

public import Papers.arxiv_2301_09234.PebbleMachine
import Papers.arxiv_2301_09234.PebbleMachineBack
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max

/-!
# Equivalence of `Pebble k` and Concrete Stack-Based `k`-Pebble Transducers

This module proves the `(→)` direction (`Pebble k ⊆ IsPebbleTransducerFun k`) and combines it
with `PebbleMachineBack` to establish the Proposition in Section 3.2 of Kiefer–Nguyên–Pradic
(`arXiv:2301.09234`): for every `k ≥ 1`, `Pebble k` is exactly the class of string-to-string
functions computed by total stack-based `k`-pebble transducers.

## Main results

* `Papers.arxiv_2301_09234.mem_pebble_iff_pebbleTransducer`: Proposition of Section 3.2:
  for every `k ≥ 1`, `f ∈ Pebble k ↔ IsPebbleTransducerFun k hk f`.
-/

public section

namespace Papers.arxiv_2301_09234

private theorem cast_movePos_markAt {Γ : Type*} (w : List Γ) (j : Fin w.length)
    (p : Fin ((markAt w j).length + 2)) (dir : Move) :
    movePos (Fin.cast (by rw [markAt_length]) p) dir =
      (movePos p dir).map (Fin.cast (by rw [markAt_length])) := by
  cases dir with
  | stay => rfl
  | left =>
    simp only [movePos_eq]
    by_cases h : 0 < p.1 <;> simp [h]
  | right =>
    simp only [movePos_eq]
    by_cases h : p.1 + 1 < (markAt w j).length + 2
    · have h' : p.1 + 1 < w.length + 2 := by simpa [markAt_length] using h
      simp [h, h']
    · have h' : ¬(p.1 + 1 < w.length + 2) := by simpa [markAt_length] using h
      simp [h, h']

private theorem pebble_to_pebbleTransducer (k : ℕ) :
    ∀ {Γ Δ : Type*} [Finite Γ] {f : List Γ → List Δ},
      f ∈ Pebble (k + 1) → IsPebbleTransducerFun (k + 1) (Nat.succ_pos k) f := by
  induction k with
  | zero =>
    intro Γ Δ _ f hf
    obtain ⟨Q, _, T, htot, hT⟩ := Pebble.isRegularFun_of_one hf
    let M : PebbleTransducer Q Γ Δ 1 :=
      { start := T.start
        deltaLeft := fun _ q _ =>
          match T.deltaLeft q with
          | .halt => .halt
          | .step q' dir => .move q' dir
        deltaSym := fun _ q a _ =>
          match T.deltaSym q a with
          | .halt => .halt
          | .step q' dir out => .move q' dir out
        deltaRight := fun _ q _ =>
          match T.deltaRight q with
          | .halt => .halt
          | .step q' dir => .move q' dir }
    have hsim : ∀ (w : List Γ) (n : ℕ) (q : Q) (p : Fin (w.length + 2))
        (res : List (Δ × Fin w.length)),
        T.runAux w n (q, p) = some res →
        ∃ q_f, M.runAux w n ⟨q, [], p⟩ = some (q_f, res.map Prod.fst) := by
      intro w n
      induction n with
      | zero => intro _ _ _ h; simp [TwoWayDFT.runAux_zero] at h
      | succ n ih =>
        intro q p res h
        rw [TwoWayDFT.runAux_succ] at h
        rw [PebbleTransducer.runAux_succ]
        by_cases hp0 : p.1 = 0
        · have h0 : p = 0 := Fin.ext hp0; subst h0
          rw [T.stepCfg_left] at h
          have hMs : M.step w ⟨q, [], 0⟩ =
              match T.deltaLeft q with
              | .halt => none
              | .step q' dir =>
                (movePos (0 : Fin (w.length + 2)) dir).map fun p' => (⟨q', [], p'⟩, []) := by
            rw [PebbleTransducer.step_eq]; simp [M]; cases T.deltaLeft q <;> rfl
          rw [hMs]
          cases hdl : T.deltaLeft q with
          | halt => rw [hdl] at h; cases h; exact ⟨q, rfl⟩
          | step q' dir =>
            rw [hdl] at h; dsimp only at h ⊢
            cases hm : movePos (0 : Fin (w.length + 2)) dir with
            | none => rw [hm] at h; cases h; exact ⟨q, rfl⟩
            | some p' =>
              rw [hm] at h
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨q_f, hq⟩ := ih q' p' res' hres'
              exact ⟨q_f, by rw [Option.map_some]; dsimp only; rw [hq]; rfl⟩
        · by_cases hp1 : p.1 ≤ w.length
          · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
            have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [hpeq] at h ⊢
            rw [T.stepCfg_sym] at h
            have hMs : M.step w ⟨q, [], ⟨j.1 + 1, by omega⟩⟩ =
                match T.deltaSym q w[j] with
                | .halt => none
                | .step q' dir out =>
                  (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir).map fun p' =>
                    (⟨q', [], p'⟩, out) := by
              rw [PebbleTransducer.step_eq]
              have hle : j.1 + 1 ≤ w.length := by omega
              simp [M, hle]; cases T.deltaSym q w[j] <;> rfl
            rw [hMs]
            cases hds : T.deltaSym q w[j] with
            | halt => rw [hds] at h; cases h; exact ⟨q, rfl⟩
            | step q' dir out =>
              rw [hds] at h; dsimp only at h ⊢
              cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir with
              | none => rw [hm] at h; cases h; exact ⟨q, rfl⟩
              | some p' =>
                rw [hm] at h
                simp only [Option.map_some, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨q_f, hq⟩ := ih q' p' res' hres'
                refine ⟨q_f, ?_⟩
                rw [Option.map_some]; dsimp only; rw [hq]
                simp [List.map_append, List.map_map, Function.comp_def]
          · have hlast : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hlast
            rw [T.stepCfg_right] at h
            have hMs : M.step w ⟨q, [], Fin.last (w.length + 1)⟩ =
                match T.deltaRight q with
                | .halt => none
                | .step q' dir =>
                  (movePos (Fin.last (w.length + 1)) dir).map fun p' => (⟨q', [], p'⟩, []) := by
              rw [PebbleTransducer.step_eq]; simp [M]; cases T.deltaRight q <;> rfl
            rw [hMs]
            cases hdr : T.deltaRight q with
            | halt => rw [hdr] at h; cases h; exact ⟨q, rfl⟩
            | step q' dir =>
              rw [hdr] at h; dsimp only at h ⊢
              cases hm : movePos (Fin.last (w.length + 1)) dir with
              | none => rw [hm] at h; cases h; exact ⟨q, rfl⟩
              | some p' =>
                rw [hm] at h
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨q_f, hq⟩ := ih q' p' res' hres'
                exact ⟨q_f, by rw [Option.map_some]; dsimp only; rw [hq]; rfl⟩
    refine ⟨Q, inferInstance, M, fun w => ?_, fun w => ?_⟩
    · rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
      obtain ⟨q_f, hq⟩ := hsim w _ T.start 0 res hres
      exact ⟨_, by change (M.runAux w _ ⟨T.start, [], 0⟩).isSome = true; rw [hq]; rfl⟩
    · rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
      obtain ⟨q_f, hq⟩ := hsim w _ T.start 0 res hres
      rw [M.eval_eq_of_runAux w hq, ← hT w, T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres]
  | succ k ih =>
    intro Γ Δ _ f hf
    classical
    have := Fintype.ofFinite Γ
    rcases hf with ⟨I, _, fOrigin, g, ⟨Qg, _, Tg, hTgtot, hTg⟩, hg, rfl⟩
    have hchild : ∀ i : I, IsPebbleTransducerFun (k + 1) (Nat.succ_pos k) (g i) :=
      fun i => ih (hg i)
    choose Qi hQifin Mi hMitot hMieq using hchild
    let _ : ∀ i, Fintype (Qi i) := hQifin
    let maxLen : ℕ := Finset.univ.sup fun p : Qg × Γ =>
      match Tg.deltaSym p.1 p.2 with
      | .halt => 0
      | .step _ _ out => out.length
    have hle_maxLen : ∀ (q : Qg) (a : Γ) (q' : Qg) (dir : Move) (out : List I),
        Tg.deltaSym q a = .step q' dir out → out.length ≤ maxLen := by
      intro q a q' dir out h
      have hsup := Finset.le_sup (f := fun p : Qg × Γ =>
        match Tg.deltaSym p.1 p.2 with | .halt => 0 | .step _ _ o => o.length)
        (Finset.mem_univ (q, a))
      simpa [h] using hsup
    let Idx := Fin (maxLen + 1)
    let Qall : Type := (Qg × Idx) ⊕ ((Qg × Idx) × (i : I) × Qi i) ⊕ (Qg × Idx)
    let nextIdx (idx : Idx) : Idx :=
      if h : idx.1 + 1 ≤ maxLen then ⟨idx.1 + 1, by omega⟩ else idx
    let M : PebbleTransducer Qall Γ Δ (k + 2) :=
      { start := .inl (Tg.start, 0)
        deltaLeft := fun d s mask =>
          match s with
          | .inl (q, _) =>
            match Tg.deltaLeft q with
            | .halt => .halt
            | .step q' dir => .move (.inl (q', 0)) dir
          | .inr (.inl (tag, ⟨i, qi⟩)) =>
            if hd : 0 < d.1 then
              let d' : Fin (k + 1) := ⟨d.1 - 1, by omega⟩
              match (Mi i).deltaLeft d' qi (fun r => mask r.succ) with
              | .halt => .move (.inr (.inr tag)) .stay
              | .move _ .left => .move (.inr (.inr tag)) .stay
              | .move qi' dir => .move (.inr (.inl (tag, ⟨i, qi'⟩))) dir
              | .push callee =>
                if d'.1 + 1 < k + 1 then .push (.inr (.inl (tag, ⟨i, callee⟩)))
                else .move (.inr (.inr tag)) .stay
              | .pop ret =>
                if 0 < d'.1 then .pop (.inr (.inl (tag, ⟨i, ret⟩)))
                else .move (.inr (.inr tag)) .stay
            else .halt
          | .inr (.inr (q, idx)) =>
            if d.1 = 1 then .pop (.inl (q, nextIdx idx))
            else if 1 < d.1 then .pop (.inr (.inr (q, idx)))
            else .halt
        deltaSym := fun d s a mask =>
          match s with
          | .inl (q, idx) =>
            match Tg.deltaSym q a with
            | .halt => .halt
            | .step q' dir out =>
              if hlt : idx.1 < out.length then
                let i := out[idx.1]
                .push (.inr (.inl ((q, idx), ⟨i, (Mi i).start⟩)))
              else .move (.inl (q', 0)) dir []
          | .inr (.inl (tag, ⟨i, qi⟩)) =>
            if hd : 0 < d.1 then
              let d' : Fin (k + 1) := ⟨d.1 - 1, by omega⟩
              let a' : Marked Γ := if mask 0 then .inr a else .inl a
              match (Mi i).deltaSym d' qi a' (fun r => mask r.succ) with
              | .halt => .move (.inr (.inr tag)) .stay []
              | .move qi' dir out => .move (.inr (.inl (tag, ⟨i, qi'⟩))) dir out
              | .push callee =>
                if d'.1 + 1 < k + 1 then .push (.inr (.inl (tag, ⟨i, callee⟩)))
                else .move (.inr (.inr tag)) .stay []
              | .pop ret =>
                if 0 < d'.1 then .pop (.inr (.inl (tag, ⟨i, ret⟩)))
                else .move (.inr (.inr tag)) .stay []
            else .halt
          | .inr (.inr (q, idx)) =>
            if d.1 = 1 then .pop (.inl (q, nextIdx idx))
            else if 1 < d.1 then .pop (.inr (.inr (q, idx)))
            else .halt
        deltaRight := fun d s mask =>
          match s with
          | .inl (q, _) =>
            match Tg.deltaRight q with
            | .halt => .halt
            | .step q' dir => .move (.inl (q', 0)) dir
          | .inr (.inl (tag, ⟨i, qi⟩)) =>
            if hd : 0 < d.1 then
              let d' : Fin (k + 1) := ⟨d.1 - 1, by omega⟩
              match (Mi i).deltaRight d' qi (fun r => mask r.succ) with
              | .halt => .move (.inr (.inr tag)) .stay
              | .move _ .right => .move (.inr (.inr tag)) .stay
              | .move qi' dir => .move (.inr (.inl (tag, ⟨i, qi'⟩))) dir
              | .push callee =>
                if d'.1 + 1 < k + 1 then .push (.inr (.inl (tag, ⟨i, callee⟩)))
                else .move (.inr (.inr tag)) .stay
              | .pop ret =>
                if 0 < d'.1 then .pop (.inr (.inl (tag, ⟨i, ret⟩)))
                else .move (.inr (.inr tag)) .stay
            else .halt
          | .inr (.inr (q, idx)) =>
            if d.1 = 1 then .pop (.inl (q, nextIdx idx))
            else if 1 < d.1 then .pop (.inr (.inr (q, idx)))
            else .halt }
    have hunwind : ∀ (w : List Γ) (j : Fin w.length) (q : Qg) (idx : Idx)
        (stk' : List (Fin (w.length + 2))) (hstk : stk'.length < k + 1)
        (pos : Fin (w.length + 2)) {n₂ : ℕ} {q_f : Qall} {out₂ : List Δ},
        M.runAux w n₂ ⟨.inl (q, nextIdx idx), [], ⟨j.1 + 1, by omega⟩⟩ = some (q_f, out₂) →
        M.runAux w (stk'.length + 1 + n₂)
          ⟨.inr (.inr (q, idx)), stk' ++ [⟨j.1 + 1, by omega⟩], pos⟩ = some (q_f, out₂) := by
      intro w j q idx stk'
      induction stk' with
      | nil =>
        intro _ pos n₂ q_f out₂ hr
        simp only [List.length_nil, zero_add, List.nil_append]
        rw [Nat.add_comm 1 n₂, PebbleTransducer.runAux_succ]
        have hst : M.step w ⟨.inr (.inr (q, idx)), [⟨j.1 + 1, by omega⟩], pos⟩ =
            some (⟨.inl (q, nextIdx idx), [], ⟨j.1 + 1, by omega⟩⟩, []) := by
          rw [PebbleTransducer.step_eq]
          have hd : ([⟨j.1 + 1, by omega⟩] : List (Fin (w.length + 2))).length < k + 2 := by simp
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          split_ifs <;> simp [M]
        rw [hst]; dsimp only; rw [hr]; rfl
      | cons p_top rest ihs =>
        intro hstk pos n₂ q_f out₂ hr
        have hrest : rest.length < k + 1 := by simp at hstk; omega
        have hst : M.step w ⟨.inr (.inr (q, idx)), (p_top :: rest) ++ [⟨j.1 + 1, by omega⟩], pos⟩ =
            some (⟨.inr (.inr (q, idx)), rest ++ [⟨j.1 + 1, by omega⟩], p_top⟩, []) := by
          rw [PebbleTransducer.step_eq]
          have hd : ((p_top :: rest) ++ [(⟨j.1 + 1, by omega⟩ : Fin (w.length + 2))]).length <
              k + 2 := by simp only [List.length_append, List.length_singleton]; omega
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          split_ifs <;> simp [M]
        have heq_n : (p_top :: rest).length + 1 + n₂ = (rest.length + 1 + n₂) + 1 := by simp; omega
        rw [heq_n, PebbleTransducer.runAux_succ, hst]; dsimp only; rw [ihs hrest p_top hr]; rfl
    have hchild_sim : ∀ (w : List Γ) (j : Fin w.length) (q : Qg) (idx : Idx) (i : I)
        (m : ℕ) (qi q_end : Qi i) (stk' : List (Fin ((markAt w j).length + 2)))
        (hstk : stk'.length < k + 1) (pos' : Fin ((markAt w j).length + 2))
        (out₁ : List Δ) {n₂ : ℕ} {q_f : Qall} {out₂ : List Δ},
        (Mi i).runAux (markAt w j) m ⟨qi, stk', pos'⟩ = some (q_end, out₁) →
        M.runAux w n₂ ⟨.inl (q, nextIdx idx), [], ⟨j.1 + 1, by omega⟩⟩ = some (q_f, out₂) →
        ∃ n, M.runAux w n
          ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
            stk'.map (Fin.cast (by rw [markAt_length])) ++ [⟨j.1 + 1, by omega⟩],
            Fin.cast (by rw [markAt_length]) pos'⟩ = some (q_f, out₁ ++ out₂) := by
      intro w j q idx i m
      let castP : Fin ((markAt w j).length + 2) → Fin (w.length + 2) :=
        Fin.cast (by rw [markAt_length])
      let p0 : Fin (w.length + 2) := ⟨j.1 + 1, by omega⟩
      induction m with
      | zero => intro _ _ _ _ _ _ _ _ _ h _; simp [PebbleTransducer.runAux_zero] at h
      | succ m ihm =>
        intro qi q_end stk' hstk pos' out₁ n₂ q_f out₂ hrun hcont
        rw [PebbleTransducer.runAux_succ] at hrun
        have hlen : (stk'.map castP ++ [p0]).length = stk'.length + 1 := by simp
        have hdepthM : (stk'.map castP ++ [p0]).length < k + 2 := by rw [hlen]; omega
        have hmask_eq : coincMask (k + 2) (stk'.map castP ++ [p0]) (castP pos') =
            Fin.cons (decide (p0 = castP pos')) (coincMask (k + 1) stk' pos') := by
          rw [coincMask_append_singleton]
          congr 1
          funext r
          simp only [coincMask_eq, ← List.map_reverse, List.getElem?_map]
          cases stk'.reverse[r.1]? with
          | none => rfl
          | some p =>
            simp only [Option.map_some, decide_eq_decide]
            exact ⟨fun h => Fin.ext (by simpa [castP] using congrArg Fin.val h),
              fun h => congrArg castP h⟩
        have hmask_succ : (fun r : Fin (k + 1) =>
            coincMask (k + 2) (stk'.map castP ++ [p0]) (castP pos') r.succ) =
            coincMask (k + 1) stk' pos' := by
          rw [hmask_eq]; funext r; rfl
        have hcast_move : ∀ dir : Move,
            movePos (castP pos') dir = (movePos pos' dir).map castP :=
          fun dir => cast_movePos_markAt w j pos' dir
        have hd'_eq : (⟨(stk'.map castP ++ [p0]).length - 1, by omega⟩ : Fin (k + 1)) =
            ⟨stk'.length, hstk⟩ := Fin.ext (by simp [hlen])
        have hiff_push : (stk'.length + 1 + 1 < k + 2) ↔ (stk'.length + 1 < k + 1) := by omega
        have finish_halt : ∀ (hstM : M.step w ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
              stk'.map castP ++ [p0], castP pos'⟩ =
              some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])),
            out₁ = [] →
            ∃ n, M.runAux w n ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
              stk'.map castP ++ [p0], castP pos'⟩ = some (q_f, out₁ ++ out₂) := by
          intro hstM hout1
          subst hout1
          refine ⟨(stk'.map castP).length + 1 + n₂ + 1, ?_⟩
          rw [PebbleTransducer.runAux_succ, hstM]; dsimp only
          have hu := hunwind w j q idx (stk'.map castP) (by simp [hstk]) (castP pos') hcont
          rw [hu]; rfl
        by_cases h0 : pos'.1 = 0
        · have h0c : (castP pos').1 = 0 := h0
          have hMi_st : (Mi i).step (markAt w j) ⟨qi, stk', pos'⟩ =
              match (Mi i).deltaLeft ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
              | .halt => none
              | .move qi' dir => (movePos pos' dir).map fun p' => (⟨qi', stk', p'⟩, [])
              | .push callee =>
                if stk'.length + 1 < k + 1 then some (⟨callee, pos' :: stk', 0⟩, []) else none
              | .pop ret =>
                match stk' with
                | [] => none
                | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
            rw [PebbleTransducer.step_eq]
            simp only [hstk, ↓reduceDIte, h0]
            cases (Mi i).deltaLeft ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
            | pop _ => cases stk' <;> rfl
            | _ => rfl
          have hM_st : M.step w ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
              stk'.map castP ++ [p0], castP pos'⟩ =
              match (Mi i).deltaLeft ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
              | .halt => some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
              | .move _ .left =>
                some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
              | .move qi' dir =>
                (movePos pos' dir).map fun p' =>
                  (⟨.inr (.inl ((q, idx), ⟨i, qi'⟩)), stk'.map castP ++ [p0], castP p'⟩, [])
              | .push callee =>
                if stk'.length + 1 < k + 1 then
                  some (⟨.inr (.inl ((q, idx), ⟨i, callee⟩)),
                    castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
                else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
              | .pop ret =>
                if 0 < stk'.length then
                  match stk'.map castP ++ [p0] with
                  | [] => none
                  | p_top :: rest =>
                    some (⟨.inr (.inl ((q, idx), ⟨i, ret⟩)), rest, p_top⟩, [])
                else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, []) := by
            rw [PebbleTransducer.step_eq]
            rw [dite_eq_left_of_eq_true (eq_true hdepthM), dite_eq_left_of_eq_true (eq_true h0c)]
            dsimp only [M]
            have hpos_d : 0 < (stk'.map castP ++ [p0]).length := by rw [hlen]; omega
            simp only [dite_eq_left_of_eq_true (eq_true hpos_d), hd'_eq, hmask_succ]
            cases (Mi i).deltaLeft ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
            | halt => simp [movePos_stay]
            | move qi' dir =>
              cases dir <;> simp [movePos_stay, hcast_move, Option.map_map, Function.comp_def]
            | push callee =>
              by_cases hp : stk'.length + 1 < k + 1
              · simp [hp, hlen, hiff_push]
              · simp [hp, movePos_stay]
            | pop ret =>
              by_cases hz : 0 < stk'.length
              · simp only [hz, hlen, Nat.add_sub_cancel, ↓reduceIte]; rfl
              · simp [hz, movePos_stay]
          rw [hMi_st] at hrun
          cases hdl : (Mi i).deltaLeft ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
          | halt =>
            rw [hdl] at hrun hM_st
            exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
          | move qi' dir =>
            rw [hdl] at hrun hM_st; dsimp only at hrun hM_st
            cases dir with
            | left =>
              have hmn : movePos pos' .left = none := by simp [movePos_eq, h0]
              rw [hmn] at hrun
              exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | stay =>
              dsimp only at hM_st
              rw [movePos_stay] at hrun hM_st
              simp only [Option.map_some] at hM_st
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨n, hn⟩ := ihm qi' q_end' stk' hstk pos' out' hr' hcont
              exact ⟨n + 1, by rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; rw [hn]; rfl⟩
            | right =>
              dsimp only at hM_st
              have hlt : pos'.1 + 1 < (markAt w j).length + 2 := by omega
              rw [movePos_right_of_lt hlt] at hrun hM_st
              simp only [Option.map_some] at hM_st
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨n, hn⟩ := ihm qi' q_end' stk' hstk ⟨pos'.1 + 1, hlt⟩ out' hr' hcont
              exact ⟨n + 1, by rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; rw [hn]; rfl⟩
          | push callee =>
            rw [hdl] at hrun hM_st; dsimp only at hrun hM_st
            by_cases hp : stk'.length + 1 < k + 1
            · simp only [hp, ↓reduceIte] at hrun hM_st
              simp only [Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨n, hn⟩ := ihm callee q_end' (pos' :: stk') (by simp [hp]) 0 out' hr' hcont
              exact ⟨n + 1, by
                rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; simpa [castP] using hn⟩
            · simp only [hp, ↓reduceIte] at hrun hM_st
              exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
          | pop ret =>
            rw [hdl] at hrun hM_st; dsimp only at hrun hM_st
            cases stk' with
            | nil =>
              simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hM_st
              exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | cons p_top rest =>
              simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte] at hM_st
              simp only [Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨n, hn⟩ := ihm ret q_end' rest (by simp at hstk; omega) p_top out' hr' hcont
              exact ⟨n + 1, by
                rw [PebbleTransducer.runAux_succ, hM_st]
                dsimp only
                rw [show List.map castP (p_top :: rest) ++ [p0] =
                  castP p_top :: (List.map castP rest ++ [p0]) from rfl]
                dsimp only; rw [hn]; rfl⟩
        · by_cases h1 : pos'.1 ≤ (markAt w j).length
          · have h0c : (castP pos').1 ≠ 0 := h0
            have h1c : (castP pos').1 ≤ w.length := by simpa [castP, markAt_length] using h1
            let jpos : Fin w.length := ⟨pos'.1 - 1, by have := h1c; dsimp [castP] at this; omega⟩
            have hletter : (if coincMask (k + 2) (stk'.map castP ++ [p0]) (castP pos') 0
                then .inr w[jpos] else .inl w[jpos]) =
                (markAt w j)[pos'.1 - 1]'(by omega) := by
              rw [hmask_eq, Fin.cons_zero, markAt_getElem w j]
              have hiff : (p0 = castP pos') ↔ pos'.1 - 1 = j.1 := by
                rw [Fin.ext_iff]; simp only [p0, castP, Fin.val_cast]; omega
              by_cases heq : pos'.1 - 1 = j.1
              · simp [heq, hiff.2 heq, jpos]
              · simp [heq, mt hiff.1 heq, jpos]
            have hMi_st : (Mi i).step (markAt w j) ⟨qi, stk', pos'⟩ =
                match (Mi i).deltaSym ⟨stk'.length, hstk⟩ qi ((markAt w j)[pos'.1 - 1]'(by omega))
                    (coincMask (k + 1) stk' pos') with
                | .halt => none
                | .move qi' dir out => (movePos pos' dir).map fun p' => (⟨qi', stk', p'⟩, out)
                | .push callee =>
                  if stk'.length + 1 < k + 1 then some (⟨callee, pos' :: stk', 0⟩, []) else none
                | .pop ret =>
                  match stk' with
                  | [] => none
                  | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
              rw [PebbleTransducer.step_eq]
              simp only [hstk, ↓reduceDIte, h0, h1]
              cases (Mi i).deltaSym ⟨stk'.length, hstk⟩ qi ((markAt w j)[pos'.1 - 1]'(by omega))
                (coincMask (k + 1) stk' pos') with
              | pop _ => cases stk' <;> rfl
              | _ => rfl
            have hM_st : M.step w ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
                stk'.map castP ++ [p0], castP pos'⟩ =
                match (Mi i).deltaSym ⟨stk'.length, hstk⟩ qi ((markAt w j)[pos'.1 - 1]'(by omega))
                    (coincMask (k + 1) stk' pos') with
                | .halt => some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
                | .move qi' dir out =>
                  (movePos pos' dir).map fun p' =>
                    (⟨.inr (.inl ((q, idx), ⟨i, qi'⟩)), stk'.map castP ++ [p0], castP p'⟩, out)
                | .push callee =>
                  if stk'.length + 1 < k + 1 then
                    some (⟨.inr (.inl ((q, idx), ⟨i, callee⟩)),
                      castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
                  else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
                | .pop ret =>
                  if 0 < stk'.length then
                    match stk'.map castP ++ [p0] with
                    | [] => none
                    | p_top :: rest =>
                      some (⟨.inr (.inl ((q, idx), ⟨i, ret⟩)), rest, p_top⟩, [])
                  else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, []) := by
              rw [PebbleTransducer.step_eq]
              rw [dite_eq_left_of_eq_true (eq_true hdepthM),
                dite_eq_right_of_eq_false (eq_false h0c),
                dite_eq_left_of_eq_true (eq_true h1c)]
              dsimp only [M]
              have hpos_d : 0 < (stk'.map castP ++ [p0]).length := by rw [hlen]; omega
              simp only [dite_eq_left_of_eq_true (eq_true hpos_d), hd'_eq, hmask_succ]
              have hlet' : (if coincMask (k + 2) (stk'.map castP ++ [p0]) (castP pos') 0
                  then Sum.inr w[(⟨(castP pos').1 - 1, by omega⟩ : Fin w.length)]
                  else Sum.inl w[(⟨(castP pos').1 - 1, by omega⟩ : Fin w.length)]) =
                  (markAt w j)[pos'.1 - 1]'(by omega) := hletter
              rw [hlet']
              cases (Mi i).deltaSym ⟨stk'.length, hstk⟩ qi _ _ with
              | halt => simp [movePos_stay]
              | move qi' dir out =>
                dsimp only; rw [hcast_move dir]; cases movePos pos' dir <;> rfl
              | push callee =>
                by_cases hp : stk'.length + 1 < k + 1
                · simp [hp, hlen, hiff_push]
                · simp [hp, movePos_stay]
              | pop ret =>
                by_cases hz : 0 < stk'.length
                · simp only [hz, hlen, Nat.add_sub_cancel, ↓reduceIte]; rfl
                · simp [hz, movePos_stay]
            rw [hMi_st] at hrun
            cases hds : (Mi i).deltaSym ⟨stk'.length, hstk⟩ qi
                ((markAt w j)[pos'.1 - 1]'(by omega)) (coincMask (k + 1) stk' pos') with
            | halt =>
              rw [hds] at hrun hM_st
              exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | move qi' dir out0 =>
              rw [hds] at hrun hM_st; dsimp only at hrun hM_st
              have hms : ∃ p', movePos pos' dir = some p' := by
                cases dir with
                | left =>
                  exact ⟨⟨pos'.1 - 1, by omega⟩, by simp [movePos_eq, Nat.pos_of_ne_zero h0]⟩
                | stay => exact ⟨pos', movePos_stay pos'⟩
                | right => exact ⟨⟨pos'.1 + 1, by omega⟩, movePos_right_of_lt (by omega)⟩
              rcases hms with ⟨p', hp'⟩
              rw [hp'] at hrun hM_st
              simp only [Option.map_some] at hM_st
              simp only [Option.map_some, Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨n, hn⟩ := ihm qi' q_end' stk' hstk p' out' hr' hcont
              refine ⟨n + 1, ?_⟩
              rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; rw [hn]
              simp [List.append_assoc]
            | push callee =>
              rw [hds] at hrun hM_st; dsimp only at hrun hM_st
              by_cases hp : stk'.length + 1 < k + 1
              · simp only [hp, ↓reduceIte] at hrun hM_st
                simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm callee q_end' (pos' :: stk') (by simp [hp]) 0 out' hr' hcont
                exact ⟨n + 1, by
                  rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; simpa [castP] using hn⟩
              · simp only [hp, ↓reduceIte] at hrun hM_st
                exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | pop ret =>
              rw [hds] at hrun hM_st; dsimp only at hrun hM_st
              cases stk' with
              | nil =>
                simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hM_st
                exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
              | cons p_top rest =>
                simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte] at hM_st
                simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm ret q_end' rest (by simp at hstk; omega) p_top out' hr' hcont
                exact ⟨n + 1, by
                  rw [PebbleTransducer.runAux_succ, hM_st]
                  dsimp only
                  rw [show List.map castP (p_top :: rest) ++ [p0] =
                    castP p_top :: (List.map castP rest ++ [p0]) from rfl]
                  dsimp only; rw [hn]; rfl⟩
          · have h0c : (castP pos').1 ≠ 0 := h0
            have h1c : ¬((castP pos').1 ≤ w.length) := by simpa [castP, markAt_length] using h1
            have hpos_last : pos'.1 = (markAt w j).length + 1 := by have := pos'.2; omega
            have hMi_st : (Mi i).step (markAt w j) ⟨qi, stk', pos'⟩ =
                match (Mi i).deltaRight ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
                | .halt => none
                | .move qi' dir => (movePos pos' dir).map fun p' => (⟨qi', stk', p'⟩, [])
                | .push callee =>
                  if stk'.length + 1 < k + 1 then some (⟨callee, pos' :: stk', 0⟩, []) else none
                | .pop ret =>
                  match stk' with
                  | [] => none
                  | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
              rw [PebbleTransducer.step_eq]
              simp only [hstk, ↓reduceDIte, h0, h1]
              cases (Mi i).deltaRight ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
              | pop _ => cases stk' <;> rfl
              | _ => rfl
            have hM_st : M.step w ⟨.inr (.inl ((q, idx), ⟨i, qi⟩)),
                stk'.map castP ++ [p0], castP pos'⟩ =
                match (Mi i).deltaRight ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
                | .halt => some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
                | .move _ .right =>
                  some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
                | .move qi' dir =>
                  (movePos pos' dir).map fun p' =>
                    (⟨.inr (.inl ((q, idx), ⟨i, qi'⟩)), stk'.map castP ++ [p0], castP p'⟩, [])
                | .push callee =>
                  if stk'.length + 1 < k + 1 then
                    some (⟨.inr (.inl ((q, idx), ⟨i, callee⟩)),
                      castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
                  else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, [])
                | .pop ret =>
                  if 0 < stk'.length then
                    match stk'.map castP ++ [p0] with
                    | [] => none
                    | p_top :: rest =>
                      some (⟨.inr (.inl ((q, idx), ⟨i, ret⟩)), rest, p_top⟩, [])
                  else some (⟨.inr (.inr (q, idx)), stk'.map castP ++ [p0], castP pos'⟩, []) := by
              rw [PebbleTransducer.step_eq]
              rw [dite_eq_left_of_eq_true (eq_true hdepthM),
                dite_eq_right_of_eq_false (eq_false h0c),
                dite_eq_right_of_eq_false (eq_false h1c)]
              dsimp only [M]
              have hpos_d : 0 < (stk'.map castP ++ [p0]).length := by rw [hlen]; omega
              simp only [dite_eq_left_of_eq_true (eq_true hpos_d), hd'_eq, hmask_succ]
              cases (Mi i).deltaRight ⟨stk'.length, hstk⟩ qi _ with
              | halt => simp [movePos_stay]
              | move qi' dir =>
                cases dir <;> simp [movePos_stay, hcast_move, Option.map_map, Function.comp_def]
              | push callee =>
                by_cases hp : stk'.length + 1 < k + 1
                · simp [hp, hlen, hiff_push]
                · simp [hp, movePos_stay]
              | pop ret =>
                by_cases hz : 0 < stk'.length
                · simp only [hz, hlen, Nat.add_sub_cancel, ↓reduceIte]; rfl
                · simp [hz, movePos_stay]
            rw [hMi_st] at hrun
            cases hdr : (Mi i).deltaRight ⟨stk'.length, hstk⟩ qi (coincMask (k + 1) stk' pos') with
            | halt =>
              rw [hdr] at hrun hM_st
              exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | move qi' dir =>
              rw [hdr] at hrun hM_st; dsimp only at hrun hM_st
              cases dir with
              | right =>
                have hmn : movePos pos' .right = none := by
                  rw [movePos_eq]
                  simp only [show ¬(pos'.1 + 1 < (markAt w j).length + 2) by omega, ↓reduceDIte]
                rw [hmn] at hrun
                exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
              | stay =>
                dsimp only at hM_st
                rw [movePos_stay] at hrun hM_st
                simp only [Option.map_some] at hM_st
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm qi' q_end' stk' hstk pos' out' hr' hcont
                exact ⟨n + 1, by rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; rw [hn]; rfl⟩
              | left =>
                dsimp only at hM_st
                have hml : movePos pos' .left = some ⟨pos'.1 - 1, by omega⟩ := by
                  simp [movePos_eq, Nat.pos_of_ne_zero h0]
                rw [hml] at hrun hM_st
                simp only [Option.map_some] at hM_st
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm qi' q_end' stk' hstk ⟨pos'.1 - 1, by omega⟩ out' hr' hcont
                exact ⟨n + 1, by rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; rw [hn]; rfl⟩
            | push callee =>
              rw [hdr] at hrun hM_st; dsimp only at hrun hM_st
              by_cases hp : stk'.length + 1 < k + 1
              · simp only [hp, ↓reduceIte] at hrun hM_st
                simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm callee q_end' (pos' :: stk') (by simp [hp]) 0 out' hr' hcont
                exact ⟨n + 1, by
                  rw [PebbleTransducer.runAux_succ, hM_st]; dsimp only; simpa [castP] using hn⟩
              · simp only [hp, ↓reduceIte] at hrun hM_st
                exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
            | pop ret =>
              rw [hdr] at hrun hM_st; dsimp only at hrun hM_st
              cases stk' with
              | nil =>
                simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hM_st
                exact finish_halt hM_st (Prod.mk.inj (Option.some.inj hrun)).2.symm
              | cons p_top rest =>
                simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte] at hM_st
                simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_end', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨n, hn⟩ := ihm ret q_end' rest (by simp at hstk; omega) p_top out' hr' hcont
                exact ⟨n + 1, by
                  rw [PebbleTransducer.runAux_succ, hM_st]
                  dsimp only
                  rw [show List.map castP (p_top :: rest) ++ [p0] =
                    castP p_top :: (List.map castP rest ++ [p0]) from rfl]
                  dsimp only; rw [hn]; rfl⟩
    have houter_sim : ∀ (w : List Γ) (nTg : ℕ) (q : Qg) (p : Fin (w.length + 2))
        (res : List (I × Fin w.length)),
        Tg.runAux w nTg (q, p) = some res →
        ∃ nM q_f, M.runAux w nM ⟨.inl (q, 0), [], p⟩ =
          some (q_f, res.flatMap fun x => g x.1 (markAt w x.2)) := by
      intro w nTg
      induction nTg with
      | zero => intro _ _ _ h; simp [TwoWayDFT.runAux_zero] at h
      | succ nTg ihTg =>
        intro q p res h
        rw [TwoWayDFT.runAux_succ] at h
        by_cases hp0 : p.1 = 0
        · have h0 : p = 0 := Fin.ext hp0; subst h0
          rw [Tg.stepCfg_left] at h
          have hMs : M.step w ⟨.inl (q, 0), [], 0⟩ =
              match Tg.deltaLeft q with
              | .halt => none
              | .step q' dir =>
                (movePos (0 : Fin (w.length + 2)) dir).map fun p' => (⟨.inl (q', 0), [], p'⟩, []) :=
            by rw [PebbleTransducer.step_eq]; simp [M]; cases Tg.deltaLeft q <;> rfl
          cases hdl : Tg.deltaLeft q with
          | halt =>
            rw [hdl] at h hMs; cases h
            exact ⟨1, .inl (q, 0), by simp [PebbleTransducer.runAux_succ, hMs]⟩
          | step q' dir =>
            rw [hdl] at h hMs; dsimp only at h hMs
            cases hm : movePos (0 : Fin (w.length + 2)) dir with
            | none =>
              rw [hm] at h hMs; cases h
              exact ⟨1, .inl (q, 0), by simp [PebbleTransducer.runAux_succ, hMs]⟩
            | some p' =>
              rw [hm] at h hMs
              simp only [Option.map_some] at hMs
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨nM, q_f, hM⟩ := ihTg q' p' res' hres'
              exact ⟨nM + 1, q_f,
                by rw [PebbleTransducer.runAux_succ, hMs]; dsimp only; rw [hM]; rfl⟩
        · by_cases hp1 : p.1 ≤ w.length
          · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
            have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [hpeq] at h ⊢
            rw [Tg.stepCfg_sym] at h
            cases hds : Tg.deltaSym q w[j] with
            | halt =>
              rw [hds] at h; cases h
              have hMs : M.step w ⟨.inl (q, 0), [], ⟨j.1 + 1, by omega⟩⟩ = none := by
                rw [PebbleTransducer.step_eq]
                have hle : j.1 + 1 ≤ w.length := by omega
                simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_one_ne_zero, hle,
                  Nat.add_sub_cancel]
                dsimp only [M]; rw [hds]
              exact ⟨1, .inl (q, 0), by simp [PebbleTransducer.runAux_succ, hMs]⟩
            | step q' dir out =>
              rw [hds] at h; dsimp only at h
              have hms : ∃ p', movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir = some p' :=
                by
                  cases dir with
                  | left => exact ⟨⟨j.1, by omega⟩, by simp [movePos_eq]⟩
                  | stay => exact ⟨⟨j.1 + 1, by omega⟩, movePos_stay _⟩
                  | right => exact ⟨⟨j.1 + 2, by omega⟩, movePos_right_of_lt (by omega)⟩
              rcases hms with ⟨p', hp'⟩
              rw [hp'] at h
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨nM_rest, q_f, hM_rest⟩ := ihTg q' p' res' hres'
              have hout_le : out.length ≤ maxLen := hle_maxLen q w[j] q' dir out hds
              have hloop : ∀ (t : ℕ) (ht : t ≤ out.length),
                  ∃ nM, M.runAux w nM
                    ⟨.inl (q, ⟨out.length - t, by omega⟩), [], ⟨j.1 + 1, by omega⟩⟩ =
                    some (q_f,
                      ((out.drop (out.length - t)).flatMap fun i => g i (markAt w j)) ++
                        (res'.flatMap fun x => g x.1 (markAt w x.2))) := by
                intro t
                induction t with
                | zero =>
                  intro _
                  simp only [Nat.sub_zero, List.drop_length, List.flatMap_nil, List.nil_append]
                  have hMs : M.step w ⟨.inl (q, ⟨out.length, by omega⟩), [],
                      ⟨j.1 + 1, by omega⟩⟩ = some (⟨.inl (q', 0), [], p'⟩, []) := by
                    rw [PebbleTransducer.step_eq]
                    have hle : j.1 + 1 ≤ w.length := by omega
                    simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_one_ne_zero,
                      hle, Nat.add_sub_cancel]
                    dsimp only [M]; rw [hds]; dsimp only
                    simp only [Nat.lt_irrefl, ↓reduceDIte, hp', Option.map_some]
                  exact ⟨nM_rest + 1, by
                    rw [PebbleTransducer.runAux_succ, hMs]; dsimp only; rw [hM_rest]; rfl⟩
                | succ t iht =>
                  intro ht
                  obtain ⟨n_next, hn_next⟩ := iht (Nat.le_of_succ_le ht)
                  let idx : Idx := ⟨out.length - (t + 1), by omega⟩
                  have hlt : idx.1 < out.length := by simp [idx]; omega
                  have hnext_eq : nextIdx idx = ⟨out.length - t, by omega⟩ := by
                    have hleM : idx.1 + 1 ≤ maxLen := by omega
                    simp only [nextIdx, hleM, ↓reduceDIte]
                    exact Fin.ext (by simp [idx]; omega)
                  let i : I := out[idx.1]
                  have hMi_halts := hMitot i (markAt w j)
                  rcases hMi_halts with ⟨m_i, hm_i⟩
                  rcases Option.isSome_iff_exists.1 hm_i with ⟨⟨q_end, out_i⟩, hrun_i⟩
                  have hout_i_eq : out_i = g i (markAt w j) := by
                    rw [← hMieq i (markAt w j), (Mi i).eval_eq_of_runAux (markAt w j) hrun_i]
                  have hcont : M.runAux w n_next
                      ⟨.inl (q, nextIdx idx), [], ⟨j.1 + 1, by omega⟩⟩ =
                      some (q_f,
                        ((out.drop (out.length - t)).flatMap fun x => g x (markAt w j)) ++
                          (res'.flatMap fun x => g x.1 (markAt w x.2))) := by
                    rwa [hnext_eq]
                  obtain ⟨n_ch, hn_ch⟩ := hchild_sim w j q idx i m_i (Mi i).start q_end []
                    (by simp) 0 out_i hrun_i hcont
                  have hMs : M.step w ⟨.inl (q, idx), [], ⟨j.1 + 1, by omega⟩⟩ =
                      some (⟨.inr (.inl ((q, idx), ⟨i, (Mi i).start⟩)),
                        [⟨j.1 + 1, by omega⟩], 0⟩, []) := by
                    rw [PebbleTransducer.step_eq]
                    have hle : j.1 + 1 ≤ w.length := by omega
                    simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_one_ne_zero,
                      hle, Nat.add_sub_cancel]
                    dsimp only [M]; rw [hds]; dsimp only
                    simp only [hlt, ↓reduceDIte, zero_add, Nat.one_lt_succ_succ, ↓reduceIte, i]
                  refine ⟨n_ch + 1, ?_⟩
                  rw [PebbleTransducer.runAux_succ, hMs]; dsimp only
                  have hn_ch' : M.runAux w n_ch
                      ⟨.inr (.inl ((q, idx), ⟨i, (Mi i).start⟩)),
                        [⟨j.1 + 1, by omega⟩], 0⟩ =
                      some (q_f, out_i ++
                        ((out.drop (out.length - t)).flatMap fun x => g x (markAt w j)) ++
                          (res'.flatMap fun x => g x.1 (markAt w x.2))) := by
                    simpa [List.append_assoc] using hn_ch
                  rw [hn_ch']
                  simp only [Option.map_some, List.nil_append, Option.some.injEq, Prod.mk.injEq,
                    true_and]
                  have hdrop : out.drop idx.1 = i :: out.drop (out.length - t) := by
                    have hidx1 : idx.1 + 1 = out.length - t := by simp [idx]; omega
                    rw [List.drop_eq_getElem_cons hlt, hidx1]
                  rw [hdrop, List.flatMap_cons, hout_i_eq]
              obtain ⟨nM, hnM⟩ := hloop out.length (le_refl _)
              refine ⟨nM, q_f, ?_⟩
              have h0eq : (⟨out.length - out.length, by omega⟩ : Idx) = 0 :=
                Fin.ext (Nat.sub_self _)
              rw [h0eq] at hnM
              simpa [List.flatMap_append, List.flatMap_map, Function.comp_def] using hnM
          · have hlast : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hlast
            rw [Tg.stepCfg_right] at h
            have hMs : M.step w ⟨.inl (q, 0), [], Fin.last (w.length + 1)⟩ =
                match Tg.deltaRight q with
                | .halt => none
                | .step q' dir =>
                  (movePos (Fin.last (w.length + 1)) dir).map fun p' =>
                    (⟨.inl (q', 0), [], p'⟩, []) := by
              rw [PebbleTransducer.step_eq]; simp [M]; cases Tg.deltaRight q <;> rfl
            cases hdr : Tg.deltaRight q with
            | halt =>
              rw [hdr] at h hMs; cases h
              exact ⟨1, .inl (q, 0), by simp [PebbleTransducer.runAux_succ, hMs]⟩
            | step q' dir =>
              rw [hdr] at h hMs; dsimp only at h hMs
              cases hm : movePos (Fin.last (w.length + 1)) dir with
              | none =>
                rw [hm] at h hMs; cases h
                exact ⟨1, .inl (q, 0), by simp [PebbleTransducer.runAux_succ, hMs]⟩
              | some p' =>
                rw [hm] at h hMs
                simp only [Option.map_some] at hMs
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨nM, q_f, hM⟩ := ihTg q' p' res' hres'
                exact ⟨nM + 1, q_f,
                  by rw [PebbleTransducer.runAux_succ, hMs]; dsimp only; rw [hM]; rfl⟩
    refine ⟨Qall, inferInstance, M, fun w => ?_, fun w => ?_⟩
    · rcases Option.isSome_iff_exists.1 (Tg.runAux_card_isSome w (hTgtot w)) with ⟨res, hres⟩
      obtain ⟨nM, q_f, hM⟩ := houter_sim w _ Tg.start 0 res hres
      exact ⟨nM, by change (M.runAux w nM ⟨.inl (Tg.start, 0), [], 0⟩).isSome = true; rw [hM]; rfl⟩
    · rcases Option.isSome_iff_exists.1 (Tg.runAux_card_isSome w (hTgtot w)) with ⟨res, hres⟩
      obtain ⟨nM, q_f, hM⟩ := houter_sim w _ Tg.start 0 res hres
      rw [M.eval_eq_of_runAux w hM, pebble_eq_flatMap, ← hTg w, Tg.evalOrigin_eq_of_runAux w hres]

/-! ## Main equivalence (Proposition of Section 3.2) -/

/-- **Proposition (Section 3.2)**: For every `k ≥ 1`, `Pebble k` is exactly the class of
string-to-string functions computed by total stack-based `k`-pebble transducers. -/
theorem mem_pebble_iff_pebbleTransducer {Γ Δ : Type*} [Finite Γ] {k : ℕ} (hk : 1 ≤ k)
    (f : List Γ → List Δ) :
    f ∈ Pebble k ↔ IsPebbleTransducerFun k hk f := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  constructor
  · exact pebble_to_pebbleTransducer m
  · rintro ⟨Q, _, M, htot, hM⟩
    obtain ⟨g, hg_mem, hg_eq⟩ := (pebbleTransducer_to_pebble_and_haltsIn m M).2 M.start
    have hfg : f = g := by
      funext w
      rcases htot w with ⟨n, hn⟩
      rcases Option.isSome_iff_exists.1 hn with ⟨⟨q_f, out⟩, hrun⟩
      rw [← hM w, M.eval_eq_of_runAux w hrun, hg_eq w n q_f out hrun]
    rwa [hfg]

end Papers.arxiv_2301_09234
