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

public import Papers.arxiv_2301_09234.Innsq
import Mathlib.Data.Fintype.Prod

/-!
# Regularity Helpers for the Inner-Squaring Refutation

This module proves regularity of the input shape `(a*b#)*#*`, the origin-projection domain,
the `#`-free prefix/suffix extractors, the `b`-trimming function `trimB`, and finite unions
of regular images, supporting Claim `clm:reg-image-right-shape`.
-/

public section

namespace Papers.arxiv_2301_09234

private theorem twoWayDFT_runAux_step {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ)
    {c : Q × Fin (w.length + 2)} {q' : Q} {p' : Fin (w.length + 2)}
    {out res : List (Δ × Fin w.length)}
    (hst : T.stepCfg w c = some (q', p', out))
    (hr : T.runAux w k (q', p') = some res) :
    T.runAux w (k + 1) c = some (out ++ res) := by
  rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hr]; rfl

/-! ## Regularity helpers for Claim `clm:reg-image-right-shape` -/

/-- The regular subset `(a*b#)*#*` of `{a, b, #}*` used in Section 3.3. -/
@[expose] def innsqInputShape : Language InnsqAlpha :=
  { w | ∃ (blocks : List ℕ) (k : ℕ),
      w = (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
        List.replicate k .hash }

private theorem isRegular_inter {Γ : Type*} {L₁ L₂ : Language Γ}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    (show Language Γ from { w | w ∈ L₁ ∧ w ∈ L₂ }).IsRegular := by
  classical
  obtain ⟨Q₁, _, D₁, acc₁, hD₁⟩ := isRegular_iff_simpleDFA.1 h₁
  obtain ⟨Q₂, _, D₂, acc₂, hD₂⟩ := isRegular_iff_simpleDFA.1 h₂
  let D : SimpleDFA (Q₁ × Q₂) Γ :=
    { start := (D₁.start, D₂.start)
      step := fun s c => (D₁.step s.1 c, D₂.step s.2 c) }
  have hrun : ∀ w, D.run w = (D₁.run w, D₂.run w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      simp only [SimpleDFA.run_append_singleton, ih]; rfl
  rw [isRegular_iff_simpleDFA]
  refine ⟨Q₁ × Q₂, inferInstance, D, fun s => acc₁ s.1 && acc₂ s.2, fun w => ?_⟩
  change w ∈ L₁ ∧ w ∈ L₂ ↔ (acc₁ (D.run w).1 && acc₂ (D.run w).2) = true
  rw [hrun, Bool.and_eq_true, hD₁, hD₂]

/-- `innsqInputShape` (`(a*b#)*#*`) is a regular language. -/
theorem isRegular_innsqInputShape : innsqInputShape.IsRegular := by
  -- 5-state DFA: 0=ready(acc), 1=inA, 2=afterB, 3=hashTail(acc), 4=dead
  let D : SimpleDFA (Fin 5) InnsqAlpha :=
    { start := 0
      step := fun q c =>
        match q, c with
        | ⟨0, _⟩, .a => 1
        | ⟨0, _⟩, .b => 2
        | ⟨0, _⟩, .hash => 3
        | ⟨1, _⟩, .a => 1
        | ⟨1, _⟩, .b => 2
        | ⟨1, _⟩, .hash => 4
        | ⟨2, _⟩, .hash => 0
        | ⟨2, _⟩, _ => 4
        | ⟨3, _⟩, .hash => 3
        | ⟨3, _⟩, _ => 4
        | ⟨4, _⟩, _ => 4 }
  let acc : Fin 5 → Bool
    | ⟨0, _⟩ => true
    | ⟨3, _⟩ => true
    | _ => false
  have hrun_inv : ∀ w : List InnsqAlpha,
      (D.run w = 0 ↔ ∃ blocks : List ℕ,
        w = (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten) ∧
      (D.run w = 1 ↔ ∃ (blocks : List ℕ) (m : ℕ),
        w = (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
          List.replicate (m + 1) .a) ∧
      (D.run w = 2 ↔ ∃ (blocks : List ℕ) (m : ℕ),
        w = (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
          List.replicate m .a ++ [.b]) ∧
      (D.run w = 3 ↔ ∃ (blocks : List ℕ) (k : ℕ),
        w = (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
          List.replicate (k + 1) .hash) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩,
        ⟨(fun h => by cases h), fun ⟨_, _, h⟩ => by simp [List.replicate_succ] at h⟩,
        ⟨(fun h => by cases h), fun ⟨_, _, h⟩ => by simp at h⟩,
        ⟨(fun h => by cases h), fun ⟨_, _, h⟩ => by simp [List.replicate_succ] at h⟩⟩
    | append_singleton u c ih =>
      rcases ih with ⟨ih0, ih1, ih2, ih3⟩
      rw [SimpleDFA.run_append_singleton]
      have huniq_last : ∀ (blocks : List ℕ) (x : InnsqAlpha),
          (blocks.map fun m => List.replicate m .a ++ [.b, .hash]).flatten = u ++ [x] →
          x = .hash ∧ ∃ (blocks' : List ℕ) (m : ℕ),
            u = (blocks'.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
              List.replicate m .a ++ [.b] := by
        intro blocks x heq
        cases blocks using List.reverseRecOn with
        | nil => simp at heq
        | append_singleton bs m =>
          simp only [List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton] at heq
          have heq' : ((bs.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
              List.replicate m .a ++ [.b]) ++ [.hash] = u ++ [x] := by
            simpa [List.append_assoc] using heq
          rcases List.append_inj' heq' rfl with ⟨hu, hx⟩
          exact ⟨(List.cons.inj hx).1.symm, bs, m, hu.symm⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · intro h
          have hq2 : D.run u = 2 ∧ c = .hash := by
            generalize D.run u = q at h; fin_cases q <;> cases c <;> simp [D] at h ⊢
          rcases hq2 with ⟨h2, rfl⟩
          obtain ⟨bs, m, rfl⟩ := ih2.1 h2
          exact ⟨bs ++ [m], by simp [List.append_assoc]⟩
        · rintro ⟨bs, heq⟩
          obtain ⟨rfl, bs', m, hu⟩ := huniq_last bs c heq.symm
          have h2 : D.run u = 2 := ih2.2 ⟨bs', m, hu⟩
          rw [h2]
      · constructor
        · intro h
          have hq : (D.run u = 0 ∨ D.run u = 1) ∧ c = .a := by
            generalize D.run u = q at h; fin_cases q <;> cases c <;> simp [D] at h ⊢
          rcases hq with ⟨h0 | h1, rfl⟩
          · obtain ⟨bs, rfl⟩ := ih0.1 h0
            exact ⟨bs, 0, by simp⟩
          · obtain ⟨bs, m, rfl⟩ := ih1.1 h1
            exact ⟨bs, m + 1, by rw [List.append_assoc, ← List.replicate_succ']⟩
        · rintro ⟨bs, m, heq⟩
          rw [List.replicate_succ', ← List.append_assoc] at heq
          rcases List.append_inj' heq rfl with ⟨hu, hc⟩
          have hc' : c = .a := (List.cons.inj hc).1
          subst hc'
          cases m with
          | zero =>
            have h0 : D.run u = 0 := ih0.2 ⟨bs, by simpa using hu⟩
            rw [h0]
          | succ m =>
            have h1 : D.run u = 1 := ih1.2 ⟨bs, m, hu⟩
            rw [h1]
      · constructor
        · intro h
          have hq : (D.run u = 0 ∨ D.run u = 1) ∧ c = .b := by
            generalize D.run u = q at h; fin_cases q <;> cases c <;> simp [D] at h ⊢
          rcases hq with ⟨h0 | h1, rfl⟩
          · obtain ⟨bs, rfl⟩ := ih0.1 h0
            exact ⟨bs, 0, by simp⟩
          · obtain ⟨bs, m, rfl⟩ := ih1.1 h1
            exact ⟨bs, m + 1, rfl⟩
        · rintro ⟨bs, m, heq⟩
          rcases List.append_inj' heq rfl with ⟨hu, hc⟩
          have hc' : c = .b := (List.cons.inj hc).1
          subst hc'
          cases m with
          | zero =>
            have h0 : D.run u = 0 := ih0.2 ⟨bs, by simpa using hu⟩
            rw [h0]
          | succ m =>
            have h1 : D.run u = 1 := ih1.2 ⟨bs, m, hu⟩
            rw [h1]
      · constructor
        · intro h
          have hq : (D.run u = 0 ∨ D.run u = 3) ∧ c = .hash := by
            generalize D.run u = q at h; fin_cases q <;> cases c <;> simp [D] at h ⊢
          rcases hq with ⟨h0 | h3, rfl⟩
          · obtain ⟨bs, rfl⟩ := ih0.1 h0
            exact ⟨bs, 0, by simp⟩
          · obtain ⟨bs, k, rfl⟩ := ih3.1 h3
            exact ⟨bs, k + 1, by rw [List.append_assoc, ← List.replicate_succ']⟩
        · rintro ⟨bs, k, heq⟩
          rw [List.replicate_succ', ← List.append_assoc] at heq
          rcases List.append_inj' heq rfl with ⟨hu, hc⟩
          have hc' : c = .hash := (List.cons.inj hc).1
          subst hc'
          cases k with
          | zero =>
            have h0 : D.run u = 0 := ih0.2 ⟨bs, by simpa using hu⟩
            rw [h0]
          | succ k =>
            have h3 : D.run u = 3 := ih3.2 ⟨bs, k, hu⟩
            rw [h3]
  rw [isRegular_iff_simpleDFA]
  refine ⟨Fin 5, inferInstance, D, acc, fun w => ?_⟩
  have hacc : acc (D.run w) = true ↔ D.run w = 0 ∨ D.run w = 3 := by
    generalize D.run w = q; fin_cases q <;> decide
  rw [hacc, (hrun_inv w).1, (hrun_inv w).2.2.2]
  change (∃ (bs : List ℕ) (k : ℕ),
    w = (bs.map fun m => List.replicate m .a ++ [.b, .hash]).flatten ++
      List.replicate k .hash) ↔ _
  constructor
  · rintro ⟨bs, k, rfl⟩
    cases k with
    | zero => exact Or.inl ⟨bs, by simp⟩
    | succ k => exact Or.inr ⟨bs, k, rfl⟩
  · rintro (⟨bs, rfl⟩ | ⟨bs, k, rfl⟩)
    · exact ⟨bs, 0, by simp⟩
    · exact ⟨bs, k + 1, rfl⟩

private theorem isRegular_singleMarked {Γ : Type*} :
    (show Language (Marked Γ) from
      { u | ∃ (w : List Γ) (j : Fin w.length), u = markAt w j }).IsRegular := by
  let D : SimpleDFA (Fin 3) (Marked Γ) :=
    { start := 0
      step := fun q c =>
        match q, c with
        | ⟨0, _⟩, .inl _ => 0
        | ⟨0, _⟩, .inr _ => 1
        | ⟨1, _⟩, .inl _ => 1
        | ⟨1, _⟩, .inr _ => 2
        | ⟨2, _⟩, _ => 2 }
  have hrun : ∀ u : List (Marked Γ),
      D.run u = if (u.filter Sum.isRight).length = 0 then 0
        else if (u.filter Sum.isRight).length = 1 then 1 else 2 := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, ih, List.filter_append]
      rcases c with (x | x)
      · simp only [List.filter_cons_of_neg (by simp : ¬(Sum.isRight (Sum.inl x : Marked Γ) = true)),
          List.filter_nil, List.append_nil]
        generalize (u.filter Sum.isRight).length = n
        rcases n with _ | _ | n <;> rfl
      · simp only [List.filter_cons_of_pos (by rfl : Sum.isRight (Sum.inr x : Marked Γ) = true),
          List.filter_nil, List.length_append, List.length_singleton]
        generalize (u.filter Sum.isRight).length = n
        rcases n with _ | _ | n <;> rfl
  rw [isRegular_iff_simpleDFA]
  refine ⟨Fin 3, inferInstance, D, fun q => decide (q = 1), fun u => ?_⟩
  change (∃ (w : List Γ) (j : Fin w.length), u = markAt w j) ↔ decide (D.run u = 1) = true
  rw [decide_eq_true_eq, hrun u]
  have hiff : (if (u.filter Sum.isRight).length = 0 then (0 : Fin 3)
      else if (u.filter Sum.isRight).length = 1 then 1 else 2) = 1 ↔
      (u.filter Sum.isRight).length = 1 := by
    split_ifs with h0 h1
    · exact ⟨(fun h => by cases h), fun h => by omega⟩
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨(fun h => by cases h), fun h => absurd h h1⟩
  rw [hiff]
  constructor
  · rintro ⟨w, j, rfl⟩
    rw [markAt_eq_append w j]
    simp only [List.filter_append, List.filter_map, Function.comp_def, Sum.isRight_inl,
      List.filter_cons, Sum.isRight_inr, List.filter_nil]
    have hnil : ∀ l : List Γ, (List.filter (fun _ : Γ => false) l) = [] := fun l => by
      induction l <;> simp [*]
    simp [hnil]
  · intro h1
    have hmem : ∃ x ∈ u, Sum.isRight x = true := by
      have hpos : 0 < (u.filter Sum.isRight).length := by omega
      rcases List.exists_mem_of_length_pos hpos with ⟨x, hx⟩
      exact ⟨x, (List.mem_filter.1 hx).1, (List.mem_filter.1 hx).2⟩
    rcases hmem with ⟨x, hx_mem, hx_r⟩
    obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx_mem
    refine ⟨unmark u, ⟨j, by simp [unmark_eq_map, hj]⟩, ?_⟩
    refine List.ext_getElem (by simp [markAt_length, unmark_eq_map]) fun k hk1 hk2 => ?_
    rw [markAt_getElem (unmark u) ⟨j, by simp [unmark_eq_map, hj]⟩ hk2]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, unmark_eq_map, List.getElem_map]
      cases h : u[k] with
      | inl a => rw [h] at hxj; rw [← hxj] at hx_r; simp at hx_r
      | inr a => rfl
    · simp only [hkj, ↓reduceIte, unmark_eq_map, List.getElem_map]
      cases h : u[k] with
      | inl a => rfl
      | inr a =>
        exfalso
        have hlt_or : k < j ∨ j < k := lt_or_gt_of_ne hkj
        have hlen_ge : 2 ≤ (u.filter Sum.isRight).length := by
          have hsub : [u[k], u[j]].Sublist u ∨ [u[j], u[k]].Sublist u := by
            rcases hlt_or with hlt | hgt
            · left
              have hs1 := List.take_append_drop (k + 1) u
              have hmemL : u[k] ∈ u.take (k + 1) := by
                rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩
              have hmemR : u[j] ∈ u.drop (k + 1) := by
                rw [List.mem_iff_getElem]
                exact ⟨j - (k + 1), by simp; omega, by simp; congr 1; omega⟩
              have hsub' := (List.singleton_sublist.2 hmemL).append (List.singleton_sublist.2 hmemR)
              rwa [hs1] at hsub'
            · right
              have hs1 := List.take_append_drop (j + 1) u
              have hmemL : u[j] ∈ u.take (j + 1) := by
                rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
              have hmemR : u[k] ∈ u.drop (j + 1) := by
                rw [List.mem_iff_getElem]
                exact ⟨k - (j + 1), by simp; omega, by simp; congr 1; omega⟩
              have hsub' := (List.singleton_sublist.2 hmemL).append (List.singleton_sublist.2 hmemR)
              rwa [hs1] at hsub'
          have hkr : Sum.isRight u[k] = true := by rw [h]; rfl
          have hjr : Sum.isRight u[j] = true := by rw [hxj]; exact hx_r
          rcases hsub with hs | hs
          · have hf := hs.filter Sum.isRight
            simpa [hkr, hjr] using hf.length_le
          · have hf := hs.filter Sum.isRight
            simpa [hkr, hjr] using hf.length_le
        omega

/-- For a total 2DFT `T` and output symbol `i`, the language of single-marked inputs
`markAt w j` with `w ∈ innsqInputShape` and `(i, j) ∈ T.evalOrigin w` is regular. -/
theorem isRegular_originDomain {Q : Type} {I : Type*} [Fintype Q]
    (T : TwoWayDFT Q InnsqAlpha I) (htot : T.IsTotal) (i : I) :
    (show Language (Marked InnsqAlpha) from
      { u | ∃ (w : List InnsqAlpha) (j : Fin w.length),
          u = markAt w j ∧ w ∈ innsqInputShape ∧ (i, j) ∈ T.evalOrigin w }).IsRegular := by
  classical
  let V : TwoWayDFT Q (Marked InnsqAlpha) Bool :=
    { start := T.start
      deltaLeft := T.deltaLeft
      deltaSym := fun q c =>
        match c with
        | .inl x =>
          match T.deltaSym q x with
          | .halt => .halt
          | .step q' m _ => .step q' m []
        | .inr x =>
          match T.deltaSym q x with
          | .halt => .halt
          | .step q' m out => .step q' m (if i ∈ out then [true] else [])
      deltaRight := T.deltaRight }
  have hunm_len : ∀ u : List (Marked InnsqAlpha), (unmark u).length = u.length := fun u => by
    simp [unmark_eq_map]
  have hcast_move : ∀ (u : List (Marked InnsqAlpha)) (p : Fin (u.length + 2)) (m : Move),
      movePos (p.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)) m =
        (movePos p m).map (Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)) := by
    intro u p m
    cases m with
    | left =>
      by_cases hp : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp; subst h0
        have h0' : Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)
            (0 : Fin (u.length + 2)) = 0 := Fin.ext rfl
        rw [h0', movePos_left_zero, movePos_left_zero]; rfl
      · rw [movePos_left_of_pos (by omega : 0 < p.1),
          movePos_left_of_pos (show 0 < (p.cast (by rw [hunm_len] :
            u.length + 2 = (unmark u).length + 2)).1 by simp only [Fin.val_cast]; omega)]
        rfl
    | stay => rw [movePos_stay, movePos_stay]; rfl
    | right =>
      by_cases hp : p.1 + 1 < u.length + 2
      · rw [movePos_right_of_lt hp,
          movePos_right_of_lt (by simp only [Fin.val_cast, hunm_len]; omega)]
        rfl
      · have hlast : p = Fin.last (u.length + 1) := Fin.ext (by simp; omega)
        subst hlast
        have hlast' : Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)
            (Fin.last (u.length + 1)) = Fin.last ((unmark u).length + 1) :=
          Fin.ext (by simp [hunm_len])
        rw [hlast', movePos_right_last, movePos_right_last]; rfl
  have hstep_sim : ∀ (u : List (Marked InnsqAlpha)) (q : Q) (p : Fin (u.length + 2)),
      (T.stepCfg (unmark u) (q, p.cast (by rw [hunm_len])) = none → V.stepCfg u (q, p) = none) ∧
      (∀ q' p' out,
        T.stepCfg (unmark u) (q, p.cast (by rw [hunm_len])) =
          some (q', p'.cast (by rw [hunm_len]), out) →
        ∃ outV, V.stepCfg u (q, p) = some (q', p', outV) ∧
          (outV ≠ [] ↔ ∃ (idx : Fin u.length), u[idx].isRight = true ∧
            (i, idx.cast (by rw [hunm_len])) ∈ out)) := by
    intro u q p
    by_cases hp0 : p.1 = 0
    · have h0 : p = 0 := Fin.ext hp0; subst h0
      have h0' : Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)
          (0 : Fin (u.length + 2)) = 0 := Fin.ext rfl
      rw [h0', T.stepCfg_left, V.stepCfg_left]; dsimp only [V]
      cases hdl : T.deltaLeft q with
      | halt => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
      | step q₁ m =>
        dsimp only
        have hm := hcast_move u 0 m; rw [h0'] at hm; rw [hm]
        cases hm0 : movePos (0 : Fin (u.length + 2)) m with
        | none => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
        | some p₁ =>
          refine ⟨(fun h => by cases h), fun q' p' out h => ?_⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, hp_eq, rfl⟩
          have hp1 : p₁ = p' := Fin.ext (by
            have := congrArg Fin.val hp_eq; simpa using this)
          subst hp1
          exact ⟨[], rfl, by simp⟩
    · by_cases hp1 : p.1 ≤ u.length
      · let idx : Fin u.length := ⟨p.1 - 1, by omega⟩
        have hpeq : p = ⟨idx.1 + 1, by omega⟩ := Fin.ext (by simp [idx]; omega)
        rw [hpeq]
        let idx' : Fin (unmark u).length := idx.cast (by rw [hunm_len])
        have hcp : Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)
            ⟨idx.1 + 1, by omega⟩ = ⟨idx'.1 + 1, by omega⟩ := Fin.ext rfl
        rw [hcp, T.stepCfg_sym, V.stepCfg_sym]
        have hget : (unmark u)[idx'] = Sum.elim id id u[idx] := by
          change (u.map (Sum.elim id id))[idx.1]'(by simp [idx.2]) =
            Sum.elim id id (u[idx.1]'idx.2)
          exact List.getElem_map _
        rw [hget]
        have hm := hcast_move u ⟨idx.1 + 1, by omega⟩
        cases huc : u[idx] with
        | inl x =>
          dsimp only [V, Sum.elim_inl, id_eq]
          cases hds : T.deltaSym q x with
          | halt => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
          | step q₁ m out0 =>
            dsimp only
            have hm' := hm m; rw [hcp] at hm'; rw [hm']
            cases hm0 : movePos (⟨idx.1 + 1, by omega⟩ : Fin (u.length + 2)) m with
            | none => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
            | some p₁ =>
              refine ⟨(fun h => by cases h), fun q' p' out h => ?_⟩
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, hp_eq, rfl⟩
              have hp1' : p₁ = p' := Fin.ext (by
                have := congrArg Fin.val hp_eq; simpa using this)
              subst hp1'
              refine ⟨[], rfl, ?_⟩
              simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
              intro idx2 hr2 hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨_, _, hpair⟩
              have hidx_eq : idx2 = idx := Fin.ext (by
                have := congrArg Fin.val (Prod.mk.inj hpair).2; simpa [idx'] using this.symm)
              subst hidx_eq; rw [huc] at hr2; simp at hr2
        | inr x =>
          dsimp only [V, Sum.elim_inr, id_eq]
          cases hds : T.deltaSym q x with
          | halt => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
          | step q₁ m out0 =>
            dsimp only
            have hm' := hm m; rw [hcp] at hm'; rw [hm']
            cases hm0 : movePos (⟨idx.1 + 1, by omega⟩ : Fin (u.length + 2)) m with
            | none => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
            | some p₁ =>
              refine ⟨(fun h => by cases h), fun q' p' out h => ?_⟩
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, hp_eq, rfl⟩
              have hp1' : p₁ = p' := Fin.ext (by
                have := congrArg Fin.val hp_eq; simpa using this)
              subst hp1'
              refine ⟨(if i ∈ out0 then [true] else []).map (·, idx), rfl, ?_⟩
              constructor
              · intro hne
                by_cases hi : i ∈ out0
                · refine ⟨idx, by rw [huc]; rfl, ?_⟩
                  rw [List.mem_map]; exact ⟨i, hi, rfl⟩
                · simp [hi] at hne
              · rintro ⟨idx2, _, hmem⟩
                rw [List.mem_map] at hmem
                rcases hmem with ⟨i', hi', hpair⟩
                have : i' = i := (Prod.mk.inj hpair).1
                subst this; simp [hi']
      · have hlast : p = Fin.last (u.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hlast
        have hlast' : Fin.cast (by rw [hunm_len] : u.length + 2 = (unmark u).length + 2)
            (Fin.last (u.length + 1)) = Fin.last ((unmark u).length + 1) :=
          Fin.ext (by simp [hunm_len])
        rw [hlast', T.stepCfg_right, V.stepCfg_right]; dsimp only [V]
        cases hdr : T.deltaRight q with
        | halt => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
        | step q₁ m =>
          dsimp only
          have hm := hcast_move u (Fin.last (u.length + 1)) m; rw [hlast'] at hm; rw [hm]
          cases hm0 : movePos (Fin.last (u.length + 1)) m with
          | none => exact ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
          | some p₁ =>
            refine ⟨(fun h => by cases h), fun q' p' out h => ?_⟩
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, hp_eq, rfl⟩
            have hp1' : p₁ = p' := Fin.ext (by
              have := congrArg Fin.val hp_eq; simpa using this)
            subst hp1'
            exact ⟨[], rfl, by simp⟩
  have hrun_sim : ∀ (u : List (Marked InnsqAlpha)) (k : ℕ) (q : Q) (p : Fin (u.length + 2))
      (res : List (I × Fin (unmark u).length)),
      T.runAux (unmark u) k (q, p.cast (by rw [hunm_len])) = some res →
      ∃ resV, V.runAux u k (q, p) = some resV ∧
        (resV ≠ [] ↔ ∃ (idx : Fin u.length), u[idx].isRight = true ∧
          (i, idx.cast (by rw [hunm_len])) ∈ res) := by
    intro u k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h
      cases hst : T.stepCfg (unmark u) (q, p.cast (by rw [hunm_len])) with
      | none =>
        rw [hst] at h; cases h
        refine ⟨[], ?_, by simp⟩
        rw [TwoWayDFT.runAux_succ, (hstep_sim u q p).1 hst]
      | some st =>
        rcases st with ⟨q', p'T, out⟩
        rw [hst] at h; dsimp only at h
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨res', hres', rfl⟩
        let p' : Fin (u.length + 2) := p'T.cast (by rw [hunm_len])
        have hp'eq : p'T = p'.cast (by rw [hunm_len]) := Fin.ext rfl
        rw [hp'eq] at hst hres'
        obtain ⟨outV, hstV, houtV⟩ := (hstep_sim u q p).2 q' p' out hst
        obtain ⟨resV', hresV', hiff'⟩ := ih q' p' res' hres'
        refine ⟨outV ++ resV', twoWayDFT_runAux_step V u k hstV hresV', ?_⟩
        rw [ne_eq, List.append_eq_nil_iff, not_and_or, ← ne_eq, ← ne_eq, houtV, hiff']
        constructor
        · rintro (⟨idx, hr, hm⟩ | ⟨idx, hr, hm⟩)
          · exact ⟨idx, hr, List.mem_append_left _ hm⟩
          · exact ⟨idx, hr, List.mem_append_right _ hm⟩
        · rintro ⟨idx, hr, hm⟩
          rcases List.mem_append.1 hm with h1 | h2
          · exact Or.inl ⟨idx, hr, h1⟩
          · exact Or.inr ⟨idx, hr, h2⟩
  have hVtot : V.IsTotal := by
    intro u
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (unmark u) (htot (unmark u))) with
      ⟨res, hres⟩
    obtain ⟨resV, hresV, _⟩ := hrun_sim u _ T.start 0 res (by simpa using hres)
    exact ⟨_, by rw [hresV]; rfl⟩
  have hL_nonempty : (show Language Bool from { l | l ≠ [] }).IsRegular := by
    rw [isRegular_iff_simpleDFA]
    refine ⟨Bool, inferInstance, ⟨false, fun _ _ => true⟩, id, fun l => ?_⟩
    cases l with
    | nil => change ([] ≠ []) ↔ false = true; simp
    | cons _ xs =>
      change (_ :: _ ≠ []) ↔ List.foldl (fun _ _ => true) true xs = true
      have hfold : ∀ (ys : List Bool), List.foldl (fun _ _ => true) true ys = true := fun ys => by
        induction ys <;> simp [*]
      simp [hfold]
  have hL_hit : (show Language (Marked InnsqAlpha) from
      V.eval ⁻¹' ({ l : List Bool | l ≠ [] } : Set (List Bool))).IsRegular :=
    IsRegularFun.preimage_isRegular ⟨Q, inferInstance, V, hVtot, fun _ => rfl⟩ hL_nonempty
  have hL_in : (show Language (Marked InnsqAlpha) from
      unmark ⁻¹' (innsqInputShape : Set (List InnsqAlpha))).IsRegular :=
    IsRegularFun.preimage_isRegular (IsRegularFun.map (Sum.elim id id)) isRegular_innsqInputShape
  have hcomb := isRegular_inter (isRegular_inter isRegular_singleMarked hL_in) hL_hit
  have heq : (show Language (Marked InnsqAlpha) from
      { u | ∃ (w : List InnsqAlpha) (j : Fin w.length),
          u = markAt w j ∧ w ∈ innsqInputShape ∧ (i, j) ∈ T.evalOrigin w }) =
      (show Language (Marked InnsqAlpha) from
        { u | (u ∈ (show Language (Marked InnsqAlpha) from
            { u | ∃ (w : List InnsqAlpha) (j : Fin w.length), u = markAt w j }) ∧
          u ∈ (show Language (Marked InnsqAlpha) from
            unmark ⁻¹' (innsqInputShape : Set (List InnsqAlpha)))) ∧
          u ∈ (show Language (Marked InnsqAlpha) from
            V.eval ⁻¹' ({ l : List Bool | l ≠ [] } : Set (List Bool))) }) := by
    ext u
    change (∃ (w : List InnsqAlpha) (j : Fin w.length),
        u = markAt w j ∧ w ∈ innsqInputShape ∧ (i, j) ∈ T.evalOrigin w) ↔
      ((∃ (w : List InnsqAlpha) (j : Fin w.length), u = markAt w j) ∧
        unmark u ∈ innsqInputShape) ∧ V.eval u ≠ []
    have hmark_iff : ∀ (w : List InnsqAlpha) (j : Fin w.length),
        V.eval (markAt w j) ≠ [] ↔ (i, j) ∈ T.evalOrigin w := by
      intro w j
      let u0 := markAt w j
      have hunm : unmark u0 = w := unmark_markAt w j
      rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (unmark u0) (htot (unmark u0))) with
        ⟨res, hres⟩
      obtain ⟨resV, hresV, hiff⟩ := hrun_sim u0 _ T.start 0 res (by simpa using hres)
      have hVev : V.eval u0 = resV.map Prod.fst := by
        rw [V.eval_eq_map_fst, V.evalOrigin_eq_of_runAux u0 hresV]
      have hTev : T.evalOrigin (unmark u0) = res := T.evalOrigin_eq_of_runAux (unmark u0) hres
      rw [hVev, ne_eq, List.map_eq_nil_iff, ← ne_eq, hiff, ← hTev]
      have hright_iff : ∀ idx : Fin u0.length,
          u0[idx].isRight = true ↔ idx.1 = j.1 := fun idx => by
        dsimp only [u0]
        rw [show (markAt w j)[idx] = (markAt w j)[idx.1]'idx.2 from rfl,
          markAt_getElem w j idx.2]
        by_cases h : idx.1 = j.1 <;> simp [h]
      have hmem_cast : ∀ (w1 w2 : List InnsqAlpha) (hw : w1 = w2) (j1 : Fin w1.length)
          (j2 : Fin w2.length), j1.1 = j2.1 →
          ((i, j1) ∈ T.evalOrigin w1 ↔ (i, j2) ∈ T.evalOrigin w2) := by
        rintro w1 _ rfl j1 j2 hval; rw [Fin.ext hval]
      constructor
      · rintro ⟨idx, hr, hm⟩
        have hidxj : idx.1 = j.1 := (hright_iff idx).1 hr
        exact (hmem_cast (unmark u0) w hunm (idx.cast (by rw [hunm_len])) j
          (by simpa using hidxj)).1 hm
      · intro hm
        refine ⟨⟨j.1, by simp [u0, markAt_length]⟩, (hright_iff _).2 rfl, ?_⟩
        exact (hmem_cast (unmark u0) w hunm _ j rfl).2 hm
    constructor
    · rintro ⟨w, j, rfl, hw, hmem⟩
      exact ⟨⟨⟨w, j, rfl⟩, by simpa [unmark_markAt] using hw⟩, (hmark_iff w j).2 hmem⟩
    · rintro ⟨⟨⟨w, j, rfl⟩, hw⟩, hne⟩
      rw [unmark_markAt] at hw
      exact ⟨w, j, rfl, hw, (hmark_iff w j).1 hne⟩
  rw [heq]; exact hcomb

/-- The largest `#`-free prefix of a word over `{a, b, #}`. -/
@[expose] def largestHashFreePrefix (w : List InnsqAlpha) : List InnsqAlpha :=
  w.takeWhile (· ≠ .hash)

theorem largestHashFreePrefix_eq (w : List InnsqAlpha) :
    largestHashFreePrefix w = w.takeWhile (· ≠ .hash) := rfl

/-- The largest `#`-free suffix of a word over `{a, b, #}`. -/
@[expose] def largestHashFreeSuffix (w : List InnsqAlpha) : List InnsqAlpha :=
  (w.reverse.takeWhile (· ≠ .hash)).reverse

theorem largestHashFreeSuffix_eq (w : List InnsqAlpha) :
    largestHashFreeSuffix w = (w.reverse.takeWhile (· ≠ .hash)).reverse := rfl

theorem isRegularFun_largestHashFreePrefix : IsRegularFun largestHashFreePrefix := by
  let T : TwoWayDFT Unit InnsqAlpha InnsqAlpha :=
    { start := ()
      deltaLeft := fun () => .step () .right
      deltaSym := fun () c =>
        match c with
        | .hash => .halt
        | .a => .step () .right [.a]
        | .b => .step () .right [.b]
      deltaRight := fun () => .halt }
  have hrun : ∀ (w : List InnsqAlpha) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d),
      ∃ res, T.runAux w (d + 1) ((), ⟨i + 1, by omega⟩) = some res ∧
        res.map Prod.fst = (w.drop i).takeWhile (· ≠ .hash) := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd
      have hiw : i = w.length := by omega
      subst hiw
      refine ⟨[], ?_, by simp⟩
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right]
    | succ d ih =>
      intro i hi hd
      have hilt : i < w.length := by omega
      let idx : Fin w.length := ⟨i, hilt⟩
      rw [← List.cons_getElem_drop_succ (h := hilt)]
      cases hc : w[idx] with
      | hash =>
        have hst : T.stepCfg w ((), ⟨idx.1 + 1, by omega⟩) = none := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]
        refine ⟨[], by rw [TwoWayDFT.runAux_succ, hst], ?_⟩
        simp
      | a =>
        obtain ⟨res', hres', hmap'⟩ := ih (i + 1) (by omega) (by omega)
        have hst : T.stepCfg w ((), ⟨idx.1 + 1, by omega⟩) =
            some ((), ⟨i + 2, by omega⟩, [(.a, idx)]) := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]; dsimp only
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by dsimp [idx]; omega)]
          rfl
        refine ⟨(.a, idx) :: res', twoWayDFT_runAux_step T w (d + 1) hst hres', ?_⟩
        simp [hmap']
      | b =>
        obtain ⟨res', hres', hmap'⟩ := ih (i + 1) (by omega) (by omega)
        have hst : T.stepCfg w ((), ⟨idx.1 + 1, by omega⟩) =
            some ((), ⟨i + 2, by omega⟩, [(.b, idx)]) := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]; dsimp only
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by dsimp [idx]; omega)]
          rfl
        refine ⟨(.b, idx) :: res', twoWayDFT_runAux_step T w (d + 1) hst hres', ?_⟩
        simp [hmap']
  have hrun0 : ∀ w, ∃ res, T.runAux w (w.length + 2) (T.start, 0) = some res ∧
      res.map Prod.fst = largestHashFreePrefix w := by
    intro w
    obtain ⟨res, hres, hmap⟩ := hrun w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    have hst : T.stepCfg w ((), 0) = some ((), ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
      rfl
    refine ⟨res, twoWayDFT_runAux_step T w (w.length + 1) hst hres,
      by simpa [largestHashFreePrefix] using hmap⟩
  refine ⟨Unit, inferInstance, T, fun w => ?_, fun w => ?_⟩
  · obtain ⟨res, hres, _⟩ := hrun0 w; exact ⟨w.length + 2, by rw [hres]; rfl⟩
  · obtain ⟨res, hres, hmap⟩ := hrun0 w
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres, hmap]

theorem isRegularFun_largestHashFreeSuffix : IsRegularFun largestHashFreeSuffix := by
  have h : largestHashFreeSuffix =
      List.reverse ∘ (largestHashFreePrefix ∘ List.reverse) := rfl
  rw [h]
  exact (IsRegularFun.reverse.comp isRegularFun_largestHashFreePrefix).comp IsRegularFun.reverse

/-- Trim leading and trailing `a`s around the first and last `b` of a `#`-free word with at least
two `b`s; return `[]` otherwise (`main.tex:738`). -/
@[expose] def trimB (w : List InnsqAlpha) : List InnsqAlpha :=
  if w.count .hash = 0 ∧ 2 ≤ w.count .b then
    ((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).reverse
  else []

theorem trimB_eq (w : List InnsqAlpha) :
    trimB w = if w.count .hash = 0 ∧ 2 ≤ w.count .b then
      ((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).reverse else [] := rfl

theorem trimB_isInfix (w : List InnsqAlpha) : (trimB w).IsInfix w := by
  dsimp only [trimB]
  split_ifs
  · have h1 : (w.dropWhile (· ≠ .b)).IsSuffix w := List.dropWhile_suffix _
    have h2 : (((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).reverse).IsPrefix
        (w.dropWhile (· ≠ .b)) := by
      rw [← List.reverse_suffix]
      simpa using List.dropWhile_suffix (· ≠ .b) (l := (w.dropWhile (· ≠ .b)).reverse)
    exact (h2.isInfix).trans h1.isInfix
  · exact List.nil_infix

theorem trimB_shape (w : List InnsqAlpha) (h : w.count .hash = 0 ∧ 2 ≤ w.count .b) :
    (trimB w).head? = some .b ∧ (trimB w).getLast? = some .b ∧
      .hash ∉ trimB w ∧ (trimB w).count .b = w.count .b := by
  have hdef : trimB w = ((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).reverse := by
    simp [trimB, h]
  have hno_hash : .hash ∉ w := fun hm => by
    have := List.count_pos_iff.2 hm; omega
  have hsub_no_hash : .hash ∉ trimB w := fun hm =>
    hno_hash ((trimB_isInfix w).subset hm)
  have hdrop_cnt : ∀ u : List InnsqAlpha, (u.dropWhile (· ≠ .b)).count .b = u.count .b := by
    intro u
    have hsp := List.takeWhile_append_dropWhile (p := (· ≠ .b)) (l := u)
    have h0 : (u.takeWhile (· ≠ .b)).count .b = 0 := by
      rw [List.count_eq_zero]
      intro hm; have := mem_takeWhile_eq_true hm; simp at this
    have := congrArg (List.count .b) hsp
    rw [List.count_append, h0, Nat.zero_add] at this
    exact this
  have hcnt : (trimB w).count .b = w.count .b := by
    rw [hdef, List.count_reverse, hdrop_cnt, List.count_reverse, hdrop_cnt]
  have hne : trimB w ≠ [] := by
    intro hnil; rw [hnil] at hcnt; simp at hcnt; omega
  have hne1 : w.dropWhile (· ≠ .b) ≠ [] := by
    intro hnil; have := hdrop_cnt w; rw [hnil] at this; simp at this; omega
  have hne2 : (w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b) ≠ [] := by
    intro hnil; rw [hdef, hnil] at hne; exact hne rfl
  have hhd1 : (w.dropWhile (· ≠ .b)).head hne1 = .b := by
    generalize hd : w.dropWhile (· ≠ .b) = l at hne1 ⊢
    cases l with
    | nil => exact absurd rfl hne1
    | cons x xs =>
      have hnot := head_dropWhile_eq_false hd
      simpa using hnot
  have hhd2 : ((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).head hne2 = .b := by
    generalize hd : (w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b) = l at hne2 ⊢
    cases l with
    | nil => exact absurd rfl hne2
    | cons x xs =>
      have hnot := head_dropWhile_eq_false hd
      simpa using hnot
  have hlast : (trimB w).getLast? = some .b := by
    rw [hdef, List.getLast?_reverse, List.head?_eq_some_head hne2, hhd2]
  have hhead : (trimB w).head? = some .b := by
    have hpref : (trimB w).IsPrefix (w.dropWhile (· ≠ .b)) := by
      rw [hdef, ← List.reverse_suffix]
      simpa using List.dropWhile_suffix (· ≠ .b) (l := (w.dropWhile (· ≠ .b)).reverse)
    rcases hpref with ⟨t, ht⟩
    cases htr : trimB w with
    | nil => exact absurd htr hne
    | cons x xs =>
      rw [htr, List.cons_append] at ht
      have hx : x = (w.dropWhile (· ≠ .b)).head hne1 := by
        have := congrArg List.head? ht
        rw [List.head?_cons, List.head?_eq_some_head hne1] at this
        exact Option.some.inj this
      rw [List.head?_cons, hx, hhd1]
  exact ⟨hhead, hlast, hsub_no_hash, hcnt⟩

theorem isRegularFun_trimB : IsRegularFun trimB := by
  classical
  let Lvalid : Language InnsqAlpha := { w | w.count .hash = 0 ∧ 2 ≤ w.count .b }
  have hLvalid : Lvalid.IsRegular := by
    let D : SimpleDFA (Bool × Fin 3) InnsqAlpha :=
      { start := (true, 0)
        step := fun s c =>
          match c with
          | .hash => (false, s.2)
          | .a => s
          | .b => (s.1, if s.2 = 0 then 1 else 2) }
    have hrun : ∀ w, D.run w =
        (decide (w.count .hash = 0),
          if w.count .b = 0 then 0 else if w.count .b = 1 then 1 else 2) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton u c ih =>
        rw [SimpleDFA.run_append_singleton, ih]
        cases c with
        | hash =>
          simp only [D, List.count_append, List.count_singleton_self, List.count_singleton,
            beq_iff_eq, show ¬(InnsqAlpha.hash = InnsqAlpha.b) by decide, ↓reduceIte, Nat.add_zero]
          refine Prod.ext (by simp) rfl
        | a =>
          simp only [D, List.count_append, List.count_singleton, beq_iff_eq,
            show ¬(InnsqAlpha.a = InnsqAlpha.hash) by decide,
            show ¬(InnsqAlpha.a = InnsqAlpha.b) by decide, ↓reduceIte, Nat.add_zero]
        | b =>
          simp only [D, List.count_append, List.count_singleton_self, List.count_singleton,
            beq_iff_eq, show ¬(InnsqAlpha.b = InnsqAlpha.hash) by decide, ↓reduceIte, Nat.add_zero]
          refine Prod.ext rfl ?_
          generalize u.count .b = n
          rcases n with _ | _ | n <;> rfl
    rw [isRegular_iff_simpleDFA]
    refine ⟨Bool × Fin 3, inferInstance, D, fun s => s.1 && decide (s.2 = 2), fun w => ?_⟩
    change (w.count .hash = 0 ∧ 2 ≤ w.count .b) ↔
      ((D.run w).1 && decide ((D.run w).2 = 2)) = true
    rw [hrun, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    generalize w.count .b = n
    rcases n with _ | _ | n <;> simp
  let seenB : SimpleDFA Bool InnsqAlpha :=
    { start := false
      step := fun s c => s || decide (c = .b) }
  have hseenB : ∀ u : List InnsqAlpha, seenB.run u = decide (.b ∈ u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, ih]
      simp [seenB, List.mem_append, eq_comm]
  let M : Lookahead2DFT Unit Bool Bool InnsqAlpha InnsqAlpha :=
    { lookL := seenB
      lookR := seenB
      start := ()
      deltaLeft := fun () _ => .step () .right
      deltaSym := fun () c qL qR =>
        .step () .right (if (qL || decide (c = .b)) && (qR || decide (c = .b)) then [c] else [])
      deltaRight := fun () _ => .halt }
  have hMrun : ∀ (w : List InnsqAlpha) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d),
      ∃ res, M.runAux w (d + 1) ((), ⟨i + 1, by omega⟩) = some res ∧
        res.map Prod.fst = ((List.finRange w.length).drop i).flatMap fun j =>
          if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
          else [] := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd
      have hiw : i = w.length := by omega
      subst hiw
      refine ⟨[], ?_, by simp [List.drop_eq_nil_of_le]⟩
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      rw [hlast, Lookahead2DFT.runAux_succ, M.stepCfg_right]
    | succ d ih =>
      intro i hi hd
      have hilt : i < w.length := by omega
      let idx : Fin w.length := ⟨i, hilt⟩
      obtain ⟨res', hres', hmap'⟩ := ih (i + 1) (by omega) (by omega)
      have hqL : seenB.stateAt w ⟨idx.1 + 1, by omega⟩ = decide (.b ∈ w.take i) := by
        simp [SimpleDFA.stateAt_eq_ite, hseenB, idx]
      have hqR : Lookahead2DFT.rightStateAt seenB w ⟨idx.1 + 1, by omega⟩ =
          decide (.b ∈ w.drop (i + 1)) := by
        have hle : i + 1 ≤ w.length := by omega
        simp [Lookahead2DFT.rightStateAt_eq_ite, hle, hseenB, idx]
      let cond : Bool :=
        (decide (.b ∈ w.take i) || decide (w[idx] = .b)) &&
          (decide (.b ∈ w.drop (i + 1)) || decide (w[idx] = .b))
      have hst : M.stepCfg w ((), ⟨idx.1 + 1, by omega⟩) =
          some ((), ⟨i + 2, by omega⟩, (if cond then [w[idx]] else []).map (·, idx)) := by
        rw [M.stepCfg_sym]; dsimp only [M]; rw [hqL, hqR]
        rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
          w.length + 2 by dsimp [idx]; omega)]
        rfl
      refine ⟨(if cond then [w[idx]] else []).map (·, idx) ++ res', ?_, ?_⟩
      · rw [show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨idx.1 + 1, by omega⟩ from rfl,
          Lookahead2DFT.runAux_succ, hst]; dsimp only; rw [hres']; rfl
      · have hdrop : (List.finRange w.length).drop i =
            idx :: (List.finRange w.length).drop (i + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hilt])]
          congr 1; exact Fin.ext (by simp [idx])
        rw [hdrop, List.flatMap_cons, List.map_append, List.map_map, hmap']
        congr 1
        have hcond_iff : cond = true ↔
            (.b ∈ w.take idx.1 ∨ w[idx] = .b) ∧ (.b ∈ w.drop (idx.1 + 1) ∨ w[idx] = .b) := by
          simp [cond, idx]
        by_cases hc : (.b ∈ w.take idx.1 ∨ w[idx] = .b) ∧ (.b ∈ w.drop (idx.1 + 1) ∨ w[idx] = .b)
        · simp only [hcond_iff.2 hc, ↓reduceIte, List.map_singleton, Function.comp_def]
          split_ifs with h
          · rfl
          · exact absurd hc h
        · have hcf : cond = false := Bool.eq_false_iff.2 (fun h => hc (hcond_iff.1 h))
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
          split_ifs with h
          · exact absurd h hc
          · rfl
  have hMrun0 : ∀ w, ∃ res, M.runAux w (w.length + 2) (M.start, 0) = some res ∧
      res.map Prod.fst = (List.finRange w.length).flatMap fun j =>
        if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
        else [] := by
    intro w
    obtain ⟨res, hres, hmap⟩ := hMrun w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    have hst : M.stepCfg w ((), 0) = some ((), ⟨1, by omega⟩, []) := by
      rw [M.stepCfg_left]; dsimp only [M]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
      rfl
    refine ⟨res, ?_, by simpa using hmap⟩
    rw [Lookahead2DFT.runAux_succ, show M.start = () from rfl, hst]; dsimp only; rw [hres]; rfl
  have hMtot : M.IsTotal := fun w => by
    obtain ⟨res, hres, _⟩ := hMrun0 w; exact ⟨w.length + 2, by rw [hres]; rfl⟩
  obtain ⟨Q', _, V, hVtot, hVeq⟩ := M.exists_twoWayDFT hMtot
  have hV_spec : ∀ w, V.eval w = (List.finRange w.length).flatMap fun j =>
      if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
      else [] := by
    intro w
    obtain ⟨res, hres, hmap⟩ := hMrun0 w
    rw [V.eval_eq_map_fst, hVeq w _ _ hres, hmap]
  have hV_agree : ∀ w ∈ Lvalid, V.eval w = trimB w := by
    intro w hw
    rw [hV_spec w]
    change w.count .hash = 0 ∧ 2 ≤ w.count .b at hw
    have hdef : trimB w = ((w.dropWhile (· ≠ .b)).reverse.dropWhile (· ≠ .b)).reverse := by
      simp [trimB, hw]
    rw [hdef]
    let p1 := (w.takeWhile (· ≠ .b)).length
    let mid := w.dropWhile (· ≠ .b)
    have hsp1 : w = w.takeWhile (· ≠ .b) ++ mid :=
      (List.takeWhile_append_dropWhile (p := (· ≠ .b)) (l := w)).symm
    let mid2 := (mid.reverse.dropWhile (· ≠ .b)).reverse
    let suf := (mid.reverse.takeWhile (· ≠ .b)).reverse
    have hsp2 : mid = mid2 ++ suf := by
      have hrev := congrArg List.reverse
        (List.takeWhile_append_dropWhile (p := (· ≠ .b)) (l := mid.reverse))
      rw [List.reverse_append, List.reverse_reverse] at hrev
      exact hrev.symm
    have hw_eq : w = w.takeWhile (· ≠ .b) ++ mid2 ++ suf := by
      conv_lhs => rw [hsp1]
      rw [hsp2, List.append_assoc]
    have hno_b_pre : .b ∉ w.takeWhile (· ≠ .b) := fun hm => by
      have := mem_takeWhile_eq_true hm; simp at this
    have hno_b_suf : .b ∉ suf := fun hm => by
      have hm' : .b ∈ mid.reverse.takeWhile (· ≠ .b) := by simpa [suf] using hm
      have := mem_takeWhile_eq_true hm'; simp at this
    have hmid2_shape : mid2.head? = some .b ∧ mid2.getLast? = some .b := by
      have hsh := trimB_shape w hw
      rw [hdef] at hsh; exact ⟨hsh.1, hsh.2.1⟩
    have hmid2_pos : 0 < mid2.length :=
      List.length_pos_of_ne_nil fun h0 => by rw [h0] at hmid2_shape; cases hmid2_shape.1
    have hmid2_zero : mid2[0]'hmid2_pos = .b := by
      have h : mid2.head? = mid2[0]? := List.head?_eq_getElem?
      rw [hmid2_shape.1, List.getElem?_eq_getElem hmid2_pos] at h
      exact (Option.some.inj h).symm
    have hmid2_last : mid2[mid2.length - 1]'(by omega) = .b := by
      have hne2 : mid2 ≠ [] := List.ne_nil_of_length_pos hmid2_pos
      rw [← List.getLast_eq_getElem hne2]
      exact Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne2, hmid2_shape.2])
    have hlen_w : w.length = p1 + mid2.length + suf.length := by
      have := congrArg List.length hw_eq; simp only [List.length_append] at this; exact this
    -- Rewrite `List.finRange w.length` as 3 segments corresponding to `takeWhile`, `mid2`, `suf`.
    have hfin : List.finRange w.length =
        (List.finRange p1).map (fun i => ⟨i.1, by omega⟩) ++
        (List.finRange mid2.length).map (fun i => ⟨p1 + i.1, by omega⟩) ++
        (List.finRange suf.length).map (fun i => ⟨p1 + mid2.length + i.1, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
      by_cases h1 : k < p1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1])]
        exact Fin.ext (by simp)
      · by_cases h2 : k < p1 + mid2.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          exact Fin.ext (by simp; omega)
        · rw [List.getElem_append_right (by simp; omega)]
          exact Fin.ext (by simp; omega)
    rw [hfin, List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map,
      List.flatMap_map]
    have hseg1 : ((List.finRange p1).flatMap fun i =>
        let j : Fin w.length := ⟨i.1, by omega⟩
        if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i _
      have hmem_pre : w[i.1]'(by omega) ∈ w.takeWhile (· ≠ .b) := by
        have hopt : w[i.1]? = (w.takeWhile (· ≠ .b) ++ mid)[i.1]? := congrArg (·[i.1]?) hsp1
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left i.2,
          List.getElem?_eq_getElem i.2] at hopt
        rw [Option.some.inj hopt]; exact List.getElem_mem _
      have hne_b : w[i.1]'(by omega) ≠ .b := fun h => hno_b_pre (h ▸ hmem_pre)
      have hnot_take : .b ∉ w.take i.1 := fun hm => by
        have htk : w.take i.1 = (w.takeWhile (· ≠ .b)).take i.1 := by
          conv_lhs => rw [hsp1]
          rw [List.take_append_of_le_length (Nat.le_of_lt i.2)]
        rw [htk] at hm
        exact hno_b_pre (List.mem_of_mem_take hm)
      dsimp only
      have hne_b' : w[(⟨i.1, by omega⟩ : Fin w.length)] ≠ .b := hne_b
      simp only [hnot_take, hne_b', or_self, false_and, ↓reduceIte]
    have hseg3 : ((List.finRange suf.length).flatMap fun i =>
        let j : Fin w.length := ⟨p1 + mid2.length + i.1, by omega⟩
        if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i _
      have hlen12 : (w.takeWhile (· ≠ .b) ++ mid2).length = p1 + mid2.length :=
        List.length_append
      have hmem_suf : w[p1 + mid2.length + i.1]'(by omega) ∈ suf := by
        have hopt : w[p1 + mid2.length + i.1]? =
            ((w.takeWhile (· ≠ .b) ++ mid2) ++ suf)[p1 + mid2.length + i.1]? :=
          congrArg (·[p1 + mid2.length + i.1]?) hw_eq
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_append_right (by rw [hlen12]; omega), hlen12,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.2] at hopt
        rw [Option.some.inj hopt]; exact List.getElem_mem _
      have hne_b : w[p1 + mid2.length + i.1]'(by omega) ≠ .b := fun h => hno_b_suf (h ▸ hmem_suf)
      have hnot_drop : .b ∉ w.drop (p1 + mid2.length + i.1 + 1) := fun hm => by
        have hdr : w.drop (p1 + mid2.length + i.1 + 1) = suf.drop (i.1 + 1) := by
          conv_lhs => rw [hw_eq]
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen12]; omega), List.nil_append,
            hlen12, show p1 + mid2.length + i.1 + 1 - (p1 + mid2.length) = i.1 + 1 by omega]
        rw [hdr] at hm
        exact hno_b_suf (List.mem_of_mem_drop hm)
      dsimp only
      have hne_b' : w[(⟨p1 + mid2.length + i.1, by omega⟩ : Fin w.length)] ≠ .b := hne_b
      simp only [hnot_drop, hne_b', or_self, and_false, ↓reduceIte]
    have hseg2 : ((List.finRange mid2.length).flatMap fun i =>
        let j : Fin w.length := ⟨p1 + i.1, by omega⟩
        if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
        else []) = mid2 := by
      have hget_mid : ∀ i : Fin mid2.length, w[p1 + i.1]'(by omega) = mid2[i] := fun i => by
        have hopt : w[p1 + i.1]? = (w.takeWhile (· ≠ .b) ++ (mid2 ++ suf))[p1 + i.1]? := by
          rw [← List.append_assoc]; exact congrArg (·[p1 + i.1]?) hw_eq
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_append_right (Nat.le_add_right p1 i.1),
          show (w.takeWhile (· ≠ .b)).length = p1 from rfl, Nat.add_sub_cancel_left,
          List.getElem?_append_left i.2, List.getElem?_eq_getElem i.2] at hopt
        exact Option.some.inj hopt
      have hcongr : ((List.finRange mid2.length).flatMap fun i =>
          let j : Fin w.length := ⟨p1 + i.1, by omega⟩
          if (.b ∈ w.take j.1 ∨ w[j] = .b) ∧ (.b ∈ w.drop (j.1 + 1) ∨ w[j] = .b) then [w[j]]
          else []) = (List.finRange mid2.length).flatMap fun i => [mid2[i]] := by
        refine List.flatMap_congr fun i _ => ?_
        have hL : .b ∈ w.take (p1 + i.1) ∨ w[p1 + i.1]'(by omega) = .b := by
          by_cases hi0 : i.1 = 0
          · right
            rw [hget_mid i]
            have : mid2[i] = mid2[0]'hmid2_pos := by
              change mid2[i.1]'i.2 = mid2[0]'hmid2_pos; congr 1
            rw [this, hmid2_zero]
          · left
            have h0eq : w[p1]'(by omega) = .b := by
              have := hget_mid ⟨0, hmid2_pos⟩
              simpa [hmid2_zero] using this
            rw [List.mem_iff_getElem]
            refine ⟨p1, by simp; omega, ?_⟩
            simpa [List.getElem_take] using h0eq
        have hR : .b ∈ w.drop (p1 + i.1 + 1) ∨ w[p1 + i.1]'(by omega) = .b := by
          by_cases hil : i.1 + 1 = mid2.length
          · right
            rw [hget_mid i]
            have : mid2[i] = mid2[mid2.length - 1]'(by omega) := by
              change mid2[i.1]'i.2 = mid2[mid2.length - 1]'(by omega); congr 1; omega
            rw [this, hmid2_last]
          · left
            have hlast_eq : w[p1 + (mid2.length - 1)]'(by omega) = .b := by
              have := hget_mid ⟨mid2.length - 1, by omega⟩
              simpa [hmid2_last] using this
            rw [List.mem_iff_getElem]
            refine ⟨mid2.length - 1 - (i.1 + 1), by simp only [List.length_drop, hlen_w]; omega, ?_⟩
            simpa [List.getElem_drop,
              show p1 + i.1 + 1 + (mid2.length - 1 - (i.1 + 1)) = p1 + (mid2.length - 1) by omega]
              using hlast_eq
        dsimp only
        split_ifs with h
        · rw [show w[(⟨p1 + i.1, by omega⟩ : Fin w.length)] = mid2[i] from hget_mid i]
        · exact absurd ⟨hL, hR⟩ h
      rw [hcongr]
      clear hcongr hget_mid hfin hseg1 hseg3
      have hflat : ((List.finRange mid2.length).flatMap fun i => [mid2[i]]) =
          (List.finRange mid2.length).map fun i => mid2[i] := by
        generalize List.finRange mid2.length = l
        induction l with
        | nil => rfl
        | cons x xs ih => rw [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
      rw [hflat]
      exact List.ext_getElem (by simp) fun k hk1 hk2 => by simp
    rw [hseg1, hseg2, hseg3, List.nil_append, List.append_nil]
  have hnil : IsRegularFun (fun _ : List InnsqAlpha => ([] : List InnsqAlpha)) := by
    have h : (fun _ : List InnsqAlpha => ([] : List InnsqAlpha)) = List.flatMap (fun _ => []) := by
      funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
    rw [h]; exact IsRegularFun.flatMap _
  have hpw := IsRegularFun.piecewise_regular hLvalid
    ⟨Q', inferInstance, V, hVtot, fun _ => rfl⟩ hnil
  have heq : trimB = fun w => if w ∈ Lvalid then V.eval w else [] := by
    funext w
    by_cases hw : w ∈ Lvalid
    · simp only [hw, ↓reduceIte, hV_agree w hw]
    · have hw' : ¬(w.count .hash = 0 ∧ 2 ≤ w.count .b) := hw
      simp only [hw, ↓reduceIte, trimB, hw']
  rw [heq]; exact hpw

/-- Regular images are closed under nonempty finite unions. -/
theorem isRegularImage_finUnion {Δ ι : Type*} [Finite ι] [Nonempty ι] (F : ι → Set (List Δ))
    (hF : ∀ i, IsRegularImage (F i)) : IsRegularImage (⋃ i, F i) := by
  classical
  have := Fintype.ofFinite ι
  have haux : ∀ (l : List ι), l ≠ [] → IsRegularImage (⋃ i ∈ l, F i) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil =>
        have : (⋃ i ∈ [a], F i) = F a := by ext x; simp
        rw [this]; exact hF a
      | cons b bs =>
        have : (⋃ i ∈ a :: b :: bs, F i) = F a ∪ ⋃ i ∈ b :: bs, F i := by
          ext x; simp
        rw [this]
        exact (hF a).union (ih (List.cons_ne_nil _ _))
  have hl_ne : (Finset.univ : Finset ι).toList ≠ [] := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    intro h0
    have := Finset.mem_toList.2 (Finset.mem_univ i0)
    rw [h0] at this; cases this
  have heq : (⋃ i, F i) = ⋃ i ∈ (Finset.univ : Finset ι).toList, F i := by
    ext x; simp
  rw [heq]; exact haux _ hl_ne

end Papers.arxiv_2301_09234
