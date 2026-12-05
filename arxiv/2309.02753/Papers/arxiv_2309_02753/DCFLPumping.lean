module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.DPDAExcursion
public import Papers.arxiv_2309_02753.ExampleMiddleA
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Yu's DCFL Pumping Lemma and Non-DCFL Separation for `L_a`

This module formalizes Yu's pumping lemma for deterministic context-free languages
(`lem:dcflpump`, `main.tex:407-421`, Yu 1989) unconditionally on
`Cslib.Language.IsDeterministicContextFree` (`Cslib.Automata.DPDA`), and applies it to prove
that `langMiddleA = {u a v | |u| = |v|}` is not a deterministic context-free language
(`main.tex:423-438`).

## Main results

* `lemma_dcfl_pumping`: Yu's pumping lemma for deterministic context-free languages
  (`main.tex:407-421`), proved unconditionally from `DPDA` normalization (`DPDANorm.lean`),
  excursion pumping (`DPDAExcursion.lean`), and stack-height pigeonhole.
* `theorem_middleA_not_dcfl`: `¬ Cslib.Language.IsDeterministicContextFree langMiddleA`
  (`main.tex:423-438`).

## References

* S. Yu, *A pumping lemma for deterministic context-free languages*, Information Processing Letters
  31 (1989), 47–51.
* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

open Cslib.Automata

/-! ### Yu's DCFL Pumping Lemma (`lem:dcflpump`, `main.tex:407-421`) -/

/-- **Lemma (`lem:dcflpump`, `main.tex:407-421`, Yu 1989)**: Pumping lemma for deterministic
context-free languages (`Cslib.Language.IsDeterministicContextFree`), proved unconditionally under
standard Lean axioms via binary-push DPDA normalization, excursion pumping, and stack-height
pigeonhole. -/
theorem lemma_dcfl_pumping {α : Type} {L : Language α}
    (hL : Cslib.Language.IsDeterministicContextFree L) :
    ∃ n : ℕ, ∀ x y z : List α,
      x ++ y ∈ L → x ++ z ∈ L → n < x.length →
      (∃ a y' z', y = a :: y' ∧ z = a :: z') →
      (∃ x₁ x₂ x₃ x₄ x₅ : List α,
        x = x₁ ++ x₂ ++ x₃ ++ x₄ ++ x₅ ∧
        1 ≤ (x₂ ++ x₄).length ∧
        (x₂ ++ x₃ ++ x₄).length ≤ n ∧
        ∀ i : ℕ,
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ x₅ ++ y ∈ L ∧
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ x₅ ++ z ∈ L) ∨
      (∃ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : List α,
        x = x₁ ++ x₂ ++ x₃ ∧ y = y₁ ++ y₂ ++ y₃ ∧ z = z₁ ++ z₂ ++ z₃ ∧
        1 ≤ x₂.length ∧
        (x₂ ++ x₃).length ≤ n ∧
        ∀ i : ℕ,
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            y₁ ++ (List.replicate i y₂).flatten ++ y₃ ∈ L ∧
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            z₁ ++ (List.replicate i z₂).flatten ++ z₃ ∈ L) := by
  classical
  rcases hL with ⟨hαfin, State, Γ, hSfin, hΓfin, M₀, hM₀⟩
  let : Fintype α := Fintype.ofFinite α
  let : Fintype State := Fintype.ofFinite State
  let : Fintype Γ := Fintype.ofFinite Γ
  let M := toBinPush M₀
  let Q := BinState State Γ (maxReplLen M₀)
  let Γ₁ := Option Γ
  have hQfin : Finite Q := inferInstance
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype Γ₁ := inferInstance
  have hlang : Acceptor.language M = L := (toBinPush_language M₀).trans hM₀
  have hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2 :=
    fun s g opt mv h => toBinPush_binary M₀ h
  let P := Fintype.card Q * Fintype.card Γ₁
  let P₂ := Fintype.card Q * Fintype.card Γ₁ * Fintype.card Γ₁ * Fintype.card Q
  let K_stack := Fintype.card Q * Fintype.card Γ₁ * Fintype.card Γ₁ *
    (Fintype.card Q + 1) * (Fintype.card Q + 1) + 1
  have hP_pos : 1 ≤ P := Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨.start0⟩)
    (Fintype.card_pos_iff.mpr ⟨none⟩)
  let n := K_stack * (excBound P (P₂ + 1) + 1)
  refine ⟨n, fun x y z hxy hxz hxn ⟨a₀, y', z', hy_eq, hz_eq⟩ => ?_⟩
  rw [← hlang, Acceptor.mem_language, DPDA.accepts_iff] at hxy hxz
  obtain ⟨qf_y, hqfy, sf_y, hst_y⟩ := hxy
  obtain ⟨qf_z, hqfz, sf_z, hst_z⟩ := hxz
  obtain ⟨Ty, hTy⟩ := exists_dpdaRun_of_steps hst_y
  obtain ⟨Tz, hTz⟩ := exists_dpdaRun_of_steps hst_z
  let try_ := mkRunTrace hTy
  let trz_ := mkRunTrace hTz
  have htry_len : try_.len = Ty := mkRunTrace_len hTy
  have htrz_len : trz_.len = Tz := mkRunTrace_len hTz
  have htry0 : try_.cfg 0 = M.initial (x ++ y) := by
    have := mkRunTrace_cfg_eq hTy (Nat.zero_le Ty)
    simp only [dpdaRun_zero, Option.some.injEq] at this
    exact this.symm
  have htrz0 : trz_.cfg 0 = M.initial (x ++ z) := by
    have := mkRunTrace_cfg_eq hTz (Nat.zero_le Tz)
    simp only [dpdaRun_zero, Option.some.injEq] at this
    exact this.symm
  have htry_end : try_.cfg Ty = ⟨qf_y, [], sf_y⟩ := by
    have := mkRunTrace_cfg_eq hTy le_rfl
    exact Option.some.inj (this.symm.trans hTy)
  have htrz_end : trz_.cfg Tz = ⟨qf_z, [], sf_z⟩ := by
    have := mkRunTrace_cfg_eq hTz le_rfl
    exact Option.some.inj (this.symm.trans hTz)
  -- Find the FIRST time T ≤ Ty where (try_.cfg T).input = y
  have hex_T : ∃ t ≤ Ty, (try_.cfg t).input.length ≤ y.length :=
    ⟨Ty, le_rfl, by rw [htry_end]; simp⟩
  let T := Nat.find hex_T
  have hT_spec := Nat.find_spec hex_T
  have hT_le : T ≤ Ty := hT_spec.1
  have hT_le_y : (try_.cfg T).input.length ≤ y.length := hT_spec.2
  have hT_pos : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    have hlen0 : (try_.cfg T).input.length ≤ y.length := hT_le_y
    rw [hT0, htry0, DPDA.initial, List.length_append] at hlen0
    have hx_pos : 1 ≤ x.length := by
      have : 1 ≤ n := Nat.mul_pos (by omega : 0 < K_stack) (by omega)
      omega
    omega
  have hT_inp_y : (try_.cfg T).input = y := by
    have hprev : y.length < (try_.cfg (T - 1)).input.length := by
      have hmin := Nat.find_min hex_T (show T - 1 < T by omega)
      push Not at hmin
      exact hmin (by omega)
    have hstep := dpdaStep_input_suffix (try_.step_at (T - 1) (by omega))
    have hTeq : T - 1 + 1 = T := by omega
    rw [hTeq] at hstep
    have hlenT : (try_.cfg T).input.length = y.length := by
      rcases hstep with heq | ⟨_, ha⟩
      · rw [← heq] at hprev; omega
      · rw [ha, List.length_cons] at hprev; omega
    obtain ⟨u, hu, _⟩ := dpdaRun_input_suffix (try_.run_sub (Nat.zero_le T) (by omega))
    rw [htry0, DPDA.initial] at hu
    have hulen : x.length = u.length := by
      have := congrArg List.length hu
      simp only [List.length_append, hlenT] at this
      omega
    exact (List.append_inj hu hulen).2.symm
  -- Up to T, try_ and trz_ have identical states and stacks!
  have hsync : ∀ t ≤ T, ∃ u : List α,
      (try_.cfg t).input = u ++ y ∧
      t ≤ Tz ∧
      trz_.cfg t = ⟨(try_.cfg t).state, u ++ z, (try_.cfg t).stack⟩ := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨x, by rw [htry0]; rfl, Nat.zero_le Tz, by rw [htry0, htrz0]; rfl⟩
    | succ t ih =>
      obtain ⟨u, huy, htTz, htrz_t⟩ := ih (by omega)
      have hu_ne : u ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at huy
        have := Nat.find_min hex_T (show t < T by omega)
        exact this ⟨by omega, by rw [huy]⟩
      have hstep_y := try_.step_at t (by omega)
      have hstep_z : M.step? (trz_.cfg t) =
          some ⟨(try_.cfg (t + 1)).state,
                (if (try_.cfg (t + 1)).input.length = (try_.cfg t).input.length
                 then u else u.tail) ++ z,
                (try_.cfg (t + 1)).stack⟩ ∧
          (try_.cfg (t + 1)).input =
            (if (try_.cfg (t + 1)).input.length = (try_.cfg t).input.length
             then u else u.tail) ++ y := by
        rcases hct : try_.cfg t with ⟨q, inp, stk⟩
        rw [hct] at huy htrz_t hstep_y
        dsimp only at huy htrz_t
        subst huy
        cases stk with
        | nil => simp [DPDA.step?] at hstep_y
        | cons γ tail =>
          simp only [DPDA.step?] at hstep_y
          cases he : M.transition q γ none with
          | some mv =>
            simp only [he, Option.some.injEq] at hstep_y
            rw [← hstep_y, htrz_t]
            simp [DPDA.step?, he]
          | none =>
            rw [he] at hstep_y
            cases u with
            | nil => exact absurd rfl hu_ne
            | cons a u' =>
              simp only [List.cons_append, Option.map_eq_some_iff] at hstep_y
              rcases hstep_y with ⟨mv, hm, hmv⟩
              rw [← hmv, htrz_t]
              simp only [List.cons_append, List.length_append, List.length_cons,
                show ¬ (u'.length + y.length = u'.length + y.length + 1) by omega, ↓reduceIte,
                List.tail_cons, DPDA.step?, he, hm, Option.map_some, and_self]
      have ht1_le_Tz : t + 1 ≤ Tz := by
        by_contra hgt
        have hteq : t = Tz := by omega
        subst hteq
        rw [htrz_end] at htrz_t
        have := congrArg DPDA.Config.input htrz_t
        simp only at this
        have hlen := congrArg List.length this
        simp [hz_eq] at hlen
      have hstep_z_tr := trz_.step_at t (by omega)
      have htrz_next := Option.some.inj (hstep_z_tr.symm.trans hstep_z.1)
      exact ⟨_, hstep_z.2, ht1_le_Tz, htrz_next⟩
  obtain ⟨uT, huT, hT_le_Tz, htrz_T⟩ := hsync T le_rfl
  have huT_nil : uT = [] := by
    rw [hT_inp_y] at huT
    have := congrArg List.length huT
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst huT_nil
  simp only [List.nil_append] at htrz_T
  -- Step 0 → 1 of toBinPush moves to height 2, and ht t ≥ 2 for all t ∈ [1, T]!
  have htry1 : try_.cfg 1 = ⟨.ready M₀.start, x ++ y, [some M₀.bottom, none]⟩ := by
    have h0 := try_.step_at 0 (by omega)
    rw [htry0] at h0
    have hs0 := toBinPush_step_initial M₀ (x ++ y)
    exact Option.some.inj (h0.symm.trans hs0)
  have hht_ge2 : ∀ t, 1 ≤ t → t ≤ T → 2 ≤ try_.ht t := by
    have hinv : ∀ k, 1 + k ≤ Ty →
        (try_.cfg (1 + k)).state ≠ .start0 ∧
        ∃ s : List Γ, (try_.cfg (1 + k)).stack = s.map some ++ [none] := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.add_zero]
        rw [htry1]
        exact ⟨(fun h => by cases h), ⟨[M₀.bottom], rfl⟩⟩
      | succ k ih =>
        intro hk
        obtain ⟨hne_st, s, hs⟩ := ih (by omega)
        have hstep := try_.step_at (1 + k) (by omega)
        have hassoc : 1 + (k + 1) = (1 + k) + 1 := (Nat.add_assoc 1 k 1).symm
        rw [hassoc]
        rcases hck : try_.cfg (1 + k) with ⟨q, inp, stk⟩
        rw [hck] at hne_st hs hstep
        dsimp only at hne_st hs
        cases s with
        | nil =>
          simp only [List.map_nil, List.nil_append] at hs
          rw [hs] at hstep
          simp only [DPDA.step?] at hstep
          cases he : M.transition q none none with
          | some mv => exact absurd rfl (toBinPush_sentinel M₀ hne_st he).1
          | none =>
            rw [he] at hstep
            cases inp with
            | nil => simp at hstep
            | cons a rest =>
              cases ha : M.transition q none (some a) with
              | none => simp [ha] at hstep
              | some mv => exact absurd rfl (toBinPush_sentinel M₀ hne_st ha).1
        | cons γ tail =>
          simp only [List.map_cons, List.cons_append] at hs
          rw [hs] at hstep
          have extract_mv : ∃ mv : DPDA.Move Q Γ₁,
              (mv.state ≠ .start0 ∧ ∀ x ∈ mv.replacement, x ≠ none) ∧
              (try_.cfg ((1 + k) + 1)).state = mv.state ∧
              (try_.cfg ((1 + k) + 1)).stack = mv.replacement ++ (tail.map some ++ [none]) := by
            simp only [DPDA.step?] at hstep
            cases he : M.transition q (some γ) none with
            | some mv =>
              simp only [he, Option.some.injEq] at hstep
              have hsnt := toBinPush_sentinel M₀ hne_st he
              exact ⟨mv, ⟨hsnt.2.1, hsnt.2.2⟩, by rw [← hstep], by rw [← hstep]⟩
            | none =>
              rw [he] at hstep
              cases inp with
              | nil => simp at hstep
              | cons a rest =>
                simp only [Option.map_eq_some_iff] at hstep
                rcases hstep with ⟨mv, ha, hmv⟩
                have hsnt := toBinPush_sentinel M₀ hne_st ha
                exact ⟨mv, ⟨hsnt.2.1, hsnt.2.2⟩, by rw [← hmv], by rw [← hmv]⟩
          obtain ⟨mv, ⟨hst', hno_none⟩, hst_eq, hstk_eq⟩ := extract_mv
          have hex_map : ∃ r : List Γ, mv.replacement = r.map some := by
            clear hst_eq hstk_eq hstep hck hs hne_st
            generalize mv.replacement = rep at hno_none ⊢
            induction rep with
            | nil => exact ⟨[], rfl⟩
            | cons x xs ihx =>
              cases x with
              | none => exact absurd rfl (hno_none none (List.mem_cons_self ..))
              | some g =>
                obtain ⟨r, hr⟩ := ihx (fun y hy => hno_none y (List.mem_cons_of_mem _ hy))
                exact ⟨g :: r, by simp [hr]⟩
          obtain ⟨r, hr⟩ := hex_map
          refine ⟨hst_eq ▸ hst', r ++ tail, ?_⟩
          rw [hstk_eq, hr, List.map_append, List.append_assoc]
    intro t ht1 ht2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
    obtain ⟨hne_st, s, hs⟩ := hinv k (by omega)
    cases s with
    | nil =>
      exfalso
      have ht_lt_Ty : 1 + k < Ty := by
        by_contra hge
        have hTy_eq : Ty = 1 + k := by omega
        have hT_eq : 1 + k = T := by omega
        rw [hTy_eq, hT_eq] at htry_end
        rw [htry_end] at hT_inp_y
        simp [hy_eq] at hT_inp_y
      have hstep := try_.step_at (1 + k) (by omega)
      rcases hct : try_.cfg (1 + k) with ⟨q, inp, stk⟩
      rw [hct] at hne_st hs hstep
      dsimp only at hne_st hs
      simp only [List.map_nil, List.nil_append] at hs
      rw [hs] at hstep
      simp only [DPDA.step?] at hstep
      cases he : M.transition q none none with
      | some mv => exact absurd rfl (toBinPush_sentinel M₀ hne_st he).1
      | none =>
        rw [he] at hstep
        cases inp with
        | nil => simp at hstep
        | cons a rest =>
          cases ha : M.transition q none (some a) with
          | none => simp [ha] at hstep
          | some mv => exact absurd rfl (toBinPush_sentinel M₀ hne_st ha).1
    | cons γ tail =>
      rw [RunTrace.ht_eq, hs]; simp
  let H_T := try_.ht T
  have hH_ge2 : 2 ≤ H_T := hht_ge2 T hT_pos le_rfl
  have htry1_ht : try_.ht 1 = 2 := by rw [RunTrace.ht_eq, htry1]; rfl
  -- Define last-hit times u_d for d ∈ {2 .. H_T}
  have hu_ex : ∀ d, 2 ≤ d → d ≤ H_T →
      ∃ u, 1 ≤ u ∧ u ≤ T ∧ try_.ht u = d ∧ ∀ t, u < t → t ≤ T → d < try_.ht t :=
    fun d h1 h2 => try_.exists_last_hit hbin hT_pos (by omega) (by omega) h2
  choose uf huf using fun d : { d : ℕ // 2 ≤ d ∧ d ≤ H_T } => hu_ex d.1 d.2.1 d.2.2
  -- Helper: from IsExcPump on [a, b] ⊆ [1, T], derive Conclusion 3!
  have hconc3_of_pump : ∀ a b, 1 ≤ a → a ≤ b → b ≤ T →
      IsExcPump try_ a b (excBound P (P₂ + 1)) →
      ∃ x₁ x₂ x₃ x₄ x₅ : List α,
        x = x₁ ++ x₂ ++ x₃ ++ x₄ ++ x₅ ∧
        1 ≤ (x₂ ++ x₄).length ∧
        (x₂ ++ x₃ ++ x₄).length ≤ n ∧
        ∀ i : ℕ,
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ x₅ ++ y ∈ L ∧
          x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ x₅ ++ z ∈ L := by
    intro a b ha hab hbT hpump_all
    rw [isExcPump_iff] at hpump_all
    obtain ⟨s₁, s₂, t₂, t₁, h1, h2, h3, h4, h5, hpos2, hlen2, hpump⟩ := hpump_all
    have hx_eq : try_.seg 0 T = x := by
      have happ := try_.seg_append_input (Nat.zero_le T) (by omega)
      rw [htry0, DPDA.initial, hT_inp_y] at happ
      exact List.append_cancel_right happ
    let x₁ := try_.seg 0 s₁
    let x₂ := try_.seg s₁ s₂
    let x₃ := try_.seg s₂ t₂
    let x₄ := try_.seg t₂ t₁
    let x₅ := try_.seg t₁ T
    have hsplit : x = x₁ ++ x₂ ++ x₃ ++ x₄ ++ x₅ := by
      rw [← hx_eq, try_.seg_append (by omega) h2 (by omega),
        try_.seg_append (by omega) h3 (by omega),
        try_.seg_append (by omega) h4 (by omega),
        try_.seg_append (by omega) (by omega) (by omega)]
    have h234 : x₂ ++ x₃ ++ x₄ = try_.seg s₁ t₁ := by
      rw [try_.seg_append h2 h3 (by omega), try_.seg_append (le_trans h2 h3) h4 (by omega)]
    have hlen_n : (x₂ ++ x₃ ++ x₄).length ≤ n := by
      rw [h234]
      have hK1 : 1 ≤ K_stack := by omega
      have hle2 : 1 * (excBound P (P₂ + 1) + 1) ≤ K_stack * (excBound P (P₂ + 1) + 1) :=
        Nat.mul_le_mul_right _ hK1
      omega
    refine ⟨x₁, x₂, x₃, x₄, x₅, hsplit,
      by dsimp only [x₂, x₄]; simp only [List.length_append]; omega, hlen_n, fun i => ?_⟩
    have hpre : ∀ rem : List α,
        dpdaRun M s₁ (M.initial (x₁ ++ rem)) =
          some ⟨(try_.cfg s₁).state, rem, (try_.cfg s₁).stack⟩ := by
      intro rem
      have hsub := try_.run_sub (Nat.zero_le s₁) (by omega)
      have hcfg0_eq : (⟨M.start, (try_.cfg 0).input, [M.bottom]⟩ : DPDA.Config Q α Γ₁) =
          try_.cfg 0 := by
        rw [htry0]; rfl
      have hdrop : dpdaRun M s₁ ⟨M.start, x₁, [M.bottom]⟩ =
          some ⟨(try_.cfg s₁).state, [], (try_.cfg s₁).stack⟩ := by
        have h1' : dpdaRun M s₁ ⟨M.start, x₁ ++ (try_.cfg s₁).input, [M.bottom] ++ []⟩ =
            some ⟨(try_.cfg s₁).state, (try_.cfg s₁).input, (try_.cfg s₁).stack⟩ := by
          rw [try_.seg_append_input (Nat.zero_le s₁) (by omega), List.append_nil, hcfg0_eq]
          simpa using hsub
        obtain ⟨top', htop', hrun'⟩ := dpdaRun_drop_suffix h1' (fun j hj c hc => by
          rw [List.length_nil]
          have h0 : dpdaRun M j (try_.cfg 0) = some (try_.cfg j) := by
            simpa using try_.run_sub (Nat.zero_le j) (by omega)
          rw [try_.seg_append_input (Nat.zero_le s₁) (by omega), List.append_nil, hcfg0_eq] at hc
          have heq : c = try_.cfg j := Option.some.inj (hc.symm.trans h0)
          subst heq
          cases j with
          | zero => rw [htry0]; simp [DPDA.initial]
          | succ j' =>
            have := hht_ge2 (j' + 1) (Nat.succ_pos j') (by omega)
            rw [RunTrace.ht_eq] at this; omega)
        rw [List.append_nil] at htop'
        rw [← htop'] at hrun'
        exact hrun'
      simpa [DPDA.initial] using dpdaRun_append_invariant (suf := rem) (bot := []) hdrop
    have hsuf_T : ∀ rem : List α,
        dpdaRun M (T - t₁) ⟨(try_.cfg t₁).state, x₅ ++ rem, (try_.cfg t₁).stack⟩ =
          some ⟨(try_.cfg T).state, rem, (try_.cfg T).stack⟩ := by
      intro rem
      obtain ⟨top', htop', hrun'⟩ := try_.run_above_bot (by omega : t₁ ≤ T) (by omega)
        (top := (try_.cfg t₁).stack) (bot := []) (List.append_nil _).symm
        (fun t ht1 ht2 => by have := hht_ge2 t (by omega) (by omega); simp; omega)
      rw [List.append_nil] at htop'
      rw [← htop'] at hrun'
      simpa using dpdaRun_append_invariant (suf := rem) (bot := []) hrun'
    have hrun_to_T : ∀ rem : List α, ∃ k,
        dpdaRun M k (M.initial (x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
          (List.replicate i x₄).flatten ++ x₅ ++ rem)) =
        some ⟨(try_.cfg T).state, rem, (try_.cfg T).stack⟩ := by
      intro rem
      obtain ⟨k_mid, hk_mid⟩ := hpump i (x₅ ++ rem)
      refine ⟨s₁ + k_mid + (T - t₁), ?_⟩
      rw [dpdaRun_add, dpdaRun_add]
      have hp1 := hpre ((List.replicate i x₂).flatten ++ x₃ ++
        (List.replicate i x₄).flatten ++ x₅ ++ rem)
      rw [show x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++
          (List.replicate i x₄).flatten ++ x₅ ++ rem =
          x₁ ++ ((List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ x₅ ++ rem) by simp [List.append_assoc],
        hp1, Option.bind_some]
      rw [show (List.replicate i x₂).flatten ++ x₃ ++
          (List.replicate i x₄).flatten ++ x₅ ++ rem =
          (List.replicate i x₂).flatten ++ x₃ ++
            (List.replicate i x₄).flatten ++ (x₅ ++ rem) by simp [List.append_assoc],
        hk_mid, Option.bind_some, hsuf_T rem]
    constructor
    · rw [← hlang, Acceptor.mem_language, DPDA.accepts_iff]
      obtain ⟨k, hk⟩ := hrun_to_T y
      have htail_y := try_.run_sub hT_le (by omega)
      rw [htry_end] at htail_y
      have hcfgT : ⟨(try_.cfg T).state, y, (try_.cfg T).stack⟩ = try_.cfg T := by
        cases hc : try_.cfg T; simp only [← hT_inp_y, hc]
      rw [hcfgT] at hk
      exact ⟨qf_y, hqfy, sf_y,
        dpdaSteps_of_run (by rw [dpdaRun_add, hk, Option.bind_some, htail_y])⟩
    · rw [← hlang, Acceptor.mem_language, DPDA.accepts_iff]
      obtain ⟨k, hk⟩ := hrun_to_T z
      have htail_z := trz_.run_sub hT_le_Tz (by omega)
      rw [htrz_end, htrz_T] at htail_z
      exact ⟨qf_z, hqfz, sf_z,
        dpdaSteps_of_run (by rw [dpdaRun_add, hk, Option.bind_some, htail_z])⟩
  have htry_end_inp : (try_.cfg try_.len).input = [] := by rw [htry_len, htry_end]
  have hT_inp_ne : (try_.cfg T).input ≠ [] := by rw [hT_inp_y, hy_eq]; simp
  have h_inp_ne_of_le_T : ∀ t ≤ T, (try_.cfg t).input ≠ [] := by
    intro t ht hnil
    have hle := dpdaRun_input_length_le (try_.run_sub ht (by omega))
    rw [hnil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
    exact hT_inp_ne hle
  -- Case A1: excursion [1, u_2] is large
  let u2 := uf ⟨2, le_rfl, hH_ge2⟩
  have hu2 := huf ⟨2, le_rfl, hH_ge2⟩
  by_cases hE2 : excBound P P₂ < (try_.seg 1 u2).length
  · left
    exact hconc3_of_pump 1 u2 le_rfl hu2.1 hu2.2.1
      (excursion_pump_of_large hbin try_ htry_end_inp (u2 - 1) 1 u2 2 rfl hu2.1
        (by omega) (by omega) htry1_ht hu2.2.2.1
        (fun t ht1 ht2 => hht_ge2 t ht1 (by omega)) (h_inp_ne_of_le_T u2 hu2.2.1) hE2)
  -- Case A2: some excursion [u_d + 1, u_{d+1}] (2 ≤ d < H_T) is large
  by_cases hEd : ∃ d, ∃ hd1 : 2 ≤ d, ∃ hd2 : d + 1 ≤ H_T,
      excBound P P₂ < (try_.seg (uf ⟨d, hd1, by omega⟩ + 1) (uf ⟨d + 1, by omega, hd2⟩)).length
  · left
    obtain ⟨d, hd1, hd2, hbig⟩ := hEd
    let d0 : { k : ℕ // 2 ≤ k ∧ k ≤ H_T } := ⟨d, hd1, by omega⟩
    let d1 : { k : ℕ // 2 ≤ k ∧ k ≤ H_T } := ⟨d + 1, by omega, hd2⟩
    let ud := uf d0
    let ud1 := uf d1
    have hud := huf d0
    have hud1 := huf d1
    change 1 ≤ ud ∧ ud ≤ T ∧ try_.ht ud = d ∧ ∀ t, ud < t → t ≤ T → d < try_.ht t at hud
    change 1 ≤ ud1 ∧ ud1 ≤ T ∧ try_.ht ud1 = d + 1 ∧
      ∀ t, ud1 < t → t ≤ T → d + 1 < try_.ht t at hud1
    change excBound P P₂ < (try_.seg (ud + 1) ud1).length at hbig
    have hlt_u : ud < ud1 := by
      by_contra hge
      have hle : ud1 ≤ ud := Nat.le_of_not_lt hge
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hud1.2.2.2 ud hlt hud.2.1; omega
      · have h1 := hud.2.2.1; have h2 := hud1.2.2.1; rw [heq] at h2; omega
    have hht_start : try_.ht (ud + 1) = d + 1 := by
      have h1 := hud.2.2.2 (ud + 1) (by omega) (by omega)
      have h2 := (binPush_step_height hbin (try_.step_at ud (by omega))).2.1
      rw [← RunTrace.ht_eq, ← RunTrace.ht_eq] at h2
      omega
    exact hconc3_of_pump (ud + 1) ud1 (by omega) (by omega) hud1.2.1
      (excursion_pump_of_large hbin try_ htry_end_inp _ (ud + 1) ud1 (d + 1) rfl (by omega)
        (by omega) (by omega) hht_start hud1.2.2.1
        (fun t ht1 ht2 => by have := hud.2.2.2 t (by omega) (by omega); omega)
        (h_inp_ne_of_le_T ud1 hud1.2.1) hbig)
  -- Case B: EVERY excursion has length ≤ excBound P P₂ → Conclusion 4!
  right
  push Not at hE2 hEd
  have hu_strict : ∀ (d₁ d₂ : { d : ℕ // 2 ≤ d ∧ d ≤ H_T }), d₁.1 < d₂.1 → uf d₁ < uf d₂ := by
    intro d₁ d₂ hlt
    have h1 := huf d₁
    have h2 := huf d₂
    by_contra hge
    have hle : uf d₂ ≤ uf d₁ := Nat.le_of_not_lt hge
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · have := h2.2.2.2 (uf d₁) hlt' h1.2.1; omega
    · have hht1 := h1.2.2.1; have hht2 := h2.2.2.1; rw [heq'] at hht2; omega
  have hu_HT : uf ⟨H_T, hH_ge2, le_rfl⟩ = T := by
    have h := huf ⟨H_T, hH_ge2, le_rfl⟩
    by_contra hne
    have hlt : uf ⟨H_T, hH_ge2, le_rfl⟩ < T := lt_of_le_of_ne h.2.1 hne
    have := h.2.2.2 T hlt le_rfl
    change H_T < H_T at this
    omega
  -- Upper bound on `seg (uf d) T` for any d ∈ [2, H_T]: at most `(H_T - d) * (excBound P P₂ + 1)`
  have hseg_tail : ∀ d (hd1 : 2 ≤ d) (hd2 : d ≤ H_T),
      (try_.seg (uf ⟨d, hd1, hd2⟩) T).length ≤ (H_T - d) * (excBound P P₂ + 1) := by
    intro d hd1 hd2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd2
    induction m generalizing d with
    | zero =>
      have hdH : d = H_T := by omega
      subst hdH
      rw [hu_HT, try_.seg_self]
      simp
    | succ m ih =>
      have hdm : d + 1 ≤ H_T := by omega
      have hih := ih (d + 1) (by omega) hdm (by omega)
      have hud := huf ⟨d, hd1, hd2⟩
      have hud1 := huf ⟨d + 1, by omega, hdm⟩
      have hlt_u := hu_strict ⟨d, hd1, hd2⟩ ⟨d + 1, by omega, hdm⟩ (Nat.lt_succ_self d)
      have hs1 := try_.seg_step_le (t := uf ⟨d, hd1, hd2⟩) (by omega)
      have hE := hEd d hd1 hdm
      have happ1 := try_.seg_append (by omega : uf ⟨d, hd1, hd2⟩ ≤ uf ⟨d, hd1, hd2⟩ + 1)
        (by omega : uf ⟨d, hd1, hd2⟩ + 1 ≤ uf ⟨d + 1, by omega, hdm⟩) (by omega)
      have happ2 := try_.seg_append (Nat.le_of_lt hlt_u) hud1.2.1 (by omega)
      have hl1 := congrArg List.length happ1
      have hl2 := congrArg List.length happ2
      rw [List.length_append] at hl1 hl2
      have hmul : (H_T - d) * (excBound P P₂ + 1) =
          (H_T - (d + 1)) * (excBound P P₂ + 1) + (excBound P P₂ + 1) := by
        have : H_T - d = (H_T - (d + 1)) + 1 := by omega
        rw [this, Nat.succ_mul]
      omega
  -- Consequently, H_T ≥ K_stack + 2!
  have hH_big : K_stack + 2 ≤ H_T := by
    have hx_eq : try_.seg 0 T = x := by
      have happ := try_.seg_append_input (Nat.zero_le T) (by omega)
      rw [htry0, DPDA.initial, hT_inp_y] at happ
      exact List.append_cancel_right happ
    have h01 : (try_.seg 0 1).length = 0 := by
      rw [try_.seg_length (Nat.zero_le 1) (by omega), htry0, htry1, DPDA.initial, Nat.sub_self]
    have happ1 := try_.seg_append (Nat.zero_le 1) hu2.1 (by omega)
    have happ2 := try_.seg_append (le_trans (Nat.zero_le 1) hu2.1) hu2.2.1 (by omega)
    have hl1 := congrArg List.length happ1
    have hl2 := congrArg List.length happ2
    rw [List.length_append] at hl1 hl2
    have htail2 : (try_.seg u2 T).length ≤ (H_T - 2) * (excBound P P₂ + 1) :=
      hseg_tail 2 le_rfl hH_ge2
    have hx_le : x.length ≤ (H_T - 1) * (excBound P P₂ + 1) := by
      rw [← hx_eq]
      have hmul : (H_T - 1) * (excBound P P₂ + 1) =
          (H_T - 2) * (excBound P P₂ + 1) + (excBound P P₂ + 1) := by
        have : H_T - 1 = (H_T - 2) + 1 := by omega
        rw [this, Nat.succ_mul]
      dsimp only [u2] at htail2 hE2
      omega
    have hmono := excBound_mono hP_pos (by omega : P₂ ≤ P₂ + 1)
    have hle_n : (H_T - 1) * (excBound P P₂ + 1) ≤ (H_T - 1) * (excBound P (P₂ + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    by_contra hlt_H
    have hH1 : H_T - 1 ≤ K_stack := by omega
    have := Nat.mul_le_mul_right (excBound P (P₂ + 1) + 1) hH1
    omega
  -- Pigeonhole on the top K_stack levels: d(i) = H_T - K_stack + i.val for i : Fin K_stack
  let lvl (i : Fin K_stack) : { d : ℕ // 2 ≤ d ∧ d ≤ H_T } :=
    ⟨H_T - K_stack + i.val, by omega, by omega⟩
  have hlvl_lt : ∀ i : Fin K_stack, (lvl i).1 < H_T := fun i => by simp [lvl]; omega
  -- For each i, compute γ_pre(i), β_bot(i), r^y(i), r^z(i)!
  have hpush_i : ∀ i : Fin K_stack,
      ∃ γ γ_top β tail top_T,
        (try_.cfg (uf (lvl i))).stack = γ :: tail ∧
        tail.length + 1 = (lvl i).1 ∧
        (try_.cfg (uf (lvl i) + 1)).stack = γ_top :: β :: tail ∧
        (try_.cfg T).stack = top_T ++ β :: tail ∧
        top_T.length = H_T - (lvl i).1 := by
    intro i
    have hlt_u : uf (lvl i) < T := by
      rw [← hu_HT]; exact hu_strict (lvl i) ⟨H_T, hH_ge2, le_rfl⟩ (hlvl_lt i)
    have hui := huf (lvl i)
    have h := try_.last_hit_push_bottom hbin hlt_u (by omega) (fun t ht1 ht2 => by
      have := hui.2.2.2 t ht1 ht2; rw [hui.2.2.1]; exact this)
    simpa [hui.2.2.1, H_T] using h
  choose γ_pre γ_top β_bot tail_i top_Ti hpush_spec using hpush_i
  -- First-hit after T on try_ (resp. trz_) for level (lvl i).1
  let hitY (i : Fin K_stack) : Option Q :=
    if h : ∃ t, T ≤ t ∧ t ≤ Ty ∧ try_.ht t = (lvl i).1 then
      some (try_.cfg (Nat.find h)).state
    else none
  let hitZ (i : Fin K_stack) : Option Q :=
    if h : ∃ t, T ≤ t ∧ t ≤ Tz ∧ trz_.ht t = (lvl i).1 then
      some (trz_.cfg (Nat.find h)).state
    else none
  let sig : Fin K_stack → Q × Γ₁ × Γ₁ × Option Q × Option Q := fun i =>
    ((try_.cfg (uf (lvl i))).state, γ_pre i, β_bot i, hitY i, hitZ i)
  have hcard : Fintype.card (Q × Γ₁ × Γ₁ × Option Q × Option Q) < Fintype.card (Fin K_stack) := by
    simp [K_stack, Nat.mul_assoc]
  obtain ⟨i, j, hij, hsigeq⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hsigeq.symm (by omega)
  let d₁ := lvl i
  let d₂ := lvl j
  have hd12 : d₁.1 < d₂.1 := by simp [d₁, d₂, lvl]; omega
  let u₁ := uf d₁
  let u₂ := uf d₂
  have hu1 : 1 ≤ u₁ ∧ u₁ ≤ T ∧ try_.ht u₁ = d₁.1 ∧ ∀ t, u₁ < t → t ≤ T → d₁.1 < try_.ht t :=
    huf d₁
  have hu2' : 1 ≤ u₂ ∧ u₂ ≤ T ∧ try_.ht u₂ = d₂.1 ∧ ∀ t, u₂ < t → t ≤ T → d₂.1 < try_.ht t :=
    huf d₂
  have hu12 : u₁ < u₂ := hu_strict d₁ d₂ hd12
  have hu2T : u₂ < T := by rw [← hu_HT]; exact hu_strict d₂ ⟨H_T, hH_ge2, le_rfl⟩ (hlvl_lt j)
  have hq_eq : (try_.cfg u₁).state = (try_.cfg u₂).state := congrArg Prod.fst hsigeq
  have hγ_eq : γ_pre i = γ_pre j := congrArg (fun p => p.2.1) hsigeq
  have hβ_eq : β_bot i = β_bot j := congrArg (fun p => p.2.2.1) hsigeq
  have hy_eq_opt : hitY i = hitY j := congrArg (fun p => p.2.2.2.1) hsigeq
  have hz_eq_opt : hitZ i = hitZ j := congrArg (fun p => p.2.2.2.2) hsigeq
  -- Stack structure at u₁, u₂, T
  have hpi := hpush_spec i
  have hpj := hpush_spec j
  let γ := γ_pre i
  let β := β_bot i
  let S := tail_i i
  change (try_.cfg u₁).stack = γ :: S ∧ S.length + 1 = d₁.1 ∧
    (try_.cfg (u₁ + 1)).stack = γ_top i :: β :: S ∧
    (try_.cfg T).stack = top_Ti i ++ β :: S ∧ (top_Ti i).length = H_T - d₁.1 at hpi
  change (try_.cfg u₂).stack = γ_pre j :: tail_i j ∧ (tail_i j).length + 1 = d₂.1 ∧
    (try_.cfg (u₂ + 1)).stack = γ_top j :: β_bot j :: tail_i j ∧
    (try_.cfg T).stack = top_Ti j ++ β_bot j :: tail_i j ∧ (top_Ti j).length = H_T - d₂.1 at hpj
  -- From u₁ + 1 to u₂, stack stays > d₁.1, so `(try_.cfg u₂).stack = top_12 ++ β :: S`
  obtain ⟨top_12, hstku2_12, _⟩ := try_.run_above_bot (by omega : u₁ + 1 ≤ u₂) (by omega)
    (top := [γ_top i]) (bot := β :: S) hpi.2.2.1
    (fun t ht1 ht2 => by
      have := hu1.2.2.2 t (by omega) (by omega)
      have hS := hpi.2.1
      simp only [List.length_cons]; omega)
  have htop_12_len : top_12.length = d₂.1 - d₁.1 := by
    have := congrArg List.length hstku2_12
    rw [List.length_append, List.length_cons] at this
    have hht2 : (try_.cfg u₂).stack.length = d₂.1 := (RunTrace.ht_eq try_ u₂).symm.trans hu2'.2.2.1
    have hS := hpi.2.1
    omega
  cases top_12 with
  | nil => simp at htop_12_len; omega
  | cons γ' Δ =>
    have hγγ' : γ = γ' := by
      have h1 := hpj.1
      rw [hstku2_12] at h1
      exact hγ_eq.trans (List.cons.inj h1).1.symm
    subst hγγ'
    have htail_j : tail_i j = Δ ++ β :: S := by
      have h1 := hpj.1
      rw [hstku2_12] at h1
      exact (List.cons.inj h1).2.symm
    -- Extract x₁, x₂, x₃!
    have hx_eq : try_.seg 0 T = x := by
      have happ := try_.seg_append_input (Nat.zero_le T) (by omega)
      rw [htry0, DPDA.initial, hT_inp_y] at happ
      exact List.append_cancel_right happ
    let x₁ := try_.seg 0 u₁
    let x₂ := try_.seg u₁ u₂
    let x₃ := try_.seg u₂ T
    have hx_split : x = x₁ ++ x₂ ++ x₃ := by
      rw [← hx_eq, try_.seg_append (Nat.zero_le u₁) (Nat.le_of_lt hu12) (by omega),
        try_.seg_append (le_trans (Nat.zero_le u₁) (Nat.le_of_lt hu12)) hu2'.2.1 (by omega)]
    have hx23_le : (x₂ ++ x₃).length ≤ n := by
      rw [try_.seg_append (Nat.le_of_lt hu12) hu2'.2.1 (by omega)]
      have htail : (try_.seg u₁ T).length ≤ (H_T - d₁.1) * (excBound P P₂ + 1) :=
        hseg_tail d₁.1 d₁.2.1 d₁.2.2
      have h1 : H_T - d₁.1 ≤ K_stack := by simp [d₁, lvl]; omega
      have h2 := excBound_mono hP_pos (by omega : P₂ ≤ P₂ + 1)
      exact le_trans htail (Nat.mul_le_mul h1 (by omega))
    -- Modular sub-runs for x₁, x₂, x₃!
    -- x₂: u₁ → u₂ takes `[γ] ↦ γ :: (Δ ++ [β])`
    obtain ⟨top_x2, hstkx2, hx2_run⟩ := try_.run_above_bot (Nat.le_of_lt hu12) (by omega)
      (top := [γ]) (bot := S) hpi.1
      (fun t ht1 ht2 => by
        by_cases heq : t = u₁
        · subst heq; have hS := hpi.2.1; have hu1_ht := hu1.2.2.1; omega
        · have := hu1.2.2.2 t (by omega) (by omega); have hS := hpi.2.1; omega)
    have htop_x2_eq : top_x2 = γ :: (Δ ++ [β]) := by
      rw [hstku2_12] at hstkx2
      have hrew : γ :: Δ ++ β :: S = (γ :: (Δ ++ [β])) ++ S := by simp [List.append_assoc]
      rw [hrew] at hstkx2
      exact List.append_cancel_right hstkx2.symm
    rw [htop_x2_eq, ← hq_eq] at hx2_run
    -- `1 ≤ x₂.length` by DPDA determinism!
    have hx2_pos : 1 ≤ x₂.length := by
      by_contra h0
      have hnil : x₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hx2_run' : dpdaRun M (u₂ - u₁) ⟨(try_.cfg u₁).state, x₂, [γ]⟩ =
          some ⟨(try_.cfg u₁).state, [], γ :: (Δ ++ [β])⟩ := hx2_run
      rw [hnil] at hx2_run'
      have hsuf_ne : (try_.cfg u₁).input ≠ [] := h_inp_ne_of_le_T u₁ hu1.2.1
      have hto_end : dpdaRun M (Ty - u₁) ⟨(try_.cfg u₁).state, (try_.cfg u₁).input, γ :: S⟩ =
          some ⟨(try_.cfg Ty).state, [], (try_.cfg Ty).stack⟩ := by
        have hend_inp : (try_.cfg Ty).input = [] := by rw [htry_end]
        rw [← hend_inp, ← hpi.1]
        exact try_.run_sub (by omega) (by omega)
      exact dpda_no_eps_push_cycle (extra := Δ ++ [β]) (Nat.sub_pos_of_lt hu12) hsuf_ne hx2_run'
        (Ty - u₁) (try_.cfg Ty).state (try_.cfg Ty).stack hto_end
    -- x₃: u₂ → T takes `[γ] ↦ top_Tj ++ [β]`
    have hu2_stk : (try_.cfg u₂).stack = [γ] ++ (Δ ++ β :: S) := by
      have h1 := hpj.1
      rw [← hγ_eq, htail_j] at h1
      exact h1
    obtain ⟨top_x3, hstkx3, hx3_run⟩ := try_.run_above_bot (Nat.le_of_lt hu2T) (by omega)
      (top := [γ]) (bot := Δ ++ β :: S) hu2_stk
      (fun t ht1 ht2 => by
        have hlen_bot : (Δ ++ β :: S).length + 1 = d₂.1 := by
          rw [← htail_j]; exact hpj.2.1
        by_cases heq : t = u₂
        · subst heq; have hu2_ht := hu2'.2.2.1; omega
        · have := hu2'.2.2.2 t (by omega) (by omega); omega)
    have htop_x3_eq : top_x3 = top_Ti j ++ [β] := by
      have hTstk := hpj.2.2.2.1
      rw [htail_j, ← hβ_eq] at hTstk
      rw [hTstk] at hstkx3
      have hrew : top_Ti j ++ β :: (Δ ++ β :: S) = (top_Ti j ++ [β]) ++ (Δ ++ β :: S) := by
        simp [List.append_assoc]
      rw [hrew] at hstkx3
      exact List.append_cancel_right hstkx3.symm
    rw [htop_x3_eq, ← hq_eq] at hx3_run
    -- Prefix 0 → u₁
    have hx1_run : ∀ rem : List α,
        dpdaRun M u₁ (M.initial (x₁ ++ rem)) = some ⟨(try_.cfg u₁).state, rem, γ :: S⟩ := by
      intro rem
      have hcfg0_eq : (⟨M.start, (try_.cfg 0).input, [M.bottom]⟩ : DPDA.Config Q α Γ₁) =
          try_.cfg 0 := by
        rw [htry0]; rfl
      have h1' : dpdaRun M u₁ ⟨M.start, x₁ ++ (try_.cfg u₁).input, [M.bottom] ++ []⟩ =
          some ⟨(try_.cfg u₁).state, (try_.cfg u₁).input, γ :: S⟩ := by
        rw [try_.seg_append_input (Nat.zero_le u₁) (by omega), List.append_nil, ← hpi.1, hcfg0_eq]
        simpa using try_.run_sub (Nat.zero_le u₁) (by omega)
      obtain ⟨top', htop', hrun'⟩ := dpdaRun_drop_suffix h1' (fun m hm c hc => by
        rw [List.length_nil]
        have h0 : dpdaRun M m (try_.cfg 0) = some (try_.cfg m) := by
          simpa using try_.run_sub (Nat.zero_le m) (by omega)
        rw [try_.seg_append_input (Nat.zero_le u₁) (by omega), List.append_nil, hcfg0_eq] at hc
        have heq : c = try_.cfg m := Option.some.inj (hc.symm.trans h0)
        subst heq
        cases m with
        | zero => rw [htry0]; simp [DPDA.initial]
        | succ m' =>
          have := hht_ge2 (m' + 1) (Nat.succ_pos m') (by omega)
          rw [RunTrace.ht_eq] at this; omega)
      rw [List.append_nil] at htop'
      rw [← htop'] at hrun'
      simpa [DPDA.initial] using dpdaRun_append_invariant (suf := rem) (bot := []) hrun'
    -- Combined run on `x₁ ++ x₂^i ++ x₃ ++ rem` reaches `top_Ti j ++ (β :: Δ)^i ++ β :: S`!
    have hx_pump : ∀ (i : ℕ) (rem : List α), ∃ k,
        dpdaRun M k (M.initial (x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++ rem)) =
        some ⟨(try_.cfg T).state, rem,
          top_Ti j ++ ((List.replicate i (β :: Δ)).flatten ++ β :: S)⟩ := by
      intro i rem
      refine ⟨u₁ + i * (u₂ - u₁) + (T - u₂), ?_⟩
      rw [dpdaRun_add, dpdaRun_add]
      have hp1 := hx1_run ((List.replicate i x₂).flatten ++ x₃ ++ rem)
      have hp2 := dpdaRun_iter_push hx2_run i (x₃ ++ rem) S
      have hp3 := dpdaRun_append_invariant (suf := rem)
        (bot := (List.replicate i (Δ ++ [β])).flatten ++ S) hx3_run
      rw [show x₁ ++ (List.replicate i x₂).flatten ++ x₃ ++ rem =
          x₁ ++ ((List.replicate i x₂).flatten ++ x₃ ++ rem) by simp [List.append_assoc],
        hp1, Option.bind_some]
      rw [show (List.replicate i x₂).flatten ++ x₃ ++ rem =
          (List.replicate i x₂).flatten ++ (x₃ ++ rem) by simp [List.append_assoc],
        hp2, Option.bind_some]
      change dpdaRun M (T - u₂) ⟨(try_.cfg u₁).state, x₃ ++ rem,
        [γ] ++ ((List.replicate i (Δ ++ [β])).flatten ++ S)⟩ = _
      rw [hp3, List.nil_append, List.append_assoc, List.singleton_append,
        cons_flatten_append_eq β Δ S i]
    -- Unified tail-pumping helper (used once for `y` on `try_`, once for `z` on `trz_`)!
    have htail_pump : ∀ (tr : RunTrace M) (w_tail : List α) (qf : Q) (sf : List Γ₁),
        T ≤ tr.len →
        tr.cfg T = ⟨(try_.cfg T).state, w_tail, (try_.cfg T).stack⟩ →
        tr.cfg tr.len = ⟨qf, [], sf⟩ →
        qf ∈ M.accept →
        ((if h : ∃ t, T ≤ t ∧ t ≤ tr.len ∧ tr.ht t = d₁.1 then some (tr.cfg (Nat.find h)).state
          else none) =
         (if h : ∃ t, T ≤ t ∧ t ≤ tr.len ∧ tr.ht t = d₂.1 then some (tr.cfg (Nat.find h)).state
          else none)) →
        ∃ w₁ w₂ w₃ : List α, w_tail = w₁ ++ w₂ ++ w₃ ∧
          ∀ i : ℕ, ∃ k sf',
            dpdaRun M k ⟨(try_.cfg T).state,
              w₁ ++ (List.replicate i w₂).flatten ++ w₃,
              top_Ti j ++ ((List.replicate i (β :: Δ)).flatten ++ β :: S)⟩ =
            some ⟨qf, [], sf'⟩ := by
      intro tr w_tail qf sf hT_tr htrT htr_end _ hhit_eq
      have hstkT : (tr.cfg T).stack = top_Ti j ++ (β :: Δ ++ β :: S) := by
        have := hpj.2.2.2.1
        rw [htail_j, ← hβ_eq] at this
        simpa [htrT, List.append_assoc] using this
      have hhtT : tr.ht T = H_T := by rw [RunTrace.ht_eq, htrT, ← RunTrace.ht_eq]
      by_cases h2 : ∃ t, T ≤ t ∧ t ≤ tr.len ∧ tr.ht t = d₂.1
      · have h1 : ∃ t, T ≤ t ∧ t ≤ tr.len ∧ tr.ht t = d₁.1 := by
          by_contra h1'
          simp [h1', h2] at hhit_eq
        simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hhit_eq
        let v₁ := Nat.find h1
        let v₂ := Nat.find h2
        have hv1 : T ≤ v₁ ∧ v₁ ≤ tr.len ∧ tr.ht v₁ = d₁.1 := Nat.find_spec h1
        have hv2 : T ≤ v₂ ∧ v₂ ≤ tr.len ∧ tr.ht v₂ = d₂.1 := Nat.find_spec h2
        have hv2_first : ∀ t, T ≤ t → t < v₂ → d₂.1 < tr.ht t := by
          intro t ht1 ht2
          by_contra hle
          obtain ⟨w, hw1, hw2, hwd⟩ := tr.exists_hit_down hbin ht1 (by omega)
            (Nat.le_of_not_lt hle) (by rw [hhtT]; exact d₂.2.2)
          have hmin := Nat.find_min h2 (show w < v₂ by omega)
          exact hmin ⟨hw1, by omega, hwd⟩
        have hv1_first : ∀ t, T ≤ t → t < v₁ → d₁.1 < tr.ht t := by
          intro t ht1 ht2
          by_contra hle
          obtain ⟨w, hw1, hw2, hwd⟩ := tr.exists_hit_down hbin ht1 (by omega)
            (Nat.le_of_not_lt hle) (by rw [hhtT]; exact d₁.2.2)
          have hmin := Nat.find_min h1 (show w < v₁ by omega)
          exact hmin ⟨hw1, by omega, hwd⟩
        have hv2_lt_v1 : v₂ < v₁ := by
          by_contra hge
          have hle : v₁ ≤ v₂ := Nat.le_of_not_lt hge
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · have := hv2_first v₁ hv1.1 hlt'; omega
          · have h1' := hv1.2.2; have h2' := hv2.2.2; rw [heq'] at h1'; omega
        obtain ⟨top_v2, hstkv2, hw1_run⟩ := tr.run_above_bot hv2.1 hv2.2.1
          (top := top_Ti j) (bot := β :: Δ ++ β :: S) hstkT
          (fun t ht1 ht2 => by
            have := hv2_first t ht1 ht2
            have hbl : (β :: Δ ++ β :: S).length = d₂.1 := by
              have := hpj.2.1; rw [htail_j] at this; simp at this ⊢; omega
            omega)
        have htop_v2_nil : top_v2 = [] := by
          have := congrArg List.length hstkv2
          have hbl : (β :: Δ ++ β :: S).length = d₂.1 := by
            have := hpj.2.1; rw [htail_j] at this; simp at this ⊢; omega
          rw [List.length_append, hbl] at this
          have hhtv2 : (tr.cfg v₂).stack.length = d₂.1 :=
            (RunTrace.ht_eq tr v₂).symm.trans hv2.2.2
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst htop_v2_nil
        simp only [List.nil_append] at hstkv2
        obtain ⟨top_v1, hstkv1, hw2_run⟩ := tr.run_above_bot (Nat.le_of_lt hv2_lt_v1) hv1.2.1
          (top := β :: Δ) (bot := β :: S) (by simpa [List.append_assoc] using hstkv2)
          (fun t ht1 ht2 => by
            have := hv1_first t (le_trans hv2.1 ht1) ht2
            have hbl : (β :: S).length = d₁.1 := by
              have := hpi.2.1; simp; omega
            omega)
        have htop_v1_nil : top_v1 = [] := by
          have := congrArg List.length hstkv1
          have hbl : (β :: S).length = d₁.1 := by have := hpi.2.1; simp; omega
          rw [List.length_append, hbl] at this
          have hhtv1 : (tr.cfg v₁).stack.length = d₁.1 :=
            (RunTrace.ht_eq tr v₁).symm.trans hv1.2.2
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst htop_v1_nil
        simp only [List.nil_append] at hstkv1
        rw [hhit_eq] at hw2_run
        let w₁ := tr.seg T v₂
        let w₂ := tr.seg v₂ v₁
        let w₃ := tr.seg v₁ tr.len
        have hw_split : w_tail = w₁ ++ w₂ ++ w₃ := by
          have hall := tr.seg_append_input hT_tr le_rfl
          simp only [htrT, htr_end, List.append_nil] at hall
          rw [← hall, tr.seg_append hv2.1 (Nat.le_of_lt hv2_lt_v1) hv1.2.1,
            tr.seg_append (le_trans hv2.1 (Nat.le_of_lt hv2_lt_v1)) hv1.2.1 le_rfl]
        have hw3_inp : (tr.cfg v₁).input = w₃ := by
          have := tr.seg_append_input hv1.2.1 le_rfl
          simp only [htr_end, List.append_nil] at this
          exact this.symm
        have hw3_run : dpdaRun M (tr.len - v₁) ⟨(tr.cfg v₂).state, w₃, β :: S⟩ =
            some ⟨qf, [], sf⟩ := by
          have := tr.run_sub hv1.2.1 le_rfl
          rw [htr_end] at this
          have hv1_cfg : tr.cfg v₁ = ⟨(tr.cfg v₂).state, w₃, β :: S⟩ := by
            cases hc : tr.cfg v₁
            have hst1 : (tr.cfg v₁).state = (tr.cfg v₂).state := hhit_eq
            simp only [hc] at hst1 hw3_inp hstkv1
            subst hst1 hw3_inp hstkv1; rfl
          rw [hv1_cfg] at this
          exact this
        refine ⟨w₁, w₂, w₃, hw_split, fun m => ⟨(v₂ - T) + m * (v₁ - v₂) + (tr.len - v₁), sf, ?_⟩⟩
        rw [dpdaRun_add, dpdaRun_add]
        have h1_step := dpdaRun_append_invariant (suf := (List.replicate m w₂).flatten ++ w₃)
          (bot := (List.replicate m (β :: Δ)).flatten ++ β :: S)
          (by simpa [htrT] using hw1_run)
        have h2_step : dpdaRun M (m * (v₁ - v₂))
            ⟨(tr.cfg v₂).state, (List.replicate m w₂).flatten ++ w₃,
              (List.replicate m (β :: Δ)).flatten ++ β :: S⟩ =
            some ⟨(tr.cfg v₂).state, w₃, β :: S⟩ :=
          dpdaRun_iter_pop hw2_run m w₃ (β :: S)
        rw [List.append_assoc, h1_step, Option.bind_some, List.nil_append, List.nil_append,
          h2_step, Option.bind_some, hw3_run]
      · have hstay : ∀ t, T ≤ t → t ≤ tr.len → d₂.1 < tr.ht t := by
          intro t ht1 ht2
          by_contra hle
          obtain ⟨w, hw1, hw2, hwd⟩ := tr.exists_hit_down hbin ht1 ht2
            (Nat.le_of_not_lt hle) (by rw [hhtT]; exact d₂.2.2)
          exact h2 ⟨w, hw1, by omega, hwd⟩
        obtain ⟨top_end, _, hw_run⟩ := tr.run_above_bot hT_tr le_rfl
          (top := top_Ti j) (bot := β :: Δ ++ β :: S) hstkT
          (fun t ht1 ht2 => by
            have := hstay t ht1 (Nat.le_of_lt ht2)
            have hbl : (β :: Δ ++ β :: S).length = d₂.1 := by
              have := hpj.2.1; rw [htail_j] at this; simp at this ⊢; omega
            omega)
        have hseg_all : tr.seg T tr.len = w_tail := by
          have := tr.seg_append_input hT_tr le_rfl
          simp only [htrT, htr_end, List.append_nil] at this
          exact this
        simp only [htrT, htr_end, hseg_all] at hw_run
        refine ⟨w_tail, [], [], by simp, fun m =>
          ⟨tr.len - T, top_end ++ ((List.replicate m (β :: Δ)).flatten ++ β :: S), ?_⟩⟩
        have hstep := dpdaRun_append_invariant (suf := [])
          (bot := (List.replicate m (β :: Δ)).flatten ++ β :: S) hw_run
        simpa [List.append_assoc] using hstep
    obtain ⟨y₁, y₂, y₃, hy_split, hy_pump⟩ := htail_pump try_ y qf_y sf_y (by omega)
      (by cases hc : try_.cfg T; simp only [← hT_inp_y, hc]) (by rw [htry_len]; exact htry_end)
      hqfy (by simpa [hitY, htry_len] using hy_eq_opt)
    obtain ⟨z₁, z₂, z₃, hz_split, hz_pump⟩ := htail_pump trz_ z qf_z sf_z (by omega)
      htrz_T (by rw [htrz_len]; exact htrz_end) hqfz (by simpa [hitZ, htrz_len] using hz_eq_opt)
    refine ⟨x₁, x₂, x₃, y₁, y₂, y₃, z₁, z₂, z₃, hx_split, hy_split, hz_split, hx2_pos, hx23_le,
      fun m => ⟨?_, ?_⟩⟩
    · rw [← hlang, Acceptor.mem_language, DPDA.accepts_iff]
      obtain ⟨kx, hkx⟩ := hx_pump m (y₁ ++ (List.replicate m y₂).flatten ++ y₃)
      obtain ⟨ky, sf', hky⟩ := hy_pump m
      exact ⟨qf_y, hqfy, sf', dpdaSteps_of_run (by
        rw [show x₁ ++ (List.replicate m x₂).flatten ++ x₃ ++
            y₁ ++ (List.replicate m y₂).flatten ++ y₃ =
            x₁ ++ (List.replicate m x₂).flatten ++ x₃ ++
              (y₁ ++ (List.replicate m y₂).flatten ++ y₃) by simp [List.append_assoc],
          dpdaRun_add, hkx, Option.bind_some, hky])⟩
    · rw [← hlang, Acceptor.mem_language, DPDA.accepts_iff]
      obtain ⟨kx, hkx⟩ := hx_pump m (z₁ ++ (List.replicate m z₂).flatten ++ z₃)
      obtain ⟨kz, sf', hkz⟩ := hz_pump m
      exact ⟨qf_z, hqfz, sf', dpdaSteps_of_run (by
        rw [show x₁ ++ (List.replicate m x₂).flatten ++ x₃ ++
            z₁ ++ (List.replicate m z₂).flatten ++ z₃ =
            x₁ ++ (List.replicate m x₂).flatten ++ x₃ ++
              (z₁ ++ (List.replicate m z₂).flatten ++ z₃) by simp [List.append_assoc],
          dpdaRun_add, hkx, Option.bind_some, hkz])⟩

/-! ### Application: `L_a = {u a v | |u| = |v|}` is not a DCFL (`main.tex:423-438`) -/

private theorem mem_langMiddleA_getElem_iff (w : List AB) :
    w ∈ langMiddleA ↔ ∃ k, ∃ h : w.length = 2 * k + 1, w[k]'(by omega) = .a := by
  rw [mem_langMiddleA_iff]
  constructor
  · rintro ⟨u, v, rfl, huv⟩
    refine ⟨u.length, by simp [huv]; omega, ?_⟩
    simp [List.append_assoc]
  · rintro ⟨k, hk, ha⟩
    refine ⟨w.take k, w.drop (k + 1), ?_, by simp [hk]; omega⟩
    have h1 : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have h2 : w.drop k = w[k]'(by omega) :: w.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    rw [h2, ha] at h1
    simpa [List.append_assoc] using h1

/-- **Theorem (`main.tex:423-438`)**: The middle-`a` language `L_a = {u a v | |u| = |v|}`
is not a deterministic context-free language (`Cslib.Language.IsDeterministicContextFree`). -/
theorem theorem_middleA_not_dcfl :
    ¬ Cslib.Language.IsDeterministicContextFree langMiddleA := by
  intro hdcfl
  obtain ⟨n, hpump⟩ := lemma_dcfl_pumping hdcfl
  let x : List AB := List.replicate (n + 2) .b ++ [.a] ++ List.replicate (n + 1) .b
  let y : List AB := [.a]
  let z : List AB := .a :: List.replicate (2 * n + 4) .b
  have hxlen : x.length = 2 * n + 4 := by simp [x]; omega
  have hxy : x ++ y ∈ langMiddleA := by
    rw [mem_langMiddleA_getElem_iff]
    refine ⟨n + 2, by simp [x, y]; omega, ?_⟩
    have : x ++ y = List.replicate (n + 2) .b ++ (.a :: (List.replicate (n + 1) .b ++ [.a])) := by
      simp [x, y, List.append_assoc]
    simp [this]
  have hxz : x ++ z ∈ langMiddleA := by
    rw [mem_langMiddleA_getElem_iff]
    refine ⟨2 * n + 4, by simp [x, z]; omega, ?_⟩
    simp [z, hxlen]
  have hfirst : ∃ c y' z', y = c :: y' ∧ z = c :: z' :=
    ⟨.a, [], List.replicate (2 * n + 4) .b, rfl, rfl⟩
  rcases hpump x y z hxy hxz (by omega) hfirst with h3 | h4
  · -- Refute Conclusion 3 using `i = 0` on `z`!
    obtain ⟨x₁, x₂, x₃, x₄, x₅, hxeq, h24_pos, h234_le, hmem⟩ := h3
    have hz0 := (hmem 0).2
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at hz0
    let x' := x₁ ++ x₃ ++ x₅
    have hx'len : x'.length + (x₂ ++ x₄).length = 2 * n + 4 := by
      have := congrArg List.length hxeq
      simp only [List.length_append, hxlen] at this
      simp only [x', List.length_append]
      omega
    have hd_le : (x₂ ++ x₄).length ≤ n := by
      simp only [List.length_append] at h234_le ⊢
      omega
    rw [mem_langMiddleA_getElem_iff] at hz0
    obtain ⟨k, hk, hka⟩ := hz0
    change (x' ++ z).length = 2 * k + 1 at hk
    change (x' ++ z)[k]'(by omega) = .a at hka
    have hzk_len : (x' ++ z).length = x'.length + (2 * n + 5) := by
      simp [z, List.length_append]
    have hk_gt : x'.length < k := by
      rw [hzk_len] at hk
      omega
    have hk_eq : (x' ++ z)[k]'(by omega) = z[k - x'.length]'(by
        rw [hzk_len] at hk; simp [z]; omega) := by
      rw [List.getElem_append_right (Nat.le_of_lt hk_gt)]
    have hidx_pos : 1 ≤ k - x'.length := by omega
    have hzb_gen : ∀ m (hm : 1 ≤ m) (hml : m < z.length), z[m]'hml = .b := by
      intro m hm hml
      cases m with
      | zero => omega
      | succ j => simp [z]
    have hzb := hzb_gen (k - x'.length) hidx_pos (by rw [hzk_len] at hk; simp [z]; omega)
    rw [hk_eq, hzb] at hka
    exact absurd hka (by decide)
  · -- Refute Conclusion 4 using `i = 0` on `y`!
    obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, _, _, _, hxeq, hyeq, _, hx2_pos, hx23_le, hmem⟩ := h4
    have hy0 := (hmem 0).1
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at hy0
    have hx1_ge : n + 3 ≤ x₁.length := by
      have := congrArg List.length hxeq
      simp only [List.length_append, hxlen] at this
      simp only [List.length_append] at hx23_le
      omega
    have hx1_pref : ∀ j (hj : j < n + 2), x₁[j]'(by omega) = .b := by
      intro j hj
      have h1 : x[j]'(by omega) = x₁[j]'(by omega) := by
        have hxeq' : x = x₁ ++ (x₂ ++ x₃) := by simpa [List.append_assoc] using hxeq
        simp only [hxeq', List.getElem_append_left (by omega : j < x₁.length)]
      have h2 : x[j]'(by omega) = .b := by
        have hx' : x = List.replicate (n + 2) .b ++ (.a :: List.replicate (n + 1) .b) := by
          simp [x, List.append_assoc]
        have hlen_rep : j < (List.replicate (n + 2) AB.b).length := by simp; omega
        simp only [hx']
        rw [List.getElem_append_left hlen_rep, List.getElem_replicate]
      exact h1.symm.trans h2
    have hy13_le : (y₁ ++ y₃).length ≤ 1 := by
      have := congrArg List.length hyeq
      simp only [y, List.length_append, List.length_singleton] at this
      simp only [List.length_append]
      omega
    rw [mem_langMiddleA_getElem_iff] at hy0
    obtain ⟨k, hk, hka⟩ := hy0
    have hlen_w0 : (x₁ ++ x₃ ++ y₁ ++ y₃).length =
        2 * n + 4 - x₂.length + (y₁ ++ y₃).length := by
      have := congrArg List.length hxeq
      simp only [List.length_append, hxlen] at this
      simp only [List.length_append]
      omega
    have hk_lt : k < n + 2 := by
      rw [hlen_w0] at hk
      omega
    have hk_in_x1 : (x₁ ++ x₃ ++ y₁ ++ y₃)[k]'(by omega) = x₁[k]'(by omega) := by
      have : x₁ ++ x₃ ++ y₁ ++ y₃ = x₁ ++ (x₃ ++ y₁ ++ y₃) := by simp [List.append_assoc]
      simp only [this, List.getElem_append_left (by omega : k < x₁.length)]
    rw [hk_in_x1, hx1_pref k hk_lt] at hka
    exact absurd hka (by decide)

end Papers.arxiv_2309_02753
