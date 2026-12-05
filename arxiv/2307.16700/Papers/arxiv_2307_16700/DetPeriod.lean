module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Landau
public import Papers.arxiv_2307_16700.TransTable
public import Papers.arxiv_2307_16700.UnaryTwoWay

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Frozen-Tape Periodicity (Section 5 of `arXiv:2307.16700`)

This module proves that for any deterministic forgetting 1-limited automaton (`M.IsDeterministic`)
with `n` states, the frozen-tape transition table sequence `transTable M m` becomes periodic
immediately after `m = n` with period `0 < ℓ ≤ landau n`:
`∀ m > n, transTable M m = transTable M (m + ℓ)`.

## Main results

- `leftUTurn_bound_det`, `rightUTurn_bound_det`: deterministic U-turns have depth at most `n - 1`
  (resp. `n`).
- `transTable_periodic_of_deterministic`: for deterministic `M`, there exists `0 < ℓ ≤ landau n`
  such that `transTable M m = transTable M (m + ℓ)` for all `m > n`.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*} {Q : Type*}

/-! ### 1. Deterministic `ZWalk` uniqueness and depth bound -/

private lemma zWalk_det_agree {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {lo₁ hi₁ lo₂ hi₂ T₁ T₂ : ℕ} (w₁ : ZWalk M lo₁ hi₁ T₁) (w₂ : ZWalk M lo₂ hi₂ T₂)
    (h0 : w₁.cfg 0 = w₂.cfg 0) :
    ∀ t (h1 : t ≤ T₁) (h2 : t ≤ T₂),
      w₁.cfg ⟨t, Nat.lt_succ_of_le h1⟩ = w₂.cfg ⟨t, Nat.lt_succ_of_le h2⟩ := by
  intro t
  induction t with
  | zero => intro _ _; exact h0
  | succ t ih =>
    intro h1 h2
    have hprev := ih (by omega) (by omega)
    have hs1 := w₁.step_valid ⟨t, h1⟩
    have hs2 := w₂.step_valid ⟨t, h2⟩
    have h1' : (⟨t, h1⟩ : Fin T₁).castSucc = ⟨t, by omega⟩ := rfl
    have h2' : (⟨t, h2⟩ : Fin T₂).castSucc = ⟨t, by omega⟩ := rfl
    rw [h1', hprev] at hs1
    rw [h2'] at hs2
    exact zStep_deterministic hdet hs1 hs2

private lemma zWalk_det_shift_agree {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {hi₁ lo₂ hi₂ T₁ T₂ : ℕ} (w₁ : ZWalk M 1 hi₁ T₁) (w₂ : ZWalk M lo₂ hi₂ T₂) (Δ : ℕ)
    (h0 : ((w₁.cfg 0).1, (w₁.cfg 0).2 + Δ) = w₂.cfg 0) :
    ∀ t (h1 : t ≤ T₁) (h2 : t ≤ T₂),
      ((w₁.cfg ⟨t, Nat.lt_succ_of_le h1⟩).1, (w₁.cfg ⟨t, Nat.lt_succ_of_le h1⟩).2 + Δ) =
        w₂.cfg ⟨t, Nat.lt_succ_of_le h2⟩ := by
  intro t
  induction t with
  | zero => intro _ _; exact h0
  | succ t ih =>
    intro h1 h2
    have hprev := ih (by omega) (by omega)
    have hs1 := zStep_shift_right (w₁.step_valid ⟨t, h1⟩) (w₁.in_bounds ⟨t, h1⟩).1 Δ
    have hs2 := w₂.step_valid ⟨t, h2⟩
    have h1' : (⟨t, h1⟩ : Fin T₁).castSucc = ⟨t, by omega⟩ := rfl
    have h2' : (⟨t, h2⟩ : Fin T₂).castSucc = ⟨t, by omega⟩ := rfl
    rw [h1', hprev] at hs1
    rw [h2'] at hs2
    exact zStep_deterministic hdet hs1 hs2

private lemma zWalk_det_prefix_le {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {lo₁ hi₁ lo₂ hi₂ T₁ T₂ : ℕ} (w₁ : ZWalk M lo₁ hi₁ T₁) (w₂ : ZWalk M lo₂ hi₂ T₂)
    (h0 : w₁.cfg 0 = w₂.cfg 0) (hle : hi₁ ≤ hi₂) (hexit : hi₂ < (w₂.cfg (Fin.last T₂)).2) :
    T₁ ≤ T₂ := by
  by_contra hgt
  have heq := zWalk_det_agree hdet w₁ w₂ h0 T₂ (by omega) le_rfl
  have hbd := (w₁.in_bounds ⟨T₂, by omega⟩).2
  change (w₁.cfg ⟨T₂, _⟩).2 ≤ hi₁ at hbd
  rw [heq] at hbd
  change (w₂.cfg (Fin.last T₂)).2 ≤ hi₁ at hbd
  omega

/-- Every deterministic pure-`Z` walk exiting right (`hi < pos(T)`) drops at most `n - 1` cells
below its starting position. -/
private lemma zWalk_det_depth_bound [Fintype Q] {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {hi T : ℕ} (w : ZWalk M 1 hi T) (hexit : hi < (w.cfg (Fin.last T)).2) :
    ∀ t : Fin T, (w.cfg 0).2 < (w.cfg t.castSucc).2 + Fintype.card Q := by
  classical
  let n := Fintype.card Q
  by_cases hT0 : T = 0
  · intro t; have := t.isLt; omega
  have hTpos : 0 < T := by omega
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hTpos⟩, Finset.mem_univ _⟩
  obtain ⟨tstar, -, htstar_min⟩ := Finset.exists_min_image Finset.univ
    (fun t : Fin T => (w.cfg t.castSucc).2) hne
  let minP := (w.cfg tstar.castSucc).2
  have hminP_all : ∀ t : Fin T, minP ≤ (w.cfg t.castSucc).2 := fun t =>
    htstar_min t (Finset.mem_univ t)
  suffices hlt : (w.cfg 0).2 < minP + n by
    intro t; have := hminP_all t; omega
  by_contra hge
  have ha_ex : ∀ k : Fin n, ∃ a : ℕ, ∃ ha : a ≤ tstar.val,
      (w.cfg ⟨a, by omega⟩).2 = minP + 1 + k.val ∧
      ∀ s : ℕ, a < s → (hs : s ≤ tstar.val) → (w.cfg ⟨s, by omega⟩).2 < minP + 1 + k.val := by
    intro k
    have hstart : minP + 1 + k.val ≤ (w.cfg ⟨0, by omega⟩).2 := by
      change minP + 1 + k.val ≤ (w.cfg 0).2; omega
    have hend : (w.cfg ⟨tstar.val, by omega⟩).2 ≤ minP + 1 + k.val := by
      change minP ≤ minP + 1 + k.val; omega
    obtain ⟨a, ha_pair, hpos, hlast⟩ :=
      w.exists_last_ge (t₀ := 0) (t₁ := tstar.val) (target := minP + 1 + k.val)
        (Nat.zero_le _) (by omega) hstart hend
    exact ⟨a, ha_pair.2, hpos, hlast⟩
  choose a ha_le ha_pos ha_strict using ha_ex
  have ha_lt_ts : ∀ k : Fin n, a k < tstar.val := by
    intro k
    by_contra hge_ts
    have heq : a k = tstar.val := by have := ha_le k; omega
    have h1 : (w.cfg ⟨a k, by have := ha_le k; omega⟩).2 = (w.cfg tstar.castSucc).2 :=
      congrArg (fun i : Fin (T + 1) => (w.cfg i).2) (Fin.ext heq)
    have h2 := ha_pos k
    have h3 : (w.cfg tstar.castSucc).2 = minP := rfl
    omega
  have hleft_step : ∀ k : Fin n, ∃ q', (q', .left) ∈ M.δ (w.cfg ⟨a k, by have := ha_le k; omega⟩).1
      .forgot := by
    intro k
    have hlt_ts := ha_lt_ts k
    have hstep := w.step_valid ⟨a k, by omega⟩
    have hpos_ne : (w.cfg (⟨a k, by omega⟩ : Fin T).castSucc).2 ≠ 0 := by
      have := (w.in_bounds ⟨a k, by omega⟩).1; omega
    rw [zStep_pos_iff hpos_ne] at hstep
    have hnext_lt : (w.cfg (⟨a k, by omega⟩ : Fin T).succ).2 < minP + 1 + k.val :=
      ha_strict k (a k + 1) (by omega) (by omega)
    have hcur_eq : (w.cfg (⟨a k, by omega⟩ : Fin T).castSucc).2 = minP + 1 + k.val := ha_pos k
    rcases hstep with ⟨-, hr⟩ | ⟨hl, -⟩
    · change (w.cfg (⟨a k, by omega⟩ : Fin T).succ).2 = _ at hr
      rw [hcur_eq] at hr; omega
    · exact ⟨_, hl⟩
  have hright_tstar : ∃ q', (q', .right) ∈ M.δ (w.cfg tstar.castSucc).1 .forgot := by
    have hstep := w.step_valid tstar
    have hpos_ne : (w.cfg tstar.castSucc).2 ≠ 0 := by have := (w.in_bounds tstar).1; omega
    rw [zStep_pos_iff hpos_ne] at hstep
    have hnext_ge : minP ≤ (w.cfg tstar.succ).2 := by
      by_cases hlast_ts : tstar.val + 1 = T
      · have : tstar.succ = Fin.last T := Fin.ext (by simp [Fin.last, hlast_ts])
        rw [this]
        have := (w.in_bounds tstar).2
        change minP ≤ hi at this
        omega
      · exact hminP_all ⟨tstar.val + 1, by omega⟩
    rcases hstep with ⟨hr, -⟩ | ⟨-, hl⟩
    · exact ⟨_, hr⟩
    · change (w.cfg tstar.succ).2 = minP - 1 at hl
      have : 1 ≤ minP := (w.in_bounds tstar).1
      omega
  let f : Option (Fin n) → Q
    | none => (w.cfg tstar.castSucc).1
    | some k => (w.cfg ⟨a k, by have := ha_le k; omega⟩).1
  have hinj : Function.Injective f := by
    intro x₁ x₂ hfx
    have hdet_raw := ForgettingLA.isDeterministic_iff.mp hdet
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some k₂ =>
        obtain ⟨q₁, hr⟩ := hright_tstar
        obtain ⟨q₂, hl⟩ := hleft_step k₂
        change (w.cfg tstar.castSucc).1 = (w.cfg ⟨a k₂, _⟩).1 at hfx
        rw [hfx] at hr
        cases (Prod.mk.inj (hdet_raw _ .forgot hr hl)).2
    | some k₁ =>
      cases x₂ with
      | none =>
        obtain ⟨q₁, hr⟩ := hright_tstar
        obtain ⟨q₂, hl⟩ := hleft_step k₁
        change (w.cfg ⟨a k₁, _⟩).1 = (w.cfg tstar.castSucc).1 at hfx
        rw [← hfx] at hr
        cases (Prod.mk.inj (hdet_raw _ .forgot hr hl)).2
      | some k₂ =>
        congr 1
        by_contra hne
        have hcontra : ∀ j₁ j₂ : Fin n, j₁ < j₂ →
            (w.cfg ⟨a j₁, by have := ha_le j₁; omega⟩).1 =
              (w.cfg ⟨a j₂, by have := ha_le j₂; omega⟩).1 → False := by
          intro j₁ j₂ hj hst_eq
          have ha_lt : a j₂ < a j₁ := by
            by_contra hge_a
            by_cases heq : a j₁ = a j₂
            · have h1 := ha_pos j₁
              have h2 := ha_pos j₂
              have : (w.cfg ⟨a j₁, by have := ha_le j₁; omega⟩).2 =
                  (w.cfg ⟨a j₂, by have := ha_le j₂; omega⟩).2 :=
                congrArg (fun i : Fin (T + 1) => (w.cfg i).2) (Fin.ext heq)
              omega
            · have h1 := ha_strict j₁ (a j₂) (by omega) (ha_le j₂)
              have h2 := ha_pos j₂
              omega
          let Δ := j₂.val - j₁.val
          have ha1T : a j₁ ≤ T := by have := ha_le j₁; omega
          have ha2T : a j₂ ≤ T := by have := ha_le j₂; omega
          let w₁ := w.subwalk (a := a j₁) (b := T) ha1T le_rfl
          let w₂ := w.subwalk (a := a j₂) (b := T) ha2T le_rfl
          have h0_shift : ((w₁.cfg 0).1, (w₁.cfg 0).2 + Δ) = w₂.cfg 0 := by
            dsimp only [w₁, w₂]
            rw [ZWalk.subwalk_zero, ZWalk.subwalk_zero]
            exact Prod.ext hst_eq (by rw [ha_pos j₁, ha_pos j₂]; omega)
          have heq_end := zWalk_det_shift_agree hdet w₁ w₂ Δ h0_shift (T - a j₁) le_rfl (by omega)
          have hbd := (w₂.in_bounds ⟨T - a j₁, by omega⟩).2
          change (w₂.cfg ⟨T - a j₁, _⟩).2 ≤ hi at hbd
          rw [← heq_end] at hbd
          have h1last : w₁.cfg ⟨T - a j₁, by omega⟩ = w.cfg (Fin.last T) := by
            dsimp only [w₁]; exact w.subwalk_last (by have := ha_le j₁; omega) le_rfl
          rw [h1last] at hbd
          omega
        rcases lt_or_gt_of_ne hne with hlt' | hlt'
        · exact hcontra k₁ k₂ hlt' hfx
        · exact hcontra k₂ k₁ hlt' hfx.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  change n + 1 ≤ n at hcard
  omega

/-- Deterministic left U-turns have depth at most `n - 1`. -/
theorem leftUTurn_bound_det [Fintype Q] {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {d : ℕ} {p q : Q} (h : LeftUTurn M d p q) :
    LeftUTurn M (Fintype.card Q - 1) p q := by
  let n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  by_cases hle : d ≤ n - 1
  · exact leftUTurn_mono hle h
  · rw [leftUTurn_iff] at h ⊢
    obtain ⟨T, w, h0, hlast⟩ := h
    have hexit : d + 1 < (w.cfg (Fin.last T)).2 := by rw [hlast]; dsimp only; omega
    have hdepth := zWalk_det_depth_bound hdet w hexit
    let Δ := d - (n - 1)
    have hmin_ge : ∀ t : Fin T, Δ + 1 ≤ (w.cfg t.castSucc).2 ∧ (w.cfg t.castSucc).2 ≤ d + 1 := by
      intro t
      have ht := hdepth t
      rw [h0] at ht
      change d + 1 < (w.cfg t.castSucc).2 + n at ht
      exact ⟨by omega, (w.in_bounds t).2⟩
    let w_tight : ZWalk M (Δ + 1) (d + 1) T := ⟨w.cfg, w.step_valid, hmin_ge⟩
    refine ⟨T, (w_tight.shiftLeft (by omega : Δ < Δ + 1)).widen (by omega) (by omega), ?_, ?_⟩
    · rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w.cfg 0).1, (w.cfg 0).2 - Δ) = (p, n - 1 + 1)
      rw [h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w.cfg (Fin.last T)).1, (w.cfg (Fin.last T)).2 - Δ) = (q, n - 1 + 2)
      rw [hlast]; exact Prod.ext rfl (by omega)

/-- Deterministic right U-turns at `0` stay inside `[0, n]`. -/
theorem rightUTurn_bound_det [Fintype Q] {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {d : ℕ} {p q : Q} (h : RightUTurn M d p q) :
    RightUTurn M (Fintype.card Q) p q := by
  let n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  rw [rightUTurn_iff] at h
  obtain ⟨T, w, h0, hlast⟩ := h
  induction T using Nat.strong_induction_on generalizing p with
  | ind T ih =>
    cases T with
    | zero =>
      have hpq : p = q := congrArg Prod.fst (h0.symm.trans hlast)
      subst hpq
      rw [rightUTurn_iff]
      exact ⟨0, ⟨fun _ => (p, 0), fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩, rfl, rfl⟩
    | succ T' =>
      have hstep0 := w.step_valid 0
      have h0' : w.cfg (0 : Fin (T' + 1)).castSucc = (p, 0) := h0
      rw [h0', zStep_zero_iff] at hstep0
      have hpos1 : (w.cfg ⟨1, by omega⟩).2 = 1 := hstep0.2
      have hposT : (w.cfg ⟨T' + 1, by omega⟩).2 = 0 := congrArg Prod.snd hlast
      obtain ⟨t, ht_pair, ht0, ht_pos⟩ :=
        w.exists_first_le (t₀ := 1) (t₁ := T' + 1) (target := 0) (by omega) le_rfl
          (by omega) (by omega)
      have ht1 := ht_pair.1
      have htT := ht_pair.2
      have ht_gt1 : 1 < t := by
        by_contra hle
        have heq1 : t = 1 := by omega
        have : (w.cfg ⟨t, by omega⟩).2 = (w.cfg ⟨1, by omega⟩).2 :=
          congrArg (fun i : Fin (T' + 2) => (w.cfg i).2) (Fin.ext heq1)
        omega
      let w_arc_raw := w.subwalk (a := 1) (b := t) ht1 htT
      have harc_bd : ∀ i : Fin (t - 1),
          1 ≤ (w_arc_raw.cfg i.castSucc).2 ∧ (w_arc_raw.cfg i.castSucc).2 ≤ d := fun i => by
        dsimp only [w_arc_raw]; rw [ZWalk.subwalk_cfg]
        exact ⟨ht_pos (1 + i.val) (by omega) (by omega), (w.in_bounds ⟨1 + i.val, by omega⟩).2⟩
      let w_arc : ZWalk M 1 d (t - 1) := ⟨w_arc_raw.cfg, w_arc_raw.step_valid, harc_bd⟩
      have hd_pos : 1 ≤ d := by have := harc_bd ⟨0, by omega⟩; omega
      have hlu : LeftUTurn (flipForgot M) (d - 1) (w.cfg ⟨1, by omega⟩).1
          (w.cfg ⟨t, by omega⟩).1 := by
        rw [leftUTurn_iff]
        refine ⟨t - 1, w_arc.flip.widen le_rfl (by omega), ?_, ?_⟩
        · rw [ZWalk.widen_cfg, ZWalk.flip_cfg]
          change ((w_arc_raw.cfg 0).1, d + 1 - (w_arc_raw.cfg 0).2) = _
          rw [ZWalk.subwalk_zero]
          exact Prod.ext rfl (by rw [hpos1]; omega)
        · rw [ZWalk.widen_cfg, ZWalk.flip_cfg]
          change ((w_arc_raw.cfg (Fin.last _)).1, d + 1 - (w_arc_raw.cfg (Fin.last _)).2) = _
          rw [ZWalk.subwalk_last]
          exact Prod.ext rfl (by rw [ht0]; omega)
      have hlu_short := leftUTurn_bound_det (flipForgot_isDeterministic hdet) hlu
      rw [leftUTurn_iff] at hlu_short
      obtain ⟨Ts, ws, hws0, hwslast⟩ := hlu_short
      let ws_back : ZWalk M 1 n Ts :=
        (ws.flip.castAutomaton (flipForgot_flipForgot M)).widen le_rfl (by omega)
      let w_step0 : ZWalk M 0 n 1 :=
        ⟨fun i => if i = 0 then (p, 0) else ((w.cfg ⟨1, by omega⟩).1, 1),
          fun s => by
            have hs : s = 0 := Subsingleton.elim s 0; subst hs
            simpa [zStep_zero_iff] using hstep0.1,
          fun s => by have hs : s = 0 := Subsingleton.elim s 0; subst hs; simp⟩
      have hjoin_ret : w_step0.cfg (Fin.last 1) = (ws_back.widen (Nat.zero_le 1) le_rfl).cfg 0 := by
        rw [ZWalk.widen_cfg]
        dsimp only [w_step0, ws_back]
        have hne10 : (Fin.last 1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right hne10, ZWalk.widen_cfg, ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, hws0]
        exact Prod.ext rfl (by omega)
      let w_ret := w_step0.append (ws_back.widen (Nat.zero_le 1) le_rfl) hjoin_ret
      have hw_ret_last : w_ret.cfg (Fin.last (1 + Ts)) = ((w.cfg ⟨t, by omega⟩).1, 0) := by
        dsimp only [w_ret]
        rw [ZWalk.append_last, ZWalk.widen_cfg]
        dsimp only [ws_back]
        rw [ZWalk.widen_cfg, ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, hwslast]
        exact Prod.ext rfl (by omega)
      let w_rem := w.subwalk (a := t) (b := T' + 1) htT le_rfl
      have hw_rem0 : w_rem.cfg 0 = ((w.cfg ⟨t, by omega⟩).1, 0) := by
        dsimp only [w_rem]; rw [ZWalk.subwalk_zero]; exact Prod.ext rfl ht0
      have hw_remlast : w_rem.cfg (Fin.last (T' + 1 - t)) = (q, 0) := by
        dsimp only [w_rem]; rw [ZWalk.subwalk_last]; exact hlast
      have hrem := ih (T' + 1 - t) (by omega) w_rem hw_rem0 hw_remlast
      rw [rightUTurn_iff] at hrem ⊢
      obtain ⟨T_rem, w_rem_short, hrem0, hremlast⟩ := hrem
      refine ⟨(1 + Ts) + T_rem, w_ret.append w_rem_short (hw_ret_last.trans hrem0.symm),
        by rw [ZWalk.append_zero]; dsimp only [w_ret]; rw [ZWalk.append_zero]; rfl,
        by rw [ZWalk.append_last, hremlast]⟩

/-! ### 2. Intrinsic deterministic right-drifting cycles and disjointness -/

/-- A state `s` starts a right-drifting cycle of spatial shift `Δ > 0` on `▷ Z^∞`. -/
private def IsRightCycle [Fintype Q] (M : ForgettingLA α Q) (s : Q) (Δ : ℕ) : Prop :=
  0 < Δ ∧
  ∃ (T : ℕ) (w : ZWalk M 1 (Fintype.card Q + Δ) T),
    w.cfg 0 = (s, Fintype.card Q + 1) ∧ w.cfg (Fin.last T) = (s, Fintype.card Q + 1 + Δ)

private def HasRightCycle [Fintype Q] (M : ForgettingLA α Q) (s : Q) : Prop :=
  ∃ Δ, IsRightCycle M s Δ

private noncomputable def minCycleLen [Fintype Q] (M : ForgettingLA α Q) (s : Q) : ℕ := by
  classical
  exact if h : HasRightCycle M s then Nat.find h else 1

private lemma minCycleLen_pos [Fintype Q] (M : ForgettingLA α Q) (s : Q) :
    0 < minCycleLen M s := by
  classical
  unfold minCycleLen
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_lt_one

private lemma isRightCycle_minCycleLen [Fintype Q] {M : ForgettingLA α Q} {s : Q}
    (h : HasRightCycle M s) : IsRightCycle M s (minCycleLen M s) := by
  classical
  unfold minCycleLen
  rw [dite_eq_left h]
  exact Nat.find_spec h

private lemma minCycleLen_le [Fintype Q] {M : ForgettingLA α Q} {s : Q} {Δ : ℕ}
    (h : IsRightCycle M s Δ) : minCycleLen M s ≤ Δ := by
  classical
  have hex : HasRightCycle M s := ⟨Δ, h⟩
  unfold minCycleLen
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

/-- Repeat a right-drifting pure-`Z` cycle walk `c` times, advancing by `c * Δ`. -/
private lemma zWalk_repeat_cycle {M : ForgettingLA α Q} {x₀ hi Δ T : ℕ} (hx₀ : 1 ≤ x₀)
    (hhi : hi ≤ x₀ + Δ - 1) (w : ZWalk M 1 hi T) {s : Q}
    (h0 : w.cfg 0 = (s, x₀)) (hlast : w.cfg (Fin.last T) = (s, x₀ + Δ)) (c : ℕ) :
    ∃ w' : ZWalk M 1 (x₀ + c * Δ - 1) (c * T),
      w'.cfg 0 = (s, x₀) ∧ w'.cfg (Fin.last (c * T)) = (s, x₀ + c * Δ) ∧
      ∀ (a : ℕ) (ha : a < c) (i : ℕ) (hi_le : i ≤ T),
        w'.cfg ⟨a * T + i, by
          have : (a + 1) * T ≤ c * T := Nat.mul_le_mul_right T ha
          have : a * T + T = (a + 1) * T := by ring
          omega⟩ =
          ((w.cfg ⟨i, Nat.lt_succ_of_le hi_le⟩).1,
            (w.cfg ⟨i, Nat.lt_succ_of_le hi_le⟩).2 + a * Δ) := by
  induction c with
  | zero =>
    refine ⟨⟨fun _ => (s, x₀),
      fun t => Fin.elim0 (t.cast (Nat.zero_mul T)),
      fun t => Fin.elim0 (t.cast (Nat.zero_mul T))⟩, rfl, by simp, fun a ha => by omega⟩
  | succ c ih =>
    obtain ⟨w_prev, hp0, hplast, hpat⟩ := ih
    let w_step : ZWalk M 1 (x₀ + (c + 1) * Δ - 1) T :=
      (w.shiftRight le_rfl (c * Δ)).widen (by omega) (by
        have : (c + 1) * Δ = c * Δ + Δ := by ring
        omega)
    let w_prev' : ZWalk M 1 (x₀ + (c + 1) * Δ - 1) (c * T) :=
      w_prev.widen le_rfl (by
        have : c * Δ ≤ (c + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ c)
        omega)
    have hjoin : w_prev'.cfg (Fin.last (c * T)) = w_step.cfg 0 := by
      dsimp only [w_prev', w_step]
      rw [ZWalk.widen_cfg, hplast, ZWalk.widen_cfg, ZWalk.shiftRight_cfg, h0]
    let w_cat := w_prev'.append w_step hjoin
    have hT_eq : (c + 1) * T = c * T + T := by ring
    refine ⟨⟨fun i => w_cat.cfg ⟨i.val, by omega⟩,
      fun t => w_cat.step_valid ⟨t.val, by omega⟩,
      fun t => w_cat.in_bounds ⟨t.val, by omega⟩⟩, ?_, ?_, ?_⟩
    · change w_cat.cfg 0 = (s, x₀)
      dsimp only [w_cat, w_prev']
      rw [ZWalk.append_zero, ZWalk.widen_cfg, hp0]
    · have hi_idx : (⟨(Fin.last ((c + 1) * T)).val, by omega⟩ : Fin (c * T + T + 1)) =
          Fin.last (c * T + T) := Fin.ext (by simp [Fin.last, hT_eq])
      change w_cat.cfg ⟨(Fin.last ((c + 1) * T)).val, by omega⟩ = _
      rw [hi_idx]
      dsimp only [w_cat, w_step]
      rw [ZWalk.append_last, ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hlast]
      exact Prod.ext rfl (by ring)
    · intro a ha i hi_le
      by_cases hac : a < c
      · have hle : a * T + i ≤ c * T := by
          have : (a + 1) * T ≤ c * T := Nat.mul_le_mul_right T hac
          have : a * T + T = (a + 1) * T := by ring
          omega
        change w_cat.cfg ⟨a * T + i, _⟩ = _
        dsimp only [w_cat]
        rw [ZWalk.append_cfg_left _ _ _ hle]
        dsimp only [w_prev']; rw [ZWalk.widen_cfg]
        exact hpat a hac i hi_le
      · have haeq : a = c := by omega
        subst haeq
        by_cases hi0 : i = 0
        · subst hi0
          change w_cat.cfg ⟨a * T + 0, _⟩ = _
          dsimp only [w_cat]
          rw [ZWalk.append_cfg_left _ _ _ (by omega : a * T + 0 ≤ a * T)]
          dsimp only [w_prev']; rw [ZWalk.widen_cfg]
          have hlast_eq : (⟨a * T + 0, by omega⟩ : Fin (a * T + 1)) = Fin.last (a * T) :=
            Fin.ext (by simp [Fin.last])
          rw [hlast_eq, hplast]
          have h0_eq : (⟨0, Nat.lt_succ_of_le hi_le⟩ : Fin (T + 1)) = 0 := rfl
          rw [h0_eq, h0]
        · have hgt : ¬ a * T + i ≤ a * T := by omega
          change w_cat.cfg ⟨a * T + i, _⟩ = _
          dsimp only [w_cat]
          rw [ZWalk.append_cfg_right _ _ _ hgt]
          dsimp only [w_step]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg]
          have hidx : (⟨a * T + i - a * T, by omega⟩ : Fin (T + 1)) =
              ⟨i, Nat.lt_succ_of_le hi_le⟩ := Fin.ext (by simp)
          rw [hidx]

/-- `y` appears as the first-visit state at some offset `0 ≤ d < minCycleLen M s` on the minimal
right-drifting cycle starting at `s`. -/
private def InRightCycleOf [Fintype Q] (M : ForgettingLA α Q) (s y : Q) : Prop :=
  ∃ (h : HasRightCycle M s) (T : ℕ) (w : ZWalk M 1 (Fintype.card Q + minCycleLen M s) T),
    w.cfg 0 = (s, Fintype.card Q + 1) ∧
    w.cfg (Fin.last T) = (s, Fintype.card Q + 1 + minCycleLen M s) ∧
    ∃ (d : ℕ) (hd : d < minCycleLen M s) (t : ℕ) (ht : t ≤ T),
      w.cfg ⟨t, by omega⟩ = (y, Fintype.card Q + 1 + d) ∧
      ∀ r, (hr : r < t) → (w.cfg ⟨r, by omega⟩).2 < Fintype.card Q + 1 + d

private lemma inRightCycleOf_self [Fintype Q] {M : ForgettingLA α Q} {s : Q}
    (h : HasRightCycle M s) : InRightCycleOf M s s := by
  obtain ⟨hpos, T, w, h0, hlast⟩ := isRightCycle_minCycleLen h
  refine ⟨h, T, w, h0, hlast, 0, hpos, 0, Nat.zero_le T, ?_, fun r hr => by omega⟩
  simpa using h0

/-- Any two right-drifting cycles from the same state `y` agree modulo `Δ₂` on first-visit
states. -/
private lemma first_visit_mod_of_isRightCycle [Fintype Q] {M : ForgettingLA α Q}
    (hdet : M.IsDeterministic) {y z : Q} {Δ₁ Δ₂ T₁ T₂ e t₁ : ℕ}
    (hΔ₂ : 0 < Δ₂)
    (w₁ : ZWalk M 1 (Fintype.card Q + Δ₁) T₁) (w₂ : ZWalk M 1 (Fintype.card Q + Δ₂) T₂)
    (h01 : w₁.cfg 0 = (y, Fintype.card Q + 1))
    (h02 : w₂.cfg 0 = (y, Fintype.card Q + 1))
    (hl2 : w₂.cfg (Fin.last T₂) = (y, Fintype.card Q + 1 + Δ₂))
    (ht₁ : t₁ ≤ T₁)
    (he : w₁.cfg ⟨t₁, by omega⟩ = (z, Fintype.card Q + 1 + e))
    (hfirst₁ : ∀ r, (hr : r < t₁) → (w₁.cfg ⟨r, by omega⟩).2 < Fintype.card Q + 1 + e) :
    ∃ (t₂ : ℕ) (ht₂ : t₂ ≤ T₂),
      w₂.cfg ⟨t₂, by omega⟩ = (z, Fintype.card Q + 1 + e % Δ₂) ∧
      ∀ r, (hr : r < t₂) → (w₂.cfg ⟨r, by omega⟩).2 < Fintype.card Q + 1 + e % Δ₂ := by
  let n := Fintype.card Q
  let q := e / Δ₂
  let r := e % Δ₂
  have hqr : e = q * Δ₂ + r := by
    have := Nat.div_add_mod e Δ₂
    have : Δ₂ * q + r = e := this
    have : q * Δ₂ = Δ₂ * q := Nat.mul_comm q Δ₂
    omega
  have hr_lt : r < Δ₂ := Nat.mod_lt e hΔ₂
  obtain ⟨W, hW0, hWlast, hWat⟩ := zWalk_repeat_cycle (x₀ := n + 1) (Δ := Δ₂)
    (by omega) (by omega) w₂ h02 hl2 (q + 1)
  have hWstart : (W.cfg ⟨0, by omega⟩).2 ≤ n + 1 + e := by
    change (W.cfg 0).2 ≤ n + 1 + e; rw [hW0]; dsimp only; omega
  have hWend : n + 1 + e ≤ (W.cfg ⟨(q + 1) * T₂, by omega⟩).2 := by
    change n + 1 + e ≤ (W.cfg (Fin.last _)).2; rw [hWlast]; dsimp only
    have : (q + 1) * Δ₂ = q * Δ₂ + Δ₂ := by ring
    omega
  obtain ⟨tW, htW_pair, htW_pos, htW_first⟩ :=
    W.exists_first_ge (t₀ := 0) (t₁ := (q + 1) * T₂) (target := n + 1 + e)
      (Nat.zero_le _) le_rfl hWstart hWend
  have htW_le : tW ≤ (q + 1) * T₂ := htW_pair.2
  have ht_eq : t₁ = tW := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hag := zWalk_det_agree hdet w₁ W (h01.trans hW0.symm) t₁ ht₁ (by omega)
      have h1 := htW_first t₁ (Nat.zero_le _) hlt
      rw [← hag, he] at h1; dsimp only at h1; omega
    · have hag := zWalk_det_agree hdet w₁ W (h01.trans hW0.symm) tW (by omega) htW_le
      have h1 := hfirst₁ tW hgt
      rw [hag, htW_pos] at h1; omega
  have hWtW : W.cfg ⟨tW, by omega⟩ = (z, n + 1 + e) := by
    have hag := zWalk_det_agree hdet w₁ W (h01.trans hW0.symm) t₁ ht₁ (by omega)
    have hidx : (⟨tW, by omega⟩ : Fin ((q + 1) * T₂ + 1)) = ⟨t₁, by omega⟩ := Fin.ext ht_eq.symm
    rw [hidx, ← hag, he]
  have hqT_le : q * T₂ ≤ tW := by
    by_contra hlt
    have hT2_pos : 0 < T₂ := by
      by_contra h0T
      have hT0 : T₂ = 0 := by omega
      have h0' : w₂.cfg 0 = w₂.cfg (Fin.last T₂) := congrArg w₂.cfg (Fin.ext (by simp [hT0]))
      have := congrArg Prod.snd (h02.symm.trans (h0'.trans hl2))
      dsimp only at this; omega
    let a := tW / T₂
    let i := tW % T₂
    have ha_lt : a < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hi_lt : i < T₂ := Nat.mod_lt tW hT2_pos
    have hai : a * T₂ + i = tW := by
      have := Nat.div_add_mod tW T₂; rw [Nat.mul_comm] at this; exact this
    have hidx : (⟨tW, by omega⟩ : Fin ((q + 1) * T₂ + 1)) = ⟨a * T₂ + i, by
        have : (a + 1) * T₂ ≤ (q + 1) * T₂ := Nat.mul_le_mul_right T₂ (by omega)
        have : a * T₂ + T₂ = (a + 1) * T₂ := by ring
        omega⟩ := Fin.ext hai.symm
    rw [hidx, hWat a (by omega) i (Nat.le_of_lt hi_lt)] at htW_pos
    have hbd := (w₂.in_bounds ⟨i, hi_lt⟩).2
    change (w₂.cfg ⟨i, _⟩).2 ≤ n + Δ₂ at hbd
    have h1 : (a + 1) * Δ₂ ≤ q * Δ₂ := Nat.mul_le_mul_right Δ₂ ha_lt
    have h2 : a * Δ₂ + Δ₂ = (a + 1) * Δ₂ := by ring
    dsimp only at htW_pos; omega
  let t₂ := tW - q * T₂
  have hqT_step : (q + 1) * T₂ = q * T₂ + T₂ := by ring
  have ht₂_le : t₂ ≤ T₂ := by omega
  refine ⟨t₂, ht₂_le, ?_, ?_⟩
  · have hq_at := hWat q (Nat.lt_succ_self q) t₂ ht₂_le
    have hidx : (⟨q * T₂ + t₂, by omega⟩ : Fin ((q + 1) * T₂ + 1)) =
        ⟨tW, by omega⟩ := Fin.ext (by simp [t₂]; omega)
    rw [hidx, hWtW] at hq_at
    exact Prod.ext (Prod.mk.inj hq_at).1.symm (by have := (Prod.mk.inj hq_at).2; omega)
  · intro s hs
    have hq_at := hWat q (Nat.lt_succ_self q) s (by omega)
    have hlt := htW_first (q * T₂ + s) (Nat.zero_le _) (by omega)
    rw [hq_at] at hlt
    dsimp only at hlt; omega

/-- Every state in `InRightCycleOf M s` shares the same minimal cycle length and contains `s`
in its own minimal cycle. -/
private lemma inRightCycleOf_symm_and_len [Fintype Q] {M : ForgettingLA α Q}
    (hdet : M.IsDeterministic) {s y : Q} (hy : InRightCycleOf M s y) :
    InRightCycleOf M y s ∧ minCycleLen M y = minCycleLen M s := by
  let n := Fintype.card Q
  have hshift : ∀ {a b : Q}, InRightCycleOf M a b →
      IsRightCycle M b (minCycleLen M a) ∧ InRightCycleOf M b a := by
    intro a b hab
    obtain ⟨ha, T, w, h0, hlast, d, hd, t, ht, hwt, hfirst⟩ := hab
    let Δ := minCycleLen M a
    have hΔ_pos : 0 < Δ := minCycleLen_pos M a
    have ht_lt : t < T := by
      by_contra hge
      have heq : t = T := by omega
      have : w.cfg ⟨t, by omega⟩ = w.cfg (Fin.last T) := congrArg w.cfg (Fin.ext (by simp [heq]))
      have := congrArg Prod.snd (hwt.symm.trans (this.trans hlast))
      dsimp only at this; omega
    let w_shift : ZWalk M 1 (n + 2 * Δ) T :=
      (w.shiftRight le_rfl Δ).widen (by omega) (by omega)
    let w_cat := (w.widen le_rfl (by omega : n + Δ ≤ n + 2 * Δ)).append w_shift (by
      rw [ZWalk.widen_cfg, hlast]
      dsimp only [w_shift]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, h0])
    let w_sub_raw := w_cat.subwalk (a := t) (b := T + t) (by omega) (by omega)
    have hsub_bd : ∀ i : Fin (T + t - t),
        1 ≤ (w_sub_raw.cfg i.castSucc).2 ∧ (w_sub_raw.cfg i.castSucc).2 ≤ n + d + Δ := by
      intro i
      refine ⟨(w_sub_raw.in_bounds i).1, ?_⟩
      dsimp only [w_sub_raw]; rw [ZWalk.subwalk_cfg]
      simp only [Fin.val_castSucc]
      by_cases hlt : t + i.val ≤ T
      · by_cases heqT : t + i.val = T
        · have hcfg : w_cat.cfg ⟨t + i.val, by omega⟩ = w.cfg (Fin.last T) := by
            dsimp only [w_cat]
            rw [ZWalk.append_cfg_left _ _ _ hlt, ZWalk.widen_cfg]
            congr 1; exact Fin.ext (by simp [heqT])
          have hd_pos : 1 ≤ d := by
            by_contra h0d
            have h0lt := hfirst 0 (by omega)
            rw [show w.cfg ⟨0, by omega⟩ = (a, n + 1) from h0] at h0lt
            dsimp only at h0lt; omega
          rw [hcfg, hlast]; dsimp only; omega
        · have hcfg : w_cat.cfg ⟨t + i.val, by omega⟩ = w.cfg ⟨t + i.val, by omega⟩ := by
            dsimp only [w_cat]
            rw [ZWalk.append_cfg_left _ _ _ hlt, ZWalk.widen_cfg]
          rw [hcfg]
          have hbd := (w.in_bounds ⟨t + i.val, by omega⟩).2
          simp only [Fin.castSucc_mk] at hbd
          omega
      · have hcfg : w_cat.cfg ⟨t + i.val, by omega⟩ =
            ((w.cfg ⟨t + i.val - T, by omega⟩).1, (w.cfg ⟨t + i.val - T, by omega⟩).2 + Δ) := by
          dsimp only [w_cat]
          rw [ZWalk.append_cfg_right _ _ _ hlt]
          dsimp only [w_shift]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg]
        rw [hcfg]
        have := hfirst (t + i.val - T) (by omega)
        dsimp only; omega
    let w_sub : ZWalk M 1 (n + d + Δ) (T + t - t) := ⟨w_sub_raw.cfg, w_sub_raw.step_valid, hsub_bd⟩
    have hsub_0 : w_sub.cfg 0 = (b, n + 1 + d) := by
      change w_sub_raw.cfg 0 = _
      dsimp only [w_sub_raw]; rw [ZWalk.subwalk_zero]
      dsimp only [w_cat]
      rw [ZWalk.append_cfg_left _ _ _ ht, ZWalk.widen_cfg]; exact hwt
    have hsub_last : w_sub.cfg (Fin.last (T + t - t)) = (b, n + 1 + d + Δ) := by
      change w_sub_raw.cfg (Fin.last _) = _
      dsimp only [w_sub_raw]; rw [ZWalk.subwalk_last]
      dsimp only [w_cat]
      by_cases ht0 : t = 0
      · rw [ZWalk.append_cfg_left _ _ _ (by omega : T + t ≤ T), ZWalk.widen_cfg]
        have hT : (⟨T + t, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simp [ht0])
        rw [hT, hlast]
        have h0t : w.cfg ⟨t, by omega⟩ = w.cfg 0 := congrArg w.cfg (Fin.ext (by simp [ht0]))
        have hb_eq : b = a := congrArg Prod.fst (hwt.symm.trans (h0t.trans h0))
        have hd0 : d = 0 := by
          have := congrArg Prod.snd (hwt.symm.trans (h0t.trans h0)); dsimp only at this; omega
        exact Prod.ext hb_eq.symm (by omega)
      · rw [ZWalk.append_cfg_right _ _ _ (by omega : ¬ T + t ≤ T)]
        dsimp only [w_shift]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg]
        have hi : (⟨T + t - T, by omega⟩ : Fin (T + 1)) = ⟨t, by omega⟩ := Fin.ext (by simp)
        rw [hi, hwt]
    have hdepth := zWalk_det_depth_bound hdet w_sub (by rw [hsub_last]; dsimp only; omega)
    have hmin_ge : ∀ i : Fin (T + t - t),
        d + 1 ≤ (w_sub.cfg i.castSucc).2 ∧ (w_sub.cfg i.castSucc).2 ≤ n + d + Δ := by
      intro i
      have hi := hdepth i
      rw [hsub_0] at hi
      exact ⟨by dsimp only at hi; omega, (w_sub.in_bounds i).2⟩
    let w_tight : ZWalk M (d + 1) (n + d + Δ) (T + t - t) :=
      ⟨w_sub.cfg, w_sub.step_valid, hmin_ge⟩
    let w_b : ZWalk M 1 (n + Δ) (T + t - t) :=
      (w_tight.shiftLeft (by omega : d < d + 1)).widen (by omega) (by omega)
    have hwb0 : w_b.cfg 0 = (b, n + 1) := by
      dsimp only [w_b]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w_sub.cfg 0).1, (w_sub.cfg 0).2 - d) = _
      rw [hsub_0]; exact Prod.ext rfl (by omega)
    have hwblast : w_b.cfg (Fin.last (T + t - t)) = (b, n + 1 + Δ) := by
      dsimp only [w_b]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w_sub.cfg (Fin.last _)).1, (w_sub.cfg (Fin.last _)).2 - d) = _
      rw [hsub_last]; exact Prod.ext rfl (by omega)
    have hcyc_b : IsRightCycle M b Δ := ⟨hΔ_pos, T + t - t, w_b, hwb0, hwblast⟩
    refine ⟨hcyc_b, ?_⟩
    have hhas_b : HasRightCycle M b := ⟨Δ, hcyc_b⟩
    obtain ⟨hΔb_pos, Tb, wb_min, hwb_min0, hwb_minlast⟩ := isRightCycle_minCycleLen hhas_b
    have hwb_at : w_b.cfg ⟨T - t, by omega⟩ = (a, n + 1 + (Δ - d)) := by
      dsimp only [w_b]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w_sub_raw.cfg ⟨T - t, by omega⟩).1, (w_sub_raw.cfg ⟨T - t, by omega⟩).2 - d) = _
      dsimp only [w_sub_raw]; rw [ZWalk.subwalk_cfg]
      have hcfg : w_cat.cfg ⟨t + (T - t), by omega⟩ = w.cfg (Fin.last T) := by
        dsimp only [w_cat]
        rw [ZWalk.append_cfg_left _ _ _ (by omega : t + (T - t) ≤ T), ZWalk.widen_cfg]
        congr 1; exact Fin.ext (by simp; omega)
      rw [hcfg, hlast]; exact Prod.ext rfl (by omega)
    have hwb_first : ∀ r, (hr : r < T - t) → (w_b.cfg ⟨r, by omega⟩).2 < n + 1 + (Δ - d) := by
      intro r hr
      dsimp only [w_b]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change (w_sub_raw.cfg ⟨r, by omega⟩).2 - d < n + 1 + (Δ - d)
      dsimp only [w_sub_raw]; rw [ZWalk.subwalk_cfg]
      have hcfg : w_cat.cfg ⟨t + r, by omega⟩ = w.cfg ⟨t + r, by omega⟩ := by
        dsimp only [w_cat]
        rw [ZWalk.append_cfg_left _ _ _ (by omega : t + r ≤ T), ZWalk.widen_cfg]
      rw [hcfg]
      have hbd := (w.in_bounds ⟨t + r, by omega⟩).2
      simp only [Fin.castSucc_mk] at hbd
      have hge := (hmin_ge ⟨r, by omega⟩).1
      change d + 1 ≤ (w_sub_raw.cfg ⟨r, by omega⟩).2 at hge
      dsimp only [w_sub_raw] at hge
      rw [ZWalk.subwalk_cfg, hcfg] at hge; omega
    obtain ⟨t₂, ht₂, hwt₂, hfirst₂⟩ := first_visit_mod_of_isRightCycle hdet hΔb_pos w_b wb_min
      hwb0 hwb_min0 hwb_minlast (by omega : T - t ≤ T + t - t) hwb_at hwb_first
    exact ⟨hhas_b, Tb, wb_min, hwb_min0, hwb_minlast,
      (Δ - d) % minCycleLen M b, Nat.mod_lt _ hΔb_pos, t₂, ht₂, hwt₂, hfirst₂⟩
  have h1 := hshift hy
  have h2 := hshift h1.2
  exact ⟨h1.2, le_antisymm (minCycleLen_le h1.1) (minCycleLen_le h2.1)⟩

/-- No state can simultaneously start a right-drifting cycle in `M` and in `flipForgot M`. -/
private lemma not_both_hasRightCycle [Fintype Q] {M : ForgettingLA α Q}
    (hdet : M.IsDeterministic) (s : Q) :
    ¬ (HasRightCycle M s ∧ HasRightCycle (flipForgot M) s) := by
  rintro ⟨⟨Δ₁, hΔ₁, T₁, w₁, h01, hl1⟩, ⟨Δ₂, hΔ₂, T₂, w₂, h02, hl2⟩⟩
  let n := Fintype.card Q
  have hT1_pos : 0 < T₁ := by
    by_contra h0
    have hT0 : T₁ = 0 := by omega
    have h0' : w₁.cfg 0 = w₁.cfg (Fin.last T₁) := congrArg w₁.cfg (Fin.ext (by simp [hT0]))
    have := congrArg Prod.snd (h01.symm.trans (h0'.trans hl1))
    dsimp only at this; omega
  have hT2_pos : 0 < T₂ := by
    by_contra h0
    have hT0 : T₂ = 0 := by omega
    have h0' : w₂.cfg 0 = w₂.cfg (Fin.last T₂) := congrArg w₂.cfg (Fin.ext (by simp [hT0]))
    have := congrArg Prod.snd (h02.symm.trans (h0'.trans hl2))
    dsimp only at this; omega
  obtain ⟨W₁, hW1_0, hW1_last, -⟩ := zWalk_repeat_cycle (x₀ := n + 1) (Δ := Δ₁)
    (by omega) (by omega) w₁ h01 hl1 T₂
  obtain ⟨W₂, hW2_0, hW2_last, -⟩ := zWalk_repeat_cycle (x₀ := n + 1) (Δ := Δ₂)
    (by omega) (by omega) w₂ h02 hl2 T₁
  let B := T₁ * Δ₂ + n + 2
  let H := B + (n + 1)
  let Z₁ : ZWalk M 1 (B + T₂ * Δ₁ + n) (T₂ * T₁) :=
    (W₁.shiftRight le_rfl (B - (n + 1))).widen (by omega) (by omega)
  let W₂_wide : ZWalk (flipForgot M) 1 (H - 1) (T₁ * T₂) := W₂.widen le_rfl (by omega)
  let Z₂ : ZWalk M 1 (H - 1) (T₁ * T₂) := W₂_wide.flip.castAutomaton (flipForgot_flipForgot M)
  have hZ1_0 : Z₁.cfg 0 = (s, B) := by
    dsimp only [Z₁]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hW1_0]
    exact Prod.ext rfl (by omega)
  have hZ2_0 : Z₂.cfg 0 = (s, B) := by
    dsimp only [Z₂, W₂_wide]; rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, ZWalk.widen_cfg, hW2_0]
    exact Prod.ext rfl (by omega)
  have hT_comm : T₂ * T₁ = T₁ * T₂ := Nat.mul_comm T₂ T₁
  have hag := zWalk_det_agree hdet Z₁ Z₂ (hZ1_0.trans hZ2_0.symm) (T₂ * T₁) le_rfl (by omega)
  have hZ1_end : Z₁.cfg ⟨T₂ * T₁, by omega⟩ = (s, B + T₂ * Δ₁) := by
    change Z₁.cfg (Fin.last (T₂ * T₁)) = _
    dsimp only [Z₁]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hW1_last]
    exact Prod.ext rfl (by omega)
  have hZ2_end : Z₂.cfg ⟨T₂ * T₁, by omega⟩ = (s, B - T₁ * Δ₂) := by
    have hi : (⟨T₂ * T₁, by omega⟩ : Fin (T₁ * T₂ + 1)) = Fin.last (T₁ * T₂) :=
      Fin.ext (by simp [Fin.last, hT_comm])
    rw [hi]
    dsimp only [Z₂, W₂_wide]
    rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, ZWalk.widen_cfg, hW2_last]
    exact Prod.ext rfl (by omega)
  rw [hZ1_end, hZ2_end] at hag
  have hpos_eq := (Prod.mk.inj hag).2
  have h1 : 0 < T₂ * Δ₁ := Nat.mul_pos hT2_pos hΔ₁
  have h2 : 0 < T₁ * Δ₂ := Nat.mul_pos hT1_pos hΔ₂
  omega

/-- Combined equivalence relation on `Q` for deterministic right- and left-drifting cycles. -/
private def DetCycleRel [Fintype Q] (M : ForgettingLA α Q) : Q → Q → Prop :=
  Relation.EqvGen (fun a b => InRightCycleOf M a b ∨ InRightCycleOf (flipForgot M) a b)

/-- Period of all deterministic right- and left-drifting cycles, bounded by `landau n`. -/
private lemma exists_det_cycle_period [Fintype Q] {M : ForgettingLA α Q}
    (hdet : M.IsDeterministic) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ landau (Fintype.card Q) ∧
      (∀ s, HasRightCycle M s → minCycleLen M s ∣ ℓ) ∧
      (∀ s, HasRightCycle (flipForgot M) s → minCycleLen (flipForgot M) s ∣ ℓ) := by
  classical
  let n := Fintype.card Q
  let per : Q → ℕ := fun x =>
    if HasRightCycle M x then minCycleLen M x
    else if HasRightCycle (flipForgot M) x then minCycleLen (flipForgot M) x
    else 1
  have hper_u : ∀ x, HasRightCycle M x → per x = minCycleLen M x := fun x hx => by
    simp [per, hx]
  have hper_v : ∀ x, HasRightCycle (flipForgot M) x → per x = minCycleLen (flipForgot M) x := by
    intro x hx
    have hnu : ¬ HasRightCycle M x := fun hu => not_both_hasRightCycle hdet x ⟨hu, hx⟩
    simp [per, hnu, hx]
  have hper_eq : ∀ x y, DetCycleRel M x y → per x = per y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with hu | hv
      · have hsym := inRightCycleOf_symm_and_len hdet hu
        have ha : HasRightCycle M a := hu.1
        have hb : HasRightCycle M b := hsym.1.1
        rw [hper_u a ha, hper_u b hb, hsym.2]
      · have hsym := inRightCycleOf_symm_and_len (flipForgot_isDeterministic hdet) hv
        have ha : HasRightCycle (flipForgot M) a := hv.1
        have hb : HasRightCycle (flipForgot M) b := hsym.1.1
        rw [hper_v a ha, hper_v b hb, hsym.2]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hper_pos : ∀ x, 0 < per x := by
    intro x
    by_cases h1 : HasRightCycle M x
    · rw [hper_u x h1]; exact minCycleLen_pos M x
    · by_cases h2 : HasRightCycle (flipForgot M) x
      · rw [hper_v x h2]; exact minCycleLen_pos (flipForgot M) x
      · simp [per, h1, h2]
  let cls (x : Q) : Finset Q := Finset.univ.filter (DetCycleRel M x)
  have hcard_in_cycle : ∀ (M' : ForgettingLA α Q), M'.IsDeterministic →
      ∀ x, HasRightCycle M' x →
      minCycleLen M' x ≤ (Finset.univ.filter (InRightCycleOf M' x)).card := by
    intro M' hdet' x hx
    obtain ⟨hΔ_pos, T, w, h0, hlast⟩ := isRightCycle_minCycleLen hx
    let Δ := minCycleLen M' x
    have hex_t : ∀ d : Fin Δ, ∃ t : ℕ, ∃ ht : t ≤ T,
        (w.cfg ⟨t, by omega⟩).2 = n + 1 + d.val ∧
        ∀ r, (hr : r < t) → (w.cfg ⟨r, by omega⟩).2 < n + 1 + d.val := by
      intro d
      have hst : (w.cfg ⟨0, by omega⟩).2 ≤ n + 1 + d.val := by
        change (w.cfg 0).2 ≤ _; rw [h0]; dsimp only; omega
      have hen : n + 1 + d.val ≤ (w.cfg ⟨T, by omega⟩).2 := by
        change _ ≤ (w.cfg (Fin.last T)).2; rw [hlast]; dsimp only; omega
      obtain ⟨t, ht_pair, ht_pos, ht_first⟩ :=
        w.exists_first_ge (t₀ := 0) (t₁ := T) (target := n + 1 + d.val)
          (Nat.zero_le _) le_rfl hst hen
      exact ⟨t, ht_pair.2, ht_pos, fun r hr => ht_first r (Nat.zero_le _) hr⟩
    choose t ht_le ht_pos ht_first using hex_t
    let f : Fin Δ → Q := fun d => (w.cfg ⟨t d, by have := ht_le d; omega⟩).1
    have hf_mem : ∀ d : Fin Δ, f d ∈ Finset.univ.filter (InRightCycleOf M' x) := by
      intro d
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx, T, w, h0, hlast, d.val, d.isLt, t d, ht_le d,
        Prod.ext rfl (ht_pos d), ht_first d⟩
    have hf_inj : Function.Injective f := by
      intro d₁ d₂ hfeq
      by_contra hne
      have hcontra : ∀ j₁ j₂ : Fin Δ, j₁ < j₂ → f j₁ = f j₂ → False := by
        intro j₁ j₂ hj hfq
        have ht12 : t j₁ ≤ t j₂ := by
          by_contra hgt
          have := ht_first j₁ (t j₂) (by omega)
          rw [ht_pos j₂] at this; omega
        let w_sub_raw := w.subwalk (a := t j₁) (b := t j₂) ht12 (ht_le j₂)
        have hsub_bd : ∀ i : Fin (t j₂ - t j₁),
            1 ≤ (w_sub_raw.cfg i.castSucc).2 ∧ (w_sub_raw.cfg i.castSucc).2 ≤ n + j₂.val := by
          intro i
          refine ⟨(w_sub_raw.in_bounds i).1, ?_⟩
          dsimp only [w_sub_raw]; rw [ZWalk.subwalk_cfg]
          simp only [Fin.val_castSucc]
          have := ht_first j₂ (t j₁ + i.val) (by omega)
          omega
        let w_sub : ZWalk M' 1 (n + j₂.val) (t j₂ - t j₁) :=
          ⟨w_sub_raw.cfg, w_sub_raw.step_valid, hsub_bd⟩
        have hsub_0 : w_sub.cfg 0 = (f j₁, n + 1 + j₁.val) := by
          change w_sub_raw.cfg 0 = _; dsimp only [w_sub_raw]; rw [ZWalk.subwalk_zero]
          exact Prod.ext rfl (ht_pos j₁)
        have hsub_last : w_sub.cfg (Fin.last (t j₂ - t j₁)) = (f j₁, n + 1 + j₂.val) := by
          change w_sub_raw.cfg (Fin.last _) = _; dsimp only [w_sub_raw]; rw [ZWalk.subwalk_last]
          exact Prod.ext hfq.symm (ht_pos j₂)
        have hdepth := zWalk_det_depth_bound hdet' w_sub (by rw [hsub_last]; dsimp only; omega)
        have hmin_ge : ∀ i : Fin (t j₂ - t j₁),
            j₁.val + 1 ≤ (w_sub.cfg i.castSucc).2 ∧ (w_sub.cfg i.castSucc).2 ≤ n + j₂.val := by
          intro i
          have hi := hdepth i; rw [hsub_0] at hi
          exact ⟨by dsimp only at hi; omega, (w_sub.in_bounds i).2⟩
        let w_tight : ZWalk M' (j₁.val + 1) (n + j₂.val) (t j₂ - t j₁) :=
          ⟨w_sub.cfg, w_sub.step_valid, hmin_ge⟩
        let w_sh : ZWalk M' 1 (n + (j₂.val - j₁.val)) (t j₂ - t j₁) :=
          (w_tight.shiftLeft (by omega : j₁.val < j₁.val + 1)).widen (by omega) (by omega)
        have hcyc : IsRightCycle M' (f j₁) (j₂.val - j₁.val) := by
          refine ⟨by omega, t j₂ - t j₁, w_sh, ?_, ?_⟩
          · dsimp only [w_sh]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
            change ((w_sub.cfg 0).1, (w_sub.cfg 0).2 - j₁.val) = _
            rw [hsub_0]; exact Prod.ext rfl (by omega)
          · dsimp only [w_sh]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
            change ((w_sub.cfg (Fin.last _)).1, (w_sub.cfg (Fin.last _)).2 - j₁.val) = _
            rw [hsub_last]; exact Prod.ext rfl (by omega)
        have hlen_le : minCycleLen M' (f j₁) ≤ j₂.val - j₁.val := minCycleLen_le hcyc
        have hlen_eq := (inRightCycleOf_symm_and_len hdet' (Finset.mem_filter.mp (hf_mem j₁)).2).2
        have hj₂ := j₂.isLt
        change minCycleLen M' (f j₁) = Δ at hlen_eq
        omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hcontra d₁ d₂ hlt hfeq
      · exact hcontra d₂ d₁ hlt hfeq.symm
    calc Δ = (Finset.univ : Finset (Fin Δ)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter (InRightCycleOf M' x)).card :=
        Finset.card_le_card (fun y hy => by
          obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
          exact hf_mem d)
  have hper_le_cls : ∀ x, per x ≤ (cls x).card := by
    intro x
    by_cases h1 : HasRightCycle M x
    · rw [hper_u x h1]
      refine le_trans (hcard_in_cycle M hdet x h1) (Finset.card_le_card fun z hz => ?_)
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, .rel x z (Or.inl hz.2)⟩
    · by_cases h2 : HasRightCycle (flipForgot M) x
      · rw [hper_v x h2]
        refine le_trans (hcard_in_cycle (flipForgot M) (flipForgot_isDeterministic hdet) x h2)
          (Finset.card_le_card fun z hz => ?_)
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ z, .rel x z (Or.inr hz.2)⟩
      · simp only [per, h1, h2, ↓reduceIte]
        exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl x⟩⟩
  let classes : Finset (Finset Q) := Finset.univ.image cls
  have hcls_disj : Set.PairwiseDisjoint (classes : Set (Finset Q)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint C₁ C₂
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    obtain ⟨x₁, -, rfl⟩ := hC₁
    obtain ⟨x₂, -, rfl⟩ := hC₂
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    apply hne
    ext y
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => .trans _ _ _ hz2.2 (.trans _ _ _ (.symm _ _ hz1.2) h),
      fun h => .trans _ _ _ hz1.2 (.trans _ _ _ (.symm _ _ hz2.2) h)⟩
  have hsum_cards : ∑ C ∈ classes, C.card ≤ n := by
    have hbi := Finset.card_biUnion (s := classes) (t := id)
      (fun C₁ hC₁ C₂ hC₂ hne => hcls_disj hC₁ hC₂ hne)
    simp only [id_eq] at hbi
    rw [← hbi]
    exact Finset.card_le_univ _
  have hcls_ne : ∀ C ∈ classes, ∃ x, C = cls x := fun C hC => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC; exact ⟨x, rfl⟩
  let clsPer (C : Finset Q) : ℕ :=
    if h : C ∈ classes then per (hcls_ne C h).choose else 1
  have hclsPer_eq : ∀ x, clsPer (cls x) = per x := by
    intro x
    have hmem : cls x ∈ classes := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    simp only [clsPer, hmem, ↓reduceDIte]
    have hspec := (hcls_ne (cls x) hmem).choose_spec
    have hxin : x ∈ cls (hcls_ne (cls x) hmem).choose := by
      rw [← hspec]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl x⟩
    exact hper_eq _ x (Finset.mem_filter.mp hxin).2
  let L := classes.toList.map clsPer
  have hL_pos : ∀ p ∈ L, 0 < p := by
    intro p hp
    simp only [L, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨C, hC, rfl⟩ := hp
    obtain ⟨x, rfl⟩ := hcls_ne C hC
    rw [hclsPer_eq x]
    exact hper_pos x
  have hL_sum : L.sum ≤ n := by
    have h1 : L.sum = ∑ C ∈ classes, clsPer C := by simp [L]
    rw [h1]
    calc ∑ C ∈ classes, clsPer C
        ≤ ∑ C ∈ classes, C.card := Finset.sum_le_sum fun C hC => by
          obtain ⟨x, rfl⟩ := hcls_ne C hC
          rw [hclsPer_eq x]
          exact hper_le_cls x
      _ ≤ n := hsum_cards
  have hmem_dvd_foldr : ∀ l : List ℕ, ∀ p ∈ l, p ∣ l.foldr Nat.lcm 1 := by
    intro l
    induction l with
    | nil => intro p hp; cases hp
    | cons a l' ih =>
      intro p hp
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hpl
      · exact Nat.dvd_lcm_left p _
      · exact dvd_trans (ih p hpl) (Nat.dvd_lcm_right a _)
  have hL_foldr_pos : 0 < L.foldr Nat.lcm 1 := by
    have aux : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) → 0 < l.foldr Nat.lcm 1 := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_lt_one
      | cons a l' ih =>
        intro hp
        simp only [List.foldr_cons]
        exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hp a List.mem_cons_self).ne'
          (ih fun b hb => hp b (List.mem_cons_of_mem a hb)).ne')
    exact aux L hL_pos
  have hper_dvd : ∀ x, per x ∣ L.foldr Nat.lcm 1 := by
    intro x
    apply hmem_dvd_foldr L
    rw [← hclsPer_eq x]
    exact List.mem_map.mpr ⟨cls x, Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩), rfl⟩
  refine ⟨L.foldr Nat.lcm 1, hL_foldr_pos, lcm_le_landau hL_pos hL_sum, ?_, ?_⟩
  · intro s hs; rw [← hper_u s hs]; exact hper_dvd s
  · intro s hs; rw [← hper_v s hs]; exact hper_dvd s

/-! ### 3. Deterministic traversal periodicity at `m ≥ n` and main theorem -/

private lemma lrTrav_periodic_det [Fintype Q] {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {ℓ : ℕ} (hℓ_dvd : ∀ s, HasRightCycle M s → minCycleLen M s ∣ ℓ)
    {m : ℕ} (hm : Fintype.card Q ≤ m) {p q : Q} :
    LRTrav M m p q ↔ LRTrav M (m + ℓ) p q := by
  classical
  let n := Fintype.card Q
  have hfind_cycle : ∀ {M' : ℕ} (hM' : n ≤ M') {T : ℕ} (w : ZWalk M 1 M' T),
      w.cfg 0 = (p, 1) → w.cfg (Fin.last T) = (q, M' + 1) →
      ∃ (i : ℕ) (hi : i < n) (ti : ℕ) (hti : ti ≤ T) (s : Q) (Δ : ℕ) (Ts : ℕ)
        (u : ZWalk M 1 (i + Δ) Ts),
        w.cfg ⟨ti, by omega⟩ = (s, i + 1) ∧
        (∀ r, (hr : r < ti) → (w.cfg ⟨r, by omega⟩).2 < i + 1) ∧
        0 < Δ ∧ Δ ∣ ℓ ∧
        u.cfg 0 = (s, i + 1) ∧ u.cfg (Fin.last Ts) = (s, i + 1 + Δ) := by
    intro M' hM' T w h0 hlast
    have hex_t : ∀ k : Fin (n + 1), ∃ t : ℕ, ∃ ht : t ≤ T,
        (w.cfg ⟨t, by omega⟩).2 = k.val + 1 ∧
        ∀ r, (hr : r < t) → (w.cfg ⟨r, by omega⟩).2 < k.val + 1 := by
      intro k
      have hst : (w.cfg ⟨0, by omega⟩).2 ≤ k.val + 1 := by
        change (w.cfg 0).2 ≤ _; rw [h0]; dsimp only; omega
      have hen : k.val + 1 ≤ (w.cfg ⟨T, by omega⟩).2 := by
        change _ ≤ (w.cfg (Fin.last T)).2; rw [hlast]; dsimp only; omega
      obtain ⟨t, ht_pair, ht_pos, ht_first⟩ :=
        w.exists_first_ge (t₀ := 0) (t₁ := T) (target := k.val + 1) (Nat.zero_le _) le_rfl hst hen
      exact ⟨t, ht_pair.2, ht_pos, fun r hr => ht_first r (Nat.zero_le _) hr⟩
    choose t ht_le ht_pos ht_first using hex_t
    let st : Fin (n + 1) → Q := fun k => (w.cfg ⟨t k, by have := ht_le k; omega⟩).1
    have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
    obtain ⟨k₁, k₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm hst_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have ht12 : t k₁ ≤ t k₂ := by
      by_contra hgt
      have := ht_first k₁ (t k₂) (by omega)
      rw [ht_pos k₂] at this; omega
    let i := k₁.val
    let j := k₂.val
    let s := st k₁
    let w_ij_raw := w.subwalk (a := t k₁) (b := t k₂) ht12 (ht_le k₂)
    have hij_bd : ∀ a : Fin (t k₂ - t k₁),
        1 ≤ (w_ij_raw.cfg a.castSucc).2 ∧ (w_ij_raw.cfg a.castSucc).2 ≤ j := by
      intro a
      refine ⟨(w_ij_raw.in_bounds a).1, ?_⟩
      dsimp only [w_ij_raw]; rw [ZWalk.subwalk_cfg]
      simp only [Fin.val_castSucc]
      have := ht_first k₂ (t k₁ + a.val) (by omega)
      omega
    let w_ij : ZWalk M 1 j (t k₂ - t k₁) := ⟨w_ij_raw.cfg, w_ij_raw.step_valid, hij_bd⟩
    have hij_0 : w_ij.cfg 0 = (s, i + 1) := by
      change w_ij_raw.cfg 0 = _; dsimp only [w_ij_raw]; rw [ZWalk.subwalk_zero]
      exact Prod.ext rfl (ht_pos k₁)
    have hij_last : w_ij.cfg (Fin.last (t k₂ - t k₁)) = (s, j + 1) := by
      change w_ij_raw.cfg (Fin.last _) = _; dsimp only [w_ij_raw]; rw [ZWalk.subwalk_last]
      exact Prod.ext hst_eq.symm (ht_pos k₂)
    let w_ij_sh : ZWalk M (1 + (n - i)) (n + (j - i)) (t k₂ - t k₁) :=
      (w_ij.shiftRight le_rfl (n - i)).widen le_rfl (by omega)
    have hcyc_s : IsRightCycle M s (j - i) := by
      refine ⟨by omega, t k₂ - t k₁, w_ij_sh.widen (by omega) le_rfl, ?_, ?_⟩
      · rw [ZWalk.widen_cfg]; dsimp only [w_ij_sh]
        rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hij_0]; exact Prod.ext rfl (by omega)
      · rw [ZWalk.widen_cfg]; dsimp only [w_ij_sh]
        rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hij_last]; exact Prod.ext rfl (by omega)
    have hhas : HasRightCycle M s := ⟨j - i, hcyc_s⟩
    let Δ := minCycleLen M s
    have hΔ_le : Δ ≤ j - i := minCycleLen_le hcyc_s
    obtain ⟨hΔ_pos, Ts, ws, hws0, hwslast⟩ := isRightCycle_minCycleLen hhas
    have hTs_le : Ts ≤ t k₂ - t k₁ :=
      zWalk_det_prefix_le hdet ws w_ij_sh (by
          rw [hws0]; dsimp only [w_ij_sh]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hij_0]
          exact Prod.ext rfl (by omega))
        (by omega) (by
          dsimp only [w_ij_sh]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hij_last]
          dsimp only; omega)
    have hws_ge : ∀ a : Fin Ts,
        1 + (n - i) ≤ (ws.cfg a.castSucc).2 ∧ (ws.cfg a.castSucc).2 ≤ n + Δ := by
      intro a
      have hag := zWalk_det_agree hdet ws w_ij_sh (by
          rw [hws0]; dsimp only [w_ij_sh]; rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hij_0]
          exact Prod.ext rfl (by omega)) a.val (by omega) (by omega)
      have hlo := (w_ij_sh.in_bounds ⟨a.val, by omega⟩).1
      change 1 + (n - i) ≤ (w_ij_sh.cfg ⟨a.val, _⟩).2 at hlo
      rw [← hag] at hlo
      exact ⟨hlo, (ws.in_bounds a).2⟩
    let ws_tight : ZWalk M (1 + (n - i)) (n + Δ) Ts := ⟨ws.cfg, ws.step_valid, hws_ge⟩
    let u : ZWalk M 1 (i + Δ) Ts :=
      (ws_tight.shiftLeft (by omega : n - i < 1 + (n - i))).widen (by omega) (by omega)
    refine ⟨i, by omega, t k₁, ht_le k₁, s, Δ, Ts, u,
      Prod.ext rfl (ht_pos k₁), ht_first k₁, hΔ_pos, hℓ_dvd s hhas, ?_, ?_⟩
    · dsimp only [u]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((ws.cfg 0).1, (ws.cfg 0).2 - (n - i)) = _
      rw [hws0]; exact Prod.ext rfl (by omega)
    · dsimp only [u]; rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((ws.cfg (Fin.last Ts)).1, (ws.cfg (Fin.last Ts)).2 - (n - i)) = _
      rw [hwslast]; exact Prod.ext rfl (by omega)
  rw [lrTrav_iff, lrTrav_iff]
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    obtain ⟨i, hi, ti, hti, s, Δ, Ts, u, hwi, hfirst_i, hΔ_pos, ⟨c, hc⟩, hu0, hulast⟩ :=
      hfind_cycle hm w h0 hlast
    have hℓ_eq : ℓ = c * Δ := by rw [Nat.mul_comm]; exact hc
    obtain ⟨U, hU0, hUlast, -⟩ := zWalk_repeat_cycle (x₀ := i + 1) (Δ := Δ) (by omega)
      (by omega) u hu0 hulast c
    let w_pre : ZWalk M 1 (m + ℓ) (ti - 0) :=
      (w.subwalk (a := 0) (b := ti) (Nat.zero_le _) hti).widen le_rfl (by omega)
    let U' : ZWalk M 1 (m + ℓ) (c * Ts) := U.widen le_rfl (by omega)
    let w_suf : ZWalk M 1 (m + ℓ) (T - ti) :=
      ((w.subwalk (a := ti) (b := T) hti le_rfl).shiftRight le_rfl ℓ).widen (by omega) (by omega)
    have hj1 : w_pre.cfg (Fin.last (ti - 0)) = U'.cfg 0 := by
      dsimp only [w_pre, U']; rw [ZWalk.widen_cfg, ZWalk.subwalk_last, hwi, ZWalk.widen_cfg, hU0]
    let w12 := w_pre.append U' hj1
    have hj2 : w12.cfg (Fin.last (ti - 0 + c * Ts)) = w_suf.cfg 0 := by
      dsimp only [w12, U', w_suf]
      rw [ZWalk.append_last, ZWalk.widen_cfg, hUlast, ZWalk.widen_cfg, ZWalk.shiftRight_cfg,
        ZWalk.subwalk_zero, hwi]
      exact Prod.ext rfl (by omega)
    refine ⟨(ti - 0 + c * Ts) + (T - ti), w12.append w_suf hj2, ?_, ?_⟩
    · rw [ZWalk.append_zero]; dsimp only [w12, w_pre]
      rw [ZWalk.append_zero, ZWalk.widen_cfg, ZWalk.subwalk_zero]; exact h0
    · rw [ZWalk.append_last]; dsimp only [w_suf]
      rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, ZWalk.subwalk_last]
      rw [show w.cfg ⟨T, by omega⟩ = (q, m + 1) from hlast]
      exact Prod.ext rfl (by omega)
  · rintro ⟨T, w, h0, hlast⟩
    obtain ⟨i, hi, ti, hti, s, Δ, Ts, u, hwi, hfirst_i, hΔ_pos, ⟨c, hc⟩, hu0, hulast⟩ :=
      hfind_cycle (by omega : n ≤ m + ℓ) w h0 hlast
    have hℓ_eq : ℓ = c * Δ := by rw [Nat.mul_comm]; exact hc
    obtain ⟨U, hU0, hUlast, -⟩ := zWalk_repeat_cycle (x₀ := i + 1) (Δ := Δ) (by omega)
      (by omega) u hu0 hulast c
    let w_suf := w.subwalk (a := ti) (b := T) hti le_rfl
    have hU_le : c * Ts ≤ T - ti :=
      zWalk_det_prefix_le hdet U w_suf (by
          dsimp only [w_suf]; rw [hU0, ZWalk.subwalk_zero, hwi])
        (by omega) (by
          dsimp only [w_suf]; rw [ZWalk.subwalk_last]
          rw [show w.cfg ⟨T, by omega⟩ = (q, m + ℓ + 1) from hlast]
          dsimp only; omega)
    have hU_at : w.cfg ⟨ti + c * Ts, by omega⟩ = (s, i + 1 + ℓ) := by
      have hag := zWalk_det_agree hdet U w_suf
        (by dsimp only [w_suf]; rw [hU0, ZWalk.subwalk_zero, hwi]) (c * Ts) le_rfl hU_le
      have h1' : U.cfg (Fin.last (c * Ts)) = (s, i + 1 + ℓ) := by rw [hUlast, hℓ_eq]
      have h2' : w_suf.cfg ⟨c * Ts, by omega⟩ = w.cfg ⟨ti + c * Ts, by omega⟩ := by
        dsimp only [w_suf]; rw [ZWalk.subwalk_cfg]
      exact h2'.symm.trans (hag.symm.trans h1')
    let T_rem := T - (ti + c * Ts)
    let w_tail := w.subwalk (a := ti + c * Ts) (b := T) (by omega) le_rfl
    have hsh0 : ((w_suf.cfg 0).1, (w_suf.cfg 0).2 + ℓ) = w_tail.cfg 0 := by
      dsimp only [w_suf, w_tail]; rw [ZWalk.subwalk_zero, ZWalk.subwalk_zero, hwi, hU_at]
    have hsh_end := zWalk_det_shift_agree hdet w_suf w_tail ℓ hsh0 T_rem (by omega) le_rfl
    have htail_last : w_tail.cfg (Fin.last T_rem) = (q, m + ℓ + 1) := by
      dsimp only [w_tail]; rw [ZWalk.subwalk_last]; exact hlast
    have hshort_end : w.cfg ⟨ti + T_rem, by omega⟩ = (q, m + 1) := by
      have h1' : w_suf.cfg ⟨T_rem, by omega⟩ = w.cfg ⟨ti + T_rem, by omega⟩ := by
        dsimp only [w_suf]; rw [ZWalk.subwalk_cfg]
      rw [h1', show w_tail.cfg ⟨T_rem, Nat.lt_succ_of_le le_rfl⟩ = (q, m + ℓ + 1) from htail_last]
        at hsh_end
      exact Prod.ext (Prod.mk.inj hsh_end).1 (by have := (Prod.mk.inj hsh_end).2; omega)
    let w_short_raw := w.subwalk (a := 0) (b := ti + T_rem) (Nat.zero_le _) (by omega)
    have hshort_bd : ∀ a : Fin (ti + T_rem - 0),
        1 ≤ (w_short_raw.cfg a.castSucc).2 ∧ (w_short_raw.cfg a.castSucc).2 ≤ m := by
      intro a
      refine ⟨(w_short_raw.in_bounds a).1, ?_⟩
      dsimp only [w_short_raw]; rw [ZWalk.subwalk_cfg]
      by_cases hlt : a.val < ti
      · have := hfirst_i a.val hlt; simp only [Nat.zero_add, Fin.val_castSucc]; omega
      · have hj : a.val - ti < T_rem := by omega
        have hsh := zWalk_det_shift_agree hdet w_suf w_tail ℓ hsh0 (a.val - ti)
          (by omega) (by omega)
        have hbd := (w_tail.in_bounds ⟨a.val - ti, hj⟩).2
        change (w_tail.cfg ⟨a.val - ti, _⟩).2 ≤ m + ℓ at hbd
        rw [← hsh] at hbd
        have h1' : w_suf.cfg ⟨a.val - ti, by omega⟩ = w.cfg ⟨0 + a.castSucc.val, by omega⟩ := by
          dsimp only [w_suf]; rw [ZWalk.subwalk_cfg]
          congr 1; exact Fin.ext (by simp; omega)
        rw [h1'] at hbd
        dsimp only at hbd; omega
    refine ⟨ti + T_rem - 0, ⟨w_short_raw.cfg, w_short_raw.step_valid, hshort_bd⟩, ?_, ?_⟩
    · change w_short_raw.cfg 0 = (p, 1); dsimp only [w_short_raw]; rw [ZWalk.subwalk_zero]; exact h0
    · change w_short_raw.cfg (Fin.last _) = (q, m + 1)
      dsimp only [w_short_raw]; rw [ZWalk.subwalk_last]; exact hshort_end

/-- **Deterministic Frozen-Tape Periodicity** (Section 5 of `arXiv:2307.16700`, lines 880–889):
For any deterministic `n`-state `ForgettingLA`, there exists a period `0 < ℓ ≤ landau n` such
that `transTable M m = transTable M (m + ℓ)` for every `m > n`. -/
theorem transTable_periodic_of_deterministic [Fintype Q] {M : ForgettingLA α Q}
    (hdet : M.IsDeterministic) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ landau (Fintype.card Q) ∧
      ∀ m > Fintype.card Q, transTable M m = transTable M (m + ℓ) := by
  let n := Fintype.card Q
  obtain ⟨ℓ, hℓ_pos, hℓ_le, hℓ_u, hℓ_v⟩ := exists_det_cycle_period hdet
  refine ⟨ℓ, hℓ_pos, hℓ_le, fun m hm => ?_⟩
  ext p q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  have hm_ge : n ≤ m := Nat.le_of_lt hm
  have hm_pos : 0 < m := by omega
  rw [transTable_eq_zExcursion, transTable_eq_zExcursion]
  rw [zExcursion_decomp, zExcursion_decomp]
  simp only [Nat.sub_zero]
  apply or_congr
  · constructor
    · rintro ⟨T, w, h0, hlast⟩
      have hlu : LeftUTurn M (m - 1) p q := by
        rw [leftUTurn_iff]
        refine ⟨T, w.widen le_rfl (by omega), ?_, ?_⟩
        · rw [ZWalk.widen_cfg, h0]; exact Prod.ext rfl (by omega)
        · rw [ZWalk.widen_cfg, hlast]; exact Prod.ext rfl (by omega)
      have hlu' := leftUTurn_mono (by omega : n - 1 ≤ m + ℓ - 1) (leftUTurn_bound_det hdet hlu)
      rw [leftUTurn_iff] at hlu'
      obtain ⟨T', w', h0', hlast'⟩ := hlu'
      refine ⟨T', w'.widen le_rfl (by omega), ?_, ?_⟩
      · rw [ZWalk.widen_cfg, h0']; exact Prod.ext rfl (by omega)
      · rw [ZWalk.widen_cfg, hlast']; exact Prod.ext rfl (by omega)
    · rintro ⟨T, w, h0, hlast⟩
      have hlu : LeftUTurn M (m + ℓ - 1) p q := by
        rw [leftUTurn_iff]
        refine ⟨T, w.widen le_rfl (by omega), ?_, ?_⟩
        · rw [ZWalk.widen_cfg, h0]; exact Prod.ext rfl (by omega)
        · rw [ZWalk.widen_cfg, hlast]; exact Prod.ext rfl (by omega)
      have hlu' := leftUTurn_mono (by omega : n - 1 ≤ m - 1) (leftUTurn_bound_det hdet hlu)
      rw [leftUTurn_iff] at hlu'
      obtain ⟨T', w', h0', hlast'⟩ := hlu'
      refine ⟨T', w'.widen le_rfl (by omega), ?_, ?_⟩
      · rw [ZWalk.widen_cfg, h0']; exact Prod.ext rfl (by omega)
      · rw [ZWalk.widen_cfg, hlast']; exact Prod.ext rfl (by omega)
  · apply exists_congr; intro s₀
    apply exists_congr; intro s₁
    apply exists_congr; intro s₁'
    apply and_congr
    · rw [← rlTrav_iff, ← rlTrav_iff, rlTrav_iff_lrTrav_flip, rlTrav_iff_lrTrav_flip]
      exact lrTrav_periodic_det (flipForgot_isDeterministic hdet) hℓ_v hm_ge
    · apply and_congr
      · exact ⟨fun h => rightUTurn_mono (by omega : n ≤ m + ℓ) (rightUTurn_bound_det hdet h),
          fun h => rightUTurn_mono hm_ge (rightUTurn_bound_det hdet h)⟩
      · apply and_congr Iff.rfl
        exact lrTrav_periodic_det hdet hℓ_u hm_ge

end Papers.arxiv_2307_16700
