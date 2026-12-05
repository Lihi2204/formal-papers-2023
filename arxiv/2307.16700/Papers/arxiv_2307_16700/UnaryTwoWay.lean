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
public import Papers.arxiv_2307_16700.DigraphPeriod
public import Papers.arxiv_2307_16700.Landau
public import Papers.arxiv_2307_16700.TransTable

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary Two-Way Periodicity and Single-Excursion Pumping (`[MP01, Section 3]`)

This module proves the two core periodicity theorems for frozen-tape computations of forgetting
1-limited automata (`ForgettingLA`) on `▷ Z^m`:

1. **`transTable_periodic` (Section 3 of `arXiv:2307.16700`, lines 463–523)**: for every `n`-state
   `ForgettingLA`, there exists `0 < ℓ ≤ landau n` such that `transTable M m = transTable M (m + ℓ)`
   for all `m > 5 * n ^ 2`.
2. **`zExcursion_pump_small`**: any frozen-tape excursion `ZExcursion M m δ p q` (`δ ≤ 1`,
   `m ≥ 3 * n ^ 2 + 3`) pumps by some period `1 ≤ P ≤ max n ((n / 2) * ((n + 1) / 2))`, used for
   the unconditional disproofs of Corollaries 1 and 3.

## Main definitions

- `LeftUTurn`, `RightUTurn`: pure-`Z` left U-turns and `0`-based right U-turns.
- `UGraph`, `VGraph`: stabilized right-advancing and left-advancing digraphs on `Q`.
- `LRTrav`, `RLTrav`: pure-`Z` left-to-right and right-to-left traversals.

## Main results

- `leftUTurn_bound`, `rightUTurn_bound`: `[MP01, Lemma 3.1]` — U-turns need depth `≤ n ^ 2`.
- `lrTrav_factor`, `rlTrav_factor`: first-visit factorization of traversals into `UGraph`/`VGraph`.
- `sccPeriod_uGraph_eq_vGraph`: overlapping nontrivial SCCs of `UGraph` and `VGraph` share the
  same period.
- `lcm_digraphPeriod_u_v_le_landau`: `lcm(digraphPeriod U, digraphPeriod V) ≤ landau n`.
- `transTable_periodic`, `zExcursion_pump_small`.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*} {Q : Type*}

/-! ### 1. U-turn depth bounds (`[MP01, Lemma 3.1]`) and `UGraph` / `VGraph` -/

/-- Left U-turn of depth at most `d`: pure-`Z` walk starting at `(p, d + 1)`, staying in
`[1, d + 1]`, and exiting right to `(q, d + 2)`. -/
def LeftUTurn (M : ForgettingLA α Q) (d : ℕ) (p q : Q) : Prop :=
  ∃ (T : ℕ) (w : ZWalk M 1 (d + 1) T), w.cfg 0 = (p, d + 1) ∧ w.cfg (Fin.last T) = (q, d + 2)

theorem leftUTurn_iff {M : ForgettingLA α Q} {d : ℕ} {p q : Q} :
    LeftUTurn M d p q ↔
      ∃ (T : ℕ) (w : ZWalk M 1 (d + 1) T),
        w.cfg 0 = (p, d + 1) ∧ w.cfg (Fin.last T) = (q, d + 2) := by
  unfold LeftUTurn; rfl

theorem leftUTurn_mono {M : ForgettingLA α Q} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p q : Q}
    (h : LeftUTurn M d₁ p q) : LeftUTurn M d₂ p q := by
  obtain ⟨T, w, h0, hlast⟩ := h
  refine ⟨T, (w.shiftRight le_rfl (d₂ - d₁)).widen (by omega) (by omega), ?_, ?_⟩
  · rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, h0]; exact Prod.ext rfl (by omega)
  · rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hlast]; exact Prod.ext rfl (by omega)

/-- **U-Turn Depth Bound (`[MP01, Lemma 3.1]`)**: every left U-turn on `▷ Z^∞` can be replaced by
one of depth `< n ^ 2` (hence fitting in `d = n ^ 2`). -/
theorem leftUTurn_bound [Fintype Q] {M : ForgettingLA α Q} {d : ℕ} {p q : Q}
    (h : LeftUTurn M d p q) : LeftUTurn M ((Fintype.card Q) ^ 2) p q := by
  classical
  let n := Fintype.card Q
  have hex : ∃ T : ℕ, ∃ w : ZWalk M 1 (d + 1) T,
      w.cfg 0 = (p, d + 1) ∧ w.cfg (Fin.last T) = (q, d + 2) := h
  let T := Nat.find hex
  obtain ⟨w, h0, hlast⟩ := Nat.find_spec hex
  have hTmin : ∀ T' < T, ¬ ∃ w' : ZWalk M 1 (d + 1) T',
      w'.cfg 0 = (p, d + 1) ∧ w'.cfg (Fin.last T') = (q, d + 2) := fun T' hT' =>
    Nat.find_min hex hT'
  have hTpos : 0 < T := by
    by_contra h0T
    have hTeq : T = 0 := by omega
    have h0' : w.cfg 0 = w.cfg (Fin.last T) := by congr 1; exact Fin.ext (by simp [Fin.last, hTeq])
    have := congrArg Prod.snd (h0.symm.trans (h0'.trans hlast))
    simp at this
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hTpos⟩, Finset.mem_univ _⟩
  obtain ⟨tstar, -, htstar_min⟩ := Finset.exists_min_image Finset.univ
    (fun t : Fin T => (w.cfg t.castSucc).2) hne
  let minP := (w.cfg tstar.castSucc).2
  have hminP_ge1 : 1 ≤ minP := (w.in_bounds tstar).1
  have hminP_le : minP ≤ d + 1 := (w.in_bounds tstar).2
  have hminP_all : ∀ t : Fin T, minP ≤ (w.cfg t.castSucc).2 := fun t =>
    htstar_min t (Finset.mem_univ t)
  have hdepth : (d + 1) - minP < n ^ 2 := by
    by_contra hge
    have ha_ex : ∀ k : Fin (n ^ 2 + 1), ∃ a : ℕ, ∃ ha : a ≤ tstar.val,
        (w.cfg ⟨a, by omega⟩).2 = minP + k.val ∧
        ∀ s : ℕ, a < s → (hs : s ≤ tstar.val) → (w.cfg ⟨s, by omega⟩).2 < minP + k.val := by
      intro k
      have hstart : minP + k.val ≤ (w.cfg ⟨0, by omega⟩).2 := by
        have : (w.cfg ⟨0, by omega⟩).2 = d + 1 := congrArg Prod.snd h0
        omega
      have hend : (w.cfg ⟨tstar.val, by omega⟩).2 ≤ minP + k.val := by
        change minP ≤ minP + k.val; omega
      obtain ⟨a, ha_pair, hpos, hlast_a⟩ :=
        w.exists_last_ge (t₀ := 0) (t₁ := tstar.val) (target := minP + k.val)
          (Nat.zero_le _) (by omega) hstart hend
      exact ⟨a, ha_pair.2, hpos, hlast_a⟩
    have hb_ex : ∀ k : Fin (n ^ 2 + 1), ∃ b : ℕ, ∃ hb : tstar.val ≤ b ∧ b ≤ T,
        (w.cfg ⟨b, by omega⟩).2 = minP + k.val ∧
        ∀ s : ℕ, tstar.val ≤ s → (hs : s < b) → (w.cfg ⟨s, by omega⟩).2 < minP + k.val := by
      intro k
      have hstart : (w.cfg ⟨tstar.val, by omega⟩).2 ≤ minP + k.val := by
        change minP ≤ minP + k.val; omega
      have hend : minP + k.val ≤ (w.cfg ⟨T, by omega⟩).2 := by
        have : (w.cfg ⟨T, by omega⟩).2 = d + 2 := congrArg Prod.snd hlast
        omega
      exact w.exists_first_ge (t₀ := tstar.val) (t₁ := T) (target := minP + k.val)
        (by omega) le_rfl hstart hend
    choose a ha_le ha_pos ha_strict using ha_ex
    choose b hb_le hb_pos hb_strict using hb_ex
    have haT : ∀ k, a k ≤ T := fun k => by have := ha_le k; omega
    have hbT : ∀ k, b k ≤ T := fun k => (hb_le k).2
    let pair : Fin (n ^ 2 + 1) → Q × Q :=
      fun k => ((w.cfg ⟨a k, by have := haT k; omega⟩).1, (w.cfg ⟨b k, by have := hbT k; omega⟩).1)
    have hcard : Fintype.card (Q × Q) < Fintype.card (Fin (n ^ 2 + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
      change n ^ 2 < n ^ 2 + 1
      omega
    obtain ⟨k₁, k₂, hne_k, hpair_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hne_k.symm hpair_eq.symm
        (lt_of_le_of_ne (not_lt.mp hlt) hne_k.symm)
    have ha_lt : a k₂ < a k₁ := by
      by_contra hge_a
      by_cases heq : a k₁ = a k₂
      · have hp1 := ha_pos k₁
        have hp2 := ha_pos k₂
        have : (w.cfg ⟨a k₁, by have := haT k₁; omega⟩).2 =
            (w.cfg ⟨a k₂, by have := haT k₂; omega⟩).2 :=
          congrArg (fun i : Fin (T + 1) => (w.cfg i).2) (Fin.ext heq)
        omega
      · have h1 := ha_strict k₁ (a k₂) (by omega) (ha_le k₂)
        have h2 := ha_pos k₂
        omega
    have hb_lt : b k₁ < b k₂ := by
      by_contra hge_b
      by_cases heq : b k₁ = b k₂
      · have hp1 := hb_pos k₁
        have hp2 := hb_pos k₂
        have : (w.cfg ⟨b k₁, by have := hbT k₁; omega⟩).2 =
            (w.cfg ⟨b k₂, by have := hbT k₂; omega⟩).2 :=
          congrArg (fun i : Fin (T + 1) => (w.cfg i).2) (Fin.ext heq)
        omega
      · have h1 := hb_strict k₁ (b k₂) (hb_le k₂).1 (by omega)
        have h2 := hb_pos k₂
        omega
    let Δ := k₂.val - k₁.val
    let w_pre := w.subwalk (a := 0) (b := a k₂) (Nat.zero_le _) (haT k₂)
    let w_mid_raw := w.subwalk (a := a k₁) (b := b k₁)
      (by have := ha_le k₁; have := (hb_le k₁).1; omega) (hbT k₁)
    have hmid_bd : ∀ t : Fin (b k₁ - a k₁),
        minP ≤ (w_mid_raw.cfg t.castSucc).2 ∧ (w_mid_raw.cfg t.castSucc).2 ≤ minP + k₁.val := by
      intro t
      have ht_idx : a k₁ + t.val < T := by have := hbT k₁; omega
      dsimp only [w_mid_raw]
      rw [ZWalk.subwalk_cfg]
      refine ⟨hminP_all ⟨a k₁ + t.val, ht_idx⟩, ?_⟩
      by_cases hle_ts : a k₁ + t.val ≤ tstar.val
      · by_cases heq0 : t.val = 0
        · have hi :
              (⟨a k₁ + t.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (T + 1)) =
              ⟨a k₁, by have := haT k₁; omega⟩ := Fin.ext (by simp [heq0])
          rw [hi, ha_pos k₁]
        · exact Nat.le_of_lt (ha_strict k₁ (a k₁ + t.val) (by omega) hle_ts)
      · exact Nat.le_of_lt (hb_strict k₁ (a k₁ + t.val) (by omega) (by omega))
    let w_mid_tight : ZWalk M minP (minP + k₁.val) (b k₁ - a k₁) :=
      ⟨w_mid_raw.cfg, w_mid_raw.step_valid, hmid_bd⟩
    let w_mid : ZWalk M 1 (d + 1) (b k₁ - a k₁) :=
      (w_mid_tight.shiftRight hminP_ge1 Δ).widen (by omega) (by omega)
    let w_suf := w.subwalk (a := b k₂) (b := T) (hbT k₂) le_rfl
    have hjoin1 : w_pre.cfg (Fin.last _) = w_mid.cfg 0 := by
      dsimp only [w_pre, w_mid, w_mid_tight, w_mid_raw]
      rw [ZWalk.subwalk_last, ZWalk.widen_cfg, ZWalk.shiftRight_cfg]
      change w.cfg ⟨a k₂, _⟩ =
        (((w.subwalk _ _).cfg 0).1, ((w.subwalk _ _).cfg 0).2 + Δ)
      rw [ZWalk.subwalk_zero]
      exact Prod.ext (congrArg Prod.fst hpair_eq).symm (by rw [ha_pos k₂, ha_pos k₁]; omega)
    let w_12 := w_pre.append w_mid hjoin1
    have hjoin2 : w_12.cfg (Fin.last _) = w_suf.cfg 0 := by
      dsimp only [w_12, w_suf]
      rw [ZWalk.append_last, ZWalk.subwalk_zero]
      dsimp only [w_mid, w_mid_tight, w_mid_raw]
      rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg]
      change (((w.subwalk _ _).cfg (Fin.last _)).1,
          ((w.subwalk _ _).cfg (Fin.last _)).2 + Δ) = w.cfg ⟨b k₂, _⟩
      rw [ZWalk.subwalk_last]
      exact Prod.ext (congrArg Prod.snd hpair_eq) (by rw [hb_pos k₁, hb_pos k₂]; omega)
    let w_short := w_12.append w_suf hjoin2
    have hlen_lt : (a k₂ - 0 + (b k₁ - a k₁)) + (T - b k₂) < T := by
      have := ha_le k₁; have := (hb_le k₁).1; have := (hb_le k₂).2; omega
    have h0_short : w_short.cfg 0 = (p, d + 1) := by
      dsimp only [w_short, w_12, w_pre]
      rw [ZWalk.append_zero, ZWalk.append_zero, ZWalk.subwalk_zero]
      exact h0
    have hlast_short : w_short.cfg (Fin.last _) = (q, d + 2) := by
      dsimp only [w_short, w_suf]
      rw [ZWalk.append_last, ZWalk.subwalk_last]
      exact hlast
    exact hTmin _ hlen_lt ⟨w_short, h0_short, hlast_short⟩
  let w_tight : ZWalk M minP (d + 1) T :=
    ⟨w.cfg, w.step_valid, fun t => ⟨hminP_all t, (w.in_bounds t).2⟩⟩
  by_cases hdn : d ≤ n ^ 2
  · exact leftUTurn_mono hdn h
  · let Δ := d - n ^ 2
    have hΔ_def : Δ = d - n ^ 2 := rfl
    have hΔ_lt : Δ < minP := by omega
    refine ⟨T, (w_tight.shiftLeft hΔ_lt).widen (by omega) (by change d + 1 - Δ ≤ n ^ 2 + 1; omega),
      ?_, ?_⟩
    · rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w.cfg 0).1, (w.cfg 0).2 - Δ) = (p, n ^ 2 + 1)
      rw [h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.widen_cfg, ZWalk.shiftLeft_cfg]
      change ((w.cfg (Fin.last T)).1, (w.cfg (Fin.last T)).2 - Δ) = (q, n ^ 2 + 2)
      rw [hlast]; exact Prod.ext rfl (by omega)

/-- Stabilized right-advancing digraph `U M` on `Q` (left U-turn of depth `n ^ 2`). -/
def UGraph [Fintype Q] (M : ForgettingLA α Q) (p q : Q) : Prop :=
  LeftUTurn M ((Fintype.card Q) ^ 2) p q

/-- Stabilized left-advancing digraph `V M` on `Q` (dual of `UGraph` via `flipForgot`). -/
def VGraph [Fintype Q] (M : ForgettingLA α Q) (p q : Q) : Prop :=
  UGraph (flipForgot M) p q

theorem leftUTurn_eq_uGraph [Fintype Q] {M : ForgettingLA α Q} {d : ℕ}
    (hd : (Fintype.card Q) ^ 2 ≤ d) {p q : Q} :
    LeftUTurn M d p q ↔ UGraph M p q :=
  ⟨leftUTurn_bound, leftUTurn_mono hd⟩

/-- Right U-turn from `0` back to `0` staying in `[0, d]`. -/
def RightUTurn (M : ForgettingLA α Q) (d : ℕ) (p q : Q) : Prop :=
  ∃ (T : ℕ) (w : ZWalk M 0 d T), w.cfg 0 = (p, 0) ∧ w.cfg (Fin.last T) = (q, 0)

theorem rightUTurn_iff {M : ForgettingLA α Q} {d : ℕ} {p q : Q} :
    RightUTurn M d p q ↔
      ∃ (T : ℕ) (w : ZWalk M 0 d T), w.cfg 0 = (p, 0) ∧ w.cfg (Fin.last T) = (q, 0) := by
  unfold RightUTurn; rfl

theorem rightUTurn_mono {M : ForgettingLA α Q} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p q : Q}
    (h : RightUTurn M d₁ p q) : RightUTurn M d₂ p q := by
  obtain ⟨T, w, h0, hlast⟩ := h
  refine ⟨T, w.widen le_rfl hd, ?_, ?_⟩
  · rw [ZWalk.widen_cfg, h0]
  · rw [ZWalk.widen_cfg, hlast]

/-- Every right U-turn at `0` on `▷ Z^d` can be shortened to stay inside `[0, n ^ 2 + 1]`. -/
theorem rightUTurn_bound [Fintype Q] {M : ForgettingLA α Q} {d : ℕ} {p q : Q}
    (h : RightUTurn M d p q) : RightUTurn M ((Fintype.card Q) ^ 2 + 1) p q := by
  obtain ⟨T, w, h0, hlast⟩ := h
  induction T using Nat.strong_induction_on generalizing p with
  | ind T ih =>
    cases T with
    | zero =>
      have hpq : p = q := congrArg Prod.fst (h0.symm.trans hlast)
      subst hpq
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
      have ht1 : 1 ≤ t := ht_pair.1
      have htT : t ≤ T' + 1 := ht_pair.2
      have ht_gt1 : 1 < t := by
        by_contra hle
        have heq1 : t = 1 := by omega
        have : (w.cfg ⟨t, by omega⟩).2 = (w.cfg ⟨1, by omega⟩).2 :=
          congrArg (fun i : Fin (T' + 2) => (w.cfg i).2) (Fin.ext heq1)
        omega
      let w_arc_raw := w.subwalk (a := 1) (b := t) ht1 htT
      have harc_bd : ∀ i : Fin (t - 1),
          1 ≤ (w_arc_raw.cfg i.castSucc).2 ∧ (w_arc_raw.cfg i.castSucc).2 ≤ d := fun i => by
        dsimp only [w_arc_raw]
        rw [ZWalk.subwalk_cfg]
        exact ⟨ht_pos (1 + i.val) (by omega) (by omega), (w.in_bounds ⟨1 + i.val, by omega⟩).2⟩
      let w_arc : ZWalk M 1 d (t - 1) := ⟨w_arc_raw.cfg, w_arc_raw.step_valid, harc_bd⟩
      have hd_pos : 1 ≤ d := by
        have := harc_bd ⟨0, by omega⟩; omega
      let w_flip : ZWalk (flipForgot M) 1 (d - 1 + 1) (t - 1) :=
        w_arc.flip.widen le_rfl (by omega)
      have hlu : LeftUTurn (flipForgot M) (d - 1) (w.cfg ⟨1, by omega⟩).1
          (w.cfg ⟨t, by omega⟩).1 := by
        refine ⟨t - 1, w_flip, ?_, ?_⟩
        · dsimp only [w_flip]
          rw [ZWalk.widen_cfg, ZWalk.flip_cfg]
          change ((w_arc_raw.cfg 0).1, d + 1 - (w_arc_raw.cfg 0).2) = _
          rw [ZWalk.subwalk_zero]
          exact Prod.ext rfl (by rw [hpos1]; omega)
        · dsimp only [w_flip]
          rw [ZWalk.widen_cfg, ZWalk.flip_cfg]
          change ((w_arc_raw.cfg (Fin.last _)).1, d + 1 - (w_arc_raw.cfg (Fin.last _)).2) = _
          rw [ZWalk.subwalk_last]
          exact Prod.ext rfl (by rw [ht0]; omega)
      obtain ⟨Ts, ws, hws0, hwslast⟩ := leftUTurn_bound hlu
      let ws_back : ZWalk M 1 ((Fintype.card Q) ^ 2 + 1) Ts :=
        ws.flip.castAutomaton (flipForgot_flipForgot M)
      let w_step0 : ZWalk M 0 ((Fintype.card Q) ^ 2 + 1) 1 :=
        ⟨fun i => if i = 0 then (p, 0) else ((w.cfg ⟨1, by omega⟩).1, 1),
          fun s => by
            have hs : s = 0 := Subsingleton.elim s 0; subst hs
            simpa [zStep_zero_iff] using hstep0.1,
          fun s => by have hs : s = 0 := Subsingleton.elim s 0; subst hs; simp⟩
      have hjoin_ret : w_step0.cfg (Fin.last 1) = (ws_back.widen (Nat.zero_le 1) le_rfl).cfg 0 := by
        rw [ZWalk.widen_cfg]
        dsimp only [w_step0, ws_back]
        have hne10 : (Fin.last 1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right hne10, ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, hws0]
        exact Prod.ext rfl (by omega)
      let w_ret := w_step0.append (ws_back.widen (Nat.zero_le 1) le_rfl) hjoin_ret
      have hw_ret_last : w_ret.cfg (Fin.last (1 + Ts)) = ((w.cfg ⟨t, by omega⟩).1, 0) := by
        dsimp only [w_ret]
        rw [ZWalk.append_last, ZWalk.widen_cfg]
        dsimp only [ws_back]
        rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, hwslast]
        exact Prod.ext rfl (by omega)
      let w_rem := w.subwalk (a := t) (b := T' + 1) htT le_rfl
      have hw_rem0 : w_rem.cfg 0 = ((w.cfg ⟨t, by omega⟩).1, 0) := by
        dsimp only [w_rem]; rw [ZWalk.subwalk_zero]; exact Prod.ext rfl ht0
      have hw_remlast : w_rem.cfg (Fin.last (T' + 1 - t)) = (q, 0) := by
        dsimp only [w_rem]; rw [ZWalk.subwalk_last]; exact hlast
      obtain ⟨T_rem, w_rem_short, hrem0, hremlast⟩ :=
        ih (T' + 1 - t) (by omega) w_rem hw_rem0 hw_remlast
      refine ⟨(1 + Ts) + T_rem, w_ret.append w_rem_short (hw_ret_last.trans hrem0.symm),
        by rw [ZWalk.append_zero]; dsimp only [w_ret]; rw [ZWalk.append_zero]; rfl,
        by rw [ZWalk.append_last, hremlast]⟩

/-! ### 2. First-visit factorization of LR and RL traversals -/

/-- Left-to-right pure-`Z` traversal from cell `1` to cell `m + 1` staying in `[1, m]`. -/
def LRTrav (M : ForgettingLA α Q) (m : ℕ) (p q : Q) : Prop :=
  ∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, 1) ∧ w.cfg (Fin.last T) = (q, m + 1)

theorem lrTrav_iff {M : ForgettingLA α Q} {m : ℕ} {p q : Q} :
    LRTrav M m p q ↔
      ∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, 1) ∧ w.cfg (Fin.last T) = (q, m + 1) := by
  unfold LRTrav; rfl

/-- Right-to-left pure-`Z` traversal from cell `m` to cell `0` staying in `[1, m]`. -/
def RLTrav (M : ForgettingLA α Q) (m : ℕ) (p q : Q) : Prop :=
  ∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, m) ∧ w.cfg (Fin.last T) = (q, 0)

theorem rlTrav_iff {M : ForgettingLA α Q} {m : ℕ} {p q : Q} :
    RLTrav M m p q ↔
      ∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, m) ∧ w.cfg (Fin.last T) = (q, 0) := by
  unfold RLTrav; rfl

theorem rlTrav_iff_lrTrav_flip {M : ForgettingLA α Q} {m : ℕ} {p q : Q} :
    RLTrav M m p q ↔ LRTrav (flipForgot M) m p q := by
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    refine ⟨T, w.flip, ?_, ?_⟩
    · rw [ZWalk.flip_cfg, h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.flip_cfg, hlast]; exact Prod.ext rfl (by omega)
  · rintro ⟨T, w, h0, hlast⟩
    refine ⟨T, w.flip.castAutomaton (flipForgot_flipForgot M), ?_, ?_⟩
    · rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, hlast]; exact Prod.ext rfl (by omega)

theorem lrTrav_succ_iff {M : ForgettingLA α Q} {m : ℕ} (hm : 1 ≤ m) {p q : Q} :
    LRTrav M (m + 1) p q ↔ ∃ r, LRTrav M m p r ∧ LeftUTurn M m r q := by
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    have hstart : (w.cfg ⟨0, by omega⟩).2 ≤ m + 1 := by
      have : (w.cfg ⟨0, by omega⟩).2 = 1 := congrArg Prod.snd h0; omega
    have hend : m + 1 ≤ (w.cfg ⟨T, by omega⟩).2 := by
      have : (w.cfg ⟨T, by omega⟩).2 = m + 2 := congrArg Prod.snd hlast; omega
    obtain ⟨t, ht_pair, ht_pos, ht_first⟩ :=
      w.exists_first_ge (t₀ := 0) (t₁ := T) (target := m + 1) (Nat.zero_le _) le_rfl hstart hend
    have htT : t ≤ T := ht_pair.2
    let r := (w.cfg ⟨t, by omega⟩).1
    refine ⟨r, ?_, ?_⟩
    · let w1_raw := w.subwalk (a := 0) (b := t) (Nat.zero_le _) htT
      refine ⟨t - 0, ⟨w1_raw.cfg, w1_raw.step_valid, fun i => by
        refine ⟨(w1_raw.in_bounds i).1, ?_⟩
        dsimp only [w1_raw]; rw [ZWalk.subwalk_cfg]
        have := ht_first i.val (Nat.zero_le _) i.isLt
        simpa using Nat.le_of_lt_succ this⟩,
        by change w1_raw.cfg 0 = (p, 1); rw [ZWalk.subwalk_zero]; exact h0,
        by change w1_raw.cfg (Fin.last _) = (r, m + 1); rw [ZWalk.subwalk_last]
           exact Prod.ext rfl ht_pos⟩
    · let w2 := w.subwalk (a := t) (b := T) htT le_rfl
      refine ⟨T - t, w2,
        by dsimp only [w2]; rw [ZWalk.subwalk_zero]; exact Prod.ext rfl ht_pos,
        by dsimp only [w2]; rw [ZWalk.subwalk_last]; exact hlast⟩
  · rintro ⟨r, ⟨T₁, w₁, h01, hl1⟩, ⟨T₂, w₂, h02, hl2⟩⟩
    refine ⟨T₁ + T₂,
      (w₁.widen le_rfl (Nat.le_succ m)).append w₂
        (by rw [ZWalk.widen_cfg]; exact hl1.trans h02.symm),
      by rw [ZWalk.append_zero, ZWalk.widen_cfg, h01],
      by rw [ZWalk.append_last, hl2]⟩

/-- Factorization of LR-traversals at length `m ≥ n ^ 2 + 1` into a fixed prefix of length
`n ^ 2 + 1` followed by a walk in `UGraph M`. -/
theorem lrTrav_factor [Fintype Q] {M : ForgettingLA α Q} {m : ℕ}
    (hm : (Fintype.card Q) ^ 2 + 1 ≤ m) {p q : Q} :
    LRTrav M m p q ↔
      ∃ r, LRTrav M ((Fintype.card Q) ^ 2 + 1) p r ∧
        RelPow (UGraph M) (m - ((Fintype.card Q) ^ 2 + 1)) r q := by
  let B := (Fintype.card Q) ^ 2 + 1
  obtain ⟨k, rfl⟩ : ∃ k, m = B + k := ⟨m - B, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction k generalizing q with
  | zero => simp only [Nat.add_zero, relPow_zero, exists_eq_right]; rfl
  | succ k ih =>
    rw [← Nat.add_assoc, lrTrav_succ_iff (by omega)]
    constructor
    · rintro ⟨r', hr', hU⟩
      rw [leftUTurn_eq_uGraph (by omega)] at hU
      obtain ⟨r, hpref, hpow⟩ := (ih (by omega)).mp hr'
      exact ⟨r, hpref, hpow.trans ((relPow_one _ _ _).mpr hU)⟩
    · rintro ⟨r, hpref, hpow⟩
      obtain ⟨r', hpow', hstep⟩ := RelPow.split (a := k) (b := 1) hpow
      refine ⟨r', (ih (by omega)).mpr ⟨r, hpref, hpow'⟩, ?_⟩
      rw [leftUTurn_eq_uGraph (by omega)]
      exact (relPow_one _ _ _).mp hstep

/-- Factorization of RL-traversals at length `m ≥ n ^ 2 + 1` into a fixed prefix followed by a
walk in `VGraph M`. -/
theorem rlTrav_factor [Fintype Q] {M : ForgettingLA α Q} {m : ℕ}
    (hm : (Fintype.card Q) ^ 2 + 1 ≤ m) {p q : Q} :
    RLTrav M m p q ↔
      ∃ r, RLTrav M ((Fintype.card Q) ^ 2 + 1) p r ∧
        RelPow (VGraph M) (m - ((Fintype.card Q) ^ 2 + 1)) r q := by
  rw [rlTrav_iff_lrTrav_flip, lrTrav_factor hm]
  simp only [rlTrav_iff_lrTrav_flip]
  rfl

/-! ### 3. Shared-vertex period equality (`UGraph` vs `VGraph`) and Landau bound -/

private lemma relPow_uGraph_to_zWalk [Fintype Q] {M : ForgettingLA α Q} {k pos : ℕ}
    (hpos : (Fintype.card Q) ^ 2 + 1 ≤ pos) {u v : Q} (h : RelPow (UGraph M) k u v) :
    ∃ (T : ℕ) (w : ZWalk M 1 (pos + k - 1) T),
      w.cfg 0 = (u, pos) ∧ w.cfg (Fin.last T) = (v, pos + k) := by
  induction k generalizing u pos with
  | zero =>
    rw [relPow_zero] at h
    subst h
    exact ⟨0, ⟨fun _ => (u, pos), fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩, rfl, rfl⟩
  | succ k ih =>
    rw [relPow_succ] at h
    obtain ⟨w₀, huw, hwv⟩ := h
    obtain ⟨T₁, z₁, hz1_0, hz1_last⟩ := huw
    obtain ⟨T₂, z₂, hz2_0, hz2_last⟩ := ih (pos := pos + 1) (by omega) hwv
    let Δ := pos - ((Fintype.card Q) ^ 2 + 1)
    let z₁' : ZWalk M 1 (pos + (k + 1) - 1) T₁ :=
      (z₁.shiftRight le_rfl Δ).widen (by omega) (by omega)
    let z₂' : ZWalk M 1 (pos + (k + 1) - 1) T₂ := z₂.widen le_rfl (by omega)
    have hjoin : z₁'.cfg (Fin.last T₁) = z₂'.cfg 0 := by
      dsimp only [z₁', z₂']
      rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, ZWalk.widen_cfg, hz1_last, hz2_0]
      exact Prod.ext rfl (by omega)
    refine ⟨T₁ + T₂, z₁'.append z₂' hjoin, ?_, ?_⟩
    · rw [ZWalk.append_zero]; dsimp only [z₁']
      rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hz1_0]
      exact Prod.ext rfl (by omega)
    · rw [ZWalk.append_last]; dsimp only [z₂']
      rw [ZWalk.widen_cfg, hz2_last]
      exact Prod.ext rfl (by omega)

private lemma relPow_vGraph_to_zWalk [Fintype Q] {M : ForgettingLA α Q} {k pos : ℕ}
    (hpos : k + 1 ≤ pos) {u v : Q} (h : RelPow (VGraph M) k u v) :
    ∃ (T : ℕ) (w : ZWalk M (pos - k + 1) (pos + (Fintype.card Q) ^ 2) T),
      w.cfg 0 = (u, pos) ∧ w.cfg (Fin.last T) = (v, pos - k) := by
  let H := pos + (Fintype.card Q) ^ 2 + 1
  have hflip_start : (Fintype.card Q) ^ 2 + 1 ≤ H - pos := by omega
  obtain ⟨T, z, hz0, hzlast⟩ := relPow_uGraph_to_zWalk (M := flipForgot M) hflip_start h
  let z_wide : ZWalk (flipForgot M) 1 (H - 1) T := z.widen le_rfl (by omega)
  let z_back : ZWalk M 1 (H - 1) T := z_wide.flip.castAutomaton (flipForgot_flipForgot M)
  have hcfg : ∀ i, z_back.cfg i = ((z.cfg i).1, H - (z.cfg i).2) := by
    intro i
    dsimp only [z_back]
    rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, ZWalk.widen_cfg]
    exact Prod.ext rfl (by omega)
  refine ⟨T, ⟨z_back.cfg, z_back.step_valid, fun t => ?_⟩, ?_, ?_⟩
  · rw [hcfg]
    have hbd := z.in_bounds t
    exact ⟨by omega, by omega⟩
  · rw [hcfg, hz0]; exact Prod.ext rfl (by omega)
  · rw [hcfg, hzlast]; exact Prod.ext rfl (by omega)

private lemma zWalk_to_relPow_uGraph [Fintype Q] {M : ForgettingLA α Q} {x₀ k T : ℕ}
    (hx₀ : (Fintype.card Q) ^ 2 + 1 ≤ x₀) (w : ZWalk M 1 (x₀ + k - 1) T) {u v : Q}
    (h0 : w.cfg 0 = (u, x₀)) (hlast : w.cfg (Fin.last T) = (v, x₀ + k)) :
    RelPow (UGraph M) k u v := by
  induction k generalizing u x₀ T with
  | zero =>
    cases T with
    | zero =>
      rw [relPow_zero]
      exact congrArg Prod.fst (h0.symm.trans hlast)
    | succ T' =>
      have hbd := (w.in_bounds 0).2
      have hp0 : (w.cfg (0 : Fin (T' + 1)).castSucc).2 = x₀ := congrArg Prod.snd h0
      omega
  | succ k ih =>
    have hstart : (w.cfg ⟨0, by omega⟩).2 ≤ x₀ + 1 := by
      have : (w.cfg ⟨0, by omega⟩).2 = x₀ := congrArg Prod.snd h0; omega
    have hend : x₀ + 1 ≤ (w.cfg ⟨T, by omega⟩).2 := by
      have : (w.cfg ⟨T, by omega⟩).2 = x₀ + (k + 1) := congrArg Prod.snd hlast; omega
    obtain ⟨t, ht_pair, ht_pos, ht_first⟩ :=
      w.exists_first_ge (t₀ := 0) (t₁ := T) (target := x₀ + 1) (Nat.zero_le _) le_rfl hstart hend
    have htT : t ≤ T := ht_pair.2
    let r := (w.cfg ⟨t, by omega⟩).1
    have hstep : UGraph M u r := by
      rw [← leftUTurn_eq_uGraph (d := x₀ - 1) (by omega)]
      let w1_raw := w.subwalk (a := 0) (b := t) (Nat.zero_le _) htT
      have hbd1 : ∀ i : Fin (t - 0),
          1 ≤ (w1_raw.cfg i.castSucc).2 ∧ (w1_raw.cfg i.castSucc).2 ≤ x₀ - 1 + 1 := fun i => by
        refine ⟨(w1_raw.in_bounds i).1, ?_⟩
        dsimp only [w1_raw]; rw [ZWalk.subwalk_cfg]
        have := ht_first i.val (Nat.zero_le _) i.isLt
        have : (w.cfg ⟨0 + i.castSucc.val, by omega⟩).2 < x₀ + 1 := by simpa using this
        omega
      refine ⟨t - 0, ⟨w1_raw.cfg, w1_raw.step_valid, hbd1⟩, ?_, ?_⟩
      · change w1_raw.cfg 0 = (u, x₀ - 1 + 1)
        rw [ZWalk.subwalk_zero]
        have h0' : w.cfg ⟨0, by omega⟩ = (u, x₀) := h0
        rw [h0']; exact Prod.ext rfl (by omega)
      · change w1_raw.cfg (Fin.last (t - 0)) = (r, x₀ - 1 + 2)
        rw [ZWalk.subwalk_last]
        exact Prod.ext rfl (by rw [ht_pos]; omega)
    let w2 : ZWalk M 1 ((x₀ + 1) + k - 1) (T - t) :=
      (w.subwalk (a := t) (b := T) htT le_rfl).widen le_rfl (by omega)
    have h2_0 : w2.cfg 0 = (r, x₀ + 1) := by
      dsimp only [w2]; rw [ZWalk.widen_cfg, ZWalk.subwalk_zero]; exact Prod.ext rfl ht_pos
    have h2_last : w2.cfg (Fin.last (T - t)) = (v, (x₀ + 1) + k) := by
      dsimp only [w2]; rw [ZWalk.widen_cfg, ZWalk.subwalk_last]
      have hlast' : w.cfg ⟨T, by omega⟩ = (v, x₀ + (k + 1)) := hlast
      rw [hlast']
      exact Prod.ext rfl (by omega)
    rw [relPow_succ]
    exact ⟨r, hstep, ih (by omega) w2 h2_0 h2_last⟩

/-- **Shared-Vertex Period Equality**: if a state `s` lies in nontrivial SCCs of both `UGraph M`
and `VGraph M`, then its two SCC periods are equal. -/
theorem sccPeriod_uGraph_eq_vGraph [Fintype Q] {M : ForgettingLA α Q} {s : Q}
    (hu : InNontrivialSCC (UGraph M) s) (hv : InNontrivialSCC (VGraph M) s) :
    sccPeriod (UGraph M) s = sccPeriod (VGraph M) s := by
  have hdiv : ∀ (M' : ForgettingLA α Q) {x : Q},
      InNontrivialSCC (UGraph M') x → InNontrivialSCC (VGraph M') x →
      sccPeriod (UGraph M') x ∣ sccPeriod (VGraph M') x := by
    intro M' x hxu hxv
    let n := Fintype.card Q
    let d := sccPeriod (UGraph M') x
    let e := sccPeriod (VGraph M') x
    have hd_pos : 0 < d := sccPeriod_pos hxu
    have he_pos : 0 < e := sccPeriod_pos hxv
    have hcard_u : sccCard (UGraph M') x ≤ n := sccCard_le_card _ _
    have hcard_v : sccCard (VGraph M') x ≤ n := sccCard_le_card _ _
    have hcombine : ∀ A B : ℕ, RelPow (UGraph M') A x x → RelPow (VGraph M') B x x →
        B + n ^ 2 < A → d ∣ A - B := by
      intro A B hA hB hlt
      let x₀ := B + n ^ 2 + 1
      let x_end := n ^ 2 + 1 + A
      obtain ⟨T₁, w₁, hw1_0, hw1_last⟩ := relPow_vGraph_to_zWalk (M := M') (pos := x₀)
        (by omega) hB
      obtain ⟨T₂, w₂, hw2_0, hw2_last⟩ := relPow_uGraph_to_zWalk (M := M') (pos := n ^ 2 + 1)
        le_rfl hA
      let w₁' : ZWalk M' 1 (x_end - 1) T₁ :=
        w₁.widen (by omega) (by change x₀ + n ^ 2 ≤ x_end - 1; omega)
      let w₂' : ZWalk M' 1 (x_end - 1) T₂ := w₂.widen le_rfl (by omega)
      have hjoin : w₁'.cfg (Fin.last T₁) = w₂'.cfg 0 := by
        dsimp only [w₁', w₂']
        rw [ZWalk.widen_cfg, ZWalk.widen_cfg, hw1_last, hw2_0]
        exact Prod.ext rfl (by omega)
      let w_all : ZWalk M' 1 (x₀ + (A - B) - 1) (T₁ + T₂) :=
        (w₁'.append w₂' hjoin).widen le_rfl (by omega)
      have hall_0 : w_all.cfg 0 = (x, x₀) := by
        dsimp only [w_all, w₁']
        rw [ZWalk.widen_cfg, ZWalk.append_zero, ZWalk.widen_cfg, hw1_0]
      have hall_last : w_all.cfg (Fin.last (T₁ + T₂)) = (x, x₀ + (A - B)) := by
        dsimp only [w_all, w₂']
        rw [ZWalk.widen_cfg, ZWalk.append_last, ZWalk.widen_cfg, hw2_last]
        exact Prod.ext rfl (by omega)
      exact sccPeriod_dvd hxu
        (zWalk_to_relPow_uGraph (by change n ^ 2 + 1 ≤ x₀; omega) w_all hall_0 hall_last)
    let k' := n ^ 2
    have hB1 : RelPow (VGraph M') (k' * e) x x := by
      apply scc_saturation hxv (SameSCC.refl _ _) (SameSCC.refl _ _) ((relPow_zero _ _ _).mpr rfl)
      · rw [Nat.ModEq, Nat.zero_mod, Nat.mul_mod_left]
      · have : (sccCard (VGraph M') x) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hcard_v 2
        have : n ^ 2 ≤ k' * e := Nat.le_mul_of_pos_right _ he_pos
        omega
    have hB2 : RelPow (VGraph M') ((k' + 1) * e) x x := by
      apply scc_saturation hxv (SameSCC.refl _ _) (SameSCC.refl _ _) ((relPow_zero _ _ _).mpr rfl)
      · rw [Nat.ModEq, Nat.zero_mod, Nat.mul_mod_left]
      · have : (sccCard (VGraph M') x) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hcard_v 2
        have : n ^ 2 ≤ (k' + 1) * e :=
          le_trans (by omega : n ^ 2 ≤ k' + 1) (Nat.le_mul_of_pos_right _ he_pos)
        omega
    let c := (k' + 1) * e + n ^ 2 + 1
    have hA : RelPow (UGraph M') (c * d) x x := by
      apply scc_saturation hxu (SameSCC.refl _ _) (SameSCC.refl _ _) ((relPow_zero _ _ _).mpr rfl)
      · rw [Nat.ModEq, Nat.zero_mod, Nat.mul_mod_left]
      · have : (sccCard (UGraph M') x) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hcard_u 2
        have : c ≤ c * d := Nat.le_mul_of_pos_right _ hd_pos
        omega
    have hc_le_cd : c ≤ c * d := Nat.le_mul_of_pos_right _ hd_pos
    have hk_le : k' * e ≤ (k' + 1) * e := Nat.mul_le_mul_right e (Nat.le_succ k')
    have hd1 : d ∣ c * d - k' * e := hcombine (c * d) (k' * e) hA hB1 (by omega)
    have hd2 : d ∣ c * d - (k' + 1) * e := hcombine (c * d) ((k' + 1) * e) hA hB2 (by omega)
    have hke1 : d ∣ k' * e := by
      have hcd : d ∣ c * d := dvd_mul_left d c
      have hsum : (c * d - k' * e) + k' * e = c * d := by omega
      rw [← hsum] at hcd
      exact (Nat.dvd_add_right hd1).mp hcd
    have hke2 : d ∣ (k' + 1) * e := by
      have hcd : d ∣ c * d := dvd_mul_left d c
      have hsum : (c * d - (k' + 1) * e) + (k' + 1) * e = c * d := by omega
      rw [← hsum] at hcd
      exact (Nat.dvd_add_right hd2).mp hcd
    have hstep : (k' + 1) * e = k' * e + e := by ring
    rw [hstep] at hke2
    exact (Nat.dvd_add_right hke1).mp hke2
  have h1 := hdiv M hu hv
  have h2 : sccPeriod (VGraph M) s ∣ sccPeriod (UGraph M) s := by
    have hff := flipForgot_flipForgot M
    have hU_flip : UGraph (flipForgot M) = VGraph M := rfl
    have hV_flip : VGraph (flipForgot M) = UGraph M := by
      funext p q; unfold VGraph; rw [hff]
    have h := hdiv (flipForgot M) (by rwa [hU_flip]) (by rwa [hV_flip])
    rwa [hU_flip, hV_flip] at h
  exact Nat.dvd_antisymm h1 h2

/-- Overlap equivalence relation joining nontrivial SCCs of `UGraph M` and `VGraph M`. -/
private def OverlapRel [Fintype Q] (M : ForgettingLA α Q) : Q → Q → Prop :=
  Relation.EqvGen (fun x y =>
    (InNontrivialSCC (UGraph M) x ∧ SameSCC (UGraph M) x y) ∨
    (InNontrivialSCC (VGraph M) x ∧ SameSCC (VGraph M) x y))

/-- **Overlap-Component Landau Bound**: the LCM of `digraphPeriod (UGraph M)` and
`digraphPeriod (VGraph M)` is at most `landau (Fintype.card Q)`. -/
theorem lcm_digraphPeriod_u_v_le_landau [Fintype Q] (M : ForgettingLA α Q) :
    Nat.lcm (digraphPeriod (UGraph M)) (digraphPeriod (VGraph M)) ≤ landau (Fintype.card Q) := by
  classical
  let per : Q → ℕ := fun x =>
    if InNontrivialSCC (UGraph M) x then sccPeriod (UGraph M) x
    else if InNontrivialSCC (VGraph M) x then sccPeriod (VGraph M) x
    else 1
  have hper_u : ∀ x, InNontrivialSCC (UGraph M) x → per x = sccPeriod (UGraph M) x :=
    fun x hx => by simp [per, hx]
  have hper_v : ∀ x, InNontrivialSCC (VGraph M) x → per x = sccPeriod (VGraph M) x := by
    intro x hx
    by_cases hxu : InNontrivialSCC (UGraph M) x
    · simp only [per, hxu, ↓reduceIte]
      exact sccPeriod_uGraph_eq_vGraph hxu hx
    · simp [per, hxu, hx]
  have hper_eq : ∀ x y, OverlapRel M x y → per x = per y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with ⟨ha, hs⟩ | ⟨ha, hs⟩
      · rw [hper_u a ha, hper_u b (inNontrivialSCC_of_sameSCC hs ha)]
        exact sccPeriod_eq_of_sameSCC hs ha
      · rw [hper_v a ha, hper_v b (inNontrivialSCC_of_sameSCC hs ha)]
        exact sccPeriod_eq_of_sameSCC hs ha
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hper_pos : ∀ x, 0 < per x := by
    intro x
    by_cases h1 : InNontrivialSCC (UGraph M) x
    · rw [hper_u x h1]; exact sccPeriod_pos h1
    · by_cases h2 : InNontrivialSCC (VGraph M) x
      · rw [hper_v x h2]; exact sccPeriod_pos h2
      · simp [per, h1, h2]
  let cls (x : Q) : Finset Q := Finset.univ.filter (OverlapRel M x)
  have hper_le_cls : ∀ x, per x ≤ (cls x).card := by
    intro x
    by_cases h1 : InNontrivialSCC (UGraph M) x
    · rw [hper_u x h1]
      have hcard : sccCard (UGraph M) x ≤ (cls x).card :=
        sccCard_le_of_subset (fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, .rel x z (Or.inl ⟨h1, hz⟩)⟩)
      exact le_trans (sccPeriod_le_card_scc h1) hcard
    · by_cases h2 : InNontrivialSCC (VGraph M) x
      · rw [hper_v x h2]
        have hcard : sccCard (VGraph M) x ≤ (cls x).card :=
          sccCard_le_of_subset (fun z hz => Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, .rel x z (Or.inr ⟨h2, hz⟩)⟩)
        exact le_trans (sccPeriod_le_card_scc h2) hcard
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
  have hsum_cards : ∑ C ∈ classes, C.card ≤ Fintype.card Q := by
    have hbi := Finset.card_biUnion (s := classes) (t := id)
      (fun C₁ hC₁ C₂ hC₂ hne => hcls_disj hC₁ hC₂ hne)
    simp only [id_eq] at hbi
    rw [← hbi]
    exact Finset.card_le_univ _
  have hcls_ne : ∀ C ∈ classes, ∃ x, C = cls x := by
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨x, -, rfl⟩ := hC
    exact ⟨x, rfl⟩
  let clsPer (C : Finset Q) : ℕ :=
    if h : C ∈ classes then per (hcls_ne C h).choose else 1
  have hclsPer_eq : ∀ x, clsPer (cls x) = per x := by
    intro x
    have hmem : cls x ∈ classes := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    simp only [clsPer, hmem, ↓reduceDIte]
    have hspec := (hcls_ne (cls x) hmem).choose_spec
    have hxin : x ∈ cls (hcls_ne (cls x) hmem).choose := by
      rw [← hspec]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl x⟩
    exact hper_eq _ x (Finset.mem_filter.mp hxin).2
  let L := classes.toList.map clsPer
  have hL_pos : ∀ p ∈ L, 0 < p := by
    intro p hp
    simp only [L, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨C, hC, rfl⟩ := hp
    obtain ⟨x, rfl⟩ := hcls_ne C hC
    rw [hclsPer_eq x]
    exact hper_pos x
  have hL_sum : L.sum ≤ Fintype.card Q := by
    have h1 : L.sum = ∑ C ∈ classes, clsPer C := by simp [L]
    rw [h1]
    calc ∑ C ∈ classes, clsPer C
        ≤ ∑ C ∈ classes, C.card := by
          apply Finset.sum_le_sum
          intro C hC
          obtain ⟨x, rfl⟩ := hcls_ne C hC
          rw [hclsPer_eq x]
          exact hper_le_cls x
      _ ≤ Fintype.card Q := hsum_cards
  have hL_le_landau : L.foldr Nat.lcm 1 ≤ landau (Fintype.card Q) :=
    lcm_le_landau hL_pos hL_sum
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
  have hper_dvd_L : ∀ x, per x ∣ L.foldr Nat.lcm 1 := by
    intro x
    apply hmem_dvd_foldr L
    rw [← hclsPer_eq x]
    exact List.mem_map.mpr ⟨cls x, Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩), rfl⟩
  have hU_dvd : digraphPeriod (UGraph M) ∣ L.foldr Nat.lcm 1 :=
    digraphPeriod_dvd (fun x hx => by rw [← hper_u x hx]; exact hper_dvd_L x)
  have hV_dvd : digraphPeriod (VGraph M) ∣ L.foldr Nat.lcm 1 :=
    digraphPeriod_dvd (fun x hx => by rw [← hper_v x hx]; exact hper_dvd_L x)
  have hlcm_dvd : Nat.lcm (digraphPeriod (UGraph M)) (digraphPeriod (VGraph M)) ∣
      L.foldr Nat.lcm 1 := Nat.lcm_dvd hU_dvd hV_dvd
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
  exact le_trans (Nat.le_of_dvd hL_foldr_pos hlcm_dvd) hL_le_landau

/-! ### 4. Decomposition of `ZExcursion`, main periodicity theorem, and single-excursion pumping -/

/-- Decomposition of any `ZExcursion M m δ p q`: either it never hits `0`, or it splits into an
RL-traversal to `0`, a right U-turn at `0`, and an LR-traversal from `0` to `m + 1`. -/
theorem zExcursion_decomp {M : ForgettingLA α Q} {m δ : ℕ} {p q : Q} :
    ZExcursion M m δ p q ↔
      (∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, m - δ) ∧ w.cfg (Fin.last T) = (q, m + 1)) ∨
      (∃ s₀ s₁ s₁',
        (∃ (T₁ : ℕ) (w₁ : ZWalk M 1 m T₁),
          w₁.cfg 0 = (p, m - δ) ∧ w₁.cfg (Fin.last T₁) = (s₀, 0)) ∧
        RightUTurn M m s₀ s₁ ∧
        (s₁', .right) ∈ M.δ s₁ .lend ∧
        LRTrav M m s₁' q) := by
  classical
  rw [zExcursion_iff]
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    by_cases hhit : ∃ t : Fin T, (w.cfg t.castSucc).2 = 0
    · right
      have hfirst_ex : ∃ t : ℕ, ∃ ht : t < T, (w.cfg ⟨t, by omega⟩).2 = 0 := by
        obtain ⟨t, ht⟩ := hhit; exact ⟨t.val, t.isLt, ht⟩
      let t₁ := Nat.find hfirst_ex
      obtain ⟨ht1_lt, ht1_pos⟩ := Nat.find_spec hfirst_ex
      change t₁ < T at ht1_lt
      change (w.cfg ⟨t₁, by omega⟩).2 = 0 at ht1_pos
      have ht1_min : ∀ s, (hs : s < t₁) → 1 ≤ (w.cfg ⟨s, by omega⟩).2 := by
        intro s hs
        by_contra h0s
        exact Nat.find_min hfirst_ex hs ⟨by omega, by omega⟩
      have hlast_ex : ∃ r : ℕ, ∃ hr : r < T, (w.cfg ⟨T - 1 - r, by omega⟩).2 = 0 :=
        ⟨T - 1 - t₁, by omega, by
          have : (⟨T - 1 - (T - 1 - t₁), by omega⟩ : Fin (T + 1)) = ⟨t₁, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this]; exact ht1_pos⟩
      let r := Nat.find hlast_ex
      obtain ⟨hr_lt, hr_pos⟩ := Nat.find_spec hlast_ex
      change r < T at hr_lt
      let t₂ := T - 1 - r
      have ht2_def : t₂ = T - 1 - r := rfl
      change (w.cfg ⟨t₂, by omega⟩).2 = 0 at hr_pos
      have ht12 : t₁ ≤ t₂ := by
        by_contra hgt
        exact Nat.find_min hlast_ex (by omega : T - 1 - t₁ < r) ⟨by omega, by
          have : (⟨T - 1 - (T - 1 - t₁), by omega⟩ : Fin (T + 1)) = ⟨t₁, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this]; exact ht1_pos⟩
      have ht2_last : ∀ s : ℕ, t₂ < s → (hs2 : s < T) → 1 ≤ (w.cfg ⟨s, by omega⟩).2 := by
        intro s hs1 hs2
        by_contra h0s
        exact Nat.find_min hlast_ex (by omega : T - 1 - s < r) ⟨by omega, by
          have : (⟨T - 1 - (T - 1 - s), by omega⟩ : Fin (T + 1)) = ⟨s, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this]; omega⟩
      let s₀ := (w.cfg ⟨t₁, by omega⟩).1
      let s₁ := (w.cfg ⟨t₂, by omega⟩).1
      have hstep2 := w.step_valid ⟨t₂, by omega⟩
      have hpos_t2 : w.cfg (⟨t₂, by omega⟩ : Fin T).castSucc = (s₁, 0) :=
        Prod.ext rfl hr_pos
      rw [hpos_t2, zStep_zero_iff] at hstep2
      let s₁' := (w.cfg ⟨t₂ + 1, by omega⟩).1
      have hstep2_δ : (s₁', .right) ∈ M.δ s₁ .lend := hstep2.1
      have hpos_t2_1 : (w.cfg ⟨t₂ + 1, by omega⟩).2 = 1 := hstep2.2
      refine ⟨s₀, s₁, s₁', ?_, ?_, hstep2_δ, ?_⟩
      · let w1_raw := w.subwalk (a := 0) (b := t₁) (Nat.zero_le _) (by omega)
        refine ⟨t₁ - 0, ⟨w1_raw.cfg, w1_raw.step_valid, fun i => by
          refine ⟨?_, (w1_raw.in_bounds i).2⟩
          dsimp only [w1_raw]; rw [ZWalk.subwalk_cfg]
          simpa using ht1_min i.val (by omega)⟩,
          by change w1_raw.cfg 0 = (p, m - δ); rw [ZWalk.subwalk_zero]; exact h0,
          by change w1_raw.cfg (Fin.last _) = (s₀, 0); rw [ZWalk.subwalk_last]
             exact Prod.ext rfl ht1_pos⟩
      · let w2 := w.subwalk (a := t₁) (b := t₂) ht12 (by omega)
        refine ⟨t₂ - t₁, w2,
          by dsimp only [w2]; rw [ZWalk.subwalk_zero]; exact Prod.ext rfl ht1_pos,
          by dsimp only [w2]; rw [ZWalk.subwalk_last]; exact Prod.ext rfl hr_pos⟩
      · let w3_raw := w.subwalk (a := t₂ + 1) (b := T) (by omega) le_rfl
        refine ⟨T - (t₂ + 1), ⟨w3_raw.cfg, w3_raw.step_valid, fun i => by
          refine ⟨?_, (w3_raw.in_bounds i).2⟩
          dsimp only [w3_raw]; rw [ZWalk.subwalk_cfg]
          exact ht2_last (t₂ + 1 + i.val) (by omega) (by omega)⟩,
          by change w3_raw.cfg 0 = (s₁', 1); rw [ZWalk.subwalk_zero]
             exact Prod.ext rfl hpos_t2_1,
          by change w3_raw.cfg (Fin.last _) = (q, m + 1); rw [ZWalk.subwalk_last]; exact hlast⟩
    · left
      push Not at hhit
      exact ⟨T, ⟨w.cfg, w.step_valid, fun t => ⟨by have := hhit t; omega, (w.in_bounds t).2⟩⟩,
        h0, hlast⟩
  · rintro (⟨T, w, h0, hlast⟩ | ⟨s₀, s₁, s₁', ⟨T₁, w₁, h01, hl1⟩, ⟨T₂, w₂, h02, hl2⟩, hδ,
        ⟨T₃, w₃, h03, hl3⟩⟩)
    · refine ⟨T, w.widen (Nat.zero_le 1) le_rfl, ?_, ?_⟩
      · rw [ZWalk.widen_cfg, h0]
      · rw [ZWalk.widen_cfg, hlast]
    · let w12 := (w₁.widen (Nat.zero_le 1) le_rfl).append w₂
        (by rw [ZWalk.widen_cfg]; exact hl1.trans h02.symm)
      have hw12_last : w12.cfg (Fin.last (T₁ + T₂)) = (s₁, 0) := by
        dsimp only [w12]; rw [ZWalk.append_last, hl2]
      let w_step : ZWalk M 0 m 1 :=
        ⟨fun i => if i = 0 then (s₁, 0) else (s₁', 1), fun t => by
          have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [zStep_zero_iff, hδ],
          fun t => by have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp⟩
      let w3' : ZWalk M 0 m (1 + T₃) := w_step.append (w₃.widen (Nat.zero_le 1) le_rfl)
        (by simp [w_step, ZWalk.widen_cfg, h03])
      refine ⟨(T₁ + T₂) + (1 + T₃), w12.append w3' (by
          rw [hw12_last]; dsimp only [w3']; rw [ZWalk.append_zero]; rfl),
        by rw [ZWalk.append_zero]; dsimp only [w12]; rw [ZWalk.append_zero, ZWalk.widen_cfg, h01],
        by rw [ZWalk.append_last]; dsimp only [w3']; rw [ZWalk.append_last, ZWalk.widen_cfg, hl3]⟩

private lemma relPow_periodic_mul [Fintype Q] {E : Q → Q → Prop} {u v : Q} {t k : ℕ}
    (ht : 4 * (Fintype.card Q) ^ 2 ≤ t) :
    RelPow E t u v ↔ RelPow E (t + k * digraphPeriod E) u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : t + (k + 1) * digraphPeriod E = (t + k * digraphPeriod E) + digraphPeriod E := by
      ring
    rw [hstep, ← relPow_periodic (by omega : 4 * (Fintype.card Q) ^ 2 ≤ t + k * digraphPeriod E)]
    exact ih

private lemma pureZ_excursion_zero_iff_leftUTurn {M : ForgettingLA α Q} {m : ℕ} (hm : 1 ≤ m)
    {p q : Q} :
    (∃ (T : ℕ) (w : ZWalk M 1 m T), w.cfg 0 = (p, m) ∧ w.cfg (Fin.last T) = (q, m + 1)) ↔
      LeftUTurn M (m - 1) p q := by
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    refine ⟨T, w.widen le_rfl (by omega), ?_, ?_⟩
    · rw [ZWalk.widen_cfg, h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.widen_cfg, hlast]; exact Prod.ext rfl (by omega)
  · rintro ⟨T, w, h0, hlast⟩
    refine ⟨T, w.widen le_rfl (by omega), ?_, ?_⟩
    · rw [ZWalk.widen_cfg, h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.widen_cfg, hlast]; exact Prod.ext rfl (by omega)

/-- **Ultimate Periodicity of Frozen-Tape Transition Tables** (`[MP01, Theorem 3.5]`, Section 3 of
`arXiv:2307.16700`, lines 463–523):
For every `n`-state `ForgettingLA`, there exists a period `0 < ℓ ≤ landau n` such that
`transTable M m = transTable M (m + ℓ)` for every `m > 5 * n ^ 2`. -/
theorem transTable_periodic [Fintype Q] (M : ForgettingLA α Q) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ landau (Fintype.card Q) ∧
      ∀ m > 5 * (Fintype.card Q) ^ 2, transTable M m = transTable M (m + ℓ) := by
  let n := Fintype.card Q
  let ℓ := Nat.lcm (digraphPeriod (UGraph M)) (digraphPeriod (VGraph M))
  have hℓ_pos : 0 < ℓ :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (digraphPeriod_pos _).ne' (digraphPeriod_pos _).ne')
  refine ⟨ℓ, hℓ_pos, lcm_digraphPeriod_u_v_le_landau M, fun m hm => ?_⟩
  ext p q
  have hm_ge : 5 * n ^ 2 + 1 ≤ m := hm
  obtain ⟨ku, hku⟩ := Nat.dvd_lcm_left (digraphPeriod (UGraph M)) (digraphPeriod (VGraph M))
  obtain ⟨kv, hkv⟩ := Nat.dvd_lcm_right (digraphPeriod (UGraph M)) (digraphPeriod (VGraph M))
  have hℓ_u : ℓ = ku * digraphPeriod (UGraph M) := by rw [Nat.mul_comm]; exact hku
  have hℓ_v : ℓ = kv * digraphPeriod (VGraph M) := by rw [Nat.mul_comm]; exact hkv
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
  have hm_pos : 0 < m := by omega
  have hm_ge_b : n ^ 2 + 1 ≤ m := by omega
  have hm_sub_ge : 4 * n ^ 2 ≤ m - (n ^ 2 + 1) := by omega
  rw [transTable_eq_zExcursion, transTable_eq_zExcursion]
  rw [zExcursion_decomp, zExcursion_decomp]
  simp only [Nat.sub_zero]
  apply or_congr
  · rw [pureZ_excursion_zero_iff_leftUTurn (by omega),
      pureZ_excursion_zero_iff_leftUTurn (by omega),
      leftUTurn_eq_uGraph (by change n ^ 2 ≤ m - 1; omega),
      leftUTurn_eq_uGraph (by change n ^ 2 ≤ m + ℓ - 1; omega)]
  · apply exists_congr; intro s₀
    apply exists_congr; intro s₁
    apply exists_congr; intro s₁'
    apply and_congr
    · change RLTrav M m p s₀ ↔ RLTrav M (m + ℓ) p s₀
      rw [rlTrav_factor hm_ge_b, rlTrav_factor (by change n ^ 2 + 1 ≤ m + ℓ; omega)]
      apply exists_congr; intro r
      apply and_congr Iff.rfl
      have hsub : m + ℓ - (n ^ 2 + 1) = (m - (n ^ 2 + 1)) + kv * digraphPeriod (VGraph M) := by
        omega
      change RelPow (VGraph M) (m - (n ^ 2 + 1)) r s₀ ↔
        RelPow (VGraph M) (m + ℓ - (n ^ 2 + 1)) r s₀
      rw [hsub]
      exact relPow_periodic_mul hm_sub_ge
    · apply and_congr
      · exact ⟨fun h => rightUTurn_mono (by change n ^ 2 + 1 ≤ m + ℓ; omega) (rightUTurn_bound h),
          fun h => rightUTurn_mono hm_ge_b (rightUTurn_bound h)⟩
      · apply and_congr Iff.rfl
        rw [lrTrav_factor hm_ge_b, lrTrav_factor (by change n ^ 2 + 1 ≤ m + ℓ; omega)]
        apply exists_congr; intro r
        apply and_congr Iff.rfl
        have hsub : m + ℓ - (n ^ 2 + 1) = (m - (n ^ 2 + 1)) + ku * digraphPeriod (UGraph M) := by
          omega
        change RelPow (UGraph M) (m - (n ^ 2 + 1)) r q ↔
          RelPow (UGraph M) (m + ℓ - (n ^ 2 + 1)) r q
        rw [hsub]
        exact relPow_periodic_mul hm_sub_ge

/-- **Single-Excursion Bounded-Period Pumping** (used for the unconditional disproofs of
Corollary 1 / `cor:Lnl-upperbound3` and Corollary 3 / `cor:Jnl-LF`):
any frozen-tape excursion `ZExcursion M m δ p q` with `δ ≤ 1` and `m ≥ 3 * n ^ 2 + 3` can be
pumped by arbitrary multiples of some `P` satisfying `1 ≤ P ≤ max n ((n / 2) * ((n + 1) / 2))`. -/
theorem zExcursion_pump_small [Fintype Q] {M : ForgettingLA α Q} {m δ : ℕ}
    (hm : 3 * (Fintype.card Q) ^ 2 + 3 ≤ m) (hδ : δ ≤ 1) {p q : Q}
    (h : ZExcursion M m δ p q) :
    ∃ P : ℕ, 1 ≤ P ∧
      P ≤ max (Fintype.card Q) ((Fintype.card Q / 2) * ((Fintype.card Q + 1) / 2)) ∧
      ∀ k : ℕ, ZExcursion M (m + k * P) δ p q := by
  let n := Fintype.card Q
  change 3 * n ^ 2 + 3 ≤ m at hm
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
  rw [zExcursion_decomp] at h
  rcases h with ⟨T, w, h0, hlast⟩ | ⟨s₀, s₁, s₁', ⟨T₁, w₁, h01, hl1⟩, hru, hδ_lend, hlr⟩
  · refine ⟨1, le_rfl, le_trans hn_pos (le_max_left _ _), fun k => ?_⟩
    rw [zExcursion_decomp]
    left
    refine ⟨T, (w.shiftRight le_rfl (k * 1)).widen (by omega) (by omega), ?_, ?_⟩
    · rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, h0]; exact Prod.ext rfl (by omega)
    · rw [ZWalk.widen_cfg, ZWalk.shiftRight_cfg, hlast]; exact Prod.ext rfl (by omega)
  · let w1f := w₁.flip
    have h1f_start : (w1f.cfg ⟨0, by omega⟩).2 ≤ n ^ 2 + 2 := by
      have : w1f.cfg 0 = (p, m + 1 - (m - δ)) := by rw [ZWalk.flip_cfg, h01]
      change (w1f.cfg 0).2 ≤ n ^ 2 + 2
      rw [this]; dsimp only; omega
    have h1f_end : n ^ 2 + 2 ≤ (w1f.cfg ⟨T₁, by omega⟩).2 := by
      have : w1f.cfg (Fin.last T₁) = (s₀, m + 1 - 0) := by rw [ZWalk.flip_cfg, hl1]
      change n ^ 2 + 2 ≤ (w1f.cfg (Fin.last T₁)).2
      rw [this]; dsimp only; omega
    obtain ⟨tv, htv_pair, htv_pos, htv_first⟩ :=
      w1f.exists_first_ge (t₀ := 0) (t₁ := T₁) (target := n ^ 2 + 2)
        (Nat.zero_le _) le_rfl h1f_start h1f_end
    have htvT : tv ≤ T₁ := htv_pair.2
    let rV := (w1f.cfg ⟨tv, by omega⟩).1
    let w1f_pref_raw := w1f.subwalk (a := 0) (b := tv) (Nat.zero_le _) htvT
    let w1f_pref : ZWalk (flipForgot M) 1 (n ^ 2 + 1) (tv - 0) :=
      ⟨w1f_pref_raw.cfg, w1f_pref_raw.step_valid, fun i => by
        refine ⟨(w1f_pref_raw.in_bounds i).1, ?_⟩
        dsimp only [w1f_pref_raw]; rw [ZWalk.subwalk_cfg]
        have := htv_first i.val (Nat.zero_le _) i.isLt
        have : (w1f.cfg ⟨0 + i.castSucc.val, by omega⟩).2 < n ^ 2 + 2 := by simpa using this
        omega⟩
    have hw1f_pref_0 : w1f_pref.cfg 0 = (p, 1 + δ) := by
      change w1f_pref_raw.cfg 0 = (p, 1 + δ)
      dsimp only [w1f_pref_raw]; rw [ZWalk.subwalk_zero]
      have h0f : w1f.cfg ⟨0, by omega⟩ = (p, m + 1 - (m - δ)) := by
        change w1f.cfg 0 = _; dsimp only [w1f]; rw [ZWalk.flip_cfg, h01]
      rw [h0f]
      exact Prod.ext rfl (by omega)
    have hw1f_pref_last : w1f_pref.cfg (Fin.last (tv - 0)) = (rV, n ^ 2 + 2) := by
      change w1f_pref_raw.cfg (Fin.last (tv - 0)) = (rV, n ^ 2 + 2)
      dsimp only [w1f_pref_raw]; rw [ZWalk.subwalk_last]
      exact Prod.ext rfl htv_pos
    let w1f_suf : ZWalk (flipForgot M) 1 ((n ^ 2 + 2) + (m - (n ^ 2 + 1)) - 1) (T₁ - tv) :=
      (w1f.subwalk (a := tv) (b := T₁) htvT le_rfl).widen le_rfl (by omega)
    have hw1f_suf_0 : w1f_suf.cfg 0 = (rV, n ^ 2 + 2) := by
      dsimp only [w1f_suf]; rw [ZWalk.widen_cfg, ZWalk.subwalk_zero]; exact Prod.ext rfl htv_pos
    have hw1f_suf_last : w1f_suf.cfg (Fin.last (T₁ - tv)) =
        (s₀, (n ^ 2 + 2) + (m - (n ^ 2 + 1))) := by
      dsimp only [w1f_suf]; rw [ZWalk.widen_cfg, ZWalk.subwalk_last]
      have hlf : w1f.cfg ⟨T₁, by omega⟩ = (s₀, m + 1 - 0) := by
        change w1f.cfg (Fin.last T₁) = _; dsimp only [w1f]; rw [ZWalk.flip_cfg, hl1]
      rw [hlf]
      exact Prod.ext rfl (by omega)
    have hV_pow : RelPow (VGraph M) (m - (n ^ 2 + 1)) rV s₀ :=
      zWalk_to_relPow_uGraph (M := flipForgot M) (by change n ^ 2 + 1 ≤ n ^ 2 + 2; omega)
        w1f_suf hw1f_suf_0 hw1f_suf_last
    have hlen_ge : 2 * (Fintype.card Q) ^ 2 ≤ m - (n ^ 2 + 1) := by
      change 2 * n ^ 2 ≤ m - (n ^ 2 + 1); omega
    obtain ⟨wV, hwV_nt, hV_pump⟩ := relPow_pump_single_scc hV_pow hlen_ge
    obtain ⟨rU, hlr_pref, hU_pow⟩ :=
      (lrTrav_factor (by change n ^ 2 + 1 ≤ m; omega)).mp hlr
    obtain ⟨wU, hwU_nt, hU_pump⟩ := relPow_pump_single_scc hU_pow hlen_ge
    let d := sccPeriod (UGraph M) wU
    let e := sccPeriod (VGraph M) wV
    let P := Nat.lcm d e
    have hd_pos : 0 < d := sccPeriod_pos hwU_nt
    have he_pos : 0 < e := sccPeriod_pos hwV_nt
    have hP_pos : 1 ≤ P := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd_pos.ne' he_pos.ne')
    have hP_le : P ≤ max n ((n / 2) * ((n + 1) / 2)) := by
      classical
      by_cases hoverlap : ∃ z : Q, SameSCC (UGraph M) wU z ∧ SameSCC (VGraph M) wV z
      · obtain ⟨z, hzu, hzv⟩ := hoverlap
        have hde : d = e := by
          calc d = sccPeriod (UGraph M) z := sccPeriod_eq_of_sameSCC hzu hwU_nt
            _ = sccPeriod (VGraph M) z := sccPeriod_uGraph_eq_vGraph
              (inNontrivialSCC_of_sameSCC hzu hwU_nt) (inNontrivialSCC_of_sameSCC hzv hwV_nt)
            _ = e := (sccPeriod_eq_of_sameSCC hzv hwV_nt).symm
        have hPeq : P = d := by simp [P, hde]
        have hd_le : d ≤ n := le_trans (sccPeriod_le_card_scc hwU_nt) (sccCard_le_card _ _)
        exact le_trans (by omega : P ≤ n) (le_max_left _ _)
      · push Not at hoverlap
        have hsum_scc : sccCard (UGraph M) wU + sccCard (VGraph M) wV ≤ n :=
          sccCard_add_le_of_disjoint (fun z ⟨hzu, hzv⟩ => hoverlap z hzu hzv)
        have hde_sum : d + e ≤ n :=
          le_trans (Nat.add_le_add (sccPeriod_le_card_scc hwU_nt) (sccPeriod_le_card_scc hwV_nt))
            hsum_scc
        have hlcm_le : P ≤ d * e := by
          have hmul := Nat.gcd_mul_lcm d e
          have hgcd : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd_pos
          nlinarith
        have hprod_le : d * e ≤ (n / 2) * ((n + 1) / 2) := by
          have h1 : 4 * (d * e) ≤ (d + e) ^ 2 := by
            have : (d + e) ^ 2 = 4 * (d * e) + (d - e) ^ 2 ∨
                (d + e) ^ 2 = 4 * (d * e) + (e - d) ^ 2 := by
              rcases le_total e d with hle | hle
              · left; zify [hle]; ring
              · right; zify [hle]; ring
            omega
          have h2 : (d + e) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hde_sum 2
          have h3 : 4 * ((n / 2) * ((n + 1) / 2)) + (n % 2) = n ^ 2 := by
            rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
            · have hq : (n + 1) / 2 = n / 2 := by omega
              rw [hq, hmod]
              have hn2 : n = 2 * (n / 2) := by omega
              conv_rhs => rw [hn2]
              ring
            · have hq : (n + 1) / 2 = n / 2 + 1 := by omega
              rw [hq, hmod]
              have hn2 : n = 2 * (n / 2) + 1 := by omega
              conv_rhs => rw [hn2]
              ring
          have hmod_le : n % 2 ≤ 1 := by omega
          omega
        exact le_trans (le_trans hlcm_le hprod_le) (le_max_right _ _)
    obtain ⟨qu, hqu⟩ := Nat.dvd_lcm_left d e
    obtain ⟨qv, hqv⟩ := Nat.dvd_lcm_right d e
    refine ⟨P, hP_pos, hP_le, fun k => ?_⟩
    rw [zExcursion_decomp]
    right
    refine ⟨s₀, s₁, s₁', ?_, rightUTurn_mono (by omega) hru, hδ_lend, ?_⟩
    · have hV_new : RelPow (VGraph M) (m + k * P - (n ^ 2 + 1)) rV s₀ := by
        have heq : m + k * P - (n ^ 2 + 1) = (m - (n ^ 2 + 1)) + (k * qv) * e := by
          have hP' : P = qv * e := by rw [Nat.mul_comm]; exact hqv
          have hkmul : k * P = (k * qv) * e := by rw [hP']; ring
          omega
        rw [heq]
        exact hV_pump (k * qv)
      obtain ⟨Ts, ws, hws0, hwslast⟩ :=
        relPow_uGraph_to_zWalk (M := flipForgot M) (pos := n ^ 2 + 2)
          (by change n ^ 2 + 1 ≤ n ^ 2 + 2; omega) hV_new
      let ws' : ZWalk (flipForgot M) 1 (m + k * P) Ts := ws.widen le_rfl (by omega)
      let wp' : ZWalk (flipForgot M) 1 (m + k * P) (tv - 0) := w1f_pref.widen le_rfl (by omega)
      let wall_f := wp'.append ws' (by
        dsimp only [wp', ws']; rw [ZWalk.widen_cfg, ZWalk.widen_cfg, hw1f_pref_last, hws0])
      let wall : ZWalk M 1 (m + k * P) ((tv - 0) + Ts) :=
        wall_f.flip.castAutomaton (flipForgot_flipForgot M)
      refine ⟨(tv - 0) + Ts, wall, ?_, ?_⟩
      · dsimp only [wall, wall_f, wp']
        rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, ZWalk.append_zero, ZWalk.widen_cfg,
          hw1f_pref_0]
        exact Prod.ext rfl (by omega)
      · dsimp only [wall, wall_f, ws']
        rw [ZWalk.castAutomaton_cfg, ZWalk.flip_cfg, ZWalk.append_last, ZWalk.widen_cfg, hwslast]
        exact Prod.ext rfl (by omega)
    · rw [lrTrav_factor (by change n ^ 2 + 1 ≤ m + k * P; omega)]
      refine ⟨rU, hlr_pref, ?_⟩
      have heq : m + k * P - (n ^ 2 + 1) = (m - (n ^ 2 + 1)) + (k * qu) * d := by
        have hP' : P = qu * d := by rw [Nat.mul_comm]; exact hqu
        have hkmul : k * P = (k * qu) * d := by rw [hP']; ring
        omega
      change RelPow (UGraph M) (m + k * P - (n ^ 2 + 1)) rU q
      rw [heq]
      exact hU_pump (k * qu)

end Papers.arxiv_2307_16700
