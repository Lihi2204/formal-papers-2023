module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Pattanayak, Andrzej Pelc,
   "Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs", arXiv:2310.01136,
   https://arxiv.org/abs/2310.01136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01136.TreasureHunt
public import Papers.arxiv_2310_01136.Tape
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Rendezvous: Algorithm URV, Upper Bound, Lower Bound, and Discrepancy Analysis

Formalizes Section 3 ("Universal Rendezvous") of Pattanayak and Pelc, *Deterministic Treasure Hunt
and Rendezvous in Arbitrary Connected Graphs* (`arXiv:2310.01136`), proving all results
unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2310_01136.URVPhase`, `URVState`, `urvAlg`: Deterministic synchronous universal
  rendezvous algorithm `URV` (`main.tex:458-460`) combining `Trans(ℓ)`/`Tape(ℓ)`, the UTH path
  ordering `(π₁*, π₂*, ...)`, and the quadratic schedule `a_i = 3 i²`.
- `Papers.arxiv_2310_01136.K2`: The connected two-node graph (`main.tex:494`).
- `Papers.arxiv_2310_01136.ShortcutGraph`: 4-vertex finite connected graph witnessing Discrepancy
  2 (`main.tex:445, 481`).

## Main results

- `Papers.arxiv_2310_01136.urvAlg_rendezvous_time` (Theorem 3.1, `main.tex:463-466`): Algorithm
  `URV` accomplishes rendezvous in every connected graph in time
  `≤ 12288 * (W(v₁, v₂) * Nat.log 2 L) ^ 3`, hence `O((W(v₁, v₂) * log L) ^ 3)` and polynomial in
  `max(W(v₁, v₂), log L)` (`urvAlg_rendezvous_time_real`, `urvAlg_rendezvous_poly_max`).
- `Papers.arxiv_2310_01136.urvAlg_universal`: Algorithm `URV` is a universal rendezvous
  algorithm (universe-polymorphic).
- `Papers.arxiv_2310_01136.rendezvous_lower_bound_logL_K2`,
  `rendezvous_lower_bound_logL_tree`, `rendezvous_lower_bound_weight_tree`,
  `rendezvous_lower_bound_max` (Proposition 3.1, `main.tex:489-491`): No universal rendezvous
  algorithm can beat `Θ(max(W(v₁, v₂), log L))`, holding on `K2` (for `log L`) and on
  `SymInfTree` (for both `log L` and `W(v₁, v₂)`).
- `Papers.arxiv_2310_01136.shortestPath_uthIndex_gt_symWeight`: Discrepancy 2 counterexample
  showing the UTH index of the unique shortest path can exceed `W(v₁, v₂)` arbitrarily.
- Joint non-vacuity witnesses (`nonvacuity_treasureHunt`, `nonvacuity_rendezvous`).
-/

public section

namespace Papers.arxiv_2310_01136

universe u v

/-! ### Algorithm `URV` (`main.tex:458-460`) -/

/-- Execution phase within a single bit of Algorithm `URV`. -/
public inductive URVPhase where
  /-- Staying idle at the starting node (either on a `0`-bit or after early backtracking). -/
  | idle : URVPhase
  /-- Traversing forward along the segment's UTH path. -/
  | forward : URVPhase
  /-- Waiting at the endpoint of the traversed UTH path. -/
  | waitEnd : URVPhase
  /-- Retracing the reverse path back to the starting node. -/
  | back : URVPhase
  deriving DecidableEq

/-- Internal state of an agent executing Algorithm `URV`. -/
@[ext]
public structure URVState where
  /-- The agent's positive integer label `ℓ`. -/
  label : ℕ
  /-- 0-based index of the tape bit currently being processed (`i = bitIdx + 1`). -/
  bitIdx : ℕ
  /-- Number of rounds remaining in the current bit (initialized to `3(bitIdx + 1)²`). -/
  remRounds : ℕ
  /-- Current phase within this bit. -/
  phase : URVPhase
  /-- Remaining forward ports of the segment's path. -/
  fwdRem : List ℕ
  /-- Entry ports accumulated during forward traversal for backtracking. -/
  revStack : List ℕ
  /-- Whether the next `recv` call should record the entry port onto `revStack`. -/
  pushOnRecv : Bool

/-- Initial state at the start of 0-indexed bit `bitIdx` for label `ℓ`. -/
public def urvInitBit (ℓ bitIdx : ℕ) : URVState :=
  let a := bitDur (bitIdx + 1)
  if tape ℓ bitIdx then
    { label := ℓ
      bitIdx := bitIdx
      remRounds := a
      phase := .forward
      fwdRem := uthPath (bitIdx / (trans ℓ).length)
      revStack := []
      pushOnRecv := false }
  else
    { label := ℓ
      bitIdx := bitIdx
      remRounds := a
      phase := .idle
      fwdRem := []
      revStack := []
      pushOnRecv := false }

private theorem urvInitBit_pushOnRecv (ℓ bitIdx : ℕ) :
    (urvInitBit ℓ bitIdx).pushOnRecv = false := by
  unfold urvInitBit
  split <;> rfl

private def urvAdvance (s : URVState) : URVState :=
  if s.remRounds = 0 then urvInitBit s.label (s.bitIdx + 1) else s

/-- Deterministic synchronous universal rendezvous algorithm `URV` (`main.tex:458-460`). -/
public def urvAlg : RendezvousAlg URVState where
  init ℓ _ := urvInitBit ℓ 0
  round s d :=
    match s.phase with
    | .idle =>
      let s' := { s with remRounds := s.remRounds - 1, pushOnRecv := false }
      (none, urvAdvance s')
    | .forward =>
      match s.fwdRem with
      | [] =>
        let s' := { s with
          remRounds := s.remRounds - 1, phase := .idle, pushOnRecv := false }
        (none, urvAdvance s')
      | p :: ps =>
        if 1 ≤ p ∧ (p : ℕ∞) ≤ d then
          let nextPhase := if ps = [] then URVPhase.waitEnd else URVPhase.forward
          let s' := { s with
            remRounds := s.remRounds - 1, phase := nextPhase, fwdRem := ps, pushOnRecv := true }
          (some p, s')
        else
          match s.revStack with
          | q :: rest =>
            let s' := { s with
              remRounds := s.remRounds - 1, phase := .back, fwdRem := [], revStack := rest,
              pushOnRecv := false }
            (some q, urvAdvance s')
          | [] =>
            let s' := { s with
              remRounds := s.remRounds - 1, phase := .idle, fwdRem := [], pushOnRecv := false }
            (none, urvAdvance s')
    | .waitEnd =>
      if s.revStack.length < s.remRounds then
        (none, { s with remRounds := s.remRounds - 1, pushOnRecv := false })
      else
        match s.revStack with
        | q :: rest =>
          let s' := { s with
            remRounds := s.remRounds - 1, phase := .back, revStack := rest, pushOnRecv := false }
          (some q, urvAdvance s')
        | [] =>
          let s' := { s with
            remRounds := s.remRounds - 1, phase := .idle, pushOnRecv := false }
          (none, urvAdvance s')
    | .back =>
      match s.revStack with
      | q :: rest =>
        let s' := { s with
          remRounds := s.remRounds - 1, revStack := rest, pushOnRecv := false }
        (some q, urvAdvance s')
      | [] =>
        let s' := { s with
          remRounds := s.remRounds - 1, phase := .idle, pushOnRecv := false }
        (none, urvAdvance s')
  recv s q _ :=
    if s.pushOnRecv then { s with revStack := q :: s.revStack, pushOnRecv := false } else s

/-! ### Round-by-round schedule invariants of Algorithm `URV` -/

section URVAnalysis

variable {V : Type u} (G : PortGraph V) (v₀ : V) (ℓ : ℕ)

private theorem urv_idle_run (bitIdx : ℕ) (m : ℕ) :
    ∀ (r : ℕ),
      1 ≤ m →
      urvAlg.runFromWakeup G v₀ ℓ r =
        (v₀, ⟨ℓ, bitIdx, m, .idle, [], [], false⟩) →
      urvAlg.runFromWakeup G v₀ ℓ (r + m) = (v₀, urvInitBit ℓ (bitIdx + 1)) ∧
        ∀ s ≤ m, (urvAlg.runFromWakeup G v₀ ℓ (r + s)).1 = v₀ := by
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro r _ hrun
    cases m with
    | zero =>
      have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) = (v₀, urvInitBit ℓ (bitIdx + 1)) := by
        rw [RendezvousAlg.runFromWakeup_succ, hrun]
        simp [urvAlg, urvAdvance]
      refine ⟨h1, fun s hs ↦ ?_⟩
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · simp [hrun]
      · simp [h1]
    | succ m' =>
      have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
          (v₀, ⟨ℓ, bitIdx, m' + 1, .idle, [], [], false⟩) := by
        rw [RendezvousAlg.runFromWakeup_succ, hrun]
        simp [urvAlg, urvAdvance]
      rcases ih (r + 1) (by omega) h1 with ⟨hend, hpos⟩
      refine ⟨by simpa only [show r + (m' + 2) = r + 1 + (m' + 1) by omega] using hend,
        fun s hs ↦ ?_⟩
      cases s with
      | zero => simp [hrun]
      | succ s' =>
        have : r + (s' + 1) = (r + 1) + s' := by omega
        rw [this]
        exact hpos s' (by omega)

private theorem urv_back_run (bitIdx : ℕ) (rs : List ℕ) :
    ∀ (r rem : ℕ) (v : V),
      rs.length ≤ rem →
      1 ≤ rem →
      G.ValidPath v rs v₀ →
      urvAlg.runFromWakeup G v₀ ℓ r =
        (v, ⟨ℓ, bitIdx, rem, .back, [], rs, false⟩) →
      urvAlg.runFromWakeup G v₀ ℓ (r + rem) = (v₀, urvInitBit ℓ (bitIdx + 1)) := by
  induction rs with
  | nil =>
    intro r rem v _ hrem1 hval hrun
    have hv : v = v₀ := (G.validPath_nil_iff v v₀).1 hval
    subst v
    cases rem with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [RendezvousAlg.runFromWakeup_succ, hrun]
        simp [urvAlg, urvAdvance]
      | succ m' =>
        have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
            (v₀, ⟨ℓ, bitIdx, m' + 1, .idle, [], [], false⟩) := by
          rw [RendezvousAlg.runFromWakeup_succ, hrun]
          simp [urvAlg, urvAdvance]
        have := (urv_idle_run G v₀ ℓ bitIdx (m' + 1) (r + 1) (by omega) h1).1
        simpa only [show r + (m' + 2) = r + 1 + (m' + 1) by omega] using this
  | cons q rest ih =>
    intro r rem v hlen hrem1 hval hrun
    rcases (G.validPath_cons_iff.1 hval) with ⟨w, p, hsq, hrest⟩
    simp only [List.length_cons] at hlen
    cases rem with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hrnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrnil
        have hw : w = v₀ := (G.validPath_nil_iff w v₀).1 hrest
        subst w
        rw [RendezvousAlg.runFromWakeup_succ, hrun]
        simp [urvAlg, urvAdvance, hsq, urvInitBit_pushOnRecv]
      | succ m' =>
        have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
            (w, ⟨ℓ, bitIdx, m' + 1, .back, [], rest, false⟩) := by
          rw [RendezvousAlg.runFromWakeup_succ, hrun]
          simp [urvAlg, urvAdvance, hsq]
        have hrec := ih (r + 1) (m' + 1) w (by omega) (by omega) hrest h1
        simpa only [show r + (m' + 2) = r + 1 + (m' + 1) by omega] using hrec

private theorem urv_waitEnd_run (bitIdx : ℕ) (rs : List ℕ) (w : ℕ) :
    ∀ (r : ℕ) (v : V),
      1 ≤ rs.length →
      G.ValidPath v rs v₀ →
      urvAlg.runFromWakeup G v₀ ℓ r =
        (v, ⟨ℓ, bitIdx, rs.length + w, .waitEnd, [], rs, false⟩) →
      urvAlg.runFromWakeup G v₀ ℓ (r + (rs.length + w)) = (v₀, urvInitBit ℓ (bitIdx + 1)) ∧
        ∀ s ≤ w, (urvAlg.runFromWakeup G v₀ ℓ (r + s)).1 = v := by
  induction w with
  | zero =>
    intro r v hrs1 hval hrun
    cases rs with
    | nil => simp at hrs1
    | cons q rest =>
      rcases (G.validPath_cons_iff.1 hval) with ⟨u, p, hsq, hrest⟩
      refine ⟨?_, fun s hs ↦ ?_⟩
      · cases rest with
        | nil =>
          have hu : u = v₀ := (G.validPath_nil_iff u v₀).1 hrest
          subst u
          simp only [List.length_singleton, add_zero] at hrun ⊢
          rw [RendezvousAlg.runFromWakeup_succ, hrun]
          simp [urvAlg, urvAdvance, hsq, urvInitBit_pushOnRecv]
        | cons q' rest' =>
          have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
              (u, ⟨ℓ, bitIdx, (q' :: rest').length, .back, [], q' :: rest', false⟩) := by
            simp only [List.length_cons, add_zero] at hrun
            rw [RendezvousAlg.runFromWakeup_succ, hrun]
            simp [urvAlg, urvAdvance, hsq]
          have hback := urv_back_run G v₀ ℓ bitIdx (q' :: rest') (r + 1) (q' :: rest').length u
            le_rfl (by simp) hrest h1
          have heq : r + ((q :: q' :: rest').length + 0) = r + 1 + (q' :: rest').length := by
            simp only [List.length_cons]; omega
          rw [heq]
          exact hback
      · have hs0 : s = 0 := by omega
        subst hs0
        simp [hrun]
  | succ w ih =>
    intro r v hrs1 hval hrun
    have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
        (v, ⟨ℓ, bitIdx, rs.length + w, .waitEnd, [], rs, false⟩) := by
      rw [RendezvousAlg.runFromWakeup_succ, hrun]
      have hlt : rs.length < rs.length + (w + 1) := by omega
      simp [urvAlg, hlt]
    rcases ih (r + 1) v hrs1 hval h1 with ⟨hend, hpos⟩
    refine ⟨by simpa only [show r + (rs.length + (w + 1)) = r + 1 + (rs.length + w) by omega]
      using hend, fun s hs ↦ ?_⟩
    cases s with
    | zero => simp [hrun]
    | succ s' =>
      have : r + (s' + 1) = (r + 1) + s' := by omega
      rw [this]
      exact hpos s' (by omega)

private theorem urv_forward_run (bitIdx : ℕ) (ps : List ℕ) :
    ∀ (r rem : ℕ) (v : V) (rs : List ℕ),
      ps ≠ [] →
      rs.length + 2 * ps.length ≤ rem →
      G.ValidPath v rs v₀ →
      urvAlg.runFromWakeup G v₀ ℓ r =
        (v, ⟨ℓ, bitIdx, rem, .forward, ps, rs, false⟩) →
      urvAlg.runFromWakeup G v₀ ℓ (r + rem) = (v₀, urvInitBit ℓ (bitIdx + 1)) ∧
        ∀ u, G.ValidPath v ps u →
          ∀ s, ps.length ≤ s → s ≤ rem - (rs.length + ps.length) →
            (urvAlg.runFromWakeup G v₀ ℓ (r + s)).1 = u := by
  induction ps with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons p rest ih =>
    intro r rem v rs _ hrem hval hrun
    simp only [List.length_cons] at hrem
    by_cases hport : 1 ≤ p ∧ (p : ℕ∞) ≤ G.deg v
    · rcases G.exists_step_of_le_deg hport.1 hport.2 with ⟨w, q, hsp⟩
      have hval' : G.ValidPath w (q :: rs) v₀ :=
        G.validPath_cons_iff.2 ⟨v, p, G.step_symm v p w q hsp, hval⟩
      cases rest with
      | nil =>
        have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
            (w, ⟨ℓ, bitIdx, rem - 1, .waitEnd, [], q :: rs, false⟩) := by
          rw [RendezvousAlg.runFromWakeup_succ, hrun]
          simp [urvAlg, hport, hsp]
        let waitN := rem - 1 - (q :: rs).length
        have hsum : (q :: rs).length + waitN = rem - 1 := by simp [waitN]; omega
        rw [← hsum] at h1
        rcases urv_waitEnd_run G v₀ ℓ bitIdx (q :: rs) waitN (r + 1) w (by simp) hval' h1 with
          ⟨hend, hpos⟩
        refine ⟨?_, fun u hu s hs1 hs2 ↦ ?_⟩
        · have heq : r + rem = (r + 1) + ((q :: rs).length + waitN) := by rw [hsum]; omega
          rw [heq]
          exact hend
        · rcases (G.validPath_cons_iff.1 hu) with ⟨w', q', hsp', hnil⟩
          have hww : w' = w := congrArg Prod.fst (Option.some.inj (hsp'.symm.trans hsp))
          have hwu : w' = u := (G.validPath_nil_iff w' u).1 hnil
          subst hww; subst hwu
          have hs' : s - 1 ≤ waitN := by simp [waitN] at hs2 ⊢; omega
          have heq : r + s = (r + 1) + (s - 1) := by simp at hs1; omega
          rw [heq]
          exact hpos (s - 1) hs'
      | cons p' rest' =>
        have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
            (w, ⟨ℓ, bitIdx, rem - 1, .forward, p' :: rest', q :: rs, false⟩) := by
          rw [RendezvousAlg.runFromWakeup_succ, hrun]
          simp [urvAlg, hport, hsp]
        rcases ih (r + 1) (rem - 1) w (q :: rs) (by simp) (by simp at hrem ⊢; omega) hval' h1 with
          ⟨hend, hwait⟩
        refine ⟨?_, fun u hu s hs1 hs2 ↦ ?_⟩
        · have heq : r + rem = (r + 1) + (rem - 1) := by omega
          rw [heq]
          exact hend
        · rcases (G.validPath_cons_iff.1 hu) with ⟨w', q', hsp', hrest⟩
          have hww : w' = w := congrArg Prod.fst (Option.some.inj (hsp'.symm.trans hsp))
          subst hww
          have hs1' : (p' :: rest').length ≤ s - 1 := by simp at hs1 ⊢; omega
          have hs2' : s - 1 ≤ (rem - 1) - ((q :: rs).length + (p' :: rest').length) := by
            simp at hs2 ⊢; omega
          have heq : r + s = (r + 1) + (s - 1) := by simp at hs1; omega
          rw [heq]
          exact hwait u hrest (s - 1) hs1' hs2'
    · refine ⟨?_, fun u hu ↦ ?_⟩
      · cases rs with
        | nil =>
          have hv : v = v₀ := (G.validPath_nil_iff v v₀).1 hval
          subst v
          have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
              (v₀, ⟨ℓ, bitIdx, rem - 1, .idle, [], [], false⟩) := by
            rw [RendezvousAlg.runFromWakeup_succ, hrun]
            have hrem2 : rem - 1 ≠ 0 := by omega
            simp [urvAlg, urvAdvance, hport, hrem2]
          have hidle := (urv_idle_run G v₀ ℓ bitIdx (rem - 1) (r + 1) (by omega) h1).1
          simpa only [show r + rem = r + 1 + (rem - 1) by omega] using hidle
        | cons q rest_rs =>
          rcases (G.validPath_cons_iff.1 hval) with ⟨w, p', hsq, hrest_rs⟩
          have h1 : urvAlg.runFromWakeup G v₀ ℓ (r + 1) =
              (w, ⟨ℓ, bitIdx, rem - 1, .back, [], rest_rs, false⟩) := by
            rw [RendezvousAlg.runFromWakeup_succ, hrun]
            have hrem2 : rem - 1 ≠ 0 := by omega
            simp [urvAlg, urvAdvance, hport, hsq, hrem2]
          have hback := urv_back_run G v₀ ℓ bitIdx rest_rs (r + 1) (rem - 1) w
            (by simp at hrem; omega) (by omega) hrest_rs h1
          simpa only [show r + rem = r + 1 + (rem - 1) by omega] using hback
      · rcases (G.validPath_cons_iff.1 hu) with ⟨w, q, hsp, _⟩
        exact absurd (G.step_eq_some_bounds hsp).1 hport

private theorem two_mul_uthPath_len_le_bitDur (bitIdx : ℕ) :
    2 * (uthPath (bitIdx / (trans ℓ).length)).length ≤ bitDur (bitIdx + 1) := by
  let seg := bitIdx / (trans ℓ).length
  have hseg : seg ≤ bitIdx := Nat.div_le_self _ _
  have hlen : (uthPath seg).length ≤ seg + 1 := by
    have h := length_le_uthIndex_succ (uthPath_ne_nil seg) (uthPath_pos seg)
    rwa [uthIndex_uthPath] at h
  dsimp only [seg] at hseg hlen
  rw [bitDur_eq]
  have hsq : bitIdx + 1 ≤ (bitIdx + 1) ^ 2 := by nlinarith
  omega

/-- At every bit boundary `cumDur n`, an agent executing `URV` is back at its starting vertex `v₀`
in state `urvInitBit ℓ n`. -/
public theorem urvAlg_at_cumDur (n : ℕ) :
    urvAlg.runFromWakeup G v₀ ℓ (cumDur n) = (v₀, urvInitBit ℓ n) := by
  induction n with
  | zero =>
    rw [cumDur_zero, RendezvousAlg.runFromWakeup_zero]
    rfl
  | succ n ih =>
    rw [cumDur_succ]
    cases hb : tape ℓ n with
    | false =>
      have hinit : urvInitBit ℓ n = ⟨ℓ, n, bitDur (n + 1), .idle, [], [], false⟩ := by
        simp [urvInitBit, hb]
      rw [hinit] at ih
      have hpos : 1 ≤ bitDur (n + 1) := by
        rw [bitDur_eq]
        have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
        omega
      have := (urv_idle_run G v₀ ℓ n (bitDur (n + 1)) (cumDur n) hpos ih).1
      simpa only [bitDur_eq] using this
    | true =>
      have hinit : urvInitBit ℓ n =
          ⟨ℓ, n, bitDur (n + 1), .forward, uthPath (n / (trans ℓ).length), [], false⟩ := by
        simp [urvInitBit, hb]
      rw [hinit] at ih
      have hbound := two_mul_uthPath_len_le_bitDur ℓ n
      have hne := uthPath_ne_nil (n / (trans ℓ).length)
      have := (urv_forward_run G v₀ ℓ n (uthPath (n / (trans ℓ).length)) (cumDur n)
        (bitDur (n + 1)) v₀ [] hne (by simpa using hbound)
        ((G.validPath_nil_iff v₀ v₀).2 rfl) ih).1
      simpa only [bitDur_eq] using this

/-- During a `0`-bit `n`, the agent remains at its starting vertex `v₀` for every round in
`[cumDur n, cumDur (n + 1)]`. -/
public theorem urvAlg_pos_zero_bit {n r : ℕ} (hb : tape ℓ n = false)
    (hr1 : cumDur n ≤ r) (hr2 : r ≤ cumDur (n + 1)) :
    (urvAlg.runFromWakeup G v₀ ℓ r).1 = v₀ := by
  have hstart := urvAlg_at_cumDur G v₀ ℓ n
  have hinit : urvInitBit ℓ n = ⟨ℓ, n, bitDur (n + 1), .idle, [], [], false⟩ := by
    simp [urvInitBit, hb]
  rw [hinit] at hstart
  have hpos : 1 ≤ bitDur (n + 1) := by
    rw [bitDur_eq]
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    omega
  have hpos_all := (urv_idle_run G v₀ ℓ n (bitDur (n + 1)) (cumDur n) hpos hstart).2
  rw [cumDur_succ] at hr2
  have hs : r - cumDur n ≤ bitDur (n + 1) := by rw [bitDur_eq]; omega
  have heq : cumDur n + (r - cumDur n) = r := by omega
  rw [← heq]
  exact hpos_all (r - cumDur n) hs

/-- During a `1`-bit `n` whose segment path `π` is valid from `v₀` to `u`, the agent stays at `u`
for every round in `[cumDur n + |π|, cumDur (n + 1) - |π|]`. -/
public theorem urvAlg_pos_one_bit_wait {n r : ℕ} {u : V} (hb : tape ℓ n = true)
    (hval : G.ValidPath v₀ (uthPath (n / (trans ℓ).length)) u)
    (hr1 : cumDur n + (uthPath (n / (trans ℓ).length)).length ≤ r)
    (hr2 : r ≤ cumDur (n + 1) - (uthPath (n / (trans ℓ).length)).length) :
    (urvAlg.runFromWakeup G v₀ ℓ r).1 = u := by
  have hstart := urvAlg_at_cumDur G v₀ ℓ n
  have hinit : urvInitBit ℓ n =
      ⟨ℓ, n, bitDur (n + 1), .forward, uthPath (n / (trans ℓ).length), [], false⟩ := by
    simp [urvInitBit, hb]
  rw [hinit] at hstart
  have hbound := two_mul_uthPath_len_le_bitDur ℓ n
  have hne := uthPath_ne_nil (n / (trans ℓ).length)
  have hwait := (urv_forward_run G v₀ ℓ n (uthPath (n / (trans ℓ).length)) (cumDur n)
    (bitDur (n + 1)) v₀ [] hne (by simpa using hbound)
    ((G.validPath_nil_iff v₀ v₀).2 rfl) hstart).2 u hval
  rw [cumDur_succ] at hr2
  have hs1 : (uthPath (n / (trans ℓ).length)).length ≤ r - cumDur n := by omega
  have hs2 : r - cumDur n ≤ bitDur (n + 1) - (0 + (uthPath (n / (trans ℓ).length)).length) := by
    rw [bitDur_eq]; omega
  have heq : cumDur n + (r - cumDur n) = r := by omega
  rw [← heq]
  exact hwait (r - cumDur n) hs1 hs2

end URVAnalysis

/-! ### Theorem 3.1 (`main.tex:463-466`): Universal Rendezvous upper bound -/

/-- Core rendezvous guarantee: when `τ₂ ≤ τ₁`, agents `A₁` and `A₂` meet by the end of `A₂`'s
critical segment (index `k` of the character-achieving path from `v₂` to `v₁`). -/
private theorem urvAlg_meets_by_earlier {V : Type u} (G : PortGraph V) (hconn : G.Connected)
    {v₁ v₂ : V} (hvne : v₁ ≠ v₂) {ℓ₁ ℓ₂ τ₁ τ₂ : ℕ}
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) (hτ : τ₂ ≤ τ₁) :
    ∃ t, τ₂ ≤ t ∧ t ≤ τ₂ + cumDur (G.weight v₂ v₁ * (trans ℓ₂).length) ∧
      urvAlg.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t := by
  classical
  rcases G.exists_validPath_weight ((G.connected_iff).1 hconn v₂ v₁) with ⟨π, hπ, hval⟩
  have hπne : π ≠ [] := by
    intro hnil; subst hnil; exact hvne ((G.validPath_nil_iff v₂ v₁).1 hπ).symm
  have hπpos : ∀ p ∈ π, 1 ≤ p := G.validPath_pos hπ
  let k := uthIndex π
  have hkpath : uthPath k = π := uthPath_uthIndex hπne hπpos
  have hk_lt_w : k + 1 < G.weight v₂ v₁ := by
    rw [← hval]
    exact uthIndex_succ_lt_pairVal hπne hπpos
  have hδ_le : π.length ≤ k + 1 := length_le_uthIndex_succ hπne hπpos
  have hL₂_pos : 0 < (trans ℓ₂).length := trans_length_pos ℓ₂
  let N := (k + 1) * (trans ℓ₂).length
  have hN_le : N ≤ G.weight v₂ v₁ * (trans ℓ₂).length :=
    Nat.mul_le_mul_right _ (le_of_lt hk_lt_w)
  by_contra hno
  push Not at hno
  rcases tape_not_dominated hℓ₁ hℓ₂ hne (k * (trans ℓ₂).length) with ⟨r, hr, htr₂, hfl₁⟩
  let j := k * (trans ℓ₂).length + r
  have hj_div : j / (trans ℓ₂).length = k := by
    dsimp only [j]
    rw [Nat.mul_comm, Nat.mul_add_div hL₂_pos, Nat.div_eq_of_lt hr, add_zero]
  have hj_lt_N : j < N := by
    dsimp only [j, N]
    rw [Nat.add_mul, one_mul]
    omega
  have hj_ge_k : k ≤ j := by
    have hL₂1 : 1 ≤ (trans ℓ₂).length := hL₂_pos
    have : k * 1 ≤ k * (trans ℓ₂).length := Nat.mul_le_mul_left k hL₂1
    omega
  have hδ_le_j : π.length ≤ j + 1 := by omega
  have hδ_pos : 1 ≤ π.length := List.length_pos_of_ne_nil hπne
  have htb₂ : tape ℓ₂ j = true := by
    dsimp only [j]
    rw [tape_periodic, tape_eq_trans_getElem hr]
    exact htr₂
  let tLo := τ₂ + cumDur j + π.length
  let tHi := τ₂ + cumDur (j + 1) - π.length
  have hspan : 2 * π.length < 3 * (j + 1) ^ 2 := by
    have hsq : j + 1 ≤ (j + 1) ^ 2 := by nlinarith
    omega
  have htLo_lt_tHi : tLo < tHi := by
    dsimp only [tLo, tHi]
    rw [cumDur_succ]
    omega
  have htHi_le_end : tHi ≤ τ₂ + cumDur (G.weight v₂ v₁ * (trans ℓ₂).length) := by
    have h1 : cumDur (j + 1) ≤ cumDur N := cumDur_mono hj_lt_N
    have h2 : cumDur N ≤ cumDur (G.weight v₂ v₁ * (trans ℓ₂).length) := cumDur_mono hN_le
    dsimp only [tHi]
    omega
  have hpos₂ : ∀ t, tLo ≤ t → t ≤ tHi → urvAlg.agentPos G v₂ ℓ₂ τ₂ t = v₁ := by
    intro t ht1 ht2
    have hge : τ₂ ≤ t := by dsimp only [tLo] at ht1; omega
    have hadd : τ₂ + (t - τ₂) = t := by omega
    rw [← hadd, RendezvousAlg.agentPos_add]
    have hval' : G.ValidPath v₂ (uthPath (j / (trans ℓ₂).length)) v₁ := by
      rw [hj_div, hkpath]; exact hπ
    refine urvAlg_pos_one_bit_wait G v₂ ℓ₂ htb₂ hval' ?_ ?_
    · rw [hj_div, hkpath]; dsimp only [tLo] at ht1; omega
    · rw [hj_div, hkpath]; dsimp only [tHi] at ht2; omega
  have hnot_meet : ∀ t, tLo ≤ t → t ≤ tHi → urvAlg.agentPos G v₁ ℓ₁ τ₁ t ≠ v₁ := by
    intro t ht1 ht2 heq
    have hmeet : urvAlg.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t := by
      rw [RendezvousAlg.meetAt_iff, heq, hpos₂ t ht1 ht2]
    exact hno t (by dsimp only [tLo] at ht1; omega) (le_trans ht2 htHi_le_end) hmeet
  -- `A₁` must already be awake strictly before `tLo`
  have hτ₁_lt : τ₁ < tLo := by
    by_contra hge
    push Not at hge
    exact hnot_meet tLo le_rfl (le_of_lt htLo_lt_tHi) (urvAlg.agentPos_of_le G v₁ ℓ₁ τ₁ tLo hge)
  -- Find the unique bit `m` of `A₁` containing `tLo`
  have hex_ge : ∃ n, tLo ≤ τ₁ + cumDur n := by
    refine ⟨tLo, ?_⟩
    have hge : ∀ n, n ≤ cumDur n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [cumDur_succ]; nlinarith
    have := hge tLo
    omega
  let n := Nat.find hex_ge
  have hn_spec : tLo ≤ τ₁ + cumDur n := Nat.find_spec hex_ge
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, cumDur_zero, add_zero] at hn_spec
    omega
  let m := n - 1
  have hnm : n = m + 1 := by omega
  have hm_lt : τ₁ + cumDur m < tLo := by
    have hmin := Nat.find_min hex_ge (m := m) (by omega)
    omega
  have hn_gt_tHi : tHi < τ₁ + cumDur (m + 1) := by
    by_contra hle
    push Not at hle
    have hpos₁ : urvAlg.agentPos G v₁ ℓ₁ τ₁ (τ₁ + cumDur (m + 1)) = v₁ := by
      rw [RendezvousAlg.agentPos_add, urvAlg_at_cumDur]
    exact hnot_meet (τ₁ + cumDur (m + 1)) (by rwa [← hnm]) hle hpos₁
  -- Compare bit lengths to deduce `j ≤ m`
  have hj_le_m : j ≤ m := by
    have hdiff : 3 * (j + 1) ^ 2 - 2 * π.length < 3 * (m + 1) ^ 2 := by
      have hc1 : cumDur (m + 1) = cumDur m + 3 * (m + 1) ^ 2 := cumDur_succ m
      have hc2 : cumDur (j + 1) = cumDur j + 3 * (j + 1) ^ 2 := cumDur_succ j
      dsimp only [tLo, tHi] at hm_lt hn_gt_tHi
      omega
    have hgt_sq : 3 * j ^ 2 < 3 * (m + 1) ^ 2 := by
      have h1 : 3 * j ^ 2 + 2 * (j + 1) < 3 * (j + 1) ^ 2 := by nlinarith
      omega
    have hsq : j ^ 2 < (m + 1) ^ 2 := by omega
    by_contra hlt
    have hmle : m + 1 ≤ j := by omega
    have : (m + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hmle 2
    omega
  -- Use `τ₂ ≤ τ₁` to deduce `m ≤ j`, hence `m = j`
  have hm_le_j : m ≤ j := by
    by_contra hgt
    have hj1 : j + 1 ≤ m := by omega
    have hcm : cumDur (j + 1) ≤ cumDur m := cumDur_mono hj1
    rw [cumDur_succ] at hcm
    dsimp only [tLo] at hm_lt
    have h3 : π.length < 3 * (j + 1) ^ 2 := by nlinarith
    omega
  have hmj : m = j := by omega
  rw [hmj] at hm_lt hn_gt_tHi
  -- Now `tLo` lies strictly inside bit `j` of `A₁`, where `tape ℓ₁ j = false`
  have hpos₁_tLo : urvAlg.agentPos G v₁ ℓ₁ τ₁ tLo = v₁ := by
    have hadd : τ₁ + (tLo - τ₁) = tLo := by omega
    rw [← hadd, RendezvousAlg.agentPos_add]
    have hfl₁' : tape ℓ₁ j = false := hfl₁
    exact urvAlg_pos_zero_bit G v₁ ℓ₁ hfl₁' (by omega) (by omega)
  exact hnot_meet tLo le_rfl (le_of_lt htLo_lt_tHi) hpos₁_tLo

/-- **Theorem 3.1 (`main.tex:463-466`, explicit natural-number form)**: Algorithm `URV` accomplishes
rendezvous in every connected graph `G` (finite or countably infinite degrees) in time at most
`12288 * (W(v₁, v₂) * Nat.log 2 L) ^ 3` rounds since the wakeup of the earlier agent. -/
public theorem urvAlg_rendezvous_time {V : Type u} (G : PortGraph V) (hconn : G.Connected)
    (v₁ v₂ : V) {L ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁L : ℓ₁ ≤ L)
    (hℓ₂ : 1 ≤ ℓ₂) (hℓ₂L : ℓ₂ ≤ L) (hne : ℓ₁ ≠ ℓ₂) (τ₁ τ₂ : ℕ) :
    ∃ t, min τ₁ τ₂ ≤ t ∧ urvAlg.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t ∧
      t - min τ₁ τ₂ ≤ 12288 * (G.symWeight v₁ v₂ * Nat.log 2 L) ^ 3 := by
  have hL2 : 2 ≤ L := by omega
  by_cases hv : v₁ = v₂
  · subst hv
    refine ⟨min τ₁ τ₂, le_rfl, ?_, by omega⟩
    rw [RendezvousAlg.meetAt_iff,
      urvAlg.agentPos_of_le G v₁ ℓ₁ τ₁ _ (min_le_left _ _),
      urvAlg.agentPos_of_le G v₁ ℓ₂ τ₂ _ (min_le_right _ _)]
  · rcases le_total τ₂ τ₁ with hτ | hτ
    · rcases urvAlg_meets_by_earlier G hconn hv hℓ₁ hℓ₂ hne hτ with ⟨t, ht1, ht2, hmeet⟩
      have hmin : min τ₁ τ₂ = τ₂ := min_eq_right hτ
      refine ⟨t, by rwa [hmin], hmeet, ?_⟩
      rw [hmin]
      have hN : G.weight v₂ v₁ * (trans ℓ₂).length ≤
          16 * (G.symWeight v₁ v₂ * Nat.log 2 L) := by
        have hw : G.weight v₂ v₁ ≤ G.symWeight v₁ v₂ := by
          rw [PortGraph.symWeight_eq]; exact le_max_right _ _
        have hlen := trans_length_le_log hℓ₂L hL2
        calc G.weight v₂ v₁ * (trans ℓ₂).length
            ≤ G.symWeight v₁ v₂ * (16 * Nat.log 2 L) := Nat.mul_le_mul hw hlen
          _ = 16 * (G.symWeight v₁ v₂ * Nat.log 2 L) := by ring
      have hcube := cumDur_le_cube (G.weight v₂ v₁ * (trans ℓ₂).length)
      have hpow : (G.weight v₂ v₁ * (trans ℓ₂).length) ^ 3 ≤
          (16 * (G.symWeight v₁ v₂ * Nat.log 2 L)) ^ 3 := Nat.pow_le_pow_left hN 3
      have hconst : 3 * (16 * (G.symWeight v₁ v₂ * Nat.log 2 L)) ^ 3 =
          12288 * (G.symWeight v₁ v₂ * Nat.log 2 L) ^ 3 := by ring
      omega
    · rcases urvAlg_meets_by_earlier G hconn (Ne.symm hv) hℓ₂ hℓ₁ (Ne.symm hne) hτ with
        ⟨t, ht1, ht2, hmeet⟩
      have hmin : min τ₁ τ₂ = τ₁ := min_eq_left hτ
      have hmeet' : urvAlg.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t := by
        rw [RendezvousAlg.meetAt_iff] at hmeet ⊢
        exact hmeet.symm
      refine ⟨t, by rwa [hmin], hmeet', ?_⟩
      rw [hmin]
      have hN : G.weight v₁ v₂ * (trans ℓ₁).length ≤
          16 * (G.symWeight v₁ v₂ * Nat.log 2 L) := by
        have hw : G.weight v₁ v₂ ≤ G.symWeight v₁ v₂ := by
          rw [PortGraph.symWeight_eq]; exact le_max_left _ _
        have hlen := trans_length_le_log hℓ₁L hL2
        calc G.weight v₁ v₂ * (trans ℓ₁).length
            ≤ G.symWeight v₁ v₂ * (16 * Nat.log 2 L) := Nat.mul_le_mul hw hlen
          _ = 16 * (G.symWeight v₁ v₂ * Nat.log 2 L) := by ring
      have hcube := cumDur_le_cube (G.weight v₁ v₂ * (trans ℓ₁).length)
      have hpow : (G.weight v₁ v₂ * (trans ℓ₁).length) ^ 3 ≤
          (16 * (G.symWeight v₁ v₂ * Nat.log 2 L)) ^ 3 := Nat.pow_le_pow_left hN 3
      have hconst : 3 * (16 * (G.symWeight v₁ v₂ * Nat.log 2 L)) ^ 3 =
          12288 * (G.symWeight v₁ v₂ * Nat.log 2 L) ^ 3 := by ring
      omega

private theorem natLog_le_realLogb {L : ℕ} (hL : 1 ≤ L) :
    (Nat.log 2 L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ (Nat.log 2 L : ℕ) ≤ (L : ℝ) := by exact_mod_cast hpow
  have hlog2 : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 L : ℕ) := by positivity
  calc (Nat.log 2 L : ℝ)
      = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 L : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hlog2, mul_one]
    _ ≤ Real.logb 2 (L : ℝ) := Real.logb_le_logb_of_le hlog2 hpos hpowR

/-- **Theorem 3.1 (`main.tex:463-466`, real `O((W(v₁, v₂) · log L)³)` and polynomial-in-`max`
form)**: Algorithm `URV` achieves rendezvous in every connected graph within
`12288 * (W(v₁, v₂) * log₂ L)³ ≤ 12288 * (max(W(v₁, v₂), log₂ L))⁶` rounds. -/
public theorem urvAlg_rendezvous_time_real {V : Type u} (G : PortGraph V) (hconn : G.Connected)
    (v₁ v₂ : V) {L ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁L : ℓ₁ ≤ L)
    (hℓ₂ : 1 ≤ ℓ₂) (hℓ₂L : ℓ₂ ≤ L) (hne : ℓ₁ ≠ ℓ₂) (τ₁ τ₂ : ℕ) :
    ∃ t, min τ₁ τ₂ ≤ t ∧ urvAlg.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t ∧
      ((t - min τ₁ τ₂ : ℕ) : ℝ) ≤ 12288 * ((G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ)) ^ 3 ∧
      ((t - min τ₁ τ₂ : ℕ) : ℝ) ≤
        12288 * (max (G.symWeight v₁ v₂ : ℝ) (Real.logb 2 (L : ℝ))) ^ 6 := by
  rcases urvAlg_rendezvous_time G hconn v₁ v₂ hℓ₁ hℓ₁L hℓ₂ hℓ₂L hne τ₁ τ₂ with
    ⟨t, ht, hmeet, hbound⟩
  have hL1 : 1 ≤ L := by omega
  have hlog : (Nat.log 2 L : ℝ) ≤ Real.logb 2 (L : ℝ) := natLog_le_realLogb hL1
  have hlog_nn : (0 : ℝ) ≤ Real.logb 2 (L : ℝ) :=
    le_trans (Nat.cast_nonneg _) hlog
  have hW_nn : (0 : ℝ) ≤ (G.symWeight v₁ v₂ : ℝ) := Nat.cast_nonneg _
  have hprod : ((G.symWeight v₁ v₂ * Nat.log 2 L : ℕ) : ℝ) ≤
      (G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hlog hW_nn
  have h1 : ((t - min τ₁ τ₂ : ℕ) : ℝ) ≤
      12288 * ((G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ)) ^ 3 := by
    have hnatR : ((t - min τ₁ τ₂ : ℕ) : ℝ) ≤
        12288 * ((G.symWeight v₁ v₂ * Nat.log 2 L : ℕ) : ℝ) ^ 3 := by exact_mod_cast hbound
    have hpow : ((G.symWeight v₁ v₂ * Nat.log 2 L : ℕ) : ℝ) ^ 3 ≤
        ((G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 3
    linarith
  have h2 : ((t - min τ₁ τ₂ : ℕ) : ℝ) ≤
      12288 * (max (G.symWeight v₁ v₂ : ℝ) (Real.logb 2 (L : ℝ))) ^ 6 := by
    let M := max (G.symWeight v₁ v₂ : ℝ) (Real.logb 2 (L : ℝ))
    have hM_nn : 0 ≤ M := le_trans hW_nn (le_max_left _ _)
    have hpm : (G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ) ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hlog_nn hM_nn
    have hpow6 : ((G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ)) ^ 3 ≤ M ^ 6 := by
      calc ((G.symWeight v₁ v₂ : ℝ) * Real.logb 2 (L : ℝ)) ^ 3
          ≤ (M ^ 2) ^ 3 := pow_le_pow_left₀ (mul_nonneg hW_nn hlog_nn) hpm 3
        _ = M ^ 6 := by ring
    linarith
  exact ⟨t, ht, hmeet, h1, h2⟩

/-- Algorithm `URV` is a universal rendezvous algorithm (works on every connected graph in every
universe `u`). -/
public theorem urvAlg_universal : RendezvousAlg.IsUniversalRendezvous.{0, u} urvAlg := by
  rw [RendezvousAlg.isUniversalRendezvous_iff]
  intro V G hconn v₁ v₂ ℓ₁ ℓ₂ τ₁ τ₂ hℓ₁ hℓ₂ hne
  let L := max ℓ₁ ℓ₂
  rcases urvAlg_rendezvous_time G hconn v₁ v₂ hℓ₁ (le_max_left _ _) hℓ₂ (le_max_right _ _) hne
    τ₁ τ₂ with ⟨t, ht, hmeet, _⟩
  exact ⟨t, ht, hmeet⟩

/-! ### Proposition 3.1 (`main.tex:489-491`): Universal Rendezvous lower bounds -/

/-- The connected two-node graph `K₂` (`main.tex:494`): vertices `false` and `true` joined by a
single edge with port `1` at both ends. -/
public def K2 : PortGraph Bool where
  deg _ := 1
  step b p := if p = 1 then some (!b, 1) else none
  step_isSome_iff _ p := by
    by_cases hp : p = 1
    · subst hp; simp
    · simp only [hp, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨h1, h2⟩
      have h2' : p ≤ 1 := Nat.cast_le.1 h2
      omega
  step_symm b p u q h := by
    by_cases hp : p = 1
    · subst hp
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · simp [hp] at h

public theorem k2_connected : K2.Connected := by
  rw [PortGraph.connected_iff]
  intro u v
  cases u <;> cases v
  · exact ⟨[], (K2.validPath_nil_iff _ _).2 rfl⟩
  · exact ⟨[1], K2.validPath_cons_iff.2 ⟨true, 1, by simp [K2], (K2.validPath_nil_iff _ _).2 rfl⟩⟩
  · exact ⟨[1], K2.validPath_cons_iff.2 ⟨false, 1, by simp [K2], (K2.validPath_nil_iff _ _).2 rfl⟩⟩
  · exact ⟨[], (K2.validPath_nil_iff _ _).2 rfl⟩

public theorem k2_symWeight : K2.symWeight false true = 2 := by
  have hft : K2.weight false true = 2 := by
    have hle : K2.weight false true ≤ 2 := by
      have h := K2.weight_le_pairVal (u := false) (v := true) (π := [1])
        (K2.validPath_cons_iff.2 ⟨true, 1, by simp [K2], (K2.validPath_nil_iff _ _).2 rfl⟩)
      rw [pairVal_pathType] at h
      simpa [maxPort_cons, maxPort_nil] using h
    have hge : 2 ≤ K2.weight false true :=
      K2.two_le_weight_of_ne (by decide) ((K2.connected_iff).1 k2_connected false true)
    omega
  have htf : K2.weight true false = 2 := by
    have hle : K2.weight true false ≤ 2 := by
      have h := K2.weight_le_pairVal (u := true) (v := false) (π := [1])
        (K2.validPath_cons_iff.2 ⟨false, 1, by simp [K2], (K2.validPath_nil_iff _ _).2 rfl⟩)
      rw [pairVal_pathType] at h
      simpa [maxPort_cons, maxPort_nil] using h
    have hge : 2 ≤ K2.weight true false :=
      K2.two_le_weight_of_ne (by decide) ((K2.connected_iff).1 k2_connected true false)
    omega
  rw [PortGraph.symWeight_eq, hft, htf, max_self]

/-- General `Ω(log L)` bipartite-symmetry pigeonhole lower bound: on any uniform-degree bipartite
graph whose entry ports depend only on exit ports, any rendezvous algorithm needs at least
`Nat.clog 2 L` rounds for some pair of distinct labels in `{1, ..., L}` starting at opposite-parity
vertices with simultaneous wakeup. -/
private theorem bipartite_sym_logL_lower_bound {S : Type u} {V : Type v}
    (A : RendezvousAlg S) (G : PortGraph V) (d₀ : ℕ∞) (entryFn : ℕ → ℕ)
    (parity : V → Bool)
    (hdeg : ∀ v, G.deg v = d₀)
    (hentry : ∀ v p u q, G.step v p = some (u, q) → q = entryFn p)
    (hpar : ∀ v p u q, G.step v p = some (u, q) → parity u = !parity v)
    {v₁ v₂ : V} (hpar_ne : parity v₁ ≠ parity v₂)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ ∧ ℓ₁ ≤ L ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ L ∧ ℓ₁ ≠ ℓ₂ ∧
      ∀ t, A.MeetAt G v₁ ℓ₁ 0 v₂ ℓ₂ 0 t → Nat.clog 2 L ≤ t := by
  -- Define vertex-independent state & move-indicator trajectory
  let simState : ℕ → ℕ → S := fun ℓ r ↦
    Nat.rec (A.init ℓ d₀) (fun _ s ↦
      let res := A.round s d₀
      match res.1 with
      | none => res.2
      | some p =>
        if 1 ≤ p ∧ (p : ℕ∞) ≤ d₀ then A.recv res.2 (entryFn p) d₀ else res.2) r
  let moved : ℕ → ℕ → Bool := fun ℓ r ↦
    match (A.round (simState ℓ r) d₀).1 with
    | none => false
    | some p => decide (1 ≤ p ∧ (p : ℕ∞) ≤ d₀)
  have hsim : ∀ (v₀ : V) (ℓ r : ℕ), (A.runFromWakeup G v₀ ℓ r).2 = simState ℓ r := by
    intro v₀ ℓ r
    induction r with
    | zero =>
      rw [RendezvousAlg.runFromWakeup_zero]
      simp [simState, hdeg]
    | succ r ih =>
      rw [RendezvousAlg.runFromWakeup_succ]
      dsimp only [simState]
      rw [hdeg, ih]
      cases hact : (A.round (simState ℓ r) d₀).1 with
      | none => rfl
      | some p =>
        by_cases hp : 1 ≤ p ∧ (p : ℕ∞) ≤ d₀
        · have hp' : 1 ≤ p ∧ (p : ℕ∞) ≤ G.deg (A.runFromWakeup G v₀ ℓ r).1 := by
            rw [hdeg]; exact hp
          rcases G.exists_step_of_le_deg hp'.1 hp'.2 with ⟨w, q, hsp⟩
          have hq : q = entryFn p := hentry _ _ _ _ hsp
          simp only [hsp, hp, hq, hdeg]
          rfl
        · have hnone : G.step (A.runFromWakeup G v₀ ℓ r).1 p = none := by
            cases hst : G.step (A.runFromWakeup G v₀ ℓ r).1 p with
            | none => rfl
            | some wq =>
              have hb := (G.step_eq_some_bounds hst).1
              rw [hdeg] at hb
              exact absurd hb hp
          simp only [hnone, hp, ↓reduceIte]
          rfl
  have hpar_step : ∀ (v₀ : V) (ℓ r : ℕ),
      parity (A.runFromWakeup G v₀ ℓ (r + 1)).1 =
        xor (parity (A.runFromWakeup G v₀ ℓ r).1) (moved ℓ r) := by
    intro v₀ ℓ r
    rw [RendezvousAlg.runFromWakeup_succ]
    dsimp only [moved]
    rw [hdeg, hsim]
    cases hact : (A.round (simState ℓ r) d₀).1 with
    | none => simp
    | some p =>
      by_cases hp : 1 ≤ p ∧ (p : ℕ∞) ≤ d₀
      · have hp' : 1 ≤ p ∧ (p : ℕ∞) ≤ G.deg (A.runFromWakeup G v₀ ℓ r).1 := by
          rw [hdeg]; exact hp
        rcases G.exists_step_of_le_deg hp'.1 hp'.2 with ⟨w, q, hsp⟩
        simp only [hsp, hp]
        exact hpar _ _ _ _ hsp
      · have hnone : G.step (A.runFromWakeup G v₀ ℓ r).1 p = none := by
          cases hst : G.step (A.runFromWakeup G v₀ ℓ r).1 p with
          | none => rfl
          | some wq =>
            have hb := (G.step_eq_some_bounds hst).1
            rw [hdeg] at hb
            exact absurd hb hp
        simp [hnone, hp]
  -- Pigeonhole on `R = Nat.clog 2 L - 1`: `2 ^ R < L`
  let R := Nat.clog 2 L - 1
  have hclog_pos : 1 ≤ Nat.clog 2 L := by
    by_contra h0
    have hc0 : Nat.clog 2 L = 0 := by omega
    have hle : L ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).1 (by omega)
    omega
  have hpow_lt : 2 ^ R < L := by
    by_contra hge
    push Not at hge
    have hc : Nat.clog 2 L ≤ R := Nat.clog_le_of_le_pow hge
    omega
  let f : Fin L → (Fin R → Bool) := fun i j ↦ moved (i.1 + 1) j.1
  have hcard : Fintype.card (Fin R → Bool) < Fintype.card (Fin L) := by
    simp [hpow_lt]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i₁, i₂, hi_ne, hf_eq⟩
  refine ⟨i₁.1 + 1, i₂.1 + 1, by omega, by omega, by omega, by omega,
    fun h ↦ hi_ne (Fin.ext (by omega)), fun t hmeet ↦ ?_⟩
  by_contra ht_lt
  have ht_le : t ≤ R := by omega
  have hpar_diff : ∀ r ≤ R,
      parity (A.runFromWakeup G v₁ (i₁.1 + 1) r).1 ≠
        parity (A.runFromWakeup G v₂ (i₂.1 + 1) r).1 := by
    intro r hr
    induction r with
    | zero =>
      simp only [RendezvousAlg.runFromWakeup_zero]
      exact hpar_ne
    | succ r ih =>
      rw [hpar_step, hpar_step]
      have hmv : moved (i₁.1 + 1) r = moved (i₂.1 + 1) r :=
        congrFun hf_eq ⟨r, by omega⟩
      rw [hmv]
      have hne_prev := ih (by omega)
      intro heq
      apply hne_prev
      revert heq
      cases moved (i₂.1 + 1) r <;> cases parity (A.runFromWakeup G v₁ (i₁.1 + 1) r).1 <;>
        cases parity (A.runFromWakeup G v₂ (i₂.1 + 1) r).1 <;> simp
  rw [RendezvousAlg.meetAt_iff, RendezvousAlg.agentPos_eq, RendezvousAlg.agentPos_eq,
    Nat.sub_zero] at hmeet
  exact hpar_diff t ht_le (congrArg parity hmeet)

/-- **Proposition 3.1 (Part 1, `main.tex:489-494`)**: On the two-node graph `K₂`, any universal
rendezvous algorithm requires at least `Nat.clog 2 L` (hence `≥ log₂ L`) rounds for some pair of
distinct labels in `{1, ..., L}`. -/
public theorem rendezvous_lower_bound_logL_K2 {S : Type u} (A : RendezvousAlg S)
    (huniv : A.IsUniversalRendezvous.{u, 0}) {L : ℕ} (hL : 2 ≤ L) :
    ∃ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ ∧ ℓ₁ ≤ L ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ L ∧ ℓ₁ ≠ ℓ₂ ∧
      (∃ t, A.MeetAt K2 false ℓ₁ 0 true ℓ₂ 0 t) ∧
      ∀ t, A.MeetAt K2 false ℓ₁ 0 true ℓ₂ 0 t →
        Nat.clog 2 L ≤ t ∧ Real.logb 2 (L : ℝ) ≤ (t : ℝ) := by
  rcases bipartite_sym_logL_lower_bound A K2 1 (fun _ ↦ 1) id
      (fun _ ↦ rfl)
      (fun v p u q h ↦ by
        by_cases hp : p = 1
        · subst hp
          simp only [K2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
        · simp [K2, hp] at h)
      (fun v p u q h ↦ by
        by_cases hp : p = 1
        · subst hp; simp only [K2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩; rfl
        · simp [K2, hp] at h)
      (v₁ := false) (v₂ := true) (by decide) hL with
    ⟨ℓ₁, ℓ₂, h1, h1L, h2, h2L, hne, hlb⟩
  have hex : ∃ t, A.MeetAt K2 false ℓ₁ 0 true ℓ₂ 0 t := by
    rcases (RendezvousAlg.isUniversalRendezvous_iff A).1 huniv Bool K2 k2_connected
      false true ℓ₁ ℓ₂ 0 0 h1 h2 hne with ⟨t, _, hm⟩
    exact ⟨t, hm⟩
  refine ⟨ℓ₁, ℓ₂, h1, h1L, h2, h2L, hne, hex, fun t hmeet ↦ ?_⟩
  have hnat := hlb t hmeet
  refine ⟨hnat, ?_⟩
  have hpow : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by omega) L
  have hpowR : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 L : ℕ) := by exact_mod_cast hpow
  have hlog2 : (1 : ℝ) < 2 := by norm_num
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlog_le : Real.logb 2 (L : ℝ) ≤ (Nat.clog 2 L : ℝ) := by
    calc Real.logb 2 (L : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 L : ℕ)) := Real.logb_le_logb_of_le hlog2 hLpos hpowR
      _ = (Nat.clog 2 L : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hlog2, mul_one]
  have hnatR : (Nat.clog 2 L : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Proposition 3.1 (Part 1 on `SymInfTree`, `main.tex:145, 268`)**: The `Ω(log L)` lower bound
also holds on the infinite tree `SymInfTree` (at `W(v₁, v₂) = 2`). -/
public theorem rendezvous_lower_bound_logL_tree {S : Type u} (A : RendezvousAlg S)
    (huniv : A.IsUniversalRendezvous.{u, 0}) {L : ℕ} (hL : 2 ≤ L) :
    ∃ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ ∧ ℓ₁ ≤ L ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ L ∧ ℓ₁ ≠ ℓ₂ ∧
      SymInfTree.symWeight SymTreeNode.root (SymTreeNode.child 1 le_rfl) = 2 ∧
      (∃ t, A.MeetAt SymInfTree SymTreeNode.root ℓ₁ 0 (SymTreeNode.child 1 le_rfl) ℓ₂ 0 t) ∧
      ∀ t, A.MeetAt SymInfTree SymTreeNode.root ℓ₁ 0 (SymTreeNode.child 1 le_rfl) ℓ₂ 0 t →
        Nat.clog 2 L ≤ t ∧ Real.logb 2 (L : ℝ) ≤ (t : ℝ) := by
  rcases bipartite_sym_logL_lower_bound A SymInfTree ⊤ id SymTreeNode.parity
      symInfTree_deg
      (fun v p u q h ↦ by
        by_cases hp : 1 ≤ p
        · rw [symInfTree_step_eq hp, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
        · have hp0 : p = 0 := by omega
          subst hp0; rw [symInfTree_step_zero] at h; simp at h)
      (fun v p u q h ↦ by
        by_cases hp : 1 ≤ p
        · rw [symInfTree_step_eq hp, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact SymTreeNode.parity_move v p hp
        · have hp0 : p = 0 := by omega
          subst hp0; rw [symInfTree_step_zero] at h; simp at h)
      (v₁ := SymTreeNode.root) (v₂ := SymTreeNode.child 1 le_rfl)
      (by rw [SymTreeNode.parity_root, SymTreeNode.parity_child]; decide) hL with
    ⟨ℓ₁, ℓ₂, h1, h1L, h2, h2L, hne, hlb⟩
  have hex :
      ∃ t, A.MeetAt SymInfTree SymTreeNode.root ℓ₁ 0 (SymTreeNode.child 1 le_rfl) ℓ₂ 0 t := by
    rcases (RendezvousAlg.isUniversalRendezvous_iff A).1 huniv SymTreeNode SymInfTree
      symInfTree_connected SymTreeNode.root (SymTreeNode.child 1 le_rfl)
      ℓ₁ ℓ₂ 0 0 h1 h2 hne with ⟨t, _, hm⟩
    exact ⟨t, hm⟩
  refine ⟨ℓ₁, ℓ₂, h1, h1L, h2, h2L, hne, symInfTree_symWeight_root_child 1 le_rfl, hex,
    fun t hmeet ↦ ?_⟩
  have hnat := hlb t hmeet
  refine ⟨hnat, ?_⟩
  have hpow : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by omega) L
  have hpowR : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 L : ℕ) := by exact_mod_cast hpow
  have hlog2 : (1 : ℝ) < 2 := by norm_num
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlog_le : Real.logb 2 (L : ℝ) ≤ (Nat.clog 2 L : ℝ) := by
    calc Real.logb 2 (L : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 L : ℕ)) := Real.logb_le_logb_of_le hlog2 hLpos hpowR
      _ = (Nat.clog 2 L : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hlog2, mul_one]
  have hnatR : (Nat.clog 2 L : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Proposition 3.1 (Part 2, `main.tex:489-500`)**: On the infinite tree `SymInfTree`, for any
universal rendezvous algorithm `A`, any distinct positive labels `ℓ₁ ≠ ℓ₂`, and any weight
threshold `B`, there exist vertices `v₁ ≠ v₂` with `W(v₁, v₂) ≥ B` and wakeup rounds `τ₁, τ₂`
requiring at least `W(v₁, v₂) / 4` rounds since the earlier wakeup. -/
public theorem rendezvous_lower_bound_weight_tree {S : Type u} (A : RendezvousAlg S)
    (huniv : A.IsUniversalRendezvous.{u, 0}) {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) (B : ℕ) :
    ∃ (v₁ v₂ : SymTreeNode) (τ₁ τ₂ : ℕ),
      v₁ ≠ v₂ ∧
      B ≤ SymInfTree.symWeight v₁ v₂ ∧
      (∃ t, min τ₁ τ₂ ≤ t ∧ A.MeetAt SymInfTree v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t) ∧
      ∀ t, A.MeetAt SymInfTree v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t →
        SymInfTree.symWeight v₁ v₂ ≤ 4 * (t - min τ₁ τ₂) := by
  classical
  let i := B + 1
  let T : Finset ℕ := Finset.Icc (i + 1) (2 * i)
  have hTpos : ∀ j ∈ T, 1 ≤ j := by intro j hj; rw [Finset.mem_Icc] at hj; omega
  have hTne : T.Nonempty := ⟨i + 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hTcard : T.card = i := by rw [Nat.card_Icc]; omega
  let f : ℕ → SymTreeNode := fun r ↦ (A.runFromWakeup SymInfTree SymTreeNode.root ℓ₁ r).1
  have hstep : ∀ k, f (k + 1) ≠ f k →
      (∃ p q, SymInfTree.step (f k) p = some (f (k + 1), q)) ∧ k + 1 = k + 1 := by
    intro k hfk
    refine ⟨?_, rfl⟩
    dsimp only [f] at hfk ⊢
    rw [RendezvousAlg.runFromWakeup_succ] at hfk ⊢
    dsimp only at hfk ⊢
    cases hact : (A.round (A.runFromWakeup SymInfTree SymTreeNode.root ℓ₁ k).2
        (SymInfTree.deg (A.runFromWakeup SymInfTree SymTreeNode.root ℓ₁ k).1)).1 with
    | none => simp [hact] at hfk
    | some p =>
      cases hst : SymInfTree.step (A.runFromWakeup SymInfTree SymTreeNode.root ℓ₁ k).1 p with
      | none => simp [hact, hst] at hfk
      | some wq => exact ⟨p, wq.2, by simp [hst]⟩
  -- At least one `r ∈ T` is not visited by `f` during rounds `0 .. 2*i - 2`
  have hex_miss : ∃ r, ∃ hr : r ∈ T, ∀ t < 2 * i - 1, f t ≠ SymTreeNode.child r (hTpos r hr) := by
    by_contra hall
    push Not at hall
    let tVis : ℕ → ℕ := fun j ↦
      if hj : j ∈ T then Classical.choose (hall j hj) else 0
    have htVis : ∀ j (hj : j ∈ T),
        f (tVis j) = SymTreeNode.child j (hTpos j hj) := by
      intro j hj
      simp only [tVis, hj, ↓reduceDIte]
      exact (Classical.choose_spec (hall j hj)).2
    have htLt : ∀ j (hj : j ∈ T), tVis j < 2 * i - 1 := by
      intro j hj
      simp only [tVis, hj, ↓reduceDIte]
      exact (Classical.choose_spec (hall j hj)).1
    have hf0 : f 0 = SymTreeNode.root := by
      dsimp only [f]
      rw [RendezvousAlg.runFromWakeup_zero]
    rcases symInfTree_visit_children_lb f id hf0 (fun _ _ h ↦ h) hstep T hTpos hTne tVis htVis with
      ⟨r, hr, hlb⟩
    rw [hTcard] at hlb
    dsimp only [id] at hlb
    have := htLt r hr
    omega
  rcases hex_miss with ⟨r, hr, hmiss⟩
  have hrbounds : i + 1 ≤ r ∧ r ≤ 2 * i := Finset.mem_Icc.1 hr
  let v₂ := SymTreeNode.child r (hTpos r hr)
  have hw : SymInfTree.symWeight SymTreeNode.root v₂ = 2 * r :=
    symInfTree_symWeight_root_child r (hTpos r hr)
  have hvne : SymTreeNode.root ≠ v₂ := by
    intro h
    have hword := congrArg SymTreeNode.word h
    rw [SymTreeNode.root_word, SymTreeNode.child_word] at hword
    simp at hword
  let τ₂ := 2 * i - 1
  have hex : ∃ t, min 0 τ₂ ≤ t ∧ A.MeetAt SymInfTree SymTreeNode.root ℓ₁ 0 v₂ ℓ₂ τ₂ t :=
    (RendezvousAlg.isUniversalRendezvous_iff A).1 huniv SymTreeNode SymInfTree
      symInfTree_connected SymTreeNode.root v₂ ℓ₁ ℓ₂ 0 τ₂ hℓ₁ hℓ₂ hne
  refine ⟨SymTreeNode.root, v₂, 0, τ₂, hvne, by omega, hex, fun t hmeet ↦ ?_⟩
  have ht_ge : τ₂ ≤ t := by
    by_contra hlt
    push Not at hlt
    rw [RendezvousAlg.meetAt_iff,
      RendezvousAlg.agentPos_eq, Nat.sub_zero,
      A.agentPos_of_le SymInfTree v₂ ℓ₂ τ₂ t (le_of_lt hlt)] at hmeet
    exact hmiss t hlt hmeet
  simp only [Nat.zero_min, Nat.sub_zero]
  omega

/-- **Proposition 3.1 (Combined `Θ(max(W(v₁, v₂), log L))` lower bound on `SymInfTree`,
`main.tex:489-491`)**: For any universal rendezvous algorithm `A`, any `L ≥ 2`, and any threshold
`B`, there exists an instance on `SymInfTree` with labels in `{1, ..., L}` and `W(v₁, v₂) ≥ B`
whose rendezvous time is at least `max(W(v₁, v₂), log₂ L) / 4` (and additionally an instance with
`W = 2` achieving `≥ log₂ L` via `rendezvous_lower_bound_logL_tree` /
`rendezvous_lower_bound_logL_K2`). -/
public theorem rendezvous_lower_bound_max {S : Type u} (A : RendezvousAlg S)
    (huniv : A.IsUniversalRendezvous.{u, 0}) {L : ℕ} (hL : 2 ≤ L) (B : ℕ) :
    ∃ (v₁ v₂ : SymTreeNode) (ℓ₁ ℓ₂ τ₁ τ₂ : ℕ),
      v₁ ≠ v₂ ∧ 1 ≤ ℓ₁ ∧ ℓ₁ ≤ L ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ L ∧ ℓ₁ ≠ ℓ₂ ∧
      B ≤ SymInfTree.symWeight v₁ v₂ ∧
      (∃ t, min τ₁ τ₂ ≤ t ∧ A.MeetAt SymInfTree v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t) ∧
      ∀ t, A.MeetAt SymInfTree v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t →
        max (SymInfTree.symWeight v₁ v₂ : ℝ) (Real.logb 2 (L : ℝ)) / 4 ≤
          ((t - min τ₁ τ₂ : ℕ) : ℝ) := by
  let B' := max B (Nat.clog 2 L)
  rcases rendezvous_lower_bound_weight_tree A huniv (ℓ₁ := 1) (ℓ₂ := 2)
      le_rfl (by omega) (by omega) B' with ⟨v₁, v₂, τ₁, τ₂, hvne, hB', hex, hlb⟩
  refine ⟨v₁, v₂, 1, 2, τ₁, τ₂, hvne, le_rfl, by omega, by omega, hL, by omega,
    le_trans (le_max_left _ _) hB', hex, fun t hmeet ↦ ?_⟩
  have hnat := hlb t hmeet
  have hlog_le_clog : Real.logb 2 (L : ℝ) ≤ (Nat.clog 2 L : ℝ) := by
    have hpow : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by omega) L
    have hpowR : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 L : ℕ) := by exact_mod_cast hpow
    have hlog2 : (1 : ℝ) < 2 := by norm_num
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    calc Real.logb 2 (L : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 L : ℕ)) := Real.logb_le_logb_of_le hlog2 hLpos hpowR
      _ = (Nat.clog 2 L : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hlog2, mul_one]
  have hclog_le_W : (Nat.clog 2 L : ℝ) ≤ (SymInfTree.symWeight v₁ v₂ : ℝ) := by
    exact_mod_cast (le_trans (le_max_right B (Nat.clog 2 L)) hB')
  have hmax_eq : max (SymInfTree.symWeight v₁ v₂ : ℝ) (Real.logb 2 (L : ℝ)) =
      (SymInfTree.symWeight v₁ v₂ : ℝ) :=
    max_eq_left (le_trans hlog_le_clog hclog_le_W)
  rw [hmax_eq]
  have hnatR : (SymInfTree.symWeight v₁ v₂ : ℝ) ≤ 4 * ((t - min τ₁ τ₂ : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ### Discrepancy 2 counterexample (`main.tex:445, 481`): shortest path vs UTH index -/

/-- A 4-vertex finite connected graph (with self-loops at `0` and `2`, permitted by `main.tex:194`)
where `[1, 1]` gives weight `≤ 8` in both directions between `0` and `2`, while the unique
shortest path from `0` to `2` is `[M + 1]` of length `1`. -/
public def ShortcutGraph (M : ℕ) (hM : 2 ≤ M) : PortGraph (Fin 4) where
  deg v :=
    match v with
    | ⟨0, _⟩ => ((M + 1 : ℕ) : ℕ∞)
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => ((M + 1 : ℕ) : ℕ∞)
    | ⟨3, _⟩ => 2
  step v p :=
    match v with
    | ⟨0, _⟩ =>
      if p = 1 then some (⟨1, by omega⟩, 2)
      else if p = 2 then some (⟨3, by omega⟩, 1)
      else if 3 ≤ p ∧ p ≤ M then some (⟨0, by omega⟩, p)
      else if p = M + 1 then some (⟨2, by omega⟩, M + 1)
      else none
    | ⟨1, _⟩ =>
      if p = 1 then some (⟨2, by omega⟩, 2)
      else if p = 2 then some (⟨0, by omega⟩, 1)
      else none
    | ⟨2, _⟩ =>
      if p = 1 then some (⟨3, by omega⟩, 2)
      else if p = 2 then some (⟨1, by omega⟩, 1)
      else if 3 ≤ p ∧ p ≤ M then some (⟨2, by omega⟩, p)
      else if p = M + 1 then some (⟨0, by omega⟩, M + 1)
      else none
    | ⟨3, _⟩ =>
      if p = 1 then some (⟨0, by omega⟩, 2)
      else if p = 2 then some (⟨2, by omega⟩, 1)
      else none
  step_isSome_iff v p := by
    fin_cases v <;> dsimp only
    · by_cases h1 : p = 1
      · subst h1
        have hle : (1 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 ≤ M + 1 by omega)
        simp only [↓reduceIte, Option.isSome_some, le_refl, true_and, true_iff]
        exact hle
      · by_cases h2 : p = 2
        · subst h2
          have hle : (2 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ M + 1 by omega)
          simp only [h1, ↓reduceIte, Option.isSome_some, true_iff]
          exact ⟨by omega, hle⟩
        · by_cases h3 : 3 ≤ p ∧ p ≤ M
          · have hle : (p : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := Nat.cast_le.2 (by omega)
            simp only [h1, h2, h3, and_self, ↓reduceIte, Option.isSome_some, true_iff]
            exact ⟨by omega, hle⟩
          · by_cases h4 : p = M + 1
            · subst h4
              simp only [h1, h2, h3, ↓reduceIte, Option.isSome_some, true_iff]
              exact ⟨by omega, le_rfl⟩
            · simp only [h1, h2, h3, h4, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
                false_iff]
              intro ⟨hp1, hp2⟩
              have hp2' : p ≤ M + 1 := Nat.cast_le.1 hp2
              omega
    · by_cases h1 : p = 1
      · subst h1; simp
      · by_cases h2 : p = 2
        · subst h2; simp
        · simp only [h1, h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro ⟨hp1, hp2⟩
          have hp2' : p ≤ 2 := Nat.cast_le.1 hp2
          omega
    · by_cases h1 : p = 1
      · subst h1
        have hle : (1 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 ≤ M + 1 by omega)
        simp only [↓reduceIte, Option.isSome_some, le_refl, true_and, true_iff]
        exact hle
      · by_cases h2 : p = 2
        · subst h2
          have hle : (2 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ M + 1 by omega)
          simp only [h1, ↓reduceIte, Option.isSome_some, true_iff]
          exact ⟨by omega, hle⟩
        · by_cases h3 : 3 ≤ p ∧ p ≤ M
          · have hle : (p : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := Nat.cast_le.2 (by omega)
            simp only [h1, h2, h3, and_self, ↓reduceIte, Option.isSome_some, true_iff]
            exact ⟨by omega, hle⟩
          · by_cases h4 : p = M + 1
            · subst h4
              simp only [h1, h2, h3, ↓reduceIte, Option.isSome_some, true_iff]
              exact ⟨by omega, le_rfl⟩
            · simp only [h1, h2, h3, h4, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
                false_iff]
              intro ⟨hp1, hp2⟩
              have hp2' : p ≤ M + 1 := Nat.cast_le.1 hp2
              omega
    · by_cases h1 : p = 1
      · subst h1; simp
      · by_cases h2 : p = 2
        · subst h2; simp
        · simp only [h1, h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro ⟨hp1, hp2⟩
          have hp2' : p ≤ 2 := Nat.cast_le.1 hp2
          omega
  step_symm v p u q h := by
    fin_cases v <;> dsimp only at h
    · by_cases h1 : p = 1
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · by_cases h2 : p = 2
        · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · by_cases h3 : 3 ≤ p ∧ p ≤ M
          · simp only [h1, h2, h3, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; simp [h1, h2, h3]
          · by_cases h4 : p = M + 1
            · subst h4
              simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [h1, h2, h3, ↓reduceIte]
            · simp [h1, h2, h3, h4] at h
    · by_cases h1 : p = 1
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · by_cases h2 : p = 2
        · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · simp [h1, h2] at h
    · by_cases h1 : p = 1
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · by_cases h2 : p = 2
        · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · by_cases h3 : 3 ≤ p ∧ p ≤ M
          · simp only [h1, h2, h3, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; simp [h1, h2, h3]
          · by_cases h4 : p = M + 1
            · subst h4
              simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [h1, h2, h3, ↓reduceIte]
            · simp [h1, h2, h3, h4] at h
    · by_cases h1 : p = 1
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · by_cases h2 : p = 2
        · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · simp [h1, h2] at h

public theorem shortcutGraph_connected (M : ℕ) (hM : 2 ≤ M) : (ShortcutGraph M hM).Connected := by
  let G := ShortcutGraph M hM
  have h01 : G.ValidPath ⟨0, by omega⟩ [1] ⟨1, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨1, by omega⟩, 2, by simp [G, ShortcutGraph],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h12 : G.ValidPath ⟨1, by omega⟩ [1] ⟨2, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨2, by omega⟩, 2, by simp [G, ShortcutGraph],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h23 : G.ValidPath ⟨2, by omega⟩ [1] ⟨3, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨3, by omega⟩, 2, by simp [G, ShortcutGraph],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h30 : G.ValidPath ⟨3, by omega⟩ [1] ⟨0, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨0, by omega⟩, 2, by simp [G, ShortcutGraph],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have hto0 : ∀ u : Fin 4, ∃ π, G.ValidPath u π ⟨0, by omega⟩ := by
    intro u
    fin_cases u
    · exact ⟨[], (G.validPath_nil_iff _ _).2 rfl⟩
    · exact ⟨[1, 1, 1], G.validPath_append_iff.2 ⟨⟨2, by omega⟩, h12,
        G.validPath_append_iff.2 ⟨⟨3, by omega⟩, h23, h30⟩⟩⟩
    · exact ⟨[1, 1], G.validPath_append_iff.2 ⟨⟨3, by omega⟩, h23, h30⟩⟩
    · exact ⟨[1], h30⟩
  rw [PortGraph.connected_iff]
  intro u v
  rcases hto0 u with ⟨π₁, hπ₁⟩
  rcases hto0 v with ⟨π₂, hπ₂⟩
  rcases G.validPath_revPath hπ₂ with ⟨rev, _, _, hrev, _⟩
  exact ⟨π₁ ++ rev, G.validPath_append_iff.2 ⟨⟨0, by omega⟩, hπ₁, hrev⟩⟩

/-- **Discrepancy 2 counterexample (`main.tex:445, 481`)**: for every `M ≥ 2`, on the finite
connected 4-vertex graph `ShortcutGraph M hM`, vertices `0` and `2` satisfy `W(0, 2) ≤ 8`, yet
the unique shortest path `[M + 1]` from `0` to `2` has 1-based UTH index `k* ≥ M + 1` (violating
`k* ≤ W(0, 2)` for all `M ≥ 8`). -/
public theorem shortestPath_uthIndex_gt_symWeight (M : ℕ) (hM : 2 ≤ M) :
    let G := ShortcutGraph M hM
    let v₁ : Fin 4 := ⟨0, by omega⟩
    let v₂ : Fin 4 := ⟨2, by omega⟩
    G.Connected ∧
    G.symWeight v₁ v₂ ≤ 8 ∧
    G.ValidPath v₁ [M + 1] v₂ ∧
    (∀ π, G.ValidPath v₁ π v₂ → π.length ≤ 1 → π = [M + 1]) ∧
    M + 1 ≤ uthIndex [M + 1] + 1 := by
  intro G v₁ v₂
  have h01 : G.ValidPath v₁ [1] ⟨1, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨1, by omega⟩, 2, by simp [G, ShortcutGraph, v₁],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h12 : G.ValidPath ⟨1, by omega⟩ [1] v₂ :=
    G.validPath_cons_iff.2 ⟨v₂, 2, by simp [G, ShortcutGraph, v₂],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h23 : G.ValidPath v₂ [1] ⟨3, by omega⟩ :=
    G.validPath_cons_iff.2 ⟨⟨3, by omega⟩, 2, by simp [G, ShortcutGraph, v₂],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have h30 : G.ValidPath ⟨3, by omega⟩ [1] v₁ :=
    G.validPath_cons_iff.2 ⟨v₁, 2, by simp [G, ShortcutGraph, v₁],
      (G.validPath_nil_iff _ _).2 rfl⟩
  have hw12 : G.weight v₁ v₂ ≤ 8 := by
    have hpath : G.ValidPath v₁ [1, 1] v₂ :=
      G.validPath_append_iff.2 ⟨⟨1, by omega⟩, h01, h12⟩
    have h := G.weight_le_pairVal hpath
    rw [pairVal_pathType] at h
    simpa [maxPort_cons, maxPort_nil] using h
  have hw21 : G.weight v₂ v₁ ≤ 8 := by
    have hpath : G.ValidPath v₂ [1, 1] v₁ :=
      G.validPath_append_iff.2 ⟨⟨3, by omega⟩, h23, h30⟩
    have h := G.weight_le_pairVal hpath
    rw [pairVal_pathType] at h
    simpa [maxPort_cons, maxPort_nil] using h
  have hsym : G.symWeight v₁ v₂ ≤ 8 := by
    rw [PortGraph.symWeight_eq]
    exact max_le hw12 hw21
  have hdirect : G.ValidPath v₁ [M + 1] v₂ := by
    refine G.validPath_cons_iff.2 ⟨v₂, M + 1, ?_, (G.validPath_nil_iff _ _).2 rfl⟩
    have h1 : M + 1 ≠ 1 := by omega
    have h2 : M + 1 ≠ 2 := by omega
    have h3 : ¬ (3 ≤ M + 1 ∧ M + 1 ≤ M) := by omega
    simp only [G, ShortcutGraph, v₁, v₂, h1, h2, h3, ↓reduceIte]
  have huniq : ∀ π, G.ValidPath v₁ π v₂ → π.length ≤ 1 → π = [M + 1] := by
    intro π hπ hlen
    cases π with
    | nil =>
      have := (G.validPath_nil_iff v₁ v₂).1 hπ
      simp [v₁, v₂] at this
    | cons p ps =>
      simp only [List.length_cons] at hlen
      have hps : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hps
      rcases (G.validPath_cons_iff.1 hπ) with ⟨w, q, hsp, hwnil⟩
      have hwv₂ : w = v₂ := (G.validPath_nil_iff w v₂).1 hwnil
      subst hwv₂
      dsimp only [G, ShortcutGraph, v₁] at hsp
      by_cases h1 : p = 1
      · simp [h1, v₂] at hsp
      · by_cases h2 : p = 2
        · subst h2; simp [v₂] at hsp
        · by_cases h3 : 3 ≤ p ∧ p ≤ M
          · simp [h1, h2, h3, v₂] at hsp
          · by_cases h4 : p = M + 1
            · rw [h4]
            · simp [h1, h2, h3, h4] at hsp
  -- Lower bound `uthIndex [M + 1] ≥ M` using singletons `[1], ..., [M]`
  have hidx : M ≤ uthIndex [M + 1] := by
    let f : ℕ → ℕ := fun k ↦ uthIndex [k + 1]
    have hlt : ∀ k ∈ Finset.range M, f k < uthIndex [M + 1] := by
      intro k hk
      rw [Finset.mem_range] at hk
      have huth : UthLt (uthPath (f k)) (uthPath (uthIndex [M + 1])) := by
        rw [uthPath_uthIndex (by simp) (by intro p hp; simp at hp; omega),
          uthPath_uthIndex (by simp) (by intro p hp; simp at hp; omega)]
        refine uthLt_of_pairVal_lt ?_
        rw [pairVal_pathType, pairVal_pathType]
        simp only [maxPort_cons, maxPort_nil, Nat.max_zero, List.length_singleton, pow_one, one_mul]
        omega
      exact (uthPath_lt_iff _ _).2 huth
    have hinj : Set.InjOn f (Finset.range M : Set ℕ) := by
      intro a _ b _ hab
      have h1 := uthPath_uthIndex (π := [a + 1]) (by simp) (by intro p hp; simp at hp; omega)
      have h2 := uthPath_uthIndex (π := [b + 1]) (by simp) (by intro p hp; simp at hp; omega)
      have hEq : ([a + 1] : List ℕ) = [b + 1] := by rw [← h1, ← h2]; exact congrArg uthPath hab
      injection hEq with h
      omega
    have himg : (Finset.range M).image f ⊆ Finset.range (uthIndex [M + 1]) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      exact Finset.mem_range.2 (hlt k hk)
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
    exact hcard
  exact ⟨shortcutGraph_connected M hM, hsym, hdirect, huniq, by omega⟩

/-! ### Joint non-vacuity witnesses on intended-domain objects -/

/-- Non-vacuity witness for Theorem 2.1 and Proposition 2.1: `SymInfTree` is a connected graph
with all vertices of countably infinite degree, and `uthAlg` witnesses `IsUniversalTreasureHunt`. -/
public theorem nonvacuity_treasureHunt :
    SymInfTree.Connected ∧
      (∀ v : SymTreeNode, SymInfTree.deg v = ⊤) ∧
      uthAlg.IsUniversalTreasureHunt.{0, 0} ∧
      SymInfTree.weight SymTreeNode.root (SymTreeNode.child 5 (by omega)) = 10 :=
  ⟨symInfTree_connected, symInfTree_deg, uthAlg_universal,
    symInfTree_weight_root_child 5 (by omega)⟩

/-- Non-vacuity witness for Theorem 3.1 and Proposition 3.1: `urvAlg` witnesses
`IsUniversalRendezvous` on both infinite-degree `SymInfTree` and finite `K2`. -/
public theorem nonvacuity_rendezvous :
    SymInfTree.Connected ∧
      K2.Connected ∧
      urvAlg.IsUniversalRendezvous.{0, 0} ∧
      SymInfTree.symWeight SymTreeNode.root (SymTreeNode.child 3 (by omega)) = 6 ∧
      K2.symWeight false true = 2 :=
  ⟨symInfTree_connected, k2_connected, urvAlg_universal,
    symInfTree_symWeight_root_child 3 (by omega), k2_symWeight⟩

end Papers.arxiv_2310_01136
