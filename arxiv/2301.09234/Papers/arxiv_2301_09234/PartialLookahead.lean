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

public import Papers.arxiv_2301_09234.BlindPoly
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Partial Lookahead 2DFTs: Crossing-State Regularity and Totalization

This module develops prefix-crossing automata for arbitrary (not necessarily total)
`Lookahead2DFT`s. Given any `T : Lookahead2DFT Q QL QR Γ Δ`:

* The set of words on which `T` halts in a prescribed final state `q_f` is regular.
* In particular, the halting domain `{ w | T.HaltsOn w }` is regular.
* `T` can be simulated on its halting domain by a *total* plain `TwoWayDFT` with identical
  origin-tracked outputs.

## Main results

* `Papers.arxiv_2301_09234.Lookahead2DFT.isRegular_haltsIn`: regularity of halting in final
  state `q_f`.
* `Papers.arxiv_2301_09234.Lookahead2DFT.isRegular_haltsOn`: regularity of the halting domain.
* `Papers.arxiv_2301_09234.Lookahead2DFT.exists_twoWayDFT_partial`: total plain `TwoWayDFT`
  agreeing with any partial `Lookahead2DFT` on all halting inputs.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Generic finite-state orbit iteration with pigeonhole bound -/

/-- Iterate a partial transition `step : Q → Q ⊕ R` for at most `n` steps. -/
@[expose] def iterOrbit {Q R : Type*} (step : Q → Q ⊕ R) : ℕ → Q → Option R
  | 0, _ => none
  | n + 1, q =>
    match step q with
    | .inl q' => iterOrbit step n q'
    | .inr r => some r

theorem iterOrbit_mono {Q R : Type*} (step : Q → Q ⊕ R) :
    ∀ {m n : ℕ} {q : Q} {r : R}, m ≤ n → iterOrbit step m q = some r → iterOrbit step n q = some r
  | 0, _, _, _, _, h => by simp [iterOrbit] at h
  | m + 1, 0, _, _, hle, _ => by omega
  | m + 1, n + 1, q, r, hle, h => by
    simp only [iterOrbit] at h ⊢
    cases hs : step q with
    | inl q' => rw [hs] at h; exact iterOrbit_mono step (by omega) h
    | inr r' => rw [hs] at h; exact h

theorem iterOrbit_unique {Q R : Type*} (step : Q → Q ⊕ R) {m n : ℕ} {q : Q} {r₁ r₂ : R}
    (h₁ : iterOrbit step m q = some r₁) (h₂ : iterOrbit step n q = some r₂) : r₁ = r₂ := by
  have h1' := iterOrbit_mono step (Nat.le_max_left m n) h₁
  have h2' := iterOrbit_mono step (Nat.le_max_right m n) h₂
  rw [h1'] at h2'; exact Option.some.inj h2'

/-- If `iterOrbit step n q = some r` for some `n`, then `Fintype.card Q` steps suffice. -/
theorem iterOrbit_card_of_exists {Q R : Type*} [Fintype Q] (step : Q → Q ⊕ R) {q : Q} {r : R}
    (hex : ∃ n, iterOrbit step n q = some r) :
    iterOrbit step (Fintype.card Q) q = some r := by
  classical
  let m := Nat.find hex
  have hm : iterOrbit step m q = some r := Nat.find_spec hex
  have hmin : ∀ j < m, iterOrbit step j q ≠ some r := fun j hj => Nat.find_min hex hj
  suffices hle : m ≤ Fintype.card Q from iterOrbit_mono step hle hm
  by_contra hgt
  have hlt : Fintype.card Q < m := by omega
  have hseq : ∀ (n : ℕ) (q0 : Q), iterOrbit step n q0 = some r →
      (∀ j < n, iterOrbit step j q0 ≠ some r) →
      ∃ f : Fin n → Q, (∀ (h0 : 0 < n), f ⟨0, h0⟩ = q0) ∧
        (∀ (i : ℕ) (hi : i + 1 < n), step (f ⟨i, by omega⟩) = .inl (f ⟨i + 1, hi⟩)) ∧
        (∀ (i : ℕ) (hi : i < n), iterOrbit step (n - i) (f ⟨i, hi⟩) = some r) := by
    intro n
    induction n with
    | zero => intro q0 h _; simp [iterOrbit] at h
    | succ n ih =>
      intro q0 h hmin0
      simp only [iterOrbit] at h
      cases hs : step q0 with
      | inr r' =>
        rw [hs] at h; cases h
        have hn0 : n = 0 := by
          by_contra hne
          have h1 := hmin0 1 (by omega)
          simp [iterOrbit, hs] at h1
        subst hn0
        refine ⟨fun _ => q0, fun _ => rfl, fun i hi => by omega, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0; simp [iterOrbit, hs]
      | inl q1 =>
        rw [hs] at h
        have hmin1 : ∀ j < n, iterOrbit step j q1 ≠ some r := fun j hj heq => by
          have := hmin0 (j + 1) (by omega)
          simp only [iterOrbit, hs] at this
          exact this heq
        obtain ⟨f', hf'0, hf'st, hf'reach⟩ := ih q1 h hmin1
        have hn_pos : 0 < n := by cases n with | zero => simp [iterOrbit] at h | succ _ => omega
        refine ⟨Fin.cons q0 f', fun _ => rfl, fun i hi => ?_, fun i hi => ?_⟩
        · cases i with
          | zero =>
            have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
            have h1 : (⟨1, hi⟩ : Fin (n + 1)) = (⟨0, hn_pos⟩ : Fin n).succ := rfl
            rw [h0, h1, Fin.cons_zero, Fin.cons_succ, hf'0 hn_pos]
            exact hs
          | succ i =>
            have ha : (⟨i + 1, by omega⟩ : Fin (n + 1)) = (⟨i, by omega⟩ : Fin n).succ := rfl
            have hb : (⟨i + 2, hi⟩ : Fin (n + 1)) = (⟨i + 1, by omega⟩ : Fin n).succ := rfl
            rw [ha, hb, Fin.cons_succ, Fin.cons_succ]
            exact hf'st i (by omega)
        · cases i with
          | zero =>
            have h0 : (⟨0, hi⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0, Fin.cons_zero, Nat.sub_zero, iterOrbit, hs]; exact h
          | succ i =>
            have ha : (⟨i + 1, hi⟩ : Fin (n + 1)) = (⟨i, by omega⟩ : Fin n).succ := rfl
            rw [ha, Fin.cons_succ]
            simpa [show n + 1 - (i + 1) = n - i by omega] using hf'reach i (by omega)
  obtain ⟨f, hf0, hfst, hfreach⟩ := hseq m q hm hmin
  have hcard : Fintype.card Q < Fintype.card (Fin m) := by simpa using hlt
  obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hshort : ∀ (x y : Fin m), x.1 < y.1 → f x = f y → False := by
    intro x y hxy hfxy
    have hjump : ∀ (d k : ℕ) (hk : k ≤ x.1), x.1 - k = d →
        iterOrbit step (d + (m - y.1)) (f ⟨k, by omega⟩) = some r := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have hkx : k = x.1 := by omega
        subst hkx
        simp only [zero_add]
        have hfx : f ⟨x.1, by omega⟩ = f y := hfxy
        rw [hfx]; exact hfreach y.1 y.2
      | succ d ihd =>
        intro k hk hd
        have hkx : k < x.1 := by omega
        rw [show d + 1 + (m - y.1) = (d + (m - y.1)) + 1 by omega, iterOrbit, hfst k (by omega)]
        exact ihd (k + 1) (by omega) (by omega)
    have h0 := hjump x.1 0 (Nat.zero_le _) (Nat.sub_zero _)
    rw [hf0 (by omega)] at h0
    exact hmin (x.1 + (m - y.1)) (by omega) h0
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h1 | h2
  · exact hshort a b h1 hfab
  · exact hshort b a h2 hfab.symm

namespace Lookahead2DFT

variable {Q QL QR Γ Δ : Type*}

/-! ## Final halting state and bounded-zone runs -/

/-- Run a `Lookahead2DFT` for up to `n` steps and return its halting state (if it halts). -/
@[expose] def runState (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) :
    ℕ → Q × Fin (w.length + 2) → Option Q
  | 0, _ => none
  | n + 1, (q, p) =>
    match T.stepCfg w (q, p) with
    | none => some q
    | some (q', p', _) => T.runState w n (q', p')

theorem runState_zero (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ)
    (c : Q × Fin (w.length + 2)) : T.runState w 0 c = none := rfl

theorem runState_succ (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (n : ℕ)
    (q : Q) (p : Fin (w.length + 2)) :
    T.runState w (n + 1) (q, p) =
      match T.stepCfg w (q, p) with
      | none => some q
      | some (q', p', _) => T.runState w n (q', p') := rfl

theorem runState_isSome_iff (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) :
    ∀ (n : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runState w n c).isSome ↔ (T.runAux w n c).isSome
  | 0, _ => by simp [runState, runAux]
  | n + 1, (q, p) => by
    simp only [runState, runAux]
    cases T.stepCfg w (q, p) with
    | none => simp
    | some r =>
      rcases r with ⟨q', p', out⟩
      simpa using runState_isSome_iff T w n (q', p')

theorem runState_mono (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) :
    ∀ {m n : ℕ} {c : Q × Fin (w.length + 2)} {q_f : Q},
      m ≤ n → T.runState w m c = some q_f → T.runState w n c = some q_f
  | 0, _, _, _, _, h => by simp [runState] at h
  | m + 1, 0, _, _, hle, _ => by omega
  | m + 1, n + 1, (q, p), q_f, hle, h => by
    simp only [runState] at h ⊢
    cases hs : T.stepCfg w (q, p) with
    | none => rw [hs] at h; exact h
    | some r =>
      rcases r with ⟨q', p', out⟩
      rw [hs] at h
      exact runState_mono T w (by omega) h

theorem runState_unique (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {m n : ℕ}
    {c : Q × Fin (w.length + 2)} {q₁ q₂ : Q}
    (h₁ : T.runState w m c = some q₁) (h₂ : T.runState w n c = some q₂) : q₁ = q₂ := by
  have h1' := T.runState_mono w (Nat.le_max_left m n) h₁
  have h2' := T.runState_mono w (Nat.le_max_right m n) h₂
  rw [h1'] at h2'; exact Option.some.inj h2'

/-- `T` halts on `w` starting from `(T.start, 0)`. -/
@[expose] def HaltsOn (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) : Prop :=
  ∃ n, (T.runAux w n (T.start, 0)).isSome

/-- `T` halts on `w` starting from `(T.start, 0)` in final state `q_f`. -/
@[expose] def HaltsIn (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (q_f : Q) : Prop :=
  ∃ n, T.runState w n (T.start, 0) = some q_f

theorem haltsOn_iff_exists_haltsIn (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) :
    T.HaltsOn w ↔ ∃ q_f, T.HaltsIn w q_f := by
  constructor
  · rintro ⟨n, hn⟩
    have hs := (T.runState_isSome_iff w n (T.start, 0)).2 hn
    rcases Option.isSome_iff_exists.1 hs with ⟨q_f, hqf⟩
    exact ⟨q_f, n, hqf⟩
  · rintro ⟨q_f, n, hqf⟩
    exact ⟨n, (T.runState_isSome_iff w n (T.start, 0)).1 (by rw [hqf]; rfl)⟩

/-- Run `T` on `w` inside the prefix zone `{ p | p.1 ≤ B }`: returns `some (.inl q)` upon exiting
to `p.1 > B`, `some (.inr q_f)` upon halting inside the zone, or `none` if fuel runs out. -/
private def runZone (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (B : ℕ) :
    ℕ → Q × Fin (w.length + 2) → Option (Q ⊕ Q)
  | 0, _ => none
  | n + 1, (q, p) =>
    if p.1 > B then some (.inl q)
    else match T.stepCfg w (q, p) with
      | none => some (.inr q)
      | some (q', p', _) => T.runZone w B n (q', p')

private theorem runZone_mono (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (B : ℕ) :
    ∀ {m n : ℕ} {c : Q × Fin (w.length + 2)} {r : Q ⊕ Q},
      m ≤ n → T.runZone w B m c = some r → T.runZone w B n c = some r
  | 0, _, _, _, _, h => by simp [runZone] at h
  | m + 1, 0, _, _, hle, _ => by omega
  | m + 1, n + 1, (q, p), r, hle, h => by
    simp only [runZone] at h ⊢
    by_cases hgt : p.1 > B
    · simp only [hgt, ↓reduceIte] at h ⊢; exact h
    · simp only [hgt, ↓reduceIte] at h ⊢
      cases hs : T.stepCfg w (q, p) with
      | none => rw [hs] at h; exact h
      | some t =>
        rcases t with ⟨q', p', _⟩
        rw [hs] at h
        exact runZone_mono T w B (by omega) h

private theorem runZone_unique (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (B : ℕ) {m n : ℕ}
    {c : Q × Fin (w.length + 2)} {r₁ r₂ : Q ⊕ Q}
    (h₁ : T.runZone w B m c = some r₁) (h₂ : T.runZone w B n c = some r₂) : r₁ = r₂ := by
  have h1' := T.runZone_mono w B (Nat.le_max_left m n) h₁
  have h2' := T.runZone_mono w B (Nat.le_max_right m n) h₂
  rw [h1'] at h2'; exact Option.some.inj h2'

private theorem stepCfg_pos_diff_le_one (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ)
    {q q' : Q} {p p' : Fin (w.length + 2)} {out : List (Δ × Fin w.length)}
    (hs : T.stepCfg w (q, p) = some (q', p', out)) :
    p'.1 ≤ p.1 + 1 ∧ p.1 ≤ p'.1 + 1 := by
  have hmove : ∀ m : Move, movePos p m = some p' → p'.1 ≤ p.1 + 1 ∧ p.1 ≤ p'.1 + 1 := by
    intro m hm
    cases m with
    | stay => rw [movePos_stay] at hm; cases hm; omega
    | left =>
      by_cases hp : 0 < p.1
      · rw [movePos_left_of_pos hp] at hm; cases hm; simp; omega
      · simp [movePos_eq, hp] at hm
    | right =>
      by_cases hp : p.1 + 1 < w.length + 2
      · rw [movePos_right_of_lt hp] at hm; cases hm; simp; omega
      · simp [movePos_eq, hp] at hm
  rw [Lookahead2DFT.stepCfg_eq] at hs
  dsimp only at hs
  split_ifs at hs with h0 h1
  · cases hd : T.deltaLeft q _ with
    | halt => rw [hd] at hs; cases hs
    | step _ m =>
      rw [hd] at hs; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
      rcases hs with ⟨_, hm, _, rfl, _⟩; exact hmove m hm
  · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
    change (match T.deltaSym q w[i] (T.lookL.stateAt w p) (rightStateAt T.lookR w p) with
      | .halt => none
      | .step q' m out => (movePos p m).map fun p' => (q', p', out.map (·, i))) = _ at hs
    cases hd : T.deltaSym q w[i] (T.lookL.stateAt w p) (rightStateAt T.lookR w p) with
    | halt => rw [hd] at hs; cases hs
    | step _ m _ =>
      rw [hd] at hs; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
      rcases hs with ⟨_, hm, _, rfl, _⟩; exact hmove m hm
  · cases hd : T.deltaRight q _ with
    | halt => rw [hd] at hs; cases hs
    | step _ m =>
      rw [hd] at hs; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
      rcases hs with ⟨_, hm, _, rfl, _⟩; exact hmove m hm

/-- Splitting a zone-`(B + 1)` run starting inside zone `B` at its first exit to `B + 1`. -/
private theorem runZone_split_exit (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {B : ℕ}
    (hB : B + 1 < w.length + 2) :
    ∀ (n : ℕ) (q : Q) (p : Fin (w.length + 2)), p.1 ≤ B → ∀ (r : Q ⊕ Q),
      T.runZone w (B + 1) n (q, p) = some r →
      (∃ k ≤ n, T.runZone w B k (q, p) = some r ∧ ∃ q_f, r = .inr q_f) ∨
      (∃ k₁ k₂ q_ex, k₁ + k₂ ≤ n + 1 ∧ k₂ ≤ n ∧
        T.runZone w B k₁ (q, p) = some (.inl q_ex) ∧
        T.runZone w (B + 1) k₂ (q_ex, ⟨B + 1, hB⟩) = some r) := by
  intro n
  induction n with
  | zero => intro q p _hp r h; simp [runZone] at h
  | succ n ih =>
    intro q p hp r h
    rw [runZone, ite_eq_right_iff.2 (by omega)] at h
    cases hs : T.stepCfg w (q, p) with
    | none =>
      rw [hs] at h; cases h
      refine Or.inl ⟨1, by omega, ?_, q, rfl⟩
      rw [runZone, ite_eq_right_iff.2 (by omega), hs]
    | some t =>
      rcases t with ⟨q', p', out⟩
      rw [hs] at h
      have hdiff := T.stepCfg_pos_diff_le_one w hs
      by_cases hp' : p'.1 ≤ B
      · rcases ih q' p' hp' r h with ⟨k, hk, hzk, q_f, rfl⟩ | ⟨k₁, k₂, q_ex, hsum, hk2, hz1, hz2⟩
        · refine Or.inl ⟨k + 1, by omega, ?_, q_f, rfl⟩
          rw [runZone, ite_eq_right_iff.2 (by omega), hs]; exact hzk
        · refine Or.inr ⟨k₁ + 1, k₂, q_ex, by omega, by omega, ?_, hz2⟩
          rw [runZone, ite_eq_right_iff.2 (by omega), hs]; exact hz1
      · have hp'_eq : p' = ⟨B + 1, hB⟩ := Fin.ext (show p'.1 = B + 1 by omega)
        subst hp'_eq
        refine Or.inr ⟨2, n, q', by omega, by omega, ?_, h⟩
        simp only [runZone, show ¬(p.1 > B) by omega, ↓reduceIte, hs, show B + 1 > B by omega]

/-- Concatenating a zone-`B` exit into a zone-`(B + 1)` run. -/
private theorem runZone_concat_exit (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {B : ℕ}
    (hB : B + 1 < w.length + 2) :
    ∀ (k₁ k₂ : ℕ) (q q_ex : Q) (p : Fin (w.length + 2)), p.1 ≤ B → ∀ (r : Q ⊕ Q),
      T.runZone w B k₁ (q, p) = some (.inl q_ex) →
      T.runZone w (B + 1) k₂ (q_ex, ⟨B + 1, hB⟩) = some r →
      T.runZone w (B + 1) (k₁ + k₂) (q, p) = some r := by
  intro k₁
  induction k₁ with
  | zero => intro _ _ _ _ _ _ h1 _; simp [runZone] at h1
  | succ k₁ ih =>
    intro k₂ q q_ex p hp r h1 h2
    rw [runZone, ite_eq_right_iff.2 (by omega)] at h1
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, runZone, ite_eq_right_iff.2 (by omega)]
    cases hs : T.stepCfg w (q, p) with
    | none => rw [hs] at h1; cases h1
    | some t =>
      rcases t with ⟨q', p', out⟩
      rw [hs] at h1
      have hdiff := T.stepCfg_pos_diff_le_one w hs
      by_cases hp' : p'.1 ≤ B
      · exact ih k₂ q' q_ex p' hp' r h1 h2
      · have hp'_eq : p' = ⟨B + 1, hB⟩ := Fin.ext (show p'.1 = B + 1 by omega)
        subst hp'_eq
        cases k₁ with
        | zero => simp [runZone] at h1
        | succ k₁' =>
          simp only [runZone, show B + 1 > B by omega, ↓reduceIte] at h1
          cases h1
          exact T.runZone_mono w (B + 1) (by omega) h2

/-- Halting inside zone `B` implies halting inside zone `B + 1` with the same state. -/
private theorem runZone_halt_mono (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {B : ℕ} :
    ∀ (k : ℕ) (q : Q) (p : Fin (w.length + 2)), p.1 ≤ B → ∀ (q_f : Q),
      T.runZone w B k (q, p) = some (.inr q_f) →
      T.runZone w (B + 1) k (q, p) = some (.inr q_f) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; simp [runZone] at h
  | succ k ih =>
    intro q p hp q_f h
    rw [runZone, ite_eq_right_iff.2 (by omega)] at h
    rw [runZone, ite_eq_right_iff.2 (by omega)]
    cases hs : T.stepCfg w (q, p) with
    | none => rw [hs] at h; exact h
    | some t =>
      rcases t with ⟨q', p', out⟩
      rw [hs] at h
      have hdiff := T.stepCfg_pos_diff_le_one w hs
      by_cases hp' : p'.1 ≤ B
      · exact ih q' p' hp' q_f h
      · cases k with
        | zero => simp [runZone] at h
        | succ k' => simp only [runZone, show p'.1 > B by omega, ↓reduceIte] at h; cases h

/-- Core zone-stepping equivalence at cell `B + 1`: relates `runZone w (B + 1)` starting at
`p_c = ⟨B + 1, hB⟩` to bounded `iterOrbit` bouncing against the zone-`B` summary `retB`. -/
private theorem runZone_step_cell [Fintype Q] (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ)
    {B : ℕ} (hB : B + 1 < w.length + 2)
    (retB : Q → Option (Q ⊕ Q))
    (hretB : ∀ q r, retB q = some r ↔ ∃ n, T.runZone w B n (q, ⟨B, by omega⟩) = some r)
    (stepC : Q → Q ⊕ Option (Q ⊕ Q))
    (hstepC : ∀ q, stepC q =
      match T.stepCfg w (q, ⟨B + 1, hB⟩) with
      | none => .inr (some (.inr q))
      | some (q', p', _) =>
        if p'.1 > B + 1 then .inr (some (.inl q'))
        else if p'.1 = B + 1 then .inl q'
        else match retB q' with
          | none => .inr none
          | some (.inl q'') => .inl q''
          | some (.inr q_f) => .inr (some (.inr q_f)))
    (q : Q) (r : Q ⊕ Q) :
    (∃ n, T.runZone w (B + 1) n (q, ⟨B + 1, hB⟩) = some r) ↔
      iterOrbit stepC (Fintype.card Q) q = some (some r) := by
  let pc : Fin (w.length + 2) := ⟨B + 1, hB⟩
  constructor
  · rintro ⟨n, hn⟩
    suffices hex : ∃ m, iterOrbit stepC m q = some (some r) from
      iterOrbit_card_of_exists stepC hex
    induction n using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      cases n with
      | zero => simp [runZone] at hn
      | succ n =>
        rw [runZone, ite_eq_right_iff.2 (by simp)] at hn
        cases hs : T.stepCfg w (q, pc) with
        | none =>
          rw [hs] at hn; cases hn
          refine ⟨1, ?_⟩
          rw [iterOrbit, hstepC q, hs]
        | some t =>
          rcases t with ⟨q', p', out⟩
          rw [hs] at hn
          have hdiff := T.stepCfg_pos_diff_le_one w hs
          by_cases hgt : p'.1 > B + 1
          · cases n with
            | zero => simp [runZone] at hn
            | succ n' =>
              simp only [runZone, hgt, ↓reduceIte] at hn; cases hn
              refine ⟨1, ?_⟩
              rw [iterOrbit, hstepC q, hs]
              simp [hgt]
          · by_cases heq : p'.1 = B + 1
            · have hp'c : p' = pc := Fin.ext heq
              subst hp'c
              obtain ⟨m, hm⟩ := ih n (by omega) q' hn
              refine ⟨m + 1, ?_⟩
              rw [iterOrbit, hstepC q, hs]; dsimp only
              simp only [hgt, ↓reduceIte]
              simp only [heq, ↓reduceIte]
              exact hm
            · have hp'B : p' = ⟨B, Nat.lt_of_succ_lt hB⟩ :=
                Fin.ext (show p'.1 = B by simp [pc] at hdiff; omega)
              subst hp'B
              rcases T.runZone_split_exit w hB n q' ⟨B, Nat.lt_of_succ_lt hB⟩ (by simp) r hn with
                ⟨k, _, hzk, q_f, rfl⟩ | ⟨k₁, k₂, q_ex, _, hk2, hz1, hz2⟩
              · have hret : retB q' = some (.inr q_f) := (hretB q' (.inr q_f)).2 ⟨k, hzk⟩
                refine ⟨1, ?_⟩
                rw [iterOrbit, hstepC q, hs]; dsimp only
                simp only [hgt, heq, ↓reduceIte, hret]
              · have hret : retB q' = some (.inl q_ex) := (hretB q' (.inl q_ex)).2 ⟨k₁, hz1⟩
                obtain ⟨m, hm⟩ := ih k₂ (by omega) q_ex hz2
                refine ⟨m + 1, ?_⟩
                rw [iterOrbit, hstepC q, hs]; dsimp only
                simp only [hgt, heq, ↓reduceIte, hret]
                exact hm
  · intro horb
    have hfrom : ∀ (m : ℕ) (q0 : Q), iterOrbit stepC m q0 = some (some r) →
        ∃ n, T.runZone w (B + 1) n (q0, pc) = some r := by
      intro m
      induction m with
      | zero => intro q0 h; simp [iterOrbit] at h
      | succ m ih =>
        intro q0 h
        rw [iterOrbit, hstepC q0] at h
        cases hs : T.stepCfg w (q0, pc) with
        | none =>
          rw [hs] at h; cases h
          exact ⟨1, by rw [runZone, ite_eq_right_iff.2 (by simp [pc]), hs]⟩
        | some t =>
          rcases t with ⟨q', p', out⟩
          rw [hs] at h; dsimp only at h
          have hdiff := T.stepCfg_pos_diff_le_one w hs
          by_cases hgt : p'.1 > B + 1
          · simp only [hgt, ↓reduceIte] at h; cases h
            refine ⟨2, ?_⟩
            simp only [runZone, show ¬(pc.1 > B + 1) by simp [pc], ↓reduceIte, hs, hgt]
          · by_cases heq : p'.1 = B + 1
            · simp only [hgt, ↓reduceIte] at h
              simp only [heq, ↓reduceIte] at h
              obtain ⟨n, hn⟩ := ih q' h
              have hp'c : p' = pc := Fin.ext heq
              subst hp'c
              exact ⟨n + 1, by rw [runZone, ite_eq_right_iff.2 (by simp [pc]), hs]; exact hn⟩
            · simp only [hgt, heq, ↓reduceIte] at h
              have hp'B : p' = ⟨B, Nat.lt_of_succ_lt hB⟩ :=
                Fin.ext (show p'.1 = B by simp [pc] at hdiff; omega)
              subst hp'B
              cases hret : retB q' with
              | none => rw [hret] at h; cases h
              | some o =>
                rw [hret] at h
                obtain ⟨k₁, hk₁⟩ := (hretB q' o).1 hret
                cases o with
                | inr q_f =>
                  cases h
                  refine ⟨k₁ + 1, ?_⟩
                  rw [runZone, ite_eq_right_iff.2 (by simp [pc]), hs]
                  exact T.runZone_halt_mono w k₁ q' ⟨B, Nat.lt_of_succ_lt hB⟩ (by simp) q_f hk₁
                | inl q'' =>
                  obtain ⟨k₂, hk₂⟩ := ih q'' h
                  refine ⟨k₁ + k₂ + 1, ?_⟩
                  rw [runZone, ite_eq_right_iff.2 (by simp [pc]), hs]
                  exact T.runZone_concat_exit w hB k₁ k₂ q' q'' ⟨B, Nat.lt_of_succ_lt hB⟩
                    (by simp) r hk₁ hk₂
    exact hfrom (Fintype.card Q) q horb

/-! ## Prefix-crossing DFA for a partial `Lookahead2DFT` -/

/-- State of the prefix-crossing DFA for a partial `Lookahead2DFT`. -/
private structure LookPrefixState (Q QL QR : Type*) where
  qL : QL
  startOut : QR → Option (Q ⊕ Q)
  retOut : QR → Q → Option (Q ⊕ Q)

private def lookPrefixEquiv (Q QL QR : Type*) :
    LookPrefixState Q QL QR ≃ QL × (QR → Option (Q ⊕ Q)) × (QR → Q → Option (Q ⊕ Q)) where
  toFun s := (s.qL, s.startOut, s.retOut)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

private theorem prefix_crossing_dfa [Finite Q] [Finite QL] [Finite QR]
    (T : Lookahead2DFT Q QL QR Γ Δ) :
    ∃ (S : Type) (_ : Fintype S) (D : SimpleDFA S Γ) (finalSt : S → Option Q),
      ∀ (w : List Γ) (q_f : Q), T.HaltsIn w q_f ↔ finalSt (D.run w) = some q_f := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  have := Fintype.ofFinite QR
  let _ : Fintype (LookPrefixState Q QL QR) :=
    Fintype.ofEquiv _ (lookPrefixEquiv Q QL QR).symm
  -- Base step at left endmarker `⊢` (`B = 0`)
  let stepLeft (qR : QR) (q : Q) : Q ⊕ Option (Q ⊕ Q) :=
    match T.deltaLeft q qR with
    | .halt => .inr (some (.inr q))
    | .step _ .left => .inr (some (.inr q))
    | .step q' .stay => .inl q'
    | .step q' .right => .inr (some (.inl q'))
  let leftOut (qR : QR) (q : Q) : Option (Q ⊕ Q) :=
    (iterOrbit (stepLeft qR) (Fintype.card Q) q).join
  -- Transition on one interior letter `c`
  let stepSym (s : LookPrefixState Q QL QR) (c : Γ) (qR : QR) (q : Q) : Q ⊕ Option (Q ⊕ Q) :=
    match T.deltaSym q c s.qL qR with
    | .halt => .inr (some (.inr q))
    | .step q' .right _ => .inr (some (.inl q'))
    | .step q' .stay _ => .inl q'
    | .step q' .left _ =>
      match s.retOut (T.lookR.step qR c) q' with
      | none => .inr none
      | some (.inl q'') => .inl q''
      | some (.inr q_f) => .inr (some (.inr q_f))
  let D : SimpleDFA (LookPrefixState Q QL QR) Γ :=
    { start :=
        { qL := T.lookL.start
          startOut := fun qR => leftOut qR T.start
          retOut := fun qR q => leftOut qR q }
      step := fun s c =>
        let retNew (qR : QR) (q : Q) : Option (Q ⊕ Q) :=
          (iterOrbit (stepSym s c qR) (Fintype.card Q) q).join
        { qL := T.lookL.step s.qL c
          startOut := fun qR =>
            match s.startOut (T.lookR.step qR c) with
            | none => none
            | some (.inr q_f) => some (.inr q_f)
            | some (.inl q') => retNew qR q'
          retOut := retNew } }
  -- Main invariant for `D.run u` on any split `w = u ++ v`
  have hinv : ∀ (u : List Γ),
      (D.run u).qL = T.lookL.run u ∧
      (∀ (v : List Γ) (r : Q ⊕ Q),
        ((D.run u).startOut (T.lookR.run v.reverse) = some r ↔
          ∃ n, T.runZone (u ++ v) u.length n (T.start, 0) = some r) ∧
        (∀ q : Q, (D.run u).retOut (T.lookR.run v.reverse) q = some r ↔
          ∃ n, T.runZone (u ++ v) u.length n (q, ⟨u.length, by simp; omega⟩) = some r)) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨rfl, fun v r => ?_⟩
      have hleft_iff : ∀ q : Q, leftOut (T.lookR.run v.reverse) q = some r ↔
          ∃ n, T.runZone ([] ++ v) 0 n (q, 0) = some r := by
        intro q
        have hjoin : leftOut (T.lookR.run v.reverse) q = some r ↔
            iterOrbit (stepLeft (T.lookR.run v.reverse)) (Fintype.card Q) q = some (some r) := by
          dsimp only [leftOut]
          cases iterOrbit (stepLeft (T.lookR.run v.reverse)) (Fintype.card Q) q with
          | none => simp
          | some o => cases o <;> simp
        rw [hjoin]
        constructor
        · intro horb
          have hfrom : ∀ (m : ℕ) (q0 : Q),
              iterOrbit (stepLeft (T.lookR.run v.reverse)) m q0 = some (some r) →
              ∃ n, T.runZone v 0 n (q0, 0) = some r := by
            intro m
            induction m with
            | zero => intro q0 h; simp [iterOrbit] at h
            | succ m ih =>
              intro q0 h
              rw [iterOrbit] at h
              have hrst : rightStateAt T.lookR v 0 = T.lookR.run v.reverse := by
                simp [rightStateAt_eq_ite]
              dsimp only [stepLeft] at h
              cases hd : T.deltaLeft q0 (T.lookR.run v.reverse) with
              | halt =>
                rw [hd] at h; cases h
                refine ⟨1, ?_⟩
                rw [runZone, ite_eq_right_iff.2 (by simp), T.stepCfg_left, hrst, hd]
              | step q' dir =>
                rw [hd] at h
                cases dir with
                | left =>
                  cases h
                  refine ⟨1, ?_⟩
                  rw [runZone, ite_eq_right_iff.2 (by simp), T.stepCfg_left, hrst, hd]
                  simp [movePos_eq]
                | stay =>
                  obtain ⟨n, hn⟩ := ih q' h
                  refine ⟨n + 1, ?_⟩
                  rw [runZone, ite_eq_right_iff.2 (by simp), T.stepCfg_left, hrst, hd]
                  dsimp only; rw [movePos_stay]; exact hn
                | right =>
                  cases h
                  refine ⟨2, ?_⟩
                  rw [runZone, ite_eq_right_iff.2 (by simp), T.stepCfg_left, hrst, hd]
                  dsimp only
                  rw [movePos_right_of_lt (show (0 : Fin (v.length + 2)).1 + 1 < v.length + 2 by
                    simp)]
                  simp [runZone]
          simpa using hfrom (Fintype.card Q) q horb
        · rintro ⟨n, hn⟩
          suffices hex : ∃ m, iterOrbit (stepLeft (T.lookR.run v.reverse)) m q = some (some r) from
            iterOrbit_card_of_exists _ hex
          simp only [List.nil_append] at hn
          clear hjoin
          induction n generalizing q with
          | zero => simp [runZone] at hn
          | succ n ih =>
            rw [runZone, ite_eq_right_iff.2 (by simp), T.stepCfg_left] at hn
            have hrst : rightStateAt T.lookR v 0 = T.lookR.run v.reverse := by
              simp [rightStateAt_eq_ite]
            rw [hrst] at hn
            cases hd : T.deltaLeft q (T.lookR.run v.reverse) with
            | halt =>
              rw [hd] at hn; cases hn
              exact ⟨1, by rw [iterOrbit]; simp [stepLeft, hd]⟩
            | step q' dir =>
              rw [hd] at hn; dsimp only at hn
              cases dir with
              | left =>
                simp only [movePos_eq] at hn; cases hn
                exact ⟨1, by rw [iterOrbit]; simp [stepLeft, hd]⟩
              | stay =>
                rw [movePos_stay] at hn
                obtain ⟨m, hm⟩ := ih q' hn
                exact ⟨m + 1, by rw [iterOrbit]; simp only [stepLeft, hd]; exact hm⟩
              | right =>
                rw [movePos_right_of_lt (show (0 : Fin (v.length + 2)).1 + 1 < v.length + 2 by
                  simp)] at hn
                cases n with
                | zero => simp [runZone] at hn
                | succ n' =>
                  simp only [runZone, Fin.val_zero, zero_add, gt_iff_lt] at hn
                  cases hn
                  exact ⟨1, by rw [iterOrbit]; simp [stepLeft, hd]⟩
      exact ⟨hleft_iff T.start, hleft_iff⟩
    | append_singleton u c ih =>
      rcases ih with ⟨ihqL, ihrun⟩
      rw [SimpleDFA.run_append_singleton]
      refine ⟨by dsimp only [D]; rw [ihqL, SimpleDFA.run_append_singleton], fun v r => ?_⟩
      let w := (u ++ [c]) ++ v
      have hw_eq : u ++ c :: v = w := by simp [w, List.append_assoc]
      have hrev_cv : T.lookR.run (c :: v).reverse = T.lookR.step (T.lookR.run v.reverse) c := by
        rw [List.reverse_cons, SimpleDFA.run_append_singleton]
      have hlen_uc : (u ++ [c]).length = u.length + 1 := by simp
      have hB : u.length + 1 < w.length + 2 := by simp [w]
      have hrz_eq : ∀ (w₁ w₂ : List Γ) (_ : w₁ = w₂) (n : ℕ) (q : Q) (k : ℕ)
          (hk1 : k < w₁.length + 2) (hk2 : k < w₂.length + 2),
          T.runZone w₁ u.length n (q, ⟨k, hk1⟩) = T.runZone w₂ u.length n (q, ⟨k, hk2⟩) := by
        rintro _ _ rfl _ _ _ _ _; rfl
      have hrz0 : ∀ (w₁ w₂ : List Γ) (_ : w₁ = w₂) (n : ℕ) (q : Q),
          T.runZone w₁ u.length n (q, 0) = T.runZone w₂ u.length n (q, 0) := by
        rintro _ _ rfl _ _; rfl
      have hretB : ∀ q r', (D.run u).retOut (T.lookR.step (T.lookR.run v.reverse) c) q = some r' ↔
          ∃ n, T.runZone w u.length n (q, ⟨u.length, by omega⟩) = some r' := fun q r' => by
        rw [← hrev_cv, (ihrun (c :: v) r').2 q]
        exact exists_congr fun n => by rw [hrz_eq _ _ hw_eq]
      have hstartB : ∀ r',
          (D.run u).startOut (T.lookR.step (T.lookR.run v.reverse) c) = some r' ↔
          ∃ n, T.runZone w u.length n (T.start, 0) = some r' := fun r' => by
        rw [← hrev_cv, (ihrun (c :: v) r').1]
        exact exists_congr fun n => by rw [hrz0 _ _ hw_eq]
      have hstepC : ∀ q : Q, stepSym (D.run u) c (T.lookR.run v.reverse) q =
          match T.stepCfg w (q, ⟨u.length + 1, hB⟩) with
          | none => .inr (some (.inr q))
          | some (q', p', _) =>
            if p'.1 > u.length + 1 then .inr (some (.inl q'))
            else if p'.1 = u.length + 1 then .inl q'
            else match (D.run u).retOut (T.lookR.step (T.lookR.run v.reverse) c) q' with
              | none => .inr none
              | some (.inl q'') => .inl q''
              | some (.inr q_f) => .inr (some (.inr q_f)) := by
        intro q
        let ju : Fin w.length := ⟨u.length, by simp [w]⟩
        have hget : w[ju] = c := by simp [w, ju, List.append_assoc]
        have hqL_at : T.lookL.stateAt w ⟨u.length + 1, hB⟩ = (D.run u).qL := by
          rw [ihqL]; simp [SimpleDFA.stateAt_eq_ite, w, List.append_assoc]
        have hqR_at : rightStateAt T.lookR w ⟨u.length + 1, hB⟩ = T.lookR.run v.reverse := by
          have hle : u.length + 1 ≤ w.length := by simp [w]
          have hdrop : w.drop (u.length + 1) = v := by simp [w, List.append_assoc]
          simp [rightStateAt_eq_ite, hle, hdrop]
        rw [T.stepCfg_sym (i := ju), hget, hqL_at, hqR_at]
        dsimp only [stepSym]
        cases T.deltaSym q c (D.run u).qL (T.lookR.run v.reverse) with
        | halt => rfl
        | step q' dir out =>
          dsimp only
          cases dir with
          | right =>
            rw [movePos_right_of_lt (show (⟨u.length + 1, hB⟩ : Fin (w.length + 2)).1 + 1 <
              w.length + 2 by simp [w])]
            simp [ju]
          | stay =>
            rw [movePos_stay]; simp [ju]
          | left =>
            rw [movePos_left_of_pos (show 0 < (⟨u.length + 1, hB⟩ : Fin (w.length + 2)).1 by simp)]
            simp [ju]
      have hret_uc : ∀ q : Q, ∀ r' : Q ⊕ Q,
          (D.step (D.run u) c).retOut (T.lookR.run v.reverse) q = some r' ↔
          ∃ n, T.runZone w (u.length + 1) n (q, ⟨u.length + 1, hB⟩) = some r' := by
        intro q r'
        have hjoin : (D.step (D.run u) c).retOut (T.lookR.run v.reverse) q = some r' ↔
            iterOrbit (stepSym (D.run u) c (T.lookR.run v.reverse)) (Fintype.card Q) q =
              some (some r') := by
          dsimp only [D]
          cases iterOrbit (stepSym (D.run u) c (T.lookR.run v.reverse)) (Fintype.card Q) q with
          | none => simp
          | some o => cases o <;> simp
        rw [hjoin]
        exact (T.runZone_step_cell w hB _ hretB _ hstepC q r').symm
      refine ⟨?_, fun q => by simpa [hlen_uc] using hret_uc q r⟩
      -- Start outcome for `u ++ [c]`
      dsimp only [D]
      simp only [hlen_uc]
      constructor
      · intro h
        cases hs : (D.run u).startOut (T.lookR.step (T.lookR.run v.reverse) c) with
        | none => rw [hs] at h; cases h
        | some o =>
          rw [hs] at h
          obtain ⟨k₁, hk₁⟩ := (hstartB o).1 hs
          cases o with
          | inr q_f =>
            cases h
            exact ⟨k₁, T.runZone_halt_mono w k₁ T.start 0 (Nat.zero_le _) q_f hk₁⟩
          | inl q' =>
            obtain ⟨k₂, hk₂⟩ := (hret_uc q' r).1 h
            exact ⟨k₁ + k₂, T.runZone_concat_exit w hB k₁ k₂ T.start q' 0 (Nat.zero_le _) r hk₁ hk₂⟩
      · rintro ⟨n, hn⟩
        rcases T.runZone_split_exit w hB n T.start 0 (Nat.zero_le _) r hn with
          ⟨k, _, hzk, q_f, rfl⟩ | ⟨k₁, k₂, q_ex, _, _, hz1, hz2⟩
        · have hs := (hstartB (.inr q_f)).2 ⟨k, hzk⟩
          rw [hs]
        · have hs := (hstartB (.inl q_ex)).2 ⟨k₁, hz1⟩
          rw [hs]
          exact (hret_uc q_ex r).2 ⟨k₂, hz2⟩
  -- Final endmarker `⊣` evaluation on `D.run w`
  let stepRight (s : LookPrefixState Q QL QR) (q : Q) : Q ⊕ Option (Q ⊕ Q) :=
    match T.deltaRight q s.qL with
    | .halt => .inr (some (.inr q))
    | .step _ .right => .inr (some (.inr q))
    | .step q' .stay => .inl q'
    | .step q' .left =>
      match s.retOut T.lookR.start q' with
      | none => .inr none
      | some (.inl q'') => .inl q''
      | some (.inr q_f) => .inr (some (.inr q_f))
  let finalSt (s : LookPrefixState Q QL QR) : Option Q :=
    match s.startOut T.lookR.start with
    | none => none
    | some (.inr q_f) => some q_f
    | some (.inl q') =>
      match (iterOrbit (stepRight s) (Fintype.card Q) q').join with
      | some (.inr q_f) => some q_f
      | _ => none
  -- Lift `LookPrefixState Q QL QR` to `Fin N : Type` so `S : Type` is universe-0
  obtain ⟨N, ⟨eS⟩⟩ := Finite.exists_equiv_fin (LookPrefixState Q QL QR)
  let D' : SimpleDFA (Fin N) Γ :=
    { start := eS D.start
      step := fun s c => eS (D.step (eS.symm s) c) }
  have hD'_run : ∀ w, D'.run w = eS (D.run w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      simp only [SimpleDFA.run_append_singleton, ih, D', Equiv.symm_apply_apply]
  refine ⟨Fin N, inferInstance, D', fun s => finalSt (eS.symm s), fun w q_f => ?_⟩
  dsimp only
  rw [hD'_run, Equiv.symm_apply_apply]
  -- On `w`, zone `w.length + 1` covers all of `Fin (w.length + 2)`, so `runZone = runState`
  have hzone_full : ∀ (n : ℕ) (c : Q × Fin (w.length + 2)) (q : Q),
      T.runZone w (w.length + 1) n c = some (.inr q) ↔ T.runState w n c = some q := by
    intro n
    induction n with
    | zero => intro _ _; simp [runZone, runState]
    | succ n ih =>
      intro ⟨q0, p0⟩ q
      have hle : ¬(p0.1 > w.length + 1) := by have := p0.2; omega
      rw [runZone, ite_eq_right_iff.2 (fun h => absurd h hle), runState]
      cases T.stepCfg w (q0, p0) with
      | none => simp
      | some r => rcases r with ⟨q', p', _⟩; exact ih (q', p') q
  have hzone_no_exit : ∀ (n : ℕ) (c : Q × Fin (w.length + 2)) (q : Q),
      T.runZone w (w.length + 1) n c ≠ some (.inl q) := by
    intro n
    induction n with
    | zero => intro _ _ h; simp [runZone] at h
    | succ n ih =>
      intro ⟨q0, p0⟩ q h
      have hle : ¬(p0.1 > w.length + 1) := by have := p0.2; omega
      rw [runZone, ite_eq_right_iff.2 (fun h => absurd h hle)] at h
      cases hs : T.stepCfg w (q0, p0) with
      | none => rw [hs] at h; cases h
      | some r => rcases r with ⟨q', p', _⟩; rw [hs] at h; exact ih (q', p') q h
  obtain ⟨hqL_w, hrun_w⟩ := hinv w
  have hB : w.length + 1 < w.length + 2 := Nat.lt_succ_self _
  have hrz_nil : ∀ (w₁ w₂ : List Γ) (_ : w₁ = w₂) (n : ℕ) (q : Q) (k : ℕ)
      (hk1 : k < w₁.length + 2) (hk2 : k < w₂.length + 2),
      T.runZone w₁ w.length n (q, ⟨k, hk1⟩) = T.runZone w₂ w.length n (q, ⟨k, hk2⟩) := by
    rintro _ _ rfl _ _ _ _ _; rfl
  have hrz_nil0 : ∀ (w₁ w₂ : List Γ) (_ : w₁ = w₂) (n : ℕ) (q : Q),
      T.runZone w₁ w.length n (q, 0) = T.runZone w₂ w.length n (q, 0) := by
    rintro _ _ rfl _ _; rfl
  have hretW : ∀ q r', (D.run w).retOut T.lookR.start q = some r' ↔
      ∃ n, T.runZone w w.length n (q, ⟨w.length, by omega⟩) = some r' := fun q r' => by
    have h1 := (hrun_w [] r').2 q
    rw [List.reverse_nil, SimpleDFA.run_nil] at h1
    rw [h1]
    exact exists_congr fun n => by rw [hrz_nil _ _ (List.append_nil w)]
  have hstartW : ∀ r', (D.run w).startOut T.lookR.start = some r' ↔
      ∃ n, T.runZone w w.length n (T.start, 0) = some r' := fun r' => by
    have h1 := (hrun_w [] r').1
    rw [List.reverse_nil, SimpleDFA.run_nil] at h1
    rw [h1]
    exact exists_congr fun n => by rw [hrz_nil0 _ _ (List.append_nil w)]
  have hstepR : ∀ q : Q, stepRight (D.run w) q =
      match T.stepCfg w (q, ⟨w.length + 1, hB⟩) with
      | none => .inr (some (.inr q))
      | some (q', p', _) =>
        if p'.1 > w.length + 1 then .inr (some (.inl q'))
        else if p'.1 = w.length + 1 then .inl q'
        else match (D.run w).retOut T.lookR.start q' with
          | none => .inr none
          | some (.inl q'') => .inl q''
          | some (.inr q_f) => .inr (some (.inr q_f)) := by
    intro q
    have hlast : (⟨w.length + 1, hB⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := Fin.ext rfl
    have hqL_last : T.lookL.stateAt w (Fin.last (w.length + 1)) = (D.run w).qL := by
      rw [hqL_w]; simp [SimpleDFA.stateAt_eq_ite]
    rw [hlast, T.stepCfg_right, hqL_last]
    dsimp only [stepRight]
    cases T.deltaRight q (D.run w).qL with
    | halt => rfl
    | step q' dir =>
      dsimp only
      cases dir with
      | right => rw [movePos_right_last]; rfl
      | stay => rw [movePos_stay]; simp
      | left =>
        rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
        simp
  have hright_iff : ∀ q : Q,
      (iterOrbit (stepRight (D.run w)) (Fintype.card Q) q).join = some (.inr q_f) ↔
      ∃ n, T.runZone w (w.length + 1) n (q, ⟨w.length + 1, hB⟩) = some (.inr q_f) := by
    intro q
    have hjoin : (iterOrbit (stepRight (D.run w)) (Fintype.card Q) q).join = some (.inr q_f) ↔
        iterOrbit (stepRight (D.run w)) (Fintype.card Q) q = some (some (.inr q_f)) := by
      cases iterOrbit (stepRight (D.run w)) (Fintype.card Q) q with
      | none => simp
      | some o => cases o <;> simp
    rw [hjoin]
    exact (T.runZone_step_cell w hB _ hretW _ hstepR q (.inr q_f)).symm
  dsimp only [HaltsIn, finalSt]
  have hiff_zone : (∃ n, T.runState w n (T.start, 0) = some q_f) ↔
      ∃ n, T.runZone w (w.length + 1) n (T.start, 0) = some (.inr q_f) :=
    exists_congr fun n => (hzone_full n (T.start, 0) q_f).symm
  rw [hiff_zone]
  constructor
  · rintro ⟨n, hn⟩
    rcases T.runZone_split_exit w hB n T.start 0 (Nat.zero_le _) (.inr q_f) hn with
      ⟨k, _, hzk, q_f', heq⟩ | ⟨k₁, k₂, q_ex, _, _, hz1, hz2⟩
    · cases heq
      rw [(hstartW (.inr q_f)).2 ⟨k, hzk⟩]
    · rw [(hstartW (.inl q_ex)).2 ⟨k₁, hz1⟩]; dsimp only
      rw [(hright_iff q_ex).2 ⟨k₂, hz2⟩]
  · intro h
    cases hs : (D.run w).startOut T.lookR.start with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h
      obtain ⟨k₁, hk₁⟩ := (hstartW o).1 hs
      cases o with
      | inr q_f' =>
        cases h
        exact ⟨k₁, T.runZone_halt_mono w k₁ T.start 0 (Nat.zero_le _) q_f hk₁⟩
      | inl q' =>
        dsimp only at h
        cases horb : (iterOrbit (stepRight (D.run w)) (Fintype.card Q) q').join with
        | none => rw [horb] at h; cases h
        | some o2 =>
          rw [horb] at h
          cases o2 with
          | inl _ => cases h
          | inr q_f' =>
            cases h
            obtain ⟨k₂, hk₂⟩ := (hright_iff q').1 horb
            exact ⟨k₁ + k₂,
              T.runZone_concat_exit w hB k₁ k₂ T.start q' 0 (Nat.zero_le _) (.inr q_f) hk₁ hk₂⟩

/-- For any (possibly partial) `Lookahead2DFT` and any `q_f`, the set of words on which it halts
in final state `q_f` is regular. -/
theorem isRegular_haltsIn [Finite Q] [Finite QL] [Finite QR]
    (T : Lookahead2DFT Q QL QR Γ Δ) (q_f : Q) :
    (show Language Γ from { w | T.HaltsIn w q_f }).IsRegular := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  have := Fintype.ofFinite QR
  obtain ⟨S, _, D, finalSt, hspec⟩ := T.prefix_crossing_dfa
  rw [isRegular_iff_simpleDFA]
  refine ⟨S, inferInstance, D, fun s => decide (finalSt s = some q_f), fun w => ?_⟩
  change T.HaltsIn w q_f ↔ decide (finalSt (D.run w) = some q_f) = true
  rw [decide_eq_true_eq, hspec w q_f]

/-- For any (possibly partial) `Lookahead2DFT`, its halting domain `{ w | T.HaltsOn w }` is
regular. -/
theorem isRegular_haltsOn [Finite Q] [Finite QL] [Finite QR]
    (T : Lookahead2DFT Q QL QR Γ Δ) :
    (show Language Γ from { w | T.HaltsOn w }).IsRegular := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  have := Fintype.ofFinite QR
  obtain ⟨S, _, D, finalSt, hspec⟩ := T.prefix_crossing_dfa
  rw [isRegular_iff_simpleDFA]
  refine ⟨S, inferInstance, D, fun s => (finalSt s).isSome, fun w => ?_⟩
  change T.HaltsOn w ↔ (finalSt (D.run w)).isSome = true
  rw [T.haltsOn_iff_exists_haltsIn, Option.isSome_iff_exists]
  exact exists_congr fun q_f => hspec w q_f

/-- Any (possibly partial) `Lookahead2DFT` can be simulated on its halting domain by a *total*
plain `TwoWayDFT` with identical origin-tracked outputs. -/
theorem exists_twoWayDFT_partial [Finite Q] [Finite QL] [Finite QR]
    (T : Lookahead2DFT Q QL QR Γ Δ) :
    ∃ (Q' : Type) (_ : Fintype Q') (U : TwoWayDFT Q' Γ Δ),
      U.IsTotal ∧ ∀ w k res, T.runAux w k (T.start, 0) = some res → U.evalOrigin w = res := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite QL
  have := Fintype.ofFinite QR
  have hrev_reg : (show Language Γ from
      List.reverse ⁻¹' (show Set (List Γ) from { w | T.HaltsOn w })).IsRegular :=
    IsRegularFun.preimage_isRegular IsRegularFun.reverse T.isRegular_haltsOn
  obtain ⟨QH, _, DH, accH, hDH⟩ := isRegular_iff_simpleDFA.1 hrev_reg
  have hacc_w : ∀ w : List Γ, accH (DH.run w.reverse) = true ↔ T.HaltsOn w := fun w => by
    have h := (hDH w.reverse).symm
    change accH (DH.run w.reverse) = true ↔ T.HaltsOn w.reverse.reverse at h
    rwa [List.reverse_reverse] at h
  -- Gate `T` at the initial step `(none, 0)` on `⊢`: if `¬T.HaltsOn w`, immediately halt
  let M : Lookahead2DFT (Option Q) QL (QR × QH) Γ Δ :=
    { lookL := T.lookL
      lookR := T.lookR.prod DH
      start := none
      deltaLeft := fun s qR =>
        match s with
        | none => if accH qR.2 then .step (some T.start) .stay else .halt
        | some q =>
          match T.deltaLeft q qR.1 with
          | .halt => .halt
          | .step q' m => .step (some q') m
      deltaSym := fun s a qL qR =>
        match s with
        | none => .halt
        | some q =>
          match T.deltaSym q a qL qR.1 with
          | .halt => .halt
          | .step q' m out => .step (some q') m out
      deltaRight := fun s qL =>
        match s with
        | none => .halt
        | some q =>
          match T.deltaRight q qL with
          | .halt => .halt
          | .step q' m => .step (some q') m }
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T.runAux w k (q, p) = some res → M.runAux w k (some q, p) = some res := by
    intro w k
    induction k with
    | zero => intro _ _ _ h; simp [runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [runAux_succ] at h ⊢
      have hst : M.stepCfg w (some q, p) =
          (T.stepCfg w (q, p)).map fun r => (some r.1, r.2.1, r.2.2) := by
        have hr_fst : ∀ p : Fin (w.length + 2),
            (rightStateAt (T.lookR.prod DH) w p).1 = rightStateAt T.lookR w p := fun p => by
          simp only [rightStateAt_eq_ite]
          split_ifs
          · exact (T.lookR.prodFst DH).map_run w.reverse
          · exact (T.lookR.prodFst DH).map_run (w.drop p.1).reverse
          · rfl
        simp only [Lookahead2DFT.stepCfg_eq]
        split_ifs with h0 h1
        · dsimp only [M]; rw [hr_fst]; cases T.deltaLeft q _ <;> simp [Function.comp_def]
        · dsimp only [M]; rw [hr_fst]; cases T.deltaSym q _ _ _ <;> simp [Function.comp_def]
        · dsimp only [M]; cases T.deltaRight q _ <;> simp [Function.comp_def]
      rw [hst]
      cases hs : T.stepCfg w (q, p) with
      | none => rw [hs] at h; exact h
      | some r =>
        rcases r with ⟨q', p', out⟩
        rw [hs] at h; simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
        rcases h with ⟨res', hres', rfl⟩
        exact ⟨res', ih q' p' res' hres', rfl⟩
  have hMtot : M.IsTotal := by
    intro w
    have hr2 : (rightStateAt (T.lookR.prod DH) w 0).2 = DH.run w.reverse := by
      simp only [rightStateAt_eq_ite, Fin.val_zero, ↓reduceIte]
      exact (T.lookR.prodSnd DH).map_run w.reverse
    by_cases hw : T.HaltsOn w
    · rcases hw with ⟨k, hk⟩
      rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
      refine ⟨k + 1, ?_⟩
      rw [runAux_succ, M.stepCfg_left]; dsimp only [M]
      simp only [hr2, (hacc_w w).2 ⟨k, hk⟩, ↓reduceIte, movePos_stay, Option.map_some,
        List.nil_append]
      rw [hsim w k T.start 0 res hres]; rfl
    · refine ⟨1, ?_⟩
      rw [runAux_succ, M.stepCfg_left]; dsimp only [M]
      have hfalse : accH (DH.run w.reverse) = false :=
        Bool.eq_false_iff.2 fun ht => hw ((hacc_w w).1 ht)
      rw [hr2, hfalse]; rfl
  obtain ⟨Q', _, U, hUtot, hUeq⟩ := M.exists_twoWayDFT hMtot
  refine ⟨Q', inferInstance, U, hUtot, fun w k res hres => ?_⟩
  have hr2 : (rightStateAt (T.lookR.prod DH) w 0).2 = DH.run w.reverse := by
    simp only [rightStateAt_eq_ite, Fin.val_zero, ↓reduceIte]
    exact (T.lookR.prodSnd DH).map_run w.reverse
  have hMres : M.runAux w (k + 1) (M.start, 0) = some res := by
    rw [runAux_succ, show M.start = none from rfl, M.stepCfg_left]; dsimp only [M]
    simp only [hr2, (hacc_w w).2 ⟨k, by rw [hres]; rfl⟩, ↓reduceIte, movePos_stay,
      Option.map_some, List.nil_append, Option.map_id']
    exact hsim w k T.start 0 res hres
  exact hUeq w (k + 1) res hMres

end Lookahead2DFT

end Papers.arxiv_2301_09234
