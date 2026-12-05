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

public import Papers.arxiv_2309_02753.Closure
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Linear Sweep Bound and Quadratic Step Bound for `Fr1TASS`

This module formalizes the pure combinatorial resource bounds of Section 3 (`main.tex:362-384`):
every freezing 1-tag system with states can be decided on an input word `w` of length `n` in at
most `(n * |Γ'| + 1) * (|Q'| + 1)` complete sweeps (`O(n)` sweeps, `O(n²)` tag steps) on a tape
of constant length `n`. These bounds power the `DTIME(n²)` and `DSPACE(n)` simulation in
`Complexity.lean`.

## Main definitions

* `sweepStep`: single left-to-right sweep of a total non-erasing `Fr1TASS`.
* `sweepPair`: single-sweep endomorphism on `(state, tape)` configurations.

## Main results

* `fr1tass_sweep_bound`: explicit `O(n)` sweep bound for deciding membership via `sweepPair`.
* `fr1tass_step_bound`: explicit `O(n²)` step bound on `A.toTotalNonErasing.toStickyAccept`.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-- Single left-to-right sweep of a total non-erasing freezing 1-tag system `B` across a tape `u`.
Returns `(q', u')` where `q'` is the state after `u.length` steps and `u'` is the rewritten tape
of the same length. -/
def sweepStep {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (q : Q) : List Γ → Q × List Γ
  | [] => (q, [])
  | x :: xs =>
    match B.delta q x with
    | some (q', some y) =>
      let res := sweepStep B q' xs
      (res.1, y :: res.2)
    | _ => (q, x :: xs)

/-- One sweep as an endomorphism on `(state, tape)` pairs. -/
def sweepPair {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (p : Q × List Γ) : Q × List Γ :=
  sweepStep B p.1 p.2

theorem sweepStep_nil {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (q : Q) :
    sweepStep B q [] = (q, []) := by rfl

theorem sweepStep_cons_write {α Γ Q : Type*} {B : Fr1TASS α Γ Q} {q q' : Q} {x y : Γ}
    {xs : List Γ} (h : B.delta q x = some (q', some y)) :
    sweepStep B q (x :: xs) = ((sweepStep B q' xs).1, y :: (sweepStep B q' xs).2) := by
  simp [sweepStep, h]

theorem sweepPair_eq {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (p : Q × List Γ) :
    sweepPair B p = sweepStep B p.1 p.2 := by rfl

theorem sweepStep_length {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (q : Q) (u : List Γ) :
    (sweepStep B q u).2.length = u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [sweepStep]
    cases h : B.delta q x with
    | none => rfl
    | some val =>
      rcases val with ⟨q', opt⟩
      cases opt with
      | none => rfl
      | some y =>
        simp only [List.length_cons, ih q']

theorem sweepPair_length {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (p : Q × List Γ) :
    (sweepPair B p).2.length = p.2.length :=
  sweepStep_length B p.1 p.2

theorem sweepPair_iterate_length {α Γ Q : Type*} (B : Fr1TASS α Γ Q) (k : ℕ) (p : Q × List Γ) :
    ((sweepPair B)^[k] p).2.length = p.2.length := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, sweepPair_length]

private theorem sweepStep_run_aux {α Γ Q : Type*} {B : Fr1TASS α Γ Q}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing) :
    ∀ (u suf : List Γ) (q : Q),
      B.run u.length ⟨q, u ++ suf⟩ = some ⟨(sweepStep B q u).1, suf ++ (sweepStep B q u).2⟩ := by
  intro u
  induction u with
  | nil =>
    intro suf q
    simp [sweepStep, Fr1TASS.run_zero]
  | cons x xs ih =>
    intro suf q
    have hsome := htot q x
    cases hd : B.delta q x with
    | none => simp [hd] at hsome
    | some val =>
      rcases val with ⟨q', opt⟩
      cases opt with
      | none =>
        exact absurd hd (Fr1TASS.nonErasing_iff.mp hne q x q')
      | some y =>
        have hstep : B.step? ⟨q, x :: (xs ++ suf)⟩ = some ⟨q', (xs ++ suf) ++ [y]⟩ :=
          Fr1TASS.step?_cons_write hd
        have hrun1 : B.run (xs.length + 1) ⟨q, x :: (xs ++ suf)⟩ =
            B.run xs.length ⟨q', xs ++ (suf ++ [y])⟩ := by
          rw [Fr1TASS.run_succ, hstep, Option.bind_some, List.append_assoc]
        simpa [sweepStep, hd, List.cons_append, List.append_assoc] using
          hrun1.trans (ih (suf ++ [y]) q')

theorem sweepStep_run {α Γ Q : Type*} {B : Fr1TASS α Γ Q}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing) (q : Q) (u : List Γ) :
    B.run u.length ⟨q, u⟩ = some ⟨(sweepStep B q u).1, (sweepStep B q u).2⟩ := by
  simpa using sweepStep_run_aux htot hne u [] q

theorem sweepPair_iterate_run {α Γ Q : Type*} {B : Fr1TASS α Γ Q}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing)
    (k : ℕ) (p : Q × List Γ) :
    B.run (k * p.2.length) ⟨p.1, p.2⟩ =
      some ⟨((sweepPair B)^[k] p).1, ((sweepPair B)^[k] p).2⟩ := by
  induction k generalizing p with
  | zero => simp [Fr1TASS.run_zero]
  | succ k ih =>
    have hmul : (k + 1) * p.2.length = p.2.length + k * p.2.length := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, Fr1TASS.run_add, sweepStep_run htot hne, Option.bind_some,
      Function.iterate_succ_apply]
    have hlen : (sweepPair B p).2.length = p.2.length := sweepPair_length B p
    rw [← hlen]
    exact ih (sweepPair B p)

private theorem tapePotential_sweepStep_le {α Γ Q : Type*} [Fintype Γ]
    {B : Fr1TASS α Γ Q} (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing)
    (q : Q) (u : List Γ) :
    tapePotential B.ord (sweepStep B q u).2 ≤ tapePotential B.ord u := by
  induction u generalizing q with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hsome := htot q x
    cases hd : B.delta q x with
    | none => simp [hd] at hsome
    | some val =>
      rcases val with ⟨q', opt⟩
      cases opt with
      | none => exact absurd hd (Fr1TASS.nonErasing_iff.mp hne q x q')
      | some y =>
        have hyx : B.ord.le y x := B.freezing q x q' y hd
        have h1 : ordRank B.ord y ≤ ordRank B.ord x := ordRank_le_of_le B.ord hyx
        have h2 := ih q'
        simp only [sweepStep, hd, tapePotential_cons]
        omega

private theorem tapePotential_sweepStep_lt_of_ne {α Γ Q : Type*} [Fintype Γ]
    {B : Fr1TASS α Γ Q} (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing)
    (q : Q) (u : List Γ) (hdiff : (sweepStep B q u).2 ≠ u) :
    tapePotential B.ord (sweepStep B q u).2 < tapePotential B.ord u := by
  induction u generalizing q with
  | nil => exact absurd rfl hdiff
  | cons x xs ih =>
    have hsome := htot q x
    cases hd : B.delta q x with
    | none => simp [hd] at hsome
    | some val =>
      rcases val with ⟨q', opt⟩
      cases opt with
      | none => exact absurd hd (Fr1TASS.nonErasing_iff.mp hne q x q')
      | some y =>
        simp only [sweepStep, hd] at hdiff ⊢
        rw [tapePotential_cons, tapePotential_cons]
        have hyx : B.ord.le y x := B.freezing q x q' y hd
        by_cases hxy : y = x
        · subst hxy
          have hxs : (sweepStep B q' xs).2 ≠ xs := fun h => hdiff (by rw [h])
          have hlt := ih q' hxs
          omega
        · have hlt : B.ord.lt y x := (B.ord.lt_iff_le_not_ge y x).mpr
            ⟨hyx, fun hge => hxy (B.ord.le_antisymm _ _ hyx hge)⟩
          have h1 : ordRank B.ord y < ordRank B.ord x := ordRank_lt_of_lt B.ord hlt
          have h2 : tapePotential B.ord (sweepStep B q' xs).2 ≤ tapePotential B.ord xs :=
            tapePotential_sweepStep_le htot hne q' xs
          omega

/-- **Linear Sweep Bound (`main.tex:362-384`)**: On any nonempty input `u`, a total non-erasing
sticky-accepting `Fr1TASS` reaches an accepting state iff it is in an accepting state after
`(u.length * |Γ| + 1) * (|Q| + 1)` complete sweeps. -/
theorem fr1tass_sweep_bound {α Γ Q : Type*} [Fintype Γ] [Fintype Q]
    {B : Fr1TASS α Γ Q}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing)
    (hsticky : ∀ q ∈ B.accept, ∀ x, B.delta q x = some (q, some x))
    (q₀ : Q) {u : List Γ} (hu : u ≠ []) :
    (∃ N c, B.run N ⟨q₀, u⟩ = some c ∧ c.state ∈ B.accept) ↔
      ((sweepPair B)^[(u.length * Fintype.card Γ + 1) * (Fintype.card Q + 1)] (q₀, u)).1 ∈
        B.accept := by
  let S := (u.length * Fintype.card Γ + 1) * (Fintype.card Q + 1)
  have hsticky_step : ∀ {k q v c}, q ∈ B.accept → B.run k ⟨q, v⟩ = some c → c.state ∈ B.accept := by
    intro k
    induction k with
    | zero =>
      intro q v c hq hrun
      simp only [Fr1TASS.run_zero, Option.some.injEq] at hrun
      rw [← hrun]; exact hq
    | succ k ih =>
      intro q v c hq hrun
      rw [Fr1TASS.run_succ] at hrun
      cases v with
      | nil => simp [Fr1TASS.step?_nil] at hrun
      | cons x xs =>
        rw [Fr1TASS.step?_cons_write (hsticky q hq x), Option.bind_some] at hrun
        exact ih hq hrun
  have hsticky_sweep : ∀ {a b}, a ≤ b →
      ((sweepPair B)^[a] (q₀, u)).1 ∈ B.accept →
      ((sweepPair B)^[b] (q₀, u)).1 ∈ B.accept := by
    intro a b hab ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hrun_a := sweepPair_iterate_run htot hne a (q₀, u)
    have hrun_b := sweepPair_iterate_run htot hne (a + d) (q₀, u)
    rw [Nat.add_mul, Fr1TASS.run_add, hrun_a, Option.bind_some] at hrun_b
    exact hsticky_step ha hrun_b
  constructor
  · rintro ⟨N, c, hrunN, hc_acc⟩
    have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have hN_le : N ≤ N * u.length := Nat.le_mul_of_pos_right N hulen
    have hqN_acc : ((sweepPair B)^[N] (q₀, u)).1 ∈ B.accept := by
      have hrunM := sweepPair_iterate_run htot hne N (q₀, u)
      have hsplit : N * u.length = N + (N * u.length - N) := by omega
      rw [hsplit, Fr1TASS.run_add, hrunN, Option.bind_some] at hrunM
      exact hsticky_step hc_acc hrunM
    by_cases hNS : N ≤ S
    · exact hsticky_sweep hNS hqN_acc
    · let P_tape (k : ℕ) : ℕ := tapePotential B.ord ((sweepPair B)^[k] (q₀, u)).2
      have hP_anti : ∀ k, P_tape (k + 1) ≤ P_tape k := fun k => by
        simp only [P_tape, Function.iterate_succ_apply']
        exact tapePotential_sweepStep_le htot hne _ _
      have hP_le : ∀ {a b}, a ≤ b → P_tape b ≤ P_tape a := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have h1 : a + (d + 1) = (a + d) + 1 := (Nat.add_assoc a d 1).symm
          rw [h1]
          exact le_trans (hP_anti (a + d)) ih
      let B_num := u.length * Fintype.card Γ + 1
      let B_len := Fintype.card Q + 1
      have hex_const : ∃ blk < B_num,
          P_tape (blk * B_len) = P_tape (blk * B_len + Fintype.card Q) := by
        by_contra hno
        push Not at hno
        have hdrop : ∀ m ≤ B_num, P_tape (m * B_len) + m ≤ P_tape 0 := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            have hih := ih (by omega)
            have hlt : P_tape (m * B_len + Fintype.card Q) < P_tape (m * B_len) :=
              lt_of_le_of_ne (hP_le (Nat.le_add_right _ _)) (hno m (by omega)).symm
            have hnext : P_tape ((m + 1) * B_len) ≤ P_tape (m * B_len + Fintype.card Q) := by
              apply hP_le
              simp only [B_len, Nat.succ_mul]
              omega
            omega
        have h0 := hdrop B_num le_rfl
        have hmax : P_tape 0 ≤ u.length * Fintype.card Γ := by
          simpa [P_tape] using tapePotential_le_mul B.ord u
        omega
      obtain ⟨blk, hblk, hP_eq⟩ := hex_const
      let base := blk * B_len
      have hsame_tape : ∀ i : Fin B_len,
          ((sweepPair B)^[base + i.val] (q₀, u)).2 = ((sweepPair B)^[base] (q₀, u)).2 := by
        intro i
        obtain ⟨iv, hiv⟩ := i
        induction iv with
        | zero => simp
        | succ iv ih =>
          have hprev := ih (by omega)
          have hstep_eq : ((sweepPair B)^[base + (iv + 1)] (q₀, u)).2 =
              ((sweepPair B)^[base + iv] (q₀, u)).2 := by
            by_contra hne_t
            have hassoc : base + (iv + 1) = (base + iv) + 1 := (Nat.add_assoc base iv 1).symm
            rw [hassoc, Function.iterate_succ_apply'] at hne_t
            have hlt : P_tape ((base + iv) + 1) < P_tape (base + iv) := by
              simp only [P_tape, Function.iterate_succ_apply']
              exact tapePotential_sweepStep_lt_of_ne htot hne _ _ hne_t
            have h1 : P_tape (base + iv) ≤ P_tape base := hP_le (Nat.le_add_right _ _)
            have h2 : P_tape (base + Fintype.card Q) ≤ P_tape ((base + iv) + 1) :=
              hP_le (by simp only [B_len] at hiv; omega)
            have hpeq' : P_tape base = P_tape (base + Fintype.card Q) := hP_eq
            omega
          exact hstep_eq.trans hprev
      let f : Fin B_len → Q := fun i => ((sweepPair B)^[base + i.val] (q₀, u)).1
      have hcard : Fintype.card Q < Fintype.card (Fin B_len) := by simp [B_len]
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm hfeq.symm (by omega)
      have hpair_eq : (sweepPair B)^[base + i.val] (q₀, u) =
          (sweepPair B)^[base + j.val] (q₀, u) := by
        apply Prod.ext
        · exact hfeq
        · exact (hsame_tape i).trans (hsame_tape j).symm
      let k₁ := base + i.val
      let p := j.val - i.val
      have hp_pos : 0 < p := by omega
      have hperiod : ∀ m, (sweepPair B)^[k₁ + m] (q₀, u) =
          (sweepPair B)^[k₁ + m % p] (q₀, u) := by
        intro m
        have hstep_p : ∀ r, (sweepPair B)^[k₁ + (r + p)] (q₀, u) =
            (sweepPair B)^[k₁ + r] (q₀, u) := by
          intro r
          have h1 : k₁ + (r + p) = r + (base + j.val) := by omega
          have h2 : k₁ + r = r + (base + i.val) := by omega
          rw [h1, h2, Function.iterate_add_apply (f := sweepPair B) r (base + j.val),
            Function.iterate_add_apply (f := sweepPair B) r (base + i.val), ← hpair_eq]
        have hdiv : ∀ q r, (sweepPair B)^[k₁ + (r + q * p)] (q₀, u) =
            (sweepPair B)^[k₁ + r] (q₀, u) := by
          intro q
          induction q with
          | zero => intro r; simp
          | succ q ih =>
            intro r
            have hrew : k₁ + (r + (q + 1) * p) = k₁ + ((r + q * p) + p) := by
              rw [Nat.succ_mul]; omega
            rw [hrew, hstep_p, ih]
        have hmod : m = m % p + (m / p) * p := by
          have := (Nat.div_add_mod m p).symm
          rw [Nat.mul_comm, Nat.add_comm] at this
          exact this
        conv_lhs => rw [hmod]
        exact hdiv (m / p) (m % p)
      have hk1_le_S : base + j.val ≤ S := by
        have hblk1 : blk + 1 ≤ B_num := by omega
        have hmul := Nat.mul_le_mul_right B_len hblk1
        have hbj : base + j.val < (blk + 1) * B_len := by
          simp only [base, Nat.succ_mul]
          omega
        exact le_trans (Nat.le_of_lt hbj) hmul
      have hNm : N = k₁ + (N - k₁) := by omega
      have hacc_r : ((sweepPair B)^[k₁ + (N - k₁) % p] (q₀, u)).1 ∈ B.accept := by
        rw [← hperiod (N - k₁), ← hNm]
        exact hqN_acc
      have hr_le_S : k₁ + (N - k₁) % p ≤ S := by
        have hlt_p : (N - k₁) % p < p := Nat.mod_lt _ hp_pos
        omega
      exact hsticky_sweep hr_le_S hacc_r
  · intro hacc
    exact ⟨S * u.length, ⟨((sweepPair B)^[S] (q₀, u)).1, ((sweepPair B)^[S] (q₀, u)).2⟩,
      sweepPair_iterate_run htot hne S (q₀, u), hacc⟩

/-- **Quadratic Step Bound (`main.tex:362-384`)**: For every finite `Fr1TASS A`, membership of a
nonempty word `w` in `A.langAS` is witnessed within
`(w.length * (|Γ| + 1) + 1) * (|Q| + 2) * w.length` steps of
`B := A.toTotalNonErasing.toStickyAccept` (`O(|w|²)` steps). -/
theorem fr1tass_step_bound {α Γ Q : Type*} [Fintype Γ] [Fintype Q]
    (A : Fr1TASS α Γ Q) (w : List α) (hw : w ≠ []) :
    let B := A.toTotalNonErasing.toStickyAccept
    w ∈ A.langAS ↔
      ∃ t ≤ (w.length * (Fintype.card Γ + 1) + 1) * (Fintype.card Q + 2) * w.length,
        ∃ c, B.run t (B.initial w) = some c ∧ c.state ∈ B.accept := by
  intro B
  let : Fintype (WithBot Γ) := inferInstanceAs (Fintype (Option Γ))
  have hcardΓ : Fintype.card (WithBot Γ) = Fintype.card Γ + 1 := Fintype.card_option
  have hcardQ : Fintype.card (Option Q) = Fintype.card Q + 1 := Fintype.card_option
  have hlang : B.langAS = A.langAS :=
    (A.toTotalNonErasing.toStickyAccept_langAS).trans A.toTotalNonErasing_langAS
  have htot : ∀ q x, (B.delta q x).isSome := fun q x => by
    by_cases hq : q ∈ A.toTotalNonErasing.accept
    · simp [B, Fr1TASS.toStickyAccept_delta_of_mem hq]
    · simp only [B]
      rw [Fr1TASS.toStickyAccept_delta_of_not_mem hq]
      obtain ⟨s', y, h⟩ := A.toTotalNonErasing_total q x
      simp [h]
  have hne : B.NonErasing :=
    A.toTotalNonErasing.toStickyAccept_nonErasing A.toTotalNonErasing_nonErasing
  have hsticky : ∀ q ∈ B.accept, ∀ x, B.delta q x = some (q, some x) := fun q hq x => by
    rw [Fr1TASS.toStickyAccept_accept] at hq
    exact Fr1TASS.toStickyAccept_delta_of_mem hq x
  rw [← hlang, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  simp only [hw, false_and, false_or]
  constructor
  · rintro ⟨q, hq_acc, u, hsteps⟩
    obtain ⟨N, hrunN⟩ := Fr1TASS.exists_run_of_steps hsteps
    have hmap_ne : w.map B.embed ≠ [] := by simpa using hw
    have hsw := (fr1tass_sweep_bound htot hne hsticky B.start hmap_ne).mp
      ⟨N, ⟨q, u⟩, hrunN, hq_acc⟩
    rw [hcardΓ, hcardQ] at hsw
    let kS := (w.length * (Fintype.card Γ + 1) + 1) * (Fintype.card Q + 2)
    let pS := (sweepPair B)^[kS] (B.start, w.map B.embed)
    refine ⟨kS * w.length, le_rfl, ⟨pS.1, pS.2⟩, ?_, ?_⟩
    · simpa [Fr1TASS.initial_eq, List.length_map, pS] using
        sweepPair_iterate_run htot hne kS (B.start, w.map B.embed)
    · simpa [List.length_map, kS, pS] using hsw
  · rintro ⟨t, _, c, hrun, hc⟩
    exact ⟨c.state, hc, c.tape, Fr1TASS.steps_of_run hrun⟩

end Papers.arxiv_2309_02753
