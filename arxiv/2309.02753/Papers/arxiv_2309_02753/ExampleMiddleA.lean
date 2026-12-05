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

public import Papers.arxiv_2309_02753.Examples
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Example 3: Center-Marking Preprocess and Acceptance of `L_a`

This module formalizes Example 3 (`main.tex:331-358`) and its application to
`L_a = {u a v | |u| = |v|}` (`main.tex:401-405`) in Fazekas and Seki (`arXiv:2309.02753`).

## Main definitions

* `langMiddleA`: The non-DCFL language `L_a = {u a v | |u| = |v|}` over `{a, b}`.
* `MidTag`, `MidSym`, `MidState`, `middleAFr1TASS`: The freezing 1-tag system implementing the
  center-marking preprocess of Steps 1–6 (`main.tex:340-357`) and accepting `L_a`.

## Main results

* `middleAFr1TASS_langAS`, `example3_middleA_isFr1TASSLang`: Exact language equality
  `L(middleAFr1TASS)_{AS} = L_a`, showing `L_a` is accepted by a finite Fr1TASS.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-- The language `L_a = {u a v | |u| = |v|}` over `{a, b}` (`main.tex:405, 424`). -/
@[expose] def langMiddleA : Language AB :=
  { w | ∃ u v : List AB, w = u ++ [.a] ++ v ∧ u.length = v.length }

theorem mem_langMiddleA_iff (w : List AB) :
    w ∈ langMiddleA ↔ ∃ u v : List AB, w = u ++ [.a] ++ v ∧ u.length = v.length := by rfl

/-- Tag attached to each cell during Example 3's center-marking preprocess (`main.tex:340-357`).
Ordered strictly by freezing rank:
`startOver (0) < over2 (1) < primed (2) < over1 (3) < startPlain (4) < plain (5)`. -/
inductive MidTag where
  | startOver
  | over2
  | primed
  | over1
  | startPlain
  | plain
  deriving DecidableEq

/-- Index equivalence for `MidTag`. -/
def midTagEquivFin : MidTag ≃ Fin 6 where
  toFun
    | .startOver => 0 | .over2 => 1 | .primed => 2
    | .over1 => 3 | .startPlain => 4 | .plain => 5
  invFun
    | ⟨0, _⟩ => .startOver | ⟨1, _⟩ => .over2 | ⟨2, _⟩ => .primed
    | ⟨3, _⟩ => .over1 | ⟨4, _⟩ => .startPlain | ⟨5, _⟩ => .plain
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype MidTag := Fintype.ofEquiv (Fin 6) midTagEquivFin.symm

/-- Tape symbol for Example 3: a freezing tag paired with the original input letter `x : AB`. -/
abbrev MidSym := MidTag × AB

private def midSymToLex (p : MidSym) : Fin 6 ×ₗ Bool :=
  toLex (midTagEquivFin p.1, abEquivBool p.2)

private theorem midSymToLex_injective : Function.Injective midSymToLex := by
  intro ⟨t1, x1⟩ ⟨t2, x2⟩ h
  have h1 := Prod.mk.inj h
  exact Prod.ext (midTagEquivFin.injective h1.1) (abEquivBool.injective h1.2)

@[instance_reducible]
private def midSymLinearOrder : LinearOrder MidSym :=
  LinearOrder.lift' midSymToLex midSymToLex_injective

/-- Control states for Example 3's center-marking machine accepting `L_a` (`main.tex:340-357`). -/
inductive MidState where
  | sInit
  | sMarkOdd
  | sMarkEven
  | sFindUnover
  | sFindOver
  | sGoStart
  | sPlaceOver
  | sReturnStart
  | sCheckMid
  | sAcc
  deriving DecidableEq

/-- Index equivalence for `MidState`. -/
def midStateEquivFin : MidState ≃ Fin 10 where
  toFun
    | .sInit => 0 | .sMarkOdd => 1 | .sMarkEven => 2 | .sFindUnover => 3
    | .sFindOver => 4 | .sGoStart => 5 | .sPlaceOver => 6 | .sReturnStart => 7
    | .sCheckMid => 8 | .sAcc => 9
  invFun
    | ⟨0, _⟩ => .sInit | ⟨1, _⟩ => .sMarkOdd | ⟨2, _⟩ => .sMarkEven
    | ⟨3, _⟩ => .sFindUnover | ⟨4, _⟩ => .sFindOver | ⟨5, _⟩ => .sGoStart
    | ⟨6, _⟩ => .sPlaceOver | ⟨7, _⟩ => .sReturnStart | ⟨8, _⟩ => .sCheckMid
    | ⟨9, _⟩ => .sAcc
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype MidState := Fintype.ofEquiv (Fin 10) midStateEquivFin.symm

/-- Fr1TASS implementing Example 3 (`main.tex:340-357`): marks the first `⌊n/2⌋` cells of an
odd-length input `w` and accepts iff the center letter `w[⌊n/2⌋]` is `a`. -/
def middleAFr1TASS : Fr1TASS AB MidSym MidState where
  ord := midSymLinearOrder
  embed := ⟨fun x => (.plain, x), fun _ _ h => (Prod.mk.inj h).2⟩
  start := .sInit
  accept := {.sAcc}
  delta q s :=
    match q, s.1, s.2 with
    | .sInit, .plain, x => some (.sMarkOdd, some (.startPlain, x))
    | .sMarkOdd, .plain, x => some (.sMarkEven, some (.over1, x))
    | .sMarkEven, .plain, x => some (.sMarkOdd, some (.plain, x))
    | .sMarkOdd, .startPlain, x => some (.sFindOver, some (.startPlain, x))
    | .sFindUnover, .over2, x => some (.sFindUnover, some (.over2, x))
    | .sFindUnover, .plain, x => some (.sFindOver, some (.plain, x))
    | .sFindUnover, .primed, x => some (.sFindOver, some (.primed, x))
    | .sFindOver, .plain, x => some (.sFindOver, some (.plain, x))
    | .sFindOver, .primed, x => some (.sFindOver, some (.primed, x))
    | .sFindOver, .over1, x => some (.sGoStart, some (.primed, x))
    | .sFindOver, .startPlain, .a => some (.sAcc, some (.startPlain, .a))
    | .sFindOver, .startOver, x => some (.sCheckMid, some (.startOver, x))
    | .sGoStart, .plain, x => some (.sGoStart, some (.plain, x))
    | .sGoStart, .over1, x => some (.sGoStart, some (.over1, x))
    | .sGoStart, .primed, x => some (.sGoStart, some (.primed, x))
    | .sGoStart, .over2, x => some (.sGoStart, some (.over2, x))
    | .sGoStart, .startPlain, x => some (.sReturnStart, some (.startOver, x))
    | .sGoStart, .startOver, x => some (.sPlaceOver, some (.startOver, x))
    | .sPlaceOver, .over2, x => some (.sPlaceOver, some (.over2, x))
    | .sPlaceOver, .plain, x => some (.sReturnStart, some (.over2, x))
    | .sPlaceOver, .primed, x => some (.sReturnStart, some (.over2, x))
    | .sReturnStart, .plain, x => some (.sReturnStart, some (.plain, x))
    | .sReturnStart, .over1, x => some (.sReturnStart, some (.over1, x))
    | .sReturnStart, .primed, x => some (.sReturnStart, some (.primed, x))
    | .sReturnStart, .over2, x => some (.sReturnStart, some (.over2, x))
    | .sReturnStart, .startOver, x => some (.sFindUnover, some (.startOver, x))
    | .sCheckMid, .over2, x => some (.sCheckMid, some (.over2, x))
    | .sCheckMid, .plain, .a => some (.sAcc, some (.plain, .a))
    | .sCheckMid, .primed, .a => some (.sAcc, some (.primed, .a))
    | _, _, _ => none
  freezing := by
    intro q s q' t h
    rcases s with ⟨ts, xs⟩
    cases q <;> cases ts <;> cases xs <;> cases h <;>
      first
      | exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, le_rfl⟩)
      | exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by decide))
  acceptEmpty := false

/-- Closed-form tape cell at round `r ≤ k` of Example 3 on an odd-length word `w`. -/
private def midTapeCell (w : List AB) (r : ℕ) (i : Fin w.length) : MidSym :=
  let tag : MidTag :=
    if i.val < r then
      if i.val = 0 then .startOver else .over2
    else if i.val = 0 then
      .startPlain
    else if i.val % 2 = 1 then
      if i.val < 2 * r then .primed else .over1
    else
      .plain
  (tag, w[i])

private def midTape (w : List AB) (r : ℕ) : List MidSym :=
  List.ofFn (midTapeCell w r)

private theorem mid_scan_loop (q : MidState) (hq : q ≠ .sAcc) (pre suf : List MidSym)
    (hpre : ∀ s ∈ pre, middleAFr1TASS.delta q s = some (q, some s)) :
    middleAFr1TASS.run pre.length ⟨q, pre ++ suf⟩ = some ⟨q, suf ++ pre⟩ ∧
    ∀ j ≤ pre.length, ∀ c, middleAFr1TASS.run j ⟨q, pre ++ suf⟩ = some c → c.state ≠ .sAcc := by
  induction pre generalizing suf with
  | nil =>
    refine ⟨by simp, fun j hj c hc => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp only [Fr1TASS.run_zero, Option.some.injEq] at hc
    subst hc
    exact hq
  | cons s ss ih =>
    have hs := hpre s (List.mem_cons_self ..)
    have hss : ∀ t ∈ ss, middleAFr1TASS.delta q t = some (q, some t) :=
      fun t ht => hpre t (List.mem_cons_of_mem _ ht)
    have hstep : middleAFr1TASS.step? ⟨q, s :: (ss ++ suf)⟩ =
        some ⟨q, ss ++ (suf ++ [s])⟩ := by
      simpa [List.append_assoc] using
        Fr1TASS.step?_cons_write (M := middleAFr1TASS) (rest := ss ++ suf) hs
    obtain ⟨hrun, hne⟩ := ih (suf ++ [s]) hss
    constructor
    · rw [List.length_cons, Fr1TASS.run_succ, List.cons_append, hstep, Option.bind_some]
      simpa [List.append_assoc] using hrun
    · intro j hj c hc
      cases j with
      | zero =>
        simp only [Fr1TASS.run_zero, Option.some.injEq] at hc
        subst hc
        exact hq
      | succ j' =>
        rw [Fr1TASS.run_succ, List.cons_append, hstep, Option.bind_some] at hc
        exact hne j' (Nat.le_of_succ_le_succ hj) c hc

private theorem mid_run_trans {c₀ c₁ c₂ : Fr1TASS.Config MidState MidSym} {n₁ n₂ : ℕ}
    (h1 : middleAFr1TASS.run n₁ c₀ = some c₁ ∧
      ∀ j ≤ n₁, ∀ c, middleAFr1TASS.run j c₀ = some c → c.state ≠ .sAcc)
    (h2 : middleAFr1TASS.run n₂ c₁ = some c₂ ∧
      ∀ j ≤ n₂, ∀ c, middleAFr1TASS.run j c₁ = some c → c.state ≠ .sAcc) :
    middleAFr1TASS.run (n₁ + n₂) c₀ = some c₂ ∧
      ∀ j ≤ n₁ + n₂, ∀ c, middleAFr1TASS.run j c₀ = some c → c.state ≠ .sAcc := by
  refine ⟨by rw [Fr1TASS.run_add, h1.1, Option.bind_some, h2.1], ?_⟩
  intro j hj c hc
  by_cases hle : j ≤ n₁
  · exact h1.2 j hle c hc
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
    rw [Fr1TASS.run_add, h1.1, Option.bind_some] at hc
    exact h2.2 d (by omega) c hc

private theorem mid_run_step {q₀ q₁ : MidState} {t₀ t₁ : List MidSym}
    (hs : middleAFr1TASS.step? ⟨q₀, t₀⟩ = some ⟨q₁, t₁⟩)
    (h0 : q₀ ≠ .sAcc) (h1 : q₁ ≠ .sAcc) :
    middleAFr1TASS.run 1 ⟨q₀, t₀⟩ = some ⟨q₁, t₁⟩ ∧
      ∀ j ≤ 1, ∀ c, middleAFr1TASS.run j ⟨q₀, t₀⟩ = some c → c.state ≠ .sAcc := by
  refine ⟨by simp [Fr1TASS.run_succ, hs], ?_⟩
  intro j hj c hc
  interval_cases j
  · simp only [Fr1TASS.run_zero, Option.some.injEq] at hc; subst hc; exact h0
  · simp only [Fr1TASS.run_succ, Fr1TASS.run_zero, hs, Option.bind_some, Option.some.injEq] at hc
    subst hc; exact h1

private theorem mid_phase12_even (m : ℕ) (w : List AB) (hw : w.length = 2 * (m + 1)) :
    ∀ c, middleAFr1TASS.Steps (middleAFr1TASS.initial w) c → c.state ≠ .sAcc := by
  cases w with
  | nil => simp at hw
  | cons a₀ rest =>
    have hpairs : ∀ (l : List AB) (suf : List MidSym),
        (∃ k, l.length = 2 * k + 1) →
        ∀ c, middleAFr1TASS.Steps
          ⟨.sMarkOdd, l.map (fun x => (.plain, x)) ++ (.startPlain, a₀) :: suf⟩ c →
          c.state ≠ .sAcc := by
      intro l
      induction hl : l.length using Nat.strong_induction_on generalizing l with
      | ind n ih =>
        intro suf ⟨k, hk⟩ c hst
        cases l with
        | nil => simp only [List.length_nil] at hl; omega
        | cons x xs =>
          cases xs with
          | nil =>
            rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
            · dsimp only; decide
            · have h1 : middleAFr1TASS.Step
                  ⟨.sMarkOdd, (.plain, x) :: (.startPlain, a₀) :: suf⟩
                  ⟨.sMarkEven, ((.startPlain, a₀) :: suf) ++ [(.over1, x)]⟩ :=
                Fr1TASS.step_of_write rfl
              have hc₁ := Fr1TASS.step_deterministic hs1 h1
              subst hc₁
              rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨c₂, hs2, _⟩
              · dsimp only; decide
              · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, middleAFr1TASS] at hs2
          | cons y ys =>
            rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
            · dsimp only; decide
            · have h1_raw := Fr1TASS.step_of_write (M := middleAFr1TASS) (q := .sMarkOdd)
                (q' := .sMarkEven) (a := (.plain, x)) (b := (.over1, x))
                (rest := (.plain, y) ::
                  (ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) :: suf)) rfl
              have h1 : middleAFr1TASS.Step
                  ⟨.sMarkOdd, (.plain, x) :: (.plain, y) ::
                    (ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) :: suf)⟩
                  ⟨.sMarkEven, (.plain, y) ::
                    (ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) ::
                      (suf ++ [(.over1, x)]))⟩ := by
                simpa only [List.cons_append, List.append_assoc] using h1_raw
              have hc₁ := Fr1TASS.step_deterministic hs1 h1
              subst hc₁
              rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨c₂, hs2, hr2⟩
              · dsimp only; decide
              · have h2_raw := Fr1TASS.step_of_write (M := middleAFr1TASS) (q := .sMarkEven)
                  (q' := .sMarkOdd) (a := (.plain, y)) (b := (.plain, y))
                  (rest := ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) ::
                    (suf ++ [(.over1, x)])) rfl
                have h2 : middleAFr1TASS.Step
                    ⟨.sMarkEven, (.plain, y) ::
                      (ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) ::
                        (suf ++ [(.over1, x)]))⟩
                    ⟨.sMarkOdd, ys.map (fun z => (.plain, z)) ++ (.startPlain, a₀) ::
                      (suf ++ [(.over1, x), (.plain, y)])⟩ := by
                  simpa only [List.cons_append, List.append_assoc, List.nil_append] using h2_raw
                have hc₂ := Fr1TASS.step_deterministic hs2 h2
                subst hc₂
                have hys_len : ys.length < n := by
                  simp only [List.length_cons] at hl
                  omega
                have hk' : ∃ k', ys.length = 2 * k' + 1 := by
                  simp only [List.length_cons] at hl
                  exact ⟨k - 1, by omega⟩
                exact ih ys.length hys_len ys rfl (suf ++ [(.over1, x), (.plain, y)]) hk' c hr2
    intro c hst
    rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
    · intro h; cases h
    · have h1 : middleAFr1TASS.Step (middleAFr1TASS.initial (a₀ :: rest))
          ⟨.sMarkOdd, rest.map (fun x => (.plain, x)) ++ [(.startPlain, a₀)]⟩ :=
        Fr1TASS.step_of_write rfl
      have hc₁ := Fr1TASS.step_deterministic hs1 h1
      subst hc₁
      exact hpairs rest [] ⟨m, by simp only [List.length_cons] at hw; omega⟩ c hr1

private theorem mid_phase12_odd (w : List AB) (k : ℕ) (hw : w.length = 2 * k + 1) :
    ∃ steps, middleAFr1TASS.run steps (middleAFr1TASS.initial w) =
        some ⟨.sFindOver, (midTape w 0).tail ++ [(midTape w 0).head (by simp [midTape, hw])]⟩ ∧
      ∀ j ≤ steps, ∀ c, middleAFr1TASS.run j (middleAFr1TASS.initial w) = some c →
        c.state ≠ .sAcc := by
  cases w with
  | nil => simp at hw
  | cons a₀ rest =>
    let pairTag : List AB → List MidSym := fun l =>
      List.ofFn fun i : Fin l.length =>
        (if i.val % 2 = 0 then MidTag.over1 else MidTag.plain, l[i])
    have hrun_pairs : ∀ (l : List AB) (m : ℕ), l.length = 2 * m → ∀ (suf : List MidSym),
        middleAFr1TASS.run (2 * m) ⟨.sMarkOdd, l.map (fun x => (.plain, x)) ++ suf⟩ =
          some ⟨.sMarkOdd, suf ++ pairTag l⟩ ∧
        ∀ j ≤ 2 * m, ∀ c,
          middleAFr1TASS.run j ⟨.sMarkOdd, l.map (fun x => (.plain, x)) ++ suf⟩ = some c →
            c.state ≠ .sAcc := by
      intro l m
      induction m generalizing l with
      | zero =>
        intro hl suf
        have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
        subst hnil
        refine ⟨by simp [pairTag], fun j hj c hc => ?_⟩
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        simp only [Fr1TASS.run_zero, Option.some.injEq] at hc
        subst hc; dsimp only; decide
      | succ m ih =>
        intro hl suf
        cases l with
        | nil => simp at hl
        | cons x xs =>
          cases xs with
          | nil => simp only [List.length_singleton] at hl; omega
          | cons y ys =>
            have hys : ys.length = 2 * m := by simp only [List.length_cons] at hl; omega
            have hst1_raw := Fr1TASS.step?_cons_write (M := middleAFr1TASS) (q := .sMarkOdd)
              (q' := .sMarkEven) (a := (.plain, x)) (b := (.over1, x))
              (rest := (.plain, y) :: (ys.map (fun z => (.plain, z)) ++ suf)) rfl
            have hst1 : middleAFr1TASS.step?
                ⟨.sMarkOdd, (.plain, x) :: (.plain, y) ::
                  (ys.map (fun z => (.plain, z)) ++ suf)⟩ =
                some ⟨.sMarkEven, (.plain, y) ::
                  (ys.map (fun z => (.plain, z)) ++ (suf ++ [(.over1, x)]))⟩ := by
              simpa only [List.cons_append, List.append_assoc] using hst1_raw
            have hst2_raw := Fr1TASS.step?_cons_write (M := middleAFr1TASS) (q := .sMarkEven)
              (q' := .sMarkOdd) (a := (.plain, y)) (b := (.plain, y))
              (rest := ys.map (fun z => (.plain, z)) ++ (suf ++ [(.over1, x)])) rfl
            have hst2 : middleAFr1TASS.step?
                ⟨.sMarkEven, (.plain, y) ::
                  (ys.map (fun z => (.plain, z)) ++ (suf ++ [(.over1, x)]))⟩ =
                some ⟨.sMarkOdd, ys.map (fun z => (.plain, z)) ++
                  (suf ++ [(.over1, x), (.plain, y)])⟩ := by
              simpa only [List.cons_append, List.append_assoc, List.nil_append] using hst2_raw
            have htwo := mid_run_trans (mid_run_step hst1 (by decide) (by decide))
              (mid_run_step hst2 (by decide) (by decide))
            have htail := ih ys hys (suf ++ [(.over1, x), (.plain, y)])
            have hcomb := mid_run_trans htwo htail
            have hpt : suf ++ [(.over1, x), (.plain, y)] ++ pairTag ys =
                suf ++ pairTag (x :: y :: ys) := by
              rw [List.append_assoc]
              congr 1
              apply List.ext_getElem
              · simp [pairTag]
              · intro i hi1 hi2
                rcases i with _ | _ | i'
                · simp [pairTag]
                · simp [pairTag]
                · simp only [pairTag, List.getElem_ofFn]
                  have hmod : (i' + 2) % 2 = i' % 2 := by omega
                  simp [hmod]
            have h2m : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
            rw [h2m, hpt] at hcomb
            simpa [List.map_cons, List.cons_append] using hcomb
    have hstep0 : middleAFr1TASS.step? (middleAFr1TASS.initial (a₀ :: rest)) =
        some ⟨.sMarkOdd, rest.map (fun x => (.plain, x)) ++ [(.startPlain, a₀)]⟩ :=
      Fr1TASS.step?_cons_write rfl
    have hrest_len : rest.length = 2 * k := by simp only [List.length_cons] at hw; omega
    have hmid_run := mid_run_trans
      (mid_run_step (q₀ := .sInit) (t₀ := (a₀ :: rest).map middleAFr1TASS.embed)
        hstep0 (by decide) (by decide))
      (hrun_pairs rest k hrest_len [(.startPlain, a₀)])
    have hstep_end : middleAFr1TASS.step? ⟨.sMarkOdd, (.startPlain, a₀) :: pairTag rest⟩ =
        some ⟨.sFindOver, pairTag rest ++ [(.startPlain, a₀)]⟩ :=
      Fr1TASS.step?_cons_write rfl
    have hfull := mid_run_trans hmid_run (mid_run_step hstep_end (by decide) (by decide))
    have heq_tape : pairTag rest ++ [(.startPlain, a₀)] =
        (midTape (a₀ :: rest) 0).tail ++
          [(midTape (a₀ :: rest) 0).head (by simp [midTape])] := by
      have hhead : (midTape (a₀ :: rest) 0).head (by simp [midTape]) = (.startPlain, a₀) := by
        rw [List.head_eq_getElem_zero]
        simp [midTape, midTapeCell]
      rw [hhead]
      congr 1
      apply List.ext_getElem
      · simp [pairTag, midTape]
      · intro i hi1 hi2
        simp only [pairTag, midTape, List.getElem_tail, List.getElem_ofFn, midTapeCell]
        have hmod : (i + 1) % 2 = 1 ↔ i % 2 = 0 := by omega
        by_cases hm : i % 2 = 0
        · have hm1 : (i + 1) % 2 = 1 := hmod.mpr hm
          simp [hm, hm1]
        · have hm1 : (i + 1) % 2 ≠ 1 := fun h => hm (hmod.mp h)
          simp [hm, hm1]
    rw [heq_tape] at hfull
    exact ⟨1 + 2 * k + 1, hfull⟩

/-- Slice `[a, b)` of `midTape w r`. -/
private def midSlice (w : List AB) (r a b : ℕ) : List MidSym :=
  ((midTape w r).drop a).take (b - a)

private theorem midSlice_len (w : List AB) (r a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (midSlice w r a b).length = b - a := by
  simp only [midSlice, List.length_take, List.length_drop, midTape, List.length_ofFn]
  omega

private theorem midSlice_get (w : List AB) (r a b i : ℕ) (hi : i < (midSlice w r a b).length) :
    (midSlice w r a b)[i] = midTapeCell w r ⟨a + i, by
      have h1 : (midSlice w r a b).length ≤ (midTape w r).length - a := by simp [midSlice]
      have h2 : (midTape w r).length = w.length := by simp [midTape]
      omega⟩ := by
  simp [midSlice, midTape]

private theorem midSlice_append (w : List AB) (r a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.length) :
    midSlice w r a b ++ midSlice w r b c = midSlice w r a c := by
  apply List.ext_getElem
  · rw [List.length_append, midSlice_len w r a b hab (hbc.trans hc),
      midSlice_len w r b c hbc hc, midSlice_len w r a c (hab.trans hbc) hc]
    omega
  · intro i hi1 hi2
    rw [midSlice_get w r a c i hi2]
    by_cases hlt : i < (midSlice w r a b).length
    · rw [List.getElem_append_left hlt, midSlice_get w r a b i hlt]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), midSlice_get w r b c]
      have hl : (midSlice w r a b).length = b - a := midSlice_len w r a b hab (hbc.trans hc)
      congr 1
      apply Fin.ext
      dsimp only
      omega

private theorem midSlice_single (w : List AB) (r a : ℕ) (ha : a < w.length) :
    midSlice w r a (a + 1) = [midTapeCell w r ⟨a, ha⟩] := by
  apply List.ext_getElem
  · rw [midSlice_len w r a (a + 1) (Nat.le_succ a) ha]; simp
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hi2; exact hi2
    subst hi0
    simpa using midSlice_get w r a (a + 1) 0 hi1

private theorem midTape_ne_nil (w : List AB) (r : ℕ) (hw : 0 < w.length) : midTape w r ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [midTape, List.length_ofFn, List.length_nil] at this
  omega

private theorem midTape_rot_eq (w : List AB) (r : ℕ) (hw : 0 < w.length) :
    (midTape w r).tail ++ [(midTape w r).head (midTape_ne_nil w r hw)] =
      midSlice w r 1 w.length ++ [midTapeCell w r ⟨0, hw⟩] := by
  have hhead : (midTape w r).head (midTape_ne_nil w r hw) = midTapeCell w r ⟨0, hw⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [midTape]
  rw [hhead]
  congr 1
  apply List.ext_getElem
  · rw [midSlice_len w r 1 w.length hw le_rfl]; simp [midTape]
  · intro i hi1 hi2
    rw [midSlice_get w r 1 w.length i hi2]
    simp only [midTape, List.getElem_tail, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem mid_iter_step (w : List AB) (k r : ℕ) (hw : w.length = 2 * k + 1) (hr : r < k) :
    let q0 := if r = 0 then MidState.sFindOver else MidState.sFindUnover
    let tape0 := (midTape w r).tail ++ [(midTape w r).head (by simp [midTape, hw])]
    let tape1 := (midTape w (r + 1)).tail ++ [(midTape w (r + 1)).head (by simp [midTape, hw])]
    ∃ steps, middleAFr1TASS.run steps ⟨q0, tape0⟩ = some ⟨.sFindUnover, tape1⟩ ∧
      ∀ j ≤ steps, ∀ c, middleAFr1TASS.run j ⟨q0, tape0⟩ = some c → c.state ≠ .sAcc := by
  intro q0 tape0 tape1
  have hpos : 0 < w.length := by omega
  have h2r1_lt : 2 * r + 1 < w.length := by omega
  have hr_lt : r < w.length := by omega
  have hcell_eq : ∀ (i : Fin w.length),
      (i.val ≠ r ∧ i.val ≠ 2 * r + 1) →
      midTapeCell w r i = midTapeCell w (r + 1) i := by
    intro i ⟨h1, h2⟩
    simp only [midTapeCell, Prod.mk.injEq, and_true]
    by_cases hlt : i.val < r
    · have hlt' : i.val < r + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ i.val < r + 1 := by omega
      simp only [hlt, hlt', ite_false]
      split_ifs with h0 hodd h2r1 h2r2 <;> first | rfl | omega
  have hslice_same : ∀ a b, a ≤ b → b ≤ w.length →
      (∀ j, a ≤ j → j < b → j ≠ r ∧ j ≠ 2 * r + 1) →
      midSlice w r a b = midSlice w (r + 1) a b := by
    intro a b hab hb hne
    apply List.ext_getElem
    · rw [midSlice_len w r a b hab hb, midSlice_len w (r + 1) a b hab hb]
    · intro i hi1 hi2
      rw [midSlice_get w r a b i hi1, midSlice_get w (r + 1) a b i hi2]
      have hl := midSlice_len w r a b hab hb
      exact hcell_eq _ (hne (a + i) (by omega) (by omega))
  have hcell_2r1_r : midTapeCell w r ⟨2 * r + 1, h2r1_lt⟩ = (.over1, w[2 * r + 1]) := by
    simp only [midTapeCell]
    have h1 : ¬ (2 * r + 1 < r) := by omega
    have h3 : (2 * r + 1) % 2 = 1 := by omega
    have h4 : ¬ (2 * r + 1 < 2 * r) := by omega
    simp [h1, h3, h4]
  have hcell_2r1_r1 : midTapeCell w (r + 1) ⟨2 * r + 1, h2r1_lt⟩ = (.primed, w[2 * r + 1]) := by
    simp only [midTapeCell]
    have h1 : ¬ (2 * r + 1 < r + 1) := by omega
    have h3 : (2 * r + 1) % 2 = 1 := by omega
    have h4 : 2 * r + 1 < 2 * (r + 1) := by omega
    simp [h1, h3, h4]
  have hgo_scan : ∀ s : MidSym, s.1 ≠ .startPlain → s.1 ≠ .startOver →
      middleAFr1TASS.delta .sGoStart s = some (.sGoStart, some s) := by
    rintro ⟨t, x⟩ h1 h2; cases t <;> simp [middleAFr1TASS] at h1 h2 ⊢
  have hret_scan : ∀ s : MidSym, s.1 ≠ .startPlain → s.1 ≠ .startOver →
      middleAFr1TASS.delta .sReturnStart s = some (.sReturnStart, some s) := by
    rintro ⟨t, x⟩ h1 h2; cases t <;> simp [middleAFr1TASS] at h1 h2 ⊢
  have hnot_start_pos : ∀ r' a b (hb : b ≤ w.length) (ha : 1 ≤ a),
      ∀ s ∈ midSlice w r' a b, s.1 ≠ .startPlain ∧ s.1 ≠ .startOver := by
    intro r' a b hb ha s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [midSlice_get w r' a b i hi]
    simp only [midTapeCell]
    split_ifs <;> first | omega | simp
  by_cases hr0 : r = 0
  · subst hr0
    have ht0 : tape0 = (.over1, w[1]) :: (midSlice w 0 2 w.length ++ [(.startPlain, w[0])]) := by
      change (midTape w 0).tail ++ [(midTape w 0).head _] = _
      rw [midTape_rot_eq w 0 hpos,
        ← midSlice_append w 0 1 2 w.length (by omega) (by omega) le_rfl,
        midSlice_single w 0 1 (by omega)]
      simp [midTapeCell]
    have hs1 : middleAFr1TASS.step? ⟨.sFindOver, (.over1, w[1]) ::
        (midSlice w 0 2 w.length ++ [(.startPlain, w[0])])⟩ =
        some ⟨.sGoStart, midSlice w 0 2 w.length ++ (.startPlain, w[0]) :: [(.primed, w[1])]⟩ := by
      have h := Fr1TASS.step?_cons_write (M := middleAFr1TASS) (q := .sFindOver) (q' := .sGoStart)
        (a := (.over1, w[1])) (b := (.primed, w[1]))
        (rest := midSlice w 0 2 w.length ++ [(.startPlain, w[0])]) rfl
      simpa [List.append_assoc] using h
    have hs2 := mid_scan_loop .sGoStart (by decide) (midSlice w 0 2 w.length)
      ((.startPlain, w[0]) :: [(.primed, w[1])])
      (fun s hs => by
        obtain ⟨h1, h2⟩ := hnot_start_pos 0 2 w.length le_rfl (by omega) s hs
        exact hgo_scan s h1 h2)
    have hs3 : middleAFr1TASS.step?
        ⟨.sGoStart, (.startPlain, w[0]) :: ([(.primed, w[1])] ++ midSlice w 0 2 w.length)⟩ =
        some ⟨.sReturnStart, ((.primed, w[1]) :: midSlice w 0 2 w.length) ++
          [(.startOver, w[0])]⟩ :=
      Fr1TASS.step?_cons_write rfl
    have hs4 := mid_scan_loop .sReturnStart (by decide)
      ((.primed, w[1]) :: midSlice w 0 2 w.length) [(.startOver, w[0])]
      (fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · obtain ⟨h1, h2⟩ := hnot_start_pos 0 2 w.length le_rfl (by omega) s hs
          exact hret_scan s h1 h2)
    have hs5 : middleAFr1TASS.step?
        ⟨.sReturnStart, (.startOver, w[0]) :: ((.primed, w[1]) :: midSlice w 0 2 w.length)⟩ =
        some ⟨.sFindUnover, ((.primed, w[1]) :: midSlice w 0 2 w.length) ++
          [(.startOver, w[0])]⟩ :=
      Fr1TASS.step?_cons_write rfl
    have hcomb := mid_run_trans
      (mid_run_trans (mid_run_trans (mid_run_step hs1 (by decide) (by decide)) hs2)
        (mid_run_step hs3 (by decide) (by decide)))
      (mid_run_trans hs4 (mid_run_step hs5 (by decide) (by decide)))
    have ht1 : ((.primed, w[1]) :: midSlice w 0 2 w.length) ++ [(.startOver, w[0])] = tape1 := by
      change _ = (midTape w 1).tail ++ [(midTape w 1).head _]
      rw [midTape_rot_eq w 1 hpos,
        ← midSlice_append w 1 1 2 w.length (by omega) (by omega) le_rfl,
        midSlice_single w 1 1 (by omega), hslice_same 2 w.length (by omega) le_rfl
          (fun j hj _ => ⟨by omega, by omega⟩)]
      simp [midTapeCell]
    rw [ht1] at hcomb
    exact ⟨_, by simpa [q0, ht0] using hcomb⟩
  · have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hr_gt0 : 0 < r := Nat.pos_of_ne_zero hr0
    have h0_r : midTapeCell w r ⟨0, hpos⟩ = (.startOver, w[0]) := by
      simp [midTapeCell, hr_gt0]
    have h0_r1 : midTapeCell w (r + 1) ⟨0, hpos⟩ = (.startOver, w[0]) := by
      simp [midTapeCell]
    have hA_over2 : ∀ s ∈ midSlice w r 1 r, s.1 = .over2 := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      rw [midSlice_get w r 1 r i hi]
      have hl := midSlice_len w r 1 r hr_pos (by omega)
      simp only [midTapeCell]
      have h1 : 1 + i < r := by omega
      simp [h1]
    have hB_unover : ∀ s ∈ midSlice w r r (2 * r + 1), s.1 = .plain ∨ s.1 = .primed := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      rw [midSlice_get w r r (2 * r + 1) i hi]
      have hl := midSlice_len w r r (2 * r + 1) (by omega) (by omega)
      rw [hl] at hi
      simp only [midTapeCell]
      have h1 : ¬ (r + i < r) := by omega
      by_cases hodd : (r + i) % 2 = 1
      · have hlt2r : r + i < 2 * r := by omega
        simp [h1, hr0, hodd, hlt2r]
      · simp [h1, hr0, hodd]
    have hr_cell_unover : (midTapeCell w r ⟨r, hr_lt⟩).1 = .plain ∨
        (midTapeCell w r ⟨r, hr_lt⟩).1 = .primed :=
      hB_unover _ (by
        have hmem : midTapeCell w r ⟨r, hr_lt⟩ ∈ midSlice w r r (r + 1) := by
          rw [midSlice_single w r r hr_lt]; simp
        rw [← midSlice_append w r r (r + 1) (2 * r + 1) (by omega) (by omega) (by omega)]
        exact List.mem_append_left _ hmem)
    have hr_cell_r1 : midTapeCell w (r + 1) ⟨r, hr_lt⟩ = (.over2, w[r]) := by
      simp [midTapeCell, hr0]
    have hdecomp_r : tape0 = midSlice w r 1 r ++ (midTapeCell w r ⟨r, hr_lt⟩ ::
        (midSlice w r (r + 1) (2 * r + 1) ++ (.over1, w[2 * r + 1]) ::
          (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])]))) := by
      change (midTape w r).tail ++ [(midTape w r).head _] = _
      rw [midTape_rot_eq w r hpos, h0_r,
        ← midSlice_append w r 1 r w.length hr_pos (by omega) le_rfl,
        ← midSlice_append w r r (r + 1) w.length (by omega) (by omega) le_rfl,
        ← midSlice_append w r (r + 1) (2 * r + 1) w.length (by omega) (by omega) le_rfl,
        ← midSlice_append w r (2 * r + 1) (2 * r + 2) w.length (by omega) (by omega) le_rfl,
        midSlice_single w r r hr_lt, midSlice_single w r (2 * r + 1) h2r1_lt, hcell_2r1_r]
      simp [List.append_assoc]
    have hs1 := mid_scan_loop .sFindUnover (by decide) (midSlice w r 1 r)
      (midTapeCell w r ⟨r, hr_lt⟩ :: (midSlice w r (r + 1) (2 * r + 1) ++
        (.over1, w[2 * r + 1]) :: (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])])))
      (fun s hs => by
        rcases s with ⟨t, x⟩; have ht := hA_over2 (t, x) hs; dsimp only at ht; subst ht; rfl)
    have hs2_step : middleAFr1TASS.step?
        ⟨.sFindUnover, midTapeCell w r ⟨r, hr_lt⟩ ::
          (midSlice w r (r + 1) (2 * r + 1) ++ (.over1, w[2 * r + 1]) ::
            (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r))⟩ =
        some ⟨.sFindOver, midSlice w r (r + 1) (2 * r + 1) ++ (.over1, w[2 * r + 1]) ::
          (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r ++
            [midTapeCell w r ⟨r, hr_lt⟩])⟩ := by
      have hd : middleAFr1TASS.delta .sFindUnover (midTapeCell w r ⟨r, hr_lt⟩) =
          some (.sFindOver, some (midTapeCell w r ⟨r, hr_lt⟩)) := by
        rcases hcell : midTapeCell w r ⟨r, hr_lt⟩ with ⟨t, x⟩
        rw [hcell] at hr_cell_unover
        rcases hr_cell_unover with rfl | rfl <;> rfl
      have hstep := Fr1TASS.step?_cons_write (M := middleAFr1TASS)
        (rest := midSlice w r (r + 1) (2 * r + 1) ++ (.over1, w[2 * r + 1]) ::
          (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r)) hd
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using hstep
    have hs3 := mid_scan_loop .sFindOver (by decide) (midSlice w r (r + 1) (2 * r + 1))
      ((.over1, w[2 * r + 1]) :: (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++
        midSlice w r 1 r ++ [midTapeCell w r ⟨r, hr_lt⟩]))
      (fun s hs => by
        have hmem : s ∈ midSlice w r r (2 * r + 1) := by
          rw [← midSlice_append w r r (r + 1) (2 * r + 1) (by omega) (by omega) (by omega)]
          exact List.mem_append_right _ hs
        rcases s with ⟨t, x⟩
        rcases hB_unover (t, x) hmem with ht | ht <;> (dsimp only at ht; subst ht; rfl))
    have hs4_step : middleAFr1TASS.step?
        ⟨.sFindOver, (.over1, w[2 * r + 1]) ::
          (midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r ++
            [midTapeCell w r ⟨r, hr_lt⟩] ++ midSlice w r (r + 1) (2 * r + 1))⟩ =
        some ⟨.sGoStart, midSlice w r (2 * r + 2) w.length ++ (.startOver, w[0]) ::
          (midSlice w r 1 r ++ [midTapeCell w r ⟨r, hr_lt⟩] ++
            midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])])⟩ := by
      have h := Fr1TASS.step?_cons_write (M := middleAFr1TASS) (q := .sFindOver) (q' := .sGoStart)
        (a := (.over1, w[2 * r + 1])) (b := (.primed, w[2 * r + 1]))
        (rest := midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r ++
          [midTapeCell w r ⟨r, hr_lt⟩] ++ midSlice w r (r + 1) (2 * r + 1)) rfl
      simpa [List.append_assoc] using h
    have hs5 := mid_scan_loop .sGoStart (by decide) (midSlice w r (2 * r + 2) w.length)
      ((.startOver, w[0]) :: (midSlice w r 1 r ++ [midTapeCell w r ⟨r, hr_lt⟩] ++
        midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])]))
      (fun s hs => by
        obtain ⟨h1, h2⟩ := hnot_start_pos r (2 * r + 2) w.length le_rfl (by omega) s hs
        exact hgo_scan s h1 h2)
    have hs6_step : middleAFr1TASS.step?
        ⟨.sGoStart, (.startOver, w[0]) :: (midSlice w r 1 r ++ [midTapeCell w r ⟨r, hr_lt⟩] ++
          midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
          midSlice w r (2 * r + 2) w.length)⟩ =
        some ⟨.sPlaceOver, midSlice w r 1 r ++ (midTapeCell w r ⟨r, hr_lt⟩ ::
          (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
            midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])]))⟩ := by
      have h := Fr1TASS.step?_cons_write (M := middleAFr1TASS) (q := .sGoStart) (q' := .sPlaceOver)
        (a := (.startOver, w[0])) (b := (.startOver, w[0]))
        (rest := midSlice w r 1 r ++ [midTapeCell w r ⟨r, hr_lt⟩] ++
          midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
          midSlice w r (2 * r + 2) w.length) rfl
      simpa [List.append_assoc] using h
    have hs7 := mid_scan_loop .sPlaceOver (by decide) (midSlice w r 1 r)
      (midTapeCell w r ⟨r, hr_lt⟩ :: (midSlice w r (r + 1) (2 * r + 1) ++
        [(.primed, w[2 * r + 1])] ++ midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])]))
      (fun s hs => by
        rcases s with ⟨t, x⟩; have ht := hA_over2 (t, x) hs; dsimp only at ht; subst ht; rfl)
    have hs8_step : middleAFr1TASS.step?
        ⟨.sPlaceOver, midTapeCell w r ⟨r, hr_lt⟩ ::
          (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
            midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r)⟩ =
        some ⟨.sReturnStart, (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
          midSlice w r (2 * r + 2) w.length) ++ (.startOver, w[0]) ::
          (midSlice w r 1 r ++ [(.over2, w[r])])⟩ := by
      have hd : middleAFr1TASS.delta .sPlaceOver (midTapeCell w r ⟨r, hr_lt⟩) =
          some (.sReturnStart, some (.over2, w[r])) := by
        have h2 : (midTapeCell w r ⟨r, hr_lt⟩).2 = w[r] := rfl
        rcases hcell : midTapeCell w r ⟨r, hr_lt⟩ with ⟨t, x⟩
        rw [hcell] at hr_cell_unover h2
        dsimp only at h2; subst h2
        rcases hr_cell_unover with rfl | rfl <;> rfl
      have hstep := Fr1TASS.step?_cons_write (M := middleAFr1TASS)
        (rest := midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
          midSlice w r (2 * r + 2) w.length ++ [(.startOver, w[0])] ++ midSlice w r 1 r) hd
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using hstep
    have hs9 := mid_scan_loop .sReturnStart (by decide)
      (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
        midSlice w r (2 * r + 2) w.length)
      ((.startOver, w[0]) :: (midSlice w r 1 r ++ [(.over2, w[r])]))
      (fun s hs => by
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with (hs | rfl) | hs
        · obtain ⟨h1, h2⟩ := hnot_start_pos r (r + 1) (2 * r + 1) (by omega) (by omega) s hs
          exact hret_scan s h1 h2
        · rfl
        · obtain ⟨h1, h2⟩ := hnot_start_pos r (2 * r + 2) w.length le_rfl (by omega) s hs
          exact hret_scan s h1 h2)
    have hs10_step : middleAFr1TASS.step?
        ⟨.sReturnStart, (.startOver, w[0]) ::
          (midSlice w r 1 r ++ [(.over2, w[r])] ++
            (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
              midSlice w r (2 * r + 2) w.length))⟩ =
        some ⟨.sFindUnover, (midSlice w r 1 r ++ [(.over2, w[r])] ++
          (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
            midSlice w r (2 * r + 2) w.length)) ++ [(.startOver, w[0])]⟩ :=
      Fr1TASS.step?_cons_write rfl
    have hs2 := mid_run_step hs2_step (by decide) (by decide)
    have hpart1 := mid_run_trans
      (mid_run_trans (mid_run_trans
        (by simpa only [List.cons_append, List.append_assoc] using hs1)
        (by simpa only [List.cons_append, List.append_assoc] using hs2))
        (by simpa only [List.cons_append, List.append_assoc] using hs3))
      (mid_run_trans (mid_run_step hs4_step (by decide) (by decide)) hs5)
    have hpart2 := mid_run_trans
      (mid_run_trans (mid_run_step hs6_step (by decide) (by decide)) hs7)
      (mid_run_trans (mid_run_step hs8_step (by decide) (by decide))
        (mid_run_trans hs9 (mid_run_step hs10_step (by decide) (by decide))))
    have hcomb := mid_run_trans
      (by simpa [List.cons_append, List.append_assoc] using hpart1)
      (by simpa [List.cons_append, List.append_assoc] using hpart2)
    have ht1 : (midSlice w r 1 r ++ [(.over2, w[r])] ++
        (midSlice w r (r + 1) (2 * r + 1) ++ [(.primed, w[2 * r + 1])] ++
          midSlice w r (2 * r + 2) w.length)) ++ [(.startOver, w[0])] = tape1 := by
      change _ = (midTape w (r + 1)).tail ++ [(midTape w (r + 1)).head _]
      rw [midTape_rot_eq w (r + 1) hpos, h0_r1,
        ← midSlice_append w (r + 1) 1 r w.length hr_pos (by omega) le_rfl,
        ← midSlice_append w (r + 1) r (r + 1) w.length (by omega) (by omega) le_rfl,
        ← midSlice_append w (r + 1) (r + 1) (2 * r + 1) w.length (by omega) (by omega) le_rfl,
        ← midSlice_append w (r + 1) (2 * r + 1) (2 * r + 2) w.length (by omega) (by omega) le_rfl,
        midSlice_single w (r + 1) r hr_lt, hr_cell_r1,
        midSlice_single w (r + 1) (2 * r + 1) h2r1_lt, hcell_2r1_r1,
        hslice_same 1 r hr_pos (by omega) (fun j _ hj => ⟨by omega, by omega⟩),
        hslice_same (r + 1) (2 * r + 1) (by omega) (by omega)
          (fun j hj1 hj2 => ⟨by omega, by omega⟩),
        hslice_same (2 * r + 2) w.length (by omega) le_rfl (fun j hj _ => ⟨by omega, by omega⟩)]
      simp [List.append_assoc]
    exact ⟨_, by
      simpa only [q0, hr0, ite_false, hdecomp_r, ← ht1, List.cons_append, List.append_assoc,
        List.nil_append] using hcomb⟩

/-- **Example 3 (`main.tex:331-358`, `401-405`)**: `middleAFr1TASS` accepts exactly
`L_a = {u a v | |u| = |v|}`. -/
theorem middleAFr1TASS_langAS : middleAFr1TASS.langAS = langMiddleA := by
  have hmem_middleA : ∀ w : List AB, w ∈ langMiddleA ↔
      ∃ k, ∃ h : w.length = 2 * k + 1, w[k]'(by omega) = .a := by
    intro w
    change (∃ u v : List AB, w = u ++ [.a] ++ v ∧ u.length = v.length) ↔ _
    constructor
    · rintro ⟨u, v, rfl, huv⟩
      refine ⟨u.length, by simp [huv]; omega, ?_⟩
      simp [List.append_assoc]
    · rintro ⟨k, hk, hwk⟩
      refine ⟨w.take k, w.drop (k + 1), ?_, by simp [hk]; omega⟩
      have h1 : w = w.take k ++ w[k]'(by omega) :: w.drop (k + 1) := by
        have := List.take_append_drop k w
        have hd : w.drop k = w[k]'(by omega) :: w.drop (k + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hd] at this
        exact this.symm
      rw [hwk] at h1
      simpa [List.append_assoc] using h1
  refine Language.ext fun w => ?_
  rw [hmem_middleA, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  change (w = [] ∧ false = true) ∨ _ ↔ _
  rcases Nat.even_or_odd w.length with ⟨m, hm⟩ | ⟨k, hk⟩
  · have hnot : ¬ ∃ k, ∃ _ : w.length = 2 * k + 1, w[k]'(by omega) = .a := by
      rintro ⟨k, hk, _⟩; omega
    refine iff_of_false ?_ hnot
    cases m with
    | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      rintro (⟨_, h⟩ | ⟨qf, hqf, v, hst⟩)
      · exact absurd h (by decide)
      · rw [Fr1TASS.initial_eq, List.map_nil, Fr1TASS.steps_nil_iff] at hst
        have hqfA : qf = .sAcc := Set.mem_singleton_iff.mp hqf
        have hq := congrArg Fr1TASS.Config.state hst
        dsimp only at hq
        rw [hqfA] at hq
        exact absurd hq (by decide)
    | succ m' =>
      rintro (⟨hw0, _⟩ | ⟨qf, hqf, v, hst⟩)
      · subst hw0; simp at hm
      · have hqfA : qf = .sAcc := Set.mem_singleton_iff.mp hqf
        exact absurd hqfA (mid_phase12_even m' w (by omega) ⟨qf, v⟩ hst)
  · have hw_ne : w ≠ [] := by intro h; subst h; simp at hk
    have hpos : 0 < w.length := by omega
    simp only [hw_ne, false_and, false_or]
    have hreach_r : ∀ r ≤ k,
        let q := if r = 0 then MidState.sFindOver else MidState.sFindUnover
        let tp := (midTape w r).tail ++ [(midTape w r).head (by simp [midTape, hk])]
        ∃ steps, middleAFr1TASS.run steps (middleAFr1TASS.initial w) = some ⟨q, tp⟩ ∧
          ∀ j ≤ steps, ∀ c, middleAFr1TASS.run j (middleAFr1TASS.initial w) = some c →
            c.state ≠ .sAcc := by
      intro r
      induction r with
      | zero => intro _; exact mid_phase12_odd w k hk
      | succ r ih =>
        intro hr
        obtain ⟨s1, hs1⟩ := ih (Nat.le_of_succ_le hr)
        obtain ⟨s2, hs2⟩ := mid_iter_step w k r hk hr
        exact ⟨s1 + s2, mid_run_trans hs1 hs2⟩
    obtain ⟨sk, hsk_run, hsk_ne⟩ := hreach_r k le_rfl
    cases k with
    | zero =>
      cases w with
      | nil => simp at hk
      | cons a₀ rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hk)
        subst hrest
        have htp : (midTape [a₀] 0).tail ++ [(midTape [a₀] 0).head (by simp [midTape])] =
            [(.startPlain, a₀)] := by
          rw [midTape_rot_eq [a₀] 0 (by simp)]
          simp [midSlice, midTape, midTapeCell]
        simp only [ite_true, htp] at hsk_run
        constructor
        · rintro ⟨qf, hqf, v, hst⟩
          have hqfA : qf = .sAcc := Set.mem_singleton_iff.mp hqf
          subst hqfA
          obtain ⟨m, hm⟩ := Fr1TASS.exists_run_of_steps hst
          have hle : sk ≤ m := by
            by_contra hlt
            exact hsk_ne m (Nat.le_of_not_ge hlt) ⟨.sAcc, v⟩ hm rfl
          have hfrom := Fr1TASS.steps_of_run_le hm hsk_run hle
          rcases Relation.ReflTransGen.cases_head hfrom with heq | ⟨c₁, hs1, _⟩
          · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
          · cases a₀ with
            | a => exact ⟨0, rfl, rfl⟩
            | b => simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, middleAFr1TASS] at hs1
        · rintro ⟨k', hk', ha⟩
          have hk0 : k' = 0 := by simp at hk'; omega
          subst hk0
          have ha0 : a₀ = .a := ha
          subst ha0
          have hlast : middleAFr1TASS.Step ⟨.sFindOver, [(.startPlain, .a)]⟩
              ⟨.sAcc, [(.startPlain, .a)]⟩ :=
            Fr1TASS.step_of_write rfl
          exact ⟨.sAcc, Set.mem_singleton _, [(.startPlain, .a)],
            (Fr1TASS.steps_of_run hsk_run).tail hlast⟩
    | succ k' =>
      let k := k' + 1
      simp only [Nat.succ_ne_zero, ite_false] at hsk_run
      have hA_over2 : ∀ s ∈ midSlice w k 1 k, s.1 = .over2 := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        rw [midSlice_get w k 1 k i hi]
        have hl := midSlice_len w k 1 k (by omega) (by omega)
        simp only [midTapeCell]
        have h1 : 1 + i < k := by omega
        simp [h1]
      have hB_unover : ∀ s ∈ midSlice w k k w.length, s.1 = .plain ∨ s.1 = .primed := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        rw [midSlice_get w k k w.length i hi]
        have hl := midSlice_len w k k w.length (by omega) le_rfl
        simp only [midTapeCell]
        have h1 : ¬ (k + i < k) := by omega
        by_cases hodd : (k + i) % 2 = 1
        · have hlt2k : k + i < 2 * k := by omega
          simp [h1, hodd, hlt2k]
        · simp [h1, hodd]
      have hmid_cell_unover : (midTapeCell w k ⟨k, by omega⟩).1 = .plain ∨
          (midTapeCell w k ⟨k, by omega⟩).1 = .primed :=
        hB_unover _ (by
          rw [← midSlice_append w k k (k + 1) w.length (by omega) (by omega) le_rfl,
            midSlice_single w k k (by omega)]
          simp)
      have htp_k : (midTape w k).tail ++ [(midTape w k).head (by simp [midTape, hk])] =
          midSlice w k 1 k ++ (midTapeCell w k ⟨k, by omega⟩ ::
            (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])])) := by
        rw [midTape_rot_eq w k hpos]
        have h0 : midTapeCell w k ⟨0, hpos⟩ = (.startOver, w[0]) := by
          simp [midTapeCell, k]
        rw [h0, ← midSlice_append w k 1 k w.length (by omega) (by omega) le_rfl,
          ← midSlice_append w k k (k + 1) w.length (by omega) (by omega) le_rfl,
          midSlice_single w k k (by omega)]
        simp [List.append_assoc]
      have hc1 := mid_scan_loop .sFindUnover (by decide) (midSlice w k 1 k)
        (midTapeCell w k ⟨k, by omega⟩ ::
          (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])]))
        (fun s hs => by
          rcases s with ⟨t, x⟩; have ht := hA_over2 (t, x) hs; dsimp only at ht; subst ht; rfl)
      have hc2_step : middleAFr1TASS.step?
          ⟨.sFindUnover, midTapeCell w k ⟨k, by omega⟩ ::
            (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])] ++ midSlice w k 1 k)⟩ =
          some ⟨.sFindOver, midSlice w k (k + 1) w.length ++ (.startOver, w[0]) ::
            (midSlice w k 1 k ++ [midTapeCell w k ⟨k, by omega⟩])⟩ := by
        have hd : middleAFr1TASS.delta .sFindUnover (midTapeCell w k ⟨k, by omega⟩) =
            some (.sFindOver, some (midTapeCell w k ⟨k, by omega⟩)) := by
          rcases hcell : midTapeCell w k ⟨k, by omega⟩ with ⟨t, x⟩
          rw [hcell] at hmid_cell_unover
          rcases hmid_cell_unover with rfl | rfl <;> rfl
        have hstep := Fr1TASS.step?_cons_write (M := middleAFr1TASS)
          (rest := midSlice w k (k + 1) w.length ++ [(.startOver, w[0])] ++ midSlice w k 1 k) hd
        simpa only [List.cons_append, List.append_assoc, List.nil_append] using hstep
      have hc3 := mid_scan_loop .sFindOver (by decide) (midSlice w k (k + 1) w.length)
        ((.startOver, w[0]) :: (midSlice w k 1 k ++ [midTapeCell w k ⟨k, by omega⟩]))
        (fun s hs => by
          have hmem : s ∈ midSlice w k k w.length := by
            rw [← midSlice_append w k k (k + 1) w.length (by omega) (by omega) le_rfl]
            exact List.mem_append_right _ hs
          rcases s with ⟨t, x⟩
          rcases hB_unover (t, x) hmem with ht | ht <;> (dsimp only at ht; subst ht; rfl))
      have hc4_step : middleAFr1TASS.step?
          ⟨.sFindOver, (.startOver, w[0]) ::
            (midSlice w k 1 k ++ [midTapeCell w k ⟨k, by omega⟩] ++
              midSlice w k (k + 1) w.length)⟩ =
          some ⟨.sCheckMid, midSlice w k 1 k ++ (midTapeCell w k ⟨k, by omega⟩ ::
            (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])]))⟩ := by
        have h := Fr1TASS.step?_cons_write (M := middleAFr1TASS)
          (q := .sFindOver) (q' := .sCheckMid)
          (a := (.startOver, w[0])) (b := (.startOver, w[0]))
          (rest := midSlice w k 1 k ++ [midTapeCell w k ⟨k, by omega⟩] ++
            midSlice w k (k + 1) w.length) rfl
        simpa [List.append_assoc] using h
      have hc5 := mid_scan_loop .sCheckMid (by decide) (midSlice w k 1 k)
        (midTapeCell w k ⟨k, by omega⟩ ::
          (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])]))
        (fun s hs => by
          rcases s with ⟨t, x⟩; have ht := hA_over2 (t, x) hs; dsimp only at ht; subst ht; rfl)
      have hc4 := mid_run_step hc4_step (by decide) (by decide)
      have hto_check := mid_run_trans ⟨hsk_run, hsk_ne⟩
        (by
          rw [htp_k]
          exact mid_run_trans
            (mid_run_trans (mid_run_trans hc1 (mid_run_step hc2_step (by decide) (by decide)))
              (by simpa [List.cons_append, List.append_assoc] using hc3))
            (mid_run_trans (by simpa [List.cons_append, List.append_assoc] using hc4) hc5))
      set finalTape := midTapeCell w k ⟨k, by omega⟩ ::
        (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])] ++ midSlice w k 1 k)
      have hto_check' : ∃ S, middleAFr1TASS.run S (middleAFr1TASS.initial w) =
          some ⟨.sCheckMid, finalTape⟩ ∧
          ∀ j ≤ S, ∀ c, middleAFr1TASS.run j (middleAFr1TASS.initial w) = some c →
            c.state ≠ .sAcc :=
        ⟨_, by simpa [finalTape, List.cons_append, List.append_assoc] using hto_check⟩
      obtain ⟨S, hS_run, hS_ne⟩ := hto_check'
      have hcell_val : (midTapeCell w k ⟨k, by omega⟩).2 = w[k]'(by omega) := rfl
      constructor
      · rintro ⟨qf, hqf, v, hst⟩
        have hqfA : qf = .sAcc := Set.mem_singleton_iff.mp hqf
        subst hqfA
        obtain ⟨m, hm⟩ := Fr1TASS.exists_run_of_steps hst
        have hle : S ≤ m := by
          by_contra hlt
          exact hS_ne m (Nat.le_of_not_ge hlt) ⟨.sAcc, v⟩ hm rfl
        have hfrom := Fr1TASS.steps_of_run_le hm hS_run hle
        rcases Relation.ReflTransGen.cases_head hfrom with heq | ⟨c₁, hs1, _⟩
        · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
        · refine ⟨k, hk, ?_⟩
          rcases hcell : midTapeCell w k ⟨k, by omega⟩ with ⟨t, x⟩
          rw [hcell] at hmid_cell_unover hcell_val
          dsimp only at hcell_val
          rw [← hcell_val]
          simp only [finalTape, hcell] at hs1
          rcases hmid_cell_unover with rfl | rfl
          · cases x with
            | a => rfl
            | b => simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, middleAFr1TASS] at hs1
          · cases x with
            | a => rfl
            | b => simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, middleAFr1TASS] at hs1
      · rintro ⟨k₁, hk₁, hwk₁⟩
        have hkeq : k₁ = k := by omega
        subst hkeq
        rcases hcell : midTapeCell w k ⟨k, by omega⟩ with ⟨t, x⟩
        rw [hcell] at hmid_cell_unover hcell_val
        dsimp only at hcell_val
        have hx : x = .a := hcell_val.trans hwk₁
        subst hx
        have hlast : middleAFr1TASS.Step ⟨.sCheckMid, finalTape⟩
            ⟨.sAcc, (midSlice w k (k + 1) w.length ++ [(.startOver, w[0])] ++
              midSlice w k 1 k) ++ [(t, .a)]⟩ := by
          simp only [finalTape, hcell]
          rcases hmid_cell_unover with rfl | rfl <;> exact Fr1TASS.step_of_write rfl
        exact ⟨.sAcc, Set.mem_singleton _, _, (Fr1TASS.steps_of_run hS_run).tail hlast⟩

theorem example3_middleA_isFr1TASSLang : IsFr1TASSLang langMiddleA := by
  rw [isFr1TASSLang_iff]
  exact ⟨MidSym, MidState, inferInstance, inferInstance, middleAFr1TASS, middleAFr1TASS_langAS⟩

end Papers.arxiv_2309_02753
