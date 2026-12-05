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

public import Papers.arxiv_2309_02753.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Examples 1 and 2 of Languages Accepted by Fr1TASS

This module formalizes Examples 1 and 2 of Section 2.1 (`main.tex:152-329`) and the strictness
separation from regular languages (`main.tex:387`) in Fazekas and Seki (`arXiv:2309.02753`):

* **Example 1 (`main.tex:154-245`, Fig. `fig:a2n`)**: The 5-state Fr1TASS over unary `{a}`
  accepting `{a^{2^n} | n ≥ 0}`, together with a proof via Mathlib's `DFA.pumping_lemma` that
  `{a^{2^n} | n ≥ 0}` is not regular (strict inclusion `Regular ⊂ Fr1TASS`, `main.tex:387`).
* **Example 2 (`main.tex:247-329`, Fig. `fig:ww`)**: The 10-state Fr1TASS accepting the marked
  copy language `{#w#w | w ∈ {a, b}^*}`.

## Main definitions

* `AB`: Binary alphabet `{a, b}`.
* `langPow2`, `pow2Fr1TASS`: Example 1 language and 5-state Fr1TASS (`fig:a2n`).
* `CopyAlpha`, `langMarkedCopy`, `markedCopyFr1TASS`: Example 2 language and 10-state Fr1TASS
  (`fig:ww`).

## Main results

* `pow2Fr1TASS_langAS`, `example1_pow2_isFr1TASSLang`, `not_isRegular_langPow2`: Example 1 and
  strict separation from regular languages over a unary alphabet.
* `markedCopyFr1TASS_langAS`, `example2_markedCopy_isFr1TASSLang`: Example 2.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-- Binary alphabet `{a, b}` used throughout the paper (`main.tex:248, 405, 671, 722`). -/
inductive AB where
  | a
  | b
  deriving DecidableEq, Repr

/-- Equivalence between `AB` and `Bool`. -/
def abEquivBool : AB ≃ Bool where
  toFun | .a => false | .b => true
  invFun | false => .a | true => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype AB := Fintype.ofEquiv Bool abEquivBool.symm

/-! ### Example 1: `{a^{2^n} | n ≥ 0}` (`main.tex:154-245`, Fig. `fig:a2n`) -/

/-- The unary language `{a^{2^n} | n ≥ 0}` (`main.tex:155`). -/
@[expose] def langPow2 : Language Unit :=
  { w | ∃ n : ℕ, w.length = 2 ^ n }

theorem mem_langPow2_iff (w : List Unit) : w ∈ langPow2 ↔ ∃ n : ℕ, w.length = 2 ^ n := Iff.rfl

/-- Exact 5-state Fr1TASS from Fig. `fig:a2n` (`main.tex:159-192`).
Tape alphabet `Bool`: `false` represents `A`, `true` represents `a` (`A < a`).
States `0, 1, 2, 3, 4` correspond to states `1, 2, 3, 4, 5` of Fig. `fig:a2n`. -/
def pow2Fr1TASS : Fr1TASS Unit Bool (Fin 5) where
  ord := inferInstance
  embed := ⟨fun _ => true, fun _ _ _ => rfl⟩
  start := 0
  accept := {4}
  delta q x :=
    match q, x with
    | 0, true => some (1, some false)
    | 1, true => some (2, none)
    | 1, false => some (4, some false)
    | 2, true => some (3, some true)
    | 2, false => some (1, some false)
    | 3, true => some (2, none)
    | _, _ => none
  freezing := by
    intro q x q' y h
    fin_cases q <;> cases x <;> cases h <;> decide
  acceptEmpty := false

private theorem pow2_halve_pairs (k : ℕ) (suf : List Bool) :
    pow2Fr1TASS.Steps ⟨2, List.replicate (2 * k) true ++ false :: suf⟩
      ⟨2, false :: suf ++ List.replicate k true⟩ := by
  induction k generalizing suf with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hrep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hrep, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    have h1 : pow2Fr1TASS.Step
        ⟨2, true :: true :: (List.replicate (2 * k) true ++ false :: suf)⟩
        ⟨3, true :: (List.replicate (2 * k) true ++ false :: suf) ++ [true]⟩ :=
      Fr1TASS.step_of_write rfl
    have h2 : pow2Fr1TASS.Step
        ⟨3, true :: (List.replicate (2 * k) true ++ false :: suf) ++ [true]⟩
        ⟨2, List.replicate (2 * k) true ++ false :: (suf ++ [true])⟩ := by
      simpa [List.cons_append, List.append_assoc] using
        (Fr1TASS.step_of_erase (M := pow2Fr1TASS) (q := 3) (q' := 2) (a := true)
          (rest := List.replicate (2 * k) true ++ false :: suf ++ [true]) rfl)
    have h3 := ih (suf ++ [true])
    have htail : false :: (suf ++ [true]) ++ List.replicate k true =
        false :: suf ++ List.replicate (k + 1) true := by
      simp [List.replicate_succ, List.append_assoc]
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (htail ▸ h3))

private theorem pow2_sweep_odd (k : ℕ) :
    pow2Fr1TASS.Steps ⟨1, List.replicate (2 * k + 1) true ++ [false]⟩
      ⟨1, List.replicate k true ++ [false]⟩ := by
  rw [List.replicate_succ, List.cons_append]
  have h1 : pow2Fr1TASS.Step ⟨1, true :: (List.replicate (2 * k) true ++ [false])⟩
      ⟨2, List.replicate (2 * k) true ++ [false]⟩ :=
    Fr1TASS.step_of_erase rfl
  have h2 := pow2_halve_pairs k []
  have h3 : pow2Fr1TASS.Step ⟨2, false :: [] ++ List.replicate k true⟩
      ⟨1, List.replicate k true ++ [false]⟩ :=
    Fr1TASS.step_of_write rfl
  exact (Relation.ReflTransGen.head h1 h2).tail h3

private theorem pow2_stuck_even_pos (k : ℕ) :
    ∀ c, pow2Fr1TASS.Steps ⟨1, List.replicate (2 * k + 2) true ++ [false]⟩ c → c.state ≠ 4 := by
  have hstep1 : pow2Fr1TASS.Step
      ⟨1, List.replicate (2 * k + 2) true ++ [false]⟩
      ⟨2, List.replicate (2 * k + 1) true ++ [false]⟩ := by
    rw [List.replicate_succ, List.cons_append]
    exact Fr1TASS.step_of_erase rfl
  have hrun_stuck : ∀ (j : ℕ) (suf : List Bool),
      ∀ c, pow2Fr1TASS.Steps ⟨2, List.replicate (2 * j + 1) true ++ false :: suf⟩ c →
        c.state ≠ 4 := by
    intro j
    induction j with
    | zero =>
      intro suf c hst
      rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
      · dsimp only; decide
      · have hc₁ : c₁ = ⟨3, false :: (suf ++ [true])⟩ := by
          have : pow2Fr1TASS.Step ⟨2, true :: false :: suf⟩ ⟨3, false :: (suf ++ [true])⟩ := by
            simpa [List.cons_append] using
              (Fr1TASS.step_of_write (M := pow2Fr1TASS) (q := 2) (q' := 3) (a := true) (b := true)
                (rest := false :: suf) rfl)
          exact Fr1TASS.step_deterministic hs1 this
        subst hc₁
        rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨c₂, hs2, _⟩
        · dsimp only; decide
        · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, pow2Fr1TASS] at hs2
    | succ j ih =>
      intro suf c hst
      have hrep : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      rw [hrep, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at hst
      rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
      · dsimp only; decide
      · have hc₁ : c₁ = ⟨3, true :: (List.replicate (2 * j + 1) true ++ false :: suf) ++ [true]⟩ :=
          Fr1TASS.step_deterministic hs1 (Fr1TASS.step_of_write rfl)
        subst hc₁
        rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨c₂, hs2, hr2⟩
        · dsimp only; decide
        · have h2 : pow2Fr1TASS.Step
              ⟨3, true :: (List.replicate (2 * j + 1) true ++ false :: suf) ++ [true]⟩
              ⟨2, List.replicate (2 * j + 1) true ++ false :: (suf ++ [true])⟩ := by
            simpa [List.cons_append, List.append_assoc] using
              (Fr1TASS.step_of_erase (M := pow2Fr1TASS) (q := 3) (q' := 2) (a := true)
                (rest := List.replicate (2 * j + 1) true ++ false :: suf ++ [true]) rfl)
          have hc₂ := Fr1TASS.step_deterministic hs2 h2
          subst hc₂
          exact ih (suf ++ [true]) c hr2
  intro c hst
  rcases Relation.ReflTransGen.cases_head hst with rfl | ⟨c₁, hs1, hr1⟩
  · dsimp only; decide
  · have hc₁ := Fr1TASS.step_deterministic hs1 hstep1
    subst hc₁
    exact hrun_stuck k [] c hr1

private theorem pow2_from_one_iff (m : ℕ) :
    (∃ v, pow2Fr1TASS.Steps ⟨1, List.replicate m true ++ [false]⟩ ⟨4, v⟩) ↔
      ∃ n : ℕ, m + 1 = 2 ^ n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _
        exact ⟨[false], Relation.ReflTransGen.single (Fr1TASS.step_of_write rfl)⟩
    | succ m' =>
      rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k + 1 = 2 * k + 1 := by omega
        rw [h2k]
        have hsweep := pow2_sweep_odd k
        have hstep_to_k : ∀ c,
            pow2Fr1TASS.Steps ⟨1, List.replicate (2 * k + 1) true ++ [false]⟩ c →
            c.state = 4 → pow2Fr1TASS.Steps ⟨1, List.replicate k true ++ [false]⟩ c := by
          intro c hst hc4
          obtain ⟨t1, ht1⟩ := Fr1TASS.exists_run_of_steps hsweep
          obtain ⟨t2, ht2⟩ := Fr1TASS.exists_run_of_steps hst
          by_cases hle : t1 ≤ t2
          · exact Fr1TASS.steps_of_run_le ht2 ht1 hle
          · exfalso
            have hlt : t2 < t1 := Nat.lt_of_not_ge hle
            have hmid := Fr1TASS.steps_of_run_le ht1 ht2 hlt.le
            rcases Relation.ReflTransGen.cases_head hmid with heq | ⟨c', hstep', _⟩
            · have hq := congrArg Fr1TASS.Config.state heq
              dsimp only at hq
              rw [hc4] at hq
              exact absurd hq (by decide)
            · rcases c with ⟨qs, ts⟩
              dsimp only at hc4
              subst hc4
              cases ts <;> simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, pow2Fr1TASS] at hstep'
        constructor
        · rintro ⟨v, hv⟩
          have hv' := hstep_to_k ⟨4, v⟩ hv rfl
          obtain ⟨n, hn⟩ := (ih k (by omega)).mp ⟨v, hv'⟩
          exact ⟨n + 1, by rw [Nat.pow_succ]; omega⟩
        · rintro ⟨n, hn⟩
          cases n with
          | zero => simp at hn
          | succ n =>
            have hk : k + 1 = 2 ^ n := by rw [Nat.pow_succ] at hn; omega
            obtain ⟨v, hv⟩ := (ih k (by omega)).mpr ⟨n, hk⟩
            exact ⟨v, hsweep.trans hv⟩
      · have h2k : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h2k]
        constructor
        · rintro ⟨v, hv⟩
          exact absurd rfl (pow2_stuck_even_pos k ⟨4, v⟩ hv)
        · rintro ⟨n, hn⟩
          cases n with
          | zero => simp at hn
          | succ n =>
            rw [Nat.pow_succ] at hn
            omega

/-- **Example 1 (`main.tex:154-245`, Fig. `fig:a2n`)**: The 5-state Fr1TASS `pow2Fr1TASS`
accepts exactly `{a^{2^n} | n ≥ 0}`. -/
theorem pow2Fr1TASS_langAS : pow2Fr1TASS.langAS = langPow2 := by
  refine Language.ext fun w => ?_
  rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  change (w = [] ∧ false = true) ∨ _ ↔ ∃ n : ℕ, w.length = 2 ^ n
  cases w with
  | nil =>
    simp only [true_and, reduceCtorEq, false_or, List.length_nil]
    constructor
    · rintro ⟨qf, hqf, v, hst⟩
      rw [Fr1TASS.initial_eq, List.map_nil, Fr1TASS.steps_nil_iff] at hst
      rcases Fr1TASS.Config.mk.inj hst with ⟨hq0, _⟩
      have hqf4 : qf = 4 := Set.mem_singleton_iff.mp hqf
      rw [hqf4] at hq0
      exact absurd hq0 (by decide)
    · rintro ⟨n, hn⟩
      exact absurd hn.symm (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n))
  | cons u rest =>
    simp only [List.cons_ne_nil, false_and, false_or, List.length_cons]
    have hmap : (u :: rest).map pow2Fr1TASS.embed = true :: List.replicate rest.length true := by
      have hrest : rest.map pow2Fr1TASS.embed = List.replicate rest.length true := by
        induction rest with
        | nil => rfl
        | cons _ tl ih =>
          rw [List.map_cons, ih]
          rfl
      rw [List.map_cons, hrest]
      rfl
    have hstep1 : pow2Fr1TASS.Step (pow2Fr1TASS.initial (u :: rest))
        ⟨1, List.replicate rest.length true ++ [false]⟩ := by
      rw [Fr1TASS.initial_eq, hmap]
      exact Fr1TASS.step_of_write rfl
    constructor
    · rintro ⟨qf, hqf, v, hst⟩
      have hqf4 : qf = 4 := Set.mem_singleton_iff.mp hqf
      subst hqf4
      rcases Relation.ReflTransGen.cases_head hst with heq | ⟨c₁, hs1, hr1⟩
      · have hq : (0 : Fin 5) = 4 := congrArg Fr1TASS.Config.state heq
        exact absurd hq (by decide)
      · have hc₁ := Fr1TASS.step_deterministic hs1 hstep1
        subst hc₁
        exact (pow2_from_one_iff rest.length).mp ⟨v, hr1⟩
    · intro hlen
      obtain ⟨v, hv⟩ := (pow2_from_one_iff rest.length).mpr hlen
      exact ⟨4, Set.mem_singleton _, v, Relation.ReflTransGen.head hstep1 hv⟩

theorem example1_pow2_isFr1TASSLang : IsFr1TASSLang langPow2 := by
  rw [isFr1TASSLang_iff]
  exact ⟨Bool, Fin 5, inferInstance, inferInstance, pow2Fr1TASS, pow2Fr1TASS_langAS⟩

/-- `{a^{2^n} | n ≥ 0}` is not regular, witnessing strict inclusion `Regular ⊂ Fr1TASS` even
over a unary alphabet (`main.tex:387`). -/
theorem not_isRegular_langPow2 : ¬ langPow2.IsRegular := by
  rintro ⟨Q, hfin, M, hM⟩
  let N := Fintype.card Q
  let x : List Unit := List.replicate (2 ^ (N + 1)) ()
  have hx : x ∈ M.accepts := by
    rw [hM]
    exact ⟨N + 1, List.length_replicate⟩
  have hlen : N ≤ x.length := by
    simp only [x, List.length_replicate]
    have hlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨u, v, w, hxeq, huv, hvne, hpump⟩ := M.pumping_lemma hx hlen
  have hmem2 : u ++ v ++ v ++ w ∈ M.accepts := by
    apply hpump
    refine ⟨u ++ v ++ v, ⟨u, rfl, v ++ v, ?_, by simp [List.append_assoc]⟩, w, rfl, rfl⟩
    refine ⟨[v, v], by simp, fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> rfl
  rw [hM] at hmem2
  obtain ⟨m, hm⟩ := hmem2
  have hlen_x : u.length + v.length + w.length = 2 ^ (N + 1) := by
    have := congrArg List.length hxeq
    simpa [x, List.length_append, List.length_replicate, Nat.add_assoc] using this.symm
  have hlen_2 : (u ++ v ++ v ++ w).length = 2 ^ (N + 1) + v.length := by
    simp only [List.length_append]
    omega
  rw [hlen_2] at hm
  have hvpos : 1 ≤ v.length := List.length_pos_iff.mpr hvne
  have hvle : v.length ≤ N := by omega
  have hNlt : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
  have hgt : 2 ^ (N + 1) < 2 ^ m := by omega
  have hlt : 2 ^ m < 2 ^ (N + 2) := by
    rw [Nat.pow_succ]
    omega
  have hm1 : N + 1 < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hgt
  have hm2 : m < N + 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-! ### Example 2: Marked copy language `{#w#w | w ∈ {a, b}^*}` (`main.tex:247-329`) -/

/-- Input alphabet `{#, a, b}` for Example 2 (`main.tex:248`). -/
inductive CopyAlpha where
  | hash
  | a
  | b
  deriving DecidableEq, Repr

/-- Index equivalence for `CopyAlpha`. -/
def copyAlphaEquivFin : CopyAlpha ≃ Fin 3 where
  toFun
    | .hash => 0
    | .a => 1
    | .b => 2
  invFun
    | ⟨0, _⟩ => .hash
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype CopyAlpha := Fintype.ofEquiv (Fin 3) copyAlphaEquivFin.symm

/-- Embed `{a, b}` into `{#, a, b}`. -/
@[expose] def abToCopy : AB → CopyAlpha
  | .a => .a
  | .b => .b

/-- The marked copy language `{#w#w | w ∈ {a, b}^*}` (`main.tex:248`). -/
@[expose] def langMarkedCopy : Language CopyAlpha :=
  { u | ∃ w : List AB, u = .hash :: w.map abToCopy ++ .hash :: w.map abToCopy }

theorem mem_langMarkedCopy_iff (u : List CopyAlpha) :
    u ∈ langMarkedCopy ↔ ∃ w : List AB, u = .hash :: w.map abToCopy ++ .hash :: w.map abToCopy :=
  Iff.rfl

/-- The 10 control states of Fig. `fig:ww` (`main.tex:254-274`). -/
inductive CopyState where
  | I | S | A | B | s1 | s2 | M | s3 | s4 | Halt
  deriving DecidableEq

/-- Index equivalence for `CopyState`. -/
def copyStateEquivFin : CopyState ≃ Fin 10 where
  toFun
    | .I => 0 | .S => 1 | .A => 2 | .B => 3 | .s1 => 4
    | .s2 => 5 | .M => 6 | .s3 => 7 | .s4 => 8 | .Halt => 9
  invFun
    | ⟨0, _⟩ => .I | ⟨1, _⟩ => .S | ⟨2, _⟩ => .A | ⟨3, _⟩ => .B | ⟨4, _⟩ => .s1
    | ⟨5, _⟩ => .s2 | ⟨6, _⟩ => .M | ⟨7, _⟩ => .s3 | ⟨8, _⟩ => .s4 | ⟨9, _⟩ => .Halt
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype CopyState := Fintype.ofEquiv (Fin 10) copyStateEquivFin.symm

@[instance_reducible]
private def copyAlphaLinearOrder : LinearOrder CopyAlpha :=
  LinearOrder.lift' copyAlphaEquivFin copyAlphaEquivFin.injective

/-- Exact 10-state Fr1TASS from Fig. `fig:ww` (`main.tex:252-325`) accepting
`{#w#w | w ∈ {a, b}^*}`. Tape alphabet `WithBot CopyAlpha`: `⊥` represents `$`, and `some x`
represents `x ∈ {#, a, b}` with `$ < # < a < b`. -/
def markedCopyFr1TASS : Fr1TASS CopyAlpha (WithBot CopyAlpha) CopyState where
  ord :=
    let : LinearOrder CopyAlpha := copyAlphaLinearOrder
    inferInstance
  embed := ⟨WithBot.some, WithBot.coe_injective⟩
  start := .I
  accept := {.Halt}
  delta q x :=
    match q, x with
    | .I, (.hash : CopyAlpha) => some (.S, some ⊥)
    | .S, (.a : CopyAlpha) => some (.A, none)
    | .S, (.b : CopyAlpha) => some (.B, none)
    | .S, (.hash : CopyAlpha) => some (.s4, some (.hash : CopyAlpha))
    | .A, (.a : CopyAlpha) => some (.A, some (.a : CopyAlpha))
    | .A, (.b : CopyAlpha) => some (.A, some (.b : CopyAlpha))
    | .A, (.hash : CopyAlpha) => some (.s1, some (.hash : CopyAlpha))
    | .B, (.a : CopyAlpha) => some (.B, some (.a : CopyAlpha))
    | .B, (.b : CopyAlpha) => some (.B, some (.b : CopyAlpha))
    | .B, (.hash : CopyAlpha) => some (.s2, some (.hash : CopyAlpha))
    | .s1, (.a : CopyAlpha) => some (.M, none)
    | .s2, (.b : CopyAlpha) => some (.M, none)
    | .M, (.a : CopyAlpha) => some (.M, some (.a : CopyAlpha))
    | .M, (.b : CopyAlpha) => some (.M, some (.b : CopyAlpha))
    | .M, ⊥ => some (.s3, some ⊥)
    | .s3, (.a : CopyAlpha) => some (.A, none)
    | .s3, (.b : CopyAlpha) => some (.B, none)
    | .s3, (.hash : CopyAlpha) => some (.s4, some (.hash : CopyAlpha))
    | .s4, ⊥ => some (.Halt, some ⊥)
    | _, _ => none
  freezing := by
    let : LinearOrder CopyAlpha := copyAlphaLinearOrder
    intro q x q' y h
    cases x with
    | bot => cases q <;> cases h <;> exact le_rfl
    | coe c => cases q <;> cases c <;> cases h <;> first | exact bot_le | exact le_rfl
  acceptEmpty := false

private def abToTape (x : AB) : WithBot CopyAlpha := (abToCopy x : WithBot CopyAlpha)

private theorem copy_skip_ab (q : CopyState)
    (hloop : ∀ x : AB, markedCopyFr1TASS.delta q (abToTape x) = some (q, some (abToTape x)))
    (u : List AB) (tail : List (WithBot CopyAlpha)) :
    markedCopyFr1TASS.Steps ⟨q, u.map abToTape ++ tail⟩ ⟨q, tail ++ u.map abToTape⟩ := by
  induction u generalizing tail with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons x xs ih =>
    have h1 : markedCopyFr1TASS.Step ⟨q, abToTape x :: (xs.map abToTape ++ tail)⟩
        ⟨q, xs.map abToTape ++ (tail ++ [abToTape x])⟩ := by
      simpa [List.append_assoc] using
        (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (h := hloop x)
          (rest := xs.map abToTape ++ tail))
    have h2 := ih (tail ++ [abToTape x])
    simpa [List.map_cons, List.cons_append, List.append_assoc] using
      Relation.ReflTransGen.head h1 h2

private theorem copy_round_steps (qStart : CopyState) (hq : qStart = .S ∨ qStart = .s3)
    (x : AB) (u v : List AB) :
    markedCopyFr1TASS.Steps
      ⟨qStart, abToTape x :: u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
        abToTape x :: v.map abToTape ++ [⊥]⟩
      ⟨.s3, u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: v.map abToTape ++ [⊥]⟩ := by
  cases x with
  | a =>
    have h1 : markedCopyFr1TASS.Step
        ⟨qStart, abToTape .a :: (u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
          abToTape .a :: v.map abToTape ++ [⊥])⟩
        ⟨.A, u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
          abToTape .a :: v.map abToTape ++ [⊥]⟩ := by
      rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_erase rfl
    have h2 := copy_skip_ab .A (fun y => by cases y <;> rfl) u
      ((CopyAlpha.hash : WithBot CopyAlpha) :: abToTape .a :: v.map abToTape ++ [⊥])
    have h3 : markedCopyFr1TASS.Step
        ⟨.A, (CopyAlpha.hash : WithBot CopyAlpha) ::
          (abToTape .a :: v.map abToTape ++ [⊥] ++ u.map abToTape)⟩
        ⟨.s1, (abToTape .a :: v.map abToTape ++ [⊥] ++ u.map abToTape) ++
          [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
      Fr1TASS.step_of_write rfl
    have h4 : markedCopyFr1TASS.Step
        ⟨.s1, abToTape .a :: (v.map abToTape ++ [⊥] ++ u.map abToTape ++
          [(CopyAlpha.hash : WithBot CopyAlpha)])⟩
        ⟨.M, v.map abToTape ++ [⊥] ++ u.map abToTape ++
          [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
      Fr1TASS.step_of_erase rfl
    have h5 := copy_skip_ab .M (fun y => by cases y <;> rfl) v
      ([⊥] ++ u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)])
    have h6 : markedCopyFr1TASS.Step
        ⟨.M, ⊥ :: (u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++ v.map abToTape)⟩
        ⟨.s3, u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: v.map abToTape ++ [⊥]⟩ := by
      simpa [List.append_assoc] using
        (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (q := .M) (q' := .s3) (a := ⊥) (b := ⊥)
          (rest := u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++ v.map abToTape) rfl)
    have s1 := Relation.ReflTransGen.head h1
      (by simpa [List.cons_append, List.append_assoc] using h2)
    have s2 := s1.tail (by simpa [List.cons_append, List.append_assoc] using h3)
    have s3 := s2.tail (by simpa [List.cons_append, List.append_assoc] using h4)
    have s4 := s3.trans (by simpa [List.cons_append, List.append_assoc] using h5)
    exact s4.tail (by simpa [List.cons_append, List.append_assoc] using h6)
  | b =>
    have h1 : markedCopyFr1TASS.Step
        ⟨qStart, abToTape .b :: (u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
          abToTape .b :: v.map abToTape ++ [⊥])⟩
        ⟨.B, u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
          abToTape .b :: v.map abToTape ++ [⊥]⟩ := by
      rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_erase rfl
    have h2 := copy_skip_ab .B (fun y => by cases y <;> rfl) u
      ((CopyAlpha.hash : WithBot CopyAlpha) :: abToTape .b :: v.map abToTape ++ [⊥])
    have h3 : markedCopyFr1TASS.Step
        ⟨.B, (CopyAlpha.hash : WithBot CopyAlpha) ::
          (abToTape .b :: v.map abToTape ++ [⊥] ++ u.map abToTape)⟩
        ⟨.s2, (abToTape .b :: v.map abToTape ++ [⊥] ++ u.map abToTape) ++
          [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
      Fr1TASS.step_of_write rfl
    have h4 : markedCopyFr1TASS.Step
        ⟨.s2, abToTape .b :: (v.map abToTape ++ [⊥] ++ u.map abToTape ++
          [(CopyAlpha.hash : WithBot CopyAlpha)])⟩
        ⟨.M, v.map abToTape ++ [⊥] ++ u.map abToTape ++
          [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
      Fr1TASS.step_of_erase rfl
    have h5 := copy_skip_ab .M (fun y => by cases y <;> rfl) v
      ([⊥] ++ u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)])
    have h6 : markedCopyFr1TASS.Step
        ⟨.M, ⊥ :: (u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++ v.map abToTape)⟩
        ⟨.s3, u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: v.map abToTape ++ [⊥]⟩ := by
      simpa [List.append_assoc] using
        (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (q := .M) (q' := .s3) (a := ⊥) (b := ⊥)
          (rest := u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++ v.map abToTape) rfl)
    have s1 := Relation.ReflTransGen.head h1
      (by simpa [List.cons_append, List.append_assoc] using h2)
    have s2 := s1.tail (by simpa [List.cons_append, List.append_assoc] using h3)
    have s3 := s2.tail (by simpa [List.cons_append, List.append_assoc] using h4)
    have s4 := s3.trans (by simpa [List.cons_append, List.append_assoc] using h5)
    exact s4.tail (by simpa [List.cons_append, List.append_assoc] using h6)

private theorem copy_accepts_ww (w : List AB) (qStart : CopyState)
    (hq : qStart = .S ∨ qStart = .s3) :
    ∃ v, markedCopyFr1TASS.Steps
      ⟨qStart, w.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: w.map abToTape ++ [⊥]⟩
      ⟨.Halt, v⟩ := by
  induction w generalizing qStart with
  | nil =>
    have h1 : markedCopyFr1TASS.Step ⟨qStart, [(CopyAlpha.hash : WithBot CopyAlpha), ⊥]⟩
        ⟨.s4, [⊥, (CopyAlpha.hash : WithBot CopyAlpha)]⟩ := by
      rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_write rfl
    have h2 : markedCopyFr1TASS.Step ⟨.s4, [⊥, (CopyAlpha.hash : WithBot CopyAlpha)]⟩
        ⟨.Halt, [(CopyAlpha.hash : WithBot CopyAlpha), ⊥]⟩ :=
      Fr1TASS.step_of_write rfl
    exact ⟨[(CopyAlpha.hash : WithBot CopyAlpha), ⊥],
      Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)⟩
  | cons x xs ih =>
    have hround := copy_round_steps qStart hq x xs xs
    obtain ⟨v, hv⟩ := ih .s3 (Or.inr rfl)
    exact ⟨v, hround.trans hv⟩

private theorem copy_split_eq (p₁ q₁ p₂ q₂ : List AB)
    (heq : p₁.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: q₁.map abToTape =
      p₂.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: q₂.map abToTape) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, List.map_injective_iff.mpr (fun x y h => by
        cases x <;> cases y <;> simp [abToTape, abToCopy] at h ⊢) heq⟩
    | cons p₂h p₂t => cases p₂h <;> simp [abToTape, abToCopy] at heq
  | cons p₁h p₁t ihp =>
    cases p₂ with
    | nil => cases p₁h <;> simp [abToTape, abToCopy] at heq
    | cons p₂h p₂t =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      have hhd : p₁h = p₂h := by
        cases p₁h <;> cases p₂h <;> simp [abToTape, abToCopy] at heq ⊢
      obtain ⟨htl, hqeq⟩ := ihp p₂t heq.2
      exact ⟨by rw [hhd, htl], hqeq⟩

private theorem copy_sound_loop (tape : List (WithBot CopyAlpha))
    (hno : ∀ y ∈ tape, y ≠ ⊥) :
    ∀ qStart, (qStart = .S ∨ qStart = .s3) →
      (∃ v, markedCopyFr1TASS.Steps ⟨qStart, tape ++ [⊥]⟩ ⟨.Halt, v⟩) →
      ∃ w : List AB,
        tape = w.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: w.map abToTape := by
  induction hn : tape.length using Nat.strong_induction_on generalizing tape with
  | ind n ih =>
    intro qStart hq ⟨v, hst⟩
    have split_hash : ∀ (l : List (WithBot CopyAlpha)), (∀ y ∈ l, y ≠ ⊥) →
        (∃ u : List AB, l = u.map abToTape) ∨
        (∃ (u : List AB) (r : List (WithBot CopyAlpha)),
          l = u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: r ∧
            ∀ y ∈ r, y ≠ ⊥) := by
      intro l hl
      induction l with
      | nil => exact Or.inl ⟨[], rfl⟩
      | cons y ys ihl =>
        have hy := hl y (List.mem_cons_self ..)
        have hys : ∀ z ∈ ys, z ≠ ⊥ := fun z hz => hl z (List.mem_cons_of_mem _ hz)
        cases y with
        | bot => exact absurd rfl hy
        | coe c =>
          cases c with
          | hash => exact Or.inr ⟨[], ys, rfl, hys⟩
          | a =>
            rcases ihl hys with ⟨u, rfl⟩ | ⟨u, r, rfl, hr⟩
            · exact Or.inl ⟨.a :: u, rfl⟩
            · exact Or.inr ⟨.a :: u, r, rfl, hr⟩
          | b =>
            rcases ihl hys with ⟨u, rfl⟩ | ⟨u, r, rfl, hr⟩
            · exact Or.inl ⟨.b :: u, rfl⟩
            · exact Or.inr ⟨.b :: u, r, rfl, hr⟩
    have stuck_scan : ∀ (q : CopyState),
        (∀ x : AB, markedCopyFr1TASS.delta q (abToTape x) = some (q, some (abToTape x))) →
        markedCopyFr1TASS.delta q ⊥ = none → q ≠ .Halt →
        ∀ (u : List AB) (suf : List (WithBot CopyAlpha))
          (c : Fr1TASS.Config CopyState (WithBot CopyAlpha)),
          markedCopyFr1TASS.Steps ⟨q, u.map abToTape ++ ⊥ :: suf⟩ c → c.state ≠ .Halt := by
      intro q hloop hbot hne u
      induction u with
      | nil =>
        intro suf c hsteps
        rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c₁, hs1, _⟩
        · exact hne
        · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, hbot] at hs1
      | cons x xs ihu =>
        intro suf c hsteps
        rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c₁, hs1, hr1⟩
        · exact hne
        · have hstep : markedCopyFr1TASS.Step ⟨q, abToTape x :: (xs.map abToTape ++ ⊥ :: suf)⟩
              ⟨q, xs.map abToTape ++ ⊥ :: (suf ++ [abToTape x])⟩ := by
            simpa [List.append_assoc] using
              (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (h := hloop x)
                (rest := xs.map abToTape ++ ⊥ :: suf))
          have hc₁ := Fr1TASS.step_deterministic hs1 hstep
          subst hc₁
          exact ihu (suf ++ [abToTape x]) c hr1
    have advance_skip : ∀ (q : CopyState),
        (∀ x : AB, markedCopyFr1TASS.delta q (abToTape x) = some (q, some (abToTape x))) →
        q ≠ .Halt →
        ∀ (u : List AB) (tail : List (WithBot CopyAlpha)),
          markedCopyFr1TASS.Steps ⟨q, u.map abToTape ++ tail⟩ ⟨.Halt, v⟩ →
          markedCopyFr1TASS.Steps ⟨q, tail ++ u.map abToTape⟩ ⟨.Halt, v⟩ := by
      intro q hloop hne u
      induction u with
      | nil => intro tail h; simpa using h
      | cons x xs ihu =>
        intro tail h
        rcases Relation.ReflTransGen.cases_head h with heq | ⟨c₁, hs1, hr1⟩
        · exact absurd (congrArg Fr1TASS.Config.state heq) hne
        · have hstep : markedCopyFr1TASS.Step ⟨q, abToTape x :: (xs.map abToTape ++ tail)⟩
              ⟨q, xs.map abToTape ++ (tail ++ [abToTape x])⟩ := by
            simpa [List.append_assoc] using
              (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (h := hloop x)
                (rest := xs.map abToTape ++ tail))
          have hc₁ := Fr1TASS.step_deterministic hs1 hstep
          subst hc₁
          simpa [List.map_cons, List.cons_append, List.append_assoc] using
            ihu (tail ++ [abToTape x]) hr1
    have advance_step : ∀ {q₀ : CopyState} {t₀ : List (WithBot CopyAlpha)}
        {c₁ : Fr1TASS.Config CopyState (WithBot CopyAlpha)},
        q₀ ≠ .Halt → markedCopyFr1TASS.Step ⟨q₀, t₀⟩ c₁ →
        markedCopyFr1TASS.Steps ⟨q₀, t₀⟩ ⟨.Halt, v⟩ → markedCopyFr1TASS.Steps c₁ ⟨.Halt, v⟩ := by
      intro q₀ t₀ c₁ hne hs hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c', hs', hr'⟩
      · exact absurd (congrArg Fr1TASS.Config.state heq) hne
      · exact (Fr1TASS.step_deterministic hs' hs) ▸ hr'
    have hq_ne : qStart ≠ .Halt := by rcases hq with rfl | rfl <;> decide
    cases tape with
    | nil =>
      rcases Relation.ReflTransGen.cases_head hst with heq | ⟨c₁, hs1, _⟩
      · exact absurd (congrArg Fr1TASS.Config.state heq) hq_ne
      · rcases hq with rfl | rfl <;>
          simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs1
    | cons y rest =>
      have hy := hno y (List.mem_cons_self ..)
      have hrest : ∀ z ∈ rest, z ≠ ⊥ := fun z hz => hno z (List.mem_cons_of_mem _ hz)
      cases y with
      | bot => exact absurd rfl hy
      | coe c =>
        cases c with
        | hash =>
          have hs1 : markedCopyFr1TASS.Step ⟨qStart, (CopyAlpha.hash : WithBot CopyAlpha) ::
              (rest ++ [⊥])⟩ ⟨.s4, (rest ++ [⊥]) ++ [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ := by
            rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_write rfl
          have hst1 := advance_step hq_ne hs1 hst
          cases rest with
          | nil => exact ⟨[], rfl⟩
          | cons z zs =>
            have hz := hrest z (List.mem_cons_self ..)
            rcases Relation.ReflTransGen.cases_head hst1 with heq | ⟨c₂, hs2, _⟩
            · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
            · cases z with
              | bot => exact absurd rfl hz
              | coe zc =>
                cases zc <;> simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
        | a =>
          have hs1 : markedCopyFr1TASS.Step ⟨qStart, abToTape .a :: (rest ++ [⊥])⟩
              ⟨.A, rest ++ [⊥]⟩ := by
            rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_erase rfl
          have hst1 := advance_step hq_ne hs1 hst
          rcases split_hash rest hrest with ⟨u, rfl⟩ | ⟨u, r, rfl, hr⟩
          · exact absurd rfl (stuck_scan .A (fun x => by cases x <;> rfl) rfl (by decide) u []
              ⟨.Halt, v⟩ hst1)
          · have hst2 := advance_skip .A (fun x => by cases x <;> rfl) (by decide) u
              ((CopyAlpha.hash : WithBot CopyAlpha) :: r ++ [⊥])
              (by simpa [List.append_assoc] using hst1)
            have hs3 : markedCopyFr1TASS.Step
                ⟨.A, (CopyAlpha.hash : WithBot CopyAlpha) :: (r ++ [⊥] ++ u.map abToTape)⟩
                ⟨.s1, (r ++ [⊥] ++ u.map abToTape) ++ [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
              Fr1TASS.step_of_write rfl
            have hst3 := advance_step (by decide) hs3
              (by simpa [List.cons_append, List.append_assoc] using hst2)
            cases r with
            | nil =>
              rcases Relation.ReflTransGen.cases_head hst3 with heq | ⟨c₂, hs2, _⟩
              · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
              · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
            | cons z zs =>
              have hz := hr z (List.mem_cons_self ..)
              have hzs : ∀ t ∈ zs, t ≠ ⊥ := fun t ht => hr t (List.mem_cons_of_mem _ ht)
              cases z with
              | bot => exact absurd rfl hz
              | coe zc =>
                cases zc with
                | hash | b =>
                  rcases Relation.ReflTransGen.cases_head hst3 with heq | ⟨c₂, hs2, _⟩
                  · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
                  · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
                | a =>
                  have hs4 : markedCopyFr1TASS.Step
                      ⟨.s1, abToTape .a :: (zs ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)])⟩
                      ⟨.M, zs ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
                    Fr1TASS.step_of_erase rfl
                  have hst4 := advance_step (by decide) hs4
                    (by simpa [abToTape, abToCopy, List.cons_append, List.append_assoc] using hst3)
                  rcases split_hash zs hzs with ⟨v', rfl⟩ | ⟨v', r', rfl, _⟩
                  · have hst5 := advance_skip .M (fun x => by cases x <;> rfl) (by decide) v'
                      ([⊥] ++ u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)])
                      (by simpa [List.append_assoc] using hst4)
                    have hs6 : markedCopyFr1TASS.Step
                        ⟨.M, ⊥ :: (u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++
                          v'.map abToTape)⟩
                        ⟨.s3, (u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
                          v'.map abToTape) ++ [⊥]⟩ := by
                      simpa [List.append_assoc] using
                        (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (q := .M) (q' := .s3)
                          (a := ⊥) (b := ⊥)
                          (rest := u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++
                            v'.map abToTape) rfl)
                    have hst6 := advance_step (by decide) hs6
                      (by simpa [List.cons_append, List.append_assoc] using hst5)
                    let tape' := u.map abToTape ++
                      (CopyAlpha.hash : WithBot CopyAlpha) :: v'.map abToTape
                    have hlen' : tape'.length < n := by
                      rw [← hn]; simp [tape', List.length_append]; omega
                    have hno' : ∀ t ∈ tape', t ≠ ⊥ := by
                      intro t ht
                      simp only [tape', List.mem_append, List.mem_cons, List.mem_map] at ht
                      rcases ht with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
                        exact WithBot.coe_ne_bot
                    obtain ⟨w', hw'⟩ :=
                      ih tape'.length hlen' tape' hno' rfl .s3 (Or.inr rfl) ⟨v, hst6⟩
                    obtain ⟨huw, hvw⟩ := copy_split_eq u v' w' w' hw'
                    subst huw hvw
                    exact ⟨.a :: v', by simp [abToTape, abToCopy]⟩
                  · have hst5 := advance_skip .M (fun x => by cases x <;> rfl) (by decide) v'
                      ((CopyAlpha.hash : WithBot CopyAlpha) :: r' ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)])
                      (by simpa [List.append_assoc] using hst4)
                    rcases Relation.ReflTransGen.cases_head hst5 with heq | ⟨c₂, hs2, _⟩
                    · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
                    · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
        | b =>
          have hs1 : markedCopyFr1TASS.Step ⟨qStart, abToTape .b :: (rest ++ [⊥])⟩
              ⟨.B, rest ++ [⊥]⟩ := by
            rcases hq with rfl | rfl <;> exact Fr1TASS.step_of_erase rfl
          have hst1 := advance_step hq_ne hs1 hst
          rcases split_hash rest hrest with ⟨u, rfl⟩ | ⟨u, r, rfl, hr⟩
          · exact absurd rfl (stuck_scan .B (fun x => by cases x <;> rfl) rfl (by decide) u []
              ⟨.Halt, v⟩ hst1)
          · have hst2 := advance_skip .B (fun x => by cases x <;> rfl) (by decide) u
              ((CopyAlpha.hash : WithBot CopyAlpha) :: r ++ [⊥])
              (by simpa [List.append_assoc] using hst1)
            have hs3 : markedCopyFr1TASS.Step
                ⟨.B, (CopyAlpha.hash : WithBot CopyAlpha) :: (r ++ [⊥] ++ u.map abToTape)⟩
                ⟨.s2, (r ++ [⊥] ++ u.map abToTape) ++ [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
              Fr1TASS.step_of_write rfl
            have hst3 := advance_step (by decide) hs3
              (by simpa [List.cons_append, List.append_assoc] using hst2)
            cases r with
            | nil =>
              rcases Relation.ReflTransGen.cases_head hst3 with heq | ⟨c₂, hs2, _⟩
              · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
              · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
            | cons z zs =>
              have hz := hr z (List.mem_cons_self ..)
              have hzs : ∀ t ∈ zs, t ≠ ⊥ := fun t ht => hr t (List.mem_cons_of_mem _ ht)
              cases z with
              | bot => exact absurd rfl hz
              | coe zc =>
                cases zc with
                | hash | a =>
                  rcases Relation.ReflTransGen.cases_head hst3 with heq | ⟨c₂, hs2, _⟩
                  · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
                  · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2
                | b =>
                  have hs4 : markedCopyFr1TASS.Step
                      ⟨.s2, abToTape .b :: (zs ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)])⟩
                      ⟨.M, zs ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)]⟩ :=
                    Fr1TASS.step_of_erase rfl
                  have hst4 := advance_step (by decide) hs4
                    (by simpa [abToTape, abToCopy, List.cons_append, List.append_assoc] using hst3)
                  rcases split_hash zs hzs with ⟨v', rfl⟩ | ⟨v', r', rfl, _⟩
                  · have hst5 := advance_skip .M (fun x => by cases x <;> rfl) (by decide) v'
                      ([⊥] ++ u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)])
                      (by simpa [List.append_assoc] using hst4)
                    have hs6 : markedCopyFr1TASS.Step
                        ⟨.M, ⊥ :: (u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++
                          v'.map abToTape)⟩
                        ⟨.s3, (u.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) ::
                          v'.map abToTape) ++ [⊥]⟩ := by
                      simpa [List.append_assoc] using
                        (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (q := .M) (q' := .s3)
                          (a := ⊥) (b := ⊥)
                          (rest := u.map abToTape ++ [(CopyAlpha.hash : WithBot CopyAlpha)] ++
                            v'.map abToTape) rfl)
                    have hst6 := advance_step (by decide) hs6
                      (by simpa [List.cons_append, List.append_assoc] using hst5)
                    let tape' := u.map abToTape ++
                      (CopyAlpha.hash : WithBot CopyAlpha) :: v'.map abToTape
                    have hlen' : tape'.length < n := by
                      rw [← hn]; simp [tape', List.length_append]; omega
                    have hno' : ∀ t ∈ tape', t ≠ ⊥ := by
                      intro t ht
                      simp only [tape', List.mem_append, List.mem_cons, List.mem_map] at ht
                      rcases ht with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
                        exact WithBot.coe_ne_bot
                    obtain ⟨w', hw'⟩ :=
                      ih tape'.length hlen' tape' hno' rfl .s3 (Or.inr rfl) ⟨v, hst6⟩
                    obtain ⟨huw, hvw⟩ := copy_split_eq u v' w' w' hw'
                    subst huw hvw
                    exact ⟨.b :: v', by simp [abToTape, abToCopy]⟩
                  · have hst5 := advance_skip .M (fun x => by cases x <;> rfl) (by decide) v'
                      ((CopyAlpha.hash : WithBot CopyAlpha) :: r' ++ [⊥] ++ u.map abToTape ++
                        [(CopyAlpha.hash : WithBot CopyAlpha)])
                      (by simpa [List.append_assoc] using hst4)
                    rcases Relation.ReflTransGen.cases_head hst5 with heq | ⟨c₂, hs2, _⟩
                    · exact absurd (congrArg Fr1TASS.Config.state heq) (by intro h; cases h)
                    · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs2

/-- **Example 2 (`main.tex:247-329`, Fig. `fig:ww`)**: The 10-state Fr1TASS `markedCopyFr1TASS`
accepts exactly the marked copy language `{#w#w | w ∈ {a, b}^*}`. -/
theorem markedCopyFr1TASS_langAS : markedCopyFr1TASS.langAS = langMarkedCopy := by
  refine Language.ext fun u => ?_
  rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  change (u = [] ∧ false = true) ∨ _ ↔ _
  cases u with
  | nil =>
    simp only [true_and, reduceCtorEq, false_or]
    constructor
    · rintro ⟨qf, hqf, v, hst⟩
      rw [Fr1TASS.initial_eq, List.map_nil, Fr1TASS.steps_nil_iff] at hst
      rcases Fr1TASS.Config.mk.inj hst with ⟨hq0, _⟩
      have hqfH : qf = .Halt := Set.mem_singleton_iff.mp hqf
      rw [hqfH] at hq0
      exact absurd hq0 (by decide)
    · rintro ⟨w, hw⟩
      simp at hw
  | cons c rest =>
    simp only [List.cons_ne_nil, false_and, false_or]
    constructor
    · rintro ⟨qf, hqf, v, hst⟩
      have hqfH : qf = .Halt := Set.mem_singleton_iff.mp hqf
      subst hqfH
      rcases Relation.ReflTransGen.cases_head hst with heq | ⟨c₁, hs1, hr1⟩
      · have hq : CopyState.I = .Halt := congrArg Fr1TASS.Config.state heq
        exact absurd hq (by decide)
      · cases c with
        | a | b =>
          simp [Fr1TASS.step_iff, Fr1TASS.initial_eq, Fr1TASS.step?_cons, markedCopyFr1TASS] at hs1
        | hash =>
          have hstep1 : markedCopyFr1TASS.Step (markedCopyFr1TASS.initial (.hash :: rest))
              ⟨.S, rest.map (WithBot.some : CopyAlpha → WithBot CopyAlpha) ++ [⊥]⟩ :=
            Fr1TASS.step_of_write rfl
          have hc₁ := Fr1TASS.step_deterministic hs1 hstep1
          subst hc₁
          have hno : ∀ y ∈ rest.map (WithBot.some : CopyAlpha → WithBot CopyAlpha), y ≠ ⊥ := by
            intro y hy
            rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
            exact WithBot.coe_ne_bot
          obtain ⟨w, hw⟩ := copy_sound_loop (rest.map WithBot.some) hno .S (Or.inl rfl) ⟨v, hr1⟩
          have hw_eq : rest = w.map abToCopy ++ .hash :: w.map abToCopy := by
            apply List.map_injective_iff.mpr WithBot.coe_injective
            rw [hw]
            simp only [List.map_append, List.map_cons, List.map_map]
            rfl
          exact ⟨w, by rw [hw_eq, List.cons_append]⟩
    · rintro ⟨w, hw⟩
      rcases List.cons.inj hw with ⟨rfl, rfl⟩
      have hstep1 : markedCopyFr1TASS.Step
          (markedCopyFr1TASS.initial (.hash :: (w.map abToCopy ++ .hash :: w.map abToCopy)))
          ⟨.S, w.map abToTape ++
            (CopyAlpha.hash : WithBot CopyAlpha) :: w.map abToTape ++ [⊥]⟩ := by
        have hmap : (w.map abToCopy ++ .hash :: w.map abToCopy).map
            (WithBot.some : CopyAlpha → WithBot CopyAlpha) =
            w.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: w.map abToTape := by
          simp only [List.map_append, List.map_cons, List.map_map]
          rfl
        rw [Fr1TASS.initial_eq, List.map_cons, show markedCopyFr1TASS.start = .I from rfl,
          show markedCopyFr1TASS.embed .hash = (CopyAlpha.hash : WithBot CopyAlpha) from rfl,
          show List.map markedCopyFr1TASS.embed _ = _ from hmap]
        simpa [List.append_assoc] using
          (Fr1TASS.step_of_write (M := markedCopyFr1TASS) (q := .I) (q' := .S)
            (a := (CopyAlpha.hash : WithBot CopyAlpha)) (b := ⊥)
            (rest := w.map abToTape ++ (CopyAlpha.hash : WithBot CopyAlpha) :: w.map abToTape) rfl)
      obtain ⟨v, hv⟩ := copy_accepts_ww w .S (Or.inl rfl)
      exact ⟨.Halt, Set.mem_singleton _, v, Relation.ReflTransGen.head hstep1 hv⟩

theorem example2_markedCopy_isFr1TASSLang : IsFr1TASSLang langMarkedCopy := by
  rw [isFr1TASSLang_iff]
  exact ⟨WithBot CopyAlpha, CopyState, Finite.of_equiv (Option CopyAlpha) (Equiv.refl _),
    inferInstance, markedCopyFr1TASS, markedCopyFr1TASS_langAS⟩

end Papers.arxiv_2309_02753
