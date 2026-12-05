module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.AutomataEngine

import Mathlib.Tactic.Linarith

/-!
# First-Order Fibonacci Arithmetic Decision Procedure (Theorem 1)

Formalizes **Theorem 1** (`\label{one}`, Section 2, `main.tex:210-216`): a constructive decision
procedure and DFA compiler for first-order logical formulas involving natural numbers, equality,
comparisons, addition, and arbitrary finite automata predicates in Fibonacci (Zeckendorf)
representation.

## Main definitions

- `Papers.arxiv_2309_02765.FibFormula`, `Papers.arxiv_2309_02765.FibFormula.eval`: syntax and
  Tarski semantics of first-order logic over `(ℕ, +, <, =, automata)`.
- `Papers.arxiv_2309_02765.FibFormula.toDFA`: constructive compilation to a finite `CompDFA`.
- `Papers.arxiv_2309_02765.FibFormula.decideSentence`: decision procedure for closed formulas.

## Main results

- `Papers.arxiv_2309_02765.FibFormula.mem_toDFA_iff`,
  `Papers.arxiv_2309_02765.FibFormula.decideSentence_iff`: **Theorem 1**.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Elementary atomic DFAs for Fibonacci first-order logic -/

/-- Computable 3-state `CompDFA` for `IsZeckendorfWord`. -/
@[expose]
def zeckendorfCompDFA : CompDFA Bool :=
  CompDFA.ofFinDFA zeckendorfDFA

theorem mem_zeckendorfCompDFA_iff (w : List Bool) :
    w ∈ zeckendorfCompDFA.lang ↔ IsZeckendorfWord w := by
  rw [zeckendorfCompDFA, CompDFA.lang_ofFinDFA, mem_zeckendorfDFA_accepts_iff]

/-- Computable `CompDFA` checking that all `k` tracks of a word over `Fin k → Bool` are valid
Zeckendorf words. -/
@[expose]
def allZeckDFA (k : ℕ) : CompDFA (Fin k → Bool) :=
  CompDFA.iInterList ((List.finRange k).map (fun j ↦ zeckendorfCompDFA.comap (fun v ↦ v j)))

theorem mem_allZeckDFA_iff {k : ℕ} (w : List (Fin k → Bool)) :
    w ∈ (allZeckDFA k).lang ↔ ∀ j : Fin k, IsZeckendorfWord (w.map (· j)) := by
  rw [allZeckDFA, CompDFA.mem_iInterList]
  constructor
  · intro h j
    have hmem : zeckendorfCompDFA.comap (fun v : Fin k → Bool ↦ v j) ∈
        (List.finRange k).map (fun j ↦ zeckendorfCompDFA.comap (fun v ↦ v j)) :=
      List.mem_map_of_mem (List.mem_finRange j)
    have := h _ hmem
    rwa [CompDFA.mem_lang_comap, mem_zeckendorfCompDFA_iff] at this
  · intro h M hM
    rw [List.mem_map] at hM
    obtain ⟨j, _, rfl⟩ := hM
    rw [CompDFA.mem_lang_comap, mem_zeckendorfCompDFA_iff]
    exact h j

/-- 2-state `CompDFA` accepting equal-length binary pairs `(x, y)` with `x = y`. -/
@[expose]
def eqPairDFA : CompDFA (Bool × Bool) where
  numStates := 2
  start := 0
  step s p := if s.val = 0 ∧ p.1 = p.2 then 0 else 1
  accept s := decide (s.val = 0)

theorem mem_eqPairDFA_iff (w : List (Bool × Bool)) :
    w ∈ eqPairDFA.lang ↔ w.map Prod.fst = w.map Prod.snd := by
  let q0 : Fin eqPairDFA.numStates := ⟨0, by decide⟩
  let q1 : Fin eqPairDFA.numStates := ⟨1, by decide⟩
  have h1 : ∀ ws : List (Bool × Bool), eqPairDFA.toDFA.evalFrom q1 ws = q1 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons p ps ih => exact ih
  have h0 : ∀ ws : List (Bool × Bool),
      (eqPairDFA.toDFA.evalFrom q0 ws).val = 0 ↔ ws.map Prod.fst = ws.map Prod.snd := by
    intro ws
    induction ws with
    | nil => simp [q0]
    | cons p ps ih =>
      by_cases hp : p.1 = p.2
      · change (eqPairDFA.toDFA.evalFrom (if (0 : Fin 2).val = 0 ∧ p.1 = p.2 then q0 else q1)
            ps).val = 0 ↔ _
        simp [hp, ih]
      · change (eqPairDFA.toDFA.evalFrom (if (0 : Fin 2).val = 0 ∧ p.1 = p.2 then q0 else q1)
            ps).val = 0 ↔ _
        simp [hp, h1, q1]
  rw [CompDFA.mem_lang_iff, CompDFA.eval_eq_evalFrom_start]
  simpa [eqPairDFA, q0] using h0 w

/-- 3-state `CompDFA` accepting equal-length binary pairs `(x, y)` with `List.Lex (· < ·) x y`:
state `0` = equal so far, state `1` = `x < y` (accept), state `2` = `x > y` (reject). -/
@[expose]
def lexLtPairDFA : CompDFA (Bool × Bool) where
  numStates := 3
  start := 0
  step s p :=
    match s.val with
    | 0 => if p.1 = p.2 then 0 else if p.1 < p.2 then 1 else 2
    | 1 => 1
    | _ => 2
  accept s := decide (s.val = 1)

theorem mem_lexLtPairDFA_iff (w : List (Bool × Bool)) :
    w ∈ lexLtPairDFA.lang ↔ List.Lex (· < ·) (w.map Prod.fst) (w.map Prod.snd) := by
  let q0 : Fin lexLtPairDFA.numStates := ⟨0, by decide⟩
  let q1 : Fin lexLtPairDFA.numStates := ⟨1, by decide⟩
  let q2 : Fin lexLtPairDFA.numStates := ⟨2, by decide⟩
  have h1 : ∀ ws : List (Bool × Bool), lexLtPairDFA.toDFA.evalFrom q1 ws = q1 := by
    intro ws; induction ws with
    | nil => rfl
    | cons p ps ih => exact ih
  have h2 : ∀ ws : List (Bool × Bool), lexLtPairDFA.toDFA.evalFrom q2 ws = q2 := by
    intro ws; induction ws with
    | nil => rfl
    | cons p ps ih => exact ih
  have h0 : ∀ ws : List (Bool × Bool),
      (lexLtPairDFA.toDFA.evalFrom q0 ws).val = 1 ↔
        List.Lex (· < ·) (ws.map Prod.fst) (ws.map Prod.snd) := by
    intro ws
    induction ws with
    | nil => simp [q0]
    | cons p ps ih =>
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · change (lexLtPairDFA.toDFA.evalFrom q0 ps).val = 1 ↔ _
        simpa [List.lex_cons_iff] using ih
      · change (lexLtPairDFA.toDFA.evalFrom q1 ps).val = 1 ↔ _
        simp only [h1, q1, List.map_cons, true_iff]
        exact List.Lex.rel (by decide)
      · change (lexLtPairDFA.toDFA.evalFrom q2 ps).val = 1 ↔ _
        simp only [h2, q2, List.map_cons, OfNat.ofNat_ne_one, false_iff]
        intro h
        cases h with
        | rel hlt => exact (by decide : ¬ (true < false)) hlt
      · change (lexLtPairDFA.toDFA.evalFrom q0 ps).val = 1 ↔ _
        simpa [List.lex_cons_iff] using ih
  rw [CompDFA.mem_lang_iff, CompDFA.eval_eq_evalFrom_start]
  simpa [lexLtPairDFA, q0] using h0 w

/-- Computable equivalence from `Option (FibCarry M)` to `Fin ((6 * M + 1) * (6 * M + 1) + 1)`. -/
@[expose]
def fibCarryEquiv (M : ℕ) : Option (FibCarry M) ≃ Fin ((6 * M + 1) * (6 * M + 1) + 1) where
  toFun
    | none => ⟨(6 * M + 1) * (6 * M + 1), by omega⟩
    | some c =>
      let a : ℕ := (c.val + 3 * (M : ℤ)).toNat
      let b : ℕ := (c.shift + 3 * (M : ℤ)).toNat
      have ha : a < 6 * M + 1 := by
        have := abs_le.mp c.abs_val_le
        omega
      have hb : b < 6 * M + 1 := by
        have := abs_le.mp c.abs_shift_le
        omega
      ⟨a * (6 * M + 1) + b, by nlinarith⟩
  invFun k :=
    if hk : k.val < (6 * M + 1) * (6 * M + 1) then
      let a := k.val / (6 * M + 1)
      let b := k.val % (6 * M + 1)
      have ha : a < 6 * M + 1 := Nat.div_lt_of_lt_mul hk
      have hb : b < 6 * M + 1 := Nat.mod_lt _ (by omega)
      have ha' : (a : ℤ) < 6 * (M : ℤ) + 1 := by exact_mod_cast ha
      have hb' : (b : ℤ) < 6 * (M : ℤ) + 1 := by exact_mod_cast hb
      some ⟨(a : ℤ) - 3 * (M : ℤ), (b : ℤ) - 3 * (M : ℤ),
        abs_le.mpr ⟨by linarith [Int.natCast_nonneg a], by linarith⟩,
        abs_le.mpr ⟨by linarith [Int.natCast_nonneg b], by linarith⟩⟩
    else
      none
  left_inv s := by
    cases s with
    | none => simp
    | some c =>
      dsimp only
      have hv := abs_le.mp c.abs_val_le
      have hs := abs_le.mp c.abs_shift_le
      set a := (c.val + 3 * (M : ℤ)).toNat
      set b := (c.shift + 3 * (M : ℤ)).toNat
      have ha : a < 6 * M + 1 := by omega
      have hb : b < 6 * M + 1 := by omega
      have hlt : a * (6 * M + 1) + b < (6 * M + 1) * (6 * M + 1) := by nlinarith
      split_ifs with hk
      · congr 1
        have hdiv : (a * (6 * M + 1) + b) / (6 * M + 1) = a := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
        have hmod : (a * (6 * M + 1) + b) % (6 * M + 1) = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        ext
        · change (((a * (6 * M + 1) + b) / (6 * M + 1) : ℕ) : ℤ) - 3 * (M : ℤ) = c.val
          rw [hdiv]; omega
        · change (((a * (6 * M + 1) + b) % (6 * M + 1) : ℕ) : ℤ) - 3 * (M : ℤ) = c.shift
          rw [hmod]; omega
      · exact False.elim (hk hlt)
  right_inv k := by
    dsimp only
    by_cases hk : k.val < (6 * M + 1) * (6 * M + 1)
    · simp only [hk, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have h1 : (((k.val / (6 * M + 1) : ℕ) : ℤ) - 3 * (M : ℤ) + 3 * (M : ℤ)).toNat =
          k.val / (6 * M + 1) := by
        rw [sub_add_cancel]; exact Int.toNat_natCast _
      have h2 : (((k.val % (6 * M + 1) : ℕ) : ℤ) - 3 * (M : ℤ) + 3 * (M : ℤ)).toNat =
          k.val % (6 * M + 1) := by
        rw [sub_add_cancel]; exact Int.toNat_natCast _
      simp only [h1, h2]
      have := Nat.div_add_mod k.val (6 * M + 1)
      linarith
    · simp only [hk, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have := k.isLt
      omega

/-- Computable `CompDFA` version of `fibZeroSumDFA M`. -/
@[expose]
def fibZeroSumCompDFA (M : ℕ) : CompDFA ℤ :=
  CompDFA.ofEquiv (fibCarryEquiv M) (fibZeroSumDFA M)

theorem mem_fibZeroSumCompDFA_iff {M : ℕ} {w : List ℤ} (hbd : ∀ d ∈ w, |d| ≤ (M : ℤ)) :
    w ∈ (fibZeroSumCompDFA M).lang ↔ fibValℤ w = 0 := by
  rw [fibZeroSumCompDFA, CompDFA.lang_ofEquiv, mem_fibZeroSumDFA_accepts_iff hbd]

/-- Computable `CompDFA` version of `fcanonDFA`. -/
@[expose]
def fcanonCompDFA : CompDFA (Bool × Bool) :=
  ((fibZeroSumCompDFA 1).comap boolPairDiff).inter (zeckendorfCompDFA.comap Prod.snd)

theorem mem_fcanonCompDFA_iff (w : List (Bool × Bool)) :
    w ∈ fcanonCompDFA.lang ↔
      fibVal (w.map Prod.fst) = fibVal (w.map Prod.snd) ∧ IsZeckendorfWord (w.map Prod.snd) := by
  rw [fcanonCompDFA, CompDFA.lang_inter, Language.mem_inf, CompDFA.mem_lang_comap,
    CompDFA.mem_lang_comap, mem_zeckendorfCompDFA_iff]
  have hbd : ∀ d ∈ w.map boolPairDiff, |d| ≤ (1 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> decide
  rw [mem_fibZeroSumCompDFA_iff hbd]
  have hsub : fibValℤ (w.map boolPairDiff) =
      (fibVal (w.map Prod.fst) : ℤ) - (fibVal (w.map Prod.snd) : ℤ) := by
    have hmap : w.map boolPairDiff =
        List.zipWith (· - ·)
          ((w.map Prod.fst).map (fun b ↦ if b then (1 : ℤ) else 0))
          ((w.map Prod.snd).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      clear hbd
      induction w with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap, fibValℤ_zipWith_sub (by simp), fibValℤ_map_bool, fibValℤ_map_bool]
  rw [hsub]
  constructor
  · rintro ⟨h0, hzk⟩; exact ⟨by omega, hzk⟩
  · rintro ⟨heq, hzk⟩; exact ⟨by omega, hzk⟩

/-- Computable `CompDFA` version of `fibAddDFA`. -/
@[expose]
def fibAddCompDFA : CompDFA (Bool × Bool × Bool) :=
  ((fibZeroSumCompDFA 2).comap boolTripleAddDiff).inter
    ((zeckendorfCompDFA.comap Prod.fst).inter
      ((zeckendorfCompDFA.comap (fun p ↦ p.2.1)).inter
        (zeckendorfCompDFA.comap (fun p ↦ p.2.2))))

theorem mem_fibAddCompDFA_iff (w : List (Bool × Bool × Bool)) :
    w ∈ fibAddCompDFA.lang ↔
      fibVal (w.map Prod.fst) + fibVal (w.map (fun p ↦ p.2.1)) =
        fibVal (w.map (fun p ↦ p.2.2)) ∧
      IsZeckendorfWord (w.map Prod.fst) ∧
      IsZeckendorfWord (w.map (fun p ↦ p.2.1)) ∧
      IsZeckendorfWord (w.map (fun p ↦ p.2.2)) := by
  simp only [fibAddCompDFA, CompDFA.lang_inter, Language.mem_inf, CompDFA.mem_lang_comap,
    mem_zeckendorfCompDFA_iff]
  have hbd : ∀ d ∈ w.map boolTripleAddDiff, |d| ≤ (2 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> cases c <;> decide
  rw [mem_fibZeroSumCompDFA_iff hbd]
  have hsum : fibValℤ (w.map boolTripleAddDiff) =
      (fibVal (w.map Prod.fst) : ℤ) + (fibVal (w.map (fun p ↦ p.2.1)) : ℤ) -
        (fibVal (w.map (fun p ↦ p.2.2)) : ℤ) := by
    have hmap : w.map boolTripleAddDiff =
        List.zipWith (· - ·)
          (List.zipWith (· + ·)
            ((w.map Prod.fst).map (fun b ↦ if b then (1 : ℤ) else 0))
            ((w.map (fun p ↦ p.2.1)).map (fun b ↦ if b then (1 : ℤ) else 0)))
          ((w.map (fun p ↦ p.2.2)).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      clear hbd
      induction w with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap, fibValℤ_zipWith_sub (by simp), fibValℤ_zipWith_add (by simp),
      fibValℤ_map_bool, fibValℤ_map_bool, fibValℤ_map_bool]
  rw [hsum]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩
  · rintro ⟨heq, h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩

/-! ## Theorem 1: First-order logic over Fibonacci representations -/

/-- First-order logical formulas with `k` free natural-number variables involving equality,
comparisons, addition, and arbitrary finite automata predicates (Theorem 1, `main.tex:210-216`). -/
inductive FibFormula : ℕ → Type
  /-- Logical truth `⊤`. -/
  | tru {k : ℕ} : FibFormula k
  /-- Equality `x_i = x_j`. -/
  | eq {k : ℕ} (i j : Fin k) : FibFormula k
  /-- Strict comparison `x_i < x_j`. -/
  | lt {k : ℕ} (i j : Fin k) : FibFormula k
  /-- Addition relation `x_i + x_j = x_l`. -/
  | add {k : ℕ} (i j l : Fin k) : FibFormula k
  /-- Automaton predicate: `M` accepts a zero-padded Zeckendorf tuple for `(x_{vars 0}, ...)`. -/
  | auto {k m : ℕ} (M : CompDFA (Fin m → Bool)) (vars : Fin m → Fin k) : FibFormula k
  /-- Logical negation `¬ φ`. -/
  | not {k : ℕ} (φ : FibFormula k) : FibFormula k
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and {k : ℕ} (φ ψ : FibFormula k) : FibFormula k
  /-- Existential quantification `∃ x : ℕ, φ(x, ...)`. -/
  | ex {k : ℕ} (φ : FibFormula (k + 1)) : FibFormula k

/-- Derived disjunction `φ ∨ ψ`. -/
@[expose]
def FibFormula.or {k : ℕ} (φ ψ : FibFormula k) : FibFormula k :=
  .not (.and (.not φ) (.not ψ))

/-- Derived implication `φ → ψ`. -/
@[expose]
def FibFormula.imp {k : ℕ} (φ ψ : FibFormula k) : FibFormula k :=
  .or (.not φ) ψ

/-- Derived universal quantification `∀ x : ℕ, φ(x, ...)`. -/
@[expose]
def FibFormula.all {k : ℕ} (φ : FibFormula (k + 1)) : FibFormula k :=
  .not (.ex (.not φ))

/-- Standard Tarski semantics of `FibFormula k` over `ℕ`. -/
@[expose]
def FibFormula.eval : ∀ {k : ℕ}, FibFormula k → (Fin k → ℕ) → Prop
  | _, .tru, _ => True
  | _, .eq i j, env => env i = env j
  | _, .lt i j, env => env i < env j
  | _, .add i j l, env => env i + env j = env l
  | _, .auto M vars, env =>
      ∃ w : List (Fin _ → Bool), w ∈ M.lang ∧
        ∀ r, IsZeckendorfWord (w.map (· r)) ∧ fibVal (w.map (· r)) = env (vars r)
  | _, .not φ, env => ¬ φ.eval env
  | _, .and φ ψ, env => φ.eval env ∧ ψ.eval env
  | _, .ex φ, env => ∃ n : ℕ, φ.eval (Fin.cons n env)

/-- Project out coordinate `0` of a `CompDFA (Fin (k + 1) → Bool)` into a
`CompNFA (Fin k → Bool)`. -/
@[expose]
def projectFirstNFA {k : ℕ} (M : CompDFA (Fin (k + 1) → Bool)) : CompNFA (Fin k → Bool) where
  numStates := M.numStates
  start q := decide (q = M.start)
  step q v q' :=
    decide (M.step q (Fin.cons false v) = q') || decide (M.step q (Fin.cons true v) = q')
  accept := M.accept

private theorem evalFrom_projectFirstNFA_iff {k : ℕ} (M : CompDFA (Fin (k + 1) → Bool))
    (s : Fin (projectFirstNFA M).numStates) (w : List (Fin k → Bool))
    (q : Fin (projectFirstNFA M).numStates) :
    (projectFirstNFA M).evalFrom (fun x ↦ decide (x = s)) w q = true ↔
      ∃ bs : List Bool, bs.length = w.length ∧
        M.toDFA.evalFrom s (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs w) = q := by
  induction w generalizing s with
  | nil =>
    simp only [CompNFA.evalFrom_nil, List.length_nil, List.length_eq_zero_iff]
    constructor
    · intro h
      rw [decide_eq_true_eq] at h
      exact ⟨[], rfl, h.symm⟩
    · rintro ⟨bs, rfl, hbs⟩
      exact decide_eq_true hbs.symm
  | cons v vs ih =>
    simp only [CompNFA.evalFrom_cons]
    rw [CompNFA.evalFrom_iff_exists_start]
    constructor
    · rintro ⟨q₁, hq₁, hrun⟩
      rw [CompNFA.stepPred_eq_true_iff] at hq₁
      obtain ⟨s', hs', hst⟩ := hq₁
      simp only [decide_eq_true_eq] at hs'
      subst hs'
      rw [ih q₁] at hrun
      obtain ⟨bs, hbs_len, hbs_run⟩ := hrun
      simp only [projectFirstNFA, Bool.or_eq_true, decide_eq_true_eq] at hst
      rcases hst with h0 | h1
      · refine ⟨false :: bs, by simp [hbs_len], ?_⟩
        rw [List.zipWith_cons_cons]
        change M.toDFA.evalFrom (M.step s' (Fin.cons false v))
          (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs vs) = q
        rwa [h0]
      · refine ⟨true :: bs, by simp [hbs_len], ?_⟩
        rw [List.zipWith_cons_cons]
        change M.toDFA.evalFrom (M.step s' (Fin.cons true v))
          (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs vs) = q
        rwa [h1]
    · rintro ⟨bs, hbs_len, hbs_run⟩
      cases bs with
      | nil => simp at hbs_len
      | cons b bs' =>
        rw [List.zipWith_cons_cons] at hbs_run
        let t : Fin (projectFirstNFA M).numStates := M.step s (Fin.cons b v)
        change M.toDFA.evalFrom t
          (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs' vs) = q at hbs_run
        refine ⟨t, ?_, ?_⟩
        · rw [CompNFA.stepPred_eq_true_iff]
          refine ⟨s, decide_eq_true rfl, ?_⟩
          cases b <;> simp [projectFirstNFA, t]
        · rw [ih]
          exact ⟨bs', by simpa using hbs_len, hbs_run⟩

/-- Exactness of `projectFirstNFA`: accepts `w` iff some equal-length first track `bs` combines
with `w` into a word in `M.lang`. -/
theorem mem_projectFirstNFA_iff {k : ℕ} (M : CompDFA (Fin (k + 1) → Bool))
    (w : List (Fin k → Bool)) :
    w ∈ (projectFirstNFA M).lang ↔
      ∃ bs : List Bool, bs.length = w.length ∧
        List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs w ∈ M.lang := by
  rw [CompNFA.mem_lang_iff]
  constructor
  · rintro ⟨q, hrun, hacc⟩
    obtain ⟨bs, hlen, hq⟩ := (evalFrom_projectFirstNFA_iff M M.start w q).mp hrun
    refine ⟨bs, hlen, ?_⟩
    change M.accept (M.toDFA.evalFrom M.start
      (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs w)) = true
    rw [hq]
    exact hacc
  · rintro ⟨bs, hlen, hmem⟩
    refine ⟨M.toDFA.eval (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs w), ?_, ?_⟩
    · exact (evalFrom_projectFirstNFA_iff M M.start w _).mpr ⟨bs, hlen, rfl⟩
    · exact hmem

/-- Constructive DFA compiler for `FibFormula k` (Theorem 1, `main.tex:210-216`). -/
@[expose]
def FibFormula.toDFA : ∀ {k : ℕ}, FibFormula k → CompDFA (Fin k → Bool)
  | k, .tru => allZeckDFA k
  | k, .eq i j => (allZeckDFA k).inter (eqPairDFA.comap (fun v ↦ (v i, v j)))
  | k, .lt i j => (allZeckDFA k).inter (lexLtPairDFA.comap (fun v ↦ (v i, v j)))
  | k, .add i j l => (allZeckDFA k).inter (fibAddCompDFA.comap (fun v ↦ (v i, (v j, v l))))
  | k, .auto M vars =>
      let M' := M.inter (allZeckDFA _)
      (allZeckDFA k).inter ((M'.zeroColCloseNFA.toCompDFA).comap (fun v r ↦ v (vars r)))
  | k, .not φ => (allZeckDFA k).inter φ.toDFA.compl
  | _, .and φ ψ => φ.toDFA.inter ψ.toDFA
  | k, .ex φ =>
      (allZeckDFA k).inter
        (((projectFirstNFA φ.toDFA).padLeftClosure (fun _ ↦ false)).toCompDFA)

/-- **Theorem 1 (DFA construction, `main.tex:210-216`)**:
For any first-order formula `φ` with `k` free variables, `φ.toDFA` accepts precisely those
zero-padded Zeckendorf tuples `(w_0, ..., w_{k-1})` whose Fibonacci values satisfy `φ`. -/
theorem FibFormula.mem_toDFA_iff :
    ∀ {k : ℕ} (φ : FibFormula k) (w : List (Fin k → Bool)),
      w ∈ φ.toDFA.lang ↔
        (∀ j : Fin k, IsZeckendorfWord (w.map (· j))) ∧
          φ.eval (fun j ↦ fibVal (w.map (· j)))
  | k, .tru, w => by
    simp [FibFormula.toDFA, FibFormula.eval, mem_allZeckDFA_iff]
  | k, .eq i j, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompDFA.mem_lang_comap, mem_eqPairDFA_iff, List.map_map, Function.comp_def, FibFormula.eval]
    refine and_congr_right fun hzk ↦ ?_
    have hi := hzk i
    have hj := hzk j
    constructor
    · intro h
      have := congrArg fibVal h
      simpa using this
    · intro h
      have heq := isPerfectNat_zeckendorf.2 _ hi _ hj h
      exact (equalUpToLeadingZeros_iff_eq_of_length_eq (by simp)).mp heq
  | k, .lt i j, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompDFA.mem_lang_comap, mem_lexLtPairDFA_iff, List.map_map, Function.comp_def,
      FibFormula.eval]
    refine and_congr_right fun hzk ↦ ?_
    exact (fibVal_lt_iff_lex_of_isZeckendorfWord (by simp) (hzk i) (hzk j)).symm
  | k, .add i j l, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompDFA.mem_lang_comap, mem_fibAddCompDFA_iff, List.map_map, Function.comp_def,
      FibFormula.eval]
    constructor
    · rintro ⟨hzk, heq, _, _, _⟩; exact ⟨hzk, heq⟩
    · rintro ⟨hzk, heq⟩; exact ⟨hzk, heq, hzk i, hzk j, hzk l⟩
  | k, .auto M vars, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompDFA.mem_lang_comap, CompNFA.lang_toCompDFA, CompDFA.mem_lang_zeroColCloseNFA_iff,
      FibFormula.eval]
    refine and_congr_right fun hzk ↦ ?_
    constructor
    · rintro ⟨w', hw', hstrip⟩
      refine ⟨w', hw'.1, fun r ↦ ⟨hw'.2 r, ?_⟩⟩
      have hEq := (stripAllZeroCols_eq_iff w' (w.map (fun v r ↦ v (vars r)))).mp hstrip r
      rw [List.map_map] at hEq
      exact fibVal_eq_of_equalUpToLeadingZeros hEq
    · rintro ⟨w', hw'M, hw'spec⟩
      refine ⟨w', ⟨hw'M, fun r ↦ (hw'spec r).1⟩, ?_⟩
      rw [stripAllZeroCols_eq_iff]
      intro r
      rw [List.map_map]
      exact isPerfectNat_zeckendorf.2 _ (hw'spec r).1 _ (hzk (vars r)) (hw'spec r).2
  | k, .not φ, w => by
    have ih := FibFormula.mem_toDFA_iff φ w
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompDFA.lang_compl, FibFormula.eval]
    tauto
  | k, .and φ ψ, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf,
      FibFormula.mem_toDFA_iff φ, FibFormula.mem_toDFA_iff ψ, FibFormula.eval]
    tauto
  | k, .ex φ, w => by
    simp only [FibFormula.toDFA, CompDFA.lang_inter, Language.mem_inf, mem_allZeckDFA_iff,
      CompNFA.lang_toCompDFA, CompNFA.mem_lang_padLeftClosure_iff, mem_projectFirstNFA_iff,
      FibFormula.eval]
    refine and_congr_right fun hzk ↦ ?_
    constructor
    · rintro ⟨m, bs, hbs_len, hmem⟩
      rw [FibFormula.mem_toDFA_iff φ] at hmem
      have hlen_w : bs.length = (List.replicate m (fun _ : Fin k ↦ false) ++ w).length := hbs_len
      have hmap0 : (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
          (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· 0) = bs := by
        apply List.ext_getElem (by simp [hlen_w])
        intro i hi1 hi2
        simp
      have hmapS : ∀ j : Fin k,
          (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
            (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· j.succ) =
            List.replicate m false ++ w.map (· j) := by
        intro j
        apply List.ext_getElem (by simp [hlen_w])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zipWith, Fin.cons_succ]
        by_cases hi : i < m
        · simp [List.getElem_append_left, hi]
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map]
          apply congrFun
          congr 1
          simp
      refine ⟨fibVal bs, ?_⟩
      have heval := hmem.2
      have hfun : (fun idx : Fin (k + 1) ↦
            fibVal ((List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
              (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· idx))) =
          Fin.cons (fibVal bs) (fun j : Fin k ↦ fibVal (w.map (· j))) := by
        ext idx
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · simp [hmap0]
        · simp [hmapS j]
      rwa [hfun] at heval
    · rintro ⟨n, hφ⟩
      let z := zeckendorfWord n
      let L := max z.length w.length
      let m := L - w.length
      let p := L - z.length
      let bs := List.replicate p false ++ z
      have hlen : bs.length = (List.replicate m (fun _ : Fin k ↦ false) ++ w).length := by
        simp only [bs, List.length_append, List.length_replicate, m, p, L]
        omega
      refine ⟨m, bs, hlen, ?_⟩
      rw [FibFormula.mem_toDFA_iff φ]
      have hmap0 : (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
          (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· 0) = bs := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp
      have hmapS : ∀ j : Fin k,
          (List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
            (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· j.succ) =
            List.replicate m false ++ w.map (· j) := by
        intro j
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zipWith, Fin.cons_succ]
        by_cases hi : i < m
        · simp [List.getElem_append_left, hi]
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map]
          apply congrFun
          congr 1
          simp
      constructor
      · intro idx
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · rw [hmap0]
          exact (isZeckendorfWord_replicate_false_append p z).mpr
            (isZeckendorfWord_zeckendorfWord n)
        · rw [hmapS j]
          exact (isZeckendorfWord_replicate_false_append m _).mpr (hzk j)
      · have hfun : (fun idx : Fin (k + 1) ↦
            fibVal ((List.zipWith (Fin.cons (α := fun _ ↦ Bool)) bs
              (List.replicate m (fun _ : Fin k ↦ false) ++ w)).map (· idx))) =
          Fin.cons n (fun j : Fin k ↦ fibVal (w.map (· j))) := by
          ext idx
          refine Fin.cases ?_ (fun j ↦ ?_) idx
          · simp [hmap0, bs, z]
          · simp [hmapS j]
        rwa [hfun]

/-- Constructive decision procedure for closed first-order formulas (`k = 0`) in Fibonacci
arithmetic (Theorem 1, `main.tex:210-216`). -/
@[expose]
def FibFormula.decideSentence (φ : FibFormula 0) : Bool :=
  φ.toDFA.accept φ.toDFA.start

/-- **Theorem 1 (decision procedure, `main.tex:210-216`)**:
`φ.decideSentence` returns `true` iff the closed formula `φ` holds in `ℕ`. -/
theorem FibFormula.decideSentence_iff (φ : FibFormula 0) :
    φ.decideSentence = true ↔ φ.eval Fin.elim0 := by
  have h := FibFormula.mem_toDFA_iff φ []
  have heq : (fun j : Fin 0 ↦ fibVal (([] : List (Fin 0 → Bool)).map (· j))) = Fin.elim0 := by
    ext j; exact Fin.elim0 j
  have hzk : ∀ j : Fin 0, IsZeckendorfWord (([] : List (Fin 0 → Bool)).map (· j)) :=
    fun j ↦ Fin.elim0 j
  simp only [heq, hzk] at h
  rw [CompDFA.mem_lang_nil_iff] at h
  simpa [FibFormula.decideSentence] using h

end Papers.arxiv_2309_02765
