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

public import Papers.arxiv_2309_02765.DecisionProcedure

import Mathlib.Tactic.FinCases

/-!
# Decision Algorithm for Completeness and Unambiguity (Theorem 3)

Formalizes **Theorem 3** (Section 3, `main.tex:301-323`): a constructive algorithm that, given a
finite DFA for any regular language `L ⊆ {0, 1}^*` (without assuming leading-zero closure),
decides whether `L` is complete and unambiguous as a Fibonacci numeration system for `ℕ`.

## Main definitions

- `Papers.arxiv_2309_02765.decideCompleteNat`,
  `Papers.arxiv_2309_02765.decideUnambiguousNat`,
  `Papers.arxiv_2309_02765.decidePerfectNat`: constructive completeness, unambiguity, and
  perfection decision algorithms.

## Main results

- `Papers.arxiv_2309_02765.decideCompleteNat_iff`,
  `Papers.arxiv_2309_02765.decideUnambiguousNat_iff`,
  `Papers.arxiv_2309_02765.decidePerfectNat_iff`: **Theorem 3**.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Theorem 3: Deciding completeness and unambiguity of regular languages -/

/-- State type encoding `(Option (Fin S), Option (FibCarry 1))` as `Fin ((S + 1) * C)` for
deciding completeness of an arbitrary regular language `M` (without assuming leading-zero
closure). -/
@[expose]
def optStateEquiv (S : ℕ) : Option (Fin S) ≃ Fin (S + 1) where
  toFun
    | none => ⟨S, by omega⟩
    | some q => ⟨q.val, by omega⟩
  invFun k := if h : k.val < S then some ⟨k.val, h⟩ else none
  left_inv s := by cases s <;> simp
  right_inv k := by
    by_cases h : k.val < S
    · simp [h]
    · apply Fin.ext; simp [h]; omega

/-- Decode a state index of `coveredShortNFA M` into `(om, oc)`. -/
@[expose]
def coveredDecode (M : CompDFA Bool)
    (q : Fin ((M.numStates + 1) * ((6 * 1 + 1) * (6 * 1 + 1) + 1))) :
    Option (Fin M.numStates) × Option (FibCarry 1) :=
  let p := finProdFinEquiv.symm q
  ((optStateEquiv M.numStates).symm p.1, (fibCarryEquiv 1).symm p.2)

/-- Product NFA over `Bool` accepting a word `y` iff there exists `x ∈ M.lang` with
`|x| ≤ |y|` and `[x]_F = [y]_F` (using `none` to represent `x = []` / leading-zero padding
before `x` starts, and `some s` after at least one symbol of `x` has been read). -/
@[expose]
def coveredShortNFA (M : CompDFA Bool) : CompNFA Bool where
  numStates := (M.numStates + 1) * ((6 * 1 + 1) * (6 * 1 + 1) + 1)
  start q :=
    let (om, oc) := coveredDecode M q
    decide (om = none ∧ oc = some (FibCarry.zero 1))
  step q ybit q' :=
    let (om, oc) := coveredDecode M q
    let (om', oc') := coveredDecode M q'
    let c0 := (fibZeroSumDFA 1).step oc (boolPairDiff (false, ybit))
    let c1 := (fibZeroSumDFA 1).step oc (boolPairDiff (true, ybit))
    match om with
    | none =>
        decide (om' = none ∧ oc' = c0) ||
        decide (om' = some (M.step M.start false) ∧ oc' = c0) ||
        decide (om' = some (M.step M.start true) ∧ oc' = c1)
    | some s =>
        decide (om' = some (M.step s false) ∧ oc' = c0) ||
        decide (om' = some (M.step s true) ∧ oc' = c1)
  accept q :=
    let (om, oc) := coveredDecode M q
    let cOk := match oc with | some c => decide (c.val = 0) | none => false
    let mOk := match om with | none => M.accept M.start | some s => M.accept s
    cOk && mOk

private theorem coveredDecode_encode (M : CompDFA Bool)
    (om : Option (Fin M.numStates)) (oc : Option (FibCarry 1)) :
    coveredDecode M
      (finProdFinEquiv ((optStateEquiv M.numStates) om, (fibCarryEquiv 1) oc)) = (om, oc) := by
  simp [coveredDecode]

private theorem coveredShortNFA_evalFrom_iff (M : CompDFA Bool) (y : List Bool)
    (q : Fin (coveredShortNFA M).numStates)
    (om : Option (Fin M.numStates)) (oc : Option (FibCarry 1))
    (hdec : coveredDecode M q = (om, oc)) :
    (coveredShortNFA M).evalFrom (coveredShortNFA M).start y q = true ↔
      (om = none ∧
        oc = (fibZeroSumDFA 1).eval
          ((List.zip (List.replicate y.length false) y).map boolPairDiff)) ∨
      (∃ x : List Bool, 1 ≤ x.length ∧ x.length ≤ y.length ∧
        om = some (M.toDFA.eval x) ∧
        oc = (fibZeroSumDFA 1).eval
          ((List.zip (List.replicate (y.length - x.length) false ++ x) y).map boolPairDiff)) := by
  induction y using List.reverseRecOn generalizing q om oc with
  | nil =>
    change (coveredShortNFA M).start q = true ↔ _
    simp only [coveredShortNFA, hdec, List.length_nil, List.replicate_zero,
      List.zip_nil_right, List.map_nil, DFA.eval_nil, decide_eq_true_eq]
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨x, h1, h2, _, _⟩)
      · exact h
      · omega
  | append_singleton ys b ih =>
    rw [CompNFA.evalFrom_append]
    change (coveredShortNFA M).stepPred
      ((coveredShortNFA M).evalFrom (coveredShortNFA M).start ys) b q = true ↔ _
    rw [CompNFA.stepPred_eq_true_iff]
    have hzip_append : ∀ (u : List Bool) (a : Bool), u.length = ys.length →
        (List.zip (u ++ [a]) (ys ++ [b])).map boolPairDiff =
          (List.zip u ys).map boolPairDiff ++ [boolPairDiff (a, b)] := by
      intro u a hu
      rw [List.zip_append hu]
      simp
    constructor
    · rintro ⟨q0, hq0, hst⟩
      rcases hdec0 : coveredDecode M q0 with ⟨om0, oc0⟩
      have hih := (ih q0 om0 oc0 hdec0).mp hq0
      rcases hih with ⟨rfl, hoc0⟩ | ⟨x, hx1, hxlen, rfl, hoc0⟩
      · simp only [coveredShortNFA, hdec0, hdec, Bool.or_eq_true, decide_eq_true_eq] at hst
        rcases hst with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · left
          refine ⟨h1, ?_⟩
          rw [h2, hoc0, List.length_append, List.length_singleton, List.replicate_succ',
            hzip_append _ false (by simp), DFA.eval_append_singleton]
        · right
          refine ⟨[false], by simp, by simp, h1, ?_⟩
          have heq : List.replicate ((ys ++ [b]).length - ([false] : List Bool).length) false ++
              [false] = List.replicate ys.length false ++ [false] := by simp
          rw [h2, hoc0, heq, hzip_append _ false (by simp), DFA.eval_append_singleton]
        · right
          refine ⟨[true], by simp, by simp, h1, ?_⟩
          have heq : List.replicate ((ys ++ [b]).length - ([true] : List Bool).length) false ++
              [true] = List.replicate ys.length false ++ [true] := by simp
          rw [h2, hoc0, heq, hzip_append _ true (by simp), DFA.eval_append_singleton]
      · simp only [coveredShortNFA, hdec0, hdec, Bool.or_eq_true, decide_eq_true_eq] at hst
        right
        rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨x ++ [false], by simp, by simp; omega, ?_, ?_⟩
          · rw [h1, DFA.eval_append_singleton]; rfl
          · have heq : List.replicate ((ys ++ [b]).length - (x ++ [false]).length) false ++
                (x ++ [false]) =
                (List.replicate (ys.length - x.length) false ++ x) ++ [false] := by
              simp [List.append_assoc]
            rw [h2, hoc0, heq, hzip_append _ false (by simp; omega), DFA.eval_append_singleton]
        · refine ⟨x ++ [true], by simp, by simp; omega, ?_, ?_⟩
          · rw [h1, DFA.eval_append_singleton]; rfl
          · have heq : List.replicate ((ys ++ [b]).length - (x ++ [true]).length) false ++
                (x ++ [true]) =
                (List.replicate (ys.length - x.length) false ++ x) ++ [true] := by
              simp [List.append_assoc]
            rw [h2, hoc0, heq, hzip_append _ true (by simp; omega), DFA.eval_append_singleton]
    · rintro (⟨h1, h2⟩ | ⟨x, hx1, hxlen, h1, h2⟩)
      · let oc0 := (fibZeroSumDFA 1).eval
          ((List.zip (List.replicate ys.length false) ys).map boolPairDiff)
        let q0 : Fin (coveredShortNFA M).numStates :=
          finProdFinEquiv ((optStateEquiv M.numStates) none, (fibCarryEquiv 1) oc0)
        have hdec0 : coveredDecode M q0 = (none, oc0) := coveredDecode_encode M none oc0
        refine ⟨q0, (ih q0 none oc0 hdec0).mpr (.inl ⟨rfl, rfl⟩), ?_⟩
        simp only [coveredShortNFA, hdec0, hdec, Bool.or_eq_true, decide_eq_true_eq]
        left; left
        refine ⟨h1, ?_⟩
        rw [h2, List.length_append, List.length_singleton, List.replicate_succ',
          hzip_append _ false (by simp), DFA.eval_append_singleton]
      · cases x using List.reverseRecOn with
        | nil => simp at hx1
        | append_singleton xs a =>
          cases xs with
          | nil =>
            let oc0 := (fibZeroSumDFA 1).eval
              ((List.zip (List.replicate ys.length false) ys).map boolPairDiff)
            let q0 : Fin (coveredShortNFA M).numStates :=
              finProdFinEquiv ((optStateEquiv M.numStates) none, (fibCarryEquiv 1) oc0)
            have hdec0 : coveredDecode M q0 = (none, oc0) := coveredDecode_encode M none oc0
            refine ⟨q0, (ih q0 none oc0 hdec0).mpr (.inl ⟨rfl, rfl⟩), ?_⟩
            simp only [coveredShortNFA, hdec0, hdec, Bool.or_eq_true, decide_eq_true_eq]
            have hstep_c : oc = (fibZeroSumDFA 1).step oc0 (boolPairDiff (a, b)) := by
              have heq : List.replicate ((ys ++ [b]).length - ([a] : List Bool).length) false ++
                  [a] = List.replicate ys.length false ++ [a] := by simp
              rw [h2, show [] ++ [a] = [a] from rfl, heq, hzip_append _ a (by simp),
                DFA.eval_append_singleton]
            cases a with
            | false =>
              left; right
              exact ⟨by rw [h1, show [] ++ [false] = [false] from rfl, DFA.eval_singleton]; rfl,
                hstep_c⟩
            | true =>
              right
              exact ⟨by rw [h1, show [] ++ [true] = [true] from rfl, DFA.eval_singleton]; rfl,
                hstep_c⟩
          | cons a0 xs' =>
            let x0 := a0 :: xs'
            have hx0_len : x0.length ≤ ys.length := by simp [x0] at hxlen ⊢; omega
            let oc0 := (fibZeroSumDFA 1).eval
              ((List.zip (List.replicate (ys.length - x0.length) false ++ x0) ys).map boolPairDiff)
            let q0 : Fin (coveredShortNFA M).numStates :=
              finProdFinEquiv ((optStateEquiv M.numStates) (some (M.toDFA.eval x0)),
                (fibCarryEquiv 1) oc0)
            have hdec0 : coveredDecode M q0 = (some (M.toDFA.eval x0), oc0) :=
              coveredDecode_encode M (some (M.toDFA.eval x0)) oc0
            refine ⟨q0, (ih q0 (some (M.toDFA.eval x0)) oc0 hdec0).mpr
              (.inr ⟨x0, by simp [x0], hx0_len, rfl, rfl⟩), ?_⟩
            simp only [coveredShortNFA, hdec0, hdec, Bool.or_eq_true, decide_eq_true_eq]
            have hstep_c : oc = (fibZeroSumDFA 1).step oc0 (boolPairDiff (a, b)) := by
              have heq : List.replicate ((ys ++ [b]).length - (x0 ++ [a]).length) false ++
                  (x0 ++ [a]) =
                  (List.replicate (ys.length - x0.length) false ++ x0) ++ [a] := by
                simp [List.append_assoc]
              rw [h2, heq, hzip_append _ a (by simp; omega), DFA.eval_append_singleton]
            have hstep_m : om = some (M.step (M.toDFA.eval x0) a) := by
              rw [h1, DFA.eval_append_singleton]
              rfl
            cases a with
            | false => exact .inl ⟨hstep_m, hstep_c⟩
            | true => exact .inr ⟨hstep_m, hstep_c⟩

/-- Exactness of `coveredShortNFA`: accepts `y` iff some `x ∈ M.lang` has `|x| ≤ |y|` and
`[x]_F = [y]_F`. -/
theorem mem_coveredShortNFA_iff (M : CompDFA Bool) (y : List Bool) :
    y ∈ (coveredShortNFA M).lang ↔ ∃ x ∈ M.lang, x.length ≤ y.length ∧ fibVal x = fibVal y := by
  have hzero_eq : ∀ (u : List Bool), u.length = y.length →
      ((∃ c : FibCarry 1,
        (fibZeroSumDFA 1).eval ((List.zip u y).map boolPairDiff) = some c ∧ c.val = 0) ↔
        fibVal u = fibVal y) := by
    intro u hu
    have hmem : (List.zip u y).map boolPairDiff ∈ (fibZeroSumDFA 1).accepts ↔
        fibValℤ ((List.zip u y).map boolPairDiff) = 0 := by
      apply mem_fibZeroSumDFA_accepts_iff
      intro d hd
      rw [List.mem_map] at hd
      obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
      cases a <;> cases b <;> decide
    have hsub : fibValℤ ((List.zip u y).map boolPairDiff) = (fibVal u : ℤ) - (fibVal y : ℤ) := by
      have hmap : (List.zip u y).map boolPairDiff =
          List.zipWith (· - ·)
            (u.map (fun b ↦ if b then (1 : ℤ) else 0))
            (y.map (fun b ↦ if b then (1 : ℤ) else 0)) := by
        clear hmem
        induction u generalizing y with
        | nil => cases y with | nil => rfl | cons _ _ => simp at hu
        | cons a us ihu =>
          cases y with
          | nil => simp at hu
          | cons b ys =>
            simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons,
              ihu ys (Nat.succ.inj hu)]
            rfl
      rw [hmap, fibValℤ_zipWith_sub (by simp [hu]), fibValℤ_map_bool, fibValℤ_map_bool]
    rw [DFA.mem_accepts] at hmem
    rw [hsub] at hmem
    change (∃ c : FibCarry 1,
        (fibZeroSumDFA 1).eval ((List.zip u y).map boolPairDiff) = some c ∧ c.val = 0) ↔
      (fibVal u : ℤ) - (fibVal y : ℤ) = 0 at hmem
    constructor
    · intro h
      have h0 := hmem.mp h
      omega
    · intro hval
      exact hmem.mpr (by omega)
  rw [CompNFA.mem_lang_iff]
  constructor
  · rintro ⟨q, hrun, hacc⟩
    rcases hdec : coveredDecode M q with ⟨om, oc⟩
    have hih := (coveredShortNFA_evalFrom_iff M y q om oc hdec).mp hrun
    simp only [coveredShortNFA, hdec, Bool.and_eq_true] at hacc
    rcases hih with ⟨rfl, hoc⟩ | ⟨x, _, hxlen, rfl, hoc⟩
    · cases oc with
      | none => simp at hacc
      | some c =>
        simp only [decide_eq_true_eq] at hacc
        have hfv : fibVal (List.replicate y.length false) = fibVal y :=
          (hzero_eq _ (by simp)).mp ⟨c, hoc.symm, hacc.1⟩
        refine ⟨[], ?_, Nat.zero_le _, by simpa using hfv⟩
        exact (CompDFA.mem_lang_nil_iff M).mpr hacc.2
    · cases oc with
      | none => simp at hacc
      | some c =>
        simp only [decide_eq_true_eq] at hacc
        have hfv : fibVal (List.replicate (y.length - x.length) false ++ x) = fibVal y :=
          (hzero_eq _ (by simp; omega)).mp ⟨c, hoc.symm, hacc.1⟩
        refine ⟨x, ?_, hxlen, by simpa using hfv⟩
        exact (CompDFA.mem_lang_iff M x).mpr hacc.2
  · rintro ⟨x, hxM, hxlen, hfv⟩
    cases x with
    | nil =>
      have hfv' : fibVal (List.replicate y.length false) = fibVal y := by simpa using hfv
      obtain ⟨c, hc, hcval⟩ := (hzero_eq _ (by simp)).mpr hfv'
      let q : Fin (coveredShortNFA M).numStates :=
        finProdFinEquiv ((optStateEquiv M.numStates) none, (fibCarryEquiv 1) (some c))
      have hdec : coveredDecode M q = (none, some c) := coveredDecode_encode M none (some c)
      refine ⟨q, (coveredShortNFA_evalFrom_iff M y q none (some c) hdec).mpr
        (.inl ⟨rfl, hc.symm⟩), ?_⟩
      simp only [coveredShortNFA, hdec, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hcval, (CompDFA.mem_lang_nil_iff M).mp hxM⟩
    | cons a xs =>
      let x0 := a :: xs
      have hfv' : fibVal (List.replicate (y.length - x0.length) false ++ x0) = fibVal y := by
        simpa using hfv
      obtain ⟨c, hc, hcval⟩ :=
        (hzero_eq _ (by simp only [List.length_append, List.length_replicate]
                        exact Nat.sub_add_cancel hxlen)).mpr hfv'
      let q : Fin (coveredShortNFA M).numStates :=
        finProdFinEquiv ((optStateEquiv M.numStates) (some (M.toDFA.eval x0)),
          (fibCarryEquiv 1) (some c))
      have hdec : coveredDecode M q = (some (M.toDFA.eval x0), some c) :=
        coveredDecode_encode M (some (M.toDFA.eval x0)) (some c)
      refine ⟨q, (coveredShortNFA_evalFrom_iff M y q (some (M.toDFA.eval x0)) (some c) hdec).mpr
        (.inr ⟨x0, by simp [x0], hxlen, rfl, hc.symm⟩), ?_⟩
      simp only [coveredShortNFA, hdec, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hcval, (CompDFA.mem_lang_iff M x0).mp hxM⟩

/-- Constructive decision procedure for completeness of any regular binary Fibonacci numeration
system `M` (Theorem 3, Eq. (2), `main.tex:301-315`). -/
@[expose]
def decideCompleteNat (M : CompDFA Bool) : Bool :=
  let covered := ((coveredShortNFA M).padLeftClosure false).toCompDFA
  let uncovered := zeckendorfCompDFA.inter covered.compl
  !uncovered.isNonempty [false, true]

/-- **Theorem 3 (completeness decision algorithm, `main.tex:301-315`)**:
`decideCompleteNat M = true` iff `M.lang` is complete for `ℕ`. -/
theorem decideCompleteNat_iff (M : CompDFA Bool) :
    decideCompleteNat M = true ↔ IsCompleteNat M.lang := by
  have halpha : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b ↦ by cases b <;> simp
  simp only [decideCompleteNat, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    CompDFA.isNonempty_iff halpha, not_exists, CompDFA.lang_inter, Language.mem_inf,
    mem_zeckendorfCompDFA_iff, CompDFA.lang_compl, CompNFA.lang_toCompDFA]
  change (∀ w : List Bool,
      ¬ (IsZeckendorfWord w ∧ ¬ w ∈ ((coveredShortNFA M).padLeftClosure false).lang)) ↔
    IsCompleteNat M.lang
  simp_rw [CompNFA.mem_lang_padLeftClosure_iff, mem_coveredShortNFA_iff]
  constructor
  · intro h n
    have hnot := h (zeckendorfWord n)
    have hzk := isZeckendorfWord_zeckendorfWord n
    have hex : ∃ m, ∃ x ∈ M.lang, x.length ≤ (List.replicate m false ++ zeckendorfWord n).length ∧
        fibVal x = fibVal (List.replicate m false ++ zeckendorfWord n) := by
      by_contra hno
      exact hnot ⟨hzk, hno⟩
    obtain ⟨m, x, hxM, _, hfv⟩ := hex
    exact ⟨x, hxM, by simpa using hfv⟩
  · intro hcomp y ⟨_, hno⟩
    obtain ⟨x, hxM, hfv⟩ := hcomp (fibVal y)
    apply hno
    refine ⟨x.length, x, hxM, by simp, ?_⟩
    simpa using hfv

/-- Equiv `Bool ≃ Fin 2` for `ambigNFA`. -/
@[expose]
def boolFin2Equiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := k.val = 1
  left_inv b := by cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- State encoding equivalence for `ambigNFA M`. -/
@[expose]
def ambigStateEquiv (M : CompDFA Bool) :
    (Fin (M.numStates + 1) × Fin (M.numStates + 1)) ×
      (Fin ((6 * 1 + 1) * (6 * 1 + 1) + 1) × Fin 2) ≃
    Fin (((M.numStates + 1) * (M.numStates + 1)) *
      (((6 * 1 + 1) * (6 * 1 + 1) + 1) * 2)) :=
  (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Decode a state index of `ambigNFA M` into its 4 tuple components. -/
@[expose]
def ambigDecode (M : CompDFA Bool)
    (q : Fin (((M.numStates + 1) * (M.numStates + 1)) *
      (((6 * 1 + 1) * (6 * 1 + 1) + 1) * 2))) :
    Option (Fin M.numStates) × Option (Fin M.numStates) × Option (FibCarry 1) × Bool :=
  let p := (ambigStateEquiv M).symm q
  ((optStateEquiv M.numStates).symm p.1.1,
    (optStateEquiv M.numStates).symm p.1.2,
    (fibCarryEquiv 1).symm p.2.1,
    boolFin2Equiv.symm p.2.2)

/-- Product NFA over `Unit` whose language is nonempty iff there exist `x, y ∈ M.lang` with
`[x]_F = [y]_F` and `¬ EqualUpToLeadingZeros x y` (Theorem 3, Eq. (3), `main.tex:316-322`). -/
@[expose]
def ambigNFA (M : CompDFA Bool) : CompNFA Unit where
  numStates := ((M.numStates + 1) * (M.numStates + 1)) * (((6 * 1 + 1) * (6 * 1 + 1) + 1) * 2)
  start q :=
    let (om1, om2, oc, diff) := ambigDecode M q
    decide (om1 = none ∧ om2 = none ∧ oc = some (FibCarry.zero 1) ∧ diff = false)
  step q _ q' :=
    let (om1, om2, oc, diff) := ambigDecode M q
    let (om1', om2', oc', diff') := ambigDecode M q'
    let stepOne (om : Option (Fin M.numStates)) (om' : Option (Fin M.numStates)) (b : Bool) :
        Bool :=
      match om with
      | none =>
          (decide (b = false) && decide (om' = none)) ||
          decide (om' = some (M.step M.start b))
      | some s => decide (om' = some (M.step s b))
    ([false, true] : List Bool).any fun b1 ↦
      ([false, true] : List Bool).any fun b2 ↦
        stepOne om1 om1' b1 &&
        stepOne om2 om2' b2 &&
        decide (oc' = (fibZeroSumDFA 1).step oc (boolPairDiff (b1, b2))) &&
        decide (diff' = (diff || (b1 != b2)))
  accept q :=
    let (om1, om2, oc, diff) := ambigDecode M q
    let m1Ok := match om1 with | none => M.accept M.start | some s => M.accept s
    let m2Ok := match om2 with | none => M.accept M.start | some s => M.accept s
    let cOk := match oc with | some c => decide (c.val = 0) | none => false
    m1Ok && m2Ok && cOk && diff

private theorem ambigDecode_encode (M : CompDFA Bool)
    (om1 om2 : Option (Fin M.numStates)) (oc : Option (FibCarry 1)) (diff : Bool) :
    ambigDecode M
      (ambigStateEquiv M (((optStateEquiv M.numStates) om1, (optStateEquiv M.numStates) om2),
        ((fibCarryEquiv 1) oc, boolFin2Equiv diff))) = (om1, om2, oc, diff) := by
  simp [ambigDecode]

private def TrackMatches (M : CompDFA Bool) (om : Option (Fin M.numStates))
    (x : List Bool) : Prop :=
  match om with
  | none => x = []
  | some s => 1 ≤ x.length ∧ s = M.toDFA.eval x

private theorem ambigNFA_evalFrom_iff (M : CompDFA Bool) (u : List Unit)
    (q : Fin (ambigNFA M).numStates)
    (om1 om2 : Option (Fin M.numStates)) (oc : Option (FibCarry 1)) (diff : Bool)
    (hdec : ambigDecode M q = (om1, om2, oc, diff)) :
    (ambigNFA M).evalFrom (ambigNFA M).start u q = true ↔
      ∃ (x y : List Bool), x.length ≤ u.length ∧ y.length ≤ u.length ∧
        TrackMatches M om1 x ∧ TrackMatches M om2 y ∧
        let xp := List.replicate (u.length - x.length) false ++ x
        let yp := List.replicate (u.length - y.length) false ++ y
        oc = (fibZeroSumDFA 1).eval ((List.zip xp yp).map boolPairDiff) ∧
        (diff = true ↔ xp ≠ yp) := by
  induction u using List.reverseRecOn generalizing q om1 om2 oc diff with
  | nil =>
    change (ambigNFA M).start q = true ↔ _
    simp only [ambigNFA, hdec, List.length_nil, Nat.le_zero, List.length_eq_zero_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[], [], rfl, rfl, rfl, rfl, rfl, by simp⟩
    · rintro ⟨x, y, rfl, rfl, hx, hy, hc, hdiff⟩
      have h1 : om1 = none := by
        cases om1 with | none => rfl | some s => simp [TrackMatches] at hx
      have h2 : om2 = none := by
        cases om2 with | none => rfl | some s => simp [TrackMatches] at hy
      have h4 : diff = false := by
        cases diff with | false => rfl | true => simp at hdiff
      exact ⟨h1, h2, hc, h4⟩
  | append_singleton us a ih =>
    rw [CompNFA.evalFrom_append]
    change (ambigNFA M).stepPred ((ambigNFA M).evalFrom (ambigNFA M).start us) a q = true ↔ _
    rw [CompNFA.stepPred_eq_true_iff]
    have hstepTrack : ∀ (x : List Bool) (om om' : Option (Fin M.numStates)) (b : Bool),
        x.length ≤ us.length →
        TrackMatches M om x →
        (match om with
          | none => (decide (b = false) && decide (om' = none)) ||
              decide (om' = some (M.step M.start b))
          | some s => decide (om' = some (M.step s b))) = true →
        ∃ x' : List Bool, x'.length ≤ (us ++ [a]).length ∧
          TrackMatches M om' x' ∧
          List.replicate ((us ++ [a]).length - x'.length) false ++ x' =
            (List.replicate (us.length - x.length) false ++ x) ++ [b] := by
      intro x om om' b hxlen hx hst
      cases om with
      | none =>
        change x = [] at hx
        subst hx
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
        rcases hst with ⟨rfl, rfl⟩ | rfl
        · exact ⟨[], by simp, rfl, by simp [List.replicate_succ']⟩
        · exact ⟨[b], by simp, ⟨by simp, by rw [DFA.eval_singleton]; rfl⟩, by simp⟩
      | some s =>
        obtain ⟨hx1, rfl⟩ := hx
        simp only [decide_eq_true_eq] at hst
        subst hst
        refine ⟨x ++ [b], by simp; omega, ⟨by simp, by rw [DFA.eval_append_singleton]; rfl⟩, ?_⟩
        simp [List.append_assoc]
    constructor
    · rintro ⟨q0, hq0, hst⟩
      rcases hdec0 : ambigDecode M q0 with ⟨om1₀, om2₀, oc₀, diff₀⟩
      obtain ⟨x, y, hxlen, hylen, hx, hy, hc, hdiff⟩ := (ih q0 om1₀ om2₀ oc₀ diff₀ hdec0).mp hq0
      simp only [ambigNFA, hdec0, hdec, List.any_eq_true, List.mem_cons, List.not_mem_nil,
        or_false, Bool.and_eq_true, decide_eq_true_eq] at hst
      obtain ⟨b1, _, b2, _, ⟨⟨⟨hst1, hst2⟩, hoc'⟩, hdiff'⟩⟩ := hst
      obtain ⟨x', hx'len, hx', hxp'⟩ := hstepTrack x om1₀ om1 b1 hxlen hx hst1
      obtain ⟨y', hy'len, hy', hyp'⟩ := hstepTrack y om2₀ om2 b2 hylen hy hst2
      refine ⟨x', y', hx'len, hy'len, hx', hy', ?_, ?_⟩
      · rw [hxp', hyp', List.zip_append (by simp; omega)]
        simp [hoc', hc, DFA.eval_append_singleton]
      · rw [hxp', hyp', hdiff']
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hdiff]
        constructor
        · rintro (hne | hne) heq
          · exact hne (List.append_inj_left' heq rfl)
          · exact hne (List.cons.inj (List.append_inj_right' heq rfl)).1
        · intro hne
          by_cases h1 : List.replicate (us.length - x.length) false ++ x =
              List.replicate (us.length - y.length) false ++ y
          · right
            intro hb
            exact hne (by rw [h1, hb])
          · exact .inl h1
    · rintro ⟨x', y', hx'len, hy'len, hx', hy', hc', hdiff'⟩
      have hback : ∀ (x' : List Bool) (om' : Option (Fin M.numStates)),
          x'.length ≤ (us ++ [a]).length →
          TrackMatches M om' x' →
          ∃ (x : List Bool) (om : Option (Fin M.numStates)) (b : Bool),
            x.length ≤ us.length ∧
            TrackMatches M om x ∧
            (match om with
              | none => (decide (b = false) && decide (om' = none)) ||
                  decide (om' = some (M.step M.start b))
              | some s => decide (om' = some (M.step s b))) = true ∧
            List.replicate ((us ++ [a]).length - x'.length) false ++ x' =
              (List.replicate (us.length - x.length) false ++ x) ++ [b] := by
        intro w om' hwlen hw
        cases om' with
        | none =>
          change w = [] at hw
          subst hw
          exact ⟨[], none, false, Nat.zero_le _, rfl, by simp, by simp [List.replicate_succ']⟩
        | some s =>
          obtain ⟨hw1, rfl⟩ := hw
          cases w using List.reverseRecOn with
          | nil => simp at hw1
          | append_singleton ws b =>
            cases ws with
            | nil =>
              refine ⟨[], none, b, Nat.zero_le _, rfl, ?_, by simp⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq, Option.some.injEq]
              right
              change M.toDFA.eval [b] = M.step M.start b
              rw [DFA.eval_singleton]; rfl
            | cons b0 ws' =>
              let x0 := b0 :: ws'
              have hx0 : x0.length ≤ us.length := by simp [x0] at hwlen ⊢; omega
              refine ⟨x0, some (M.toDFA.eval x0), b, hx0, ⟨by simp [x0], rfl⟩, ?_, ?_⟩
              · simp only [decide_eq_true_eq, Option.some.injEq]
                change M.toDFA.eval (x0 ++ [b]) = M.step (M.toDFA.eval x0) b
                rw [DFA.eval_append_singleton]; rfl
              · simp [x0, List.append_assoc]
      obtain ⟨x, om1₀, b1, hxlen, hx, hst1, hxp'⟩ := hback x' om1 hx'len hx'
      obtain ⟨y, om2₀, b2, hylen, hy, hst2, hyp'⟩ := hback y' om2 hy'len hy'
      let xp := List.replicate (us.length - x.length) false ++ x
      let yp := List.replicate (us.length - y.length) false ++ y
      let oc0 := (fibZeroSumDFA 1).eval ((List.zip xp yp).map boolPairDiff)
      let diff0 : Bool := decide (xp ≠ yp)
      let q0 : Fin (ambigNFA M).numStates := ambigStateEquiv M
        (((optStateEquiv M.numStates) om1₀, (optStateEquiv M.numStates) om2₀),
          ((fibCarryEquiv 1) oc0, boolFin2Equiv diff0))
      have hdec0 : ambigDecode M q0 = (om1₀, om2₀, oc0, diff0) :=
        ambigDecode_encode M om1₀ om2₀ oc0 diff0
      refine ⟨q0, (ih q0 om1₀ om2₀ oc0 diff0 hdec0).mpr
        ⟨x, y, hxlen, hylen, hx, hy, rfl, by simp [diff0, xp, yp]⟩, ?_⟩
      simp only [ambigNFA, hdec0, hdec, List.any_eq_true, List.mem_cons,
        List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨b1, by cases b1 <;> simp, b2, by cases b2 <;> simp, ⟨⟨⟨hst1, hst2⟩, ?_⟩, ?_⟩⟩
      · rw [hc', hxp', hyp', List.zip_append (by simp; omega)]
        simp [oc0, xp, yp, DFA.eval_append_singleton]
      · apply Bool.eq_iff_iff.mpr
        rw [hdiff', hxp', hyp']
        simp only [Bool.or_eq_true, diff0, decide_eq_true_eq, bne_iff_ne, ne_eq]
        constructor
        · intro hne
          by_cases h1 : xp = yp
          · right; intro hb; exact hne (by change xp ++ [b1] = yp ++ [b2]; rw [h1, hb])
          · exact .inl h1
        · rintro (hne | hne) heq
          · exact hne (List.append_inj_left' heq rfl)
          · exact hne (List.cons.inj (List.append_inj_right' heq rfl)).1

/-- Constructive decision procedure for unambiguity of any regular binary Fibonacci numeration
system `M` (Theorem 3, Eq. (3), `main.tex:316-322`). -/
@[expose]
def decideUnambiguousNat (M : CompDFA Bool) : Bool :=
  !(ambigNFA M).isNonempty [()]

/-- **Theorem 3 (unambiguity decision algorithm, `main.tex:316-322`)**:
`decideUnambiguousNat M = true` iff `M.lang` is unambiguous for `ℕ`. -/
theorem decideUnambiguousNat_iff (M : CompDFA Bool) :
    decideUnambiguousNat M = true ↔ IsUnambiguousNat M.lang := by
  have halpha : ∀ a : Unit, a ∈ ([()] : List Unit) := fun () ↦ by simp
  simp only [decideUnambiguousNat, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    CompNFA.isNonempty_iff halpha, not_exists]
  have hzero_eq : ∀ (u v : List Bool), u.length = v.length →
      ((∃ c : FibCarry 1,
        (fibZeroSumDFA 1).eval ((List.zip u v).map boolPairDiff) = some c ∧ c.val = 0) ↔
        fibVal u = fibVal v) := by
    intro u v huv
    have hmem : (List.zip u v).map boolPairDiff ∈ (fibZeroSumDFA 1).accepts ↔
        fibValℤ ((List.zip u v).map boolPairDiff) = 0 := by
      apply mem_fibZeroSumDFA_accepts_iff
      intro d hd; rw [List.mem_map] at hd; obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
      cases a <;> cases b <;> decide
    have hsub : fibValℤ ((List.zip u v).map boolPairDiff) = (fibVal u : ℤ) - (fibVal v : ℤ) := by
      have hmap : (List.zip u v).map boolPairDiff =
          List.zipWith (· - ·)
            (u.map (fun b ↦ if b then (1 : ℤ) else 0))
            (v.map (fun b ↦ if b then (1 : ℤ) else 0)) := by
        clear hmem
        induction u generalizing v with
        | nil => cases v with | nil => rfl | cons _ _ => simp at huv
        | cons a us ihu =>
          cases v with
          | nil => simp at huv
          | cons b vs =>
            simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons,
              ihu vs (Nat.succ.inj huv)]
            rfl
      rw [hmap, fibValℤ_zipWith_sub (by simp [huv]), fibValℤ_map_bool, fibValℤ_map_bool]
    rw [DFA.mem_accepts] at hmem
    rw [hsub] at hmem
    change (∃ c : FibCarry 1,
        (fibZeroSumDFA 1).eval ((List.zip u v).map boolPairDiff) = some c ∧ c.val = 0) ↔
      (fibVal u : ℤ) - (fibVal v : ℤ) = 0 at hmem
    constructor
    · intro h; have := hmem.mp h; omega
    · intro h; exact hmem.mpr (by omega)
  constructor
  · intro hno x hx y hy hfv
    by_contra hne
    let L := max x.length y.length
    let u := List.replicate L ()
    apply hno u
    rw [CompNFA.mem_lang_iff]
    let xp := List.replicate (u.length - x.length) false ++ x
    let yp := List.replicate (u.length - y.length) false ++ y
    have hlen_xy : xp.length = yp.length := by
      simp [xp, yp, u, L]
    have hfv_p : fibVal xp = fibVal yp := by simpa [xp, yp] using hfv
    obtain ⟨c, hc, hcval⟩ := (hzero_eq xp yp hlen_xy).mpr hfv_p
    have hne_p : xp ≠ yp := by
      intro heq
      apply hne
      have := (equalUpToLeadingZeros_iff_eq_of_length_eq hlen_xy).mpr heq
      rw [equalUpToLeadingZeros_iff_strip_eq] at this ⊢
      simpa [xp, yp] using this
    let om1 : Option (Fin M.numStates) := if x = [] then none else some (M.toDFA.eval x)
    let om2 : Option (Fin M.numStates) := if y = [] then none else some (M.toDFA.eval y)
    let q : Fin (ambigNFA M).numStates := ambigStateEquiv M
      (((optStateEquiv M.numStates) om1, (optStateEquiv M.numStates) om2),
        ((fibCarryEquiv 1) (some c), boolFin2Equiv true))
    have hdec : ambigDecode M q = (om1, om2, some c, true) :=
      ambigDecode_encode M om1 om2 (some c) true
    refine ⟨q, (ambigNFA_evalFrom_iff M u q om1 om2 (some c) true hdec).mpr ?_, ?_⟩
    · refine ⟨x, y, by simp [u, L], by simp [u, L], ?_, ?_, hc.symm, by simp [xp, yp, hne_p]⟩
      · by_cases hxn : x = []
        · simp only [om1, hxn, ↓reduceIte, TrackMatches]
        · simp only [om1, hxn, ↓reduceIte, TrackMatches]
          exact ⟨List.length_pos_of_ne_nil hxn, trivial⟩
      · by_cases hyn : y = []
        · simp only [om2, hyn, ↓reduceIte, TrackMatches]
        · simp only [om2, hyn, ↓reduceIte, TrackMatches]
          exact ⟨List.length_pos_of_ne_nil hyn, trivial⟩
    · simp only [ambigNFA, hdec, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, hcval⟩, trivial⟩
      · cases hxn : x with
        | nil =>
          simp only [om1, hxn, ↓reduceIte]
          exact (CompDFA.mem_lang_nil_iff M).mp (hxn ▸ hx)
        | cons _ _ =>
          simp only [om1, hxn, reduceCtorEq, ↓reduceIte]
          exact (CompDFA.mem_lang_iff M _).mp (hxn ▸ hx)
      · cases hyn : y with
        | nil =>
          simp only [om2, hyn, ↓reduceIte]
          exact (CompDFA.mem_lang_nil_iff M).mp (hyn ▸ hy)
        | cons _ _ =>
          simp only [om2, hyn, reduceCtorEq, ↓reduceIte]
          exact (CompDFA.mem_lang_iff M _).mp (hyn ▸ hy)
  · intro hunamb u hu
    rw [CompNFA.mem_lang_iff] at hu
    obtain ⟨q, hrun, hacc⟩ := hu
    rcases hdec : ambigDecode M q with ⟨om1, om2, oc, diff⟩
    obtain ⟨x, y, hxlen, hylen, hx, hy, hc, hdiff⟩ :=
      (ambigNFA_evalFrom_iff M u q om1 om2 oc diff hdec).mp hrun
    simp only [ambigNFA, hdec, Bool.and_eq_true] at hacc
    obtain ⟨⟨⟨hm1, hm2⟩, hcOk⟩, hdiff_t⟩ := hacc
    have hxM : x ∈ M.lang := by
      cases om1 with
      | none =>
        subst hx
        exact (CompDFA.mem_lang_nil_iff M).mpr hm1
      | some s =>
        rw [hx.2] at hm1
        exact (CompDFA.mem_lang_iff M x).mpr hm1
    have hyM : y ∈ M.lang := by
      cases om2 with
      | none =>
        subst hy
        exact (CompDFA.mem_lang_nil_iff M).mpr hm2
      | some s =>
        rw [hy.2] at hm2
        exact (CompDFA.mem_lang_iff M y).mpr hm2
    let xp := List.replicate (u.length - x.length) false ++ x
    let yp := List.replicate (u.length - y.length) false ++ y
    have hlen_xy : xp.length = yp.length := by simp [xp, yp]; omega
    have hfv : fibVal x = fibVal y := by
      cases oc with
      | none => simp at hcOk
      | some c =>
        simp only [decide_eq_true_eq] at hcOk
        have := (hzero_eq xp yp hlen_xy).mp ⟨c, hc.symm, hcOk⟩
        simpa [xp, yp] using this
    have heq_strip := hunamb x hxM y hyM hfv
    have heq_p : xp = yp :=
      (equalUpToLeadingZeros_iff_eq_of_length_eq hlen_xy).mp (by
        rw [equalUpToLeadingZeros_iff_strip_eq] at heq_strip ⊢
        simpa [xp, yp] using heq_strip)
    exact (hdiff.mp hdiff_t) heq_p

/-- Constructive decision procedure for perfection (completeness and unambiguity) of any regular
binary Fibonacci numeration system `M` (Theorem 3, `main.tex:301-323`). -/
@[expose]
def decidePerfectNat (M : CompDFA Bool) : Bool :=
  decideCompleteNat M && decideUnambiguousNat M

/-- **Theorem 3 (`main.tex:301-323`)**: `decidePerfectNat M = true` iff `M.lang` is complete and
unambiguous for `ℕ`. -/
theorem decidePerfectNat_iff (M : CompDFA Bool) :
    decidePerfectNat M = true ↔ IsPerfectNat M.lang := by
  simp only [decidePerfectNat, Bool.and_eq_true, decideCompleteNat_iff, decideUnambiguousNat_iff,
    isPerfectNat_iff]

end Papers.arxiv_2309_02765
