module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandOddBound

/-!
# Exponential Bland Bound on `\mathcal{B}_n` and Observations 15–16

This module completes Section 3 of Disser and Mosis (`arXiv:2309.14034v1`) on `blandMDP n hn`:
* **Canonical phase concatenation**: `canPhaseSwitches`, `blandPrefixSwitches`, `blandFullSwitches`,
  and `blandFullTrace`, tracking the complete execution of Bland's rule from `π_0` through every
  canonical policy `π_x` (`x < 2 ^ n`) to `optBlandPolicy n hn`.
* **Theorem 14 (`bland_exp_on_B`)**: `blandFullTrace n hn` is the unique
  terminating Bland PolicyIteration run from `π_0`, visits every canonical policy `π_x`
  (`x < 2 ^ n`), and performs at least `2 ^ n` improving switches (`2 ^ n < length`).
* **Observation 15 (`obs_red_costs_in_ai`)**: along `blandFullSwitches`,
  whenever `skip(i)` is applied it has strictly higher reduced cost than `board(i)`, and whenever
  `enter(i)` is applied it has strictly higher reduced cost than both `skip(i)` and `board(i)`.
* **Observation 16 (`obs_only_one_travel_improving`)**: at
  every policy in `blandFullTrace n hn`, at most one `travel(i)` edge is improving.

## Source correspondence

* `main_arXiv.tex`: Theorem 14 (`\label{exp auf B}`, lines
  1402–1408), Observation 15 (`\label{red costs in ai}`, lines 1412–1440), and Observation 16
  (`\label{only one point improving}`, lines 1442–1453).
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Full Bland Switch Sequence and Trace -/

section FullBlandTrace

/-- Canonical-phase switch list advancing `canonicalPolicy n hn x` to `canonicalPolicy n hn (x+1)`
for `x + 1 < 2 ^ n`. -/
noncomputable def canPhaseSwitches (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (blandMDP n hn).AgentEdge :=
  if x = 0 then [enterEdge (hn := hn) ⟨0, hn⟩]
  else if hodd : x % 2 = 1 then oddCanonicalSwitches n hn x hx1 hodd
  else [enterEdge (hn := hn) ⟨0, hn⟩, travelEdge (hn := hn) ⟨0, hn⟩]

theorem canPhaseSwitches_zero (n : ℕ) (hn : 1 ≤ n) (hx1 : 0 + 1 < 2 ^ n) :
    canPhaseSwitches n hn 0 hx1 = [enterEdge (hn := hn) ⟨0, hn⟩] := by
  simp [canPhaseSwitches]

theorem canPhaseSwitches_even_pos (n : ℕ) (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    canPhaseSwitches n hn x hx1 =
      [enterEdge (hn := hn) ⟨0, hn⟩, travelEdge (hn := hn) ⟨0, hn⟩] := by
  simp [canPhaseSwitches, hx0.ne', heven]

theorem canPhaseSwitches_odd (n : ℕ) (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    canPhaseSwitches n hn x hx1 = oddCanonicalSwitches n hn x hx1 hodd := by
  have hx0 : x ≠ 0 := by omega
  simp [canPhaseSwitches, hx0, hodd]

theorem canPhaseSwitches_nonempty (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    canPhaseSwitches n hn x hx1 ≠ [] := by
  by_cases hx0 : x = 0
  · subst hx0; rw [canPhaseSwitches_zero]; simp
  · by_cases hodd : x % 2 = 1
    · rw [canPhaseSwitches_odd n hn hx1 hodd]; exact oddCanonicalSwitches_nonempty n hn x hx1 hodd
    · have heven : x % 2 = 0 := by omega
      rw [canPhaseSwitches_even_pos n hn (Nat.pos_of_ne_zero hx0) hx1 heven]; simp

theorem one_le_canPhaseSwitches_length (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    1 ≤ (canPhaseSwitches n hn x hx1).length :=
  List.length_pos_of_ne_nil (canPhaseSwitches_nonempty n hn x hx1)

/-- Applying `canPhaseSwitches n hn x hx1` to `π_x` produces `π_{x+1}`. -/
theorem applySwitchList_canPhaseSwitches (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    applySwitchList (blandMDP n hn) (canonicalPolicy n hn x (by omega))
      (canPhaseSwitches n hn x hx1) = canonicalPolicy n hn (x + 1) hx1 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [canPhaseSwitches_zero, applySwitchList_cons, applySwitchList_nil]
    simpa [enterEdge_val] using applySwitch_canonicalPolicy_zero_enter n hn
  · by_cases hodd : x % 2 = 1
    · rw [canPhaseSwitches_odd n hn hx1 hodd]
      exact oddPhases_result_in_next_canonical n hn hx1 hodd
    · have heven : x % 2 = 0 := by omega
      rw [canPhaseSwitches_even_pos n hn (Nat.pos_of_ne_zero hx0) hx1 heven,
        applySwitchList_cons, applySwitchList_cons, applySwitchList_nil]
      simpa [enterEdge_val, travelEdge_val, applySwitch_canonicalPolicy_even_enter] using
        applySwitch_evenMidPolicy_travel hn (Nat.pos_of_ne_zero hx0) hx1 heven

/-- Switch sequence advancing `π_0` to `π_m` for any `m ≤ 2 ^ n - 1`. -/
noncomputable def blandPrefixSwitches (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, m ≤ 2 ^ n - 1 → List (blandMDP n hn).AgentEdge
  | 0, _ => []
  | m + 1, hm =>
    blandPrefixSwitches n hn m (by omega) ++
      canPhaseSwitches n hn m (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)

@[simp] theorem blandPrefixSwitches_zero (n : ℕ) (hn : 1 ≤ n) (hm : 0 ≤ 2 ^ n - 1) :
    blandPrefixSwitches n hn 0 hm = [] := by rfl

theorem blandPrefixSwitches_succ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m + 1 ≤ 2 ^ n - 1) :
    blandPrefixSwitches n hn (m + 1) hm =
      blandPrefixSwitches n hn m (by omega) ++
        canPhaseSwitches n hn m (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega) := by rfl

theorem applySwitchList_blandPrefixSwitches (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (hm : m ≤ 2 ^ n - 1) :
    applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
      (blandPrefixSwitches n hn m hm) =
        canonicalPolicy n hn m (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blandPrefixSwitches_succ, applySwitchList_append, ih (by omega)]
    exact applySwitchList_canPhaseSwitches n hn m _

theorem blandPrefixSwitches_length_ge (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ n - 1) :
    m ≤ (blandPrefixSwitches n hn m hm).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blandPrefixSwitches_succ, List.length_append]
    have h1 := ih (by omega)
    have h2 := one_le_canPhaseSwitches_length n hn m
      (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)
    omega

/-- Complete list of Bland switches on `blandMDP n hn` starting at `π_0` and reaching
`optBlandPolicy n hn`. -/
noncomputable def blandFullSwitches (n : ℕ) (hn : 1 ≤ n) : List (blandMDP n hn).AgentEdge :=
  blandPrefixSwitches n hn (2 ^ n - 1) le_rfl ++ [stayEdge (hn := hn) ⟨n - 1, by omega⟩]

theorem blandFullSwitches_def (n : ℕ) (hn : 1 ≤ n) :
    blandFullSwitches n hn =
      blandPrefixSwitches n hn (2 ^ n - 1) le_rfl ++ [stayEdge (hn := hn) ⟨n - 1, by omega⟩] := by
  rfl

/-- Complete list of policies visited along `blandFullSwitches n hn` starting from `π_0`. -/
noncomputable def blandFullTrace (n : ℕ) (hn : 1 ≤ n) : List (Policy (blandMDP n hn)) :=
  switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) (blandFullSwitches n hn)

theorem blandFullTrace_def (n : ℕ) (hn : 1 ≤ n) :
    blandFullTrace n hn =
      switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (blandFullSwitches n hn) := by
  rfl

theorem blandFullTrace_ne_nil (n : ℕ) (hn : 1 ≤ n) : blandFullTrace n hn ≠ [] :=
  switchTrace_ne_nil _ _ _

@[simp] theorem blandFullTrace_head (n : ℕ) (hn : 1 ≤ n) :
    (blandFullTrace n hn).head (blandFullTrace_ne_nil n hn) =
      canonicalPolicy n hn 0 (by positivity) :=
  switchTrace_head _ _ _

@[simp] theorem blandFullTrace_getLast (n : ℕ) (hn : 1 ≤ n) :
    (blandFullTrace n hn).getLast (blandFullTrace_ne_nil n hn) = optBlandPolicy n hn := by
  dsimp only [blandFullTrace, blandFullSwitches]
  rw [switchTrace_getLast, applySwitchList_append,
    applySwitchList_blandPrefixSwitches, applySwitchList_cons, applySwitchList_nil]
  simpa [stayEdge_val] using applySwitch_canonicalPolicy_max_stay n hn

theorem blandFullTrace_length (n : ℕ) (hn : 1 ≤ n) :
    (blandFullTrace n hn).length = (blandFullSwitches n hn).length + 1 :=
  switchTrace_length _ _ _

theorem two_pow_le_blandFullSwitches_length (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n ≤ (blandFullSwitches n hn).length := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := blandPrefixSwitches_length_ge n hn (2 ^ n - 1) le_rfl
  rw [blandFullSwitches, List.length_append, List.length_singleton]; omega

/-- Every canonical policy `π_m` (`m < 2 ^ n`) is visited by `blandFullTrace n hn`. -/
theorem canonicalPolicy_mem_blandFullTrace (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (hm : m < 2 ^ n) :
    canonicalPolicy n hn m hm ∈ blandFullTrace n hn := by
  have hle : m ≤ 2 ^ n - 1 := by omega
  have hpref : ∃ suf : List (blandMDP n hn).AgentEdge,
      blandPrefixSwitches n hn (2 ^ n - 1) le_rfl = blandPrefixSwitches n hn m hle ++ suf := by
    have hrec : ∀ d k (hk : k ≤ 2 ^ n - 1), 2 ^ n - 1 - k = d → ∃ suf,
        blandPrefixSwitches n hn (2 ^ n - 1) le_rfl = blandPrefixSwitches n hn k hk ++ suf := by
      intro d; induction d with
      | zero =>
        intro k hk hd; obtain rfl : k = 2 ^ n - 1 := by omega
        exact ⟨[], by simp⟩
      | succ d ih =>
        intro k hk hd; have hk1 : k + 1 ≤ 2 ^ n - 1 := by omega
        obtain ⟨suf, hsuf⟩ := ih (k + 1) hk1 (by omega)
        rw [blandPrefixSwitches_succ] at hsuf
        exact ⟨canPhaseSwitches n hn k _ ++ suf, by simpa [List.append_assoc] using hsuf⟩
    exact hrec (2 ^ n - 1 - m) m hle rfl
  obtain ⟨suf, hsuf⟩ := hpref
  have hsplit : blandFullSwitches n hn =
      blandPrefixSwitches n hn m hle ++ (suf ++ [stayEdge (hn := hn) ⟨n - 1, by omega⟩]) := by
    rw [blandFullSwitches, hsuf, List.append_assoc]
  have heq : canonicalPolicy n hn m hm =
      (blandFullTrace n hn)[(blandPrefixSwitches n hn m hle).length]'(by
        rw [blandFullTrace_length, hsplit, List.length_append]; omega) := by
    have hidx : (blandPrefixSwitches n hn m hle).length <
        (switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
          (blandFullSwitches n hn)).length := by
      rw [switchTrace_length, hsplit, List.length_append]; omega
    have h1 : (blandFullTrace n hn)[(blandPrefixSwitches n hn m hle).length]'(by
        rw [blandFullTrace_length, hsplit, List.length_append]; omega) =
      (switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (blandFullSwitches n hn))[(blandPrefixSwitches n hn m hle).length]'hidx := rfl
    rw [h1, switchTrace_getElem _ _ _ _ (by rw [hsplit, List.length_append]; omega)]
    have htake : (blandFullSwitches n hn).take (blandPrefixSwitches n hn m hle).length =
        blandPrefixSwitches n hn m hle := by rw [hsplit, List.take_left]
    rw [htake, applySwitchList_blandPrefixSwitches]
  rw [heq]; exact List.getElem_mem _

end FullBlandTrace

/-! ### Part 2: Step Classification, Unique Bland Run, Theorem 14, and Observations 15–16 -/

section StepClassification

/-- Complete classification of every switch step along `blandFullSwitches n hn`. -/
def BlandFullStepSpec (n : ℕ) (hn : 1 ≤ n) (π : Policy (blandMDP n hn))
    (e : (blandMDP n hn).AgentEdge) (π' : Policy (blandMDP n hn)) : Prop :=
  (blandMDP n hn).IsBlandStep (blandOrder n hn) π π' ∧
  (blandMDP n hn).IsWeakUnichain π ∧
  (blandMDP n hn).IsWeakUnichain π' ∧
  ((π = canonicalPolicy n hn 0 (by positivity) ∧ e = enterEdge (hn := hn) ⟨0, hn⟩ ∧
      π' = canonicalPolicy n hn 1 (Nat.one_lt_two_pow (by omega))) ∨
   (∃ (x : ℕ) (_hx0 : 0 < x) (hx1 : x + 1 < 2 ^ n) (_ : x % 2 = 0),
     (π = canonicalPolicy n hn x (by omega) ∧ e = enterEdge (hn := hn) ⟨0, hn⟩ ∧
       π' = evenMidPolicy n hn x (by omega)) ∨
     (π = evenMidPolicy n hn x (by omega) ∧ e = travelEdge (hn := hn) ⟨0, hn⟩ ∧
       π' = canonicalPolicy n hn (x + 1) hx1)) ∨
   (∃ (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1), OddStepSpec n hn x hx1 hodd π e π') ∨
   (π = canonicalPolicy n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos) ∧
      e = stayEdge (hn := hn) ⟨n - 1, by omega⟩ ∧ π' = optBlandPolicy n hn))

theorem blandFullStepSpec_iff (n : ℕ) (hn : 1 ≤ n) (π : Policy (blandMDP n hn))
    (e : (blandMDP n hn).AgentEdge) (π' : Policy (blandMDP n hn)) :
    BlandFullStepSpec n hn π e π' ↔
      (blandMDP n hn).IsBlandStep (blandOrder n hn) π π' ∧
      (blandMDP n hn).IsWeakUnichain π ∧
      (blandMDP n hn).IsWeakUnichain π' ∧
      ((π = canonicalPolicy n hn 0 (by positivity) ∧ e = enterEdge (hn := hn) ⟨0, hn⟩ ∧
          π' = canonicalPolicy n hn 1 (Nat.one_lt_two_pow (by omega))) ∨
       (∃ (x : ℕ) (_hx0 : 0 < x) (hx1 : x + 1 < 2 ^ n) (_ : x % 2 = 0),
         (π = canonicalPolicy n hn x (by omega) ∧ e = enterEdge (hn := hn) ⟨0, hn⟩ ∧
           π' = evenMidPolicy n hn x (by omega)) ∨
         (π = evenMidPolicy n hn x (by omega) ∧ e = travelEdge (hn := hn) ⟨0, hn⟩ ∧
           π' = canonicalPolicy n hn (x + 1) hx1)) ∨
       (∃ (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1), OddStepSpec n hn x hx1 hodd π e π') ∨
       (π = canonicalPolicy n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos) ∧
          e = stayEdge (hn := hn) ⟨n - 1, by omega⟩ ∧ π' = optBlandPolicy n hn)) :=
  Iff.rfl

private lemma canPhaseSwitches_traceStepAll (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    TraceStepAll (blandMDP n hn) (canonicalPolicy n hn x (by omega))
      (canPhaseSwitches n hn x hx1) (BlandFullStepSpec n hn) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [canPhaseSwitches_zero, traceStepAll_singleton]
    have h1 : (0 : ℕ) + 1 < 2 ^ n := hx1
    have heq : (blandMDP n hn).applySwitch (canonicalPolicy n hn 0 (by positivity))
        (enterEdge (hn := hn) ⟨0, hn⟩).1.1 (enterEdge (hn := hn) ⟨0, hn⟩).1.2
        (enterEdge (hn := hn) ⟨0, hn⟩).2 = canonicalPolicy n hn 1 h1 := by
      simpa [enterEdge_val] using applySwitch_canonicalPolicy_zero_enter n hn
    rw [heq]
    exact ⟨isBlandStep_canonicalPolicy_zero n hn, pi0_isWeakUnichain n hn,
      canonicalPolicy_isWeakUnichain n hn 1 h1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · by_cases hodd : x % 2 = 1
    · rw [canPhaseSwitches_odd n hn hx1 hodd]
      exact traceStepAll_mono (oddCanonicalSwitches_traceStepAll n hn hx1 hodd)
        fun _ _ _ h ↦ by
          have h' := (oddStepSpec_iff n hn x hx1 hodd _ _ _).mp h
          exact ⟨h'.1, h'.2.1, h'.2.2.1, Or.inr (Or.inr (Or.inl ⟨x, hx1, hodd, h⟩))⟩
    · have heven : x % 2 = 0 := by omega
      have hpos : 0 < x := Nat.pos_of_ne_zero hx0
      rw [canPhaseSwitches_even_pos n hn hpos hx1 heven,
        show [enterEdge (hn := hn) ⟨0, hn⟩, travelEdge (hn := hn) ⟨0, hn⟩] =
          [enterEdge (hn := hn) ⟨0, hn⟩] ++ [travelEdge (hn := hn) ⟨0, hn⟩] from rfl,
        traceStepAll_append, traceStepAll_singleton, traceStepAll_singleton]
      have heq1 : (blandMDP n hn).applySwitch (canonicalPolicy n hn x (by omega))
          (enterEdge (hn := hn) ⟨0, hn⟩).1.1 (enterEdge (hn := hn) ⟨0, hn⟩).1.2
          (enterEdge (hn := hn) ⟨0, hn⟩).2 = evenMidPolicy n hn x (by omega) := by
        simpa [enterEdge_val] using applySwitch_canonicalPolicy_even_enter hn (by omega)
      have hap1 : applySwitchList (blandMDP n hn) (canonicalPolicy n hn x (by omega))
          [enterEdge (hn := hn) ⟨0, hn⟩] = evenMidPolicy n hn x (by omega) := by
        simpa [applySwitchList_cons, applySwitchList_nil] using heq1
      have heq2 : (blandMDP n hn).applySwitch (evenMidPolicy n hn x (by omega))
          (travelEdge (hn := hn) ⟨0, hn⟩).1.1 (travelEdge (hn := hn) ⟨0, hn⟩).1.2
          (travelEdge (hn := hn) ⟨0, hn⟩).2 = canonicalPolicy n hn (x + 1) hx1 := by
        simpa [travelEdge_val] using applySwitch_evenMidPolicy_travel hn hpos hx1 heven
      rw [hap1, heq1, heq2]
      exact ⟨⟨isBlandStep_canonicalPolicy_even_enter hn hx1 heven,
          canonicalPolicy_isWeakUnichain n hn x (by omega),
          evenMidPolicy_isWeakUnichain hn hx1 heven,
          Or.inr (Or.inl ⟨x, hpos, hx1, heven, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩,
        ⟨isBlandStep_evenMidPolicy_travel hn hpos hx1 heven,
          evenMidPolicy_isWeakUnichain hn hx1 heven,
          canonicalPolicy_isWeakUnichain n hn (x + 1) hx1,
          Or.inr (Or.inl ⟨x, hpos, hx1, heven, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩⟩

/-- Every step along `blandFullSwitches n hn` satisfies `BlandFullStepSpec n hn`. -/
theorem blandFullSwitches_traceStepAll (n : ℕ) (hn : 1 ≤ n) :
    TraceStepAll (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
      (blandFullSwitches n hn) (BlandFullStepSpec n hn) := by
  have hpref : ∀ m (hm : m ≤ 2 ^ n - 1),
      TraceStepAll (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (blandPrefixSwitches n hn m hm) (BlandFullStepSpec n hn) := by
    intro m; induction m with
    | zero => intro _; rw [blandPrefixSwitches_zero]; exact traceStepAll_nil _ _ _
    | succ m ih =>
      intro hm; rw [blandPrefixSwitches_succ, traceStepAll_append]
      refine ⟨ih (by omega), ?_⟩
      rw [applySwitchList_blandPrefixSwitches]
      exact canPhaseSwitches_traceStepAll n hn m _
  rw [blandFullSwitches, traceStepAll_append]
  refine ⟨hpref (2 ^ n - 1) le_rfl, ?_⟩
  rw [applySwitchList_blandPrefixSwitches, traceStepAll_singleton]
  have heq : (blandMDP n hn).applySwitch
      (canonicalPolicy n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos))
      (stayEdge (hn := hn) ⟨n - 1, by omega⟩).1.1
      (stayEdge (hn := hn) ⟨n - 1, by omega⟩).1.2
      (stayEdge (hn := hn) ⟨n - 1, by omega⟩).2 = optBlandPolicy n hn := by
    simpa [stayEdge_val] using applySwitch_canonicalPolicy_max_stay n hn
  rw [heq]
  exact ⟨isBlandStep_canonicalPolicy_max n hn,
    canonicalPolicy_isWeakUnichain n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos),
    optBlandPolicy_isWeakUnichain n hn, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/-- `blandFullTrace n hn` is a valid terminating Bland PolicyIteration run from `π_0` on
`blandMDP n hn`. -/
theorem blandFullTrace_isPIRun (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn))
      (canonicalPolicy n hn 0 (by positivity)) (blandFullTrace n hn) := by
  rw [MDP.isPIRun_iff]
  refine ⟨blandFullTrace_ne_nil n hn, blandFullTrace_head n hn, ?_, ?_⟩
  · exact isChain_switchTrace_of_traceStepAll
      (traceStepAll_mono (blandFullSwitches_traceStepAll n hn) fun _ _ _ h ↦ ⟨h.1.isPIStep, h.1⟩)
  · rw [blandFullTrace_getLast]; exact optBlandPolicy_not_exists_isImprovingSwitch n hn

/-- Uniqueness of terminating Bland runs on `blandMDP n hn` from any initial policy `π₀`. -/
theorem isPIRun_bland_unique {n : ℕ} {hn : 1 ≤ n} {π₀ : Policy (blandMDP n hn)}
    {tr₁ tr₂ : List (Policy (blandMDP n hn))}
    (h₁ : (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn)) π₀ tr₁)
    (h₂ : (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn)) π₀ tr₂) :
    tr₁ = tr₂ := by
  have hdet : ∀ (l₁ l₂ : List (Policy (blandMDP n hn))) (π : Policy (blandMDP n hn)),
      (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn)) π l₁ →
      (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn)) π l₂ →
      l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro _ _ h1 _; exact absurd rfl ((MDP.isPIRun_iff _ _ _ _).mp h1).1
    | cons a₁ t₁ ih =>
      intro l₂ π h1 h2
      cases l₂ with
      | nil => exact absurd rfl ((MDP.isPIRun_iff _ _ _ _).mp h2).1
      | cons a₂ t₂ =>
        obtain ⟨_, hhd1, hch1, hlast1⟩ := (MDP.isPIRun_iff _ _ _ _).mp h1
        obtain ⟨_, hhd2, hch2, hlast2⟩ := (MDP.isPIRun_iff _ _ _ _).mp h2
        have ha1 : a₁ = π := hhd1
        have ha2 : a₂ = π := hhd2
        cases ha1; cases ha2
        cases t₁ with
        | nil =>
          cases t₂ with
          | nil => rfl
          | cons b₂ s₂ =>
            rw [List.isChain_cons_cons] at hch2
            obtain ⟨u, v, himp, _, _⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hch2.1.2
            rw [List.getLast_singleton] at hlast1
            exact absurd ⟨u, v, himp⟩ hlast1
        | cons b₁ s₁ =>
          cases t₂ with
          | nil =>
            rw [List.isChain_cons_cons] at hch1
            obtain ⟨u, v, himp, _, _⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hch1.1.2
            rw [List.getLast_singleton] at hlast2
            exact absurd ⟨u, v, himp⟩ hlast2
          | cons b₂ s₂ =>
            rw [List.isChain_cons_cons] at hch1 hch2
            have hb : b₁ = b₂ :=
              hch1.1.2.unique (blandOrder_injective n hn) hch2.1.2
            cases hb
            have hr1 : (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn))
                b₁ (b₁ :: s₁) := (MDP.isPIRun_iff _ _ _ _).mpr
              ⟨List.cons_ne_nil _ _, rfl, hch1.2,
                by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast1⟩
            have hr2 : (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn))
                b₁ (b₁ :: s₂) := (MDP.isPIRun_iff _ _ _ _).mpr
              ⟨List.cons_ne_nil _ _, rfl, hch2.2,
                by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast2⟩
            exact congrArg (a₁ :: ·) (ih (b₁ :: s₂) b₁ hr1 hr2)
  exact hdet tr₁ tr₂ π₀ h₁ h₂

theorem blandFullTrace_unique {n : ℕ} {hn : 1 ≤ n} {tr : List (Policy (blandMDP n hn))}
    (h : (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn))
      (canonicalPolicy n hn 0 (by positivity)) tr) :
    tr = blandFullTrace n hn :=
  isPIRun_bland_unique h (blandFullTrace_isPIRun n hn)

/-- **Theorem 14 (`\label{exp auf B}`, `main_arXiv.tex:1406-1408`)**: starting from the weak
unichain canonical policy `π_0`, Bland's policy iteration on `blandMDP n hn` visits all `2 ^ n`
canonical policies and performs at least `2 ^ n` improving switches (`2 ^ n < tr.length`). -/
theorem bland_exp_on_B (n : ℕ) (hn : 1 ≤ n) :
    ∃ π₀ : Policy (blandMDP n hn), (blandMDP n hn).IsWeakUnichain π₀ ∧
      ∃ tr : List (Policy (blandMDP n hn)),
        (blandMDP n hn).IsPIRun ((blandMDP n hn).IsBlandStep (blandOrder n hn)) π₀ tr ∧
        (∀ x (hx : x < 2 ^ n), canonicalPolicy n hn x hx ∈ tr) ∧
        2 ^ n ≤ tr.length - 1 := by
  refine ⟨canonicalPolicy n hn 0 (by positivity), pi0_isWeakUnichain n hn, blandFullTrace n hn,
    blandFullTrace_isPIRun n hn, fun x hx ↦ canonicalPolicy_mem_blandFullTrace n hn hx, ?_⟩
  rw [blandFullTrace_length]; simpa using two_pow_le_blandFullSwitches_length n hn

private lemma edge_eq_enterEdge_inj {n : ℕ} {hn : 1 ≤ n} {i j : Fin n}
    (h : enterEdge (hn := hn) i = enterEdge (hn := hn) j) : i = j := by
  have h1 := congrArg (fun x : (blandMDP n hn).AgentEdge ↦ x.1.1) h
  simpa [enterEdge_val] using h1

private lemma edge_eq_skipEdge_inj {n : ℕ} {hn : 1 ≤ n} {i j : Fin n}
    (h : skipEdge (hn := hn) i = skipEdge (hn := hn) j) : i = j := by
  have h1 := congrArg (fun x : (blandMDP n hn).AgentEdge ↦ x.1.1) h
  simpa [skipEdge_val] using h1

/-- **Observation 15 (`\label{red costs in ai}`, `main_arXiv.tex:1412-1440`)**: along
`blandFullSwitches n hn`, every `skip(i)` switch strictly beats `board(i)` in reduced cost, and
every `enter(i)` switch strictly beats both `skip(i)` and `board(i)` in reduced cost. -/
theorem obs_red_costs_in_ai (n : ℕ) (hn : 1 ≤ n)
    {l₁ l₂ : List (blandMDP n hn).AgentEdge} {e : (blandMDP n hn).AgentEdge}
    (hsplit : blandFullSwitches n hn = l₁ ++ e :: l₂) :
    let π := applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
    (∀ i : Fin n, e = skipEdge (hn := hn) i →
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl .t) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (aNext i))) ∧
    (∀ i : Fin n, e = enterEdge (hn := hn) i →
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl (aNext i)) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (.b i)) ∧
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl .t) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (.b i))) := by
  dsimp only
  have hspec := traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e l₂ hsplit
  set π := applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
  have h1 : ∀ i : Fin n, e = skipEdge (hn := hn) i →
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl .t) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (aNext i)) := by
    intro i rfl
    rcases hspec.2.2.2 with ⟨_, heq, _⟩ | ⟨x, _, _, _, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ |
        ⟨x, hx1, hodd, hodd_spec⟩ | ⟨_, heq, _⟩
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · rw [oddStepSpec_iff] at hodd_spec
      rcases hodd_spec.2.2.2 with ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, heq, _⟩ |
          ⟨_, heq, _⟩ | ⟨k, _, _, heq, _⟩ | ⟨hpi, heq, _⟩ | ⟨k, _, _, heq, _⟩ |
          ⟨_, _, heq, _⟩
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (fun z : (blandMDP n hn).AgentEdge ↦ z.1.1) heq; simp at this
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · obtain rfl := edge_eq_skipEdge_inj heq
        rw [hpi]
        exact (oddAfterPhase5_isBlandStep hn hx1 hodd).2
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
  have h2 : ∀ i : Fin n, e = enterEdge (hn := hn) i →
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl (aNext i)) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (.b i)) ∧
      (blandMDP n hn).reducedCost π (.a i) (Sum.inl .t) <
        (blandMDP n hn).reducedCost π (.a i) (Sum.inl (.b i)) := by
    intro i rfl
    rcases hspec.2.2.2 with ⟨hpi, heq, _⟩ | ⟨x, hx0, hx1, heven, ⟨hpi, heq, _⟩ | ⟨_, heq, _⟩⟩ |
        ⟨x, hx1, hodd, hodd_spec⟩ | ⟨_, heq, _⟩
    · obtain rfl := edge_eq_enterEdge_inj heq
      have h1_lt : (0 : ℕ) + 1 < 2 ^ n := by
        simpa using Nat.one_lt_two_pow (show n ≠ 0 by omega)
      rw [hpi]
      exact ⟨reducedCost_canonicalPolicy_even_enter_gt_skip hn h1_lt rfl,
        reducedCost_canonicalPolicy_even_enter_gt_board hn h1_lt rfl⟩
    · obtain rfl := edge_eq_enterEdge_inj heq
      rw [hpi]
      exact ⟨reducedCost_canonicalPolicy_even_enter_gt_skip hn hx1 heven,
        reducedCost_canonicalPolicy_even_enter_gt_board hn hx1 heven⟩
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · rw [oddStepSpec_iff] at hodd_spec
      rcases hodd_spec.2.2.2 with ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨hpi, heq, _⟩ |
          ⟨_, heq, _⟩ | ⟨k, _, _, heq, _⟩ | ⟨_, heq, _⟩ | ⟨k, _, _, heq, _⟩ |
          ⟨_, _, heq, _⟩
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · obtain rfl := edge_eq_enterEdge_inj heq
        rw [hpi]
        exact ⟨(oddAfterPhase3Enter_isBlandStep hn hx1 hodd).2.1,
          (oddAfterPhase3Enter_isBlandStep hn hx1 hodd).2.2⟩
      · have := congrArg (fun z : (blandMDP n hn).AgentEdge ↦ z.1.1) heq; simp at this
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
      · have := congrArg (blandOrder n hn) heq; simp at this; omega
    · have := congrArg (blandOrder n hn) heq; simp at this; omega
  exact ⟨h1, h2⟩

private lemma not_improving_travel_of_isBlandStep_nonTravel {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    {e : (blandMDP n hn).AgentEdge} (hte : e.1.1 ≠ .t)
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π
      ((blandMDP n hn).applySwitch π e.1.1 e.1.2 e.2))
    (i : Fin n) : ¬ (blandMDP n hn).IsImprovingSwitch π .t (Sum.inl (.a i)) := by
  intro himp
  obtain ⟨u, v, himp_e, heq_e, hmin⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hbl
  have hut : u ≠ .t := by
    rintro rfl
    have h1 := congrFun (congrArg Policy.toFun heq_e) .t
    simp only [MDP.applySwitch_apply, ite_eq_right hte.symm, ↓reduceIte] at h1
    have hrc := (blandMDP n hn).reducedCost_self hwu .t
    rw [h1] at hrc; linarith [himp_e.reducedCost_pos]
  have he_lt : n + 1 ≤ blandOrder n hn ⟨(u, v), himp_e.mem_agentEdges⟩ := by
    cases u with
    | t => exact absurd rfl hut
    | a r => have := (blandOrder_a_bounds himp_e.mem_agentEdges).1; omega
    | b r => have := (blandOrder_b_bounds himp_e.mem_agentEdges).1; omega
    | d =>
      obtain rfl := (mem_agentEdges_d_iff v).mp himp_e.mem_agentEdges
      rw [blandOrder_dummy]; omega
    | s =>
      obtain rfl := (mem_agentEdges_s_iff v).mp himp_e.mem_agentEdges
      rw [blandOrder_sink]; omega
  have ht_le : blandOrder n hn ⟨(.t, Sum.inl (.a i)), himp.mem_agentEdges⟩ ≤ n := by
    rw [blandOrder_travel]; exact i.isLt
  have hle := hmin .t (Sum.inl (.a i)) himp
  omega

/-- **Observation 16 (`\label{only one point improving}`, `main_arXiv.tex:1442-1453`)**: at
every policy visited along `blandFullTrace n hn`, at most one edge `travel(i)` is improving. -/
theorem obs_only_one_travel_improving (n : ℕ) (hn : 1 ≤ n)
    {π : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn) {i j : Fin n}
    (hi : (blandMDP n hn).IsImprovingSwitch π .t (Sum.inl (.a i)))
    (hj : (blandMDP n hn).IsImprovingSwitch π .t (Sum.inl (.a j))) : i = j := by
  rw [blandFullTrace_def, mem_switchTrace_iff] at hmem
  rcases hmem with ⟨l₁, e, l₂, hsplit, rfl⟩ | rfl
  · have hspec := traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e l₂ hsplit
    set π := applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
    rcases hspec.2.2.2 with ⟨_, rfl, _⟩ | ⟨x, hx0, hx1, heven, ⟨_, rfl, _⟩ | ⟨hpi, rfl, _⟩⟩ |
        ⟨x, hx1, hodd, hodd_spec⟩ | ⟨_, rfl, _⟩
    · exact absurd hi (not_improving_travel_of_isBlandStep_nonTravel hspec.2.1 (by simp) hspec.1 i)
    · exact absurd hi (not_improving_travel_of_isBlandStep_nonTravel hspec.2.1 (by simp) hspec.1 i)
    · rw [hpi] at hi hj
      by_contra hij
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0
        exact not_isImprovingSwitch_evenMidPolicy_travel_of_ne_zero hn hx0 hx1 heven
          (fun h ↦ hij h.symm) hj
      · exact not_isImprovingSwitch_evenMidPolicy_travel_of_ne_zero hn hx0 hx1 heven hi0 hi
    · rw [oddStepSpec_iff] at hodd_spec
      rcases hodd_spec.2.2.2 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ |
          ⟨hpi, rfl, _⟩ | ⟨k, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨k, _, _, rfl, _⟩ |
          ⟨_, _, rfl, _⟩
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · rw [hpi] at hi hj
        have hno := (oddAfterPhase3_isBlandStep hn hx1 hodd).2
        by_contra hij
        by_cases hil : i = ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩
        · subst hil; exact hno j (fun h ↦ hij h.symm) hj
        · exact hno i hil hi
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
      · exact absurd hi
          (not_improving_travel_of_isBlandStep_nonTravel hodd_spec.2.1 (by simp) hodd_spec.1 i)
    · exact absurd hi (not_improving_travel_of_isBlandStep_nonTravel hspec.2.1 (by simp) hspec.1 i)
  · have hlast : applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (blandFullSwitches n hn) = optBlandPolicy n hn := by
      have h1 : (blandFullTrace n hn).getLast (blandFullTrace_ne_nil n hn) =
          applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
            (blandFullSwitches n hn) := switchTrace_getLast _ _ _
      exact h1.symm.trans (blandFullTrace_getLast n hn)
    rw [hlast] at hi
    exact absurd ⟨.t, Sum.inl (.a i), hi⟩ (optBlandPolicy_not_exists_isImprovingSwitch n hn)

end StepClassification

end Papers.arxiv_2309_14034
