module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.AlgorithmDefs

/-!
# Newton-Type Algorithm Loop, Trace, and Step Specifications (Section 3.4)

Formalization of Algorithm 1 (`algoInit`, `algoStep`, `algoTrace`, `algoOracleCalls`) and its
exhaustive `optimal`, `cont`, and `infeasible` specifications from Section 3.4 of Kristóf Bérczi,
Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II:
weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.algoInit`, `Papers.arxiv_2302_13414.algoStep`,
  `Papers.arxiv_2302_13414.algoTrace`, `Papers.arxiv_2302_13414.algoOracleCalls`: algorithm
  initialization, step transition, execution trace, and oracle-call counter.
- `Papers.arxiv_2302_13414.algoOracleCalls_le`,
  `Papers.arxiv_2302_13414.algoOracleCalls_of_running`: exact oracle-call counts along traces.
- `Papers.arxiv_2302_13414.algoStep_optimal_iff`,
  `Papers.arxiv_2302_13414.algoStep_cont_next_eq`,
  `Papers.arxiv_2302_13414.algoStep_cont_spec`,
  `Papers.arxiv_2302_13414.algoStep_infeasible_spec`: exhaustive characterizations of every
  step outcome.

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`,
  , lines 590–804): `algoInit`, `algoStep`, `algoTrace`,
  `algoOracleCalls`.

## Formalization Notes

- In Case 1 (`main_part_2.tex`, lines 612–625), when `μ(F_i) = μ(F*)` and `F_i \ S₀ = F* \ S₀`,
  `algoStep` outputs `.infeasible .c1_eq_infeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

section AlgorithmSpecs

variable {S : Type*} [DecidableEq S]


/-- Initial subproblem solver state `(d₀, D₀, none, none, none, F₀)`, making one oracle call to
compute `F₀`. -/
noncomputable def algoInit (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) : AlgoState S :=
  let d₀ := initDelta b
  let D₀ := initDeltaShift b
  { d := d₀, D := D₀, X := none, Y := none, Z := none,
    F := oracle (curCost b FStar c w d₀ D₀) }

/-- Single subproblem solver transition from state `st` (making one oracle call iff `.cont`). -/
noncomputable def algoStep (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) : StepOutcome S := by
  classical
  exact
    let ci := curCost b FStar c w st.d st.D
    if setCost ci FStar ≤ setCost ci st.F then
      .optimal st.d st.D
    else if mu w b.S₀ st.F = mu w b.S₀ FStar then
      stepCase1 oracle b FStar c w st
    else if mu w b.S₀ st.F < mu w b.S₀ FStar then
      match st.Z with
      | none => stepCase2 oracle b FStar c w st
      | some Z => stepCase3 oracle b FStar c w st Z
    else
      match st.X with
      | none => stepCase4 oracle b FStar c w st
      | some X => stepCase5 oracle b FStar c w st X

/-- Execution trace `i ↦ AlgoRunState S` generated from `algoInit` by iterating `algoStep`. -/
noncomputable def algoTrace (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) : ℕ → AlgoRunState S
  | 0 => .running (algoInit oracle b FStar c w)
  | i + 1 =>
    match algoTrace oracle b FStar c w i with
    | .running st =>
      match algoStep oracle b FStar c w st with
      | .cont _ _ _ next => .running next
      | .optimal d D => .optimal d D
      | .infeasible _ => .infeasible
    | .optimal d D => .optimal d D
    | .infeasible => .infeasible

/-- Cumulative number of oracle calls performed along `algoTrace` up to step `i`. -/
noncomputable def algoOracleCalls (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    match algoTrace oracle b FStar c w i with
    | .running st =>
      match algoStep oracle b FStar c w st with
      | .cont _ _ _ _ => algoOracleCalls oracle b FStar c w i + 1
      | .optimal _ _ => algoOracleCalls oracle b FStar c w i
      | .infeasible _ => algoOracleCalls oracle b FStar c w i
    | .optimal _ _ => algoOracleCalls oracle b FStar c w i
    | .infeasible => algoOracleCalls oracle b FStar c w i

lemma algoInit_def (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    algoInit oracle b FStar c w =
      { d := initDelta b, D := initDeltaShift b, X := none, Y := none, Z := none,
        F := oracle (curCost b FStar c w (initDelta b) (initDeltaShift b)) } := rfl

@[simp] lemma algoInit_d (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).d = initDelta b := rfl

@[simp] lemma algoInit_D (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).D = initDeltaShift b := rfl

@[simp] lemma algoInit_X (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).X = none := rfl

@[simp] lemma algoInit_Y (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).Y = none := rfl

@[simp] lemma algoInit_Z (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).Z = none := rfl

@[simp] lemma algoInit_F (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    (algoInit oracle b FStar c w).F =
      oracle (curCost b FStar c w (initDelta b) (initDeltaShift b)) := rfl

@[simp, grind =] lemma algoTrace_zero (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    algoTrace oracle b FStar c w 0 = .running (algoInit oracle b FStar c w) := rfl

lemma algoTrace_succ (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (i : ℕ) :
    algoTrace oracle b FStar c w (i + 1) =
      match algoTrace oracle b FStar c w i with
      | .running st =>
        match algoStep oracle b FStar c w st with
        | .cont _ _ _ next => .running next
        | .optimal d D => .optimal d D
        | .infeasible _ => .infeasible
      | .optimal d D => .optimal d D
      | .infeasible => .infeasible := rfl

lemma algoTrace_succ_running {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {st : AlgoState S}
    (h : algoTrace oracle b FStar c w i = .running st) :
    algoTrace oracle b FStar c w (i + 1) =
      match algoStep oracle b FStar c w st with
      | .cont _ _ _ next => .running next
      | .optimal d D => .optimal d D
      | .infeasible _ => .infeasible := by
  rw [algoTrace_succ, h]

@[simp] lemma algoOracleCalls_zero (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) :
    algoOracleCalls oracle b FStar c w 0 = 1 := rfl

/-- At step `i`, `algoTrace` has made at most `i + 1` oracle calls. -/
theorem algoOracleCalls_le (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (i : ℕ) :
    algoOracleCalls oracle b FStar c w i ≤ i + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [algoOracleCalls]
    cases ht : algoTrace oracle b FStar c w i with
    | running st =>
      dsimp only
      cases hs : algoStep oracle b FStar c w st with
      | cont _ _ _ _ => dsimp only; exact Nat.add_le_add_right ih 1
      | optimal _ _ => dsimp only; exact ih.trans (Nat.le_succ _)
      | infeasible _ => dsimp only; exact ih.trans (Nat.le_succ _)
    | optimal _ _ => dsimp only; exact ih.trans (Nat.le_succ _)
    | infeasible => dsimp only; exact ih.trans (Nat.le_succ _)

/-- While `algoTrace` is still `.running`, it has made `i + 1` oracle calls. -/
theorem algoOracleCalls_of_running {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {i : ℕ} {st : AlgoState S},
      algoTrace oracle b FStar c w i = .running st →
      algoOracleCalls oracle b FStar c w i = i + 1
  | 0, _, _ => rfl
  | i + 1, st', h => by
    rw [algoTrace_succ] at h
    cases ht : algoTrace oracle b FStar c w i with
    | optimal _ _ => rw [ht] at h; simp at h
    | infeasible => rw [ht] at h; simp at h
    | running st =>
      rw [ht] at h
      dsimp only at h
      cases hs : algoStep oracle b FStar c w st with
      | optimal _ _ => rw [hs] at h; simp at h
      | infeasible _ => rw [hs] at h; simp at h
      | cont _ _ _ next =>
        rw [algoOracleCalls, ht]
        dsimp only
        rw [hs]
        dsimp only
        rw [algoOracleCalls_of_running ht]

/-! #### Characterization lemmas for `algoStep` -/

/-- `algoStep` returns `.optimal d D` iff `F*` is already optimal at `curCost ... st.d st.D`. -/
theorem algoStep_optimal_iff {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {d D : ℝ} :
    algoStep oracle b FStar c w st = .optimal d D ↔
      setCost (curCost b FStar c w st.d st.D) FStar ≤
          setCost (curCost b FStar c w st.d st.D) st.F ∧
        d = st.d ∧ D = st.D := by
  classical
  dsimp only [algoStep]
  by_cases h0 : setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F
  · simp [h0, eq_comm]
  simp only [h0, ↓reduceIte, false_and, iff_false]
  by_cases h1 : mu w b.S₀ st.F = mu w b.S₀ FStar
  · simp only [h1, ↓reduceIte]
    exact (stepCase_not_optimal (oracle := oracle) (b := b) (FStar := FStar)
      (c := c) (w := w) (st := st) ∅ ∅ d D).1
  simp only [h1, ↓reduceIte]
  by_cases h2 : mu w b.S₀ st.F < mu w b.S₀ FStar
  · simp only [h2, ↓reduceIte]
    cases st.Z with
    | none =>
      exact (stepCase_not_optimal (oracle := oracle) (b := b) (FStar := FStar)
        (c := c) (w := w) (st := st) ∅ ∅ d D).2.1
    | some Z =>
      exact (stepCase_not_optimal (oracle := oracle) (b := b) (FStar := FStar)
        (c := c) (w := w) (st := st) Z ∅ d D).2.2.1
  simp only [h2, ↓reduceIte]
  cases st.X with
  | none =>
    exact (stepCase_not_optimal (oracle := oracle) (b := b) (FStar := FStar)
      (c := c) (w := w) (st := st) ∅ ∅ d D).2.2.2.1
  | some X =>
    exact (stepCase_not_optimal (oracle := oracle) (b := b) (FStar := FStar)
      (c := c) (w := w) (st := st) ∅ X d D).2.2.2.2

private lemma algoStep_nonopt_cases {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {res : StepOutcome S}
    (h : algoStep oracle b FStar c w st = res) (hne : ∀ d D, res ≠ .optimal d D) :
    setCost (curCost b FStar c w st.d st.D) st.F <
        setCost (curCost b FStar c w st.d st.D) FStar ∧
      ((mu w b.S₀ st.F = mu w b.S₀ FStar ∧ res = stepCase1 oracle b FStar c w st) ∨
        (mu w b.S₀ st.F < mu w b.S₀ FStar ∧
          ((st.Z = none ∧ res = stepCase2 oracle b FStar c w st) ∨
            (∃ Z, st.Z = some Z ∧ res = stepCase3 oracle b FStar c w st Z))) ∨
        (mu w b.S₀ FStar < mu w b.S₀ st.F ∧
          ((st.X = none ∧ res = stepCase4 oracle b FStar c w st) ∨
            (∃ X, st.X = some X ∧ res = stepCase5 oracle b FStar c w st X)))) := by
  classical
  dsimp only [algoStep] at h
  by_cases h0 : setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F
  · rw [ite_eq_left h0] at h
    exact absurd h.symm (hne st.d st.D)
  rw [ite_eq_right h0] at h
  refine ⟨lt_of_not_ge h0, ?_⟩
  by_cases h1 : mu w b.S₀ st.F = mu w b.S₀ FStar
  · rw [ite_eq_left h1] at h
    exact Or.inl ⟨h1, h.symm⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : mu w b.S₀ st.F < mu w b.S₀ FStar
  · rw [ite_eq_left h2] at h
    refine Or.inr (Or.inl ⟨h2, ?_⟩)
    cases hz : st.Z with
    | none => rw [hz] at h; exact Or.inl ⟨rfl, h.symm⟩
    | some Z => rw [hz] at h; exact Or.inr ⟨Z, rfl, h.symm⟩
  · rw [ite_eq_right h2] at h
    refine Or.inr (Or.inr ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1), ?_⟩)
    cases hx : st.X with
    | none => rw [hx] at h; exact Or.inl ⟨rfl, h.symm⟩
    | some X => rw [hx] at h; exact Or.inr ⟨X, rfl, h.symm⟩

/-- Basic transition identities whenever `algoStep` produces `.cont case δ Δ next`. -/
theorem algoStep_cont_next_eq {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    {next : AlgoState S} (h : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    setCost (curCost b FStar c w st.d st.D) st.F <
        setCost (curCost b FStar c w st.d st.D) FStar ∧
      next.d = st.d + δ ∧ next.D = st.D + Δ ∧
      next.F = oracle (curCost b FStar c w next.d next.D) ∧
      case.isInfeasible = false := by
  obtain ⟨hlt, hbr⟩ := algoStep_nonopt_cases h (fun _ _ ↦ by simp)
  rcases hbr with ⟨_, h1⟩ | ⟨_, ⟨_, h2⟩ | ⟨Z, _, h3⟩⟩ | ⟨_, ⟨_, h4⟩ | ⟨X, _, h5⟩⟩
  · obtain ⟨hd, hD, hF, (hC | hC)⟩ := stepCase1_cont h1.symm <;>
      rcases hC with ⟨rfl, _⟩ <;> exact ⟨hlt, hd, hD, hF, rfl⟩
  · obtain ⟨hd, hD, hF, (hC | hC | hC | hC)⟩ := stepCase2_cont h2.symm <;>
      rcases hC with ⟨rfl, _⟩ <;> exact ⟨hlt, hd, hD, hF, rfl⟩
  · obtain ⟨hd, hD, hF, (hC | hC | hC | hC)⟩ := stepCase3_cont h3.symm <;>
      rcases hC with ⟨rfl, _⟩ <;> exact ⟨hlt, hd, hD, hF, rfl⟩
  · obtain ⟨hd, hD, hF, (hC | hC | hC | hC)⟩ := stepCase4_cont h4.symm <;>
      rcases hC with ⟨rfl, _⟩ <;> exact ⟨hlt, hd, hD, hF, rfl⟩
  · obtain ⟨hd, hD, hF, (hC | hC | hC | hC)⟩ := stepCase5_cont h5.symm <;>
      rcases hC with ⟨rfl, _⟩ <;> exact ⟨hlt, hd, hD, hF, rfl⟩

/-- Exhaustive case characterization of `algoStep ... st = .cont case δ Δ next`. -/
theorem algoStep_cont_spec {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    {next : AlgoState S} (h : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    match case with
    | .c1_eq_infeasible | .c1_2_2 | .c2_1_2_2 | .c2_2_2_2 | .c3_1_2_2 | .c3_2_2_2
    | .c4_1_2_2 | .c4_2_2_2 | .c5_1_2_2 | .c5_2_2_2 => False
    | .c1_1 =>
      mu w b.S₀ st.F = mu w b.S₀ FStar ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧
        δ = f1 w b.S₀ FStar ci st.F ∧ Δ = 0 ∧ leTop (st.d + st.D + δ) b.uin ∧
        next.X = none ∧ next.Y = some st.F ∧ next.Z = none
    | .c1_2_1 =>
      mu w b.S₀ st.F = mu w b.S₀ FStar ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧
        ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧ uin < st.d + st.D + f1 w b.S₀ FStar ci st.F ∧
          δ = f1 w b.S₀ FStar ci st.F ∧ Δ = f2 w b.S₀ FStar uin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = some st.F ∧ next.Z = none
    | .c2_1_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
        δ = 0 ∧ Δ = f3 w b.S₀ FStar ci st.F ∧
        leTop (st.D + Δ) b.uout ∧ leTop (st.d + st.D + Δ) b.uin ∧
        next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c2_1_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
        leTop (st.D + f3 w b.S₀ FStar ci st.F) b.uout ∧
        ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧ uin < st.d + st.D + f3 w b.S₀ FStar ci st.F ∧
          ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
          δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
          Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c2_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
        ∃ uout : ℝ, b.uout = (uout : WithTop ℝ) ∧ uout < st.D + f3 w b.S₀ FStar ci st.F ∧
          δ = f6 w b.S₀ FStar uout ci st.D st.F ∧ Δ = uout - st.D ∧
          leTop (st.d + δ + uout) b.uin ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c2_2_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
        ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧ b.uin = (uin : WithTop ℝ) ∧
          uout < st.D + f3 w b.S₀ FStar ci st.F ∧
          uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
          ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
          δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
          Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c3_1_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
        δ = f7 w b.S₀ FStar ci st.F Z ∧ Δ = f8 w b.S₀ FStar ci st.F Z ∧
        leTop (st.D + Δ) b.uout ∧ leTop (st.d + st.D + δ + Δ) b.uin ∧
        next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = some Z
    | .c3_1_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
        leTop (st.D + f8 w b.S₀ FStar ci st.F Z) b.uout ∧
        ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
          uin < st.d + st.D + f7 w b.S₀ FStar ci st.F Z + f8 w b.S₀ FStar ci st.F Z ∧
          ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
          δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
          Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c3_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
        ∃ uout : ℝ, b.uout = (uout : WithTop ℝ) ∧ uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
          δ = f6 w b.S₀ FStar uout ci st.D st.F ∧ Δ = uout - st.D ∧
          leTop (st.d + δ + uout) b.uin ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c3_2_2_1 =>
      mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
        ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧ b.uin = (uin : WithTop ℝ) ∧
          uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
          uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
          ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
          δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
          Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none
    | .c4_1_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
        δ = 0 ∧ Δ = f3 w b.S₀ FStar ci st.F ∧
        botLe b.lin (st.d + st.D + Δ) ∧ botLe b.lout (st.D + Δ) ∧
        next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c4_1_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
        botLe b.lin (st.d + st.D + f3 w b.S₀ FStar ci st.F) ∧
        ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧ st.D + f3 w b.S₀ FStar ci st.F < lout ∧
          ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
          δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
          leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c4_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
        ∃ lin : ℝ, b.lin = (lin : WithBot ℝ) ∧ st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
          δ = f11 w b.S₀ FStar lin ci st.d st.D st.F ∧
          Δ = f10 w b.S₀ FStar lin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c4_2_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
        ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
          st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
          st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
          ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
          δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
          leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c5_1_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
        δ = f7 w b.S₀ FStar ci X st.F ∧ Δ = f12 w b.S₀ FStar ci X st.F ∧
        botLe b.lin (st.d + st.D + δ + Δ) ∧ botLe b.lout (st.D + Δ) ∧
        next.X = some X ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c5_1_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
        botLe b.lin (st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F) ∧
        ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧ st.D + f12 w b.S₀ FStar ci X st.F < lout ∧
          ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
          δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
          leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c5_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
        ∃ lin : ℝ, b.lin = (lin : WithBot ℝ) ∧
          st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
          δ = f11 w b.S₀ FStar lin ci st.d st.D st.F ∧
          Δ = f10 w b.S₀ FStar lin ci st.d st.D st.F ∧
          botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F
    | .c5_2_2_1 =>
      mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
        ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
          st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
          st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
          ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
          δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
          leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F := by
  obtain ⟨_, hbr⟩ := algoStep_nonopt_cases h (fun _ _ ↦ by simp)
  rcases hbr with ⟨h1, hC1⟩ | ⟨h2, ⟨hz, hC2⟩ | ⟨Z, hz, hC3⟩⟩ | ⟨hgt, ⟨hx, hC4⟩ | ⟨X, hx, hC5⟩⟩
  · obtain ⟨_, _, _, (hC | hC)⟩ := stepCase1_cont hC1.symm <;>
      rcases hC with ⟨rfl, hrest⟩ <;> exact ⟨h1, hrest⟩
  · obtain ⟨_, _, _, (hC | hC | hC | hC)⟩ := stepCase2_cont hC2.symm <;>
      rcases hC with ⟨rfl, hrest⟩ <;> exact ⟨h2, hz, hrest⟩
  · obtain ⟨_, _, _, (hC | hC | hC | hC)⟩ := stepCase3_cont hC3.symm <;>
      rcases hC with ⟨rfl, hrest⟩ <;> exact ⟨h2, Z, hz, hrest⟩
  · obtain ⟨_, _, _, (hC | hC | hC | hC)⟩ := stepCase4_cont hC4.symm <;>
      rcases hC with ⟨rfl, hrest⟩ <;> exact ⟨hgt, hx, hrest⟩
  · obtain ⟨_, _, _, (hC | hC | hC | hC)⟩ := stepCase5_cont hC5.symm <;>
      rcases hC with ⟨rfl, hrest⟩ <;> exact ⟨hgt, X, hx, hrest⟩

/-- Exhaustive case characterization of `algoStep ... st = .infeasible case`. -/
theorem algoStep_infeasible_spec {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase}
    (h : algoStep oracle b FStar c w st = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    setCost ci st.F < setCost ci FStar ∧ case.isInfeasible = true ∧
      match case with
      | .c1_1 | .c1_2_1 | .c2_1_1 | .c2_1_2_1 | .c2_2_1 | .c2_2_2_1
      | .c3_1_1 | .c3_1_2_1 | .c3_2_1 | .c3_2_2_1
      | .c4_1_1 | .c4_1_2_1 | .c4_2_1 | .c4_2_2_1
      | .c5_1_1 | .c5_1_2_1 | .c5_2_1 | .c5_2_2_1 => False
      | .c1_eq_infeasible =>
        mu w b.S₀ st.F = mu w b.S₀ FStar ∧ st.F \ b.S₀ = FStar \ b.S₀
      | .c1_2_2 =>
        mu w b.S₀ st.F = mu w b.S₀ FStar ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧
          ∃ uin lout : ℝ, b.uin = (uin : WithTop ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
            uin < st.d + st.D + f1 w b.S₀ FStar ci st.F ∧
            st.D + f2 w b.S₀ FStar uin ci st.d st.D st.F < lout
      | .c2_1_2_2 =>
        mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧ uin < st.d + st.D + f3 w b.S₀ FStar ci st.F ∧
            (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
              st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)
      | .c2_2_2_2 =>
        mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = none ∧
          ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧ b.uin = (uin : WithTop ℝ) ∧
            uout < st.D + f3 w b.S₀ FStar ci st.F ∧
            uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
            (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
              st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)
      | .c3_1_2_2 =>
        mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
            uin < st.d + st.D + f7 w b.S₀ FStar ci st.F Z + f8 w b.S₀ FStar ci st.F Z ∧
            (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
              st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)
      | .c3_2_2_2 =>
        mu w b.S₀ st.F < mu w b.S₀ FStar ∧ ∃ Z : Finset S, st.Z = some Z ∧
          ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧ b.uin = (uin : WithTop ℝ) ∧
            uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
            uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
            (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
              st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)
      | .c4_1_2_2 =>
        mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
          ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧ st.D + f3 w b.S₀ FStar ci st.F < lout ∧
            (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
              uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)
      | .c4_2_2_2 =>
        mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = none ∧
          ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
            st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
            st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
            (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
              uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)
      | .c5_1_2_2 =>
        mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
          ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
            st.D + f12 w b.S₀ FStar ci X st.F < lout ∧
            (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
              uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)
      | .c5_2_2_2 =>
        mu w b.S₀ FStar < mu w b.S₀ st.F ∧ ∃ X : Finset S, st.X = some X ∧
          ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
            st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
            st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
            (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
              uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout) := by
  obtain ⟨hlt, hbr⟩ := algoStep_nonopt_cases h (fun _ _ ↦ by simp)
  rcases hbr with ⟨h1, hC1⟩ | ⟨h2, ⟨hz, hC2⟩ | ⟨Z, hz, hC3⟩⟩ | ⟨hgt, ⟨hx, hC4⟩ | ⟨X, hx, hC5⟩⟩
  · rcases stepCase1_infeasible hC1.symm with ⟨rfl, heq⟩ | ⟨rfl, hne, hrest⟩
    · exact ⟨hlt, rfl, h1, heq⟩
    · exact ⟨hlt, rfl, h1, hne, hrest⟩
  · rcases stepCase2_infeasible hC2.symm with ⟨rfl, hrest⟩ | ⟨rfl, hrest⟩ <;>
      exact ⟨hlt, rfl, h2, hz, hrest⟩
  · rcases stepCase3_infeasible hC3.symm with ⟨rfl, hrest⟩ | ⟨rfl, hrest⟩ <;>
      exact ⟨hlt, rfl, h2, Z, hz, hrest⟩
  · rcases stepCase4_infeasible hC4.symm with ⟨rfl, hrest⟩ | ⟨rfl, hrest⟩ <;>
      exact ⟨hlt, rfl, hgt, hx, hrest⟩
  · rcases stepCase5_infeasible hC5.symm with ⟨rfl, hrest⟩ | ⟨rfl, hrest⟩ <;>
      exact ⟨hlt, rfl, hgt, X, hx, hrest⟩

/-- Characterization of `next.X` whenever `algoStep` continues. -/
theorem algoStep_cont_X_mem {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    next.X = none ∨
      (mu w b.S₀ st.F < mu w b.S₀ FStar ∧ next.X = some st.F) ∨
      (case = .c5_1_1 ∧ mu w b.S₀ FStar < mu w b.S₀ st.F ∧ next.X = st.X) := by
  obtain ⟨_, hbr⟩ := algoStep_nonopt_cases hstep (fun _ _ ↦ by simp)
  rcases hbr with ⟨_, h1⟩ | ⟨hmu, ⟨_, h2⟩ | ⟨_, _, h3⟩⟩ | ⟨hmu, ⟨_, h4⟩ | ⟨X, hx, h5⟩⟩
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, hX, _⟩⟩ :=
      stepCase1_cont h1.symm <;> exact Or.inl hX
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, hX, _⟩ |
        ⟨rfl, _, _, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hX, _⟩⟩ :=
      stepCase2_cont h2.symm <;> exact Or.inr (Or.inl ⟨hmu, hX⟩)
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, hX, _⟩ |
        ⟨rfl, _, _, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hX, _⟩⟩ :=
      stepCase3_cont h3.symm <;> exact Or.inr (Or.inl ⟨hmu, hX⟩)
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, hX, _⟩ |
        ⟨rfl, _, _, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hX, _⟩⟩ :=
      stepCase4_cont h4.symm <;> exact Or.inl hX
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, hX, _⟩ |
        ⟨rfl, _, _, _, _, _, _, hX, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hX, _⟩⟩ :=
      stepCase5_cont h5.symm
    · exact Or.inr (Or.inr ⟨rfl, hmu, by rw [hx, hX]⟩)
    · exact Or.inl hX
    · exact Or.inl hX
    · exact Or.inl hX

/-- Characterization of `next.Y` whenever `algoStep` continues. -/
theorem algoStep_cont_Y_mem {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    ((case = .c1_1 ∨ case = .c1_2_1) ∧ mu w b.S₀ st.F = mu w b.S₀ FStar ∧
        st.F \ b.S₀ ≠ FStar \ b.S₀ ∧ next.Y = some st.F) ∨
      next.Y = st.Y := by
  obtain ⟨_, hbr⟩ := algoStep_nonopt_cases hstep (fun _ _ ↦ by simp)
  rcases hbr with ⟨hmu, h1⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, _, h3⟩⟩ | ⟨_, ⟨_, h4⟩ | ⟨_, _, h5⟩⟩
  · obtain ⟨_, _, _, ⟨rfl, hne, _, _, _, _, hY, _⟩ |
        ⟨rfl, hne, _, _, _, _, _, _, _, hY, _⟩⟩ := stepCase1_cont h1.symm
    · exact Or.inl ⟨Or.inl rfl, hmu, hne, hY⟩
    · exact Or.inl ⟨Or.inr rfl, hmu, hne, hY⟩
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, hY, _⟩ |
        ⟨rfl, _, _, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, hY, _⟩⟩ :=
      stepCase2_cont h2.symm <;> exact Or.inr hY
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, hY, _⟩ |
        ⟨rfl, _, _, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, hY, _⟩⟩ :=
      stepCase3_cont h3.symm <;> exact Or.inr hY
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, hY, _⟩ |
        ⟨rfl, _, _, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, hY, _⟩⟩ :=
      stepCase4_cont h4.symm <;> exact Or.inr hY
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, hY, _⟩ |
        ⟨rfl, _, _, _, _, _, _, _, hY, _⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, hY, _⟩⟩ :=
      stepCase5_cont h5.symm <;> exact Or.inr hY

/-- Characterization of `next.Z` whenever `algoStep` continues. -/
theorem algoStep_cont_Z_mem {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    next.Z = none ∨
      (mu w b.S₀ FStar < mu w b.S₀ st.F ∧ next.Z = some st.F) ∨
      (case = .c3_1_1 ∧ mu w b.S₀ st.F < mu w b.S₀ FStar ∧ next.Z = st.Z) := by
  obtain ⟨_, hbr⟩ := algoStep_nonopt_cases hstep (fun _ _ ↦ by simp)
  rcases hbr with ⟨_, h1⟩ | ⟨hmu, ⟨_, h2⟩ | ⟨Z, hz, h3⟩⟩ | ⟨hmu, ⟨_, h4⟩ | ⟨_, _, h5⟩⟩
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, hZ⟩⟩ :=
      stepCase1_cont h1.symm <;> exact Or.inl hZ
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hZ⟩ |
        ⟨rfl, _, _, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, hZ⟩⟩ :=
      stepCase2_cont h2.symm <;> exact Or.inl hZ
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hZ⟩ |
        ⟨rfl, _, _, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, hZ⟩⟩ :=
      stepCase3_cont h3.symm
    · exact Or.inr (Or.inr ⟨rfl, hmu, by rw [hz, hZ]⟩)
    · exact Or.inl hZ
    · exact Or.inl hZ
    · exact Or.inl hZ
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hZ⟩ |
        ⟨rfl, _, _, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, hZ⟩⟩ :=
      stepCase4_cont h4.symm <;> exact Or.inr (Or.inl ⟨hmu, hZ⟩)
  · obtain ⟨_, _, _, ⟨rfl, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, hZ⟩ |
        ⟨rfl, _, _, _, _, _, _, _, _, hZ⟩ | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, hZ⟩⟩ :=
      stepCase5_cont h5.symm <;> exact Or.inr (Or.inl ⟨hmu, hZ⟩)

end AlgorithmSpecs

end Papers.arxiv_2302_13414

