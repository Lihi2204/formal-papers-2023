module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.BoundsReduction
public import Papers.arxiv_2302_13414.UpdateFunctions

import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 States, Initialization, and Branch Helpers (Section 3.4)

Data structures (`AlgoCase`, `AlgoState`, `StepOutcome`, `AlgoRunState`), initialization parameters
(`initDelta`, `initDeltaShift`) and interval bounds, and the five branch handlers (`stepCase1`–
`stepCase5`) together with their continuation and infeasibility characterizations from Section 3.4
of Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for
inverse optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.AlgoCase`, `Papers.arxiv_2302_13414.AlgoCase.isInfeasible`,
  `Papers.arxiv_2302_13414.AlgoState`, `Papers.arxiv_2302_13414.StepOutcome`,
  `Papers.arxiv_2302_13414.AlgoRunState`: branch labels, iteration state, and run outcomes.
- `Papers.arxiv_2302_13414.initDelta`, `Papers.arxiv_2302_13414.initDeltaShift`,
  `Papers.arxiv_2302_13414.initDelta_add_initDeltaShift_inBound_interval`,
  `Papers.arxiv_2302_13414.initDeltaShift_inBound_interval`: initial parameters and interval
  bounds.
- `Papers.arxiv_2302_13414.stepCase1`–`Papers.arxiv_2302_13414.stepCase5`,
  `Papers.arxiv_2302_13414.stepCase1_cont`–`Papers.arxiv_2302_13414.stepCase5_cont`,
  `Papers.arxiv_2302_13414.stepCase1_infeasible`–`Papers.arxiv_2302_13414.stepCase5_infeasible`:
  branch transition functions and exact continuation/infeasibility characterizations.

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`,
  , lines 590–804).

## Formalization Notes

- In Case 1 (`main_part_2.tex`, lines 612–625), the paper omits the guard `F_i \ S₀ ≠ F* \ S₀`;
  when `μ(F_i) = μ(F*)` and `F_i \ S₀ = F* \ S₀`, `stepCase1` exits via `.infeasible
  .c1_eq_infeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Algorithm 1 cases, states, initialization, step function, and trace -/

section AlgorithmDef

/-- All 28 subproblem solver branch labels (27 parameter-update/infeasibility leaves plus
`c1_eq_infeasible` when `μ(F_i) = μ(F*)` and `F_i \ S₀ = F* \ S₀`). -/
inductive AlgoCase where
  | c1_eq_infeasible
  | c1_1
  | c1_2_1
  | c1_2_2
  | c2_1_1
  | c2_1_2_1
  | c2_1_2_2
  | c2_2_1
  | c2_2_2_1
  | c2_2_2_2
  | c3_1_1
  | c3_1_2_1
  | c3_1_2_2
  | c3_2_1
  | c3_2_2_1
  | c3_2_2_2
  | c4_1_1
  | c4_1_2_1
  | c4_1_2_2
  | c4_2_1
  | c4_2_2_1
  | c4_2_2_2
  | c5_1_1
  | c5_1_2_1
  | c5_1_2_2
  | c5_2_1
  | c5_2_2_1
  | c5_2_2_2
  deriving DecidableEq

/-- Indicator distinguishing the 10 infeasible branch labels of `AlgoCase`. -/
def AlgoCase.isInfeasible : AlgoCase → Bool
  | .c1_eq_infeasible | .c1_2_2 | .c2_1_2_2 | .c2_2_2_2 | .c3_1_2_2 | .c3_2_2_2
  | .c4_1_2_2 | .c4_2_2_2 | .c5_1_2_2 | .c5_2_2_2 => true
  | _ => false

/-- Running subproblem iteration state `(d_i, D_i, X_i, Y_i, Z_i, F_i)`. -/
@[ext] structure AlgoState (S : Type*) where
  /-- Current span parameter `d_i`. -/
  d : ℝ
  /-- Current shift parameter `D_i`. -/
  D : ℝ
  /-- Cached small bad set `X_i` (`none` represents `*`). -/
  X : Option (Finset S)
  /-- Cached equal-size bad set `Y_i` (`none` represents `*`). -/
  Y : Option (Finset S)
  /-- Cached large bad set `Z_i` (`none` represents `*`). -/
  Z : Option (Finset S)
  /-- Current oracle-optimal solution `F_i`. -/
  F : Finset S

/-- Single-step outcome of `algoStep`. -/
inductive StepOutcome (S : Type*) where
  | cont (case : AlgoCase) (δ Δ : ℝ) (next : AlgoState S)
  | optimal (d D : ℝ)
  | infeasible (case : AlgoCase)

/-- Execution state at iteration `i` of `algoTrace`. -/
inductive AlgoRunState (S : Type*) where
  | running (st : AlgoState S)
  | optimal (d D : ℝ)
  | infeasible

/-- Initial span parameter `δ₀ = max {lin - uout, 0}`. -/
def initDelta {S : Type*} (b : SpecLUBounds S) : ℝ :=
  match b.lin, b.uout with
  | (lin : ℝ), (uout : ℝ) => max (lin - uout) 0
  | _, _ => 0

/-- Initial shift parameter `Δ₀` (`uout` if finite, else `lin` if finite, else `0`). -/
def initDeltaShift {S : Type*} (b : SpecLUBounds S) : ℝ :=
  match b.uout, b.lin with
  | (uout : ℝ), _ => uout
  | ⊤, (lin : ℝ) => lin
  | ⊤, ⊥ => 0

lemma initDelta_def {S : Type*} (b : SpecLUBounds S) :
    initDelta b =
      match b.lin, b.uout with
      | (lin : ℝ), (uout : ℝ) => max (lin - uout) 0
      | _, _ => 0 := rfl

lemma initDeltaShift_def {S : Type*} (b : SpecLUBounds S) :
    initDeltaShift b =
      match b.uout, b.lin with
      | (uout : ℝ), _ => uout
      | ⊤, (lin : ℝ) => lin
      | ⊤, ⊥ => 0 := rfl

/-- Initial span parameter `δ₀` is always nonnegative. -/
theorem initDelta_nonneg {S : Type*} (b : SpecLUBounds S) : 0 ≤ initDelta b := by
  rw [initDelta_def]
  cases b.lin with
  | bot => exact le_rfl
  | coe lin =>
    cases b.uout with
    | top => exact le_rfl
    | coe uout => exact le_max_right _ _

/-- Under `IsSpecInterval b`, `δ₀ + Δ₀ ∈ [lin, uin]`. -/
theorem initDelta_add_initDeltaShift_inBound_interval {S : Type*} {b : SpecLUBounds S}
    (hb : IsSpecInterval b) :
    inBound b.lin b.uin (initDelta b + initDeltaShift b) := by
  rw [initDelta_def, initDeltaShift_def]
  cases hl : b.lin with
  | bot =>
    cases hu : b.uout with
    | top =>
      have huin : b.uin = ⊤ := top_le_iff.mp (by simpa [hu] using hb.2.2.2)
      simp [huin]
    | coe uout =>
      have htop : leTop uout b.uin := by simpa [hu, leTop_def] using hb.2.2.2
      simpa [leTop_def] using htop
  | coe lin =>
    cases hu : b.uout with
    | top =>
      have htop : leTop lin b.uin := by
        cases huin : b.uin with
        | top => simp
        | coe uin =>
          have hle : lin ≤ uin := by simpa [hl, huin] using hb.1
          simp [hle]
      simpa [leTop_def] using htop
    | coe uout =>
      dsimp only
      have hsum : max (lin - uout) 0 + uout = max lin uout := by
        rcases le_total lin uout with h | h
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, zero_add]
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]; ring
      rw [hsum]
      refine ⟨by simp, ?_⟩
      cases huin : b.uin with
      | top => simp
      | coe uin =>
        have h1 : lin ≤ uin := by simpa [hl, huin] using hb.1
        have h2 : uout ≤ uin := by simpa [hu, huin] using hb.2.2.2
        simp [max_le h1 h2]

/-- Under `(SPEC-LU)`, `δ₀ + Δ₀ ∈ [lin, uin]`. -/
theorem initDelta_add_initDeltaShift_inBound {S : Type*} [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} (hb : IsSpecLU b FStar) :
    inBound b.lin b.uin (initDelta b + initDeltaShift b) :=
  initDelta_add_initDeltaShift_inBound_interval hb.isSpecInterval

/-- Under `IsSpecInterval b`, `Δ₀ ∈ [lout, uout]`. -/
theorem initDeltaShift_inBound_interval {S : Type*} {b : SpecLUBounds S}
    (hb : IsSpecInterval b) :
    inBound b.lout b.uout (initDeltaShift b) := by
  rw [initDeltaShift_def]
  cases hu : b.uout with
  | coe uout =>
    refine ⟨?_, by simp⟩
    cases hlout : b.lout with
    | bot => simp
    | coe lout => simpa [hlout, hu] using hb.2.1
  | top =>
    cases hlin : b.lin with
    | coe lin =>
      refine ⟨?_, by simp⟩
      cases hlout : b.lout with
      | bot => simp
      | coe lout => simpa [hlout, hlin] using hb.2.2.1
    | bot =>
      have hlout : b.lout = ⊥ := le_bot_iff.mp (by simpa [hlin] using hb.2.2.1)
      simp [hlout]

/-- Under `(SPEC-LU)`, `Δ₀ ∈ [lout, uout]`. -/
theorem initDeltaShift_inBound {S : Type*} [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} (hb : IsSpecLU b FStar) :
    inBound b.lout b.uout (initDeltaShift b) :=
  initDeltaShift_inBound_interval hb.isSpecInterval

variable {S : Type*} [DecidableEq S]

/-- Extract the finite real value of `u : WithTop ℝ` when `¬ leTop x u`. -/
noncomputable def withFinTop {α : Type*} (u : WithTop ℝ) (x : ℝ)
    (h : ¬ leTop x u) (k : ℝ → α) : α :=
  match u with
  | ⊤ => False.elim (h (leTop_top x))
  | (r : ℝ) => k r

/-- Extract the finite real value of `l : WithBot ℝ` when `¬ botLe l x`. -/
noncomputable def withFinBot {α : Type*} (l : WithBot ℝ) (x : ℝ)
    (h : ¬ botLe l x) (k : ℝ → α) : α :=
  match l with
  | ⊥ => False.elim (h (botLe_bot x))
  | (r : ℝ) => k r

private lemma withFinTop_eq_iff {α : Type*} {u : WithTop ℝ} {x : ℝ} (h : ¬ leTop x u)
    (k : ℝ → α) (y : α) :
    withFinTop u x h k = y ↔ ∃ r : ℝ, u = (r : WithTop ℝ) ∧ r < x ∧ k r = y := by
  cases u with
  | top => exact False.elim (h (leTop_top x))
  | coe r =>
    simp only [leTop_coe, not_le] at h
    simp [withFinTop, h]

private lemma withFinBot_eq_iff {α : Type*} {l : WithBot ℝ} {x : ℝ} (h : ¬ botLe l x)
    (k : ℝ → α) (y : α) :
    withFinBot l x h k = y ↔ ∃ r : ℝ, l = (r : WithBot ℝ) ∧ x < r ∧ k r = y := by
  cases l with
  | bot => exact False.elim (h (botLe_bot x))
  | coe r =>
    simp only [botLe_coe, not_le] at h
    simp [withFinBot, h]

/-- Advance state by `(δ, Δ)` and invoke `oracle` on the updated modified cost. -/
noncomputable def mkCont (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) (case : AlgoCase)
    (δ Δ : ℝ) (X' Y' Z' : Option (Finset S)) : StepOutcome S :=
  let d' := st.d + δ
  let D' := st.D + Δ
  .cont case δ Δ {
    d := d'
    D := D'
    X := X'
    Y := Y'
    Z := Z'
    F := oracle (curCost b FStar c w d' D')
  }

/-- Fallback step when `d + D` exceeds `uin` on a small bad set `st.F`. -/
noncomputable def stepFailFStar (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S)
    (cOk cFail : AlgoCase) (uin : ℝ) : StepOutcome S := by
  classical
  exact
    if ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) then
      let ci := curCost b FStar c w st.d st.D
      let δ := f5 w b.S₀ FStar uin ci st.d st.D st.F
      let Δ := f4 w b.S₀ FStar uin ci st.d st.D st.F
      if botLe b.lout (st.D + Δ) then
        mkCont oracle b FStar c w st cOk δ Δ (some st.F) st.Y none
      else
        .infeasible cFail
    else
      .infeasible cFail

/-- Fallback step when `D` falls below `lout` on a large bad set `st.F`. -/
noncomputable def stepFailOut (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S)
    (cOk cFail : AlgoCase) (lout : ℝ) : StepOutcome S := by
  classical
  exact
    if ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) then
      let ci := curCost b FStar c w st.d st.D
      let δ := f9 w b.S₀ FStar lout ci st.D st.F
      if leTop (st.d + δ + lout) b.uin then
        mkCont oracle b FStar c w st cOk δ (lout - st.D) none st.Y (some st.F)
      else
        .infeasible cFail
    else
      .infeasible cFail

/-- Equal-measure step transition when `μ(st.F) = μ(F*)`. -/
noncomputable def stepCase1 (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) : StepOutcome S := by
  classical
  exact
    if st.F \ b.S₀ = FStar \ b.S₀ then
      .infeasible .c1_eq_infeasible
    else
      let ci := curCost b FStar c w st.d st.D
      let δ := f1 w b.S₀ FStar ci st.F
      if hIn : leTop (st.d + st.D + δ) b.uin then
        mkCont oracle b FStar c w st .c1_1 δ 0 none (some st.F) none
      else
        withFinTop b.uin (st.d + st.D + δ) hIn fun uin ↦
          let Δ := f2 w b.S₀ FStar uin ci st.d st.D st.F
          if botLe b.lout (st.D + Δ) then
            mkCont oracle b FStar c w st .c1_2_1 δ Δ none (some st.F) none
          else
            .infeasible .c1_2_2

/-- Small-measure step transition when `μ(st.F) < μ(F*)` and `st.Z = none`. -/
noncomputable def stepCase2 (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) : StepOutcome S := by
  classical
  exact
    let ci := curCost b FStar c w st.d st.D
    let Δ := f3 w b.S₀ FStar ci st.F
    if hOut : leTop (st.D + Δ) b.uout then
      if hIn : leTop (st.d + st.D + Δ) b.uin then
        mkCont oracle b FStar c w st .c2_1_1 0 Δ (some st.F) st.Y none
      else
        withFinTop b.uin (st.d + st.D + Δ) hIn
          (stepFailFStar oracle b FStar c w st .c2_1_2_1 .c2_1_2_2)
    else
      withFinTop b.uout (st.D + Δ) hOut fun uout ↦
        let δ := f6 w b.S₀ FStar uout ci st.D st.F
        if hIn : leTop (st.d + δ + uout) b.uin then
          mkCont oracle b FStar c w st .c2_2_1 δ (uout - st.D) (some st.F) st.Y none
        else
          withFinTop b.uin (st.d + δ + uout) hIn
            (stepFailFStar oracle b FStar c w st .c2_2_2_1 .c2_2_2_2)

/-- Paired small-measure step transition when `μ(st.F) < μ(F*)` and `st.Z = some Z`. -/
noncomputable def stepCase3 (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) (Z : Finset S) : StepOutcome S := by
  classical
  exact
    let ci := curCost b FStar c w st.d st.D
    let δ := f7 w b.S₀ FStar ci st.F Z
    let Δ := f8 w b.S₀ FStar ci st.F Z
    if hOut : leTop (st.D + Δ) b.uout then
      if hIn : leTop (st.d + st.D + δ + Δ) b.uin then
        mkCont oracle b FStar c w st .c3_1_1 δ Δ (some st.F) st.Y (some Z)
      else
        withFinTop b.uin (st.d + st.D + δ + Δ) hIn
          (stepFailFStar oracle b FStar c w st .c3_1_2_1 .c3_1_2_2)
    else
      withFinTop b.uout (st.D + Δ) hOut fun uout ↦
        let δ' := f6 w b.S₀ FStar uout ci st.D st.F
        if hIn : leTop (st.d + δ' + uout) b.uin then
          mkCont oracle b FStar c w st .c3_2_1 δ' (uout - st.D) (some st.F) st.Y none
        else
          withFinTop b.uin (st.d + δ' + uout) hIn
            (stepFailFStar oracle b FStar c w st .c3_2_2_1 .c3_2_2_2)

/-- Large-measure step transition when `μ(F*) < μ(st.F)` and `st.X = none`. -/
noncomputable def stepCase4 (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) : StepOutcome S := by
  classical
  exact
    let ci := curCost b FStar c w st.d st.D
    let Δ := f3 w b.S₀ FStar ci st.F
    if hIn : botLe b.lin (st.d + st.D + Δ) then
      if hOut : botLe b.lout (st.D + Δ) then
        mkCont oracle b FStar c w st .c4_1_1 0 Δ none st.Y (some st.F)
      else
        withFinBot b.lout (st.D + Δ) hOut
          (stepFailOut oracle b FStar c w st .c4_1_2_1 .c4_1_2_2)
    else
      withFinBot b.lin (st.d + st.D + Δ) hIn fun lin ↦
        let Δ' := f10 w b.S₀ FStar lin ci st.d st.D st.F
        if hOut : botLe b.lout (st.D + Δ') then
          let δ' := f11 w b.S₀ FStar lin ci st.d st.D st.F
          mkCont oracle b FStar c w st .c4_2_1 δ' Δ' none st.Y (some st.F)
        else
          withFinBot b.lout (st.D + Δ') hOut
            (stepFailOut oracle b FStar c w st .c4_2_2_1 .c4_2_2_2)

/-- Paired large-measure step transition when `μ(F*) < μ(st.F)` and `st.X = some X`. -/
noncomputable def stepCase5 (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) (X : Finset S) : StepOutcome S := by
  classical
  exact
    let ci := curCost b FStar c w st.d st.D
    let δ := f7 w b.S₀ FStar ci X st.F
    let Δ := f12 w b.S₀ FStar ci X st.F
    if hIn : botLe b.lin (st.d + st.D + δ + Δ) then
      if hOut : botLe b.lout (st.D + Δ) then
        mkCont oracle b FStar c w st .c5_1_1 δ Δ (some X) st.Y (some st.F)
      else
        withFinBot b.lout (st.D + Δ) hOut
          (stepFailOut oracle b FStar c w st .c5_1_2_1 .c5_1_2_2)
    else
      withFinBot b.lin (st.d + st.D + δ + Δ) hIn fun lin ↦
        let Δ' := f10 w b.S₀ FStar lin ci st.d st.D st.F
        if hOut : botLe b.lout (st.D + Δ') then
          let δ' := f11 w b.S₀ FStar lin ci st.d st.D st.F
          mkCont oracle b FStar c w st .c5_2_1 δ' Δ' none st.Y (some st.F)
        else
          withFinBot b.lout (st.D + Δ') hOut
            (stepFailOut oracle b FStar c w st .c5_2_2_1 .c5_2_2_2)

private lemma stepFailFStar_cont_iff {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {cOk cFail : AlgoCase}
    {uin : ℝ} {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S} :
    stepFailFStar oracle b FStar c w st cOk cFail uin = .cont case δ Δ next ↔
      (case = cOk ∧ ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
        δ = f5 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F ∧
        Δ = f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F ∧
        botLe b.lout (st.D + Δ) ∧
        next = ⟨st.d + δ, st.D + Δ, some st.F, st.Y, none,
          oracle (curCost b FStar c w (st.d + δ) (st.D + Δ))⟩) := by
  classical
  dsimp only [stepFailFStar, mkCont]
  by_cases h1 : ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀)
  · rw [ite_eq_left h1]
    by_cases h2 : botLe b.lout
        (st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · rw [ite_eq_left h2, StepOutcome.cont.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, h1, rfl, rfl, h2, rfl⟩
      · rintro ⟨rfl, _, rfl, rfl, _, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h2]
      exact ⟨by simp, by rintro ⟨_, _, _, rfl, hbot, _⟩; exact False.elim (h2 hbot)⟩
  · rw [ite_eq_right h1]
    exact ⟨by simp, by rintro ⟨_, hsub, _⟩; exact False.elim (h1 hsub)⟩

private lemma stepFailFStar_infeasible_iff {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {cOk cFail : AlgoCase}
    {uin : ℝ} {case : AlgoCase} :
    stepFailFStar oracle b FStar c w st cOk cFail uin = .infeasible case ↔
      (case = cFail ∧
        (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨
          ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
            st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F <
              lout)) := by
  classical
  dsimp only [stepFailFStar, mkCont]
  by_cases h1 : ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀)
  · rw [ite_eq_left h1]
    by_cases h2 : botLe b.lout
        (st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · rw [ite_eq_left h2]
      refine ⟨by simp, ?_⟩
      rintro ⟨_, hsub | ⟨lout, hl, hlt⟩⟩
      · exact absurd hsub h1
      · rw [hl, botLe_coe] at h2
        linarith
    · rw [ite_eq_right h2, StepOutcome.infeasible.injEq]
      cases hl : b.lout with
      | bot => exact False.elim (h2 (by simp [hl]))
      | coe lout =>
        simp only [hl, botLe_coe, not_le] at h2
        exact ⟨fun hc ↦ ⟨hc.symm, Or.inr ⟨lout, rfl, h2⟩⟩, fun ⟨hc, _⟩ ↦ hc.symm⟩
  · rw [ite_eq_right h1, StepOutcome.infeasible.injEq]
    exact ⟨fun hc ↦ ⟨hc.symm, Or.inl (not_not.mp h1)⟩, fun ⟨hc, _⟩ ↦ hc.symm⟩

private lemma stepFailOut_cont_iff {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {cOk cFail : AlgoCase}
    {lout : ℝ} {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S} :
    stepFailOut oracle b FStar c w st cOk cFail lout = .cont case δ Δ next ↔
      (case = cOk ∧ ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
        δ = f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F ∧
        Δ = lout - st.D ∧
        leTop (st.d + δ + lout) b.uin ∧
        next = ⟨st.d + δ, st.D + Δ, none, st.Y, some st.F,
          oracle (curCost b FStar c w (st.d + δ) (st.D + Δ))⟩) := by
  classical
  dsimp only [stepFailOut, mkCont]
  by_cases h1 : ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀)
  · rw [ite_eq_left h1]
    by_cases h2 : leTop
        (st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F + lout) b.uin
    · rw [ite_eq_left h2, StepOutcome.cont.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, h1, rfl, rfl, h2, rfl⟩
      · rintro ⟨rfl, _, rfl, rfl, _, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h2]
      exact ⟨by simp, by rintro ⟨_, _, rfl, _, htop, _⟩; exact False.elim (h2 htop)⟩
  · rw [ite_eq_right h1]
    exact ⟨by simp, by rintro ⟨_, hsub, _⟩; exact False.elim (h1 hsub)⟩

private lemma stepFailOut_infeasible_iff {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {cOk cFail : AlgoCase}
    {lout : ℝ} {case : AlgoCase} :
    stepFailOut oracle b FStar c w st cOk cFail lout = .infeasible case ↔
      (case = cFail ∧
        (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
            uin < st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F +
              lout)) := by
  classical
  dsimp only [stepFailOut, mkCont]
  by_cases h1 : ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀)
  · rw [ite_eq_left h1]
    by_cases h2 : leTop
        (st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F + lout) b.uin
    · rw [ite_eq_left h2]
      refine ⟨by simp, ?_⟩
      rintro ⟨_, hsub | ⟨uin, hu, hlt⟩⟩
      · exact absurd hsub h1
      · rw [hu, leTop_coe] at h2
        linarith
    · rw [ite_eq_right h2, StepOutcome.infeasible.injEq]
      cases hu : b.uin with
      | top => exact False.elim (h2 (by simp [hu]))
      | coe uin =>
        simp only [hu, leTop_coe, not_le] at h2
        exact ⟨fun hc ↦ ⟨hc.symm, Or.inr ⟨uin, rfl, h2⟩⟩, fun ⟨hc, _⟩ ↦ hc.symm⟩
  · rw [ite_eq_right h1, StepOutcome.infeasible.injEq]
    exact ⟨fun hc ↦ ⟨hc.symm, Or.inl (not_not.mp h1)⟩, fun ⟨hc, _⟩ ↦ hc.symm⟩

/-- None of the branch handlers `stepCase1`–`stepCase5` ever returns `.optimal`. -/
theorem stepCase_not_optimal {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} (Z X : Finset S) (d D : ℝ) :
    stepCase1 oracle b FStar c w st ≠ .optimal d D ∧
    stepCase2 oracle b FStar c w st ≠ .optimal d D ∧
    stepCase3 oracle b FStar c w st Z ≠ .optimal d D ∧
    stepCase4 oracle b FStar c w st ≠ .optimal d D ∧
    stepCase5 oracle b FStar c w st X ≠ .optimal d D := by
  classical
  have hwfTop : ∀ (u : WithTop ℝ) (x : ℝ) (k : ℝ → StepOutcome S)
      (hk : ∀ r, k r ≠ .optimal d D) (h : ¬ leTop x u),
      withFinTop u x h k ≠ .optimal d D := fun u x k hk h ↦ by
    cases u with
    | top => exact False.elim (h (leTop_top x))
    | coe r => exact hk r
  have hwfBot : ∀ (l : WithBot ℝ) (x : ℝ) (k : ℝ → StepOutcome S)
      (hk : ∀ r, k r ≠ .optimal d D) (h : ¬ botLe l x),
      withFinBot l x h k ≠ .optimal d D := fun l x k hk h ↦ by
    cases l with
    | bot => exact False.elim (h (botLe_bot x))
    | coe r => exact hk r
  have hFailIn : ∀ cOk cFail uin,
      stepFailFStar oracle b FStar c w st cOk cFail uin ≠ .optimal d D := by
    intro cOk cFail uin
    dsimp only [stepFailFStar, mkCont]
    split_ifs <;> simp
  have hFailOut : ∀ cOk cFail lout,
      stepFailOut oracle b FStar c w st cOk cFail lout ≠ .optimal d D := by
    intro cOk cFail lout
    dsimp only [stepFailOut, mkCont]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [stepCase1, mkCont]
    by_cases h1 : st.F \ b.S₀ = FStar \ b.S₀
    · simp [h1]
    rw [ite_eq_right h1]
    by_cases h2 : leTop (st.d + st.D + f1 w b.S₀ FStar
        (curCost b FStar c w st.d st.D) st.F) b.uin
    · simp [h2]
    rw [dite_eq_right h2]
    exact hwfTop _ _ _ (fun _ ↦ by split_ifs <;> simp) h2
  · dsimp only [stepCase2, mkCont]
    by_cases hOut : leTop (st.D + f3 w b.S₀ FStar
        (curCost b FStar c w st.d st.D) st.F) b.uout
    · rw [dite_eq_left hOut]
      by_cases hIn : leTop (st.d + st.D + f3 w b.S₀ FStar
          (curCost b FStar c w st.d st.D) st.F) b.uin
      · simp [hIn]
      rw [dite_eq_right hIn]
      exact hwfTop _ _ _ (fun _ ↦ hFailIn _ _ _) hIn
    · rw [dite_eq_right hOut]
      refine hwfTop _ _ _ (fun uout ↦ ?_) hOut
      by_cases hIn : leTop (st.d + f6 w b.S₀ FStar uout
          (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
      · simp [hIn]
      rw [dite_eq_right hIn]
      exact hwfTop _ _ _ (fun _ ↦ hFailIn _ _ _) hIn
  · dsimp only [stepCase3, mkCont]
    by_cases hOut : leTop (st.D + f8 w b.S₀ FStar
        (curCost b FStar c w st.d st.D) st.F Z) b.uout
    · rw [dite_eq_left hOut]
      by_cases hIn : leTop (st.d + st.D + f7 w b.S₀ FStar
          (curCost b FStar c w st.d st.D) st.F Z +
          f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z) b.uin
      · simp [hIn]
      rw [dite_eq_right hIn]
      exact hwfTop _ _ _ (fun _ ↦ hFailIn _ _ _) hIn
    · rw [dite_eq_right hOut]
      refine hwfTop _ _ _ (fun uout ↦ ?_) hOut
      by_cases hIn : leTop (st.d + f6 w b.S₀ FStar uout
          (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
      · simp [hIn]
      rw [dite_eq_right hIn]
      exact hwfTop _ _ _ (fun _ ↦ hFailIn _ _ _) hIn
  · dsimp only [stepCase4, mkCont]
    by_cases hIn : botLe b.lin (st.d + st.D + f3 w b.S₀ FStar
        (curCost b FStar c w st.d st.D) st.F)
    · rw [dite_eq_left hIn]
      by_cases hOut : botLe b.lout (st.D + f3 w b.S₀ FStar
          (curCost b FStar c w st.d st.D) st.F)
      · simp [hOut]
      rw [dite_eq_right hOut]
      exact hwfBot _ _ _ (fun _ ↦ hFailOut _ _ _) hOut
    · rw [dite_eq_right hIn]
      refine hwfBot _ _ _ (fun lin ↦ ?_) hIn
      by_cases hOut : botLe b.lout (st.D + f10 w b.S₀ FStar lin
          (curCost b FStar c w st.d st.D) st.d st.D st.F)
      · simp [hOut]
      rw [dite_eq_right hOut]
      exact hwfBot _ _ _ (fun _ ↦ hFailOut _ _ _) hOut
  · dsimp only [stepCase5, mkCont]
    by_cases hIn : botLe b.lin (st.d + st.D + f7 w b.S₀ FStar
        (curCost b FStar c w st.d st.D) X st.F +
        f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
    · rw [dite_eq_left hIn]
      by_cases hOut : botLe b.lout (st.D + f12 w b.S₀ FStar
          (curCost b FStar c w st.d st.D) X st.F)
      · simp [hOut]
      rw [dite_eq_right hOut]
      exact hwfBot _ _ _ (fun _ ↦ hFailOut _ _ _) hOut
    · rw [dite_eq_right hIn]
      refine hwfBot _ _ _ (fun lin ↦ ?_) hIn
      by_cases hOut : botLe b.lout (st.D + f10 w b.S₀ FStar lin
          (curCost b FStar c w st.d st.D) st.d st.D st.F)
      · simp [hOut]
      rw [dite_eq_right hOut]
      exact hwfBot _ _ _ (fun _ ↦ hFailOut _ _ _) hOut

/-- Continuation case characterization for `stepCase1`. -/
theorem stepCase1_cont {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    {next : AlgoState S} (h : stepCase1 oracle b FStar c w st = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    next.d = st.d + δ ∧ next.D = st.D + Δ ∧ next.F = oracle (curCost b FStar c w next.d next.D) ∧
      ((case = .c1_1 ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧ δ = f1 w b.S₀ FStar ci st.F ∧ Δ = 0 ∧
          leTop (st.d + st.D + δ) b.uin ∧
          next.X = none ∧ next.Y = some st.F ∧ next.Z = none) ∨
        (case = .c1_2_1 ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧ uin < st.d + st.D + f1 w b.S₀ FStar ci st.F ∧
            δ = f1 w b.S₀ FStar ci st.F ∧ Δ = f2 w b.S₀ FStar uin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = some st.F ∧ next.Z = none)) := by
  classical
  dsimp only [stepCase1, mkCont] at h
  by_cases h1 : st.F \ b.S₀ = FStar \ b.S₀
  · simp [h1] at h
  rw [ite_eq_right h1] at h
  by_cases h2 : leTop (st.d + st.D + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uin
  · rw [dite_eq_left h2, StepOutcome.cont.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, h1, rfl, rfl, h2, rfl, rfl, rfl⟩⟩
  rw [dite_eq_right h2] at h
  obtain ⟨uin, huin, hlt, h'⟩ := (withFinTop_eq_iff h2 _ _).mp h
  by_cases h3 : botLe b.lout
      (st.D + f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
  · rw [ite_eq_left h3, StepOutcome.cont.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, h1, uin, huin, hlt, rfl, rfl, h3, rfl, rfl, rfl⟩⟩
  · simp [h3] at h'

/-- Continuation case characterization for `stepCase2`. -/
theorem stepCase2_cont {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    {next : AlgoState S} (h : stepCase2 oracle b FStar c w st = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    next.d = st.d + δ ∧ next.D = st.D + Δ ∧ next.F = oracle (curCost b FStar c w next.d next.D) ∧
      ((case = .c2_1_1 ∧ δ = 0 ∧ Δ = f3 w b.S₀ FStar ci st.F ∧
          leTop (st.D + Δ) b.uout ∧ leTop (st.d + st.D + Δ) b.uin ∧
          next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none) ∨
        (case = .c2_1_2_1 ∧ leTop (st.D + f3 w b.S₀ FStar ci st.F) b.uout ∧
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧ uin < st.d + st.D + f3 w b.S₀ FStar ci st.F ∧
            ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
            δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
            Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none) ∨
        (case = .c2_2_1 ∧ ∃ uout : ℝ, b.uout = (uout : WithTop ℝ) ∧
            uout < st.D + f3 w b.S₀ FStar ci st.F ∧
            δ = f6 w b.S₀ FStar uout ci st.D st.F ∧ Δ = uout - st.D ∧
            leTop (st.d + δ + uout) b.uin ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none) ∨
        (case = .c2_2_2_1 ∧ ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧
            b.uin = (uin : WithTop ℝ) ∧ uout < st.D + f3 w b.S₀ FStar ci st.F ∧
            uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
            ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
            δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
            Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none)) := by
  classical
  dsimp only [stepCase2, mkCont] at h
  by_cases hOut : leTop (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uout
  · simp only [hOut] at h
    by_cases hIn : leTop
        (st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uin
    · simp only [hIn] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, hOut, hIn, rfl, rfl, rfl⟩⟩
    · simp only [hIn] at h
      obtain ⟨uin, huin, hlt, h'⟩ := (withFinTop_eq_iff hIn _ _).mp h
      obtain ⟨rfl, hsub, rfl, rfl, hlout, rfl⟩ := stepFailFStar_cont_iff.mp h'
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, hOut, uin, huin, hlt, hsub, rfl, rfl, hlout, rfl, rfl, rfl⟩)⟩
  · simp only [hOut] at h
    obtain ⟨uout, huout, hltOut, h'⟩ := (withFinTop_eq_iff hOut _ _).mp h
    by_cases hIn' : leTop
        (st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
    · simp only [hIn'] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, uout, huout, hltOut, rfl, rfl, hIn', rfl, rfl, rfl⟩))⟩
    · simp only [hIn'] at h'
      obtain ⟨uin, huin, hltIn, h''⟩ := (withFinTop_eq_iff hIn' _ _).mp h'
      obtain ⟨rfl, hsub, rfl, rfl, hlout, rfl⟩ := stepFailFStar_cont_iff.mp h''
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr
        ⟨rfl, uout, uin, huout, huin, hltOut, hltIn, hsub, rfl, rfl, hlout, rfl, rfl, rfl⟩))⟩

/-- Continuation case characterization for `stepCase3`. -/
theorem stepCase3_cont {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {Z : Finset S} {case : AlgoCase}
    {δ Δ : ℝ} {next : AlgoState S}
    (h : stepCase3 oracle b FStar c w st Z = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    next.d = st.d + δ ∧ next.D = st.D + Δ ∧ next.F = oracle (curCost b FStar c w next.d next.D) ∧
      ((case = .c3_1_1 ∧ δ = f7 w b.S₀ FStar ci st.F Z ∧ Δ = f8 w b.S₀ FStar ci st.F Z ∧
          leTop (st.D + Δ) b.uout ∧ leTop (st.d + st.D + δ + Δ) b.uin ∧
          next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = some Z) ∨
        (case = .c3_1_2_1 ∧ leTop (st.D + f8 w b.S₀ FStar ci st.F Z) b.uout ∧
          ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
            uin < st.d + st.D + f7 w b.S₀ FStar ci st.F Z + f8 w b.S₀ FStar ci st.F Z ∧
            ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
            δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
            Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none) ∨
        (case = .c3_2_1 ∧ ∃ uout : ℝ, b.uout = (uout : WithTop ℝ) ∧
            uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
            δ = f6 w b.S₀ FStar uout ci st.D st.F ∧ Δ = uout - st.D ∧
            leTop (st.d + δ + uout) b.uin ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none) ∨
        (case = .c3_2_2_1 ∧ ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧
            b.uin = (uin : WithTop ℝ) ∧ uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
            uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
            ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀) ∧
            δ = f5 w b.S₀ FStar uin ci st.d st.D st.F ∧
            Δ = f4 w b.S₀ FStar uin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = some st.F ∧ next.Y = st.Y ∧ next.Z = none)) := by
  classical
  dsimp only [stepCase3, mkCont] at h
  by_cases hOut : leTop
      (st.D + f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z) b.uout
  · simp only [hOut] at h
    by_cases hIn : leTop
        (st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z +
          f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z) b.uin
    · simp only [hIn] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, hOut, hIn, rfl, rfl, rfl⟩⟩
    · simp only [hIn] at h
      obtain ⟨uin, huin, hlt, h'⟩ := (withFinTop_eq_iff hIn _ _).mp h
      obtain ⟨rfl, hsub, rfl, rfl, hlout, rfl⟩ := stepFailFStar_cont_iff.mp h'
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, hOut, uin, huin, hlt, hsub, rfl, rfl, hlout, rfl, rfl, rfl⟩)⟩
  · simp only [hOut] at h
    obtain ⟨uout, huout, hltOut, h'⟩ := (withFinTop_eq_iff hOut _ _).mp h
    by_cases hIn' : leTop
        (st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
    · simp only [hIn'] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, uout, huout, hltOut, rfl, rfl, hIn', rfl, rfl, rfl⟩))⟩
    · simp only [hIn'] at h'
      obtain ⟨uin, huin, hltIn, h''⟩ := (withFinTop_eq_iff hIn' _ _).mp h'
      obtain ⟨rfl, hsub, rfl, rfl, hlout, rfl⟩ := stepFailFStar_cont_iff.mp h''
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr
        ⟨rfl, uout, uin, huout, huin, hltOut, hltIn, hsub, rfl, rfl, hlout, rfl, rfl, rfl⟩))⟩

/-- Continuation case characterization for `stepCase4`. -/
theorem stepCase4_cont {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    {next : AlgoState S} (h : stepCase4 oracle b FStar c w st = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    next.d = st.d + δ ∧ next.D = st.D + Δ ∧ next.F = oracle (curCost b FStar c w next.d next.D) ∧
      ((case = .c4_1_1 ∧ δ = 0 ∧ Δ = f3 w b.S₀ FStar ci st.F ∧
          botLe b.lin (st.d + st.D + Δ) ∧ botLe b.lout (st.D + Δ) ∧
          next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c4_1_2_1 ∧ botLe b.lin (st.d + st.D + f3 w b.S₀ FStar ci st.F) ∧
          ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧ st.D + f3 w b.S₀ FStar ci st.F < lout ∧
            ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
            δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
            leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c4_2_1 ∧ ∃ lin : ℝ, b.lin = (lin : WithBot ℝ) ∧
            st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
            δ = f11 w b.S₀ FStar lin ci st.d st.D st.F ∧
            Δ = f10 w b.S₀ FStar lin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c4_2_2_1 ∧ ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧
            b.lout = (lout : WithBot ℝ) ∧ st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
            st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
            ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
            δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
            leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧
              next.Z = some st.F)) := by
  classical
  dsimp only [stepCase4, mkCont] at h
  by_cases hIn : botLe b.lin
      (st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
  · simp only [hIn] at h
    by_cases hOut : botLe b.lout
        (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
    · simp only [hOut] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, hIn, hOut, rfl, rfl, rfl⟩⟩
    · simp only [hOut] at h
      obtain ⟨lout, hlout, hlt, h'⟩ := (withFinBot_eq_iff hOut _ _).mp h
      obtain ⟨rfl, hsub, rfl, rfl, huin, rfl⟩ := stepFailOut_cont_iff.mp h'
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, hIn, lout, hlout, hlt, hsub, rfl, rfl, huin, rfl, rfl, rfl⟩)⟩
  · simp only [hIn] at h
    obtain ⟨lin, hlin, hltIn, h'⟩ := (withFinBot_eq_iff hIn _ _).mp h
    by_cases hOut' : botLe b.lout
        (st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · simp only [hOut'] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, lin, hlin, hltIn, rfl, rfl, hOut', rfl, rfl, rfl⟩))⟩
    · simp only [hOut'] at h'
      obtain ⟨lout, hlout, hltOut, h''⟩ := (withFinBot_eq_iff hOut' _ _).mp h'
      obtain ⟨rfl, hsub, rfl, rfl, huin, rfl⟩ := stepFailOut_cont_iff.mp h''
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr
        ⟨rfl, lin, lout, hlin, hlout, hltIn, hltOut, hsub, rfl, rfl, huin, rfl, rfl, rfl⟩))⟩

/-- Continuation case characterization for `stepCase5`. -/
theorem stepCase5_cont {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {X : Finset S} {case : AlgoCase}
    {δ Δ : ℝ} {next : AlgoState S}
    (h : stepCase5 oracle b FStar c w st X = .cont case δ Δ next) :
    let ci := curCost b FStar c w st.d st.D
    next.d = st.d + δ ∧ next.D = st.D + Δ ∧ next.F = oracle (curCost b FStar c w next.d next.D) ∧
      ((case = .c5_1_1 ∧ δ = f7 w b.S₀ FStar ci X st.F ∧ Δ = f12 w b.S₀ FStar ci X st.F ∧
          botLe b.lin (st.d + st.D + δ + Δ) ∧ botLe b.lout (st.D + Δ) ∧
          next.X = some X ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c5_1_2_1 ∧
          botLe b.lin (st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F) ∧
          ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
            st.D + f12 w b.S₀ FStar ci X st.F < lout ∧ ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
            δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
            leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c5_2_1 ∧ ∃ lin : ℝ, b.lin = (lin : WithBot ℝ) ∧
            st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
            δ = f11 w b.S₀ FStar lin ci st.d st.D st.F ∧
            Δ = f10 w b.S₀ FStar lin ci st.d st.D st.F ∧
            botLe b.lout (st.D + Δ) ∧ next.X = none ∧ next.Y = st.Y ∧ next.Z = some st.F) ∨
        (case = .c5_2_2_1 ∧ ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧
            b.lout = (lout : WithBot ℝ) ∧
            st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
            st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
            ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀) ∧
            δ = f9 w b.S₀ FStar lout ci st.D st.F ∧ Δ = lout - st.D ∧
            leTop (st.d + δ + lout) b.uin ∧ next.X = none ∧ next.Y = st.Y ∧
              next.Z = some st.F)) := by
  classical
  dsimp only [stepCase5, mkCont] at h
  by_cases hIn : botLe b.lin
      (st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F +
        f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
  · simp only [hIn] at h
    by_cases hOut : botLe b.lout
        (st.D + f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
    · simp only [hOut] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, hIn, hOut, rfl, rfl, rfl⟩⟩
    · simp only [hOut] at h
      obtain ⟨lout, hlout, hlt, h'⟩ := (withFinBot_eq_iff hOut _ _).mp h
      obtain ⟨rfl, hsub, rfl, rfl, huin, rfl⟩ := stepFailOut_cont_iff.mp h'
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, hIn, lout, hlout, hlt, hsub, rfl, rfl, huin, rfl, rfl, rfl⟩)⟩
  · simp only [hIn] at h
    obtain ⟨lin, hlin, hltIn, h'⟩ := (withFinBot_eq_iff hIn _ _).mp h
    by_cases hOut' : botLe b.lout
        (st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · simp only [hOut'] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, lin, hlin, hltIn, rfl, rfl, hOut', rfl, rfl, rfl⟩))⟩
    · simp only [hOut'] at h'
      obtain ⟨lout, hlout, hltOut, h''⟩ := (withFinBot_eq_iff hOut' _ _).mp h'
      obtain ⟨rfl, hsub, rfl, rfl, huin, rfl⟩ := stepFailOut_cont_iff.mp h''
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr
        ⟨rfl, lin, lout, hlin, hlout, hltIn, hltOut, hsub, rfl, rfl, huin, rfl, rfl, rfl⟩))⟩

/-- Infeasibility case characterization for `stepCase1`. -/
theorem stepCase1_infeasible {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase}
    (h : stepCase1 oracle b FStar c w st = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    (case = .c1_eq_infeasible ∧ st.F \ b.S₀ = FStar \ b.S₀) ∨
      (case = .c1_2_2 ∧ st.F \ b.S₀ ≠ FStar \ b.S₀ ∧
        ∃ uin lout : ℝ, b.uin = (uin : WithTop ℝ) ∧ b.lout = (lout : WithBot ℝ) ∧
          uin < st.d + st.D + f1 w b.S₀ FStar ci st.F ∧
          st.D + f2 w b.S₀ FStar uin ci st.d st.D st.F < lout) := by
  classical
  dsimp only [stepCase1, mkCont] at h
  by_cases h1 : st.F \ b.S₀ = FStar \ b.S₀
  · rw [ite_eq_left h1, StepOutcome.infeasible.injEq] at h
    rcases h with rfl
    exact Or.inl ⟨rfl, h1⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : leTop (st.d + st.D + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uin
  · simp [h2] at h
  rw [dite_eq_right h2] at h
  obtain ⟨uin, huin, hltIn, h'⟩ := (withFinTop_eq_iff h2 _ _).mp h
  by_cases h3 : botLe b.lout
      (st.D + f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
  · simp [h3] at h'
  rw [ite_eq_right h3] at h'
  cases hl : b.lout with
  | bot => exact False.elim (h3 (by simp [hl]))
  | coe lout =>
    simp only [hl, botLe_coe, not_le] at h3
    simp only [StepOutcome.infeasible.injEq] at h'
    rcases h' with rfl
    exact Or.inr ⟨rfl, h1, uin, lout, huin, rfl, hltIn, h3⟩

/-- Infeasibility case characterization for `stepCase2`. -/
theorem stepCase2_infeasible {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase}
    (h : stepCase2 oracle b FStar c w st = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    (case = .c2_1_2_2 ∧ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
        uin < st.d + st.D + f3 w b.S₀ FStar ci st.F ∧
        (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
          st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)) ∨
      (case = .c2_2_2_2 ∧ ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧
        b.uin = (uin : WithTop ℝ) ∧ uout < st.D + f3 w b.S₀ FStar ci st.F ∧
        uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
        (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
          st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)) := by
  classical
  dsimp only [stepCase2, mkCont] at h
  by_cases hOut : leTop (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uout
  · simp only [hOut] at h
    by_cases hIn : leTop
        (st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uin
    · simp [hIn] at h
    simp only [hIn] at h
    obtain ⟨uin, huin, hltIn, h'⟩ := (withFinTop_eq_iff hIn _ _).mp h
    obtain ⟨rfl, hsub⟩ := stepFailFStar_infeasible_iff.mp h'
    exact Or.inl ⟨rfl, uin, huin, hltIn, hsub⟩
  · simp only [hOut] at h
    obtain ⟨uout, huout, hltOut, h'⟩ := (withFinTop_eq_iff hOut _ _).mp h
    by_cases hIn' : leTop
        (st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
    · simp [hIn'] at h'
    simp only [hIn'] at h'
    obtain ⟨uin, huin, hltIn, h''⟩ := (withFinTop_eq_iff hIn' _ _).mp h'
    obtain ⟨rfl, hsub⟩ := stepFailFStar_infeasible_iff.mp h''
    exact Or.inr ⟨rfl, uout, uin, huout, huin, hltOut, hltIn, hsub⟩

/-- Infeasibility case characterization for `stepCase3`. -/
theorem stepCase3_infeasible {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {Z : Finset S} {case : AlgoCase}
    (h : stepCase3 oracle b FStar c w st Z = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    (case = .c3_1_2_2 ∧ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
        uin < st.d + st.D + f7 w b.S₀ FStar ci st.F Z + f8 w b.S₀ FStar ci st.F Z ∧
        (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
          st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)) ∨
      (case = .c3_2_2_2 ∧ ∃ uout uin : ℝ, b.uout = (uout : WithTop ℝ) ∧
        b.uin = (uin : WithTop ℝ) ∧ uout < st.D + f8 w b.S₀ FStar ci st.F Z ∧
        uin < st.d + f6 w b.S₀ FStar uout ci st.D st.F + uout ∧
        (st.F \ b.S₀ ⊆ FStar \ b.S₀ ∨ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
          st.D + f4 w b.S₀ FStar uin ci st.d st.D st.F < lout)) := by
  classical
  dsimp only [stepCase3, mkCont] at h
  by_cases hOut : leTop
      (st.D + f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z) b.uout
  · simp only [hOut] at h
    by_cases hIn : leTop
        (st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z +
          f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z) b.uin
    · simp [hIn] at h
    simp only [hIn] at h
    obtain ⟨uin, huin, hltIn, h'⟩ := (withFinTop_eq_iff hIn _ _).mp h
    obtain ⟨rfl, hsub⟩ := stepFailFStar_infeasible_iff.mp h'
    exact Or.inl ⟨rfl, uin, huin, hltIn, hsub⟩
  · simp only [hOut] at h
    obtain ⟨uout, huout, hltOut, h'⟩ := (withFinTop_eq_iff hOut _ _).mp h
    by_cases hIn' : leTop
        (st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout) b.uin
    · simp [hIn'] at h'
    simp only [hIn'] at h'
    obtain ⟨uin, huin, hltIn, h''⟩ := (withFinTop_eq_iff hIn' _ _).mp h'
    obtain ⟨rfl, hsub⟩ := stepFailFStar_infeasible_iff.mp h''
    exact Or.inr ⟨rfl, uout, uin, huout, huin, hltOut, hltIn, hsub⟩

/-- Infeasibility case characterization for `stepCase4`. -/
theorem stepCase4_infeasible {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {case : AlgoCase}
    (h : stepCase4 oracle b FStar c w st = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    (case = .c4_1_2_2 ∧ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
        st.D + f3 w b.S₀ FStar ci st.F < lout ∧
        (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
          uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)) ∨
      (case = .c4_2_2_2 ∧ ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧
        b.lout = (lout : WithBot ℝ) ∧ st.d + st.D + f3 w b.S₀ FStar ci st.F < lin ∧
        st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
        (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
          uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)) := by
  classical
  dsimp only [stepCase4, mkCont] at h
  by_cases hIn : botLe b.lin
      (st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
  · simp only [hIn] at h
    by_cases hOut : botLe b.lout
        (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
    · simp [hOut] at h
    simp only [hOut] at h
    obtain ⟨lout, hlout, hltOut, h'⟩ := (withFinBot_eq_iff hOut _ _).mp h
    obtain ⟨rfl, hsub⟩ := stepFailOut_infeasible_iff.mp h'
    exact Or.inl ⟨rfl, lout, hlout, hltOut, hsub⟩
  · simp only [hIn] at h
    obtain ⟨lin, hlin, hltIn, h'⟩ := (withFinBot_eq_iff hIn _ _).mp h
    by_cases hOut' : botLe b.lout
        (st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · simp [hOut'] at h'
    simp only [hOut'] at h'
    obtain ⟨lout, hlout, hltOut, h''⟩ := (withFinBot_eq_iff hOut' _ _).mp h'
    obtain ⟨rfl, hsub⟩ := stepFailOut_infeasible_iff.mp h''
    exact Or.inr ⟨rfl, lin, lout, hlin, hlout, hltIn, hltOut, hsub⟩

/-- Infeasibility case characterization for `stepCase5`. -/
theorem stepCase5_infeasible {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} {X : Finset S} {case : AlgoCase}
    (h : stepCase5 oracle b FStar c w st X = .infeasible case) :
    let ci := curCost b FStar c w st.d st.D
    (case = .c5_1_2_2 ∧ ∃ lout : ℝ, b.lout = (lout : WithBot ℝ) ∧
        st.D + f12 w b.S₀ FStar ci X st.F < lout ∧
        (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
          uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)) ∨
      (case = .c5_2_2_2 ∧ ∃ lin lout : ℝ, b.lin = (lin : WithBot ℝ) ∧
        b.lout = (lout : WithBot ℝ) ∧
        st.d + st.D + f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F < lin ∧
        st.D + f10 w b.S₀ FStar lin ci st.d st.D st.F < lout ∧
        (FStar \ b.S₀ ⊆ st.F \ b.S₀ ∨ ∃ uin : ℝ, b.uin = (uin : WithTop ℝ) ∧
          uin < st.d + f9 w b.S₀ FStar lout ci st.D st.F + lout)) := by
  classical
  dsimp only [stepCase5, mkCont] at h
  by_cases hIn : botLe b.lin
      (st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F +
        f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
  · simp only [hIn] at h
    by_cases hOut : botLe b.lout
        (st.D + f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
    · simp [hOut] at h
    simp only [hOut] at h
    obtain ⟨lout, hlout, hltOut, h'⟩ := (withFinBot_eq_iff hOut _ _).mp h
    obtain ⟨rfl, hsub⟩ := stepFailOut_infeasible_iff.mp h'
    exact Or.inl ⟨rfl, lout, hlout, hltOut, hsub⟩
  · simp only [hIn] at h
    obtain ⟨lin, hlin, hltIn, h'⟩ := (withFinBot_eq_iff hIn _ _).mp h
    by_cases hOut' : botLe b.lout
        (st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    · simp [hOut'] at h'
    simp only [hOut'] at h'
    obtain ⟨lout, hlout, hltOut, h''⟩ := (withFinBot_eq_iff hOut' _ _).mp h'
    obtain ⟨rfl, hsub⟩ := stepFailOut_infeasible_iff.mp h''
    exact Or.inr ⟨rfl, lin, lout, hlin, hlout, hltIn, hltOut, hsub⟩

end AlgorithmDef

end Papers.arxiv_2302_13414
