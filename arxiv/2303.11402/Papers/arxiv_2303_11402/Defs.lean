module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Bond Percolation Games on Rooted Galton–Watson Trees: Definitions and Compactness

This module formalizes the parameter domain, percolation labels, single-label probability law,
perfect-information strategy semantics, one-step finite-horizon recurrences, compactness,
determinacy, and subtree shift invariance for two-player bond percolation games on rooted
Ulam–Harris trees, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.MemGameParams`, `Papers.arxiv_2303_11402.gameParamsSet`,
  `Papers.arxiv_2303_11402.PercolationLabel`, `Papers.arxiv_2303_11402.GameOutcome`,
  `Papers.arxiv_2303_11402.labelMeasure`: admissible parameter region
  $I = \{(p, q) \in [0, 1]^2 : 0 < p + q < 1\}$, trap/target/safe percolation labels, win/lose/draw
  outcomes, and single-label probability law.
- `Papers.arxiv_2303_11402.GameStrategy`, `Papers.arxiv_2303_11402.PlayState`,
  `Papers.arxiv_2303_11402.bondPlayStep`, `Papers.arxiv_2303_11402.bondStateAfter`,
  `Papers.arxiv_2303_11402.bondPlayOutcome`, `Papers.arxiv_2303_11402.bondPlayDuration`:
  step-by-step perfect-information play of the bond percolation game on an Ulam–Harris tree.
- `Papers.arxiv_2303_11402.bondWin`, `Papers.arxiv_2303_11402.bondLose`,
  `Papers.arxiv_2303_11402.bondDraw`, `Papers.arxiv_2303_11402.bondWinBy`,
  `Papers.arxiv_2303_11402.bondLoseBy`, `Papers.arxiv_2303_11402.bondDuration`,
  `Papers.arxiv_2303_11402.bondDrawBy`: infinite-horizon and $n$-round outcome vertex sets and
  minimax game duration, together with one-step recursive characterizations, subtree shift
  invariance, compactness (`iUnion_bondWinBy_eq_bondWin`, `iUnion_bondLoseBy_eq_bondLose`), and
  determinacy (`bondDraw_eq_compl`, `iInter_bondDrawBy_eq_bondDraw`).

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.2: `MemGameParams`, `gameParamsSet`,
    `PercolationLabel`, `GameOutcome`, `labelMeasure`.
  - §2: `bondWin`, `bondLose`,
    `bondDraw`, `bondWinBy`, `bondLoseBy`, `bondDuration`, `bondDrawBy`,
    `mem_bondWinBy_succ_iff`, `mem_bondLoseBy_succ_iff`, `iUnion_bondWinBy_eq_bondWin`,
    `iUnion_bondLoseBy_eq_bondLose`, `bondDraw_eq_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Parameter domain, percolation labels, outcomes, and single-label measure -/

/-- Percolation labels assigned to edges (in the bond game) or vertices (in the site game). -/
inductive PercolationLabel : Type
  | trap
  | target
  | safe
  deriving DecidableEq

/-- Finite enumeration of `PercolationLabel`. -/
instance instFintypePercolationLabel : Fintype PercolationLabel :=
  ⟨{.trap, .target, .safe}, fun x ↦ by cases x <;> simp⟩

/-- Outcome of a two-player percolation game from the perspective of the first player $A$. -/
inductive GameOutcome : Type
  | win
  | lose
  | draw
  deriving DecidableEq

/-- Finite enumeration of `GameOutcome`. -/
instance instFintypeGameOutcome : Fintype GameOutcome :=
  ⟨{.win, .lose, .draw}, fun x ↦ by cases x <;> simp⟩

/-- Admissible percolation parameter predicate $0 \le p$, $0 \le q$, and $0 < p + q < 1$. -/
def MemGameParams (p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ p + q < 1

/-- Definitional unfolding of `MemGameParams`. -/
theorem memGameParams_def (p q : ℝ) :
    MemGameParams p q = (0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ p + q < 1) := rfl

/-- Equivalence characterization of `MemGameParams`. -/
@[simp, grind =]
theorem memGameParams_iff {p q : ℝ} :
    MemGameParams p q ↔ 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ p + q < 1 := Iff.rfl

/-- Admissible parameter region $I = \{(p, q) \in [0, 1]^2 : 0 < p + q < 1\}$. -/
def gameParamsSet : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ 0 < x.1 + x.2 ∧ x.1 + x.2 < 1}

/-- Definitional unfolding of `gameParamsSet`. -/
theorem gameParamsSet_def :
    gameParamsSet = {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ 0 < x.1 + x.2 ∧ x.1 + x.2 < 1} := rfl

/-- Membership of $(p, q)$ in `gameParamsSet` coincides with `MemGameParams p q`. -/
@[simp, grind =]
theorem mem_gameParamsSet_iff {p q : ℝ} :
    (p, q) ∈ gameParamsSet ↔ MemGameParams p q := by
  simp only [gameParamsSet, mem_ofPred_eq, mem_Icc, MemGameParams]
  constructor
  · rintro ⟨⟨hp, _⟩, ⟨hq, _⟩, hpos, hlt⟩
    exact ⟨hp, hq, hpos, hlt⟩
  · rintro ⟨hp, hq, hpos, hlt⟩
    exact ⟨⟨hp, by linarith⟩, ⟨hq, by linarith⟩, hpos, hlt⟩

/-- Trap probability $p$ is nonnegative under `MemGameParams p q`. -/
theorem MemGameParams.p_nonneg {p q : ℝ} (h : MemGameParams p q) : 0 ≤ p := h.1

/-- Target probability $q$ is nonnegative under `MemGameParams p q`. -/
theorem MemGameParams.q_nonneg {p q : ℝ} (h : MemGameParams p q) : 0 ≤ q := h.2.1

/-- The sum $p + q$ is strictly positive under `MemGameParams p q`. -/
theorem MemGameParams.add_pos {p q : ℝ} (h : MemGameParams p q) : 0 < p + q := h.2.2.1

/-- The sum $p + q$ is strictly less than $1$ under `MemGameParams p q`. -/
theorem MemGameParams.add_lt_one {p q : ℝ} (h : MemGameParams p q) : p + q < 1 := h.2.2.2

/-- The sum $p + q$ is at most $1$ under `MemGameParams p q`. -/
theorem MemGameParams.add_le_one {p q : ℝ} (h : MemGameParams p q) : p + q ≤ 1 := h.2.2.2.le

/-- Trap probability satisfies $p < 1$ under `MemGameParams p q`. -/
theorem MemGameParams.p_lt_one {p q : ℝ} (h : MemGameParams p q) : p < 1 := by
  linarith [h.q_nonneg, h.add_lt_one]

/-- Target probability satisfies $q < 1$ under `MemGameParams p q`. -/
theorem MemGameParams.q_lt_one {p q : ℝ} (h : MemGameParams p q) : q < 1 := by
  linarith [h.p_nonneg, h.add_lt_one]

/-- Trap probability belongs to $[0, 1]$ under `MemGameParams p q`. -/
theorem MemGameParams.p_mem_Icc {p q : ℝ} (h : MemGameParams p q) : p ∈ Icc 0 1 :=
  ⟨h.p_nonneg, h.p_lt_one.le⟩

/-- Target probability belongs to $[0, 1]$ under `MemGameParams p q`. -/
theorem MemGameParams.q_mem_Icc {p q : ℝ} (h : MemGameParams p q) : q ∈ Icc 0 1 :=
  ⟨h.q_nonneg, h.q_lt_one.le⟩

/-- The quantity $1 - q$ is strictly positive under `MemGameParams p q`. -/
theorem MemGameParams.one_sub_q_pos {p q : ℝ} (h : MemGameParams p q) : 0 < 1 - q :=
  sub_pos.mpr h.q_lt_one

/-- The quantity $1 - p$ is strictly positive under `MemGameParams p q`. -/
theorem MemGameParams.one_sub_p_pos {p q : ℝ} (h : MemGameParams p q) : 0 < 1 - p :=
  sub_pos.mpr h.p_lt_one

/-- Safe probability $1 - p - q$ is strictly positive under `MemGameParams p q`. -/
theorem MemGameParams.safe_pos {p q : ℝ} (h : MemGameParams p q) : 0 < 1 - p - q := by
  linarith [h.add_lt_one]

/-- Safe probability $1 - p - q$ is nonnegative under `MemGameParams p q`. -/
theorem MemGameParams.safe_nonneg {p q : ℝ} (h : MemGameParams p q) : 0 ≤ 1 - p - q :=
  h.safe_pos.le

/-- Safe probability $1 - p - q$ is strictly less than $1$ under `MemGameParams p q`. -/
theorem MemGameParams.safe_lt_one {p q : ℝ} (h : MemGameParams p q) : 1 - p - q < 1 := by
  linarith [h.add_pos]

/-- Default `PercolationLabel` inhabitant `.safe`. -/
instance instInhabitedPercolationLabel : Inhabited PercolationLabel := ⟨.safe⟩

/-- Discrete measurable space structure on `PercolationLabel`. -/
instance instMeasurableSpacePercolationLabel : MeasurableSpace PercolationLabel := ⊤

/-- `DiscreteMeasurableSpace` instance on `PercolationLabel`. -/
instance instDiscreteMeasurableSpacePercolationLabel :
    DiscreteMeasurableSpace PercolationLabel := ⟨fun _ ↦ trivial⟩

/-- Default `GameOutcome` inhabitant `.draw`. -/
instance instInhabitedGameOutcome : Inhabited GameOutcome := ⟨.draw⟩

/-- Discrete measurable space structure on `GameOutcome`. -/
instance instMeasurableSpaceGameOutcome : MeasurableSpace GameOutcome := ⊤

/-- `DiscreteMeasurableSpace` instance on `GameOutcome`. -/
instance instDiscreteMeasurableSpaceGameOutcome :
    DiscreteMeasurableSpace GameOutcome := ⟨fun _ ↦ trivial⟩

/-- Single-label probability distribution assigning mass $p$ to `.trap`, $q$ to `.target`, and
$1 - p - q$ to `.safe`. -/
noncomputable def labelMeasure (p q : ℝ) : Measure PercolationLabel :=
  ENNReal.ofReal p • Measure.dirac .trap +
    ENNReal.ofReal q • Measure.dirac .target +
    ENNReal.ofReal (1 - p - q) • Measure.dirac .safe

/-- Definitional unfolding of `labelMeasure`. -/
theorem labelMeasure_def (p q : ℝ) :
    labelMeasure p q =
      ENNReal.ofReal p • Measure.dirac .trap +
        ENNReal.ofReal q • Measure.dirac .target +
        ENNReal.ofReal (1 - p - q) • Measure.dirac .safe := rfl

/-- Mass of `{.trap}` under `labelMeasure p q`. -/
@[simp, grind =]
theorem labelMeasure_singleton_trap (p q : ℝ) :
    labelMeasure p q {.trap} = ENNReal.ofReal p := by
  simp [labelMeasure]

/-- Mass of `{.target}` under `labelMeasure p q`. -/
@[simp, grind =]
theorem labelMeasure_singleton_target (p q : ℝ) :
    labelMeasure p q {.target} = ENNReal.ofReal q := by
  simp [labelMeasure]

/-- Mass of `{.safe}` under `labelMeasure p q`. -/
@[simp, grind =]
theorem labelMeasure_singleton_safe (p q : ℝ) :
    labelMeasure p q {.safe} = ENNReal.ofReal (1 - p - q) := by
  simp [labelMeasure]

/-- `labelMeasure p q` is a probability measure whenever $0 \le p$, $0 \le q$, and $p + q \le 1$. -/
theorem isProbabilityMeasure_labelMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) : IsProbabilityMeasure (labelMeasure p q) := by
  refine ⟨?_⟩
  simp only [labelMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (add_nonneg hp hq) (by linarith)]
  ring_nf
  exact ENNReal.ofReal_one

/-- `labelMeasure p q` is a probability measure for all `(p, q)` satisfying `MemGameParams p q`. -/
theorem MemGameParams.isProbabilityMeasure_labelMeasure {p q : ℝ} (h : MemGameParams p q) :
    IsProbabilityMeasure (labelMeasure p q) :=
  Papers.arxiv_2303_11402.isProbabilityMeasure_labelMeasure h.p_nonneg h.q_nonneg h.add_le_one

/-- Real-valued probability of `{.trap}` under `labelMeasure p q` when $0 \le p$. -/
@[simp, grind =]
theorem labelMeasure_real_trap {p q : ℝ} (hp : 0 ≤ p) :
    (labelMeasure p q).real {.trap} = p := by
  simp [Measure.real, hp]

/-- Real-valued probability of `{.target}` under `labelMeasure p q` when $0 \le q$. -/
@[simp, grind =]
theorem labelMeasure_real_target {p q : ℝ} (hq : 0 ≤ q) :
    (labelMeasure p q).real {.target} = q := by
  simp [Measure.real, hq]

/-- Real-valued probability of `{.safe}` under `labelMeasure p q` when $p + q \le 1$. -/
@[simp, grind =]
theorem labelMeasure_real_safe {p q : ℝ} (hpq : p + q ≤ 1) :
    (labelMeasure p q).real {.safe} = 1 - p - q := by
  rw [Measure.real, labelMeasure_singleton_safe, ENNReal.toReal_ofReal (by linarith)]

/-! ### 2. Strategies and perfect-information bond percolation games on Ulam–Harris trees -/

/-- Under an Ulam–Harris reproduction configuration $\tau : \mathrm{List}\;\mathbb{N} \to
\mathbb{N}$, an alive vertex $u \in \mathcal{T}(\tau)$ has alive children $u \mathbin{++} [i]$
precisely for $i < \tau(u)$. -/
theorem mem_ulamHarrisAliveSet_child_iff {τ : List ℕ → ℕ} {u : List ℕ}
    (hu : u ∈ ProbabilityTheory.ulamHarrisAliveSet τ) (i : ℕ) :
    u ++ [i] ∈ ProbabilityTheory.ulamHarrisAliveSet τ ↔ i < τ u := by
  rw [ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff]
  exact and_iff_right hu

/-- A player's strategy on an Ulam–Harris tree $\tau : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$
selects a child index in $\mathrm{Fin}(\tau(u))$ at every vertex $u$ with $\tau(u) > 0$. Because
every vertex $v \mathbin{++} w$ reached from $v$ uniquely determines the full move sequence $w$,
this type encodes all perfect-information full-history strategies starting at $v$. -/
abbrev GameStrategy (τ : List ℕ → ℕ) : Type :=
  ∀ u : List ℕ, 0 < τ u → Fin (τ u)

/-- Default strategy always selecting the $0$-th child when available. -/
instance instInhabitedGameStrategy (τ : List ℕ → ℕ) : Inhabited (GameStrategy τ) :=
  ⟨fun _ h ↦ ⟨0, h⟩⟩

/-- Instantaneous state of a percolation game play on an Ulam–Harris tree: either `active u turn`
(token at vertex `u`, with `turn = true` for first player $A$ and `false` for second player $B$) or
`terminated won rounds` (game ended after `rounds` moves, with `won = true` if $A$ won). -/
inductive PlayState : Type
  | active (u : List ℕ) (turn : Bool)
  | terminated (won : Bool) (rounds : ℕ)
  deriving DecidableEq

/-- Default `PlayState` inhabitant `.active [] true`. -/
instance instInhabitedPlayState : Inhabited PlayState := ⟨.active [] true⟩

/-- One-round transition of the bond percolation game under reproduction configuration $\tau$,
directed-edge labels $\omega$, and strategies $\sigma_A, \sigma_B$, advancing from step $k$ to
step $k + 1$. -/
def bondPlayStep (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (σA σB : GameStrategy τ) (k : ℕ) : PlayState → PlayState
  | .terminated won r => .terminated won r
  | .active u turn =>
      if h : 0 < τ u then
        let i := if turn then σA u h else σB u h
        match ω (u, i.val) with
        | .target => .terminated turn (k + 1)
        | .trap => .terminated (!turn) (k + 1)
        | .safe => .active (u ++ [i.val]) (!turn)
      else
        .terminated (!turn) (k + 1)

/-- Play state of the bond percolation game starting at vertex $v$ after $k$ rounds. -/
def bondStateAfter (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : ℕ → PlayState
  | 0 => .active v true
  | k + 1 => bondPlayStep τ ω σA σB k (bondStateAfter τ ω v σA σB k)

/-- Initial state of `bondStateAfter` at round $0$. -/
@[simp, grind =]
theorem bondStateAfter_zero (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    bondStateAfter τ ω v σA σB 0 = .active v true := rfl

/-- Step equation for `bondStateAfter` at round $k + 1$. -/
@[simp, grind =]
theorem bondStateAfter_succ (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) (k : ℕ) :
    bondStateAfter τ ω v σA σB (k + 1) =
      bondPlayStep τ ω σA σB k (bondStateAfter τ ω v σA σB k) := rfl

private def PlayState.shiftRound : PlayState → PlayState
  | .active u turn => .active u (!turn)
  | .terminated won r => .terminated (!won) (r + 1)

private def GameOutcome.swap : GameOutcome → GameOutcome
  | .win => .lose
  | .lose => .win
  | .draw => .draw

private lemma bondPlayStep_shiftRound (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (σA σB : GameStrategy τ) (k : ℕ) (st : PlayState) :
    bondPlayStep τ ω σA σB (k + 1) st.shiftRound =
      (bondPlayStep τ ω σB σA k st).shiftRound := by
  cases st with
  | terminated won r => rfl
  | active u turn =>
    dsimp only [PlayState.shiftRound, bondPlayStep]
    by_cases hu : 0 < τ u
    · simp only [hu, ↓reduceDIte]
      have hturn : (if !turn then σA u hu else σB u hu) =
          (if turn then σB u hu else σA u hu) := by cases turn <;> rfl
      rw [hturn]
      cases ω (u, (if turn then σB u hu else σA u hu).val) <;> rfl
    · simp only [hu, ↓reduceDIte, Bool.not_not]

private lemma bondStateAfter_safe_succ (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) (hv : 0 < τ v)
    (hsafe : ω (v, (σA v hv).val) = .safe) (m : ℕ) :
    bondStateAfter τ ω v σA σB (m + 1) =
      (bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m).shiftRound := by
  induction m with
  | zero =>
    simp only [bondStateAfter_succ, bondStateAfter_zero, bondPlayStep, hv, ↓reduceDIte, ↓reduceIte,
      hsafe, PlayState.shiftRound]
  | succ m ih =>
    rw [bondStateAfter_succ, ih, bondPlayStep_shiftRound, ← bondStateAfter_succ]

private lemma bondStateAfter_terminated_mono {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k k' r : ℕ} {won : Bool} (hkk' : k ≤ k')
    (hk : bondStateAfter τ ω v σA σB k = .terminated won r) :
    bondStateAfter τ ω v σA σB k' = .terminated won r := by
  induction hkk' with
  | refl => exact hk
  | @step m _ ih => rw [bondStateAfter_succ, ih, bondPlayStep]

private lemma bondStateAfter_terminated_le {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k r : ℕ} {won : Bool}
    (hk : bondStateAfter τ ω v σA σB k = .terminated won r) : 1 ≤ r ∧ r ≤ k := by
  induction k generalizing won r with
  | zero => cases hk
  | succ k ih =>
    rw [bondStateAfter_succ] at hk
    cases hs : bondStateAfter τ ω v σA σB k with
    | terminated w' r' =>
      rw [hs, bondPlayStep] at hk
      injection hk with _ hr
      obtain ⟨h1, hle⟩ := ih hs
      exact ⟨hr ▸ h1, hr ▸ hle.trans (Nat.le_succ k)⟩
    | active u turn =>
      rw [hs, bondPlayStep] at hk
      by_cases hu : 0 < τ u
      · simp only [hu, ↓reduceDIte] at hk
        cases hlbl : ω (u, (if turn then σA u hu else σB u hu).val) <;>
          simp only [hlbl] at hk
        · injection hk with _ hr; omega
        · injection hk with _ hr; omega
        · cases hk
      · simp only [hu, ↓reduceDIte] at hk
        injection hk with _ hr; omega

private lemma bondStateAfter_terminated_at_round {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k r : ℕ} {won : Bool}
    (hk : bondStateAfter τ ω v σA σB k = .terminated won r) :
    bondStateAfter τ ω v σA σB r = .terminated won r := by
  induction k generalizing won r with
  | zero => cases hk
  | succ k ih =>
    by_cases hkr : r ≤ k
    · rw [bondStateAfter_succ] at hk
      cases hs : bondStateAfter τ ω v σA σB k with
      | terminated w' r' =>
        rw [hs, bondPlayStep] at hk
        injection hk with hw hr
        exact hw ▸ hr ▸ ih hs
      | active u turn =>
        rw [hs, bondPlayStep] at hk
        by_cases hu : 0 < τ u
        · simp only [hu, ↓reduceDIte] at hk
          cases hlbl : ω (u, (if turn then σA u hu else σB u hu).val) <;>
            simp only [hlbl] at hk
          · injection hk with _ hr; omega
          · injection hk with _ hr; omega
          · cases hk
        · simp only [hu, ↓reduceDIte] at hk
          injection hk with _ hr; omega
    · have hEq : r = k + 1 := le_antisymm (bondStateAfter_terminated_le hk).2 (by omega)
      exact hEq ▸ hk

private lemma bondStateAfter_terminated_unique {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k₁ k₂ r₁ r₂ : ℕ} {w₁ w₂ : Bool}
    (h₁ : bondStateAfter τ ω v σA σB k₁ = .terminated w₁ r₁)
    (h₂ : bondStateAfter τ ω v σA σB k₂ = .terminated w₂ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  have hm₁ := bondStateAfter_terminated_mono (Nat.le_max_left k₁ k₂) h₁
  have hm₂ := bondStateAfter_terminated_mono (Nat.le_max_right k₁ k₂) h₂
  rw [hm₁] at hm₂
  injection hm₂ with hw hr
  exact ⟨hw, hr⟩

private lemma bondStateAfter_active_prefix {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v u : List ℕ} {turn : Bool}
    {σA σB : GameStrategy τ} {k : ℕ}
    (hstate : bondStateAfter τ ω v σA σB k = .active u turn) :
    v <+: u ∧ u.length = v.length + k := by
  induction k generalizing u turn with
  | zero =>
    injection hstate with hu _
    exact hu ▸ ⟨List.prefix_refl v, rfl⟩
  | succ k ih =>
    rw [bondStateAfter_succ] at hstate
    cases hs : bondStateAfter τ ω v σA σB k with
    | terminated _ _ => rw [hs, bondPlayStep] at hstate; cases hstate
    | active w t =>
      obtain ⟨hpref, hlen⟩ := ih hs
      rw [hs, bondPlayStep] at hstate
      by_cases hw : 0 < τ w
      · simp only [hw, ↓reduceDIte] at hstate
        cases hlbl : ω (w, (if t then σA w hw else σB w hw).val) <;>
          simp only [hlbl] at hstate
        · cases hstate
        · cases hstate
        · injection hstate with hu _
          refine ⟨hu ▸ hpref.trans (List.prefix_append w _), ?_⟩
          rw [← hu, List.length_append, List.length_singleton, hlen, Nat.add_assoc]
      · simp only [hw, ↓reduceDIte] at hstate; cases hstate

private lemma bondStateAfter_congr {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {σA σA' σB σB' : GameStrategy τ}
    (hA : ∀ u h, v <+: u → σA u h = σA' u h)
    (hB : ∀ u h, v <+: u → σB u h = σB' u h) (k : ℕ) :
    bondStateAfter τ ω v σA σB k = bondStateAfter τ ω v σA' σB' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bondStateAfter_succ, bondStateAfter_succ, ← ih]
    cases hs : bondStateAfter τ ω v σA σB k with
    | terminated _ _ => rfl
    | active u turn =>
      obtain ⟨hpref, _⟩ := bondStateAfter_active_prefix hs
      dsimp only [bondPlayStep]
      by_cases hu : 0 < τ u
      · simp only [hu, ↓reduceDIte, hA u hu hpref, hB u hu hpref]
      · simp only [hu, ↓reduceDIte]

/-- Every active vertex reached during `bondStateAfter` starting from an alive vertex
$v \in \mathcal{T}(\tau)$ remains in $\mathcal{T}(\tau)$. -/
theorem bondStateAfter_mem_ulamHarrisAliveSet {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v u : List ℕ} {turn : Bool}
    {σA σB : GameStrategy τ} {k : ℕ}
    (hv : v ∈ ProbabilityTheory.ulamHarrisAliveSet τ)
    (hstate : bondStateAfter τ ω v σA σB k = .active u turn) :
    u ∈ ProbabilityTheory.ulamHarrisAliveSet τ := by
  induction k generalizing u turn with
  | zero =>
    injection hstate with hu _
    exact hu ▸ hv
  | succ k ih =>
    rw [bondStateAfter_succ] at hstate
    cases hs : bondStateAfter τ ω v σA σB k with
    | terminated _ _ => rw [hs, bondPlayStep] at hstate; cases hstate
    | active w t =>
      rw [hs, bondPlayStep] at hstate
      by_cases hw : 0 < τ w
      · simp only [hw, ↓reduceDIte] at hstate
        cases hlbl : ω (w, (if t then σA w hw else σB w hw).val) <;>
          simp only [hlbl] at hstate
        · cases hstate
        · cases hstate
        · injection hstate with hu _
          rw [← hu, ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff]
          exact ⟨ih hs, Fin.prop _⟩
      · simp only [hw, ↓reduceDIte] at hstate; cases hstate

/-- Duration in $\mathbb{N}_\infty$ of the bond percolation game play under $(\sigma_A, \sigma_B)$,
equal to $(r : \mathbb{N}_\infty)$ if the play terminates in $r$ rounds and $\top$ otherwise. -/
noncomputable def bondPlayDuration (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : ℕ∞ :=
  ⨅ k : ℕ, match bondStateAfter τ ω v σA σB k with
    | .active _ _ => ⊤
    | .terminated _ r => (r : ℕ∞)

/-- Outcome of the bond percolation game play under strategies $(\sigma_A, \sigma_B)$ starting at
vertex $v$. -/
noncomputable def bondPlayOutcome (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : GameOutcome := by
  classical
  exact if ∃ k r, bondStateAfter τ ω v σA σB k = .terminated true r then .win
    else if ∃ k r, bondStateAfter τ ω v σA σB k = .terminated false r then .lose
    else .draw

/-- Definitional unfolding of `bondPlayOutcome`. -/
theorem bondPlayOutcome_def (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    bondPlayOutcome τ ω v σA σB = by
      classical
      exact if ∃ k r, bondStateAfter τ ω v σA σB k = .terminated true r then .win
        else if ∃ k r, bondStateAfter τ ω v σA σB k = .terminated false r then .lose
        else .draw := by
  classical rfl

/-- Definitional unfolding of `bondPlayDuration`. -/
theorem bondPlayDuration_def (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    bondPlayDuration τ ω v σA σB =
      ⨅ k : ℕ, match bondStateAfter τ ω v σA σB k with
        | .active _ _ => ⊤
        | .terminated _ r => (r : ℕ∞) := rfl

private lemma bondPlayDuration_eq_of_terminated {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k r : ℕ} {won : Bool}
    (hk : bondStateAfter τ ω v σA σB k = .terminated won r) :
    bondPlayDuration τ ω v σA σB = (r : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf fun m ↦ ?_)
  · refine iInf_le_of_le k ?_
    simp [hk]
  · cases hm : bondStateAfter τ ω v σA σB m with
    | active _ _ => exact le_top
    | terminated w' r' =>
      obtain ⟨_, rfl⟩ := bondStateAfter_terminated_unique hk hm
      exact le_rfl

private lemma bondPlayOutcome_eq_win_iff {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} :
    bondPlayOutcome τ ω v σA σB = .win ↔
      ∃ k r, bondStateAfter τ ω v σA σB k = .terminated true r := by
  classical
  simp only [bondPlayOutcome]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₁]
  · simp [h₁]

private lemma bondPlayOutcome_eq_lose_iff {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} :
    bondPlayOutcome τ ω v σA σB = .lose ↔
      ∃ k r, bondStateAfter τ ω v σA σB k = .terminated false r := by
  classical
  simp only [bondPlayOutcome]
  split_ifs with h₁ h₂
  · constructor
    · intro h; cases h
    · rintro ⟨k₂, r₂, hk₂⟩
      obtain ⟨k₁, r₁, hk₁⟩ := h₁
      obtain ⟨hw, _⟩ := bondStateAfter_terminated_unique hk₁ hk₂
      cases hw
  · simp [h₂]
  · simp [h₂]

private lemma bondPlayOutcome_win_and_duration_le_iff {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} {n : ℕ} :
    (bondPlayOutcome τ ω v σA σB = .win ∧ bondPlayDuration τ ω v σA σB ≤ n) ↔
      ∃ r ≤ n, bondStateAfter τ ω v σA σB r = .terminated true r := by
  constructor
  · rintro ⟨hout, hdur⟩
    obtain ⟨k, r, hk⟩ := bondPlayOutcome_eq_win_iff.mp hout
    rw [bondPlayDuration_eq_of_terminated hk, Nat.cast_le] at hdur
    exact ⟨r, hdur, bondStateAfter_terminated_at_round hk⟩
  · rintro ⟨r, hr, hterm⟩
    exact ⟨bondPlayOutcome_eq_win_iff.mpr ⟨r, r, hterm⟩,
      (bondPlayDuration_eq_of_terminated hterm).trans_le (Nat.cast_le.mpr hr)⟩

private lemma bondPlayOutcome_lose_and_duration_le_iff {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} {n : ℕ} :
    (bondPlayOutcome τ ω v σA σB = .lose ∧ bondPlayDuration τ ω v σA σB ≤ n) ↔
      ∃ r ≤ n, bondStateAfter τ ω v σA σB r = .terminated false r := by
  constructor
  · rintro ⟨hout, hdur⟩
    obtain ⟨k, r, hk⟩ := bondPlayOutcome_eq_lose_iff.mp hout
    rw [bondPlayDuration_eq_of_terminated hk, Nat.cast_le] at hdur
    exact ⟨r, hdur, bondStateAfter_terminated_at_round hk⟩
  · rintro ⟨r, hr, hterm⟩
    exact ⟨bondPlayOutcome_eq_lose_iff.mpr ⟨r, r, hterm⟩,
      (bondPlayDuration_eq_of_terminated hterm).trans_le (Nat.cast_le.mpr hr)⟩

private lemma bondPlayOutcome_safe_succ {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {σA σB : GameStrategy τ} (hv : 0 < τ v)
    (hsafe : ω (v, (σA v hv).val) = .safe) :
    bondPlayOutcome τ ω v σA σB =
      (bondPlayOutcome τ ω (v ++ [(σA v hv).val]) σB σA).swap ∧
      bondPlayDuration τ ω v σA σB =
        bondPlayDuration τ ω (v ++ [(σA v hv).val]) σB σA + 1 := by
  have hterm_iff : ∀ won, (∃ k r, bondStateAfter τ ω v σA σB k = .terminated won r) ↔
      ∃ m s, bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated (!won) s := by
    intro won
    constructor
    · rintro ⟨k, r, hk⟩
      cases k with
      | zero => cases hk
      | succ m =>
        rw [bondStateAfter_safe_succ τ ω v σA σB hv hsafe m] at hk
        cases hm : bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
        | active _ _ => rw [hm, PlayState.shiftRound] at hk; cases hk
        | terminated w' s =>
          rw [hm, PlayState.shiftRound] at hk
          injection hk with hw _
          exact ⟨m, s, by simpa [← hw] using hm⟩
    · rintro ⟨m, s, hm⟩
      refine ⟨m + 1, s + 1, ?_⟩
      rw [bondStateAfter_safe_succ τ ω v σA σB hv hsafe m, hm, PlayState.shiftRound, Bool.not_not]
  constructor
  · classical
    by_cases hw : ∃ m s, bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated false s
    · have hw' : ∃ k r, bondStateAfter τ ω v σA σB k = .terminated true r :=
        (hterm_iff true).mpr hw
      rw [bondPlayOutcome_eq_win_iff.mpr hw', bondPlayOutcome_eq_lose_iff.mpr hw]; rfl
    · by_cases hl : ∃ m s, bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated true s
      · have hl' : ∃ k r, bondStateAfter τ ω v σA σB k = .terminated false r :=
          (hterm_iff false).mpr hl
        rw [bondPlayOutcome_eq_lose_iff.mpr hl', bondPlayOutcome_eq_win_iff.mpr hl]; rfl
      · have hnw : ¬ ∃ k r, bondStateAfter τ ω v σA σB k = .terminated true r :=
          mt (hterm_iff true).mp hw
        have hnl : ¬ ∃ k r, bondStateAfter τ ω v σA σB k = .terminated false r :=
          mt (hterm_iff false).mp hl
        simp [bondPlayOutcome, hw, hl, hnw, hnl, GameOutcome.swap]
  · classical
    by_cases hex : ∃ m w s, bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated w s
    · obtain ⟨m, w, s, hm⟩ := hex
      have hk : bondStateAfter τ ω v σA σB (m + 1) = .terminated (!w) (s + 1) := by
        rw [bondStateAfter_safe_succ τ ω v σA σB hv hsafe m, hm, PlayState.shiftRound]
      rw [bondPlayDuration_eq_of_terminated hk, bondPlayDuration_eq_of_terminated hm, Nat.cast_add,
        Nat.cast_one]
    · push Not at hex
      have hd1 : bondPlayDuration τ ω (v ++ [(σA v hv).val]) σB σA = ⊤ := by
        refine top_unique (le_iInf fun m ↦ ?_)
        cases hm : bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
        | active _ _ => exact le_rfl
        | terminated w s => exact (hex m w s hm).elim
      have hd2 : bondPlayDuration τ ω v σA σB = ⊤ := by
        refine top_unique (le_iInf fun k ↦ ?_)
        cases k with
        | zero => simp
        | succ m =>
          rw [bondStateAfter_safe_succ τ ω v σA σB hv hsafe m]
          cases hm : bondStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
          | active _ _ => simp [PlayState.shiftRound]
          | terminated w s => exact (hex m w s hm).elim
      rw [hd1, hd2, top_add]

private lemma bondPlayOutcome_congr {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {σA σA' σB σB' : GameStrategy τ}
    (hA : ∀ u h, v <+: u → σA u h = σA' u h)
    (hB : ∀ u h, v <+: u → σB u h = σB' u h) :
    bondPlayOutcome τ ω v σA σB = bondPlayOutcome τ ω v σA' σB' ∧
      bondPlayDuration τ ω v σA σB = bondPlayDuration τ ω v σA' σB' := by
  have hst : bondStateAfter τ ω v σA σB = bondStateAfter τ ω v σA' σB' :=
    funext (bondStateAfter_congr hA hB)
  refine ⟨?_, ?_⟩
  · dsimp only [bondPlayOutcome]; rw [hst]
  · dsimp only [bondPlayDuration]; rw [hst]

private def graftStrategy (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ) : GameStrategy τ :=
  fun u hu ↦
    if huv : u = v then (rootChoice (huv ▸ hu)).cast (by rw [huv])
    else match u.drop v.length with
      | i :: _ => sub i u hu
      | [] => ⟨0, hu⟩

private lemma graftStrategy_root (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ) (hv : 0 < τ v) :
    graftStrategy τ v rootChoice sub v hv = rootChoice hv := by
  simp [graftStrategy]

private lemma graftStrategy_child_prefix (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ)
    (i : ℕ) {u : List ℕ} (hu : 0 < τ u) (hpref : v ++ [i] <+: u) :
    graftStrategy τ v rootChoice sub u hu = sub i u hu := by
  obtain ⟨w, rfl⟩ := hpref
  have hne : v ++ [i] ++ w ≠ v := fun h ↦ by
    have hlen := congrArg List.length h; simp at hlen
  have hdrop : (v ++ [i] ++ w).drop v.length = i :: w := by
    rw [List.append_assoc, List.drop_left]; rfl
  dsimp only [graftStrategy]
  split_ifs with huv
  · exact (hne huv).elim
  · rw [hdrop]

private lemma enat_add_one_le_add_one_iff {x : ℕ∞} {n : ℕ} :
    x + 1 ≤ (n : ℕ∞) + 1 ↔ x ≤ n := by
  cases x with
  | top => simp
  | coe m => norm_cast; omega

/-- Infinite-horizon winning set $W$ for first player $A$ in the bond percolation game. -/
def bondWin (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | ∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB = .win}

/-- Membership characterization for `bondWin`. -/
theorem mem_bondWin_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ bondWin τ ω ↔ ∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB = .win := Iff.rfl

/-- Infinite-horizon losing set $L$ for first player $A$ (winning set for $B$) in the bond
percolation game. -/
def bondLose (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | ∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB = .lose}

/-- Membership characterization for `bondLose`. -/
theorem mem_bondLose_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ bondLose τ ω ↔ ∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB = .lose := Iff.rfl

/-- Infinite-horizon draw set $D$ in the bond percolation game, where $A$ can guarantee non-loss
and $B$ can guarantee non-win. -/
def bondDraw (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | (∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB ≠ .lose) ∧
    (∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB ≠ .win)}

/-- Membership characterization for `bondDraw`. -/
theorem mem_bondDraw_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ bondDraw τ ω ↔ (∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB ≠ .lose) ∧
      (∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB ≠ .win) := Iff.rfl

/-- Finite-horizon winning set $W_n$ of vertices from which $A$ can guarantee victory within at
most $n$ rounds in the bond percolation game. -/
def bondWinBy (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | ∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB = .win ∧ bondPlayDuration τ ω v σA σB ≤ n}

/-- Membership characterization for `bondWinBy`. -/
theorem mem_bondWinBy_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {n : ℕ}
    {v : List ℕ} :
    v ∈ bondWinBy τ ω n ↔
      ∃ σA, ∀ σB, bondPlayOutcome τ ω v σA σB = .win ∧ bondPlayDuration τ ω v σA σB ≤ n :=
  Iff.rfl

/-- Finite-horizon losing set $L_n$ of vertices from which $B$ can guarantee victory within at
most $n$ rounds in the bond percolation game. -/
def bondLoseBy (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | ∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB = .lose ∧ bondPlayDuration τ ω v σA σB ≤ n}

/-- Membership characterization for `bondLoseBy`. -/
theorem mem_bondLoseBy_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {n : ℕ}
    {v : List ℕ} :
    v ∈ bondLoseBy τ ω n ↔
      ∃ σB, ∀ σA, bondPlayOutcome τ ω v σA σB = .lose ∧ bondPlayDuration τ ω v σA σB ≤ n :=
  Iff.rfl

/-- Optimal minimax duration $\mathcal{T}(v) \in \mathbb{N}_\infty$ of the bond percolation game
starting at $v$. -/
noncomputable def bondDuration (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) : ℕ∞ := by
  classical
  exact if v ∈ bondWin τ ω then
      ⨅ (σA : GameStrategy τ) (_ : ∀ σB, bondPlayOutcome τ ω v σA σB = .win),
        ⨆ σB, bondPlayDuration τ ω v σA σB
    else if v ∈ bondLose τ ω then
      ⨅ (σB : GameStrategy τ) (_ : ∀ σA, bondPlayOutcome τ ω v σA σB = .lose),
        ⨆ σA, bondPlayDuration τ ω v σA σB
    else ⊤

/-- Definitional unfolding of `bondDuration`. -/
theorem bondDuration_def (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (v : List ℕ) :
    bondDuration τ ω v = by
      classical
      exact if v ∈ bondWin τ ω then
          ⨅ (σA : GameStrategy τ) (_ : ∀ σB, bondPlayOutcome τ ω v σA σB = .win),
            ⨆ σB, bondPlayDuration τ ω v σA σB
        else if v ∈ bondLose τ ω then
          ⨅ (σB : GameStrategy τ) (_ : ∀ σA, bondPlayOutcome τ ω v σA σB = .lose),
            ⨆ σA, bondPlayDuration τ ω v σA σB
        else ⊤ := by
  classical rfl

/-- Finite-horizon draw/continuation set $D_n = \{v \mid n + 1 \le \mathcal{T}(v)\}$ of vertices
from which the bond percolation game under optimal play lasts at least $n + 1$ rounds. -/
def bondDrawBy (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | (n + 1 : ℕ∞) ≤ bondDuration τ ω v}

/-- At $n = 0$ rounds, no vertex is in $W_0$ (`bondWinBy τ ω 0 = ∅`). -/
@[simp, grind =]
theorem bondWinBy_zero (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    bondWinBy τ ω 0 = ∅ := by
  ext v
  simp only [bondWinBy, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_forall]
  intro σA; refine ⟨default, fun h ↦ ?_⟩
  obtain ⟨r, hr, hterm⟩ := bondPlayOutcome_win_and_duration_le_iff.mp h
  rw [Nat.le_zero.mp hr] at hterm; cases hterm

/-- At $n = 0$ rounds, no vertex is in $L_0$ (`bondLoseBy τ ω 0 = ∅`). -/
@[simp, grind =]
theorem bondLoseBy_zero (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    bondLoseBy τ ω 0 = ∅ := by
  ext v; simp only [bondLoseBy, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists,
    not_forall]
  intro σB; refine ⟨default, fun h ↦ ?_⟩
  obtain ⟨r, hr, hterm⟩ := bondPlayOutcome_lose_and_duration_le_iff.mp h
  rw [Nat.le_zero.mp hr] at hterm; cases hterm

/-- Monotonicity of $W_n$ in the round bound $n$. -/
theorem bondWinBy_mono {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {m n : ℕ}
    (hmn : m ≤ n) : bondWinBy τ ω m ⊆ bondWinBy τ ω n :=
  fun _ ⟨σA, hσA⟩ ↦ ⟨σA, fun σB ↦ ⟨(hσA σB).1, (hσA σB).2.trans (Nat.cast_le.mpr hmn)⟩⟩

/-- Monotonicity of $L_n$ in the round bound $n$. -/
theorem bondLoseBy_mono {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {m n : ℕ}
    (hmn : m ≤ n) : bondLoseBy τ ω m ⊆ bondLoseBy τ ω n :=
  fun _ ⟨σB, hσB⟩ ↦ ⟨σB, fun σA ↦ ⟨(hσB σA).1, (hσB σA).2.trans (Nat.cast_le.mpr hmn)⟩⟩

/-- Every $n$-round winning vertex belongs to the infinite-horizon winning set $W$. -/
theorem bondWinBy_subset_bondWin (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) :
    bondWinBy τ ω n ⊆ bondWin τ ω :=
  fun _ ⟨σA, hσA⟩ ↦ ⟨σA, fun σB ↦ (hσA σB).1⟩

/-- Every $n$-round losing vertex belongs to the infinite-horizon losing set $L$. -/
theorem bondLoseBy_subset_bondLose (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) :
    bondLoseBy τ ω n ⊆ bondLose τ ω :=
  fun _ ⟨σB, hσB⟩ ↦ ⟨σB, fun σA ↦ (hσB σA).1⟩

/-- Disjointness of $W$ and $L$ in the bond percolation game. -/
theorem disjoint_bondWin_bondLose (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    Disjoint (bondWin τ ω) (bondLose τ ω) := by
  rw [Set.disjoint_left]; rintro v ⟨σA, hA⟩ ⟨σB, hB⟩; cases (hA σB).symm.trans (hB σA)

/-- Disjointness of $W_m$ and $L_n$ in the bond percolation game. -/
theorem disjoint_bondWinBy_bondLoseBy (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (m n : ℕ) : Disjoint (bondWinBy τ ω m) (bondLoseBy τ ω n) :=
  (disjoint_bondWin_bondLose τ ω).mono (bondWinBy_subset_bondWin τ ω m)
    (bondLoseBy_subset_bondLose τ ω n)

/-- One-step recursive characterization of $W_{n+1}$ in the bond percolation game: $v \in W_{n+1}$
iff $v$ has a `.target` outgoing edge or a `.safe` outgoing edge into $L_n$. -/
theorem mem_bondWinBy_succ_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ bondWinBy τ ω (n + 1) ↔
      (∃ i : Fin (τ v), ω (v, i.val) = .target) ∨
        (∃ i : Fin (τ v), ω (v, i.val) = .safe ∧ v ++ [i.val] ∈ bondLoseBy τ ω n) := by
  constructor
  · rintro ⟨σA, hσA⟩
    by_cases hv : 0 < τ v
    · let i := σA v hv
      cases hlbl : ω (v, i.val) with
      | target => exact Or.inl ⟨i, hlbl⟩
      | trap =>
        have h1 : bondStateAfter τ ω v σA default 1 = .terminated false 1 := by
          simp [bondStateAfter, bondPlayStep, hv, i, hlbl]
        cases ((hσA default).1.symm.trans (bondPlayOutcome_eq_lose_iff.mpr ⟨1, 1, h1⟩))
      | safe =>
        refine Or.inr ⟨i, hlbl, σA, fun σA_sub ↦ ?_⟩
        let σB' := graftStrategy τ v (fun h ↦ ⟨0, h⟩) (fun _ ↦ σA_sub)
        obtain ⟨hout, hdur⟩ := hσA σB'
        obtain ⟨hswap, hd⟩ := bondPlayOutcome_safe_succ (σA := σA) (σB := σB') hv hlbl
        have hcong := bondPlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB') (σA' := σA_sub) (σB := σA) (σB' := σA)
          (fun u hu hp ↦ graftStrategy_child_prefix τ v _ _ i.val hu hp) (fun _ _ _ ↦ rfl)
        rw [hout, hcong.1] at hswap
        rw [hd, hcong.2, Nat.cast_add, Nat.cast_one, enat_add_one_le_add_one_iff] at hdur
        refine ⟨?_, hdur⟩
        cases hsub : bondPlayOutcome τ ω (v ++ [i.val]) σA_sub σA <;>
          rw [hsub] at hswap <;> cases hswap
    · have h1 : bondStateAfter τ ω v σA default 1 = .terminated false 1 := by
        simp [bondStateAfter, bondPlayStep, hv]
      cases ((hσA default).1.symm.trans (bondPlayOutcome_eq_lose_iff.mpr ⟨1, 1, h1⟩))
  · rintro (⟨i, htarget⟩ | ⟨i, hsafe, σB_sub, hsub⟩)
    · refine ⟨graftStrategy τ v (fun _ ↦ i) (fun _ ↦ default), fun σB ↦ ?_⟩
      refine bondPlayOutcome_win_and_duration_le_iff.mpr ⟨1, Nat.succ_pos n, ?_⟩
      have hv : 0 < τ v := i.pos
      simp [bondStateAfter, bondPlayStep, hv, graftStrategy_root, htarget]
    · refine ⟨graftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub), fun σB ↦ ?_⟩
      have hv : 0 < τ v := i.pos
      have hroot : graftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub) v hv = i :=
        graftStrategy_root _ _ _ _ hv
      obtain ⟨hswap, hd⟩ := bondPlayOutcome_safe_succ
        (σA := graftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub)) (σB := σB) hv (hroot ▸ hsafe)
      rw [hroot] at hswap hd
      have hcong := bondPlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
        (σA := σB) (σA' := σB)
        (σB := graftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub)) (σB' := σB_sub)
        (fun _ _ _ ↦ rfl) (fun u hu hp ↦ graftStrategy_child_prefix τ v _ _ i.val hu hp)
      obtain ⟨hlose, hdur⟩ := hsub σB
      rw [hcong.1, hlose] at hswap
      rw [hcong.2] at hd
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨hswap, hd.trans_le (add_le_add_left hdur 1)⟩

/-- Characterization of $1$-round wins $W_1$ in the bond percolation game: $v \in W_1$ iff $v$ has
at least one `.target` outgoing edge. -/
theorem mem_bondWinBy_one_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} :
    v ∈ bondWinBy τ ω 1 ↔ ∃ i : Fin (τ v), ω (v, i.val) = .target := by
  rw [mem_bondWinBy_succ_iff]
  simp

/-- One-step recursive characterization of $L_{n+1}$ in the bond percolation game: $v \in L_{n+1}$
iff $v$ has no `.target` outgoing edge and every `.safe` outgoing edge leads into $W_n$. -/
theorem mem_bondLoseBy_succ_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ bondLoseBy τ ω (n + 1) ↔
      (∀ i : Fin (τ v), ω (v, i.val) ≠ .target) ∧
        (∀ i : Fin (τ v), ω (v, i.val) = .safe → v ++ [i.val] ∈ bondWinBy τ ω n) := by
  constructor
  · rintro ⟨σB, hσB⟩
    have hv_imp : ∀ i : Fin (τ v), ω (v, i.val) ≠ .target ∧
        (ω (v, i.val) = .safe → v ++ [i.val] ∈ bondWinBy τ ω n) := fun i ↦ by
      have hv : 0 < τ v := i.pos
      refine ⟨fun htarget ↦ ?_, fun hsafe ↦ ⟨σB, fun σB_sub ↦ ?_⟩⟩
      · let σA := graftStrategy τ v (fun _ ↦ i) (fun _ ↦ default)
        have h1 : bondStateAfter τ ω v σA σB 1 = .terminated true 1 := by
          simp [bondStateAfter, bondPlayStep, hv, σA, graftStrategy_root, htarget]
        cases ((hσB σA).1.symm.trans (bondPlayOutcome_eq_win_iff.mpr ⟨1, 1, h1⟩))
      · let σA := graftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub)
        have hroot : σA v hv = i := graftStrategy_root _ _ _ _ hv
        obtain ⟨hout, hdur⟩ := hσB σA
        obtain ⟨hswap, hd⟩ := bondPlayOutcome_safe_succ (σA := σA) (σB := σB) hv (hroot ▸ hsafe)
        rw [hroot] at hswap hd
        have hcong := bondPlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB) (σA' := σB) (σB := σA) (σB' := σB_sub)
          (fun _ _ _ ↦ rfl) (fun u hu hp ↦ graftStrategy_child_prefix τ v _ _ i.val hu hp)
        rw [hout, hcong.1] at hswap
        rw [hd, hcong.2, Nat.cast_add, Nat.cast_one, enat_add_one_le_add_one_iff] at hdur
        refine ⟨?_, hdur⟩
        cases hsub : bondPlayOutcome τ ω (v ++ [i.val]) σB σB_sub <;>
          rw [hsub] at hswap <;> cases hswap
    exact ⟨fun i ↦ (hv_imp i).1, fun i hi ↦ (hv_imp i).2 hi⟩
  · rintro ⟨hnot_target, hsafe_win⟩
    classical
    let sub : ℕ → GameStrategy τ := fun k ↦
      if hk : k < τ v then
        if hs : ω (v, k) = .safe then (hsafe_win ⟨k, hk⟩ hs).choose else default
      else default
    refine ⟨graftStrategy τ v (fun h ↦ ⟨0, h⟩) sub, fun σA ↦ ?_⟩
    by_cases hv : 0 < τ v
    · let i := σA v hv
      cases hlbl : ω (v, i.val) with
      | target => exact (hnot_target i hlbl).elim
      | trap =>
        refine bondPlayOutcome_lose_and_duration_le_iff.mpr ⟨1, Nat.succ_pos n, ?_⟩
        simp [bondStateAfter, bondPlayStep, hv, i, hlbl]
      | safe =>
        have hsub_eq : sub i.val = (hsafe_win i hlbl).choose := by simp [sub, i.isLt, hlbl]
        have hspec := (hsafe_win i hlbl).choose_spec σA
        obtain ⟨hswap, hd⟩ := bondPlayOutcome_safe_succ (σA := σA)
          (σB := graftStrategy τ v (fun h ↦ ⟨0, h⟩) sub) hv hlbl
        have hcong := bondPlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := graftStrategy τ v (fun h ↦ ⟨0, h⟩) sub)
          (σA' := (hsafe_win i hlbl).choose) (σB := σA) (σB' := σA)
          (fun u hu hp ↦ (graftStrategy_child_prefix τ v _ _ i.val hu hp).trans
            (by rw [hsub_eq])) (fun _ _ _ ↦ rfl)
        rw [hcong.1, hspec.1] at hswap
        change bondPlayDuration τ ω v σA (graftStrategy τ v (fun h ↦ ⟨0, h⟩) sub) =
          bondPlayDuration τ ω (v ++ [i.val]) (graftStrategy τ v (fun h ↦ ⟨0, h⟩) sub) σA + 1 at hd
        rw [hcong.2] at hd
        rw [Nat.cast_add, Nat.cast_one]
        exact ⟨hswap, hd.trans_le (add_le_add_left hspec.2 1)⟩
    · refine bondPlayOutcome_lose_and_duration_le_iff.mpr ⟨1, Nat.succ_pos n, ?_⟩
      simp [bondStateAfter, bondPlayStep, hv]

/-- Characterization of $1$-round losses $L_1$ in the bond percolation game: $v \in L_1$ iff every
outgoing edge from $v$ (vacuously when $v$ is childless) is labeled `.trap`. -/
theorem mem_bondLoseBy_one_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} :
    v ∈ bondLoseBy τ ω 1 ↔ ∀ i : Fin (τ v), ω (v, i.val) = .trap := by
  rw [mem_bondLoseBy_succ_iff]
  simp only [bondWinBy_zero, mem_empty_iff_false, imp_false]
  constructor
  · rintro ⟨hnt, hns⟩ i
    cases h : ω (v, i.val) with
    | trap => rfl
    | target => exact (hnt i h).elim
    | safe => exact (hns i h).elim
  · intro h
    refine ⟨fun i ht ↦ ?_, fun i hs ↦ ?_⟩
    · rw [h i] at ht; cases ht
    · rw [h i] at hs; cases hs

private lemma not_mem_iUnion_bondLoseBy_step {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {u : List ℕ}
    (hu : u ∉ ⋃ n : ℕ, bondLoseBy τ ω n) :
    (∃ i : Fin (τ u), ω (u, i.val) = .target) ∨
      ∃ i : Fin (τ u), ω (u, i.val) = .safe ∧ u ++ [i.val] ∉ ⋃ n : ℕ, bondWinBy τ ω n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnt, hsafe⟩ := hnot
  have hfin : ∀ i : Fin (τ u), ∃ n : ℕ, ω (u, i.val) = .safe → u ++ [i.val] ∈ bondWinBy τ ω n :=
    fun i ↦ by
      by_cases hs : ω (u, i.val) = .safe
      · obtain ⟨n, hn⟩ := mem_iUnion.mp (hsafe i hs)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose fn hfn using hfin
  let N := (Finset.univ : Finset (Fin (τ u))).sup fn
  exact hu (mem_iUnion.mpr ⟨N + 1, mem_bondLoseBy_succ_iff.mpr
    ⟨hnt, fun i hs ↦ bondWinBy_mono (Finset.le_sup (Finset.mem_univ i)) (hfn i hs)⟩⟩)

private lemma not_mem_iUnion_bondWinBy_step {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {u : List ℕ}
    (hu : u ∉ ⋃ n : ℕ, bondWinBy τ ω n) (i : Fin (τ u)) :
    ω (u, i.val) ≠ .target ∧
      (ω (u, i.val) = .safe → u ++ [i.val] ∉ ⋃ n : ℕ, bondLoseBy τ ω n) := by
  refine ⟨fun ht ↦ hu (mem_iUnion.mpr ⟨1, mem_bondWinBy_one_iff.mpr ⟨i, ht⟩⟩), fun hs hl ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hl
  exact hu (mem_iUnion.mpr ⟨n + 1, mem_bondWinBy_succ_iff.mpr (Or.inr ⟨i, hs, hn⟩)⟩)

private noncomputable def bondAvoidLoseStrategy (τ : List ℕ → ℕ)
    (ω : List ℕ × ℕ → PercolationLabel) : GameStrategy τ := fun u hu ↦ by
  classical
  exact if h : ∃ i : Fin (τ u), ω (u, i.val) = .target then h.choose
    else if h2 : ∃ i : Fin (τ u), ω (u, i.val) = .safe ∧
        u ++ [i.val] ∉ ⋃ n : ℕ, bondWinBy τ ω n then h2.choose
    else ⟨0, hu⟩

private lemma bondAvoidLoseStrategy_step {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {u : List ℕ}
    (huL : u ∉ ⋃ n : ℕ, bondLoseBy τ ω n) :
    ∃ hu : 0 < τ u,
      let j := bondAvoidLoseStrategy τ ω u hu
      ω (u, j.val) = .target ∨
        (ω (u, j.val) = .safe ∧ u ++ [j.val] ∉ ⋃ n : ℕ, bondWinBy τ ω n) := by
  classical
  by_cases htar : ∃ i : Fin (τ u), ω (u, i.val) = .target
  · obtain ⟨i₀, hi₀⟩ := htar
    have htar' : ∃ i : Fin (τ u), ω (u, i.val) = .target := ⟨i₀, hi₀⟩
    refine ⟨i₀.pos, ?_⟩
    simp only [bondAvoidLoseStrategy, htar', ↓reduceDIte]
    exact Or.inl htar'.choose_spec
  · have hsafe : ∃ i : Fin (τ u), ω (u, i.val) = .safe ∧
        u ++ [i.val] ∉ ⋃ n : ℕ, bondWinBy τ ω n :=
      (not_mem_iUnion_bondLoseBy_step huL).resolve_left htar
    obtain ⟨i₀, hi₀s, hi₀w⟩ := hsafe
    have hsafe' : ∃ i : Fin (τ u), ω (u, i.val) = .safe ∧
        u ++ [i.val] ∉ ⋃ n : ℕ, bondWinBy τ ω n := ⟨i₀, hi₀s, hi₀w⟩
    refine ⟨i₀.pos, ?_⟩
    simp only [bondAvoidLoseStrategy, htar, hsafe', ↓reduceDIte]
    exact Or.inr hsafe'.choose_spec

private lemma bondAvoidLoseStrategy_spec_A {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ}
    (hv : v ∉ ⋃ n : ℕ, bondLoseBy τ ω n) (σB : GameStrategy τ) :
    bondPlayOutcome τ ω v (bondAvoidLoseStrategy τ ω) σB ≠ .lose := by
  have hinv : ∀ k, match bondStateAfter τ ω v (bondAvoidLoseStrategy τ ω) σB k with
      | .terminated won _ => won = true
      | .active u true => u ∉ ⋃ n : ℕ, bondLoseBy τ ω n
      | .active u false => u ∉ ⋃ n : ℕ, bondWinBy τ ω n := fun k ↦ by
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [bondStateAfter_succ]
      cases hs : bondStateAfter τ ω v (bondAvoidLoseStrategy τ ω) σB k with
      | terminated won r => rw [hs] at ih; simp [bondPlayStep, ih]
      | active u turn =>
        rw [hs] at ih
        cases turn with
        | true =>
          obtain ⟨hu, hstep⟩ := bondAvoidLoseStrategy_step ih
          simp only [bondPlayStep, hu, ↓reduceDIte, ↓reduceIte]
          rcases hstep with htar | ⟨hsafe, hnext⟩
          · simp [htar]
          · simp [hsafe, hnext]
        | false =>
          by_cases hu : 0 < τ u
          · simp only [bondPlayStep, hu, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hnt, hns⟩ := not_mem_iUnion_bondWinBy_step ih (σB u hu)
            cases hlbl : ω (u, (σB u hu).val) with
            | target => exact (hnt hlbl).elim
            | trap => rfl
            | safe => exact hns hlbl
          · simp [bondPlayStep, hu]
  intro hlose
  obtain ⟨k, r, hk⟩ := bondPlayOutcome_eq_lose_iff.mp hlose
  have hk' := hinv k; rw [hk] at hk'; cases hk'

private lemma bondAvoidLoseStrategy_spec_B {τ : List ℕ → ℕ}
    {ω : List ℕ × ℕ → PercolationLabel} {v : List ℕ}
    (hv : v ∉ ⋃ n : ℕ, bondWinBy τ ω n) (σA : GameStrategy τ) :
    bondPlayOutcome τ ω v σA (bondAvoidLoseStrategy τ ω) ≠ .win := by
  have hinv : ∀ k, match bondStateAfter τ ω v σA (bondAvoidLoseStrategy τ ω) k with
      | .terminated won _ => won = false
      | .active u true => u ∉ ⋃ n : ℕ, bondWinBy τ ω n
      | .active u false => u ∉ ⋃ n : ℕ, bondLoseBy τ ω n := fun k ↦ by
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [bondStateAfter_succ]
      cases hs : bondStateAfter τ ω v σA (bondAvoidLoseStrategy τ ω) k with
      | terminated won r => rw [hs] at ih; simp [bondPlayStep, ih]
      | active u turn =>
        rw [hs] at ih
        cases turn with
        | true =>
          by_cases hu : 0 < τ u
          · simp only [bondPlayStep, hu, ↓reduceDIte, ↓reduceIte]
            obtain ⟨hnt, hns⟩ := not_mem_iUnion_bondWinBy_step ih (σA u hu)
            cases hlbl : ω (u, (σA u hu).val) with
            | target => exact (hnt hlbl).elim
            | trap => rfl
            | safe => exact hns hlbl
          · simp [bondPlayStep, hu]
        | false =>
          obtain ⟨hu, hstep⟩ := bondAvoidLoseStrategy_step ih
          simp only [bondPlayStep, hu, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          rcases hstep with htar | ⟨hsafe, hnext⟩
          · simp [htar]
          · simp [hsafe, hnext]
  intro hwin
  obtain ⟨k, r, hk⟩ := bondPlayOutcome_eq_win_iff.mp hwin
  have hk' := hinv k; rw [hk] at hk'; cases hk'

/-- Compactness of finite-horizon winning sets in the bond percolation game:
$\bigcup_{n=0}^\infty W_n = W$. -/
theorem iUnion_bondWinBy_eq_bondWin (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    (⋃ n : ℕ, bondWinBy τ ω n) = bondWin τ ω := by
  refine Subset.antisymm (iUnion_subset (bondWinBy_subset_bondWin τ ω)) fun v ⟨σA, hσA⟩ ↦ ?_
  by_contra hv
  exact bondAvoidLoseStrategy_spec_B hv σA (hσA (bondAvoidLoseStrategy τ ω))

/-- Compactness of finite-horizon losing sets in the bond percolation game:
$\bigcup_{n=0}^\infty L_n = L$. -/
theorem iUnion_bondLoseBy_eq_bondLose (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    (⋃ n : ℕ, bondLoseBy τ ω n) = bondLose τ ω := by
  refine Subset.antisymm (iUnion_subset (bondLoseBy_subset_bondLose τ ω)) fun v ⟨σB, hσB⟩ ↦ ?_
  by_contra hv
  exact bondAvoidLoseStrategy_spec_A hv σB (hσB (bondAvoidLoseStrategy τ ω))

/-- Determinacy of the bond percolation game: $D = (W \cup L)^c$. -/
theorem bondDraw_eq_compl (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    bondDraw τ ω = (bondWin τ ω ∪ bondLose τ ω)ᶜ := by
  ext v
  simp only [bondDraw, mem_ofPred_eq, mem_compl_iff, mem_union]
  constructor
  · rintro ⟨⟨σA, hA⟩, ⟨σB, hB⟩⟩ (⟨σA', hA'⟩ | ⟨σB', hB'⟩)
    · exact hB σA' (hA' σB)
    · exact hA σB' (hB' σA)
  · intro hnot
    push Not at hnot
    rw [← iUnion_bondWinBy_eq_bondWin] at hnot
    rw [← iUnion_bondLoseBy_eq_bondLose] at hnot
    exact ⟨⟨bondAvoidLoseStrategy τ ω, bondAvoidLoseStrategy_spec_A hnot.2⟩,
      ⟨bondAvoidLoseStrategy τ ω, bondAvoidLoseStrategy_spec_B hnot.1⟩⟩

/-- Characterization of `bondDuration τ ω v ≤ n` in terms of $W_n$ and $L_n$. -/
theorem bondDuration_le_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    bondDuration τ ω v ≤ n ↔ v ∈ bondWinBy τ ω n ∨ v ∈ bondLoseBy τ ω n := by
  classical
  have hlt_eq : ∀ x : ℕ∞, x ≤ (n : ℕ∞) ↔ x < ((n + 1 : ℕ) : ℕ∞) := fun x ↦ by
    cases x with
    | top => simp
    | coe m => norm_cast; omega
  constructor
  · intro hle
    simp only [bondDuration] at hle
    split_ifs at hle with hw hl
    · rw [hlt_eq, iInf_lt_iff] at hle
      obtain ⟨σA, hle⟩ := hle
      rw [iInf_lt_iff] at hle
      obtain ⟨hwin, hsup⟩ := hle
      refine Or.inl ⟨σA, fun σB ↦ ⟨hwin σB, ?_⟩⟩
      rw [hlt_eq]
      exact (le_iSup (fun σB' ↦ bondPlayDuration τ ω v σA σB') σB).trans_lt hsup
    · rw [hlt_eq, iInf_lt_iff] at hle
      obtain ⟨σB, hle⟩ := hle
      rw [iInf_lt_iff] at hle
      obtain ⟨hlose, hsup⟩ := hle
      refine Or.inr ⟨σB, fun σA ↦ ⟨hlose σA, ?_⟩⟩
      rw [hlt_eq]
      exact (le_iSup (fun σA' ↦ bondPlayDuration τ ω v σA' σB) σA).trans_lt hsup
    · simp at hle
  · rintro (hW | hL)
    · have hw : v ∈ bondWin τ ω := bondWinBy_subset_bondWin τ ω n hW
      obtain ⟨σA, hσA⟩ := hW
      simp only [bondDuration, hw, ↓reduceIte]
      exact iInf₂_le_of_le σA (fun σB ↦ (hσA σB).1) (iSup_le fun σB ↦ (hσA σB).2)
    · have hl : v ∈ bondLose τ ω := bondLoseBy_subset_bondLose τ ω n hL
      have hnw : v ∉ bondWin τ ω := Disjoint.notMem_of_mem_right (disjoint_bondWin_bondLose τ ω) hl
      obtain ⟨σB, hσB⟩ := hL
      simp only [bondDuration, hnw, hl, ↓reduceIte]
      exact iInf₂_le_of_le σB (fun σA ↦ (hσB σA).1) (iSup_le fun σA ↦ (hσB σA).2)

/-- Membership in $D_n$ (`bondDrawBy τ ω n`) is equivalent to lying outside both $W_n$ and
$L_n$. -/
theorem mem_bondDrawBy_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ bondDrawBy τ ω n ↔ v ∉ bondWinBy τ ω n ∧ v ∉ bondLoseBy τ ω n := by
  simp only [bondDrawBy, mem_ofPred_eq]
  have hiff : (n + 1 : ℕ∞) ≤ bondDuration τ ω v ↔ ¬ bondDuration τ ω v ≤ n := by
    cases bondDuration τ ω v with
    | top => simp
    | coe m => norm_cast; omega
  rw [hiff, bondDuration_le_iff, not_or]

/-- At $n = 0$ rounds, every vertex belongs to $D_0$ (`bondDrawBy τ ω 0 = Set.univ`). -/
@[simp, grind =]
theorem bondDrawBy_zero (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    bondDrawBy τ ω 0 = univ := by
  ext v; simp [mem_bondDrawBy_iff]

/-- Equality $D_n = (W_n \cup L_n)^c$ for the $n$-round bond percolation game sets. -/
theorem bondDrawBy_eq_compl (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ) :
    bondDrawBy τ ω n = (bondWinBy τ ω n ∪ bondLoseBy τ ω n)ᶜ := by
  ext v; simp [mem_bondDrawBy_iff]

/-- Antitonicity of $D_n$ in the round bound $n$. -/
theorem bondDrawBy_anti {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel} {m n : ℕ}
    (hmn : m ≤ n) : bondDrawBy τ ω n ⊆ bondDrawBy τ ω m := by
  intro v hv
  rw [mem_bondDrawBy_iff] at hv ⊢
  exact ⟨fun hW ↦ hv.1 (bondWinBy_mono hmn hW), fun hL ↦ hv.2 (bondLoseBy_mono hmn hL)⟩

/-- Intersection of finite-horizon continuation sets equals the draw set:
$\bigcap_{n=0}^\infty D_n = D$. -/
theorem iInter_bondDrawBy_eq_bondDraw (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    (⋂ n : ℕ, bondDrawBy τ ω n) = bondDraw τ ω := by
  ext v
  simp only [mem_iInter, mem_bondDrawBy_iff, bondDraw_eq_compl, mem_compl_iff, mem_union,
    ← iUnion_bondWinBy_eq_bondWin, ← iUnion_bondLoseBy_eq_bondLose, mem_iUnion]
  push Not
  exact forall_and

/-- Optimal duration `bondDuration τ ω v` is infinite ($\top$) if and only if $v \in D$. -/
theorem bondDuration_eq_top_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {v : List ℕ} :
    bondDuration τ ω v = ⊤ ↔ v ∈ bondDraw τ ω := by
  rw [← iInter_bondDrawBy_eq_bondDraw, mem_iInter]
  constructor
  · intro htop n; simp [bondDrawBy, htop]
  · intro hall
    cases hd : bondDuration τ ω v with
    | top => rfl
    | coe m =>
      have hm := hall m
      simp only [bondDrawBy, mem_ofPred_eq, hd] at hm
      norm_cast at hm; omega

/-- Subtree shift of directed-edge percolation labels at vertex $v$. -/
def bondEdgeShift (v : List ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    List ℕ × ℕ → PercolationLabel :=
  fun p ↦ ω (v ++ p.1, p.2)

/-- Definitional unfolding of `bondEdgeShift`. -/
theorem bondEdgeShift_def (v : List ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    bondEdgeShift v ω = fun p ↦ ω (v ++ p.1, p.2) := rfl

/-- Pointwise evaluation of `bondEdgeShift`. -/
@[simp, grind =]
theorem bondEdgeShift_apply (v : List ℕ) (ω : List ℕ × ℕ → PercolationLabel) (p : List ℕ × ℕ) :
    bondEdgeShift v ω p = ω (v ++ p.1, p.2) := rfl

private lemma mem_bondWinBy_LoseBy_append_iff (τ : List ℕ → ℕ)
    (ω : List ℕ × ℕ → PercolationLabel) (v : List ℕ) (n : ℕ) :
    (∀ u, v ++ u ∈ bondWinBy τ ω n ↔
      u ∈ bondWinBy (ProbabilityTheory.ulamHarrisShift v τ) (bondEdgeShift v ω) n) ∧
    (∀ u, v ++ u ∈ bondLoseBy τ ω n ↔
      u ∈ bondLoseBy (ProbabilityTheory.ulamHarrisShift v τ) (bondEdgeShift v ω) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [mem_bondWinBy_succ_iff, mem_bondWinBy_succ_iff]
      have hτ : τ (v ++ u) = ProbabilityTheory.ulamHarrisShift v τ u := rfl
      constructor
      · rintro (⟨i, ht⟩ | ⟨i, hs, hl⟩)
        · exact Or.inl ⟨i.cast hτ, ht⟩
        · rw [List.append_assoc, ih.2 (u ++ [i.val])] at hl
          exact Or.inr ⟨i.cast hτ, hs, hl⟩
      · rintro (⟨i, ht⟩ | ⟨i, hs, hl⟩)
        · exact Or.inl ⟨i.cast hτ.symm, ht⟩
        · rw [← ih.2 (u ++ [i.val]), ← List.append_assoc] at hl
          exact Or.inr ⟨i.cast hτ.symm, hs, hl⟩
    · rw [mem_bondLoseBy_succ_iff, mem_bondLoseBy_succ_iff]
      have hτ : τ (v ++ u) = ProbabilityTheory.ulamHarrisShift v τ u := rfl
      constructor
      · rintro ⟨hnt, hsw⟩
        refine ⟨fun i ↦ hnt (i.cast hτ.symm), fun i hs ↦ ?_⟩
        have hw := hsw (i.cast hτ.symm) hs
        rwa [Fin.val_cast, List.append_assoc, ih.1 (u ++ [i.val])] at hw
      · rintro ⟨hnt, hsw⟩
        refine ⟨fun i ↦ hnt (i.cast hτ), fun i hs ↦ ?_⟩
        have hw := hsw (i.cast hτ) hs
        rwa [Fin.val_cast, ← ih.1 (u ++ [i.val]), ← List.append_assoc] at hw

/-- Subtree shift invariance of $W_n$ in the bond percolation game. -/
theorem mem_bondWinBy_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (n : ℕ) :
    v ∈ bondWinBy τ ω n ↔
      [] ∈ bondWinBy (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) n := by
  rw [← bondEdgeShift_def]
  simpa [List.append_nil] using (mem_bondWinBy_LoseBy_append_iff τ ω v n).1 []

/-- Subtree shift invariance of $L_n$ in the bond percolation game. -/
theorem mem_bondLoseBy_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) (n : ℕ) :
    v ∈ bondLoseBy τ ω n ↔
      [] ∈ bondLoseBy (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) n := by
  rw [← bondEdgeShift_def]
  simpa [List.append_nil] using (mem_bondWinBy_LoseBy_append_iff τ ω v n).2 []

/-- Subtree shift invariance of $W$ in the bond percolation game. -/
theorem mem_bondWin_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ bondWin τ ω ↔
      [] ∈ bondWin (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) := by
  rw [← iUnion_bondWinBy_eq_bondWin, ← iUnion_bondWinBy_eq_bondWin, mem_iUnion, mem_iUnion]
  exact exists_congr fun n ↦ mem_bondWinBy_iff_root_shift τ ω v n

/-- Subtree shift invariance of $L$ in the bond percolation game. -/
theorem mem_bondLose_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ bondLose τ ω ↔
      [] ∈ bondLose (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) := by
  rw [← iUnion_bondLoseBy_eq_bondLose, ← iUnion_bondLoseBy_eq_bondLose, mem_iUnion, mem_iUnion]
  exact exists_congr fun n ↦ mem_bondLoseBy_iff_root_shift τ ω v n

/-- Subtree shift invariance of $D$ in the bond percolation game. -/
theorem mem_bondDraw_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ bondDraw τ ω ↔
      [] ∈ bondDraw (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) := by
  rw [bondDraw_eq_compl, bondDraw_eq_compl, mem_compl_iff, mem_compl_iff, mem_union, mem_union,
    mem_bondWin_iff_root_shift τ ω v, mem_bondLose_iff_root_shift τ ω v]

/-- Subtree shift invariance of optimal game duration `bondDuration`. -/
theorem bondDuration_eq_root_shift (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (v : List ℕ) :
    bondDuration τ ω v =
      bondDuration (ProbabilityTheory.ulamHarrisShift v τ)
        (fun p ↦ ω (v ++ p.1, p.2)) [] := by
  refine le_antisymm ?_ ?_
  · cases h2 : bondDuration (ProbabilityTheory.ulamHarrisShift v τ)
      (fun p ↦ ω (v ++ p.1, p.2)) [] with
    | top => exact le_top
    | coe m =>
      rw [bondDuration_le_iff, mem_bondWinBy_iff_root_shift, mem_bondLoseBy_iff_root_shift,
        ← bondDuration_le_iff, h2]
  · cases h1 : bondDuration τ ω v with
    | top => exact le_top
    | coe m =>
      rw [bondDuration_le_iff, ← mem_bondWinBy_iff_root_shift, ← mem_bondLoseBy_iff_root_shift,
        ← bondDuration_le_iff, h1]


end Papers.arxiv_2303_11402
