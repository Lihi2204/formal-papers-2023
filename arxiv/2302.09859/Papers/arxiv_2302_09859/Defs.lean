module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodor Cimpeanu, Luis Moniz Pereira, The
   Anh Han, "The evolutionary advantage of guilt: co-evolution of social and non-social guilt in
   structured populations", arXiv:2302.09859 (v2), https://arxiv.org/abs/2302.09859. Original
   paper copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Prisoner's Dilemma and Co-present Social/Non-Social Guilt Strategies

This module formalizes Sections 2.1–2.3 of `arXiv:2302.09859v2`:

- **Prisoner's Dilemma and Donation game** (`Section 2.1`): binary actions `PDAction` (`coop`,
  `defect`), general two-player payoff parameters `PDPayoffs` (`R`, `S`, `T`, `P`), strict
  Prisoner's Dilemma inequalities `IsPrisonersDilemma` (`T > R > P > S`), Iterated Prisoner's
  Dilemma anti-alternation condition `IsIPD` (`2 * R > T + S`), and the Donation game
  specialization `donationPayoffs b c` (`T = b`, `R = b - c`, `P = 0`, `S = -c` for `0 < c < b`).
- **Guilt threshold, adaptation, and sociability** (`Sections 2.2–2.3`): genotype components
  `GuiltThreshold` (`zero` for emotional `G = 0`, `top` for unemotional `G = +∞`), `Sociability`
  (`nonSocial`, `social`), transient guilt-counter dynamics, and the six co-present pure strategies
  `GuiltStrategy` (`C`, `D`, `DGDN`, `DGCN`, `DGDS`, `DGCS`).
- **Operational round-by-round IPD execution and exact payoff matrix derivation** (`Equation (1)`):
  multi-round action schedules, per-round guilt alleviation (`γ`) and social monitoring (`γ_s`)
  costs, proof that an emotional cooperator is payoff-equivalent to `C` in the absence of noise
  (Footnote 1), and `operationalAvgPayoff_eq_payoffMatrix` proving that averaging the
  round-by-round IPD payoffs over `Ω ≥ 1` rounds yields the six-strategy payoff matrix in
  Equation (1) with `Θ = Ω - 1`.

## Main declarations

- `Papers.arxiv_2302_09859.PDAction`, `Papers.arxiv_2302_09859.PDPayoffs`,
  `Papers.arxiv_2302_09859.PDPayoffs.IsPrisonersDilemma`,
  `Papers.arxiv_2302_09859.PDPayoffs.IsIPD`, `Papers.arxiv_2302_09859.donationPayoffs`.
- `Papers.arxiv_2302_09859.GuiltThreshold`, `Papers.arxiv_2302_09859.Sociability`,
  `Papers.arxiv_2302_09859.GuiltStrategy`, `Papers.arxiv_2302_09859.GuiltGame`.
- `Papers.arxiv_2302_09859.roundAction`, `Papers.arxiv_2302_09859.feelsGuiltAgainst`,
  `Papers.arxiv_2302_09859.roundNetPayoff`, `Papers.arxiv_2302_09859.operationalAvgPayoff`.
- `Papers.arxiv_2302_09859.payoffMatrix`,
  `Papers.arxiv_2302_09859.operationalAvgPayoff_eq_payoffMatrix`,
  `Papers.arxiv_2302_09859.emotionalCooperatorPayoff_eq_C`.

## Source correspondence

Anchored to `jri-main.tex` (`arXiv:2302.09859v2`):

- Section 2.1: `PDAction`, `PDPayoffs`, `PDPayoffs.stagePayoff`,
  `PDPayoffs.IsPrisonersDilemma`, `PDPayoffs.IsIPD`, `PDPayoffs.defect_strictly_dominates`,
  `donationPayoffs`, `isPrisonersDilemma_donationPayoffs`, `isIPD_donationPayoffs`,
  `donationPayoffs_cost_formula`, `donationPayoffs_reward_sub_punishment`.
- Section 2.2 & Section 2.3 (including Footnote 1): `GuiltThreshold`,
  `Sociability`, `GuiltStrategy`, `GuiltStrategy.threshold`, `GuiltStrategy.isEmotional`,
  `GuiltStrategy.isAdaptive`, `GuiltStrategy.isSocial`, `roundAction`, `feelsGuiltAgainst`,
  `roundNetPayoff`, `operationalAvgPayoff`, `emotionalCooperatorPayoff_eq_C`.
- Section 2.3, Equation (1): `GuiltGame`, `GuiltGame.theta`, `payoffMatrix`,
  `operationalAvgPayoff_eq_payoffMatrix`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2302_09859

/-! ### 1. Stage Prisoner's Dilemma and Donation game (Section 2.1) -/

/-- Binary actions in a single round of the Prisoner's Dilemma: cooperate (`coop`) or defect
(`defect`). -/
inductive PDAction : Type
  | coop : PDAction
  | defect : PDAction
  deriving DecidableEq, Repr

/-- Fintype instance on `PDAction`. -/
instance instFintypePDAction : Fintype PDAction where
  elems := {.coop, .defect}
  complete x := by cases x <;> simp

/-- Payoff parameters `(R, S, T, P)` of a symmetric two-player stage social dilemma: reward `R`
for mutual cooperation, sucker's payoff `S` for unilateral cooperation, temptation `T` for
unilateral defection, and punishment `P` for mutual defection. -/
@[ext]
structure PDPayoffs where
  /-- Reward for mutual cooperation `(C, C)`. -/
  R : ℝ
  /-- Sucker's payoff for `(C, D)`. -/
  S : ℝ
  /-- Temptation to defect for `(D, C)`. -/
  T : ℝ
  /-- Punishment for mutual defection `(D, D)`. -/
  P : ℝ

/-- Row-player stage payoff matrix `bordermatrix(C, D)` from Section 2.1. -/
def PDPayoffs.stagePayoff (p : PDPayoffs) : PDAction → PDAction → ℝ
  | .coop, .coop => p.R
  | .coop, .defect => p.S
  | .defect, .coop => p.T
  | .defect, .defect => p.P

@[simp, grind =]
theorem PDPayoffs.stagePayoff_coop_coop (p : PDPayoffs) :
    p.stagePayoff .coop .coop = p.R := by
  rfl

@[simp, grind =]
theorem PDPayoffs.stagePayoff_coop_defect (p : PDPayoffs) :
    p.stagePayoff .coop .defect = p.S := by
  rfl

@[simp, grind =]
theorem PDPayoffs.stagePayoff_defect_coop (p : PDPayoffs) :
    p.stagePayoff .defect .coop = p.T := by
  rfl

@[simp, grind =]
theorem PDPayoffs.stagePayoff_defect_defect (p : PDPayoffs) :
    p.stagePayoff .defect .defect = p.P := by
  rfl

/-- Strict Prisoner's Dilemma payoff ordering `T > R > P > S` (Section 2.1). -/
def PDPayoffs.IsPrisonersDilemma (p : PDPayoffs) : Prop :=
  p.S < p.P ∧ p.P < p.R ∧ p.R < p.T

theorem PDPayoffs.isPrisonersDilemma_def (p : PDPayoffs) :
    p.IsPrisonersDilemma = (p.S < p.P ∧ p.P < p.R ∧ p.R < p.T) := by
  rfl

@[simp, grind =]
theorem PDPayoffs.isPrisonersDilemma_iff {p : PDPayoffs} :
    p.IsPrisonersDilemma ↔ p.S < p.P ∧ p.P < p.R ∧ p.R < p.T := by
  rfl

/-- Iterated Prisoner's Dilemma payoff conditions: `T > R > P > S` together with `2 * R > T + S` so
that mutual cooperation outperforms alternating unilateral cooperation and defection (Section
2.1). -/
def PDPayoffs.IsIPD (p : PDPayoffs) : Prop :=
  p.IsPrisonersDilemma ∧ p.T + p.S < 2 * p.R

theorem PDPayoffs.isIPD_def (p : PDPayoffs) :
    p.IsIPD = (p.IsPrisonersDilemma ∧ p.T + p.S < 2 * p.R) := by
  rfl

@[simp, grind =]
theorem PDPayoffs.isIPD_iff {p : PDPayoffs} :
    p.IsIPD ↔ p.IsPrisonersDilemma ∧ p.T + p.S < 2 * p.R := by
  rfl

/-- In a single round of the Prisoner's Dilemma (`T > R > P > S`), defection strictly dominates
cooperation against every co-player action (Section 2.1). -/
theorem PDPayoffs.defect_strictly_dominates {p : PDPayoffs} (hp : p.IsPrisonersDilemma)
    (opp : PDAction) : p.stagePayoff .coop opp < p.stagePayoff .defect opp := by
  rw [PDPayoffs.isPrisonersDilemma_iff] at hp
  rcases hp with ⟨hSP, _, hRT⟩
  cases opp
  · exact hRT
  · exact hSP

/-- Donation game specialization of the Prisoner's Dilemma with benefit `b` and cost `c`
(`T = b`, `R = b - c`, `P = 0`, `S = -c`; Section 2.1). -/
def donationPayoffs (b c : ℝ) : PDPayoffs where
  R := b - c
  S := -c
  T := b
  P := 0

@[simp, grind =]
theorem donationPayoffs_R (b c : ℝ) : (donationPayoffs b c).R = b - c := by
  rfl

@[simp, grind =]
theorem donationPayoffs_S (b c : ℝ) : (donationPayoffs b c).S = -c := by
  rfl

@[simp, grind =]
theorem donationPayoffs_T (b c : ℝ) : (donationPayoffs b c).T = b := by
  rfl

@[simp, grind =]
theorem donationPayoffs_P (b c : ℝ) : (donationPayoffs b c).P = 0 := by
  rfl

/-- Whenever `0 < c` and `c < b`, `donationPayoffs b c` satisfies `IsPrisonersDilemma`
(`T > R > P > S`). -/
theorem isPrisonersDilemma_donationPayoffs {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (donationPayoffs b c).IsPrisonersDilemma := by
  simp only [PDPayoffs.isPrisonersDilemma_iff, donationPayoffs_S, donationPayoffs_P,
    donationPayoffs_R, donationPayoffs_T]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Whenever `0 < c` and `c < b`, `donationPayoffs b c` satisfies `IsIPD` (`T > R > P > S` and
`2 * R > T + S`, since `2(b - c) - (b - c) = b - c > 0`). -/
theorem isIPD_donationPayoffs {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (donationPayoffs b c).IsIPD := by
  refine ⟨isPrisonersDilemma_donationPayoffs hc hcb, ?_⟩
  simp only [donationPayoffs_T, donationPayoffs_S, donationPayoffs_R]
  linarith

/-- Donation game identity `(T - R + P - S) / 2 = c` used in Equations (7)–(8). -/
theorem donationPayoffs_cost_formula (b c : ℝ) :
    ((donationPayoffs b c).T - (donationPayoffs b c).R +
      (donationPayoffs b c).P - (donationPayoffs b c).S) / 2 = c := by
  simp only [donationPayoffs_T, donationPayoffs_R, donationPayoffs_P, donationPayoffs_S]
  ring

/-- Donation game identity `R - P = b - c` used in Equation (9). -/
theorem donationPayoffs_reward_sub_punishment (b c : ℝ) :
    (donationPayoffs b c).R - (donationPayoffs b c).P = b - c := by
  simp only [donationPayoffs_R, donationPayoffs_P, sub_zero]

/-! ### 2. Guilt thresholds, sociability, and the six strategies (Sections 2.2–2.3) -/

/-- Guilt threshold `G` of an agent (Sections 2.2–2.3): `zero` (`G = 0`, emotional agents feeling
guilt after a single wrongdoing) or `top` (`G = +∞`, unemotional agents who never feel guilt). -/
inductive GuiltThreshold : Type
  | zero : GuiltThreshold
  | top : GuiltThreshold
  deriving DecidableEq, Repr

/-- Sociability mode of an emotional agent (Section 2.3, factor III): `nonSocial` (experiences
guilt unconditionally upon wrongdoing at no social monitoring cost) or `social` (pays cost `γ_s` to
monitor co-player guilt and only experiences guilt if the co-player also feels guilty upon
wrongdoing). -/
inductive Sociability : Type
  | nonSocial : Sociability
  | social : Sociability
  deriving DecidableEq, Repr

/-- The six co-present pure strategies in the noiseless Iterated Prisoner's Dilemma with social and
non-social guilt (Section 2.3, items 1–6):
1. `C`: Unemotional cooperator (`G = +∞`, always cooperates)
2. `D`: Unemotional defector (`G = +∞`, always defects)
3. `DGDN`: Emotional non-adaptive non-social defector (`G = 0`, always defects, non-social)
4. `DGCN`: Emotional adaptive non-social defector (`G = 0`, defects initially then switches to `C`,
   non-social)
5. `DGDS`: Emotional non-adaptive social defector (`G = 0`, always defects, social)
6. `DGCS`: Emotional adaptive social defector (`G = 0`, defects initially then switches to `C` if
   guilt is triggered, social). -/
inductive GuiltStrategy : Type
  | C : GuiltStrategy
  | D : GuiltStrategy
  | DGDN : GuiltStrategy
  | DGCN : GuiltStrategy
  | DGDS : GuiltStrategy
  | DGCS : GuiltStrategy
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the six strategies `GuiltStrategy`. -/
instance instFintypeGuiltStrategy : Fintype GuiltStrategy where
  elems := {.C, .D, .DGDN, .DGCN, .DGDS, .DGCS}
  complete s := by cases s <;> simp

@[simp]
theorem card_guiltStrategy : Fintype.card GuiltStrategy = 6 := by
  rfl

/-- Guilt threshold `G` associated with each strategy (`G = +∞` for `C, D`; `G = 0` for
`DGDN, DGCN, DGDS, DGCS`). -/
def GuiltStrategy.threshold : GuiltStrategy → GuiltThreshold
  | .C | .D => .top
  | .DGDN | .DGCN | .DGDS | .DGCS => .zero

/-- Whether a strategy is guilt-prone / emotional (`G = 0`). -/
def GuiltStrategy.isEmotional (s : GuiltStrategy) : Bool :=
  match s.threshold with
  | .zero => true
  | .top => false

/-- Whether an emotional strategy adapts from `D` to `C` upon experiencing guilt. -/
def GuiltStrategy.isAdaptive : GuiltStrategy → Bool
  | .DGCN | .DGCS => true
  | .C | .D | .DGDN | .DGDS => false

/-- Whether a strategy incurs the social monitoring cost `γ_s` to observe co-player guilt. -/
def GuiltStrategy.isSocial : GuiltStrategy → Bool
  | .DGDS | .DGCS => true
  | .C | .D | .DGDN | .DGCN => false

@[simp]
theorem GuiltStrategy.isEmotional_C : GuiltStrategy.C.isEmotional = false := by rfl
@[simp]
theorem GuiltStrategy.isEmotional_D : GuiltStrategy.D.isEmotional = false := by rfl
@[simp]
theorem GuiltStrategy.isEmotional_DGDN : GuiltStrategy.DGDN.isEmotional = true := by rfl
@[simp]
theorem GuiltStrategy.isEmotional_DGCN : GuiltStrategy.DGCN.isEmotional = true := by rfl
@[simp]
theorem GuiltStrategy.isEmotional_DGDS : GuiltStrategy.DGDS.isEmotional = true := by rfl
@[simp]
theorem GuiltStrategy.isEmotional_DGCS : GuiltStrategy.DGCS.isEmotional = true := by rfl

/-! ### 3. Operational IPD guilt dynamics and derivation of Equation (1) -/

/-- Game specification for the co-present social and non-social guilt IPD (Table 1, Section 2.3):
stage payoffs `pd`, guilt alleviation cost `γ`, social monitoring cost `γ_s`, and number of IPD
rounds `Ω`. -/
@[ext]
structure GuiltGame where
  /-- Underlying stage social dilemma payoffs `(R, S, T, P)`. -/
  pd : PDPayoffs
  /-- Cost `γ` of alleviating guilt after wrongdoing. -/
  γ : ℝ
  /-- Additional social cost `γ_s` of monitoring and signalling guilt. -/
  γ_s : ℝ
  /-- Number of rounds `Ω` in the Iterated Prisoner's Dilemma. -/
  Ω : ℕ

/-- Shorthand `Θ = Ω - 1` (as a real number `(Ω : ℝ) - 1`) used in Equation (1). -/
def GuiltGame.theta (m : GuiltGame) : ℝ :=
  (m.Ω : ℝ) - 1

theorem GuiltGame.theta_def (m : GuiltGame) : m.theta = (m.Ω : ℝ) - 1 := by
  rfl

/-- Whether co-player `opp` triggers guilt in a socially aware emotional focal player (`DGDS` or
`DGCS`): true when `opp` either never harms (`C`) or feels guilty after a wrongdoing (`DGDN`,
`DGCN`, `DGDS`, `DGCS`), and false against an unemotional defector (`D`) (Section 2.3). -/
def GuiltStrategy.triggersSocialGuilt : GuiltStrategy → Bool
  | .D => false
  | .C | .DGDN | .DGCN | .DGDS | .DGCS => true

/-- Whether focal strategy `s` feels guilty after a defection against `opp` (Section 2.3):
non-social emotional players (`DGDN`, `DGCN`) always feel guilty after defecting; social emotional
players (`DGDS`, `DGCS`) feel guilty after defecting unless `opp = D`. -/
def feelsGuiltAgainst (s opp : GuiltStrategy) : Bool :=
  match s with
  | .C | .D => false
  | .DGDN | .DGCN => true
  | .DGDS | .DGCS => opp.triggersSocialGuilt

/-- Action chosen in round `t` (`0`-indexed) by focal strategy `s` paired with `opp` (Section 2.3):
- `C` cooperates in every round (`t ≥ 0`).
- `D`, `DGDN`, `DGDS` defect in every round (`t ≥ 0`).
- `DGCN` defects in round `0`, feels guilt, and adapts to `C` for all rounds `t ≥ 1`.
- `DGCS` defects in round `0`; if `feelsGuiltAgainst .DGCS opp` is true (`opp ≠ .D`), it feels
  guilt and adapts to `C` for all rounds `t ≥ 1`, whereas against `D` it feels no guilt and
  continues defecting in all rounds `t ≥ 1`. -/
def roundAction (s opp : GuiltStrategy) (t : ℕ) : PDAction :=
  match s with
  | .C => .coop
  | .D | .DGDN | .DGDS => .defect
  | .DGCN => if t = 0 then .defect else .coop
  | .DGCS => if t = 0 then .defect else if feelsGuiltAgainst .DGCS opp then .coop else .defect

/-- Net single-round payoff of focal strategy `s` against `opp` in round `t` (`0`-indexed):
stage PD payoff minus guilt alleviation cost `γ` whenever `s` defects and feels guilt against `opp`,
minus social monitoring cost `γ_s` whenever a social strategy `s` commits a wrongdoing (`defect`)
and evaluates co-player guilt (Section 2.3). -/
def roundNetPayoff (m : GuiltGame) (s opp : GuiltStrategy) (t : ℕ) : ℝ :=
  let aSelf := roundAction s opp t
  let aOpp := roundAction opp s t
  let base := m.pd.stagePayoff aSelf aOpp
  let guiltCost := if aSelf = .defect ∧ feelsGuiltAgainst s opp then m.γ else 0
  let socialCost := if aSelf = .defect ∧ s.isSocial then m.γ_s else 0
  base - guiltCost - socialCost

/-- Average per-round payoff over `Ω` rounds of the Iterated Prisoner's Dilemma between focal
strategy `s` and co-player `opp`. -/
noncomputable def operationalAvgPayoff (m : GuiltGame) (s opp : GuiltStrategy) : ℝ :=
  (∑ t ∈ Finset.range m.Ω, roundNetPayoff m s opp t) / (m.Ω : ℝ)

/-- Footnote 1 (Section 2.3): in the absence of noise, an emotional cooperator (`G = 0`,
always plays `coop`) never commits a wrongdoing, hence never triggers guilt or social costs and
achieves the exact same round-by-round payoff as the unemotional cooperator `C` against every
strategy `opp` and in every round `t`. -/
theorem emotionalCooperatorPayoff_eq_C (m : GuiltGame) (social : Bool) (opp : GuiltStrategy)
    (t : ℕ) :
    (let aSelf : PDAction := .coop
     let aOpp := roundAction opp .C t
     m.pd.stagePayoff aSelf aOpp -
       (if aSelf = .defect then m.γ else 0) -
       (if aSelf = .defect ∧ social then m.γ_s else 0)) =
      roundNetPayoff m .C opp t := by
  simp [roundNetPayoff, roundAction]

/-- Closed-form six-strategy row-player payoff matrix from Equation (1) (Section 2.3), written with
`Θ = m.theta = Ω - 1`. -/
noncomputable def payoffMatrix (m : GuiltGame) : Matrix GuiltStrategy GuiltStrategy ℝ :=
  let R := m.pd.R
  let S := m.pd.S
  let T := m.pd.T
  let P := m.pd.P
  let γ := m.γ
  let γ_s := m.γ_s
  let Ω : ℝ := m.Ω
  let Θ := m.theta
  Matrix.of fun s opp ↦
    match s, opp with
    | .C, .C => R
    | .C, .D => S
    | .C, .DGDN => S
    | .C, .DGCN => (S + R * Θ) / Ω
    | .C, .DGDS => S
    | .C, .DGCS => (S + R * Θ) / Ω
    | .D, .C => T
    | .D, .D => P
    | .D, .DGDN => P
    | .D, .DGCN => (P + T * Θ) / Ω
    | .D, .DGDS => P
    | .D, .DGCS => P
    | .DGDN, .C => T - γ
    | .DGDN, .D => P - γ
    | .DGDN, .DGDN => P - γ
    | .DGDN, .DGCN => (P + T * Θ) / Ω - γ
    | .DGDN, .DGDS => P - γ
    | .DGDN, .DGCS => (P + T * Θ) / Ω - γ
    | .DGCN, .C => (T - γ + R * Θ) / Ω
    | .DGCN, .D => (P - γ + S * Θ) / Ω
    | .DGCN, .DGDN => (P - γ + S * Θ) / Ω
    | .DGCN, .DGCN => (P - γ + R * Θ) / Ω
    | .DGCN, .DGDS => (P - γ + S * Θ) / Ω
    | .DGCN, .DGCS => (P - γ + R * Θ) / Ω
    | .DGDS, .C => T - γ - γ_s
    | .DGDS, .D => P - γ_s
    | .DGDS, .DGDN => P - γ - γ_s
    | .DGDS, .DGCN => (P + T * Θ) / Ω - γ - γ_s
    | .DGDS, .DGDS => P - γ - γ_s
    | .DGDS, .DGCS => (P + T * Θ) / Ω - γ - γ_s
    | .DGCS, .C => (T - γ - γ_s + R * Θ) / Ω
    | .DGCS, .D => P - γ_s
    | .DGCS, .DGDN => (P - γ - γ_s + S * Θ) / Ω
    | .DGCS, .DGCN => (P - γ - γ_s + R * Θ) / Ω
    | .DGCS, .DGDS => (P - γ - γ_s + S * Θ) / Ω
    | .DGCS, .DGCS => (P - γ - γ_s + R * Θ) / Ω

@[simp, grind =]
theorem payoffMatrix_C_C (m : GuiltGame) : payoffMatrix m .C .C = m.pd.R := by rfl
@[simp, grind =]
theorem payoffMatrix_C_D (m : GuiltGame) : payoffMatrix m .C .D = m.pd.S := by rfl
@[simp, grind =]
theorem payoffMatrix_C_DGDN (m : GuiltGame) : payoffMatrix m .C .DGDN = m.pd.S := by rfl
@[simp, grind =]
theorem payoffMatrix_C_DGCN (m : GuiltGame) :
    payoffMatrix m .C .DGCN = (m.pd.S + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_C_DGDS (m : GuiltGame) : payoffMatrix m .C .DGDS = m.pd.S := by rfl
@[simp, grind =]
theorem payoffMatrix_C_DGCS (m : GuiltGame) :
    payoffMatrix m .C .DGCS = (m.pd.S + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl

@[simp, grind =]
theorem payoffMatrix_D_C (m : GuiltGame) : payoffMatrix m .D .C = m.pd.T := by rfl
@[simp, grind =]
theorem payoffMatrix_D_D (m : GuiltGame) : payoffMatrix m .D .D = m.pd.P := by rfl
@[simp, grind =]
theorem payoffMatrix_D_DGDN (m : GuiltGame) : payoffMatrix m .D .DGDN = m.pd.P := by rfl
@[simp, grind =]
theorem payoffMatrix_D_DGCN (m : GuiltGame) :
    payoffMatrix m .D .DGCN = (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_D_DGDS (m : GuiltGame) : payoffMatrix m .D .DGDS = m.pd.P := by rfl
@[simp, grind =]
theorem payoffMatrix_D_DGCS (m : GuiltGame) : payoffMatrix m .D .DGCS = m.pd.P := by rfl

@[simp, grind =]
theorem payoffMatrix_DGDN_C (m : GuiltGame) : payoffMatrix m .DGDN .C = m.pd.T - m.γ := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDN_D (m : GuiltGame) : payoffMatrix m .DGDN .D = m.pd.P - m.γ := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDN_DGDN (m : GuiltGame) :
    payoffMatrix m .DGDN .DGDN = m.pd.P - m.γ := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDN_DGCN (m : GuiltGame) :
    payoffMatrix m .DGDN .DGCN = (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) - m.γ := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDN_DGDS (m : GuiltGame) :
    payoffMatrix m .DGDN .DGDS = m.pd.P - m.γ := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDN_DGCS (m : GuiltGame) :
    payoffMatrix m .DGDN .DGCS = (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) - m.γ := by rfl

@[simp, grind =]
theorem payoffMatrix_DGCN_C (m : GuiltGame) :
    payoffMatrix m .DGCN .C = (m.pd.T - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCN_D (m : GuiltGame) :
    payoffMatrix m .DGCN .D = (m.pd.P - m.γ + m.pd.S * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCN_DGDN (m : GuiltGame) :
    payoffMatrix m .DGCN .DGDN = (m.pd.P - m.γ + m.pd.S * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCN_DGCN (m : GuiltGame) :
    payoffMatrix m .DGCN .DGCN = (m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCN_DGDS (m : GuiltGame) :
    payoffMatrix m .DGCN .DGDS = (m.pd.P - m.γ + m.pd.S * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCN_DGCS (m : GuiltGame) :
    payoffMatrix m .DGCN .DGCS = (m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl

@[simp, grind =]
theorem payoffMatrix_DGDS_C (m : GuiltGame) :
    payoffMatrix m .DGDS .C = m.pd.T - m.γ - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDS_D (m : GuiltGame) :
    payoffMatrix m .DGDS .D = m.pd.P - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDS_DGDN (m : GuiltGame) :
    payoffMatrix m .DGDS .DGDN = m.pd.P - m.γ - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDS_DGCN (m : GuiltGame) :
    payoffMatrix m .DGDS .DGCN = (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) - m.γ - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDS_DGDS (m : GuiltGame) :
    payoffMatrix m .DGDS .DGDS = m.pd.P - m.γ - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGDS_DGCS (m : GuiltGame) :
    payoffMatrix m .DGDS .DGCS = (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) - m.γ - m.γ_s := by rfl

@[simp, grind =]
theorem payoffMatrix_DGCS_C (m : GuiltGame) :
    payoffMatrix m .DGCS .C = (m.pd.T - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCS_D (m : GuiltGame) :
    payoffMatrix m .DGCS .D = m.pd.P - m.γ_s := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCS_DGDN (m : GuiltGame) :
    payoffMatrix m .DGCS .DGDN = (m.pd.P - m.γ - m.γ_s + m.pd.S * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCS_DGCN (m : GuiltGame) :
    payoffMatrix m .DGCS .DGCN = (m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCS_DGDS (m : GuiltGame) :
    payoffMatrix m .DGCS .DGDS = (m.pd.P - m.γ - m.γ_s + m.pd.S * m.theta) / (m.Ω : ℝ) := by rfl
@[simp, grind =]
theorem payoffMatrix_DGCS_DGCS (m : GuiltGame) :
    payoffMatrix m .DGCS .DGCS = (m.pd.P - m.γ - m.γ_s + m.pd.R * m.theta) / (m.Ω : ℝ) := by rfl

private lemma sum_range_eventually_const {Ω : ℕ} (hΩ : 1 ≤ Ω) (f : ℕ → ℝ)
    (ht : ∀ t, t ≠ 0 → f t = f 1) :
    (∑ t ∈ Finset.range Ω, f t) = f 0 + f 1 * ((Ω : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hΩ
  rw [add_comm 1 k, Finset.sum_range_succ']
  have hrest : (∑ x ∈ Finset.range k, f (x + 1)) = ∑ _x ∈ Finset.range k, f 1 := by
    refine Finset.sum_congr rfl fun x _ ↦ ht (x + 1) (Nat.succ_ne_zero x)
  rw [hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact derivation of Equation (1) (Section 2.3): for every round horizon `1 ≤ m.Ω` and every
pair of strategies `s, opp : GuiltStrategy`, the operational multi-round average IPD payoff
`operationalAvgPayoff m s opp` equals `payoffMatrix m s opp`. -/
theorem operationalAvgPayoff_eq_payoffMatrix (m : GuiltGame) (hΩ : 1 ≤ m.Ω)
    (s opp : GuiltStrategy) :
    operationalAvgPayoff m s opp = payoffMatrix m s opp := by
  have hΩ_ne : (m.Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [operationalAvgPayoff]
  have hconst : ∀ t, t ≠ 0 → roundNetPayoff m s opp t = roundNetPayoff m s opp 1 := by
    intro t ht
    cases s <;> cases opp <;>
      simp [roundNetPayoff, roundAction, feelsGuiltAgainst, GuiltStrategy.triggersSocialGuilt,
        GuiltStrategy.isSocial, ht]
  rw [sum_range_eventually_const hΩ _ hconst]
  cases s <;> cases opp
  all_goals
    dsimp [roundNetPayoff, roundAction, feelsGuiltAgainst, GuiltStrategy.triggersSocialGuilt,
      GuiltStrategy.isSocial, PDPayoffs.stagePayoff]
    simp only [payoffMatrix_C_C, payoffMatrix_C_D, payoffMatrix_C_DGDN, payoffMatrix_C_DGCN,
      payoffMatrix_C_DGDS, payoffMatrix_C_DGCS, payoffMatrix_D_C, payoffMatrix_D_D,
      payoffMatrix_D_DGDN, payoffMatrix_D_DGCN, payoffMatrix_D_DGDS, payoffMatrix_D_DGCS,
      payoffMatrix_DGDN_C, payoffMatrix_DGDN_D, payoffMatrix_DGDN_DGDN, payoffMatrix_DGDN_DGCN,
      payoffMatrix_DGDN_DGDS, payoffMatrix_DGDN_DGCS, payoffMatrix_DGCN_C, payoffMatrix_DGCN_D,
      payoffMatrix_DGCN_DGDN, payoffMatrix_DGCN_DGCN, payoffMatrix_DGCN_DGDS,
      payoffMatrix_DGCN_DGCS, payoffMatrix_DGDS_C, payoffMatrix_DGDS_D, payoffMatrix_DGDS_DGDN,
      payoffMatrix_DGDS_DGCN, payoffMatrix_DGDS_DGDS, payoffMatrix_DGDS_DGCS, payoffMatrix_DGCS_C,
      payoffMatrix_DGCS_D, payoffMatrix_DGCS_DGDN, payoffMatrix_DGCS_DGCN, payoffMatrix_DGCS_DGDS,
      payoffMatrix_DGCS_DGCS, GuiltGame.theta_def]
    field_simp [hΩ_ne]
    ring

end Papers.arxiv_2302_09859
