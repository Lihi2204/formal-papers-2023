module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Booker, Manuel Miranda, Jesús A. Moreno
   López, José María Ramos Fernández, Max Reddel, Valeria Widler, Filippo Zimmaro, Alberto
   Antonioni, The Anh Han, "Discriminatory or Samaritan -- which AI is needed for humanity? An
   Evolutionary Game Theory Analysis of Hybrid Human-AI populations", arXiv:2306.17747 (v2),
   https://arxiv.org/abs/2306.17747v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Hybrid Human-AI Evolutionary Prisoner's Dilemma: Definitions

Core game-theoretic, stochastic finite-population, and deterministic infinite-population
definitions for the hybrid human-AI one-shot Prisoner's Dilemma model of
Booker et al. (`arXiv:2306.17747v2`).

## Main declarations

- `Strategy`, `AIStrategy`: human strategies (`C`, `D`) and AI behavioral strategies
  (`C` for Samaritan AI, `D` for Malicious AI, `IR` for Discriminatory / Intention-Recognition AI).
- `IsPrisonersDilemma`, `pdPayoff`: symmetric two-player Prisoner's Dilemma payoff ordering
  `S < P < R < T` and pairwise payoff matrix.
- `kroneckerDelta`, `humanVsAIPayoff`, `aiVsHumanPayoff`: interaction payoffs between human and
  AI agents.
- `fermiProb`: Fermi pairwise social-learning imitation probability.
- `coopPayoffFinite`, `defectPayoffFinite`, `payoffDiffFinite`, `transPlus`, `transMinus`,
  `transPlusHetero`, `transMinusHetero`: well-mixed finite-population expected payoffs and
  birth-death transition probabilities.
- `fixationProbDC`, `fixationProbCD`, `fixationRatio`, `stationaryCoopProb`, `roleModelFactorG`,
  `payoffSumFactorF`, `riskDominanceH`: fixation probabilities, stationary cooperation frequency,
  structural and payoff decomposition factors, and risk-dominance criterion.
- `payoffDiffSamaritanInf`, `payoffDiffDiscriminatoryInf`, `samaritanH`, `samaritanReplicatorRHS`,
  `samaritanAlphaCrit`, `discriminatoryReplicatorRHS`: infinite-population replicator dynamics
  quantities and critical AI threshold.

## Source correspondence

- `sections/models_and_methods.tex:9-18`: symmetric Prisoner's Dilemma payoff matrix (`pdPayoff`)
  and parameter ordering (`IsPrisonersDilemma`).
- `sections/models_and_methods.tex:22-24`, `86-98`, `126-131`: AI strategies (`AIStrategy`),
  Kronecker delta (`kroneckerDelta`), and human-AI payoffs (`humanVsAIPayoff`, `aiVsHumanPayoff`).
- `sections/models_and_methods.tex:70`: Fermi pairwise imitation rule (`fermiProb`).
- `sections/models_and_methods.tex:81-82`, `103-108`, `118-119`, `137`: finite-population payoffs
  (`coopPayoffFinite`, `defectPayoffFinite`), transition rates (`transPlus`, `transMinus`),
  and fixation probabilities (`fixationProbDC`, `fixationProbCD`).
- `sections/results.tex:6-31`: stationary cooperation share (`stationaryCoopProb`), fixation
  ratio (`fixationRatio`), decomposition factors (`roleModelFactorG`, `payoffSumFactorF`),
  and risk-dominance function (`riskDominanceH`).
- `sections/results.tex:144-160`, `193-198`: infinite-population payoff differences, replicator
  vector fields (`samaritanReplicatorRHS`, `discriminatoryReplicatorRHS`), auxiliary function
  (`samaritanH`), and critical AI fraction (`samaritanAlphaCrit`).
- `sections/formulas.tex:5-9`: heterogeneous human/AI selection-intensity transition rates
  (`transPlusHetero`, `transMinusHetero`).

## Formalization Notes

- In `sections/models_and_methods.tex:118`, the leading factor of `T^+(k)` is printed as
  `(N - k) / k` rather than `(N - k) / N`; `transPlus` uses the intended factor `(N - k) / N`
  matching `sections/results.tex:36, 63, 92` and `sections/formulas.tex:5`.
- In `sections/results.tex:29, 71`, `G_D(N, M)` is printed with `(M + 1)!` instead of `M!`;
  `roleModelFactorG .D` uses the exact product `(N - 1)! * M! / (N - 1 + M)!`.
- In `sections/formulas.tex:9`, `T^-(k)` repeats the prefactors of `T^+(k)`; `transMinusHetero`
  uses the cooperative-human and defective-AI prefactors matching
  `sections/models_and_methods.tex:119`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17747

/-- Strategies available to human agents in the one-shot Prisoner's Dilemma:
cooperate (`C`) or defect (`D`). -/
inductive Strategy : Type
  | C
  | D
  deriving DecidableEq

/-- Behavioral policies of AI agents: unconditional cooperation (`C`, Samaritan AI),
unconditional defection (`D`, Malicious AI), or intention recognition (`IR`, Discriminatory AI). -/
inductive AIStrategy : Type
  | C
  | D
  | IR
  deriving DecidableEq

/-- Standard symmetric Prisoner's Dilemma payoff ordering `S < P < R < T`. -/
def IsPrisonersDilemma (R S T P : ℝ) : Prop :=
  S < P ∧ P < R ∧ R < T

@[simp]
theorem isPrisonersDilemma_iff (R S T P : ℝ) :
    IsPrisonersDilemma R S T P ↔ S < P ∧ P < R ∧ R < T := by rfl

/-- Two-player symmetric Prisoner's Dilemma payoff matrix returning the payoff to the first
player (`R` for `(C, C)`, `S` for `(C, D)`, `T` for `(D, C)`, `P` for `(D, D)`). -/
def pdPayoff (R S T P : ℝ) : Strategy → Strategy → ℝ
  | .C, .C => R
  | .C, .D => S
  | .D, .C => T
  | .D, .D => P

@[simp]
theorem pdPayoff_C_C (R S T P : ℝ) : pdPayoff R S T P .C .C = R := by rfl

@[simp]
theorem pdPayoff_C_D (R S T P : ℝ) : pdPayoff R S T P .C .D = S := by rfl

@[simp]
theorem pdPayoff_D_C (R S T P : ℝ) : pdPayoff R S T P .D .C = T := by rfl

@[simp]
theorem pdPayoff_D_D (R S T P : ℝ) : pdPayoff R S T P .D .D = P := by rfl

/-- Kronecker delta `δ_{ai, st}` on AI strategies, equal to `1` when `ai = st` and `0` otherwise. -/
def kroneckerDelta (ai st : AIStrategy) : ℝ :=
  if ai = st then 1 else 0

@[simp]
theorem kroneckerDelta_self (ai : AIStrategy) : kroneckerDelta ai ai = 1 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem kroneckerDelta_of_ne {ai st : AIStrategy} (h : ai ≠ st) : kroneckerDelta ai st = 0 := by
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Payoff obtained by a human playing strategy `h` against an AI agent of type `ai`:
`π_{h, C}` if `ai = C`, `π_{h, D}` if `ai = D`, and `π_{h, h}` if `ai = IR`. -/
def humanVsAIPayoff (R S T P : ℝ) (ai : AIStrategy) (h : Strategy) : ℝ :=
  match ai with
  | .C => pdPayoff R S T P h .C
  | .D => pdPayoff R S T P h .D
  | .IR => pdPayoff R S T P h h

@[simp]
theorem humanVsAIPayoff_C (R S T P : ℝ) (h : Strategy) :
    humanVsAIPayoff R S T P .C h = pdPayoff R S T P h .C := by rfl

@[simp]
theorem humanVsAIPayoff_D (R S T P : ℝ) (h : Strategy) :
    humanVsAIPayoff R S T P .D h = pdPayoff R S T P h .D := by rfl

@[simp]
theorem humanVsAIPayoff_IR (R S T P : ℝ) (h : Strategy) :
    humanVsAIPayoff R S T P .IR h = pdPayoff R S T P h h := by rfl

/-- Payoff obtained by an AI agent of type `ai` against a human playing strategy `h`:
`π_{C, h}` if `ai = C`, `π_{D, h}` if `ai = D`, and `π_{h, h}` if `ai = IR`. -/
def aiVsHumanPayoff (R S T P : ℝ) (ai : AIStrategy) (h : Strategy) : ℝ :=
  match ai with
  | .C => pdPayoff R S T P .C h
  | .D => pdPayoff R S T P .D h
  | .IR => pdPayoff R S T P h h

@[simp]
theorem aiVsHumanPayoff_C (R S T P : ℝ) (h : Strategy) :
    aiVsHumanPayoff R S T P .C h = pdPayoff R S T P .C h := by rfl

@[simp]
theorem aiVsHumanPayoff_D (R S T P : ℝ) (h : Strategy) :
    aiVsHumanPayoff R S T P .D h = pdPayoff R S T P .D h := by rfl

@[simp]
theorem aiVsHumanPayoff_IR (R S T P : ℝ) (h : Strategy) :
    aiVsHumanPayoff R S T P .IR h = pdPayoff R S T P h h := by rfl

/-- Fermi pairwise comparison probability `(1 + exp(-β * (fB - fA)))⁻¹` that an agent with
fitness `fA` adopts the strategy of a role model with fitness `fB` at selection intensity `β`. -/
def fermiProb (β fA fB : ℝ) : ℝ :=
  (1 + Real.exp (-β * (fB - fA)))⁻¹

theorem fermiProb_def (β fA fB : ℝ) :
    fermiProb β fA fB = (1 + Real.exp (-β * (fB - fA)))⁻¹ := by rfl

/-- Average payoff `Π_C(k)` of a human cooperator in a well-mixed population of `N` humans (`k`
cooperators, `N - k` defectors) and `M` AI agents of type `ai`. -/
def coopPayoffFinite (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  (((k : ℝ) - 1) * R + ((N : ℝ) - (k : ℝ)) * S +
    (M : ℝ) * humanVsAIPayoff R S T P ai .C) / ((N : ℝ) + (M : ℝ) - 1)

theorem coopPayoffFinite_def (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    coopPayoffFinite R S T P ai N M k =
      (((k : ℝ) - 1) * R + ((N : ℝ) - (k : ℝ)) * S +
        (M : ℝ) * humanVsAIPayoff R S T P ai .C) / ((N : ℝ) + (M : ℝ) - 1) := by rfl

/-- Average payoff `Π_D(k)` of a human defector in a well-mixed population of `N` humans (`k`
cooperators, `N - k` defectors) and `M` AI agents of type `ai`. -/
def defectPayoffFinite (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  ((k : ℝ) * T + ((N : ℝ) - (k : ℝ) - 1) * P +
    (M : ℝ) * humanVsAIPayoff R S T P ai .D) / ((N : ℝ) + (M : ℝ) - 1)

theorem defectPayoffFinite_def (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    defectPayoffFinite R S T P ai N M k =
      ((k : ℝ) * T + ((N : ℝ) - (k : ℝ) - 1) * P +
        (M : ℝ) * humanVsAIPayoff R S T P ai .D) / ((N : ℝ) + (M : ℝ) - 1) := by rfl

/-- Finite-population payoff advantage `Δf(k) = Π_C(k) - Π_D(k)` of human cooperators over
human defectors. -/
def payoffDiffFinite (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  coopPayoffFinite R S T P ai N M k - defectPayoffFinite R S T P ai N M k

theorem payoffDiffFinite_def (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    payoffDiffFinite R S T P ai N M k =
      coopPayoffFinite R S T P ai N M k - defectPayoffFinite R S T P ai N M k := by rfl

/-- Transition probability `T^+(k)` of increasing the number of human cooperators from `k` to
`k + 1` in one step of the well-mixed Fermi birth-death process at intensity `β`. -/
def transPlus (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
    (((k : ℝ) + (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) /
      ((N : ℝ) + (M : ℝ))) *
    fermiProb β (defectPayoffFinite R S T P ai N M k) (coopPayoffFinite R S T P ai N M k)

theorem transPlus_def (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transPlus R S T P β ai N M k =
      (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
        (((k : ℝ) + (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) /
          ((N : ℝ) + (M : ℝ))) *
        fermiProb β (defectPayoffFinite R S T P ai N M k)
          (coopPayoffFinite R S T P ai N M k) := by rfl

/-- Transition probability `T^-(k)` of decreasing the number of human cooperators from `k` to
`k - 1` in one step of the well-mixed Fermi birth-death process at intensity `β`. -/
def transMinus (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) *
    ((((N : ℝ) - (k : ℝ)) +
        (1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ)) /
      ((N : ℝ) + (M : ℝ))) *
    fermiProb β (coopPayoffFinite R S T P ai N M k) (defectPayoffFinite R S T P ai N M k)

theorem transMinus_def (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transMinus R S T P β ai N M k =
      ((k : ℝ) / (N : ℝ)) *
        ((((N : ℝ) - (k : ℝ)) +
            (1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ)) /
          ((N : ℝ) + (M : ℝ))) *
        fermiProb β (coopPayoffFinite R S T P ai N M k)
          (defectPayoffFinite R S T P ai N M k) := by rfl

/-- Heterogeneous-tolerance upward transition probability `T^+(k)` with distinct human selection
intensity `βH` and AI imitation intensity `βAI`. -/
def transPlusHetero (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
    (((k : ℝ) / ((N : ℝ) + (M : ℝ))) *
        fermiProb βH (defectPayoffFinite R S T P ai N M k) (coopPayoffFinite R S T P ai N M k) +
      (((1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) / ((N : ℝ) + (M : ℝ))) *
        fermiProb βAI (defectPayoffFinite R S T P ai N M k)
          (coopPayoffFinite R S T P ai N M k))

theorem transPlusHetero_def (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transPlusHetero R S T P βH βAI ai N M k =
      (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
        (((k : ℝ) / ((N : ℝ) + (M : ℝ))) *
            fermiProb βH (defectPayoffFinite R S T P ai N M k)
              (coopPayoffFinite R S T P ai N M k) +
          (((1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) / ((N : ℝ) + (M : ℝ))) *
            fermiProb βAI (defectPayoffFinite R S T P ai N M k)
              (coopPayoffFinite R S T P ai N M k)) := by rfl

/-- Heterogeneous-tolerance downward transition probability `T^-(k)` with distinct human selection
intensity `βH` and AI imitation intensity `βAI`. -/
def transMinusHetero (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) *
    ((((N : ℝ) - (k : ℝ)) / ((N : ℝ) + (M : ℝ))) *
        fermiProb βH (coopPayoffFinite R S T P ai N M k) (defectPayoffFinite R S T P ai N M k) +
      (((1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ)) /
          ((N : ℝ) + (M : ℝ))) *
        fermiProb βAI (coopPayoffFinite R S T P ai N M k)
          (defectPayoffFinite R S T P ai N M k))

theorem transMinusHetero_def (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transMinusHetero R S T P βH βAI ai N M k =
      ((k : ℝ) / (N : ℝ)) *
        ((((N : ℝ) - (k : ℝ)) / ((N : ℝ) + (M : ℝ))) *
            fermiProb βH (coopPayoffFinite R S T P ai N M k)
              (defectPayoffFinite R S T P ai N M k) +
          (((1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ)) /
              ((N : ℝ) + (M : ℝ))) *
            fermiProb βAI (coopPayoffFinite R S T P ai N M k)
              (defectPayoffFinite R S T P ai N M k)) := by rfl

/-- Fixation probability `ρ_{D, C}` of a single human cooperator mutant invading a resident
population of `N - 1` human defectors under birth-death rates `tPlus, tMinus`. -/
def fixationProbDC (tPlus tMinus : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 + ∑ i ∈ Finset.range (N - 1),
    ∏ j ∈ Finset.range (i + 1), (tMinus (j + 1) / tPlus (j + 1)))⁻¹

theorem fixationProbDC_def (tPlus tMinus : ℕ → ℝ) (N : ℕ) :
    fixationProbDC tPlus tMinus N =
      (1 + ∑ i ∈ Finset.range (N - 1),
        ∏ j ∈ Finset.range (i + 1), (tMinus (j + 1) / tPlus (j + 1)))⁻¹ := by rfl

/-- Fixation probability `ρ_{C, D}` of a single human defector mutant invading a resident
population of `N - 1` human cooperators under birth-death rates `tPlus, tMinus`. -/
def fixationProbCD (tPlus tMinus : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 + ∑ i ∈ Finset.range (N - 1),
    ∏ j ∈ Finset.range (i + 1), (tPlus (N - 1 - j) / tMinus (N - 1 - j)))⁻¹

theorem fixationProbCD_def (tPlus tMinus : ℕ → ℝ) (N : ℕ) :
    fixationProbCD tPlus tMinus N =
      (1 + ∑ i ∈ Finset.range (N - 1),
        ∏ j ∈ Finset.range (i + 1), (tPlus (N - 1 - j) / tMinus (N - 1 - j)))⁻¹ := by rfl

/-- Fixation probability ratio `r = ρ_{D, C} / ρ_{C, D}`. -/
def fixationRatio (tPlus tMinus : ℕ → ℝ) (N : ℕ) : ℝ :=
  fixationProbDC tPlus tMinus N / fixationProbCD tPlus tMinus N

theorem fixationRatio_def (tPlus tMinus : ℕ → ℝ) (N : ℕ) :
    fixationRatio tPlus tMinus N =
      fixationProbDC tPlus tMinus N / fixationProbCD tPlus tMinus N := by rfl

/-- Stationary cooperation probability `r / (1 + r) = ρ_{D, C} / (ρ_{C, D} + ρ_{D, C})` of the
two-state small-mutation Markov chain between all-defection and all-cooperation. -/
def stationaryCoopProb (tPlus tMinus : ℕ → ℝ) (N : ℕ) : ℝ :=
  fixationRatio tPlus tMinus N / (1 + fixationRatio tPlus tMinus N)

theorem stationaryCoopProb_def (tPlus tMinus : ℕ → ℝ) (N : ℕ) :
    stationaryCoopProb tPlus tMinus N =
      fixationRatio tPlus tMinus N / (1 + fixationRatio tPlus tMinus N) := by rfl

/-- Structural role-model factor `G_{AI}(N, M)` in the fixation-ratio decomposition
`ρ_{D, C} / ρ_{C, D} = G_{AI}(N, M) * exp(β * F_{AI}(N, M))`. -/
def roleModelFactorG (ai : AIStrategy) (N M : ℕ) : ℝ :=
  match ai with
  | .C => ((N - 1 + M).factorial : ℝ) / (((N - 1).factorial : ℝ) * (M.factorial : ℝ))
  | .D => (((N - 1).factorial : ℝ) * (M.factorial : ℝ)) / ((N - 1 + M).factorial : ℝ)
  | .IR => 1

theorem roleModelFactorG_C (N M : ℕ) :
    roleModelFactorG .C N M =
      ((N - 1 + M).factorial : ℝ) / (((N - 1).factorial : ℝ) * (M.factorial : ℝ)) := by rfl

theorem roleModelFactorG_D (N M : ℕ) :
    roleModelFactorG .D N M =
      (((N - 1).factorial : ℝ) * (M.factorial : ℝ)) / ((N - 1 + M).factorial : ℝ) := by rfl

theorem roleModelFactorG_IR (N M : ℕ) :
    roleModelFactorG .IR N M = 1 := by rfl

/-- Cumulative payoff-difference factor `F_{AI}(N, M) = ∑_{k=1}^{N-1} Δf_{AI}(k)` in the
fixation-ratio decomposition. -/
def payoffSumFactorF (R S T P : ℝ) (ai : AIStrategy) (N M : ℕ) : ℝ :=
  let extra := match ai with
    | .C => R - T
    | .D => S - P
    | .IR => R - P
  (((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1)) *
    (((P - R) + (N : ℝ) * (S - P) + (M : ℝ) * extra) +
      (R + P - T - S) * ((N : ℝ) / 2))

theorem payoffSumFactorF_C (R S T P : ℝ) (N M : ℕ) :
    payoffSumFactorF R S T P .C N M =
      (((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1)) *
        (((P - R) + (N : ℝ) * (S - P) + (M : ℝ) * (R - T)) +
          (R + P - T - S) * ((N : ℝ) / 2)) := by rfl

theorem payoffSumFactorF_D (R S T P : ℝ) (N M : ℕ) :
    payoffSumFactorF R S T P .D N M =
      (((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1)) *
        (((P - R) + (N : ℝ) * (S - P) + (M : ℝ) * (S - P)) +
          (R + P - T - S) * ((N : ℝ) / 2)) := by rfl

theorem payoffSumFactorF_IR (R S T P : ℝ) (N M : ℕ) :
    payoffSumFactorF R S T P .IR N M =
      (((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1)) *
        (((P - R) + (N : ℝ) * (S - P) + (M : ℝ) * (R - P)) +
          (R + P - T - S) * ((N : ℝ) / 2)) := by rfl

/-- Log-odds risk-dominance function `H_{AI}(N, M) := β * F_{AI}(N, M) - log(1 / G_{AI}(N, M))`.
Cooperation is risk dominant over defection (`ρ_{D, C} / ρ_{C, D} > 1`) iff `H_{AI}(N, M) > 0`. -/
def riskDominanceH (R S T P β : ℝ) (ai : AIStrategy) (N M : ℕ) : ℝ :=
  β * payoffSumFactorF R S T P ai N M - Real.log ((roleModelFactorG ai N M)⁻¹)

theorem riskDominanceH_def (R S T P β : ℝ) (ai : AIStrategy) (N M : ℕ) :
    riskDominanceH R S T P β ai N M =
      β * payoffSumFactorF R S T P ai N M - Real.log ((roleModelFactorG ai N M)⁻¹) := by rfl

/-- Infinite-population payoff difference `Δf_C(x) = Π_C(x) - Π_D(x)` under Samaritan AI
(`AI = C`), where `x` is the human cooperator fraction and `α` is the AI fraction. -/
def payoffDiffSamaritanInf (R S T P α x : ℝ) : ℝ :=
  (R - T) * ((1 - α) * x + α) + (S - P) * (1 - α) * (1 - x)

theorem payoffDiffSamaritanInf_def (R S T P α x : ℝ) :
    payoffDiffSamaritanInf R S T P α x =
      (R - T) * ((1 - α) * x + α) + (S - P) * (1 - α) * (1 - x) := by rfl

/-- Infinite-population payoff difference `Δf_{IR}(x) = Π_C(x) - Π_D(x)` under Discriminatory AI
(`AI = IR`). -/
def payoffDiffDiscriminatoryInf (R S T P α x : ℝ) : ℝ :=
  (R - T) * (1 - α) * x + (S - P) * (1 - α) * (1 - x) + α * (R - P)

theorem payoffDiffDiscriminatoryInf_def (R S T P α x : ℝ) :
    payoffDiffDiscriminatoryInf R S T P α x =
      (R - T) * (1 - α) * x + (S - P) * (1 - α) * (1 - x) + α * (R - P) := by rfl

/-- Auxiliary function `h(x)` in the Samaritan AI replicator equation `dx/dt = (1 - x) * h(x)`. -/
def samaritanH (R S T P α βH βAI x : ℝ) : ℝ :=
  x * (1 - α) * Real.tanh (βH * payoffDiffSamaritanInf R S T P α x / 2) +
    α * fermiProb βAI 0 (payoffDiffSamaritanInf R S T P α x)

theorem samaritanH_def (R S T P α βH βAI x : ℝ) :
    samaritanH R S T P α βH βAI x =
      x * (1 - α) * Real.tanh (βH * payoffDiffSamaritanInf R S T P α x / 2) +
        α * fermiProb βAI 0 (payoffDiffSamaritanInf R S T P α x) := by rfl

/-- Replicator vector field `dx/dt` for the human cooperator fraction `x` under Samaritan AI
(`AI = C`) with human selection intensity `βH` and AI imitation intensity `βAI`. -/
def samaritanReplicatorRHS (R S T P α βH βAI x : ℝ) : ℝ :=
  (1 - x) * (x * (1 - α) * fermiProb βH 0 (payoffDiffSamaritanInf R S T P α x) +
    α * fermiProb βAI 0 (payoffDiffSamaritanInf R S T P α x)) -
    x * (1 - x) * (1 - α) * fermiProb βH (payoffDiffSamaritanInf R S T P α x) 0

theorem samaritanReplicatorRHS_def (R S T P α βH βAI x : ℝ) :
    samaritanReplicatorRHS R S T P α βH βAI x =
      (1 - x) * (x * (1 - α) * fermiProb βH 0 (payoffDiffSamaritanInf R S T P α x) +
        α * fermiProb βAI 0 (payoffDiffSamaritanInf R S T P α x)) -
        x * (1 - x) * (1 - α) * fermiProb βH (payoffDiffSamaritanInf R S T P α x) 0 := by rfl

/-- Critical AI fraction `α_c` below which `h(1) < 0`, guaranteeing an interior equilibrium
`x* ∈ (0, 1)` in the Samaritan AI replicator dynamics (`T > R`, `βH > 0`). -/
def samaritanAlphaCrit (βH βAI gapTR : ℝ) : ℝ :=
  (1 + ((1 + Real.exp (βAI * gapTR)) * Real.tanh (βH / 2 * gapTR))⁻¹)⁻¹

theorem samaritanAlphaCrit_def (βH βAI gapTR : ℝ) :
    samaritanAlphaCrit βH βAI gapTR =
      (1 + ((1 + Real.exp (βAI * gapTR)) * Real.tanh (βH / 2 * gapTR))⁻¹)⁻¹ := by rfl

/-- Replicator vector field `dx/dt` for the human cooperator fraction `x` under Discriminatory AI
(`AI = IR`). -/
def discriminatoryReplicatorRHS (R S T P α βH x : ℝ) : ℝ :=
  (1 - x) * (x * (1 - α) * fermiProb βH 0 (payoffDiffDiscriminatoryInf R S T P α x)) -
    x * (1 - x) * (1 - α) * fermiProb βH (payoffDiffDiscriminatoryInf R S T P α x) 0

theorem discriminatoryReplicatorRHS_def (R S T P α βH x : ℝ) :
    discriminatoryReplicatorRHS R S T P α βH x =
      (1 - x) * (x * (1 - α) * fermiProb βH 0 (payoffDiffDiscriminatoryInf R S T P α x)) -
        x * (1 - x) * (1 - α) * fermiProb βH (payoffDiffDiscriminatoryInf R S T P α x) 0 := by rfl

end Papers.arxiv_2306_17747
