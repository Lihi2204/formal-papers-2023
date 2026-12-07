module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041, https://arxiv.org/abs/2312.07041v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.MixedIntegerMIP
public import Papers.arxiv_2312_07041.ProbabilisticLookahead

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Lookahead Strong Branching Algorithm

This module formalizes Section 6 ("Probabilistic Lookahead within SCIP's Strong Branching",
Algorithm 1) of Mexi, Shamsi, Besançon, and Le Bodic (`arXiv:2312.07041v4`) on top of
`MixedIntegerMIP` and `ProbabilisticLookahead` under standard Lean axioms:

- **Default working-limit parameters**: `scipDefaultLookahead` (`9`),
  `scipDefaultSBLPIterBudget` (`10 ^ 6`), and `plsbDefaultLookaheadFraction` (`0.6 = 3 / 5`).
- **Shifted dual gain & weighted branching score**: `shiftedDualGain`
  (`√((Δ⁻ + ε)(Δ⁺ + ε)) - ε`), coincidence with `shiftedGeomMean` (`MixedIntegerMIP`), AM-GM
  sandwich `√(Δ⁻ Δ⁺) ≤ shiftedDualGain ε Δ⁻ Δ⁺ ≤ (Δ⁻ + Δ⁺) / 2`, strict positive separation
  when one child gain vanishes (`shiftedDualGain_pos_of_zero_pos`,
  `shiftedDualGain_strictMono_zero_left`), and `branchScore` tie-breaking/dominance laws.
- **Algorithm 1**: `BranchingCandidate`,
  `BranchingCandidate.ofMIP`, `updatePseudocost`, `BranchingStopReason`,
  `StrongBranchingOutcome`, `strongBranchingInit`, `strongBranchingStep`, and
  `runProbLookaheadSB`, together with exact loop invariants (iteration bound, nonnegative gains,
  incumbent `argmax` optimality, continuation, and early stopping strictly before `maxLookahead`).

## Main declarations

- `scipDefaultLookahead`, `scipDefaultSBLPIterBudget`, `plsbDefaultLookaheadFraction`
- `shiftedDualGain`, `shiftedDualGain_eq_shiftedGeomMean`, `sqrt_mul_le_shiftedDualGain`,
  `shiftedDualGain_le_arithMean`, `shiftedDualGain_pos_of_zero_pos`,
  `shiftedDualGain_strictMono_zero_left`, `branchScore`, `updatePseudocost`
- `BranchingCandidate`, `BranchingCandidate.ofMIP`, `BranchingStopReason`,
  `StrongBranchingOutcome`, `strongBranchingInit`, `strongBranchingStep`, `runProbLookaheadSB`
- `strongBranchingStep_of_isSome`, `strongBranchingStep_of_none`,
  `strongBranchingStep_continues`, `runProbLookaheadSB_iters_le`,
  `runProbLookaheadSB_gains_nonneg`, `runProbLookaheadSB_bestScore_eq_max`,
  `strongBranchingStep_probLookahead_early_stop`

## Source correspondence

Corresponds to `arXiv:2312.07041v4` (`dynamiclookahead.tex`):
- Section 2: `scipDefaultLookahead` (`L = 9`),
  `scipDefaultSBLPIterBudget` (`K = 10^6`).
- Section 6 (Algorithm 1, weighted scoring, shifted geometric mean `g_j`, `φ = 0.6`):
  `shiftedDualGain`, `branchScore`, `updatePseudocost`, `BranchingCandidate`,
  `StrongBranchingOutcome`, `strongBranchingStep`, `runProbLookaheadSB`,
  `plsbDefaultLookaheadFraction`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set

/-! ### Default Parameters, Shifted Dual Gain, Weighted Score, and Pseudocost Update -/

section ScoringAndGains

/-- Default SCIP lookahead limit parameter `L = 9`. -/
def scipDefaultLookahead : ℝ := 9

/-- Definitional unfolding of `scipDefaultLookahead`. -/
theorem scipDefaultLookahead_def : scipDefaultLookahead = 9 := by rfl

/-- Default SCIP strong-branching simplex iteration budget `K = 10^6`. -/
def scipDefaultSBLPIterBudget : ℕ := 1000000

/-- Definitional unfolding of `scipDefaultSBLPIterBudget`. -/
theorem scipDefaultSBLPIterBudget_def : scipDefaultSBLPIterBudget = 1000000 := by rfl

/-- Default Probabilistic Lookahead early-check fraction `φ = 0.6 = 3 / 5`. -/
def plsbDefaultLookaheadFraction : ℝ := 3 / 5

/-- Definitional unfolding of `plsbDefaultLookaheadFraction`. -/
theorem plsbDefaultLookaheadFraction_def : plsbDefaultLookaheadFraction = 3 / 5 := by rfl

/-- The default early-check fraction `φ = 3 / 5` lies strictly in `(0, 1)`. -/
theorem plsbDefaultLookaheadFraction_mem_Ioo :
    0 < plsbDefaultLookaheadFraction ∧ plsbDefaultLookaheadFraction < 1 := by
  rw [plsbDefaultLookaheadFraction_def]; constructor <;> norm_num

/-- Perturbed geometric mean dual gain `√((Δ⁻ + ε) * (Δ⁺ + ε)) - ε` used to compare strong
branching candidates when one of the down- or upgain vanishes or is close to zero. -/
def shiftedDualGain (ε ΔMinus ΔPlus : ℝ) : ℝ :=
  Real.sqrt ((ΔMinus + ε) * (ΔPlus + ε)) - ε

/-- Definitional unfolding of `shiftedDualGain`. -/
theorem shiftedDualGain_def (ε ΔMinus ΔPlus : ℝ) :
    shiftedDualGain ε ΔMinus ΔPlus = Real.sqrt ((ΔMinus + ε) * (ΔPlus + ε)) - ε := by rfl

/-- Evaluation lemma for `shiftedDualGain`. -/
@[simp, grind =] theorem shiftedDualGain_apply (ε ΔMinus ΔPlus : ℝ) :
    shiftedDualGain ε ΔMinus ΔPlus = Real.sqrt ((ΔMinus + ε) * (ΔPlus + ε)) - ε := by rfl

/-- With shift `ε = 0`, `shiftedDualGain` reduces to `Real.sqrt (ΔMinus * ΔPlus)`. -/
theorem shiftedDualGain_zero (ΔMinus ΔPlus : ℝ) :
    shiftedDualGain 0 ΔMinus ΔPlus = Real.sqrt (ΔMinus * ΔPlus) := by simp

/-- Symmetry of `shiftedDualGain` in `ΔMinus` and `ΔPlus`. -/
theorem shiftedDualGain_symm (ε ΔMinus ΔPlus : ℝ) :
    shiftedDualGain ε ΔMinus ΔPlus = shiftedDualGain ε ΔPlus ΔMinus := by
  rw [shiftedDualGain_def, shiftedDualGain_def, mul_comm]

/-- For equal gains with `0 ≤ a + ε`, `shiftedDualGain ε a a = a`. -/
theorem shiftedDualGain_self {ε a : ℝ} (ha : 0 ≤ a + ε) : shiftedDualGain ε a a = a := by
  rw [shiftedDualGain_def, Real.sqrt_mul_self ha]; ring

/-- Nonnegativity of `shiftedDualGain ε a b` when `0 ≤ ε`, `0 ≤ a`, and `0 ≤ b`. -/
theorem shiftedDualGain_nonneg {ε a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ shiftedDualGain ε a b := by
  have hprod : ε ^ 2 ≤ (a + ε) * (b + ε) := by nlinarith
  have hsqrt : ε ≤ Real.sqrt ((a + ε) * (b + ε)) :=
    (Real.sqrt_sq hε).symm.trans_le (Real.sqrt_le_sqrt hprod)
  rw [shiftedDualGain_def]; linarith

/-- Monotonicity of `shiftedDualGain ε a b` in both dual gain arguments when shifted terms are
nonnegative. -/
theorem shiftedDualGain_mono {ε a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁ + ε) (hb₁ : 0 ≤ b₁ + ε)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    shiftedDualGain ε a₁ b₁ ≤ shiftedDualGain ε a₂ b₂ := by
  rw [shiftedDualGain_def, shiftedDualGain_def]
  have hmul : (a₁ + ε) * (b₁ + ε) ≤ (a₂ + ε) * (b₂ + ε) :=
    mul_le_mul (by linarith) (by linarith) hb₁ (by linarith)
  exact sub_le_sub_right (Real.sqrt_le_sqrt hmul) ε

/-- Bridge to `shiftedGeomMean`: on nonnegative shifted pairs, `shiftedDualGain ε a b` coincides
with `shiftedGeomMean ε ![a, b]`. -/
theorem shiftedDualGain_eq_shiftedGeomMean {ε a b : ℝ} (_ha : 0 ≤ a + ε) (_hb : 0 ≤ b + ε) :
    shiftedDualGain ε a b = shiftedGeomMean ε ![a, b] := by
  rw [shiftedDualGain_def, shiftedGeomMean_apply, Fin.prod_univ_two, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_eq_rpow]; norm_num

/-- For `0 ≤ ε`, `0 ≤ a`, and `0 ≤ b`, the unshifted geometric mean `√(a * b)` never exceeds
`shiftedDualGain ε a b`. -/
theorem sqrt_mul_le_shiftedDualGain {ε a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ shiftedDualGain ε a b := by
  have hsq_amgm : 2 * Real.sqrt (a * b) ≤ a + b := by
    have h0 : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul ha b).symm
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod : (Real.sqrt (a * b) + ε) ^ 2 ≤ (a + ε) * (b + ε) := by
    have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
    have hle : 2 * ε * Real.sqrt (a * b) ≤ ε * (a + b) := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ Real.sqrt (a * b) + ε := add_nonneg (Real.sqrt_nonneg _) hε
  have hsqrt : Real.sqrt (a * b) + ε ≤ Real.sqrt ((a + ε) * (b + ε)) :=
    (Real.sqrt_sq hnonneg).symm.trans_le (Real.sqrt_le_sqrt hprod)
  rw [shiftedDualGain_def]; linarith

/-- AM-GM upper bound: for `0 ≤ a + ε` and `0 ≤ b + ε`, `shiftedDualGain ε a b ≤ (a + b) / 2`. -/
theorem shiftedDualGain_le_arithMean {ε a b : ℝ} (ha : 0 ≤ a + ε) (hb : 0 ≤ b + ε) :
    shiftedDualGain ε a b ≤ (a + b) / 2 := by
  rw [shiftedDualGain_eq_shiftedGeomMean ha hb]
  have h := shiftedGeomMean_le_arithMean (κ := Fin 2) ε (x := ![a, b]) fun k ↦ by
    fin_cases k <;> assumption
  simpa [Fin.sum_univ_two] using h

/-- Strict positivity of `shiftedDualGain ε 0 b` whenever `0 < ε` and `0 < b`, contrasting with
`shiftedDualGain 0 0 b = 0`. -/
theorem shiftedDualGain_pos_of_zero_pos {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    0 < shiftedDualGain ε 0 b := by
  have hprod : ε ^ 2 < (0 + ε) * (b + ε) := by nlinarith
  have hsqrt : ε < Real.sqrt ((0 + ε) * (b + ε)) :=
    (Real.sqrt_sq hε.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg ε) hprod)
  rw [shiftedDualGain_def]; linarith

/-- Whenever `0 < ε` and `0 ≤ b₁ < b₂`, `shiftedDualGain ε 0` strictly separates `b₁` from `b₂`
even though the down-gain vanishes. -/
theorem shiftedDualGain_strictMono_zero_left {ε b₁ b₂ : ℝ} (hε : 0 < ε) (hb₁ : 0 ≤ b₁)
    (hlt : b₁ < b₂) : shiftedDualGain ε 0 b₁ < shiftedDualGain ε 0 b₂ := by
  have hprod : (0 + ε) * (b₁ + ε) < (0 + ε) * (b₂ + ε) := by nlinarith
  have hsqrt : Real.sqrt ((0 + ε) * (b₁ + ε)) < Real.sqrt ((0 + ε) * (b₂ + ε)) :=
    Real.sqrt_lt_sqrt (by nlinarith) hprod
  rw [shiftedDualGain_def, shiftedDualGain_def]; linarith

/-- Weighted candidate branching score `wGain * gain + auxScore`, combining the dual gain score
with auxiliary solver tie-breakers. -/
def branchScore (wGain gain auxScore : ℝ) : ℝ := wGain * gain + auxScore

/-- Definitional unfolding of `branchScore`. -/
theorem branchScore_def (wGain gain auxScore : ℝ) :
    branchScore wGain gain auxScore = wGain * gain + auxScore := by rfl

/-- Evaluation lemma for `branchScore`. -/
@[simp, grind =] theorem branchScore_apply (wGain gain auxScore : ℝ) :
    branchScore wGain gain auxScore = wGain * gain + auxScore := by rfl

/-- With fixed auxiliary score and `0 < wGain`, `branchScore` is strictly monotone in `gain`. -/
theorem branchScore_strictMono_gain {wGain : ℝ} (hw : 0 < wGain) {g₁ g₂ : ℝ} (hg : g₁ < g₂)
    (aux : ℝ) : branchScore wGain g₁ aux < branchScore wGain g₂ aux := by
  rw [branchScore_apply, branchScore_apply]; nlinarith

/-- When two candidates have identical dual gain `g`, `branchScore` breaks ties by `auxScore`. -/
theorem branchScore_tieBreak_iff (wGain g aux₁ aux₂ : ℝ) :
    branchScore wGain g aux₁ < branchScore wGain g aux₂ ↔ aux₁ < aux₂ := by
  rw [branchScore_apply, branchScore_apply]; exact add_lt_add_iff_left (wGain * g)

/-- When the gain contribution `wGain * (g₂ - g₁)` exceeds `|aux₁ - aux₂|`, `branchScore` ranks
`g₂` strictly above `g₁`. -/
theorem branchScore_lt_of_gain_gap {wGain g₁ g₂ aux₁ aux₂ : ℝ}
    (hgap : |aux₁ - aux₂| < wGain * (g₂ - g₁)) :
    branchScore wGain g₁ aux₁ < branchScore wGain g₂ aux₂ := by
  rw [branchScore_apply, branchScore_apply]; have hle : aux₁ - aux₂ ≤ |aux₁ - aux₂| := le_abs_self _
  linarith

/-- Running-average pseudocost update upon observing `(ΔMinus, ΔPlus)` after `count` prior
samples on a variable. -/
def updatePseudocost (ψ : ℝ × ℝ) (count : ℕ) (ΔMinus ΔPlus : ℝ) : ℝ × ℝ :=
  (((count : ℝ) * ψ.1 + ΔMinus) / ((count + 1 : ℕ) : ℝ),
   ((count : ℝ) * ψ.2 + ΔPlus) / ((count + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `updatePseudocost`. -/
theorem updatePseudocost_def (ψ : ℝ × ℝ) (count : ℕ) (ΔMinus ΔPlus : ℝ) :
    updatePseudocost ψ count ΔMinus ΔPlus =
      (((count : ℝ) * ψ.1 + ΔMinus) / ((count + 1 : ℕ) : ℝ),
       ((count : ℝ) * ψ.2 + ΔPlus) / ((count + 1 : ℕ) : ℝ)) := by rfl

/-- Updating nonnegative pseudocosts with nonnegative gains preserves nonnegativity. -/
theorem updatePseudocost_nonneg {ψ : ℝ × ℝ} (hψ1 : 0 ≤ ψ.1) (hψ2 : 0 ≤ ψ.2) (count : ℕ)
    {ΔMinus ΔPlus : ℝ} (hm : 0 ≤ ΔMinus) (hp : 0 ≤ ΔPlus) :
    0 ≤ (updatePseudocost ψ count ΔMinus ΔPlus).1 ∧
      0 ≤ (updatePseudocost ψ count ΔMinus ΔPlus).2 := by
  rw [updatePseudocost_def]
  exact ⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hψ1) hm) (Nat.cast_nonneg _),
    div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hψ2) hp) (Nat.cast_nonneg _)⟩

end ScoringAndGains

/-! ### Probabilistic Lookahead Strong Branching (Algorithm 1) -/

section Algorithm1

/-- Stopping reason for strong branching within a branch-and-bound node. -/
inductive BranchingStopReason
  /-- Best incumbent score did not improve for `L^max` consecutive candidates. -/
  | maxLookahead
  /-- Total strong branching simplex iterations exceeded `γ^max`. -/
  | lpIterLimit
  /-- Probabilistic Lookahead predicted no expected tree-size reduction. -/
  | probLookahead
  deriving DecidableEq

/-- Strong branching candidate evaluation record for variable `var`, recording observed dual gains,
LP simplex iterations spent, and auxiliary tie-breaking score. -/
@[ext]
structure BranchingCandidate (V : Type*) where
  /-- Variable index evaluated by strong branching. -/
  var : V
  /-- Observed downward LP dual gain `Δ⁻`. -/
  downGain : ℝ
  /-- Observed upward LP dual gain `Δ⁺`. -/
  upGain : ℝ
  /-- Number of simplex LP iterations spent evaluating both child LPs. -/
  lpIters : ℕ
  /-- Auxiliary tie-breaking score contribution. -/
  auxScore : ℝ

/-- Constructs a `BranchingCandidate` directly from a node LP relaxation solution `xHat` and child
LP solutions `xLeft` and `xRight` using `MixedIntegerMIP.downGain` and `upGain`. -/
def BranchingCandidate.ofMIP {n : Type*} [Fintype n] (j : n) (c xHat xLeft xRight : n → ℝ)
    (lpIters : ℕ) (auxScore : ℝ) : BranchingCandidate n where
  var := j
  downGain := Papers.arxiv_2312_07041.downGain c xHat xLeft
  upGain := Papers.arxiv_2312_07041.upGain c xHat xRight
  lpIters := lpIters
  auxScore := auxScore

@[simp, grind =] theorem BranchingCandidate.ofMIP_var {n : Type*} [Fintype n] (j : n)
    (c xHat xLeft xRight : n → ℝ) (lpIters : ℕ) (auxScore : ℝ) :
    (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).var = j := by rfl

@[simp, grind =] theorem BranchingCandidate.ofMIP_downGain {n : Type*} [Fintype n] (j : n)
    (c xHat xLeft xRight : n → ℝ) (lpIters : ℕ) (auxScore : ℝ) :
    (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).downGain =
      Papers.arxiv_2312_07041.downGain c xHat xLeft := by rfl

@[simp, grind =] theorem BranchingCandidate.ofMIP_upGain {n : Type*} [Fintype n] (j : n)
    (c xHat xLeft xRight : n → ℝ) (lpIters : ℕ) (auxScore : ℝ) :
    (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).upGain =
      Papers.arxiv_2312_07041.upGain c xHat xRight := by rfl

@[simp, grind =] theorem BranchingCandidate.ofMIP_lpIters {n : Type*} [Fintype n] (j : n)
    (c xHat xLeft xRight : n → ℝ) (lpIters : ℕ) (auxScore : ℝ) :
    (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).lpIters = lpIters := by rfl

@[simp, grind =] theorem BranchingCandidate.ofMIP_auxScore {n : Type*} [Fintype n] (j : n)
    (c xHat xLeft xRight : n → ℝ) (lpIters : ℕ) (auxScore : ℝ) :
    (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).auxScore = auxScore := by rfl

/-- For LP-optimal `xHat` and feasible child LP solutions `xLeft` and `xRight`, the MIP-derived
candidate has nonnegative down- and upgains. -/
theorem BranchingCandidate.ofMIP_gains_nonneg {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c xHat xLeft xRight : n → ℝ} {j : n} (hxHat : IsLPOptimal A b c xHat)
    (hxL : xLeft ∈ leftBranchSet (A.halfspacePolyhedron b) xHat j)
    (hxR : xRight ∈ rightBranchSet (A.halfspacePolyhedron b) xHat j)
    (lpIters : ℕ) (auxScore : ℝ) :
    0 ≤ (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).downGain ∧
      0 ≤ (BranchingCandidate.ofMIP j c xHat xLeft xRight lpIters auxScore).upGain := by
  rw [BranchingCandidate.ofMIP_downGain, BranchingCandidate.ofMIP_upGain]
  exact ⟨downGain_nonneg hxHat hxL, upGain_nonneg hxHat hxR⟩

/-- Iterative accumulator and output of Probabilistic Lookahead Strong Branching. -/
@[ext]
structure StrongBranchingOutcome (V : Type*) where
  /-- Number of strong branching candidate evaluations performed. -/
  iters : ℕ
  /-- Cumulative strong branching LP simplex iterations executed. -/
  lpItersTotal : ℕ
  /-- Consecutive evaluations since the last strict incumbent score improvement. -/
  noImprove : ℕ
  /-- Best unreliable candidate found so far (`none` before the first iteration). -/
  bestVar : Option V
  /-- Best branching score `s_k` found so far. -/
  bestScore : ℝ
  /-- Shifted geometric mean dual gain associated with `bestVar`. -/
  bestGain : ℝ
  /-- Observed shifted geometric mean dual gains across evaluated candidates. -/
  gains : List ℝ
  /-- Number of strictly positive observed dual gains `0 < g_j`. -/
  nonzeroCount : ℕ
  /-- Updated per-variable `(down, up)` pseudocosts. -/
  pseudocosts : V → ℝ × ℝ
  /-- Number of pseudocost updates per variable. -/
  varCounts : V → ℕ
  /-- Early termination reason if a `break` condition fired. -/
  stopReason : Option BranchingStopReason

/-- Initial accumulator prior to inspecting any unreliable candidates, starting from prior
cumulative strong-branching LP simplex count `γSBInit` (`0` at the root or for a standalone call)
and prior pseudocost tables. -/
def strongBranchingInit {V : Type*} (γSBInit : ℕ) (initPseudo : V → ℝ × ℝ)
    (initCounts : V → ℕ) : StrongBranchingOutcome V where
  iters := 0
  lpItersTotal := γSBInit
  noImprove := 0
  bestVar := none
  bestScore := 0
  bestGain := 0
  gains := []
  nonzeroCount := 0
  pseudocosts := initPseudo
  varCounts := initCounts
  stopReason := none

@[simp, grind =] theorem strongBranchingInit_iters {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).iters = 0 := by rfl
@[simp, grind =] theorem strongBranchingInit_lpItersTotal {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).lpItersTotal = γSBInit := by rfl
@[simp, grind =] theorem strongBranchingInit_noImprove {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).noImprove = 0 := by rfl
@[simp, grind =] theorem strongBranchingInit_bestVar {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).bestVar = none := by rfl
@[simp, grind =] theorem strongBranchingInit_bestScore {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).bestScore = 0 := by rfl
@[simp, grind =] theorem strongBranchingInit_bestGain {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).bestGain = 0 := by rfl
@[simp, grind =] theorem strongBranchingInit_gains {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).gains = [] := by rfl
@[simp, grind =] theorem strongBranchingInit_nonzeroCount {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).nonzeroCount = 0 := by rfl
@[simp, grind =] theorem strongBranchingInit_pseudocosts {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).pseudocosts = initPseudo := by rfl
@[simp, grind =] theorem strongBranchingInit_varCounts {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).varCounts = initCounts := by rfl
@[simp, grind =] theorem strongBranchingInit_stopReason {V : Type*} (γSBInit : ℕ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (strongBranchingInit γSBInit initPseudo initCounts).stopReason = none := by rfl

/-- Single iteration of Probabilistic Lookahead Strong Branching,
returning the accumulator unchanged once `stopReason.isSome`. -/
def strongBranchingStep {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ) (φ : ℝ)
    (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (acc : StrongBranchingOutcome V) (cand : BranchingCandidate V) :
    StrongBranchingOutcome V := by
  classical
  exact
    if acc.stopReason.isSome then acc
    else
      let g := shiftedDualGain ε cand.downGain cand.upGain
      let s := branchScore wGain g cand.auxScore
      let improved := acc.bestVar.isNone ∨ acc.bestScore < s
      let bestVar' := if improved then some cand.var else acc.bestVar
      let bestScore' := if improved then s else acc.bestScore
      let bestGain' := if improved then g else acc.bestGain
      let noImprove' := if improved then 0 else acc.noImprove + 1
      let iters' := acc.iters + 1
      let lpIters' := acc.lpItersTotal + cand.lpIters
      let gains' := acc.gains ++ [g]
      let nz' := if 0 < g then acc.nonzeroCount + 1 else acc.nonzeroCount
      let pseudo' : V → ℝ × ℝ := fun v ↦
        if v = cand.var then
          updatePseudocost (acc.pseudocosts v) (acc.varCounts v) cand.downGain cand.upGain
        else acc.pseudocosts v
      let counts' : V → ℕ := fun v ↦ if v = cand.var then acc.varCounts v + 1 else acc.varCounts v
      let stop' : Option BranchingStopReason :=
        if Lmax ≤ (noImprove' : ℝ) then some .maxLookahead
        else if γMax < lpIters' then some .lpIterLimit
        else if φ * Lmax ≤ (noImprove' : ℝ) ∧ minNonzero ≤ nz' ∧ 0 < bestGain' ∧
            ProbLookaheadStops (fitLaw gains') G (svbDepthNat G bestGain') iters' then
          some .probLookahead
        else none
      { iters := iters'
        lpItersTotal := lpIters'
        noImprove := noImprove'
        bestVar := bestVar'
        bestScore := bestScore'
        bestGain := bestGain'
        gains := gains'
        nonzeroCount := nz'
        pseudocosts := pseudo'
        varCounts := counts'
        stopReason := stop' }

/-- Full execution of Probabilistic Lookahead Strong Branching over at most `C` fractional
unreliable candidates with working limits `Lmax = maxLookahead L cUninit cAll` and
`γMax = maxSBLPIters γNode K` (`γNode + K`), initializing strong-branching LP iterations at
`0`. -/
def runProbLookaheadSB {V : Type*} [DecidableEq V] (cands : List (BranchingCandidate V))
    (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    StrongBranchingOutcome V :=
  (cands.take C).foldl
    (strongBranchingStep (maxLookahead L cUninit cAll) (maxSBLPIters γNode K) φ minNonzero ε
      wGain G fitLaw)
    (strongBranchingInit 0 initPseudo initCounts)

/-- Definitional unfolding of `runProbLookaheadSB`. -/
theorem runProbLookaheadSB_def {V : Type*} [DecidableEq V] (cands : List (BranchingCandidate V))
    (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
        initPseudo initCounts =
      (cands.take C).foldl
        (strongBranchingStep (maxLookahead L cUninit cAll) (maxSBLPIters γNode K) φ minNonzero ε
          wGain G fitLaw)
        (strongBranchingInit 0 initPseudo initCounts) := by rfl

/-- Once `stopReason` is `some _`, `strongBranchingStep` leaves the accumulator unchanged. -/
theorem strongBranchingStep_of_isSome {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason.isSome) (cand : BranchingCandidate V) :
    strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand = acc := by
  classical
  cases cand
  simp [strongBranchingStep, h]

/-- When `acc.stopReason = none`, `strongBranchingStep` increments `iters` by `1`. -/
@[simp, grind =]
theorem strongBranchingStep_iters_of_none {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).iters =
      acc.iters + 1 := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  cases cand
  simp [strongBranchingStep, hnot]

/-- When `acc.stopReason = none`, `strongBranchingStep` adds `cand.lpIters` to `lpItersTotal`. -/
@[simp, grind =]
theorem strongBranchingStep_lpItersTotal_of_none {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).lpItersTotal =
      acc.lpItersTotal + cand.lpIters := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  cases cand
  simp [strongBranchingStep, hnot]

/-- When `acc.stopReason = none`, `strongBranchingStep` appends
`shiftedDualGain ε cand.downGain cand.upGain` to `gains`. -/
@[simp, grind =]
theorem strongBranchingStep_gains_of_none {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).gains =
      acc.gains ++ [shiftedDualGain ε cand.downGain cand.upGain] := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  cases cand
  simp only [strongBranchingStep, hnot, Bool.false_eq_true, ↓reduceIte]

/-- When `acc.stopReason = none`, `strongBranchingStep` increments `nonzeroCount` iff the new
shifted dual gain is strictly positive. -/
theorem strongBranchingStep_nonzeroCount_of_none {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).nonzeroCount =
      if 0 < shiftedDualGain ε cand.downGain cand.upGain
      then acc.nonzeroCount + 1 else acc.nonzeroCount := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  cases cand
  simp only [strongBranchingStep, hnot, Bool.false_eq_true, ↓reduceIte]

/-- When `acc.stopReason = none` and the candidate strictly improves the incumbent (or is the first
candidate), `strongBranchingStep` updates `bestVar`, `bestScore`, `bestGain`, and resets
`noImprove` to `0`. -/
theorem strongBranchingStep_of_improved {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V)
    (himp : acc.bestVar.isNone ∨
      acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore) :
    let out := strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand
    out.bestVar = some cand.var ∧
      out.bestScore = branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore ∧
      out.bestGain = shiftedDualGain ε cand.downGain cand.upGain ∧
      out.noImprove = 0 := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  simp only [strongBranchingStep, hnot, Bool.false_eq_true, ↓reduceIte, himp, and_self]

/-- When `acc.stopReason = none` and the candidate does not improve the incumbent,
`strongBranchingStep` preserves `bestVar`, `bestScore`, `bestGain`, and increments `noImprove`. -/
theorem strongBranchingStep_of_not_improved {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    {acc : StrongBranchingOutcome V} (h : acc.stopReason = none) (cand : BranchingCandidate V)
    (hno : ¬ (acc.bestVar.isNone ∨
      acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore)) :
    let out := strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand
    out.bestVar = acc.bestVar ∧ out.bestScore = acc.bestScore ∧ out.bestGain = acc.bestGain ∧
      out.noImprove = acc.noImprove + 1 := by
  classical
  have hnot : ¬ acc.stopReason.isSome := by simp [h]
  have hno_eq := eq_false hno
  simp only [strongBranchingStep, hnot, Bool.false_eq_true, ↓reduceIte, hno_eq, and_self]

private lemma strongBranchingStep_iters_le_add_one {V : Type*} [DecidableEq V] (Lmax : ℝ)
    (γMax : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (acc : StrongBranchingOutcome V) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).iters ≤
      acc.iters + 1 := by
  classical
  unfold strongBranchingStep
  split_ifs <;> simp

private lemma foldl_strongBranchingStep_iters_le {V : Type*} [DecidableEq V] (Lmax : ℝ)
    (γMax : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (cs : List (BranchingCandidate V)) (acc : StrongBranchingOutcome V) :
    (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).iters ≤
      acc.iters + cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c)
    have h2 := strongBranchingStep_iters_le_add_one Lmax γMax φ minNonzero ε wGain G fitLaw acc c
    omega

/-- `runProbLookaheadSB` evaluates at most `min cands.length C` candidates. -/
theorem runProbLookaheadSB_iters_le {V : Type*} [DecidableEq V]
    (cands : List (BranchingCandidate V)) (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
      initPseudo initCounts).iters ≤ min cands.length C := by
  rw [runProbLookaheadSB_def]
  have h := foldl_strongBranchingStep_iters_le (maxLookahead L cUninit cAll)
    (maxSBLPIters γNode K) φ minNonzero ε wGain G fitLaw (cands.take C)
    (strongBranchingInit 0 initPseudo initCounts)
  simpa [strongBranchingInit_iters, List.length_take, min_comm] using h

private lemma foldl_strongBranchingStep_gains_nonneg {V : Type*} [DecidableEq V] (Lmax : ℝ)
    (γMax : ℕ) (φ : ℝ) (minNonzero : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (cs : List (BranchingCandidate V))
    (hcs : ∀ c ∈ cs, 0 ≤ c.downGain ∧ 0 ≤ c.upGain) (acc : StrongBranchingOutcome V)
    (hacc : ∀ g ∈ acc.gains, 0 ≤ g) :
    ∀ g ∈ (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).gains,
      0 ≤ g := by
  induction cs generalizing acc with
  | nil => simpa using hacc
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine ih (fun x hx ↦ hcs x (by simp [hx])) _ fun g hg ↦ ?_
    classical
    unfold strongBranchingStep at hg
    split_ifs at hg with hstop
    · exact hacc g hg
    · simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hacc g hg
      · obtain ⟨hd, hu⟩ := hcs c (by simp); exact shiftedDualGain_nonneg hε hd hu

/-- When `0 ≤ ε` and every candidate has nonnegative dual gains, every recorded gain in
`(runProbLookaheadSB ...).gains` is nonnegative. -/
theorem runProbLookaheadSB_gains_nonneg {V : Type*} [DecidableEq V]
    (cands : List (BranchingCandidate V)) (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ)
    (φ : ℝ) (minNonzero : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ)
    (hcands : ∀ c ∈ cands, 0 ≤ c.downGain ∧ 0 ≤ c.upGain) :
    ∀ g ∈ (runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
      initPseudo initCounts).gains, 0 ≤ g := by
  rw [runProbLookaheadSB_def]
  refine foldl_strongBranchingStep_gains_nonneg _ _ _ _ hε _ _ _ (cands.take C)
    (fun c hc ↦ hcands c (List.mem_of_mem_take hc)) _ (by simp [strongBranchingInit_gains])

private lemma foldl_strongBranchingStep_argmax {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (cs : List (BranchingCandidate V)) (acc : StrongBranchingOutcome V)
    (hacc_some : acc.bestVar.isSome →
      ∃ c : BranchingCandidate V,
        branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore = acc.bestScore ∧
          acc.bestVar = some c.var)
    (hacc_none : acc.stopReason = none)
    (hres_none :
      (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).stopReason =
        none) :
    (∀ c ∈ cs, branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore ≤
        (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).bestScore) ∧
      (acc.bestVar.isSome → acc.bestScore ≤
        (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).bestScore) ∧
      ((cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).bestVar.isSome →
        ∃ c : BranchingCandidate V,
          branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore =
            (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).bestScore ∧
            (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).bestVar =
              some c.var) := by
  induction cs generalizing acc with
  | nil => exact ⟨fun _ hc ↦ by simp at hc, fun _ ↦ le_rfl, hacc_some⟩
  | cons c cs ih =>
    let acc1 := strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c
    have hacc1_none : acc1.stopReason = none := by
      by_contra h1
      have h1some : acc1.stopReason.isSome := Option.isSome_iff_ne_none.mpr h1
      have hf : ∀ (xs : List (BranchingCandidate V)) (a : StrongBranchingOutcome V),
          a.stopReason.isSome →
          (xs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw)
            a).stopReason.isSome := by
        intro xs a ha
        induction xs generalizing a with
        | nil => exact ha
        | cons x xs ihx =>
          simp only [List.foldl_cons]
          rw [strongBranchingStep_of_isSome _ _ _ _ _ _ _ _ ha]
          exact ihx a ha
      have hbad := hf cs acc1 h1some
      have hfold :
          (c :: cs).foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc =
            cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc1 := rfl
      rw [hfold] at hres_none
      simp [hres_none] at hbad
    have hstep :
        (acc1.bestVar.isSome →
          ∃ c' : BranchingCandidate V,
            branchScore wGain (shiftedDualGain ε c'.downGain c'.upGain) c'.auxScore =
              acc1.bestScore ∧ acc1.bestVar = some c'.var) ∧
        branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore ≤ acc1.bestScore ∧
        (acc.bestVar.isSome → acc.bestScore ≤ acc1.bestScore) ∧
        acc1.bestVar.isSome := by
      by_cases himp : acc.bestVar.isNone ∨
          acc.bestScore < branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore
      · obtain ⟨hv, hs, _, _⟩ := strongBranchingStep_of_improved Lmax γMax φ minNonzero ε wGain G
          fitLaw hacc_none c himp
        refine ⟨fun _ ↦ ⟨c, hs.symm, hv⟩, hs.ge, fun hsome ↦ ?_, ?_⟩
        · rcases himp with hn | hlt
          · rw [Option.isNone_iff_eq_none.mp hn] at hsome; simp at hsome
          · exact hlt.le.trans hs.ge
        · change (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c).bestVar.isSome
          simp [hv]
      · obtain ⟨hv, hs, _, _⟩ := strongBranchingStep_of_not_improved Lmax γMax φ minNonzero ε
          wGain G fitLaw hacc_none c himp
        refine ⟨fun h1 ↦ ?_, ?_, fun _ ↦ hs.ge, ?_⟩
        · dsimp only [acc1] at h1 ⊢; rw [hv] at h1 ⊢; rw [hs]; exact hacc_some h1
        · push Not at himp; rw [hs]; exact himp.2
        · push Not at himp; rw [hv]; cases hbv : acc.bestVar <;> simp [hbv] at himp ⊢
    obtain ⟨hacc1_some, hc_le_acc1, hacc_le_acc1, hacc1_isSome⟩ := hstep
    have hih := ih acc1 hacc1_some hacc1_none hres_none
    refine ⟨?_, ?_, hih.2.2⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc_le_acc1.trans (hih.2.1 hacc1_isSome)
      · exact hih.1 x hx
    · intro hs
      exact (hacc_le_acc1 hs).trans (hih.2.1 hacc1_isSome)

/-- Whenever `runProbLookaheadSB` completes its candidate list without early termination,
`bestScore` attains the global maximum score across `cands.take C`. -/
theorem runProbLookaheadSB_bestScore_eq_max {V : Type*} [DecidableEq V]
    (cands : List (BranchingCandidate V)) (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ)
    (hnone : (runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
      initPseudo initCounts).stopReason = none) :
    ∀ c ∈ cands.take C,
      branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore ≤
        (runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
          initPseudo initCounts).bestScore := by
  rw [runProbLookaheadSB_def] at hnone ⊢
  have h := foldl_strongBranchingStep_argmax (maxLookahead L cUninit cAll) (maxSBLPIters γNode K)
    φ minNonzero ε wGain G fitLaw (cands.take C)
    (strongBranchingInit 0 initPseudo initCounts)
    (by simp [strongBranchingInit_bestVar]) (by simp [strongBranchingInit_stopReason]) hnone
  exact h.1

/-- Early-stopping lemma for Probabilistic Lookahead within Algorithm 1: whenever the
non-improving iteration count reaches `[φ * L^max, L^max)` with `lpIters ≤ γMax`, enough
nonzero samples, positive `bestGain`, and `ProbLookaheadStops`, the step breaks with
`some .probLookahead` strictly before reaching static `L^max`. -/
theorem strongBranchingStep_probLookahead_early_stop {V : Type*} [DecidableEq V] {Lmax : ℝ}
    {γMax : ℕ} {φ : ℝ} (minNonzero : ℕ) (ε wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (acc : StrongBranchingOutcome V)
    (cand : BranchingCandidate V) (hnot : acc.stopReason = none)
    (hnoimp_not : ¬ (acc.bestVar.isNone ∨
      acc.bestScore <
        branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain) cand.auxScore))
    (hlp : acc.lpItersTotal + cand.lpIters ≤ γMax)
    (hphi_le : φ * Lmax ≤ ((acc.noImprove + 1 : ℕ) : ℝ))
    (hlt_Lmax : ((acc.noImprove + 1 : ℕ) : ℝ) < Lmax)
    (hnz : minNonzero ≤ (if 0 < shiftedDualGain ε cand.downGain cand.upGain
      then acc.nonzeroCount + 1 else acc.nonzeroCount))
    (hbg : 0 < acc.bestGain)
    (hstop : ProbLookaheadStops
      (fitLaw (acc.gains ++ [shiftedDualGain ε cand.downGain cand.upGain]))
      G (svbDepthNat G acc.bestGain) (acc.iters + 1)) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).stopReason =
        some .probLookahead ∧
      ((strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).noImprove : ℝ) <
        Lmax := by
  classical
  have hnot_isSome : ¬ acc.stopReason.isSome := by simp [hnot]
  have hnoimp_eq : (acc.bestVar.isNone ∨
      acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore) = False := eq_false hnoimp_not
  have hL_not : ¬ Lmax ≤ ((acc.noImprove + 1 : ℕ) : ℝ) := not_le.mpr hlt_Lmax
  have hlp_not : ¬ γMax < acc.lpItersTotal + cand.lpIters := not_lt.mpr hlp
  simp only [strongBranchingStep, hnot_isSome, Bool.false_eq_true, ↓reduceIte, hnoimp_eq,
    hL_not, hlp_not, hphi_le, hnz, hbg, hstop]
  exact ⟨rfl, hlt_Lmax⟩

/-- Continuation lemma for `strongBranchingStep` when none of the three stopping conditions
(max lookahead, LP iteration limit, or Probabilistic Lookahead) holds. -/
theorem strongBranchingStep_continues {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (acc : StrongBranchingOutcome V) (cand : BranchingCandidate V)
    (hnot : acc.stopReason = none)
    (hL : ((if acc.bestVar.isNone ∨
        acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
          cand.auxScore
      then 0 else acc.noImprove + 1 : ℕ) : ℝ) < Lmax)
    (hlp : acc.lpItersTotal + cand.lpIters ≤ γMax)
    (hpl : ¬ (φ * Lmax ≤ ((if acc.bestVar.isNone ∨
        acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
          cand.auxScore
      then 0 else acc.noImprove + 1 : ℕ) : ℝ) ∧
      minNonzero ≤ (if 0 < shiftedDualGain ε cand.downGain cand.upGain
        then acc.nonzeroCount + 1 else acc.nonzeroCount) ∧
      0 < (if acc.bestVar.isNone ∨
          acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
            cand.auxScore
        then shiftedDualGain ε cand.downGain cand.upGain else acc.bestGain) ∧
      ProbLookaheadStops (fitLaw (acc.gains ++ [shiftedDualGain ε cand.downGain cand.upGain]))
        G (svbDepthNat G (if acc.bestVar.isNone ∨
          acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
            cand.auxScore
        then shiftedDualGain ε cand.downGain cand.upGain else acc.bestGain)) (acc.iters + 1))) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).stopReason = none := by
  classical
  have hnot_isSome : ¬ acc.stopReason.isSome := by simp [hnot]
  cases cand
  simp only [strongBranchingStep, hnot_isSome, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (not_le.mpr hL), ite_eq_right (not_lt.mpr hlp), ite_eq_right hpl]

/-- LP-iteration limit stopping lemma for `strongBranchingStep`: whenever `acc.stopReason = none`,
the non-improving streak remains below `Lmax`, and `γMax < acc.lpItersTotal + cand.lpIters`, the
step breaks with `some .lpIterLimit`. -/
theorem strongBranchingStep_lpIterLimit {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (acc : StrongBranchingOutcome V) (cand : BranchingCandidate V)
    (hnot : acc.stopReason = none)
    (hL : ((if acc.bestVar.isNone ∨
        acc.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
          cand.auxScore
      then 0 else acc.noImprove + 1 : ℕ) : ℝ) < Lmax)
    (hlp : γMax < acc.lpItersTotal + cand.lpIters) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).stopReason =
      some .lpIterLimit := by
  classical
  have hnot_isSome : ¬ acc.stopReason.isSome := by simp [hnot]
  cases cand
  simp only [strongBranchingStep, hnot_isSome, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (not_le.mpr hL), ite_eq_left hlp]

private lemma strongBranchingStep_lpItersTotal_le_add {V : Type*} [DecidableEq V] (Lmax : ℝ)
    (γMax : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (acc : StrongBranchingOutcome V) (cand : BranchingCandidate V) :
    (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc cand).lpItersTotal ≤
      acc.lpItersTotal + cand.lpIters := by
  classical
  unfold strongBranchingStep
  split_ifs <;> simp

private lemma foldl_strongBranchingStep_lpItersTotal_le {V : Type*} [DecidableEq V] (Lmax : ℝ)
    (γMax : ℕ) (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (cs : List (BranchingCandidate V)) (acc : StrongBranchingOutcome V) :
    (cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc).lpItersTotal ≤
      acc.lpItersTotal + (cs.map (·.lpIters)).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c)
    have h2 := strongBranchingStep_lpItersTotal_le_add Lmax γMax φ minNonzero ε wGain G fitLaw acc c
    omega

/-- Cumulative strong branching LP iterations executed by `runProbLookaheadSB` are bounded above
by the total `lpIters` of the inspected prefix `cands.take C`. -/
theorem runProbLookaheadSB_lpItersTotal_le_sum {V : Type*} [DecidableEq V]
    (cands : List (BranchingCandidate V)) (C : ℕ) (L : ℝ) (cUninit cAll γNode K : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (runProbLookaheadSB cands C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
      initPseudo initCounts).lpItersTotal ≤ ((cands.take C).map (·.lpIters)).sum := by
  rw [runProbLookaheadSB_def]
  have h := foldl_strongBranchingStep_lpItersTotal_le (maxLookahead L cUninit cAll)
    (maxSBLPIters γNode K) φ minNonzero ε wGain G fitLaw (cands.take C)
    (strongBranchingInit 0 initPseudo initCounts)
  simpa [strongBranchingInit_lpItersTotal] using h

/-- For a single candidate `[cand]` (`1 ≤ C`, `0 < Lmax`, `0 < φ * Lmax`), `runProbLookaheadSB`
triggers `.lpIterLimit` if and only if `γNode + K < cand.lpIters` (confirming `γNode` contributes
to the budget `γ^max = γ^node + K` without cancelling). -/
theorem runProbLookaheadSB_singleton_lpIterLimit_iff {V : Type*} [DecidableEq V]
    (cand : BranchingCandidate V) {C : ℕ} (hC : 1 ≤ C) {L : ℝ} {cUninit cAll : ℕ}
    (hL : 0 < maxLookahead L cUninit cAll) {γNode K : ℕ} {φ : ℝ}
    (hφL : 0 < φ * maxLookahead L cUninit cAll) (minNonzero : ℕ) (ε wGain G : ℝ)
    (fitLaw : List ℝ → Measure ℝ) (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ) :
    (runProbLookaheadSB [cand] C L cUninit cAll γNode K φ minNonzero ε wGain G fitLaw
      initPseudo initCounts).stopReason =
      if γNode + K < cand.lpIters then some .lpIterLimit else none := by
  rw [runProbLookaheadSB_def, List.take_of_length_le (by simpa using hC), List.foldl_cons,
    List.foldl_nil]
  let init := strongBranchingInit 0 initPseudo initCounts
  have hnot : init.stopReason = none := rfl
  have himp : init.bestVar.isNone ∨
      init.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore := Or.inl rfl
  have hL' : ((if init.bestVar.isNone ∨
      init.bestScore < branchScore wGain (shiftedDualGain ε cand.downGain cand.upGain)
        cand.auxScore
      then 0 else init.noImprove + 1 : ℕ) : ℝ) < maxLookahead L cUninit cAll := by
    rw [ite_eq_left himp]; simpa using hL
  split_ifs with hlt
  · exact strongBranchingStep_lpIterLimit _ _ _ _ _ _ _ _ init cand hnot hL' (by
      simpa [init, strongBranchingInit_lpItersTotal, maxSBLPIters_apply] using hlt)
  · refine strongBranchingStep_continues _ _ _ _ _ _ _ _ init cand hnot hL' ?_ ?_
    · rw [strongBranchingInit_lpItersTotal, zero_add, maxSBLPIters_apply]
      exact not_lt.mp hlt
    · rw [ite_eq_left himp]; intro hconj; exact not_le_of_gt hφL (by simpa using hconj.1)

end Algorithm1

end Papers.arxiv_2312_07041
