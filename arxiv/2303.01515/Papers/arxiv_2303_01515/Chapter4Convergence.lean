module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01515.ClarkeAndSmoothness
public import Papers.arxiv_2303_01515.DescentAndCoercivity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Bases

/-!
# Chapter 4: Algorithm 1, Inner-Loop Complexity, and Clarke Convergence

Formalization of Algorithm 1 (`alg:lda`) and the Chapter 4 convergence theory from Wanyu Bian's
dissertation *Optimization-Based Deep learning methods for Magnetic Resonance Imaging
Reconstruction and Synthesis* (`arXiv:2303.01515v1`), proved under standard Lean axioms.

## Main declarations

- Algorithm 1 (`alg:lda`, lines 424–448): `loaCandidateU`, `loaAcceptU`, `loaCandidateV`,
  `loaFixedStep`, `loaFixedSeq`, `loaIter`, `loaState`, `loaEps`, `loaReducesAt`.
- Chapter 4 Lemma 3 (`lem:inner`, lines 1197–1289): `loaFixedStep_decrease_and_grad_sq_le`,
  `loaFixedSeq_antitone_step`, `loaFixedSeq_antitone`, `loaFixedSeq_grad_sq_le`,
  `loaFixedSeq_grad_sq_le_of_delta`, `loaFixedSeq_grad_tendsto_zero`,
  `loaFixedSeq_smoothedGrad_tendsto_zero`, `loaFixedSeq_exceedance_le`,
  `loaFixedSeq_exceedance_le_of_delta`, `loaFixedSeq_nat_le_of_forall_ge`,
  `loaFixedSeq_exists_grad_lt`.
- Chapter 4 Lemma 4 (`lem:phi_decay`, lines 1291–1318): `loaIter_phi_add_eps_antitone_step`,
  `loaIter_phi_add_eps_le`, `loaObjective_loaState_le`.
- Chapter 4 Theorem (`theorem a6`, lines 1381–1422): `loaIter_exists_next_reduction`,
  `loaNextReduction`, `loaReductionSubseq`, `loaIter_bounded`, `loaReductionSubseq_bounded`,
  `loaIter_subseq_clarke_stationary`, `loaIter_subseq_clarke_stationary_vanillaCnn`.
- Non-vacuity witness: `chapter4_convergence_nonvacuous_witness` instantiating the main
  convergence theorem on a concrete `vanillaCnn` with `κ = sigmoid ω` and coercive quadratic `f`.

## Source correspondence

- `tex/chapter4.tex` (lines 424–448): Algorithm 1 (`alg:lda`).
- `tex/chapter4.tex` (lines 1125–1137): standing assumptions `(a1)`–`(a4)`.
- `tex/chapter4.tex` (lines 1197–1289): Lemma 3 (`lem:inner`).
- `tex/chapter4.tex` (lines 1291–1318): Lemma 4 (`lem:phi_decay`).
- `tex/chapter4.tex` (lines 1381–1422): Main Clarke stationarity theorem (`theorem a6`).

## Formalization Notes

See `README.md#formalization-notes`. In Lemma 3 Part 2 and Lemma 4, the sharp smoothing
envelope is `φ(x) ≤ φ_ε(x) + κ * m * ε` (restoring the factor `κ * m` omitted in the source),
and the inner-loop exceedance bound is formulated via finite exceedance cardinality `S.ncard` and
first-hitting-time bounds rather than an unguarded `max` over a potentially empty set.
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

/-! ### Part 1: Algorithm 1 (`alg:lda`) -/

section Algorithm1

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Unrolled proximal-linear candidate `u_{t+1}` computed in Algorithm 1:
`z = x - αInit • gradf x` followed by `u = z - τ • (κ • smoothedRegGrad g ε z)`. -/
noncomputable def loaCandidateU (gradf : E → E) (g : ι → E → F) (κ ε : ℝ) (x : E)
    (αInit τ : ℝ) : E :=
  let z := x - αInit • gradf x
  z - τ • (κ • smoothedRegGrad g ε z)

/-- Definitional unfolding of `loaCandidateU`. -/
theorem loaCandidateU_def (gradf : E → E) (g : ι → E → F) (κ ε : ℝ) (x : E)
    (αInit τ : ℝ) :
    loaCandidateU gradf g κ ε x αInit τ =
      let z := x - αInit • gradf x; z - τ • (κ • smoothedRegGrad g ε z) := by rfl

/-- Acceptance criterion in Algorithm 1 for the unrolled candidate `u`. -/
def loaAcceptU (f : E → ℝ) (gradf : E → E) (g : ι → E → F) (κ ε a : ℝ) (x u : E) : Prop :=
  ‖loaSmoothedGrad gradf g κ ε x‖ ≤ a * ‖u - x‖ ∧
    loaSmoothedObjective f g κ ε u - loaSmoothedObjective f g κ ε x ≤ -(1 / a) * ‖u - x‖ ^ 2

/-- Definitional unfolding of `loaAcceptU`. -/
theorem loaAcceptU_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F) (κ ε a : ℝ) (x u : E) :
    loaAcceptU f gradf g κ ε a x u =
      (‖loaSmoothedGrad gradf g κ ε x‖ ≤ a * ‖u - x‖ ∧
        loaSmoothedObjective f g κ ε u - loaSmoothedObjective f g κ ε x ≤
          -(1 / a) * ‖u - x‖ ^ 2) := by rfl

/-- Characterization of `loaAcceptU`. -/
theorem loaAcceptU_iff (f : E → ℝ) (gradf : E → E) (g : ι → E → F) (κ ε a : ℝ) (x u : E) :
    loaAcceptU f gradf g κ ε a x u ↔
      ‖loaSmoothedGrad gradf g κ ε x‖ ≤ a * ‖u - x‖ ∧
        loaSmoothedObjective f g κ ε u - loaSmoothedObjective f g κ ε x ≤
          -(1 / a) * ‖u - x‖ ^ 2 := by rfl

/-- Safeguard backtracking gradient-descent candidate `v_{t+1}` in Algorithm 1. -/
noncomputable def loaCandidateV (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε αInit ρ a : ℝ) (x : E) : E :=
  let α := gdBacktrackStep (loaSmoothedObjective f g κ ε) (loaSmoothedGrad gradf g κ ε) x αInit ρ a
  x - α • loaSmoothedGrad gradf g κ ε x

/-- Definitional unfolding of `loaCandidateV`. -/
theorem loaCandidateV_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε αInit ρ a : ℝ) (x : E) :
    loaCandidateV f gradf g κ ε αInit ρ a x =
      x - gdBacktrackStep (loaSmoothedObjective f g κ ε)
          (loaSmoothedGrad gradf g κ ε) x αInit ρ a •
        loaSmoothedGrad gradf g κ ε x := by rfl

/-- One iteration of the inner loop of Algorithm 1 at fixed smoothing parameter `ε`. -/
noncomputable def loaFixedStep (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε αInit τ ρ a : ℝ) (x : E) : E := by
  classical
  exact if loaAcceptU f gradf g κ ε a x (loaCandidateU gradf g κ ε x αInit τ)
    then loaCandidateU gradf g κ ε x αInit τ else loaCandidateV f gradf g κ ε αInit ρ a x

/-- Definitional unfolding of `loaFixedStep`. -/
theorem loaFixedStep_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε αInit τ ρ a : ℝ) (x : E) :
    loaFixedStep f gradf g κ ε αInit τ ρ a x = by
      classical
      exact if loaAcceptU f gradf g κ ε a x (loaCandidateU gradf g κ ε x αInit τ)
        then loaCandidateU gradf g κ ε x αInit τ
        else loaCandidateV f gradf g κ ε αInit ρ a x := by rfl

/-- Inner-loop sequence generated by repeating `loaFixedStep` with fixed `ε`. -/
noncomputable def loaFixedSeq (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε : ℝ) (αInit τ : ℕ → ℝ) (ρ a : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => loaFixedStep f gradf g κ ε (αInit t) (τ t) ρ a
      (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t)

/-- Definitional equation for `loaFixedSeq`. -/
theorem loaFixedSeq_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε : ℝ) (αInit τ : ℕ → ℝ) (ρ a : ℝ) (x₀ : E) :
    loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ =
      Nat.rec x₀ (fun t xt ↦ loaFixedStep f gradf g κ ε (αInit t) (τ t) ρ a xt) := by
  funext t; induction t with | zero => rfl | succ t ih => simp [loaFixedSeq, ih]

/-- Initial value of `loaFixedSeq`. -/
@[simp] theorem loaFixedSeq_zero (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε : ℝ) (αInit τ : ℕ → ℝ) (ρ a : ℝ) (x₀ : E) :
    loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ 0 = x₀ := by rfl

/-- Recursive step of `loaFixedSeq`. -/
@[simp] theorem loaFixedSeq_succ (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ ε : ℝ) (αInit τ : ℕ → ℝ) (ρ a : ℝ) (x₀ : E) (t : ℕ) :
    loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ (t + 1) =
      loaFixedStep f gradf g κ ε (αInit t) (τ t) ρ a
        (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t) := by rfl

/-- Full iterate sequence `(x_t, ε_t)` generated by Algorithm 1 without early termination. -/
noncomputable def loaIter (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) : ℕ → E × ℝ
  | 0 => (x₀, ε₀)
  | t + 1 =>
    let st := loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    let xNext := loaFixedStep f gradf g κ st.2 (αInit t) (τ t) ρ a st.1
    (xNext, by classical
      exact if ‖loaSmoothedGrad gradf g κ st.2 xNext‖ < σ * γ * st.2
        then γ * st.2 else st.2)

/-- Definitional equation for `loaIter`. -/
theorem loaIter_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ =
      Nat.rec (x₀, ε₀) (fun t st ↦
        let xNext := loaFixedStep f gradf g κ st.2 (αInit t) (τ t) ρ a st.1
        (xNext, by classical
          exact if ‖loaSmoothedGrad gradf g κ st.2 xNext‖ < σ * γ * st.2
            then γ * st.2 else st.2)) := by
  funext t; induction t with | zero => rfl | succ t ih => simp [loaIter, ih]

/-- Initial pair `(x₀, ε₀)` of `loaIter`. -/
@[simp] theorem loaIter_zero (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 = (x₀, ε₀) := by rfl

/-- State sequence `x_t` extracted from `loaIter`. -/
noncomputable def loaState (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) : E :=
  (loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t).1

/-- Smoothing parameter sequence `ε_t` extracted from `loaIter`. -/
noncomputable def loaEps (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) : ℝ :=
  (loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t).2

/-- Definitional unfolding of `loaState`. -/
theorem loaState_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t =
      (loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t).1 := by rfl

/-- Definitional unfolding of `loaEps`. -/
theorem loaEps_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t =
      (loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t).2 := by rfl

/-- Initial state `x₀`. -/
@[simp] theorem loaState_zero (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 = x₀ := by rfl

/-- State update `x_{t+1}` of Algorithm 1. -/
@[simp] theorem loaState_succ (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1) =
      loaFixedStep f gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
        (αInit t) (τ t) ρ a (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) := by rfl

/-- Initial smoothing parameter `ε₀`. -/
@[simp] theorem loaEps_zero (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 = ε₀ := by rfl

/-- Reduction criterion in Algorithm 1: `‖∇φ_{ε_t}(x_{t+1})‖ < σ * γ * ε_t`. -/
def loaReducesAt (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) : Prop :=
  ‖loaSmoothedGrad gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
      (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1))‖ <
    σ * γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t

/-- Definitional unfolding of `loaReducesAt`. -/
theorem loaReducesAt_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t =
      (‖loaSmoothedGrad gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
          (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1))‖ <
        σ * γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) := by rfl

/-- Characterization of `loaReducesAt`. -/
theorem loaReducesAt_iff (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t ↔
      ‖loaSmoothedGrad gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
          (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1))‖ <
        σ * γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by rfl

/-- Definitional step identity `loaIter (t + 1) = (loaState (t + 1), loaEps (t + 1))`. -/
theorem loaIter_succ (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t : ℕ) :
    loaIter f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1) =
      (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1),
        loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1)) := by rfl

/-- Smoothing parameter update when the reduction criterion holds. -/
theorem loaEps_succ_of_reduces {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {κ : ℝ} {αInit τ : ℕ → ℝ} {ρ γ a σ ε₀ : ℝ} {x₀ : E} {t : ℕ}
    (ht : loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1) =
      γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by
  classical
  change (if ‖loaSmoothedGrad gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
      (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1))‖ <
      σ * γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    then γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    else loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Smoothing parameter update when the reduction criterion fails. -/
theorem loaEps_succ_of_not_reduces {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {κ : ℝ} {αInit τ : ℕ → ℝ} {ρ γ a σ ε₀ : ℝ} {x₀ : E} {t : ℕ}
    (ht : ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1) =
      loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by
  classical
  change (if ‖loaSmoothedGrad gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t)
      (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1))‖ <
      σ * γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    then γ * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    else loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Positivity of `loaEps` along all iterations when `0 < ε₀` and `0 < γ`. -/
theorem loaEps_pos (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E)
    (hε₀ : 0 < ε₀) (hγ : 0 < γ) (t : ℕ) :
    0 < loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by
  induction t with
  | zero => simpa using hε₀
  | succ t ih =>
    by_cases hred : loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    · rw [loaEps_succ_of_reduces hred]; exact mul_pos hγ ih
    · rw [loaEps_succ_of_not_reduces hred]; exact ih

/-- Monotone non-increase of `loaEps` at each step when `0 < ε₀`, `0 < γ`, and `γ ≤ 1`. -/
theorem loaEps_le_prev (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E)
    (hε₀ : 0 < ε₀) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℕ) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t + 1) ≤
      loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by
  have ht := loaEps_pos f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 t
  by_cases hred : loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
  · rw [loaEps_succ_of_reduces hred]; exact mul_le_of_le_one_left ht.le hγ1
  · rw [loaEps_succ_of_not_reduces hred]

end Algorithm1

/-! ### Part 2: Chapter 4 Lemma 3 (`lem:inner`) -/

section InnerLemma

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Single-step descent and squared-gradient bound for `loaFixedStep` under global
`TauCeti.HasLipschitzGrad L`. -/
theorem loaFixedStep_decrease_and_grad_sq_le
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {L κ ε αInit αMin τ ρ a : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (loaSmoothedObjective f g κ ε) (loaSmoothedGrad gradf g κ ε))
    (hαMin : 0 < αMin) (hα : αMin ≤ αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (x : E) :
    let x' := loaFixedStep f gradf g κ ε αInit τ ρ a x
    let αLower := min αMin (ρ / (2 / a + L))
    let C₀ := max (a / αLower ^ 2) (a ^ 3)
    loaSmoothedObjective f g κ ε x' ≤ loaSmoothedObjective f g κ ε x ∧
      ‖loaSmoothedGrad gradf g κ ε x‖ ^ 2 ≤
        C₀ * (loaSmoothedObjective f g κ ε x - loaSmoothedObjective f g κ ε x') := by
  intro x' αLower C₀
  have hL0 : 0 ≤ L := hL.nonneg
  have hαLower_pos : 0 < αLower := lt_min hαMin (div_pos hρ0 (by positivity))
  classical
  by_cases hacc : loaAcceptU f gradf g κ ε a x (loaCandidateU gradf g κ ε x αInit τ)
  · have hx'_eq : x' = loaCandidateU gradf g κ ε x αInit τ := by
      dsimp only [x']; rw [loaFixedStep_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hacc h
    rw [hx'_eq]
    obtain ⟨hnorm, hdec⟩ := (loaAcceptU_iff f gradf g κ ε a x _).mp hacc
    have h0 : -(1 / a) * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    have hdec_le : loaSmoothedObjective f g κ ε (loaCandidateU gradf g κ ε x αInit τ) ≤
        loaSmoothedObjective f g κ ε x := by linarith
    refine ⟨hdec_le, ?_⟩
    have h1 : ‖loaSmoothedGrad gradf g κ ε x‖ ^ 2 ≤
        (a * ‖loaCandidateU gradf g κ ε x αInit τ - x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (1 / a) * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2 ≤
        loaSmoothedObjective f g κ ε x -
          loaSmoothedObjective f g κ ε (loaCandidateU gradf g κ ε x αInit τ) := by linarith
    have h3 : a ^ 2 * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2 ≤
        a ^ 3 * (loaSmoothedObjective f g κ ε x -
          loaSmoothedObjective f g κ ε (loaCandidateU gradf g κ ε x αInit τ)) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a ^ 3)
      have hLHS : a ^ 3 * ((1 / a) * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2) =
          a ^ 2 * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2 := by field_simp [ha.ne']
      linarith
    have hsq : (a * ‖loaCandidateU gradf g κ ε x αInit τ - x‖) ^ 2 =
        a ^ 2 * ‖loaCandidateU gradf g κ ε x αInit τ - x‖ ^ 2 := by ring
    exact h1.trans (hsq ▸ h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sub_nonneg.mpr hdec_le)))
  · have hx'_eq : x' = loaCandidateV f gradf g κ ε αInit ρ a x := by
      dsimp only [x']; rw [loaFixedStep_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hacc
    rw [hx'_eq, loaCandidateV_def]
    let φ := loaSmoothedObjective f g κ ε
    let gφ := loaSmoothedGrad gradf g κ ε
    let α := gdBacktrackStep φ gφ x αInit ρ a
    have hL_on : PaperLib.Optimization.IsLipschitzGradOn L φ gφ
        (Metric.closedBall 0 (‖x‖ + αInit * ‖gφ x‖)) :=
      (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.mpr hL).subset
        (Set.subset_univ _)
    have hx_ball : x ∈ Metric.closedBall (0 : E) ‖x‖ :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right])
    have hα0 : 0 < αInit := hαMin.trans_le hα
    have hdec := gdBacktrackStep_decrease_of_isLipschitzGradOn hL_on hx_ball hα0 hρ0 hρ1 ha le_rfl
    have hα_ge : αLower ≤ α := (min_le_min_right (ρ / (2 / a + L)) hα).trans
      (le_gdBacktrackStep_of_isLipschitzGradOn_add hL_on hx_ball hα0 hρ0 hρ1 ha le_rfl)
    have hα_pos : 0 < α := hαLower_pos.trans_le hα_ge
    have hnorm_sq : ‖(x - α • gφ x) - x‖ ^ 2 = α ^ 2 * ‖gφ x‖ ^ 2 := by
      rw [show (x - α • gφ x) - x = -(α • gφ x) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hα_pos.le, mul_pow]
    have hdec' : φ (x - α • gφ x) - φ x ≤ -(1 / a) * (α ^ 2 * ‖gφ x‖ ^ 2) := by
      change φ (x - α • gφ x) - φ x ≤ -(1 / a) * ‖(x - α • gφ x) - x‖ ^ 2 at hdec
      rwa [hnorm_sq] at hdec
    have hdec_le : φ (x - α • gφ x) ≤ φ x := by
      have h0 : 0 ≤ (1 / a) * (α ^ 2 * ‖gφ x‖ ^ 2) := by positivity
      linarith
    refine ⟨hdec_le, ?_⟩
    have hmul_a : α ^ 2 * ‖gφ x‖ ^ 2 ≤ a * (φ x - φ (x - α • gφ x)) := by
      have h2 := mul_le_mul_of_nonneg_left (show (1 / a) * (α ^ 2 * ‖gφ x‖ ^ 2) ≤
        φ x - φ (x - α • gφ x) by linarith) ha.le
      rwa [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at h2
    have hlow_mul : αLower ^ 2 * ‖gφ x‖ ^ 2 ≤ a * (φ x - φ (x - α • gφ x)) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hαLower_pos.le hα_ge 2) (sq_nonneg _)).trans
        hmul_a
    have hα2 : 0 < αLower ^ 2 := sq_pos_of_pos hαLower_pos
    have hdiv := div_le_div_of_nonneg_right hlow_mul hα2.le
    rw [mul_div_cancel_left₀ _ hα2.ne'] at hdiv
    have hgrad_le : ‖gφ x‖ ^ 2 ≤ (a / αLower ^ 2) * (φ x - φ (x - α • gφ x)) := by
      linarith [show a * (φ x - φ (x - α • gφ x)) / αLower ^ 2 =
        (a / αLower ^ 2) * (φ x - φ (x - α • gφ x)) by ring]
    exact hgrad_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hdec_le))

/-- Single-step descent along `loaFixedSeq`. -/
theorem loaFixedSeq_antitone_step
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) (t : ℕ) :
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    loaSmoothedObjective f g κ ε (x (t + 1)) ≤ loaSmoothedObjective f g κ ε (x t) :=
  (loaFixedStep_decrease_and_grad_sq_le
    (hasLipschitzGrad_loaSmoothedObjective hf hκ hε hLg hM hg_diff hg_lip hg_bd)
    hαMin (hαInit t) hρ0 hρ1 ha _).1

/-- Monotone non-increase (`Antitone`) of `t ↦ φ_ε(x_t)` along `loaFixedSeq`. -/
theorem loaFixedSeq_antitone
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) :
    Antitone (fun t ↦ loaSmoothedObjective f g κ ε
      (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t)) :=
  antitone_nat_of_succ_le
    (loaFixedSeq_antitone_step hf hκ hε hLg hM hg_diff hg_lip hg_bd hρ0 hρ1 ha hαMin hαInit)

/-- Per-step squared gradient bound `‖∇φ_ε(x_t)‖² ≤ C₀ * (φ_ε(x_t) - φ_ε(x_{t+1}))`
along `loaFixedSeq`. -/
theorem loaFixedSeq_grad_sq_le
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) (t : ℕ) :
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let αLower := min αMin (ρ / (2 / a + L_ε))
    let C₀ := max (a / αLower ^ 2) (a ^ 3)
    ‖loaSmoothedGrad gradf g κ ε (x t)‖ ^ 2 ≤
      C₀ * (loaSmoothedObjective f g κ ε (x t) - loaSmoothedObjective f g κ ε (x (t + 1))) :=
  (loaFixedStep_decrease_and_grad_sq_le
    (hasLipschitzGrad_loaSmoothedObjective hf hκ hε hLg hM hg_diff hg_lip hg_bd)
    hαMin (hαInit t) hρ0 hρ1 ha _).2

/-- Per-step squared gradient bound along `loaFixedSeq` with the paper's constant
`C = max (a * L_ε² / δ²) (a³)` when `δ / L_ε ≤ αMin` and `δ / L_ε ≤ ρ / (2 / a + L_ε)`. -/
theorem loaFixedSeq_grad_sq_le_of_delta
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin δ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t)
    (hLε : 0 < Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) (hδ : 0 < δ)
    (hδ1 : δ / (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) ≤ αMin)
    (hδ2 : δ / (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) ≤
      ρ / (2 / a + (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)))) (t : ℕ) :
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let C := max (a * L_ε ^ 2 / δ ^ 2) (a ^ 3)
    ‖loaSmoothedGrad gradf g κ ε (x t)‖ ^ 2 ≤
      C * (loaSmoothedObjective f g κ ε (x t) - loaSmoothedObjective f g κ ε (x (t + 1))) := by
  intro x L_ε C
  let αLower := min αMin (ρ / (2 / a + L_ε))
  let C₀ := max (a / αLower ^ 2) (a ^ 3)
  have hbase := loaFixedSeq_grad_sq_le (τ := τ) (x₀ := x₀) hf hκ hε hLg hM hg_diff hg_lip
    hg_bd hρ0 hρ1 ha hαMin hαInit t
  have hdec := loaFixedSeq_antitone_step (τ := τ) (x₀ := x₀) hf hκ hε hLg hM hg_diff hg_lip
    hg_bd hρ0 hρ1 ha hαMin hαInit t
  have hpos : 0 < δ / L_ε := div_pos hδ hLε
  have hdiv : a / αLower ^ 2 ≤ a / (δ / L_ε) ^ 2 :=
    div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hpos)
      (pow_le_pow_left₀ hpos.le (le_min hδ1 hδ2) 2)
  have heq : a / (δ / L_ε) ^ 2 = a * L_ε ^ 2 / δ ^ 2 := by field_simp [hLε.ne', hδ.ne']
  exact hbase.trans (mul_le_mul_of_nonneg_right (max_le_max_right _ (hdiv.trans_eq heq))
    (sub_nonneg.mpr hdec))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Continuity of `loaObjective f g κ` under `(a1)` and `(a2)`. -/
theorem continuous_loaObjective
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {Lf : ℝ}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (κ : ℝ) : Continuous (loaObjective f g κ) := by
  rw [show loaObjective f g κ = fun x ↦ f x + κ * ∑ j : ι, ‖g j x‖ from
    funext fun x ↦ by rw [loaObjective_def, groupL21Reg_def]]
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : ∀ j : ι, Continuous (fun x ↦ ‖g j x‖) := fun j ↦ (hg_diff j).continuous.norm
  fun_prop

omit [FiniteDimensional ℝ F] in
/-- Lower smoothing envelope bound `φ^* - κ * m * ε ≤ φ_ε(x)` where
`φ^* := sInf (Set.range (loaObjective f g κ))`. -/
theorem loaSmoothedObjective_ge_sInf_sub
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {Lf κ : ℝ}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hκ : 0 ≤ κ) (ε : ℝ) (x : E) :
    sInf (Set.range (loaObjective f g κ)) - κ * (Fintype.card ι : ℝ) * ε ≤
      loaSmoothedObjective f g κ ε x := by
  have hbdd := bddBelow_range_of_continuous_isCoercive (continuous_loaObjective hf hg_diff κ) hcoer
  have hinf := csInf_le hbdd (Set.mem_range_self x)
  linarith [loaObjective_le_loaSmoothedObjective_add f g hκ ε x]

/-- **Chapter 4 Lemma 3, Part 1 (`lem:inner`)**: `‖∇φ_ε(x_t)‖ → 0` as `t → ∞`. -/
theorem loaFixedSeq_grad_tendsto_zero
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) :
    Tendsto (fun t ↦ ‖loaSmoothedGrad gradf g κ ε
        (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t)‖) atTop (𝓝 0) := by
  let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
  let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
  let C₀ := max (a / (min αMin (ρ / (2 / a + L_ε))) ^ 2) (a ^ 3)
  have hsq_tend : Tendsto (fun t ↦ ‖loaSmoothedGrad gradf g κ ε (x t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_diff (le_trans (by positivity) (le_max_right _ _)) (fun _ ↦ sq_nonneg _)
      (loaFixedSeq_grad_sq_le hf hκ hε hLg hM hg_diff hg_lip hg_bd hρ0 hρ1 ha hαMin hαInit)
      (fun t ↦ loaSmoothedObjective_ge_sInf_sub hf hg_diff hcoer hκ ε (x t))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

/-- **Chapter 4 Lemma 3, Part 1 (vector limit)**: `∇φ_ε(x_t) → 0` as `t → ∞`. -/
theorem loaFixedSeq_smoothedGrad_tendsto_zero
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) :
    Tendsto (fun t ↦ loaSmoothedGrad gradf g κ ε
        (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (loaFixedSeq_grad_tendsto_zero hf hκ hε hLg hM hg_diff hg_lip hg_bd hcoer hρ0 hρ1 ha
      hαMin hαInit)

/-- **Chapter 4 Lemma 3, Part 2 (repaired cardinality bound)**: the exceedance set
`{t | η ≤ ‖∇φ_ε(x_{t+1})‖}` is finite with `ncard` bounded using `C₀`. -/
theorem loaFixedSeq_exceedance_le
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin η : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) (hη : 0 < η) :
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let αLower := min αMin (ρ / (2 / a + L_ε))
    let C₀ := max (a / αLower ^ 2) (a ^ 3)
    let φStar := sInf (Set.range (loaObjective f g κ))
    let S : Set ℕ := {t : ℕ | η ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖}
    S.Finite ∧ (S.ncard : ℝ) ≤ (C₀ / η ^ 2) *
      (loaSmoothedObjective f g κ ε x₀ - φStar + κ * (Fintype.card ι : ℝ) * ε) := by
  intro x L_ε αLower C₀ φStar S
  have hset : S = {t : ℕ | η ^ 2 ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖ ^ 2} := by
    ext t; simp only [S, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hη.le h 2, fun h ↦ le_of_sq_le_sq h (norm_nonneg _)⟩
  have hres := finite_and_ncard_le_of_le_mul_diff
    (le_trans (by positivity) (le_max_right _ _)) hη (fun _ ↦ sq_nonneg _)
    (loaFixedSeq_grad_sq_le hf hκ hε hLg hM hg_diff hg_lip hg_bd hρ0 hρ1 ha hαMin hαInit)
    (fun t ↦ loaSmoothedObjective_ge_sInf_sub hf hg_diff hcoer hκ ε (x t))
  rw [hset]
  simpa only [x, loaFixedSeq_zero, sub_sub_eq_add_sub, add_sub_right_comm] using hres

/-- **Chapter 4 Lemma 3, Part 2 (`δ`-parameterized cardinality bound)**: exceedance cardinality
bound with the paper's constant `C = max (a * L_ε² / δ²) (a³)` and repaired `+ κ m ε` gap. -/
theorem loaFixedSeq_exceedance_le_of_delta
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin δ η : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t)
    (hLε : 0 < Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) (hδ : 0 < δ)
    (hδ1 : δ / (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) ≤ αMin)
    (hδ2 : δ / (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) ≤
      ρ / (2 / a + (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)))) (hη : 0 < η) :
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let C := max (a * L_ε ^ 2 / δ ^ 2) (a ^ 3)
    let φStar := sInf (Set.range (loaObjective f g κ))
    let S : Set ℕ := {t : ℕ | η ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖}
    S.Finite ∧ (S.ncard : ℝ) ≤ (C / η ^ 2) *
      (loaSmoothedObjective f g κ ε x₀ - φStar + κ * (Fintype.card ι : ℝ) * ε) := by
  intro x L_ε C φStar S
  have hset : S = {t : ℕ | η ^ 2 ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖ ^ 2} := by
    ext t; simp only [S, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hη.le h 2, fun h ↦ le_of_sq_le_sq h (norm_nonneg _)⟩
  have hres := finite_and_ncard_le_of_le_mul_diff
    (le_trans (by positivity) (le_max_right _ _)) hη (fun _ ↦ sq_nonneg _)
    (loaFixedSeq_grad_sq_le_of_delta hf hκ hε hLg hM hg_diff hg_lip hg_bd
      hρ0 hρ1 ha hαMin hαInit hLε hδ hδ1 hδ2)
    (fun t ↦ loaSmoothedObjective_ge_sInf_sub hf hg_diff hcoer hκ ε (x t))
  rw [hset]
  simpa only [x, loaFixedSeq_zero, sub_sub_eq_add_sub, add_sub_right_comm] using hres

/-- First-hitting-time bound for `loaFixedSeq`: if `η ≤ ‖∇φ_ε(x_{t+1})‖` for all `t < K`,
then `K` satisfies the repaired inner-loop iteration bound. -/
theorem loaFixedSeq_nat_le_of_forall_ge
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin η : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) (hη : 0 < η) {K : ℕ}
    (hK : ∀ t < K,
      η ≤ ‖loaSmoothedGrad gradf g κ ε (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ (t + 1))‖) :
    let L_ε := Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let αLower := min αMin (ρ / (2 / a + L_ε))
    let C₀ := max (a / αLower ^ 2) (a ^ 3)
    let φStar := sInf (Set.range (loaObjective f g κ))
    (K : ℝ) ≤ (C₀ / η ^ 2) *
      (loaSmoothedObjective f g κ ε x₀ - φStar + κ * (Fintype.card ι : ℝ) * ε) := by
  intro L_ε αLower C₀ φStar
  have hres := nat_le_of_forall_lt_le_mul_diff
    (le_trans (by positivity) (le_max_right _ _)) hη (fun _ ↦ sq_nonneg _)
    (loaFixedSeq_grad_sq_le hf hκ hε hLg hM hg_diff hg_lip hg_bd hρ0 hρ1 ha hαMin hαInit)
    (fun t ↦ loaSmoothedObjective_ge_sInf_sub hf hg_diff hcoer hκ ε
      (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ t))
    (fun t ht ↦ pow_le_pow_left₀ hη.le (hK t ht) 2)
  simpa only [loaFixedSeq_zero, sub_sub_eq_add_sub, add_sub_right_comm] using hres

/-- Finite termination of any inner-loop phase: for every `η > 0`, there exists `t : ℕ`
with `‖∇φ_ε(x_{t+1})‖ < η`. -/
theorem loaFixedSeq_exists_grad_lt
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ε ρ a αMin η : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hLg : 0 ≤ Lg) (hM : 0 ≤ M) (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t, αMin ≤ αInit t) (hη : 0 < η) :
    ∃ t : ℕ, ‖loaSmoothedGrad gradf g κ ε
      (loaFixedSeq f gradf g κ ε αInit τ ρ a x₀ (t + 1))‖ < η :=
  (((loaFixedSeq_grad_tendsto_zero (τ := τ) (x₀ := x₀) hf hκ hε hLg hM hg_diff hg_lip hg_bd
    hcoer hρ0 hρ1 ha hαMin hαInit).comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds hη)).exists

end InnerLemma

/-! ### Part 3: Chapter 4 Lemma 4 (`lem:phi_decay`) -/

section PhiDecay

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Chapter 4 Lemma 4, single step (`lem:phi_decay`, repaired `+ κ m ε`)**:
`φ_{ε_{t+1}}(x_{t+1}) + κ * m * ε_{t+1} ≤ φ_{ε_t}(x_t) + κ * m * ε_t`. -/
theorem loaIter_phi_add_eps_antitone_step
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hαInit : ∀ t, 0 < αInit t) (t : ℕ) :
    let x := loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    let ε := loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    loaSmoothedObjective f g κ (ε (t + 1)) (x (t + 1)) + κ * (Fintype.card ι : ℝ) * ε (t + 1) ≤
      loaSmoothedObjective f g κ (ε t) (x t) + κ * (Fintype.card ι : ℝ) * ε t := by
  intro x ε
  have hεt := loaEps_pos f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 t
  have hεt1 := loaEps_pos f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 (t + 1)
  have hε_le := loaEps_le_prev f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 hγ1 t
  have hdec : loaSmoothedObjective f g κ (ε t) (x (t + 1)) ≤
      loaSmoothedObjective f g κ (ε t) (x t) :=
    (loaFixedStep_decrease_and_grad_sq_le
      (hasLipschitzGrad_loaSmoothedObjective hf hκ hεt hLg hM hg_diff hg_lip hg_bd)
      (hαInit t) le_rfl hρ0 hρ1 ha (x t)).1
  have hmono := loaSmoothedObjective_add_mono f g hκ hεt1.le hε_le (x (t + 1))
  linarith

/-- **Chapter 4 Lemma 4, cumulative bound (`lem:phi_decay`)**: for all `t`,
`φ_{ε_t}(x_t) + κ * m * ε_t ≤ φ_{ε₀}(x₀) + κ * m * ε₀`. -/
theorem loaIter_phi_add_eps_le
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hαInit : ∀ t, 0 < αInit t) (t : ℕ) :
    let x := loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    let ε := loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    loaSmoothedObjective f g κ (ε t) (x t) + κ * (Fintype.card ι : ℝ) * ε t ≤
      loaSmoothedObjective f g κ ε₀ x₀ + κ * (Fintype.card ι : ℝ) * ε₀ := by
  have hanti : Antitone (fun s ↦
      loaSmoothedObjective f g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ s)
        (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ s) +
      κ * (Fintype.card ι : ℝ) * loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ s) :=
    antitone_nat_of_succ_le (loaIter_phi_add_eps_antitone_step hf hκ hLg hM hg_diff hg_lip hg_bd
      hε₀ hρ0 hρ1 hγ0 hγ1 ha hαInit)
  exact hanti (Nat.zero_le t)

/-- Upper bound on the nonsmooth objective along `loaIter`:
`φ(x_t) ≤ φ_{ε_t}(x_t) + κ * m * ε_t ≤ φ_{ε₀}(x₀) + κ * m * ε₀`. -/
theorem loaObjective_loaState_le
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hαInit : ∀ t, 0 < αInit t) (t : ℕ) :
    loaObjective f g κ (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) ≤
      loaSmoothedObjective f g κ ε₀ x₀ + κ * (Fintype.card ι : ℝ) * ε₀ :=
  (loaObjective_le_loaSmoothedObjective_add f g hκ _ _).trans
    (loaIter_phi_add_eps_le hf hκ hLg hM hg_diff hg_lip hg_bd
      hε₀ hρ0 hρ1 hγ0 hγ1 ha hαInit t)

end PhiDecay

/-! ### Part 4: Chapter 4 Theorem (`theorem a6`), CNN Specialization, and Non-Vacuity Witness -/

section TheoremA6

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem loaIter_eq_fixedSeq_of_not_reduces
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {κ : ℝ} {αInit τ : ℕ → ℝ} {ρ γ a σ ε₀ : ℝ} {x₀ : E} {t₀ k : ℕ}
    (hnred : ∀ j < k, ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t₀ + j)) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t₀ + k) =
        loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀ ∧
      loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t₀ + k) =
        loaFixedSeq f gradf g κ (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀)
          (fun s ↦ αInit (t₀ + s)) (fun s ↦ τ (t₀ + s)) ρ a
          (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀) k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ihε, ihx⟩ := ih fun j hj ↦ hnred j (Nat.lt_succ_of_lt hj)
    have hn := hnred k (Nat.lt_succ_self k)
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, loaEps_succ_of_not_reduces hn, ihε]
    · rw [← Nat.add_assoc, loaState_succ, ihε, ihx, loaFixedSeq_succ]

/-- Starting from any iteration `t₀`, Algorithm 1 eventually satisfies the Line 15 reduction
criterion at some index `t ≥ t₀`. -/
theorem loaIter_exists_next_reduction
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) (t₀ : ℕ) :
    ∃ t : ℕ, t₀ ≤ t ∧ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t := by
  by_contra hnone
  have hnred : ∀ j : ℕ, ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (t₀ + j) :=
    fun j hj ↦ hnone ⟨t₀ + j, Nat.le_add_right t₀ j, hj⟩
  let ε' := loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀
  have hε' : 0 < ε' := loaEps_pos f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 t₀
  have hη : 0 < σ * γ * ε' := by positivity
  obtain ⟨k, hk⟩ := loaFixedSeq_exists_grad_lt (αInit := fun s ↦ αInit (t₀ + s))
    (τ := fun s ↦ τ (t₀ + s)) (x₀ := loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀)
    hf hκ hε' hLg hM hg_diff hg_lip hg_bd hcoer hρ0 hρ1 ha hαMin
    (fun s ↦ hαInit (t₀ + s)) hη
  have hpair_k := loaIter_eq_fixedSeq_of_not_reduces (k := k) fun j _ ↦ hnred j
  have hpair_k1 := loaIter_eq_fixedSeq_of_not_reduces (k := k + 1) fun j _ ↦ hnred j
  exact hnred k (by rw [loaReducesAt_iff, hpair_k.1, Nat.add_assoc, hpair_k1.2]; exact hk)

/-- First reduction index `t ≥ t₀` where `loaReducesAt ... t` holds (returning `t₀` if none
exists). -/
noncomputable def loaNextReduction (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t₀ : ℕ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, t₀ ≤ t ∧ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
    then Nat.find h else t₀

/-- Definitional unfolding of `loaNextReduction`. -/
theorem loaNextReduction_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (t₀ : ℕ) :
    loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀ = by
      classical
      exact if h : ∃ t : ℕ, t₀ ≤ t ∧ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t
        then Nat.find h else t₀ := by rfl

/-- Strictly monotone reduction subsequence `l ↦ t_l` of indices where the smoothing parameter is
reduced in Algorithm 1. -/
noncomputable def loaReductionSubseq (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) : ℕ → ℕ
  | 0 => loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0
  | l + 1 => loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀
      (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l + 1)

/-- Definitional equation for `loaReductionSubseq`. -/
theorem loaReductionSubseq_def (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ =
      Nat.rec (loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0)
        (fun _ tl ↦ loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (tl + 1)) := by
  funext l; induction l with | zero => rfl | succ l ih => simp [loaReductionSubseq, ih]

/-- Initial reduction index `t_0`. -/
@[simp] theorem loaReductionSubseq_zero (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) :
    loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 =
      loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 := by rfl

/-- Recursive reduction index `t_{l+1}`. -/
@[simp] theorem loaReductionSubseq_succ (f : E → ℝ) (gradf : E → E) (g : ι → E → F)
    (κ : ℝ) (αInit τ : ℕ → ℝ) (ρ γ a σ ε₀ : ℝ) (x₀ : E) (l : ℕ) :
    loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (l + 1) =
      loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀
        (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l + 1) := by rfl

private theorem loaNextReduction_spec_of_exists
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {κ : ℝ} {αInit τ : ℕ → ℝ} {ρ γ a σ ε₀ : ℝ} {x₀ : E} {t₀ : ℕ}
    (hex : ∃ t : ℕ, t₀ ≤ t ∧ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t) :
    let t := loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀
    t₀ ≤ t ∧ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t ∧
      ∀ s : ℕ, t₀ ≤ s → s < t → ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ s := by
  classical
  have hdef : loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t₀ = Nat.find hex := by
    rw [loaNextReduction_def]; exact dite_eq_left hex
  rw [hdef]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun s hs0 hlt hred ↦
    Nat.find_min hex hlt ⟨hs0, hred⟩⟩

/-- Strict monotonicity of `loaReductionSubseq`. -/
theorem loaReductionSubseq_strictMono
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) :
    StrictMono (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀) := by
  refine strictMono_nat_of_lt_succ fun l ↦ ?_
  have hle := (loaNextReduction_spec_of_exists
    (loaIter_exists_next_reduction (τ := τ) (x₀ := x₀) hf hκ hLg hM hg_diff hg_lip hg_bd hcoer
      hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit
      (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l + 1))).1
  rw [loaReductionSubseq_succ]; omega

/-- Every index in `loaReductionSubseq` satisfies the reduction criterion `loaReducesAt`. -/
theorem loaReductionSubseq_reducesAt
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) (l : ℕ) :
    loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀
      (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l) := by
  cases l with
  | zero =>
    rw [loaReductionSubseq_zero]
    exact (loaNextReduction_spec_of_exists (loaIter_exists_next_reduction (τ := τ) (x₀ := x₀) hf
      hκ hLg hM hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit 0)).2.1
  | succ l =>
    rw [loaReductionSubseq_succ]
    exact (loaNextReduction_spec_of_exists (loaIter_exists_next_reduction (τ := τ) (x₀ := x₀) hf
      hκ hLg hM hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit
      (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l + 1))).2.1

/-- Exact smoothing parameter `loaEps ... (sub l) = γ ^ l * ε₀` along `loaReductionSubseq`. -/
theorem loaReductionSubseq_eps
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) (l : ℕ) :
    loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀
        (loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l) = γ ^ l * ε₀ := by
  induction l with
  | zero =>
    have hspec := loaNextReduction_spec_of_exists (loaIter_exists_next_reduction (τ := τ)
      (x₀ := x₀) hf hκ hLg hM hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit 0)
    have hnred : ∀ j < loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0,
        ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (0 + j) := fun j hj ↦ by
      rw [zero_add]; rw [loaReductionSubseq_zero] at hj; exact hspec.2.2 j (Nat.zero_le j) hj
    simpa only [zero_add, loaEps_zero, pow_zero, one_mul] using
      (loaIter_eq_fixedSeq_of_not_reduces hnred).1
  | succ l ih =>
    let sub := loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    have hspec := loaNextReduction_spec_of_exists (loaIter_exists_next_reduction (τ := τ)
      (x₀ := x₀) hf hκ hLg hM hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit
      (sub l + 1))
    have hle : sub l + 1 ≤ sub (l + 1) := by
      simpa only [sub, loaReductionSubseq_succ] using hspec.1
    have hnred : ∀ j < sub (l + 1) - (sub l + 1),
        ¬ loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1 + j) := fun j hj ↦ by
      have hj' : sub l + 1 + j <
          loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1) := by
        have hsub : sub (l + 1) =
            loaNextReduction f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1) :=
          loaReductionSubseq_succ f gradf g κ αInit τ ρ γ a σ ε₀ x₀ l
        omega
      exact hspec.2.2 (sub l + 1 + j) (Nat.le_add_right _ j) hj'
    have heq := (loaIter_eq_fixedSeq_of_not_reduces hnred).1
    rw [show sub l + 1 + (sub (l + 1) - (sub l + 1)) = sub (l + 1) by omega] at heq
    have hred_l := loaReductionSubseq_reducesAt (τ := τ) (x₀ := x₀) hf hκ hLg hM hg_diff
      hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit l
    rw [heq, loaEps_succ_of_reduces hred_l, ih, pow_succ', mul_assoc]

/-- Boundedness of the full iterate sequence `loaState` via coercivity (`a4`). -/
theorem loaIter_bounded
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hαInit : ∀ t, 0 < αInit t) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ t : ℕ, loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ t ∈ Metric.closedBall (0 : E) R := by
  obtain ⟨R, hR0, hsub⟩ := exists_bound_of_isCoercive hcoer
    (loaSmoothedObjective f g κ ε₀ x₀ + κ * (Fintype.card ι : ℝ) * ε₀)
  exact ⟨R, hR0, fun t ↦ hsub _ (loaObjective_loaState_le hf hκ hLg hM hg_diff hg_lip hg_bd
    hε₀ hρ0 hρ1 hγ0 hγ1 ha hαInit t)⟩

/-- Boundedness of the reduction subsequence `l ↦ loaState ... (sub l + 1)`. -/
theorem loaReductionSubseq_bounded
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hαInit : ∀ t, 0 < αInit t) :
    let sub := loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    ∃ R : ℝ, 0 ≤ R ∧ ∀ l : ℕ, loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1) ∈
      Metric.closedBall (0 : E) R :=
  let ⟨R, hR0, hbd⟩ := loaIter_bounded (τ := τ) (x₀ := x₀) (σ := σ) hf hκ hLg hM
    hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 hγ1 ha hαInit
  ⟨R, hR0, fun _ ↦ hbd _⟩

/-- **Chapter 4 Main Convergence Theorem (`theorem a6`)**: along the reduction subsequence
`sub l = loaReductionSubseq ... l`, the sequence `l ↦ loaState ... (sub l + 1)` admits at least
one accumulation point, and every accumulation point `xhat` is a Clarke stationary point of
`loaObjective f g κ`: `(0 : E) ∈ clarkeGradSubdiff (loaObjective f g κ) xhat`. -/
theorem loaIter_subseq_clarke_stationary
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F}
    {Lf Lg M κ ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) :
    let sub := loaReductionSubseq f gradf g κ αInit τ ρ γ a σ ε₀ x₀
    (∃ xhat : E, MapClusterPt xhat atTop
        (fun l ↦ loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1))) ∧
      (∀ xhat : E, MapClusterPt xhat atTop
          (fun l ↦ loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub l + 1)) →
        (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) xhat) := by
  intro sub
  obtain ⟨R, _, hbd⟩ := loaReductionSubseq_bounded (τ := τ) (x₀ := x₀) (σ := σ) hf hκ hLg hM
    hg_diff hg_lip hg_bd hcoer hε₀ hρ0 hρ1 hγ0 hγ1.le ha (fun t ↦ hαMin.trans_le (hαInit t))
  obtain ⟨xCluster, _, hxCluster⟩ := exists_mapClusterPt_of_closedBall hbd
  refine ⟨⟨xCluster, hxCluster⟩, fun xhat hxhat ↦ ?_⟩
  obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hxhat.tendsto_subseq
  let u : ℕ → E := fun p ↦ loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub (ψ p) + 1)
  let eps : ℕ → ℝ := fun p ↦ loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ (sub (ψ p))
  have heps_eq : ∀ p, eps p = γ ^ (ψ p) * ε₀ := fun p ↦
    loaReductionSubseq_eps hf hκ hLg hM hg_diff hg_lip hg_bd hcoer
      hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit (ψ p)
  have heps_pos : ∀ p, 0 < eps p := fun p ↦
    loaEps_pos f gradf g κ αInit τ ρ γ a σ ε₀ x₀ hε₀ hγ0 (sub (ψ p))
  have heps_zero : Tendsto eps atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).comp hψ_mono.tendsto_atTop
    have hlim : Tendsto (fun p ↦ γ ^ (ψ p) * ε₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using hpow.mul_const ε₀
    exact hlim.congr fun p ↦ (heps_eq p).symm
  have hgrad_norm_zero :
      Tendsto (fun p ↦ ‖loaSmoothedGrad gradf g κ (eps p) (u p)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ (loaReductionSubseq_reducesAt hf hκ hLg hM hg_diff hg_lip hg_bd hcoer
        hε₀ hρ0 hρ1 hγ0 ha hσ hαMin hαInit (ψ p)).le)
      (by simpa only [mul_zero] using heps_zero.const_mul (σ * γ))
  have hg_fderiv_cont : ∀ j : ι, ContinuousAt (fderiv ℝ (g j)) xhat := fun j ↦ by
    have hlip_j : LipschitzWith (Real.toNNReal Lg) (fderiv ℝ (g j)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal Lg hLg] using hg_lip j x y
    exact hlip_j.continuous.continuousAt
  exact zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad
    hf.hasFDerivAt hf.continuous_grad.continuousAt (fun j z ↦ hg_diff j z) hg_fderiv_cont
    hψ_tend heps_pos heps_zero (tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_norm_zero)

end TheoremA6

section CoerciveBridge

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `f` is coercive and `0 ≤ κ`, then `loaObjective f g κ = f + κ * r` is coercive. -/
theorem isCoercive_loaObjective_of_isCoercive (f : E → ℝ) (g : ι → E → F) {κ : ℝ} (hκ : 0 ≤ κ)
    (hf_coer : VariationalAnalysis.IsCoercive (fun x ↦ (f x : EReal))) :
    VariationalAnalysis.IsCoercive (fun x ↦ (loaObjective f g κ x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hf_coer ⊢
  intro B
  obtain ⟨R, hR⟩ := hf_coer B
  refine ⟨R, fun x hx ↦ (hR x hx).trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  rw [loaObjective_def]; linarith [mul_nonneg hκ (groupL21Reg_nonneg g x)]

end CoerciveBridge

section VanillaCnnAndWitness

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem vanillaCnn_family_regularity [Finite ι] {d_in d_out : ι → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (W_in : ∀ j : ι, E →L[ℝ] EuclideanSpace ℝ (Fin (d_in j)))
    (hidden : ∀ j : ι, CnnHidden (d_in j) (d_out j))
    (W_out : ∀ j : ι, EuclideanSpace ℝ (Fin (d_out j)) →L[ℝ] F) :
    let g := fun j ↦ vanillaCnn δ (W_in j) (hidden j) (W_out j)
    ∃ Lg M : ℝ, 0 ≤ Lg ∧ 0 ≤ M ∧ (∀ j : ι, Differentiable ℝ (g j)) ∧
      (∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M) := by
  classical
  let _ := Fintype.ofFinite ι
  let g := fun j ↦ vanillaCnn δ (W_in j) (hidden j) (W_out j)
  have hreg : ∀ j : ι, ∃ Mj Lj : ℝ, 0 < Mj ∧ 0 ≤ Lj ∧ Differentiable ℝ (g j) ∧
      (∀ x, ‖fderiv ℝ (g j) x‖ ≤ Mj) ∧
      (∀ x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lj * ‖x - y‖) :=
    fun j ↦ vanillaCnn_regularity hδ (W_in j) (hidden j) (W_out j)
  choose M_fn L_fn hM_pos hL_nn hg_diff hg_bd hg_lip using hreg
  exact ⟨∑ j : ι, L_fn j, ∑ j : ι, M_fn j, Finset.sum_nonneg fun j _ ↦ hL_nn j,
    Finset.sum_nonneg fun j _ ↦ (hM_pos j).le, hg_diff,
    fun j x y ↦ (hg_lip j x y).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ hL_nn i) (Finset.mem_univ j)) (norm_nonneg _)),
    fun j x ↦ (hg_bd j x).trans
      (Finset.single_le_sum (fun i _ ↦ (hM_pos i).le) (Finset.mem_univ j))⟩

/-- Specialization of Chapter 4 Theorem (`theorem a6`) to the task-weighted model
`κ = Real.sigmoid ω` and bias-free vanilla CNN regularizer `g j = vanillaCnn δ (W_in j) ...`
with arbitrary per-channel and per-layer hidden widths. -/
theorem loaIter_subseq_clarke_stationary_vanillaCnn
    {d_in d_out : ι → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (W_in : ∀ j : ι, E →L[ℝ] EuclideanSpace ℝ (Fin (d_in j)))
    (hidden : ∀ j : ι, CnnHidden (d_in j) (d_out j))
    (W_out : ∀ j : ι, EuclideanSpace ℝ (Fin (d_out j)) →L[ℝ] F)
    {f : E → ℝ} {gradf : E → E} {Lf ω ρ γ a σ ε₀ αMin : ℝ} {αInit τ : ℕ → ℝ} {x₀ : E}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf)
    (hcoer : VariationalAnalysis.IsCoercive
      (fun x ↦ (loaObjective f (fun j ↦ vanillaCnn δ (W_in j) (hidden j) (W_out j))
        (Real.sigmoid ω) x : EReal)))
    (hε₀ : 0 < ε₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : 0 < a) (hσ : 0 < σ) (hαMin : 0 < αMin) (hαInit : ∀ t, αMin ≤ αInit t) :
    let g := fun j ↦ vanillaCnn δ (W_in j) (hidden j) (W_out j)
    let sub := loaReductionSubseq f gradf g (Real.sigmoid ω) αInit τ ρ γ a σ ε₀ x₀
    (∃ xhat : E, MapClusterPt xhat atTop
        (fun l ↦ loaState f gradf g (Real.sigmoid ω) αInit τ ρ γ a σ ε₀ x₀ (sub l + 1))) ∧
      (∀ xhat : E, MapClusterPt xhat atTop
          (fun l ↦ loaState f gradf g (Real.sigmoid ω) αInit τ ρ γ a σ ε₀ x₀ (sub l + 1)) →
        (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (loaObjective f g (Real.sigmoid ω)) xhat)
          := by
  obtain ⟨Lg, M, hLg, hM, hg_diff, hg_lip, hg_bd⟩ :=
    vanillaCnn_family_regularity hδ W_in hidden W_out
  exact loaIter_subseq_clarke_stationary hf (Real.sigmoid_pos ω).le hLg hM hg_diff hg_lip hg_bd
    hcoer hε₀ hρ0 hρ1 hγ0 hγ1 ha hσ hαMin hαInit

/-- Concrete non-vacuity witness instantiating `loaIter_subseq_clarke_stationary_vanillaCnn`
on `E = ℝ`, `F = ℝ`, `κ = Real.sigmoid 0 = 1 / 2`, a non-constant 3-layer `vanillaCnn`
(two smoothed-ReLU activation layers) with non-uniform hidden widths `1 → 2`, and the coercive
quadratic `f x = (x - 2)² / 2` starting from a non-stationary point `x₀ = 3`. -/
theorem chapter4_convergence_nonvacuous_witness :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let d_in : Fin 1 → ℕ := fun _ ↦ 1
    let d_out : Fin 1 → ℕ := fun _ ↦ 2
    let W_in : ∀ j : Fin 1, ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d_in j)) :=
      fun _ ↦ e.symm.toContinuousLinearMap
    let W_hid : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u 0 else 0)
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let hidden : ∀ j : Fin 1, CnnHidden (d_in j) (d_out j) :=
      fun _ ↦ CnnHidden.cons W_hid CnnHidden.nil
    let W_out : ∀ j : Fin 1, EuclideanSpace ℝ (Fin (d_out j)) →L[ℝ] ℝ :=
      fun _ ↦ PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let g : Fin 1 → ℝ → ℝ := fun j ↦ vanillaCnn 1 (W_in j) (hidden j) (W_out j)
    let f : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 / 2
    let gradf : ℝ → ℝ := fun x ↦ x - 2
    let αInit : ℕ → ℝ := fun _ ↦ 1
    let τ : ℕ → ℝ := fun _ ↦ 1
    let sub := loaReductionSubseq f gradf g (Real.sigmoid 0) αInit τ (1 / 2) (1 / 2) 2 1 1 3
    g 0 1 ≠ g 0 (-1) ∧ loaSmoothedGrad gradf g (Real.sigmoid 0) 1 3 ≠ 0 ∧ StrictMono sub ∧
      (∀ l : ℕ, loaReducesAt f gradf g (Real.sigmoid 0) αInit τ (1 / 2) (1 / 2) 2 1 1 3 (sub l) ∧
        loaEps f gradf g (Real.sigmoid 0) αInit τ (1 / 2) (1 / 2) 2 1 1 3 (sub l) =
          (1 / 2 : ℝ) ^ l * 1) ∧
      (∃ xhat : ℝ, MapClusterPt xhat atTop
          (fun l ↦ loaState f gradf g (Real.sigmoid 0) αInit τ (1 / 2) (1 / 2) 2 1 1 3 (sub l +
            1)) ∧
        (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (loaObjective f g (Real.sigmoid 0)) xhat)
          := by
  intro e d_in d_out W_in W_hid hidden W_out g f gradf αInit τ sub
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradf := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [gradf, Real.norm_eq_abs]⟩
    have hd : HasDerivAt f (gradf x) x := by
      simpa [f, gradf] using (((hasDerivAt_id x).sub_const 2).pow 2).div_const 2
    convert hd.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [gradf]; ring
  have hf_coer : VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (f x : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro M
    refine ⟨2 + max (2 * M) 1, fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    rw [Real.norm_eq_abs] at hx
    have htri : |x| - 2 ≤ |x - 2| := by simpa using abs_sub_abs_le_abs_sub x 2
    have h1 : 1 ≤ |x - 2| := by linarith [le_max_right (2 * M) 1]
    have h2 : max (2 * M) 1 ≤ |x - 2| := by linarith
    have hsq : |x - 2| ≤ (x - 2) ^ 2 := by
      rw [← sq_abs]; exact le_self_pow₀ h1 (by norm_num)
    dsimp only [f]; linarith [le_max_left (2 * M) 1]
  have hcoer := isCoercive_loaObjective_of_isCoercive f g (Real.sigmoid_pos 0).le hf_coer
  have hg_eval (x : ℝ) : g 0 x = smoothRelu 1 (smoothRelu 1 x) := by
    dsimp only [g, W_in, hidden, W_out, W_hid, e]
    rw [vanillaCnn_def, cnnHiddenLayers_cons, cnnHiddenLayers_nil]
    simp [smoothReluVec_apply]
  have hg_diff : g 0 1 ≠ g 0 (-1) := by
    have hsr1 : smoothRelu 1 1 = 1 := smoothRelu_of_ge zero_lt_one le_rfl
    have hsrm1 : smoothRelu 1 (-1) = 0 := smoothRelu_of_le_neg (by norm_num)
    have hsr0 : smoothRelu 1 0 = 1 / 4 := by
      rw [smoothRelu_of_mem_Ioo (by norm_num) (by norm_num)]; norm_num
    rw [hg_eval 1, hg_eval (-1), hsr1, hsr1, hsrm1, hsr0]; norm_num
  have hgrad_ne : loaSmoothedGrad gradf g (Real.sigmoid 0) 1 3 ≠ 0 := by
    have hsr3 : smoothRelu 1 3 = 3 := smoothRelu_of_ge zero_lt_one (by norm_num)
    have hg0_val : g 0 3 = 3 := by rw [hg_eval 3, hsr3, hsr3]
    have hderiv3 : HasDerivAt (g 0) 1 3 := by
      refine (hasDerivAt_id 3).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3)] with y hy
      rw [hg_eval y, smoothRelu_of_ge zero_lt_one hy.le, smoothRelu_of_ge zero_lt_one hy.le]; rfl
    have hfderiv3 : fderiv ℝ (g 0) 3 = ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_; rw [hderiv3.hasFDerivAt.fderiv]; simp
    have hpos : 0 < loaSmoothedGrad gradf g (Real.sigmoid 0) 1 3 := by
      rw [loaSmoothedGrad_def, smoothedRegGrad_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hfderiv3,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smoothedUnitVec_def,
        Optimization.smoothedNorm_def, hg0_val]
      have h1 : 0 < Real.sqrt (1 ^ 2 + ‖(3 : ℝ)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsig : 0 < Real.sigmoid 0 := Real.sigmoid_pos 0
      dsimp only [gradf]; positivity
    exact hpos.ne'
  obtain ⟨Lg, M, hLg, hM, hg_diff', hg_lip, hg_bd⟩ :=
    vanillaCnn_family_regularity zero_lt_one W_in hidden W_out
  obtain ⟨⟨xhat, hxhat⟩, hstat⟩ := loaIter_subseq_clarke_stationary_vanillaCnn
    (ω := 0) (ρ := 1 / 2) (γ := 1 / 2) (a := 2) (σ := 1) (ε₀ := 1) (τ := τ) (x₀ := 3)
    (αMin := 1) zero_lt_one W_in hidden W_out hf_lip hcoer zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one (fun _ ↦ le_rfl)
  refine ⟨hg_diff, hgrad_ne, ?_, fun l ↦ ⟨?_, ?_⟩, ⟨xhat, hxhat, hstat xhat hxhat⟩⟩
  · exact loaReductionSubseq_strictMono (ρ := 1 / 2) (γ := 1 / 2) (a := 2) (σ := 1) (ε₀ := 1)
      (τ := τ) (x₀ := 3) (αMin := 1) hf_lip (Real.sigmoid_pos 0).le hLg hM hg_diff' hg_lip hg_bd
      hcoer zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
      zero_lt_one (fun _ ↦ le_rfl)
  · exact loaReductionSubseq_reducesAt hf_lip (Real.sigmoid_pos 0).le hLg hM hg_diff' hg_lip hg_bd
      hcoer zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
      zero_lt_one (fun _ ↦ le_rfl) l
  · exact loaReductionSubseq_eps hf_lip (Real.sigmoid_pos 0).le hLg hM hg_diff' hg_lip hg_bd hcoer
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one
      (fun _ ↦ le_rfl) l

end VanillaCnnAndWitness

end Papers.arxiv_2303_01515
