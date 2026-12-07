module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v3), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import «Papers».arxiv_2310_17285.Optimality
public import «Papers».arxiv_2310_17285.PartialTaylor

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Successive Mixed-Integer Linearization Algorithm and Descent Properties (`arXiv:2310.17285v3`)

This module formalizes Algorithm 1 (`\label{alg:SMIL}`) and its foundational well-definedness,
nonmonotone descent, and asymptotic properties from Section 3 of Alberto De Marchi, *Mixed-integer
linearity in nonlinear optimization: a trust region approach* (`arXiv:2310.17285v3`):

- Trust-region radius update rules `IsThreeBranchRadiusUpdate` and `IsValidRadiusUpdate`
  (`\eqref{eq:TRupdate}`), single-step termination `IsTerminationStep`, backtracking trial steps
  `IsBacktrackStep`, and accepted outer steps `IsAcceptedStep` for `\label{alg:SMIL}`.
- Well-definedness of each outer iteration (`merit_ge_obj_of_acceptedStep` for
  `\eqref{eq:lowerBoundMerit}`, `exists_backtrack_stop_forall_sol`, and
  `exists_termination_or_acceptedStep` for Lemma `\label{lem:welldefinedness}`).
- Infinite SMIL trajectories `IsSMILTrajectory` and nonmonotone descent properties
  (`IsSMILTrajectory.critMeasure_nonneg`, `IsSMILTrajectory.merit_sandwich`,
  `IsSMILTrajectory.antitone_merit`, `IsSMILTrajectory.mem_feasible`,
  `IsSMILTrajectory.obj_le_merit`, `IsSMILTrajectory.obj_le_initial` for Lemma
  `\label{lem:descentBehavior}`).
- Asymptotic convergence of objective and merit values and summability of criticality measures
  (`IsSMILTrajectory.tendsto_merit_and_obj`, `IsSMILTrajectory.summable_critMeasure`,
  `IsSMILTrajectory.tendsto_critMeasure_zero` for Lemma `\label{lem:MILasymptotics}`).

## Main declarations

- `Papers.«arxiv-2310.17285».IsThreeBranchRadiusUpdate`,
  `Papers.«arxiv-2310.17285».IsValidRadiusUpdate`,
  `Papers.«arxiv-2310.17285».IsTerminationStep`,
  `Papers.«arxiv-2310.17285».IsBacktrackStep`,
  `Papers.«arxiv-2310.17285».IsAcceptedStep`.
- `Papers.«arxiv-2310.17285».merit_ge_obj_of_acceptedStep`,
  `Papers.«arxiv-2310.17285».exists_backtrack_stop_forall_sol`,
  `Papers.«arxiv-2310.17285».exists_termination_or_acceptedStep`.
- `Papers.«arxiv-2310.17285».IsSMILTrajectory`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.critMeasure_nonneg`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.merit_sandwich`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.antitone_merit`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.mem_feasible`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.obj_le_merit`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.obj_le_initial`.
- `Papers.«arxiv-2310.17285».IsSMILTrajectory.tendsto_merit_and_obj`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.summable_critMeasure`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.tendsto_critMeasure_zero`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v3`), Section 3:
- Algorithm `\label{alg:SMIL}` and Equation `\eqref{eq:TRupdate}`:
  `IsThreeBranchRadiusUpdate`, `IsValidRadiusUpdate`, `IsTerminationStep`, `IsBacktrackStep`,
  `IsAcceptedStep`.
- Lemma `\label{lem:welldefinedness}` and Equation `\eqref{eq:lowerBoundMerit}`:
  `merit_ge_obj_of_acceptedStep`, `exists_backtrack_stop_forall_sol`,
  `exists_termination_or_acceptedStep`.
- Lemma `\label{lem:descentBehavior}` and Equation `\eqref{eq:descentBehavior}`:
  `IsSMILTrajectory`, `IsSMILTrajectory.critMeasure_nonneg`, `IsSMILTrajectory.merit_sandwich`,
  `IsSMILTrajectory.antitone_merit`, `IsSMILTrajectory.mem_feasible`,
  `IsSMILTrajectory.obj_le_merit`, `IsSMILTrajectory.obj_le_initial`.
- Lemma `\label{lem:MILasymptotics}`:
  `IsSMILTrajectory.tendsto_merit_and_obj`, `IsSMILTrajectory.summable_critMeasure`,
  `IsSMILTrajectory.tendsto_critMeasure_zero`.

## Formalization notes

None in this module; see `Papers/arxiv-2310.17285/README.md` (`## Formalization Notes`) for
compiled-source notes on other sections.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Algorithm 1 (`alg:SMIL`) trust-region radius update and step predicates -/

section AlgorithmSteps

variable {n : ℕ} {I : Finset (Fin n)}

/-- Classical three-branch trust-region radius update rule in `\eqref{eq:TRupdate}`:
shrink by `κ` if `ρk < ϱ₁`, keep `Δk` if `ϱ₁ ≤ ρk < ϱ₂`, or expand by `1 / κ` if `ϱ₂ ≤ ρk`,
with `ϱ ≤ ϱ₁ < ϱ₂ < 1`. -/
@[expose] def IsThreeBranchRadiusUpdate (ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext : ℝ) : Prop :=
  ϱ ≤ ϱ₁ ∧ ϱ₁ < ϱ₂ ∧ ϱ₂ < 1 ∧
    ((ρk < ϱ₁ ∧ Δnext = κ * Δk) ∨
      (ϱ₁ ≤ ρk ∧ ρk < ϱ₂ ∧ Δnext = Δk) ∨
      (ϱ₂ ≤ ρk ∧ Δnext = Δk / κ))

/-- Definitional unfolding of `IsThreeBranchRadiusUpdate`. -/
theorem isThreeBranchRadiusUpdate_def (ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext : ℝ) :
    IsThreeBranchRadiusUpdate ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext ↔
      ϱ ≤ ϱ₁ ∧ ϱ₁ < ϱ₂ ∧ ϱ₂ < 1 ∧
        ((ρk < ϱ₁ ∧ Δnext = κ * Δk) ∨
          (ϱ₁ ≤ ρk ∧ ρk < ϱ₂ ∧ Δnext = Δk) ∨
          (ϱ₂ ≤ ρk ∧ Δnext = Δk / κ)) := Iff.rfl

/-- Logical characterization of `IsThreeBranchRadiusUpdate`. -/
@[simp, grind =]
theorem isThreeBranchRadiusUpdate_iff {ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext : ℝ} :
    IsThreeBranchRadiusUpdate ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext ↔
      ϱ ≤ ϱ₁ ∧ ϱ₁ < ϱ₂ ∧ ϱ₂ < 1 ∧
        ((ρk < ϱ₁ ∧ Δnext = κ * Δk) ∨
          (ϱ₁ ≤ ρk ∧ ρk < ϱ₂ ∧ Δnext = Δk) ∨
          (ϱ₂ ≤ ρk ∧ Δnext = Δk / κ)) := Iff.rfl

/-- Valid trust-region radius update `\eqref{eq:TRupdate}` at `step:SMIL:radiusUpdate`:
either a three-branch trust-region update or a reset into `[Δmin, Δmax]` with
`0 < Δmin ≤ Δmax`. -/
@[expose] def IsValidRadiusUpdate (ϱ κ Δk ρk Δnext : ℝ) : Prop :=
  (∃ ϱ₁ ϱ₂, IsThreeBranchRadiusUpdate ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext) ∨
    (∃ Δmin Δmax, 0 < Δmin ∧ Δmin ≤ Δmax ∧ Δnext ∈ Set.Icc Δmin Δmax)

/-- Definitional unfolding of `IsValidRadiusUpdate`. -/
theorem isValidRadiusUpdate_def (ϱ κ Δk ρk Δnext : ℝ) :
    IsValidRadiusUpdate ϱ κ Δk ρk Δnext ↔
      (∃ ϱ₁ ϱ₂, IsThreeBranchRadiusUpdate ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext) ∨
        (∃ Δmin Δmax, 0 < Δmin ∧ Δmin ≤ Δmax ∧ Δnext ∈ Set.Icc Δmin Δmax) := Iff.rfl

/-- Logical characterization of `IsValidRadiusUpdate`. -/
@[simp, grind =]
theorem isValidRadiusUpdate_iff {ϱ κ Δk ρk Δnext : ℝ} :
    IsValidRadiusUpdate ϱ κ Δk ρk Δnext ↔
      (∃ ϱ₁ ϱ₂, IsThreeBranchRadiusUpdate ϱ κ ϱ₁ ϱ₂ Δk ρk Δnext) ∨
        (∃ Δmin Δmax, 0 < Δmin ∧ Δmin ≤ Δmax ∧ Δnext ∈ Set.Icc Δmin Δmax) := Iff.rfl

/-- Positivity of the updated trust-region radius under `IsValidRadiusUpdate` when `0 < κ` and
`0 < Δk`. -/
theorem IsValidRadiusUpdate.pos {ϱ κ Δk ρk Δnext : ℝ}
    (hκ : 0 < κ) (hΔk : 0 < Δk) (hupd : IsValidRadiusUpdate ϱ κ Δk ρk Δnext) :
    0 < Δnext := by
  rcases hupd with ⟨ϱ₁, ϱ₂, _, _, _, hbr⟩ | ⟨Δmin, Δmax, hmin, _, hmem⟩
  · rcases hbr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact mul_pos hκ hΔk
    · exact hΔk
    · exact div_pos hΔk hκ
  · exact hmin.trans_le hmem.1

/-- Termination trial step (`step:SMIL:termination`) of Algorithm 1: `xtrial` solves the
linearized trust-region subproblem at `(xk, Δk)` and the predicted linearized reduction
`Ψk = ⟪gradient f xk, xk - xtrial⟫_ℝ` satisfies `Ψk ≤ ε`. -/
@[expose] def IsTerminationStep (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ)
    (xtrial : EuclideanSpace ℝ (Fin n)) (Ψk : ℝ) : Prop :=
  IsSubproblemSol p X f xk Δk xtrial ∧
    Ψk = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
    Ψk ≤ ε

/-- Definitional unfolding of `IsTerminationStep`. -/
theorem isTerminationStep_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ)
    (xtrial : EuclideanSpace ℝ (Fin n)) (Ψk : ℝ) :
    IsTerminationStep p X f ε xk Δk xtrial Ψk ↔
      IsSubproblemSol p X f xk Δk xtrial ∧
        Ψk = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
        Ψk ≤ ε := Iff.rfl

/-- Logical characterization of `IsTerminationStep`. -/
@[simp, grind =]
theorem isTerminationStep_iff {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ}
    {xtrial : EuclideanSpace ℝ (Fin n)} {Ψk : ℝ} :
    IsTerminationStep p X f ε xk Δk xtrial Ψk ↔
      IsSubproblemSol p X f xk Δk xtrial ∧
        Ψk = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
        Ψk ≤ ε := Iff.rfl

/-- A termination step on `mixedIntSet Pbar I` with `0 < ε` and `0 < Δk` certifies
`IsEpsDeltaCritical`. -/
theorem IsTerminationStep.isEpsDeltaCritical {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε Δk Ψk : ℝ}
    {xk xtrial : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ mixedIntSet Pbar I)
    (hε : 0 < ε) (hΔk : 0 < Δk)
    (hterm : IsTerminationStep p (mixedIntSet Pbar I) f ε xk Δk xtrial Ψk) :
    IsEpsDeltaCritical p (mixedIntSet Pbar I) f ε Δk xk := by
  obtain ⟨hsol, hΨ, hle⟩ := hterm
  have hcrit := ((isSubproblemSol_iff_critMeasure_eq hPbar hbdd).mp hsol).2
  exact ⟨hxk, hε, hΔk, hcrit ▸ hΨ ▸ hle⟩

/-- Rejected backtracking trial step (`step:SMIL:suffreduction` and `step:SMIL:backtrack`) of
Algorithm 1: `ε < Ψj`, sufficient decrease fails (`aj < ϱ * Ψj`), and the trial radius is
contracted via `Δnext = κ * Δj`. -/
@[expose] def IsBacktrackStep (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (mk Δj : ℝ)
    (xtrial : EuclideanSpace ℝ (Fin n)) (Ψj aj Δnext : ℝ) : Prop :=
  IsSubproblemSol p X f xk Δj xtrial ∧
    Ψj = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
    aj = mk - f xtrial ∧
    ε < Ψj ∧
    aj < ϱ * Ψj ∧
    Δnext = κ * Δj

/-- Definitional unfolding of `IsBacktrackStep`. -/
theorem isBacktrackStep_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (mk Δj : ℝ)
    (xtrial : EuclideanSpace ℝ (Fin n)) (Ψj aj Δnext : ℝ) :
    IsBacktrackStep p X f ϱ κ ε xk mk Δj xtrial Ψj aj Δnext ↔
      IsSubproblemSol p X f xk Δj xtrial ∧
        Ψj = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
        aj = mk - f xtrial ∧
        ε < Ψj ∧
        aj < ϱ * Ψj ∧
        Δnext = κ * Δj := Iff.rfl

/-- Logical characterization of `IsBacktrackStep`. -/
@[simp, grind =]
theorem isBacktrackStep_iff {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ ε : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {mk Δj : ℝ}
    {xtrial : EuclideanSpace ℝ (Fin n)} {Ψj aj Δnext : ℝ} :
    IsBacktrackStep p X f ϱ κ ε xk mk Δj xtrial Ψj aj Δnext ↔
      IsSubproblemSol p X f xk Δj xtrial ∧
        Ψj = ⟪gradient f xk, xk - xtrial⟫_ℝ ∧
        aj = mk - f xtrial ∧
        ε < Ψj ∧
        aj < ϱ * Ψj ∧
        Δnext = κ * Δj := Iff.rfl

/-- Accepted outer iteration `k` of Algorithm 1 (`\label{alg:SMIL}`) after `j` backtracking
contractions (`Δacc = κ ^ j * Δinit`), when termination (`Ψk ≤ ε`) does not trigger and
sufficient decrease (`ϱ * Ψk ≤ ak`) holds, updating the merit value (`step:SMIL:meritUpdate`) and
next initial trust-region radius (`step:SMIL:radiusUpdate`). -/
@[expose] def IsAcceptedStep (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (mk Δinit : ℝ)
    (xnext : EuclideanSpace ℝ (Fin n)) (mnext Δacc Ψk ak Δnext : ℝ) : Prop :=
  (∃ j : ℕ, Δacc = κ ^ j * Δinit) ∧
    IsSubproblemSol p X f xk Δacc xnext ∧
    Ψk = ⟪gradient f xk, xk - xnext⟫_ℝ ∧
    ak = mk - f xnext ∧
    ε < Ψk ∧
    ϱ * Ψk ≤ ak ∧
    mnext = (1 - κm) * mk + κm * f xnext ∧
    IsValidRadiusUpdate ϱ κ Δacc (ak / Ψk) Δnext

/-- Definitional unfolding of `IsAcceptedStep`. -/
theorem isAcceptedStep_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ε : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (mk Δinit : ℝ)
    (xnext : EuclideanSpace ℝ (Fin n)) (mnext Δacc Ψk ak Δnext : ℝ) :
    IsAcceptedStep p X f ϱ κ κm ε xk mk Δinit xnext mnext Δacc Ψk ak Δnext ↔
      (∃ j : ℕ, Δacc = κ ^ j * Δinit) ∧
        IsSubproblemSol p X f xk Δacc xnext ∧
        Ψk = ⟪gradient f xk, xk - xnext⟫_ℝ ∧
        ak = mk - f xnext ∧
        ε < Ψk ∧
        ϱ * Ψk ≤ ak ∧
        mnext = (1 - κm) * mk + κm * f xnext ∧
        IsValidRadiusUpdate ϱ κ Δacc (ak / Ψk) Δnext := Iff.rfl

/-- Logical characterization of `IsAcceptedStep`. -/
@[simp, grind =]
theorem isAcceptedStep_iff {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {mk Δinit : ℝ}
    {xnext : EuclideanSpace ℝ (Fin n)} {mnext Δacc Ψk ak Δnext : ℝ} :
    IsAcceptedStep p X f ϱ κ κm ε xk mk Δinit xnext mnext Δacc Ψk ak Δnext ↔
      (∃ j : ℕ, Δacc = κ ^ j * Δinit) ∧
        IsSubproblemSol p X f xk Δacc xnext ∧
        Ψk = ⟪gradient f xk, xk - xnext⟫_ℝ ∧
        ak = mk - f xnext ∧
        ε < Ψk ∧
        ϱ * Ψk ≤ ak ∧
        mnext = (1 - κm) * mk + κm * f xnext ∧
        IsValidRadiusUpdate ϱ κ Δacc (ak / Ψk) Δnext := Iff.rfl

/-- Nonnegativity of `Ψk` in an accepted step whenever `xk ∈ X`. -/
theorem IsAcceptedStep.critMeasure_nonneg {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {xk xnext : EuclideanSpace ℝ (Fin n)} {mk Δinit mnext Δacc Ψk ak Δnext : ℝ}
    (hxk : xk ∈ X)
    (hstep : IsAcceptedStep p X f ϱ κ κm ε xk mk Δinit xnext mnext Δacc Ψk ak Δnext) :
    0 ≤ Ψk := by
  obtain ⟨_, ⟨hxnext_mem, hmin⟩, hΨ, _, _, _, _, _⟩ := hstep
  have hΔacc : 0 ≤ Δacc := (p.nonneg (xnext - xk)).trans hxnext_mem.2
  have hle := hmin xk ⟨hxk, self_mem_plClosedBall hΔacc⟩
  rw [hΨ, inner_sub_right]
  linarith

end AlgorithmSteps

/-! ### Well-definedness of outer iterations (Lemma `lem:welldefinedness`) -/

section WellDefinedness

variable {n : ℕ} {I : Finset (Fin n)}

/-- Lower bound `\eqref{eq:lowerBoundMerit}` on the updated merit value at any accepted step:
`f xnext + (1 - κm) * ϱ * Ψk ≤ mnext` and `f xnext ≤ mnext` when `0 < ϱ`, `0 < κm`, `κm ≤ 1`,
and `0 ≤ Ψk`. -/
theorem merit_ge_obj_of_acceptedStep {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {xk xnext : EuclideanSpace ℝ (Fin n)} {mk Δinit mnext Δacc Ψk ak Δnext : ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1) (hΨ : 0 ≤ Ψk)
    (hstep : IsAcceptedStep p X f ϱ κ κm ε xk mk Δinit xnext mnext Δacc Ψk ak Δnext) :
    f xnext + (1 - κm) * ϱ * Ψk ≤ mnext ∧ f xnext ≤ mnext := by
  obtain ⟨_, _, _, hak, _, hsuff, hmnext, _⟩ := hstep
  have h1m : 0 ≤ 1 - κm := sub_nonneg.mpr hκm1
  have hmk : f xnext + ϱ * Ψk ≤ mk := by linarith
  have hlow : f xnext + (1 - κm) * ϱ * Ψk ≤ mnext := by
    calc f xnext + (1 - κm) * ϱ * Ψk
        = (1 - κm) * (f xnext + ϱ * Ψk) + κm * f xnext := by ring
      _ ≤ (1 - κm) * mk + κm * f xnext := by nlinarith
      _ = mnext := hmnext.symm
  have hrem : 0 ≤ (1 - κm) * ϱ * Ψk := mul_nonneg (mul_nonneg h1m hϱ.le) hΨ
  exact ⟨hlow, by linarith⟩

/-- Lemma `\label{lem:welldefinedness}` (universal-minimizer form): from any feasible iterate
`xk` with `f xk ≤ mk` and `0 < Δinit`, there exists `j : ℕ` such that at radius
`Δj = κ ^ j * Δinit` either termination holds (`critMeasure ≤ ε`) or EVERY linearized
subproblem solution `xnext` violates the backtracking condition (`ϱ * Ψk ≤ mk - f xnext`). -/
theorem exists_backtrack_stop_forall_sol
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ ε : ℝ}
    (hϱ1 : ϱ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε : 0 ≤ ε)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ mixedIntSet Pbar I)
    {mk Δinit : ℝ} (hmk : f xk ≤ mk) (hΔinit : 0 < Δinit) :
    ∃ j : ℕ,
      critMeasure p (mixedIntSet Pbar I) f xk (κ ^ j * Δinit) ≤ ε ∨
        ∀ xnext : EuclideanSpace ℝ (Fin n),
          IsSubproblemSol p (mixedIntSet Pbar I) f xk (κ ^ j * Δinit) xnext →
            ϱ * ⟪gradient f xk, xk - xnext⟫_ℝ ≤ mk - f xnext := by
  let X := mixedIntSet Pbar I
  have htend_rad : Tendsto (fun j : ℕ ↦ κ ^ j * Δinit) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).mul_const Δinit
  by_cases hcrit : IsCritical p X f xk
  · obtain ⟨Δbar, hΔbar, hΔcrit⟩ := hcrit
    obtain ⟨j, hj⟩ := eventually_atTop.mp (htend_rad.eventually (gt_mem_nhds hΔbar))
    have hΔj_pos : 0 < κ ^ j * Δinit := mul_pos (pow_pos hκ0 j) hΔinit
    have hΔj_crit := hΔcrit.of_le hPbar_closed hbdd hΔj_pos (hj j le_rfl).le
    exact ⟨j, Or.inl (hΔj_crit.2.2 ▸ hε)⟩
  · obtain ⟨δbar, hδbar, hsand⟩ :=
      exists_pos_critMeasure_sandwich hPbar_closed hPbar_conv hbdd p f hxk hcrit
    let δk : ℝ := min δbar Δinit
    have hδk_pos : 0 < δk := lt_min hδbar hΔinit
    have hδk_mem : δk ∈ Set.Ioc 0 δbar := ⟨hδk_pos, min_le_left _ _⟩
    have hδk_le_init : δk ≤ Δinit := min_le_right _ _
    let ψδ : ℝ := critMeasure p X f xk δk
    have hψδ_pos : 0 < ψδ := (hsand δk hδk_mem δk ⟨hδk_pos.le, le_rfl⟩).1
    let S : Set (EuclideanSpace ℝ (Fin n)) := X ∩ plClosedBall p xk Δinit
    have hS_bdd : Bornology.IsBounded S :=
      (isCompact_mixedIntSet_inter_plClosedBall hPbar_closed hbdd p xk Δinit).isBounded
    obtain ⟨Lk, hLk_pos, hTaylor⟩ := exists_pos_partialLip_bound hC1 hlin hS_bdd
    obtain ⟨cPL, hcPL_pos, hcPL⟩ := p.exists_pos_realInfNorm_le
    let thresh : ℝ := min δk ((2 * (1 - ϱ) / cPL ^ 2) * (ψδ / (Lk * δk)))
    have hthresh_pos : 0 < thresh := by
      have h1ϱ : 0 < 1 - ϱ := sub_pos.mpr hϱ1
      have hfac1 : 0 < 2 * (1 - ϱ) / cPL ^ 2 := div_pos (by linarith) (sq_pos_of_pos hcPL_pos)
      have hfac2 : 0 < ψδ / (Lk * δk) := div_pos hψδ_pos (mul_pos hLk_pos hδk_pos)
      exact lt_min hδk_pos (mul_pos hfac1 hfac2)
    obtain ⟨j, hj⟩ := eventually_atTop.mp (htend_rad.eventually (gt_mem_nhds hthresh_pos))
    let Δj : ℝ := κ ^ j * Δinit
    have hΔj_pos : 0 < Δj := mul_pos (pow_pos hκ0 j) hΔinit
    have hΔj_lt : Δj < thresh := hj j le_rfl
    have hΔj_le_δk : Δj ≤ δk := hΔj_lt.le.trans (min_le_left _ _)
    have hΔj_le_init : Δj ≤ Δinit := hΔj_le_δk.trans hδk_le_init
    have hΔj_le_bd : Δj ≤ (2 * (1 - ϱ) / cPL ^ 2) * (ψδ / (Lk * δk)) :=
      hΔj_lt.le.trans (min_le_right _ _)
    refine ⟨j, Or.inr fun xnext hsol ↦ ?_⟩
    obtain ⟨hxnext_ball, hΨ_eq⟩ := (isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol
    let Ψk : ℝ := ⟪gradient f xk, xk - xnext⟫_ℝ
    have hxk_S : xk ∈ S := ⟨hxk, self_mem_plClosedBall hΔinit.le⟩
    have hxnext_S : xnext ∈ S := ⟨hxnext_ball.1, plClosedBall_mono hΔj_le_init hxnext_ball.2⟩
    have hsand_j : (Δj / δk) * ψδ ≤ Ψk := by
      dsimp [Ψk]
      rw [hΨ_eq]
      exact (hsand δk hδk_mem Δj ⟨hΔj_pos.le, hΔj_le_δk⟩).2.1
    have hinf_le : realInfNorm I (xnext - xk) ≤ cPL * Δj :=
      (hcPL (xnext - xk)).trans (mul_le_mul_of_nonneg_left hxnext_ball.2 hcPL_pos.le)
    have hquad_le : (Lk / 2) * (realInfNorm I (xnext - xk)) ^ 2 ≤ (1 - ϱ) * Ψk := by
      have hsq : (realInfNorm I (xnext - xk)) ^ 2 ≤ cPL ^ 2 * Δj ^ 2 := by
        have h1 := sq_le_sq₀ (realInfNorm_nonneg I (xnext - xk))
          (mul_nonneg hcPL_pos.le hΔj_pos.le) |>.mpr hinf_le
        linarith [show (cPL * Δj) ^ 2 = cPL ^ 2 * Δj ^ 2 by ring]
      have hclear1 : Δj * (cPL ^ 2 * (Lk * δk)) ≤ 2 * (1 - ϱ) * ψδ := by
        have hdiv :
            (2 * (1 - ϱ) / cPL ^ 2) * (ψδ / (Lk * δk)) =
              (2 * (1 - ϱ) * ψδ) / (cPL ^ 2 * (Lk * δk)) := by ring
        rw [hdiv] at hΔj_le_bd
        exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hcPL_pos)
          (mul_pos hLk_pos hδk_pos))).mp hΔj_le_bd
      have hclear2 : Δj * ψδ ≤ Ψk * δk :=
        (div_le_iff₀ hδk_pos).mp (by simpa [div_mul_eq_mul_div] using hsand_j)
      have h1ϱ : 0 ≤ 1 - ϱ := sub_nonneg.mpr (hϱ1.le)
      have hmul_δk : (Lk * cPL ^ 2 * Δj ^ 2) * δk ≤ (2 * (1 - ϱ) * Ψk) * δk := by
        calc (Lk * cPL ^ 2 * Δj ^ 2) * δk
            = Δj * (Δj * (cPL ^ 2 * (Lk * δk))) := by ring
          _ ≤ Δj * (2 * (1 - ϱ) * ψδ) :=
              mul_le_mul_of_nonneg_left hclear1 hΔj_pos.le
          _ = 2 * (1 - ϱ) * (Δj * ψδ) := by ring
          _ ≤ 2 * (1 - ϱ) * (Ψk * δk) :=
              mul_le_mul_of_nonneg_left hclear2 (by linarith)
          _ = (2 * (1 - ϱ) * Ψk) * δk := by ring
      have hcancel : Lk * cPL ^ 2 * Δj ^ 2 ≤ 2 * (1 - ϱ) * Ψk :=
        le_of_mul_le_mul_right hmul_δk hδk_pos
      nlinarith
    have hTaylor_xk := hTaylor xk hxk_S xnext hxnext_S
    have hinner_neg : ⟪gradient f xk, xnext - xk⟫_ℝ = -Ψk := by
      have hsub : xnext - xk = -(xk - xnext) := (neg_sub xk xnext).symm
      rw [hsub, inner_neg_right]
    dsimp [Ψk] at hquad_le hinner_neg ⊢
    linarith

/-- Lemma `\label{lem:welldefinedness}`: under closedness and convexity of `Pbar`,
`IsC1LocLipGrad f`, `IsLinearInIntVars I f`, and `HasBoundedIntVars I (mixedIntSet Pbar I)`,
from any feasible iterate `xk` with `f xk ≤ mk` and `0 < Δinit`, finitely many backtracking
contractions `Δj = κ ^ j * Δinit` reach either termination (`critMeasure ≤ ε`) or an accepted
step (`IsAcceptedStep`). -/
theorem exists_termination_or_acceptedStep
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm ε : ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1) (hε : 0 ≤ ε)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ mixedIntSet Pbar I)
    {mk Δinit : ℝ} (hmk : f xk ≤ mk) (hΔinit : 0 < Δinit) :
    ∃ j : ℕ,
      critMeasure p (mixedIntSet Pbar I) f xk (κ ^ j * Δinit) ≤ ε ∨
        ∃ xnext mnext Ψk ak Δnext,
          IsAcceptedStep p (mixedIntSet Pbar I) f ϱ κ κm ε
            xk mk Δinit xnext mnext (κ ^ j * Δinit) Ψk ak Δnext ∧
          f xnext ≤ mnext := by
  obtain ⟨j, hj⟩ := exists_backtrack_stop_forall_sol hPbar_closed hPbar_conv hC1 hlin hbdd
    hϱ1 hκ0 hκ1 hε hxk hmk hΔinit
  refine ⟨j, ?_⟩
  by_cases hterm : critMeasure p (mixedIntSet Pbar I) f xk (κ ^ j * Δinit) ≤ ε
  · exact Or.inl hterm
  · push Not at hterm
    have hall := hj.resolve_left (not_le.mpr hterm)
    let Δj : ℝ := κ ^ j * Δinit
    have hΔj_pos : 0 < Δj := mul_pos (pow_pos hκ0 j) hΔinit
    obtain ⟨xnext, hsol⟩ := exists_isSubproblemSol hPbar_closed hbdd p f hxk hΔj_pos.le
    obtain ⟨_, hΨ_eq⟩ := (isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol
    let Ψk : ℝ := ⟪gradient f xk, xk - xnext⟫_ℝ
    let ak : ℝ := mk - f xnext
    let mnext : ℝ := (1 - κm) * mk + κm * f xnext
    have hΨ_gt : ε < Ψk := by dsimp [Ψk]; rw [hΨ_eq]; exact hterm
    have hΨ_pos : 0 < Ψk := hε.trans_lt hΨ_gt
    have hsuff : ϱ * Ψk ≤ ak := hall xnext hsol
    have hacc :
        IsAcceptedStep p (mixedIntSet Pbar I) f ϱ κ κm ε
          xk mk Δinit xnext mnext Δj Ψk ak Δj :=
      ⟨⟨j, rfl⟩, hsol, rfl, rfl, hΨ_gt, hsuff, rfl,
        Or.inr ⟨Δj, Δj, hΔj_pos, le_rfl, Set.left_mem_Icc.mpr le_rfl⟩⟩
    exact Or.inr ⟨xnext, mnext, Ψk, ak, Δj, hacc,
      (merit_ge_obj_of_acceptedStep hϱ0 hκm0 hκm1 hΨ_pos.le hacc).2⟩

end WellDefinedness

/-! ### Infinite SMIL trajectory and descent behavior (Lemma `lem:descentBehavior`) -/

section DescentBehavior

variable {n : ℕ} {I : Finset (Fin n)}

/-- An infinite sequence of iterates `(x, m, Δinit, Δacc, Ψ, a)` generated by Algorithm 1
(`\label{alg:SMIL}`) without triggering termination: `x 0 ∈ X`, `m 0 = f (x 0)`, `0 < Δinit 0`,
and every step `k` satisfies `IsAcceptedStep`. -/
@[expose] def IsSMILTrajectory (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ) : Prop :=
  x 0 ∈ X ∧
    m 0 = f (x 0) ∧
    0 < Δinit 0 ∧
    ∀ k : ℕ, IsAcceptedStep p X f ϱ κ κm ε
      (x k) (m k) (Δinit k) (x (k + 1)) (m (k + 1)) (Δacc k) (Ψ k) (a k) (Δinit (k + 1))

/-- Definitional unfolding of `IsSMILTrajectory`. -/
theorem isSMILTrajectory_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ) :
    IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a ↔
      x 0 ∈ X ∧
        m 0 = f (x 0) ∧
        0 < Δinit 0 ∧
        ∀ k : ℕ, IsAcceptedStep p X f ϱ κ κm ε
          (x k) (m k) (Δinit k) (x (k + 1)) (m (k + 1)) (Δacc k) (Ψ k) (a k) (Δinit (k + 1)) :=
  Iff.rfl

/-- Logical characterization of `IsSMILTrajectory`. -/
@[simp, grind =]
theorem isSMILTrajectory_iff {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ} :
    IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a ↔
      x 0 ∈ X ∧
        m 0 = f (x 0) ∧
        0 < Δinit 0 ∧
        ∀ k : ℕ, IsAcceptedStep p X f ϱ κ κm ε
          (x k) (m k) (Δinit k) (x (k + 1)) (m (k + 1)) (Δacc k) (Ψ k) (a k) (Δinit (k + 1)) :=
  Iff.rfl

/-- Lemma `\label{lem:descentBehavior}`, part (ii) (feasibility): every iterate `x k` along an
`IsSMILTrajectory` belongs to `X`. -/
theorem IsSMILTrajectory.mem_feasible {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) (k : ℕ) :
    x k ∈ X := by
  cases k with
  | zero => exact htraj.1
  | succ k => exact (htraj.2.2.2 k).2.1.1.1

/-- Lemma `\label{lem:descentBehavior}`, part (i) (nonnegativity of `Ψ k`): `0 ≤ Ψ k` for every
`k : ℕ` along an `IsSMILTrajectory`. -/
theorem IsSMILTrajectory.critMeasure_nonneg {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) (k : ℕ) :
    0 ≤ Ψ k :=
  (htraj.2.2.2 k).critMeasure_nonneg (htraj.mem_feasible k)

/-- Lemma `\label{lem:descentBehavior}`, part (i), Equation `\eqref{eq:descentBehavior}`:
`f (x (k + 1)) + (1 - κm) * ϱ * Ψ k ≤ m (k + 1) ≤ m k - κm * ϱ * Ψ k` for all `k : ℕ`. -/
theorem IsSMILTrajectory.merit_sandwich {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) (k : ℕ) :
    f (x (k + 1)) + (1 - κm) * ϱ * Ψ k ≤ m (k + 1) ∧
      m (k + 1) ≤ m k - κm * ϱ * Ψ k := by
  have hstep := htraj.2.2.2 k
  refine ⟨(merit_ge_obj_of_acceptedStep hϱ hκm0 hκm1 (htraj.critMeasure_nonneg k) hstep).1, ?_⟩
  obtain ⟨_, _, _, hak, _, hsuff, hmnext, _⟩ := hstep
  have hfx : f (x (k + 1)) ≤ m k - ϱ * Ψ k := by linarith
  calc m (k + 1)
      = (1 - κm) * m k + κm * f (x (k + 1)) := hmnext
    _ ≤ (1 - κm) * m k + κm * (m k - ϱ * Ψ k) := by nlinarith
    _ = m k - κm * ϱ * Ψ k := by ring

/-- Lemma `\label{lem:descentBehavior}`, part (i) (monotonicity of the merit sequence):
`Antitone m` along an `IsSMILTrajectory`. -/
theorem IsSMILTrajectory.antitone_merit {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) :
    Antitone m := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hup := (htraj.merit_sandwich hϱ hκm0 hκm1 k).2
  have hnonneg : 0 ≤ κm * ϱ * Ψ k :=
    mul_nonneg (mul_nonneg hκm0.le hϱ.le) (htraj.critMeasure_nonneg k)
  linarith

/-- Majorization of the objective by the merit value (`f (x k) ≤ m k`) at every iterate `k` along
an `IsSMILTrajectory`. -/
theorem IsSMILTrajectory.obj_le_merit {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) (k : ℕ) :
    f (x k) ≤ m k := by
  cases k with
  | zero => exact htraj.2.1.ge
  | succ k =>
      exact (merit_ge_obj_of_acceptedStep hϱ hκm0 hκm1 (htraj.critMeasure_nonneg k)
        (htraj.2.2.2 k)).2

/-- Lemma `\label{lem:descentBehavior}`, part (ii) (descent below initial objective):
`f (x k) ≤ f (x 0)` for every `k : ℕ` along an `IsSMILTrajectory`. -/
theorem IsSMILTrajectory.obj_le_initial {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) (k : ℕ) :
    f (x k) ≤ f (x 0) :=
  (htraj.obj_le_merit hϱ hκm0 hκm1 k).trans
    ((htraj.antitone_merit hϱ hκm0 hκm1 (Nat.zero_le k)).trans_eq htraj.2.1)

end DescentBehavior

/-! ### Asymptotic properties (Lemma `lem:MILasymptotics`) -/

section Asymptotics

variable {n : ℕ} {I : Finset (Fin n)}

/-- Lemma `\label{lem:MILasymptotics}`, part (i): when `BddBelow (f '' X)`, the merit sequence
`{m k}` and the objective sequence `{f (x k)}` both converge to a common finite limit
`fstar ≥ sInf (f '' X)`, with `fstar ≤ m k` for all `k : ℕ`. -/
theorem IsSMILTrajectory.tendsto_merit_and_obj {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a)
    (hbdd : BddBelow (f '' X)) :
    ∃ fstar : ℝ,
      sInf (f '' X) ≤ fstar ∧
        Tendsto m atTop (𝓝 fstar) ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar) ∧
        ∀ k : ℕ, fstar ≤ m k := by
  have hinf_le_m : ∀ k : ℕ, sInf (f '' X) ≤ m k := fun k ↦
    (csInf_le hbdd ⟨x k, htraj.mem_feasible k, rfl⟩).trans (htraj.obj_le_merit hϱ hκm0 hκm1 k)
  have hbdd_m : BddBelow (Set.range m) := ⟨sInf (f '' X), by rintro _ ⟨k, rfl⟩; exact hinf_le_m k⟩
  let fstar : ℝ := ⨅ k, m k
  have hm_tendsto : Tendsto m atTop (𝓝 fstar) :=
    tendsto_atTop_ciInf (htraj.antitone_merit hϱ hκm0 hκm1) hbdd_m
  have hm_succ_tendsto : Tendsto (fun k ↦ m (k + 1)) atTop (𝓝 fstar) :=
    hm_tendsto.comp (tendsto_add_atTop_nat 1)
  have hf_succ_eq : (fun k ↦ f (x (k + 1))) = fun k ↦ (m (k + 1) - (1 - κm) * m k) / κm := by
    funext k
    have hmnext := (htraj.2.2.2 k).2.2.2.2.2.2.1
    field_simp [hκm0.ne']
    linarith
  have hf_succ_tendsto : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 fstar) := by
    rw [hf_succ_eq]
    have hlim :
        Tendsto (fun k ↦ (m (k + 1) - (1 - κm) * m k) / κm) atTop
          (𝓝 ((fstar - (1 - κm) * fstar) / κm)) :=
      (hm_succ_tendsto.sub (hm_tendsto.const_mul (1 - κm))).div_const κm
    have hsimp : (fstar - (1 - κm) * fstar) / κm = fstar := by
      field_simp [hκm0.ne']
      ring
    rwa [hsimp] at hlim
  exact ⟨fstar, le_ciInf hinf_le_m, hm_tendsto, (tendsto_add_atTop_iff_nat 1).mp hf_succ_tendsto,
    fun k ↦ ciInf_le hbdd_m k⟩

/-- Lemma `\label{lem:MILasymptotics}`, part (ii): when `BddBelow (f '' X)`, the criticality
measures `{Ψ k}` are summable with `∑' k, Ψ k ≤ (m 0 - sInf (f '' X)) / (κm * ϱ)`. -/
theorem IsSMILTrajectory.summable_critMeasure {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a)
    (hbdd : BddBelow (f '' X)) :
    Summable Ψ ∧ ∑' k : ℕ, Ψ k ≤ (m 0 - sInf (f '' X)) / (κm * ϱ) := by
  obtain ⟨fstar, hinf_le, _, _, hfstar_le⟩ :=
    htraj.tendsto_merit_and_obj hϱ hκm0 hκm1 hbdd
  have hκmϱ : 0 < κm * ϱ := mul_pos hκm0 hϱ
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, Ψ k ≤ (m 0 - sInf (f '' X)) / (κm * ϱ) := by
    intro N
    rw [le_div_iff₀' hκmϱ]
    calc (κm * ϱ) * ∑ k ∈ Finset.range N, Ψ k
        = ∑ k ∈ Finset.range N, κm * ϱ * Ψ k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, (m k - m (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            linarith [(htraj.merit_sandwich hϱ hκm0 hκm1 k).2]
      _ = m 0 - m N := Finset.sum_range_sub' m N
      _ ≤ m 0 - fstar := by linarith [hfstar_le N]
      _ ≤ m 0 - sInf (f '' X) := by linarith
  exact ⟨summable_of_sum_range_le htraj.critMeasure_nonneg hpartial,
    Real.tsum_le_of_sum_range_le htraj.critMeasure_nonneg hpartial⟩

/-- Lemma `\label{lem:MILasymptotics}`, part (iii): when `BddBelow (f '' X)`, the criticality
measures `{Ψ k}` converge to `0` as `k → ∞`. -/
theorem IsSMILTrajectory.tendsto_critMeasure_zero {p : PLNorm n I}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a)
    (hbdd : BddBelow (f '' X)) :
    Tendsto Ψ atTop (𝓝 0) :=
  (htraj.summable_critMeasure hϱ hκm0 hκm1 hbdd).1.tendsto_atTop_zero

end Asymptotics

end Papers.arxiv_2310_17285
