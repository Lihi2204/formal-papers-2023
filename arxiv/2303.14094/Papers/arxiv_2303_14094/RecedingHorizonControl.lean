module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Karim Dahia, Bruno Hérissé,
   Frédéric Jean, "Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear
   syst", arXiv:2303.14094 (v1), https://arxiv.org/abs/2303.14094v1, DOI:
   https://doi.org/10.1109/CDC.2018.8619640. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14094.ParticleFilter
public import Papers.arxiv_2303_14094.DualMPC
public import Papers.arxiv_2303_14094.LyapunovDrift

/-!
# Receding-Horizon Dual Control Policy and Global Fisher/Lyapunov Algorithm

This module formalizes Section 5.2 (`Receding horizon policy`, lines 294–330) and Section 5.3
(`Global algorithm`, lines 331–356, Algorithm 2 `\label{algo_fisher}`) of Flayac, Dahia, Hérissé,
and Jean (`arXiv:2303.14094v1`):

* Exact one-step drift constraint on `u_0` at `x̂_k ∉ C` in `(P^k_{\mathrm{ex}})` and feasibility
  witnessed by the stabilizing state-feedback policy `α` (`sample.tex` lines 302–307).
* Scenario-sampled receding-horizon problem `(P^{k,N}_{\mathrm{ex}})` with scenario trajectory
  rollouts, empirical drift constraint at `x̂_k^N ∉ C`, and feasibility (`sample.tex` lines
  310–327).
* Certainty-equivalence fallback `U_k = α(x̂_k^N)` when `x̂_k^N ∈ C` (`sample.tex` line 330) and
  the complete **Algorithm 2** (`\label{algo_fisher}`, `Fisher/Lyapunov Output Feedback Control`),
  proving control admissibility `U_k ∈ \mathbb{U}_0` and particle weight normalization at all
  steps.

## Main declarations

* `Papers.arxiv_2303_14094.SatisfiesExactDriftConstraint`,
  `Papers.arxiv_2303_14094.IsExplicitDualFeasible`,
  `Papers.arxiv_2303_14094.exactDriftConstraint_feasible`,
  `Papers.arxiv_2303_14094.explicitDual_feasible_of_feedback`: exact drift constraint and
  feasibility for `(P^k_{\mathrm{ex}})`.
* `Papers.arxiv_2303_14094.scenarioTrajectory`, `Papers.arxiv_2303_14094.scenarioObjective`,
  `Papers.arxiv_2303_14094.extractedScenarioObjective`,
  `Papers.arxiv_2303_14094.SatisfiesEmpiricalDriftConstraint`,
  `Papers.arxiv_2303_14094.IsScenarioFeasible`,
  `Papers.arxiv_2303_14094.scenarioFeasible_of_feedback`: scenario approximation
  `(P^{k,N}_{\mathrm{ex}})`.
* `Papers.arxiv_2303_14094.fisherLyapunovControlLaw`,
  `Papers.arxiv_2303_14094.fisherLyapunovStep`,
  `Papers.arxiv_2303_14094.fisherLyapunovRun`,
  `Papers.arxiv_2303_14094.fisherLyapunovClosedLoopStep`,
  `Papers.arxiv_2303_14094.fisherLyapunovClosedLoopRun`: Algorithm 2
  and its admissibility and weight-normalization invariants.

## Source correspondence

* `sample.tex`: Section 5.2 (lines 294–330) and Section 5.3
  (lines 331–356), including Algorithm 2 (`\label{algo_fisher}`, lines 338–356).

## Formalization Notes

None (uses `particleEmpiricalMean` from `ParticleFilter.lean`, omitting the extraneous `1 / N`
prefactor displayed on line 228).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2303_14094

section RecedingHorizonPolicy

variable {nx nu nxi : ℕ}

/-- Exact negative drift constraint on the first control `u_0` at state estimate `x̂_k` in
problem `(P^k_{\mathrm{ex}})` (`sample.tex` line 302):
`x̂_k ∉ C → E[V(f(x̂_k, u_0, ξ_0))] ≤ λ V(x̂_k)`. -/
def SatisfiesExactDriftConstraint
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHat : StateVec nx) (u0 : StateVec nu) : Prop :=
  xHat ∉ C → ∫ ξ, V (f xHat u0 ξ) ∂pXi ≤ lam * V xHat

@[simp]
theorem satisfiesExactDriftConstraint_iff
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHat : StateVec nx) (u0 : StateVec nu) :
    SatisfiesExactDriftConstraint f pXi V C lam xHat u0 ↔
      (xHat ∉ C → ∫ ξ, V (f xHat u0 ξ) ∂pXi ≤ lam * V xHat) :=
  Iff.rfl

/-- Feasibility predicate for the explicit dual problem `(P^k_{\mathrm{ex}})` (`sample.tex`
lines 210–212 and 302): control sequence `u` lies in `U_i` at all steps `i` and satisfies the
exact drift constraint at `u_0`. -/
def IsExplicitDualFeasible
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHat : StateVec nx)
    {T : ℕ} (hT : 0 < T) (U : Fin T → Set (StateVec nu)) (u : Fin T → StateVec nu) : Prop :=
  IsAdmissibleControlSeq T U u ∧ SatisfiesExactDriftConstraint f pXi V C lam xHat (u ⟨0, hT⟩)

@[simp]
theorem isExplicitDualFeasible_iff
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHat : StateVec nx)
    {T : ℕ} (hT : 0 < T) (U : Fin T → Set (StateVec nu)) (u : Fin T → StateVec nu) :
    IsExplicitDualFeasible f pXi V C lam xHat hT U u ↔
      IsAdmissibleControlSeq T U u ∧
        SatisfiesExactDriftConstraint f pXi V C lam xHat (u ⟨0, hT⟩) :=
  Iff.rfl

/-- **Feasibility of the exact drift constraint** (`sample.tex` line 307): under the drift
hypotheses of Proposition 1, `u_0 = α(x̂_k)` satisfies `u_0 ∈ U_0` and
`SatisfiesExactDriftConstraint f pXi V C lam x̂_k (α x̂_k)` for every `λ ∈ [λ_{min}, 1)`. -/
theorem exactDriftConstraint_feasible
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    {pXi : Measure (StateVec nxi)} {lamMin lam : ℝ}
    {V : StateVec nx → ℝ} (hVnonneg : ∀ x, 0 ≤ V x)
    {C : Set (StateVec nx)} {U0 : Set (StateVec nu)} {α : StateVec nx → StateVec nu}
    (hAdm : IsAdmissibleFeedbackPolicy U0 α)
    (hDriftOut : ∀ x ∉ C, ∫ ξ, V (f x (α x) ξ) ∂pXi ≤ lamMin * V x)
    (hlam : lam ∈ Set.Ico lamMin 1) (xHat : StateVec nx) :
    α xHat ∈ U0 ∧ SatisfiesExactDriftConstraint f pXi V C lam xHat (α xHat) :=
  ⟨(isAdmissibleFeedbackPolicy_iff U0 α).mp hAdm xHat, fun hxNot =>
    le_trans (hDriftOut xHat hxNot) (mul_le_mul_of_nonneg_right hlam.1 (hVnonneg xHat))⟩

/-- Full horizon feasibility for `(P^k_{\mathrm{ex}})` whenever `U_0 ⊆ U_0^{seq}` and all tail
constraint sets `U_i` are nonempty. -/
theorem explicitDual_feasible_of_feedback
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    {pXi : Measure (StateVec nxi)} {lamMin lam : ℝ}
    {V : StateVec nx → ℝ} (hVnonneg : ∀ x, 0 ≤ V x)
    {C : Set (StateVec nx)} {U0 : Set (StateVec nu)} {α : StateVec nx → StateVec nu}
    (hAdm : IsAdmissibleFeedbackPolicy U0 α)
    (hDriftOut : ∀ x ∉ C, ∫ ξ, V (f x (α x) ξ) ∂pXi ≤ lamMin * V x)
    (hlam : lam ∈ Set.Ico lamMin 1) (xHat : StateVec nx)
    {T : ℕ} (hT : 0 < T) {U : Fin T → Set (StateVec nu)}
    (hU0 : U0 ⊆ U ⟨0, hT⟩) (hTail : ∀ i : Fin T, (U i).Nonempty) :
    ∃ u : Fin T → StateVec nu, IsExplicitDualFeasible f pXi V C lam xHat hT U u := by
  classical
  let uBase : Fin T → StateVec nu := fun i => (hTail i).some
  let u : Fin T → StateVec nu := Function.update uBase ⟨0, hT⟩ (α xHat)
  obtain ⟨hUmem, hExact⟩ := exactDriftConstraint_feasible hVnonneg hAdm hDriftOut hlam xHat
  refine ⟨u, (isAdmissibleControlSeq_iff T U u).mpr fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨0, hT⟩
    · subst hi
      simpa [u] using hU0 hUmem
    · simp only [u, Function.update_of_ne hi]
      exact (hTail i).some_mem
  · simpa [u] using hExact

/-- Deterministic scenario state trajectory rollout `X_0^l = x_k^l`, `X_{i+1}^l =
f(X_i^l, u_i, ξ_i^l)` from `(P^{k,N}_{\mathrm{ex}})` (`sample.tex` lines 314–316). -/
def scenarioTrajectory
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (x0 : StateVec nx)
    {T : ℕ} (u : Fin T → StateVec nu) (xi : Fin T → StateVec nxi) : ℕ → StateVec nx
  | 0 => x0
  | i + 1 =>
    if h : i < T then f (scenarioTrajectory f x0 u xi i) (u ⟨i, h⟩) (xi ⟨i, h⟩)
    else scenarioTrajectory f x0 u xi i

@[simp]
theorem scenarioTrajectory_zero
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (x0 : StateVec nx)
    {T : ℕ} (u : Fin T → StateVec nu) (xi : Fin T → StateVec nxi) :
    scenarioTrajectory f x0 u xi 0 = x0 := by
  rw [scenarioTrajectory]

theorem scenarioTrajectory_succ_lt
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (x0 : StateVec nx)
    {T : ℕ} (u : Fin T → StateVec nu) (xi : Fin T → StateVec nxi) (i : Fin T) :
    scenarioTrajectory f x0 u xi (i.val + 1) =
      f (scenarioTrajectory f x0 u xi i.val) (u i) (xi i) := by
  rw [scenarioTrajectory]
  simp [i.isLt]

/-- Scenario approximation objective for `(P^{k,N}_{\mathrm{ex}})` (`sample.tex` line 312):
`∑_{l=1}^{N_s} ω_k^l (∑_{i=0}^{T-1} g_i^{ex}(X_i^l, u_i, ξ_i^l) + g_T^{ex}(X_T^l))`. -/
def scenarioObjective
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) {T Ns : ℕ}
    (xInit : Fin Ns → StateVec nx) (weights : Fin Ns → ℝ)
    (xiScen : Fin Ns → Fin T → StateVec nxi)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) : ℝ :=
  ∑ l : Fin Ns, weights l *
    ((∑ i : Fin T,
        gEx i (scenarioTrajectory f (xInit l) u (xiScen l) i.val) (u i) (xiScen l i)) +
      gExT (scenarioTrajectory f (xInit l) u (xiScen l) T))

@[simp]
theorem scenarioObjective_apply
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) {T Ns : ℕ}
    (xInit : Fin Ns → StateVec nx) (weights : Fin Ns → ℝ)
    (xiScen : Fin Ns → Fin T → StateVec nxi)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) :
    scenarioObjective f xInit weights xiScen gEx gExT u =
      ∑ l : Fin Ns, weights l *
        ((∑ i : Fin T,
            gEx i (scenarioTrajectory f (xInit l) u (xiScen l) i.val) (u i) (xiScen l i)) +
          gExT (scenarioTrajectory f (xInit l) u (xiScen l) T)) := by
  rw [scenarioObjective]

/-- Scenario objective evaluated on `N_s` scenarios extracted from a `ParticleCloud nx N` via an
index map `sel : Fin Ns → Fin N` (`sample.tex` line 324). -/
def extractedScenarioObjective
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) {T Ns N : ℕ}
    (cloud : ParticleCloud nx N) (sel : Fin Ns → Fin N)
    (xiScen : Fin Ns → Fin T → StateVec nxi)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) : ℝ :=
  scenarioObjective f (cloud.particles ∘ sel) (cloud.weights ∘ sel) xiScen gEx gExT u

@[simp]
theorem extractedScenarioObjective_apply
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) {T Ns N : ℕ}
    (cloud : ParticleCloud nx N) (sel : Fin Ns → Fin N)
    (xiScen : Fin Ns → Fin T → StateVec nxi)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) :
    extractedScenarioObjective f cloud sel xiScen gEx gExT u =
      scenarioObjective f (cloud.particles ∘ sel) (cloud.weights ∘ sel) xiScen gEx gExT u := by
  rw [extractedScenarioObjective]

/-- Empirical Monte Carlo drift constraint in `(P^{k,N}_{\mathrm{ex}})` (`sample.tex` lines 320,
325), guarding `0 < Ndr`: when `x̂_k^N ∉ C`, `(1 / N_{dr}) ∑_{\ell=1}^{N_{dr}}
V(f(x̂_k^N, u_0, \tilde{ξ}_0^\ell)) ≤ λ V(x̂_k^N)`. -/
def SatisfiesEmpiricalDriftConstraint
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHatN : StateVec nx)
    {Ndr : ℕ} (xiDrift : Fin Ndr → StateVec nxi) (u0 : StateVec nu) : Prop :=
  0 < Ndr ∧
    (xHatN ∉ C →
      (Ndr : ℝ)⁻¹ * ∑ l : Fin Ndr, V (f xHatN u0 (xiDrift l)) ≤ lam * V xHatN)

@[simp]
theorem satisfiesEmpiricalDriftConstraint_iff
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (xHatN : StateVec nx)
    {Ndr : ℕ} (xiDrift : Fin Ndr → StateVec nxi) (u0 : StateVec nu) :
    SatisfiesEmpiricalDriftConstraint f V C lam xHatN xiDrift u0 ↔
      0 < Ndr ∧
        (xHatN ∉ C →
          (Ndr : ℝ)⁻¹ * ∑ l : Fin Ndr, V (f xHatN u0 (xiDrift l)) ≤ lam * V xHatN) :=
  Iff.rfl

/-- Feasibility predicate for the scenario problem `(P^{k,N}_{\mathrm{ex}})` (`sample.tex` lines
311–321) starting from particle cloud `(x_k^l, ω_k^l)`. -/
def IsScenarioFeasible
    {N : ℕ} (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (cloud : ParticleCloud nx N)
    {Ndr : ℕ} (xiDrift : Fin Ndr → StateVec nxi)
    {T : ℕ} (hT : 0 < T) (U : Fin T → Set (StateVec nu)) (u : Fin T → StateVec nu) : Prop :=
  IsAdmissibleControlSeq T U u ∧
    SatisfiesEmpiricalDriftConstraint f V C lam
      (particleEmpiricalMean cloud.particles cloud.weights) xiDrift (u ⟨0, hT⟩)

@[simp]
theorem isScenarioFeasible_iff
    {N : ℕ} (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (V : StateVec nx → ℝ)
    (C : Set (StateVec nx)) (lam : ℝ) (cloud : ParticleCloud nx N)
    {Ndr : ℕ} (xiDrift : Fin Ndr → StateVec nxi)
    {T : ℕ} (hT : 0 < T) (U : Fin T → Set (StateVec nu)) (u : Fin T → StateVec nu) :
    IsScenarioFeasible f V C lam cloud xiDrift hT U u ↔
      IsAdmissibleControlSeq T U u ∧
        SatisfiesEmpiricalDriftConstraint f V C lam
          (particleEmpiricalMean cloud.particles cloud.weights) xiDrift (u ⟨0, hT⟩) :=
  Iff.rfl

/-- Feasibility of the scenario problem `(P^{k,N}_{\mathrm{ex}})` when `α(x̂_k^N)` satisfies the
empirical drift bound on the sample `xiDrift` (`0 < Ndr`), `U_0 ⊆ U_0^{seq}`, and all tail sets
`U_i` are nonempty. -/
theorem scenarioFeasible_of_feedback
    {N Ndr : ℕ} (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (V : StateVec nx → ℝ) (hVnonneg : ∀ x, 0 ≤ V x) (C : Set (StateVec nx))
    {lamMin lam : ℝ} (hLamLe : lamMin ≤ lam) (cloud : ParticleCloud nx N) (hNdr : 0 < Ndr)
    (xiDrift : Fin Ndr → StateVec nxi) {T : ℕ} (hT : 0 < T)
    {U0 : Set (StateVec nu)} {U : Fin T → Set (StateVec nu)} (hU0 : U0 ⊆ U ⟨0, hT⟩)
    (hTail : ∀ i : Fin T, (U i).Nonempty) {α : StateVec nx → StateVec nu}
    (hAdm : IsAdmissibleFeedbackPolicy U0 α)
    (hEmp : let xHatN := particleEmpiricalMean cloud.particles cloud.weights
      xHatN ∉ C →
        (Ndr : ℝ)⁻¹ * ∑ l : Fin Ndr, V (f xHatN (α xHatN) (xiDrift l)) ≤ lamMin * V xHatN) :
    ∃ u : Fin T → StateVec nu, IsScenarioFeasible f V C lam cloud xiDrift hT U u := by
  classical
  let xHatN := particleEmpiricalMean cloud.particles cloud.weights
  let uBase : Fin T → StateVec nu := fun i => (hTail i).some
  let u : Fin T → StateVec nu := Function.update uBase ⟨0, hT⟩ (α xHatN)
  refine ⟨u, (isAdmissibleControlSeq_iff T U u).mpr fun i => ?_, hNdr, fun hxNot => ?_⟩
  · by_cases hi : i = ⟨0, hT⟩
    · subst hi
      simpa [u] using hU0 ((isAdmissibleFeedbackPolicy_iff U0 α).mp hAdm xHatN)
    · simp only [u, Function.update_of_ne hi]
      exact (hTail i).some_mem
  · have h0 : u ⟨0, hT⟩ = α xHatN := by simp [u]
    rw [h0]
    exact le_trans (hEmp hxNot) (mul_le_mul_of_nonneg_right hLamLe (hVnonneg xHatN))

end RecedingHorizonPolicy

section GlobalFisherLyapunovAlgorithm

variable {nx nu nxi ny neta N : ℕ}

/-- Output-feedback control law of Algorithm 2 (`\label{algo_fisher}`, `sample.tex` lines 330 and
344–350): when `x̂_k^N ∉ C`, apply the first component `(solvePex cloud) 0` of a solution to
`(P^{k,N}_{\mathrm{ex}})`; when `x̂_k^N ∈ C`, apply the stabilizing feedback `α(x̂_k^N)`. -/
noncomputable def fisherLyapunovControlLaw
    (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu) {T : ℕ} (hT : 0 < T)
    (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (cloud : ParticleCloud nx N) : StateVec nu :=
  let _ := Classical.propDecidable
  let xHatN := particleEmpiricalMean cloud.particles cloud.weights
  if xHatN ∈ C then α xHatN else solvePex cloud ⟨0, hT⟩

theorem fisherLyapunovControlLaw_def
    (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu) {T : ℕ} (hT : 0 < T)
    (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (cloud : ParticleCloud nx N) :
    fisherLyapunovControlLaw C α hT solvePex cloud =
      let _ := Classical.propDecidable
      let xHatN := particleEmpiricalMean cloud.particles cloud.weights
      if xHatN ∈ C then α xHatN else solvePex cloud ⟨0, hT⟩ := by
  rw [fisherLyapunovControlLaw]

theorem fisherLyapunovControlLaw_of_mem
    {C : Set (StateVec nx)} (α : StateVec nx → StateVec nu) {T : ℕ} (hT : 0 < T)
    (solvePex : ParticleCloud nx N → Fin T → StateVec nu) {cloud : ParticleCloud nx N}
    (hx : particleEmpiricalMean cloud.particles cloud.weights ∈ C) :
    fisherLyapunovControlLaw C α hT solvePex cloud =
      α (particleEmpiricalMean cloud.particles cloud.weights) := by
  classical
  rw [fisherLyapunovControlLaw_def]
  exact ite_eq_left_iff.mpr fun hNot => (hNot hx).elim

theorem fisherLyapunovControlLaw_of_not_mem
    {C : Set (StateVec nx)} (α : StateVec nx → StateVec nu) {T : ℕ} (hT : 0 < T)
    (solvePex : ParticleCloud nx N → Fin T → StateVec nu) {cloud : ParticleCloud nx N}
    (hx : particleEmpiricalMean cloud.particles cloud.weights ∉ C) :
    fisherLyapunovControlLaw C α hT solvePex cloud = solvePex cloud ⟨0, hT⟩ := by
  classical
  rw [fisherLyapunovControlLaw_def]
  exact ite_eq_right_iff.mpr fun hIn => (hx hIn).elim

/-- One-step control admissibility of Algorithm 2: whenever `α` is
admissible for `U_0 ⊆ U_0^{seq}` and `solvePex cloud` solves `(P^{k,N}_{\mathrm{ex}})` feasibly
when `x̂_k^N ∉ C`, the control `fisherLyapunovControlLaw` belongs to `U_0^{seq}`. -/
theorem fisherLyapunovControlLaw_admissible
    {C : Set (StateVec nx)} {U0 : Set (StateVec nu)} {α : StateVec nx → StateVec nu}
    (hAdm : IsAdmissibleFeedbackPolicy U0 α) {T : ℕ} (hT : 0 < T)
    {U : Fin T → Set (StateVec nu)} (hU0 : U0 ⊆ U ⟨0, hT⟩)
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (V : StateVec nx → ℝ) (lam : ℝ) {Ndr : ℕ} (xiDrift : Fin Ndr → StateVec nxi)
    (solvePex : ParticleCloud nx N → Fin T → StateVec nu) (cloud : ParticleCloud nx N)
    (hSolve : particleEmpiricalMean cloud.particles cloud.weights ∉ C →
      IsScenarioFeasible f V C lam cloud xiDrift hT U (solvePex cloud)) :
    fisherLyapunovControlLaw C α hT solvePex cloud ∈ U ⟨0, hT⟩ := by
  by_cases hx : particleEmpiricalMean cloud.particles cloud.weights ∈ C
  · rw [fisherLyapunovControlLaw_of_mem α hT solvePex hx]
    exact hU0 ((isAdmissibleFeedbackPolicy_iff U0 α).mp hAdm _)
  · rw [fisherLyapunovControlLaw_of_not_mem α hT solvePex hx]
    exact (isAdmissibleControlSeq_iff T U (solvePex cloud)).mp (hSolve hx).1 ⟨0, hT⟩

/-- One iteration of Algorithm 2 (`\label{algo_fisher}`, `sample.tex` lines 344–351) updating the
particle cloud `(x_k^l, ω_k^l)` via `particleFilterStep` given the control `U_k` produced by
`fisherLyapunovControlLaw`. -/
noncomputable def fisherLyapunovStep
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (predStep : (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (yNext : StateVec ny) (resample : Bool) (resampledParticles : Fin N → StateVec nx)
    (cloud : ParticleCloud nx N) : ParticleCloud nx N :=
  let u := fisherLyapunovControlLaw C α hT solvePex cloud
  particleFilterStep ρ cloud (predStep cloud.particles u) yNext resample resampledParticles

theorem fisherLyapunovStep_def
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (predStep : (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (yNext : StateVec ny) (resample : Bool) (resampledParticles : Fin N → StateVec nx)
    (cloud : ParticleCloud nx N) :
    fisherLyapunovStep ρ C α hT solvePex predStep yNext resample resampledParticles cloud =
      particleFilterStep ρ cloud
        (predStep cloud.particles (fisherLyapunovControlLaw C α hT solvePex cloud))
        yNext resample resampledParticles := by
  rw [fisherLyapunovStep]

/-- Multi-step particle-cloud execution of Algorithm 2 (`\label{algo_fisher}`, lines 342–353)
starting from uniform initial weights `1 / N`. -/
noncomputable def fisherLyapunovRun
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny) (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) : ℕ → ParticleCloud nx N
  | 0 => particleCloudInit x0
  | k + 1 =>
    fisherLyapunovStep ρ C α hT (solvePexSeq k) (predSeq k) (obsSeq (k + 1))
      (resampleSeq k) (resampledSeq k)
      (fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k)

@[simp]
theorem fisherLyapunovRun_zero
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny) (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) :
    fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq 0 =
      particleCloudInit x0 := by
  rw [fisherLyapunovRun]

@[simp]
theorem fisherLyapunovRun_succ
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny) (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) (k : ℕ) :
    fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq (k + 1) =
      fisherLyapunovStep ρ C α hT (solvePexSeq k) (predSeq k) (obsSeq (k + 1))
        (resampleSeq k) (resampledSeq k)
        (fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k) := by
  rw [fisherLyapunovRun]

/-- Initial particle cloud `particleCloudInit x0` has normalized weights whenever `0 < N`. -/
private theorem isNormalizedWeights_particleCloudInit
    (x0 : Fin N → StateVec nx) (hN : 0 < N) :
    IsNormalizedWeights (particleCloudInit x0).weights := by
  have h := particleFilterRun_isNormalizedWeights
    (ρ := fun (_ : StateVec 0) (_ : StateVec nx) => (0 : ℝ))
    (x0 := x0) (predSeq := fun _ => x0) (obsSeq := fun _ => 0)
    (resampleSeq := fun _ => true) (resampledSeq := fun _ => x0)
    hN (fun _ _ => le_rfl) (fun _ hFalse => by cases hFalse) 0
  rwa [particleFilterRun_zero] at h

/-- Weight-normalization invariance along `fisherLyapunovRun` (Algorithm 2 coupled with
Algorithm 1). -/
theorem fisherLyapunovRun_isNormalizedWeights
    {ρ : StateVec ny → StateVec nx → ℝ} (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) {x0 : Fin N → StateVec nx}
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    {obsSeq : ℕ → StateVec ny} {resampleSeq : ℕ → Bool}
    (resampledSeq : ℕ → Fin N → StateVec nx) (hN : 0 < N)
    (hρ : ∀ (k : ℕ) (x : StateVec nx), 0 ≤ ρ (obsSeq (k + 1)) x)
    (hMass : ∀ k : ℕ, resampleSeq k = false →
      let cloud :=
        fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k
      let u := fisherLyapunovControlLaw C α hT (solvePexSeq k) cloud
      0 < ∑ j : Fin N,
        particleUnnormWeights cloud.weights ρ (obsSeq (k + 1)) (predSeq k cloud.particles u) j) :
    ∀ k : ℕ, IsNormalizedWeights
      (fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k).weights
  | 0 => by
    rw [fisherLyapunovRun_zero]
    exact isNormalizedWeights_particleCloudInit x0 hN
  | k + 1 => by
    rw [fisherLyapunovRun_succ, fisherLyapunovStep_def]
    exact particleFilterStep_isNormalizedWeights
      (fisherLyapunovRun_isNormalizedWeights C α hT solvePexSeq predSeq resampledSeq
        hN hρ hMass k) (hρ k) (hMass k)

/-- Control admissibility `U_k ∈ U_0^{seq}` at every time step `k ∈ ℕ` along
`fisherLyapunovRun`. -/
theorem fisherLyapunovRun_control_admissible
    (ρ : StateVec ny → StateVec nx → ℝ) {C : Set (StateVec nx)} {U0 : Set (StateVec nu)}
    {α : StateVec nx → StateVec nu} (hAdm : IsAdmissibleFeedbackPolicy U0 α)
    {T : ℕ} (hT : 0 < T) {U : Fin T → Set (StateVec nu)} (hU0 : U0 ⊆ U ⟨0, hT⟩)
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx) (V : StateVec nx → ℝ)
    (lam : ℝ) {Ndr : ℕ} (xiDriftSeq : ℕ → Fin Ndr → StateVec nxi) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny) (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx)
    (hSolve : ∀ k : ℕ,
      let cloud :=
        fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k
      particleEmpiricalMean cloud.particles cloud.weights ∉ C →
        IsScenarioFeasible f V C lam cloud (xiDriftSeq k) hT U (solvePexSeq k cloud)) :
    ∀ k : ℕ,
      fisherLyapunovControlLaw C α hT (solvePexSeq k)
        (fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k) ∈
        U ⟨0, hT⟩ :=
  fun k =>
    fisherLyapunovControlLaw_admissible hAdm hT hU0 f V lam (xiDriftSeq k) (solvePexSeq k)
      (fisherLyapunovRun ρ C α hT x0 solvePexSeq predSeq obsSeq resampleSeq resampledSeq k)
      (hSolve k)

/-- Coupled one-step state and particle-filter update of Algorithm 2:
computes `U_k = fisherLyapunovControlLaw ... cloud`, advances the true system state
`X_{k+1} = f(X_k, U_k, ξ_k)`, generates observation `Y_{k+1} = h(X_{k+1}, η_{k+1})`, and updates
the particle cloud via `fisherLyapunovStep`. -/
noncomputable def fisherLyapunovClosedLoopStep
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (predStep : (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xi : StateVec nxi) (etaNext : StateVec neta) (resample : Bool)
    (resampledParticles : Fin N → StateVec nx) (state : StateVec nx × ParticleCloud nx N) :
    StateVec nx × ParticleCloud nx N :=
  let u := fisherLyapunovControlLaw C α hT solvePex state.2
  let xNext := f state.1 u xi
  let yNext := h xNext etaNext
  (xNext, fisherLyapunovStep ρ C α hT solvePex predStep yNext resample resampledParticles state.2)

theorem fisherLyapunovClosedLoopStep_def
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (solvePex : ParticleCloud nx N → Fin T → StateVec nu)
    (predStep : (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xi : StateVec nxi) (etaNext : StateVec neta) (resample : Bool)
    (resampledParticles : Fin N → StateVec nx) (state : StateVec nx × ParticleCloud nx N) :
    fisherLyapunovClosedLoopStep f h ρ C α hT solvePex predStep xi etaNext resample
        resampledParticles state =
      let u := fisherLyapunovControlLaw C α hT solvePex state.2
      let xNext := f state.1 u xi
      let yNext := h xNext etaNext
      (xNext,
        fisherLyapunovStep ρ C α hT solvePex predStep yNext resample
          resampledParticles state.2) := by
  rw [fisherLyapunovClosedLoopStep]

/-- Coupled multi-step closed-loop execution `(X_k, (x_k^l, ω_k^l))` of Algorithm 2. -/
noncomputable def fisherLyapunovClosedLoopRun
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (xTrue0 : StateVec nx) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    (resampleSeq : ℕ → Bool) (resampledSeq : ℕ → Fin N → StateVec nx) :
    ℕ → StateVec nx × ParticleCloud nx N
  | 0 => (xTrue0, particleCloudInit x0)
  | k + 1 =>
    fisherLyapunovClosedLoopStep f h ρ C α hT (solvePexSeq k) (predSeq k) (xiSeq k)
      (etaSeq (k + 1)) (resampleSeq k) (resampledSeq k)
      (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq k)

@[simp]
theorem fisherLyapunovClosedLoopRun_zero
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (xTrue0 : StateVec nx) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    (resampleSeq : ℕ → Bool) (resampledSeq : ℕ → Fin N → StateVec nx) :
    fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq 0 = (xTrue0, particleCloudInit x0) := by
  rw [fisherLyapunovClosedLoopRun]

@[simp]
theorem fisherLyapunovClosedLoopRun_succ
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (xTrue0 : StateVec nx) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    (resampleSeq : ℕ → Bool) (resampledSeq : ℕ → Fin N → StateVec nx) (k : ℕ) :
    fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq (k + 1) =
      fisherLyapunovClosedLoopStep f h ρ C α hT (solvePexSeq k) (predSeq k) (xiSeq k)
        (etaSeq (k + 1)) (resampleSeq k) (resampledSeq k)
        (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
          resampleSeq resampledSeq k) := by
  rw [fisherLyapunovClosedLoopRun]

/-- True plant state transition equation `X_{k+1} = f(X_k, U_k, ξ_k)` along
`fisherLyapunovClosedLoopRun`. -/
theorem fisherLyapunovClosedLoopRun_state_succ
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (xTrue0 : StateVec nx) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    (resampleSeq : ℕ → Bool) (resampledSeq : ℕ → Fin N → StateVec nx) (k : ℕ) :
    let st := fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
      resampleSeq resampledSeq k
    (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq (k + 1)).1 =
      f st.1 (fisherLyapunovControlLaw C α hT (solvePexSeq k) st.2) (xiSeq k) := by
  rw [fisherLyapunovClosedLoopRun_succ, fisherLyapunovClosedLoopStep_def]

/-- Weight-normalization invariance along the coupled closed-loop run
`fisherLyapunovClosedLoopRun`. -/
theorem fisherLyapunovClosedLoopRun_isNormalizedWeights
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    {ρ : StateVec ny → StateVec nx → ℝ} (C : Set (StateVec nx)) (α : StateVec nx → StateVec nu)
    {T : ℕ} (hT : 0 < T) (xTrue0 : StateVec nx) {x0 : Fin N → StateVec nx}
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    {resampleSeq : ℕ → Bool} (resampledSeq : ℕ → Fin N → StateVec nx) (hN : 0 < N)
    (hρ : ∀ (k : ℕ) (x : StateVec nx),
      let stNext := fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq
        xiSeq etaSeq resampleSeq resampledSeq (k + 1)
      0 ≤ ρ (h stNext.1 (etaSeq (k + 1))) x)
    (hMass : ∀ k : ℕ, resampleSeq k = false →
      let st := fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq
        xiSeq etaSeq resampleSeq resampledSeq k
      let u := fisherLyapunovControlLaw C α hT (solvePexSeq k) st.2
      let yNext := h (f st.1 u (xiSeq k)) (etaSeq (k + 1))
      0 < ∑ j : Fin N,
        particleUnnormWeights st.2.weights ρ yNext (predSeq k st.2.particles u) j) :
    ∀ k : ℕ, IsNormalizedWeights
      (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq k).2.weights
  | 0 => by
    rw [fisherLyapunovClosedLoopRun_zero]
    exact isNormalizedWeights_particleCloudInit x0 hN
  | k + 1 => by
    rw [fisherLyapunovClosedLoopRun_succ, fisherLyapunovClosedLoopStep_def]
    dsimp only
    rw [fisherLyapunovStep_def]
    have hρk := hρ k
    rw [fisherLyapunovClosedLoopRun_succ, fisherLyapunovClosedLoopStep_def] at hρk
    dsimp only at hρk
    exact particleFilterStep_isNormalizedWeights
      (fisherLyapunovClosedLoopRun_isNormalizedWeights f h C α hT xTrue0 solvePexSeq predSeq
        xiSeq etaSeq resampledSeq hN hρ hMass k)
      hρk (hMass k)

/-- Control admissibility `U_k ∈ U_0^{seq}` at every time step `k ∈ ℕ` along the coupled
closed-loop execution `fisherLyapunovClosedLoopRun`. -/
theorem fisherLyapunovClosedLoopRun_control_admissible
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (h : StateVec nx → StateVec neta → StateVec ny)
    (ρ : StateVec ny → StateVec nx → ℝ) {C : Set (StateVec nx)} {U0 : Set (StateVec nu)}
    {α : StateVec nx → StateVec nu} (hAdm : IsAdmissibleFeedbackPolicy U0 α)
    {T : ℕ} (hT : 0 < T) {U : Fin T → Set (StateVec nu)} (hU0 : U0 ⊆ U ⟨0, hT⟩)
    (V : StateVec nx → ℝ) (lam : ℝ) {Ndr : ℕ} (xiDriftSeq : ℕ → Fin Ndr → StateVec nxi)
    (xTrue0 : StateVec nx) (x0 : Fin N → StateVec nx)
    (solvePexSeq : ℕ → ParticleCloud nx N → Fin T → StateVec nu)
    (predSeq : ℕ → (Fin N → StateVec nx) → StateVec nu → Fin N → StateVec nx)
    (xiSeq : ℕ → StateVec nxi) (etaSeq : ℕ → StateVec neta)
    (resampleSeq : ℕ → Bool) (resampledSeq : ℕ → Fin N → StateVec nx)
    (hSolve : ∀ k : ℕ,
      let cloud :=
        (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
          resampleSeq resampledSeq k).2
      particleEmpiricalMean cloud.particles cloud.weights ∉ C →
        IsScenarioFeasible f V C lam cloud (xiDriftSeq k) hT U (solvePexSeq k cloud)) :
    ∀ k : ℕ,
      fisherLyapunovControlLaw C α hT (solvePexSeq k)
        (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
          resampleSeq resampledSeq k).2 ∈ U ⟨0, hT⟩ :=
  fun k =>
    fisherLyapunovControlLaw_admissible hAdm hT hU0 f V lam (xiDriftSeq k) (solvePexSeq k)
      (fisherLyapunovClosedLoopRun f h ρ C α hT xTrue0 x0 solvePexSeq predSeq xiSeq etaSeq
        resampleSeq resampledSeq k).2
      (hSolve k)

end GlobalFisherLyapunovAlgorithm

end Papers.arxiv_2303_14094
