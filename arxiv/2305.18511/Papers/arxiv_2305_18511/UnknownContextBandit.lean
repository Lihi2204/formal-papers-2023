module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.ContextConcentration
public import Papers.arxiv_2305_18511.KnownContextBandit
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contextual Bandits with Budgeted Information Reveal: Algorithm E.2 & Joint Concentration

This module formalizes the online trajectory, filtration adaptedness, primal-dual feasibility
invariants, and `1 - 3δ` joint parameter-context concentration event for Algorithm E.2
(`alg:learning-reward-context`, `proof_with_learing_context.tex`) from `arXiv:2305.18511v1`, under
standard Lean axioms.

## Main declarations
- `empLearnDiff`: empirical-distribution-weighted feature discrepancy between two actions.
- `alg4Prefix`, `alg4PHat`, `alg4Zeta`, `alg4TildeV`, `alg4TildeThetaBar`, `alg4TildeRadius`,
  `alg4HatV`, `alg4HatThetaBar`, `alg4HatRadius`, `alg4HatPHat`, `alg4HatZeta`,
  `alg4TildeTuple`, `alg4HatTuple`, `alg4TildePrimePair`, `alg4PDStep`, `alg4RevealProb`,
  `alg4BetaFinal`, `alg4Action`, `alg4FullCovariates`, `alg4FullResponses`: Algorithm E.2
  online trajectory.
- `alg4_measurable`, `alg4Prefix_pd_invariants`, `sum_alg4RevealProb_le`: adaptedness and
  primal-dual feasibility invariants (invoking Algorithm 1, `alg:primal-dual-step-constraint`).
- `alg4_ridge_concentration`, `alg4GoodEvent`, `alg4_good_event_compl_le`: simultaneous
  parameter-ellipsoid (Proposition D.2, `prop:concentration`) and empirical-Bernstein
  context-polytope (Lemma E.2, `lemma:Cont-distr`) concentration (`1 - 3δ`).

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Section 3 (`sec:auxiliary`, `auxiliary.tex`), Algorithm 1 (`alg:primal-dual-step-constraint`).
- Appendix D (`proofs.tex`), Proposition D.2 (`prop:concentration`).
- Appendix E (`subsec:learn_context`, `proof_with_learing_context.tex`), Algorithm E.2
  (`alg:learning-reward-context`) and Lemma E.2 (`lemma:Cont-distr`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Empirical-Distribution Feature Discrepancy -/

section EmpLearnDiff

/-- Empirical-distribution-weighted feature discrepancy `‖∑ k, p k • (φ(k, a₁) - φ(k, a₂))‖`
when `a₂ ≠ a₁`, and `0` otherwise. -/
noncomputable def empLearnDiff {K A d : ℕ} (M : LinearContextualBandit K A d)
    (p : Fin K → ℝ) (a₁ a₂ : Fin A) : ℝ :=
  if a₂ ≠ a₁ then ‖∑ k, p k • M.phi k a₁ - ∑ k, p k • M.phi k a₂‖ else 0

theorem empLearnDiff_def {K A d : ℕ} (M : LinearContextualBandit K A d)
    (p : Fin K → ℝ) (a₁ a₂ : Fin A) :
    empLearnDiff M p a₁ a₂ =
      if a₂ ≠ a₁ then ‖∑ k, p k • M.phi k a₁ - ∑ k, p k • M.phi k a₂‖ else 0 := by rfl

@[simp]
theorem empLearnDiff_self {K A d : ℕ} (M : LinearContextualBandit K A d)
    (p : Fin K → ℝ) (a : Fin A) : empLearnDiff M p a a = 0 := by
  simp [empLearnDiff_def]

theorem empLearnDiff_eq_norm {K A d : ℕ} (M : LinearContextualBandit K A d)
    (p : Fin K → ℝ) (a₁ a₂ : Fin A) :
    empLearnDiff M p a₁ a₂ = ‖∑ k, p k • M.phi k a₁ - ∑ k, p k • M.phi k a₂‖ := by
  rw [empLearnDiff_def]
  split_ifs with h
  · rfl
  · rw [not_ne_iff.mp h, sub_self, norm_zero]

theorem empLearnDiff_nonneg {K A d : ℕ} (M : LinearContextualBandit K A d)
    (p : Fin K → ℝ) (a₁ a₂ : Fin A) : 0 ≤ empLearnDiff M p a₁ a₂ := by
  rw [empLearnDiff_eq_norm]
  exact norm_nonneg _

end EmpLearnDiff

/-! ### 2. Algorithm E.2 Online Trajectory -/

section TrajectoryDefs

/-- Empirical context distribution estimate `p̂^t` at round `t`. -/
noncomputable def alg4PHat {Ω : Type*} {K A d : ℕ} [NeZero K]
    (_M : LinearContextualBandit K A d) (S : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) : Fin K → ℝ :=
  fun k ↦ empContextDist (fun i ↦ S i ω) t k

theorem alg4PHat_def {Ω : Type*} {K A d : ℕ} [NeZero K]
    (M : LinearContextualBandit K A d) (S : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    alg4PHat M S t ω = fun k ↦ empContextDist (fun i ↦ S i ω) t k := by rfl

/-- Empirical Bernstein confidence radii `ζ_t` at round `t`. -/
noncomputable def alg4Zeta {Ω : Type*} {K A d : ℕ} [NeZero K]
    (M : LinearContextualBandit K A d) (T : ℕ) (δ : ℝ) (S : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    Fin K → ℝ :=
  fun k ↦ contextConfRadius K T δ (alg4PHat M S t ω k) (contextCount (fun i ↦ S i ω) k t)

theorem alg4Zeta_def {Ω : Type*} {K A d : ℕ} [NeZero K]
    (M : LinearContextualBandit K A d) (T : ℕ) (δ : ℝ) (S : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    alg4Zeta M T δ S t ω =
      fun k ↦ contextConfRadius K T δ (alg4PHat M S t ω k)
        (contextCount (fun i ↦ S i ω) k t) := by rfl

variable {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A] (M : LinearContextualBandit K A d)
  (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)

/-- Prefix state `(acts, pdState, lastRevealIdx)` produced by Algorithm E.2 prior to round `t`. -/
noncomputable def alg4Prefix : ℕ → Ω → (ℕ → Fin A) × PrimalDualState × ℕ
  | 0, _ => (fun _ ↦ 0, ⟨0, 0⟩, 0)
  | t + 1, ω =>
    let prev := alg4Prefix t ω
    let lam := 1 / W ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ M.phi (S k ω) (prev.1 k)
    let y : ℕ → ℝ := fun k ↦ inner ℝ M.thetaStar (x k) + η k ω
    let tildeV := Matrix.ridgeDesign lam x t
    let tildeTheta := Matrix.ridgeEstimator lam x y t
    let tildeR := alg3Radius d lam δ tildeV
    let tildePHat := alg4PHat M S t ω
    let tildeZeta := alg4Zeta M T δ S t ω
    let tildeTuple := ucbContextBestTuple M.phi tildeV tildeTheta tildeR tildePHat tildeZeta
    let hatV := Matrix.ridgeDesign lam x prev.2.2
    let hatTheta := Matrix.ridgeEstimator lam x y prev.2.2
    let hatR := alg3Radius d lam δ hatV
    let hatPHat := alg4PHat M S prev.2.2 ω
    let hatZeta := alg4Zeta M T δ S prev.2.2 ω
    let hatTuple := ucbContextBestTuple M.phi hatV hatTheta hatR hatPHat hatZeta
    let tildePrimePair := ucbBestPair tildeV tildeTheta tildeR (M.phi (S t ω))
    let pdOut := primalDualLearnStep B (fun _ ↦ tildeTuple.1 = hatTuple.1)
      (fun _ ↦ inner ℝ (M.phi (S t ω) tildePrimePair.1) tildePrimePair.2 -
        inner ℝ (∑ k, tildeTuple.2.2 k • M.phi k tildeTuple.1) tildeTuple.2.1)
      (fun _ ↦ empLearnDiff M tildeTuple.2.2 tildeTuple.1 hatTuple.1) beta0 t prev.2.1
    (Function.update prev.1 t (if O t ω = 1 then tildePrimePair.1 else hatTuple.1),
      pdOut.1, if O t ω = 1 then t else prev.2.2)

@[simp]
theorem alg4Prefix_zero (ω : Ω) :
    alg4Prefix M T B W δ beta0 S O η 0 ω = (fun _ ↦ 0, ⟨0, 0⟩, 0) := by rfl

/-- Revealer ridge design matrix `Ṽ_t` at round `t` for Algorithm E.2. -/
noncomputable def alg4TildeV (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.ridgeDesign (1 / W ^ 2)
    (fun k ↦ M.phi (S k ω) ((alg4Prefix M T B W δ beta0 S O η t ω).1 k)) t

theorem alg4TildeV_def (t : ℕ) (ω : Ω) :
    alg4TildeV M T B W δ beta0 S O η t ω = Matrix.ridgeDesign (1 / W ^ 2)
      (fun k ↦ M.phi (S k ω) ((alg4Prefix M T B W δ beta0 S O η t ω).1 k)) t := by rfl

/-- Revealer ridge estimator `θ̄_t` at round `t` for Algorithm E.2. -/
noncomputable def alg4TildeThetaBar (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let x := fun k ↦ M.phi (S k ω) ((alg4Prefix M T B W δ beta0 S O η t ω).1 k)
  Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) t

theorem alg4TildeThetaBar_def (t : ℕ) (ω : Ω) :
    alg4TildeThetaBar M T B W δ beta0 S O η t ω =
      let x := fun k ↦ M.phi (S k ω) ((alg4Prefix M T B W δ beta0 S O η t ω).1 k)
      Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) t := by
  rfl

/-- Revealer confidence radius at round `t` for Algorithm E.2. -/
noncomputable def alg4TildeRadius (t : ℕ) (ω : Ω) : ℝ :=
  alg3Radius d (1 / W ^ 2) δ (alg4TildeV M T B W δ beta0 S O η t ω)

theorem alg4TildeRadius_def (t : ℕ) (ω : Ω) :
    alg4TildeRadius M T B W δ beta0 S O η t ω =
      alg3Radius d (1 / W ^ 2) δ (alg4TildeV M T B W δ beta0 S O η t ω) := by rfl

/-- Recommender ridge design matrix `V̂_t` at round `t` for Algorithm E.2. -/
noncomputable def alg4HatV (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  let prev := alg4Prefix M T B W δ beta0 S O η t ω
  Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ M.phi (S k ω) (prev.1 k)) prev.2.2

theorem alg4HatV_def (t : ℕ) (ω : Ω) :
    alg4HatV M T B W δ beta0 S O η t ω =
      let prev := alg4Prefix M T B W δ beta0 S O η t ω
      Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ M.phi (S k ω) (prev.1 k)) prev.2.2 := by rfl

/-- Recommender ridge estimator `θ̂_t` at round `t` for Algorithm E.2. -/
noncomputable def alg4HatThetaBar (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let prev := alg4Prefix M T B W δ beta0 S O η t ω
  let x := fun k ↦ M.phi (S k ω) (prev.1 k)
  Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) prev.2.2

theorem alg4HatThetaBar_def (t : ℕ) (ω : Ω) :
    alg4HatThetaBar M T B W δ beta0 S O η t ω =
      let prev := alg4Prefix M T B W δ beta0 S O η t ω
      let x := fun k ↦ M.phi (S k ω) (prev.1 k)
      Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω)
        prev.2.2 := by rfl

/-- Recommender confidence radius at round `t` for Algorithm E.2. -/
noncomputable def alg4HatRadius (t : ℕ) (ω : Ω) : ℝ :=
  alg3Radius d (1 / W ^ 2) δ (alg4HatV M T B W δ beta0 S O η t ω)

theorem alg4HatRadius_def (t : ℕ) (ω : Ω) :
    alg4HatRadius M T B W δ beta0 S O η t ω =
      alg3Radius d (1 / W ^ 2) δ (alg4HatV M T B W δ beta0 S O η t ω) := by rfl

/-- Recommender empirical context distribution `p̂^{ℓ(t)}` at round `t`. -/
noncomputable def alg4HatPHat (t : ℕ) (ω : Ω) : Fin K → ℝ :=
  alg4PHat M S (alg4Prefix M T B W δ beta0 S O η t ω).2.2 ω

theorem alg4HatPHat_def (t : ℕ) (ω : Ω) :
    alg4HatPHat M T B W δ beta0 S O η t ω =
      alg4PHat M S (alg4Prefix M T B W δ beta0 S O η t ω).2.2 ω := by rfl

/-- Recommender context confidence radii `ζ_{ℓ(t)}` at round `t`. -/
noncomputable def alg4HatZeta (t : ℕ) (ω : Ω) : Fin K → ℝ :=
  alg4Zeta M T δ S (alg4Prefix M T B W δ beta0 S O η t ω).2.2 ω

theorem alg4HatZeta_def (t : ℕ) (ω : Ω) :
    alg4HatZeta M T B W δ beta0 S O η t ω =
      alg4Zeta M T δ S (alg4Prefix M T B W δ beta0 S O η t ω).2.2 ω := by rfl

/-- Revealer context-unaware optimistic tuple `(Ã_t, θ̃_t, p̃^t)` at round `t`. -/
noncomputable def alg4TildeTuple (t : ℕ) (ω : Ω) :
    Fin A × EuclideanSpace ℝ (Fin d) × (Fin K → ℝ) :=
  ucbContextBestTuple M.phi (alg4TildeV M T B W δ beta0 S O η t ω)
    (alg4TildeThetaBar M T B W δ beta0 S O η t ω)
    (alg4TildeRadius M T B W δ beta0 S O η t ω) (alg4PHat M S t ω) (alg4Zeta M T δ S t ω)

theorem alg4TildeTuple_def (t : ℕ) (ω : Ω) :
    alg4TildeTuple M T B W δ beta0 S O η t ω =
      ucbContextBestTuple M.phi (alg4TildeV M T B W δ beta0 S O η t ω)
        (alg4TildeThetaBar M T B W δ beta0 S O η t ω)
        (alg4TildeRadius M T B W δ beta0 S O η t ω)
        (alg4PHat M S t ω) (alg4Zeta M T δ S t ω) := by rfl

/-- Recommender context-unaware optimistic tuple `(Â_t, θ̂_t, p̂^t)` at round `t`. -/
noncomputable def alg4HatTuple (t : ℕ) (ω : Ω) :
    Fin A × EuclideanSpace ℝ (Fin d) × (Fin K → ℝ) :=
  ucbContextBestTuple M.phi (alg4HatV M T B W δ beta0 S O η t ω)
    (alg4HatThetaBar M T B W δ beta0 S O η t ω)
    (alg4HatRadius M T B W δ beta0 S O η t ω)
    (alg4HatPHat M T B W δ beta0 S O η t ω) (alg4HatZeta M T B W δ beta0 S O η t ω)

theorem alg4HatTuple_def (t : ℕ) (ω : Ω) :
    alg4HatTuple M T B W δ beta0 S O η t ω =
      ucbContextBestTuple M.phi (alg4HatV M T B W δ beta0 S O η t ω)
        (alg4HatThetaBar M T B W δ beta0 S O η t ω)
        (alg4HatRadius M T B W δ beta0 S O η t ω)
        (alg4HatPHat M T B W δ beta0 S O η t ω)
        (alg4HatZeta M T B W δ beta0 S O η t ω) := by rfl

/-- Revealer context-aware UCB optimizer `(Ã'_t, θ̃'_t)` at round `t` for Algorithm E.2. -/
noncomputable def alg4TildePrimePair (t : ℕ) (ω : Ω) : Fin A × EuclideanSpace ℝ (Fin d) :=
  ucbBestPair (alg4TildeV M T B W δ beta0 S O η t ω)
    (alg4TildeThetaBar M T B W δ beta0 S O η t ω)
    (alg4TildeRadius M T B W δ beta0 S O η t ω) (M.phi (S t ω))

theorem alg4TildePrimePair_def (t : ℕ) (ω : Ω) :
    alg4TildePrimePair M T B W δ beta0 S O η t ω =
      ucbBestPair (alg4TildeV M T B W δ beta0 S O η t ω)
        (alg4TildeThetaBar M T B W δ beta0 S O η t ω)
        (alg4TildeRadius M T B W δ beta0 S O η t ω) (M.phi (S t ω)) := by rfl

/-- Primal-dual step output `(nextState, o_t, z_t, e_t, betaFinal_t)` at round `t`. -/
noncomputable def alg4PDStep (t : ℕ) (ω : Ω) : PrimalDualState × ℝ × ℝ × ℝ × ℝ :=
  let tildeT := alg4TildeTuple M T B W δ beta0 S O η t ω
  let hatT := alg4HatTuple M T B W δ beta0 S O η t ω
  let tildePP := alg4TildePrimePair M T B W δ beta0 S O η t ω
  primalDualLearnStep B (fun _ ↦ tildeT.1 = hatT.1)
    (fun _ ↦ inner ℝ (M.phi (S t ω) tildePP.1) tildePP.2 -
      inner ℝ (∑ k, tildeT.2.2 k • M.phi k tildeT.1) tildeT.2.1)
    (fun _ ↦ empLearnDiff M tildeT.2.2 tildeT.1 hatT.1) beta0 t
    (alg4Prefix M T B W δ beta0 S O η t ω).2.1

theorem alg4PDStep_def (t : ℕ) (ω : Ω) :
    alg4PDStep M T B W δ beta0 S O η t ω =
      let tildeT := alg4TildeTuple M T B W δ beta0 S O η t ω
      let hatT := alg4HatTuple M T B W δ beta0 S O η t ω
      let tildePP := alg4TildePrimePair M T B W δ beta0 S O η t ω
      primalDualLearnStep B (fun _ ↦ tildeT.1 = hatT.1)
        (fun _ ↦ inner ℝ (M.phi (S t ω) tildePP.1) tildePP.2 -
          inner ℝ (∑ k, tildeT.2.2 k • M.phi k tildeT.1) tildeT.2.1)
        (fun _ ↦ empLearnDiff M tildeT.2.2 tildeT.1 hatT.1) beta0 t
        (alg4Prefix M T B W δ beta0 S O η t ω).2.1 := by rfl

/-- Reveal probability `o_t` produced at round `t` by Algorithm E.2. -/
noncomputable def alg4RevealProb (t : ℕ) (ω : Ω) : ℝ :=
  (alg4PDStep M T B W δ beta0 S O η t ω).2.1

theorem alg4RevealProb_def (t : ℕ) (ω : Ω) :
    alg4RevealProb M T B W δ beta0 S O η t ω =
      (alg4PDStep M T B W δ beta0 S O η t ω).2.1 := by rfl

/-- Auto-adjusted learning threshold `β_t` produced at round `t` by Algorithm E.2. -/
noncomputable def alg4BetaFinal (t : ℕ) (ω : Ω) : ℝ :=
  (alg4PDStep M T B W δ beta0 S O η t ω).2.2.2.2

theorem alg4BetaFinal_def (t : ℕ) (ω : Ω) :
    alg4BetaFinal M T B W δ beta0 S O η t ω =
      (alg4PDStep M T B W δ beta0 S O η t ω).2.2.2.2 := by rfl

/-- Action `A_t` executed by Algorithm E.2 at round `t`. -/
noncomputable def alg4Action (t : ℕ) (ω : Ω) : Fin A :=
  if O t ω = 1 then (alg4TildePrimePair M T B W δ beta0 S O η t ω).1
  else (alg4HatTuple M T B W δ beta0 S O η t ω).1

theorem alg4Action_def (t : ℕ) (ω : Ω) :
    alg4Action M T B W δ beta0 S O η t ω =
      if O t ω = 1 then (alg4TildePrimePair M T B W δ beta0 S O η t ω).1
      else (alg4HatTuple M T B W δ beta0 S O η t ω).1 := by rfl

/-- Realized covariate vector `φ(S_t, A_t)` at round `t` for Algorithm E.2. -/
noncomputable def alg4FullCovariates (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  M.phi (S t ω) (alg4Action M T B W δ beta0 S O η t ω)

theorem alg4FullCovariates_def (t : ℕ) (ω : Ω) :
    alg4FullCovariates M T B W δ beta0 S O η t ω =
      M.phi (S t ω) (alg4Action M T B W δ beta0 S O η t ω) := by rfl

/-- Realized scalar reward `X_t = ⟨θ_*, φ(S_t, A_t)⟩ + η_t` at round `t` for Algorithm E.2. -/
noncomputable def alg4FullResponses (t : ℕ) (ω : Ω) : ℝ :=
  inner ℝ M.thetaStar (alg4FullCovariates M T B W δ beta0 S O η t ω) + η t ω

theorem alg4FullResponses_def (t : ℕ) (ω : Ω) :
    alg4FullResponses M T B W δ beta0 S O η t ω =
      inner ℝ M.thetaStar (alg4FullCovariates M T B W δ beta0 S O η t ω) + η t ω := by rfl

/-- One-step action-history update for `alg4Prefix`. -/
theorem alg4Prefix_succ_fst (t : ℕ) (ω : Ω) :
    (alg4Prefix M T B W δ beta0 S O η (t + 1) ω).1 =
      Function.update (alg4Prefix M T B W δ beta0 S O η t ω).1 t
        (alg4Action M T B W δ beta0 S O η t ω) := by rfl

/-- One-step primal-dual state update for `alg4Prefix`. -/
theorem alg4Prefix_succ_pd (t : ℕ) (ω : Ω) :
    (alg4Prefix M T B W δ beta0 S O η (t + 1) ω).2.1 =
      (alg4PDStep M T B W δ beta0 S O η t ω).1 := by rfl

/-- One-step last-reveal-index update for `alg4Prefix`. -/
theorem alg4Prefix_succ_lastIdx (t : ℕ) (ω : Ω) :
    (alg4Prefix M T B W δ beta0 S O η (t + 1) ω).2.2 =
      if O t ω = 1 then t else (alg4Prefix M T B W δ beta0 S O η t ω).2.2 := by rfl

/-- Prefix action consistency: for `k < t`, the `k`-th recorded action equals `alg4Action k`. -/
theorem alg4Prefix_acts_eq_of_lt {k t : ℕ} (hkt : k < t) (ω : Ω) :
    (alg4Prefix M T B W δ beta0 S O η t ω).1 k = alg4Action M T B W δ beta0 S O η k ω := by
  induction t with
  | zero => exact absurd hkt (Nat.not_lt_zero _)
  | succ t ih =>
    rw [alg4Prefix_succ_fst]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkt with hklt | rfl
    · rw [Function.update_of_ne hklt.ne, ih hklt]
    · simp

private theorem ridgeDesign_congr_lt {d' : ℕ} (lam : ℝ)
    (x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin d')) {n : ℕ} (hx : ∀ k < n, x₁ k = x₂ k) :
    Matrix.ridgeDesign lam x₁ n = Matrix.ridgeDesign lam x₂ n := by
  rw [Matrix.ridgeDesign_def, Matrix.ridgeDesign_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hx k (Finset.mem_range.mp hk)]

private theorem ridgeEstimator_congr_lt {d' : ℕ} (lam : ℝ)
    (x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin d')) (y₁ y₂ : ℕ → ℝ) {n : ℕ}
    (hx : ∀ k < n, x₁ k = x₂ k) (hy : ∀ k < n, y₁ k = y₂ k) :
    Matrix.ridgeEstimator lam x₁ y₁ n = Matrix.ridgeEstimator lam x₂ y₂ n := by
  rw [Matrix.ridgeEstimator_def, Matrix.ridgeEstimator_def, ridgeDesign_congr_lt lam x₁ x₂ hx]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hklt := Finset.mem_range.mp hk; rw [hx k hklt, hy k hklt]

/-- Equivalence between `alg4TildeV` and `ridgeDesign (1 / W^2) alg4FullCovariates t`. -/
theorem alg4TildeV_eq_full (t : ℕ) (ω : Ω) :
    alg4TildeV M T B W δ beta0 S O η t ω =
      Matrix.ridgeDesign (1 / W ^ 2)
        (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω) t :=
  ridgeDesign_congr_lt _ _ _ fun k hk ↦ by
    dsimp only [alg4FullCovariates]; rw [alg4Prefix_acts_eq_of_lt M T B W δ beta0 S O η hk ω]

/-- Equivalence between `alg4TildeThetaBar` and `ridgeEstimator` on `alg4FullCovariates`. -/
theorem alg4TildeThetaBar_eq_full (t : ℕ) (ω : Ω) :
    alg4TildeThetaBar M T B W δ beta0 S O η t ω = Matrix.ridgeEstimator (1 / W ^ 2)
      (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω)
      (fun k ↦ alg4FullResponses M T B W δ beta0 S O η k ω) t :=
  ridgeEstimator_congr_lt _ _ _ _ _
    (fun k hk ↦ by
      dsimp only [alg4FullCovariates]; rw [alg4Prefix_acts_eq_of_lt M T B W δ beta0 S O η hk ω])
    (fun k hk ↦ by
      dsimp only [alg4FullResponses, alg4FullCovariates]
      rw [alg4Prefix_acts_eq_of_lt M T B W δ beta0 S O η hk ω])

/-- The last reveal index recorded in `alg4Prefix t` is always at most `t`. -/
theorem alg4Prefix_lastIdx_le (t : ℕ) (ω : Ω) :
    (alg4Prefix M T B W δ beta0 S O η t ω).2.2 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [alg4Prefix_succ_lastIdx]; split_ifs <;> omega

end TrajectoryDefs

/-- Positive definiteness of Algorithm E.2's revealer ridge design matrix `alg4TildeV` when
`0 < W`. -/
theorem posDef_alg4TildeV {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B W δ : ℝ} (hW : 0 < W) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (alg4TildeV M T B W δ beta0 S O η t ω).PosDef := by
  rw [alg4TildeV_def]
  exact Matrix.posDef_ridgeDesign (by positivity) _ t

/-- Uniform finite-horizon confidence-radius upper bound `alg4TildeRadius ≤ alg3Gamma` for
Algorithm E.2 under bounded feature vectors `‖M.phi k a‖ ≤ L`. -/
theorem alg4TildeRadius_le_alg4Gamma {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) {n T : ℕ} (hnT : n ≤ T) (B : ℝ) {W L δ : ℝ}
    (hW : 0 < W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O η : ℕ → Ω → ℝ) (ω : Ω) :
    alg4TildeRadius M T B W δ beta0 S O η n ω ≤ alg3Gamma d T W L δ := by
  rw [alg4TildeRadius_def, alg4TildeV_eq_full]
  exact alg3Radius_le_alg3Gamma hW _ hnT fun k _ ↦ hφ _ _

/-! ### 3. Filtration Measurability and Primal-Dual Invariants -/

section MeasurabilityAndInvariants

private theorem measurable_eval_nat_le {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : ℕ → Ω → α} {idx : Ω → ℕ} :
    ∀ T, (∀ n ≤ T, Measurable[m] (f n)) → Measurable[m] idx → (∀ ω, idx ω ≤ T) →
      Measurable[m] (fun ω ↦ f (idx ω) ω)
  | 0, hf, _, hle => by
    rw [show (fun ω ↦ f (idx ω) ω) = f 0 from funext fun ω ↦ by rw [Nat.le_zero.mp (hle ω)]]
    exact hf 0 le_rfl
  | T + 1, hf, hidx, hle => by
    let idx' : Ω → ℕ := fun ω ↦ min (idx ω) T
    have ih := measurable_eval_nat_le T (fun n hn ↦ hf n (Nat.le_succ_of_le hn))
      (hidx.min measurable_const) (fun ω ↦ min_le_right _ _)
    rw [show (fun ω ↦ f (idx ω) ω) =
        fun ω ↦ if idx ω = T + 1 then f (T + 1) ω else f (idx' ω) ω from funext fun ω ↦ by
      by_cases h : idx ω = T + 1
      · simp [h]
      · simp [h, idx', min_eq_left (Nat.lt_succ_iff.mp (lt_of_le_of_ne (hle ω) h))]]
    exact Measurable.ite (hidx (measurableSet_singleton (T + 1))) (hf (T + 1) le_rfl) ih

private theorem measurable_euclid_apply {d : ℕ} (i : Fin d) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private theorem measurable_inner_pair {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 p.2) :=
  (continuous_fst.inner continuous_snd : Continuous
    fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 p.2).measurable

private theorem measurable_empLearnDiff {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    (M : LinearContextualBandit K A d) {p : Ω → Fin K → ℝ} {a₁ a₂ : Ω → Fin A}
    (hp : Measurable[m] p) (ha₁ : Measurable[m] a₁) (ha₂ : Measurable[m] a₂) :
    Measurable[m] (fun ω ↦ empLearnDiff M (p ω) (a₁ ω) (a₂ ω)) := by
  have heq : (fun ω ↦ empLearnDiff M (p ω) (a₁ ω) (a₂ ω)) = fun ω ↦
      ∑ b₁ : Fin A, ∑ b₂ : Fin A,
        if a₁ ω = b₁ ∧ a₂ ω = b₂ then empLearnDiff M (p ω) b₁ b₂ else 0 := by
    ext ω
    rw [Finset.sum_eq_single (a₁ ω) (fun b₁ _ hb₁ ↦ Finset.sum_eq_zero fun b₂ _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hb₁) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (a₂ ω) (fun b₂ _ hb₂ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hb₂) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun b₁ _ ↦ Finset.measurable_sum Finset.univ fun b₂ _ ↦
    Measurable.ite ((ha₁ (measurableSet_singleton b₁)).inter (ha₂ (measurableSet_singleton b₂)))
      ?_ measurable_const
  by_cases hne : b₂ ≠ b₁
  · have hfn : (fun ω ↦ empLearnDiff M (p ω) b₁ b₂) = fun ω ↦
        ‖WithLp.toLp 2 (fun i : Fin d ↦
          ∑ k : Fin K, p ω k * (M.phi k b₁ i - M.phi k b₂ i))‖ := by
      ext ω
      rw [empLearnDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
      congr 1
      apply WithLp.ofLp_injective 2
      ext i
      have hl : ∀ (f : Fin K → EuclideanSpace ℝ (Fin d)),
          (∑ k : Fin K, f k) i = ∑ k : Fin K, f k i := by
        intro f; induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => simp
        | insert k s hk ih => simp [Finset.sum_insert hk, ih]
      change (∑ k : Fin K, p ω k • M.phi k b₁) i - (∑ k : Fin K, p ω k • M.phi k b₂) i =
        ∑ k : Fin K, p ω k * (M.phi k b₁ i - M.phi k b₂ i)
      rw [hl, hl, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfn]
    refine continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp hp).mul measurable_const))
  · simp [empLearnDiff_def, hne, measurable_const]

private theorem measurable_weighted_feature_eval {Ω : Type*} {m : MeasurableSpace Ω}
    {K A d : ℕ} (M : LinearContextualBandit K A d) {p : Ω → Fin K → ℝ} {a : Ω → Fin A}
    (hp : Measurable[m] p) (ha : Measurable[m] a) :
    Measurable[m] (fun ω ↦ ∑ k : Fin K, p ω k • M.phi k (a ω)) := by
  have heq : (fun ω ↦ ∑ k : Fin K, p ω k • M.phi k (a ω)) = fun ω ↦
      WithLp.toLp 2 (fun i : Fin d ↦
        ∑ k : Fin K, p ω k * (∑ b : Fin A, if a ω = b then M.phi k b i else 0)) := by
    ext ω i
    have hl : ∀ (f : Fin K → EuclideanSpace ℝ (Fin d)),
        (∑ k : Fin K, f k) i = ∑ k : Fin K, f k i := by
      intro f; induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
      | empty => simp
      | insert k s hk ih => simp [Finset.sum_insert hk, ih]
    change (∑ k : Fin K, p ω k • M.phi k (a ω)) i =
      ∑ k : Fin K, p ω k * (∑ b : Fin A, if a ω = b then M.phi k b i else 0)
    rw [hl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).comp hp).mul ?_)
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    Measurable.ite (ha (measurableSet_singleton b)) measurable_const measurable_const

private theorem measurable_alg4PHat_of_past {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    [NeZero K] (M : LinearContextualBandit K A d) {S : ℕ → Ω → Fin K} (u : ℕ)
    (hS : ∀ k < u, Measurable[m] (S k)) :
    Measurable[m] (alg4PHat M S u) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hcnt : Measurable[m] (fun ω ↦ (contextCount (fun i ↦ S i ω) k u : ℝ)) := by
    have heq : (fun ω ↦ (contextCount (fun i ↦ S i ω) k u : ℝ)) = fun ω ↦
        ∑ i ∈ Finset.range u, if S i ω = k then (1 : ℝ) else 0 := by
      ext ω
      rw [contextCount_def, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    exact Finset.measurable_sum (Finset.range u) fun i hi ↦
      Measurable.ite ((hS i (Finset.mem_range.mp hi)) (measurableSet_singleton k))
        measurable_const measurable_const
  by_cases hu : u = 0
  · subst hu
    simp_rw [alg4PHat_def, empContextDist_zero]
    exact measurable_const
  · simp_rw [alg4PHat_def, empContextDist_of_pos _ (Nat.pos_of_ne_zero hu)]
    exact hcnt.div_const _

private theorem measurable_alg4Zeta_of_past {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    [NeZero K] (M : LinearContextualBandit K A d) (T : ℕ) (δ : ℝ) {S : ℕ → Ω → Fin K} (u : ℕ)
    (hS : ∀ k < u, Measurable[m] (S k)) :
    Measurable[m] (alg4Zeta M T δ S u) := by
  have hpHat := measurable_alg4PHat_of_past M u hS
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hp_k : Measurable[m] (fun ω ↦ alg4PHat M S u ω k) := (measurable_pi_apply k).comp hpHat
  have hcnt : Measurable[m] (fun ω ↦ (contextCount (fun i ↦ S i ω) k u : ℝ)) := by
    have heq : (fun ω ↦ (contextCount (fun i ↦ S i ω) k u : ℝ)) = fun ω ↦
        ∑ i ∈ Finset.range u, if S i ω = k then (1 : ℝ) else 0 := by
      ext ω
      rw [contextCount_def, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    exact Finset.measurable_sum (Finset.range u) fun i hi ↦
      Measurable.ite ((hS i (Finset.mem_range.mp hi)) (measurableSet_singleton k))
        measurable_const measurable_const
  simp_rw [alg4Zeta_def, contextConfRadius_def]
  have h1 : Measurable[m] (fun ω ↦
      2 * alg4PHat M S u ω k * (1 - alg4PHat M S u ω k) * Real.log (2 * K * T / δ) /
        max (contextCount (fun i ↦ S i ω) k u : ℝ) 1) :=
    (((hp_k.const_mul 2).mul (measurable_const.sub hp_k)).mul_const _).div
      (hcnt.max measurable_const)
  have h2 : Measurable[m] (fun ω ↦
      7 * Real.log (2 * K * T / δ) /
        (3 * max ((contextCount (fun i ↦ S i ω) k u : ℝ) - 1) 1)) :=
    measurable_const.div (((hcnt.sub_const 1).max measurable_const).const_mul 3)
  exact h1.sqrt.add h2

private def Alg4PrefMeas {Ω : Type*} (ℱ_pre : ℕ → MeasurableSpace Ω)
    {K A d : ℕ} [NeZero K] [NeZero A] (M : LinearContextualBandit K A d) (T : ℕ)
    (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (u : ℕ) : Prop :=
  (∀ k, Measurable[ℱ_pre u] (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η u ω).1 k)) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η u ω).2.1.y) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η u ω).2.1.sumO) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η u ω).2.2)

private theorem alg4_step_meas {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ} (hS : ∀ t, Measurable[ℱ_ctx t] (S t))
    (hO : ∀ t, Measurable[ℱ_act t] (O t)) (hη : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (u : ℕ)
    (hpref : Alg4PrefMeas ℱ_pre M T B W δ beta0 S O η u) :
    Measurable[ℱ_pre u] (alg4TildeV M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (alg4TildeThetaBar M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (alg4TildeRadius M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (alg4PHat M S u) ∧
      Measurable[ℱ_pre u] (alg4Zeta M T δ S u) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η u ω).2.1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η u ω).2.2) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η u ω).2.1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η u ω).2.2) ∧
      Measurable[ℱ_ctx u] (fun ω ↦ (alg4TildePrimePair M T B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_ctx u] (fun ω ↦ (alg4TildePrimePair M T B W δ beta0 S O η u ω).2) ∧
      Measurable[ℱ_ctx u] (alg4RevealProb M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_ctx u] (alg4BetaFinal M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_act u] (alg4Action M T B W δ beta0 S O η u) ∧
      Measurable[ℱ_act u] (alg4FullCovariates M T B W δ beta0 S O η u) ∧
      Alg4PrefMeas ℱ_pre M T B W δ beta0 S O η (u + 1) := by
  have hpre_mono : Monotone ℱ_pre := monotone_nat_of_le_succ fun k ↦
    (h_pre_ctx k).trans ((h_ctx_act k).trans (h_act_pre k))
  obtain ⟨hacts, hy, hsum, hlast⟩ := hpref
  have hS_past : ∀ n ≤ u, ∀ k < n, Measurable[ℱ_pre u] (S k) := fun n hn k hk ↦
    (hS k).mono ((h_ctx_act k).trans ((h_act_pre k).trans (hpre_mono (hk.trans_le hn)))) le_rfl
  let xPad : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    if k < u then M.phi (S k ω) ((alg4Prefix M T B W δ beta0 S O η u ω).1 k) else 0
  let yPad : ℕ → Ω → ℝ := fun k ω ↦ if k < u then inner ℝ M.thetaStar (xPad k ω) + η k ω else 0
  have hxPad : ∀ k, Measurable[ℱ_pre u] (xPad k) := fun k ↦ by
    dsimp only [xPad]; split_ifs with hku
    · exact (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
        ((hS_past u le_rfl k hku).prodMk (hacts k))
    · exact measurable_const
  have hyPad : ∀ k, Measurable[ℱ_pre u] (yPad k) := fun k ↦ by
    dsimp only [yPad]; split_ifs with hku
    · exact ((continuous_const.inner continuous_id).measurable.comp (hxPad k)).add
        ((hη k).mono (hpre_mono hku) le_rfl)
    · exact measurable_const
  have htV : Measurable[ℱ_pre u] (alg4TildeV M T B W δ beta0 S O η u) := by
    rw [show alg4TildeV M T B W δ beta0 S O η u = fun ω ↦
        Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ xPad k ω) u from funext fun ω ↦
      ridgeDesign_congr_lt _ _ _ fun k hk ↦ by simp [xPad, hk]]
    exact measurable_ridgeDesign_of_steps (1 / W ^ 2) hxPad u
  have htTh : Measurable[ℱ_pre u] (alg4TildeThetaBar M T B W δ beta0 S O η u) := by
    rw [show alg4TildeThetaBar M T B W δ beta0 S O η u = fun ω ↦
        Matrix.ridgeEstimator (1 / W ^ 2) (fun k ↦ xPad k ω) (fun k ↦ yPad k ω) u from
      funext fun ω ↦ ridgeEstimator_congr_lt _ _ _ _ _
        (fun k hk ↦ by simp [xPad, hk]) (fun k hk ↦ by simp [yPad, xPad, hk])]
    exact measurable_ridgeEstimator_of_steps (1 / W ^ 2) hxPad hyPad u
  have htR := measurable_alg3Radius (1 / W ^ 2) δ htV
  have htP := measurable_alg4PHat_of_past M u (hS_past u le_rfl)
  have htZ := measurable_alg4Zeta_of_past M T δ u (hS_past u le_rfl)
  have hhV : Measurable[ℱ_pre u] (alg4HatV M T B W δ beta0 S O η u) := by
    rw [show alg4HatV M T B W δ beta0 S O η u = fun ω ↦ Matrix.ridgeDesign (1 / W ^ 2)
        (fun k ↦ xPad k ω) (alg4Prefix M T B W δ beta0 S O η u ω).2.2 from funext fun ω ↦
      ridgeDesign_congr_lt _ _ _ fun k hk ↦ by
        simp [xPad, hk.trans_le (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u ω)]]
    exact measurable_eval_nat_le u (fun n _ ↦ measurable_ridgeDesign_of_steps (1 / W ^ 2) hxPad n)
      hlast (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u)
  have hhTh : Measurable[ℱ_pre u] (alg4HatThetaBar M T B W δ beta0 S O η u) := by
    rw [show alg4HatThetaBar M T B W δ beta0 S O η u = fun ω ↦ Matrix.ridgeEstimator (1 / W ^ 2)
        (fun k ↦ xPad k ω) (fun k ↦ yPad k ω) (alg4Prefix M T B W δ beta0 S O η u ω).2.2 from
      funext fun ω ↦ ridgeEstimator_congr_lt _ _ _ _ _
        (fun k hk ↦ by simp [xPad, hk.trans_le (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u ω)])
        (fun k hk ↦ by
          simp [yPad, xPad, hk.trans_le (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u ω)])]
    exact measurable_eval_nat_le u
      (fun n _ ↦ measurable_ridgeEstimator_of_steps (1 / W ^ 2) hxPad hyPad n)
      hlast (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u)
  have hhR := measurable_alg3Radius (1 / W ^ 2) δ hhV
  have hhP : Measurable[ℱ_pre u] (alg4HatPHat M T B W δ beta0 S O η u) := by
    rw [show alg4HatPHat M T B W δ beta0 S O η u = fun ω ↦
        alg4PHat M S (alg4Prefix M T B W δ beta0 S O η u ω).2.2 ω from
      funext fun ω ↦ alg4HatPHat_def M T B W δ beta0 S O η u ω]
    exact measurable_eval_nat_le u (fun n hn ↦ measurable_alg4PHat_of_past M n (hS_past n hn))
      hlast (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u)
  have hhZ : Measurable[ℱ_pre u] (alg4HatZeta M T B W δ beta0 S O η u) := by
    rw [show alg4HatZeta M T B W δ beta0 S O η u = fun ω ↦
        alg4Zeta M T δ S (alg4Prefix M T B W δ beta0 S O η u ω).2.2 ω from
      funext fun ω ↦ alg4HatZeta_def M T B W δ beta0 S O η u ω]
    exact measurable_eval_nat_le u (fun n hn ↦ measurable_alg4Zeta_of_past M T δ n (hS_past n hn))
      hlast (alg4Prefix_lastIdx_le M T B W δ beta0 S O η u)
  obtain ⟨htT1, htT2, htT3⟩ := measurable_ucbContextBestTuple M.phi htV htTh htR htP htZ
  obtain ⟨hhT1, hhT2, hhT3⟩ := measurable_ucbContextBestTuple M.phi hhV hhTh hhR hhP hhZ
  obtain ⟨htp1, htp2⟩ := measurable_ucbBestPair (htV.mono (h_pre_ctx u) le_rfl)
    (htTh.mono (h_pre_ctx u) le_rfl) (htR.mono (h_pre_ctx u) le_rfl)
    fun a ↦ (Measurable.of_discrete (f := fun k : Fin K ↦ M.phi k a)).comp (hS u)
  have hsame := measurableSet_eq_fun (htT1.mono (h_pre_ctx u) le_rfl)
    (hhT1.mono (h_pre_ctx u) le_rfl)
  have hphi_tp := (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
    ((hS u).prodMk htp1)
  have hfeat_t := measurable_weighted_feature_eval M (htT3.mono (h_pre_ctx u) le_rfl)
    (htT1.mono (h_pre_ctx u) le_rfl)
  have hdelta := (measurable_inner_pair.comp (hphi_tp.prodMk htp2)).sub
    (measurable_inner_pair.comp (hfeat_t.prodMk (htT2.mono (h_pre_ctx u) le_rfl)))
  have hdVec := measurable_empLearnDiff M (htT3.mono (h_pre_ctx u) le_rfl)
    (htT1.mono (h_pre_ctx u) le_rfl) (hhT1.mono (h_pre_ctx u) le_rfl)
  have hpd := measurable_pdStep_out B beta0 u hsame hdelta hdVec
    (hy.mono (h_pre_ctx u) le_rfl) (hsum.mono (h_pre_ctx u) le_rfl)
  have hact : Measurable[ℱ_act u] (alg4Action M T B W δ beta0 S O η u) :=
    Measurable.ite ((hO u) (measurableSet_singleton 1))
      (htp1.mono (h_ctx_act u) le_rfl) (hhT1.mono ((h_pre_ctx u).trans (h_ctx_act u)) le_rfl)
  have hcov : Measurable[ℱ_act u] (alg4FullCovariates M T B W δ beta0 S O η u) :=
    (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
      (((hS u).mono (h_ctx_act u) le_rfl).prodMk hact)
  have hacts' : ∀ k, Measurable[ℱ_pre (u + 1)]
      (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η (u + 1) ω).1 k) := fun k ↦ by
    simp_rw [alg4Prefix_succ_fst]
    by_cases hku : k = u
    · subst hku; simpa [Function.update] using hact.mono (h_act_pre k) le_rfl
    · simpa [Function.update, hku] using (hacts k).mono (hpre_mono (Nat.le_succ u)) le_rfl
  have hlast' : Measurable[ℱ_pre (u + 1)]
      (fun ω ↦ (alg4Prefix M T B W δ beta0 S O η (u + 1) ω).2.2) := by
    simp_rw [alg4Prefix_succ_lastIdx]
    exact (Measurable.ite ((hO u) (measurableSet_singleton 1)) measurable_const
      (hlast.mono ((h_pre_ctx u).trans (h_ctx_act u)) le_rfl)).mono (h_act_pre u) le_rfl
  exact ⟨htV, htTh, htR, htP, htZ, htT1, htT2, htT3, hhT1, hhT2, hhT3, htp1, htp2,
    hpd.2.2.1, hpd.2.2.2, hact, hcov,
    hacts', hpd.1.mono ((h_ctx_act u).trans (h_act_pre u)) le_rfl,
    hpd.2.1.mono ((h_ctx_act u).trans (h_act_pre u)) le_rfl, hlast'⟩

/-- Filtration adaptedness of every Algorithm E.2 trajectory component at round `t`. -/
theorem alg4_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ} (hS : ∀ t, Measurable[ℱ_ctx t] (S t))
    (hO : ∀ t, Measurable[ℱ_act t] (O t)) (hη : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (t : ℕ) :
    Measurable[ℱ_pre t] (alg4TildeV M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (alg4TildeThetaBar M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (alg4TildeRadius M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (alg4PHat M S t) ∧
      Measurable[ℱ_pre t] (alg4Zeta M T δ S t) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η t ω).2.1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4TildeTuple M T B W δ beta0 S O η t ω).2.2) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η t ω).2.1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg4HatTuple M T B W δ beta0 S O η t ω).2.2) ∧
      Measurable[ℱ_ctx t] (fun ω ↦ (alg4TildePrimePair M T B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_ctx t] (fun ω ↦ (alg4TildePrimePair M T B W δ beta0 S O η t ω).2) ∧
      Measurable[ℱ_ctx t] (alg4RevealProb M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_ctx t] (alg4BetaFinal M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_act t] (alg4Action M T B W δ beta0 S O η t) ∧
      Measurable[ℱ_act t] (alg4FullCovariates M T B W δ beta0 S O η t) := by
  have hpref : ∀ u, Alg4PrefMeas ℱ_pre M T B W δ beta0 S O η u := by
    intro u; induction u with
    | zero =>
      exact ⟨fun _ ↦ measurable_const, measurable_const, measurable_const, measurable_const⟩
    | succ u ih =>
      exact (alg4_step_meas h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη u
        ih).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm := alg4_step_meas h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη t (hpref t)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Pathwise primal-dual feasibility and learning-constraint invariants for Algorithm E.2
(via Algorithm 1, `alg:primal-dual-step-constraint`). -/
theorem alg4Prefix_pd_invariants {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    0 ≤ (alg4Prefix M T B W δ beta0 S O η t ω).2.1.y ∧
      (alg4Prefix M T B W δ beta0 S O η t ω).2.1.sumO ≤ B ∧
      (alg4Prefix M T B W δ beta0 S O η (t + 1) ω).2.1.sumO =
        (alg4Prefix M T B W δ beta0 S O η t ω).2.1.sumO +
          alg4RevealProb M T B W δ beta0 S O η t ω ∧
      0 ≤ alg4RevealProb M T B W δ beta0 S O η t ω ∧
      alg4RevealProb M T B W δ beta0 S O η t ω ≤ 1 ∧
      empLearnDiff M (alg4TildeTuple M T B W δ beta0 S O η t ω).2.2
          (alg4TildeTuple M T B W δ beta0 S O η t ω).1
          (alg4HatTuple M T B W δ beta0 S O η t ω).1 *
          (1 - alg4RevealProb M T B W δ beta0 S O η t ω) ≤
        alg4BetaFinal M T B W δ beta0 S O η t ω ∧
      0 ≤ alg4BetaFinal M T B W δ beta0 S O η t ω ∧
      alg4BetaFinal M T B W δ beta0 S O η t ω ≤
        empLearnDiff M (alg4TildeTuple M T B W δ beta0 S O η t ω).2.2
          (alg4TildeTuple M T B W δ beta0 S O η t ω).1
          (alg4HatTuple M T B W δ beta0 S O η t ω).1 := by
  let dlt : ℕ → ℝ := fun u ↦
    inner ℝ (M.phi (S u ω) (alg4TildePrimePair M T B W δ beta0 S O η u ω).1)
      (alg4TildePrimePair M T B W δ beta0 S O η u ω).2 -
      inner ℝ (∑ k, (alg4TildeTuple M T B W δ beta0 S O η u ω).2.2 k •
        M.phi k (alg4TildeTuple M T B W δ beta0 S O η u ω).1)
        (alg4TildeTuple M T B W δ beta0 S O η u ω).2.1
  let dVec : ℕ → ℝ := fun u ↦
    empLearnDiff M (alg4TildeTuple M T B W δ beta0 S O η u ω).2.2
      (alg4TildeTuple M T B W δ beta0 S O η u ω).1
      (alg4HatTuple M T B W δ beta0 S O η u ω).1
  have hstate : ∀ u, 0 ≤ (alg4Prefix M T B W δ beta0 S O η u ω).2.1.y ∧
      (alg4Prefix M T B W δ beta0 S O η u ω).2.1.sumO ≤ B := by
    intro u; induction u with
    | zero => exact ⟨le_rfl, hB.le⟩
    | succ u ih =>
      rw [alg4Prefix_succ_pd]; dsimp only [alg4PDStep]
      have hs := primalDualLearnStep_invariant hB (fun _ ↦
        (alg4TildeTuple M T B W δ beta0 S O η u ω).1 =
          (alg4HatTuple M T B W δ beta0 S O η u ω).1)
        (fun _ ↦ dlt u) (fun _ ↦ dVec u) beta0 u
        (alg4Prefix M T B W δ beta0 S O η u ω).2.1 ih.1 ih.2 (empLearnDiff_nonneg _ _ _ _) (hβ u)
      exact ⟨hs.1, hs.2.1⟩
  have hs := primalDualLearnStep_invariant hB (fun _ ↦
    (alg4TildeTuple M T B W δ beta0 S O η t ω).1 =
      (alg4HatTuple M T B W δ beta0 S O η t ω).1)
    (fun _ ↦ dlt t) (fun _ ↦ dVec t) beta0 t
    (alg4Prefix M T B W δ beta0 S O η t ω).2.1 (hstate t).1 (hstate t).2
    (empLearnDiff_nonneg _ _ _ _) (hβ t)
  rw [alg4Prefix_succ_pd]; exact ⟨(hstate t).1, (hstate t).2, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩

/-- Total reveal-budget feasibility `∑ t : Fin T, alg4RevealProb ... t ω ≤ B`. -/
theorem sum_alg4RevealProb_le {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (W δ : ℝ) {beta0 : ℕ → ℝ}
    (hβ : ∀ t, 0 ≤ beta0 t) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ t : Fin T, alg4RevealProb M T B W δ beta0 S O η t.1 ω ≤ B := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ alg4RevealProb M T B W δ beta0 S O η t ω)]
  have hsum : ∀ n, ∑ t ∈ Finset.range n, alg4RevealProb M T B W δ beta0 S O η t ω =
      (alg4Prefix M T B W δ beta0 S O η n ω).2.1.sumO := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, (alg4Prefix_pd_invariants M T hB W δ hβ S O η n ω).2.2.1]
  rw [hsum T]; exact (alg4Prefix_pd_invariants M T hB W δ hβ S O η T ω).2.1

end MeasurabilityAndInvariants

/-! ### 4. Joint `1 - 3δ` Parameter-Context Concentration -/

section Concentration

/-- Proposition D.2 (`prop:concentration`): simultaneous time-uniform ridge confidence ellipsoid
for Algorithm E.2's revealer estimator `θ̄_t` under `λ = 1 / W^2`. -/
theorem alg4_ridge_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) :
    P.real {ω | ∃ n, alg4TildeRadius M T B W δ beta0 S O η n ω <
      Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
        (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω)} ≤ δ := by
  have hlam : 0 < 1 / W ^ 2 := by positivity
  have hx : StronglyAdapted ℱ_act (alg4FullCovariates M T B W δ beta0 S O η) :=
    fun k ↦ (alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas
      k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.stronglyMeasurable
  have hconc := ProbabilityTheory.measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le
    ℱ_act P hx hη zero_lt_one hlam hδ M.thetaStar
  simp only [Fintype.card_fin] at hconc
  have hsub : {ω | ∃ n, alg4TildeRadius M T B W δ beta0 S O η n ω <
      Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
        (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω)} ⊆
      {ω | ∃ n, Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2)
          (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω) n)
          (M.thetaStar - Matrix.ridgeEstimator (1 / W ^ 2)
            (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω)
            (fun k ↦ inner ℝ M.thetaStar (alg4FullCovariates M T B W δ beta0 S O η k ω) +
              η k ω) n) >
        Real.sqrt (1 / W ^ 2) * ‖M.thetaStar‖ +
          1 * Real.sqrt (2 * Real.log (1 / δ) +
            Real.log ((Matrix.ridgeDesign (1 / W ^ 2)
              (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω) n).det /
                (1 / W ^ 2) ^ d))} := by
    rintro ω ⟨n, hn⟩
    rw [alg4TildeV_eq_full, alg4TildeThetaBar_eq_full] at hn
    have hlam_theta : Real.sqrt (1 / W ^ 2) * ‖M.thetaStar‖ ≤ 1 := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hW.le]
      exact (mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr hW.le)).trans_eq
        (inv_mul_cancel₀ hW.ne')
    have hrad : alg4TildeRadius M T B W δ beta0 S O η n ω = 1 + Real.sqrt (2 * Real.log (1 / δ) +
        Real.log ((Matrix.ridgeDesign (1 / W ^ 2)
          (fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω) n).det / (1 / W ^ 2) ^ d)) := by
      rw [alg4TildeRadius_def, alg3Radius_def, alg4TildeV_eq_full]
    refine ⟨n, ?_⟩
    change _ < _
    dsimp only [alg4FullResponses] at hn
    linarith
  exact (measureReal_mono hsub).trans hconc

/-- Simultaneous good concentration event for Algorithm E.2: both `θ_* ∈ C̃_n` for all `n ≤ T`
and `p^* ∈ P̃_t` for all `t < T`. -/
def alg4GoodEvent {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) : Set Ω :=
  {ω | (∀ n ≤ T, Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
      (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω) ≤
        alg4TildeRadius M T B W δ beta0 S O η n ω) ∧
    (∀ t : Fin T, ∀ k : Fin K,
      |M.pStar k - alg4PHat M S t.1 ω k| ≤ alg4Zeta M T δ S t.1 ω k)}

theorem alg4GoodEvent_def {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) :
    alg4GoodEvent M T B W δ beta0 S O η =
      {ω | (∀ n ≤ T, Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
          (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω) ≤
            alg4TildeRadius M T B W δ beta0 S O η n ω) ∧
        (∀ t : Fin T, ∀ k : Fin K,
          |M.pStar k - alg4PHat M S t.1 ω k| ≤ alg4Zeta M T δ S t.1 ω k)} := by rfl

@[simp]
theorem mem_alg4GoodEvent_iff {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (ω : Ω) :
    ω ∈ alg4GoodEvent M T B W δ beta0 S O η ↔
      (∀ n ≤ T, Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
          (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω) ≤
            alg4TildeRadius M T B W δ beta0 S O η n ω) ∧
        (∀ t : Fin T, ∀ k : Fin K,
          |M.pStar k - alg4PHat M S t.1 ω k| ≤ alg4Zeta M T δ S t.1 ω k) := by
  rw [alg4GoodEvent_def]; rfl

/-- Joint failure probability bound `P((alg4GoodEvent)ᶜ) ≤ 3 * δ` for Algorithm E.2
(combining Proposition D.2, `prop:concentration`, and Lemma E.2, `lemma:Cont-distr`). -/
theorem alg4_good_event_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d T : ℕ} [NeZero K] [NeZero A] [NeZero T]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hS_dist : ∀ t k, P.real {ω | S t ω = k} = M.pStar k)
    (hW : 0 < W) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : ‖M.thetaStar‖ ≤ W) :
    P.real (alg4GoodEvent M T B W δ beta0 S O η)ᶜ ≤ 3 * δ := by
  let E₁ : Set Ω := {ω | ∃ n, alg4TildeRadius M T B W δ beta0 S O η n ω <
    Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η n ω)
      (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω)}
  let E₂ : Set Ω := {ω | ∃ t : Fin T, ∃ k : Fin K,
    contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
      (contextCount (fun i ↦ S i ω) k t) <
    |M.pStar k - empContextDist (fun i ↦ S i ω) t k|}
  have hsub : (alg4GoodEvent M T B W δ beta0 S O η)ᶜ ⊆ E₁ ∪ E₂ := by
    intro ω hω
    rw [Set.mem_compl_iff, mem_alg4GoodEvent_iff, not_and_or] at hω
    rcases hω with h1 | h2
    · push Not at h1
      obtain ⟨n, _, hn⟩ := h1
      exact Or.inl ⟨n, hn⟩
    · push Not at h2
      obtain ⟨t, k, hk⟩ := h2
      exact Or.inr ⟨t, k, hk⟩
  have hS_mΩ : ∀ t, Measurable (S t) := fun t ↦
    (hS t).mono ((h_ctx_act t).trans (ℱ_act.le t)) le_rfl
  have h1 := alg4_ridge_concentration h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO
    hη_meas hη hW hδ0 hθ
  have h2 := context_dist_concentration_all (T := T) M hδ0 hδ1 hS_mΩ hS_indep hS_dist
  calc P.real (alg4GoodEvent M T B W δ beta0 S O η)ᶜ
      ≤ P.real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ P.real E₁ + P.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ δ + 2 * δ := add_le_add h1 h2
    _ = 3 * δ := by ring

end Concentration

end Papers.arxiv_2305_18511

end
