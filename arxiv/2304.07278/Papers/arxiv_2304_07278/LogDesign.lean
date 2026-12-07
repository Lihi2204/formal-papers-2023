module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic

/-!
# Regularized Log-Design Optimality and Kiefer–Wolfowitz Duality

This module formalizes the regularized log-design optimization functionals and Kiefer–Wolfowitz
duality theorem used by the reward-agnostic exploration subroutines in
`arXiv:2304.07278`:

1. **Regularized log-design functionals**: `Papers.arxiv_2304_07278.logDesignObj`,
   `Papers.arxiv_2304_07278.logDesignFirstVar`, `Papers.arxiv_2304_07278.logDesignRatio`,
   and their `PMF`
   wrappers `logDesignObjPMF`, `logDesignFirstVarPMF`, and `logDesignRatioPMF`, together with
   decomposition/monotonicity lemmas, the Euler ratio identity, and single-step (`S × A`) and
   full-horizon (`Fin H × S × A`) MDP occupancy specializations.
2. **Kiefer–Wolfowitz regularized log-design optimality**: existence of global simplex/PMF
   maximizers and the uniform dual bound `logDesignRatio ≤ |ℐ|` (hence `logDesignFirstVar ≤ |ℐ|`,
   strictly `< |ℐ|` when `ℐ` is nonempty and `0 < ε`), specialized to finite-horizon MDPs with
   regularization `1 / (K * H)`.

## Main declarations

- `Papers.arxiv_2304_07278.logDesignObj`, `Papers.arxiv_2304_07278.logDesignFirstVar`,
  `Papers.arxiv_2304_07278.logDesignRatio`, `Papers.arxiv_2304_07278.logDesignObjPMF`,
  `Papers.arxiv_2304_07278.logDesignFirstVarPMF`, `Papers.arxiv_2304_07278.logDesignRatioPMF`.
- `Papers.arxiv_2304_07278.logDesignRatio_eq_logDesignFirstVar_add`,
  `Papers.arxiv_2304_07278.logDesignFirstVar_le_logDesignRatio`,
  `Papers.arxiv_2304_07278.isMaxOn_logDesignRatio_iff_isMaxOn_logDesignFirstVar`,
  `Papers.arxiv_2304_07278.sum_mul_logDesignRatio_eq_card`.
- `Papers.arxiv_2304_07278.stepOccupancyPair`, `Papers.arxiv_2304_07278.mdpOccupancyTriple`.
- `Papers.arxiv_2304_07278.exists_isMaxOn_logDesignObj`,
  `Papers.arxiv_2304_07278.exists_pmf_isMaxOn_logDesignObj`,
  `Papers.arxiv_2304_07278.logDesignRatio_le_card_of_isMaxOn`,
  `Papers.arxiv_2304_07278.logDesignFirstVar_le_card_of_isMaxOn`,
  `Papers.arxiv_2304_07278.exists_pmf_isMaxOn_mdpLogDesignObj`,
  `Papers.arxiv_2304_07278.kieferWolfowitz_mdp_ratio_le`,
  `Papers.arxiv_2304_07278.kieferWolfowitz_mdp_firstVar_le`.

## Source correspondence

Source files in `arXiv:2304.07278`:

- `algorithm.tex`: `logDesignObj`, `logDesignFirstVar`,
  `logDesignRatio`, `logDesignObjPMF`, `logDesignFirstVarPMF`, `logDesignRatioPMF`,
  `logDesignRatio_eq_logDesignFirstVar_add`, `stepOccupancyPair`, `mdpOccupancyTriple`.
- `algorithm.tex` Lemma:
  `exists_isMaxOn_logDesignObj`, `exists_pmf_isMaxOn_logDesignObj`,
  `logDesignRatio_le_card_of_isMaxOn`, `logDesignFirstVar_lt_card_of_isMaxOn`,
  `logDesignFirstVar_le_card_of_isMaxOn`, `exists_pmf_isMaxOn_mdpLogDesignObj`,
  `kieferWolfowitz_mdp_ratio_le`, `kieferWolfowitz_mdp_firstVar_le`.

## Formalization Notes

None.
-/

public section

open Finset PaperLib.Optimization.SimplexMixture
open scoped BigOperators

open ProbabilityTheory

namespace Papers.arxiv_2304_07278

/-! ### 1. Regularized log-design functionals and MDP occupancy specializations -/

section LogDesignFunctionals

variable {Pol ℐ : Type*} [Fintype Pol]

/-- Regularized log-design objective `∑ i : ℐ, Real.log (ε + ∑ π : Pol, μ π * dHat π i)`. -/
noncomputable def logDesignObj [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) : ℝ :=
  ∑ i : ℐ, Real.log (ε + ∑ π : Pol, μ π * dHat π i)

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignObj`. -/
lemma logDesignObj_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) :
    logDesignObj ε dHat μ = ∑ i : ℐ, Real.log (ε + ∑ π : Pol, μ π * dHat π i) := by
  rfl

/-- First variation `δf(μ)(π) = ∑ i : ℐ, dHat π i / (ε + ∑ π' : Pol, μ π' * dHat π' i)` of the
regularized log-design objective at `μ`. -/
noncomputable def logDesignFirstVar [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ)
    (π : Pol) : ℝ :=
  ∑ i : ℐ, dHat π i / (ε + ∑ π' : Pol, μ π' * dHat π' i)

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignFirstVar`. -/
lemma logDesignFirstVar_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) :
    logDesignFirstVar ε dHat μ =
      fun π ↦ ∑ i : ℐ, dHat π i / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
  rfl

@[simp, grind =]
lemma logDesignFirstVar_apply [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ)
    (π : Pol) :
    logDesignFirstVar ε dHat μ π =
      ∑ i : ℐ, dHat π i / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
  rfl

/-- Shifted ratio functional
`g(π, dHat, μ) = ∑ i : ℐ, (ε + dHat π i) / (ε + ∑ π', μ π' * dHat π' i)`. -/
noncomputable def logDesignRatio [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ)
    (π : Pol) : ℝ :=
  ∑ i : ℐ, (ε + dHat π i) / (ε + ∑ π' : Pol, μ π' * dHat π' i)

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignRatio`. -/
lemma logDesignRatio_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) :
    logDesignRatio ε dHat μ =
      fun π ↦ ∑ i : ℐ, (ε + dHat π i) / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
  rfl

@[simp, grind =]
lemma logDesignRatio_apply [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ)
    (π : Pol) :
    logDesignRatio ε dHat μ π =
      ∑ i : ℐ, (ε + dHat π i) / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
  rfl

/-- `PMF` wrapper for `Papers.arxiv_2304_07278.logDesignObj` via `PMF.toProbDist`. -/
noncomputable def logDesignObjPMF [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) : ℝ :=
  logDesignObj ε dHat μ.toProbDist

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignObjPMF`. -/
lemma logDesignObjPMF_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    logDesignObjPMF ε dHat μ = logDesignObj ε dHat μ.toProbDist := by
  rfl

@[simp, grind =]
lemma logDesignObjPMF_apply [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    logDesignObjPMF ε dHat μ =
      ∑ i : ℐ, Real.log (ε + ∑ π : Pol, (μ π).toReal * dHat π i) := by
  simp only [logDesignObjPMF_def, logDesignObj_def, PMF.toProbDist_apply]

/-- `PMF` wrapper for `Papers.arxiv_2304_07278.logDesignFirstVar` via `PMF.toProbDist`. -/
noncomputable def logDesignFirstVarPMF [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol)
    (π : Pol) : ℝ :=
  logDesignFirstVar ε dHat μ.toProbDist π

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignFirstVarPMF`. -/
lemma logDesignFirstVarPMF_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    logDesignFirstVarPMF ε dHat μ = logDesignFirstVar ε dHat μ.toProbDist := by
  rfl

@[simp, grind =]
lemma logDesignFirstVarPMF_apply [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol)
    (π : Pol) :
    logDesignFirstVarPMF ε dHat μ π =
      ∑ i : ℐ, dHat π i / (ε + ∑ π' : Pol, (μ π').toReal * dHat π' i) := by
  simp only [logDesignFirstVarPMF_def, logDesignFirstVar_apply, PMF.toProbDist_apply]

/-- `PMF` wrapper for `Papers.arxiv_2304_07278.logDesignRatio` via `PMF.toProbDist`. -/
noncomputable def logDesignRatioPMF [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol)
    (π : Pol) : ℝ :=
  logDesignRatio ε dHat μ.toProbDist π

/-- Unfolding formula for `Papers.arxiv_2304_07278.logDesignRatioPMF`. -/
lemma logDesignRatioPMF_def [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    logDesignRatioPMF ε dHat μ = logDesignRatio ε dHat μ.toProbDist := by
  rfl

@[simp, grind =]
lemma logDesignRatioPMF_apply [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol)
    (π : Pol) :
    logDesignRatioPMF ε dHat μ π =
      ∑ i : ℐ, (ε + dHat π i) / (ε + ∑ π' : Pol, (μ π').toReal * dHat π' i) := by
  simp only [logDesignRatioPMF_def, logDesignRatio_apply, PMF.toProbDist_apply]

theorem add_sum_mul_nonneg {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ π, 0 ≤ μ π) (hd : ∀ π i, 0 ≤ dHat π i) (i : ℐ) :
    0 ≤ ε + ∑ π : Pol, μ π * dHat π i :=
  add_nonneg hε (Finset.sum_nonneg fun π _ ↦ mul_nonneg (hμ π) (hd π i))

theorem add_sum_mul_pos {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 < ε) (hμ : ∀ π, 0 ≤ μ π) (hd : ∀ π i, 0 ≤ dHat π i) (i : ℐ) :
    0 < ε + ∑ π : Pol, μ π * dHat π i :=
  add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun π _ ↦ mul_nonneg (hμ π) (hd π i))

/-- Exact decomposition of `logDesignRatio` into `logDesignFirstVar` plus a `π`-independent
regularization shift. -/
theorem logDesignRatio_eq_logDesignFirstVar_add [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : Pol → ℝ) (π : Pol) :
    logDesignRatio ε dHat μ π =
      logDesignFirstVar ε dHat μ π + ∑ i : ℐ, ε / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
  simp only [logDesignRatio_apply, logDesignFirstVar_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_div, add_comm]

/-- Nonnegativity of `logDesignFirstVar` for nonnegative regularization, weights, and features. -/
theorem logDesignFirstVar_nonneg [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ π, 0 ≤ μ π) (hd : ∀ π i, 0 ≤ dHat π i) (π : Pol) :
    0 ≤ logDesignFirstVar ε dHat μ π :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (hd π i) (add_sum_mul_nonneg hε hμ hd i)

/-- The first variation is bounded above by the shifted ratio functional whenever `0 ≤ ε`,
`0 ≤ μ`, and `0 ≤ dHat`. -/
theorem logDesignFirstVar_le_logDesignRatio [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ π, 0 ≤ μ π) (hd : ∀ π i, 0 ≤ dHat π i) (π : Pol) :
    logDesignFirstVar ε dHat μ π ≤ logDesignRatio ε dHat μ π := by
  rw [logDesignRatio_eq_logDesignFirstVar_add]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ div_nonneg hε (add_sum_mul_nonneg hε hμ hd i))

/-- Strict inequality `logDesignFirstVar < logDesignRatio` when `ℐ` is nonempty and `0 < ε`. -/
theorem logDesignFirstVar_lt_logDesignRatio [Fintype ℐ] [Nonempty ℐ] {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ} (hε : 0 < ε) (hμ : ∀ π, 0 ≤ μ π)
    (hd : ∀ π i, 0 ≤ dHat π i) (π : Pol) :
    logDesignFirstVar ε dHat μ π < logDesignRatio ε dHat μ π := by
  rw [logDesignRatio_eq_logDesignFirstVar_add]
  exact lt_add_of_pos_right _ (Finset.sum_pos
    (fun i _ ↦ div_pos hε (add_sum_mul_pos hε hμ hd i)) Finset.univ_nonempty)

/-- Nonnegativity of `logDesignRatio` for nonnegative regularization, weights, and features. -/
theorem logDesignRatio_nonneg [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ π, 0 ≤ μ π) (hd : ∀ π i, 0 ≤ dHat π i) (π : Pol) :
    0 ≤ logDesignRatio ε dHat μ π :=
  (logDesignFirstVar_nonneg hε hμ hd π).trans (logDesignFirstVar_le_logDesignRatio hε hμ hd π)

/-- Comparing `logDesignRatio` at two policies is unconditionally equivalent to comparing
`logDesignFirstVar` at those policies. -/
theorem logDesignRatio_le_logDesignRatio_iff [Fintype ℐ] (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : Pol → ℝ) (π₁ π₂ : Pol) :
    logDesignRatio ε dHat μ π₁ ≤ logDesignRatio ε dHat μ π₂ ↔
      logDesignFirstVar ε dHat μ π₁ ≤ logDesignFirstVar ε dHat μ π₂ := by
  rw [logDesignRatio_eq_logDesignFirstVar_add, logDesignRatio_eq_logDesignFirstVar_add,
    add_le_add_iff_right]

/-- Maximizing `logDesignRatio` over all policies `π : Pol` is unconditionally equivalent to
maximizing `logDesignFirstVar` over all policies `π : Pol`. -/
theorem isMaxOn_logDesignRatio_iff_isMaxOn_logDesignFirstVar [Fintype ℐ] (ε : ℝ)
    (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) (π₀ : Pol) :
    IsMaxOn (logDesignRatio ε dHat μ) Set.univ π₀ ↔
      IsMaxOn (logDesignFirstVar ε dHat μ) Set.univ π₀ := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    logDesignRatio_le_logDesignRatio_iff]

/-- Expectation identity `∑ π, μ π * logDesignRatio ε dHat μ π = Fintype.card ℐ` for any
probability distribution `μ` when `0 < ε` and `0 ≤ dHat`. -/
theorem sum_mul_logDesignRatio_eq_card [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) (hμ : IsProbDist μ) :
    ∑ π : Pol, μ π * logDesignRatio ε dHat μ π = (Fintype.card ℐ : ℝ) := by
  simp only [logDesignRatio_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : ℐ,
      (∑ π : Pol, μ π * ((ε + dHat π i) / (ε + ∑ π' : Pol, μ π' * dHat π' i))) = 1 := fun i ↦ by
    have hpos := add_sum_mul_pos hε hμ.nonneg hd i
    have hnum : (∑ π : Pol, μ π * (ε + dHat π i)) = ε + ∑ π : Pol, μ π * dHat π i := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    calc
      (∑ π : Pol, μ π * ((ε + dHat π i) / (ε + ∑ π' : Pol, μ π' * dHat π' i)))
          = (∑ π : Pol, μ π * (ε + dHat π i)) / (ε + ∑ π' : Pol, μ π' * dHat π' i) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun π _ ↦ (mul_div_assoc _ _ _).symm
      _ = 1 := by rw [hnum, div_self hpos.ne']
  simp [hterm]

end LogDesignFunctionals

section MDPOccupancySpecializations

variable {H : ℕ} {S A : Type*}

/-- Uncurried single-step occupancy map `(Fin H → S → A) → S × A → ℝ` for step-wise exploration. -/
def stepOccupancyPair (dHatStep : (Fin H → S → A) → S → A → ℝ)
    (π : Fin H → S → A) (p : S × A) : ℝ :=
  dHatStep π p.1 p.2

/-- Unfolding formula for `Papers.arxiv_2304_07278.stepOccupancyPair`. -/
lemma stepOccupancyPair_def (dHatStep : (Fin H → S → A) → S → A → ℝ) :
    stepOccupancyPair dHatStep = fun π p ↦ dHatStep π p.1 p.2 := by
  rfl

@[simp, grind =]
lemma stepOccupancyPair_apply (dHatStep : (Fin H → S → A) → S → A → ℝ)
    (π : Fin H → S → A) (p : S × A) :
    stepOccupancyPair dHatStep π p = dHatStep π p.1 p.2 := by
  rfl

/-- Uncurried full-horizon occupancy map `(Fin H → S → A) → Fin H × S × A → ℝ`. -/
def mdpOccupancyTriple (dHat : Fin H → (Fin H → S → A) → S → A → ℝ)
    (π : Fin H → S → A) (x : Fin H × S × A) : ℝ :=
  dHat x.1 π x.2.1 x.2.2

/-- Unfolding formula for `Papers.arxiv_2304_07278.mdpOccupancyTriple`. -/
lemma mdpOccupancyTriple_def (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) :
    mdpOccupancyTriple dHat = fun π x ↦ dHat x.1 π x.2.1 x.2.2 := by
  rfl

@[simp, grind =]
lemma mdpOccupancyTriple_apply (dHat : Fin H → (Fin H → S → A) → S → A → ℝ)
    (π : Fin H → S → A) (x : Fin H × S × A) :
    mdpOccupancyTriple dHat π x = dHat x.1 π x.2.1 x.2.2 := by
  rfl

variable [Fintype S] [Fintype A] [DecidableEq S]

/-- Single-step (`ℐ = S × A`) expansion of `logDesignObjPMF`. -/
theorem logDesignObjPMF_stepOccupancyPair (ε : ℝ)
    (dHatStep : (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A)) :
    logDesignObjPMF ε (stepOccupancyPair dHatStep) μ =
      ∑ s : S, ∑ a : A, Real.log (ε + ∑ π : Fin H → S → A, (μ π).toReal * dHatStep π s a) := by
  rw [logDesignObjPMF_apply, Fintype.sum_prod_type]
  rfl

/-- Single-step (`ℐ = S × A`) expansion of `logDesignFirstVarPMF`. -/
theorem logDesignFirstVarPMF_stepOccupancyPair (ε : ℝ)
    (dHatStep : (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A))
    (π : Fin H → S → A) :
    logDesignFirstVarPMF ε (stepOccupancyPair dHatStep) μ π =
      ∑ s : S, ∑ a : A,
        dHatStep π s a / (ε + ∑ π' : Fin H → S → A, (μ π').toReal * dHatStep π' s a) := by
  rw [logDesignFirstVarPMF_apply, Fintype.sum_prod_type]
  rfl

/-- Single-step (`ℐ = S × A`) expansion of `logDesignRatioPMF`. -/
theorem logDesignRatioPMF_stepOccupancyPair (ε : ℝ)
    (dHatStep : (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A))
    (π : Fin H → S → A) :
    logDesignRatioPMF ε (stepOccupancyPair dHatStep) μ π =
      ∑ s : S, ∑ a : A,
        (ε + dHatStep π s a) / (ε + ∑ π' : Fin H → S → A, (μ π').toReal * dHatStep π' s a) := by
  rw [logDesignRatioPMF_apply, Fintype.sum_prod_type]
  rfl

/-- Full-horizon (`ℐ = Fin H × S × A`) expansion of `logDesignObjPMF`. -/
theorem logDesignObjPMF_mdpOccupancyTriple (ε : ℝ)
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A)) :
    logDesignObjPMF ε (mdpOccupancyTriple dHat) μ =
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        Real.log (ε + ∑ π : Fin H → S → A, (μ π).toReal * dHat h π s a) := by
  simp only [logDesignObjPMF_apply, Fintype.sum_prod_type, mdpOccupancyTriple_apply]

/-- Full-horizon (`ℐ = Fin H × S × A`) expansion of `logDesignFirstVarPMF`. -/
theorem logDesignFirstVarPMF_mdpOccupancyTriple (ε : ℝ)
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A))
    (π : Fin H → S → A) :
    logDesignFirstVarPMF ε (mdpOccupancyTriple dHat) μ π =
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        dHat h π s a / (ε + ∑ π' : Fin H → S → A, (μ π').toReal * dHat h π' s a) := by
  simp only [logDesignFirstVarPMF_apply, Fintype.sum_prod_type, mdpOccupancyTriple_apply]

/-- Full-horizon (`ℐ = Fin H × S × A`) expansion of `logDesignRatioPMF`. -/
theorem logDesignRatioPMF_mdpOccupancyTriple (ε : ℝ)
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) (μ : PMF (Fin H → S → A))
    (π : Fin H → S → A) :
    logDesignRatioPMF ε (mdpOccupancyTriple dHat) μ π =
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        (ε + dHat h π s a) / (ε + ∑ π' : Fin H → S → A, (μ π').toReal * dHat h π' s a) := by
  simp only [logDesignRatioPMF_apply, Fintype.sum_prod_type, mdpOccupancyTriple_apply]

end MDPOccupancySpecializations

/-! ### 2. Kiefer–Wolfowitz regularized log-design optimality -/

section KieferWolfowitz

variable {Pol ℐ : Type*} [Fintype Pol]

private lemma linearResponse_shift_eq {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hμ : IsProbDist μ) (i : ℐ) :
    linearResponse (fun i π ↦ ε + dHat π i) μ i = ε + ∑ π : Pol, μ π * dHat π i := by
  rw [linearResponse_apply]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]

private lemma mixtureLogLik_shift_eq [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hμ : IsProbDist μ) :
    mixtureLogLik (fun i π ↦ ε + dHat π i) (1 : ℐ → ℝ) μ = logDesignObj ε dHat μ := by
  rw [mixtureLogLik_def, logDesignObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.one_apply, one_mul, linearResponse_shift_eq hμ i]

private lemma psiCoord_shift_eq [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ} {μ : Pol → ℝ}
    (hμ : IsProbDist μ) (π : Pol) :
    psiCoord (fun i π ↦ ε + dHat π i) (1 : ℐ → ℝ) μ π =
      (Fintype.card ℐ : ℝ)⁻¹ * logDesignRatio ε dHat μ π := by
  rw [psiCoord_apply, logDesignRatio_apply]
  simp only [Pi.one_apply, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearResponse_shift_eq hμ i]

/-- Existence of a probability distribution `μ_b : Pol → ℝ` maximizing `logDesignObj ε dHat` on
`{μ : Pol → ℝ | IsProbDist μ}` whenever `Pol` is nonempty, `0 < ε`, and `0 ≤ dHat`. -/
theorem exists_isMaxOn_logDesignObj [Nonempty Pol] [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) :
    ∃ μ_b : Pol → ℝ, IsProbDist μ_b ∧
      IsMaxOn (logDesignObj ε dHat) {μ : Pol → ℝ | IsProbDist μ} μ_b := by
  classical
  let π₀ : Pol := Classical.arbitrary Pol
  let μ₀ : Pol → ℝ := Pi.single π₀ 1
  have hμ₀ : IsProbDist μ₀ := isProbDist_pi_single π₀
  by_cases hℐ : Nonempty ℐ
  · have hcard : 0 < Fintype.card ℐ := Fintype.card_pos
    let kern : ℐ → Pol → ℝ := fun i π ↦ ε + dHat π i
    have hpos : ∀ q : Pol → ℝ, IsProbDist q → ∀ i : ℐ, (1 : ℐ → ℝ) i ≠ 0 →
        0 < linearResponse kern q i := fun q hq i _ ↦ by
      rw [linearResponse_shift_eq hq i]
      exact add_sum_mul_pos hε hq.nonneg hd i
    obtain ⟨μ_b, hkkt, _, _, hmax⟩ := exists_isMixtureKKT_and_isMaxOn kern
      (w := (1 : ℐ → ℝ)) (fun _ ↦ zero_le_one) (by simpa using hcard)
      (fun i π ↦ add_nonneg hε.le (hd π i)) hμ₀ (hpos μ₀ hμ₀)
    have hμ_b : IsProbDist μ_b := (isMixtureKKT_iff.mp hkkt).1
    refine ⟨μ_b, hμ_b, fun q hq ↦ ?_⟩
    have hq_dist : IsProbDist q := hq
    change logDesignObj ε dHat q ≤ logDesignObj ε dHat μ_b
    rw [← mixtureLogLik_shift_eq hq_dist, ← mixtureLogLik_shift_eq hμ_b]
    exact hmax q hq_dist (hpos q hq_dist)
  · have : IsEmpty ℐ := not_nonempty_iff.mp hℐ
    exact ⟨μ₀, hμ₀, fun q _ ↦ by simp [logDesignObj_def]⟩

/-- Existence of a `PMF Pol` maximizing `logDesignObjPMF ε dHat` over all `PMF Pol`. -/
theorem exists_pmf_isMaxOn_logDesignObj [Nonempty Pol] [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) :
    ∃ μ_b : PMF Pol, IsMaxOn (logDesignObjPMF ε dHat) Set.univ μ_b := by
  obtain ⟨μ, hμ, hmax⟩ := exists_isMaxOn_logDesignObj hε hd
  refine ⟨hμ.toPMF, fun ν _ ↦ ?_⟩
  change logDesignObjPMF ε dHat ν ≤ logDesignObjPMF ε dHat hμ.toPMF
  rw [logDesignObjPMF_def, logDesignObjPMF_def, hμ.toProbDist_toPMF]
  exact hmax ν.isProbDist_toProbDist

/-- **Kiefer–Wolfowitz dual ratio bound**: for any maximizer `μ_b` of `logDesignObj ε dHat` on
`{μ : Pol → ℝ | IsProbDist μ}`, every policy `π : Pol` satisfies
`logDesignRatio ε dHat μ_b π ≤ Fintype.card ℐ`. -/
theorem logDesignRatio_le_card_of_isMaxOn [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ_b : Pol → ℝ} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) (hμ_b : IsProbDist μ_b)
    (hmax : IsMaxOn (logDesignObj ε dHat) {μ : Pol → ℝ | IsProbDist μ} μ_b) (π : Pol) :
    logDesignRatio ε dHat μ_b π ≤ (Fintype.card ℐ : ℝ) := by
  by_cases hℐ : Nonempty ℐ
  · have hcard : 0 < Fintype.card ℐ := Fintype.card_pos
    let kern : ℐ → Pol → ℝ := fun i π' ↦ ε + dHat π' i
    have hall_pos : ∀ q : Pol → ℝ, IsProbDist q → ∀ i : ℐ, (1 : ℐ → ℝ) i ≠ 0 →
        0 < linearResponse kern q i := fun q hq i _ ↦ by
      rw [linearResponse_shift_eq hq i]
      exact add_sum_mul_pos hε hq.nonneg hd i
    have hmax_mix : IsMaxOn (mixtureLogLik kern 1) {q : Pol → ℝ | IsProbDist q} μ_b :=
        fun q hq ↦ by
      have hq_dist : IsProbDist q := hq
      change mixtureLogLik kern 1 q ≤ mixtureLogLik kern 1 μ_b
      rw [mixtureLogLik_shift_eq hq_dist, mixtureLogLik_shift_eq hμ_b]
      exact hmax hq
    have hkkt := (isMaxOn_simplex_iff_isMixtureKKT kern (w := (1 : ℐ → ℝ))
      (fun _ ↦ zero_le_one) (by simpa using hcard) hall_pos hμ_b).mp hmax_mix
    have hpsi := (isMixtureKKT_iff.mp hkkt).2.1 π
    rw [psiCoord_shift_eq hμ_b π] at hpsi
    have hcard_pos : (0 : ℝ) < Fintype.card ℐ := Nat.cast_pos.mpr hcard
    calc
      logDesignRatio ε dHat μ_b π
          = (Fintype.card ℐ : ℝ) * ((Fintype.card ℐ : ℝ)⁻¹ * logDesignRatio ε dHat μ_b π) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ (Fintype.card ℐ : ℝ) * 1 := mul_le_mul_of_nonneg_left hpsi hcard_pos.le
      _ = (Fintype.card ℐ : ℝ) := mul_one _
  · have : IsEmpty ℐ := not_nonempty_iff.mp hℐ
    simp

/-- Complementary slackness for `logDesignRatio` at any maximizer `μ_b`: if `0 < μ_b π`, then
`logDesignRatio ε dHat μ_b π = Fintype.card ℐ`. -/
theorem logDesignRatio_eq_card_of_isMaxOn_of_pos [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ_b : Pol → ℝ} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) (hμ_b : IsProbDist μ_b)
    (hmax : IsMaxOn (logDesignObj ε dHat) {μ : Pol → ℝ | IsProbDist μ} μ_b)
    {π : Pol} (hπ : 0 < μ_b π) :
    logDesignRatio ε dHat μ_b π = (Fintype.card ℐ : ℝ) := by
  by_cases hℐ : Nonempty ℐ
  · have hcard : 0 < Fintype.card ℐ := Fintype.card_pos
    let kern : ℐ → Pol → ℝ := fun i π' ↦ ε + dHat π' i
    have hall_pos : ∀ q : Pol → ℝ, IsProbDist q → ∀ i : ℐ, (1 : ℐ → ℝ) i ≠ 0 →
        0 < linearResponse kern q i := fun q hq i _ ↦ by
      rw [linearResponse_shift_eq hq i]
      exact add_sum_mul_pos hε hq.nonneg hd i
    have hmax_mix : IsMaxOn (mixtureLogLik kern 1) {q : Pol → ℝ | IsProbDist q} μ_b :=
        fun q hq ↦ by
      have hq_dist : IsProbDist q := hq
      change mixtureLogLik kern 1 q ≤ mixtureLogLik kern 1 μ_b
      rw [mixtureLogLik_shift_eq hq_dist, mixtureLogLik_shift_eq hμ_b]
      exact hmax hq
    have hkkt := (isMaxOn_simplex_iff_isMixtureKKT kern (w := (1 : ℐ → ℝ))
      (fun _ ↦ zero_le_one) (by simpa using hcard) hall_pos hμ_b).mp hmax_mix
    have hpsi := (isMixtureKKT_iff.mp hkkt).2.2 π hπ
    rw [psiCoord_shift_eq hμ_b π] at hpsi
    have hcard_pos : (0 : ℝ) < Fintype.card ℐ := Nat.cast_pos.mpr hcard
    calc
      logDesignRatio ε dHat μ_b π
          = (Fintype.card ℐ : ℝ) * ((Fintype.card ℐ : ℝ)⁻¹ * logDesignRatio ε dHat μ_b π) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
      _ = (Fintype.card ℐ : ℝ) := by rw [hpsi, mul_one]
  · have : IsEmpty ℐ := not_nonempty_iff.mp hℐ
    simp

/-- Strict Kiefer–Wolfowitz bound on the unshifted first variation when `ℐ` is nonempty and
`0 < ε`: `logDesignFirstVar ε dHat μ_b π < Fintype.card ℐ`. -/
theorem logDesignFirstVar_lt_card_of_isMaxOn [Fintype ℐ] [Nonempty ℐ] {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {μ_b : Pol → ℝ} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i)
    (hμ_b : IsProbDist μ_b)
    (hmax : IsMaxOn (logDesignObj ε dHat) {μ : Pol → ℝ | IsProbDist μ} μ_b) (π : Pol) :
    logDesignFirstVar ε dHat μ_b π < (Fintype.card ℐ : ℝ) :=
  (logDesignFirstVar_lt_logDesignRatio hε hμ_b.nonneg hd π).trans_le
    (logDesignRatio_le_card_of_isMaxOn hε hd hμ_b hmax π)

/-- Kiefer–Wolfowitz bound `logDesignFirstVar ε dHat μ_b π ≤ Fintype.card ℐ` for any maximizer
`μ_b` of `logDesignObj ε dHat` on `{μ : Pol → ℝ | IsProbDist μ}`. -/
theorem logDesignFirstVar_le_card_of_isMaxOn [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ_b : Pol → ℝ} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) (hμ_b : IsProbDist μ_b)
    (hmax : IsMaxOn (logDesignObj ε dHat) {μ : Pol → ℝ | IsProbDist μ} μ_b) (π : Pol) :
    logDesignFirstVar ε dHat μ_b π ≤ (Fintype.card ℐ : ℝ) :=
  (logDesignFirstVar_le_logDesignRatio hε.le hμ_b.nonneg hd π).trans
    (logDesignRatio_le_card_of_isMaxOn hε hd hμ_b hmax π)

/-- `PMF` version of `logDesignRatio_le_card_of_isMaxOn`. -/
theorem logDesignRatioPMF_le_card_of_isMaxOn [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ_b : PMF Pol} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i)
    (hmax : IsMaxOn (logDesignObjPMF ε dHat) Set.univ μ_b) (π : Pol) :
    logDesignRatioPMF ε dHat μ_b π ≤ (Fintype.card ℐ : ℝ) := by
  refine logDesignRatio_le_card_of_isMaxOn hε hd μ_b.isProbDist_toProbDist (fun q hq ↦ ?_) π
  have hq_dist : IsProbDist q := hq
  have hle : logDesignObjPMF ε dHat hq_dist.toPMF ≤ logDesignObjPMF ε dHat μ_b :=
    hmax (Set.mem_univ hq_dist.toPMF)
  rwa [logDesignObjPMF_def, logDesignObjPMF_def, hq_dist.toProbDist_toPMF] at hle

/-- `PMF` version of `logDesignFirstVar_le_card_of_isMaxOn`. -/
theorem logDesignFirstVarPMF_le_card_of_isMaxOn [Fintype ℐ] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ_b : PMF Pol} (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i)
    (hmax : IsMaxOn (logDesignObjPMF ε dHat) Set.univ μ_b) (π : Pol) :
    logDesignFirstVarPMF ε dHat μ_b π ≤ (Fintype.card ℐ : ℝ) :=
  (logDesignFirstVar_le_logDesignRatio hε.le μ_b.isProbDist_toProbDist.nonneg hd π).trans
    (logDesignRatioPMF_le_card_of_isMaxOn hε hd hmax π)

end KieferWolfowitz

section MDPKieferWolfowitz

variable {K H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Existence of a `PMF (Fin H → S → A)` maximizing the `1 / (K * H)`-regularized MDP log-design
objective over all policy mixtures. -/
theorem exists_pmf_isMaxOn_mdpLogDesignObj [Nonempty A] (hK : 1 ≤ K) (hH : 1 ≤ H)
    {dHat : Fin H → (Fin H → S → A) → S → A → ℝ} (hd : ∀ h π s a, 0 ≤ dHat h π s a) :
    ∃ μ_b : PMF (Fin H → S → A),
      IsMaxOn (fun μ : PMF (Fin H → S → A) ↦
        ∑ h : Fin H, ∑ s : S, ∑ a : A,
          Real.log (1 / ((K : ℝ) * (H : ℝ)) +
            ∑ π : Fin H → S → A, (μ π).toReal * dHat h π s a)) Set.univ μ_b := by
  have hε : 0 < 1 / ((K : ℝ) * (H : ℝ)) := by positivity
  obtain ⟨μ_b, hmax⟩ := exists_pmf_isMaxOn_logDesignObj (Pol := Fin H → S → A)
    (ℐ := Fin H × S × A) hε (dHat := mdpOccupancyTriple dHat) fun π x ↦ hd x.1 π x.2.1 x.2.2
  refine ⟨μ_b, fun ν hν ↦ ?_⟩
  have hle := hmax hν
  simpa only [logDesignObjPMF_mdpOccupancyTriple] using hle

/-- **MDP Kiefer–Wolfowitz ratio bound**: at any global maximizer `μ_b` of the `1 / (K * H)`-
regularized MDP log-design objective, the shifted occupancy ratio is at most `H * |S| * |A|` for
every deterministic policy `π`. -/
theorem kieferWolfowitz_mdp_ratio_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {dHat : Fin H → (Fin H → S → A) → S → A → ℝ} (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    {μ_b : PMF (Fin H → S → A)}
    (hmax : IsMaxOn (fun μ : PMF (Fin H → S → A) ↦
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        Real.log (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π : Fin H → S → A, (μ π).toReal * dHat h π s a)) Set.univ μ_b)
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + dHat h π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μ_b π').toReal * dHat h π' s a)) ≤
      (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hε : 0 < 1 / ((K : ℝ) * (H : ℝ)) := by positivity
  have hmax' : IsMaxOn (logDesignObjPMF (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat))
      Set.univ μ_b := fun ν hν ↦ by
    change logDesignObjPMF (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat) ν ≤
      logDesignObjPMF (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat) μ_b
    rw [logDesignObjPMF_mdpOccupancyTriple, logDesignObjPMF_mdpOccupancyTriple]
    exact hmax hν
  have hle := logDesignRatioPMF_le_card_of_isMaxOn (Pol := Fin H → S → A) (ℐ := Fin H × S × A)
    (dHat := mdpOccupancyTriple dHat) hε (fun π' x ↦ hd x.1 π' x.2.1 x.2.2) hmax' π
  rw [logDesignRatioPMF_mdpOccupancyTriple] at hle
  refine hle.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, mul_assoc]

/-- **MDP Kiefer–Wolfowitz first-variation bound**: at any global maximizer `μ_b` of the
`1 / (K * H)`-regularized MDP log-design objective, the unshifted occupancy ratio is at most
`H * |S| * |A|` for every deterministic policy `π`. -/
theorem kieferWolfowitz_mdp_firstVar_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {dHat : Fin H → (Fin H → S → A) → S → A → ℝ} (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    {μ_b : PMF (Fin H → S → A)}
    (hmax : IsMaxOn (fun μ : PMF (Fin H → S → A) ↦
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        Real.log (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π : Fin H → S → A, (μ π).toReal * dHat h π s a)) Set.univ μ_b)
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      dHat h π s a /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μ_b π').toReal * dHat h π' s a)) ≤
      (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hε : 0 < 1 / ((K : ℝ) * (H : ℝ)) := by positivity
  have hle := logDesignFirstVar_le_logDesignRatio hε.le μ_b.isProbDist_toProbDist.nonneg
    (dHat := mdpOccupancyTriple dHat) (fun π' x ↦ hd x.1 π' x.2.1 x.2.2) π
  rw [← logDesignFirstVarPMF_def, ← logDesignRatioPMF_def,
    logDesignFirstVarPMF_mdpOccupancyTriple, logDesignRatioPMF_mdpOccupancyTriple] at hle
  exact hle.trans (kieferWolfowitz_mdp_ratio_le hK hH hd hmax π)

end MDPKieferWolfowitz

end Papers.arxiv_2304_07278
