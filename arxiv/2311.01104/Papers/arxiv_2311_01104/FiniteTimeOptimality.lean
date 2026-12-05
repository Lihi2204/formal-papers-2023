module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacai Liu, Wenye Li, Dachao Lin, Ke Wei,
   Zhihua Zhang, "On the Convergence of Projected Policy Gradient for Any Constant Step Sizes",
   arXiv:2311.01104 (v1), https://arxiv.org/abs/2311.01104v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01104.SublinearConvergence

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Iteration Optimality Conditions and Finite-Time Convergence of PPG and PQA

Finite-iteration optimality conditions for the prototype projected policy update, finite-iteration
convergence of Projected Policy Gradient (PPG) for any positive constant step size, and
self-contained sublinear and finite-iteration convergence of Projected Q-Ascent (PQA) for any
positive constant step size from Section 4.1 of `arXiv:2311.01104v1`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_01104.advantageError`,
  `Papers.arxiv_2311_01104.prototypeStep_eq_zero_outside_optActions_iff`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_prototypeUpdate_of_nonOptProb_add_err_le`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_prototypeUpdate_of_norm_val_le`:
  step-scaled advantage error `ε^π_{s,a}`, simplex-gap characterization of zero non-optimal
  mass, and one-step optimality conditions in terms of `(b^π_s, ‖ε^π_s‖_∞)` and `‖V^* - V^π‖_∞`.
- `Papers.arxiv_2311_01104.ppgFiniteTimeBound`,
  `Papers.arxiv_2311_01104.ppgSeq_norm_le_threshold_of_ge`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_ppgSeq_of_ge`:
  finite-iteration optimality bound for constant-step Projected Policy Gradient.
- `Papers.arxiv_2311_01104.pqaSeq_sublinear_convergence`,
  `Papers.arxiv_2311_01104.pqaSeq_norm_val_sub_le`,
  `Papers.arxiv_2311_01104.pqaFiniteTimeBound`,
  `Papers.arxiv_2311_01104.pqaSeq_norm_le_threshold_of_ge`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_pqaSeq_of_ge`:
  `O(1 / (k + 1))` sublinear convergence and finite-iteration optimality bound for constant-step
  Projected Q-Ascent.

## Source correspondence

Corresponds to `4.FiniteTime.tex` lines 4–154:
- `\eqref{finite_time_convergence_intuition_formualtion}`:
  `prototypeStep_eq_zero_outside_optActions_iff`.
- Lemma `\ref{lemma: condition of finite time of PPG and PQD}` and
  `\eqref{finite time condition of PPG and PQD }`:
  `isOptimalPolicy_prototypeUpdate_of_nonOptProb_add_err_le`.
- Lemma `\ref{corollary: condition of finite time of PPG and PQD w.r.t value error}`,
  `\eqref{finite time condition of PPG and PQD w.r.t value error}`, and `\eqref{formulation1}`:
  `nonOptProb_add_norm_advantageError_le` and `isOptimalPolicy_prototypeUpdate_of_norm_val_le`.
- Theorem `\ref{upper bound of k0 with constant stepsize for PPG}`, `\eqref{eq:kwtmp01}`, and
  `\eqref{upper bound of infty_error_of_PPG}`:
  `ppgFiniteTimeBound`, `ppgSeq_norm_le_threshold_of_ge`, and `isOptimalPolicy_ppgSeq_of_ge`.
- `\eqref{xiao's results for PQA}` and Theorem `\ref{upper bound of k0 with constant stepsize}`:
  `pqaSeq_sublinear_convergence`, `pqaSeq_norm_val_sub_le`, `pqaFiniteTimeBound`,
  `pqaSeq_norm_le_threshold_of_ge`, and `isOptimalPolicy_pqaSeq_of_ge`.

## Formalization Notes

None in Section 4.1.
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2311_01104

section PrototypeOptimalityConditions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Step-scaled advantage approximation error
`ε^π_{s,a} = η_s * (A^π(s, a) - A^*(s, a))` at state `s` and action `a`. -/
def advantageError [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) (a : A) : ℝ :=
  ηs * (advantage P r hγ₀ hγ₁ π s a - optAdvantage P r hγ₀ hγ₁ s a)

lemma advantageError_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) :
    advantageError P r hγ₀ hγ₁ π ηs s =
      fun a ↦ ηs * (advantage P r hγ₀ hγ₁ π s a - optAdvantage P r hγ₀ hγ₁ s a) := by rfl

@[simp, grind =]
lemma advantageError_apply [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) (a : A) :
    advantageError P r hγ₀ hγ₁ π ηs s a =
      ηs * (advantage P r hγ₀ hγ₁ π s a - optAdvantage P r hγ₀ hγ₁ s a) := by rfl

variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- The `ℓ_∞` norm of the step-scaled advantage error at state `s` is bounded by
`|η_s| * ‖V^* - V^π‖_∞`. -/
lemma norm_advantageError_le_abs [Nonempty A] (π : S → PMF A) (ηs : ℝ) (s : S) :
    ‖advantageError P r hγ₀ hγ₁ π ηs s‖ ≤
      |ηs| * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg ηs) (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs, advantageError_apply, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_optAdvantage_sub_advantage_le π s a) (abs_nonneg ηs)

/-- For nonnegative step size `0 ≤ η_s`, the `ℓ_∞` norm of `advantageError` at state `s` is
at most `η_s * ‖V^* - V^π‖_∞`. -/
lemma norm_advantageError_le [Nonempty A] (π : S → PMF A) {ηs : ℝ} (hη : 0 ≤ ηs) (s : S) :
    ‖advantageError P r hγ₀ hγ₁ π ηs s‖ ≤
      ηs * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  simpa only [abs_of_nonneg hη] using
    norm_advantageError_le_abs (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π ηs s

/-- Every state in `suboptStates` has a nonempty complement of optimal actions. -/
lemma sdiff_optActions_nonempty [Nonempty A] [DecidableEq A] {s : S}
    (hs : s ∈ suboptStates P r hγ₀ hγ₁) :
    (Finset.univ \ optActions P r hγ₀ hγ₁ s).Nonempty := by
  rw [Finset.sdiff_nonempty]; intro hsub
  exact (mem_suboptStates_iff.mp hs) (Finset.eq_univ_of_forall fun a ↦ hsub (Finset.mem_univ a))

/-- Simplex-gap characterization of when the single-state prototype update assigns zero
probability to every non-optimal action at a state `s ∈ suboptStates`. -/
lemma prototypeStep_eq_zero_outside_optActions_iff [Nonempty A] [DecidableEq A]
    (π : S → PMF A) (ηs : ℝ) {s : S} (hs : s ∈ suboptStates P r hγ₀ hγ₁) :
    (∀ a' ∉ optActions P r hγ₀ hγ₁ s, (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal = 0) ↔
      1 ≤ ∑ a ∈ optActions P r hγ₀ hγ₁ s,
        max 0 ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a -
          (Finset.univ \ optActions P r hγ₀ hγ₁ s).sup' (sdiff_optActions_nonempty hs)
            (fun a' ↦ (π s a').toReal + ηs * advantage P r hγ₀ hγ₁ π s a')) := by
  set B := optActions P r hγ₀ hγ₁ s
  set C := Finset.univ \ B
  have hdisj : Disjoint B C := disjoint_sdiff_self_right
  have hcover : ∀ a : A, a ∈ B ∨ a ∈ C := fun a ↦
    if ha : a ∈ B then Or.inl ha else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  have hiff := projSimplexPMF_eq_zero_on_iff_gap
    (fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a) hdisj hcover
    (sdiff_optActions_nonempty hs)
  dsimp only [B, C] at hiff; rw [← hiff]
  simp only [prototypeStep_def, Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- One-step optimality condition for the prototype policy update: if
`b^π_s + ‖ε^π_s‖_∞ ≤ η_s * Δ / 2` holds at every state `s`, then `prototypeUpdate` produces an
optimal policy. -/
theorem isOptimalPolicy_prototypeUpdate_of_nonOptProb_add_err_le [Nonempty A]
    (π : S → PMF A) (η : S → ℝ)
    (hcond : ∀ s : S, nonOptProb P r hγ₀ hγ₁ π s +
      ‖advantageError P r hγ₀ hγ₁ π (η s) s‖ ≤
        η s * optAdvantageGap P r hγ₀ hγ₁ / 2) :
    IsOptimalPolicy P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  classical
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro s a' ha'
  rw [prototypeUpdate_def]
  have hs : s ∈ suboptStates P r hγ₀ hγ₁ :=
    mem_suboptStates_iff.mpr fun huniv ↦ ha' (huniv ▸ Finset.mem_univ a')
  revert a' ha'
  rw [prototypeStep_eq_zero_outside_optActions_iff π (η s) hs]
  set B := optActions P r hγ₀ hγ₁ s
  set C := Finset.univ \ B
  set Δ := optAdvantageGap P r hγ₀ hγ₁
  set ε := advantageError P r hγ₀ hγ₁ π (η s) s
  set v : A → ℝ := fun a ↦ (π s a).toReal + η s * advantage P r hγ₀ hγ₁ π s a
  have hΔ_pos : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ ⟨s, hs⟩
  have hb_nn : 0 ≤ nonOptProb P r hγ₀ hγ₁ π s := nonOptProb_nonneg P r hγ₀ hγ₁ π s
  have hε_nn : 0 ≤ ‖ε‖ := norm_nonneg ε
  have hcs := hcond s
  have hη_nn : 0 ≤ η s := by by_contra hneg; push Not at hneg; nlinarith
  obtain ⟨aTilde, haTilde_mem, haTilde_eq⟩ :=
    Finset.exists_mem_eq_sup' (sdiff_optActions_nonempty hs) v
  have haTilde_not : aTilde ∉ B := (Finset.mem_sdiff.mp haTilde_mem).2
  have hpi_tilde : (π s aTilde).toReal ≤ nonOptProb P r hγ₀ hγ₁ π s := by
    rw [nonOptProb_eq_sum_sdiff]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) haTilde_mem
  have hadv_tilde : η s * Δ ≤ - (η s * optAdvantage P r hγ₀ hγ₁ s aTilde) := by
    have hneg : optAdvantage P r hγ₀ hγ₁ s aTilde < 0 :=
      optAdvantage_lt_zero_of_not_mem haTilde_not
    have hgap : Δ ≤ - optAdvantage P r hγ₀ hγ₁ s aTilde := by
      have h := optAdvantageGap_le haTilde_not; rwa [abs_of_neg hneg] at h
    linarith [mul_le_mul_of_nonneg_left hgap hη_nn]
  have hε_tilde : ε aTilde ≤ ‖ε‖ := by
    have h := norm_le_pi_norm ε aTilde; rw [Real.norm_eq_abs] at h; exact (abs_le.mp h).2
  have hpt : ∀ a ∈ B,
      (π s a).toReal + (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * ‖ε‖) ≤
        v a - C.sup' (sdiff_optActions_nonempty hs) v := fun a ha ↦ by
    dsimp only [C]; rw [haTilde_eq]
    have ha_opt : optAdvantage P r hγ₀ hγ₁ s a = 0 := mem_optActions_iff_optAdvantage.mp ha
    have hε_a : - ‖ε‖ ≤ ε a := by
      have h := norm_le_pi_norm ε a; rw [Real.norm_eq_abs] at h; exact (abs_le.mp h).1
    have hv_a : v a = (π s a).toReal + ε a := by
      simp only [v, ε, advantageError_apply, ha_opt, sub_zero]
    have hv_t : v aTilde = (π s aTilde).toReal + η s * optAdvantage P r hγ₀ hγ₁ s aTilde +
        ε aTilde := by simp only [v, ε, advantageError_apply]; ring
    rw [hv_a, hv_t]; linarith
  have hcard_ge_one : (1 : ℝ) ≤ (B.card : ℝ) :=
    Nat.one_le_cast.mpr (optActions_nonempty P r hγ₀ hγ₁ s).card_pos
  have hb_card : nonOptProb P r hγ₀ hγ₁ π s ≤ (B.card : ℝ) * nonOptProb P r hγ₀ hγ₁ π s := by
    nlinarith
  have hprod_nn : 0 ≤ (B.card : ℝ) * (η s * Δ - 2 * (nonOptProb P r hγ₀ hγ₁ π s + ‖ε‖)) :=
    mul_nonneg (by positivity) (by linarith)
  calc (1 : ℝ)
    _ ≤ 1 + (B.card : ℝ) * (η s * Δ - 2 * (nonOptProb P r hγ₀ hγ₁ π s + ‖ε‖)) := by linarith
    _ ≤ (1 - nonOptProb P r hγ₀ hγ₁ π s) +
          (B.card : ℝ) * (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * ‖ε‖) := by linarith
    _ = ∑ a ∈ B, ((π s a).toReal + (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * ‖ε‖)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← one_sub_nonOptProb_eq P r hγ₀ hγ₁ π s]
    _ ≤ ∑ a ∈ B, (v a - C.sup' (sdiff_optActions_nonempty hs) v) := Finset.sum_le_sum hpt
    _ ≤ ∑ a ∈ B, max 0 (v a - C.sup' (sdiff_optActions_nonempty hs) v) :=
          Finset.sum_le_sum fun _ _ ↦ le_max_right 0 _

/-- Pointwise upper bound `b^π_s ≤ ‖V^* - V^π‖_∞ / Δ` when `suboptStates` is nonempty. -/
lemma nonOptProb_le_norm_val_div [Nonempty A]
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty) (π : S → PMF A) (s : S) :
    nonOptProb P r hγ₀ hγ₁ π s ≤
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ / optAdvantageGap P r hγ₀ hγ₁ := by
  have hΔ : 0 < optAdvantageGap P r hγ₀ hγ₁ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
  have hle := sum_mul_nonOptProb_le_weightedVal_opt_sub_div hS (PMF.pure s) π
  rw [← weightedVal_def, weightedVal_pure, weightedVal_pure, weightedVal_pure] at hle
  refine hle.trans (div_le_div_of_nonneg_right ?_ hΔ.le)
  have hn := norm_le_pi_norm (optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hn; exact (le_abs_self _).trans hn

/-- Combined value-error bound `b^π_s + ‖ε^π_s‖_∞ ≤ (1 / Δ + η_s) * ‖V^* - V^π‖_∞` for
nonnegative step size `0 ≤ η_s` when `suboptStates` is nonempty. -/
lemma nonOptProb_add_norm_advantageError_le [Nonempty A]
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty) (π : S → PMF A) {ηs : ℝ} (hη : 0 ≤ ηs) (s : S) :
    nonOptProb P r hγ₀ hγ₁ π s + ‖advantageError P r hγ₀ hγ₁ π ηs s‖ ≤
      (1 / optAdvantageGap P r hγ₀ hγ₁ + ηs) *
        ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  have h1 := nonOptProb_le_norm_val_div (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hS π s
  have h2 := norm_advantageError_le (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π hη s
  calc nonOptProb P r hγ₀ hγ₁ π s + ‖advantageError P r hγ₀ hγ₁ π ηs s‖
    _ ≤ ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ / optAdvantageGap P r hγ₀ hγ₁ +
          ηs * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := add_le_add h1 h2
    _ = (1 / optAdvantageGap P r hγ₀ hγ₁ + ηs) *
          ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by ring

/-- When `suboptStates` is empty, every stationary policy is already optimal. -/
lemma isOptimalPolicy_of_not_suboptStates_nonempty [Nonempty A]
    (hS : ¬ (suboptStates P r hγ₀ hγ₁).Nonempty) (π : S → PMF A) :
    IsOptimalPolicy P r hγ₀ hγ₁ π := by
  rw [isOptimalPolicy_iff_support_subset_optActions]
  exact fun s a ha ↦
    False.elim (hS ⟨s, mem_suboptStates_iff.mpr fun huniv ↦ ha (huniv ▸ Finset.mem_univ a)⟩)

/-- State-value optimality condition for the prototype policy update: for nonnegative step sizes
`0 ≤ η s`, if `‖V^* - V^π‖_∞ ≤ (Δ / 2) * (η s * Δ / (1 + η s * Δ))` holds for every state `s`,
then `prototypeUpdate` outputs an optimal policy. -/
theorem isOptimalPolicy_prototypeUpdate_of_norm_val_le [Nonempty A]
    (π : S → PMF A) {η : S → ℝ} (hη : ∀ s, 0 ≤ η s)
    (hval : ∀ s : S, ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ ≤
      (optAdvantageGap P r hγ₀ hγ₁ / 2) *
        (η s * optAdvantageGap P r hγ₀ hγ₁ / (1 + η s * optAdvantageGap P r hγ₀ hγ₁))) :
    IsOptimalPolicy P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · refine isOptimalPolicy_prototypeUpdate_of_nonOptProb_add_err_le π η fun s ↦ ?_
    set Δ := optAdvantageGap P r hγ₀ hγ₁
    have hΔ : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have hηs : 0 ≤ η s := hη s
    have h1ηΔ : 0 < 1 + η s * Δ := by positivity
    calc nonOptProb P r hγ₀ hγ₁ π s + ‖advantageError P r hγ₀ hγ₁ π (η s) s‖
      _ ≤ (1 / Δ + η s) * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ :=
            nonOptProb_add_norm_advantageError_le hS π hηs s
      _ ≤ (1 / Δ + η s) * ((Δ / 2) * (η s * Δ / (1 + η s * Δ))) :=
            mul_le_mul_of_nonneg_left (hval s) (by positivity)
      _ = η s * Δ / 2 := by field_simp [hΔ.ne', h1ηΔ.ne']
  · exact isOptimalPolicy_of_not_suboptStates_nonempty hS _

end PrototypeOptimalityConditions

section PPGFiniteTime

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Iteration threshold `k_0` for finite-iteration convergence of constant-step Projected
Policy Gradient in terms of `γ`, `η`, `μMin`, `Δ`, `visitationRatio`, and `|𝒜|`. -/
def ppgFiniteTimeBound (γ η μMin Δ visitationRatio : ℝ) (cardA : ℕ) : ℕ :=
  ⌈(2 / Δ) * (1 + 1 / (η * μMin * Δ)) * (1 / (μMin * (1 - γ) ^ 2)) *
    visitationRatio * (1 + (2 + 5 * (cardA : ℝ)) / (η * μMin))⌉₊

lemma ppgFiniteTimeBound_def (γ η μMin Δ visitationRatio : ℝ) (cardA : ℕ) :
    ppgFiniteTimeBound γ η μMin Δ visitationRatio cardA =
      ⌈(2 / Δ) * (1 + 1 / (η * μMin * Δ)) * (1 / (μMin * (1 - γ) ^ 2)) *
        visitationRatio * (1 + (2 + 5 * (cardA : ℝ)) / (η * μMin))⌉₊ := by rfl

private lemma div_one_add_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  linarith

/-- For every `k ≥ ppgFiniteTimeBound`, the `ℓ_∞` value error of constant-step PPG at iteration `k`
is bounded by the state-wise one-step optimality threshold at every state `s`. -/
theorem ppgSeq_norm_le_threshold_of_ge
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    {μ : PMF S} {μMin η : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (hη : 0 < η) (π₀ : S → PMF A) {πStar : S → PMF A}
    (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) {k : ℕ}
    (hk : ppgFiniteTimeBound γ η μMin (optAdvantageGap P r hγ₀ hγ₁)
      (visitationRatioSup P hγ₀ hγ₁ μ πStar) (Fintype.card A) ≤ k) (s : S) :
    ‖optStateVal P r hγ₀ hγ₁ -
        stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)‖ ≤
      (optAdvantageGap P r hγ₀ hγ₁ / 2) *
        ((η * stateVisitation P hγ₀ hγ₁ μ
            (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k) s / (1 - γ)) *
          optAdvantageGap P r hγ₀ hγ₁ /
          (1 + (η * stateVisitation P hγ₀ hγ₁ μ
            (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k) s / (1 - γ)) *
            optAdvantageGap P r hγ₀ hγ₁)) := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · set Δ := optAdvantageGap P r hγ₀ hγ₁
    set M := visitationRatioSup P hγ₀ hγ₁ μ πStar
    set B := 1 + (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hΔ : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have hΔ_le : Δ ≤ 1 / (1 - γ) := optAdvantageGap_le_one_div hr hS
    have hdom_μ : ∀ s', stateVisitation P hγ₀ hγ₁ μ πStar s' ≠ 0 → (μ s').toReal ≠ 0 :=
      fun s' _ ↦ (lt_of_lt_of_le hμPos (hμ s')).ne'
    have hM_ge1 : 1 ≤ M := one_le_visitationRatioSup hdom_μ
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hB_ge1 : 1 ≤ B := by
      have hnn : 0 ≤ (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin) := by positivity
      linarith
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    have hμ_le1 : μMin ≤ 1 := by
      obtain ⟨s₀⟩ := ‹Nonempty S›
      have hs₀ : (μ s₀).toReal ≤ 1 := by
        rw [← PMF.sum_toReal_eq_one μ]
        exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ s₀)
      exact (hμ s₀).trans hs₀
    have hk0_pos : 1 ≤ k := by
      have hceil_pos : 0 < (2 / Δ) * (1 + 1 / (η * μMin * Δ)) *
          (1 / (μMin * (1 - γ) ^ 2)) * M * B := by positivity
      have hk0_ge1 : 1 ≤ ppgFiniteTimeBound γ η μMin Δ M (Fintype.card A) := by
        rw [ppgFiniteTimeBound_def]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hceil_pos).ne'
      exact hk0_ge1.trans hk
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0_pos
    have hk_real : (2 / Δ) * (1 + 1 / (η * μMin * Δ)) *
        (1 / (μMin * (1 - γ) ^ 2)) * M * B ≤ (k : ℝ) := by
      rw [ppgFiniteTimeBound_def] at hk
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have h1ημΔ : 0 < 1 + η * μMin * Δ := by positivity
    have hthresh_pos : 0 < (Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ)) := by positivity
    have hrecip : (2 / Δ) * (1 + 1 / (η * μMin * Δ)) =
        1 / ((Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ))) := by
      field_simp [hΔ.ne', hη.ne', hμPos.ne', h1ημΔ.ne']; ring
    set C : ℝ := (1 / (μMin * (1 - γ) ^ 2)) * M * B
    have hk_ge_div : C / ((Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ))) ≤ (k : ℝ) := by
      have heq : (2 / Δ) * (1 + 1 / (η * μMin * Δ)) *
          (1 / (μMin * (1 - γ) ^ 2)) * M * B =
          C / ((Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ))) := by
        rw [hrecip]; simp only [C]; ring
      linarith
    have hC_le : C ≤ (k : ℝ) * ((Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ))) :=
      (div_le_iff₀ hthresh_pos).mp hk_ge_div
    have hdiv_k_le : (1 / (k : ℝ)) * C ≤ (Δ / 2) * (η * μMin * Δ / (1 + η * μMin * Δ)) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hk_pos]; linarith
    have hsub :=
      ppgSeq_sublinear_convergence_init P r hγ₀ hγ₁ μ hr hμPos hμ hη π₀ πStar hStar hk0_pos
    have hnorm_le :
        ‖optStateVal P r hγ₀ hγ₁ -
            stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)‖ ≤
          (1 / (k : ℝ)) * C := by
      calc
        ‖optStateVal P r hγ₀ hγ₁ -
            stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)‖
          ≤ (weightedVal (optStateVal P r hγ₀ hγ₁) μ -
              weightedVal (stateVal P r hγ₀ hγ₁
                (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) μ) / μMin :=
              norm_optStateVal_sub_stateVal_le_div μ hμPos hμ _
        _ ≤ ((1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) * M * B) / μMin :=
              div_le_div_of_nonneg_right hsub hμPos.le
        _ = (1 / (k : ℝ)) * C := by simp only [C]; field_simp [hμPos.ne', h1γ.ne']
    have hηs_ge : η * μMin ≤ η * stateVisitation P hγ₀ hγ₁ μ
        (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k) s / (1 - γ) := by
      have hd := stateVisitation_ge_of_min (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ hμ
        (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k) s
      rw [le_div_iff₀ h1γ]
      have hmul := mul_le_mul_of_nonneg_left hd hη.le
      linarith
    have hmono := div_one_add_mono (by positivity)
      (mul_le_mul_of_nonneg_right hηs_ge hΔ.le)
    exact (hnorm_le.trans hdiv_k_le).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  · have hopt := isOptimalPolicy_of_not_suboptStates_nonempty hS
      (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)
    rw [isOptimalPolicy_iff.mp hopt, sub_self, norm_zero]
    have hΔ : 0 ≤ optAdvantageGap P r hγ₀ hγ₁ := optAdvantageGap_nonneg P r hγ₀ hγ₁
    have hd : 0 ≤ stateVisitation P hγ₀ hγ₁ μ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k) s :=
      stateVisitation_nonneg μ _ s
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    positivity

/-- Finite-iteration optimality of constant-step Projected Policy Gradient: under bounded stage
rewards `r ∈ [0, 1]`, traversal initial distribution `0 < μMin ≤ μ(s)`, and any constant step size
`η > 0`, for every `k ≥ ppgFiniteTimeBound`, the updated policy at step `k + 1` is optimal. -/
theorem isOptimalPolicy_ppgSeq_of_ge
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    {μ : PMF S} {μMin η : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (hη : 0 < η) (π₀ : S → PMF A) {πStar : S → PMF A}
    (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) {k : ℕ}
    (hk : ppgFiniteTimeBound γ η μMin (optAdvantageGap P r hγ₀ hγ₁)
      (visitationRatioSup P hγ₀ hγ₁ μ πStar) (Fintype.card A) ≤ k) :
    IsOptimalPolicy P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ (k + 1)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set πk := ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k
  set ηVec : S → ℝ := fun s ↦ η * stateVisitation P hγ₀ hγ₁ μ πk s / (1 - γ)
  have hηVec : ∀ s, 0 ≤ ηVec s := fun s ↦
    div_nonneg (mul_nonneg hη.le (stateVisitation_nonneg μ πk s)) h1γ.le
  have hthresh : ∀ s, ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ πk‖ ≤
      (optAdvantageGap P r hγ₀ hγ₁ / 2) *
        (ηVec s * optAdvantageGap P r hγ₀ hγ₁ / (1 + ηVec s * optAdvantageGap P r hγ₀ hγ₁)) :=
    ppgSeq_norm_le_threshold_of_ge hr hμPos hμ hη π₀ hStar hk
  have hopt := isOptimalPolicy_prototypeUpdate_of_norm_val_le πk hηVec hthresh
  have heq : ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ (k + 1) =
      prototypeUpdate P r hγ₀ hγ₁ πk ηVec := by
    ext s a; rw [ppgSeq_succ, ppgStep_def, prototypeUpdate_def]
  rwa [heq]

end PPGFiniteTime

section PQASublinearAndFiniteTime

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Squared Euclidean distance between simplex embeddings equals the coordinatewise sum of
squares. -/
lemma norm_sq_pmfToLp_sub_eq (p q : PMF A) :
    ‖pmfToLp p - pmfToLp q‖ ^ 2 = ∑ a : A, ((p a).toReal - (q a).toReal) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    pmfToLp_apply, sq]

/-- For any two distributions `p, q : PMF A`, the squared Euclidean distance between their
simplex embeddings satisfies `‖p - q‖_2^2 ≤ 2`. -/
lemma norm_sq_pmfToLp_sub_le_two (p q : PMF A) :
    ‖pmfToLp p - pmfToLp q‖ ^ 2 ≤ 2 := by
  rw [norm_sq_pmfToLp_sub_eq]
  have hsq_le : ∀ r_pmf : PMF A, ∑ a : A, (r_pmf a).toReal ^ 2 ≤ 1 := fun r_pmf ↦ by
    calc ∑ a : A, (r_pmf a).toReal ^ 2
      _ ≤ ∑ a : A, (r_pmf a).toReal * 1 := Finset.sum_le_sum fun a _ ↦ by
            have hle1 : (r_pmf a).toReal ≤ 1 := by
              rw [← PMF.sum_toReal_eq_one r_pmf]
              exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
            rw [sq]; exact mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one, PMF.sum_toReal_eq_one]
  have hpq_nn : 0 ≤ ∑ a : A, (p a).toReal * (q a).toReal :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hexp : ∑ a : A, ((p a).toReal - (q a).toReal) ^ 2 =
      ∑ a : A, (p a).toReal ^ 2 - 2 * ∑ a : A, (p a).toReal * (q a).toReal +
        ∑ a : A, (q a).toReal ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hsq_le p, hsq_le q]

variable [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

private lemma pqaStep_one_step_advantage_le {η : ℝ} (hη : 0 < η)
    (π q : S → PMF A) (s : S) :
    ∑ a : A, (q s a).toReal * advantage P r hγ₀ hγ₁ π s a ≤
      (‖pmfToLp (q s) - pmfToLp (π s)‖ ^ 2 -
        ‖pmfToLp (q s) - pmfToLp (pqaStep P r hγ₀ hγ₁ η π s)‖ ^ 2) / (2 * η) +
      (stateVal P r hγ₀ hγ₁ (pqaStep P r hγ₀ hγ₁ η π) s - stateVal P r hγ₀ hγ₁ π s) := by
  set πNext := pqaStep P r hγ₀ hγ₁ η π
  have hvi := projSimplexPMF_variational
    (fun a ↦ (π s a).toReal + η * actionVal P r hγ₀ hγ₁ π s a) (q s)
  rw [← pqaStep_eq_actionVal] at hvi
  have h3pt : ∑ a : A, ((π s a).toReal + η * actionVal P r hγ₀ hγ₁ π s a - (πNext s a).toReal) *
        ((q s a).toReal - (πNext s a).toReal) =
      η * ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((q s a).toReal - (πNext s a).toReal) -
      (1 / 2 : ℝ) * ‖pmfToLp (q s) - pmfToLp (π s)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖pmfToLp (q s) - pmfToLp (πNext s)‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ a : A, ((πNext s a).toReal - (π s a).toReal) ^ 2 := by
    rw [norm_sq_pmfToLp_sub_eq, norm_sq_pmfToLp_sub_eq]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : A, ((πNext s a).toReal - (π s a).toReal) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq_next :
      η * ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((q s a).toReal - (πNext s a).toReal) ≤
        (1 / 2 : ℝ) * (‖pmfToLp (q s) - pmfToLp (π s)‖ ^ 2 -
          ‖pmfToLp (q s) - pmfToLp (πNext s)‖ ^ 2) := by linarith
  have hbellman_le :
      ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((πNext s a).toReal - (π s a).toReal) ≤
        stateVal P r hγ₀ hγ₁ πNext s - stateVal P r hγ₀ hγ₁ π s := by
    have hmono : ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
          (stateVal P r hγ₀ hγ₁ π) s ≤
        ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
          (stateVal P r hγ₀ hγ₁ πNext) s :=
      ProbabilityTheory.randPolicyBellmanOp_mono P (expectedReward P r) hγ₀ πNext
        (stateVal_le_stateVal_pqaStep hη.le π) s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, stateVal_def P r hγ₀ hγ₁ πNext,
      ProbabilityTheory.randPolicyBellmanOp_randPolicyValue, ← stateVal_apply] at hmono
    have hsplit : ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((πNext s a).toReal - (π s a).toReal) =
        (∑ a : A, (πNext s a).toReal * ProbabilityTheory.bellmanActionVal P
            (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) s a) -
          stateVal P r hγ₀ hγ₁ π s := by
      rw [← sum_toReal_mul_actionVal π s, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← actionVal_def]; ring
    linarith
  have hadv_eq : ∑ a : A, (q s a).toReal * advantage P r hγ₀ hγ₁ π s a =
      ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((q s a).toReal - (πNext s a).toReal) +
        ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((πNext s a).toReal - (π s a).toReal) := by
    have lhs_eq : ∑ a : A, (q s a).toReal * advantage P r hγ₀ hγ₁ π s a =
        ∑ a : A, (q s a).toReal * actionVal P r hγ₀ hγ₁ π s a - stateVal P r hγ₀ hγ₁ π s := by
      simp only [advantage_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one]; ring
    rw [lhs_eq, ← sum_toReal_mul_actionVal π s, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hdiv : ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((q s a).toReal - (πNext s a).toReal) ≤
      (‖pmfToLp (q s) - pmfToLp (π s)‖ ^ 2 -
        ‖pmfToLp (q s) - pmfToLp (πNext s)‖ ^ 2) / (2 * η) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * η)]; linarith
  linarith

private lemma stateVal_pqaSeq_mono {η : ℝ} (hη : 0 ≤ η) (π₀ : S → PMF A)
    {t k : ℕ} (htk : t ≤ k) (s : S) :
    stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ t) s ≤
      stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k) s := by
  induction htk with
  | refl => exact le_rfl
  | @step m _ ih => rw [pqaSeq_succ]; exact ih.trans (stateVal_le_stateVal_pqaStep hη _ s)

/-- Sublinear `O(1 / (k + 1))` value-error convergence of constant-step Projected Q-Ascent
under bounded rewards `r ∈ [0, 1]`. -/
theorem pqaSeq_sublinear_convergence
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η)
    (ρ : PMF S) (π₀ : S → PMF A) {πStar : S → PMF A}
    (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) (k : ℕ) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k)) ρ ≤
      (1 / ((k : ℝ) + 1)) *
        ((∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s *
            ‖pmfToLp (πStar s) - pmfToLp (π₀ s)‖ ^ 2) / (2 * η * (1 - γ)) +
          1 / (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set πSeq := pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀
  set dStar := stateVisitation P hγ₀ hγ₁ ρ πStar
  set Φ : ℕ → ℝ := fun t ↦ ∑ s : S, dStar s * ‖pmfToLp (πStar s) - pmfToLp (πSeq t s)‖ ^ 2
  set Ψ : ℕ → ℝ := fun t ↦ ∑ s : S, dStar s * stateVal P r hγ₀ hγ₁ (πSeq t) s
  have hStar_val : stateVal P r hγ₀ hγ₁ πStar = optStateVal P r hγ₀ hγ₁ :=
    isOptimalPolicy_iff.mp hStar
  have hstep : ∀ t : ℕ, weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (πSeq t)) ρ ≤
      (Φ t - Φ (t + 1)) / (2 * η * (1 - γ)) + (Ψ (t + 1) - Ψ t) / (1 - γ) := fun t ↦ by
    have hpd := weightedVal_sub_weightedVal_eq_visitation
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) ρ πStar (πSeq t)
    rw [hStar_val] at hpd; rw [hpd]
    have hsum_le :
        ∑ s : S, dStar s * ∑ a : A, (πStar s a).toReal * advantage P r hγ₀ hγ₁ (πSeq t) s a ≤
          (Φ t - Φ (t + 1)) / (2 * η) + (Ψ (t + 1) - Ψ t) := by
      calc ∑ s : S, dStar s * ∑ a : A, (πStar s a).toReal * advantage P r hγ₀ hγ₁ (πSeq t) s a
        _ ≤ ∑ s : S, dStar s *
              ((‖pmfToLp (πStar s) - pmfToLp (πSeq t s)‖ ^ 2 -
                  ‖pmfToLp (πStar s) - pmfToLp (πSeq (t + 1) s)‖ ^ 2) / (2 * η) +
                (stateVal P r hγ₀ hγ₁ (πSeq (t + 1)) s -
                  stateVal P r hγ₀ hγ₁ (πSeq t) s)) := by
              refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
                (stateVisitation_nonneg ρ πStar s)
              simpa only [πSeq, pqaSeq_succ] using
                pqaStep_one_step_advantage_le hη (πSeq t) πStar s
        _ = (Φ t - Φ (t + 1)) / (2 * η) + (Ψ (t + 1) - Ψ t) := by
              simp only [Φ, Ψ, ← Finset.sum_sub_distrib, Finset.sum_div]
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    calc (1 - γ)⁻¹ *
          ∑ s : S, dStar s * ∑ a : A, (πStar s a).toReal * advantage P r hγ₀ hγ₁ (πSeq t) s a
      _ ≤ (1 - γ)⁻¹ * ((Φ t - Φ (t + 1)) / (2 * η) + (Ψ (t + 1) - Ψ t)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ.le)
      _ = (Φ t - Φ (t + 1)) / (2 * η * (1 - γ)) + (Ψ (t + 1) - Ψ t) / (1 - γ) := by
            field_simp [hη.ne', h1γ.ne']
  have hmono_k : ∀ t ∈ Finset.range (k + 1),
      weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ ≤
        weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
          weightedVal (stateVal P r hγ₀ hγ₁ (πSeq t)) ρ := fun t ht ↦ by
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hle : weightedVal (stateVal P r hγ₀ hγ₁ (πSeq t)) ρ ≤
        weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ := by
      rw [weightedVal_def, weightedVal_def]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (stateVal_pqaSeq_mono hη.le π₀ htk s) ENNReal.toReal_nonneg
    linarith
  have hΦ_tele : ∑ t ∈ Finset.range (k + 1), (Φ t - Φ (t + 1)) = Φ 0 - Φ (k + 1) :=
    Finset.sum_range_sub' Φ (k + 1)
  have hΨ_tele : ∑ t ∈ Finset.range (k + 1), (Ψ (t + 1) - Ψ t) = Ψ (k + 1) - Ψ 0 :=
    Finset.sum_range_sub Ψ (k + 1)
  have hΦ_nn : 0 ≤ Φ (k + 1) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (stateVisitation_nonneg ρ πStar s) (sq_nonneg _)
  have hΨ0_nn : 0 ≤ Ψ 0 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (stateVisitation_nonneg ρ πStar s)
      (stateVal_mem_Icc hr (πSeq 0) s).1
  have hΨ_hi : Ψ (k + 1) ≤ 1 / (1 - γ) := by
    calc Ψ (k + 1)
      _ ≤ ∑ s : S, dStar s * (1 / (1 - γ)) := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (stateVal_mem_Icc hr (πSeq (k + 1)) s).2
              (stateVisitation_nonneg ρ πStar s)
      _ = (∑ s : S, dStar s) * (1 / (1 - γ)) := (Finset.sum_mul _ _ _).symm
      _ = 1 / (1 - γ) := by rw [sum_stateVisitation_eq_one, one_mul]
  have hsum_bound : ((k : ℝ) + 1) * (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ) ≤
      Φ 0 / (2 * η * (1 - γ)) + 1 / (1 - γ) ^ 2 := by
    calc ((k : ℝ) + 1) * (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
          weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ)
      _ = ∑ _t ∈ Finset.range (k + 1), (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
            weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ t ∈ Finset.range (k + 1), (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
            weightedVal (stateVal P r hγ₀ hγ₁ (πSeq t)) ρ) := Finset.sum_le_sum hmono_k
      _ ≤ ∑ t ∈ Finset.range (k + 1),
            ((Φ t - Φ (t + 1)) / (2 * η * (1 - γ)) + (Ψ (t + 1) - Ψ t) / (1 - γ)) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (Φ 0 - Φ (k + 1)) / (2 * η * (1 - γ)) + (Ψ (k + 1) - Ψ 0) / (1 - γ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hΦ_tele, hΨ_tele]
      _ ≤ Φ 0 / (2 * η * (1 - γ)) + (1 / (1 - γ)) / (1 - γ) :=
            add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
              (div_le_div_of_nonneg_right (by linarith) h1γ.le)
      _ = Φ 0 / (2 * η * (1 - γ)) + 1 / (1 - γ) ^ 2 := by congr 1; field_simp [h1γ.ne']
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hΦ0 : Φ 0 = ∑ s : S, dStar s * ‖pmfToLp (πStar s) - pmfToLp (π₀ s)‖ ^ 2 := by
    simp only [Φ, πSeq, pqaSeq_zero]
  rw [← hΦ0]
  calc weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ (πSeq k)) ρ
    _ ≤ (Φ 0 / (2 * η * (1 - γ)) + 1 / (1 - γ) ^ 2) / ((k : ℝ) + 1) :=
          (le_div_iff₀ hk1).mpr (by linarith)
    _ = (1 / ((k : ℝ) + 1)) * (Φ 0 / (2 * η * (1 - γ)) + 1 / (1 - γ) ^ 2) := by ring

/-- Uniform `ℓ_∞` value-error bound for constant-step Projected Q-Ascent under bounded rewards
`r ∈ [0, 1]`. -/
theorem pqaSeq_norm_val_sub_le
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η)
    (π₀ : S → PMF A) (k : ℕ) :
    ‖optStateVal P r hγ₀ hγ₁ -
        stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k)‖ ≤
      (1 / ((k : ℝ) + 1)) * (1 / (η * (1 - γ)) + 1 / (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  obtain ⟨πStar, hStar⟩ := exists_isOptimalPolicy (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
  have hdiff_nn : 0 ≤ optStateVal P r hγ₀ hγ₁ s -
      stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k) s :=
    sub_nonneg.mpr (stateVal_le_optStateVal _ s)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
  have hsub := pqaSeq_sublinear_convergence hr hη (PMF.pure s) π₀ hStar k
  rw [weightedVal_pure, weightedVal_pure] at hsub
  have hvis_two : ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s' *
        ‖pmfToLp (πStar s') - pmfToLp (π₀ s')‖ ^ 2 ≤ 2 := by
    calc ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s' *
          ‖pmfToLp (πStar s') - pmfToLp (π₀ s')‖ ^ 2
      _ ≤ ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s' * 2 :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (norm_sq_pmfToLp_sub_le_two _ _) (stateVisitation_nonneg _ _ _)
      _ = (∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s') * 2 :=
            (Finset.sum_mul _ _ _).symm
      _ = 2 := by rw [sum_stateVisitation_eq_one, one_mul]
  have hdiv : (∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s' *
        ‖pmfToLp (πStar s') - pmfToLp (π₀ s')‖ ^ 2) / (2 * η * (1 - γ)) ≤
      1 / (η * (1 - γ)) := by
    calc (∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) πStar s' *
          ‖pmfToLp (πStar s') - pmfToLp (π₀ s')‖ ^ 2) / (2 * η * (1 - γ))
      _ ≤ 2 / (2 * η * (1 - γ)) := div_le_div_of_nonneg_right hvis_two (by positivity)
      _ = 1 / (η * (1 - γ)) := by field_simp [hη.ne', h1γ.ne']
  exact hsub.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity))

/-- Iteration threshold `k_0` for finite-iteration convergence of constant-step Projected
Q-Ascent as a function of discount factor `γ`, step size `η`, and advantage gap `Δ`. -/
def pqaFiniteTimeBound (γ η Δ : ℝ) : ℕ :=
  ⌈(2 / Δ) * (1 + 1 / (η * Δ)) * (1 / (η * (1 - γ)) + 1 / (1 - γ) ^ 2) - 1⌉₊

lemma pqaFiniteTimeBound_def (γ η Δ : ℝ) :
    pqaFiniteTimeBound γ η Δ =
      ⌈(2 / Δ) * (1 + 1 / (η * Δ)) * (1 / (η * (1 - γ)) + 1 / (1 - γ) ^ 2) - 1⌉₊ := by rfl

/-- For every `k ≥ pqaFiniteTimeBound γ η Δ`, the `ℓ_∞` value error of constant-step PQA at
iteration `k` lies below the one-step optimality threshold `(Δ / 2) * (η * Δ / (1 + η * Δ))`. -/
theorem pqaSeq_norm_le_threshold_of_ge
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η)
    (π₀ : S → PMF A) {k : ℕ}
    (hk : pqaFiniteTimeBound γ η (optAdvantageGap P r hγ₀ hγ₁) ≤ k) :
    ‖optStateVal P r hγ₀ hγ₁ -
        stateVal P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k)‖ ≤
      (optAdvantageGap P r hγ₀ hγ₁ / 2) *
        (η * optAdvantageGap P r hγ₀ hγ₁ / (1 + η * optAdvantageGap P r hγ₀ hγ₁)) := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · set Δ := optAdvantageGap P r hγ₀ hγ₁
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hΔ : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have h1ηΔ : 0 < 1 + η * Δ := by positivity
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    set C : ℝ := 1 / (η * (1 - γ)) + 1 / (1 - γ) ^ 2
    have hC_pos : 0 < C := by positivity
    rw [pqaFiniteTimeBound_def, Nat.ceil_le] at hk
    have hk1_ge : (2 / Δ) * (1 + 1 / (η * Δ)) * C ≤ (k : ℝ) + 1 := by linarith
    have hthresh_pos : 0 < (Δ / 2) * (η * Δ / (1 + η * Δ)) := by positivity
    have hrecip : (2 / Δ) * (1 + 1 / (η * Δ)) =
        1 / ((Δ / 2) * (η * Δ / (1 + η * Δ))) := by
      field_simp [hΔ.ne', hη.ne', h1ηΔ.ne']; ring
    rw [hrecip] at hk1_ge
    have hmul : C ≤ ((k : ℝ) + 1) * ((Δ / 2) * (η * Δ / (1 + η * Δ))) := by
      have h := mul_le_mul_of_nonneg_right hk1_ge hthresh_pos.le
      have hcancel : 1 / ((Δ / 2) * (η * Δ / (1 + η * Δ))) * C *
          ((Δ / 2) * (η * Δ / (1 + η * Δ))) = C := by field_simp [hthresh_pos.ne']
      linarith
    have hbound_k : (1 / ((k : ℝ) + 1)) * C ≤ (Δ / 2) * (η * Δ / (1 + η * Δ)) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hk1_pos]; linarith
    exact (pqaSeq_norm_val_sub_le hr hη π₀ k).trans hbound_k
  · have hopt := isOptimalPolicy_of_not_suboptStates_nonempty hS
      (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k)
    rw [isOptimalPolicy_iff.mp hopt, sub_self, norm_zero]
    have hΔ : 0 ≤ optAdvantageGap P r hγ₀ hγ₁ := optAdvantageGap_nonneg P r hγ₀ hγ₁
    positivity

/-- Finite-iteration optimality of constant-step Projected Q-Ascent: under bounded rewards
`r ∈ [0, 1]` and any constant step size `η > 0`, for all
`k ≥ pqaFiniteTimeBound γ η (optAdvantageGap P r hγ₀ hγ₁)`, the updated policy at step `k + 1`
is optimal. -/
theorem isOptimalPolicy_pqaSeq_of_ge
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η)
    (π₀ : S → PMF A) {k : ℕ}
    (hk : pqaFiniteTimeBound γ η (optAdvantageGap P r hγ₀ hγ₁) ≤ k) :
    IsOptimalPolicy P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ (k + 1)) := by
  have hthresh := pqaSeq_norm_le_threshold_of_ge hr hη π₀ hk
  have hopt := isOptimalPolicy_prototypeUpdate_of_norm_val_le
    (π := pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k) (η := fun _ ↦ η)
    (fun _ ↦ hη.le) (fun _ ↦ hthresh)
  have heq : pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ (k + 1) =
      prototypeUpdate P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ (fun _ ↦ η) π₀ k) (fun _ ↦ η) := by
    ext s a; rw [pqaSeq_succ, pqaStep_def, prototypeUpdate_def]
  rwa [heq]

end PQASublinearAndFiniteTime

end Papers.arxiv_2311_01104

end
end
