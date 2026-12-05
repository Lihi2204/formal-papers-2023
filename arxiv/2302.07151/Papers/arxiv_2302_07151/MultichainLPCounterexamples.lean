module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.MultichainLP

/-!
# Section 4 Multichain Linear Program Counterexamples

Concrete finite two-state MDP counterexamples for Section 4 (`PISG.tex:390-406`) of K. G. Bakshi
and S. Sinha, *"On Zero-Sum Two Person Perfect Information Stochastic Games"*, `arXiv:2302.07151v1`:

1. **Non-Blackwell-optimality of single-LP stationary policies**
   (`section4_lp_not_blackwell_optimal`): a two-state irreducible MDP (`section4LPCounterexA`,
   `section4LPCounterexQ`, `section4LPCounterexR`) with positive state weights `β = (1/2, 1/2)` and
   an optimal Hordijk–Kallenberg LP solution `(w*, y*)` satisfying `∑ a, w*(s, a) > 0` everywhere,
   whose induced stationary policy `f* = multichainLPPolicy w*` equals the pure policy `d₁` with
   constant Cesàro gain `2/3` yet is strictly dominated at state `0` by `d₀` for **every**
   discount factor `γ ∈ [0, 1)`.
2. **Transient zero-weight failure of single-regime LP normalization**
   (`section4_lp_transient_zero_weight`): a two-state unichain MDP (`section4LPTransientA`,
   `section4LPTransientQ`, `section4LPTransientR`) with transient state `0` and absorbing state `1`
   and `β = (1/2, 1/2)`, where an optimal LP solution exists, yet **every** LP-feasible pair
   `(w, y)` has `∑ a, w(0, a) = 0`, so `multichainLPPolicy w` fails `IsStateDepPolicy` while
   `multichainLPFullPolicy w y` remains a valid stationary policy.

## Main declarations

* `Papers.arxiv_2302_07151.section4LPCounterexA`,
  `Papers.arxiv_2302_07151.section4LPCounterexQ`,
  `Papers.arxiv_2302_07151.section4LPCounterexR`,
  `Papers.arxiv_2302_07151.section4_lp_not_blackwell_optimal`.
* `Papers.arxiv_2302_07151.section4LPTransientA`,
  `Papers.arxiv_2302_07151.section4LPTransientQ`,
  `Papers.arxiv_2302_07151.section4LPTransientR`,
  `Papers.arxiv_2302_07151.section4_lp_transient_zero_weight`.
-/

public section

namespace Papers.arxiv_2302_07151

open Finset Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Irreducible two-state LP non-Blackwell-optimality counterexample -/

section NonBlackwellCounterexample

/-- Action family for the two-state irreducible LP counterexample (`Fin 2` at state `0`, `PUnit` at
state `1`). -/
abbrev section4LPCounterexA : Fin 2 → Type
  | 0 => Fin 2
  | 1 => PUnit

/-- `Fintype` instance for `section4LPCounterexA`. -/
local instance instFintypeSection4LPCounterexA : ∀ s, Fintype (section4LPCounterexA s)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype PUnit)

/-- `Nonempty` instance for `section4LPCounterexA`. -/
local instance instNonemptySection4LPCounterexA : ∀ s, Nonempty (section4LPCounterexA s)
  | 0 => ⟨0⟩
  | 1 => ⟨PUnit.unit⟩

/-- Transition kernel `q` for the two-state irreducible LP counterexample:
`q 0 0 = (1/2, 1/2)`, `q 0 1 = (0, 1)`, and `q 1 () = (1, 0)`. -/
noncomputable def section4LPCounterexQ : ∀ s : Fin 2, section4LPCounterexA s → Fin 2 → ℝ
  | 0, 0, s' => if s' = 0 then 1 / 2 else 1 / 2
  | 0, 1, s' => if s' = 0 then 0 else 1
  | 1, _, s' => if s' = 0 then 1 else 0

/-- Immediate reward `r` for the two-state irreducible LP counterexample:
`r 0 0 = 0`, `r 0 1 = -2/3`, and `r 1 () = 2`. -/
noncomputable def section4LPCounterexR : ∀ s : Fin 2, section4LPCounterexA s → ℝ
  | 0, 0 => 0
  | 0, 1 => -2 / 3
  | 1, _ => 2

private lemma isMDPTransitionLaw_section4LPCounterexQ :
    IsMDPTransitionLaw section4LPCounterexQ := by
  intro s a
  fin_cases s
  · fin_cases a <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [section4LPCounterexQ],
        by norm_num [Fin.sum_univ_two, section4LPCounterexQ]⟩
  · cases a
    refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [section4LPCounterexQ],
      by norm_num [Fin.sum_univ_two, section4LPCounterexQ]⟩

private lemma stateDepDiscountedValue_eq_of_bellman_system
    {q : ∀ s : Fin 2, section4LPCounterexA s → Fin 2 → ℝ}
    (hq : IsMDPTransitionLaw q) (r : ∀ s : Fin 2, section4LPCounterexA s → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {f : ∀ s : Fin 2, section4LPCounterexA s → ℝ}
    (hf : IsStateDepPolicy f) (v : Fin 2 → ℝ)
    (hv : (1 - γ • stateDepMDPMatrix q f) *ᵥ v = (1 - γ) • stateDepMDPReward r f) :
    stateDepDiscountedValue q r γ f = v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_stateDepMDPMatrix hq hf)
      hγ₀ hγ₁)
  rw [stateDepDiscountedValue_eq, ← mulVec_smul, ← hv, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- **Refutation of Section 4 Blackwell optimality (`PISG.tex:402-406`)**: there exists a two-state
irreducible MDP with uniform positive weights `β = (1/2, 1/2)` and an optimal Hordijk–Kallenberg LP
solution `(w*, y*)` satisfying `∑ a, w*(s, a) > 0` at every state such that the induced stationary
policy `f* = multichainLPPolicy w*` coincides with `stateDepPurePolicy d₁`, achieves the optimal
Cesàro gain `2/3` at every state, yet is strictly dominated at state `0` by `stateDepPurePolicy d₀`
for **every** discount factor `γ ∈ [0, 1)`, and therefore fails `IsBlackwellOptimalPolicy`. -/
theorem section4_lp_not_blackwell_optimal :
    ∃ (q : ∀ s : Fin 2, section4LPCounterexA s → Fin 2 → ℝ)
      (r : ∀ s : Fin 2, section4LPCounterexA s → ℝ)
      (β : Fin 2 → ℝ) (wStar yStar : ∀ s : Fin 2, section4LPCounterexA s → ℝ)
      (d₀ d₁ : ∀ s : Fin 2, section4LPCounterexA s),
      IsMDPTransitionLaw q ∧ (∀ s, 0 < β s) ∧ (∑ s, β s = 1) ∧
      IsMultichainLPOptimal q r β wStar yStar ∧
      (∀ s, 0 < ∑ a, wStar s a) ∧
      multichainLPPolicy wStar = stateDepPurePolicy d₁ ∧
      (∀ s, (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d₁)) *ᵥ
        stateDepMDPReward r (stateDepPurePolicy d₁)) s = 2 / 3) ∧
      (∀ γ ∈ Set.Ico (0 : ℝ) 1,
        stateDepDiscountedValue q r γ (stateDepPurePolicy d₁) 0 = (2 * γ - 2 / 3) / (1 + γ) ∧
        stateDepDiscountedValue q r γ (stateDepPurePolicy d₀) 0 = 2 * γ / (2 + γ) ∧
        stateDepDiscountedValue q r γ (stateDepPurePolicy d₁) 0 <
          stateDepDiscountedValue q r γ (stateDepPurePolicy d₀) 0) ∧
      ¬ IsBlackwellOptimalPolicy q r (multichainLPPolicy wStar) := by
  let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let wStar : ∀ s : Fin 2, section4LPCounterexA s → ℝ
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, _ => 1 / 2
  let yStar : ∀ s : Fin 2, section4LPCounterexA s → ℝ := fun _ _ ↦ 0
  let d₀ : ∀ s : Fin 2, section4LPCounterexA s
    | 0 => 0
    | 1 => PUnit.unit
  let d₁ : ∀ s : Fin 2, section4LPCounterexA s
    | 0 => 1
    | 1 => PUnit.unit
  have hq : IsMDPTransitionLaw section4LPCounterexQ := isMDPTransitionLaw_section4LPCounterexQ
  have hβ_pos : ∀ s : Fin 2, 0 < β s := fun s ↦ by fin_cases s <;> norm_num [β]
  have hβ_sum : ∑ s : Fin 2, β s = 1 := by norm_num [Fin.sum_univ_two, β]
  have hfeas : IsMultichainLPFeasible section4LPCounterexQ β wStar yStar := by
    refine ⟨fun s a ↦ ?_, fun _ _ ↦ le_rfl, fun s' ↦ ?_, fun s' ↦ ?_⟩
    · fin_cases s
      · fin_cases a <;> norm_num [wStar]
      · cases a; norm_num [wStar]
    · fin_cases s' <;>
        norm_num [Fin.sum_univ_two, section4LPCounterexQ, wStar]
    · fin_cases s' <;>
        norm_num [Fin.sum_univ_two, section4LPCounterexQ, wStar, yStar, β]
  have hobj_val : multichainLPObj section4LPCounterexR wStar = 2 / 3 := by
    rw [multichainLPObj_apply, Fin.sum_univ_two]
    norm_num [Fin.sum_univ_two, section4LPCounterexR, wStar]
  have hopt : IsMultichainLPOptimal section4LPCounterexQ section4LPCounterexR β wStar yStar := by
    refine ⟨hfeas, fun w' y' hfeas' ↦ ?_⟩
    let φ : Fin 2 → ℝ := fun _ ↦ 2 / 3
    let h : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 4 / 3
    have hφ : ∀ s (a : section4LPCounterexA s),
        ∑ s', section4LPCounterexQ s a s' * φ s' ≤ φ s := fun s a ↦ by
      fin_cases s
      · fin_cases a <;> norm_num [Fin.sum_univ_two, section4LPCounterexQ, φ]
      · cases a; norm_num [Fin.sum_univ_two, section4LPCounterexQ, φ]
    have hh : ∀ s (a : section4LPCounterexA s),
        section4LPCounterexR s a + ∑ s', section4LPCounterexQ s a s' * h s' - h s ≤ φ s := by
      intro s a
      fin_cases s
      · fin_cases a <;> norm_num [Fin.sum_univ_two, section4LPCounterexQ, section4LPCounterexR, φ,
        h]
      · cases a; norm_num [Fin.sum_univ_two, section4LPCounterexQ, section4LPCounterexR, φ, h]
    have hweak := multichainLPObj_le_weighted_gain_of_modified_bias hfeas' hφ hh
    have hsum_φ : (∑ s : Fin 2, β s * φ s) = 2 / 3 := by
      norm_num [Fin.sum_univ_two, β, φ]
    exact (hweak.trans_eq hsum_φ).trans_eq hobj_val.symm
  have hw_pos : ∀ s : Fin 2, 0 < ∑ a : section4LPCounterexA s, wStar s a := fun s ↦ by
    fin_cases s <;> norm_num [Fin.sum_univ_two, wStar]
  have hpol_eq : multichainLPPolicy wStar = stateDepPurePolicy d₁ := by
    ext s a
    fin_cases s <;> dsimp
    · fin_cases a <;> dsimp
      · rw [stateDepPurePolicy_apply_of_ne d₁ 0 (by decide)]
        norm_num [Fin.sum_univ_two, wStar]
      · rw [show (1 : Fin 2) = d₁ 0 from rfl, stateDepPurePolicy_apply_self]
        norm_num [Fin.sum_univ_two, wStar]
    · cases a
      rw [show PUnit.unit = d₁ 1 from rfl, stateDepPurePolicy_apply_self]
      norm_num [wStar]
  have hM₁_eq : stateDepMDPMatrix section4LPCounterexQ (stateDepPurePolicy d₁) =
      periodicFlipMatrix := by
    rw [stateDepMDPMatrix_pure]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [section4LPCounterexQ, d₁, periodicFlipMatrix_apply]
  have hcesaro : ∀ s : Fin 2,
      (cesaroLimitMatrix (stateDepMDPMatrix section4LPCounterexQ (stateDepPurePolicy d₁)) *ᵥ
        stateDepMDPReward section4LPCounterexR (stateDepPurePolicy d₁)) s = 2 / 3 := fun s ↦ by
    rw [hM₁_eq, cesaroLimitMatrix_periodicFlipMatrix]
    fin_cases s <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, stateDepMDPReward_pure,
        section4LPCounterexR, d₁]
  have hdisc : ∀ γ ∈ Set.Ico (0 : ℝ) 1,
      stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
        (stateDepPurePolicy d₁) 0 = (2 * γ - 2 / 3) / (1 + γ) ∧
      stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
        (stateDepPurePolicy d₀) 0 = 2 * γ / (2 + γ) ∧
      stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
        (stateDepPurePolicy d₁) 0 <
        stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
          (stateDepPurePolicy d₀) 0 := by
    intro γ hγ
    have hγ₀ : 0 ≤ γ := hγ.1
    have hγ₁ : γ < 1 := hγ.2
    have h1γ_pos : 0 < 1 + γ := by linarith
    have h2γ_pos : 0 < 2 + γ := by linarith
    let v₁ : Fin 2 → ℝ := fun s ↦
      if s = 0 then (2 * γ - 2 / 3) / (1 + γ) else (2 - 2 * γ / 3) / (1 + γ)
    have hv₁_eq : stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
        (stateDepPurePolicy d₁) = v₁ := by
      refine stateDepDiscountedValue_eq_of_bellman_system hq section4LPCounterexR hγ₀ hγ₁
        (isStateDepPolicy_stateDepPurePolicy d₁) v₁ ?_
      rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec]
      ext s
      fin_cases s <;>
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
            Fin.sum_univ_two, stateDepMDPMatrix_pure, stateDepMDPReward_pure,
            section4LPCounterexQ, section4LPCounterexR, d₁, v₁]
          norm_num
          field_simp [h1γ_pos.ne']
          ring
    let v₀ : Fin 2 → ℝ := fun s ↦
      if s = 0 then 2 * γ / (2 + γ) else (4 - 2 * γ) / (2 + γ)
    have hv₀_eq : stateDepDiscountedValue section4LPCounterexQ section4LPCounterexR γ
        (stateDepPurePolicy d₀) = v₀ := by
      refine stateDepDiscountedValue_eq_of_bellman_system hq section4LPCounterexR hγ₀ hγ₁
        (isStateDepPolicy_stateDepPurePolicy d₀) v₀ ?_
      rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec]
      ext s
      fin_cases s <;>
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
            Fin.sum_univ_two, stateDepMDPMatrix_pure, stateDepMDPReward_pure,
            section4LPCounterexQ, section4LPCounterexR, d₀, v₀]
          norm_num
          field_simp [h2γ_pos.ne']
          ring
    have hlt : v₁ 0 < v₀ 0 := by
      dsimp only [v₁, v₀]
      simp only [ite_true]
      have hdiff : 2 * γ / (2 + γ) - (2 * γ - 2 / 3) / (1 + γ) =
          (4 / 3 * (1 - γ)) / ((2 + γ) * (1 + γ)) := by
        field_simp [h2γ_pos.ne', h1γ_pos.ne']
        ring
      rw [← sub_pos, hdiff]
      exact div_pos (by linarith) (mul_pos h2γ_pos h1γ_pos)
    rw [hv₁_eq, hv₀_eq]
    dsimp only [v₁, v₀]
    simp only [ite_true, true_and]
    exact hlt
  have hnot_bw : ¬ IsBlackwellOptimalPolicy section4LPCounterexQ section4LPCounterexR
      (multichainLPPolicy wStar) := by
    rw [isBlackwellOptimalPolicy_iff]
    rintro ⟨_, γ₀, hγ₀, hdom⟩
    have hdom0 := hdom γ₀ ⟨le_rfl, hγ₀.2⟩ (stateDepPurePolicy d₀)
      (isStateDepPolicy_stateDepPurePolicy d₀) 0
    rw [hpol_eq] at hdom0
    have hlt := (hdisc γ₀ hγ₀).2.2
    linarith
  exact ⟨section4LPCounterexQ, section4LPCounterexR, β, wStar, yStar, d₀, d₁,
    hq, hβ_pos, hβ_sum, hopt, hw_pos, hpol_eq, hcesaro, hdisc, hnot_bw⟩

end NonBlackwellCounterexample

/-! ### 2. Transient zero-weight counterexample for single-regime normalization -/

section TransientZeroWeightCounterexample

/-- Action family for the two-state transient zero-weight LP counterexample (`PUnit` at transient
state `0`, `Fin 2` at absorbing state `1`). -/
abbrev section4LPTransientA : Fin 2 → Type
  | 0 => PUnit
  | 1 => Fin 2

/-- `Fintype` instance for `section4LPTransientA`. -/
local instance instFintypeSection4LPTransientA : ∀ s, Fintype (section4LPTransientA s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | 1 => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance for `section4LPTransientA`. -/
local instance instNonemptySection4LPTransientA : ∀ s, Nonempty (section4LPTransientA s)
  | 0 => ⟨PUnit.unit⟩
  | 1 => ⟨0⟩

/-- Transition kernel for the transient zero-weight counterexample: state `0` transitions
deterministically to state `1`, and state `1` is absorbing under every action. -/
noncomputable def section4LPTransientQ : ∀ s : Fin 2, section4LPTransientA s → Fin 2 → ℝ
  | _, _, s' => if s' = 1 then 1 else 0

/-- Immediate reward for the transient zero-weight counterexample: `r 0 () = 0`, `r 1 0 = 1`, and
`r 1 1 = 0`. -/
noncomputable def section4LPTransientR : ∀ s : Fin 2, section4LPTransientA s → ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, 1 => 0

private lemma isMDPTransitionLaw_section4LPTransientQ :
    IsMDPTransitionLaw section4LPTransientQ := by
  intro s a
  fin_cases s
  · cases a
    refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [section4LPTransientQ],
      by norm_num [Fin.sum_univ_two, section4LPTransientQ]⟩
  · fin_cases a <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [section4LPTransientQ],
        by norm_num [Fin.sum_univ_two, section4LPTransientQ]⟩

/-- **Transient zero-weight counterexample**: in the two-state MDP `section4LPTransientQ` with
transient state `0`, absorbing state `1`, and uniform weights `β = (1/2, 1/2)`, an optimal LP
solution exists, yet **every** LP-feasible pair `(w, y)` satisfies `∑ a, w 0 a = 0`, so
`multichainLPPolicy w` is not a valid stationary policy whereas `multichainLPFullPolicy w y` is. -/
theorem section4_lp_transient_zero_weight :
    ∃ (q : ∀ s : Fin 2, section4LPTransientA s → Fin 2 → ℝ)
      (r : ∀ s : Fin 2, section4LPTransientA s → ℝ)
      (β : Fin 2 → ℝ),
      IsMDPTransitionLaw q ∧ (∀ s, 0 < β s) ∧ (∑ s, β s = 1) ∧
      (∃ wOpt yOpt, IsMultichainLPOptimal q r β wOpt yOpt) ∧
      ∀ w y : ∀ s : Fin 2, section4LPTransientA s → ℝ,
        IsMultichainLPFeasible q β w y →
        (∑ a : section4LPTransientA 0, w 0 a = 0) ∧
        ¬ IsStateDepPolicy (multichainLPPolicy w) ∧
        IsStateDepPolicy (multichainLPFullPolicy w y) := by
  let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq : IsMDPTransitionLaw section4LPTransientQ := isMDPTransitionLaw_section4LPTransientQ
  have hβ_pos : ∀ s : Fin 2, 0 < β s := fun s ↦ by fin_cases s <;> norm_num [β]
  have hβ_sum : ∑ s : Fin 2, β s = 1 := by norm_num [Fin.sum_univ_two, β]
  obtain ⟨_, wOpt, yOpt, hopt, _⟩ :=
    exists_isMultichainLPOptimal_pure hq section4LPTransientR hβ_pos
  refine ⟨section4LPTransientQ, section4LPTransientR, β, hq, hβ_pos, hβ_sum,
    ⟨wOpt, yOpt, hopt⟩, fun w y hfeas ↦ ?_⟩
  have hw0 : ∑ a : section4LPTransientA 0, w 0 a = 0 := by
    have hflow0 := hfeas.2.2.1 0
    simpa [Fin.sum_univ_two, section4LPTransientQ] using hflow0
  have hnot_pol : ¬ IsStateDepPolicy (multichainLPPolicy w) := by
    intro hpol
    have hsum1 := hpol.sum_eq_one 0
    simp only [multichainLPPolicy_apply] at hsum1
    have hzero : (∑ a : section4LPTransientA 0, w 0 a / ∑ a' : section4LPTransientA 0, w 0 a') =
        0 := by
      rw [← Finset.sum_div, hw0, zero_div]
    linarith
  exact ⟨hw0, hnot_pol, isStateDepPolicy_multichainLPFullPolicy hq hβ_pos hfeas⟩

end TransientZeroWeightCounterexample

end Papers.arxiv_2302_07151
