module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.Preliminaries

/-!
# Section 4 Multichain Linear Program (Hordijk–Kallenberg LP)

Formalization of the Section 4 multichain linear program (`PISG.tex:390-406`, Hordijk–Kallenberg LP)
for finite undiscounted MDPs in K. G. Bakshi and S. Sinha, *"On Zero-Sum Two Person Perfect
Information Stochastic Games"*, `arXiv:2302.07151v1`: LP feasibility/optimality, weak duality,
pure Blackwell-optimal LP attainment, average optimality of `multichainLPPolicy` over all behavioral
MDP strategies, and feasibility of the full two-regime Hordijk–Kallenberg policy
`multichainLPFullPolicy`.

## Main declarations

* LP definitions and API: `Papers.arxiv_2302_07151.IsMultichainLPFeasible`,
  `Papers.arxiv_2302_07151.multichainLPObj`, `Papers.arxiv_2302_07151.IsMultichainLPOptimal`,
  `Papers.arxiv_2302_07151.multichainLPPolicy`,
  `Papers.arxiv_2302_07151.multichainLPFullPolicy`.
* Weak duality and pure LP attainment:
  `Papers.arxiv_2302_07151.multichainLPObj_le_weighted_gain_of_modified_bias`,
  `Papers.arxiv_2302_07151.exists_isMultichainLPFeasible_of_stationary`,
  `Papers.arxiv_2302_07151.exists_isMultichainLPOptimal_pure`.
* Induced policy optimality and payoff bridge lemmas:
  `Papers.arxiv_2302_07151.isStateDepPolicy_multichainLPPolicy`,
  `Papers.arxiv_2302_07151.cesaroGain_eq_optimal_of_isMultichainLPOptimal`,
  `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro`,
  `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff_stationary_eq_cesaro`,
  `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff_le_multichainLPPolicy`,
  `Papers.arxiv_2302_07151.exists_purePolicy_optimal_of_isMultichainLPOptimal`,
  `Papers.arxiv_2302_07151.sum_y_pos_of_sum_w_eq_zero`,
  `Papers.arxiv_2302_07151.nonempty_actions_of_isMultichainLPFeasible`,
  `Papers.arxiv_2302_07151.isStateDepPolicy_multichainLPFullPolicy`.

Full two-regime policy optimality (`cesaroGain_eq_optimal_of_isMultichainLPOptimal_full`,
`mdpLimitingAvgPayoff_le_multichainLPFullPolicy`,
`exists_purePolicy_optimal_of_isMultichainLPOptimal_full`) is proved in
`Papers.arxiv_2302_07151.MultichainLPFull`, and the counterexamples on Blackwell optimality and
transient zero weights (`section4LPCounterexA`, `section4_lp_not_blackwell_optimal`,
`section4_lp_transient_zero_weight`) are proved in
`Papers.arxiv_2302_07151.MultichainLPCounterexamples`.

## Source correspondence & formalization notes

Corresponds to Section 4 (`PISG.tex:390-406`). In `PISG.tex:402-406`, the authors state that
`f*(s, a) = w*(s, a) / ∑_{a'} w*(s, a')` from an optimal solution `w*` of the single multichain LP
is Blackwell optimal. While `f*` is average optimal whenever `∑_{a'} w*(s, a') > 0` at every state
(`cesaroGain_eq_optimal_of_isMultichainLPOptimal` and `mdpLimitingAvgPayoff_le_multichainLPPolicy`),
`MultichainLPCounterexamples` shows that `f*` need not be Blackwell optimal without a second-stage
bias LP (`section4_lp_not_blackwell_optimal`) and that `∑_{a'} w*(s, a')` can vanish at transient
states (`section4_lp_transient_zero_weight`). The full two-regime Hordijk–Kallenberg policy
`multichainLPFullPolicy` (falling back to `y*(s, a) / ∑_{a'} y*(s, a')` when
`∑_{a'} w*(s, a') = 0`) is always a valid stationary policy
(`isStateDepPolicy_multichainLPFullPolicy`) and achieves Cesàro and behavioral average optimality
without positivity assumptions on `w*` (proved in `MultichainLPFull`).
-/

public section

namespace Papers.arxiv_2302_07151

open Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Multichain linear program definitions and API -/

section MultichainLPDefs

universe u
variable {S : Type u} {A : S → Type u}

/-- Feasibility predicate for the Hordijk–Kallenberg multichain linear program (`PISG.tex:397-401`)
with state-weight vector `β : S → ℝ` and dual variable pair `(w, y)`. -/
@[expose] def IsMultichainLPFeasible [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (β : S → ℝ) (w y : ∀ s, A s → ℝ) : Prop :=
  (∀ s a, 0 ≤ w s a) ∧ (∀ s a, 0 ≤ y s a) ∧
    (∀ s', ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * w s a = 0) ∧
    (∀ s', (∑ a : A s', w s' a) +
      ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a = β s')

/-- Definitional equality for `IsMultichainLPFeasible`. -/
theorem isMultichainLPFeasible_def [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (β : S → ℝ) (w y : ∀ s, A s → ℝ) :
    IsMultichainLPFeasible q β w y =
      ((∀ s a, 0 ≤ w s a) ∧ (∀ s a, 0 ≤ y s a) ∧
        (∀ s', ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * w s a = 0) ∧
        (∀ s', (∑ a : A s', w s' a) + ∑ s : S, ∑ a : A s,
          ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a = β s')) := rfl

/-- Logical equivalence characterizing `IsMultichainLPFeasible`. -/
@[simp, grind =]
theorem isMultichainLPFeasible_iff [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} {β : S → ℝ} {w y : ∀ s, A s → ℝ} :
    IsMultichainLPFeasible q β w y ↔
      (∀ s a, 0 ≤ w s a) ∧ (∀ s a, 0 ≤ y s a) ∧
        (∀ s', ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * w s a = 0) ∧
        (∀ s', (∑ a : A s', w s' a) + ∑ s : S, ∑ a : A s,
          ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a = β s') := Iff.rfl

/-- Objective function `∑ s, ∑ a, r s a * w s a` of the multichain linear program
(`PISG.tex:392`). -/
@[expose] def multichainLPObj [Fintype S] [∀ s, Fintype (A s)]
    (r : ∀ s, A s → ℝ) (w : ∀ s, A s → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A s, r s a * w s a

/-- Definitional equality for `multichainLPObj`. -/
theorem multichainLPObj_def [Fintype S] [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) :
    multichainLPObj r = fun w ↦ ∑ s : S, ∑ a : A s, r s a * w s a := rfl

/-- Applied evaluation formula for `multichainLPObj`. -/
@[simp, grind =]
theorem multichainLPObj_apply [Fintype S] [∀ s, Fintype (A s)]
    (r : ∀ s, A s → ℝ) (w : ∀ s, A s → ℝ) :
    multichainLPObj r w = ∑ s : S, ∑ a : A s, r s a * w s a := rfl

/-- Optimality predicate for a feasible pair `(w, y)` of the multichain linear program
(`PISG.tex:392-401`). -/
@[expose] def IsMultichainLPOptimal [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (β : S → ℝ) (w y : ∀ s, A s → ℝ) : Prop :=
  IsMultichainLPFeasible q β w y ∧
    ∀ w' y', IsMultichainLPFeasible q β w' y' → multichainLPObj r w' ≤ multichainLPObj r w

/-- Definitional equality for `IsMultichainLPOptimal`. -/
theorem isMultichainLPOptimal_def [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (β : S → ℝ) (w y : ∀ s, A s → ℝ) :
    IsMultichainLPOptimal q r β w y = (IsMultichainLPFeasible q β w y ∧
      ∀ w' y', IsMultichainLPFeasible q β w' y' → multichainLPObj r w' ≤ multichainLPObj r w) := rfl

/-- Logical equivalence characterizing `IsMultichainLPOptimal`. -/
@[simp, grind =]
theorem isMultichainLPOptimal_iff [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} {r : ∀ s, A s → ℝ} {β : S → ℝ} {w y : ∀ s, A s → ℝ} :
    IsMultichainLPOptimal q r β w y ↔ IsMultichainLPFeasible q β w y ∧
      ∀ w' y', IsMultichainLPFeasible q β w' y' → multichainLPObj r w' ≤ multichainLPObj r w :=
  Iff.rfl

/-- Stationary policy `f(s, a) = w(s, a) / ∑_{a'} w(s, a')` induced by LP primal weights `w`
(`PISG.tex:404`). -/
@[expose] noncomputable def multichainLPPolicy [∀ s, Fintype (A s)]
    (w : ∀ s, A s → ℝ) (s : S) (a : A s) : ℝ :=
  w s a / ∑ a' : A s, w s a'

/-- Definitional equality for `multichainLPPolicy`. -/
theorem multichainLPPolicy_def [∀ s, Fintype (A s)] (w : ∀ s, A s → ℝ) :
    multichainLPPolicy w = fun s a ↦ w s a / ∑ a' : A s, w s a' := rfl

/-- Applied evaluation formula for `multichainLPPolicy`. -/
@[simp, grind =]
theorem multichainLPPolicy_apply [∀ s, Fintype (A s)]
    (w : ∀ s, A s → ℝ) (s : S) (a : A s) :
    multichainLPPolicy w s a = w s a / ∑ a' : A s, w s a' := rfl

/-- Full two-regime Hordijk–Kallenberg stationary policy induced by an LP pair `(w, y)`: uses
`w(s, a) / ∑_{a'} w(s, a')` when `∑_{a'} w(s, a') > 0` and falls back to
`y(s, a) / ∑_{a'} y(s, a')` on transient states where `∑_{a'} w(s, a') = 0`. -/
@[expose] noncomputable def multichainLPFullPolicy [∀ s, Fintype (A s)]
    (w y : ∀ s, A s → ℝ) (s : S) (a : A s) : ℝ :=
  if 0 < ∑ a' : A s, w s a' then w s a / ∑ a' : A s, w s a'
  else y s a / ∑ a' : A s, y s a'

/-- Definitional equality for `multichainLPFullPolicy`. -/
theorem multichainLPFullPolicy_def [∀ s, Fintype (A s)] (w y : ∀ s, A s → ℝ) :
    multichainLPFullPolicy w y = fun s a ↦
      if 0 < ∑ a' : A s, w s a' then w s a / ∑ a' : A s, w s a'
      else y s a / ∑ a' : A s, y s a' := rfl

/-- Applied evaluation formula for `multichainLPFullPolicy`. -/
@[simp, grind =]
theorem multichainLPFullPolicy_apply [∀ s, Fintype (A s)]
    (w y : ∀ s, A s → ℝ) (s : S) (a : A s) :
    multichainLPFullPolicy w y s a =
      if 0 < ∑ a' : A s, w s a' then w s a / ∑ a' : A s, w s a'
      else y s a / ∑ a' : A s, y s a' := rfl

end MultichainLPDefs

/-! ### 2. Weak duality, stationary feasibility, and pure LP optimality -/

section WeakDualityAndPureOptimality

universe u
variable {S : Type u} [Fintype S] {A : S → Type u} [∀ s, Fintype (A s)]

private lemma sum_mul_flow_eq [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (z : ∀ s, A s → ℝ) (u : S → ℝ) :
    (∑ s' : S, u s' * ∑ s : S, ∑ a : A s,
        ((if s = s' then (1 : ℝ) else 0) - q s a s') * z s a) =
      ∑ s : S, ∑ a : A s, z s a * (u s - ∑ s' : S, q s a s' * u s') := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ s' : S, u s' * (((if s = s' then (1 : ℝ) else 0) - q s a s') * z s a) =
      (if s = s' then u s' * z s a else 0) - z s a * (q s a s' * u s') :=
    fun s' ↦ by split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

private lemma sum_w_mul_le_sum_beta_mul [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} {β : S → ℝ} {w y : ∀ s, A s → ℝ}
    (hfeas : IsMultichainLPFeasible q β w y) {φ : S → ℝ}
    (hφ : ∀ s (a : A s), ∑ s', q s a s' * φ s' ≤ φ s) :
    (∑ s' : S, (∑ a : A s', w s' a) * φ s') ≤ ∑ s' : S, β s' * φ s' := by
  have hex : ∀ s' : S, (∑ a : A s', w s' a) * φ s' = β s' * φ s' -
      φ s' * ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a :=
    fun s' ↦ by linear_combination φ s' * hfeas.2.2.2 s'
  simp_rw [hex, Finset.sum_sub_distrib, sum_mul_flow_eq q y φ]
  have hy_nonneg : 0 ≤ ∑ s : S, ∑ a : A s, y s a * (φ s - ∑ s', q s a s' * φ s') :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hfeas.2.1 s a) (sub_nonneg.mpr (hφ s a))
  linarith

/-- **Multichain LP weak duality**: for any feasible `(w, y)` and modified-bias pair `(φ, h)`
satisfying `∑ s', q s a s' * φ s' ≤ φ s` and `r s a + ∑ s', q s a s' * h s' - h s ≤ φ s`,
the LP objective satisfies `multichainLPObj r w ≤ ∑ s, β s * φ s`. -/
theorem multichainLPObj_le_weighted_gain_of_modified_bias [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} {r : ∀ s, A s → ℝ} {β : S → ℝ}
    {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y) {φ h : S → ℝ}
    (hφ : ∀ s (a : A s), ∑ s', q s a s' * φ s' ≤ φ s)
    (hh : ∀ s (a : A s), r s a + ∑ s', q s a s' * h s' - h s ≤ φ s) :
    multichainLPObj r w ≤ ∑ s, β s * φ s := by
  have h1 : multichainLPObj r w ≤
      ∑ s : S, ∑ a : A s, w s a * (φ s + (h s - ∑ s', q s a s' * h s')) := by
    rw [multichainLPObj_apply]
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    rw [mul_comm (r s a)]
    exact mul_le_mul_of_nonneg_left (by linarith [hh s a]) (hfeas.1 s a)
  have h2 : (∑ s : S, ∑ a : A s, w s a * (φ s + (h s - ∑ s', q s a s' * h s'))) =
      ∑ s' : S, (∑ a : A s', w s' a) * φ s' := by
    have hsplit : (∑ s : S, ∑ a : A s, w s a * (φ s + (h s - ∑ s', q s a s' * h s'))) =
        (∑ s : S, ∑ a : A s, w s a * φ s) +
          ∑ s : S, ∑ a : A s, w s a * (h s - ∑ s', q s a s' * h s') := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hflow0 : (∑ s : S, ∑ a : A s, w s a * (h s - ∑ s', q s a s' * h s')) = 0 := by
      rw [← sum_mul_flow_eq q w h]
      exact Finset.sum_eq_zero fun s' _ ↦ by rw [hfeas.2.2.1 s', mul_zero]
    rw [hsplit, hflow0, add_zero]
    exact Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul _ _ _).symm
  exact h1.trans (h2 ▸ sum_w_mul_le_sum_beta_mul hfeas hφ)

private lemma deviationMatrix_entry_nonneg_of_cesaroLimitMatrix_eq_zero [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) {s : S}
    (hs : ∀ u : S, cesaroLimitMatrix Q u s = 0) (u : S) :
    0 ≤ deviationMatrix Q u s := by
  let e : S → ℝ := Pi.single s (1 : ℝ)
  have hQstar_e : cesaroLimitMatrix Q *ᵥ e = 0 := by
    ext v
    simp only [mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    exact hs v
  have hdev_e : (deviationMatrix Q *ᵥ e) u = deviationMatrix Q u s := by
    simp only [mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htend : Tendsto (fun γ : ℝ ↦ ((1 - γ • Q)⁻¹ *ᵥ e) u) (𝓝[<] 1)
      (𝓝 (deviationMatrix Q u s)) := by
    have ht := (tendsto_pi_nhds.mp (tendsto_resolvent_sub_cesaro_mulVec hQ e)) u
    simpa only [hQstar_e, smul_zero, Pi.sub_apply, Pi.zero_apply, sub_zero, hdev_e] using ht
  have he_nonneg : ∀ t : S, 0 ≤ e t := fun t ↦ by by_cases ht : t = s <;> simp [e, ht]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one)
      fun γ hγ ↦ one_sub_smul_inv_mulVec_nonneg hQ hγ.1 hγ.2 he_nonneg u)

private lemma sum_mul_flow_policy_eq [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) (v : S → ℝ) (s' : S) :
    (∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * (v s * f s a)) =
      v s' - ∑ s : S, v s * stateDepMDPMatrix q f s s' := by
  have hrow : ∀ s : S, (∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * (v s * f s a)) =
      (if s = s' then v s else 0) - v s * stateDepMDPMatrix q f s s' := fun s ↦ by
    have hterm : ∀ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * (v s * f s a) =
        v s * ((if s = s' then (1 : ℝ) else 0) * f s a) - v s * (f s a * q s a s') :=
      fun a ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hf.sum_eq_one s, mul_one,
      stateDepMDPMatrix_apply]
    split_ifs <;> ring
  simp_rw [hrow]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Stationary LP feasibility**: every stationary policy `f` and positive state-weight vector
`β > 0` admit a feasible multichain LP pair `(w, y)` achieving objective
`∑ s, β s * (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f) s`. -/
theorem exists_isMultichainLPFeasible_of_stationary [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ)
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) :
    ∃ w y : ∀ s, A s → ℝ, IsMultichainLPFeasible q β w y ∧
      multichainLPObj r w =
        ∑ s, β s * (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f) s := by
  let Q := stateDepMDPMatrix q f
  let Qstar := cesaroLimitMatrix Q
  let H := deviationMatrix Q
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_stateDepMDPMatrix hq hf
  have hQstar : IsStochasticMatrix Qstar := isStochasticMatrix_cesaroLimitMatrix hQ
  let w₀ : S → ℝ := fun s ↦ ∑ u : S, β u * Qstar u s
  let y₀ : S → ℝ := fun s ↦ ∑ u : S, β u * H u s
  have hw₀_nonneg : ∀ s : S, 0 ≤ w₀ s :=
    fun s ↦ Finset.sum_nonneg fun u _ ↦ mul_nonneg (hβ u).le (hQstar.nonneg u s)
  have hy₀_nonneg_of_w₀_zero : ∀ s : S, w₀ s = 0 → 0 ≤ y₀ s := fun s hs ↦ by
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ mul_nonneg (hβ u).le (hQstar.nonneg u s))).mp hs
    have hQstar0 : ∀ u : S, Qstar u s = 0 :=
      fun u ↦ (mul_eq_zero.mp (hterm0 u (Finset.mem_univ u))).resolve_left (hβ u).ne'
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (hβ u).le (deviationMatrix_entry_nonneg_of_cesaroLimitMatrix_eq_zero hQ hQstar0 u)
  let Γ : Finset ℝ := insert 0 (Finset.univ.image fun s : S ↦ -y₀ s / w₀ s)
  let c : ℝ := Γ.max' (Finset.insert_nonempty 0 _)
  have hy_comb_nonneg : ∀ s : S, 0 ≤ y₀ s + c * w₀ s := fun s ↦ by
    by_cases hw0 : w₀ s = 0
    · rw [hw0, mul_zero, add_zero]; exact hy₀_nonneg_of_w₀_zero s hw0
    · have hw_pos : 0 < w₀ s := lt_of_le_of_ne (hw₀_nonneg s) (Ne.symm hw0)
      have hle : -y₀ s / w₀ s ≤ c := Finset.le_max' Γ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      linarith [(div_le_iff₀ hw_pos).mp hle]
  let w : ∀ s, A s → ℝ := fun s a ↦ w₀ s * f s a
  let y : ∀ s, A s → ℝ := fun s a ↦ (y₀ s + c * w₀ s) * f s a
  have hWQ : ∀ s' : S, (∑ s : S, w₀ s * Q s s') = w₀ s' := fun s' ↦ by
    simp_rw [w₀, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
    have hQQ := congr_arg (fun M : Matrix S S ℝ ↦ M u s') (cesaroLimitMatrix_mul hQ)
    rw [Matrix.mul_apply] at hQQ; exact congr_arg (β u * ·) hQQ
  have hflow_w : ∀ s' : S,
      (∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * w s a) = 0 :=
    fun s' ↦ by rw [sum_mul_flow_policy_eq q hf w₀ s', hWQ s', sub_self]
  have hexcess : ∀ s' : S, (∑ a : A s', w s' a) +
      (∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a) = β s' :=
    fun s' ↦ by
      have hw_sum : (∑ a : A s', w s' a) = w₀ s' := by
        dsimp only [w]; rw [← Finset.mul_sum, hf.sum_eq_one s', mul_one]
      have hy_lin : (∑ s : S, (y₀ s + c * w₀ s) * Q s s') =
          (∑ s : S, y₀ s * Q s s') + c * ∑ s : S, w₀ s * Q s s' := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hy0_eq : y₀ s' - ∑ s : S, y₀ s * Q s s' = β s' - w₀ s' := by
        have hmul : (∑ s : S, y₀ s * Q s s') = ∑ u : S, β u * (H * Q) u s' := by
          simp_rw [y₀, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, Matrix.mul_apply]
        have hHQ : ∀ u : S, H u s' - (H * Q) u s' =
            (if u = s' then (1 : ℝ) else 0) - Qstar u s' := fun u ↦ by
          have hid := congr_arg (fun M : Matrix S S ℝ ↦ M u s') (deviationMatrix_mul_one_sub hQ)
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply] at hid
          exact hid
        rw [hmul, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, hHQ, mul_sub]
        simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hw_sum, sum_mul_flow_policy_eq q hf (fun s ↦ y₀ s + c * w₀ s) s', hy_lin, hWQ s']
      linarith
  refine ⟨w, y, ⟨fun s a ↦ mul_nonneg (hw₀_nonneg s) (hf.nonneg s a),
    fun s a ↦ mul_nonneg (hy_comb_nonneg s) (hf.nonneg s a), hflow_w, hexcess⟩, ?_⟩
  rw [multichainLPObj_apply]
  have hobj_s : ∀ s : S, (∑ a : A s, r s a * w s a) = w₀ s * stateDepMDPReward r f s := fun s ↦ by
    rw [stateDepMDPReward_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [w]; ring
  simp_rw [hobj_s, w₀, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only [Qstar, Q]; simp_rw [mul_assoc, ← Finset.mul_sum, mulVec, dotProduct]

/-- **Pure Blackwell-optimal LP optimality**: when every action set `A s` is nonempty and
`β > 0`, there exist a deterministic Blackwell-optimal policy `d` and an LP-optimal pair
`(w*, y*)` achieving the `β`-weighted optimal Cesàro gain. -/
theorem exists_isMultichainLPOptimal_pure [∀ s, Nonempty (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ)
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) :
    ∃ (d : ∀ s, A s) (wStar yStar : ∀ s, A s → ℝ),
      IsMultichainLPOptimal q r β wStar yStar ∧
        multichainLPObj r wStar =
          ∑ s, β s * (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
            stateDepMDPReward r (stateDepPurePolicy d)) s := by
  obtain ⟨d, hd⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  have hgb := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hd
  obtain ⟨wMod, hwMod, _⟩ := exists_modified_bias_le_of_gain_bias q r
    (fun s a ↦ (hgb s a).1) (fun s a ↦ (hgb s a).2)
  obtain ⟨wStar, yStar, hfeas, hobj⟩ :=
    exists_isMultichainLPFeasible_of_stationary hq r hβ (isStateDepPolicy_stateDepPurePolicy d)
  refine ⟨d, wStar, yStar, ⟨hfeas, fun w' y' hfeas' ↦ ?_⟩, hobj⟩
  exact (multichainLPObj_le_weighted_gain_of_modified_bias hfeas'
    (fun s a ↦ (hgb s a).1) hwMod).trans_eq hobj.symm

end WeakDualityAndPureOptimality

/-! ### 3. Induced stationary policy and behavioral average optimality -/

section InducedPolicyOptimality

universe u
variable {S : Type u} {A : S → Type u}

/-- If `w ≥ 0` everywhere and `∑ a, w s a > 0` at every state `s`, then `multichainLPPolicy w` is a
valid stationary MDP policy. -/
theorem isStateDepPolicy_multichainLPPolicy [∀ s, Fintype (A s)] {w : ∀ s, A s → ℝ}
    (hw_nonneg : ∀ s a, 0 ≤ w s a) (hw_pos : ∀ s, 0 < ∑ a, w s a) :
    IsStateDepPolicy (multichainLPPolicy w) := by
  rw [isStateDepPolicy_iff]; intro s; rw [isProbDist_iff]
  refine ⟨fun a ↦ div_nonneg (hw_nonneg s a) (hw_pos s).le, ?_⟩
  simp only [multichainLPPolicy_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (hw_pos s).ne'

private lemma sum_mul_cesaroLimitMatrix_eq [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) {W : S → ℝ}
    (hW : ∀ s' : S, (∑ s : S, W s * Q s s') = W s') (s' : S) :
    (∑ s : S, W s * cesaroLimitMatrix Q s s') = W s' := by
  have hpow : ∀ m : ℕ, ∀ t : S, (∑ s : S, W s * (Q ^ m) s t) = W t := fun m ↦ by
    induction m with
    | zero => intro t; simp [Matrix.one_apply]
    | succ m ih =>
      intro t; simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ u : S, (∑ s : S, W s * ((Q ^ m) s u * Q u t)) = W u * Q u t :=
        fun u ↦ by simp_rw [← mul_assoc, ← Finset.sum_mul, ih u]
      simp_rw [hinner, hW t]
  have havg : ∀ n : ℕ, (∑ s : S, W s * cesaroAvgMatrix Q n s s') = W s' := fun n ↦ by
    simp_rw [cesaroAvgMatrix_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ m : ℕ, (∑ s : S, W s * ((n + 1 : ℝ)⁻¹ * (Q ^ m) s s')) =
        (n + 1 : ℝ)⁻¹ * W s' := fun m ↦ by
      simp_rw [← mul_assoc, mul_comm (W _) _, mul_assoc, ← Finset.mul_sum, hpow m s']
    simp_rw [hinner, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
    rw [← mul_assoc, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (Nat.cast_add_one_pos n).ne', one_mul]
  have htend : Tendsto (fun n : ℕ ↦ ∑ s : S, W s * cesaroAvgMatrix Q n s s') atTop
      (𝓝 (∑ s : S, W s * cesaroLimitMatrix Q s s')) :=
    tendsto_finsetSum _ fun s _ ↦ (tendsto_cesaroAvgMatrix_apply hQ s s').const_mul (W s)
  simp_rw [havg] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Stationary Cesàro gain optimality of LP solutions**: for any optimal LP solution `(w, y)`
with `∑ a, w s a > 0` at every state `s`, the induced stationary policy `f* = multichainLPPolicy w`
achieves the maximal Cesàro limiting-average gain among all stationary policies at every state. -/
theorem cesaroGain_eq_optimal_of_isMultichainLPOptimal [Fintype S] [∀ s, Fintype (A s)]
    [∀ s, Nonempty (A s)] [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q)
    {r : ∀ s, A s → ℝ} {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) (hw_pos : ∀ s, 0 < ∑ a, w s a) :
    let fStar := multichainLPPolicy w
    ∀ s (f' : ∀ t, A t → ℝ), IsStateDepPolicy f' →
      (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
        (cesaroLimitMatrix (stateDepMDPMatrix q fStar) *ᵥ stateDepMDPReward r fStar) s := by
  intro fStar
  have hfStar : IsStateDepPolicy fStar := isStateDepPolicy_multichainLPPolicy hopt.1.1 hw_pos
  let Q := stateDepMDPMatrix q fStar
  let Qstar := cesaroLimitMatrix Q
  let rf := stateDepMDPReward r fStar
  let ψ := Qstar *ᵥ rf
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_stateDepMDPMatrix hq hfStar
  let W : S → ℝ := fun s ↦ ∑ a : A s, w s a
  have hWf : ∀ s (a : A s), W s * fStar s a = w s a := fun s a ↦ by
    dsimp only [fStar]; rw [multichainLPPolicy_apply, mul_div_cancel₀ _ (hw_pos s).ne']
  have hobj_W : multichainLPObj r w = ∑ s : S, W s * rf s := by
    rw [multichainLPObj_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [rf]; rw [stateDepMDPReward_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← hWf s a]; ring
  have hWQ : ∀ s' : S, (∑ s : S, W s * Q s s') = W s' := fun s' ↦ by
    have h1 := sum_mul_flow_policy_eq q hfStar W s'
    have h2 : (∑ s : S, ∑ a : A s,
        ((if s = s' then (1 : ℝ) else 0) - q s a s') * (W s * fStar s a)) = 0 := by
      simp_rw [hWf]; exact hopt.1.2.2.1 s'
    linarith
  have hWψ : (∑ s : S, W s * ψ s) = multichainLPObj r w := by
    rw [hobj_W]; simp_rw [ψ, mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_; dsimp only [Qstar]
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_cesaroLimitMatrix_eq hQ hWQ s']
  obtain ⟨d, hd⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  let φStar := cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
    stateDepMDPReward r (stateDepPurePolicy d)
  have hgb := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hd
  obtain ⟨wMod, hwMod, _⟩ := exists_modified_bias_le_of_gain_bias q r
    (fun s a ↦ (hgb s a).1) (fun s a ↦ (hgb s a).2)
  have hobj_le : multichainLPObj r w ≤ ∑ s : S, β s * φStar s :=
    multichainLPObj_le_weighted_gain_of_modified_bias hopt.1 (fun s a ↦ (hgb s a).1) hwMod
  obtain ⟨wd, yd, hfeas_d, hobj_d⟩ :=
    exists_isMultichainLPFeasible_of_stationary hq r hβ (isStateDepPolicy_stateDepPurePolicy d)
  have hobj_ge : (∑ s : S, β s * φStar s) ≤ multichainLPObj r w := hobj_d ▸ hopt.2 wd yd hfeas_d
  have hWφ_le : (∑ s : S, W s * φStar s) ≤ ∑ s : S, β s * φStar s :=
    sum_w_mul_le_sum_beta_mul hopt.1 (fun s a ↦ (hgb s a).1)
  have hψ_le_φ : ∀ s : S, ψ s ≤ φStar s :=
    fun s ↦ cesaroGain_le_of_isBlackwellOptimalPolicy hq hd hfStar s
  have hWψ_le_Wφ : (∑ s : S, W s * ψ s) ≤ ∑ s : S, W s * φStar s :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hψ_le_φ s) (hw_pos s).le
  have hdiff_sum : (∑ s : S, W s * (φStar s - ψ s)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  have hψ_eq_φ : ∀ s : S, ψ s = φStar s := fun s ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ mul_nonneg (hw_pos t).le (sub_nonneg.mpr (hψ_le_φ t)))).mp
      hdiff_sum s (Finset.mem_univ s)
    linarith [(mul_eq_zero.mp h0).resolve_left (hw_pos s).ne']
  intro s f' hf'
  exact (cesaroGain_le_of_isBlackwellOptimalPolicy hq hd hf' s).trans_eq (hψ_eq_φ s).symm

/-- Any behavioral MDP strategy achieves limiting-average payoff at most the Cesàro gain of a
pure Blackwell-optimal policy. -/
theorem mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ)
    {dBw : ∀ s, A s} (hdBw : IsBlackwellOptimalPolicy q r (stateDepPurePolicy dBw))
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) (s : S) :
    mdpLimitingAvgPayoff hq r s hπ ≤
      (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy dBw)) *ᵥ
        stateDepMDPReward r (stateDepPurePolicy dBw)) s := by
  let φStar := cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy dBw)) *ᵥ
    stateDepMDPReward r (stateDepPurePolicy dBw)
  have hgb := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hdBw
  obtain ⟨wMod, hwMod, _⟩ := exists_modified_bias_le_of_gain_bias q r
    (fun t a ↦ (hgb t a).1) (fun t a ↦ (hgb t a).2)
  let fUnit : S → PUnit.{u + 1} → ℝ := fun _ _ ↦ 1
  have hfUnit : IsSGStationary₂ fUnit := fun _ ↦ isProbDist_const_one
  rw [mdpLimitingAvgPayoff_eq_sgLimitingAvgPayoff hq r s hπ]
  refine sgLimitingAvgPayoff_le_of_modified_bias (isSGTransitionLaw_of_mdp hq)
    (fun t a (_ : PUnit.{u + 1}) ↦ r t a) hfUnit (φ := φStar) (w := wMod)
    (fun t a ↦ ?_) (fun t a ↦ ?_) (isSGBehavioral₁_mdp hπ) s
  · dsimp only [φStar]; simpa [fUnit] using (hgb t a).1
  · dsimp only [φStar]; simpa [fUnit] using hwMod t a

/-- The limiting-average payoff of a stationary MDP policy equals its Cesàro gain vector. -/
theorem mdpLimitingAvgPayoff_stationary_eq_cesaro [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) (s : S) :
    mdpLimitingAvgPayoff hq r s (isMDPBehavioral_of_sg (isSGBehavioral₁_stationary hf)) =
      (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f) s := by
  let fUnit : S → PUnit.{u + 1} → ℝ := fun _ _ ↦ 1
  have hfUnit : IsSGStationary₂ fUnit := fun _ ↦ isProbDist_const_one
  have hsg := sgLimitingAvgPayoff_unit_eq_mdpLimitingAvgPayoff hq r s
    (isSGBehavioral₁_stationary hf) isSGBehavioral₂_unit
  have hstat := sgLimitingAvgPayoff_stationary_eq_cesaro (isSGTransitionLaw_of_mdp hq)
    (fun t a (_ : PUnit.{u + 1}) ↦ r t a) hf hfUnit s
  have hmat : sgPolicyMatrix (fun t a (_ : PUnit.{u + 1}) t' ↦ q t a t') f fUnit =
      stateDepMDPMatrix q f := by
    ext t t'; simp [sgPolicyMatrix_apply, stateDepMDPMatrix_apply, fUnit]
  have hrew : sgPolicyReward (fun t a (_ : PUnit.{u + 1}) ↦ r t a) f fUnit =
      stateDepMDPReward r f := by
    ext t; simp [sgPolicyReward_apply, stateDepMDPReward_apply, fUnit]
  have hunit_eq : sgLimitingAvgPayoff (isSGTransitionLaw_of_mdp hq)
      (fun t a (_ : PUnit.{u + 1}) ↦ r t a) s
      (isSGBehavioral₁_stationary hf) isSGBehavioral₂_unit =
      sgLimitingAvgPayoff (isSGTransitionLaw_of_mdp hq)
        (fun t a (_ : PUnit.{u + 1}) ↦ r t a) s
        (isSGBehavioral₁_stationary hf) (isSGBehavioral₂_stationary hfUnit) := rfl
  rw [← hsg, hunit_eq, hstat, hmat, hrew]

/-- **Behavioral MDP optimality of LP-induced stationary policies**: for any optimal LP solution
`(w, y)` with `∑ a, w s a > 0` at every state `s`, the induced stationary policy
`multichainLPPolicy w` achieves the maximal limiting-average payoff `mdpLimitingAvgPayoff` among
**all** behavioral MDP strategies `π` at every initial state `s`. -/
theorem mdpLimitingAvgPayoff_le_multichainLPPolicy [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {r : ∀ s, A s → ℝ}
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) (hw_pos : ∀ s, 0 < ∑ a, w s a)
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) (s : S) :
    mdpLimitingAvgPayoff hq r s hπ ≤
      mdpLimitingAvgPayoff hq r s
        (isMDPBehavioral_of_sg (isSGBehavioral₁_stationary
          (isStateDepPolicy_multichainLPPolicy hopt.1.1 hw_pos))) := by
  have instNe : ∀ t : S, Nonempty (A t) := fun t ↦ by
    by_contra h; rw [not_nonempty_iff] at h; have h0 := hw_pos t; simp at h0
  obtain ⟨d, hd⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  have hlhs := mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro hq r hd hπ s
  have hrhs := mdpLimitingAvgPayoff_stationary_eq_cesaro hq r
    (isStateDepPolicy_multichainLPPolicy hopt.1.1 hw_pos) s
  have hmid := cesaroGain_eq_optimal_of_isMultichainLPOptimal hq hβ hopt hw_pos s
    (stateDepPurePolicy d) (isStateDepPolicy_stateDepPurePolicy d)
  linarith

/-- **Pure stationary policy extraction from LP optimality**: for any optimal LP solution `(w, y)`
with `∑ a, w s a > 0` at every state `s`, there exists a pure stationary policy `d : ∀ s, A s`
supported in `{a | 0 < w s a}` that achieves the maximal Cesàro gain among all stationary
policies and the maximal limiting-average payoff among all behavioral MDP strategies. -/
theorem exists_purePolicy_optimal_of_isMultichainLPOptimal [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {r : ∀ s, A s → ℝ}
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) (hw_pos : ∀ s, 0 < ∑ a, w s a) :
    ∃ d : ∀ s, A s, (∀ s, 0 < w s (d s)) ∧
      (∀ s (f' : ∀ t, A t → ℝ), IsStateDepPolicy f' →
        (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
          (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
            stateDepMDPReward r (stateDepPurePolicy d)) s) ∧
      (∀ s {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π),
        mdpLimitingAvgPayoff hq r s hπ ≤
          mdpLimitingAvgPayoff hq r s
            (isMDPBehavioral_of_sg (isSGBehavioral₁_stationary
              (isStateDepPolicy_stateDepPurePolicy d)))) := by
  have instNe : ∀ t : S, Nonempty (A t) := fun t ↦ by
    by_contra h; rw [not_nonempty_iff] at h; have h0 := hw_pos t; simp at h0
  have hsupp : ∀ s : S, ∃ a : A s, 0 < w s a := fun s ↦ by
    by_contra h; push Not at h
    have hle : (∑ a : A s, w s a) ≤ 0 := Finset.sum_nonpos fun a _ ↦ h a
    linarith [hw_pos s]
  choose d hd_pos using hsupp
  obtain ⟨dBw, hdBw⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  let φStar := cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy dBw)) *ᵥ
    stateDepMDPReward r (stateDepPurePolicy dBw)
  have hgb := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hdBw
  obtain ⟨wMod, hwMod, _⟩ := exists_modified_bias_le_of_gain_bias q r
    (fun s a ↦ (hgb s a).1) (fun s a ↦ (hgb s a).2)
  let W : S → ℝ := fun s ↦ ∑ a : A s, w s a
  have hsum_gain : (∑ s : S, ∑ a : A s, w s a * (φStar s - ∑ s', q s a s' * φStar s')) = 0 := by
    rw [← sum_mul_flow_eq q w φStar]
    exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
  have hobj_le : multichainLPObj r w ≤ ∑ s : S, β s * φStar s :=
    multichainLPObj_le_weighted_gain_of_modified_bias hopt.1 (fun s a ↦ (hgb s a).1) hwMod
  obtain ⟨wd, yd, hfeas_d, hobj_d⟩ :=
    exists_isMultichainLPFeasible_of_stationary hq r hβ (isStateDepPolicy_stateDepPurePolicy dBw)
  have hobj_ge : (∑ s : S, β s * φStar s) ≤ multichainLPObj r w := hobj_d ▸ hopt.2 wd yd hfeas_d
  have hWφ_le : (∑ s : S, W s * φStar s) ≤ ∑ s : S, β s * φStar s :=
    sum_w_mul_le_sum_beta_mul hopt.1 (fun s a ↦ (hgb s a).1)
  have hWφ_ge : multichainLPObj r w ≤ ∑ s : S, W s * φStar s := by
    rw [multichainLPObj_apply]
    have h1 : (∑ s : S, ∑ a : A s, r s a * w s a) ≤
        ∑ s : S, ∑ a : A s, w s a * (φStar s + (wMod s - ∑ s', q s a s' * wMod s')) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
        rw [mul_comm (r s a)]
        exact mul_le_mul_of_nonneg_left (by linarith [hwMod s a]) (hopt.1.1 s a)
    have h2 : (∑ s : S, ∑ a : A s, w s a * (φStar s + (wMod s - ∑ s', q s a s' * wMod s'))) =
        ∑ s : S, W s * φStar s := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hfl : (∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s')) = 0 := by
        rw [← sum_mul_flow_eq q w wMod]
        exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
      rw [hfl, add_zero]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    exact h1.trans_eq h2
  have hsum_bias :
      (∑ s : S, ∑ a : A s, w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s))) =
        0 := by
    have hrew : (∑ s : S, ∑ a : A s,
        w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s))) =
        (∑ s : S, W s * φStar s) - (∑ s : S, ∑ a : A s, r s a * w s a) +
          ∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s') := by
      have hterm : ∀ s : S, ∀ a : A s,
          w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s)) =
            w s a * φStar s - r s a * w s a + w s a * (wMod s - ∑ s', q s a s' * wMod s') :=
        fun s a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    have hfl : (∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s')) = 0 := by
      rw [← sum_mul_flow_eq q w wMod]
      exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
    rw [hrew, hfl, ← multichainLPObj_apply]; linarith
  have hd_gain : ∀ s : S, ∑ s', q s (d s) s' * φStar s' = φStar s := fun s ↦ by
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hopt.1.1 t a) (sub_nonneg.mpr (hgb t a).1)).mp hsum_gain s (Finset.mem_univ s)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (hopt.1.1 s a) (sub_nonneg.mpr (hgb s a).1)).mp hs0 (d s) (Finset.mem_univ (d s))
    linarith [(mul_eq_zero.mp ha0).resolve_left (hd_pos s).ne']
  have hd_bias : ∀ s : S, r s (d s) + ∑ s', q s (d s) s' * wMod s' - wMod s = φStar s := fun s ↦ by
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hopt.1.1 t a) (sub_nonneg.mpr (hwMod t a))).mp hsum_bias s (Finset.mem_univ s)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (hopt.1.1 s a) (sub_nonneg.mpr (hwMod s a))).mp hs0 (d s) (Finset.mem_univ (d s))
    linarith [(mul_eq_zero.mp ha0).resolve_left (hd_pos s).ne']
  have hd_cesaro :
      cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
        stateDepMDPReward r (stateDepPurePolicy d) = φStar := by
    let Qd := stateDepMDPMatrix q (stateDepPurePolicy d)
    have hQd := isStochasticMatrix_stateDepMDPMatrix hq (isStateDepPolicy_stateDepPurePolicy d)
    have hQdφ : Qd *ᵥ φStar = φStar := funext fun s ↦ by
      simp only [mulVec, dotProduct, Qd, stateDepMDPMatrix_pure, Matrix.of_apply]; exact hd_gain s
    have hQd_poiss : stateDepMDPReward r (stateDepPurePolicy d) + Qd *ᵥ wMod - wMod = φStar :=
      funext fun s ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Qd, stateDepMDPMatrix_pure,
          stateDepMDPReward_pure, Matrix.of_apply]
        exact hd_bias s
    have hmul := congr_arg (fun v ↦ cesaroLimitMatrix Qd *ᵥ v) hQd_poiss
    have hzero : cesaroLimitMatrix Qd *ᵥ (Qd *ᵥ wMod) = cesaroLimitMatrix Qd *ᵥ wMod := by
      rw [mulVec_mulVec, cesaroLimitMatrix_mul hQd]
    rw [mulVec_sub, mulVec_add, hzero, cesaroLimitMatrix_mulVec_of_mulVec_eq hQd hQdφ] at hmul
    ext s; have hs := congr_fun hmul s; simp only [Pi.sub_apply, Pi.add_apply] at hs; linarith
  refine ⟨d, hd_pos, fun s f' hf' ↦ ?_, fun s π hπ ↦ ?_⟩
  · rw [hd_cesaro]; exact cesaroGain_le_of_isBlackwellOptimalPolicy hq hdBw hf' s
  · rw [mdpLimitingAvgPayoff_stationary_eq_cesaro hq r (isStateDepPolicy_stateDepPurePolicy d) s,
      hd_cesaro]
    exact mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro hq r hdBw hπ s

/-- At any transient state `s` where `∑ a, w s a = 0` for an LP-feasible pair `(w, y)` with
`β > 0`, the secondary weight sum `∑ a, y s a` is strictly positive. -/
lemma sum_y_pos_of_sum_w_eq_zero [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {β : S → ℝ} (hβ : ∀ s, 0 < β s)
    {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y) {s : S}
    (hw0 : ∑ a : A s, w s a = 0) :
    0 < ∑ a : A s, y s a := by
  have hex := hfeas.2.2.2 s
  rw [hw0, zero_add] at hex
  have hterm : ∀ (u : S) (a : A u),
      ((if u = s then (1 : ℝ) else 0) - q u a s) * y u a =
        (if u = s then y u a else 0) - q u a s * y u a :=
    fun u a ↦ by split_ifs <;> ring
  have hrow : ∀ u : S, (∑ a : A u, if u = s then y u a else 0) =
      if u = s then ∑ a : A u, y u a else 0 := fun u ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, hrow, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hex
  have hq_nonneg : 0 ≤ ∑ u : S, ∑ a : A u, q u a s * y u a :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hq.nonneg u a s) (hfeas.2.1 u a)
  linarith [hβ s]

/-- Every state has a nonempty action set whenever the multichain LP has a feasible solution with
positive state weights `β > 0`. -/
lemma nonempty_actions_of_isMultichainLPFeasible [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {β : S → ℝ}
    (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y)
    (s : S) : Nonempty (A s) := by
  by_contra h; rw [not_nonempty_iff] at h
  have hy_pos := sum_y_pos_of_sum_w_eq_zero hq hβ hfeas (by simp : ∑ a : A s, w s a = 0)
  simp at hy_pos

/-- **Feasibility of the full Hordijk–Kallenberg policy**: for any LP-feasible pair `(w, y)` with
positive state weights `β > 0`, `multichainLPFullPolicy w y` defines a valid stationary MDP policy
at every state, including transient states where `∑ a, w s a = 0`. -/
theorem isStateDepPolicy_multichainLPFullPolicy [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {β : S → ℝ} (hβ : ∀ s, 0 < β s)
    {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y) :
    IsStateDepPolicy (multichainLPFullPolicy w y) := by
  let z : ∀ s, A s → ℝ := fun s a ↦ if 0 < ∑ a' : A s, w s a' then w s a else y s a
  have hz0 : ∀ s a, 0 ≤ z s a := fun s a ↦ by
    dsimp only [z]; split_ifs
    · exact hfeas.1 s a
    · exact hfeas.2.1 s a
  have hzpos : ∀ s, 0 < ∑ a : A s, z s a := fun s ↦ by
    by_cases hw : 0 < ∑ a' : A s, w s a'
    · simp [z, hw]
    · have hw0 : ∑ a' : A s, w s a' = 0 :=
        le_antisymm (not_lt.mp hw) (Finset.sum_nonneg fun a _ ↦ hfeas.1 s a)
      simpa [z, hw] using sum_y_pos_of_sum_w_eq_zero hq hβ hfeas hw0
  have hpol_eq : multichainLPFullPolicy w y = multichainLPPolicy z := by
    ext s a; rw [multichainLPFullPolicy_apply, multichainLPPolicy_apply]
    by_cases hw : 0 < ∑ a' : A s, w s a' <;> simp [z, hw]
  rw [hpol_eq]
  exact isStateDepPolicy_multichainLPPolicy hz0 hzpos

end InducedPolicyOptimality

end Papers.arxiv_2302_07151
