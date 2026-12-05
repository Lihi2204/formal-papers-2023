module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.Trajectory

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy–Occupancy Bijection, Policy Regularizers, and CMDP Equivalence

Formalization of the one-to-one policy–occupancy correspondence
$\boldsymbol{\mu} \mapsto \boldsymbol{\pi}^{\boldsymbol{\mu}}$, Proposition 3.1 (convexity of
policy-regularized occupancy objectives on $\mathbb{R}_+^{nm}$, repaired strict convexity on
$\mathcal{M}$, and counterexamples on $\mathbb{R}_+^{nm}$ and $\Delta_{\mathcal{S} \times
\mathcal{A}}$), and the equivalence between policy-space and occupancy-space CMDP problems in
Schlaginhaufen and Kamgarpour, "Identifiability and Generalizability in Constrained Inverse
Reinforcement Learning" (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.extractedPolicy`,
  `Papers.arxiv_2306_00629.occupancyMeasure_extractedPolicy`,
  `Papers.arxiv_2306_00629.extractedPolicy_occupancyMeasure`,
  `Papers.arxiv_2306_00629.mem_bellmanFlowSet_iff_exists_policy`: bijective policy extraction
  $\boldsymbol{\mu} \mapsto \boldsymbol{\pi}^{\boldsymbol{\mu}}$ (`\eqref{eq:pi_mu}`).
- `Papers.arxiv_2306_00629.statePolicyReg`, `Papers.arxiv_2306_00629.policyReg`,
  `Papers.arxiv_2306_00629.convexOn_policyReg_nonnegOrthant`,
  `Papers.arxiv_2306_00629.strictConvexOn_policyReg_bellmanFlowSet`,
  `Papers.arxiv_2306_00629.not_strictConvexOn_policyReg_nonnegOrthant`,
  `Papers.arxiv_2306_00629.not_strictConvexOn_policyReg_probSimplex`: Proposition 3.1(a),
  repaired Proposition 3.1(b) on $\mathcal{M}$, and counterexamples on $\mathbb{R}_+^{nm}$ and
  $\Delta_{\mathcal{S} \times \mathcal{A}}$.
- `Papers.arxiv_2306_00629.policyCMDPFeasible`, `Papers.arxiv_2306_00629.policyCMDPObj`,
  `Papers.arxiv_2306_00629.policyCMDP_equiv_occupancyCMDP`: equivalence between policy-space and
  occupancy-space regularized CMDPs.

## Source correspondence

- Section 2 (`\label{sec:background}`, `\eqref{eq:cmdp_policy}`): `policyCMDPFeasible`,
  `policyCMDPObj`.
- Section 3.1 (`\label{sec:convex_viewpoint}`, `\eqref{eq:pi_mu}`, `\eqref{eq:cmdp_occ}`):
  `extractedPolicy`, `mem_bellmanFlowSet_iff_exists_policy`, `policyCMDP_equiv_occupancyCMDP`.
- Proposition 3.1 (`\label{prop:convexity}`, Appendix B.2): `statePolicyReg`, `policyReg`,
  `convexOn_policyReg_nonnegOrthant`, `convexOn_policyReg_bellmanFlowSet`,
  `strictConvexOn_policyReg_bellmanFlowSet`, `not_strictConvexOn_policyReg_nonnegOrthant`,
  `not_strictConvexOn_policyReg_probSimplex`.

## Formalization Notes

- Proposition 3.1(b): $f(\boldsymbol{\mu}) = \sum_{s : \nu(s) > 0}
  \nu(s)\,\Omega(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot \mid s))$ is positively $1$-homogeneous
  on $\mathbb{R}_+^{nm}$ and fails strict convexity on $\mathbb{R}_+^{nm}$ (and on
  $\Delta_{\mathcal{S} \times \mathcal{A}}$ when $|\mathcal{S}| \ge 2$); it is strictly convex on
  the Bellman occupancy set $\mathcal{M}$ (`strictConvexOn_policyReg_bellmanFlowSet`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Policy Extraction and Occupancy Bijection -/

section PolicyExtraction

variable {S A : Type*}

/-- Canonical policy $\boldsymbol{\pi}^{\boldsymbol{\mu}} : \mathcal{S} \to \Delta_{\mathcal{A}}$
extracted from an occupancy vector $\boldsymbol{\mu}$, guarded by positive part so it is a valid
`PMF A` for every $\boldsymbol{\mu} \in \mathbb{R}^{\mathcal{S} \times \mathcal{A}}$. -/
def extractedPolicy [Fintype A] [Nonempty A] (μ : EuclideanSpace ℝ (S × A)) : S → PMF A := fun s ↦
  let posSum : ℝ := ∑ a : A, max 0 (μ (s, a))
  if hs : 0 < posSum then
    PMF.ofFintype (fun a ↦ ENNReal.ofReal (max 0 (μ (s, a)) / posSum)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (le_max_left 0 _) hs.le,
        ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one])
  else
    PMF.ofFintype (fun _ : A ↦ (Fintype.card A : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))

/-- Definitional unfolding of `extractedPolicy`. -/
lemma extractedPolicy_def [Fintype A] [Nonempty A] (μ : EuclideanSpace ℝ (S × A)) :
    extractedPolicy μ = fun s ↦
      let posSum : ℝ := ∑ a : A, max 0 (μ (s, a))
      if hs : 0 < posSum then
        PMF.ofFintype (fun a ↦ ENNReal.ofReal (max 0 (μ (s, a)) / posSum)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (le_max_left 0 _) hs.le,
            ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one])
      else
        PMF.ofFintype (fun _ : A ↦ (Fintype.card A : ℝ≥0∞)⁻¹) (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)) := rfl

/-- Exact formula for `(extractedPolicy μ s a).toReal` on nonnegative vectors. -/
lemma toReal_extractedPolicy_of_nonneg [Fintype A] [Nonempty A] {μ : EuclideanSpace ℝ (S × A)}
    (hμ : ∀ sa, 0 ≤ μ sa) (s : S) (a : A) :
    (extractedPolicy μ s a).toReal =
      if 0 < stateSum μ s then μ (s, a) / stateSum μ s else (Fintype.card A : ℝ)⁻¹ := by
  have hposSum : (∑ a' : A, max 0 (μ (s, a'))) = stateSum μ s :=
    Finset.sum_congr rfl fun a' _ ↦ max_eq_right (hμ (s, a'))
  by_cases hs : 0 < stateSum μ s
  · have hs' : 0 < ∑ a' : A, max 0 (μ (s, a')) := hposSum.symm ▸ hs
    rw [ite_eq_left hs]
    unfold extractedPolicy
    rw [dite_eq_left hs', PMF.ofFintype_apply, hposSum, max_eq_right (hμ (s, a))]
    exact ENNReal.toReal_ofReal (div_nonneg (hμ (s, a)) hs.le)
  · have hs' : ¬ 0 < ∑ a' : A, max 0 (μ (s, a')) := fun h ↦ hs (hposSum ▸ h)
    rw [ite_eq_right hs]
    unfold extractedPolicy
    rw [dite_eq_right hs']
    simp

/-- Exact formula `condActionDist μ s a` for `(extractedPolicy μ s a).toReal` at visited states. -/
lemma toReal_extractedPolicy_eq_condActionDist [Fintype A] [Nonempty A]
    {μ : EuclideanSpace ℝ (S × A)} (hμ : ∀ sa, 0 ≤ μ sa) {s : S} (hs : 0 < stateSum μ s)
    (a : A) :
    (extractedPolicy μ s a).toReal = condActionDist μ s a := by
  rw [toReal_extractedPolicy_of_nonneg hμ s a, ite_eq_left hs, condActionDist_apply]

/-- For every $\boldsymbol{\mu} \in \mathcal{M}$, `occupancyMeasure P ν₀ hγ₀ hγ₁
(extractedPolicy μ) = μ`. -/
theorem occupancyMeasure_extractedPolicy [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ bellmanFlowSet P ν₀ γ) :
    occupancyMeasure P ν₀ hγ₀ hγ₁ (extractedPolicy μ) = μ := by
  let ν : S → ℝ := stateSum μ
  have hν_nn : ∀ s, 0 ≤ ν s := fun s ↦ Finset.sum_nonneg fun a _ ↦ hμ.1 (s, a)
  have hmul : ∀ s a, ν s * (extractedPolicy μ s a).toReal = μ (s, a) := fun s a ↦ by
    rw [toReal_extractedPolicy_of_nonneg hμ.1 s a]
    by_cases hs : 0 < ν s
    · rw [ite_eq_left hs]
      exact mul_div_cancel₀ _ hs.ne'
    · have hs0 : ν s = 0 := le_antisymm (not_lt.1 hs) (hν_nn s)
      have hsa0 : μ (s, a) = 0 := le_antisymm
        ((Finset.single_le_sum (fun a' _ ↦ hμ.1 (s, a')) (Finset.mem_univ a)).trans hs0.le)
        (hμ.1 (s, a))
      simp [hs0, hsa0]
  have hfix : occupancyAdjointOp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal)
      (extractedPolicy μ) ν = ν := by
    ext s'
    rw [occupancyAdjointOp_apply]
    simp_rw [hmul]
    have hflow := hμ.2 s'
    rw [inner_flowCol_eq] at hflow
    dsimp only [ν]
    rw [stateSum_apply]
    linarith
  have huniq : ν = stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal)
      (extractedPolicy μ) :=
    stateOccupancy_unique P hγ₀ hγ₁ _ (extractedPolicy μ) hfix
  ext ⟨s, a⟩
  rw [occupancyMeasure_def, toEuclid_apply, policyOccupancyFlow_apply, ← huniq]
  exact hmul s a

/-- On visited states ($0 < \nu^{\boldsymbol{\pi}}(s)$), `extractedPolicy` recovers
$\boldsymbol{\pi}(\cdot \mid s)$. -/
theorem extractedPolicy_occupancyMeasure [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {s : S} (hs : 0 < stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s) :
    extractedPolicy (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s = π s := by
  have hmem := occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ π
  have hsum_eq := stateSum_occupancyMeasure P ν₀ hγ₀ hγ₁ π s
  ext a
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (π s) a),
    toReal_extractedPolicy_eq_condActionDist hmem.1 hs a, condActionDist_apply, hsum_eq,
    occupancyMeasure_def, toEuclid_apply, policyOccupancyFlow_apply]
  rw [hsum_eq] at hs
  rw [mul_div_cancel_left₀ _ hs.ne']

/-- Characterization of $\mathcal{M}$ as the exact image of Markov policies $\Pi = (\mathcal{S} \to
\Delta_{\mathcal{A}})$ under $\boldsymbol{\pi} \mapsto \boldsymbol{\mu}^{\boldsymbol{\pi}}$. -/
theorem mem_bellmanFlowSet_iff_exists_policy [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ bellmanFlowSet P ν₀ γ ↔ ∃ π : S → PMF A, occupancyMeasure P ν₀ hγ₀ hγ₁ π = μ :=
  ⟨fun hμ ↦ ⟨extractedPolicy μ, occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ⟩,
    fun ⟨π, hπ⟩ ↦ hπ ▸ occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ π⟩

end PolicyExtraction

/-! ### Policy Regularizations, Proposition 3.1, and Policy–Occupancy Equivalence -/

section PolicyRegularizationAndEquivalence

variable {S A K : Type*}

/-- State-dependent occupancy-measure regularizer $f(\boldsymbol{\mu}) = \sum_{s : \nu(s) > 0}
\nu(s)\,\Omega_s(\boldsymbol{\mu}_s / \nu(s))$ induced by policy regularizers
$\Omega_s : \mathbb{R}^{\mathcal{A}} \to \mathbb{R}$. -/
def statePolicyReg [Fintype S] [Fintype A] (Ω : S → EuclideanSpace ℝ A → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  ∑ s : S, if 0 < stateSum μ s then stateSum μ s * Ω s (condActionDist μ s) else 0

/-- Definitional unfolding of `statePolicyReg`. -/
lemma statePolicyReg_def [Fintype S] [Fintype A] (Ω : S → EuclideanSpace ℝ A → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    statePolicyReg Ω μ =
      ∑ s : S, if 0 < stateSum μ s then stateSum μ s * Ω s (condActionDist μ s) else 0 :=
  rfl

/-- Occupancy-measure regularizer $f(\boldsymbol{\mu}) = \sum_{s : \nu(s) > 0}
\nu(s)\,\Omega(\boldsymbol{\mu}_s / \nu(s))$ induced by a policy regularizer $\Omega :
\mathbb{R}^{\mathcal{A}} \to \mathbb{R}$. -/
def policyReg [Fintype S] [Fintype A] (Ω : EuclideanSpace ℝ A → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  statePolicyReg (fun _ ↦ Ω) μ

/-- Definitional unfolding of `policyReg`. -/
lemma policyReg_def [Fintype S] [Fintype A] (Ω : EuclideanSpace ℝ A → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    policyReg Ω μ =
      ∑ s : S, if 0 < stateSum μ s then stateSum μ s * Ω (condActionDist μ s) else 0 :=
  rfl

/-- Positive $1$-homogeneity of `statePolicyReg` on $\mathbb{R}^{\mathcal{S} \times \mathcal{A}}$
for $c > 0$. -/
lemma statePolicyReg_smul_pos [Fintype S] [Fintype A] (Ω : S → EuclideanSpace ℝ A → ℝ)
    {c : ℝ} (hc : 0 < c) (μ : EuclideanSpace ℝ (S × A)) :
    statePolicyReg Ω (c • μ) = c * statePolicyReg Ω μ := by
  simp only [statePolicyReg_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : stateSum (c • μ) s = c * stateSum μ s := by
    simp only [stateSum_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hcond : condActionDist (c • μ) s = condActionDist μ s := by
    ext a
    simp only [condActionDist_apply, PiLp.smul_apply, smul_eq_mul, hsum]
    exact mul_div_mul_left _ _ hc.ne'
  rw [hsum, hcond]
  by_cases hs : 0 < stateSum μ s
  · rw [ite_eq_left hs, ite_eq_left (mul_pos hc hs)]
    ring
  · have hns : ¬ 0 < c * stateSum μ s := fun h ↦ hs (pos_of_mul_pos_right h hc.le)
    rw [ite_eq_right hs, ite_eq_right hns, mul_zero]

/-- Positive $1$-homogeneity of `policyReg` on $\mathbb{R}^{\mathcal{S} \times \mathcal{A}}$ for
$c > 0$. -/
lemma policyReg_smul_pos [Fintype S] [Fintype A] (Ω : EuclideanSpace ℝ A → ℝ) {c : ℝ} (hc : 0 < c)
    (μ : EuclideanSpace ℝ (S × A)) : policyReg Ω (c • μ) = c * policyReg Ω μ :=
  statePolicyReg_smul_pos (fun _ ↦ Ω) hc μ

/-- Evaluates `statePolicyReg Ω` at a policy occupancy measure
$\boldsymbol{\mu}^{\boldsymbol{\pi}}$. -/
theorem statePolicyReg_occupancyMeasure [Fintype S] [Fintype A]
    (Ω : S → EuclideanSpace ℝ A → ℝ) (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    statePolicyReg Ω (occupancyMeasure P ν₀ hγ₀ hγ₁ π) =
      ∑ s : S, stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s *
        Ω s (toEuclid fun a ↦ (π s a).toReal) := by
  have hmem := occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ π
  have hsum_eq := stateSum_occupancyMeasure P ν₀ hγ₀ hγ₁ π
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · congr 2
    ext a
    rw [condActionDist_apply, hsum_eq s, occupancyMeasure_def, toEuclid_apply,
      policyOccupancyFlow_apply]
    rw [hsum_eq s] at hs
    exact mul_div_cancel_left₀ _ hs.ne'
  · have hs0 : stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s = 0 :=
      le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a _ ↦ hmem.1 (s, a))
    rw [hs0, zero_mul]

/-- Evaluates `policyReg Ω` at a policy occupancy measure $\boldsymbol{\mu}^{\boldsymbol{\pi}}$. -/
theorem policyReg_occupancyMeasure [Fintype S] [Fintype A] (Ω : EuclideanSpace ℝ A → ℝ)
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    policyReg Ω (occupancyMeasure P ν₀ hγ₀ hγ₁ π) =
      ∑ s : S, stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s *
        Ω (toEuclid fun a ↦ (π s a).toReal) :=
  statePolicyReg_occupancyMeasure (fun _ ↦ Ω) P ν₀ hγ₀ hγ₁ π

/-- Relates `policyReg Ω (occupancyMeasure ... π)` to the infinite-horizon discounted expected
policy regularization against `trajMeasure P ν₀ π`. -/
theorem integral_tsum_discounted_policyReg_eq [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (Ω : EuclideanSpace ℝ A → ℝ) (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * Ω (toEuclid fun a ↦ (π (ω t).1 a).toReal))
        ∂(trajMeasure P ν₀ π) =
      policyReg Ω (occupancyMeasure P ν₀ hγ₀ hγ₁ π) := by
  let h : EuclideanSpace ℝ (S × A) := toEuclid fun sa ↦ Ω (toEuclid fun a ↦ (π sa.1 a).toReal)
  have heq : (fun ω : ℕ → S × A ↦ ∑' t : ℕ, γ ^ t * Ω (toEuclid fun a ↦ (π (ω t).1 a).toReal)) =
      fun ω : ℕ → S × A ↦ ∑' t : ℕ, γ ^ t * h (ω t) := rfl
  rw [heq, integral_tsum_discounted_eq_inner_occupancy P ν₀ hγ₀ hγ₁ π h, inner_euclid_eq_sum,
    Fintype.sum_prod_type, policyReg_occupancyMeasure]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [h, toEuclid_apply, stateSum_apply, ← Finset.mul_sum]
  ring

private lemma statePolicyReg_term_convex_le [Fintype A] {Ω : EuclideanSpace ℝ A → ℝ}
    (hΩ : ConvexOn ℝ (probSimplex A) Ω) {μ ν : EuclideanSpace ℝ (S × A)}
    (hμ : ∀ sa, 0 ≤ μ sa) (hν : ∀ sa, 0 ≤ ν sa) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (s : S) :
    (if 0 < stateSum (α • μ + β • ν) s then
        stateSum (α • μ + β • ν) s * Ω (condActionDist (α • μ + β • ν) s) else 0) ≤
      α * (if 0 < stateSum μ s then stateSum μ s * Ω (condActionDist μ s) else 0) +
        β * (if 0 < stateSum ν s then stateSum ν s * Ω (condActionDist ν s) else 0) := by
  have hsumμ : 0 ≤ stateSum μ s := Finset.sum_nonneg fun a _ ↦ hμ (s, a)
  have hsumν : 0 ≤ stateSum ν s := Finset.sum_nonneg fun a _ ↦ hν (s, a)
  by_cases hsμ : 0 < stateSum μ s <;> by_cases hsν : 0 < stateSum ν s
  · have hs : 0 < stateSum (α • μ + β • ν) s := by
      rw [stateSum_comb]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        simpa [hβ1] using hsν
      · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hsμ) (mul_nonneg hβ hsν.le)
    rw [ite_eq_left hs, ite_eq_left hsμ, ite_eq_left hsν]
    set Scomb := stateSum (α • μ + β • ν) s
    have hScomb_def : stateSum (α • μ + β • ν) s = Scomb := rfl
    have hScomb : Scomb = α * stateSum μ s + β * stateSum ν s := stateSum_comb μ ν α β s
    have hconv_pt : condActionDist (α • μ + β • ν) s =
        (α * stateSum μ s / Scomb) • condActionDist μ s +
          (β * stateSum ν s / Scomb) • condActionDist ν s := by
      rw [condActionDist_def, stateSlice_comb_eq hsμ hsν α β, smul_add, smul_smul, smul_smul,
        hScomb_def]
      simp only [div_eq_inv_mul]
    rw [hconv_pt]
    have hle := hΩ.2 (condActionDist_mem_probSimplex hμ hsμ)
      (condActionDist_mem_probSimplex hν hsν)
      (div_nonneg (mul_nonneg hα hsμ.le) hs.le)
      (div_nonneg (mul_nonneg hβ hsν.le) hs.le)
      (by rw [← add_div, ← hScomb, div_self hs.ne'])
    have hmul := mul_le_mul_of_nonneg_left hle hs.le
    have hid : Scomb *
        ((α * stateSum μ s / Scomb) * Ω (condActionDist μ s) +
          (β * stateSum ν s / Scomb) * Ω (condActionDist ν s)) =
        α * (stateSum μ s * Ω (condActionDist μ s)) +
          β * (stateSum ν s * Ω (condActionDist ν s)) := by
      field_simp [hs.ne']
    exact hmul.trans_eq hid
  · have hsν0 : stateSum ν s = 0 := le_antisymm (not_lt.1 hsν) hsumν
    have hνs0 : ∀ a, ν (s, a) = 0 := fun a ↦ le_antisymm
      ((Finset.single_le_sum (fun a' _ ↦ hν (s, a')) (Finset.mem_univ a)).trans hsν0.le)
      (hν (s, a))
    have hsum : stateSum (α • μ + β • ν) s = α * stateSum μ s := by
      rw [stateSum_comb, hsν0, mul_zero, add_zero]
    rw [ite_eq_right hsν, mul_zero, add_zero, hsum, ite_eq_left hsμ]
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hcond : condActionDist (α • μ + β • ν) s = condActionDist μ s := by
        ext a
        simp only [condActionDist_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hνs0 a, mul_zero, add_zero, hsum]
        exact mul_div_mul_left _ _ hα_pos.ne'
      rw [ite_eq_left (mul_pos hα_pos hsμ), hcond, mul_assoc]
  · have hsμ0 : stateSum μ s = 0 := le_antisymm (not_lt.1 hsμ) hsumμ
    have hμs0 : ∀ a, μ (s, a) = 0 := fun a ↦ le_antisymm
      ((Finset.single_le_sum (fun a' _ ↦ hμ (s, a')) (Finset.mem_univ a)).trans hsμ0.le)
      (hμ (s, a))
    have hsum : stateSum (α • μ + β • ν) s = β * stateSum ν s := by
      rw [stateSum_comb, hsμ0, mul_zero, zero_add]
    rw [ite_eq_right hsμ, mul_zero, zero_add, hsum, ite_eq_left hsν]
    by_cases hβ0 : β = 0
    · simp [hβ0]
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have hcond : condActionDist (α • μ + β • ν) s = condActionDist ν s := by
        ext a
        simp only [condActionDist_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hμs0 a, mul_zero, zero_add, hsum]
        exact mul_div_mul_left _ _ hβ_pos.ne'
      rw [ite_eq_left (mul_pos hβ_pos hsν), hcond, mul_assoc]
  · have hsμ0 : stateSum μ s = 0 := le_antisymm (not_lt.1 hsμ) hsumμ
    have hsν0 : stateSum ν s = 0 := le_antisymm (not_lt.1 hsν) hsumν
    have hsum : stateSum (α • μ + β • ν) s = 0 := by
      rw [stateSum_comb, hsμ0, hsν0, mul_zero, mul_zero, add_zero]
    rw [hsum, ite_eq_right (lt_irrefl 0), ite_eq_right hsμ, ite_eq_right hsν, mul_zero, mul_zero,
      add_zero]

/-- Convexity of `statePolicyReg Ω` on $\mathbb{R}_+^{nm}$ when each $\Omega_s$ is convex on
$\Delta_{\mathcal{A}}$. -/
theorem convexOn_statePolicyReg_nonnegOrthant [Fintype S] [Fintype A]
    {Ω : S → EuclideanSpace ℝ A → ℝ} (hΩ : ∀ s, ConvexOn ℝ (probSimplex A) (Ω s)) :
    ConvexOn ℝ (nonnegOrthant (S × A)) (statePolicyReg Ω) := by
  refine ⟨convex_nonnegOrthant, fun μ hμ ν hν α β hα hβ hαβ ↦ ?_⟩
  simp only [statePolicyReg_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ statePolicyReg_term_convex_le (hΩ s) hμ hν hα hβ hαβ s

/-- If $\Omega$ is convex on $\Delta_{\mathcal{A}}$, then $f(\boldsymbol{\mu}) =
\sum_{s : \nu(s) > 0} \nu(s)\,\Omega(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot \mid s))$
is convex on $\mathbb{R}_+^{nm}$. -/
theorem convexOn_policyReg_nonnegOrthant [Fintype S] [Fintype A] {Ω : EuclideanSpace ℝ A → ℝ}
    (hΩ : ConvexOn ℝ (probSimplex A) Ω) :
    ConvexOn ℝ (nonnegOrthant (S × A)) (policyReg Ω) :=
  convexOn_statePolicyReg_nonnegOrthant (fun _ ↦ hΩ)

/-- Convexity of `policyReg Ω` on the Bellman occupancy polytope $\mathcal{M}$ when $\Omega$ is
convex on $\Delta_{\mathcal{A}}$. -/
theorem convexOn_policyReg_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) {Ω : EuclideanSpace ℝ A → ℝ} (hΩ : ConvexOn ℝ (probSimplex A) Ω) :
    ConvexOn ℝ (bellmanFlowSet P ν₀ γ) (policyReg Ω) :=
  (convexOn_policyReg_nonnegOrthant hΩ).subset (fun _ hμ ↦ hμ.1)
    (convex_bellmanFlowSet P ν₀ γ)

/-- Convexity of `policyReg Ω` on the constrained occupancy polytope $\mathcal{F}$ when $\Omega$
is convex on $\Delta_{\mathcal{A}}$. -/
theorem convexOn_policyReg_feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {Ω : EuclideanSpace ℝ A → ℝ}
    (hΩ : ConvexOn ℝ (probSimplex A) Ω) :
    ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) (policyReg Ω) :=
  (convexOn_policyReg_bellmanFlowSet P ν₀ γ hΩ).subset
    (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b) (convex_feasibleSet P ν₀ γ Ψ b)

/-- Strict convexity of `statePolicyReg Ω` on $\mathcal{M}$ when each $\Omega_s$ is strictly
convex on $\Delta_{\mathcal{A}}$. -/
theorem strictConvexOn_statePolicyReg_bellmanFlowSet [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Ω : S → EuclideanSpace ℝ A → ℝ} (hΩ : ∀ s, StrictConvexOn ℝ (probSimplex A) (Ω s)) :
    StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) (statePolicyReg Ω) := by
  refine ⟨convex_bellmanFlowSet P ν₀ γ, fun μ hμ ν hν hne α β hα hβ hαβ ↦ ?_⟩
  have hex : ∃ s₀ : S, 0 < stateSum μ s₀ ∧ 0 < stateSum ν s₀ ∧
      condActionDist μ s₀ ≠ condActionDist ν s₀ := by
    by_contra hall
    push Not at hall
    let πStar : S → PMF A := fun s ↦
      if 0 < stateSum μ s then extractedPolicy μ s
      else if 0 < stateSum ν s then extractedPolicy ν s
      else PMF.ofFintype (fun _ : A ↦ (Fintype.card A : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _))
    have hmul_μ : ∀ s a, stateSum μ s * (πStar s a).toReal = μ (s, a) := fun s a ↦ by
      dsimp only [πStar]
      by_cases hs : 0 < stateSum μ s
      · rw [ite_eq_left hs, toReal_extractedPolicy_of_nonneg hμ.1 s a, ite_eq_left hs]
        exact mul_div_cancel₀ _ hs.ne'
      · have hs0 : stateSum μ s = 0 :=
          le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a' _ ↦ hμ.1 (s, a'))
        have hsa0 : μ (s, a) = 0 := le_antisymm
          ((Finset.single_le_sum (fun a' _ ↦ hμ.1 (s, a')) (Finset.mem_univ a)).trans hs0.le)
          (hμ.1 (s, a))
        rw [hs0, zero_mul, hsa0]
    have hmul_ν : ∀ s a, stateSum ν s * (πStar s a).toReal = ν (s, a) := fun s a ↦ by
      dsimp only [πStar]
      by_cases hsν : 0 < stateSum ν s
      · by_cases hsμ : 0 < stateSum μ s
        · rw [ite_eq_left hsμ, toReal_extractedPolicy_eq_condActionDist hμ.1 hsμ a,
            hall s hsμ hsν, ← toReal_extractedPolicy_eq_condActionDist hν.1 hsν a,
            toReal_extractedPolicy_of_nonneg hν.1 s a, ite_eq_left hsν]
          exact mul_div_cancel₀ _ hsν.ne'
        · rw [ite_eq_right hsμ, ite_eq_left hsν, toReal_extractedPolicy_of_nonneg hν.1 s a,
            ite_eq_left hsν]
          exact mul_div_cancel₀ _ hsν.ne'
      · have hs0 : stateSum ν s = 0 :=
          le_antisymm (not_lt.1 hsν) (Finset.sum_nonneg fun a' _ ↦ hν.1 (s, a'))
        have hsa0 : ν (s, a) = 0 := le_antisymm
          ((Finset.single_le_sum (fun a' _ ↦ hν.1 (s, a')) (Finset.mem_univ a)).trans hs0.le)
          (hν.1 (s, a))
        rw [hs0, zero_mul, hsa0]
    have hfix_μ : occupancyAdjointOp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) πStar
        (stateSum μ) = stateSum μ := by
      ext s'
      rw [occupancyAdjointOp_apply]
      simp_rw [hmul_μ]
      have hf := hμ.2 s'
      rw [inner_flowCol_eq, ← stateSum_apply] at hf
      linarith
    have hfix_ν : occupancyAdjointOp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) πStar
        (stateSum ν) = stateSum ν := by
      ext s'
      rw [occupancyAdjointOp_apply]
      simp_rw [hmul_ν]
      have hf := hν.2 s'
      rw [inner_flowCol_eq, ← stateSum_apply] at hf
      linarith
    have hsum_eq : stateSum μ = stateSum ν :=
      (stateOccupancy_unique P hγ₀ hγ₁ _ πStar hfix_μ).trans
        (stateOccupancy_unique P hγ₀ hγ₁ _ πStar hfix_ν).symm
    apply hne
    ext ⟨s, a⟩
    rw [← hmul_μ s a, ← hmul_ν s a, hsum_eq]
  obtain ⟨s₀, hsμ₀, hsν₀, hcond_ne⟩ := hex
  simp only [statePolicyReg_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum
    (fun s _ ↦ statePolicyReg_term_convex_le (hΩ s).convexOn hμ.1 hν.1 hα.le hβ.le hαβ s)
    ⟨s₀, Finset.mem_univ s₀, ?_⟩
  have hs : 0 < stateSum (α • μ + β • ν) s₀ := by
    rw [stateSum_comb]
    exact add_pos (mul_pos hα hsμ₀) (mul_pos hβ hsν₀)
  rw [ite_eq_left hs, ite_eq_left hsμ₀, ite_eq_left hsν₀]
  set Scomb := stateSum (α • μ + β • ν) s₀
  have hScomb_def : stateSum (α • μ + β • ν) s₀ = Scomb := rfl
  have hScomb : Scomb = α * stateSum μ s₀ + β * stateSum ν s₀ := stateSum_comb μ ν α β s₀
  have hconv_pt : condActionDist (α • μ + β • ν) s₀ =
      (α * stateSum μ s₀ / Scomb) • condActionDist μ s₀ +
        (β * stateSum ν s₀ / Scomb) • condActionDist ν s₀ := by
    rw [condActionDist_def, stateSlice_comb_eq hsμ₀ hsν₀ α β, smul_add, smul_smul, smul_smul,
      hScomb_def]
    simp only [div_eq_inv_mul]
  rw [hconv_pt]
  have hlt := (hΩ s₀).2 (condActionDist_mem_probSimplex hμ.1 hsμ₀)
    (condActionDist_mem_probSimplex hν.1 hsν₀) hcond_ne
    (div_pos (mul_pos hα hsμ₀) hs) (div_pos (mul_pos hβ hsν₀) hs)
    (by rw [← add_div, ← hScomb, div_self hs.ne'])
  have hmul := mul_lt_mul_of_pos_left hlt hs
  have hid : Scomb *
      ((α * stateSum μ s₀ / Scomb) * Ω s₀ (condActionDist μ s₀) +
        (β * stateSum ν s₀ / Scomb) * Ω s₀ (condActionDist ν s₀)) =
      α * (stateSum μ s₀ * Ω s₀ (condActionDist μ s₀)) +
        β * (stateSum ν s₀ * Ω s₀ (condActionDist ν s₀)) := by
    field_simp [hs.ne']
  exact hmul.trans_eq hid

/-- If $\Omega$ is strictly convex on $\Delta_{\mathcal{A}}$, then $f(\boldsymbol{\mu}) = \sum_{s :
\nu(s) > 0} \nu(s)\,\Omega(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot \mid s))$ is strictly convex
on the Bellman occupancy polytope $\mathcal{M}$. -/
theorem strictConvexOn_policyReg_bellmanFlowSet [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Ω : EuclideanSpace ℝ A → ℝ} (hΩ : StrictConvexOn ℝ (probSimplex A) Ω) :
    StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) (policyReg Ω) :=
  strictConvexOn_statePolicyReg_bellmanFlowSet P ν₀ hγ₀ hγ₁ (fun _ ↦ hΩ)

/-- Strict convexity of `policyReg Ω` on $\mathcal{F}$ when $\Omega$ is strictly convex on
$\Delta_{\mathcal{A}}$. -/
theorem strictConvexOn_policyReg_feasibleSet [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {Ω : EuclideanSpace ℝ A → ℝ}
    (hΩ : StrictConvexOn ℝ (probSimplex A) Ω) :
    StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) (policyReg Ω) :=
  (strictConvexOn_policyReg_bellmanFlowSet P ν₀ hγ₀ hγ₁ hΩ).subset
    (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b) (convex_feasibleSet P ν₀ γ Ψ b)

/-- Counterexample showing `policyReg Ω` fails strict convexity on $\mathbb{R}_+^{nm}$: for any
$\Omega : \mathbb{R}^{\mathcal{A}} \to \mathbb{R}$, `policyReg Ω` is never strictly convex on
$\mathbb{R}_+^{\mathcal{S} \times \mathcal{A}}$ whenever `S` and `A` are nonempty. -/
theorem not_strictConvexOn_policyReg_nonnegOrthant [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (Ω : EuclideanSpace ℝ A → ℝ) :
    ¬ StrictConvexOn ℝ (nonnegOrthant (S × A)) (policyReg Ω) := by
  classical
  intro hsc
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let μ : EuclideanSpace ℝ (S × A) := basisVec (s₀, a₀)
  let ν : EuclideanSpace ℝ (S × A) := (2 : ℝ) • μ
  have hμ : μ ∈ nonnegOrthant (S × A) := fun sa ↦ by
    by_cases h : sa = (s₀, a₀) <;> simp [μ, h]
  have hν : ν ∈ nonnegOrthant (S × A) := fun sa ↦
    mul_nonneg zero_le_two (hμ sa)
  have hne : μ ≠ ν := by
    intro heq
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (S × A) ↦ x (s₀, a₀)) heq
    simp [μ, ν] at h1
  have hlt := hsc.2 hμ hν hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hcomb : ((1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • ν) = (3 / 2 : ℝ) • μ := by
    ext sa; simp [ν]; ring
  rw [hcomb, policyReg_smul_pos Ω (by norm_num : (0 : ℝ) < 3 / 2),
    policyReg_smul_pos Ω (by norm_num : (0 : ℝ) < 2)] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- Counterexample showing `policyReg Ω` also fails strict convexity on $\Delta_{\mathcal{S} \times
\mathcal{A}}$ whenever $|\mathcal{S}| \ge 2$ and $\mathcal{A}$ is nonempty: varying state marginals
while keeping conditional action distributions identical renders `policyReg Ω` affine along the line
segment. -/
theorem not_strictConvexOn_policyReg_probSimplex [Fintype S] [Fintype A]
    (hS : 2 ≤ Fintype.card S) [Nonempty A] (Ω : EuclideanSpace ℝ A → ℝ) :
    ¬ StrictConvexOn ℝ (probSimplex (S × A)) (policyReg Ω) := by
  classical
  intro hsc
  obtain ⟨s₁, s₂, hneS⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le one_lt_two hS)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let μ : EuclideanSpace ℝ (S × A) :=
    (1 / 3 : ℝ) • basisVec (s₁, a₀) + (2 / 3 : ℝ) • basisVec (s₂, a₀)
  let ν : EuclideanSpace ℝ (S × A) :=
    (2 / 3 : ℝ) • basisVec (s₁, a₀) + (1 / 3 : ℝ) • basisVec (s₂, a₀)
  have hμ : μ ∈ probSimplex (S × A) := by
    refine ⟨fun sa ↦ ?_, ?_⟩
    · simp only [μ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
      split_ifs <;> norm_num
    · simp only [μ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
  have hν : ν ∈ probSimplex (S × A) := by
    refine ⟨fun sa ↦ ?_, ?_⟩
    · simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
      split_ifs <;> norm_num
    · simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
  have hne : μ ≠ ν := by
    intro heq
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (S × A) ↦ x (s₁, a₀)) heq
    simp [μ, ν, hneS] at h1
    norm_num at h1
  let mid : EuclideanSpace ℝ (S × A) := (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • ν
  have hmid_eq : mid = (1 / 2 : ℝ) • basisVec (s₁, a₀) + (1 / 2 : ℝ) • basisVec (s₂, a₀) := by
    ext sa
    simp only [mid, μ, ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have heval_pt : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      policyReg Ω (c₁ • basisVec (s₁, a₀) + c₂ • basisVec (s₂, a₀)) =
        (c₁ + c₂) * Ω (basisVec a₀) := fun c₁ c₂ hc₁ hc₂ ↦ by
    let x : EuclideanSpace ℝ (S × A) := c₁ • basisVec (s₁, a₀) + c₂ • basisVec (s₂, a₀)
    have hsum : ∀ s : S, stateSum x s =
        if s = s₁ then c₁ else if s = s₂ then c₂ else 0 := fun s ↦ by
      simp only [x, stateSum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
        Prod.mk.injEq, Finset.sum_add_distrib, ← Finset.mul_sum]
      by_cases hs1 : s = s₁
      · subst hs1
        simp [hneS, Finset.sum_ite_eq']
      · by_cases hs2 : s = s₂
        · subst hs2
          simp [hs1, Finset.sum_ite_eq']
        · simp [hs1, hs2]
    have hcond : ∀ s : S, s = s₁ ∨ s = s₂ → condActionDist x s = basisVec a₀ := fun s hs ↦ by
      ext a
      rw [condActionDist_apply, hsum s]
      rcases hs with rfl | rfl
      · by_cases ha : a = a₀ <;> simp [x, hneS, basisVec_apply, ha, div_self hc₁.ne']
      · by_cases ha : a = a₀ <;> simp [x, hneS.symm, basisVec_apply, ha, div_self hc₂.ne']
    have hterm : ∀ s : S, (if 0 < stateSum x s then stateSum x s * Ω (condActionDist x s) else 0) =
        (if s = s₁ then c₁ * Ω (basisVec a₀) else 0) +
          (if s = s₂ then c₂ * Ω (basisVec a₀) else 0) :=
      fun s ↦ by
        rw [hsum s]
        by_cases hs1 : s = s₁
        · rw [hs1, hcond s₁ (.inl rfl)]
          simp [hneS, hc₁]
        · by_cases hs2 : s = s₂
          · have h21 : s₂ ≠ s₁ := fun h ↦ hs1 (hs2.trans h)
            rw [hs2, hcond s₂ (.inr rfl)]
            simp [h21, hc₂]
          · simp [hs1, hs2]
    rw [policyReg_def]
    calc
      ∑ s : S, (if 0 < stateSum x s then stateSum x s * Ω (condActionDist x s) else 0)
        = ∑ s : S, ((if s = s₁ then c₁ * Ω (basisVec a₀) else 0) +
            (if s = s₂ then c₂ * Ω (basisVec a₀) else 0)) :=
          Finset.sum_congr rfl fun s _ ↦ hterm s
      _ = c₁ * Ω (basisVec a₀) + c₂ * Ω (basisVec a₀) := by
          simp [Finset.sum_add_distrib]
      _ = (c₁ + c₂) * Ω (basisVec a₀) := by ring
  have hlt := hsc.2 hμ hν hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  change policyReg Ω mid < (1 / 2 : ℝ) * policyReg Ω μ + (1 / 2 : ℝ) * policyReg Ω ν at hlt
  rw [hmid_eq, heval_pt (1 / 2) (1 / 2) (by norm_num) (by norm_num),
    heval_pt (1 / 3) (2 / 3) (by norm_num) (by norm_num),
    heval_pt (2 / 3) (1 / 3) (by norm_num) (by norm_num)] at hlt
  linarith

/-- Policy-space CMDP feasibility predicate. -/
def policyCMDPFeasible [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (π : S → PMF A) : Prop :=
  ∀ k : K, (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * Ψ k (ω t)) ∂(trajMeasure P ν₀ π) ≤ b k

/-- Definitional unfolding of `policyCMDPFeasible`. -/
lemma policyCMDPFeasible_def [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (π : S → PMF A) :
    policyCMDPFeasible P ν₀ γ Ψ b π =
      (∀ k : K, (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * Ψ k (ω t)) ∂(trajMeasure P ν₀ π) ≤ b k) :=
  rfl

/-- Policy-space CMDP objective. -/
def policyCMDPObj [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (r : EuclideanSpace ℝ (S × A)) (Ω : EuclideanSpace ℝ A → ℝ) (π : S → PMF A) : ℝ :=
  (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * (r (ω t) - Ω (toEuclid fun a ↦ (π (ω t).1 a).toReal)))
    ∂(trajMeasure P ν₀ π)

/-- Definitional unfolding of `policyCMDPObj`. -/
lemma policyCMDPObj_def [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (r : EuclideanSpace ℝ (S × A)) (Ω : EuclideanSpace ℝ A → ℝ) (π : S → PMF A) :
    policyCMDPObj P ν₀ γ r Ω π =
      (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * (r (ω t) - Ω (toEuclid fun a ↦ (π (ω t).1 a).toReal)))
        ∂(trajMeasure P ν₀ π) := rfl

/-- Equivalence between policy-space feasibility and occupancy-measure feasibility
$\boldsymbol{\mu}^{\boldsymbol{\pi}} \in \mathcal{F}$. -/
theorem policyCMDPFeasible_iff [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (π : S → PMF A) :
    policyCMDPFeasible P ν₀ γ Ψ b π ↔
      occupancyMeasure P ν₀ hγ₀ hγ₁ π ∈ feasibleSet P ν₀ γ Ψ b := by
  simp only [policyCMDPFeasible, mem_feasibleSet_iff,
    occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ π, true_and,
    integral_tsum_discounted_eq_inner_occupancy P ν₀ hγ₀ hγ₁ π]

/-- Equivalence between the infinite-horizon policy CMDP objective and the convex occupancy CMDP
objective. -/
theorem policyCMDPObj_eq_cmdpObj [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : EuclideanSpace ℝ (S × A)) (Ω : EuclideanSpace ℝ A → ℝ) (π : S → PMF A) :
    policyCMDPObj P ν₀ γ r Ω π =
      cmdpObj (policyReg Ω) (occupancyMeasure P ν₀ hγ₀ hγ₁ π) r := by
  let h₂ : EuclideanSpace ℝ (S × A) := toEuclid fun sa ↦ Ω (toEuclid fun a ↦ (π sa.1 a).toReal)
  have hint1 := integrable_tsum_discounted P ν₀ hγ₀ hγ₁ π r
  have hint2 := integrable_tsum_discounted P ν₀ hγ₀ hγ₁ π h₂
  have htsum_sub : ∀ ω : ℕ → S × A,
      (∑' t : ℕ, γ ^ t * (r (ω t) - Ω (toEuclid fun a ↦ (π (ω t).1 a).toReal))) =
        (∑' t : ℕ, γ ^ t * r (ω t)) - (∑' t : ℕ, γ ^ t * h₂ (ω t)) := fun ω ↦ by
    have hs1 := summable_geom_mul_euclid hγ₀ hγ₁ r ω
    have hs2 := summable_geom_mul_euclid hγ₀ hγ₁ h₂ ω
    simp_rw [mul_sub]
    exact hs1.tsum_sub hs2
  have h2int :
      (1 - γ) * ∫ ω : ℕ → S × A, (∑' t : ℕ, γ ^ t * h₂ (ω t)) ∂(trajMeasure P ν₀ π) =
        policyReg Ω (occupancyMeasure P ν₀ hγ₀ hγ₁ π) :=
    integral_tsum_discounted_policyReg_eq Ω P ν₀ hγ₀ hγ₁ π
  rw [policyCMDPObj]
  simp_rw [htsum_sub]
  rw [integral_sub hint1 hint2, mul_sub,
    integral_tsum_discounted_eq_inner_occupancy P ν₀ hγ₀ hγ₁ π r, h2int, cmdpObj_apply]

/-- Equivalence between policy-space CMDP optimality and occupancy-measure optimality
$\boldsymbol{\mu}^{\boldsymbol{\pi}} \in \mathsf{RL}_{\mathcal{F}}(\mathbf{r})$. -/
theorem policyCMDP_equiv_occupancyCMDP [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (r : EuclideanSpace ℝ (S × A))
    (Ω : EuclideanSpace ℝ A → ℝ) (π : S → PMF A) :
    (policyCMDPFeasible P ν₀ γ Ψ b π ∧
        ∀ π' : S → PMF A, policyCMDPFeasible P ν₀ γ Ψ b π' →
          policyCMDPObj P ν₀ γ r Ω π' ≤ policyCMDPObj P ν₀ γ r Ω π) ↔
      occupancyMeasure P ν₀ hγ₀ hγ₁ π ∈ rlSet P ν₀ γ Ψ b (policyReg Ω) r := by
  rw [mem_rlSet_iff, policyCMDPFeasible_iff P ν₀ hγ₀ hγ₁ Ψ b π]
  refine and_congr_right fun _ ↦ ⟨fun h ν hν ↦ ?_, fun h π' hπ' ↦ ?_⟩
  · have hpi := (policyCMDPFeasible_iff P ν₀ hγ₀ hγ₁ Ψ b (extractedPolicy ν)).2
      (by rwa [occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hν.1])
    have hobj := h (extractedPolicy ν) hpi
    rwa [policyCMDPObj_eq_cmdpObj P ν₀ hγ₀ hγ₁ r Ω (extractedPolicy ν),
      policyCMDPObj_eq_cmdpObj P ν₀ hγ₀ hγ₁ r Ω π,
      occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hν.1] at hobj
  · rw [policyCMDPObj_eq_cmdpObj P ν₀ hγ₀ hγ₁ r Ω π',
      policyCMDPObj_eq_cmdpObj P ν₀ hγ₀ hγ₁ r Ω π]
    exact h _ ((policyCMDPFeasible_iff P ν₀ hγ₀ hγ₁ Ψ b π').1 hπ')

end PolicyRegularizationAndEquivalence

end Papers.arxiv_2306_00629
end
