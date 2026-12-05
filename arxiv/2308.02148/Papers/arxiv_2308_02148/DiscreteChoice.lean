module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_2308_02148.Optimality

import Mathlib.Data.Fintype.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Non-Expected Utility Discrete Choice Dynamic Programming

This module formalizes the non-expected utility discrete choice application, certainty equivalent
operators, constant subadditivity, supremum-norm contractivity and order stability of non-expected
utility policy operators, finite-step Howard policy iteration convergence, and the risk-sensitive
Markov-kernel certainty equivalent illustration from John Stachurski and Thomas J. Sargent,
*Dynamic Programs on Partially Ordered Sets* (`arXiv:2308.02148`,
`adps_3.tex`, Subsections 3.6 and 7.1), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_02148.IsCertaintyEquivalent`,
  `Papers.arxiv_2308_02148.IsConstantSubadditive`: certainty equivalents and constant
  subadditivity between real-valued function spaces.
- `Papers.arxiv_2308_02148.nonEUPostActionOp`, `Papers.arxiv_2308_02148.nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.integrable_nonEUPostActionOp_integrand`,
  `Papers.arxiv_2308_02148.isGreedy_nonEUPolicyOp_of_forall_integral_le`,
  `Papers.arxiv_2308_02148.isRegular_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.bellmanOp_nonEUPolicyOp_apply`,
  `Papers.arxiv_2308_02148.satisfiesBellman_nonEUPolicyOp_iff`: post-action operator $H_\sigma$,
  policy operator $T_\sigma = \mathcal{E} H_\sigma$, greediness, regularity, and Bellman equation.
- `Papers.arxiv_2308_02148.contractingWith_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.isADPOrderStable_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.isWellPosed_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.isFiniteADP_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.fundamentalOptimality_and_hpi_nonEUPolicyOp`,
  `Papers.arxiv_2308_02148.fundamentalOptimality_and_hpi_of_isCertaintyEquivalent`: contractivity,
  order stability, well-posedness, finiteness, fundamental optimality, and finite-step HPI.
- `Papers.arxiv_2308_02148.riskSensitiveKernelCE`,
  `Papers.arxiv_2308_02148.isCertaintyEquivalent_riskSensitiveKernelCE`,
  `Papers.arxiv_2308_02148.riskSensitiveKernelCE_add_const`,
  `Papers.arxiv_2308_02148.isConstantSubadditive_riskSensitiveKernelCE`,
  `Papers.arxiv_2308_02148.riskSensitivePolicyOp`,
  `Papers.arxiv_2308_02148.existsUnique_riskSensitive_bellman_eq`,
  `Papers.arxiv_2308_02148.isOptimalPolicy_riskSensitivePolicyOp_of_forall_le`,
  `Papers.arxiv_2308_02148.isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le`,
  `Papers.arxiv_2308_02148.isOptimalPolicy_riskSensitivePolicyOp_iff_forall_le`,
  `Papers.arxiv_2308_02148.exists_isOptimalPolicy_riskSensitivePolicyOp_not_forall_le`,
  `Papers.arxiv_2308_02148.boolRiskSensitive_witness`: risk-sensitive Markov-kernel certainty
  equivalent ($\theta \neq 0$), functional-equation uniqueness, optimality, and witnesses.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Subsection 3.6 (`\label{ss:struct}`, Eq. `\label{eq:stbe}`, Eq. `\label{eq:ruts}`) and Subsection
  7.1 (`\label{ss:noneu}`, lines 1344–1389): `IsCertaintyEquivalent`, `IsConstantSubadditive`,
  `nonEUPostActionOp`, `integrable_nonEUPostActionOp_integrand`, `nonEUPolicyOp`,
  `isGreedy_nonEUPolicyOp_of_forall_integral_le`, `isRegular_nonEUPolicyOp`,
  `bellmanOp_nonEUPolicyOp_apply`, `satisfiesBellman_nonEUPolicyOp_iff`.
- Proposition 7.1 (`\label{p:stor}`, lines 1391–1414): `dist_nonEUPolicyOp_le`,
  `lipschitzWith_nonEUPolicyOp`, `contractingWith_nonEUPolicyOp`,
  `isADPOrderStable_nonEUPolicyOp`, `isWellPosed_nonEUPolicyOp`, `isFiniteADP_nonEUPolicyOp`,
  `fundamentalOptimalityHolds_nonEUPolicyOp`, `hpiConvergesFinitely_nonEUPolicyOp`,
  `fundamentalOptimality_and_hpi_nonEUPolicyOp`,
  `fundamentalOptimality_and_hpi_of_isCertaintyEquivalent`.
- Risk-sensitive illustration (lines 1416–1460): `riskSensitiveKernelCE`, `integral_exp_mul_pos`,
  `isCertaintyEquivalent_riskSensitiveKernelCE`, `riskSensitiveKernelCE_add_const`,
  `isConstantSubadditive_riskSensitiveKernelCE`, `riskSensitivePolicyOp`,
  `satisfiesBellman_riskSensitivePolicyOp_iff`, `existsUnique_riskSensitive_bellman_eq`,
  `hpiConvergesFinitely_riskSensitivePolicyOp`,
  `isOptimalPolicy_riskSensitivePolicyOp_iff_isGreedy`,
  `isOptimalPolicy_riskSensitivePolicyOp_of_forall_le`,
  `isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le`,
  `isOptimalPolicy_riskSensitivePolicyOp_iff_forall_le`,
  `exists_isOptimalPolicy_riskSensitivePolicyOp_not_forall_le`, `boolRiskSensitive_witness`.

## Formalization Notes

In Subsection 7.1 (`adps_3.tex`, lines 1432–1440), the risk-sensitive Markov-kernel illustration
states unconditionally for any Markov kernel $P$ from $\mathsf{G}$ to $\mathsf{X}$ and
$\theta \ne 0$ that $\sigma \in \Sigma$ is optimal if and only if
$\sigma(x') \in \arg\max_{a' \in \mathsf{A}} [r(x', a') + \beta g^*(x', a')]$ for every
$x' \in \mathsf{X}$. Because post-action policy operators evaluate $\sigma(x')$ only under
$P(x, a, \mathrm{d}x')$, the `only if` direction holds on states with positive incoming transition
probability (`∃ p, P p {x'} ≠ 0`), giving the exact unconditional equivalence
`isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le` (and specializing to all $x'$ under
`hreach` in `isOptimalPolicy_riskSensitivePolicyOp_iff_forall_le`), whereas an unreachable state
refutes the unrestricted `only if` claim
(`exists_isOptimalPolicy_riskSensitivePolicyOp_not_forall_le`, documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2308_02148

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Certainty Equivalent Operators and Constant Subadditivity -/

section CertaintyEquivalent
variable {X G : Type*}

/-- An operator `ℰ : (X → ℝ) → (G → ℝ)` is a *certainty equivalent* if it is monotone with respect
to the pointwise order and preserves every constant function `fun _ ↦ c`. -/
def IsCertaintyEquivalent (ℰ : (X → ℝ) → (G → ℝ)) : Prop :=
  Monotone ℰ ∧ ∀ c : ℝ, ℰ (fun _ ↦ c) = fun _ ↦ c
theorem isCertaintyEquivalent_def (ℰ : (X → ℝ) → (G → ℝ)) :
    IsCertaintyEquivalent ℰ = (Monotone ℰ ∧ ∀ c : ℝ, ℰ (fun _ ↦ c) = fun _ ↦ c) := by rfl
@[simp, grind =] theorem isCertaintyEquivalent_iff {ℰ : (X → ℝ) → (G → ℝ)} :
    IsCertaintyEquivalent ℰ ↔ Monotone ℰ ∧ ∀ c : ℝ, ℰ (fun _ ↦ c) = fun _ ↦ c := by rfl

/-- Every certainty equivalent operator is monotone with respect to the pointwise partial order. -/
theorem IsCertaintyEquivalent.monotone {ℰ : (X → ℝ) → (G → ℝ)} (h : IsCertaintyEquivalent ℰ) :
    Monotone ℰ := (isCertaintyEquivalent_iff.mp h).1
/-- Every certainty equivalent operator maps the constant function `c` to `fun _ ↦ c`. -/
theorem IsCertaintyEquivalent.apply_const {ℰ : (X → ℝ) → (G → ℝ)} (h : IsCertaintyEquivalent ℰ)
    (c : ℝ) : ℰ (fun _ ↦ c) = fun _ ↦ c := (isCertaintyEquivalent_iff.mp h).2 c
/-- Pointwise evaluation of a certainty equivalent operator on a constant function `c`. -/
theorem IsCertaintyEquivalent.apply_const_apply {ℰ : (X → ℝ) → (G → ℝ)}
    (h : IsCertaintyEquivalent ℰ) (c : ℝ) (p : G) : ℰ (fun _ ↦ c) p = c :=
  congrFun (h.apply_const c) p

/-- An operator `ℰ : (X → ℝ) → (G → ℝ)` is *constant subadditive* if `ℰ (f + c) ≤ ℰ f + c` holds
pointwise for every `f : X → ℝ` and every nonnegative constant `0 ≤ c`. -/
def IsConstantSubadditive (ℰ : (X → ℝ) → (G → ℝ)) : Prop :=
  ∀ (f : X → ℝ) {c : ℝ}, 0 ≤ c → ℰ (fun x ↦ f x + c) ≤ fun p ↦ ℰ f p + c
theorem isConstantSubadditive_def (ℰ : (X → ℝ) → (G → ℝ)) :
    IsConstantSubadditive ℰ =
      (∀ (f : X → ℝ) {c : ℝ}, 0 ≤ c → ℰ (fun x ↦ f x + c) ≤ fun p ↦ ℰ f p + c) := by rfl
@[simp, grind =] theorem isConstantSubadditive_iff {ℰ : (X → ℝ) → (G → ℝ)} :
    IsConstantSubadditive ℰ ↔
      ∀ (f : X → ℝ) {c : ℝ}, 0 ≤ c → ℰ (fun x ↦ f x + c) ≤ fun p ↦ ℰ f p + c := by rfl
/-- Pointwise form of constant subadditivity at `p : G` for `0 ≤ c`. -/
theorem IsConstantSubadditive.apply_add_const_le {ℰ : (X → ℝ) → (G → ℝ)}
    (h : IsConstantSubadditive ℰ) (f : X → ℝ) {c : ℝ} (hc : 0 ≤ c) (p : G) :
    ℰ (fun x ↦ f x + c) p ≤ ℰ f p + c := isConstantSubadditive_iff.mp h f hc p
end CertaintyEquivalent

/-! ### 2. Non-Expected Utility Post-Action and Policy Operators -/

section PostAction
variable {X A E : Type*} [MeasurableSpace E]

/-- The post-action expected value operator $H_\sigma$ mapping `g` and next state `x'` to
$\int (r(x', s(x'), e') + \beta g(x', s(x')))\,\nu(\mathrm{d}e')$. -/
noncomputable def nonEUPostActionOp (ν : Measure E) (r : X → A → E → ℝ) (β : ℝ)
    (s : X → A) (g : X × A → ℝ) (x' : X) : ℝ := ∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν
theorem nonEUPostActionOp_def (ν : Measure E) (r : X → A → E → ℝ) (β : ℝ)
    (s : X → A) (g : X × A → ℝ) :
    nonEUPostActionOp ν r β s g = fun x' ↦ ∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν := by rfl
@[simp, grind =] theorem nonEUPostActionOp_apply (ν : Measure E) (r : X → A → E → ℝ) (β : ℝ)
    (s : X → A) (g : X × A → ℝ) (x' : X) :
    nonEUPostActionOp ν r β s g x' = ∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν := by rfl

private lemma integrable_reward_of_bounded (ν : Measure E) [IsFiniteMeasure ν]
    {r : X → A → E → ℝ} {M : ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ M) (x' : X) (a' : A) : Integrable (r x' a') ν :=
  Integrable.of_bound (hr_meas x' a').aestronglyMeasurable M
    (Filter.Eventually.of_forall fun e' ↦ (Real.norm_eq_abs _).trans_le (hr_bdd x' a' e'))

/-- Under measurability and uniform boundedness of `r`, the integrand of `nonEUPostActionOp` is
integrable with respect to any finite measure `ν`. -/
theorem integrable_nonEUPostActionOp_integrand (ν : Measure E) [IsFiniteMeasure ν]
    {r : X → A → E → ℝ} {M : ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ M) (β : ℝ) (s : X → A) (g : X × A → ℝ) (x' : X) :
    Integrable (fun e' ↦ r x' (s x') e' + β * g (x', s x')) ν :=
  (integrable_reward_of_bounded ν hr_meas hr_bdd x' (s x')).add (integrable_const _)

/-- Closed-form decomposition `(∫ e', r x' (s x') e' ∂ν) + β * g (x', s x')` of
`nonEUPostActionOp` when `ν` is a probability measure. -/
theorem nonEUPostActionOp_eq_add (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} {M : ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ M) (β : ℝ) (s : X → A) (g : X × A → ℝ) (x' : X) :
    nonEUPostActionOp ν r β s g x' = (∫ e', r x' (s x') e' ∂ν) + β * g (x', s x') := by
  rw [nonEUPostActionOp_apply, integral_add
    (integrable_reward_of_bounded ν hr_meas hr_bdd x' (s x')) (integrable_const _), integral_const]
  simp

/-- Shifting `g` by a constant `c` shifts `nonEUPostActionOp ν r β s g` by `β * c`. -/
theorem nonEUPostActionOp_add_const (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} {M : ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ M) (β : ℝ) (s : X → A) (g : X × A → ℝ) (c : ℝ) :
    nonEUPostActionOp ν r β s (fun p ↦ g p + c) =
      fun x' ↦ nonEUPostActionOp ν r β s g x' + β * c :=
  funext fun _ ↦ by
    rw [nonEUPostActionOp_eq_add ν hr_meas hr_bdd, nonEUPostActionOp_eq_add ν hr_meas hr_bdd]; ring

/-- When `ν` is a probability measure and `0 ≤ β`, `nonEUPostActionOp ν r β s` is monotone in
`g`. -/
theorem monotone_nonEUPostActionOp (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} {M β : ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ M) (hβ0 : 0 ≤ β) (s : X → A) :
    Monotone (nonEUPostActionOp ν r β s) := fun _ _ hfg x' ↦ by
  rw [nonEUPostActionOp_eq_add ν hr_meas hr_bdd, nonEUPostActionOp_eq_add ν hr_meas hr_bdd]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hfg (x', s x')) hβ0) _
end PostAction

section PolicyOp
variable {X A E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
  {r : X → A → E → ℝ} {M β : ℝ} {ℰ : (X → ℝ) → (X × A → ℝ)}
  (hr_meas : ∀ x a, Measurable (r x a)) (hr_bdd : ∀ x a e, |r x a e| ≤ M)
  (hβ0 : 0 ≤ β) (hℰ_mono : Monotone ℰ)

/-- The order-preserving non-expected utility policy operator $T_\sigma = \mathcal{E} \circ
H_\sigma$ on `X × A → ℝ` associated with policy `s : X → A`. -/
noncomputable def nonEUPolicyOp (s : X → A) : (X × A → ℝ) →o (X × A → ℝ) where
  toFun g := ℰ (nonEUPostActionOp ν r β s g)
  monotone' _ _ hfg := hℰ_mono (monotone_nonEUPostActionOp ν hr_meas hr_bdd hβ0 s hfg)
theorem nonEUPolicyOp_def (s : X → A) :
    (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s : (X × A → ℝ) → (X × A → ℝ)) =
      fun g ↦ ℰ (nonEUPostActionOp ν r β s g) := by rfl
@[simp, grind =] theorem nonEUPolicyOp_apply (s : X → A) (g : X × A → ℝ) :
    nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s g = ℰ (nonEUPostActionOp ν r β s g) := by rfl

/-- If `s x'` maximizes `a' ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν` at every state `x' : X`,
then `s` is `$g$-greedy` for `nonEUPolicyOp`. -/
theorem isGreedy_nonEUPolicyOp_of_forall_integral_le {g : X × A → ℝ} {s : X → A}
    (hmax : ∀ (x' : X) (a' : A), (∫ e', (r x' a' e' + β * g (x', a')) ∂ν) ≤
      ∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν) :
    IsGreedy (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) g s :=
  isGreedy_iff.mpr fun t ↦ by
    rw [nonEUPolicyOp_apply, nonEUPolicyOp_apply]; exact hℰ_mono fun x' ↦ hmax x' (t x')

/-- When `A` is finite and nonempty, `nonEUPolicyOp` is regular. -/
theorem isRegular_nonEUPolicyOp [Finite A] [Nonempty A] :
    IsRegular (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) := by
  refine isRegular_iff.mpr fun g ↦ ?_
  have hex : ∀ x' : X, ∃ a₀ : A, ∀ a' : A,
      (∫ e', (r x' a' e' + β * g (x', a')) ∂ν) ≤ ∫ e', (r x' a₀ e' + β * g (x', a₀)) ∂ν :=
    fun x' ↦ Finite.exists_max fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν
  exact ⟨fun x' ↦ (hex x').choose, isGreedy_nonEUPolicyOp_of_forall_integral_le
    ν hr_meas hr_bdd hβ0 hℰ_mono fun x' a' ↦ (hex x').choose_spec a'⟩

/-- Explicit formula for the Bellman operator of `nonEUPolicyOp` when `A` is finite and nonempty. -/
theorem bellmanOp_nonEUPolicyOp_apply [Finite A] [Nonempty A] (g : X × A → ℝ) :
    bellmanOp (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
        (isRegular_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono).hasBellmanSup g =
      ℰ (fun x' ↦ sSup (Set.range fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν)) := by
  let hReg := isRegular_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono
  have hex : ∀ x' : X, ∃ a₀ : A, ∀ a' : A,
      (∫ e', (r x' a' e' + β * g (x', a')) ∂ν) ≤ ∫ e', (r x' a₀ e' + β * g (x', a₀)) ∂ν :=
    fun x' ↦ Finite.exists_max fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν
  let s : X → A := fun x' ↦ (hex x').choose
  have hs_greedy := isGreedy_nonEUPolicyOp_of_forall_integral_le ν hr_meas hr_bdd hβ0 hℰ_mono
    fun x' a' ↦ (hex x').choose_spec a'
  rw [← (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup g s).mpr hs_greedy,
    nonEUPolicyOp_apply]
  congr 1; funext x'; rw [nonEUPostActionOp_apply]
  have hgreat : IsGreatest (Set.range fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν)
      (∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν) :=
    ⟨⟨s x', rfl⟩, Set.forall_mem_range.mpr fun a' ↦ (hex x').choose_spec a'⟩
  exact hgreat.csSup_eq.symm

/-- Functional-equation characterization of `SatisfiesBellman` for `nonEUPolicyOp` on a finite
nonempty action space `A`. -/
theorem satisfiesBellman_nonEUPolicyOp_iff [Finite A] [Nonempty A] {g : X × A → ℝ} :
    SatisfiesBellman (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) g ↔
      g = ℰ (fun x' ↦ sSup (Set.range fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν)) := by
  rw [satisfiesBellman_iff_bellmanOp_eq
      (isRegular_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono).hasBellmanSup,
    bellmanOp_nonEUPolicyOp_apply, eq_comm]

/-- On finite state and action spaces, `nonEUPolicyOp` is a finite abstract dynamic program. -/
theorem isFiniteADP_nonEUPolicyOp [Finite X] [Finite A] :
    IsFiniteADP (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) :=
  IsFiniteADP.of_finite (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
end PolicyOp

/-! ### 3. Contractivity, Order Stability, Optimality, and Finite-Step HPI -/

section NonEUContracting
variable {X A E : Type*} [MeasurableSpace E] [Fintype X] [Fintype A]
  (ν : Measure E) [IsProbabilityMeasure ν]
  {r : X → A → E → ℝ} {M β : ℝ} {ℰ : (X → ℝ) → (X × A → ℝ)}
  (hr_meas : ∀ x a, Measurable (r x a)) (hr_bdd : ∀ x a e, |r x a e| ≤ M)
  (hβ0 : 0 ≤ β) (hℰ_mono : Monotone ℰ)

/-- Supremum-norm Lipschitz bound `dist (T_s f) (T_s g) ≤ β * dist f g` for `nonEUPolicyOp` under
monotonicity and constant subadditivity of `ℰ`. -/
theorem dist_nonEUPolicyOp_le (hℰ_sub : IsConstantSubadditive ℰ) (s : X → A) (f g : X × A → ℝ) :
    dist (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s f)
      (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s g) ≤ β * dist f g := by
  have hone : ∀ u v : X × A → ℝ, ∀ p : X × A,
      nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s u p -
        nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s v p ≤ β * dist u v := fun u v p ↦ by
    have huv : u ≤ fun q ↦ v q + dist u v := fun q ↦ by
      have hq : dist (u q) (v q) ≤ dist u v := dist_le_pi_dist u v q
      rw [Real.dist_eq] at hq; linarith [le_abs_self (u q - v q)]
    have hstep1 : nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s u p ≤
        ℰ (nonEUPostActionOp ν r β s (fun q ↦ v q + dist u v)) p := by
      simpa only [nonEUPolicyOp_apply] using
        (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s).monotone huv p
    rw [nonEUPostActionOp_add_const ν hr_meas hr_bdd] at hstep1
    have hstep2 : ℰ (fun x' ↦ nonEUPostActionOp ν r β s v x' + β * dist u v) p ≤
        nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s v p + β * dist u v := by
      simpa only [nonEUPolicyOp_apply] using
        hℰ_sub.apply_add_const_le _ (mul_nonneg hβ0 dist_nonneg) p
    linarith [hstep1.trans hstep2]
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).mpr fun p ↦ ?_
  rw [Real.dist_eq, abs_le]; refine ⟨?_, hone f g p⟩
  have hrev := hone g f p; rw [dist_comm] at hrev; linarith

/-- Every policy operator of `nonEUPolicyOp` is `β`-Lipschitz under the supremum metric when `ℰ`
is monotone and constant subadditive. -/
theorem lipschitzWith_nonEUPolicyOp (hℰ_sub : IsConstantSubadditive ℰ) (s : X → A) :
    LipschitzWith ⟨β, hβ0⟩ (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s) :=
  lipschitzWith_iff_dist_le_mul.mpr (dist_nonEUPolicyOp_le ν hr_meas hr_bdd hβ0 hℰ_mono hℰ_sub s)

/-- When `0 ≤ β < 1` and `ℰ` is monotone and constant subadditive, every policy operator of
`nonEUPolicyOp` is a `β`-contraction on `X × A → ℝ` under the supremum metric. -/
theorem contractingWith_nonEUPolicyOp (hβ1 : β < 1) (hℰ_sub : IsConstantSubadditive ℰ)
    (s : X → A) : ContractingWith ⟨β, hβ0⟩ (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s) :=
  ⟨hβ1, lipschitzWith_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono hℰ_sub s⟩

end NonEUContracting

section NonEUOptimality
variable {X A E : Type*} [MeasurableSpace E] [Finite X] [Finite A]
  (ν : Measure E) [IsProbabilityMeasure ν]
  {r : X → A → E → ℝ} {M β : ℝ} {ℰ : (X → ℝ) → (X × A → ℝ)}
  (hr_meas : ∀ x a, Measurable (r x a)) (hr_bdd : ∀ x a e, |r x a e| ≤ M) (hβ0 : 0 ≤ β)

/-- On finite state and action spaces with `0 ≤ β < 1`, monotonicity and constant subadditivity of
`ℰ` imply that `nonEUPolicyOp` is order stable on `X × A → ℝ`. -/
theorem isADPOrderStable_nonEUPolicyOp (hβ1 : β < 1) (hℰ_mono : Monotone ℰ)
    (hℰ_sub : IsConstantSubadditive ℰ) :
    IsADPOrderStable (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype A := Fintype.ofFinite A
  refine isADPOrderStable_iff.mpr fun s ↦ ?_
  have hc := contractingWith_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono hβ1 hℰ_sub s
  exact Order.isOrderStable_of_tendsto_iterate (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono s).2
    hc.fixedPoint_isFixedPt hc.tendsto_iterate_fixedPoint

/-- On finite state and action spaces with `0 ≤ β < 1`, monotonicity and constant subadditivity of
`ℰ` imply that `nonEUPolicyOp` is well-posed on `X × A → ℝ`. -/
theorem isWellPosed_nonEUPolicyOp (hβ1 : β < 1) (hℰ_mono : Monotone ℰ)
    (hℰ_sub : IsConstantSubadditive ℰ) :
    IsWellPosed (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) :=
  (isADPOrderStable_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub).isWellPosed

/-- On finite state and nonempty finite action spaces with `0 ≤ β < 1`, monotonicity and constant
subadditivity of `ℰ` imply the fundamental ADP optimality properties for `nonEUPolicyOp`. -/
theorem fundamentalOptimalityHolds_nonEUPolicyOp [Nonempty A] (hβ1 : β < 1)
    (hℰ_mono : Monotone ℰ) (hℰ_sub : IsConstantSubadditive ℰ) :
    FundamentalOptimalityHolds (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
      (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub) :=
  fundamentalOptimalityHolds_of_isFiniteADP (isRegular_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
    (isFiniteADP_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
    (isADPOrderStable_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub)

/-- On finite state and nonempty finite action spaces with `0 ≤ β < 1`, HPI for `nonEUPolicyOp`
converges in finitely many steps to the optimal value function along any greedy selector when `ℰ`
is monotone and constant subadditive. -/
theorem hpiConvergesFinitely_nonEUPolicyOp [Nonempty A] (hβ1 : β < 1)
    (hℰ_mono : Monotone ℰ) (hℰ_sub : IsConstantSubadditive ℰ) {sel : (X × A → ℝ) → (X → A)}
    (hsel : IsGreedySelector (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) sel) :
    HPIConvergesFinitely (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
      (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub) sel
      (valueFunction (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
        (fundamentalOptimalityHolds_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub)) :=
  hpiConvergesFinitely_of_isFiniteADP (isRegular_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
    (isFiniteADP_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
    (isADPOrderStable_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub) hsel

/-- Combined non-expected utility discrete choice optimality theorem (requiring only monotonicity
and constant subadditivity of `ℰ`): on finite state and nonempty finite action spaces with
`0 ≤ β < 1`, fundamental ADP optimality holds and HPI converges in finitely many steps. -/
theorem fundamentalOptimality_and_hpi_nonEUPolicyOp [Nonempty A] (hβ1 : β < 1)
    (hℰ_mono : Monotone ℰ) (hℰ_sub : IsConstantSubadditive ℰ) :
    ∃ hFO : FundamentalOptimalityHolds (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
        (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub),
      ∀ sel : (X × A → ℝ) → (X → A),
        IsGreedySelector (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) sel →
          HPIConvergesFinitely (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono)
            (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub) sel
            (valueFunction (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_mono) hFO) :=
  ⟨fundamentalOptimalityHolds_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub,
    fun _ hsel ↦ hpiConvergesFinitely_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_mono hℰ_sub hsel⟩

/-- Non-expected utility discrete choice optimality and finite-step HPI convergence for any
constant-subadditive certainty equivalent operator `ℰ` on finite state and nonempty finite action
spaces with `0 ≤ β < 1`. -/
theorem fundamentalOptimality_and_hpi_of_isCertaintyEquivalent [Nonempty A] (hβ1 : β < 1)
    (hℰ_ce : IsCertaintyEquivalent ℰ) (hℰ_sub : IsConstantSubadditive ℰ) :
    ∃ hFO : FundamentalOptimalityHolds (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_ce.monotone)
        (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_ce.monotone hℰ_sub),
      ∀ sel : (X × A → ℝ) → (X → A),
        IsGreedySelector (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_ce.monotone) sel →
          HPIConvergesFinitely (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_ce.monotone)
            (isWellPosed_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_ce.monotone hℰ_sub) sel
            (valueFunction (nonEUPolicyOp ν hr_meas hr_bdd hβ0 hℰ_ce.monotone) hFO) :=
  fundamentalOptimality_and_hpi_nonEUPolicyOp ν hr_meas hr_bdd hβ0 hβ1 hℰ_ce.monotone hℰ_sub
end NonEUOptimality

/-! ### 4. Risk-Sensitive Markov-Kernel Certainty Equivalent Illustration -/

section RiskSensitiveCE
variable {X G : Type*} [MeasurableSpace G] [MeasurableSpace X]

/-- The risk-sensitive (entropic) certainty equivalent operator
$(\mathcal{E} f)(p) = \frac{1}{\theta} \ln \int \exp(\theta f(x'))\,P(p, \mathrm{d}x')$
associated with parameter `θ : ℝ` and stochastic kernel `P : Kernel G X`. -/
noncomputable def riskSensitiveKernelCE (θ : ℝ) (P : Kernel G X) (f : X → ℝ) (p : G) : ℝ :=
  (1 / θ) * Real.log (∫ x', Real.exp (θ * f x') ∂(P p))
theorem riskSensitiveKernelCE_def (θ : ℝ) (P : Kernel G X) (f : X → ℝ) :
    riskSensitiveKernelCE θ P f =
      fun p ↦ (1 / θ) * Real.log (∫ x', Real.exp (θ * f x') ∂(P p)) := by rfl
@[simp, grind =] theorem riskSensitiveKernelCE_apply (θ : ℝ) (P : Kernel G X)
    (f : X → ℝ) (p : G) :
    riskSensitiveKernelCE θ P f p =
      (1 / θ) * Real.log (∫ x', Real.exp (θ * f x') ∂(P p)) := by rfl

private lemma integrable_of_finite_measurableSingleton [Finite X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ) : Integrable h μ := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨AEStronglyMeasurable.of_discrete,
      HasFiniteIntegral.of_bounded (C := 0) (Filter.Eventually.of_forall fun x ↦ hEmpty.elim x)⟩
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : X ↦ |h x|
    exact Integrable.of_bound AEStronglyMeasurable.of_discrete |h x₀|
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hx₀ x))

/-- On a finite measurable space `X` with measurable singletons, `∫ x', Real.exp (θ * f x') ∂μ` is
strictly positive for any probability measure `μ` on `X`. -/
theorem integral_exp_mul_pos [Finite X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (θ : ℝ) (f : X → ℝ) :
    0 < ∫ x', Real.exp (θ * f x') ∂μ := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [integral_fintype (integrable_of_finite_measurableSingleton μ _)]
  have hsum_one : ∑ x' : X, μ.real {x'} = 1 := by simp
  have ⟨x₀, hx₀⟩ : ∃ x₀ : X, 0 < μ.real {x₀} := by
    by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun x' _ ↦ hall x']
  refine Finset.sum_pos' (fun _ _ ↦ smul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    ⟨x₀, Finset.mem_univ x₀, ?_⟩
  simpa [smul_eq_mul] using mul_pos hx₀ (Real.exp_pos _)

private lemma riskSensitiveKernelCE_le_of_forall_ne_zero [Finite X] [MeasurableSingletonClass X]
    {θ : ℝ} (hθ : θ ≠ 0) (P : Kernel G X) [IsMarkovKernel P] {f₁ f₂ : X → ℝ} {p : G}
    (hf : ∀ x', P p {x'} ≠ 0 → f₁ x' ≤ f₂ x') :
    riskSensitiveKernelCE θ P f₁ p ≤ riskSensitiveKernelCE θ P f₂ p := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [riskSensitiveKernelCE_apply, riskSensitiveKernelCE_apply]
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · refine mul_le_mul_of_nonpos_left (Real.log_le_log (integral_exp_mul_pos (P p) θ f₂) ?_)
      (div_nonpos_of_nonneg_of_nonpos zero_le_one hθ_neg.le)
    rw [integral_fintype (integrable_of_finite_measurableSingleton (P p) _),
      integral_fintype (integrable_of_finite_measurableSingleton (P p) _)]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    by_cases hp : P p {x'} = 0
    · simp [measureReal_def, hp]
    · exact smul_le_smul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hf x' hp) hθ_neg.le)) measureReal_nonneg
  · exact (hθ rfl).elim
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_mul_pos (P p) θ f₁) ?_)
      (div_nonneg zero_le_one hθ_pos.le)
    rw [integral_fintype (integrable_of_finite_measurableSingleton (P p) _),
      integral_fintype (integrable_of_finite_measurableSingleton (P p) _)]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    by_cases hp : P p {x'} = 0
    · simp [measureReal_def, hp]
    · exact smul_le_smul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf x' hp) hθ_pos.le)) measureReal_nonneg

/-- For any `θ ≠ 0` (either `θ > 0` or `θ < 0`) and Markov kernel `P` into a finite measurable
space `X` with measurable singletons, `riskSensitiveKernelCE θ P` is a certainty equivalent. -/
theorem isCertaintyEquivalent_riskSensitiveKernelCE [Finite X] [MeasurableSingletonClass X]
    {θ : ℝ} (hθ : θ ≠ 0) (P : Kernel G X) [IsMarkovKernel P] :
    IsCertaintyEquivalent (riskSensitiveKernelCE θ P) :=
  isCertaintyEquivalent_iff.mpr
    ⟨fun _ _ hf p ↦ riskSensitiveKernelCE_le_of_forall_ne_zero hθ P fun x' _ ↦ hf x',
     fun _ ↦ funext fun p ↦ by
       rw [riskSensitiveKernelCE_apply, integral_const]; simp [Real.log_exp, hθ]⟩

/-- Exact constant additivity of `riskSensitiveKernelCE` for any `θ ≠ 0` and any `c : ℝ`. -/
theorem riskSensitiveKernelCE_add_const [Finite X] [MeasurableSingletonClass X]
    {θ : ℝ} (hθ : θ ≠ 0) (P : Kernel G X) [IsMarkovKernel P] (f : X → ℝ) (c : ℝ) (p : G) :
    riskSensitiveKernelCE θ P (fun x' ↦ f x' + c) p = riskSensitiveKernelCE θ P f p + c := by
  rw [riskSensitiveKernelCE_apply, riskSensitiveKernelCE_apply]
  have hexp : (fun x' : X ↦ Real.exp (θ * (f x' + c))) =
      fun x' ↦ Real.exp (θ * c) * Real.exp (θ * f x') :=
    funext fun _ ↦ by rw [mul_add, Real.exp_add, mul_comm]
  rw [hexp, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_mul_pos (P p) θ f).ne', Real.log_exp]
  field_simp [hθ]; ring

/-- For any `θ ≠ 0` and Markov kernel `P` into a finite measurable space `X` with measurable
singletons, `riskSensitiveKernelCE θ P` is constant subadditive. -/
theorem isConstantSubadditive_riskSensitiveKernelCE [Finite X] [MeasurableSingletonClass X]
    {θ : ℝ} (hθ : θ ≠ 0) (P : Kernel G X) [IsMarkovKernel P] :
    IsConstantSubadditive (riskSensitiveKernelCE θ P) :=
  isConstantSubadditive_iff.mpr fun f _ _ p ↦ (riskSensitiveKernelCE_add_const hθ P f _ p).le
end RiskSensitiveCE

section RewardBound
variable {X A : Type*} [Finite X] [Finite A]
private noncomputable def rewardBound (r₀ : X → A → ℝ) : ℝ :=
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype A := Fintype.ofFinite A
  ∑ p : X × A, |r₀ p.1 p.2|
private lemma abs_le_rewardBound (r₀ : X → A → ℝ) (x : X) (a : A) :
    |r₀ x a| ≤ rewardBound r₀ := by
  classical dsimp only [rewardBound]
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype A := Fintype.ofFinite A
  exact Finset.single_le_sum (f := fun p : X × A ↦ |r₀ p.1 p.2|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x, a))
end RewardBound

section RiskSensitiveDiscreteChoice
variable {X A : Type*} [Finite X] [Finite A]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace A]
  {θ : ℝ} (hθ : θ ≠ 0) (P : Kernel (X × A) X) [IsMarkovKernel P] (r₀ : X → A → ℝ)
  {β : ℝ} (hβ0 : 0 ≤ β)

/-- The risk-sensitive discrete choice policy operator family associated with `θ ≠ 0`, Markov
kernel `P : Kernel (X × A) X`, deterministic reward `r₀ : X → A → ℝ`, and `0 ≤ β`. -/
noncomputable def riskSensitivePolicyOp : (X → A) → (X × A → ℝ) →o (X × A → ℝ) :=
  nonEUPolicyOp (Measure.dirac ()) (r := fun x a (_ : Unit) ↦ r₀ x a) (M := rewardBound r₀)
    (β := β) (ℰ := riskSensitiveKernelCE θ P) (fun _ _ ↦ measurable_const)
    (fun x a _ ↦ abs_le_rewardBound r₀ x a) hβ0
    (isCertaintyEquivalent_riskSensitiveKernelCE hθ P).monotone

private lemma riskSensitivePolicyOp_eq_nonEUPolicyOp :
    riskSensitivePolicyOp hθ P r₀ hβ0 = nonEUPolicyOp (Measure.dirac ())
      (r := fun x a (_ : Unit) ↦ r₀ x a) (M := rewardBound r₀) (β := β)
      (ℰ := riskSensitiveKernelCE θ P) (fun _ _ ↦ measurable_const)
      (fun x a _ ↦ abs_le_rewardBound r₀ x a) hβ0
      (isCertaintyEquivalent_riskSensitiveKernelCE hθ P).monotone := rfl

theorem riskSensitivePolicyOp_def (s : X → A) :
    (riskSensitivePolicyOp hθ P r₀ hβ0 s : (X × A → ℝ) → (X × A → ℝ)) =
      fun g ↦ riskSensitiveKernelCE θ P (fun x' ↦ r₀ x' (s x') + β * g (x', s x')) := by
  ext g p; simp [riskSensitivePolicyOp_eq_nonEUPolicyOp]
@[simp, grind =] theorem riskSensitivePolicyOp_apply (s : X → A) (g : X × A → ℝ) :
    riskSensitivePolicyOp hθ P r₀ hβ0 s g =
      riskSensitiveKernelCE θ P (fun x' ↦ r₀ x' (s x') + β * g (x', s x')) :=
  congrFun (riskSensitivePolicyOp_def hθ P r₀ hβ0 s) g

private lemma isRegular_riskSensitive [Nonempty A] :
    IsRegular (riskSensitivePolicyOp hθ P r₀ hβ0) := by
  rw [riskSensitivePolicyOp_eq_nonEUPolicyOp]; exact isRegular_nonEUPolicyOp _ _ _ hβ0 _

private lemma isOrderStable_riskSensitive (hβ1 : β < 1) :
    IsADPOrderStable (riskSensitivePolicyOp hθ P r₀ hβ0) := by
  rw [riskSensitivePolicyOp_eq_nonEUPolicyOp]
  exact isADPOrderStable_nonEUPolicyOp _ _ _ hβ0 hβ1 _
    (isConstantSubadditive_riskSensitiveKernelCE hθ P)

/-- When `0 ≤ β < 1`, `riskSensitivePolicyOp` is well-posed on `X × A → ℝ`. -/
theorem isWellPosed_riskSensitivePolicyOp (hβ1 : β < 1) :
    IsWellPosed (riskSensitivePolicyOp hθ P r₀ hβ0) :=
  (isOrderStable_riskSensitive hθ P r₀ hβ0 hβ1).isWellPosed

/-- Explicit Bellman functional equation for `riskSensitivePolicyOp` when `A` is nonempty. -/
theorem satisfiesBellman_riskSensitivePolicyOp_iff [Nonempty A] {g : X × A → ℝ} :
    SatisfiesBellman (riskSensitivePolicyOp hθ P r₀ hβ0) g ↔
      ∀ p : X × A, g p = (1 / θ) * Real.log
        (∫ x', Real.exp (θ * sSup (Set.range fun a' : A ↦ r₀ x' a' + β * g (x', a'))) ∂(P p)) := by
  rw [riskSensitivePolicyOp_eq_nonEUPolicyOp, satisfiesBellman_nonEUPolicyOp_iff, funext_iff]; simp

/-- When `A` is nonempty and `0 ≤ β < 1`, the fundamental ADP optimality properties hold for
`riskSensitivePolicyOp`. -/
theorem fundamentalOptimalityHolds_riskSensitivePolicyOp [Nonempty A] (hβ1 : β < 1) :
    FundamentalOptimalityHolds (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) :=
  fundamentalOptimalityHolds_of_isFiniteADP (isRegular_riskSensitive hθ P r₀ hβ0)
    (IsFiniteADP.of_finite _) (isOrderStable_riskSensitive hθ P r₀ hβ0 hβ1)

/-- The optimal post-action value function $g^*$ of `riskSensitivePolicyOp` for `0 ≤ β < 1`. -/
noncomputable def riskSensitiveValueFunction [Nonempty A] (hβ1 : β < 1) : X × A → ℝ :=
  valueFunction (riskSensitivePolicyOp hθ P r₀ hβ0)
    (fundamentalOptimalityHolds_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1)
theorem riskSensitiveValueFunction_def [Nonempty A] (hβ1 : β < 1) :
    riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 =
      valueFunction (riskSensitivePolicyOp hθ P r₀ hβ0)
        (fundamentalOptimalityHolds_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) := by rfl

/-- `riskSensitiveValueFunction` is the unique solution in `X × A → ℝ` to the risk-sensitive
discrete choice Bellman functional equation. -/
theorem existsUnique_riskSensitive_bellman_eq [Nonempty A] (hβ1 : β < 1) :
    (∀ p : X × A, riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 p = (1 / θ) * Real.log
      (∫ x', Real.exp (θ * sSup (Set.range fun a' : A ↦
        r₀ x' a' + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', a'))) ∂(P p))) ∧
    ∀ g : X × A → ℝ,
      (∀ p : X × A, g p = (1 / θ) * Real.log
        (∫ x', Real.exp (θ * sSup (Set.range fun a' : A ↦ r₀ x' a' + β * g (x', a'))) ∂(P p))) →
      g = riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 := by
  let hFO := fundamentalOptimalityHolds_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1
  rw [riskSensitiveValueFunction_def]
  exact ⟨(satisfiesBellman_riskSensitivePolicyOp_iff hθ P r₀ hβ0).mp
      (satisfiesBellman_valueFunction hFO), fun _ hg ↦
    (satisfiesBellman_iff_eq_valueFunction hFO).mp
      ((satisfiesBellman_riskSensitivePolicyOp_iff hθ P r₀ hβ0).mpr hg)⟩

/-- Howard policy iteration for `riskSensitivePolicyOp` converges in finitely many steps to
`riskSensitiveValueFunction` along every greedy selector. -/
theorem hpiConvergesFinitely_riskSensitivePolicyOp [Nonempty A] (hβ1 : β < 1)
    {sel : (X × A → ℝ) → (X → A)}
    (hsel : IsGreedySelector (riskSensitivePolicyOp hθ P r₀ hβ0) sel) :
    HPIConvergesFinitely (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) sel
      (riskSensitiveValueFunction hθ P r₀ hβ0 hβ1) := by
  rw [riskSensitiveValueFunction_def]
  exact hpiConvergesFinitely_of_isFiniteADP (isRegular_riskSensitive hθ P r₀ hβ0)
    (IsFiniteADP.of_finite _) (isOrderStable_riskSensitive hθ P r₀ hβ0 hβ1) hsel

/-- Unconditional Bellman optimality principle for `riskSensitivePolicyOp`: policy `s` is optimal
if and only if `s` is greedy with respect to `riskSensitiveValueFunction`. -/
theorem isOptimalPolicy_riskSensitivePolicyOp_iff_isGreedy [Nonempty A] (hβ1 : β < 1) (s : X → A) :
    IsOptimalPolicy (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) s ↔
    IsGreedy (riskSensitivePolicyOp hθ P r₀ hβ0)
      (riskSensitiveValueFunction hθ P r₀ hβ0 hβ1) s := by
  rw [riskSensitiveValueFunction_def]
  exact isOptimalPolicy_iff_isGreedy_valueFunction
    (fundamentalOptimalityHolds_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) s

/-- Unconditional sufficiency of pointwise post-action maximization for optimality in
`riskSensitivePolicyOp`. -/
theorem isOptimalPolicy_riskSensitivePolicyOp_of_forall_le [Nonempty A] (hβ1 : β < 1) {s : X → A}
    (hmax : ∀ (x' : X) (a' : A),
      r₀ x' a' + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', a') ≤
        r₀ x' (s x') + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', s x')) :
    IsOptimalPolicy (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) s := by
  rw [isOptimalPolicy_riskSensitivePolicyOp_iff_isGreedy hθ P r₀ hβ0 hβ1, isGreedy_iff]
  intro t; rw [riskSensitivePolicyOp_apply, riskSensitivePolicyOp_apply]
  exact (isCertaintyEquivalent_riskSensitiveKernelCE hθ P).monotone fun x' ↦ hmax x' (t x')

/-- Unconditional characterization of optimal policies for `riskSensitivePolicyOp`: policy `s` is
optimal iff at every post-transition state `x'` with `∃ p, P p {x'} ≠ 0`, `s x'` maximizes
`a' ↦ r₀ x' a' + β * gStar (x', a')`. -/
theorem isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le [Nonempty A] (hβ1 : β < 1)
    (s : X → A) :
    IsOptimalPolicy (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) s ↔
    ∀ x' : X, (∃ p : X × A, P p {x'} ≠ 0) → ∀ a' : A,
      r₀ x' a' + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', a') ≤
        r₀ x' (s x') + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', s x') := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let gStar := riskSensitiveValueFunction hθ P r₀ hβ0 hβ1
  constructor
  · intro hopt x₀ ⟨p, hp⟩ a₀
    by_contra! hgt
    let t : X → A := Function.update s x₀ a₀
    let u : X → ℝ := fun x' ↦ r₀ x' (s x') + β * gStar (x', s x')
    let v : X → ℝ := fun x' ↦ r₀ x' (t x') + β * gStar (x', t x')
    have huv : ∀ x' : X, u x' ≤ v x' := fun x' ↦ by
      by_cases hx : x' = x₀
      · subst hx; simpa [u, v, t, gStar] using hgt.le
      · simp [u, v, t, hx]
    have huv_lt : u x₀ < v x₀ := by simpa [u, v, t, gStar] using hgt
    have hp_pos : 0 < (P p).real {x₀} := ENNReal.toReal_pos hp (measure_ne_top (P p) {x₀})
    have hgreedy := isGreedy_iff.mp
      ((isOptimalPolicy_riskSensitivePolicyOp_iff_isGreedy hθ P r₀ hβ0 hβ1 s).mp hopt) t p
    rw [riskSensitivePolicyOp_apply, riskSensitivePolicyOp_apply,
      riskSensitiveKernelCE_apply, riskSensitiveKernelCE_apply] at hgreedy
    change (1 / θ) * Real.log (∫ x', Real.exp (θ * v x') ∂(P p)) ≤
        (1 / θ) * Real.log (∫ x', Real.exp (θ * u x') ∂(P p)) at hgreedy
    rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
    · have hint_lt : (∫ x', Real.exp (θ * v x') ∂(P p)) < ∫ x', Real.exp (θ * u x') ∂(P p) := by
        rw [integral_fintype (integrable_of_finite_measurableSingleton (P p) _),
          integral_fintype (integrable_of_finite_measurableSingleton (P p) _)]
        refine Finset.sum_lt_sum (fun x' _ ↦ smul_le_smul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (huv x') hθ_neg.le)) measureReal_nonneg)
          ⟨x₀, Finset.mem_univ x₀, ?_⟩
        simpa [smul_eq_mul] using mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left huv_lt hθ_neg)) hp_pos
      linarith [mul_lt_mul_of_neg_left
        (Real.log_lt_log (integral_exp_mul_pos (P p) θ v) hint_lt) (one_div_neg.mpr hθ_neg)]
    · exact hθ rfl
    · have hint_lt : (∫ x', Real.exp (θ * u x') ∂(P p)) < ∫ x', Real.exp (θ * v x') ∂(P p) := by
        rw [integral_fintype (integrable_of_finite_measurableSingleton (P p) _),
          integral_fintype (integrable_of_finite_measurableSingleton (P p) _)]
        refine Finset.sum_lt_sum (fun x' _ ↦ smul_le_smul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (huv x') hθ_pos.le)) measureReal_nonneg)
          ⟨x₀, Finset.mem_univ x₀, ?_⟩
        simpa [smul_eq_mul] using mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv_lt hθ_pos)) hp_pos
      linarith [mul_lt_mul_of_pos_left
        (Real.log_lt_log (integral_exp_mul_pos (P p) θ u) hint_lt) (one_div_pos.mpr hθ_pos)]
  · intro hmax
    rw [isOptimalPolicy_riskSensitivePolicyOp_iff_isGreedy hθ P r₀ hβ0 hβ1, isGreedy_iff]
    intro t p; rw [riskSensitivePolicyOp_apply, riskSensitivePolicyOp_apply]
    exact riskSensitiveKernelCE_le_of_forall_ne_zero hθ P fun x' hp ↦ hmax x' ⟨p, hp⟩ (t x')

/-- Under state reachability `∀ x', ∃ p, P p {x'} ≠ 0`, policy `s` is optimal for
`riskSensitivePolicyOp` iff `s x'` maximizes `a' ↦ r₀ x' a' + β * gStar (x', a')` for all `x'`. -/
theorem isOptimalPolicy_riskSensitivePolicyOp_iff_forall_le [Nonempty A] (hβ1 : β < 1)
    (hreach : ∀ x' : X, ∃ p : X × A, P p {x'} ≠ 0) (s : X → A) :
    IsOptimalPolicy (riskSensitivePolicyOp hθ P r₀ hβ0)
      (isWellPosed_riskSensitivePolicyOp hθ P r₀ hβ0 hβ1) s ↔
    ∀ (x' : X) (a' : A),
      r₀ x' a' + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', a') ≤
        r₀ x' (s x') + β * riskSensitiveValueFunction hθ P r₀ hβ0 hβ1 (x', s x') :=
  (isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le hθ P r₀ hβ0 hβ1 s).trans
    ⟨fun h x' ↦ h x' (hreach x'), fun h x' _ ↦ h x'⟩

end RiskSensitiveDiscreteChoice

/-! ### 5. Nontrivial Two-State Stochastic Risk-Sensitive Witness and Counterexample -/

section Witness

/-- Unreachable-state counterexample on `X = Bool, A = Bool`: for
`P = Kernel.const _ (dirac false)`, `θ = 1`, `β = 1 / 2`, and `r₀ x a = if x && a then 1 else 0`,
policy `s = fun _ ↦ false` is optimal for `riskSensitivePolicyOp` yet does not maximize
`a' ↦ r₀ x' a' + β * gStar (x', a')` at the unreachable state `x' = true`. -/
theorem exists_isOptimalPolicy_riskSensitivePolicyOp_not_forall_le :
    ∃ (P : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel P) (r₀ : Bool → Bool → ℝ),
      let hβ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
      ∃ s : Bool → Bool,
        IsOptimalPolicy (riskSensitivePolicyOp one_ne_zero P r₀ hβ0)
          (isWellPosed_riskSensitivePolicyOp one_ne_zero P r₀ hβ0 hβ1) s ∧
        ¬ ∀ (x' a' : Bool),
          r₀ x' a' + (1 / 2) * riskSensitiveValueFunction one_ne_zero P r₀ hβ0 hβ1 (x', a') ≤
            r₀ x' (s x') +
              (1 / 2) * riskSensitiveValueFunction one_ne_zero P r₀ hβ0 hβ1 (x', s x') := by
  let P : Kernel (Bool × Bool) Bool := Kernel.const (Bool × Bool) (Measure.dirac false)
  let r₀ : Bool → Bool → ℝ := fun x a ↦ if x && a then 1 else 0
  have hβ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hg0 : riskSensitiveValueFunction one_ne_zero P r₀ hβ0 hβ1 = 0 :=
    ((existsUnique_riskSensitive_bellman_eq one_ne_zero P r₀ hβ0 hβ1).2 0
      fun p ↦ by simp [P, r₀]).symm
  refine ⟨P, Kernel.const.instIsMarkovKernel, r₀, fun _ ↦ false, ?_, ?_⟩
  · refine (isOptimalPolicy_riskSensitivePolicyOp_iff_forall_reachable_le
      one_ne_zero P r₀ hβ0 hβ1 _).mpr fun x' ⟨p, hp⟩ a' ↦ ?_
    cases x'
    · rw [hg0]; cases a' <;> simp [r₀]
    · exact absurd (by simp [P]) hp
  · intro hall
    have hle := hall true true
    rw [hg0] at hle; norm_num [r₀] at hle

/-- Concrete full-support probability measure `(1 / 2) • δ_false + (1 / 2) • δ_true` on `Bool`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniform : IsProbabilityMeasure boolUniformMeasure :=
  ⟨by simpa [boolUniformMeasure] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

/-- Concrete full-support Markov kernel on `Bool × Bool` into `Bool`. -/
noncomputable def boolUniformKernel : Kernel (Bool × Bool) Bool :=
  Kernel.const (Bool × Bool) boolUniformMeasure

/-- `boolUniformKernel` is a Markov kernel. -/
instance instIsMarkovKernelBoolUniform : IsMarkovKernel boolUniformKernel :=
  Kernel.const.instIsMarkovKernel

/-- Nontrivial state- and action-dependent deterministic reward on `Bool × Bool`. -/
def boolDiscreteReward (x a : Bool) : ℝ := if a then (if x then 2 else 1) else 0

/-- Concrete intended-domain witness on `X = Bool, A = Bool` with `θ = 1`, `β = 1 / 2`, and
full-support stochastic kernel `boolUniformKernel`, verifying certainty equivalence, constant
subadditivity, state reachability, fundamental ADP optimality, finite-step HPI convergence, and
uniqueness of the optimal policy `fun _ ↦ true`. -/
theorem boolRiskSensitive_witness :
    let hβ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
    let T := riskSensitivePolicyOp one_ne_zero boolUniformKernel boolDiscreteReward hβ0
    let hWP := isWellPosed_riskSensitivePolicyOp one_ne_zero boolUniformKernel boolDiscreteReward
      hβ0 hβ1
    IsCertaintyEquivalent (riskSensitiveKernelCE 1 boolUniformKernel) ∧
      IsConstantSubadditive (riskSensitiveKernelCE 1 boolUniformKernel) ∧
      (∀ x' : Bool, ∃ p : Bool × Bool, boolUniformKernel p {x'} ≠ 0) ∧
      FundamentalOptimalityHolds T hWP ∧
      (∀ sel : (Bool × Bool → ℝ) → (Bool → Bool), IsGreedySelector T sel →
        HPIConvergesFinitely T hWP sel
          (riskSensitiveValueFunction one_ne_zero boolUniformKernel boolDiscreteReward hβ0 hβ1)) ∧
      (∀ s : Bool → Bool, IsOptimalPolicy T hWP s ↔ s = fun _ ↦ true) := by
  have hβ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hreach : ∀ x' : Bool, ∃ p : Bool × Bool, boolUniformKernel p {x'} ≠ 0 := by
    rintro (_ | _) <;> exact ⟨(false, false), by simp [boolUniformKernel, boolUniformMeasure]⟩
  refine ⟨isCertaintyEquivalent_riskSensitiveKernelCE one_ne_zero boolUniformKernel,
    isConstantSubadditive_riskSensitiveKernelCE one_ne_zero boolUniformKernel, hreach,
    fundamentalOptimalityHolds_riskSensitivePolicyOp one_ne_zero boolUniformKernel
      boolDiscreteReward hβ0 hβ1,
    fun _ hsel ↦ hpiConvergesFinitely_riskSensitivePolicyOp one_ne_zero boolUniformKernel
      boolDiscreteReward hβ0 hβ1 hsel,
    fun s ↦ ?_⟩
  rw [isOptimalPolicy_riskSensitivePolicyOp_iff_forall_le one_ne_zero boolUniformKernel
    boolDiscreteReward hβ0 hβ1 hreach s]
  let gStar := riskSensitiveValueFunction one_ne_zero boolUniformKernel boolDiscreteReward hβ0 hβ1
  have hgStar_eq : ∀ x a₁ a₂ : Bool, gStar (x, a₁) = gStar (x, a₂) := fun x a₁ a₂ ↦ by
    have hbell := (existsUnique_riskSensitive_bellman_eq one_ne_zero boolUniformKernel
      boolDiscreteReward hβ0 hβ1).1
    change riskSensitiveValueFunction one_ne_zero boolUniformKernel boolDiscreteReward
        hβ0 hβ1 (x, a₁) =
      riskSensitiveValueFunction one_ne_zero boolUniformKernel boolDiscreteReward
        hβ0 hβ1 (x, a₂)
    rw [hbell (x, a₁), hbell (x, a₂)]; simp [boolUniformKernel]
  refine ⟨fun hs ↦ funext fun x ↦ ?_, fun hs x' a' ↦ ?_⟩
  · by_contra hne
    have hsx : s x = false := by cases hx : s x <;> simp_all
    have hle := hs x true
    change boolDiscreteReward x true + (1 / 2) * gStar (x, true) ≤
      boolDiscreteReward x (s x) + (1 / 2) * gStar (x, s x) at hle
    rw [hsx, hgStar_eq x true false] at hle
    cases x <;> simp [boolDiscreteReward] at hle <;> linarith
  · subst hs
    change boolDiscreteReward x' a' + (1 / 2) * gStar (x', a') ≤
      boolDiscreteReward x' true + (1 / 2) * gStar (x', true)
    rw [hgStar_eq x' a' true]; cases x' <;> cases a' <;> simp [boolDiscreteReward]

end Witness

end Papers.arxiv_2308_02148
