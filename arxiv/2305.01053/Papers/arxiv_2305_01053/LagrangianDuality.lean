module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Robust and Reliable Stochastic Resource Allocation via Tail Waterfilling", arXiv:2305.01053
   (v1), https://arxiv.org/abs/2305.01053, DOI:
   https://doi.org/10.1109/SPAWC53906.2023.10304463. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01053.Defs
public import Papers.arxiv_2305_01053.OptimalPolicy
public import Papers.arxiv_2305_01053.CVaRProperties
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lagrangian Duality, Slater Strong Duality, and Dual Problem Separation

This module formalizes Section III (`\label{subsec:dual_problem}`, Equations 8–10), dual convexity
(`main.tex:233, 422`), Slater strong duality (`main.tex:204, 233`), and the separated dual problem
via the interchangeability principle (Section IV, Equation 11,
`main.tex:241-250`) of Gokberk Yaylali and Dionysios S. Kalogerias, *"Robust and Reliable
Stochastic Resource Allocation via Tail Waterfilling"* (`arXiv:2305.01053v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_01053.le_lagrangian_of_isExpandedRiskAwareFeasible`,
  `Papers.arxiv_2305_01053.expandedRiskAwarePrimalOptVal_le_dualOptVal`,
  `Papers.arxiv_2305_01053.riskAwarePrimalOptVal_le_dualFunction`,
  `Papers.arxiv_2305_01053.riskAwarePrimalOptVal_le_dualOptVal`: Unconditional weak duality
  $P^* \le D^*$ for both the auxiliary-$t$ and original risk-aware primal programs across all
  $\alpha_i \in (0, 1]$.
- `Papers.arxiv_2305_01053.lagrangian_combo`,
  `Papers.arxiv_2305_01053.convex_epigraph_dualFunction`: Affine Lagrangian and dual convexity.
- `Papers.arxiv_2305_01053.exists_optimal_dual_multipliers`,
  `Papers.arxiv_2305_01053.expandedRiskAwarePrimalOptVal_eq_dualOptVal`,
  `Papers.arxiv_2305_01053.riskAwarePrimalOptVal_eq_dualOptVal`: Slater strong duality
  $P^* = D^*$ and attainment of optimal dual multipliers
  $(\Lambda^*, \mu^*) \succeq \boldsymbol{0}$.
- `Papers.arxiv_2305_01053.utilityConjugateVal`, `Papers.arxiv_2305_01053.targetSubproblemVal`,
  `Papers.arxiv_2305_01053.sSup_lagrangian_policy_eq`,
  `Papers.arxiv_2305_01053.dualFunction_eq_separated`,
  `Papers.arxiv_2305_01053.dualOptVal_eq_separated`: Interchangeability and separated dual form.

## Source correspondence

- Equations (8)–(10) (`\label{dual_function}`, `main.tex:212-232`):
  `le_lagrangian_of_isExpandedRiskAwareFeasible`, `lagrangian_le_dualFunction`,
  `dualOptVal_le_dualFunction`, `expandedRiskAwarePrimalOptVal_le_dualFunction`,
  `expandedRiskAwarePrimalOptVal_le_dualOptVal`, `riskAwarePrimalOptVal_le_dualFunction`,
  `riskAwarePrimalOptVal_le_dualOptVal`.
- Section II, Section III & Section IV-D (`main.tex:204, 233, 422`): `lagrangian_combo`,
  `convex_epigraph_dualFunction`, `exists_optimal_dual_multipliers`,
  `expandedRiskAwarePrimalOptVal_eq_dualOptVal`, `riskAwarePrimalOptVal_eq_dualOptVal`.
- `\label{Dual_Open}` (Equation 11, `main.tex:241-250`): `utilityConjugateVal`,
  `targetSubproblemVal`, `integrable_policySubproblemVal`, `lagrangian_eq_policySubproblemObj_sum`,
  `isGreatest_lagrangian_policy_of_pos`, `sSup_lagrangian_policy_eq`, `dualFunction_eq_separated`,
  `dualOptVal_eq_separated`.
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators

section LagrangianDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Weak Duality and Convexity of the Dual Problem -/

/-- The zero multiplier pair $(\boldsymbol{0}, 0)$ is dual feasible. -/
theorem isDualFeasible_zero (n : ℕ) : IsDualFeasible (0 : Fin n → ℝ) 0 :=
  isDualFeasible_iff.mpr ⟨fun _ ↦ le_rfl, le_rfl⟩

/-- Pointwise primal-dual inequality $f_0(\boldsymbol{x}) \le \mathcal{L}(\boldsymbol{x},
\boldsymbol{p}, \boldsymbol{t}, \Lambda, \mu)$ for feasible primal and dual variables. -/
theorem le_lagrangian_of_isExpandedRiskAwareFeasible {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ} {x : Fin n → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} {t Λ : Fin n → ℝ} {μ : ℝ}
    (hf : IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t) (hd : IsDualFeasible Λ μ) :
    f₀ x ≤ lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ := by
  obtain ⟨_, _, hrate, hpow⟩ := isExpandedRiskAwareFeasible_iff.mp hf
  obtain ⟨hΛ, hμ⟩ := isDualFeasible_iff.mp hd
  rw [lagrangian_apply]
  linarith [mul_nonneg hμ (sub_nonneg.mpr hpow), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hΛ i) (sub_nonneg.mpr (hrate i))]

/-- At any $\boldsymbol{x} \in \mathcal{X}$, admissible $\boldsymbol{p}$, and $\boldsymbol{t}$,
the Lagrangian is bounded above by $D(\Lambda, \mu)$. -/
theorem lagrangian_le_dualFunction {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ}
    {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ} {x : Fin n → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} (t Λ : Fin n → ℝ) (μ : ℝ)
    (hx : x ∈ X) (hp : IsAdmissiblePolicy ℙ h p) :
    (lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ : EReal) ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := by
  rw [dualFunction_def]; exact le_sSup ⟨x, p, t, hx, hp, rfl⟩

/-- The optimal dual value $D^*$ is bounded above by $D(\Lambda, \mu)$ for every dual feasible
$(\Lambda, \mu) \succeq \boldsymbol{0}$. -/
theorem dualOptVal_le_dualFunction {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ}
    {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ} {Λ : Fin n → ℝ} {μ : ℝ}
    (hd : IsDualFeasible Λ μ) :
    dualOptVal ℙ h σSq α f₀ X P₀ ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := by
  rw [dualOptVal_def]; exact sInf_le ⟨Λ, μ, hd, rfl⟩

/-- Weak duality $P^* \le D(\Lambda, \mu)$ for every dual feasible pair $(\Lambda, \mu) \succeq
\boldsymbol{0}$. -/
theorem expandedRiskAwarePrimalOptVal_le_dualFunction {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {Λ : Fin n → ℝ} {μ : ℝ} (hd : IsDualFeasible Λ μ) :
    expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := by
  rw [expandedRiskAwarePrimalOptVal_def]
  refine sSup_le fun _ ⟨x, p, t, hf, hveq⟩ ↦ hveq ▸ ?_
  obtain ⟨hx, hp, _, _⟩ := isExpandedRiskAwareFeasible_iff.mp hf
  exact le_trans (EReal.coe_le_coe_iff.mpr (le_lagrangian_of_isExpandedRiskAwareFeasible hf hd))
    (lagrangian_le_dualFunction t Λ μ hx hp)

/-- Weak Lagrangian duality $P^* \le D^*$ between the auxiliary-$t$ primal and dual programs. -/
theorem expandedRiskAwarePrimalOptVal_le_dualOptVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ ≤ dualOptVal ℙ h σSq α f₀ X P₀ := by
  rw [dualOptVal_def]
  exact le_sInf fun _ ⟨_, _, hd, hveq⟩ ↦ hveq ▸ expandedRiskAwarePrimalOptVal_le_dualFunction hd

/-- Unconditional weak duality $P^* \le D(\Lambda, \mu)$ for the original risk-aware primal
program across all $\alpha_i \in (0, 1]$ and every dual feasible pair $(\Lambda, \mu) \succeq
\boldsymbol{0}$. -/
theorem riskAwarePrimalOptVal_le_dualFunction {n : ℕ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {P₀ : ℝ} {Λ : Fin n → ℝ} {μ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hh_nn : ∀ ω i, 0 ≤ h ω i) (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    (hd : IsDualFeasible Λ μ) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := by
  rw [riskAwarePrimalOptVal_def]
  refine sSup_le fun _ ⟨x, p, hf, hveq⟩ ↦ hveq ▸ ?_
  by_cases htop : dualFunction ℙ h σSq α f₀ X P₀ Λ μ = ⊤
  · rw [htop]; exact le_top
  obtain ⟨hx, hp, hrate, hpow⟩ := isRiskAwareFeasible_iff.mp hf
  obtain ⟨hΛ, hμ⟩ := isDualFeasible_iff.mp hd
  have hbot : dualFunction ℙ h σSq α f₀ X P₀ Λ μ ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (lagrangian_le_dualFunction 0 Λ μ hx hp)).ne'
  have hD_coe := EReal.coe_toReal htop hbot
  rw [← hD_coe, EReal.coe_le_coe_iff]
  by_contra hlt; push Not at hlt
  set D : ℝ := (dualFunction ℙ h σSq α f₀ X P₀ Λ μ).toReal
  set S : ℝ := ∑ i : Fin n, Λ i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hΛ i
  set ε : ℝ := (f₀ x - D) / (S + 1)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have ht_ex : ∀ i : Fin n, ∃ t : ℝ, x i - ε <
      rewardCVaRAuxObj ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) t := fun i ↦ by
    have hlt_sSup : x i - ε < sSup (Set.range (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)))) := by
      rw [← rewardCVaR_eq_sSup_rewardCVaRAuxObj]; linarith [hrate i]
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (lt_csSup_iff
      (bddAbove_range_rewardCVaRAuxObj
        (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp) (hα i))
      (Set.range_nonempty _)).mp hlt_sSup
    exact ⟨t, ht⟩
  choose t ht using ht_ex
  have hL_le : lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ ≤ D :=
    EReal.coe_le_coe_iff.mp (hD_coe.symm ▸ lagrangian_le_dualFunction t Λ μ hx hp)
  have hsum_ge : -ε * S ≤ ∑ i : Fin n, Λ i * (rewardCVaRAuxObj ℙ (α i)
      (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i) := by
    rw [show -ε * S = ∑ i : Fin n, Λ i * (-ε) by rw [← Finset.sum_mul]; dsimp [S]; ring]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [ht i]) (hΛ i)
  have hL_ge : f₀ x - ε * S ≤ lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ := by
    rw [lagrangian_apply]
    linarith [mul_nonneg hμ (sub_nonneg.mpr hpow)]
  have hεS : ε * S < f₀ x - D := by
    have h1 : ε * S < ε * (S + 1) := mul_lt_mul_of_pos_left (lt_add_one S) hε_pos
    rwa [div_mul_cancel₀ (f₀ x - D) (by linarith : S + 1 ≠ 0)] at h1
  linarith

/-- Unconditional weak Lagrangian duality $P^* \le D^*$ between the original risk-aware primal
program and its dual across all $\alpha_i \in (0, 1]$. -/
theorem riskAwarePrimalOptVal_le_dualOptVal {n : ℕ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ))
    (P₀ : ℝ) (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hh_nn : ∀ ω i, 0 ≤ h ω i) (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ ≤ dualOptVal ℙ h σSq α f₀ X P₀ := by
  rw [dualOptVal_def]
  exact le_sInf fun _ ⟨_, _, hd, hveq⟩ ↦
    hveq ▸ riskAwarePrimalOptVal_le_dualFunction hσ hα hh_nn hh_int hd

/-- Affine linearity of the Lagrangian with respect to affine combinations of $(\Lambda, \mu)$. -/
theorem lagrangian_combo {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ}
    {f₀ : (Fin n → ℝ) → ℝ} {P₀ : ℝ} {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    {t Λ₁ Λ₂ : Fin n → ℝ} {μ₁ μ₂ a b : ℝ} (hab : a + b = 1) :
    lagrangian ℙ h σSq α f₀ P₀ x p t (a • Λ₁ + b • Λ₂) (a * μ₁ + b * μ₂) =
      a * lagrangian ℙ h σSq α f₀ P₀ x p t Λ₁ μ₁ +
        b * lagrangian ℙ h σSq α f₀ P₀ x p t Λ₂ μ₂ := by
  rw [lagrangian_apply, lagrangian_apply, lagrangian_apply]
  have hsum : (∑ i : Fin n, (a • Λ₁ + b • Λ₂) i * (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)) =
      a * (∑ i : Fin n, Λ₁ i * (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)) +
      b * (∑ i : Fin n, Λ₂ i * (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; linear_combination -f₀ x * hab

/-- Epigraph convexity of the extended-real dual function $D(\Lambda, \mu)$ in $(\Lambda, \mu)$. -/
theorem convex_epigraph_dualFunction {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    Convex ℝ {p : ((Fin n → ℝ) × ℝ) × ℝ |
      dualFunction ℙ h σSq α f₀ X P₀ p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change dualFunction ℙ h σSq α f₀ X P₀ (a • q₁.1.1 + b • q₂.1.1)
      (a * q₁.1.2 + b * q₂.1.2) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
  rw [dualFunction_def]
  refine sSup_le fun _ ⟨x, p, t, hx, hp, hveq⟩ ↦ hveq ▸ ?_
  have h₁ := EReal.coe_le_coe_iff.mp
    (le_trans (lagrangian_le_dualFunction t q₁.1.1 q₁.1.2 hx hp) hq₁)
  have h₂ := EReal.coe_le_coe_iff.mp
    (le_trans (lagrangian_le_dualFunction t q₂.1.1 q₂.1.2 hx hp) hq₂)
  rw [EReal.coe_le_coe_iff, lagrangian_combo hab]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-! ### Slater Strong Duality and Optimal Dual Multipliers -/

private def achievableSlackSet {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ) (σSq α : Fin n → ℝ)
    (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : Set (ℝ × (Fin n → ℝ) × ℝ) :=
  {y | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
    x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧ y.1 < f₀ x ∧
    (∀ i, y.2.1 i < rewardCVaRAuxObj ℙ (α i)
      (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i) ∧
    y.2.2 < P₀ - meanPowerL1Norm ℙ h p}

private lemma isOpen_achievableSlackSet {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    IsOpen (achievableSlackSet ℙ h σSq α f₀ X P₀) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, p, t, hx, hp, hy1, hy2, hy3⟩
  exact ⟨Set.Iio (f₀ x) ×ˢ ((Set.univ.pi fun i ↦ Set.Iio (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)) ×ˢ
      Set.Iio (P₀ - meanPowerL1Norm ℙ h p)),
    fun z hz ↦ ⟨x, p, t, hx, hp, hz.1, fun i ↦ hz.2.1 i (Set.mem_univ i), hz.2.2⟩,
    isOpen_Iio.prod ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).prod isOpen_Iio),
    ⟨hy1, fun i _ ↦ hy2 i, hy3⟩⟩

private lemma convex_achievableSlackSet {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω i, 0 ≤ h ω i) (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀) :
    Convex ℝ (achievableSlackSet ℙ h σSq α f₀ X P₀) := by
  rw [convex_iff_forall_pos]
  rintro y₁ ⟨x₁, p₁, t₁, hx₁, hp₁, hu₁, hg₁, hq₁⟩ y₂ ⟨x₂, p₂, t₂, hx₂, hp₂, hu₂, hg₂, hq₂⟩
    a b ha hb hab
  have hpc : IsAdmissiblePolicy ℙ h (a • p₁ + b • p₂) := hp₁.combo hp₂ ha.le hb.le
  obtain ⟨hp₁_nn, hp₁_int⟩ := isAdmissiblePolicy_iff.mp hp₁
  obtain ⟨hp₂_nn, hp₂_int⟩ := isAdmissiblePolicy_iff.mp hp₂
  obtain ⟨hpc_nn, _⟩ := isAdmissiblePolicy_iff.mp hpc
  refine ⟨a • x₁ + b • x₂, a • p₁ + b • p₂, a • t₁ + b • t₂,
    hX hx₁ hx₂ ha.le hb.le hab, hpc, ?_, fun i ↦ ?_, ?_⟩
  · have hconc := hf₀.2 hx₁ hx₂ ha.le hb.le hab
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hconc ⊢
    linarith [mul_lt_mul_of_pos_left hu₁ ha, mul_lt_mul_of_pos_left hu₂ hb]
  · have hint₁ := integrable_rateShortfall (hσ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) hp₁ (t₁ i)
    have hint₂ := integrable_rateShortfall (hσ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) hp₂ (t₂ i)
    have hint_le : (∫ ω, max ((a • t₁ + b • t₂) i -
          channelRate (σSq i) ((a • p₁ + b • p₂) (h ω) i) (h ω i)) 0 ∂ℙ) ≤
        a * (∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ) +
          b * (∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
      refine integral_mono (integrable_rateShortfall (hσ i) (hh_meas i)
        (fun ω ↦ hh_nonneg ω i) hpc ((a • t₁ + b • t₂) i))
        ((hint₁.const_mul a).add (hint₂.const_mul b)) fun ω ↦ ?_
      have hr := (concaveOn_channelRate (hσ i) (hh_nonneg ω i)).2
        (hp₁_nn (h ω) i) (hp₂_nn (h ω) i) ha.le hb.le hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
      have hm₁ := mul_le_mul_of_nonneg_left
        (le_max_left (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0) ha.le
      have hm₂ := mul_le_mul_of_nonneg_left
        (le_max_left (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0) hb.le
      have h0₁ : 0 ≤ max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 := le_max_right _ _
      have h0₂ : 0 ≤ max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 := le_max_right _ _
      exact max_le (by linarith) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr (hα i).le)
    rw [show (1 / α i) * (a * (∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ) +
          b * (∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ)) =
        a * ((1 / α i) * ∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ) +
          b * ((1 / α i) * ∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ) by
      ring] at hmul
    have hg₁_i := mul_lt_mul_of_pos_left (hg₁ i) ha
    have hg₂_i := mul_lt_mul_of_pos_left (hg₂ i) hb
    simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, rewardCVaRAuxObj_apply] at hmul hg₁_i hg₂_i ⊢
    linarith
  · have hpow_eq : meanPowerL1Norm ℙ h (a • p₁ + b • p₂) =
        a * meanPowerL1Norm ℙ h p₁ + b * meanPowerL1Norm ℙ h p₂ := by
      rw [meanPowerL1Norm_eq_sum ℙ h hpc_nn, meanPowerL1Norm_eq_sum ℙ h hp₁_nn,
        meanPowerL1Norm_eq_sum ℙ h hp₂_nn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hp₁_int i).const_mul a) ((hp₂_int i).const_mul b),
        integral_const_mul, integral_const_mul]
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; rw [hpow_eq]
    linarith [mul_lt_mul_of_pos_left hq₁ ha, mul_lt_mul_of_pos_left hq₂ hb,
      show P₀ = (a + b) * P₀ by rw [hab, one_mul]]

private lemma nonneg_apply_of_sub_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} {ℓ : StrongDual ℝ E} {y₀ z : E} (hsep : ∀ y ∈ A, ℓ y < ℓ z)
    (hy₀ : y₀ ∈ A) {e : E} (hray : ∀ M : ℝ, 0 ≤ M → y₀ - M • e ∈ A) : 0 ≤ ℓ e := by
  by_contra hlt; push Not at hlt; have hden : 0 < -ℓ e := neg_pos.mpr hlt
  set M := (ℓ z - ℓ y₀) / (-ℓ e)
  have hmem := hsep (y₀ - M • e) (hray M (div_pos (sub_pos.mpr (hsep y₀ hy₀)) hden).le)
  rw [map_sub, map_smul, smul_eq_mul] at hmem
  have hc : M * ℓ e = -(ℓ z - ℓ y₀) := by
    rw [show M * ℓ e = -(M * (-ℓ e)) by ring, div_mul_cancel₀ _ hden.ne']
  linarith

/-- Under Slater strict feasibility, convex $\mathcal{X}$, and concave $f_0$, there exist dual
feasible multipliers $(\Lambda^*, \mu^*) \succeq \boldsymbol{0}$ attaining
$D(\Lambda^*, \mu^*) = P^*$. -/
theorem exists_optimal_dual_multipliers {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω i, 0 ≤ h ω i) (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀)
    (hSlater : HasExpandedSlaterCondition ℙ h σSq α X P₀) :
    ∃ (Λ : Fin n → ℝ) (μ : ℝ), IsDualFeasible Λ μ ∧
      dualFunction ℙ h σSq α f₀ X P₀ Λ μ = expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ := by
  by_cases htop : expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ = ⊤
  · refine ⟨0, 0, isDualFeasible_zero n, ?_⟩
    have hle := expandedRiskAwarePrimalOptVal_le_dualFunction (ℙ := ℙ) (h := h)
      (σSq := σSq) (α := α) (f₀ := f₀) (X := X) (P₀ := P₀) (isDualFeasible_zero n)
    rw [htop] at hle ⊢; exact top_le_iff.mp hle
  obtain ⟨xhat, phat, that, hxhat, hphat, hrate_hat, hpow_hat⟩ :=
    hasExpandedSlaterCondition_iff.mp hSlater
  have hhat_le : (f₀ xhat : EReal) ≤ expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ := by
    rw [expandedRiskAwarePrimalOptVal_def]; exact le_sSup ⟨xhat, phat, that,
      isExpandedRiskAwareFeasible_iff.mpr
        ⟨hxhat, hphat, fun i ↦ (hrate_hat i).le, hpow_hat.le⟩, rfl⟩
  have hbot := (lt_of_lt_of_le (EReal.bot_lt_coe (f₀ xhat)) hhat_le).ne'
  set vstar : ℝ := (expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀).toReal
  have hvstar : (vstar : EReal) = expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ :=
    EReal.coe_toReal htop hbot
  have hnot_mem : (vstar, (0 : Fin n → ℝ), (0 : ℝ)) ∉ achievableSlackSet ℙ h σSq α f₀ X P₀ := by
    rintro ⟨x, p, t, hx, hp, hv_lt, hg_pos, hq_pos⟩
    have hfx_le : (f₀ x : EReal) ≤ (vstar : EReal) := by
      rw [hvstar, expandedRiskAwarePrimalOptVal_def]; exact le_sSup ⟨x, p, t,
        isExpandedRiskAwareFeasible_iff.mpr ⟨hx, hp, fun i ↦ sub_nonneg.mp (hg_pos i).le,
          sub_nonneg.mp hq_pos.le⟩, rfl⟩
    exact not_le_of_gt hv_lt (EReal.coe_le_coe_iff.mp hfx_le)
  obtain ⟨ℓ, hsep⟩ := geometric_hahn_banach_open_point
    (convex_achievableSlackSet hσ hα hh_meas hh_nonneg hX hf₀)
    (isOpen_achievableSlackSet ℙ h σSq α f₀ X P₀) hnot_mem
  set γ : ℝ := ℓ (1, 0, 0); set Λ₀ : Fin n → ℝ := fun i ↦ ℓ (0, Pi.single i 1, 0)
  set μ₀ : ℝ := ℓ (0, 0, 1)
  have hℓ_eval : ∀ (u : ℝ) (g : Fin n → ℝ) (q : ℝ),
      ℓ (u, g, q) = γ * u + (∑ i : Fin n, Λ₀ i * g i) + μ₀ * q := fun u g q ↦ by
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) × ℝ :=
      { toFun := fun v ↦ (0, v, 0), map_add' := fun _ _ ↦ by ext <;> simp,
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hg_eq : g = ∑ i : Fin n, g i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hmid : ((0 : ℝ), g, (0 : ℝ)) =
        ∑ i : Fin n, g i • ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) := by
      change φ g = ∑ i : Fin n, g i • φ (Pi.single i 1); conv_lhs => rw [hg_eq]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul φ (g i) (Pi.single i 1)
    rw [show (u, g, q) = u • ((1 : ℝ), (0 : Fin n → ℝ), (0 : ℝ)) + ((0 : ℝ), g, (0 : ℝ)) +
        q • ((0 : ℝ), (0 : Fin n → ℝ), (1 : ℝ)) by ext <;> simp,
      hmid, map_add, map_add, map_smul, map_sum, map_smul]
    simp only [smul_eq_mul, map_smul]
    rw [show (∑ i : Fin n, g i * Λ₀ i) = ∑ i : Fin n, Λ₀ i * g i from
      Finset.sum_congr rfl fun i _ ↦ mul_comm (g i) (Λ₀ i)]; ring
  set y₀ : ℝ × (Fin n → ℝ) × ℝ := (f₀ xhat - 1, 0, 0)
  have hy₀ : y₀ ∈ achievableSlackSet ℙ h σSq α f₀ X P₀ := ⟨xhat, phat, that, hxhat, hphat,
    sub_one_lt (f₀ xhat), fun i ↦ sub_pos.mpr (hrate_hat i), sub_pos.mpr hpow_hat⟩
  have hΛ₀_nn : ∀ i, 0 ≤ Λ₀ i := fun i ↦
    nonneg_apply_of_sub_smul_mem hsep hy₀ fun M hM ↦ ⟨xhat, phat, that, hxhat, hphat, by simp [y₀],
      fun j ↦ by
        have hs : 0 ≤ M * (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
          by_cases hij : j = i <;> simp [hij, hM]
        change (0 : ℝ) - M * (Pi.single i (1 : ℝ) : Fin n → ℝ) j < _
        linarith [sub_pos.mpr (hrate_hat j)],
      by simpa [y₀] using sub_pos.mpr hpow_hat⟩
  have hμ₀_nn : 0 ≤ μ₀ :=
    nonneg_apply_of_sub_smul_mem hsep hy₀ fun M hM ↦ ⟨xhat, phat, that, hxhat, hphat, by simp [y₀],
      fun j ↦ by change (0 : ℝ) - M * 0 < _; linarith [sub_pos.mpr (hrate_hat j)],
      by change (0 : ℝ) - M * 1 < _; linarith [sub_pos.mpr hpow_hat]⟩
  have hγ_pos : 0 < γ := by
    have hhat_real : f₀ xhat ≤ vstar := EReal.coe_le_coe_iff.mp (hvstar.symm ▸ hhat_le)
    have hy₀_sep := hsep y₀ hy₀; dsimp only [y₀] at hy₀_sep; rw [hℓ_eval, hℓ_eval] at hy₀_sep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hy₀_sep
    exact (mul_pos_iff_of_pos_right (by linarith : 0 < vstar - (f₀ xhat - 1))).mp (by linarith)
  set Λ : Fin n → ℝ := γ⁻¹ • Λ₀; set μ : ℝ := γ⁻¹ * μ₀
  have hΛ_nn : ∀ i, 0 ≤ Λ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hγ_pos.le) (hΛ₀_nn i)
  have hμ_nn : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hγ_pos.le) hμ₀_nn
  have hd : IsDualFeasible Λ μ := isDualFeasible_iff.mpr ⟨hΛ_nn, hμ_nn⟩
  refine ⟨Λ, μ, hd, le_antisymm ?_ (expandedRiskAwarePrimalOptVal_le_dualFunction hd)⟩
  rw [← hvstar, dualFunction_def]
  refine sSup_le fun _ ⟨x, p, t, hx, hp, hveq⟩ ↦ hveq ▸ EReal.coe_le_coe_iff.mpr ?_
  by_contra hgt; push Not at hgt
  set L := lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ; set S : ℝ := 1 + (∑ i : Fin n, Λ i) + μ
  have hS_pos : 0 < S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hΛ_nn i; dsimp [S]; linarith
  set ε : ℝ := (L - vstar) / S; have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) hS_pos
  set g : Fin n → ℝ := fun i ↦ rewardCVaRAuxObj ℙ (α i)
    (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i
  set q : ℝ := P₀ - meanPowerL1Norm ℙ h p
  have hyε : (f₀ x - ε, (fun i ↦ g i - ε), q - ε) ∈ achievableSlackSet ℙ h σSq α f₀ X P₀ :=
    ⟨x, p, t, hx, hp, by linarith, fun i ↦ by dsimp [g]; linarith, by dsimp [q]; linarith⟩
  have hsep_ε := hsep _ hyε; rw [hℓ_eval, hℓ_eval] at hsep_ε
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hsep_ε
  have hmul_inv := mul_lt_mul_of_pos_left hsep_ε (inv_pos.mpr hγ_pos)
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hsum_inv : γ⁻¹ * (∑ i : Fin n, Λ₀ i * (g i - ε)) =
      (∑ i : Fin n, Λ i * g i) - ε * (∑ i : Fin n, Λ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Λ, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs : γ⁻¹ * (γ * (f₀ x - ε) + (∑ i : Fin n, Λ₀ i * (g i - ε)) + μ₀ * (q - ε)) =
      L - ε * S := by
    have hL_eq : L = f₀ x + μ * q + ∑ i : Fin n, Λ i * g i := by
      dsimp [L, q, g]; rw [lagrangian_apply]
    rw [show γ⁻¹ * (γ * (f₀ x - ε) + (∑ i : Fin n, Λ₀ i * (g i - ε)) + μ₀ * (q - ε)) =
      γ⁻¹ * (γ * (f₀ x - ε)) + γ⁻¹ * (∑ i : Fin n, Λ₀ i * (g i - ε)) + γ⁻¹ * (μ₀ * (q - ε)) by ring,
      inv_mul_cancel_left₀ hγ_ne, hsum_inv, hL_eq]; dsimp [μ, S]; ring
  rw [hlhs, inv_mul_cancel_left₀ hγ_ne, div_mul_cancel₀ (L - vstar) hS_pos.ne'] at hmul_inv
  linarith

/-- Strong Lagrangian duality $P^* = D^*$ and attainment of the dual optimum under Slater strict
feasibility, convex $\mathcal{X}$, and concave $f_0$. -/
theorem expandedRiskAwarePrimalOptVal_eq_dualOptVal {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω i, 0 ≤ h ω i) (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀)
    (hSlater : HasExpandedSlaterCondition ℙ h σSq α X P₀) :
    expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ = dualOptVal ℙ h σSq α f₀ X P₀ ∧
      ∃ (Λ : Fin n → ℝ) (μ : ℝ), IsDualFeasible Λ μ ∧
        dualFunction ℙ h σSq α f₀ X P₀ Λ μ = dualOptVal ℙ h σSq α f₀ X P₀ := by
  obtain ⟨Λ, μ, hd, hD⟩ := exists_optimal_dual_multipliers hσ hα hh_meas hh_nonneg hX hf₀ hSlater
  have heq := le_antisymm (expandedRiskAwarePrimalOptVal_le_dualOptVal ℙ h σSq α f₀ X P₀)
    (hD ▸ dualOptVal_le_dualFunction hd)
  exact ⟨heq, Λ, μ, hd, heq ▸ hD⟩

/-- Strong Lagrangian duality $P^* = D^*$ for the original risk-aware primal program under Slater
strict feasibility, $\alpha_i \in (0, 1]$, convex $\mathcal{X}$, and concave $f_0$. -/
theorem riskAwarePrimalOptVal_eq_dualOptVal {n : ℕ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hh_nn : ∀ ω i, 0 ≤ h ω i) (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀)
    (hSlater : HasSlaterCondition ℙ h σSq α X P₀) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ = dualOptVal ℙ h σSq α f₀ X P₀ ∧
      ∃ (Λ : Fin n → ℝ) (μ : ℝ), IsDualFeasible Λ μ ∧
        dualFunction ℙ h σSq α f₀ X P₀ Λ μ = dualOptVal ℙ h σSq α f₀ X P₀ := by
  have hExpSlater : HasExpandedSlaterCondition ℙ h σSq α X P₀ :=
    (hasSlaterCondition_iff_hasExpandedSlaterCondition hσ hα hh_nn hh_int).mp hSlater
  obtain ⟨hEq, hMult⟩ := expandedRiskAwarePrimalOptVal_eq_dualOptVal hσ (fun i ↦ (hα i).1)
    (fun i ↦ (hh_int i).aemeasurable) hh_nn hX hf₀ hExpSlater
  rw [riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal hσ hα hh_nn hh_int hX hf₀ hSlater]
  exact ⟨hEq, hMult⟩

/-! ### Separated Dual Subproblems and Interchangeability Principle -/

/-- Extended-real optimal value of the separated rate-utility subproblem
$\sup_{\boldsymbol{x} \in \mathcal{X}} (f_0(\boldsymbol{x}) - \Lambda^\top \boldsymbol{x})$. -/
noncomputable def utilityConjugateVal {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ)
    (X : Set (Fin n → ℝ)) (Λ : Fin n → ℝ) : EReal :=
  sSup {v : EReal | ∃ x ∈ X, v = ((f₀ x - ∑ i : Fin n, Λ i * x i : ℝ) : EReal)}

theorem utilityConjugateVal_def {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ)
    (X : Set (Fin n → ℝ)) (Λ : Fin n → ℝ) : utilityConjugateVal f₀ X Λ =
      sSup {v : EReal | ∃ x ∈ X, v = ((f₀ x - ∑ i : Fin n, Λ i * x i : ℝ) : EReal)} := by rfl

/-- Extended-real optimal value of the separated auxiliary-$t$ subproblem. -/
noncomputable def targetSubproblemVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α Λ : Fin n → ℝ) (μ : ℝ) : EReal := sSup {v : EReal | ∃ t : Fin n → ℝ,
    v = ((∑ i : Fin n, (Λ i * t i +
      ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ) : ℝ) : EReal)}

theorem targetSubproblemVal_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α Λ : Fin n → ℝ) (μ : ℝ) : targetSubproblemVal ℙ h σSq α Λ μ =
      sSup {v : EReal | ∃ t : Fin n → ℝ, v = ((∑ i : Fin n, (Λ i * t i +
        ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ) : ℝ) : EReal)} := by rfl

/-- Integrability of the pointwise optimal policy value on any finite measure space. -/
theorem integrable_policySubproblemVal {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α Λ t : Fin n → ℝ} {μ : ℝ} {i : Fin n}
    (hσ : 0 < σSq i) (hα : 0 < α i) (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ i)
    (hh_meas : AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω, 0 ≤ h ω i) :
    Integrable (fun ω ↦ policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i)) ℙ := by
  have hmeas_fun : Measurable (fun hv : ℝ ↦ policySubproblemObj (σSq i) hv (α i) μ (Λ i) (t i)
      (clampedOptimalResourcePolicy (σSq i) hv (α i) μ (Λ i) (t i))) := by
    have hp_meas := measurable_clampedOptimalResourcePolicy (σSq i) (α i) μ (Λ i) (t i)
    have hrate_meas : Measurable (fun hv : ℝ ↦ channelRate (σSq i)
        (clampedOptimalResourcePolicy (σSq i) hv (α i) μ (Λ i) (t i)) hv) := by
      simp only [channelRate_apply]
      exact Real.measurable_log.comp
        (measurable_const.add ((measurable_id.mul hp_meas).div_const (σSq i)))
    simp only [policySubproblemObj_apply]
    exact (measurable_const.mul hp_meas).sub
      (measurable_const.mul ((measurable_const.sub hrate_meas).max measurable_const))
  rw [show (fun ω ↦ policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i)) =
      fun ω ↦ policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i)
        (clampedOptimalResourcePolicy (σSq i) (h ω i) (α i) μ (Λ i) (t i)) from
    funext fun ω ↦ policySubproblemVal_eq_clampedOptimalResourcePolicy hσ (hh_nonneg ω) hα hμ hΛ]
  refine Integrable.mono' (integrable_const ((Λ i / α i) * max (t i) 0))
    (hmeas_fun.comp_aemeasurable hh_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  set pstar := clampedOptimalResourcePolicy (σSq i) (h ω i) (α i) μ (Λ i) (t i)
  have hle_zero : policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) pstar ≤ 0 := by
    rw [policySubproblemObj_apply]
    linarith [mul_nonneg hμ
        (clampedOptimalResourcePolicy_nonneg (σSq i) (h ω i) (α i) μ (Λ i) (t i)),
      mul_nonneg (div_nonneg hΛ hα.le) (le_max_right (t i - channelRate (σSq i) pstar (h ω i)) 0)]
  have h0 := policySubproblemObj_le_clampedOptimalResourcePolicy
    (t := t i) hσ (hh_nonneg ω) hα hμ hΛ (le_rfl : (0 : ℝ) ≤ 0)
  rw [policySubproblemObj_apply, channelRate_zero_left, sub_zero, mul_zero, zero_sub] at h0
  rw [Real.norm_eq_abs, abs_of_nonpos hle_zero]
  change -policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) pstar ≤ _; dsimp only [pstar]
  linarith

private lemma integrable_policySubproblemObj {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {t Λ : Fin n → ℝ}
    {μ : ℝ} {i : Fin n} (hσ : 0 < σSq i) (hh_meas : AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω, 0 ≤ h ω i) (hp : IsAdmissiblePolicy ℙ h p) :
    Integrable (fun ω ↦ policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) (p (h ω) i)) ℙ := by
  obtain ⟨_, hp_int⟩ := isAdmissiblePolicy_iff.mp hp; simp only [policySubproblemObj_apply]
  exact ((hp_int i).const_mul (-μ)).sub
    ((integrable_rateShortfall hσ hh_meas hh_nonneg hp (t i)).const_mul (Λ i / α i))

/-- Decomposition of the Lagrangian at any admissible policy into the separated rate-utility term,
power budget offset, and user-indexed expectation of `policySubproblemObj`. -/
theorem lagrangian_eq_policySubproblemObj_sum {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x : Fin n → ℝ) {p : (Fin n → ℝ) → Fin n → ℝ} (t Λ : Fin n → ℝ) (μ : ℝ)
    (hσ : ∀ i, 0 < σSq i) (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω i, 0 ≤ h ω i) (hp : IsAdmissiblePolicy ℙ h p) :
    lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ = (f₀ x - ∑ i : Fin n, Λ i * x i) + μ * P₀ +
      ∑ i : Fin n, (Λ i * t i +
        ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) (p (h ω) i) ∂ℙ) := by
  obtain ⟨hp_nn, hp_int⟩ := isAdmissiblePolicy_iff.mp hp
  rw [lagrangian_apply, meanPowerL1Norm_eq_sum ℙ h hp_nn]
  have hint_eq : ∀ i : Fin n,
      ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) (p (h ω) i) ∂ℙ =
        -μ * (∫ ω, p (h ω) i ∂ℙ) -
          (Λ i / α i) * ∫ ω, max (t i - channelRate (σSq i) (p (h ω) i) (h ω i)) 0 ∂ℙ := fun i ↦ by
    simp only [policySubproblemObj_apply]; rw [integral_sub ((hp_int i).const_mul (-μ))
      ((integrable_rateShortfall (hσ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) hp (t i)).const_mul
        (Λ i / α i)), integral_const_mul, integral_const_mul]
  have hsum_obj : (∑ i : Fin n, (Λ i * t i +
        ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) μ (Λ i) (t i) (p (h ω) i) ∂ℙ)) =
      -μ * (∑ i : Fin n, ∫ ω, p (h ω) i ∂ℙ) + (∑ i : Fin n, Λ i * rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hint_eq i, rewardCVaRAuxObj_apply]; ring
  have hsum_sub : (∑ i : Fin n, Λ i * (rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)) =
      (∑ i : Fin n, Λ i * rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) - (∑ i : Fin n, Λ i * x i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_sub (Λ i) _ _
  rw [hsum_obj, hsum_sub]; ring

private lemma lagrangian_le_separated_real {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x : Fin n → ℝ) {p : (Fin n → ℝ) → Fin n → ℝ} (t Λ : Fin n → ℝ) (μ : ℝ)
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω i, 0 ≤ h ω i) (hd : IsDualFeasible Λ μ) (hp : IsAdmissiblePolicy ℙ h p) :
    lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ ≤ (f₀ x - ∑ i : Fin n, Λ i * x i) + μ * P₀ +
      ∑ i : Fin n,
        (Λ i * t i + ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ) := by
  rw [lagrangian_eq_policySubproblemObj_sum f₀ P₀ x t Λ μ hσ hh_meas hh_nonneg hp]
  obtain ⟨hΛ, hμ⟩ := isDualFeasible_iff.mp hd; obtain ⟨hp_nn, _⟩ := isAdmissiblePolicy_iff.mp hp
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ add_le_add le_rfl ?_)
  refine integral_mono
    (integrable_policySubproblemObj (hσ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) hp)
    (integrable_policySubproblemVal (t := t) (hσ i) (hα i) hμ (hΛ i) (hh_meas i)
      (fun ω ↦ hh_nonneg ω i)) fun ω ↦ ?_
  rw [policySubproblemVal_eq_clampedOptimalResourcePolicy (hσ i) (hh_nonneg ω i) (hα i) hμ (hΛ i)]
  exact policySubproblemObj_le_clampedOptimalResourcePolicy
    (hσ i) (hh_nonneg ω i) (hα i) hμ (hΛ i) (hp_nn (h ω) i)

/-- When $\mu > 0$ and $\Lambda \succeq \boldsymbol{0}$, the multi-user clamped waterfilling policy
is admissible and attains the exact maximum of the Lagrangian over all admissible policies. -/
theorem isGreatest_lagrangian_policy_of_pos {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x t Λ : Fin n → ℝ) {μ : ℝ} (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hμ : 0 < μ) (hΛ : ∀ i, 0 ≤ Λ i) :
    IsGreatest {v : ℝ | ∃ p, IsAdmissiblePolicy ℙ h p ∧ v = lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ}
      ((f₀ x - ∑ i : Fin n, Λ i * x i) + μ * P₀ +
        ∑ i : Fin n, (Λ i * t i +
          ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ)) := by
  have hp_opt := isAdmissiblePolicy_clampedOptimalResourcePolicy hh_meas hσ hα hμ hΛ (t := t)
  refine ⟨⟨_, hp_opt, ?_⟩, fun _ ⟨p, hp, hveq⟩ ↦ hveq ▸ lagrangian_le_separated_real
    f₀ P₀ x t Λ μ hσ hα hh_meas hh_nonneg (isDualFeasible_iff.mpr ⟨hΛ, hμ.le⟩) hp⟩
  rw [lagrangian_eq_policySubproblemObj_sum f₀ P₀ x t Λ μ hσ hh_meas hh_nonneg hp_opt]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    policySubproblemVal_eq_clampedOptimalResourcePolicy (t := t i)
      (hσ i) (hh_nonneg ω i) (hα i) hμ.le (hΛ i))

/-- Interchangeability principle: for every dual feasible pair $(\Lambda, \mu) \succeq
\boldsymbol{0}$, maximizing the Lagrangian over admissible policies commutes with expectation. -/
theorem sSup_lagrangian_policy_eq {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x t Λ : Fin n → ℝ) (μ : ℝ) (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hd : IsDualFeasible Λ μ) :
    sSup {v : ℝ | ∃ p, IsAdmissiblePolicy ℙ h p ∧ v = lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ} =
      (f₀ x - ∑ i : Fin n, Λ i * x i) + μ * P₀ + ∑ i : Fin n, (Λ i * t i +
        ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ) := by
  obtain ⟨hΛ, hμ⟩ := isDualFeasible_iff.mp hd
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨0, isAdmissiblePolicy_zero ℙ h, rfl⟩⟩
      (fun _ ⟨p, hp, hveq⟩ ↦ hveq ▸ lagrangian_le_separated_real f₀ P₀ x t Λ 0 hσ hα
        hh_meas hh_nonneg (isDualFeasible_iff.mpr ⟨hΛ, le_rfl⟩) hp) fun w hw ↦ ?_
    set pk : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun k hv i ↦
      min (clampedOptimalResourcePolicy (σSq i) (hv i) (α i) 0 (Λ i) (t i)) (k : ℝ)
    have hpk_nn : ∀ (k : ℕ) (hv : Fin n → ℝ) (i : Fin n), 0 ≤ pk k hv i := fun k _ _ ↦
      le_min (clampedOptimalResourcePolicy_nonneg _ _ _ _ _ _) (Nat.cast_nonneg k)
    have hpk_adm : ∀ k : ℕ, IsAdmissiblePolicy ℙ h (pk k) := fun k ↦
      isAdmissiblePolicy_iff.mpr ⟨hpk_nn k, fun i ↦ Integrable.mono' (integrable_const (k : ℝ))
        (((measurable_clampedOptimalResourcePolicy (σSq i) (α i) 0 (Λ i) (t i)).min
          measurable_const).comp_aemeasurable (hh_meas i) |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpk_nn k (h ω) i)]; exact min_le_right _ _)⟩
    have htendsto_i : ∀ i : Fin n, Filter.Tendsto
        (fun k : ℕ ↦ ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) 0 (Λ i) (t i) (pk k (h ω) i) ∂ℙ)
        Filter.atTop (nhds (∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) 0 (Λ i) (t i) ∂ℙ)) :=
      fun i ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ (Λ i / α i) * max (t i) 0)
        (fun k ↦ (integrable_policySubproblemObj (hσ i) (hh_meas i)
          (fun ω ↦ hh_nonneg ω i) (hpk_adm k)).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
          have hcoef : 0 ≤ Λ i / α i := div_nonneg (hΛ i) (hα i).le
          have hr_nn := channelRate_nonneg (hσ i) (hpk_nn k (h ω) i) (hh_nonneg ω i)
          rw [policySubproblemObj_apply, neg_zero, zero_mul, zero_sub, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg hcoef (le_max_right _ _))]
          exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) hcoef)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [policySubproblemVal_eq_clampedOptimalResourcePolicy
            (hσ i) (hh_nonneg ω i) (hα i) le_rfl (hΛ i)]
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ?_)
          obtain ⟨K, hK⟩ := exists_nat_ge
            (clampedOptimalResourcePolicy (σSq i) (h ω i) (α i) 0 (Λ i) (t i))
          exact ⟨K, fun k hk ↦ by
            dsimp only [pk]; rw [min_eq_left (le_trans hK (Nat.cast_le.mpr hk))]⟩)
    have hsum_t : ∀ s : Finset (Fin n), Filter.Tendsto
        (fun k : ℕ ↦ ∑ i ∈ s, (Λ i * t i +
          ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) 0 (Λ i) (t i) (pk k (h ω) i) ∂ℙ))
        Filter.atTop (nhds (∑ i ∈ s, (Λ i * t i +
          ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) 0 (Λ i) (t i) ∂ℙ))) :=
      fun s ↦ Finset.induction_on s (by simp) fun i s hi ih ↦ by
        simp only [Finset.sum_insert hi]; exact ((htendsto_i i).const_add (Λ i * t i)).add ih
    have htendsto_L := ((hsum_t Finset.univ).const_add
      ((f₀ x - ∑ i : Fin n, Λ i * x i) + 0 * P₀)).congr fun k ↦
      (lagrangian_eq_policySubproblemObj_sum f₀ P₀ x t Λ 0 hσ hh_meas hh_nonneg (hpk_adm k)).symm
    obtain ⟨k, hk⟩ := (htendsto_L.eventually (Ioi_mem_nhds hw)).exists
    exact ⟨_, ⟨pk k, hpk_adm k, rfl⟩, hk⟩
  · exact (isGreatest_lagrangian_policy_of_pos
      f₀ P₀ x t Λ hσ hα hh_meas hh_nonneg hμ_pos hΛ).csSup_eq

/-- Separation of the extended-real dual function $D(\Lambda, \mu)$ into $\mu P_0$,
`utilityConjugateVal`, and `targetSubproblemVal` when $\mathcal{X}$ is nonempty and
$(\Lambda, \mu) \succeq \boldsymbol{0}$. -/
theorem dualFunction_eq_separated {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) {X : Set (Fin n → ℝ)}
    (P₀ : ℝ) {Λ : Fin n → ℝ} {μ : ℝ} (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hX_ne : X.Nonempty) (hd : IsDualFeasible Λ μ) :
    dualFunction ℙ h σSq α f₀ X P₀ Λ μ =
      (μ * P₀ : EReal) + utilityConjugateVal f₀ X Λ + targetSubproblemVal ℙ h σSq α Λ μ := by
  let u : (Fin n → ℝ) → ℝ := fun x ↦ f₀ x - ∑ i : Fin n, Λ i * x i
  let w : (Fin n → ℝ) → ℝ := fun t ↦ ∑ i : Fin n, (Λ i * t i +
    ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) (t i) ∂ℙ)
  have hxt_le_D : ∀ x ∈ X, ∀ t : Fin n → ℝ,
      ((μ * P₀ + u x + w t : ℝ) : EReal) ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := fun x hx t ↦ by
    by_contra hlt; push Not at hlt
    have hD_bot : dualFunction ℙ h σSq α f₀ X P₀ Λ μ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (lagrangian_le_dualFunction t Λ μ hx (isAdmissiblePolicy_zero ℙ h))).ne'
    have hD_coe := EReal.coe_toReal (lt_of_lt_of_le hlt le_top).ne hD_bot
    have hreal_lt : (dualFunction ℙ h σSq α f₀ X P₀ Λ μ).toReal < u x + μ * P₀ + w t := by
      rw [← hD_coe] at hlt; linarith [EReal.coe_lt_coe_iff.mp hlt]
    rw [← sSup_lagrangian_policy_eq f₀ P₀ x t Λ μ hσ hα hh_meas hh_nonneg hd] at hreal_lt
    have hne : {v : ℝ | ∃ p, IsAdmissiblePolicy ℙ h p ∧
        v = lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ}.Nonempty :=
      ⟨_, ⟨0, isAdmissiblePolicy_zero ℙ h, rfl⟩⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hp_gt⟩ := exists_lt_of_lt_csSup hne hreal_lt
    have hp_le : (lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ : EReal) ≤
        ((dualFunction ℙ h σSq α f₀ X P₀ Λ μ).toReal : EReal) := by
      rw [hD_coe]; exact lagrangian_le_dualFunction t Λ μ hx hp
    exact not_le_of_gt hp_gt (EReal.coe_le_coe_iff.mp hp_le)
  refine le_antisymm ?_ ?_
  · rw [dualFunction_def]
    refine sSup_le fun _ ⟨x, p, t, hx, hp, hveq⟩ ↦ hveq ▸ ?_
    have hle := lagrangian_le_separated_real f₀ P₀ x t Λ μ hσ hα hh_meas hh_nonneg hd hp
    have hcoe : (lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ : EReal) ≤
        (μ * P₀ : EReal) + (u x : EReal) + (w t : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp [u, w]; linarith
    have hu_le : (u x : EReal) ≤ utilityConjugateVal f₀ X Λ := by
      rw [utilityConjugateVal_def]; exact le_sSup ⟨x, hx, rfl⟩
    have hw_le : (w t : EReal) ≤ targetSubproblemVal ℙ h σSq α Λ μ := by
      rw [targetSubproblemVal_def]; exact le_sSup ⟨t, rfl⟩
    exact le_trans hcoe (add_le_add (add_le_add le_rfl hu_le) hw_le)
  · have hxT : ∀ x ∈ X, ((μ * P₀ + u x : ℝ) : EReal) +
        targetSubproblemVal ℙ h σSq α Λ μ ≤ dualFunction ℙ h σSq α f₀ X P₀ Λ μ := fun x hx ↦ by
      rw [targetSubproblemVal_def, EReal.add_sSup_coe]
      exact iSup₂_le fun _ ⟨t, hveq⟩ ↦ by rw [hveq, ← EReal.coe_add]; exact hxt_le_D x hx t
    obtain ⟨x₀, hx₀⟩ := hX_ne
    by_cases hT_top : targetSubproblemVal ℙ h σSq α Λ μ = ⊤
    · have htop_le := hxT x₀ hx₀
      rw [hT_top, EReal.coe_add_top] at htop_le; rw [top_le_iff.mp htop_le]; exact le_top
    have hT_bot : targetSubproblemVal ℙ h σSq α Λ μ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe (w 0))
        (by rw [targetSubproblemVal_def]; exact le_sSup ⟨0, rfl⟩)).ne'
    rw [← EReal.coe_mul, utilityConjugateVal_def, EReal.add_sSup_coe,
      ← EReal.coe_toReal hT_top hT_bot, EReal.iSup_add_coe]
    refine iSup_le fun v ↦ ?_; rw [EReal.iSup_add_coe]; refine iSup_le fun ⟨x, hx, hveq⟩ ↦ ?_
    rw [hveq, ← EReal.coe_add, EReal.coe_toReal hT_top hT_bot]; exact hxT x hx

/-- Separated representation of the optimal dual value $D^*$ when $\mathcal{X}$ is nonempty. -/
theorem dualOptVal_eq_separated {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} (f₀ : (Fin n → ℝ) → ℝ) {X : Set (Fin n → ℝ)}
    (P₀ : ℝ) (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hX_ne : X.Nonempty) :
    dualOptVal ℙ h σSq α f₀ X P₀ = sInf {v : EReal | ∃ (Λ : Fin n → ℝ) (μ : ℝ),
      IsDualFeasible Λ μ ∧ v = (μ * P₀ : EReal) + utilityConjugateVal f₀ X Λ +
        targetSubproblemVal ℙ h σSq α Λ μ} := by
  rw [dualOptVal_def]; congr 1; ext v
  exact ⟨fun ⟨Λ, μ, hd, hv⟩ ↦ ⟨Λ, μ, hd, hv.trans
      (dualFunction_eq_separated f₀ P₀ hσ hα hh_meas hh_nonneg hX_ne hd)⟩,
    fun ⟨Λ, μ, hd, hv⟩ ↦ ⟨Λ, μ, hd, hv.trans
      (dualFunction_eq_separated f₀ P₀ hσ hα hh_meas hh_nonneg hX_ne hd).symm⟩⟩

end LagrangianDuality

end Papers.arxiv_2305_01053
