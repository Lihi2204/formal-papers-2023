module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Ming Zhong, "Learning
   Collective Behaviors from Observation", arXiv:2311.00875 (v1),
   https://arxiv.org/abs/2311.00875. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2311_00875.ConvergenceRate

/-!
# Optimal Minimax $L^2(\rho)$ Convergence Rate (Theorem 1)

This module completes the formalization of Theorem 1 (`\label{thm:first_order_thm}`, Theorem 3.1
in Lu et al., PNAS 116(29):14424--14429, 2019) from Section 3.1 of Feng and Zhong
(`arXiv:2311.00875v1`) under standard Lean axioms:

- **Uniform $\delta$-net concentration (`empiricalMinimizer_populationLoss_tail`)**: combines the
  one-sided Bernstein/Bennett concentration inequalities (`single_kernel_bennett_one_sided_lower`
  and `single_kernel_bennett_one_sided_upper`) with volumetric covering numbers of
  finite-dimensional balls (`TauCeti.exists_finset_isCover_of_subset_closedBall`) to bound
  $\mathbb{P}\{\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n}) \ge \varepsilon\}$.
- **Layer-cake expectation bound (`empiricalMinimizer_expected_populationLoss`)**: integrates the
  exponential tail bound via `MeasureTheory.Integrable.integral_eq_integral_meas_le` and
  `integral_Ioi_of_hasDerivAt_of_tendsto'` to obtain the bias-variance trade-off for
  $\mathbb{E}[\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n})]$.
- **Optimal minimax rate (`firstOrder_minimax_convergence_rate` and
  `firstOrder_minimax_convergence_rate_of_coercivity_le_one`)**: sets the dimension parameter
  $n_* = \lfloor (M / \log M)^{1/(2s+1)} \rfloor$ and combines the excess risk rate
  $O((M/\log M)^{-2s/(2s+1)})$ with first-order coercivity (`coercivity_le_populationLoss`) and
  Cauchy--Schwarz (`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`) to obtain
  $$\mathbb{E}\left[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot -
    \phi_0(\cdot)\cdot\|_{L^2(\rho)}\right]
    \le \frac{C}{\sqrt{C_{L, N, \mathcal{H}}}} \left(\frac{M}{\log M}\right)^{-\frac{s}{2s+1}}$$
  (and $\frac{C}{C_{L, N, \mathcal{H}}} (M/\log M)^{-s/(2s+1)}$ when
  $C_{L, N, \mathcal{H}} \le 1$).
- **Source erratum verification (`errata_firstOrder_rate_exponent_counterexample`)**: formal
  verification that the positive exponent $+\frac{s}{2s+1}$ printed at line 298 of
  `arXiv:2311.00875v1` diverges as $M \to \infty$, whereas $-\frac{s}{2s+1}$ decays to $0$.

## Main declarations

- `Papers.arxiv_2311_00875.empiricalMinimizer_populationLoss_tail`: uniform $\delta$-net
  exponential tail bound on $\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n})$.
- `Papers.arxiv_2311_00875.empiricalMinimizer_expected_populationLoss`:
  expected population risk bound $\mathbb{E}[\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n})]$.
- `Papers.arxiv_2311_00875.firstOrder_minimax_convergence_rate`,
  `Papers.arxiv_2311_00875.firstOrder_minimax_convergence_rate_of_coercivity_le_one`:
  Theorem 1 optimal $L^2(\rho)$ convergence rate.
- `Papers.arxiv_2311_00875.errata_firstOrder_rate_exponent_counterexample`:
  formal verification of the exponent sign typo in `\label{thm:first_order_thm}` (line 298).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_00875

/-! ### 1. Pointwise envelope helpers for admissible and subspace kernels -/

/-- For $\phi_0 \in \mathcal{K}_{R, S}$ and $h \in \overline{B}(0, S) \subset \mathcal{H}_n$,
the difference $\varphi - \phi_0$ satisfies $r |\varphi(r) - \phi_0(r)| \le R (2 S)$ for all
$r \ge 0$. -/
private lemma r_mul_abs_sub_le_two_mul_S {R S c₀ c₁ s : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ AdmissibleKernel R S)
    (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀) (n : ℕ)
    {h : F.H n} (hh : h ∈ Metric.closedBall (0 : F.H n) S) {r : ℝ} (hr : 0 ≤ r) :
    r * |F.eval n h r - φ₀ r| ≤ R * (2 * S) := by
  have hnorm : ‖h‖ ≤ S := by simpa [dist_zero_right] using hh
  by_cases hrR : r ≤ R
  · have h1 : |F.eval n h r| ≤ S := (F.abs_eval_le_norm n h r ⟨hr, hrR⟩).trans hnorm
    have h2 : |φ₀ r| ≤ S := admissibleKernel_abs_le hS hφ₀ hr
    have htri : |F.eval n h r - φ₀ r| ≤ 2 * S := by
      calc
        |F.eval n h r - φ₀ r| ≤ |F.eval n h r| + |φ₀ r| := abs_sub _ _
        _ ≤ S + S := add_le_add h1 h2
        _ = 2 * S := by ring
    exact mul_le_mul hrR htri (abs_nonneg _) hR
  · push Not at hrR
    rw [F.support_le n h r hrR, hφ₀.2.1 r hrR, sub_zero, abs_zero, mul_zero]
    positivity

/-- For $h_1, h_2 \in \mathcal{H}_n$ with $\mathrm{dist}(h_1, h_2) \le \delta$ ($\delta \ge 0$),
$r |\mathrm{eval}_n(h_1)(r) - \mathrm{eval}_n(h_2)(r)| \le R \delta$ for all $r \ge 0$. -/
private lemma r_mul_abs_eval_sub_le {R S c₀ c₁ s δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {φ₀ : ℝ → ℝ} (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀) (n : ℕ)
    {h₁ h₂ : F.H n} (hdist : dist h₁ h₂ ≤ δ) {r : ℝ} (hr : 0 ≤ r) :
    r * |F.eval n h₁ r - F.eval n h₂ r| ≤ R * δ := by
  by_cases hrR : r ≤ R
  · have hlin : F.eval n h₁ r - F.eval n h₂ r = F.eval n (h₁ - h₂) r := by
      rw [map_sub, Pi.sub_apply]
    have habs : |F.eval n h₁ r - F.eval n h₂ r| ≤ δ := by
      rw [hlin]
      exact (F.abs_eval_le_norm n (h₁ - h₂) r ⟨hr, hrR⟩).trans (by rwa [← dist_eq_norm])
    exact mul_le_mul hrR habs (abs_nonneg _) hR
  · push Not at hrR
    rw [F.support_le n h₁ r hrR, F.support_le n h₂ r hrR, sub_self, abs_zero, mul_zero]
    exact mul_nonneg hR hδ

/-- Helper: `populationLoss μ₀ X Xdot φ ≤ B` whenever `singleTrajectoryDefect X Xdot φ z ≤ B`
for all `z : Ω₀`. -/
private lemma populationLoss_le_of_defect_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {N d L : ℕ}
    (X Xdot : Fin L → Ω₀ → SystemState N d) (φ : ℝ → ℝ) {B : ℝ}
    (hmeas : Measurable (singleTrajectoryDefect X Xdot φ))
    (hint : ∀ l : Fin L, Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs φ (X l z))) μ₀)
    (hle : ∀ z : Ω₀, singleTrajectoryDefect X Xdot φ z ≤ B) :
    populationLoss μ₀ X Xdot φ ≤ B := by
  rw [populationLoss_eq_integral_singleTrajectoryDefect μ₀ X Xdot φ hint]
  have hΩ₀ : Nonempty Ω₀ := by
    by_contra h
    have : IsEmpty Ω₀ := not_nonempty_iff.mp h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    have hempty : (Set.univ : Set Ω₀) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨z₀⟩ := hΩ₀
  have hB_nn : 0 ≤ B := (singleTrajectoryDefect_nonneg X Xdot φ z₀).trans (hle z₀)
  have hint_Y : Integrable (singleTrajectoryDefect X Xdot φ) μ₀ :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (ae_of_all μ₀ fun z ↦ by
        rw [Real.norm_of_nonneg (singleTrajectoryDefect_nonneg X Xdot φ z)]
        exact hle z)
  exact (integral_mono hint_Y (integrable_const B) hle).trans (by simp)

/-! ### 2. Uniform $\delta$-net tail bound for the empirical risk minimizer -/

/-- **Uniform $\delta$-net exponential tail inequality** for the empirical risk minimizer
$\hat{h}_{L, M, \mathcal{H}_n} \in \overline{B}(0, S) \subset \mathcal{H}_n$:
for every $M \ge 1$, $n \ge 1$, and $\varepsilon > 0$ satisfying
$48 R^2 (c_1 n^{-s})^2 \le 5 \varepsilon$,
$$\mathbb{P}\left\{\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n}) \ge \varepsilon\right\}
  \le 2 \left(1 + \frac{128 R^2 S^2}{\varepsilon}\right)^{c_0 n}
    \exp\left(-\frac{3 M \varepsilon}{112 M_0}\right),$$
where $M_0 = (2 R S)^2 = 4 R^2 S^2$. -/
theorem empiricalMinimizer_populationLoss_tail {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N d L M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀}
    (hξ_meas : ∀ m : Fin M, Measurable (ξ m))
    (hξ_law : ∀ m : Fin M, Measure.map (ξ m) P = μ₀)
    (hξ_indep : iIndepFun ξ P)
    {R S c₀ c₁ s ε : ℝ} (hR : 0 < R) (hS : 0 < S) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hε : 0 < ε)
    {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ AdmissibleKernel R S)
    (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hmeas_Y : ∀ h : F.H n, Measurable (singleTrajectoryDefect X Xdot (F.eval n h)))
    (hint_L : ∀ (h : F.H n) (l : Fin L),
      Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs (F.eval n h) (X l z))) μ₀)
    {h_hat : Ω → F.H n}
    (hh_ball : ∀ ω : Ω, h_hat ω ∈ Metric.closedBall (0 : F.H n) S)
    (hh_min : ∀ (ω : Ω) (h : F.H n), h ∈ Metric.closedBall (0 : F.H n) S →
      empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n (h_hat ω)) ≤
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h))
    (happrox_eps : 48 * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 ≤ 5 * ε) :
    let M₀ : ℝ := (R * (2 * S)) ^ 2
    P.real {ω | ε ≤ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))} ≤
      2 * (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (c₀ * (n : ℝ)) *
        Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
  dsimp only
  set M₀ : ℝ := (R * (2 * S)) ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  set appr : ℝ := c₁ * (n : ℝ) ^ (-s)
  have happr_nonneg : 0 ≤ appr := by positivity
  -- Step 1: Best-approximation element `h_tilde ∈ closedBall 0 S`
  obtain ⟨h_tilde, hh_tilde_ball, hh_tilde_approx⟩ := F.approx n hn
  set φ_tilde : ℝ → ℝ := F.eval n h_tilde
  have htilde_r_bound : ∀ r : ℝ, 0 ≤ r → r * |φ_tilde r - φ₀ r| ≤ R * appr := by
    intro r hr
    by_cases hrR : r ≤ R
    · exact mul_le_mul hrR (hh_tilde_approx r ⟨hr, hrR⟩) (abs_nonneg _) hR.le
    · push Not at hrR
      dsimp only [φ_tilde]
      rw [F.support_le n h_tilde r hrR, hφ₀.2.1 r hrR, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hR.le happr_nonneg
  have htilde_defect_le : ∀ z : Ω₀, singleTrajectoryDefect X Xdot φ_tilde z ≤ (R * appr) ^ 2 :=
    singleTrajectoryDefect_le hR.le happr_nonneg hode htilde_r_bound
  have htilde_pop_le : populationLoss μ₀ X Xdot φ_tilde ≤ (R * appr) ^ 2 :=
    populationLoss_le_of_defect_le μ₀ X Xdot φ_tilde (hmeas_Y h_tilde) (hint_L h_tilde)
      htilde_defect_le
  -- Step 2: One-sided lower tail event at `φ_tilde` with threshold `ε₁ = ε / 4`
  set ε₁ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  set E_low : Set Ω :=
    {ω | (populationLoss μ₀ X Xdot φ_tilde + ε₁) / 2 ≤
      empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ_tilde -
        populationLoss μ₀ X Xdot φ_tilde}
  have hE_low_prob : P.real E_low ≤ Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
    have h1 := single_kernel_bennett_one_sided_lower hM hξ_meas hξ_law hξ_indep hR hS hε₁ hode
      (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n hh_tilde_ball hr)
      (hmeas_Y h_tilde) (hint_L h_tilde)
    dsimp only at h1
    have hexp_eq : -3 * (M : ℝ) * ε₁ / (28 * M₀) = -3 * (M : ℝ) * ε / (112 * M₀) := by
      dsimp only [ε₁]; ring
    rwa [hexp_eq] at h1
  -- Step 3: Volumetric `δ`-net on `closedBall (0 : F.H n) S` with `δ = ε / (64 * R ^ 2 * S)`
  set δ : ℝ := ε / (64 * R ^ 2 * S)
  have hδ : 0 < δ := by positivity
  let δ_nn : ℝ≥0 := ⟨δ, hδ.le⟩
  let S_nn : ℝ≥0 := ⟨S, hS.le⟩
  have hδ_nn : δ_nn ≠ 0 := by
    intro h0
    have : δ = 0 := congrArg NNReal.toReal h0
    linarith
  obtain ⟨C, hC_sub, hC_cover, hC_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (x := (0 : F.H n)) (r := S_nn)
      hδ_nn (Subset.rfl : Metric.closedBall (0 : F.H n) (S_nn : ℝ) ⊆ _)
  -- Step 4: Union of one-sided upper tail events over `h ∈ C`
  let E_up : F.H n → Set Ω := fun h ↦
    {ω | (populationLoss μ₀ X Xdot (F.eval n h) + ε₁) / 2 ≤
      populationLoss μ₀ X Xdot (F.eval n h) -
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h)}
  have hE_up_prob : ∀ h ∈ C, P.real (E_up h) ≤ Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
    intro h hhC
    have hh_ball' : h ∈ Metric.closedBall (0 : F.H n) S := hC_sub hhC
    have h1 := single_kernel_bennett_one_sided_upper hM hξ_meas hξ_law hξ_indep hR hS hε₁ hode
      (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n hh_ball' hr)
      (hmeas_Y h) (hint_L h)
    dsimp only at h1
    have hexp_eq : -3 * (M : ℝ) * ε₁ / (28 * M₀) = -3 * (M : ℝ) * ε / (112 * M₀) := by
      dsimp only [ε₁]; ring
    rwa [hexp_eq] at h1
  -- Step 5: Deterministic inclusion `{ω | ε ≤ E_L(h_hat ω)} ⊆ E_low ∪ ⋃ h ∈ C, E_up h`
  have hsub :
      {ω | ε ≤ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))} ⊆
        E_low ∪ ⋃ h ∈ C, E_up h := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hnot_low, hnot_up⟩ := hnot
    have hlow_lt :
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ_tilde -
          populationLoss μ₀ X Xdot φ_tilde <
        (populationLoss μ₀ X Xdot φ_tilde + ε₁) / 2 := by
      simpa [E_low] using hnot_low
    have hemp_hat_lt :
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω))
          (F.eval n (h_hat ω)) <
        (3 / 2 : ℝ) * (R * appr) ^ 2 + ε / 8 := by
      have hmin_tilde := hh_min ω h_tilde hh_tilde_ball
      dsimp only [φ_tilde, ε₁] at hlow_lt htilde_pop_le ⊢
      linarith
    -- Pick nearest `h_j ∈ C` with `dist (h_hat ω) h_j ≤ δ`
    have hhat_mem : h_hat ω ∈ Metric.closedBall (0 : F.H n) (S_nn : ℝ) := hh_ball ω
    obtain ⟨h_j, hh_j_mem, hedist_j⟩ := hC_cover hhat_mem
    have hdist_j : dist (h_hat ω) h_j ≤ δ := by
      simp only [Set.mem_ofPred_eq, edist_dist] at hedist_j
      have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hedist_j
      rwa [ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal] at h1
    have hj_C : h_j ∈ C := hh_j_mem
    have hup_lt :
        populationLoss μ₀ X Xdot (F.eval n h_j) -
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h_j) <
        (populationLoss μ₀ X Xdot (F.eval n h_j) + ε₁) / 2 := by
      simpa [E_up] using hnot_up h_j hj_C
    -- Perturbation bound `|Y_{h_hat ω}(z) - Y_{h_j}(z)| ≤ 4 * R ^ 2 * S * δ = ε / 16`
    have hdef_diff : ∀ z : Ω₀,
        |singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) z -
          singleTrajectoryDefect X Xdot (F.eval n h_j) z| ≤ ε / 16 := by
      intro z
      have hstep := singleTrajectoryDefect_abs_sub_le hR.le hS.le hδ.le hode
        (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hh_ball ω) hr)
        (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hC_sub hj_C) hr)
        (fun r hr ↦ r_mul_abs_eval_sub_le hR.le hδ.le F n hdist_j hr) z
      have hconst : 4 * R ^ 2 * S * δ = ε / 16 := by
        dsimp only [δ]
        field_simp [hR.ne', hS.ne']
        ring
      rwa [hconst] at hstep
    have hpop_diff :
        |populationLoss μ₀ X Xdot (F.eval n (h_hat ω)) -
          populationLoss μ₀ X Xdot (F.eval n h_j)| ≤ ε / 16 := by
      rw [populationLoss_eq_integral_singleTrajectoryDefect μ₀ X Xdot _ (hint_L (h_hat ω)),
        populationLoss_eq_integral_singleTrajectoryDefect μ₀ X Xdot _ (hint_L h_j)]
      have hint1 : Integrable (singleTrajectoryDefect X Xdot (F.eval n (h_hat ω))) μ₀ :=
        Integrable.of_bound (hmeas_Y (h_hat ω)).aestronglyMeasurable M₀
          (ae_of_all μ₀ fun z ↦ by
            rw [Real.norm_of_nonneg (singleTrajectoryDefect_nonneg _ _ _ z)]
            exact singleTrajectoryDefect_le hR.le (by positivity) hode
              (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hh_ball ω) hr) z)
      have hint2 : Integrable (singleTrajectoryDefect X Xdot (F.eval n h_j)) μ₀ :=
        Integrable.of_bound (hmeas_Y h_j).aestronglyMeasurable M₀
          (ae_of_all μ₀ fun z ↦ by
            rw [Real.norm_of_nonneg (singleTrajectoryDefect_nonneg _ _ _ z)]
            exact singleTrajectoryDefect_le hR.le (by positivity) hode
              (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hC_sub hj_C) hr) z)
      rw [← integral_sub hint1 hint2]
      calc
        |∫ z, (singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) z -
            singleTrajectoryDefect X Xdot (F.eval n h_j) z) ∂μ₀|
          ≤ ∫ z, |singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) z -
              singleTrajectoryDefect X Xdot (F.eval n h_j) z| ∂μ₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z : Ω₀, ε / 16 ∂μ₀ :=
            integral_mono (hint1.sub hint2).abs (integrable_const (ε / 16)) hdef_diff
        _ = ε / 16 := by simp
    have hemp_diff :
        |empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n (h_hat ω)) -
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h_j)| ≤
        ε / 16 := by
      rw [empiricalLoss_eq_avg_singleTrajectoryDefect, empiricalLoss_eq_avg_singleTrajectoryDefect,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
      calc
        ((M : ℝ)⁻¹) * |∑ m : Fin M,
            (singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) (ξ m ω) -
              singleTrajectoryDefect X Xdot (F.eval n h_j) (ξ m ω))|
          ≤ ((M : ℝ)⁻¹) * ∑ m : Fin M,
              |singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) (ξ m ω) -
                singleTrajectoryDefect X Xdot (F.eval n h_j) (ξ m ω)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hM_pos.le)
        _ ≤ ((M : ℝ)⁻¹) * ((M : ℝ) * (ε / 16)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM_pos.le)
            calc
              ∑ m : Fin M,
                  |singleTrajectoryDefect X Xdot (F.eval n (h_hat ω)) (ξ m ω) -
                    singleTrajectoryDefect X Xdot (F.eval n h_j) (ξ m ω)|
                ≤ ∑ _m : Fin M, (ε / 16) := Finset.sum_le_sum fun m _ ↦ hdef_diff (ξ m ω)
              _ = (M : ℝ) * (ε / 16) := by simp
        _ = ε / 16 := inv_mul_cancel_left₀ hM_pos.ne' _
    have hpop_abs := abs_le.mp hpop_diff
    have hemp_abs := abs_le.mp hemp_diff
    dsimp only [ε₁, appr] at hup_lt hemp_hat_lt
    have happrox_bound : 3 * (R * (c₁ * (n : ℝ) ^ (-s))) ^ 2 ≤ 5 * ε / 16 := by
      have hsq : (R * (c₁ * (n : ℝ) ^ (-s))) ^ 2 = R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 := by ring
      rw [hsq]
      linarith
    linarith
  -- Step 6: Union bound over `E_low ∪ ⋃ h ∈ C, E_up h`
  have hunion_up :
      P.real (⋃ h ∈ C, E_up h) ≤
        (C.card : ℝ) * Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
    classical
    have haux : ∀ s : Finset (F.H n),
        (∀ h ∈ s, P.real (E_up h) ≤ Real.exp (-3 * (M : ℝ) * ε / (112 * M₀))) →
        P.real (⋃ h ∈ s, E_up h) ≤ (s.card : ℝ) * Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        have h1 := measureReal_union_le (μ := P) (E_up a) (⋃ h ∈ s, E_up h)
        have h2 := hs a (Finset.mem_insert_self a s)
        have h3 := ih (fun h hh ↦ hs h (Finset.mem_insert_of_mem hh))
        linarith
    exact haux C hE_up_prob
  have hcard_bound :
      (C.card : ℝ) ≤ (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (c₀ * (n : ℝ)) := by
    have hratio : 1 + 2 * (S_nn : ℝ) / (δ_nn : ℝ) = 1 + 128 * R ^ 2 * S ^ 2 / ε := by
      change 1 + 2 * S / δ = 1 + 128 * R ^ 2 * S ^ 2 / ε
      dsimp only [δ]
      field_simp [hR.ne', hS.ne', hε.ne']
      ring
    have hbase_ge_one : 1 ≤ 1 + 128 * R ^ 2 * S ^ 2 / ε := by
      have : 0 ≤ 128 * R ^ 2 * S ^ 2 / ε := by positivity
      linarith
    calc
      (C.card : ℝ)
        ≤ (1 + 2 * (S_nn : ℝ) / (δ_nn : ℝ)) ^ Module.finrank ℝ (F.H n) := hC_card
      _ = (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (Module.finrank ℝ (F.H n) : ℝ) := by
          rw [hratio, Real.rpow_natCast]
      _ ≤ (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (c₀ * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge_one (F.finrank_le n)
  have hpow_ge_one : 1 ≤ (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (c₀ * (n : ℝ)) := by
    have hbase : 1 ≤ 1 + 128 * R ^ 2 * S ^ 2 / ε := by
      have : 0 ≤ 128 * R ^ 2 * S ^ 2 / ε := by positivity
      linarith
    exact Real.one_le_rpow hbase (mul_nonneg hc₀ (Nat.cast_nonneg n))
  calc
    P.real {ω | ε ≤ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))}
      ≤ P.real (E_low ∪ ⋃ h ∈ C, E_up h) := measureReal_mono hsub
    _ ≤ P.real E_low + P.real (⋃ h ∈ C, E_up h) := measureReal_union_le _ _
    _ ≤ Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) +
          (C.card : ℝ) * Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) :=
        add_le_add hE_low_prob hunion_up
    _ = (1 + (C.card : ℝ)) * Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by ring
    _ ≤ (2 * (1 + 128 * R ^ 2 * S ^ 2 / ε) ^ (c₀ * (n : ℝ))) *
          Real.exp (-3 * (M : ℝ) * ε / (112 * M₀)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith

/-! ### 3. Layer-cake expectation bound for the empirical risk minimizer -/

/-- Auxiliary improper exponential integral on $(a, \infty)$: for $K \ge 0$, $\alpha > 0$, and
$a \ge 0$, $\int_{t \in (a, \infty)} K \exp(-\alpha t) \, dt = (K / \alpha) \exp(-\alpha a)$. -/
private lemma integral_Ioi_mul_exp_neg_mul {K α a : ℝ} (hK : 0 ≤ K) (hα : 0 < α) :
    ∫ t in Set.Ioi a, K * Real.exp (-α * t) = (K / α) * Real.exp (-α * a) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x : ℝ ↦ -(K / α) * Real.exp (-α * x)) (K * Real.exp (-α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t :=
      h1.exp
    convert h2.const_mul (-(K / α)) using 1
    field_simp [hα.ne']
  have htend :
      Tendsto (fun x : ℝ ↦ -(K / α) * Real.exp (-α * x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ -α * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-α * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlim
    simpa using hexp.const_mul (-(K / α))
  have hint : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Set.Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t _ ↦ mul_nonneg hK (Real.exp_pos _).le) htend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

/-- **Layer-cake expected population risk bound** for the empirical risk minimizer:
for any threshold $a > 0$ satisfying $48 R^2 (c_1 n^{-s})^2 \le 5 a$,
$$\mathbb{E}\left[\mathcal{E}_L(\hat{\varphi}_{L, M, \mathcal{H}_n})\right]
  \le a + \frac{2}{\alpha} \left(1 + \frac{128 R^2 S^2}{a}\right)^{c_0 n} \exp(-\alpha a),$$
where $\alpha = \frac{3 M}{112 M_0}$ and $M_0 = (2 R S)^2$. -/
theorem empiricalMinimizer_expected_populationLoss {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N d L M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀}
    (hξ_meas : ∀ m : Fin M, Measurable (ξ m))
    (hξ_law : ∀ m : Fin M, Measure.map (ξ m) P = μ₀)
    (hξ_indep : iIndepFun ξ P)
    {R S c₀ c₁ s a : ℝ} (hR : 0 < R) (hS : 0 < S) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (ha : 0 < a)
    {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ AdmissibleKernel R S)
    (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hmeas_Y : ∀ h : F.H n, Measurable (singleTrajectoryDefect X Xdot (F.eval n h)))
    (hint_L : ∀ (h : F.H n) (l : Fin L),
      Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs (F.eval n h) (X l z))) μ₀)
    {h_hat : Ω → F.H n}
    (hmeas_Z : Measurable (fun ω ↦ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))))
    (hh_ball : ∀ ω : Ω, h_hat ω ∈ Metric.closedBall (0 : F.H n) S)
    (hh_min : ∀ (ω : Ω) (h : F.H n), h ∈ Metric.closedBall (0 : F.H n) S →
      empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n (h_hat ω)) ≤
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h))
    (happrox_a : 48 * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 ≤ 5 * a) :
    let M₀ : ℝ := (R * (2 * S)) ^ 2
    let α : ℝ := 3 * (M : ℝ) / (112 * M₀)
    ∫ ω, populationLoss μ₀ X Xdot (F.eval n (h_hat ω)) ∂P ≤
      a + (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a) := by
  dsimp only
  set M₀ : ℝ := (R * (2 * S)) ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  set α : ℝ := 3 * (M : ℝ) / (112 * M₀)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
  have hα_pos : 0 < α := by positivity
  set Z : Ω → ℝ := fun ω ↦ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))
  have hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω := fun ω ↦ populationLoss_nonneg μ₀ X Xdot _
  have hZ_le : ∀ ω : Ω, Z ω ≤ M₀ := fun ω ↦
    populationLoss_le_of_defect_le μ₀ X Xdot _ (hmeas_Y (h_hat ω)) (hint_L (h_hat ω))
      (singleTrajectoryDefect_le hR.le (by positivity) hode
        (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hh_ball ω) hr))
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hmeas_Z.aestronglyMeasurable M₀
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hZ_nonneg ω)]; exact hZ_le ω)
  -- Layer-cake identity `∫ ω, Z ω ∂P = ∫ t in Ioi 0, P.real {ω | t ≤ Z ω}`
  rw [Integrable.integral_eq_integral_meas_le hZ_int (ae_of_all P hZ_nonneg)]
  -- Integrability of `t ↦ P.real {ω | t ≤ Z ω}` on `Ioi 0`
  have hprob_le1 : ∀ s : Set Ω, P.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have htail_meas : Measurable (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) := by
    refine Measurable.ennreal_toReal ?_
    exact Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans h
  have htail_int_Ioi0 : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) (Set.Ioi 0) volume := by
    have hsplit_bdd : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) (Set.Ioc 0 M₀) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top htail_meas.aestronglyMeasurable 1
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact hprob_le1 _)
    have hzero_above : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) (Set.Ioi M₀) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi M₀)).congr_fun ?_ measurableSet_Ioi
      intro t ht
      simp only [Set.mem_Ioi] at ht
      have hemp : {ω | t ≤ Z ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact (hZ_le ω).trans_lt ht
      simp [hemp]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM₀_pos.le]
    exact hsplit_bdd.union hzero_above
  -- Bound on `(0, a]` by `a`
  have hpart1 : ∫ t in Set.Ioc 0 a, P.real {ω | t ≤ Z ω} ≤ a := by
    calc
      ∫ t in Set.Ioc 0 a, P.real {ω | t ≤ Z ω}
        ≤ ∫ _t in Set.Ioc 0 a, (1 : ℝ) :=
          setIntegral_mono_on (htail_int_Ioi0.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun _ _ ↦ hprob_le1 _
      _ = a := by simp [ha.le]
  -- Bound on `(a, ∞)` by `∫ t in Ioi a, K * Real.exp (-α * t) = (K / α) * Real.exp (-α * a)`
  set K : ℝ := 2 * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ))
  have hK_nonneg : 0 ≤ K := by positivity
  have hdom_Ioi : ∀ t ∈ Set.Ioi a, P.real {ω | t ≤ Z ω} ≤ K * Real.exp (-α * t) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    have ht_pos : 0 < t := ha.trans ht
    have htail := empiricalMinimizer_populationLoss_tail hM hn hξ_meas hξ_law hξ_indep
      hR hS hc₀ hc₁ ht_pos hφ₀ F hode hmeas_Y hint_L hh_ball hh_min (by linarith)
    dsimp only at htail
    have hbase_le : 1 + 128 * R ^ 2 * S ^ 2 / t ≤ 1 + 128 * R ^ 2 * S ^ 2 / a := by
      gcongr
    have hpow_le :
        (1 + 128 * R ^ 2 * S ^ 2 / t) ^ (c₀ * (n : ℝ)) ≤
          (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (mul_nonneg hc₀ (Nat.cast_nonneg n))
    have hexp_eq : -3 * (M : ℝ) * t / (112 * M₀) = -α * t := by
      dsimp only [α]; ring
    calc
      P.real {ω | t ≤ Z ω}
        ≤ 2 * (1 + 128 * R ^ 2 * S ^ 2 / t) ^ (c₀ * (n : ℝ)) *
            Real.exp (-3 * (M : ℝ) * t / (112 * M₀)) := htail
      _ ≤ K * Real.exp (-α * t) := by
          rw [hexp_eq]
          dsimp only [K]
          gcongr
  have hint_dom : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Set.Ioi a) volume := by
    have hderiv : ∀ t ∈ Set.Ici a,
        HasDerivAt (fun x : ℝ ↦ -(K / α) * Real.exp (-α * x)) (K * Real.exp (-α * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      convert (h1.exp).const_mul (-(K / α)) using 1
      field_simp [hα_pos.ne']
    have htend : Tendsto (fun x : ℝ ↦ -(K / α) * Real.exp (-α * x)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun x : ℝ ↦ -α * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (-(K / α))
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t _ ↦ mul_nonneg hK_nonneg (Real.exp_pos _).le) htend
  have hpart2 :
      ∫ t in Set.Ioi a, P.real {ω | t ≤ Z ω} ≤ (K / α) * Real.exp (-α * a) := by
    calc
      ∫ t in Set.Ioi a, P.real {ω | t ≤ Z ω}
        ≤ ∫ t in Set.Ioi a, K * Real.exp (-α * t) :=
          setIntegral_mono_on (htail_int_Ioi0.mono_set (Set.Ioi_subset_Ioi ha.le))
            hint_dom measurableSet_Ioi hdom_Ioi
      _ = (K / α) * Real.exp (-α * a) := integral_Ioi_mul_exp_neg_mul hK_nonneg hα_pos
  have hK_div : K / α = (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) := by
    dsimp only [K]; ring
  calc
    ∫ t in Set.Ioi 0, P.real {ω | t ≤ Z ω}
      = (∫ t in Set.Ioc 0 a, P.real {ω | t ≤ Z ω}) +
          (∫ t in Set.Ioi a, P.real {ω | t ≤ Z ω}) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (htail_int_Ioi0.mono_set Set.Ioc_subset_Ioi_self)
            (htail_int_Ioi0.mono_set (Set.Ioi_subset_Ioi ha.le))]
    _ ≤ a + (K / α) * Real.exp (-α * a) := add_le_add hpart1 hpart2
    _ = a + (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a) := by
        rw [hK_div]

/-! ### 4. Optimal minimax convergence rate (Theorem 1) -/

/-- **Theorem 1 (`\label{thm:first_order_thm}`, Theorem 3.1 in Lu et al., PNAS 116(29), 2019)**:
let $\phi_0 \in \mathcal{K}_{R, S}$ ($R, S > 0$), let $\{\mathcal{H}_n\}_{n \ge 1}$ satisfy
$\dim(\mathcal{H}_n) \le c_0 n$ and
$\inf_{\varphi \in \mathcal{H}_n} \|\varphi - \phi_0\|_{L^\infty} \le c_1 n^{-s}$
($c_0, s > 0$, $c_1 \ge 0$), and assume first-order coercivity on
$\mathcal{H} \supseteq \mathcal{H}_{n_*} - \phi_0$ with constant $C_{L, N, \mathcal{H}} > 0$.
Then for $M \ge 3$ i.i.d. trajectory samples and dimension choice
$n_* = \lfloor (M / \log M)^{1 / (2s + 1)} \rfloor$, the empirical risk minimizer
$\hat{\phi}_{L, M, \mathcal{H}_{n_*}}$ satisfies
$$\mathbb{E}\left[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot -
  \phi_0(\cdot)\cdot\|_{L^2(\rho)}\right]
  \le \frac{C}{\sqrt{C_{L, N, \mathcal{H}}}} \left(\frac{M}{\log M}\right)^{-\frac{s}{2s+1}}$$
for an explicit constant $C > 0$ depending only on $(R, S, c_0, c_1, s)$ (independent of $M$). -/
theorem firstOrder_minimax_convergence_rate
    {R S c₀ c₁ s : ℝ} (hR : 0 < R) (hS : 0 < S) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
        {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {N d L M : ℕ}, 3 ≤ M →
        ∀ {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀},
        (∀ m : Fin M, Measurable (ξ m)) →
        (∀ m : Fin M, Measure.map (ξ m) P = μ₀) →
        iIndepFun ξ P →
        ∀ {ρ : Measure ℝ} {H_coerc : Set (ℝ → ℝ)} {C_coerc : ℝ}
          {φ₀ : ℝ → ℝ}, φ₀ ∈ AdmissibleKernel R S →
        ∀ (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀),
        (∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z)) →
        SatisfiesFirstOrderCoercivity μ₀ X ρ H_coerc C_coerc →
        ∀ (n : ℕ), n = Nat.floor (((M : ℝ) / Real.log (M : ℝ)) ^ ((1 : ℝ) / (2 * s + 1))) →
        (∀ h : F.H n, F.eval n h - φ₀ ∈ H_coerc) →
        (∀ h : F.H n, Measurable (singleTrajectoryDefect X Xdot (F.eval n h))) →
        (∀ (h : F.H n) (l : Fin L),
          Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs (F.eval n h) (X l z))) μ₀) →
        ∀ {h_hat : Ω → F.H n},
        Measurable (fun ω ↦ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))) →
        (∀ ω : Ω, h_hat ω ∈ Metric.closedBall (0 : F.H n) S) →
        (∀ (ω : Ω) (h : F.H n), h ∈ Metric.closedBall (0 : F.H n) S →
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n (h_hat ω)) ≤
            empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h)) →
        ∫ ω, weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ∂P ≤
          (C / Real.sqrt C_coerc) * ((M : ℝ) / Real.log (M : ℝ)) ^ (-s / (2 * s + 1)) := by
  set M₀ : ℝ := (R * (2 * S)) ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  set C_sq : ℝ :=
    (48 / 5 : ℝ) * R ^ 2 * c₁ ^ 2 * (2 : ℝ) ^ (2 * s) +
      (224 * M₀ / 3) * (2 * c₀ + 1) + 224 * M₀ / 3
  have hC_sq_pos : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos, ?_⟩
  intro Ω₀ Ω _ _ μ₀ _ P _ N d L M hM X Xdot ξ hξ_meas hξ_law hξ_indep ρ H_coerc C_coerc
    φ₀ hφ₀ F hode hcoerc n hn_def hsub_coerc hmeas_Y hint_L h_hat hmeas_Z hh_ball hh_min
  have hM1 : 1 ≤ M := by omega
  have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hexp1_lt3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1_lt3
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := hlog3.trans_le (Real.log_le_log (by norm_num) hM_ge3)
  have hlogM_pos : 0 < Real.log (M : ℝ) := zero_lt_one.trans hlogM_gt1
  set u : ℝ := (M : ℝ) / Real.log (M : ℝ)
  have hu_gt1 : 1 < u := by
    dsimp only [u]
    rw [one_lt_div hlogM_pos]
    exact (Real.log_le_sub_one_of_pos hM_pos).trans_lt (by linarith)
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  set p : ℝ := 1 / (2 * s + 1)
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one (by linarith)]
    linarith
  have hup_ge1 : 1 ≤ u ^ p := Real.one_le_rpow hu_gt1.le hp_pos.le
  have hn_ge1 : 1 ≤ n := by
    rw [hn_def]
    exact Nat.le_floor (by exact_mod_cast hup_ge1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1)
  have hn_le_up : (n : ℝ) ≤ u ^ p := by
    rw [hn_def]
    exact Nat.floor_le (zero_le_one.trans hup_ge1)
  have hup_lt_2n : u ^ p < 2 * (n : ℝ) := by
    have hlt : u ^ p < (n : ℝ) + 1 := by
      rw [hn_def]
      exact Nat.lt_floor_add_one _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    linarith
  set α : ℝ := 3 * (M : ℝ) / (112 * M₀)
  have hα_pos : 0 < α := by positivity
  set a : ℝ :=
    (48 / 5 : ℝ) * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 +
      (2 * c₀ * (n : ℝ) * Real.log (M : ℝ) + 1) / α
  have ha_pos : 0 < a := by positivity
  have happrox_a : 48 * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 ≤ 5 * a := by
    have h2_nn : 0 ≤ (2 * c₀ * (n : ℝ) * Real.log (M : ℝ) + 1) / α := by positivity
    dsimp only [a]
    linarith
  have hinv_a : 1 / a < α := by
    rw [one_div_lt ha_pos hα_pos]
    dsimp only [a]
    rw [add_div]
    have h1_nn : 0 ≤ (48 / 5 : ℝ) * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 := by positivity
    have h2_pos : 0 < 2 * c₀ * (n : ℝ) * Real.log (M : ℝ) / α := by positivity
    linarith
  have hbase_le_Msq : 1 + 128 * R ^ 2 * S ^ 2 / a ≤ (M : ℝ) ^ 2 := by
    have hM0_eq : 128 * R ^ 2 * S ^ 2 = 32 * M₀ := by
      dsimp only [M₀]; ring
    have hdiv_lt : 128 * R ^ 2 * S ^ 2 / a < (M : ℝ) := by
      rw [hM0_eq, div_eq_mul_one_div]
      calc
        32 * M₀ * (1 / a)
          ≤ 32 * M₀ * α := mul_le_mul_of_nonneg_left hinv_a.le (by positivity)
        _ = (96 / 112 : ℝ) * (M : ℝ) := by
            dsimp only [α]
            field_simp [hM₀_pos.ne']
            ring
        _ < (M : ℝ) := by linarith
    nlinarith [hM_ge3]
  have hexp_prod_le1 :
      (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a) ≤ 1 := by
    have hpow1 :
        (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) ≤
          ((M : ℝ) ^ 2) ^ (c₀ * (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase_le_Msq (mul_nonneg hc₀.le hn_pos.le)
    have hMsq_rpow :
        ((M : ℝ) ^ 2) ^ (c₀ * (n : ℝ)) = Real.exp (2 * c₀ * (n : ℝ) * Real.log (M : ℝ)) := by
      rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le,
        Real.rpow_def_of_pos hM_pos]
      congr 1
      norm_num
      ring
    have hαa_ge : 2 * c₀ * (n : ℝ) * Real.log (M : ℝ) ≤ α * a := by
      have h1_nn : 0 ≤ (48 / 5 : ℝ) * R ^ 2 * (c₁ * (n : ℝ) ^ (-s)) ^ 2 := by positivity
      dsimp only [a]
      have hmul : α * ((2 * c₀ * (n : ℝ) * Real.log (M : ℝ) + 1) / α) =
          2 * c₀ * (n : ℝ) * Real.log (M : ℝ) + 1 := mul_div_cancel₀ _ hα_pos.ne'
      nlinarith
    calc
      (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a)
        ≤ Real.exp (2 * c₀ * (n : ℝ) * Real.log (M : ℝ)) * Real.exp (-α * a) := by
          rw [← hMsq_rpow]
          exact mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
      _ = Real.exp (2 * c₀ * (n : ℝ) * Real.log (M : ℝ) - α * a) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hexp_loss := empiricalMinimizer_expected_populationLoss hM1 hn_ge1 hξ_meas hξ_law hξ_indep
    hR hS hc₀.le hc₁ ha_pos hφ₀ F hode hmeas_Y hint_L hmeas_Z hh_ball hh_min happrox_a
  dsimp only at hexp_loss
  set q : ℝ := -2 * s / (2 * s + 1)
  have hq_eq_sub : q = p - 1 := by
    dsimp only [q, p]
    field_simp [show 2 * s + 1 ≠ 0 by linarith]
    ring
  have hq_eq_mul : q = p * (-2 * s) := by
    dsimp only [q, p]
    ring
  have hterm1_rpow : ((n : ℝ) ^ (-s)) ^ 2 ≤ (2 : ℝ) ^ (2 * s) * u ^ q := by
    have hsq_eq : ((n : ℝ) ^ (-s)) ^ 2 = (n : ℝ) ^ (-2 * s) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-s)) 2, ← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    rw [hsq_eq]
    have hhalf_lt : u ^ p / 2 ≤ (n : ℝ) := by linarith
    have h1 : (n : ℝ) ^ (-2 * s) ≤ (u ^ p / 2) ^ (-2 * s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_lt (by linarith)
    have h2 : (u ^ p / 2) ^ (-2 * s) = (2 : ℝ) ^ (2 * s) * u ^ q := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hu_pos.le _) (by positivity),
        ← Real.rpow_mul hu_pos.le, ← hq_eq_mul, Real.inv_rpow zero_le_two,
        show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    exact h1.trans_eq h2
  have hterm2_rpow : (n : ℝ) * Real.log (M : ℝ) / (M : ℝ) ≤ u ^ q := by
    have hdiv_u : Real.log (M : ℝ) / (M : ℝ) = u ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      dsimp only [u]
      field_simp [hM_pos.ne', hlogM_pos.ne']
    calc
      (n : ℝ) * Real.log (M : ℝ) / (M : ℝ)
        = (n : ℝ) * (Real.log (M : ℝ) / (M : ℝ)) := by ring
      _ ≤ u ^ p * u ^ (-1 : ℝ) := by
          rw [hdiv_u]
          exact mul_le_mul_of_nonneg_right hn_le_up (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (p + (-1 : ℝ)) := (Real.rpow_add hu_pos _ _).symm
      _ = u ^ q := by rw [hq_eq_sub, sub_eq_add_neg]
  have hterm3_rpow : 1 / (M : ℝ) ≤ u ^ q := by
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    calc
      1 / (M : ℝ) ≤ (n : ℝ) * Real.log (M : ℝ) / (M : ℝ) := by
        gcongr
        nlinarith [hlogM_gt1, h1_le_n]
      _ ≤ u ^ q := hterm2_rpow
  have hexp_pop_rate :
      ∫ ω, populationLoss μ₀ X Xdot (F.eval n (h_hat ω)) ∂P ≤ C_sq * u ^ q := by
    have h2_div_α : 2 / α = (224 * M₀ / 3) * (1 / (M : ℝ)) := by
      dsimp only [α]; field_simp [hM_pos.ne', hM₀_pos.ne']; ring
    have h1_div_α : 1 / α = (112 * M₀ / 3) * (1 / (M : ℝ)) := by
      dsimp only [α]; field_simp [hM_pos.ne', hM₀_pos.ne']
    have hlog_div_α :
        2 * c₀ * (n : ℝ) * Real.log (M : ℝ) / α =
          (224 * M₀ / 3) * c₀ * ((n : ℝ) * Real.log (M : ℝ) / (M : ℝ)) := by
      dsimp only [α]; field_simp [hM_pos.ne', hM₀_pos.ne']; ring
    have ha_split :
        a + 2 / α =
          (48 / 5 : ℝ) * R ^ 2 * c₁ ^ 2 * ((n : ℝ) ^ (-s)) ^ 2 +
            (2 * c₀ * (n : ℝ) * Real.log (M : ℝ) / α) + 1 / α + 2 / α := by
      dsimp only [a]; ring
    have hsecond_le :
        (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a) ≤ 2 / α := by
      calc
        (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a)
          = (2 / α) * ((1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a)) := by
            ring
        _ ≤ (2 / α) * 1 := mul_le_mul_of_nonneg_left hexp_prod_le1 (by positivity)
        _ = 2 / α := mul_one _
    calc
      ∫ ω, populationLoss μ₀ X Xdot (F.eval n (h_hat ω)) ∂P
        ≤ a + (2 / α) * (1 + 128 * R ^ 2 * S ^ 2 / a) ^ (c₀ * (n : ℝ)) * Real.exp (-α * a) :=
          hexp_loss
      _ ≤ a + 2 / α := by linarith [hsecond_le]
      _ = (48 / 5 : ℝ) * R ^ 2 * c₁ ^ 2 * ((n : ℝ) ^ (-s)) ^ 2 +
            (224 * M₀ / 3) * c₀ * ((n : ℝ) * Real.log (M : ℝ) / (M : ℝ)) +
            (112 * M₀ / 3) * (1 / (M : ℝ)) +
            (224 * M₀ / 3) * (1 / (M : ℝ)) := by
          rw [ha_split, hlog_div_α, h1_div_α, h2_div_α]
      _ ≤ (48 / 5 : ℝ) * R ^ 2 * c₁ ^ 2 * ((2 : ℝ) ^ (2 * s) * u ^ q) +
            (224 * M₀ / 3) * c₀ * u ^ q +
            (112 * M₀ / 3) * u ^ q +
            (224 * M₀ / 3) * u ^ q := by
          gcongr
      _ ≤ (48 / 5 : ℝ) * R ^ 2 * c₁ ^ 2 * ((2 : ℝ) ^ (2 * s) * u ^ q) +
            (224 * M₀ / 3) * (2 * c₀) * u ^ q +
            (224 * M₀ / 3) * u ^ q +
            (224 * M₀ / 3) * u ^ q := by
          have huq_nn : 0 ≤ u ^ q := Real.rpow_nonneg hu_pos.le q
          have hM0_nn : 0 ≤ M₀ := hM₀_pos.le
          have hc0_le : c₀ ≤ 2 * c₀ := by linarith
          have h112_le : 112 * M₀ / 3 ≤ 224 * M₀ / 3 := by linarith
          gcongr
      _ = C_sq * u ^ q := by
          dsimp only [C_sq]; ring
  -- Step 7: Coercivity + Cauchy-Schwarz (`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`)
  have hC_coerc_pos : 0 < C_coerc := hcoerc.1
  set Z : Ω → ℝ := fun ω ↦ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))
  have hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω := fun ω ↦ populationLoss_nonneg μ₀ X Xdot _
  have hZ_le : ∀ ω : Ω, Z ω ≤ M₀ := fun ω ↦
    populationLoss_le_of_defect_le μ₀ X Xdot _ (hmeas_Y (h_hat ω)) (hint_L (h_hat ω))
      (singleTrajectoryDefect_le hR.le (by positivity) hode
        (fun r hr ↦ r_mul_abs_sub_le_two_mul_S hR.le hS.le hφ₀ F n (hh_ball ω) hr))
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hmeas_Z.aestronglyMeasurable M₀
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hZ_nonneg ω)]; exact hZ_le ω)
  have hsqrtZ_meas : Measurable (fun ω ↦ Real.sqrt (Z ω)) := hmeas_Z.sqrt
  have hsqrtZ_memLp : MemLp (fun ω ↦ Real.sqrt (Z ω)) 2 P :=
    MemLp.of_bound hsqrtZ_meas.aestronglyMeasurable (Real.sqrt M₀)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hZ_le ω))
  have hone_memLp : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hone_memLp hsqrtZ_memLp
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul,
    fun ω ↦ Real.sq_sqrt (hZ_nonneg ω)] at hcs
  have he_sqrtZ : ∫ ω, Real.sqrt (Z ω) ∂P ≤ Real.sqrt (C_sq * u ^ q) := by
    have hsq_le : (∫ ω, Real.sqrt (Z ω) ∂P) ^ 2 ≤ C_sq * u ^ q := hcs.trans hexp_pop_rate
    exact Real.le_sqrt_of_sq_le hsq_le
  have hpoint_l2 : ∀ ω : Ω,
      weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ≤ Real.sqrt (Z ω) / Real.sqrt C_coerc := by
    intro ω
    have hco := coercivity_le_populationLoss μ₀ hode hcoerc (hsub_coerc (h_hat ω))
    have hdiv : weightedL2NormSq ρ (F.eval n (h_hat ω)) φ₀ ≤ Z ω / C_coerc := by
      rw [le_div_iff₀ hC_coerc_pos, mul_comm]
      exact hco
    calc
      weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀
        = Real.sqrt (weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ^ 2) :=
          (Real.sqrt_sq (weightedL2Norm_nonneg ρ _ _)).symm
      _ = Real.sqrt (weightedL2NormSq ρ (F.eval n (h_hat ω)) φ₀) := by
          rw [weightedL2Norm_sq]
      _ ≤ Real.sqrt (Z ω / C_coerc) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (Z ω) / Real.sqrt C_coerc := Real.sqrt_div (hZ_nonneg ω) C_coerc
  have hmono_int :
      ∫ ω, weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ∂P ≤
        ∫ ω, Real.sqrt (Z ω) / Real.sqrt C_coerc ∂P :=
    integral_mono_of_nonneg (ae_of_all P fun ω ↦ weightedL2Norm_nonneg ρ _ _)
      (hsqrtZ_memLp.integrable one_le_two |>.div_const _) (ae_of_all P hpoint_l2)
  have hrpow_half : Real.sqrt (u ^ q) = u ^ (-s / (2 * s + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]
    congr 1
    dsimp only [q]
    ring
  calc
    ∫ ω, weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ∂P
      ≤ ∫ ω, Real.sqrt (Z ω) / Real.sqrt C_coerc ∂P := hmono_int
    _ = (∫ ω, Real.sqrt (Z ω) ∂P) / Real.sqrt C_coerc := integral_div _ _
    _ ≤ Real.sqrt (C_sq * u ^ q) / Real.sqrt C_coerc :=
        div_le_div_of_nonneg_right he_sqrtZ (Real.sqrt_nonneg _)
    _ = (Real.sqrt C_sq / Real.sqrt C_coerc) * u ^ (-s / (2 * s + 1)) := by
        rw [Real.sqrt_mul hC_sq_pos.le, hrpow_half]
        ring

/-- **Corollary of Theorem 1** in the regime
$C_{L, N, \mathcal{H}} \le 1$: since $C_{L, N, \mathcal{H}} \le \sqrt{C_{L, N, \mathcal{H}}}$,
$$\mathbb{E}\left[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot -
  \phi_0(\cdot)\cdot\|_{L^2(\rho)}\right]
  \le \frac{C}{C_{L, N, \mathcal{H}}} \left(\frac{M}{\log M}\right)^{-\frac{s}{2s+1}}.$$ -/
theorem firstOrder_minimax_convergence_rate_of_coercivity_le_one
    {R S c₀ c₁ s : ℝ} (hR : 0 < R) (hS : 0 < S) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
        {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {N d L M : ℕ}, 3 ≤ M →
        ∀ {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀},
        (∀ m : Fin M, Measurable (ξ m)) →
        (∀ m : Fin M, Measure.map (ξ m) P = μ₀) →
        iIndepFun ξ P →
        ∀ {ρ : Measure ℝ} {H_coerc : Set (ℝ → ℝ)} {C_coerc : ℝ}
          {φ₀ : ℝ → ℝ}, φ₀ ∈ AdmissibleKernel R S →
        ∀ (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀),
        (∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z)) →
        SatisfiesFirstOrderCoercivity μ₀ X ρ H_coerc C_coerc →
        C_coerc ≤ 1 →
        ∀ (n : ℕ), n = Nat.floor (((M : ℝ) / Real.log (M : ℝ)) ^ ((1 : ℝ) / (2 * s + 1))) →
        (∀ h : F.H n, F.eval n h - φ₀ ∈ H_coerc) →
        (∀ h : F.H n, Measurable (singleTrajectoryDefect X Xdot (F.eval n h))) →
        (∀ (h : F.H n) (l : Fin L),
          Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs (F.eval n h) (X l z))) μ₀) →
        ∀ {h_hat : Ω → F.H n},
        Measurable (fun ω ↦ populationLoss μ₀ X Xdot (F.eval n (h_hat ω))) →
        (∀ ω : Ω, h_hat ω ∈ Metric.closedBall (0 : F.H n) S) →
        (∀ (ω : Ω) (h : F.H n), h ∈ Metric.closedBall (0 : F.H n) S →
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n (h_hat ω)) ≤
            empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) (F.eval n h)) →
        ∫ ω, weightedL2Norm ρ (F.eval n (h_hat ω)) φ₀ ∂P ≤
          (C / C_coerc) * ((M : ℝ) / Real.log (M : ℝ)) ^ (-s / (2 * s + 1)) := by
  obtain ⟨C, hC_pos, hmain⟩ := firstOrder_minimax_convergence_rate hR hS hc₀ hc₁ hs
  refine ⟨C, hC_pos, ?_⟩
  intro Ω₀ Ω _ _ μ₀ _ P _ N d L M hM X Xdot ξ hξ_meas hξ_law hξ_indep ρ H_coerc C_coerc
    φ₀ hφ₀ F hode hcoerc hC_le1 n hn_def hsub_coerc hmeas_Y hint_L h_hat hmeas_Z hh_ball hh_min
  have h1 := hmain hM hξ_meas hξ_law hξ_indep hφ₀ F hode hcoerc n hn_def hsub_coerc hmeas_Y hint_L
    hmeas_Z hh_ball hh_min
  have hC_coerc_pos : 0 < C_coerc := hcoerc.1
  have hC_le_sqrt : C_coerc ≤ Real.sqrt C_coerc := by
    have hsq : C_coerc ^ 2 ≤ C_coerc := by nlinarith
    calc
      C_coerc = Real.sqrt (C_coerc ^ 2) := (Real.sqrt_sq hC_coerc_pos.le).symm
      _ ≤ Real.sqrt C_coerc := Real.sqrt_le_sqrt hsq
  have hdiv_le : C / Real.sqrt C_coerc ≤ C / C_coerc :=
    div_le_div_of_nonneg_left hC_pos.le hC_coerc_pos hC_le_sqrt
  have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by linarith)
  have hu_nonneg : 0 ≤ (M : ℝ) / Real.log (M : ℝ) := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hu_nonneg _))

/-! ### 5. Source erratum verification for `\label{thm:first_order_thm}` (line 298) -/

/-- **Counterexample to the positive rate exponent printed at line 298 of `arXiv:2311.00875v1`**:
Line 298 prints $(M/\log(M))^{\frac{s}{2s+1}}$ with a positive
exponent. For any smoothness $s > 0$ (e.g. $s = 1$) and any constant $C > 0$, as $M \to \infty$
the printed quantity $C (M/\log(M))^{\frac{s}{2s+1}} \to +\infty$ and strictly exceeds any uniform
upper bound $2 R S$ for sufficiently large $M$, whereas the true convergence rate
$C (M/\log(M))^{-\frac{s}{2s+1}} \to 0$. -/
theorem errata_firstOrder_rate_exponent_counterexample {s C B : ℝ} (hs : 0 < s) (hC : 0 < C) :
    Tendsto (fun M : ℕ ↦ C * ((M : ℝ) / Real.log (M : ℝ)) ^ (s / (2 * s + 1)))
      atTop atTop ∧
    Tendsto (fun M : ℕ ↦ C * ((M : ℝ) / Real.log (M : ℝ)) ^ (-s / (2 * s + 1)))
      atTop (𝓝 0) ∧
    ∃ M : ℕ, 3 ≤ M ∧ B < C * ((M : ℝ) / Real.log (M : ℝ)) ^ (s / (2 * s + 1)) := by
  have hexp_pos : 0 < s / (2 * s + 1) := by positivity
  have hexp_neg : -s / (2 * s + 1) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr hexp_pos
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdiv_log : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
    have hlt_ev : ∀ᶠ x : ℝ in atTop, Real.log x / x < (max b 1)⁻¹ :=
      (tendsto_order.1 hlog_div).2 _ (inv_pos.mpr (by positivity))
    filter_upwards [hpos_ev, hlt_ev, eventually_gt_atTop (1 : ℝ)] with x hpos hlt hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hinv : max b 1 < x / Real.log x := by
      rw [← inv_div]
      exact (lt_inv_comm₀ hpos (by positivity)).mp hlt
    exact (le_max_left b 1).trans hinv.le
  have hdiv_log_nat : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.log (M : ℝ)) atTop atTop :=
    hdiv_log.comp tendsto_natCast_atTop_atTop
  have htend_top :
      Tendsto (fun M : ℕ ↦ C * ((M : ℝ) / Real.log (M : ℝ)) ^ (s / (2 * s + 1)))
        atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp hdiv_log_nat).const_mul_atTop hC
  have htend_zero :
      Tendsto (fun M : ℕ ↦ C * ((M : ℝ) / Real.log (M : ℝ)) ^ (-s / (2 * s + 1)))
        atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(-s / (2 * s + 1)))).comp hdiv_log_nat
    simpa using h1.const_mul C
  refine ⟨htend_top, htend_zero, ?_⟩
  have hev := (tendsto_atTop.1 htend_top (B + 1)).and (eventually_ge_atTop (3 : ℕ))
  obtain ⟨M, hMB, hM3⟩ := hev.exists
  exact ⟨M, hM3, by linarith⟩

end Papers.arxiv_2311_00875
