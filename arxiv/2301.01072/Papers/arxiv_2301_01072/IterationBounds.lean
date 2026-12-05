module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.OffDiagonalBound

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iteration Exponents, Mixed-Term Domination, and Stepwise Higher Integrability

Section 5 of Bildhauer & Fuchs (`arXiv:2301.01072v1`):
1. `iteration_exponent_inequality` (Proposition 5.1): algebraic exponent
   inequality `(\ref{iter 2})` derived from `(\ref{iter 1})`.
2. `exists_params_of_admissible_gap`: selecting parameters $\varepsilon_i, \gamma_i$ satisfying
   `(\ref{iter 1})` with $\tau = 0$ for $j > i$ and $\tau = (1 - \delta_j)^{-1}$ for $j < i$
   under `IsAdmissibleExponentGap`.
3. `mixed_term_pointwise_bound` (`(\ref{iter 6})`): pointwise domination of the mixed-term
   Young conjugate
   $(1 + f_j(t_j))^{\hat{\kappa}_i^\pm} \Gamma^{(\delta_j - 1)\hat{\kappa}_i^\pm}(|t_j|)$
   by $(1 + f_j(t_j)) \Gamma^{(1 - \delta_j)\tau / 2}(|t_j|)$.
4. `iteration_step_integral_bound` (`(\ref{iter 3})`–`(\ref{iter 16})`): combining Proposition 4.2
   (`off_diagonal_hessian_bound`) with Young's inequality and `(\ref{iter 6})` to propagate
   higher integrability from indices $j < i$ to index $i$.

## Main declarations

* `Papers.arxiv_2301_01072.iteration_exponent_inequality`: Proposition 5.1.
* `Papers.arxiv_2301_01072.exists_params_of_admissible_gap`: parameter selection from
  `IsAdmissibleExponentGap`.
* `Papers.arxiv_2301_01072.mixed_term_pointwise_bound`: mixed-term bound `(\ref{iter 6})`.
* `Papers.arxiv_2301_01072.iteration_step_integral_bound`: inductive step bound for component $i$.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 5 (`\label{iter}`, Proposition `\label{iter prop 1}`,
    `(\ref{iter 1})`–`(\ref{iter 16})`):
    `iteration_exponent_inequality`, `exists_params_of_admissible_gap`,
    `mixed_term_pointwise_bound`, `iteration_step_integral_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section Proposition51

/-- **Proposition 5.1: Algebraic exponent inequality.**
Let $\vartheta_j := 1 - \delta_j > 0$, $\beta_i := \gamma_i + \varepsilon_i$, and
$\omega_i^\pm := q_i^\pm / 2 + \gamma_i$. If $\varepsilon_i \in (\theta_i, \underline{q}_i / 2)$,
$\gamma_i > -1/2 + \theta_i$, $\tau \ge 0$, and in the regime $\overline{q}_j > 2\vartheta_j$
the parameter $\gamma_i$ satisfies `(\ref{iter 1})` (with component $j$'s parameter
$\vartheta_j = 1 - \delta_j$), then for every combination of $q_i \in \{q_i^+, q_i^-\}$ and
$q_j \in \{q_j^+, q_j^-\}$,
$$q_j \frac{1 + \beta_i}{\omega_i - \beta_i} <
2 \vartheta_j \frac{1 + q_i / 2 + \gamma_i}{\omega_i - \beta_i} + \tau \vartheta_j.$$ -/
theorem iteration_exponent_inequality
    {qPos_i qNeg_i theta_i qPos_j qNeg_j delta_j : ℝ}
    (hdelta_j : delta_j < 1) (htheta_i : 0 ≤ theta_i)
    {tau eps_i gamma_i : ℝ}
    (htau : 0 ≤ tau) (heps_lo : theta_i < eps_i)
    (heps_hi_q : eps_i < qLower qPos_i qNeg_i / 2)
    (hgamma_lo : -(1 / 2 : ℝ) + theta_i < gamma_i)
    (hiter1 : 2 * (1 - delta_j) < qUpper qPos_j qNeg_j →
      1 + gamma_i <
        (qLower qPos_i qNeg_i * (1 - delta_j)) / 2 *
          ((2 + tau) / (qUpper qPos_j qNeg_j - 2 * (1 - delta_j))) -
        eps_i * (1 - delta_j) *
          ((tau + qUpper qPos_j qNeg_j / (1 - delta_j)) /
            (qUpper qPos_j qNeg_j - 2 * (1 - delta_j))))
    {q_i q_j : ℝ}
    (hqi_lo : qLower qPos_i qNeg_i ≤ q_i)
    (hqj_hi : q_j ≤ qUpper qPos_j qNeg_j) :
    let beta_i := gamma_i + eps_i
    let omega_i := q_i / 2 + gamma_i
    let vartheta_j := 1 - delta_j
    0 < omega_i - beta_i ∧
      q_j * ((1 + beta_i) / (omega_i - beta_i)) <
        2 * vartheta_j * ((1 + q_i / 2 + gamma_i) / (omega_i - beta_i)) + tau * vartheta_j := by
  intro beta_i omega_i vartheta_j
  have hv_pos : 0 < vartheta_j := sub_pos.mpr hdelta_j
  have hdiff_eq : omega_i - beta_i = q_i / 2 - eps_i := by dsimp [omega_i, beta_i]; ring
  have hdiff_pos : 0 < omega_i - beta_i := by
    rw [hdiff_eq]
    linarith
  have hbeta1_pos : 0 < 1 + beta_i := by
    dsimp [beta_i]
    linarith
  refine ⟨hdiff_pos, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_lt_iff₀ hdiff_pos, add_mul, div_mul_cancel₀ _ hdiff_pos.ne']
  have h_lower_diff : 0 ≤ qLower qPos_i qNeg_i / 2 - eps_i := by linarith
  by_cases hreg : 2 * vartheta_j < qUpper qPos_j qNeg_j
  · have h1 := hiter1 hreg
    change 1 + gamma_i <
      (qLower qPos_i qNeg_i * vartheta_j) / 2 *
          ((2 + tau) / (qUpper qPos_j qNeg_j - 2 * vartheta_j)) -
        eps_i * vartheta_j * ((tau + qUpper qPos_j qNeg_j / vartheta_j) /
          (qUpper qPos_j qNeg_j - 2 * vartheta_j)) at h1
    have hden_pos : 0 < qUpper qPos_j qNeg_j - 2 * vartheta_j := sub_pos.mpr hreg
    have h1_rw : qLower qPos_i qNeg_i * vartheta_j / 2 *
        ((2 + tau) / (qUpper qPos_j qNeg_j - 2 * vartheta_j)) -
        eps_i * vartheta_j * ((tau + qUpper qPos_j qNeg_j / vartheta_j) /
          (qUpper qPos_j qNeg_j - 2 * vartheta_j)) =
        (vartheta_j * qLower qPos_i qNeg_i * (2 + tau) / 2 -
          eps_i * vartheta_j * tau - eps_i * qUpper qPos_j qNeg_j) /
          (qUpper qPos_j qNeg_j - 2 * vartheta_j) := by
      field_simp [hv_pos.ne', hden_pos.ne']
      ring
    rw [h1_rw, lt_div_iff₀ hden_pos] at h1
    have hupper_ineq : qUpper qPos_j qNeg_j * (1 + beta_i) <
        2 * vartheta_j * (1 + qLower qPos_i qNeg_i / 2 + gamma_i) +
          tau * vartheta_j * (qLower qPos_i qNeg_i / 2 - eps_i) := by
      dsimp [beta_i]
      ring_nf at h1 ⊢
      linarith
    have hqj_le : q_j * (1 + beta_i) ≤ qUpper qPos_j qNeg_j * (1 + beta_i) :=
      mul_le_mul_of_nonneg_right hqj_hi hbeta1_pos.le
    have hqi_le1 : 2 * vartheta_j * (1 + qLower qPos_i qNeg_i / 2 + gamma_i) ≤
        2 * vartheta_j * (1 + q_i / 2 + gamma_i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hqi_le2 : tau * vartheta_j * (qLower qPos_i qNeg_i / 2 - eps_i) ≤
        tau * vartheta_j * (omega_i - beta_i) := by
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg htau hv_pos.le)
    linarith
  · push Not at hreg
    have hqj_le : q_j * (1 + beta_i) ≤ 2 * vartheta_j * (1 + beta_i) :=
      mul_le_mul_of_nonneg_right (hqj_hi.trans hreg) hbeta1_pos.le
    have hbeta_lt_omega : 1 + beta_i < 1 + q_i / 2 + gamma_i := by
      dsimp [beta_i]
      linarith
    have hstrict : 2 * vartheta_j * (1 + beta_i) < 2 * vartheta_j * (1 + q_i / 2 + gamma_i) :=
      mul_lt_mul_of_pos_left hbeta_lt_omega (by positivity)
    have htau_nn : 0 ≤ tau * vartheta_j * (omega_i - beta_i) :=
      mul_nonneg (mul_nonneg htau hv_pos.le) hdiff_pos.le
    linarith

/-- Given `IsAdmissibleExponentGap`, for each component `i : Fin n` there exist `eps_i, gamma_i`
satisfying `theta i < eps_i < min (1 - delta i) (qLower_i / 2)`, `gamma_i > -1/2 + theta i`, and
`(\ref{iter 1})` with `τ = 0` for `j > i` and `τ = (1 - delta j)⁻¹` for `j < i`. -/
theorem exists_params_of_admissible_gap {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta) (i : Fin n) :
    ∃ eps_i gamma_i : ℝ,
      theta i < eps_i ∧ eps_i < 1 - delta i ∧ eps_i < qLower (qPos i) (qNeg i) / 2 ∧
      -(1 / 2 : ℝ) + theta i < gamma_i ∧
      (∀ j : Fin n, i < j → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
        1 + gamma_i <
          (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
            ((2 + 0) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
          eps_i * (1 - delta j) *
            ((0 + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
              (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) ∧
      (∀ j : Fin n, j < i → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
        1 + gamma_i <
          (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
            ((2 + (1 - delta j)⁻¹) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
          eps_i * (1 - delta j) *
            (((1 - delta j)⁻¹ + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
              (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) := by
  have hfi := (isRegularGrowthComponent_def (f i) (delta i) (theta i) (qPos i) (qNeg i)).mp (hf i)
  obtain ⟨_, _, _, _, _, _, hqPos_i, hqNeg_i, hdelta_i, htheta_i, hpq_i, _, _⟩ := hfi
  obtain ⟨hadm_th, hadm_fwd, hadm_bwd⟩ :=
    (isAdmissibleExponentGap_def qPos qNeg delta theta).mp hgap
  let p0 : ℝ × ℝ := (theta i, -(1 / 2 : ℝ) + theta i)
  have hth_pos : 0 < 1 + 2 * theta i := by linarith
  -- Open neighborhood condition for each `j : Fin n`.
  have hj_nhds : ∀ j : Fin n, ∀ᶠ p : ℝ × ℝ in 𝓝 p0,
      (i < j → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
        1 + p.2 <
          (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
            ((2 + 0) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
          p.1 * (1 - delta j) *
            ((0 + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
              (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) ∧
      (j < i → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
        1 + p.2 <
          (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
            ((2 + (1 - delta j)⁻¹) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
          p.1 * (1 - delta j) *
            (((1 - delta j)⁻¹ + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
              (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) := by
    intro j
    have hfj := (isRegularGrowthComponent_def (f j) (delta j) (theta j) (qPos j) (qNeg j)).mp (hf j)
    obtain ⟨_, _, _, _, _, _, _, _, hdelta_j, htheta_j, hpq_j, _, _⟩ := hfj
    have hv_pos : 0 < 1 - delta j := by linarith
    refine Eventually.and ?_ ?_
    · by_cases hij : i < j
      · by_cases hreg : 2 * (1 - delta j) < qUpper (qPos j) (qNeg j)
        · have hden_pos : 0 < qUpper (qPos j) (qNeg j) - 2 * (1 - delta j) := sub_pos.mpr hreg
          let R1 : ℝ → ℝ := fun e ↦
            (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
              ((2 + 0) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
            e * (1 - delta j) *
              ((0 + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))
          have h0 : 1 + p0.2 < R1 p0.1 := by
            dsimp [p0, R1]
            have hgap_ij := hadm_fwd i j hij
            have hmul1 : qUpper (qPos j) (qNeg j) * (1 + 2 * theta i) <
                (2 * qLower (qPos i) (qNeg i) * (1 - delta j) -
                  2 * theta i * qUpper (qPos j) (qNeg j)) +
                  2 * (1 - delta j) * (1 + 2 * theta i) := by
              have hdiv_lt : qUpper (qPos j) (qNeg j) - 2 * (1 - delta j) <
                  (2 * qLower (qPos i) (qNeg i) * (1 - delta j) -
                    2 * theta i * qUpper (qPos j) (qNeg j)) / (1 + 2 * theta i) := by linarith
              have hdiv := (lt_div_iff₀ hth_pos).mp hdiv_lt
              linarith
            have hmul2 : (1 + 2 * theta i) * (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)) <
                2 * (qLower (qPos i) (qNeg i) * (1 - delta j) -
                  theta i * qUpper (qPos j) (qNeg j)) := by linarith
            rw [show 1 + (-(1 / 2 : ℝ) + theta i) = (1 + 2 * theta i) / 2 by ring,
              show (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
                ((2 + 0) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
                theta i * (1 - delta j) *
                  ((0 + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                    (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) =
                (qLower (qPos i) (qNeg i) * (1 - delta j) - theta i * qUpper (qPos j) (qNeg j)) /
                  (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)) by
                field_simp [hv_pos.ne', hden_pos.ne']; ring,
              div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
            linarith
          have hcont : Continuous (fun p : ℝ × ℝ ↦ R1 p.1 - (1 + p.2)) := by
            dsimp [R1]; fun_prop
          exact (hcont.continuousAt.tendsto.eventually
            (lt_mem_nhds (sub_pos.mpr h0))).mono fun p hp _ _ ↦ sub_pos.mp hp
        · exact Eventually.of_forall fun _ _ h ↦ absurd h hreg
      · exact Eventually.of_forall fun _ h _ ↦ absurd h hij
    · by_cases hji : j < i
      · by_cases hreg : 2 * (1 - delta j) < qUpper (qPos j) (qNeg j)
        · have hden_pos : 0 < qUpper (qPos j) (qNeg j) - 2 * (1 - delta j) := sub_pos.mpr hreg
          let R2 : ℝ → ℝ := fun e ↦
            (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
              ((2 + (1 - delta j)⁻¹) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
            e * (1 - delta j) *
              (((1 - delta j)⁻¹ + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))
          have h0 : 1 + p0.2 < R2 p0.1 := by
            dsimp [p0, R2]
            have hgap_ji := hadm_bwd i j hji
            have hmul1 : (1 + 2 * theta i) * (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)) <
                2 * (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                  theta i * (1 + qUpper (qPos j) (qNeg j))) := by
              have h1 : qUpper (qPos j) (qNeg j) - 2 * (1 - delta j) <
                  2 / (1 + 2 * theta i) *
                    (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                      theta i * (1 + qUpper (qPos j) (qNeg j))) := by linarith
              rw [show 2 / (1 + 2 * theta i) *
                  (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                    theta i * (1 + qUpper (qPos j) (qNeg j))) =
                  (2 * (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                    theta i * (1 + qUpper (qPos j) (qNeg j)))) / (1 + 2 * theta i) by ring,
                lt_div_iff₀ hth_pos] at h1
              rwa [mul_comm] at h1
            rw [show 1 + (-(1 / 2 : ℝ) + theta i) = (1 + 2 * theta i) / 2 by ring,
              show (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
                ((2 + (1 - delta j)⁻¹) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
                theta i * (1 - delta j) *
                  (((1 - delta j)⁻¹ + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                    (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) =
                (qLower (qPos i) (qNeg i) / 2 * (1 - delta j) * (2 + 1 / (1 - delta j)) -
                  theta i * (1 + qUpper (qPos j) (qNeg j))) /
                  (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)) by
                field_simp [hv_pos.ne', hden_pos.ne'],
              div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
            exact hmul1.trans_eq (mul_comm _ _)
          have hcont : Continuous (fun p : ℝ × ℝ ↦ R2 p.1 - (1 + p.2)) := by
            dsimp [R2]; fun_prop
          exact (hcont.continuousAt.tendsto.eventually
            (lt_mem_nhds (sub_pos.mpr h0))).mono fun p hp _ _ ↦ sub_pos.mp hp
        · exact Eventually.of_forall fun _ _ h ↦ absurd h hreg
      · exact Eventually.of_forall fun _ h _ ↦ absurd h hji
  have hall : ∀ᶠ p : ℝ × ℝ in 𝓝 p0,
      p.1 < 1 - delta i ∧ p.1 < qLower (qPos i) (qNeg i) / 2 ∧
      ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (i < j → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
          1 + p.2 <
            (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
              ((2 + 0) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
            p.1 * (1 - delta j) *
              ((0 + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) ∧
        (j < i → 2 * (1 - delta j) < qUpper (qPos j) (qNeg j) →
          1 + p.2 <
            (qLower (qPos i) (qNeg i) * (1 - delta j)) / 2 *
              ((2 + (1 - delta j)⁻¹) / (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j))) -
            p.1 * (1 - delta j) *
              (((1 - delta j)⁻¹ + qUpper (qPos j) (qNeg j) / (1 - delta j)) /
                (qUpper (qPos j) (qNeg j) - 2 * (1 - delta j)))) := by
    refine (continuous_fst.continuousAt.tendsto.eventually (gt_mem_nhds hpq_i)).and ?_
    refine (continuous_fst.continuousAt.tendsto.eventually (gt_mem_nhds (hadm_th i))).and ?_
    exact (Filter.eventually_all_finset Finset.univ).2 fun j _ ↦ hj_nhds j
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr, hr_spec⟩ := hall
  have hdist : dist (theta i + r / 2, -(1 / 2 : ℝ) + theta i + r / 2) p0 < r := by
    dsimp [p0]
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, add_sub_cancel_left]
    constructor <;> (rw [abs_of_pos (half_pos hr)]; linarith)
  have hspec := hr_spec hdist
  refine ⟨theta i + r / 2, -(1 / 2 : ℝ) + theta i + r / 2,
    by linarith, hspec.1, hspec.2.1, by linarith,
    fun j hij hreg ↦ (hspec.2.2 j (Finset.mem_univ j)).1 hij hreg,
    fun j hji hreg ↦ (hspec.2.2 j (Finset.mem_univ j)).2 hji hreg⟩

end Proposition51

section MixedTermAndStep

private lemma continuous_piLp_apply {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

/-- **Mixed-term pointwise bound (`(\ref{iter 6})`).**
Under Assumption 2.1 (`IsRegularGrowthComponent`) for component $j$ and Proposition 5.1
(`(\ref{iter 2})`), with $\beta_i = \gamma_i + \varepsilon_i$,
$\omega_i(t_i) = q_i^\pm / 2 + \gamma_i$,
and $\hat{\kappa}_i(t_i) = \frac{1 + \omega_i(t_i)}{\omega_i(t_i) - \beta_i}$, there exists a
constant $C_6 > 0$ independent of $(t_i, t_j) \in \mathbb{R}^2$ such that
$$\big(1 + f_j(t_j)\big)^{\hat{\kappa}_i(t_i)}
\Gamma^{(\delta_j - 1)\hat{\kappa}_i(t_i)}(|t_j|)
\le C_6 \big(1 + f_j(t_j)\big) \Gamma^{(1 - \delta_j)\tau/2}(|t_j|).$$ -/
theorem mixed_term_pointwise_bound
    {fj : ℝ → ℝ} {delta_j theta_j qPos_j qNeg_j : ℝ}
    (hfj : IsRegularGrowthComponent fj delta_j theta_j qPos_j qNeg_j)
    {qPos_i qNeg_i tau eps_i gamma_i : ℝ}
    (htau : 0 ≤ tau)
    (heps_hi_q : eps_i < qLower qPos_i qNeg_i / 2)
    (hgamma_lo : -(1 / 2 : ℝ) < gamma_i + eps_i)
    (hiter2 : ∀ q_i ∈ ({qPos_i, qNeg_i} : Set ℝ), ∀ q_j ∈ ({qPos_j, qNeg_j} : Set ℝ),
      let beta_i := gamma_i + eps_i
      let omega_i := q_i / 2 + gamma_i
      let vartheta_j := 1 - delta_j
      q_j * ((1 + beta_i) / (omega_i - beta_i)) <
        2 * vartheta_j * ((1 + q_i / 2 + gamma_i) / (omega_i - beta_i)) + tau * vartheta_j) :
    ∃ C6 > (0 : ℝ), ∀ t_i t_j : ℝ,
      let q_i := if t_i < 0 then qNeg_i else qPos_i
      let beta_i := gamma_i + eps_i
      let omega_i := q_i / 2 + gamma_i
      let khat_i := (1 + omega_i) / (omega_i - beta_i)
      (1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ ((delta_j - 1) * khat_i) ≤
        C6 * ((1 + fj t_j) * gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2))) := by
  have hfj_spec := (isRegularGrowthComponent_def fj delta_j theta_j qPos_j qNeg_j).mp hfj
  have hfj0 : ∀ t, 0 ≤ fj t := hfj_spec.1
  have hfjc2 : ContDiff ℝ 2 fj := hfj_spec.2.1
  obtain ⟨_, _, _, _, _, _, hqPos_j, hqNeg_j, hdelta_j, htheta_j, hpq_j, _,
    ⟨c4, hc4, c5, hc5, T3, hT3_ge1, hasym_j⟩⟩ := hfj_spec
  have hv_pos : 0 < 1 - delta_j := by linarith
  -- Bound for a single fixed `q_i ∈ {qPos_i, qNeg_i}` with `qLower ≤ q_i`.
  have hsingle : ∀ q_i : ℝ, q_i ∈ ({qPos_i, qNeg_i} : Set ℝ) → qLower qPos_i qNeg_i ≤ q_i →
      ∃ C > (0 : ℝ), ∀ t_j : ℝ,
        let beta_i := gamma_i + eps_i
        let omega_i := q_i / 2 + gamma_i
        let khat_i := (1 + omega_i) / (omega_i - beta_i)
        (1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ ((delta_j - 1) * khat_i) ≤
          C * ((1 + fj t_j) * gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2))) := by
    intro q_i hqi_mem hqi_lo
    let beta_i : ℝ := gamma_i + eps_i
    let omega_i : ℝ := q_i / 2 + gamma_i
    let khat_i : ℝ := (1 + omega_i) / (omega_i - beta_i)
    have hdiff_eq : omega_i - beta_i = q_i / 2 - eps_i := by dsimp [omega_i, beta_i]; ring
    have hdiff_pos : 0 < omega_i - beta_i := by rw [hdiff_eq]; linarith
    have hbeta1_pos : 0 < 1 + beta_i := by dsimp [beta_i]; linarith
    have hkhat_sub : khat_i - 1 = (1 + beta_i) / (omega_i - beta_i) := by
      dsimp [khat_i]
      field_simp [hdiff_pos.ne']
      ring
    have hkhat_sub_pos : 0 < khat_i - 1 := by
      rw [hkhat_sub]; exact div_pos hbeta1_pos hdiff_pos
    have hkhat_pos : 0 < khat_i := by linarith
    let phi_j : ℝ → ℝ := fun t_j ↦
      (1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ ((delta_j - 1) * khat_i)
    have hphi_cont : Continuous phi_j := by
      dsimp [phi_j]
      refine ((continuous_const.add hfjc2.continuous).rpow_const fun t ↦
        Or.inl (by change 1 + fj t ≠ 0; linarith [hfj0 t])).mul ?_
      exact ((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
        fun t ↦ Or.inl (gammaWeight_pos |t|).ne'
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -T3) (b := T3)).exists_bound_of_continuousOn
      hphi_cont.continuousOn
    let C_hi : ℝ := max (1 + c5) 1
    have hC_hi_ge1 : 1 ≤ C_hi := le_max_right _ _
    have hC_hi_pos : 0 < C_hi := zero_lt_one.trans_le hC_hi_ge1
    let C : ℝ := max (C_hi ^ (khat_i - 1)) (max M0 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C, hC_pos, fun t_j ↦ ?_⟩
    by_cases ht : T3 ≤ |t_j|
    · obtain ⟨_, h_hi⟩ := hasym_j t_j ht
      let q_j : ℝ := if t_j < 0 then qNeg_j else qPos_j
      have hqj_mem : q_j ∈ ({qPos_j, qNeg_j} : Set ℝ) := by
        dsimp [q_j]; split_ifs <;> simp
      have hqj_gt1 : 1 < q_j := by dsimp [q_j]; split_ifs <;> assumption
      have hasym_eq : gammaAsymPow qPos_j qNeg_j t_j = gammaWeight |t_j| ^ (q_j / 2) := by
        rw [gammaAsymPow_def]; dsimp [q_j]; split_ifs <;> rfl
      rw [hasym_eq] at h_hi
      have hgam_ge1 : 1 ≤ gammaWeight |t_j| ^ (q_j / 2) :=
        one_le_gammaWeight_rpow (by linarith) _
      have h1pf_le : 1 + fj t_j ≤ C_hi * gammaWeight |t_j| ^ (q_j / 2) := by
        calc
          1 + fj t_j ≤ 1 * gammaWeight |t_j| ^ (q_j / 2) + c5 * gammaWeight |t_j| ^ (q_j / 2) := by
              linarith
          _ = (1 + c5) * gammaWeight |t_j| ^ (q_j / 2) := by ring
          _ ≤ C_hi * gammaWeight |t_j| ^ (q_j / 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (gammaWeight_rpow_pos _ _).le
      have h1pf_pos : 0 < 1 + fj t_j := by linarith [hfj0 t_j]
      have hpow_split : (1 + fj t_j) ^ khat_i = (1 + fj t_j) * (1 + fj t_j) ^ (khat_i - 1) := by
        conv_lhs => rw [show khat_i = 1 + (khat_i - 1) by ring]
        rw [Real.rpow_add h1pf_pos, Real.rpow_one]
      have hsub_rpow : (1 + fj t_j) ^ (khat_i - 1) ≤
          C_hi ^ (khat_i - 1) * gammaWeight |t_j| ^ ((q_j / 2) * (khat_i - 1)) := by
        calc
          (1 + fj t_j) ^ (khat_i - 1)
            ≤ (C_hi * gammaWeight |t_j| ^ (q_j / 2)) ^ (khat_i - 1) :=
                Real.rpow_le_rpow h1pf_pos.le h1pf_le hkhat_sub_pos.le
          _ = C_hi ^ (khat_i - 1) * (gammaWeight |t_j| ^ (q_j / 2)) ^ (khat_i - 1) :=
                Real.mul_rpow hC_hi_pos.le (gammaWeight_rpow_pos _ _).le
          _ = C_hi ^ (khat_i - 1) * gammaWeight |t_j| ^ ((q_j / 2) * (khat_i - 1)) := by
                rw [← Real.rpow_mul (gammaWeight_pos |t_j|).le]
      have h_exp_ineq := hiter2 q_i hqi_mem q_j hqj_mem
      dsimp only at h_exp_ineq
      have hexp_le : (q_j / 2) * (khat_i - 1) ≤
          (1 - delta_j) * khat_i + (1 - delta_j) * (tau / 2) := by
        rw [hkhat_sub]
        have hhalf := div_lt_div_of_pos_right h_exp_ineq (by norm_num : (0 : ℝ) < 2)
        dsimp [khat_i, omega_i, beta_i]
        ring_nf at hhalf ⊢
        linarith
      have hgam_exp : gammaWeight |t_j| ^ ((q_j / 2) * (khat_i - 1)) ≤
          gammaWeight |t_j| ^ ((1 - delta_j) * khat_i + (1 - delta_j) * (tau / 2)) :=
        gammaWeight_rpow_le_gammaWeight_rpow hexp_le _
      have hgam_cancel : gammaWeight |t_j| ^ ((1 - delta_j) * khat_i + (1 - delta_j) * (tau / 2)) *
          gammaWeight |t_j| ^ ((delta_j - 1) * khat_i) =
          gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2)) := by
        rw [← Real.rpow_add (gammaWeight_pos |t_j|)]
        congr 1; ring
      calc
        (1 + fj t_j) ^ khat_i * gammaWeight |t_j| ^ ((delta_j - 1) * khat_i)
          = (1 + fj t_j) * ((1 + fj t_j) ^ (khat_i - 1) *
              gammaWeight |t_j| ^ ((delta_j - 1) * khat_i)) := by rw [hpow_split]; ring
        _ ≤ (1 + fj t_j) * ((C_hi ^ (khat_i - 1) *
              gammaWeight |t_j| ^ ((1 - delta_j) * khat_i + (1 - delta_j) * (tau / 2))) *
              gammaWeight |t_j| ^ ((delta_j - 1) * khat_i)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (hsub_rpow.trans (mul_le_mul_of_nonneg_left hgam_exp (by positivity)))
                (gammaWeight_rpow_pos _ _).le)
              h1pf_pos.le
        _ = C_hi ^ (khat_i - 1) * ((1 + fj t_j) *
              (gammaWeight |t_j| ^ ((1 - delta_j) * khat_i + (1 - delta_j) * (tau / 2)) *
                gammaWeight |t_j| ^ ((delta_j - 1) * khat_i))) := by ring
        _ = C_hi ^ (khat_i - 1) * ((1 + fj t_j) *
              gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2))) := by rw [hgam_cancel]
        _ ≤ C * ((1 + fj t_j) * gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg h1pf_pos.le (gammaWeight_rpow_pos _ _).le)
    · push Not at ht
      have ht_mem : t_j ∈ Icc (-T3) T3 := abs_le.mp ht.le
      have hphi_nn : 0 ≤ phi_j t_j :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hfj0 t_j]) _) (gammaWeight_rpow_pos _ _).le
      have h1 : phi_j t_j ≤ C := by
        have := hM0 t_j ht_mem
        rw [Real.norm_of_nonneg hphi_nn] at this
        exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
      have hrhs_ge1 : 1 ≤ (1 + fj t_j) * gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2)) :=
        one_le_mul_of_one_le_of_one_le (by linarith [hfj0 t_j])
          (one_le_gammaWeight_rpow (mul_nonneg hv_pos.le (div_nonneg htau zero_le_two)) _)
      calc
        phi_j t_j ≤ C := h1
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * ((1 + fj t_j) * gammaWeight |t_j| ^ ((1 - delta_j) * (tau / 2))) :=
            mul_le_mul_of_nonneg_left hrhs_ge1 hC_pos.le
  obtain ⟨C_pos, hC_pos, h_pos_bound⟩ :=
    hsingle qPos_i (by simp) (qLower_le_pos qPos_i qNeg_i)
  obtain ⟨C_neg, hC_neg, h_neg_bound⟩ :=
    hsingle qNeg_i (by simp) (qLower_le_neg qPos_i qNeg_i)
  refine ⟨max C_pos C_neg, lt_of_lt_of_le hC_pos (le_max_left _ _), fun t_i t_j ↦ ?_⟩
  dsimp only
  by_cases hti : t_i < 0
  · simp only [hti, ↓reduceIte]
    exact (h_neg_bound t_j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (by linarith [hfj0 t_j]) (gammaWeight_rpow_pos _ _).le))
  · simp only [hti, ↓reduceIte]
    exact (h_pos_bound t_j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (by linarith [hfj0 t_j]) (gammaWeight_rpow_pos _ _).le))

/-- **One-step inductive higher-integrability estimate (`(\ref{iter 3})`–`(\ref{iter 16})`).**
Assume `IsRegularGrowthComponent` for every component and `IsAdmissibleExponentGap`.
Fix open sets $\overline{V} \subseteq D$ with $\mathrm{vol}(V) < \infty$, a smooth cutoff
$\eta \in C_c^\infty(V)$ ($0 \le \eta \le 1$, $\|\nabla \eta\| \le c_\eta / r$), and uniform
bounds $M_0, E_0, B_{\mathrm{prev}} \ge 0$. Then there exist $\gamma_i > -1/2 + \theta_i$,
$k_i \ge 1$, and a uniform constant $C_i > 0$ such that for every regular local minimizer
$u \in E_f(D)$ with $\|u\|_{L^\infty(D)} \le M_0$, $J[u, D] \le E_0$, and
$\int_V f_j(\partial_j u) \Gamma^{1/2}(|\partial_j u|)\,dx \le B_{\mathrm{prev}}$ for all $j < i$,
$$\int_V f_i(\partial_i u) \Gamma^{1+\gamma_i}(|\partial_i u|) \eta^{2k_i}\,dx \le C_i.$$ -/
theorem iteration_step_integral_bound {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta)
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (i : Fin n)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {M0 E0 Bprev : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) (hBprev : 0 ≤ Bprev) :
    ∃ gamma_i : ℝ, -(1 / 2 : ℝ) + theta i < gamma_i ∧
      ∃ k_i : ℕ, 1 ≤ k_i ∧ ∃ C_i > (0 : ℝ),
        ∀ {u : W1p volume D 1} (_hreg : IsRegularSobolevFun D u)
          (_hmin : IsLocalMinimizer f D u)
          (_hu_linf : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.value u x| ≤ M0)
          (_hu_energy : splittingEnergy f D u ≤ E0)
          (_hu_prev : ∀ j : Fin n, j < i →
            (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
              f j (W1p.gradient u x j) *
                gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) ≤ Bprev)
          {u22 : Wkp volume V 2 2}
          (_hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
            W1p.value u)
          {di : W1p volume V 2}
          (_hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
            (EuclideanSpace.single i 1)),
          (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) *
              (η x) ^ (2 * k_i)) ≤ C_i := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  -- Step 1: Select `(eps_i, gamma_i)` from `IsAdmissibleExponentGap`.
  obtain ⟨eps_i, gamma_i, heps_lo, heps_hi, heps_hi_q, hgamma_lo, hiter1_fwd, hiter1_bwd⟩ :=
    exists_params_of_admissible_gap hf hgap i
  have hfi_spec := (isRegularGrowthComponent_def (f i) (delta i) (theta i) (qPos i) (qNeg i)).mp
    (hf i)
  obtain ⟨hfi0, hfic2, hfipos, _, _, _, hqPos_i, hqNeg_i, hdelta_i, htheta_i, _, _,
    ⟨c4_i, hc4_i, _, _, T3_i, hT3_i, hasym_i⟩⟩ := hfi_spec
  let β_i : ℝ := gamma_i + eps_i
  have hbeta : -(1 / 2 : ℝ) < β_i := by dsimp [β_i]; linarith
  have hbeta1_pos : 0 < 1 + β_i := by dsimp [β_i]; linarith
  -- Step 2: Apply Proposition 4.2 (`off_diagonal_hessian_bound`).
  obtain ⟨k_42, hk_42⟩ := off_diagonal_hessian_bound hf hVD hV_fin i
    η hη0 hη1 hcη hr hgradη heps_lo heps_hi hbeta hM0
  -- Step 3: Lower bound `Γ(|t_i|)^(1 + ω_i(t_i))` in terms of `f_i(t_i) * Γ(|t_i|)^(1 + γ_i)`.
  let ω_pos : ℝ := qPos i / 2 + gamma_i
  let ω_neg : ℝ := qNeg i / 2 + gamma_i
  let κ_pos : ℝ := (1 + ω_pos) / (1 + β_i)
  let κ_neg : ℝ := (1 + ω_neg) / (1 + β_i)
  let khat_pos : ℝ := (1 + ω_pos) / (ω_pos - β_i)
  let khat_neg : ℝ := (1 + ω_neg) / (ω_neg - β_i)
  have hdiff_pos_gt : 0 < ω_pos - β_i := by
    have : qLower (qPos i) (qNeg i) ≤ qPos i := qLower_le_pos _ _
    dsimp [ω_pos, β_i]; linarith
  have hdiff_neg_gt : 0 < ω_neg - β_i := by
    have : qLower (qPos i) (qNeg i) ≤ qNeg i := qLower_le_neg _ _
    dsimp [ω_neg, β_i]; linarith
  have hκ_pos_gt1 : 1 < κ_pos := (one_lt_div hbeta1_pos).mpr (by linarith)
  have hκ_neg_gt1 : 1 < κ_neg := (one_lt_div hbeta1_pos).mpr (by linarith)
  have hkhat_pos_gt1 : 1 < khat_pos := (one_lt_div hdiff_pos_gt).mpr (by linarith)
  have hkhat_neg_gt1 : 1 < khat_neg := (one_lt_div hdiff_neg_gt).mpr (by linarith)
  let C_low_i : ℝ := gammaWeight T3_i ^ max (1 + ω_pos) (1 + ω_neg)
  have hC_low_i_pos : 0 < C_low_i := gammaWeight_rpow_pos _ _
  have h_asym_i_inv : ∀ t_i : ℝ,
      let q_i := if t_i < 0 then qNeg i else qPos i
      let ω_i := q_i / 2 + gamma_i
      gammaWeight |t_i| ^ (1 + ω_i) ≤
        c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) + C_low_i := by
    intro t_i q_i ω_i
    by_cases ht : T3_i ≤ |t_i|
    · obtain ⟨h_lo, _⟩ := hasym_i t_i ht
      have hasym_eq : gammaAsymPow (qPos i) (qNeg i) t_i = gammaWeight |t_i| ^ (q_i / 2) := by
        rw [gammaAsymPow_def]; dsimp [q_i]; split_ifs <;> rfl
      rw [hasym_eq] at h_lo
      have hgam_le : gammaWeight |t_i| ^ (q_i / 2) ≤ c4_i⁻¹ * f i t_i := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc4_i]
        linarith
      have hmain : gammaWeight |t_i| ^ (1 + ω_i) ≤
          c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) := by
        calc
          gammaWeight |t_i| ^ (1 + ω_i)
            = gammaWeight |t_i| ^ (q_i / 2) * gammaWeight |t_i| ^ (1 + gamma_i) := by
                rw [← Real.rpow_add (gammaWeight_pos |t_i|)]
                dsimp [ω_i]; congr 1; ring
          _ ≤ (c4_i⁻¹ * f i t_i) * gammaWeight |t_i| ^ (1 + gamma_i) :=
              mul_le_mul_of_nonneg_right hgam_le (gammaWeight_rpow_pos _ _).le
          _ = c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) := by ring
      exact hmain.trans (le_add_of_nonneg_right hC_low_i_pos.le)
    · push Not at ht
      have hgam_le_T : gammaWeight |t_i| ≤ gammaWeight T3_i := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hsq : |t_i| ^ 2 ≤ T3_i ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
        rw [sq_abs] at hsq
        linarith
      have hexp_le : 1 + ω_i ≤ max (1 + ω_pos) (1 + ω_neg) := by
        dsimp [ω_i, q_i, ω_pos, ω_neg]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
      have hmax_nn : 0 ≤ max (1 + ω_pos) (1 + ω_neg) := by
        have : 0 ≤ 1 + ω_pos := by dsimp [ω_pos]; linarith
        exact this.trans (le_max_left _ _)
      have h1 : gammaWeight |t_i| ^ (1 + ω_i) ≤ C_low_i := by
        calc
          gammaWeight |t_i| ^ (1 + ω_i)
            ≤ gammaWeight |t_i| ^ max (1 + ω_pos) (1 + ω_neg) :=
                gammaWeight_rpow_le_gammaWeight_rpow hexp_le _
          _ ≤ gammaWeight T3_i ^ max (1 + ω_pos) (1 + ω_neg) :=
                Real.rpow_le_rpow (gammaWeight_pos _).le hgam_le_T hmax_nn
      exact h1.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hc4_i.le)
        (mul_nonneg (hfi0 t_i) (gammaWeight_rpow_pos _ _).le)))
  -- Step 4: Fix `k ≥ max (max k_42 1) (max (Nat.ceil khat_pos + 1) (Nat.ceil khat_neg + 1))`.
  let k : ℕ := max (max k_42 1) (max (Nat.ceil khat_pos + 1) (Nat.ceil khat_neg + 1))
  have hk_ge_42 : k_42 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk_ge1 : 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hk_gt_pos : Nat.ceil khat_pos < k :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans (le_max_right _ _))
  have hk_gt_neg : Nat.ceil khat_neg < k :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_right _ _))
  have hkhat_pos_le : khat_pos ≤ (k : ℝ) - 1 := by
    have : Nat.ceil khat_pos ≤ k - 1 := Nat.le_sub_one_of_lt hk_gt_pos
    have hcast := Nat.cast_le (α := ℝ).mpr this
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    exact (Nat.le_ceil khat_pos).trans hcast
  have hkhat_neg_le : khat_neg ≤ (k : ℝ) - 1 := by
    have : Nat.ceil khat_neg ≤ k - 1 := Nat.le_sub_one_of_lt hk_gt_neg
    have hcast := Nat.cast_le (α := ℝ).mpr this
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    exact (Nat.le_ceil khat_neg).trans hcast
  obtain ⟨C_42, hC_42, h42_all⟩ := hk_42 k hk_ge_42
  -- Step 5: Bound each off-diagonal integral `j ∈ univ.erase i` uniformly in `u` using `(\ref{pre
  -- 1})`,
  -- Young, `mixed_term_pointwise_bound`, and either `E0` (`i < j`) or `Bprev` (`j < i`).
  let ε_Y : ℝ := 1 / (2 * ((n : ℝ) + 1) * C_42 * (c4_i⁻¹ + 1))
  have hε_Y_pos : 0 < ε_Y := by positivity
  have hj_bound : ∀ j ∈ Finset.univ.erase i,
      ∃ C_j > (0 : ℝ),
        ∀ {u : W1p volume D 1}, IsRegularSobolevFun D u → IsLocalMinimizer f D u →
          splittingEnergy f D u ≤ E0 →
          (∀ m : Fin n, m < i →
            (∫ x in Vs, f m (W1p.gradient u x m) *
              gammaWeight |W1p.gradient u x m| ^ ((1 : ℝ) / 2)) ≤ Bprev) →
          (∫ x in Vs, deriv (deriv (f j)) (W1p.gradient u x j) *
            gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) ≤
          ε_Y * c4_i⁻¹ * (∫ x in Vs, f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) + C_j := by
    intro j hj_mem
    have hji_ne : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    have hfj_spec := (isRegularGrowthComponent_def (f j) (delta j) (theta j) (qPos j) (qNeg j)).mp
      (hf j)
    obtain ⟨hfj0, hfjc2, hfjpos, _, _, _, hqPos_j, hqNeg_j, hdelta_j, htheta_j, _,
      ⟨c1_j, hc1_j, _, _, _, _, ⟨T1_j, _, hstr_j⟩⟩,
      ⟨c4_j, hc4_j, _, _, T3_j, _, hasym_j⟩⟩ := hfj_spec
    have hvj_pos : 0 < 1 - delta j := by linarith
    -- Global bound `f''_j(t_j) ≤ C_j1 * (1 + f_j(t_j)) * Γ(|t_j|)^(delta_j - 1)`.
    have hfjc2_cont : Continuous (deriv (deriv (f j))) :=
      (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfjc2).2.2).continuous_deriv le_rfl
    let φ_j1 : ℝ → ℝ := fun t ↦ deriv (deriv (f j)) t * gammaWeight |t| ^ (1 - delta j)
    have hφ_j1_cont : Continuous φ_j1 :=
      hfjc2_cont.mul (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
        fun t ↦ Or.inl (gammaWeight_pos |t|).ne')
    obtain ⟨Mj1, hMj1⟩ := (isCompact_Icc (a := -T1_j) (b := T1_j)).exists_bound_of_continuousOn
      hφ_j1_cont.continuousOn
    let C_j1 : ℝ := max (max c1_j⁻¹ Mj1) 1
    have hC_j1_pos : 0 < C_j1 := zero_lt_one.trans_le (le_max_right _ _)
    have hfpp_j_bound : ∀ t_j : ℝ,
        deriv (deriv (f j)) t_j ≤
          C_j1 * (1 + f j t_j) * gammaWeight |t_j| ^ (delta j - 1) := fun t_j ↦ by
      have hgam_inv :
          gammaWeight |t_j| ^ (1 - delta j) * gammaWeight |t_j| ^ (delta j - 1) = 1 := by
        rw [← Real.rpow_add (gammaWeight_pos |t_j|),
          show 1 - delta j + (delta j - 1) = 0 by ring, Real.rpow_zero]
      by_cases ht : T1_j ≤ |t_j|
      · obtain ⟨h_lo, _, _⟩ := hstr_j t_j ht
        have h1 : φ_j1 t_j ≤ c1_j⁻¹ * f j t_j := by
          dsimp [φ_j1]
          rw [← div_eq_inv_mul, le_div_iff₀ hc1_j]
          linarith
        calc
          deriv (deriv (f j)) t_j
            = φ_j1 t_j * gammaWeight |t_j| ^ (delta j - 1) := by
                dsimp [φ_j1]; rw [mul_assoc, hgam_inv, mul_one]
          _ ≤ (c1_j⁻¹ * f j t_j) * gammaWeight |t_j| ^ (delta j - 1) :=
                mul_le_mul_of_nonneg_right h1 (gammaWeight_rpow_pos _ _).le
          _ ≤ (C_j1 * (1 + f j t_j)) * gammaWeight |t_j| ^ (delta j - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
                    (by linarith) (hfj0 t_j) hC_j1_pos.le)
                  (gammaWeight_rpow_pos _ _).le
      · push Not at ht
        have ht_mem : t_j ∈ Icc (-T1_j) T1_j := abs_le.mp ht.le
        have h1 : φ_j1 t_j ≤ Mj1 := by
          have := hMj1 t_j ht_mem
          rwa [Real.norm_of_nonneg
            (mul_nonneg (hfjpos t_j).le (gammaWeight_rpow_pos _ _).le)] at this
        calc
          deriv (deriv (f j)) t_j
            = φ_j1 t_j * gammaWeight |t_j| ^ (delta j - 1) := by
                dsimp [φ_j1]; rw [mul_assoc, hgam_inv, mul_one]
          _ ≤ (Mj1 * 1) * gammaWeight |t_j| ^ (delta j - 1) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right h1 (gammaWeight_rpow_pos _ _).le
          _ ≤ (C_j1 * (1 + f j t_j)) * gammaWeight |t_j| ^ (delta j - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
                    (by linarith [hfj0 t_j]) zero_le_one hC_j1_pos.le)
                  (gammaWeight_rpow_pos _ _).le
    -- Choose `tau = 0` when `i < j` and `tau = (1 - delta j)⁻¹` when `j < i`.
    let tau : ℝ := if i < j then 0 else (1 - delta j)⁻¹
    have htau_nn : 0 ≤ tau := by
      dsimp [tau]; split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr hvj_pos.le
    have hprop51 : ∀ q_i ∈ ({qPos i, qNeg i} : Set ℝ), ∀ q_j ∈ ({qPos j, qNeg j} : Set ℝ),
        let beta_i := gamma_i + eps_i
        let omega_i := q_i / 2 + gamma_i
        let vartheta_j := 1 - delta j
        q_j * ((1 + beta_i) / (omega_i - beta_i)) <
          2 * vartheta_j * ((1 + q_i / 2 + gamma_i) / (omega_i - beta_i)) + tau * vartheta_j := by
      intro q_i hqi_mem q_j hqj_mem
      have hqi_lo : qLower (qPos i) (qNeg i) ≤ q_i := by
        rcases hqi_mem with rfl | hmem
        · exact qLower_le_pos _ _
        · rw [Set.mem_singleton_iff] at hmem; rw [hmem]; exact qLower_le_neg _ _
      have hqj_hi : q_j ≤ qUpper (qPos j) (qNeg j) := by
        rcases hqj_mem with rfl | hmem
        · exact pos_le_qUpper _ _
        · rw [Set.mem_singleton_iff] at hmem; rw [hmem]; exact neg_le_qUpper _ _
      refine (iteration_exponent_inequality
        (by linarith : delta j < 1) htheta_i htau_nn heps_lo heps_hi_q hgamma_lo ?_
        hqi_lo hqj_hi).2
      intro hreg
      dsimp [tau]
      split_ifs with hij
      · exact hiter1_fwd j hij hreg
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hji_ne
        exact hiter1_bwd j hji hreg
    obtain ⟨C6, hC6_pos, hmix6⟩ :=
      mixed_term_pointwise_bound (hf j) htau_nn heps_hi_q hbeta hprop51
    -- Pointwise Young inequality with exponent `κ_i(t_i) ∈ {κ_pos, κ_neg}`.
    let C_Y_max : ℝ := max
      (ε_Y ^ (-(1 / (κ_pos - 1))) * C_j1 ^ khat_pos)
      (ε_Y ^ (-(1 / (κ_neg - 1))) * C_j1 ^ khat_neg)
    have hC_Y_pos : 0 < C_Y_max := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let C_tot6 : ℝ := C_Y_max * C6
    have hC_tot6_pos : 0 < C_tot6 := mul_pos hC_Y_pos hC6_pos
    let B_j : ℝ := if i < j then volume.real Vs + E0
      else gammaWeight T3_j ^ ((1 : ℝ) / 2) * volume.real Vs + c4_j⁻¹ * E0 + Bprev
    have hB_j_nn : 0 ≤ B_j := by
      have hvol_nn : 0 ≤ volume.real Vs := ENNReal.toReal_nonneg
      dsimp [B_j]
      split_ifs
      · linarith
      · have hgam_pos := (gammaWeight_rpow_pos ((1 : ℝ) / 2) T3_j).le
        have hc4_nn : 0 ≤ c4_j⁻¹ := inv_nonneg.mpr hc4_j.le
        positivity
    let C_j : ℝ := ε_Y * C_low_i * volume.real Vs + C_tot6 * B_j + 1
    have hCj_pos : 0 < C_j := by
      have hvol_nn : 0 ≤ volume.real Vs := ENNReal.toReal_nonneg
      dsimp [C_j]
      positivity
    refine ⟨C_j, hCj_pos, fun {u} hreg hmin hu_energy hu_prev ↦ ?_⟩
    have hpt_j : ∀ x,
        deriv (deriv (f j)) (W1p.gradient u x j) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2) ≤
        ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
        ε_Y * C_low_i +
        C_tot6 * ((1 + f j (W1p.gradient u x j)) *
          gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) := fun x ↦ by
      set t_i : ℝ := W1p.gradient u x i
      set t_j : ℝ := W1p.gradient u x j
      let q_i : ℝ := if t_i < 0 then qNeg i else qPos i
      let ω_i : ℝ := q_i / 2 + gamma_i
      let κ_i : ℝ := (1 + ω_i) / (1 + β_i)
      let khat_i : ℝ := (1 + ω_i) / (ω_i - β_i)
      have hκ_gt1 : 1 < κ_i := by
        dsimp [κ_i, ω_i, q_i]; split_ifs
        · exact hκ_neg_gt1
        · exact hκ_pos_gt1
      have hκ_pos_gt0 : 0 < κ_i := zero_lt_one.trans hκ_gt1
      have hκ_ratio : κ_i / (κ_i - 1) = khat_i := by
        dsimp [κ_i, khat_i]
        have hdiff_i : 0 < ω_i - β_i := by
          dsimp [ω_i, q_i]; split_ifs
          · exact hdiff_neg_gt
          · exact hdiff_pos_gt
        field_simp [hbeta1_pos.ne', hdiff_i.ne']
        ring
      have hkhat_le_km1 : khat_i ≤ (k : ℝ) - 1 := by
        dsimp [khat_i, ω_i, q_i]; split_ifs
        · exact hkhat_neg_le
        · exact hkhat_pos_le
      have hη_rpow : (η x) ^ (2 * k - 2) =
          ((η x) ^ (2 * k)) ^ (1 / κ_i) * (η x) ^ ((2 : ℝ) * ((k : ℝ) - khat_i) / khat_i) := by
        have hkhat_gt0 : 0 < khat_i := by
          dsimp [khat_i, ω_i, q_i]; split_ifs
          · exact zero_lt_one.trans hkhat_neg_gt1
          · exact zero_lt_one.trans hkhat_pos_gt1
        have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - khat_i) / khat_i := by
          have : 0 ≤ (k : ℝ) - khat_i := by linarith
          positivity
        rw [← Real.rpow_natCast (η x) (2 * k - 2), ← Real.rpow_natCast (η x) (2 * k),
          ← Real.rpow_mul (hη0 x), ← Real.rpow_add_of_nonneg (hη0 x)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one hκ_pos_gt0.le)) hpos_exp]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast
        have hinv_sum : 1 / κ_i + 1 / khat_i = 1 := by
          rw [← hκ_ratio]
          field_simp [hκ_pos_gt0.ne', (sub_pos.mpr hκ_gt1).ne']
          ring
        have h2k_eq : (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i) =
            (2 : ℝ) * (k : ℝ) := by
          calc
            (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i)
              = (2 : ℝ) * (k : ℝ) * (1 / κ_i + 1 / khat_i) := by ring
            _ = (2 : ℝ) * (k : ℝ) * 1 := by rw [hinv_sum]
            _ = (2 : ℝ) * (k : ℝ) := mul_one _
        calc
          (2 : ℝ) * (k : ℝ) - 2
            = ((2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * (k : ℝ) * (1 / khat_i)) - 2 := by
                rw [h2k_eq]
          _ = (2 : ℝ) * (k : ℝ) * (1 / κ_i) + (2 : ℝ) * ((k : ℝ) - khat_i) / khat_i := by
                field_simp [hkhat_gt0.ne']
                ring
      have hη_rem_le1 : (η x) ^ ((2 : ℝ) * ((k : ℝ) - khat_i) / khat_i) ≤ 1 := by
        have hkhat_gt0 : 0 < khat_i := by
          dsimp [khat_i, ω_i, q_i]; split_ifs
          · exact zero_lt_one.trans hkhat_neg_gt1
          · exact zero_lt_one.trans hkhat_pos_gt1
        have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - khat_i) / khat_i := by
          have : 0 ≤ (k : ℝ) - khat_i := by linarith
          positivity
        exact Real.rpow_le_one (hη0 x) (hη1 x) hpos_exp
      let A : ℝ := gammaWeight |t_i| ^ (1 + ω_i) * (η x) ^ (2 * k)
      let B : ℝ := C_j1 * (1 + f j t_j) * gammaWeight |t_j| ^ (delta j - 1)
      have hA_nn : 0 ≤ A := mul_nonneg (gammaWeight_rpow_pos _ _).le (pow_nonneg (hη0 x) _)
      have hB_nn : 0 ≤ B :=
        mul_nonneg (mul_nonneg hC_j1_pos.le (by linarith [hfj0 t_j]))
          (gammaWeight_rpow_pos _ _).le
      have hA_rpow : gammaWeight |t_i| ^ (1 + β_i) * (η x) ^ (2 * k - 2) ≤ A ^ (1 / κ_i) := by
        have hgam_eq : (gammaWeight |t_i| ^ (1 + ω_i)) ^ (1 / κ_i) =
            gammaWeight |t_i| ^ (1 + β_i) := by
          have hqi_gt1 : 1 < q_i := by dsimp [q_i]; split_ifs <;> assumption
          have h1ω : 0 < 1 + ω_i := by dsimp [ω_i]; linarith
          rw [← Real.rpow_mul (gammaWeight_pos |t_i|).le]
          congr 1
          dsimp [κ_i]
          field_simp [h1ω.ne', hbeta1_pos.ne']
        dsimp [A]
        rw [Real.mul_rpow (gammaWeight_rpow_pos _ _).le (pow_nonneg (hη0 x) _), hgam_eq,
          hη_rpow, ← mul_assoc]
        exact mul_le_of_le_one_right
          (mul_nonneg (gammaWeight_rpow_pos _ _).le
            (Real.rpow_nonneg (pow_nonneg (hη0 x) _) _)) hη_rem_le1
      have hyoung := weighted_young_rpow hκ_gt1 hA_nn hB_nn hε_Y_pos
      have hB_rpow : ε_Y ^ (-(1 / (κ_i - 1))) * B ^ (κ_i / (κ_i - 1)) ≤
          C_tot6 * ((1 + f j t_j) * gammaWeight |t_j| ^ ((1 - delta j) * (tau / 2))) := by
        rw [hκ_ratio]
        dsimp [B]
        have hC_split : (C_j1 * (1 + f j t_j) * gammaWeight |t_j| ^ (delta j - 1)) ^ khat_i =
            C_j1 ^ khat_i * ((1 + f j t_j) ^ khat_i *
              gammaWeight |t_j| ^ ((delta j - 1) * khat_i)) := by
          rw [Real.mul_rpow (mul_nonneg hC_j1_pos.le (by linarith [hfj0 t_j]))
              (gammaWeight_rpow_pos _ _).le,
            Real.mul_rpow hC_j1_pos.le (by linarith [hfj0 t_j]),
            ← Real.rpow_mul (gammaWeight_pos |t_j|).le, mul_assoc]
        have hCY_le : ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i ≤ C_Y_max := by
          dsimp [C_Y_max, κ_i, khat_i, ω_i, q_i]; split_ifs
          · exact le_max_right _ _
          · exact le_max_left _ _
        have h6 := hmix6 t_i t_j
        dsimp only at h6
        calc
          ε_Y ^ (-(1 / (κ_i - 1))) *
              (C_j1 * (1 + f j t_j) * gammaWeight |t_j| ^ (delta j - 1)) ^ khat_i
            = (ε_Y ^ (-(1 / (κ_i - 1))) * C_j1 ^ khat_i) *
                ((1 + f j t_j) ^ khat_i * gammaWeight |t_j| ^ ((delta j - 1) * khat_i)) := by
                rw [hC_split]; ring
          _ ≤ C_Y_max * (C6 * ((1 + f j t_j) *
                gammaWeight |t_j| ^ ((1 - delta j) * (tau / 2)))) :=
              mul_le_mul hCY_le h6
                (mul_nonneg (Real.rpow_nonneg (by linarith [hfj0 t_j]) _)
                  (gammaWeight_rpow_pos _ _).le)
                hC_Y_pos.le
          _ = C_tot6 * ((1 + f j t_j) *
                gammaWeight |t_j| ^ ((1 - delta j) * (tau / 2))) := by
              dsimp [C_tot6]; ring
      have hA_le := h_asym_i_inv t_i
      dsimp only at hA_le
      have hA_η : ε_Y * A ≤
          ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
            ε_Y * C_low_i := by
        dsimp [A]
        have hη_le1 : (η x) ^ (2 * k) ≤ 1 := pow_le_one₀ (hη0 x) (hη1 x)
        calc
          ε_Y * (gammaWeight |t_i| ^ (1 + ω_i) * (η x) ^ (2 * k))
            ≤ ε_Y * ((c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i)) + C_low_i) *
                (η x) ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hA_le (pow_nonneg (hη0 x) _)) hε_Y_pos.le
          _ = ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
                ε_Y * C_low_i * (η x) ^ (2 * k) := by ring
          _ ≤ ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
                ε_Y * C_low_i * 1 :=
              add_le_add_right (mul_le_mul_of_nonneg_left hη_le1 (by positivity)) _
          _ = ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
                ε_Y * C_low_i := by ring
      calc
        deriv (deriv (f j)) t_j * gammaWeight |t_i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)
          ≤ B * gammaWeight |t_i| ^ (1 + β_i) * (η x) ^ (2 * k - 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hfpp_j_bound t_j) (gammaWeight_rpow_pos _ _).le)
                (pow_nonneg (hη0 x) _)
        _ = B * (gammaWeight |t_i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) := by ring
        _ ≤ B * A ^ (1 / κ_i) := mul_le_mul_of_nonneg_left hA_rpow hB_nn
        _ = A ^ (1 / κ_i) * B := mul_comm _ _
        _ ≤ ε_Y * A + ε_Y ^ (-(1 / (κ_i - 1))) * B ^ (κ_i / (κ_i - 1)) := hyoung
        _ ≤ (ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
              ε_Y * C_low_i) +
              C_tot6 * ((1 + f j t_j) * gammaWeight |t_j| ^ ((1 - delta j) * (tau / 2))) :=
            add_le_add hA_η hB_rpow
        _ = ε_Y * c4_i⁻¹ * (f i t_i * gammaWeight |t_i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
              ε_Y * C_low_i +
              C_tot6 * ((1 + f j t_j) * gammaWeight |t_j| ^ ((1 - delta j) * (tau / 2))) := by
            ring
    -- Integrability and uniform bound of `(1 + f_j(∂_j u)) * Γ(|∂_j u|)^((1 - delta_j)*(tau/2))`.
    have he_D : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x))
        (D : Set E) volume :=
      (isInEnergyClass_def f D u).mp hmin.isInEnergyClass
    have he_V : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x)) Vs volume :=
      he_D.mono_set hV_sub_D
    have hint_fj : IntegrableOn (fun x ↦ f j (W1p.gradient u x j)) Vs volume := by
      refine he_V.mono' (hfjc2.continuous.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply j).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hfj0 _), splittingIntegrand_def]
      exact Finset.single_le_sum (fun m _ ↦ ((hf m).nonneg _)) (Finset.mem_univ j)
    have hfj_int_le : (∫ x in Vs, f j (W1p.gradient u x j)) ≤ E0 := by
      calc
        (∫ x in Vs, f j (W1p.gradient u x j))
          ≤ ∫ x in Vs, splittingIntegrand f (W1p.gradient u x) :=
              integral_mono hint_fj he_V fun x ↦ by
                rw [splittingIntegrand_def]
                exact Finset.single_le_sum (fun m _ ↦ (hf m).nonneg _) (Finset.mem_univ j)
        _ ≤ ∫ x in (D : Set E), splittingIntegrand f (W1p.gradient u x) :=
              setIntegral_mono_set he_D
                (Eventually.of_forall fun x ↦
                  splittingIntegrand_nonneg (fun m ↦ (hf m).nonneg) _)
                (Eventually.of_forall fun x hx ↦ hV_sub_D hx)
        _ = splittingEnergy f D u := (splittingEnergy_def f D u).symm
        _ ≤ E0 := hu_energy
    obtain ⟨Mu, _, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
    let G_gam : ℝ → ℝ := fun p ↦ gammaWeight Mu ^ max p 0
    have hgam_le_coord : ∀ m : Fin n, ∀ p : ℝ, ∀ x, |W1p.gradient u x m| ≤ Mu →
        gammaWeight |W1p.gradient u x m| ^ p ≤ G_gam p := fun m p x hux ↦ by
      have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left p 0) |W1p.gradient u x m|
      have h2 : gammaWeight |W1p.gradient u x m| ≤ gammaWeight Mu := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hsq : |W1p.gradient u x m| ^ 2 ≤ Mu ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hux 2
        rw [sq_abs] at hsq
        linarith
      exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right p 0))
    have hgam_le : ∀ p : ℝ, ∀ x, |W1p.gradient u x i| ≤ Mu →
        gammaWeight |W1p.gradient u x i| ^ p ≤ G_gam p := hgam_le_coord i
    obtain ⟨Mfi, hMfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
      hfic2.continuous.continuousOn
    obtain ⟨Mfj, hMfj⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
      hfjc2.continuous.continuousOn
    obtain ⟨Mfppj, hMfppj⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
      hfjc2_cont.continuousOn
    let Mfi0 : ℝ := max Mfi 0
    let Mfj0 : ℝ := max Mfj 0
    let Mfppj0 : ℝ := max Mfppj 0
    have hint_j_rhs_and_bound : IntegrableOn
        (fun x ↦ (1 + f j (W1p.gradient u x j)) *
          gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) Vs volume ∧
        (∫ x in Vs, (1 + f j (W1p.gradient u x j)) *
          gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) ≤ B_j := by
      by_cases hij : i < j
      · have htau0 : (1 - delta j) * (tau / 2) = 0 := by simp [tau, hij]
        have hc1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Vs volume :=
          integrableOn_const (hs := hV_fin.ne) (hC := eNorm_ne_top)
        simp_rw [htau0, Real.rpow_zero, mul_one]
        refine ⟨hc1.add hint_fj, ?_⟩
        rw [integral_add hc1 hint_fj, setIntegral_const, smul_eq_mul, mul_one]
        simp only [B_j, hij, ↓reduceIte]
        linarith
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hji_ne
        have htau_half : (1 - delta j) * (tau / 2) = (1 : ℝ) / 2 := by
          simp only [tau, hij, ↓reduceIte]; field_simp [hvj_pos.ne']
        simp_rw [htau_half]
        have hgam_half_meas : AEStronglyMeasurable
            (fun x ↦ gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply j).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have hgam_half : IntegrableOn
            (fun x ↦ gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) Vs volume := by
          refine (integrableOn_const (C := G_gam ((1 : ℝ) / 2))
            (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hgam_half_meas ?_
          filter_upwards [hgrad_u_bound] with x hux
          rw [Real.norm_of_nonneg (gammaWeight_rpow_pos _ _).le]
          exact hgam_le_coord j ((1 : ℝ) / 2) x ((abs_le_norm_piLp (W1p.gradient u x) j).trans hux)
        have hfj_gam_half : IntegrableOn
            (fun x ↦ f j (W1p.gradient u x j) *
              gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) Vs volume := by
          have hmeas := (hfjc2.continuous.aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply j).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)).mul hgam_half_meas
          refine (integrableOn_const (C := Mfj0 * G_gam ((1 : ℝ) / 2))
            (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
          filter_upwards [hgrad_u_bound] with x hux
          have hj_abs : |W1p.gradient u x j| ≤ Mu :=
            (abs_le_norm_piLp (W1p.gradient u x) j).trans hux
          have hfj_le : f j (W1p.gradient u x j) ≤ Mfj0 :=
            (Real.norm_of_nonneg (hfj0 _)).symm.trans_le
              ((hMfj _ (abs_le.mp hj_abs)).trans (le_max_left Mfj 0))
          rw [Real.norm_of_nonneg (mul_nonneg (hfj0 _) (gammaWeight_rpow_pos _ _).le)]
          exact mul_le_mul hfj_le (hgam_le_coord j ((1 : ℝ) / 2) x hj_abs)
            (gammaWeight_rpow_pos _ _).le (le_max_right Mfj 0)
        have hadd_eq : (fun x ↦ (1 + f j (W1p.gradient u x j)) *
              gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) =
            fun x ↦ gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2) +
              f j (W1p.gradient u x j) * gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2) := by
          ext x; ring
        rw [hadd_eq]
        refine ⟨hgam_half.add hfj_gam_half, ?_⟩
        rw [integral_add hgam_half hfj_gam_half]
        have hgam_half_pt : ∀ t : ℝ, gammaWeight |t| ^ ((1 : ℝ) / 2) ≤
            gammaWeight T3_j ^ ((1 : ℝ) / 2) + c4_j⁻¹ * f j t := fun t ↦ by
          by_cases ht : T3_j ≤ |t|
          · obtain ⟨h_lo, _⟩ := hasym_j t ht
            have hql : 1 < qLower (qPos j) (qNeg j) := by
              rw [qLower_def]
              exact lt_min hqPos_j hqNeg_j
            have h1 : gammaWeight |t| ^ ((1 : ℝ) / 2) ≤ gammaAsymPow (qPos j) (qNeg j) t :=
              (gammaWeight_rpow_le_gammaWeight_rpow (by linarith) |t|).trans
                (gammaWeight_qLower_le_gammaAsymPow (qPos j) (qNeg j) t)
            have h2 : gammaAsymPow (qPos j) (qNeg j) t ≤ c4_j⁻¹ * f j t := by
              rw [← div_eq_inv_mul, le_div_iff₀ hc4_j]; linarith
            exact (h1.trans h2).trans (le_add_of_nonneg_left (gammaWeight_rpow_pos _ _).le)
          · push Not at ht
            have hgam_le_T : gammaWeight |t| ≤ gammaWeight T3_j := by
              rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
              have hsq : |t| ^ 2 ≤ T3_j ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
              rw [sq_abs] at hsq
              linarith
            have h1 : gammaWeight |t| ^ ((1 : ℝ) / 2) ≤ gammaWeight T3_j ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (gammaWeight_pos _).le hgam_le_T (by norm_num)
            exact h1.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc4_j.le) (hfj0 t)))
        have hcT : IntegrableOn (fun _ : E ↦ gammaWeight T3_j ^ ((1 : ℝ) / 2)) Vs volume :=
          integrableOn_const (hs := hV_fin.ne) (hC := eNorm_ne_top)
        have hgam_half_le : (∫ x in Vs, gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) ≤
            gammaWeight T3_j ^ ((1 : ℝ) / 2) * volume.real Vs + c4_j⁻¹ * E0 := by
          have h1 := integral_mono hgam_half (hcT.add (hint_fj.const_mul c4_j⁻¹))
            (fun x ↦ hgam_half_pt (W1p.gradient u x j))
          simp only [Pi.add_apply] at h1
          rw [integral_add hcT (hint_fj.const_mul c4_j⁻¹), setIntegral_const, smul_eq_mul,
            mul_comm (volume.real Vs), integral_const_mul] at h1
          have h2 : c4_j⁻¹ * (∫ x in Vs, f j (W1p.gradient u x j)) ≤ c4_j⁻¹ * E0 :=
            mul_le_mul_of_nonneg_left hfj_int_le (inv_nonneg.mpr hc4_j.le)
          linarith
        have hprev_j := hu_prev j hji
        simp only [B_j, hij, ↓reduceIte]
        linarith
    obtain ⟨hint_j_rhs, hI_j_le⟩ := hint_j_rhs_and_bound
    -- Integrability of LHS of `hpt_j` and RHS of `hpt_j` on `Vs`.
    have hint_lhs_j : IntegrableOn
        (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) Vs volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
            gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2))
          (volume.restrict Vs) := by
        have h1 := hfjc2_cont.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply j).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + β_i))
            (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k - 2)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * k - 2)).continuous.aestronglyMeasurable
        exact (h1.mul h2).mul h3
      refine (integrableOn_const (C := Mfppj0 * G_gam (1 + β_i))
        (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
      filter_upwards [hgrad_u_bound] with x hux
      have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
      have hj_mem : W1p.gradient u x j ∈ Icc (-Mu) Mu :=
        abs_le.mp ((abs_le_norm_piLp (W1p.gradient u x) j).trans hux)
      have hfppj_le : deriv (deriv (f j)) (W1p.gradient u x j) ≤ Mfppj0 :=
        (Real.norm_of_nonneg (hfjpos _).le).symm.trans_le
          ((hMfppj _ hj_mem).trans (le_max_left Mfppj 0))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfjpos _).le
        (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))]
      calc
        deriv (deriv (f j)) (W1p.gradient u x j) *
            gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)
          ≤ Mfppj0 * G_gam (1 + β_i) * 1 :=
              mul_le_mul (mul_le_mul hfppj_le
                (hgam_le (1 + β_i) x hi_abs) (gammaWeight_rpow_pos _ _).le (le_max_right Mfppj 0))
                (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
                (mul_nonneg (le_max_right Mfppj 0) (gammaWeight_rpow_pos _ _).le)
        _ = Mfppj0 * G_gam (1 + β_i) := mul_one _
    have hint_Li : IntegrableOn
        (fun x ↦ f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) Vs volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k))
          (volume.restrict Vs) := by
        have h1 := hfic2.continuous.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i))
            (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
        exact (h1.mul h2).mul h3
      refine (integrableOn_const (C := Mfi0 * G_gam (1 + gamma_i))
        (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
      filter_upwards [hgrad_u_bound] with x hux
      have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
      have hi_mem : W1p.gradient u x i ∈ Icc (-Mu) Mu := abs_le.mp hi_abs
      have hfi_le : f i (W1p.gradient u x i) ≤ Mfi0 :=
        (Real.norm_of_nonneg (hfi0 _)).symm.trans_le
          ((hMfi _ hi_mem).trans (le_max_left Mfi 0))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfi0 _)
        (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))]
      calc
        f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)
          ≤ Mfi0 * G_gam (1 + gamma_i) * 1 :=
              mul_le_mul (mul_le_mul hfi_le
                (hgam_le (1 + gamma_i) x hi_abs) (gammaWeight_rpow_pos _ _).le (le_max_right Mfi 0))
                (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
                (mul_nonneg (le_max_right Mfi 0) (gammaWeight_rpow_pos _ _).le)
        _ = Mfi0 * G_gam (1 + gamma_i) := mul_one _
    let rhs_j : E → ℝ := fun x ↦
      ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
      ε_Y * C_low_i +
      C_tot6 * ((1 + f j (W1p.gradient u x j)) *
        gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2)))
    have hint_rhs_j : IntegrableOn rhs_j Vs volume :=
      ((hint_Li.const_mul (ε_Y * c4_i⁻¹)).add
        (integrableOn_const (C := ε_Y * C_low_i) (hs := hV_fin.ne) (hC := eNorm_ne_top))).add
        (hint_j_rhs.const_mul C_tot6)
    have hint_mono := integral_mono hint_lhs_j hint_rhs_j hpt_j
    have hint_rhs_eq : (∫ x in Vs, rhs_j x) =
        ε_Y * c4_i⁻¹ * (∫ x in Vs, f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
        ε_Y * C_low_i * volume.real Vs +
        C_tot6 * (∫ x in Vs, (1 + f j (W1p.gradient u x j)) *
          gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) := by
      have hc : IntegrableOn (fun _ : E ↦ ε_Y * C_low_i) Vs volume :=
        integrableOn_const (hs := hV_fin.ne) (hC := eNorm_ne_top)
      have h1 : (∫ x in Vs,
          ((ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
            ε_Y * C_low_i) +
          C_tot6 * ((1 + f j (W1p.gradient u x j)) *
            gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))))) =
          (∫ x in Vs, (ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
            ε_Y * C_low_i)) +
          ∫ x in Vs, C_tot6 * ((1 + f j (W1p.gradient u x j)) *
            gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) :=
        integral_add ((hint_Li.const_mul (ε_Y * c4_i⁻¹)).add hc) (hint_j_rhs.const_mul C_tot6)
      have h2 : (∫ x in Vs, (ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) +
            ε_Y * C_low_i)) =
          (∫ x in Vs, ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k))) +
          ∫ _ in Vs, ε_Y * C_low_i :=
        integral_add (hint_Li.const_mul (ε_Y * c4_i⁻¹)) hc
      have h3 : (∫ x in Vs, C_tot6 * ((1 + f j (W1p.gradient u x j)) *
            gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2)))) =
          C_tot6 * (∫ x in Vs, (1 + f j (W1p.gradient u x j)) *
            gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) :=
        integral_const_mul _ _
      have h4 : (∫ x in Vs, ε_Y * c4_i⁻¹ * (f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k))) =
          ε_Y * c4_i⁻¹ * (∫ x in Vs, f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)) :=
        integral_const_mul _ _
      dsimp [rhs_j]
      rw [h1, h2, h3, h4, setIntegral_const, smul_eq_mul, mul_comm (volume.real Vs), mul_assoc]
    rw [hint_rhs_eq] at hint_mono
    have hmul_Bj : C_tot6 * (∫ x in Vs, (1 + f j (W1p.gradient u x j)) *
        gammaWeight |W1p.gradient u x j| ^ ((1 - delta j) * (tau / 2))) ≤ C_tot6 * B_j :=
      mul_le_mul_of_nonneg_left hI_j_le hC_tot6_pos.le
    dsimp [C_j]
    linarith
  choose C_j hC_j_pos hC_j_spec using hj_bound
  -- Step 6: Define the uniform constant `C_i` independent of `u`, then absorb `L_i` for each `u`.
  let C_sum' : ℝ := ∑ j ∈ (Finset.univ.erase i).attach, C_j j.1 j.2
  have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : (Finset.univ.erase i).card ≤ n := by
      simp
    have h2 : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
    linarith
  have habs_coeff : C_42 * (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) ≤ 1 / 2 := by
    have h1 : C_42 * (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) ≤
        C_42 * (((n : ℝ) + 1) * (ε_Y * (c4_i⁻¹ + 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcard_le (mul_le_mul_of_nonneg_left (by linarith) hε_Y_pos.le)
          (by positivity) (by positivity)) hC_42.le
    have h2 : C_42 * (((n : ℝ) + 1) * (ε_Y * (c4_i⁻¹ + 1))) = 1 / 2 := by
      dsimp [ε_Y]
      have hpos : 0 < 2 * ((n : ℝ) + 1) * C_42 * (c4_i⁻¹ + 1) := by positivity
      field_simp [hpos.ne']
    linarith
  let C_i : ℝ := max (2 * (C_42 * (1 + C_sum'))) 1
  have hC_i_pos : 0 < C_i := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨gamma_i, hgamma_lo, k, hk_ge1, C_i, hC_i_pos,
    fun {u} hreg hmin hu_linf hu_energy hu_prev {u22} hu22 {di} hdi ↦ ?_⟩
  let L_i : ℝ := ∫ x in Vs, f i (W1p.gradient u x i) *
    gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)
  have hL_i_nn : 0 ≤ L_i := integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
  have hsum_le : (∑ j ∈ Finset.univ.erase i,
        ∫ x in Vs, deriv (deriv (f j)) (W1p.gradient u x j) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) ≤
      (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) * L_i + C_sum' := by
    rw [← Finset.sum_attach (Finset.univ.erase i)]
    calc
      ∑ j ∈ (Finset.univ.erase i).attach,
          ∫ x in Vs, deriv (deriv (f j.1)) (W1p.gradient u x j.1) *
            gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)
        ≤ ∑ j ∈ (Finset.univ.erase i).attach, (ε_Y * c4_i⁻¹ * L_i + C_j j.1 j.2) :=
            Finset.sum_le_sum fun j _ ↦ hC_j_spec j.1 j.2 hreg hmin hu_energy hu_prev
      _ = ∑ _j ∈ (Finset.univ.erase i).attach, (ε_Y * c4_i⁻¹ * L_i) + C_sum' := by
            rw [Finset.sum_add_distrib]
      _ = (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) * L_i + C_sum' := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  have h42' : L_i ≤ C_42 * (1 + ∑ j ∈ Finset.univ.erase i,
      ∫ x in Vs, deriv (deriv (f j)) (W1p.gradient u x j) *
        gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) :=
    h42_all hreg hmin hu_linf hu22 hdi
  have hmul_L : C_42 * (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) * L_i ≤
      (1 / 2 : ℝ) * L_i :=
    mul_le_mul_of_nonneg_right habs_coeff hL_i_nn
  have h1 : (1 / 2 : ℝ) * L_i ≤ C_42 * (1 + C_sum') := by
    have hstep : L_i ≤ C_42 * (1 + C_sum') +
        (C_42 * (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹))) * L_i := by
      calc
        L_i ≤ C_42 * (1 + ∑ j ∈ Finset.univ.erase i,
              ∫ x in Vs, deriv (deriv (f j)) (W1p.gradient u x j) *
                gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)) := h42'
        _ ≤ C_42 * (1 + ((((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹)) * L_i + C_sum')) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hsum_le 1) hC_42.le
        _ = C_42 * (1 + C_sum') +
              (C_42 * (((Finset.univ.erase i).card : ℝ) * (ε_Y * c4_i⁻¹))) * L_i := by ring
    linarith [hstep, hmul_L]
  have h2 : 2 * (C_42 * (1 + C_sum')) ≤ C_i := le_max_left _ _
  change L_i ≤ C_i
  linarith

end MixedTermAndStep

end Papers.arxiv_2301_01072
