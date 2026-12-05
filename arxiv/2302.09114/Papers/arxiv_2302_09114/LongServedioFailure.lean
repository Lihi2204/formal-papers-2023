module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09114.LongServedio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Convex Failure and Statement Discrepancies on the Long–Servedio Dataset

This module formalizes the convex-regime failure ($0 < \alpha \le 1$), the three formal
statement discrepancies in `Theorem \ref{thm:LSmarginalphalossrobust}` and Appendix A.1, and
the repaired reduced stationary equation for $\alpha > 1$ on the two-dimensional Long–Servedio
dataset from Section 3.2 and Appendix A.1 of Sypherd, Stromberg, Nock, Berisha, and Sankar
(`arXiv:2302.09114v1`).

## Main declarations

- `Papers.arxiv_2302_09114.theorem_1_convex_failure`: Part 1 of Theorem 1, showing that for
  $0 < \alpha \le 1$, any stationary point of $R_\alpha^p$ fails on the penalizer examples and
  achieves clean accuracy at most $1/2$.
- `Papers.arxiv_2302_09114.theorem_1_erratum_theta2_zero_not_stationary`: Erratum 1a on
  Theorem 1, showing $(\theta_1, 0)$ is never a critical point of $R_\alpha^p$ for $\alpha > 1$.
- `Papers.arxiv_2302_09114.theorem_1_erratum_partial2_neg_at_reduced_sol`: Erratum 1b on
  Theorem 1, showing $P_2^\alpha(\theta_1, 0) < 0$ at every reduced-equation solution.
- `Papers.arxiv_2302_09114.theorem_1_erratum_crossover_upper_bound`: Erratum 2 on Theorem 1,
  proving $a \log N < \theta_1 < a \gamma^{-1} \log N$ (refuting $\theta_1 > a \gamma^{-1} \log N$).
- `Papers.arxiv_2302_09114.theorem_1_erratum_no_good_stationary_small_alpha`: Erratum 3 on
  Theorem 1, proving non-existence of good-region stationary points at $N = 101/100$,
  $\gamma = 1/20$, $\alpha = 11/10$.
- `Papers.arxiv_2302_09114.theorem_1_repaired_reduced_eq`: repaired Part 2a of Theorem 1,
  establishing existence of a solution $\theta_1 \in (a \log N, a \gamma^{-1} \log N)$ to the
  reduced stationary equation inside the perfect-classification cone for all $a > 1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 3.2 & Appendix A.1,
  `Theorem \ref{thm:LSmarginalphalossrobust}` and `\eqref{eq:LSapproximatedsolution}`:
  `theorem_1_convex_failure`, `theorem_1_erratum_theta2_zero_not_stationary`,
  `theorem_1_erratum_partial2_neg_at_reduced_sol`, `theorem_1_erratum_crossover_upper_bound`,
  `theorem_1_erratum_no_good_stationary_small_alpha`, `theorem_1_repaired_reduced_eq`.

## Formalization Notes

In `Theorem \ref{thm:LSmarginalphalossrobust}` and its proof in Appendix A.1 of
`arXiv:2302.09114v1`, three mathematical discrepancies
occur in the $\alpha > 1$ existence claim:

1. **Non-stationarity of $(\theta_1, 0)$**: Setting $\theta_2 = 0$ reduces the second partial
   derivative $P_2^\alpha(\theta_1, 0)$ to $3 \gamma B_N^\alpha(\gamma \theta_1)$, which is
   strictly negative at every positive solution $\theta_1$ of the reduced equation
   $B_N^\alpha(\theta_1) = -6 \gamma B_N^\alpha(\gamma \theta_1)$ (and vanishes only at
   $\theta_1 = \gamma^{-1} \alpha \log N$, where $P_1^\alpha(\theta_1, 0) > 0$). Hence
   $(\theta_1, 0)$ is never a critical point of the noisy risk $R_\alpha^p$; genuine critical
   points in the good region have small positive $\theta_2 \in (0, \theta_1 / 5)$.
2. **Reversed crossover inequality**: For any $N > 1$, $0 < \gamma < 1/6$, and $a > 1$, every
   positive solution $\tilde{\theta}_1$ of
   $B_N^a(\tilde{\theta}_1) = -6 \gamma B_N^a(\gamma \tilde{\theta}_1)$ lies strictly inside
   $(a \log N, a \gamma^{-1} \log N)$, rather than satisfying
   $\tilde{\theta}_1 > a \gamma^{-1} \log N$ as stated in Appendix A.1 (though the asymptotic
   order $\tilde{\theta}_1 = \mathcal{O}(\alpha \gamma^{-1} \log(p^{-1} - 1))$ holds).
3. **Small-$\alpha$ threshold**: The theorem asserts existence of a good-region optimum for all
   $\alpha \in (1, \infty)$, whereas for $\alpha$ sufficiently close to $1$ (e.g., $N = 101/100$,
   $\gamma = 1/20$, $\alpha = 11/10$), the noisy risk has no critical point at all in the
   perfect-classification cone; genuine critical points and strict local minimizers with perfect
   clean accuracy exist for all sufficiently large $\alpha > \alpha_0(p, \gamma)$.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09114

section Theorem1Failure

private lemma deriv_sigmoid_eq (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * Real.sigmoid (-x) := by
  rw [(Real.hasDerivAt_sigmoid x).deriv, Real.sigmoid_neg]

private lemma hasDerivAt_pairLoss_ray {α : ℝ≥0∞} (hα : 0 < α) (p s₀ ds t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        (1 - p) * ProbabilityTheory.marginAlphaLoss α (s₀ + x * ds) +
          p * ProbabilityTheory.marginAlphaLoss α (-(s₀ + x * ds)))
      (ds * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (s₀ + t * ds) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (-(s₀ + t * ds)))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ s₀ + x * ds) ds t := by
    simpa using ((hasDerivAt_id t).mul_const ds).const_add s₀
  have hd1 : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.marginAlphaLoss α (s₀ + x * ds))
      (ProbabilityTheory.marginAlphaLossDeriv α (s₀ + t * ds) * ds) t := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLoss α ∘ fun x : ℝ ↦ s₀ + x * ds) _ t
    exact (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (s₀ + t * ds)).comp t h1
  have hd2 : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.marginAlphaLoss α (-(s₀ + x * ds)))
      (ProbabilityTheory.marginAlphaLossDeriv α (-(s₀ + t * ds)) * (-ds)) t := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLoss α ∘ fun x : ℝ ↦ -(s₀ + x * ds)) _ t
    exact (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (-(s₀ + t * ds))).comp t h1.neg
  refine ((hd1.const_mul (1 - p)).add (hd2.const_mul p)).congr_deriv ?_; ring

private lemma hasDerivAt_pairLossDeriv_ray (α : ℝ≥0∞) (p s₀ ds t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        ds * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (s₀ + x * ds) -
          p * ProbabilityTheory.marginAlphaLossDeriv α (-(s₀ + x * ds))))
      (ds ^ 2 * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv2 α (s₀ + t * ds) +
        p * ProbabilityTheory.marginAlphaLossDeriv2 α (-(s₀ + t * ds)))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ s₀ + x * ds) ds t := by
    simpa using ((hasDerivAt_id t).mul_const ds).const_add s₀
  have hd1 : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.marginAlphaLossDeriv α (s₀ + x * ds))
      (ProbabilityTheory.marginAlphaLossDeriv2 α (s₀ + t * ds) * ds) t := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLossDeriv α ∘ fun x : ℝ ↦ s₀ + x * ds) _ t
    exact (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α (s₀ + t * ds)).comp t h1
  have hd2 : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.marginAlphaLossDeriv α (-(s₀ + x * ds)))
      (ProbabilityTheory.marginAlphaLossDeriv2 α (-(s₀ + t * ds)) * (-ds)) t := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLossDeriv α ∘ fun x : ℝ ↦ -(s₀ + x * ds)) _ t
    exact (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α (-(s₀ + t * ds))).comp t h1.neg
  refine (((hd1.const_mul (1 - p)).sub (hd2.const_mul p)).const_mul ds).congr_deriv ?_; ring

private lemma isStrictMin_lsNoisyRisk_of_partials_eq_zero {N γ : ℝ} (hN : 1 < N)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    {θ : EuclideanSpace ℝ (Fin 2)}
    (hp1 : lsPartial1 N α γ (θ.ofLp 0) (θ.ofLp 1) = 0)
    (hp2 : lsPartial2 N α γ (θ.ofLp 0) (θ.ofLp 1) = 0)
    (θ' : EuclideanSpace ℝ (Fin 2)) :
    lsNoisyRisk α (1 / (N + 1)) γ θ ≤ lsNoisyRisk α (1 / (N + 1)) γ θ' ∧
      (θ' ≠ θ → lsNoisyRisk α (1 / (N + 1)) γ θ < lsNoisyRisk α (1 / (N + 1)) γ θ') := by
  let p := 1 / (N + 1)
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have h1p : 0 < 1 - p := by dsimp only [p]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  let v := θ' - θ
  let s : Fin 4 → ℝ := fun i ↦ lsLinearScore θ (lsExample γ i)
  let ds : Fin 4 → ℝ := fun i ↦ lsLinearScore v (lsExample γ i)
  let φ : ℝ → ℝ := fun t ↦ lsNoisyRisk α p γ (θ + t • v)
  let φ' : ℝ → ℝ := fun t ↦
    (1 / 4) * ∑ i : Fin 4,
      ds i * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (s i + t * ds i) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (-(s i + t * ds i)))
  let φ'' : ℝ → ℝ := fun t ↦
    (1 / 4) * ∑ i : Fin 4,
      (ds i) ^ 2 * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv2 α (s i + t * ds i) +
        p * ProbabilityTheory.marginAlphaLossDeriv2 α (-(s i + t * ds i)))
  have hscore_ray : ∀ (t : ℝ) (i : Fin 4),
      lsLinearScore (θ + t • v) (lsExample γ i) = s i + t * ds i := by
    intro t i
    simp only [s, ds, lsLinearScore_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
      hasDerivAt_pairLoss_ray hα0 p (s i) (ds i) t
    have hfun :
        (fun x : ℝ ↦
          (1 / 4) * ∑ i : Fin 4,
            ((1 - p) * ProbabilityTheory.marginAlphaLoss α (s i + x * ds i) +
              p * ProbabilityTheory.marginAlphaLoss α (-(s i + x * ds i)))) = φ := by
      ext x; simp only [φ, lsNoisyRisk_def, hscore_ray]
    rw [← hfun]; exact hsum.const_mul (1 / 4)
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦
    (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
      hasDerivAt_pairLossDeriv_ray α p (s i) (ds i) t).const_mul (1 / 4)
  have hφ0 : φ' 0 = 0 := by
    have hN1 : N + 1 ≠ 0 := by linarith
    have hlin :
        4 * (N + 1) * φ' 0 =
          v.ofLp 0 * lsPartial1 N α γ (θ.ofLp 0) (θ.ofLp 1) +
            v.ofLp 1 * lsPartial2 N α γ (θ.ofLp 0) (θ.ofLp 1) := by
      simp only [φ', p, s, ds, zero_mul, add_zero, Fin.sum_univ_four, Fin.isValue,
        lsLinearScore_lsExample_zero, lsLinearScore_lsExample_one, lsLinearScore_lsExample_two,
        lsLinearScore_lsExample_three, lsPartial1_def, lsPartial2_def]
      rw [show -(γ * (θ.ofLp 0 - θ.ofLp 1)) = -γ * (θ.ofLp 0 - θ.ofLp 1) by ring,
        show -(γ * (θ.ofLp 0 + 5 * θ.ofLp 1)) = -γ * (θ.ofLp 0 + 5 * θ.ofLp 1) by ring]
      field_simp [hN1]; ring
    rw [hp1, hp2, mul_zero, mul_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left (by positivity)
  have hterm_nonneg : ∀ (t : ℝ) (i : Fin 4),
      0 ≤ (ds i) ^ 2 * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv2 α (s i + t * ds i) +
        p * ProbabilityTheory.marginAlphaLossDeriv2 α (-(s i + t * ds i))) := by
    intro t i
    have hd1 := ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 (s i + t * ds i)
    have hd2 := ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 (-(s i + t * ds i))
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have hmono' : Monotone φ' := monotone_of_deriv_nonneg (fun t ↦ (hφ' t).differentiableAt)
    fun t ↦ by
      rw [(hφ' t).deriv]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hterm_nonneg t i)
  have hint_ici : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt).continuousOn
      (fun t _ ↦ (hφ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hφ t).deriv, ← hφ0]; exact hmono' (Set.mem_Ioi.mp (hint_ici ▸ ht)).le
  have hval0 : φ 0 = lsNoisyRisk α p γ θ := by simp [φ]
  have hval1 : φ 1 = lsNoisyRisk α p γ θ' := by simp [φ, v]
  refine ⟨?_, ?_⟩
  · rw [← hval0, ← hval1]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  · intro hne
    have hφ''_pos : ∀ t : ℝ, 0 < φ'' t := by
      intro t
      have hds_ne : ∃ i : Fin 4, ds i ≠ 0 := by
        by_contra! hall
        have h0 : v.ofLp 0 = 0 := by simpa [ds, lsLinearScore_lsExample_zero] using hall 0
        have h1 : γ * (v.ofLp 0 - v.ofLp 1) = 0 := by
          have := hall 1; simp only [ds, lsLinearScore_lsExample_one] at this; exact this
        have h1' : v.ofLp 1 = 0 := by linarith [(mul_eq_zero.mp h1).resolve_left hγ.ne']
        apply sub_ne_zero.mpr hne
        ext j; fin_cases j
        · exact h0
        · exact h1'
      obtain ⟨i₀, hi₀⟩ := hds_ne
      have hi₀_pos :
          0 < (ds i₀) ^ 2 *
            ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv2 α (s i₀ + t * ds i₀) +
              p * ProbabilityTheory.marginAlphaLossDeriv2 α (-(s i₀ + t * ds i₀))) := by
        have hd1 := ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 (s i₀ + t * ds i₀)
        have hd2 :=
          ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 (-(s i₀ + t * ds i₀))
        exact mul_pos (sq_pos_of_ne_zero hi₀) (by positivity)
      have hsum_pos :
          0 < ∑ i : Fin 4,
            (ds i) ^ 2 * ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv2 α (s i + t * ds i) +
              p * ProbabilityTheory.marginAlphaLossDeriv2 α (-(s i + t * ds i))) :=
        Finset.sum_pos' (fun i _ ↦ hterm_nonneg t i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
      dsimp only [φ'']; positivity
    have hstrict' : StrictMono φ' :=
      strictMono_of_deriv_pos fun t ↦ by rw [(hφ' t).deriv]; exact hφ''_pos t
    have hstrict : StrictMonoOn φ (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt).continuousOn
        fun t ht ↦ by rw [(hφ t).deriv, ← hφ0]; exact hstrict' (Set.mem_Ioi.mp (hint_ici ▸ ht))
    rw [← hval0, ← hval1]
    exact hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one

private lemma continuousOn_strictMono_inv {f g v : ℝ → ℝ} {s : Set ℝ} (hf : StrictMono f)
    (hg : Continuous g) (hv : ∀ u ∈ s, f (v u) = g u) :
    ContinuousOn v s := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  let η := min (g u - f (v u - ε / 2)) (f (v u + ε / 2) - g u)
  have hlt1 : f (v u - ε / 2) < g u := by rw [← hv u hu]; exact hf (by linarith)
  have hlt2 : g u < f (v u + ε / 2) := by rw [← hv u hu]; exact hf (by linarith)
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.continuous_iff.mp hg u η (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2))
  refine ⟨δ, hδ, fun u' hu' hdu ↦ ?_⟩
  have hgu := hdist u' hdu
  rw [Real.dist_eq, abs_lt] at hgu
  have hlow : f (v u - ε / 2) < f (v u') := by
    rw [hv u' hu']; linarith [min_le_left (g u - f (v u - ε / 2)) (f (v u + ε / 2) - g u)]
  have hhigh : f (v u') < f (v u + ε / 2) := by
    rw [hv u' hu']; linarith [min_le_right (g u - f (v u - ε / 2)) (f (v u + ε / 2) - g u)]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hf.lt_iff_lt.mp hlow], by linarith [hf.lt_iff_lt.mp hhigh]⟩

private lemma exists_u_min_lt_zero {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ u_min : ℝ, u_min < 0 ∧
      (∀ u ∈ Set.Icc u_min 0, (2 / 5) * lsBN N α u ∈ Set.Icc (lsBN N α 0) 0) ∧
      ∃ v_min ∈ Set.Icc 0 (α.toReal * Real.log N),
        lsBN N α v_min = (2 / 5) * lsBN N α u_min ∧ 5 * u_min + v_min < 0 := by
  have htop : α ≠ ⊤ := (lt_of_le_of_lt hα1 ENNReal.one_lt_top).ne
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' htop
  have ha_le : α.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hα1
  have hof : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
  let z₀ := α.toReal * Real.log N
  have hz₀_pos : 0 < z₀ := mul_pos ha0 (Real.log_pos hN)
  have hB_strict : StrictMono (lsBN N α) := strictMono_lsBN_of_le_one hN hα0 hα1
  have hB_cont : Continuous (lsBN N α) := continuous_lsBN N α
  have hB0_neg : lsBN N α 0 < 0 := by
    conv_lhs => rw [← hof, lsBN_ofReal_eq_exp_factor N ha0 0]
    rw [deriv_sigmoid_eq, neg_zero, Real.sigmoid_zero, zero_div, Real.exp_zero, mul_one]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hN)
  have hBz₀_zero : lsBN N α z₀ = 0 := by
    conv_lhs => rw [← hof, lsBN_ofReal_eq_exp_factor N ha0 z₀]
    have hdiv : -z₀ / α.toReal = -Real.log N := by dsimp only [z₀]; field_simp [ha0.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (zero_lt_one.trans hN),
      mul_inv_cancel₀ (zero_lt_one.trans hN).ne', sub_self, mul_zero]
  by_cases hα_eq1 : α = 1
  · subst hα_eq1
    by_cases hN5 : N < 5
    · let c := (5 - N) / (16 * (N + 1))
      have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
      have hc_lt1 : c < 1 := by dsimp only [c]; rw [div_lt_one (by positivity)]; linarith
      have hu1_lt : lsBN N 1 (Real.log c) < (5 / 2) * lsBN N 1 0 := by
        rw [lsBN_one_eq_exp_div, lsBN_one_eq_exp_div, Real.exp_log hc_pos, Real.exp_zero]
        have hrhs : (5 / 2 : ℝ) * ((1 - N) / (1 + 1)) = (5 * (1 - N)) / 4 := by ring
        rw [hrhs, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hc_val : ((5 - N) / (16 * (N + 1)) - N) * 4 =
            (5 - N - 16 * N * (N + 1)) / (4 * (N + 1)) := by
          field_simp [(by linarith : N + 1 ≠ 0)]; ring
        have hrhs_val : 5 * (1 - N) * (1 + (5 - N) / (16 * (N + 1))) =
            (5 * (1 - N) * (15 * N + 21)) / (16 * (N + 1)) := by
          field_simp [(by linarith : N + 1 ≠ 0)]; ring
        dsimp only [c]; rw [hc_val, hrhs_val, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hid : 5 * (1 - N) * (15 * N + 21) * (4 * (N + 1)) -
            (5 - N - 16 * N * (N + 1)) * (16 * (N + 1)) =
            4 * (N + 1) * (5 - N) * (11 * N + 17) := by ring
        have hpos : 0 < 4 * (N + 1) * (5 - N) * (11 * N + 17) := by
          have : 0 < 5 - N := by linarith
          positivity
        linarith
      obtain ⟨u_star, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc (Real.log_neg hc_pos hc_lt1).le hB_cont.continuousOn
          ⟨hu1_lt.le, by linarith⟩
      have hu_neg : u_star < 0 := by
        refine lt_of_le_of_ne hu_mem.2 fun h0 ↦ ?_; rw [h0] at hu_eq; linarith
      refine ⟨u_star, hu_neg, fun u hu ↦ ?_, 0, ⟨le_rfl, hz₀_pos.le⟩, ?_, by linarith⟩
      · exact ⟨by linarith [hB_strict.monotone hu.1], by linarith [hB_strict.monotone hu.2]⟩
      · rw [hu_eq]; ring
    · push Not at hN5
      have hmem : (2 / 5) * lsBN N 1 (-z₀) ∈ Set.Icc (lsBN N 1 0) (lsBN N 1 z₀) := by
        rw [hBz₀_zero, lsBN_one_eq_exp_div, lsBN_one_eq_exp_div, Real.exp_zero]
        have h1e : 0 < 1 + Real.exp (-z₀) := by positivity
        refine ⟨?_, ?_⟩
        · have hlhs : (1 - N) / (1 + 1) = (1 - N) / 2 := by ring
          have hrhs : (2 / 5 : ℝ) * ((Real.exp (-z₀) - N) / (1 + Real.exp (-z₀))) =
              (2 * (Real.exp (-z₀) - N)) / (5 * (1 + Real.exp (-z₀))) := by
            rw [mul_div_mul_comm]
          have hNe : 0 ≤ (5 * N - 1) * Real.exp (-z₀) :=
            mul_nonneg (by linarith) (Real.exp_pos _).le
          have hid : 2 * (2 * (Real.exp (-z₀) - N)) - (1 - N) * (5 * (1 + Real.exp (-z₀))) =
              (N - 5) + (5 * N - 1) * Real.exp (-z₀) := by ring
          rw [hlhs, hrhs, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg
              (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₀_pos)]) h1e.le)
      obtain ⟨v_min, hv_mem, hv_eq⟩ :=
        intermediate_value_Icc hz₀_pos.le hB_cont.continuousOn hmem
      refine ⟨-z₀, neg_lt_zero.mpr hz₀_pos, fun u hu ↦ ?_, v_min, hv_mem, hv_eq,
        by linarith [hv_mem.2]⟩
      have hle : lsBN N 1 u ≤ lsBN N 1 0 := hB_strict.monotone hu.2
      have hgt : -N < lsBN N 1 u := by
        rw [lsBN_one_eq_exp_div, lt_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos u]
      have hB0_val : lsBN N 1 0 = (1 - N) / 2 := by rw [lsBN_one_eq_exp_div, Real.exp_zero]; ring
      exact ⟨by linarith, by linarith⟩
  · have ha_ne1 : α.toReal ≠ 1 := by
      intro h; apply hα_eq1; rw [← hof, h, ENNReal.ofReal_one]
    have ha_lt : α.toReal < 1 := lt_of_le_of_ne ha_le ha_ne1
    let q := α.toReal⁻¹ - 1
    have hq_pos : 0 < q := sub_pos.mpr ((one_lt_inv₀ ha0).mpr ha_lt)
    let M := 2 * (1 + |(5 / 2) * lsBN N α 0|) / (N - 1)
    have hM_pos : 0 < M := div_pos (by positivity) (sub_pos.mpr hN)
    let u₁ := -Real.log (M + 2) / q
    have hu₁_neg : u₁ < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by linarith))) hq_pos
    have hu₁_lt : lsBN N α u₁ < (5 / 2) * lsBN N α 0 := by
      conv_lhs => rw [← hof, lsBN_ofReal_eq_exp_factor N ha0 u₁, deriv_sigmoid_eq]
      have h1e : 0 < 1 + Real.exp u₁ := by positivity
      have hexp_lt1 : Real.exp u₁ < 1 := Real.exp_lt_one_iff.mpr hu₁_neg
      have hsig_pos : Real.exp u₁ / 2 < Real.sigmoid u₁ := by
        rw [Real.sigmoid_def]
        have hinv : (1 + Real.exp (-u₁))⁻¹ = Real.exp u₁ / (1 + Real.exp u₁) := by
          have : 1 + Real.exp (-u₁) = (1 + Real.exp u₁) / Real.exp u₁ := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos u₁).ne']; ring
          rw [this, inv_div]
        rw [hinv]; exact div_lt_div_of_pos_left (Real.exp_pos u₁) h1e (by linarith)
      have hpow_gt1 : 1 < Real.sigmoid (-u₁) ^ (1 - α.toReal⁻¹) := by
        simpa using Real.rpow_lt_rpow_of_exponent_gt (Real.sigmoid_pos (-u₁))
          (Real.sigmoid_lt_one (-u₁)) (sub_neg.mpr ((one_lt_inv₀ ha0).mpr ha_lt))
      have hexp_gt1 : 1 < Real.exp (-u₁ / α.toReal) :=
        Real.one_lt_exp_iff.mpr (div_pos (neg_pos.mpr hu₁_neg) ha0)
      have htail_lt : 1 - N * Real.exp (-u₁ / α.toReal) < -(N - 1) * Real.exp (-u₁ / α.toReal) := by
        nlinarith
      have htail_neg : -(N - 1) * Real.exp (-u₁ / α.toReal) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
      have hfactor_gt :
          (Real.exp u₁ / 2) * 1 <
            Real.sigmoid u₁ * (Real.sigmoid (-u₁) * Real.sigmoid (-u₁) ^ (-α.toReal⁻¹)) := by
        have hsr : Real.sigmoid (-u₁) * Real.sigmoid (-u₁) ^ (-α.toReal⁻¹) =
            Real.sigmoid (-u₁) ^ (1 - α.toReal⁻¹) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.sigmoid (-u₁))]
          rw [← Real.rpow_add (Real.sigmoid_pos (-u₁)), sub_eq_add_neg]
        rw [hsr]; exact mul_lt_mul'' hsig_pos hpow_gt1 (by positivity) zero_le_one
      have hsig_rpow_pos :
          0 < Real.sigmoid u₁ * Real.sigmoid (-u₁) * Real.sigmoid (-u₁) ^ (-α.toReal⁻¹) :=
        mul_pos (mul_pos (Real.sigmoid_pos u₁) (Real.sigmoid_pos (-u₁)))
          (Real.rpow_pos_of_pos (Real.sigmoid_pos (-u₁)) _)
      have hprod_lt :
          Real.sigmoid u₁ * Real.sigmoid (-u₁) * Real.sigmoid (-u₁) ^ (-α.toReal⁻¹) *
              (1 - N * Real.exp (-u₁ / α.toReal)) <
            (Real.exp u₁ / 2) * (-(N - 1) * Real.exp (-u₁ / α.toReal)) := by
        exact (mul_lt_mul_of_pos_left htail_lt hsig_rpow_pos).trans
          (mul_lt_mul_of_neg_right (by simpa [mul_assoc] using hfactor_gt) htail_neg)
      have hexp_eq : Real.exp u₁ * Real.exp (-u₁ / α.toReal) = M + 2 := by
        rw [← Real.exp_add]
        have harg : u₁ + -u₁ / α.toReal = Real.log (M + 2) := by
          dsimp only [u₁, q]; field_simp [ha0.ne', hq_pos.ne']; ring
        rw [harg, Real.exp_log (by linarith)]
      have hrhs_eq :
          (Real.exp u₁ / 2) * (-(N - 1) * Real.exp (-u₁ / α.toReal)) =
            -(1 + |(5 / 2) * lsBN N α 0|) - (N - 1) := by
        calc
          (Real.exp u₁ / 2) * (-(N - 1) * Real.exp (-u₁ / α.toReal))
            = -((N - 1) / 2) * (Real.exp u₁ * Real.exp (-u₁ / α.toReal)) := by ring
          _ = -((N - 1) / 2) * (M + 2) := by rw [hexp_eq]
          _ = -(1 + |(5 / 2) * lsBN N α 0|) - (N - 1) := by
              dsimp only [M]; field_simp [(sub_pos.mpr hN).ne']; ring
      linarith [neg_abs_le ((5 / 2) * lsBN N α 0)]
    obtain ⟨u_star, hu_mem, hu_eq⟩ :=
      intermediate_value_Icc hu₁_neg.le hB_cont.continuousOn ⟨hu₁_lt.le, by linarith⟩
    have hu_neg : u_star < 0 := by
      refine lt_of_le_of_ne hu_mem.2 fun h0 ↦ ?_; rw [h0] at hu_eq; linarith
    refine ⟨u_star, hu_neg, fun u hu ↦ ?_, 0, ⟨le_rfl, hz₀_pos.le⟩, ?_, by linarith⟩
    · exact ⟨by linarith [hB_strict.monotone hu.1], by linarith [hB_strict.monotone hu.2]⟩
    · rw [hu_eq]; ring

/-- Convex-regime failure on the 2D Long–Servedio dataset: for every noise rate
$0 < p < 1/2$ and every convex order $0 < \alpha \le 1$, there exist a margin parameter
$0 < \gamma < 1/6$ and a parameter vector $\hat{\theta} \in \mathbb{R}^2$ such that $\hat{\theta}$
is the unique global minimizer of the noisy risk $R_\alpha^p$ on $\mathbb{R}^2$ and achieves fair
coin clean accuracy $1/2$ on the 2D Long–Servedio dataset. -/
theorem theorem_1_convex_failure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 6 ∧
      ∃ θ_hat : EuclideanSpace ℝ (Fin 2),
        IsMinOn (lsNoisyRisk α p γ) Set.univ θ_hat ∧
        (∀ θ' : EuclideanSpace ℝ (Fin 2),
          IsMinOn (lsNoisyRisk α p γ) Set.univ θ' → θ' = θ_hat) ∧
        lsCleanAccuracy γ θ_hat = 1 / 2 := by
  let N := (1 - p) / p
  have hN : 1 < N := by dsimp only [N]; rw [one_lt_div hp0]; linarith
  have hp_eq : p = 1 / (N + 1) := by dsimp only [N]; field_simp [hp0.ne']; ring
  have htop : α ≠ ⊤ := (lt_of_le_of_lt hα1 ENNReal.one_lt_top).ne
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' htop
  have hof : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
  let z₀ := α.toReal * Real.log N
  have hz₀_pos : 0 < z₀ := mul_pos ha0 (Real.log_pos hN)
  have hB_strict : StrictMono (lsBN N α) := strictMono_lsBN_of_le_one hN hα0 hα1
  have hB_cont : Continuous (lsBN N α) := continuous_lsBN N α
  have hB0_neg : lsBN N α 0 < 0 := by
    conv_lhs => rw [← hof, lsBN_ofReal_eq_exp_factor N ha0 0]
    rw [deriv_sigmoid_eq, neg_zero, Real.sigmoid_zero, zero_div, Real.exp_zero, mul_one]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hN)
  have hBz₀_zero : lsBN N α z₀ = 0 := by
    conv_lhs => rw [← hof, lsBN_ofReal_eq_exp_factor N ha0 z₀]
    have hdiv : -z₀ / α.toReal = -Real.log N := by dsimp only [z₀]; field_simp [ha0.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (zero_lt_one.trans hN),
      mul_inv_cancel₀ (zero_lt_one.trans hN).ne', sub_self, mul_zero]
  obtain ⟨u_min, hu_min_neg, hu_min_mem, v_min, hv_min_mem, hv_min_eq, h5_min⟩ :=
    exists_u_min_lt_zero hN hα0 hα1
  have hv_ex : ∀ u ∈ Set.Icc u_min 0, ∃ v ∈ Set.Icc 0 z₀, lsBN N α v = (2 / 5) * lsBN N α u := by
    intro u hu
    have hmem := hu_min_mem u hu
    exact intermediate_value_Icc hz₀_pos.le hB_cont.continuousOn
      ⟨hmem.1, by rw [hBz₀_zero]; exact hmem.2⟩
  classical
  let v : ℝ → ℝ := fun u ↦ if hu : u ∈ Set.Icc u_min 0 then (hv_ex u hu).choose else 0
  have hv_eq : ∀ u ∈ Set.Icc u_min 0, lsBN N α (v u) = (2 / 5) * lsBN N α u := by
    intro u hu; dsimp only [v]; split_ifs; exact (hv_ex u hu).choose_spec.2
  have hv_cont : ContinuousOn v (Set.Icc u_min 0) :=
    continuousOn_strictMono_inv hB_strict (continuous_const.mul hB_cont) hv_eq
  have hv_umin : v u_min = v_min := by
    apply hB_strict.injective; rw [hv_eq u_min ⟨le_rfl, hu_min_neg.le⟩, hv_min_eq]
  have hv_zero_pos : 0 < v 0 :=
    hB_strict.lt_iff_lt.mp (by rw [hv_eq 0 ⟨hu_min_neg.le, le_rfl⟩]; linarith)
  let h : ℝ → ℝ := fun u ↦ 5 * u + v u
  have hh_cont : ContinuousOn h (Set.Icc u_min 0) :=
    (continuous_const.mul continuous_id).continuousOn.add hv_cont
  have hh_umin : h u_min < 0 := by dsimp only [h]; rw [hv_umin]; exact h5_min
  have hh_zero : 0 < h 0 := by dsimp only [h]; linarith
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
    intermediate_value_Icc hu_min_neg.le hh_cont ⟨hh_umin.le, hh_zero.le⟩
  have hu₀_neg : u₀ < 0 := by
    refine lt_of_le_of_ne hu₀_mem.2 fun h0 ↦ ?_; rw [h0] at hu₀_eq; linarith
  have hu₀_gt_umin : u_min < u₀ := by
    refine lt_of_le_of_ne hu₀_mem.1 fun h0 ↦ ?_; rw [← h0] at hu₀_eq; linarith
  let target := min (z₀ / 2) (h 0 / 2)
  have htarget_pos : 0 < target := lt_min (by linarith) (by linarith)
  have hsub_Icc : Set.Icc u₀ 0 ⊆ Set.Icc u_min 0 := Set.Icc_subset_Icc hu₀_mem.1 le_rfl
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Icc hu₀_neg.le (hh_cont.mono hsub_Icc)
      ⟨by linarith [hu₀_eq], (min_le_right _ _).trans (by linarith)⟩
  have hu_gt_u₀ : u₀ < u := by
    refine lt_of_le_of_ne hu_mem.1 fun h0 ↦ ?_; rw [← h0, hu₀_eq] at hu_eq; linarith
  have hu_neg : u < 0 := by
    refine lt_of_le_of_ne hu_mem.2 fun h0 ↦ ?_; rw [h0] at hu_eq
    linarith [(min_le_right (z₀ / 2) (h 0 / 2)).trans_lt (by linarith : h 0 / 2 < h 0)]
  have hu_in : u ∈ Set.Icc u_min 0 := hsub_Icc hu_mem
  have h5uv_pos : 0 < 5 * u + v u := by change 0 < h u; linarith
  have h5uv_lt_z₀ : 5 * u + v u < z₀ := by
    change h u < z₀
    linarith [(min_le_left (z₀ / 2) (h 0 / 2)).trans_lt (by linarith : z₀ / 2 < z₀)]
  have hvu_pos : 0 < v u := by
    have hB_gt : lsBN N α 0 < lsBN N α (v u) := by
      rw [hv_eq u hu_in]
      have hmin_ge := (hu_min_mem u_min ⟨le_rfl, hu_min_neg.le⟩).1
      linarith [hB_strict (hu₀_gt_umin.trans hu_gt_u₀)]
    exact (hB_strict.lt_iff_lt.mp hB_gt)
  have hBvu_neg : lsBN N α (v u) < 0 := by rw [hv_eq u hu_in]; linarith [hB_strict hu_neg]
  let γ₁ := (5 * u + v u) / (6 * z₀)
  have hγ₁_pos : 0 < γ₁ := div_pos h5uv_pos (by linarith)
  have hγ₁_lt : γ₁ < 1 / 6 := by
    dsimp only [γ₁]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hBz₁_pos : 0 < lsBN N α (z₀ + 1) := by rw [← hBz₀_zero]; exact hB_strict (by linarith)
  let γ₂ := min γ₁
    (min ((5 * u + v u) / (6 * (z₀ + 1))) (lsBN N α (z₀ + 1) / (12 * (-lsBN N α (v u)))))
  have hγ₂_pos : 0 < γ₂ :=
    lt_min hγ₁_pos (lt_min (div_pos h5uv_pos (by linarith)) (div_pos hBz₁_pos (by linarith)))
  let Fγ : ℝ → ℝ := fun γ ↦ lsBN N α ((5 * u + v u) / (6 * γ)) + 6 * γ * lsBN N α (v u)
  have hFγ_cont : ContinuousOn Fγ (Set.Icc γ₂ γ₁) := by
    refine ContinuousOn.add (hB_cont.comp_continuousOn ?_)
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
    refine ContinuousOn.div continuousOn_const (continuous_const.mul continuous_id).continuousOn ?_
    intro γ hγ; linarith [lt_of_lt_of_le hγ₂_pos hγ.1]
  have hFγ_left : 0 ≤ Fγ γ₂ := by
    dsimp only [Fγ]
    have hmin1 : γ₂ ≤ (5 * u + v u) / (6 * (z₀ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmin2 : γ₂ ≤ lsBN N α (z₀ + 1) / (12 * (-lsBN N α (v u))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have harg_ge : z₀ + 1 ≤ (5 * u + v u) / (6 * γ₂) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [(le_div_iff₀ (by linarith : 0 < 6 * (z₀ + 1))).mp hmin1]
    have hmul_le : 6 * γ₂ * (-lsBN N α (v u)) ≤ lsBN N α (z₀ + 1) / 2 := by
      linarith [(le_div_iff₀ (by linarith : 0 < 12 * (-lsBN N α (v u)))).mp hmin2]
    linarith [hB_strict.monotone harg_ge]
  have hFγ_right : Fγ γ₁ ≤ 0 := by
    dsimp only [Fγ]
    have harg_eq : (5 * u + v u) / (6 * γ₁) = z₀ := by
      dsimp only [γ₁]; field_simp [hz₀_pos.ne', h5uv_pos.ne']
    rw [harg_eq, hBz₀_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hBvu_neg.le
  obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
    intermediate_value_Icc' (min_le_left _ _) hFγ_cont ⟨hFγ_right, hFγ_left⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₂_pos hγ_mem.1
  have hγ_lt : γ < 1 / 6 := lt_of_le_of_lt hγ_mem.2 hγ₁_lt
  let θ₁ := (5 * u + v u) / (6 * γ)
  let θ₂ := (v u - u) / (6 * γ)
  let θ_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, θ₂]
  have hθ₀ : θ_hat.ofLp 0 = θ₁ := rfl
  have hθ₁ : θ_hat.ofLp 1 = θ₂ := rfl
  have hpen_eq : γ * (θ₁ - θ₂) = u := by dsimp only [θ₁, θ₂]; field_simp [hγ_pos.ne']; ring
  have hpull_eq : γ * (θ₁ + 5 * θ₂) = v u := by dsimp only [θ₁, θ₂]; field_simp [hγ_pos.ne']; ring
  have hp2_zero : lsPartial2 N α γ (θ_hat.ofLp 0) (θ_hat.ofLp 1) = 0 := by
    rw [hθ₀, hθ₁, lsPartial2_eq_lsBN, hpen_eq, hpull_eq, hv_eq u hu_in]; ring
  have hp1_zero : lsPartial1 N α γ (θ_hat.ofLp 0) (θ_hat.ofLp 1) = 0 := by
    have hsum := lsPartial1_add_lsPartial2 N α γ θ₁ θ₂
    rw [← hθ₀, ← hθ₁, hp2_zero, add_zero, hθ₀, hθ₁, hpull_eq] at hsum
    have hF : lsBN N α θ₁ + 6 * γ * lsBN N α (v u) = 0 := hγ_eq
    rw [hθ₀, hθ₁]; linarith
  have hmin := isStrictMin_lsNoisyRisk_of_partials_eq_zero hN hα0 hα1 hγ_pos hp1_zero hp2_zero
  refine ⟨γ, hγ_pos, hγ_lt, θ_hat, ?_, ?_, ?_⟩
  · intro θ' _; rw [hp_eq]; exact (hmin θ').1
  · intro θ' hmin'
    by_contra hne
    have hlt := (hmin θ').2 hne
    rw [← hp_eq] at hlt
    exact not_lt_of_ge (hmin' (Set.mem_univ θ_hat)) hlt
  · refine cleanAccuracy_eq_half_of_penalizer_fail hγ_pos ?_ ?_ ?_
    · rw [hθ₀]; exact div_pos h5uv_pos (by linarith)
    · rw [hθ₀, hθ₁]; linarith [neg_of_mul_neg_right (hpen_eq.trans_lt hu_neg) hγ_pos.le]
    · rw [hθ₀, hθ₁]; linarith [pos_of_mul_pos_right (hpull_eq ▸ hvu_pos) hγ_pos.le]

/-- Non-stationarity on the slice $\theta_2 = 0$: for $N > 1$, $0 < \gamma \neq 1$,
and $1 < \alpha < \top$, no point $(\theta_1, 0)$ on the $\theta_2 = 0$ axis is a stationary point
of the noisy risk. -/
theorem theorem_1_erratum_theta2_zero_not_stationary {N γ : ℝ} (hN : 1 < N)
    (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) (θ₁ : ℝ) :
    ¬(lsPartial1 N α γ θ₁ 0 = 0 ∧ lsPartial2 N α γ θ₁ 0 = 0) := by
  rintro ⟨h1, h2⟩
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  have hz₀_pos : 0 < α.toReal * Real.log N := mul_pos ha0 (Real.log_pos hN)
  have h2_orig : lsPartial2 N α γ θ₁ 0 = 0 := h2
  have hp2 : lsPartial2 N α γ θ₁ 0 = 3 * γ * lsBN N α (γ * θ₁) := by
    rw [lsPartial2_eq_lsBN, show θ₁ + 5 * 0 = θ₁ by ring, sub_zero]; ring
  rw [hp2] at h2
  have hB_g : lsBN N α (γ * θ₁) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hγ0.ne')
  have hB_1 : lsBN N α θ₁ = 0 := by
    have hsum := lsPartial1_add_lsPartial2 N α γ θ₁ 0
    rw [h1, h2_orig, zero_add, show γ * (θ₁ + 5 * 0) = γ * θ₁ by ring, hB_g] at hsum
    linarith
  have hθ₁_eq : θ₁ = α.toReal * Real.log N := (lsBN_eq_zero_iff hN hα1 hα_top θ₁).mp hB_1
  have hgθ₁_eq : γ * θ₁ = α.toReal * Real.log N :=
    (lsBN_eq_zero_iff hN hα1 hα_top (γ * θ₁)).mp hB_g
  rw [hθ₁_eq] at hgθ₁_eq
  have hsub : (γ - 1) * (α.toReal * Real.log N) = 0 := by linarith
  exact hγ1 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hz₀_pos.ne'))

/-- Negative second partial derivative along $\theta_2 = 0$: at every solution $\theta_1$ of
the reduced equation $B_N^\alpha(\theta_1) = -6\gamma B_N^\alpha(\gamma \theta_1)$ with $N > 1$,
$0 < \gamma < 1$, and $1 < \alpha < \top$, the second partial derivative $P_2^\alpha(\theta_1, 0)$
is strictly negative (and in particular nonzero). -/
theorem theorem_1_erratum_partial2_neg_at_reduced_sol {N γ : ℝ} (hN : 1 < N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) {θ₁ : ℝ}
    (hsol : lsBN N α θ₁ = -6 * γ * lsBN N α (γ * θ₁)) :
    lsPartial2 N α γ θ₁ 0 < 0 := by
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  let z₀ := α.toReal * Real.log N
  have hz₀_pos : 0 < z₀ := mul_pos ha0 (Real.log_pos hN)
  have hθ₁_gt : z₀ < θ₁ := by
    by_contra! hle
    have hg_lt : γ * θ₁ < z₀ := by
      rcases le_or_gt θ₁ 0 with hle0 | hpos0
      · exact (mul_nonpos_of_nonneg_of_nonpos hγ0.le hle0).trans_lt hz₀_pos
      · exact (mul_lt_of_lt_one_left hpos0 hγ1).trans_le hle
    have hB_le : lsBN N α θ₁ ≤ 0 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ((lsBN_neg_iff hN hα1 hα_top θ₁).mpr hlt).le
      · rw [heq]; exact ((lsBN_eq_zero_iff hN hα1 hα_top z₀).mpr rfl).le
    have hBg_neg : lsBN N α (γ * θ₁) < 0 := (lsBN_neg_iff hN hα1 hα_top (γ * θ₁)).mpr hg_lt
    nlinarith
  have hB_pos : 0 < lsBN N α θ₁ := (lsBN_pos_iff hN hα1 hα_top θ₁).mpr hθ₁_gt
  have hBg_neg : lsBN N α (γ * θ₁) < 0 := by nlinarith
  rw [show lsPartial2 N α γ θ₁ 0 = 3 * γ * lsBN N α (γ * θ₁) by
    rw [lsPartial2_eq_lsBN, show θ₁ + 5 * 0 = θ₁ by ring, sub_zero]; ring]
  exact mul_neg_of_pos_of_neg (by positivity) hBg_neg

/-- Crossover interval enclosure for reduced solutions: for $N > 1$, $0 < \gamma < 1/6$, and
$a > 1$, every solution $\theta_1$ of $B_N^a(\theta_1) = -6\gamma B_N^a(\gamma \theta_1)$ satisfies
$a \log N < \theta_1 < a \gamma^{-1} \log N$ (rather than $\theta_1 > a \gamma^{-1} \log N$). -/
theorem theorem_1_erratum_crossover_upper_bound {N γ a θ₁ : ℝ} (hN : 1 < N)
    (hγ0 : 0 < γ) (hγ6 : γ < 1 / 6) (ha : 1 < a)
    (hsol : lsBN N (ENNReal.ofReal a) θ₁ = -6 * γ * lsBN N (ENNReal.ofReal a) (γ * θ₁)) :
    a * Real.log N < θ₁ ∧ θ₁ < a * γ⁻¹ * Real.log N := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hα1 : 1 < ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff ha0).mpr ha
  have hα_top : ENNReal.ofReal a < ⊤ := ENNReal.ofReal_lt_top
  have htoReal : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0.le
  have hp2_neg : lsPartial2 N (ENNReal.ofReal a) γ θ₁ 0 < 0 :=
    theorem_1_erratum_partial2_neg_at_reduced_sol hN hγ0 (by linarith) hα1 hα_top hsol
  rw [show lsPartial2 N (ENNReal.ofReal a) γ θ₁ 0 =
    3 * γ * lsBN N (ENNReal.ofReal a) (γ * θ₁) by
    rw [lsPartial2_eq_lsBN, show θ₁ + 5 * 0 = θ₁ by ring, sub_zero]; ring] at hp2_neg
  have hBg_neg : lsBN N (ENNReal.ofReal a) (γ * θ₁) < 0 :=
    neg_of_mul_neg_right hp2_neg (by positivity)
  have hB_pos : 0 < lsBN N (ENNReal.ofReal a) θ₁ := by nlinarith
  have hhigh_mul : γ * θ₁ < a * Real.log N := by
    simpa [htoReal] using (lsBN_neg_iff hN hα1 hα_top (γ * θ₁)).mp hBg_neg
  refine ⟨by simpa [htoReal] using (lsBN_pos_iff hN hα1 hα_top θ₁).mp hB_pos, ?_⟩
  calc
    θ₁ = γ⁻¹ * (γ * θ₁) := by field_simp [hγ0.ne']
    _ < γ⁻¹ * (a * Real.log N) := mul_lt_mul_of_pos_left hhigh_mul (inv_pos.mpr hγ0)
    _ = a * γ⁻¹ * Real.log N := by ring

private lemma small_alpha_w_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 11 / 50) :
    let w₀ : ℝ := 1 / (2 : ℝ) ^ (2 - (11 / 10 : ℝ)⁻¹)
    let w : ℝ := Real.exp x / (1 + Real.exp x) ^ (2 - (11 / 10 : ℝ)⁻¹)
    w₀ ≤ w ∧ w ≤ (4 / 3) * w₀ := by
  dsimp only
  have h2a : (2 : ℝ) - (11 / 10 : ℝ)⁻¹ = 12 / 11 := by norm_num
  rw [h2a]
  let s := Real.exp x
  have hs_ge : 1 ≤ s := Real.one_le_exp hx0
  have hs_le : s ≤ 50 / 39 := by
    have hpos : 0 < 1 - x := by linarith
    have hinv : s ≤ (1 - x)⁻¹ := by
      calc
        s = (Real.exp (-x))⁻¹ := by dsimp only [s]; rw [Real.exp_neg, inv_inv]
        _ ≤ (1 - x)⁻¹ := inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-x)])
    exact hinv.trans (by rw [inv_le_comm₀ hpos (by norm_num)]; linarith)
  have hs_pos : 0 < s := Real.exp_pos x
  have h1s_pos : 0 < 1 + s := by linarith
  refine ⟨?_, ?_⟩
  · let δ := s - 1
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hδ4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
    have hδ_pow4 : δ ^ 4 ≤ δ := hδ4.trans hδ2
    have h43 : (1 + δ / 2) ^ 4 ≤ (1 + δ) ^ 3 := by
      have hid : (1 + δ) ^ 3 - (1 + δ / 2) ^ 4 =
          (δ - δ ^ 4) + (3 / 2) * δ ^ 2 + (1 / 2) * δ ^ 3 + (15 / 16) * δ ^ 4 := by ring
      have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hcub : 0 ≤ δ ^ 3 := by positivity
      have hqua : 0 ≤ δ ^ 4 := by positivity
      linarith
    have h12_9 : (1 + δ / 2) ^ 12 ≤ (1 + δ) ^ 9 := by
      calc
        (1 + δ / 2) ^ 12 = ((1 + δ / 2) ^ 4) ^ 3 := by ring
        _ ≤ ((1 + δ) ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) h43 3
        _ = (1 + δ) ^ 9 := by ring
    have h12_11 : ((1 + s) / 2) ^ 12 ≤ s ^ 11 := by
      rw [show (1 + s) / 2 = 1 + δ / 2 by dsimp only [δ]; ring,
        show s = 1 + δ by dsimp only [δ]; ring]
      exact h12_9.trans (pow_le_pow_right₀ (by linarith) (by decide : 9 ≤ 11))
    have h12_11_r : ((1 + s) / 2) ^ (12 : ℝ) ≤ s ^ (11 : ℝ) := by exact_mod_cast h12_11
    have hrpow := Real.rpow_le_rpow (by positivity) h12_11_r (by norm_num : (0 : ℝ) ≤ 1 / 11)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hs_pos.le,
      show (12 : ℝ) * (1 / 11) = 12 / 11 by norm_num,
      show (11 : ℝ) * (1 / 11) = 1 by norm_num, Real.rpow_one,
      Real.div_rpow h1s_pos.le (by norm_num)] at hrpow
    have hmul : (1 + s) ^ (12 / 11 : ℝ) ≤ s * (2 : ℝ) ^ (12 / 11 : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hrpow
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · have hden : (2 : ℝ) ^ (12 / 11 : ℝ) ≤ (1 + s) ^ (12 / 11 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hnum : s ≤ 4 / 3 := by linarith
    calc
      s / (1 + s) ^ (12 / 11 : ℝ) ≤ (4 / 3) / (2 : ℝ) ^ (12 / 11 : ℝ) :=
        div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = (4 / 3) * (1 / (2 : ℝ) ^ (12 / 11 : ℝ)) := by ring

private lemma small_alpha_exp_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 100) :
    Real.exp u - 1 ≤ (100 / 99) * u := by
  have hpos : 0 < 1 - u := by linarith
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    calc
      Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - u)⁻¹ := inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-u)])
  have hsub : Real.exp u - 1 ≤ u / (1 - u) := by
    calc
      Real.exp u - 1 ≤ (1 - u)⁻¹ - 1 := by linarith
      _ = u / (1 - u) := by field_simp [hpos.ne']; ring
  linarith [(div_le_iff₀ hpos).mpr (by nlinarith : u ≤ (100 / 99) * u * (1 - u))]

private lemma small_alpha_one_sub_exp_neg_ge {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 5) :
    (5 / 6) * u ≤ 1 - Real.exp (-u) := by
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp u])
  have hsub : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    calc
      u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [hpos.ne']; ring
      _ ≤ 1 - Real.exp (-u) := by linarith
  linarith [(le_div_iff₀ hpos).mpr (by nlinarith : (5 / 6) * u * (1 + u) ≤ u)]

private lemma small_alpha_ratio_contradiction {w₀ z₀ z_pen z_pull θ₁ B_pen B_pull B_θ : ℝ}
    (hw₀ : 0 < w₀) (hz_pen0 : 0 < z_pen) (hz_pen : z_pen < z₀)
    (hB1 : B_θ = -(3 / 10) * B_pull) (hB2 : 2 * B_pen = 5 * B_pull)
    (hsum : 5 * z_pen + z_pull = (3 / 10) * θ₁)
    (hpen_ub : -B_pen ≤ (136 / 100) * w₀ * ((z₀ - z_pen) / (11 / 10)))
    (hpull_ub : -B_pull ≤ (136 / 100) * w₀ * ((z₀ - z_pull) / (11 / 10)))
    (hpull_lb : w₀ * ((z₀ - z_pull) / (11 / 10)) ≤ -B_pull)
    (hθ_lb : (5 / 6) * w₀ * ((θ₁ - z₀) / (11 / 10)) ≤ B_θ) : False := by
  have h1 : 5 * (w₀ * ((z₀ - z_pull) / (11 / 10))) ≤
      2 * ((136 / 100) * w₀ * ((z₀ - z_pen) / (11 / 10))) := by linarith
  have hpull_le_pen : z₀ - z_pull ≤ (55 / 100) * (z₀ - z_pen) := by
    have : w₀ * (5 * ((z₀ - z_pull) / (11 / 10)) -
        2 * (136 / 100) * ((z₀ - z_pen) / (11 / 10))) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this hw₀; nlinarith [sub_pos.mpr hz_pen]
  have h2 : (5 / 6) * w₀ * ((θ₁ - z₀) / (11 / 10)) ≤
      (3 / 10) * ((136 / 100) * w₀ * ((z₀ - z_pull) / (11 / 10))) := by linarith
  have hθ_ub : θ₁ - z₀ ≤ (28 / 100) * z₀ := by
    have : w₀ * ((5 / 6) * ((θ₁ - z₀) / (11 / 10)) -
        (3 / 10) * (136 / 100) * ((z₀ - z_pull) / (11 / 10))) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this hw₀; nlinarith [sub_pos.mpr hz_pen]
  have hid :
      5 * (z₀ - z_pen) + (z₀ - z_pull) = (57 / 10) * z₀ - (3 / 10) * (θ₁ - z₀) := by linarith
  linarith

/-- Non-existence of critical points in the clean-accuracy cone at small $\alpha > 1$: for
$N = 101/100$, $\gamma = 1/20$, and $\alpha = 11/10$, there exists no critical point of the noisy
risk inside `IsGoodLSSolution`. -/
theorem theorem_1_erratum_no_good_stationary_small_alpha :
    ¬∃ θ : EuclideanSpace ℝ (Fin 2),
      IsGoodLSSolution θ ∧
        lsPartial1 (101 / 100) (ENNReal.ofReal (11 / 10)) (1 / 20) (θ.ofLp 0) (θ.ofLp 1) = 0 ∧
        lsPartial2 (101 / 100) (ENNReal.ofReal (11 / 10)) (1 / 20) (θ.ofLp 0) (θ.ofLp 1) = 0 := by
  rintro ⟨θ, hgood, hp1, hp2⟩
  have hN : (1 : ℝ) < 101 / 100 := by norm_num
  have hN0 : (0 : ℝ) < 101 / 100 := by norm_num
  have hγ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have ha0 : (0 : ℝ) < 11 / 10 := by norm_num
  have hα1 : 1 < ENNReal.ofReal (11 / 10) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by norm_num)
  have hα_top : ENNReal.ofReal (11 / 10) < ⊤ := ENNReal.ofReal_lt_top
  have htoReal : (ENNReal.ofReal (11 / 10)).toReal = 11 / 10 := ENNReal.toReal_ofReal ha0.le
  obtain ⟨hB1, hB2⟩ := lsBN_eq_of_partials_eq_zero hγ0.ne' hp1 hp2
  rw [isGoodLSSolution_def] at hgood
  obtain ⟨hθ1_pos, hθ12, hθ15⟩ := hgood
  set θ₁ := θ.ofLp 0
  set θ₂ := θ.ofLp 1
  set z_pen := (1 / 20 : ℝ) * (θ₁ - θ₂)
  set z_pull := (1 / 20 : ℝ) * (θ₁ + 5 * θ₂)
  set z₀ := (11 / 10 : ℝ) * Real.log (101 / 100)
  have hz_pen_pos : 0 < z_pen := mul_pos hγ0 (sub_pos.mpr hθ12)
  have hz_pull_pos : 0 < z_pull := mul_pos hγ0 (by linarith)
  have hz₀_low : 11 / 1010 ≤ z₀ := by
    have := Real.one_sub_inv_le_log_of_pos hN0; dsimp only [z₀] at *; nlinarith
  have hz₀_high : z₀ ≤ 11 / 1000 := by
    have := Real.log_le_sub_one_of_pos hN0; dsimp only [z₀] at *; nlinarith
  have hz₀_pos : 0 < z₀ := by linarith
  have hθ1_gt : z₀ < θ₁ := by
    by_contra! hle
    have hpull_lt : z_pull < z₀ := by dsimp only [z_pull]; nlinarith
    have hBθ_le : lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) θ₁ ≤ 0 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ((lsBN_neg_iff hN hα1 hα_top θ₁).mpr (by simpa [htoReal, z₀] using hlt)).le
      · rw [heq]; exact ((lsBN_eq_zero_iff hN hα1 hα_top z₀).mpr (by simp [htoReal, z₀])).le
    have hBpull_neg : lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) z_pull < 0 :=
      (lsBN_neg_iff hN hα1 hα_top z_pull).mpr (by simpa [htoReal, z₀] using hpull_lt)
    nlinarith
  have hBpull_neg : lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) z_pull < 0 := by
    have hBθ_pos := (lsBN_pos_iff hN hα1 hα_top θ₁).mpr (by simpa [htoReal, z₀] using hθ1_gt)
    nlinarith
  have hBpen_neg : lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) z_pen < 0 := by nlinarith
  have hz_pull_lt : z_pull < z₀ := by
    simpa [htoReal, z₀] using (lsBN_neg_iff hN hα1 hα_top z_pull).mp hBpull_neg
  have hz_pen_lt : z_pen < z₀ := by
    simpa [htoReal, z₀] using (lsBN_neg_iff hN hα1 hα_top z_pen).mp hBpen_neg
  have hsum_z : 5 * z_pen + z_pull = (3 / 10 : ℝ) * θ₁ := by dsimp only [z_pen, z_pull]; ring
  have hθ1_lt : θ₁ < 11 / 50 := by linarith
  let w₀ : ℝ := 1 / (2 : ℝ) ^ (2 - (11 / 10 : ℝ)⁻¹)
  have hw₀_pos : 0 < w₀ := by positivity
  have hB_ub : ∀ z : ℝ, 0 ≤ z → z < z₀ →
      -lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) z ≤
        (136 / 100) * w₀ * ((z₀ - z) / (11 / 10)) := by
    intro z hz0 hz_lt
    rw [lsBN_ofReal_eq_w_mul hN0 ha0 z]
    have hexp_ub := small_alpha_exp_sub_one_le (u := (z₀ - z) / (11 / 10))
      (div_nonneg (sub_nonneg.mpr hz_lt.le) (by norm_num)) (by linarith)
    have hw_ub : Real.exp z / (1 + Real.exp z) ^ (2 - (11 / 10 : ℝ)⁻¹) ≤ (4 / 3) * w₀ :=
      (small_alpha_w_bounds hz0 (by linarith)).2
    have hnonneg : 0 ≤ Real.exp ((z₀ - z) / (11 / 10)) - 1 := by
      linarith [Real.add_one_le_exp ((z₀ - z) / (11 / 10))]
    rw [show -(z - (11 / 10) * Real.log (101 / 100)) / (11 / 10) = (z₀ - z) / (11 / 10) by
      dsimp only [z₀]; ring,
      show -(Real.exp z / (1 + Real.exp z) ^ (2 - (11 / 10 : ℝ)⁻¹) *
        (1 - Real.exp ((z₀ - z) / (11 / 10)))) =
        (Real.exp z / (1 + Real.exp z) ^ (2 - (11 / 10 : ℝ)⁻¹)) *
          (Real.exp ((z₀ - z) / (11 / 10)) - 1) by ring]
    calc
      (Real.exp z / (1 + Real.exp z) ^ (2 - (11 / 10 : ℝ)⁻¹)) *
          (Real.exp ((z₀ - z) / (11 / 10)) - 1)
        ≤ ((4 / 3) * w₀) * (Real.exp ((z₀ - z) / (11 / 10)) - 1) :=
          mul_le_mul_of_nonneg_right hw_ub hnonneg
      _ ≤ ((4 / 3) * w₀) * ((100 / 99) * ((z₀ - z) / (11 / 10))) :=
          mul_le_mul_of_nonneg_left hexp_ub (by positivity : 0 ≤ (4 / 3) * w₀)
      _ ≤ (136 / 100) * w₀ * ((z₀ - z) / (11 / 10)) := by nlinarith [sub_pos.mpr hz_lt]
  have hBpull_lb : w₀ * ((z₀ - z_pull) / (11 / 10)) ≤
      -lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) z_pull := by
    rw [lsBN_ofReal_eq_w_mul hN0 ha0 z_pull]
    have hexp_lb : (z₀ - z_pull) / (11 / 10) ≤ Real.exp ((z₀ - z_pull) / (11 / 10)) - 1 := by
      linarith [Real.add_one_le_exp ((z₀ - z_pull) / (11 / 10))]
    have hw_lb : w₀ ≤ Real.exp z_pull / (1 + Real.exp z_pull) ^ (2 - (11 / 10 : ℝ)⁻¹) :=
      (small_alpha_w_bounds hz_pull_pos.le (by linarith)).1
    rw [show -(z_pull - (11 / 10) * Real.log (101 / 100)) / (11 / 10) =
      (z₀ - z_pull) / (11 / 10) by dsimp only [z₀]; ring,
      show -(Real.exp z_pull / (1 + Real.exp z_pull) ^ (2 - (11 / 10 : ℝ)⁻¹) *
        (1 - Real.exp ((z₀ - z_pull) / (11 / 10)))) =
        (Real.exp z_pull / (1 + Real.exp z_pull) ^ (2 - (11 / 10 : ℝ)⁻¹)) *
          (Real.exp ((z₀ - z_pull) / (11 / 10)) - 1) by ring]
    exact mul_le_mul hw_lb hexp_lb (by positivity) (by positivity)
  have hBθ_lb : (5 / 6) * w₀ * ((θ₁ - z₀) / (11 / 10)) ≤
      lsBN (101 / 100) (ENNReal.ofReal (11 / 10)) θ₁ := by
    rw [lsBN_ofReal_eq_w_mul hN0 ha0 θ₁]
    have hexp_lb := small_alpha_one_sub_exp_neg_ge (u := (θ₁ - z₀) / (11 / 10))
      (div_nonneg (sub_nonneg.mpr hθ1_gt.le) (by norm_num)) (by linarith)
    have hw_lb : w₀ ≤ Real.exp θ₁ / (1 + Real.exp θ₁) ^ (2 - (11 / 10 : ℝ)⁻¹) :=
      (small_alpha_w_bounds (hz₀_pos.le.trans hθ1_gt.le) hθ1_lt.le).1
    rw [show -(θ₁ - (11 / 10) * Real.log (101 / 100)) / (11 / 10) =
      -((θ₁ - z₀) / (11 / 10)) by dsimp only [z₀]; ring]
    calc
      (5 / 6) * w₀ * ((θ₁ - z₀) / (11 / 10)) = w₀ * ((5 / 6) * ((θ₁ - z₀) / (11 / 10))) := by ring
      _ ≤ (Real.exp θ₁ / (1 + Real.exp θ₁) ^ (2 - (11 / 10 : ℝ)⁻¹)) *
            (1 - Real.exp (-((θ₁ - z₀) / (11 / 10)))) :=
          mul_le_mul hw_lb hexp_lb (by positivity) (by positivity)
  exact small_alpha_ratio_contradiction hw₀_pos hz_pen_pos hz_pen_lt
    (by linarith [hB1]) hB2 hsum_z
    (hB_ub z_pen hz_pen_pos.le hz_pen_lt) (hB_ub z_pull hz_pull_pos.le hz_pull_lt)
    hBpull_lb hBθ_lb

/-- Existence of clean-accurate solutions to the reduced equation on $\theta_2 = 0$: for every
$0 < p < 1/2$, $0 < \gamma < 1/6$, and $a > 1$ ($N = (1 - p)/p$), there exists
$\theta_1 \in (a \log N, a \gamma^{-1} \log N)$ solving
$B_N^a(\theta_1) = -6\gamma B_N^a(\gamma \theta_1)$ such that $(\theta_1, 0)$ lies in
`IsGoodLSSolution` and achieves clean classification accuracy $1$. -/
theorem theorem_1_repaired_reduced_eq {p γ a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hγ0 : 0 < γ) (hγ6 : γ < 1 / 6) (ha : 1 < a) :
    let N := (1 - p) / p
    ∃ θ₁ ∈ Set.Ioo (a * Real.log N) (a * γ⁻¹ * Real.log N),
      lsBN N (ENNReal.ofReal a) θ₁ = -6 * γ * lsBN N (ENNReal.ofReal a) (γ * θ₁) ∧
        IsGoodLSSolution (WithLp.toLp 2 ![θ₁, 0]) ∧
        lsCleanAccuracy γ (WithLp.toLp 2 ![θ₁, 0]) = 1 := by
  dsimp only
  let N := (1 - p) / p
  have hN : 1 < N := by dsimp only [N]; rw [one_lt_div hp0]; linarith
  have ha0 : 0 < a := zero_lt_one.trans ha
  let α := ENNReal.ofReal a
  have hα1 : 1 < α := by
    dsimp only [α]; rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff ha0).mpr ha
  have hα_top : α < ⊤ := ENNReal.ofReal_lt_top
  have htoReal : α.toReal = a := ENNReal.toReal_ofReal ha0.le
  let lo := a * Real.log N
  let hi := a * γ⁻¹ * Real.log N
  have hlo_pos : 0 < lo := mul_pos ha0 (Real.log_pos hN)
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]
    have hinv_gt : 1 < γ⁻¹ := (one_lt_inv₀ hγ0).mpr (by linarith)
    calc
      a * Real.log N = a * 1 * Real.log N := by ring
      _ < a * γ⁻¹ * Real.log N := by nlinarith [Real.log_pos hN]
  let g : ℝ → ℝ := fun t ↦ lsBN N α t + 6 * γ * lsBN N α (γ * t)
  have hg_cont : Continuous g :=
    (continuous_lsBN N α).add
      (continuous_const.mul ((continuous_lsBN N α).comp (continuous_const.mul continuous_id)))
  have hg_lo : g lo < 0 := by
    dsimp only [g]
    have hBlo : lsBN N α lo = 0 :=
      (lsBN_eq_zero_iff hN hα1 hα_top lo).mpr (by dsimp only [lo]; rw [htoReal])
    have hglo_lt : γ * lo < α.toReal * Real.log N := by
      rw [htoReal]; change γ * lo < lo; nlinarith
    rw [hBlo, zero_add]
    exact mul_neg_of_pos_of_neg (by positivity) ((lsBN_neg_iff hN hα1 hα_top (γ * lo)).mpr hglo_lt)
  have hg_hi : 0 < g hi := by
    dsimp only [g]
    have hBhi : 0 < lsBN N α hi :=
      (lsBN_pos_iff hN hα1 hα_top hi).mpr (by dsimp only [hi]; rw [htoReal]; exact hlo_lt_hi)
    have hghi_eq : γ * hi = α.toReal * Real.log N := by
      rw [htoReal]; dsimp only [hi]; field_simp [hγ0.ne']
    rw [(lsBN_eq_zero_iff hN hα1 hα_top (γ * hi)).mpr hghi_eq, mul_zero, add_zero]
    exact hBhi
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
    intermediate_value_Icc hlo_lt_hi.le hg_cont.continuousOn ⟨hg_lo.le, hg_hi.le⟩
  have hθ₁_gt : lo < θ₁ := by
    refine lt_of_le_of_ne hθ₁_mem.1 fun h ↦ ?_; rw [h, hθ₁_eq] at hg_lo; exact lt_irrefl 0 hg_lo
  have hθ₁_lt : θ₁ < hi := by
    refine lt_of_le_of_ne hθ₁_mem.2 fun h ↦ ?_; rw [← h, hθ₁_eq] at hg_hi; exact lt_irrefl 0 hg_hi
  have hgood : IsGoodLSSolution (WithLp.toLp 2 ![θ₁, 0]) := by
    rw [isGoodLSSolution_def]
    change 0 < θ₁ ∧ (0 : ℝ) < θ₁ ∧ -5 * 0 < θ₁
    have hθ₁_pos : 0 < θ₁ := hlo_pos.trans hθ₁_gt
    exact ⟨hθ₁_pos, hθ₁_pos, by linarith⟩
  refine ⟨θ₁, ⟨hθ₁_gt, hθ₁_lt⟩, ?_, hgood,
    (isGoodLSSolution_iff_cleanAccuracy_eq_one hγ0 _).mp hgood⟩
  dsimp only [g] at hθ₁_eq; linarith

end Theorem1Failure

end Papers.arxiv_2302_09114
