module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhu Wang, Shuaishuai Guo, Yiqin Deng,
   Haixia Zhang, Yuguang Fang, "Privacy-Preserving Task-Oriented Semantic Communications Against
   Model Inversion Attacks", arXiv:2312.03252 (v1), https://arxiv.org/abs/2312.03252. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2312_03252.«AdamMoments»
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence Analysis of Adam (Proposition 1 and Appendix C)

Formalization of the virtual-sequence descent analysis, Proposition 1
($\mathcal{O}(\log T / \sqrt{T})$ expected stationarity rate), and compiling
counterexamples (`\label{slmb}`, Eqs. (26), (37), and (41)–(44)) from Wang, Guo, Deng, Zhang, and
Fang, *Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks*
(`arXiv:2312.03252v1`).

## Main declarations

- `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.virtualIterate`: virtual sequence
  $z^{(t)} = w^{(t)} + \frac{\beta_{1,t}}{1 - \beta_{1,t}} (w^{(t)} - w^{(t-1)})$ (`t ≥ 2`,
  $z^{(1)} = w^{(1)}$).
- `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.expected_descent_bound`: expected weighted
  gradient descent inequality (Eq. (37)).
- `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.proposition1_convergence`: repaired Proposition 1
  (Eq. (26) / Eq. (44)), proving
  $\min_{1 \le t \le T} \mathbb{E}[\|\nabla F(\mathbf{w}^{(t)})\|^2] \le
  \frac{1}{\sqrt{T}}(G_1 + G_2 \log T)$ with explicit $T$-independent constants $G_1, G_2 \ge 0$.
- `Papers.arxiv_2312_03252.erratum_prop1_equality_counterexample`,
  `Papers.arxiv_2312_03252.erratum_assumption4_norm_vs_coord_counterexample`: compiling
  counterexamples for the two discrepancies recorded in `README.md#formalization-notes`.

## Source correspondence

- `Main.tex` (`\label{slmb}`, Eq. (26), Eqs. (37) and (41)–(44)):
  `virtualIterate`, `expected_descent_bound`, `proposition1_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace BigOperators

/-! ### Auxiliary summation and Bochner integral lemmas -/

private lemma sum_Icc_two_sub_one_inv_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, (1 / ((t - 1 : ℕ) : ℝ)) ≤ 1 + Real.log (T : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp
  · have hbij :
        ∑ t ∈ Finset.Icc 2 T, (1 / ((t - 1 : ℕ) : ℝ)) =
          ∑ s ∈ Finset.Icc 1 (T - 1), (1 / (s : ℝ)) := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs
        refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hlog : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    linarith [sum_Icc_inv_le_one_add_log (show 1 ≤ T - 1 by omega)]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_add3_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x + y) z).trans (add_le_add_left (norm_add_le x y) _)
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    nlinarith [norm_nonneg (x + y + z), norm_nonneg x, norm_nonneg y, norm_nonneg z]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma integrable_finset_sum' {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

namespace AmsgradAdamTrajectory

variable {Ω : Type*} {d : ℕ} (traj : AmsgradAdamTrajectory Ω d)

/-- Virtual-sequence auxiliary iterate `z^{(t)}` (`z^{(1)} = w^{(1)}` and
`z^{(t)} = w^{(t)} + (β_{1,t} / (1 - β_{1,t})) (w^{(t)} - w^{(t-1)})` for `t ≥ 2`). -/
noncomputable def virtualIterate (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if t ≤ 1 then traj.w ω t
  else traj.w ω t +
    (traj.beta1Sched t / (1 - traj.beta1Sched t)) • (traj.w ω t - traj.w ω (t - 1))

private noncomputable def schedRatio (t : ℕ) : ℝ :=
  traj.beta1Sched t / (1 - traj.beta1Sched t)

private noncomputable def precondGradStep (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)

private noncomputable def momentDriftStep (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if t ≤ 1 then 0
  else WithLp.toLp 2 fun i ↦
    traj.schedRatio t *
      (traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
        traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) * (traj.m ω (t - 1)).ofLp i

private noncomputable def schedDriftStep (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (traj.schedRatio (t + 1) - traj.schedRatio t) • (traj.w ω (t + 1) - traj.w ω t)

private lemma one_sub_beta1Sched_pos (t : ℕ) : 0 < 1 - traj.beta1Sched t := by
  linarith [traj.beta1Sched_le t, traj.beta1_lt_one]

private lemma schedRatio_nonneg (t : ℕ) : 0 ≤ traj.schedRatio t :=
  div_nonneg (traj.beta1Sched_nonneg t) (traj.one_sub_beta1Sched_pos t).le

private lemma schedRatio_le (t : ℕ) : traj.schedRatio t ≤ traj.beta1 / (1 - traj.beta1) := by
  dsimp only [schedRatio]
  have h1b : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hsch := traj.beta1Sched_le t
  rw [div_le_div_iff₀ (traj.one_sub_beta1Sched_pos t) h1b]
  nlinarith [traj.beta1Sched_nonneg t]

private lemma schedRatio_anti {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    traj.schedRatio t ≤ traj.schedRatio s := by
  dsimp only [schedRatio]
  have hsch := traj.beta1Sched_anti hs hst
  rw [div_le_div_iff₀ (traj.one_sub_beta1Sched_pos t) (traj.one_sub_beta1Sched_pos s)]
  nlinarith [traj.beta1Sched_nonneg t]

private lemma virtualIterate_succ_sub (ω : Ω) {t : ℕ} (ht : 1 ≤ t) :
    traj.virtualIterate ω (t + 1) - traj.virtualIterate ω t =
      -(traj.precondGradStep ω t) + traj.momentDriftStep ω t + traj.schedDriftStep ω t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · ext i
    simp only [virtualIterate, precondGradStep, momentDriftStep, schedDriftStep, schedRatio,
      show 1 ≤ 1 by decide, ↓reduceIte, show ¬ (1 + 1 ≤ 1) by omega, Nat.add_sub_cancel,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, add_zero]
    have hm1 : (traj.m ω 1).ofLp i = (1 - traj.beta1Sched 1) * (traj.g ω 1).ofLp i := by
      simpa [traj.m_zero] using traj.m_succ ω i le_rfl
    rw [traj.w_succ_eq_effStep ω i le_rfl, hm1]
    field_simp [(traj.one_sub_beta1Sched_pos 1).ne', (traj.one_sub_beta1Sched_pos 2).ne']
    ring
  · ext i
    simp only [virtualIterate, precondGradStep, momentDriftStep, schedDriftStep, schedRatio,
      show ¬ (t + 1 ≤ 1) by omega, show ¬ (t ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    have hmt := traj.m_succ ω i ht
    have hwt := traj.w_succ_eq_effStep ω i ht
    have hwt1 := traj.w_succ_eq_effStep ω i (show 1 ≤ t - 1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hwt1
    have hw0t : (traj.w ω (t - 1)).ofLp i =
        (traj.w ω t).ofLp i +
          traj.effStep (t - 1) *
            ((traj.m ω (t - 1)).ofLp i / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) := by
      linarith
    have hb0 : 1 - traj.beta1Sched t ≠ 0 := (traj.one_sub_beta1Sched_pos t).ne'
    have hb1 : 1 - traj.beta1Sched (t + 1) ≠ 0 := (traj.one_sub_beta1Sched_pos (t + 1)).ne'
    rw [hwt, hw0t, hmt, add_div]
    generalize traj.beta1Sched t = b0 at hb0 ⊢
    generalize traj.beta1Sched (t + 1) = b1 at hb1 ⊢
    field_simp [hb0, hb1]
    ring

private lemma norm_precondGradStep_le
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {t : ℕ} (ht : 1 ≤ t) :
    ‖traj.precondGradStep ω t‖ ≤ traj.effStep t * G / c := by
  have hc_pos : 0 < c := hc.1
  have hsq : ‖traj.precondGradStep ω t‖ ^ 2 ≤ (traj.effStep t * G / c) ^ 2 := by
    rw [← sum_sq_ofLp_eq_norm_sq]
    have hcoord : ∀ i : Fin d,
        ((traj.precondGradStep ω t).ofLp i) ^ 2 ≤
          (traj.effStep t / c) ^ 2 * ((traj.g ω t).ofLp i) ^ 2 := by
      intro i
      have hv_ge := traj.c_le_sqrt_secondMomentHat hc ω t i
      have hdiv : traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤ traj.effStep t / c :=
        div_le_div_of_nonneg_left (traj.effStep_pos ht).le hc_pos hv_ge
      have hrew : (traj.precondGradStep ω t).ofLp i =
          (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) * (traj.g ω t).ofLp i := by
        dsimp only [precondGradStep]; ring
      rw [hrew, mul_pow]
      gcongr
      exact div_nonneg (traj.effStep_pos ht).le (Real.sqrt_nonneg _)
    calc
      (∑ i : Fin d, ((traj.precondGradStep ω t).ofLp i) ^ 2)
          ≤ ∑ i : Fin d, (traj.effStep t / c) ^ 2 * ((traj.g ω t).ofLp i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (traj.effStep t / c) ^ 2 * ‖traj.g ω t‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_ofLp_eq_norm_sq]
      _ ≤ (traj.effStep t / c) ^ 2 * G ^ 2 := by
          gcongr
          exact (hG.2 ω ht).2
      _ = (traj.effStep t * G / c) ^ 2 := by ring
  nlinarith [norm_nonneg (traj.precondGradStep ω t),
    div_nonneg (mul_nonneg (traj.effStep_pos ht).le hG.1.le) hc_pos.le]

private lemma norm_momentDriftStep_sq_le
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G) (ω : Ω) {t : ℕ} (ht2 : 2 ≤ t) :
    ‖traj.momentDriftStep ω t‖ ^ 2 ≤ (traj.beta1 / (1 - traj.beta1)) ^ 2 * G ^ 2 *
      ∑ i : Fin d,
        (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 := by
  have _ := c
  rw [← sum_sq_ofLp_eq_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [momentDriftStep, show ¬ (t ≤ 1) by omega, ↓reduceIte]
  have hm_le : |(traj.m ω (t - 1)).ofLp i| ≤ G :=
    (abs_ofLp_le_norm (traj.m ω (t - 1)) i).trans (traj.norm_firstMoment_le hG ω (t - 1))
  have hm_sq : ((traj.m ω (t - 1)).ofLp i) ^ 2 ≤ G ^ 2 := by
    nlinarith [abs_nonneg ((traj.m ω (t - 1)).ofLp i), sq_abs ((traj.m ω (t - 1)).ofLp i)]
  have hγ_sq : (traj.schedRatio t) ^ 2 ≤ (traj.beta1 / (1 - traj.beta1)) ^ 2 := by
    nlinarith [traj.schedRatio_nonneg t, traj.schedRatio_le t]
  calc
    (traj.schedRatio t *
        (traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) *
        (traj.m ω (t - 1)).ofLp i) ^ 2
        = (traj.schedRatio t) ^ 2 * ((traj.m ω (t - 1)).ofLp i) ^ 2 *
            (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 := by ring
    _ ≤ (traj.beta1 / (1 - traj.beta1)) ^ 2 * G ^ 2 *
          (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
            traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 := by gcongr

private lemma norm_momentDriftStep_le
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G) (ω : Ω) {t : ℕ} (ht2 : 2 ≤ t) :
    ‖traj.momentDriftStep ω t‖ ≤ (traj.beta1 / (1 - traj.beta1)) * G *
      ∑ i : Fin d,
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
  have hB : 0 ≤ traj.beta1 / (1 - traj.beta1) :=
    div_nonneg traj.beta1_nonneg (sub_nonneg.mpr traj.beta1_lt_one.le)
  have hsq : ‖traj.momentDriftStep ω t‖ ^ 2 ≤
      ((traj.beta1 / (1 - traj.beta1)) * G * ∑ i : Fin d,
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) ^ 2 := by
    calc
      ‖traj.momentDriftStep ω t‖ ^ 2
          ≤ (traj.beta1 / (1 - traj.beta1)) ^ 2 * G ^ 2 * ∑ i : Fin d,
              (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 :=
            traj.norm_momentDriftStep_sq_le (c := c) hG ω ht2
      _ = (traj.beta1 / (1 - traj.beta1)) ^ 2 * G ^ 2 * ∑ i : Fin d,
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| ^ 2 := by
            simp only [sq_abs]
      _ ≤ (traj.beta1 / (1 - traj.beta1)) ^ 2 * G ^ 2 * (∑ i : Fin d,
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) ^ 2 := by
            gcongr
            exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
      _ = ((traj.beta1 / (1 - traj.beta1)) * G * ∑ i : Fin d,
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) ^ 2 := by ring
  have hrhs : 0 ≤ (traj.beta1 / (1 - traj.beta1)) * G * ∑ i : Fin d,
      |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| :=
    mul_nonneg (mul_nonneg hB hG.1.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  nlinarith [norm_nonneg (traj.momentDriftStep ω t)]

private lemma norm_schedDriftStep_le
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {t : ℕ} (ht : 1 ≤ t) :
    ‖traj.schedDriftStep ω t‖ ≤
      (traj.schedRatio t - traj.schedRatio (t + 1)) * (G / ((1 - traj.beta1) * c)) := by
  have hc_pos : 0 < c := hc.1
  dsimp only [schedDriftStep]
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (traj.schedRatio_anti ht (Nat.le_succ t)))]
  have hw := traj.norm_w_succ_sub_le hG hc ω ht
  have heff : traj.effStep t ≤ 1 / (1 - traj.beta1) := by
    calc
      traj.effStep t ≤ traj.effStep 1 := traj.effStep_anti le_rfl ht
      _ ≤ 1 / (1 - traj.beta1) := by simpa using traj.effStep_le_inv_sqrt_div le_rfl
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hG_pos : 0 < G := hG.1
  have hw' : ‖traj.w ω (t + 1) - traj.w ω t‖ ≤ G / ((1 - traj.beta1) * c) := by
    calc
      ‖traj.w ω (t + 1) - traj.w ω t‖ ≤ traj.effStep t * G / c := hw
      _ ≤ (1 / (1 - traj.beta1)) * G / c := by gcongr
      _ = G / ((1 - traj.beta1) * c) := by field_simp [h1b_pos.ne', hc_pos.ne']
  exact mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr (traj.schedRatio_anti ht (Nat.le_succ t)))

private lemma pointwise_virtual_descent_bound
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fInf c G : ℝ}
    (hLip : HasLipschitzGrad F gradF L fInf)
    (hLipGrad : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G)
    (ω : Ω) {T : ℕ} (hT : 1 ≤ T) :
    let B := traj.beta1 / (1 - traj.beta1)
    let Mgrad := G + L * B * G / ((1 - traj.beta1) * c)
    (∑ t ∈ Finset.Icc 1 T, traj.effStep t *
      ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
        Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ≤
    ((L * B + (3 / 2 : ℝ) * L) / (1 - traj.beta1) ^ 2) *
        (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
      ((2 * G ^ 2 + Mgrad * B * G) / (1 - traj.beta1)) * ((d : ℝ) / c) +
      ((3 / 2 : ℝ) * L * B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) +
      ((F (traj.w ω 1) - fInf) +
        (Mgrad * B * G / ((1 - traj.beta1) * c) +
          (3 / 2 : ℝ) * L * (B * G / ((1 - traj.beta1) * c)) ^ 2)) := by
  intro B Mgrad
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hc_pos : 0 < c := hc.1
  have hG_pos : 0 < G := hG.1
  have hL_pos : 0 < L := hLip.L_pos
  have hB_nonneg : 0 ≤ B := div_nonneg traj.beta1_nonneg h1b_pos.le
  have hMgrad_nonneg : 0 ≤ Mgrad := by dsimp only [Mgrad]; positivity
  have hz_sub_w_t2 : ∀ {t : ℕ}, 2 ≤ t →
      ‖traj.virtualIterate ω t - traj.w ω t‖ ≤ B * (traj.effStep (t - 1) * G / c) := by
    intro t ht2
    have hzw : traj.virtualIterate ω t - traj.w ω t =
        traj.schedRatio t • (traj.w ω t - traj.w ω (t - 1)) := by
      simp only [virtualIterate, schedRatio, show ¬ (t ≤ 1) by omega, ↓reduceIte]
      abel
    rw [hzw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (traj.schedRatio_nonneg t)]
    have hw := traj.norm_w_succ_sub_le hG hc ω (show 1 ≤ t - 1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hw
    exact mul_le_mul (traj.schedRatio_le t) hw (norm_nonneg _) hB_nonneg
  have hgrad_z : ∀ {t : ℕ}, 1 ≤ t → ‖gradF (traj.virtualIterate ω t)‖ ≤ Mgrad := by
    intro t ht
    have hzw : ‖traj.virtualIterate ω t - traj.w ω t‖ ≤ B * G / ((1 - traj.beta1) * c) := by
      rcases eq_or_lt_of_le ht with rfl | ht2
      · simp only [virtualIterate, show 1 ≤ 1 by decide, ↓reduceIte, sub_self, norm_zero]
        positivity
      · have heff : traj.effStep (t - 1) ≤ 1 / (1 - traj.beta1) := by
          calc
            traj.effStep (t - 1) ≤ traj.effStep 1 := traj.effStep_anti le_rfl (by omega)
            _ ≤ 1 / (1 - traj.beta1) := by simpa using traj.effStep_le_inv_sqrt_div le_rfl
        calc
          ‖traj.virtualIterate ω t - traj.w ω t‖ ≤ B * (traj.effStep (t - 1) * G / c) :=
            hz_sub_w_t2 ht2
          _ ≤ B * ((1 / (1 - traj.beta1)) * G / c) := by gcongr
          _ = B * G / ((1 - traj.beta1) * c) := by field_simp [h1b_pos.ne', hc_pos.ne']
    have htri : ‖gradF (traj.virtualIterate ω t)‖ ≤
        ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ + ‖gradF (traj.w ω t)‖ := by
      calc
        ‖gradF (traj.virtualIterate ω t)‖
            = ‖(gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)) + gradF (traj.w ω t)‖ := by
              rw [sub_add_cancel]
        _ ≤ ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ + ‖gradF (traj.w ω t)‖ :=
              norm_add_le _ _
    calc
      ‖gradF (traj.virtualIterate ω t)‖
          ≤ ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ + ‖gradF (traj.w ω t)‖ := htri
      _ ≤ L * ‖traj.virtualIterate ω t - traj.w ω t‖ + G :=
            add_le_add (hLipGrad _ _) (hG.2 ω ht).1
      _ ≤ L * (B * G / ((1 - traj.beta1) * c)) + G := by gcongr
      _ = Mgrad := by dsimp only [Mgrad]; ring
  -- Group A: telescoping objective
  have hsum_F :
      ∑ t ∈ Finset.Icc 1 T, (F (traj.virtualIterate ω t) - F (traj.virtualIterate ω (t + 1))) ≤
        F (traj.w ω 1) - fInf := by
    have htele : ∀ K : ℕ, 1 ≤ K →
        ∑ t ∈ Finset.Icc 1 K, (F (traj.virtualIterate ω t) - F (traj.virtualIterate ω (t + 1))) =
          F (traj.virtualIterate ω 1) - F (traj.virtualIterate ω (K + 1)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        ring
    rw [htele T hT]
    have hz1 : traj.virtualIterate ω 1 = traj.w ω 1 := by simp [virtualIterate]
    rw [hz1]
    linarith [hLip.lower_bound (traj.virtualIterate ω (T + 1))]
  -- Group B: denominator shift
  have hsum_denom :
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
        (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) ≤
        (2 * G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by
    have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    have hprod_le : ∀ {t : ℕ}, 1 ≤ t → ∀ i : Fin d,
        |(gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i| ≤ G ^ 2 := by
      intro t ht i
      rw [abs_mul]
      have h1 := (abs_ofLp_le_norm (gradF (traj.w ω t)) i).trans (hG.2 ω ht).1
      have h2 := (abs_ofLp_le_norm (traj.g ω t) i).trans (hG.2 ω ht).2
      nlinarith [abs_nonneg ((gradF (traj.w ω t)).ofLp i), abs_nonneg ((traj.g ω t).ofLp i)]
    have ht1_bound :
        (∑ i : Fin d, (gradF (traj.w ω 1)).ofLp i * (traj.g ω 1).ofLp i *
          (traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
            traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i))) ≤
          (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by
      have hcoord : ∀ i : Fin d,
          (gradF (traj.w ω 1)).ofLp i * (traj.g ω 1).ofLp i *
            (traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
              traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i)) ≤
            G ^ 2 * (1 / ((1 - traj.beta1) * c)) := by
        intro i
        have hv0 := hc_pos.trans_le (traj.c_le_sqrt_secondMomentHat hc ω 0 i)
        have hv01 : Real.sqrt ((traj.vHat ω 0).ofLp i) ≤ Real.sqrt ((traj.vHat ω 1).ofLp i) :=
          Real.sqrt_le_sqrt (traj.secondMomentHat_mono ω (Nat.zero_le 1) i)
        have hdiff_nonneg : 0 ≤ traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
            traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i) :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left (traj.effStep_pos le_rfl).le hv0 hv01)
        have hdiff_le : traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
            traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i) ≤
            1 / ((1 - traj.beta1) * c) := by
          have hnonneg2 : 0 ≤ traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i) :=
            div_nonneg (traj.effStep_pos le_rfl).le (Real.sqrt_nonneg _)
          have heff1 : traj.effStep 1 ≤ 1 / (1 - traj.beta1) := by
            simpa using traj.effStep_le_inv_sqrt_div le_rfl
          have hdiv0 : traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) ≤
              1 / ((1 - traj.beta1) * c) := by
            calc
              traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i)
                  ≤ (1 / (1 - traj.beta1)) / c :=
                    div_le_div₀ (by positivity) heff1 hc_pos
                      (traj.c_le_sqrt_secondMomentHat hc ω 0 i)
              _ = 1 / ((1 - traj.beta1) * c) := by rw [div_div]
          linarith
        calc
          (gradF (traj.w ω 1)).ofLp i * (traj.g ω 1).ofLp i *
              (traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
                traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i))
              ≤ |(gradF (traj.w ω 1)).ofLp i * (traj.g ω 1).ofLp i| *
                  (traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
                    traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hdiff_nonneg
          _ ≤ G ^ 2 * (1 / ((1 - traj.beta1) * c)) :=
                mul_le_mul (hprod_le le_rfl i) hdiff_le hdiff_nonneg (sq_nonneg G)
      calc
        (∑ i : Fin d, (gradF (traj.w ω 1)).ofLp i * (traj.g ω 1).ofLp i *
            (traj.effStep 1 / Real.sqrt ((traj.vHat ω 0).ofLp i) -
              traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i)))
            ≤ ∑ _i : Fin d, G ^ 2 * (1 / ((1 - traj.beta1) * c)) :=
              Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [h1b_pos.ne', hc_pos.ne']
    have ht2_bound :
        (∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
          (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
            (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
              traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) ≤
          (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by
      calc
        (∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
            (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
              (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)))
            ≤ ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
                G ^ 2 * |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                  traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
              refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
              have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
              have hv_pos := hc_pos.trans_le (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)
              have hv_mono : Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ≤
                  Real.sqrt ((traj.vHat ω t).ofLp i) :=
                Real.sqrt_le_sqrt (traj.secondMomentHat_mono ω (by omega) i)
              have hdiff_nonneg : 0 ≤ traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                  traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) :=
                sub_nonneg.mpr (div_le_div_of_nonneg_left (traj.effStep_pos (by omega)).le
                  hv_pos hv_mono)
              have hdiff_le_abs : traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                  traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤
                  |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                    traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
                have heff_le : traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ≤
                    traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) :=
                  div_le_div_of_nonneg_right (traj.effStep_anti (by omega) (by omega)) hv_pos.le
                have hsub_nonneg : 0 ≤
                    traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                      traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) := by linarith
                rw [abs_sub_comm, abs_of_nonneg hsub_nonneg]
                linarith
              calc
                (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
                    (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                      traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))
                    ≤ |(gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i| *
                        (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
                          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) hdiff_nonneg
                _ ≤ G ^ 2 * |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                      traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| :=
                      mul_le_mul (hprod_le (by omega) i) hdiff_le_abs hdiff_nonneg (sq_nonneg G)
        _ = G ^ 2 * ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
              |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
              simp_rw [← Finset.mul_sum]
        _ ≤ G ^ 2 * ((d : ℝ) / ((1 - traj.beta1) * c)) := by
              gcongr
              exact traj.termB_bound hc ω hT
        _ = (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by
              field_simp [h1b_pos.ne', hc_pos.ne']
    simp only [Nat.sub_self]
    have hdouble :
        (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) +
          (G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) =
        (2 * G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c) := by ring
    linarith
  -- Group C: gradient drift
  have hsum_drift :
      (∑ t ∈ Finset.Icc 1 T,
        -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫) ≤
        (L * B / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) := by
    have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    have hz1 : traj.virtualIterate ω 1 = traj.w ω 1 := by simp [virtualIterate]
    rw [hz1, sub_self, inner_zero_left, neg_zero, zero_add]
    have hterm_drift : ∀ t ∈ Finset.Icc 2 T,
        -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫ ≤
          (L * B * G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / ((t - 1 : ℕ) : ℝ)) := by
      intro t ht
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht1_pos : (0 : ℝ) < (t - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcs :
          -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫ ≤
          ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ * ‖traj.precondGradStep ω t‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have h1 : ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ ≤
          L * (B * (traj.effStep (t - 1) * G / c)) :=
        (hLipGrad _ _).trans (mul_le_mul_of_nonneg_left (hz_sub_w_t2 ht2) hL_pos.le)
      have h2 : ‖traj.precondGradStep ω t‖ ≤ traj.effStep (t - 1) * G / c := by
        calc
          ‖traj.precondGradStep ω t‖ ≤ traj.effStep t * G / c :=
            traj.norm_precondGradStep_le hG hc ω (by omega)
          _ ≤ traj.effStep (t - 1) * G / c := by
            gcongr
            exact traj.effStep_anti (by omega) (by omega)
      have heff_sq : (traj.effStep (t - 1)) ^ 2 ≤
          (1 / (1 - traj.beta1) ^ 2) * (1 / ((t - 1 : ℕ) : ℝ)) := by
        have heff1 := traj.effStep_le_inv_sqrt_div (show 1 ≤ t - 1 by omega)
        have hsq : (traj.effStep (t - 1)) ^ 2 ≤
            ((1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) / (1 - traj.beta1)) ^ 2 := by
          nlinarith [traj.effStep_pos (show 1 ≤ t - 1 by omega)]
        have hsqrt_sq : (1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) ^ 2 = 1 / ((t - 1 : ℕ) : ℝ) := by
          rw [div_pow, one_pow, Real.sq_sqrt ht1_pos.le]
        calc
          (traj.effStep (t - 1)) ^ 2
              ≤ ((1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) / (1 - traj.beta1)) ^ 2 := hsq
          _ = (1 / (1 - traj.beta1) ^ 2) * (1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) ^ 2 := by
                field_simp [h1b_pos.ne']
          _ = (1 / (1 - traj.beta1) ^ 2) * (1 / ((t - 1 : ℕ) : ℝ)) := by rw [hsqrt_sq]
      have h1_nonneg : 0 ≤ L * (B * (traj.effStep (t - 1) * G / c)) :=
        mul_nonneg hL_pos.le (mul_nonneg hB_nonneg
          (div_nonneg (mul_nonneg (traj.effStep_pos (by omega)).le hG_pos.le) hc_pos.le))
      calc
        -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫
            ≤ ‖gradF (traj.virtualIterate ω t) - gradF (traj.w ω t)‖ *
                ‖traj.precondGradStep ω t‖ := hcs
        _ ≤ (L * (B * (traj.effStep (t - 1) * G / c))) * (traj.effStep (t - 1) * G / c) :=
              mul_le_mul h1 h2 (norm_nonneg _) h1_nonneg
        _ = (L * B * G ^ 2 / c ^ 2) * (traj.effStep (t - 1)) ^ 2 := by ring
        _ ≤ (L * B * G ^ 2 / c ^ 2) *
              ((1 / (1 - traj.beta1) ^ 2) * (1 / ((t - 1 : ℕ) : ℝ))) := by gcongr
        _ = (L * B * G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / ((t - 1 : ℕ) : ℝ)) := by
              field_simp [h1b_pos.ne', hc_pos.ne', ht1_pos.ne']
    calc
      (∑ t ∈ Finset.Icc 2 T,
          -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫)
          ≤ ∑ t ∈ Finset.Icc 2 T,
              (L * B * G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / ((t - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_drift
      _ = (L * B * G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) *
            ∑ t ∈ Finset.Icc 2 T, (1 / ((t - 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (L * B * G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by
            gcongr
            exact sum_Icc_two_sub_one_inv_le hT
      _ = (L * B / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) := by
            field_simp [h1b_pos.ne', hc_pos.ne']
  -- Group D: error inner products
  have herrSched_sum :
      (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖) ≤ B * G / ((1 - traj.beta1) * c) := by
    have htele : ∀ K : ℕ, 1 ≤ K →
        ∑ t ∈ Finset.Icc 1 K, (traj.schedRatio t - traj.schedRatio (t + 1)) =
          traj.schedRatio 1 - traj.schedRatio (K + 1) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        ring
    calc
      (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              (traj.schedRatio t - traj.schedRatio (t + 1)) * (G / ((1 - traj.beta1) * c)) :=
            Finset.sum_le_sum fun t ht ↦
              traj.norm_schedDriftStep_le hG hc ω (Finset.mem_Icc.mp ht).1
      _ = (∑ t ∈ Finset.Icc 1 T, (traj.schedRatio t - traj.schedRatio (t + 1))) *
            (G / ((1 - traj.beta1) * c)) := by
            rw [← Finset.sum_mul]
      _ = (traj.schedRatio 1 - traj.schedRatio (T + 1)) * (G / ((1 - traj.beta1) * c)) := by
            rw [htele T hT]
      _ ≤ B * (G / ((1 - traj.beta1) * c)) := by
            gcongr
            linarith [traj.schedRatio_le 1, traj.schedRatio_nonneg (T + 1)]
      _ = B * G / ((1 - traj.beta1) * c) := by ring
  have herrM_sum :
      (∑ t ∈ Finset.Icc 1 T, ‖traj.momentDriftStep ω t‖) ≤
        (B * G / (1 - traj.beta1)) * ((d : ℝ) / c) := by
    have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    have h0 : ‖traj.momentDriftStep ω 1‖ = 0 := by simp [momentDriftStep]
    rw [h0, zero_add]
    calc
      (∑ t ∈ Finset.Icc 2 T, ‖traj.momentDriftStep ω t‖)
          ≤ ∑ t ∈ Finset.Icc 2 T, B * G *
              ∑ i : Fin d, |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| :=
            Finset.sum_le_sum fun t ht ↦
              traj.norm_momentDriftStep_le (c := c) hG ω (Finset.mem_Icc.mp ht).1
      _ = B * G * ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
            rw [← Finset.mul_sum]
      _ ≤ B * G * ((d : ℝ) / ((1 - traj.beta1) * c)) := by
            gcongr
            exact traj.termB_bound hc ω hT
      _ = (B * G / (1 - traj.beta1)) * ((d : ℝ) / c) := by
            field_simp [h1b_pos.ne', hc_pos.ne']
  have hsum_err :
      (∑ t ∈ Finset.Icc 1 T,
        ⟪gradF (traj.virtualIterate ω t), traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫) ≤
        (Mgrad * B * G / (1 - traj.beta1)) * ((d : ℝ) / c) +
          Mgrad * B * G / ((1 - traj.beta1) * c) := by
    calc
      (∑ t ∈ Finset.Icc 1 T,
          ⟪gradF (traj.virtualIterate ω t), traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              Mgrad * (‖traj.momentDriftStep ω t‖ + ‖traj.schedDriftStep ω t‖) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hcs :
                ⟪gradF (traj.virtualIterate ω t),
                  traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫ ≤
                ‖gradF (traj.virtualIterate ω t)‖ *
                  ‖traj.momentDriftStep ω t + traj.schedDriftStep ω t‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
            calc
              ⟪gradF (traj.virtualIterate ω t),
                  traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫
                  ≤ ‖gradF (traj.virtualIterate ω t)‖ *
                      ‖traj.momentDriftStep ω t + traj.schedDriftStep ω t‖ := hcs
              _ ≤ Mgrad * (‖traj.momentDriftStep ω t‖ + ‖traj.schedDriftStep ω t‖) :=
                  mul_le_mul (hgrad_z (Finset.mem_Icc.mp ht).1) (norm_add_le _ _)
                    (norm_nonneg _) hMgrad_nonneg
      _ = Mgrad * ((∑ t ∈ Finset.Icc 1 T, ‖traj.momentDriftStep ω t‖) +
            (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Mgrad * ((B * G / (1 - traj.beta1)) * ((d : ℝ) / c) +
            B * G / ((1 - traj.beta1) * c)) := by gcongr
      _ = (Mgrad * B * G / (1 - traj.beta1)) * ((d : ℝ) / c) +
            Mgrad * B * G / ((1 - traj.beta1) * c) := by ring
  -- Group E: quadratic smoothness term
  have hsum_quad :
      (∑ t ∈ Finset.Icc 1 T,
        (L / 2) *
          ‖-(traj.precondGradStep ω t) + traj.momentDriftStep ω t + traj.schedDriftStep ω t‖ ^ 2) ≤
        ((3 / 2 : ℝ) * L / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
          ((3 / 2 : ℝ) * L * B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) +
          (3 / 2 : ℝ) * L * (B * G / ((1 - traj.beta1) * c)) ^ 2 := by
    have hu_sum_sq :
        (∑ t ∈ Finset.Icc 1 T, ‖-(traj.precondGradStep ω t)‖ ^ 2) ≤
          (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by
      have heq : (∑ t ∈ Finset.Icc 1 T, ‖-(traj.precondGradStep ω t)‖ ^ 2) =
          ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [norm_neg, ← sum_sq_ofLp_eq_norm_sq]
        rfl
      rw [heq]
      exact traj.termA_bound hG hc ω hT
    have herrM_sum_sq :
        (∑ t ∈ Finset.Icc 1 T, ‖traj.momentDriftStep ω t‖ ^ 2) ≤
          (B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) := by
      have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp)]
      have h0 : ‖traj.momentDriftStep ω 1‖ ^ 2 = 0 := by simp [momentDriftStep]
      rw [h0, zero_add]
      have htermC := traj.termC_bound hc ω (show 1 ≤ T + 1 by omega)
      simp only [Nat.add_sub_cancel] at htermC
      calc
        (∑ t ∈ Finset.Icc 2 T, ‖traj.momentDriftStep ω t‖ ^ 2)
            ≤ ∑ t ∈ Finset.Icc 2 T, B ^ 2 * G ^ 2 * ∑ i : Fin d,
                (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                  traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 :=
              Finset.sum_le_sum fun t ht ↦
                traj.norm_momentDriftStep_sq_le (c := c) hG ω (Finset.mem_Icc.mp ht).1
        _ = B ^ 2 * G ^ 2 * ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
              (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
                traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 := by
              rw [← Finset.mul_sum]
        _ ≤ B ^ 2 * G ^ 2 * ((d : ℝ) / ((1 - traj.beta1) ^ 2 * c ^ 2)) := by gcongr
        _ = (B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) := by
              field_simp [h1b_pos.ne', hc_pos.ne']
    have herrSched_sum_sq :
        (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖ ^ 2) ≤
          (B * G / ((1 - traj.beta1) * c)) ^ 2 := by
      calc
        (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖ ^ 2)
            ≤ (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖) ^ 2 :=
              sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ norm_nonneg _
        _ ≤ (B * G / ((1 - traj.beta1) * c)) ^ 2 := by
              nlinarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.Icc 1 T) ↦
                norm_nonneg (traj.schedDriftStep ω t)]
    calc
      (∑ t ∈ Finset.Icc 1 T,
          (L / 2) *
            ‖-(traj.precondGradStep ω t) + traj.momentDriftStep ω t +
              traj.schedDriftStep ω t‖ ^ 2)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              ((3 / 2 : ℝ) * L) *
                (‖-(traj.precondGradStep ω t)‖ ^ 2 + ‖traj.momentDriftStep ω t‖ ^ 2 +
                  ‖traj.schedDriftStep ω t‖ ^ 2) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have h3 := norm_add3_sq_le (-(traj.precondGradStep ω t))
              (traj.momentDriftStep ω t) (traj.schedDriftStep ω t)
            nlinarith
      _ = ((3 / 2 : ℝ) * L) * ((∑ t ∈ Finset.Icc 1 T, ‖-(traj.precondGradStep ω t)‖ ^ 2) +
            (∑ t ∈ Finset.Icc 1 T, ‖traj.momentDriftStep ω t‖ ^ 2) +
            (∑ t ∈ Finset.Icc 1 T, ‖traj.schedDriftStep ω t‖ ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ((3 / 2 : ℝ) * L) *
            ((G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 + Real.log (T : ℝ)) +
              (B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) +
              (B * G / ((1 - traj.beta1) * c)) ^ 2) := by gcongr
      _ = ((3 / 2 : ℝ) * L / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
            ((3 / 2 : ℝ) * L * B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) +
            (3 / 2 : ℝ) * L * (B * G / ((1 - traj.beta1) * c)) ^ 2 := by
            field_simp [h1b_pos.ne', hc_pos.ne']
  -- Per-step decomposition and sum
  have hstep_ineq : ∀ t ∈ Finset.Icc 1 T,
      traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ≤
      (F (traj.virtualIterate ω t) - F (traj.virtualIterate ω (t + 1))) +
        (∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
          (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
            traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) +
        (-⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫) +
        ⟪gradF (traj.virtualIterate ω t), traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫ +
        (L / 2) *
          ‖-(traj.precondGradStep ω t) + traj.momentDriftStep ω t +
            traj.schedDriftStep ω t‖ ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hdesc := hLip.descent_lemma (traj.virtualIterate ω t) (traj.virtualIterate ω (t + 1))
    rw [traj.virtualIterate_succ_sub ω ht1] at hdesc
    have hinner_split :
        ⟪gradF (traj.virtualIterate ω t),
          -(traj.precondGradStep ω t) + traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫ =
          -⟪gradF (traj.w ω t), traj.precondGradStep ω t⟫ -
            ⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫ +
            ⟪gradF (traj.virtualIterate ω t),
              traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫ := by
      have h1 : -(traj.precondGradStep ω t) + traj.momentDriftStep ω t + traj.schedDriftStep ω t =
          -(traj.precondGradStep ω t) + (traj.momentDriftStep ω t + traj.schedDriftStep ω t) :=
        add_assoc _ _ _
      rw [h1, inner_add_right, inner_neg_right]
      have h2 : ⟪gradF (traj.virtualIterate ω t), traj.precondGradStep ω t⟫ =
          ⟪gradF (traj.w ω t), traj.precondGradStep ω t⟫ +
            ⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    have hwu :
        ⟪gradF (traj.w ω t), traj.precondGradStep ω t⟫ =
          traj.effStep t * ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
            Real.sqrt ((traj.vHat ω t).ofLp i) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [precondGradStep, RCLike.inner_apply, conj_trivial]
      ring
    have hdenom_split :
        traj.effStep t *
          ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
            Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) =
        ⟪gradF (traj.w ω t), traj.precondGradStep ω t⟫ +
          ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
            (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
              traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) := by
      have hsum_eq :
          (∑ i : Fin d, traj.effStep t *
            ((gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
              Real.sqrt ((traj.vHat ω (t - 1)).ofLp i))) =
          (∑ i : Fin d, traj.effStep t *
            ((gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
              Real.sqrt ((traj.vHat ω t).ofLp i))) +
          (∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
            (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
              traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [Finset.mul_sum, hsum_eq, ← Finset.mul_sum, ← hwu]
    linarith
  have hsum_all :
      (∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ≤
      (∑ t ∈ Finset.Icc 1 T, (F (traj.virtualIterate ω t) - F (traj.virtualIterate ω (t + 1)))) +
        (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i *
            (traj.effStep t / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
              traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) +
        (∑ t ∈ Finset.Icc 1 T,
          -⟪gradF (traj.virtualIterate ω t) - gradF (traj.w ω t), traj.precondGradStep ω t⟫) +
        (∑ t ∈ Finset.Icc 1 T,
          ⟪gradF (traj.virtualIterate ω t), traj.momentDriftStep ω t + traj.schedDriftStep ω t⟫) +
        (∑ t ∈ Finset.Icc 1 T,
          (L / 2) *
            ‖-(traj.precondGradStep ω t) + traj.momentDriftStep ω t +
              traj.schedDriftStep ω t‖ ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep_ineq
  have hcomb :
      (∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ≤
      (F (traj.w ω 1) - fInf) +
        ((2 * G ^ 2 / (1 - traj.beta1)) * ((d : ℝ) / c)) +
        ((L * B / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ)))) +
        ((Mgrad * B * G / (1 - traj.beta1)) * ((d : ℝ) / c) +
          Mgrad * B * G / ((1 - traj.beta1) * c)) +
        (((3 / 2 : ℝ) * L / (1 - traj.beta1) ^ 2) * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
          ((3 / 2 : ℝ) * L * B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2) * ((d : ℝ) / c ^ 2) +
          (3 / 2 : ℝ) * L * (B * G / ((1 - traj.beta1) * c)) ^ 2) := by
    linarith [hsum_all, hsum_F, hsum_denom, hsum_drift, hsum_err, hsum_quad]
  refine hcomb.trans_eq ?_
  ring

/-- **Expected Descent Inequality (Chen et al., ICLR 2019, Theorem 3.1 / Eq. (37))**:
under Assumptions 1–4 and `L`-Lipschitz gradient continuity `‖∇F(x) - ∇F(y)‖ ≤ L * ‖x - y‖`,
there exist explicit `T`-independent constants `C₁, C₂, C₃, C₄ ≥ 0` such that for all `1 ≤ T`,
the expected weighted gradient sum is bounded by `C₁ * TermA + C₂ * TermB + C₃ * TermC + C₄`. -/
theorem expected_descent_bound [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fInf c G : ℝ}
    (hLip : HasLipschitzGrad F gradF L fInf)
    (hLipGrad : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hNoise : IsUnbiasedIndependentNoise μ gradF traj.w traj.g traj.vHat)
    (hc : HasCoordLowerBound traj.vHat c G)
    (hint_F1 : Integrable (fun ω ↦ F (traj.w ω 1) - fInf) μ) :
    ∃ C₁ C₂ C₃ C₄ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ T : ℕ, 1 ≤ T →
        (∫ ω, ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
          ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
            Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ∂μ) ≤
        C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
          C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) + C₄ := by
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hc_pos : 0 < c := hc.1
  have hG_pos : 0 < G := hG.1
  have hL_pos : 0 < L := hLip.L_pos
  let B : ℝ := traj.beta1 / (1 - traj.beta1)
  have hB_nonneg : 0 ≤ B := div_nonneg traj.beta1_nonneg h1b_pos.le
  let Mgrad : ℝ := G + L * B * G / ((1 - traj.beta1) * c)
  have hMgrad_nonneg : 0 ≤ Mgrad := by dsimp only [Mgrad]; positivity
  let C₁ : ℝ := (L * B + (3 / 2 : ℝ) * L) / (1 - traj.beta1) ^ 2
  let C₂ : ℝ := (2 * G ^ 2 + Mgrad * B * G) / (1 - traj.beta1)
  let C₃ : ℝ := (3 / 2 : ℝ) * L * B ^ 2 * G ^ 2 / (1 - traj.beta1) ^ 2
  let C₄₀ : ℝ := Mgrad * B * G / ((1 - traj.beta1) * c) +
    (3 / 2 : ℝ) * L * (B * G / ((1 - traj.beta1) * c)) ^ 2
  let C₄ : ℝ := (∫ ω, F (traj.w ω 1) - fInf ∂μ) + C₄₀
  have hF1_nonneg : 0 ≤ ∫ ω, F (traj.w ω 1) - fInf ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hLip.lower_bound (traj.w ω 1))
  have hC₄_nonneg : 0 ≤ C₄ := add_nonneg hF1_nonneg (by positivity)
  refine ⟨C₁, C₂, C₃, C₄, by positivity, by positivity, by positivity, hC₄_nonneg, ?_⟩
  intro T hT
  have hcont_gradF : Continuous gradF := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / L, div_pos hε hL_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc
      ‖gradF y - gradF x‖ ≤ L * ‖y - x‖ := hLipGrad y x
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hterm_int : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin d,
      Integrable (fun ω ↦ traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i ^ 2 / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i))) μ ∧
      Integrable (fun ω ↦ traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i))) μ ∧
      ∫ ω, traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i ^ 2 / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ∂μ =
      ∫ ω, traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ∂μ := by
    intro t ht1 i
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      traj.effStep t * (gradF p.1).ofLp i / max (Real.sqrt (p.2.ofLp i)) c
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ v.ofLp i
    have hφ_cont : Continuous φ := by
      have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (gradF p.1).ofLp i :=
        (continuous_apply i).comp
          ((PiLp.continuous_ofLp 2 _).comp (hcont_gradF.comp continuous_fst))
      have hp2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          max (Real.sqrt (p.2.ofLp i)) c :=
        (Real.continuous_sqrt.comp ((continuous_apply i).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).max continuous_const
      exact (continuous_const.mul hp1).div hp2 fun p ↦
        (hc_pos.trans_le (le_max_right _ _)).ne'
    have hψ_cont : Continuous ψ := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    let X : Ω → ℝ := fun ω ↦
      traj.effStep t * (gradF (traj.w ω t)).ofLp i / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)
    let Y : Ω → ℝ := fun ω ↦ (traj.g ω t - gradF (traj.w ω t)).ofLp i
    have hX_eq : X = φ ∘ fun ω ↦ (traj.w ω t, traj.vHat ω (t - 1)) := by
      ext ω
      dsimp only [X, φ, Function.comp_apply]
      rw [max_eq_left (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)]
    have hY_eq : Y = ψ ∘ fun ω ↦ traj.g ω t - gradF (traj.w ω t) := rfl
    have hX_meas : AEStronglyMeasurable X μ := by
      rw [hX_eq]
      exact (hφ_cont.comp_stronglyMeasurable (hNoise.2.2 t ht1).1).aestronglyMeasurable
    have hY_meas : AEStronglyMeasurable Y μ := by
      rw [hY_eq]
      exact (hψ_cont.comp_stronglyMeasurable (hNoise.2.2 t ht1).2).aestronglyMeasurable
    have hX_bound : ∀ ω : Ω, ‖X ω‖ ≤ traj.effStep t * G / c := by
      intro ω
      dsimp only [X]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (traj.effStep_pos ht1).le,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hg_le : |(gradF (traj.w ω t)).ofLp i| ≤ G :=
        (abs_ofLp_le_norm (gradF (traj.w ω t)) i).trans (hG.2 ω ht1).1
      have hv_ge := traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i
      calc
        traj.effStep t * |(gradF (traj.w ω t)).ofLp i| /
            Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)
            ≤ (traj.effStep t * G) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
              gcongr
              exact (traj.effStep_pos ht1).le
        _ ≤ (traj.effStep t * G) / c :=
            div_le_div_of_nonneg_left (mul_nonneg (traj.effStep_pos ht1).le hG_pos.le) hc_pos hv_ge
    have hY_bound : ∀ ω : Ω, ‖Y ω‖ ≤ 2 * G := by
      intro ω
      dsimp only [Y]
      rw [Real.norm_eq_abs]
      calc
        |(traj.g ω t - gradF (traj.w ω t)).ofLp i|
            ≤ ‖traj.g ω t - gradF (traj.w ω t)‖ := abs_ofLp_le_norm _ i
        _ ≤ ‖traj.g ω t‖ + ‖gradF (traj.w ω t)‖ := norm_sub_le _ _
        _ ≤ G + G := add_le_add (hG.2 ω ht1).2 (hG.2 ω ht1).1
        _ = 2 * G := by ring
    have hX_int : Integrable X μ := Integrable.of_bound hX_meas (traj.effStep t * G / c)
      (Filter.Eventually.of_forall hX_bound)
    have hY_int : Integrable Y μ := Integrable.of_bound hY_meas (2 * G)
      (Filter.Eventually.of_forall hY_bound)
    have hindep_XY : IndepFun X Y μ := by
      rw [hX_eq, hY_eq]
      exact (hNoise.2.1 t ht1).comp hφ_cont.measurable hψ_cont.measurable
    have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ :=
      hindep_XY.integrable_mul hX_int hY_int
    have hXY_zero : ∫ ω, X ω * Y ω ∂μ = 0 := by
      have hmul_eq : (fun ω ↦ X ω * Y ω) = X * Y := rfl
      rw [hmul_eq, hindep_XY.integral_mul_eq_mul_integral hX_meas hY_meas,
        hNoise.1 t i ht1, mul_zero]
    have hXX_int : Integrable (fun ω ↦ (gradF (traj.w ω t)).ofLp i * X ω) μ := by
      refine hX_int.bdd_mul (c := G) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hcont_gradF)
          |>.comp_stronglyMeasurable ((hNoise.2.2 t ht1).1.fst)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact (abs_ofLp_le_norm (gradF (traj.w ω t)) i).trans (hG.2 ω ht1).1
    have h1_eq : (fun ω ↦ traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i ^ 2 / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i))) =
        fun ω ↦ (gradF (traj.w ω t)).ofLp i * X ω := by
      ext ω; dsimp only [X]; ring
    have h2_eq : (fun ω ↦ traj.effStep t *
        ((gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i))) =
        fun ω ↦ (gradF (traj.w ω t)).ofLp i * X ω + X ω * Y ω := by
      ext ω
      simp only [X, Y, PiLp.sub_apply]
      ring
    rw [h1_eq, h2_eq]
    refine ⟨hXX_int, hXX_int.add hXY_int, ?_⟩
    rw [integral_add hXX_int hXY_int, hXY_zero, add_zero]
  have hint_mid : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
      ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
        Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) μ := by
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum' _ fun t ht ↦ integrable_finset_sum' _ fun i _ ↦
      (hterm_int t (Finset.mem_Icc.mp ht).1 i).2.1
  have heq_int :
      (∫ ω, ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ∂μ) =
      (∫ ω, ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ∂μ) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum' _ fun t ht ↦ integrable_finset_sum' _ fun i _ ↦
          (hterm_int t (Finset.mem_Icc.mp ht).1 i).1,
        integral_finset_sum' _ fun t ht ↦ integrable_finset_sum' _ fun i _ ↦
          (hterm_int t (Finset.mem_Icc.mp ht).1 i).2.1]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_finset_sum' _ fun i _ ↦ (hterm_int t (Finset.mem_Icc.mp ht).1 i).1,
        integral_finset_sum' _ fun i _ ↦ (hterm_int t (Finset.mem_Icc.mp ht).1 i).2.1]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm_int t (Finset.mem_Icc.mp ht).1 i).2.2
  have hint_rhs : Integrable (fun ω ↦
      C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
        C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) +
        ((F (traj.w ω 1) - fInf) + C₄₀)) μ :=
    (integrable_const _).add (hint_F1.add (integrable_const _))
  rw [heq_int]
  calc
    (∫ ω, ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i * (traj.g ω t).ofLp i /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ∂μ)
        ≤ ∫ ω, (C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
            C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) +
            ((F (traj.w ω 1) - fInf) + C₄₀)) ∂μ :=
          integral_mono hint_mid hint_rhs fun ω ↦
            traj.pointwise_virtual_descent_bound hLip hLipGrad hG hc ω hT
    _ = C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
          C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) + C₄ := by
          let K₀ : ℝ := C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
            C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2)
          have h1 :
              (∫ ω, K₀ + ((F (traj.w ω 1) - fInf) + C₄₀) ∂μ) =
                (∫ _ω : Ω, K₀ ∂μ) + ∫ ω, ((F (traj.w ω 1) - fInf) + C₄₀) ∂μ :=
            integral_add (integrable_const K₀) (hint_F1.add (integrable_const C₄₀))
          have h2 :
              (∫ ω, ((F (traj.w ω 1) - fInf) + C₄₀) ∂μ) =
                (∫ ω, F (traj.w ω 1) - fInf ∂μ) + ∫ _ω : Ω, C₄₀ ∂μ :=
            integral_add hint_F1 (integrable_const C₄₀)
          change (∫ ω, K₀ + ((F (traj.w ω 1) - fInf) + C₄₀) ∂μ) = K₀ + C₄
          rw [h1, h2, integral_const, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          dsimp only [C₄]

/-- **Proposition 1 (Non-Convex Stochastic Adam Convergence Rate, Eq. (26) & Eq. (44))**:
under Assumptions 1–4 and `L`-Lipschitz gradient continuity, there exist `T`-independent
constants `G₁, G₂ ≥ 0` such that for every horizon `T ≥ 1`,
`min_{1 ≤ t ≤ T} 𝔼[‖∇F(w^{(t)})‖²] ≤ (1 / √T) * (G₁ + G₂ * log T)`. -/
theorem proposition1_convergence [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fInf c G : ℝ}
    (hLip : HasLipschitzGrad F gradF L fInf)
    (hLipGrad : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hNoise : IsUnbiasedIndependentNoise μ gradF traj.w traj.g traj.vHat)
    (hc : HasCoordLowerBound traj.vHat c G)
    (hint_F1 : Integrable (fun ω ↦ F (traj.w ω 1) - fInf) μ) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
      ∀ (T : ℕ) (hT : 1 ≤ T),
        Finset.inf' (Finset.Icc 1 T) ⟨1, Finset.left_mem_Icc.mpr hT⟩
          (fun t ↦ ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) ≤
        (1 / Real.sqrt (T : ℝ)) * (G₁ + G₂ * Real.log (T : ℝ)) := by
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hdesc⟩ :=
    traj.expected_descent_bound μ hLip hLipGrad hG hNoise hc hint_F1
  have hc_pos : 0 < c := hc.1
  have hG_pos : 0 < G := hG.1
  have hL_pos : 0 < L := hLip.L_pos
  have hcont_gradF : Continuous gradF := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / L, div_pos hε hL_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc
      ‖gradF y - gradF x‖ ≤ L * ‖y - x‖ := hLipGrad y x
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hint_norm : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ ‖gradF (traj.w ω t)‖ ^ 2) μ := by
    intro t ht1
    refine Integrable.of_bound ?_ (G ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hmeas_w : StronglyMeasurable (fun ω ↦ traj.w ω t) := (hNoise.2.2 t ht1).1.fst
      exact ((continuous_norm.pow 2).comp hcont_gradF |>.comp_stronglyMeasurable
        hmeas_w).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (gradF (traj.w ω t)), (hG.2 ω ht1).1]
  have hint_rhs_term : ∀ t : ℕ, 1 ≤ t →
      Integrable (fun ω ↦ traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) μ := by
    intro t ht1
    refine (integrable_finset_sum' _ fun i _ ↦ ?_).const_mul _
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (gradF p.1).ofLp i ^ 2 / max (Real.sqrt (p.2.ofLp i)) c
    have hφ_cont : Continuous φ := by
      have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (gradF p.1).ofLp i ^ 2 :=
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
          (hcont_gradF.comp continuous_fst))).pow 2
      have hp2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          max (Real.sqrt (p.2.ofLp i)) c :=
        (Real.continuous_sqrt.comp ((continuous_apply i).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).max continuous_const
      exact hp1.div hp2 fun p ↦ (hc_pos.trans_le (le_max_right _ _)).ne'
    have heq : (fun ω ↦ (gradF (traj.w ω t)).ofLp i ^ 2 /
        Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) =
        φ ∘ fun ω ↦ (traj.w ω t, traj.vHat ω (t - 1)) := by
      ext ω
      dsimp only [φ, Function.comp_apply]
      rw [max_eq_left (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)]
    rw [heq]
    refine Integrable.of_bound
      (hφ_cont.comp_stronglyMeasurable (hNoise.2.2 t ht1).1).aestronglyMeasurable
      (G ^ 2 / c) (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [φ, Function.comp_apply]
    rw [max_eq_left (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i),
      Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hg_sq : (gradF (traj.w ω t)).ofLp i ^ 2 ≤ G ^ 2 := by
      have habs : |(gradF (traj.w ω t)).ofLp i| ≤ G :=
        (abs_ofLp_le_norm (gradF (traj.w ω t)) i).trans (hG.2 ω ht1).1
      nlinarith [abs_nonneg ((gradF (traj.w ω t)).ofLp i), sq_abs ((gradF (traj.w ω t)).ofLp i)]
    exact div_le_div₀ (sq_nonneg G) hg_sq hc_pos (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)
  let G₁ : ℝ := G * (C₁ * (G ^ 2 / c ^ 2) + C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) + C₄)
  let G₂ : ℝ := G * (C₁ * (G ^ 2 / c ^ 2))
  refine ⟨G₁, G₂, by positivity, by positivity, ?_⟩
  intro T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hmin_le_avg :
      Finset.inf' (Finset.Icc 1 T) ⟨1, Finset.left_mem_Icc.mpr hT⟩
        (fun t ↦ ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) ≤
      (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    have hle_sum :
        (∑ _t ∈ Finset.Icc 1 T,
          Finset.inf' (Finset.Icc 1 T) ⟨1, Finset.left_mem_Icc.mpr hT⟩
            (fun t ↦ ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ)) ≤
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
    simpa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm] using hle_sum
  have hint_lhs_low : Integrable (fun ω ↦
      (Real.sqrt (T : ℝ) / G) * ((∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2) / (T : ℝ))) μ :=
    ((integrable_finset_sum' _ fun t ht ↦
      hint_norm t (Finset.mem_Icc.mp ht).1).div_const _).const_mul _
  have hint_rhs_up : Integrable (fun ω ↦
      ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
          Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) μ :=
    integrable_finset_sum' _ fun t ht ↦ hint_rhs_term t (Finset.mem_Icc.mp ht).1
  have hint_mono := integral_mono hint_lhs_low hint_rhs_up fun ω ↦
    traj.pointwise_lhs_lower_bound hG hc ω hT
  have hint_lhs_eq :
      (∫ ω, (Real.sqrt (T : ℝ) / G) *
        ((∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2) / (T : ℝ)) ∂μ) =
      (Real.sqrt (T : ℝ) / G) *
        ((∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ)) := by
    rw [integral_const_mul, integral_div,
      integral_finset_sum' _ fun t ht ↦ hint_norm t (Finset.mem_Icc.mp ht).1]
  rw [hint_lhs_eq] at hint_mono
  have hcombined :
      (Real.sqrt (T : ℝ) / G) *
        ((∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ)) ≤
      C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
        C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) + C₄ :=
    hint_mono.trans (hdesc T hT)
  have havg_le :
      (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ) ≤
      (1 / Real.sqrt (T : ℝ)) * (G₁ + G₂ * Real.log (T : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcombined (show 0 ≤ G / Real.sqrt (T : ℝ) by positivity)
    have hcancel :
        (G / Real.sqrt (T : ℝ)) * ((Real.sqrt (T : ℝ) / G) *
          ((∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ))) =
        (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ) := by
      field_simp [hG_pos.ne', hsqrtT_pos.ne']
    rw [hcancel] at hmul
    calc
      (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂μ) / (T : ℝ)
          ≤ (G / Real.sqrt (T : ℝ)) *
              (C₁ * (G ^ 2 / c ^ 2 * (1 + Real.log (T : ℝ))) +
                C₂ * ((d : ℝ) / c) + C₃ * ((d : ℝ) / c ^ 2) + C₄) := hmul
      _ = (1 / Real.sqrt (T : ℝ)) * (G₁ + G₂ * Real.log (T : ℝ)) := by
            dsimp only [G₁, G₂]
            ring
  exact hmin_le_avg.trans havg_le

end AmsgradAdamTrajectory

/-! ### Compiling counterexamples for `README.md#formalization-notes` (`arXiv:2312.03252v1`) -/

/-- **Erratum 1 Counterexample** (`Main.tex:738`, Proposition 1, Eq. (26)):
on a stationary trajectory (`F ≡ 0`, `∇F ≡ 0`) satisfying Assumptions 1–4 (`HasLipschitzGrad`,
`HasBoundedGradients`, `IsUnbiasedIndependentNoise`, `HasCoordLowerBound`), the minimum expected
squared gradient norm is `0`, which is strictly less than `(1 / √T) * (G₁ + G₂ * log T)` for every
`T ≥ 1` whenever `G₁ > 0` and `G₂ ≥ 0`, falsifying the `=` written in Eq. (26). -/
theorem erratum_prop1_equality_counterexample :
    ∃ (traj : AmsgradAdamTrajectory Unit 1)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      HasLipschitzGrad F gradF 1 0 ∧
      HasBoundedGradients gradF traj.w traj.g 1 ∧
      IsUnbiasedIndependentNoise (Measure.dirac ()) gradF traj.w traj.g traj.vHat ∧
      HasCoordLowerBound traj.vHat 1 1 ∧
      ∀ {G₁ G₂ : ℝ}, 0 < G₁ → 0 ≤ G₂ → ∀ {T : ℕ} (hT : 1 ≤ T),
        Finset.inf' (Finset.Icc 1 T) ⟨1, Finset.left_mem_Icc.mpr hT⟩
          (fun t ↦ ∫ ω, ‖gradF (traj.w ω t)‖ ^ 2 ∂(Measure.dirac ())) ≠
        (1 / Real.sqrt (T : ℝ)) * (G₁ + G₂ * Real.log (T : ℝ)) := by
  let traj : AmsgradAdamTrajectory Unit 1 := {
    beta1 := 0
    beta1Sched := fun _ ↦ 0
    beta2 := 0
    w := fun _ _ ↦ 0
    g := fun _ _ ↦ 0
    m := fun _ _ ↦ 0
    v := fun _ _ ↦ 0
    vHat := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    beta1_nonneg := le_rfl
    beta1_lt_one := zero_lt_one
    beta1Sched_nonneg := fun _ ↦ le_rfl
    beta1Sched_le := fun _ ↦ le_rfl
    beta1Sched_anti := fun _ _ ↦ le_rfl
    beta2_nonneg := le_rfl
    beta2_lt_one := zero_lt_one
    m_zero := fun _ ↦ rfl
    v_zero := fun _ ↦ rfl
    m_succ := fun _ _ _ ↦ by simp
    v_succ := fun _ _ _ ↦ by simp
    vHat_succ := fun _ _ _ ↦ by simp
    w_succ := fun _ _ _ ↦ by simp
  }
  refine ⟨traj, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      L_pos := zero_lt_one
      descent_lemma := fun w w' ↦ by simp
      lower_bound := fun _ ↦ le_rfl
    }
  · exact ⟨zero_lt_one, fun _ _ _ ↦ by dsimp only [traj]; simp⟩
  · refine ⟨fun _ _ _ ↦ by dsimp only [traj]; simp, fun _ _ ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩
    · dsimp only [traj]
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases hs : ((0 : EuclideanSpace ℝ (Fin 1)),
          (WithLp.toLp 2 fun _ ↦ (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) ∈ s <;>
        by_cases ht : (0 : EuclideanSpace ℝ (Fin 1)) - 0 ∈ t <;>
        simp [Measure.dirac_apply', hs]
    · dsimp only [traj]
      exact stronglyMeasurable_const
    · dsimp only [traj]
      exact stronglyMeasurable_const
  · exact ⟨zero_lt_one, le_rfl, fun _ _ ↦ by dsimp only [traj]; simp⟩
  · intro G₁ G₂ hG₁ hG₂ T hT
    have hlhs :
        Finset.inf' (Finset.Icc 1 T) ⟨1, Finset.left_mem_Icc.mpr hT⟩
          (fun t ↦ ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂(Measure.dirac ())) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ by simp)
      refine (Finset.inf'_le _ (Finset.left_mem_Icc.mpr hT)).trans ?_
      simp
    have hlog_nonneg : 0 ≤ Real.log (T : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hT)
    have hrhs_pos : 0 < (1 / Real.sqrt (T : ℝ)) * (G₁ + G₂ * Real.log (T : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (T : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      positivity
    dsimp only [traj] at hlhs ⊢
    linarith

/-- **Erratum 2 Counterexample** (`Main.tex:721`, Assumption 4, Eq. (25) & `Main.tex:1363`):
in dimension `d = 2`, the initial stochastic gradient `g₁ = (1, 0)` satisfies the Euclidean norm
lower bound `‖g₁‖₂ ≥ 1/2` stated in Eq. (25), yet with `v̂^{(0)} = (0, 0)` and `β₂ = 0`, the second
coordinate satisfies `√v̂_2^{(1)} = 0 < 1/2`, violating the coordinatewise lower bound
`min_i √v̂_i^{(1)} ≥ c` used in Appendix C (`Main.tex:1363`). -/
theorem erratum_assumption4_norm_vs_coord_counterexample :
    ∃ (g₁ vHat₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      0 < c ∧ c ≤ ‖g₁‖ ∧
      ¬ ∀ i : Fin 2, c ≤ Real.sqrt (max (vHat₀.ofLp i) ((g₁.ofLp i) ^ 2)) := by
  let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let vHat₀ : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨g₁, vHat₀, 1 / 2, by norm_num, ?_, ?_⟩
  · have hnorm : ‖g₁‖ = 1 := by
      have hsq : ‖g₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [g₁]
      nlinarith [norm_nonneg g₁]
    linarith
  · intro hall
    have h1 := hall 1
    dsimp only [g₁, vHat₀] at h1
    simp at h1
    linarith

end Papers.arxiv_2312_03252
