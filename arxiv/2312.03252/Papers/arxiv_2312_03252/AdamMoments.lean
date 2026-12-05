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

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adam Trajectory, Assumptions 1–4, and Appendix C Moment / Term Bounds

Formalization of Assumptions 1–4 (`\label{LS}`–`\label{1B}`, Eqs. (23)–(25)), the AMSGrad-stabilized
Adam iteration (`\label{vif}`, Eq. (36)), and the Appendix C bounds on Terms A, B, and C and the
left-hand-side gradient sum (`\label{terma}`–`\label{termc}`, `\label{eq43}`, Eqs. (38)–(40) and
(42)) from Wang, Guo, Deng, Zhang, and Fang, *Privacy-Preserving Task-Oriented Semantic
Communications Against Model Inversion Attacks* (`arXiv:2312.03252v1`).

## Main declarations

- `Papers.arxiv_2312_03252.sum_Icc_inv_le_one_add_log`: harmonic sum upper bound
  $\sum_{t=1}^T t^{-1} \le 1 + \log T$ (`T ≥ 1`).
- `Papers.arxiv_2312_03252.HasLipschitzGrad`, `Papers.arxiv_2312_03252.HasBoundedGradients`,
  `Papers.arxiv_2312_03252.IsUnbiasedIndependentNoise`,
  `Papers.arxiv_2312_03252.HasCoordLowerBound`: Assumptions 1–4 (with Assumption 4 repaired to
  the coordinatewise second-moment lower bound $\min_i \sqrt{\hat{v}_i^{(1)}} \ge c > 0$).
- `Papers.arxiv_2312_03252.AmsgradAdamTrajectory`: stochastic AMSGrad-Adam recursion (Eq. (36))
  with bridges `toAdamParams` and `toAdamState` to `PaperLib.Optimization.FirstOrder.Adam`.
- `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.termA_bound`,
  `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.termB_bound`,
  `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.termC_bound`,
  `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.pointwise_lhs_lower_bound`: Appendix C bounds on
  Terms A, B, C and the left-hand side of Eq. (42).

## Source correspondence

- `Main.tex` (`\label{LS}`, `\label{GB}`, `\label{1B}`): `HasLipschitzGrad`,
  `HasBoundedGradients`, `IsUnbiasedIndependentNoise`, `HasCoordLowerBound`.
- `Main.tex` (`\label{vif}`–`\label{termc}`, `\label{eq43}`): `AmsgradAdamTrajectory`,
  `termA_bound`, `termB_bound`, `termC_bound`, `pointwise_lhs_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace BigOperators

/-! ### Elementary coordinate, norm, and harmonic sum inequalities -/

/-- Each coordinate magnitude `|x.ofLp i|` is bounded by the Euclidean norm `‖x‖`. -/
lemma abs_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ |x.ofLp j| ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x.ofLp i), norm_nonneg x]

/-- Sum of squared coordinates equals `‖x‖ ^ 2`. -/
lemma sum_sq_ofLp_eq_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Harmonic sum bound `∑ t ∈ Icc 1 T, 1 / (t : ℝ) ≤ 1 + Real.log T` for `1 ≤ T` (Eq. (38)(c)). -/
theorem sum_Icc_inv_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ)) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hlog_eq : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_div hk_pos.ne' hk1_pos.ne'
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-! ### Assumptions 1–4 (Section III.D, Eqs. (23)–(25) & Appendix C) -/

/-- **Assumption 1** (`Main.tex:688–696`, Eq. (23)): objective $F : \mathbb{R}^d \to \mathbb{R}$
has an $L$-Lipschitz gradient (`L > 0`) and is bounded below by `fInf`. -/
structure HasLipschitzGrad {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L fInf : ℝ) : Prop where
  L_pos : 0 < L
  descent_lemma : ∀ w w' : EuclideanSpace ℝ (Fin d),
    F w' - F w ≤ ⟪gradF w, w' - w⟫ + (L / 2) * ‖w' - w‖ ^ 2
  lower_bound : ∀ w : EuclideanSpace ℝ (Fin d), fInf ≤ F w

/-- **Assumption 2** (`Main.tex:698–709`, Eq. (24)): true and stochastic gradients along the
trajectory are uniformly bounded in Euclidean norm by `G > 0`. -/
def HasBoundedGradients {Ω : Type*} {d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w g : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (G : ℝ) : Prop :=
  0 < G ∧ ∀ (ω : Ω) {t : ℕ}, 1 ≤ t → ‖gradF (w ω t)‖ ≤ G ∧ ‖g ω t‖ ≤ G

/-- **Assumption 3** (`Main.tex:711–714`): stochastic gradient noise `n_t = g_t - ∇F(w^{(t)})` has
zero mean and is independent of `(w^{(t)}, v̂^{(t-1)})`. -/
def IsUnbiasedIndependentNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w g vHat : Ω → ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ (t : ℕ) (i : Fin d), 1 ≤ t → ∫ ω, (g ω t - gradF (w ω t)).ofLp i ∂μ = 0) ∧
  (∀ (t : ℕ), 1 ≤ t →
    IndepFun (fun ω ↦ (w ω t, vHat ω (t - 1))) (fun ω ↦ g ω t - gradF (w ω t)) μ) ∧
  (∀ (t : ℕ), 1 ≤ t →
    StronglyMeasurable (fun ω ↦ (w ω t, vHat ω (t - 1))) ∧
      StronglyMeasurable (fun ω ↦ g ω t - gradF (w ω t)))

/-- **Assumption 4 (repaired)** (`Main.tex:716–724`, Eq. (25) & `Main.tex:1363`): coordinatewise
second-moment bounds `0 < c ≤ √v̂_i^{(0)} ≤ G` for all coordinates `i : Fin d`. -/
def HasCoordLowerBound {Ω : Type*} {d : ℕ}
    (vHat : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (c G : ℝ) : Prop :=
  0 < c ∧ c ≤ G ∧ ∀ (ω : Ω) (i : Fin d),
    c ≤ Real.sqrt ((vHat ω 0).ofLp i) ∧ Real.sqrt ((vHat ω 0).ofLp i) ≤ G

/-! ### Stochastic AMSGrad-Adam iterate trajectory (Eq. (36)) -/

/-- Stochastic AMSGrad-stabilized Adam trajectory (Eq. (36), `Main.tex:1337–1348`) on
`EuclideanSpace ℝ (Fin d)` with non-increasing first-moment schedule `β₁Sched t ≤ β₁ < 1`,
second-moment decay `β₂ ∈ [0, 1)`, and step size `η_t = 1 / √t`. -/
structure AmsgradAdamTrajectory (Ω : Type*) (d : ℕ) where
  /-- Upper bound `β₁ ∈ [0, 1)` on first-moment decay parameters. -/
  beta1 : ℝ
  /-- Time-varying first-moment decay schedule `β_{1,t}`. -/
  beta1Sched : ℕ → ℝ
  /-- Second-moment exponential decay rate `β₂ ∈ [0, 1)`. -/
  beta2 : ℝ
  /-- Parameter iterates `w^{(t)}(ω)`. -/
  w : Ω → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Stochastic gradients `g_t(ω)`. -/
  g : Ω → ℕ → EuclideanSpace ℝ (Fin d)
  /-- First-moment moving average `m^{(t)}(ω)`. -/
  m : Ω → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Second-moment moving average `v^{(t)}(ω)`. -/
  v : Ω → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Monotone second-moment accumulator `v̂^{(t)}(ω)`. -/
  vHat : Ω → ℕ → EuclideanSpace ℝ (Fin d)
  beta1_nonneg : 0 ≤ beta1
  beta1_lt_one : beta1 < 1
  beta1Sched_nonneg : ∀ t, 0 ≤ beta1Sched t
  beta1Sched_le : ∀ t, beta1Sched t ≤ beta1
  beta1Sched_anti : ∀ {s t : ℕ}, 1 ≤ s → s ≤ t → beta1Sched t ≤ beta1Sched s
  beta2_nonneg : 0 ≤ beta2
  beta2_lt_one : beta2 < 1
  m_zero : ∀ ω, m ω 0 = 0
  v_zero : ∀ ω, v ω 0 = 0
  m_succ : ∀ (ω : Ω) {t : ℕ} (i : Fin d), 1 ≤ t →
    (m ω t).ofLp i = beta1Sched t * (m ω (t - 1)).ofLp i + (1 - beta1Sched t) * (g ω t).ofLp i
  v_succ : ∀ (ω : Ω) {t : ℕ} (i : Fin d), 1 ≤ t →
    (v ω t).ofLp i = beta2 * (v ω (t - 1)).ofLp i + (1 - beta2) * ((g ω t).ofLp i) ^ 2
  vHat_succ : ∀ (ω : Ω) {t : ℕ} (i : Fin d), 1 ≤ t →
    (vHat ω t).ofLp i = max ((vHat ω (t - 1)).ofLp i) ((v ω t).ofLp i / (1 - beta2 ^ t))
  w_succ : ∀ (ω : Ω) {t : ℕ} (i : Fin d), 1 ≤ t →
    (w ω (t + 1)).ofLp i = (w ω t).ofLp i -
      (1 / Real.sqrt (t : ℝ)) * (((m ω t).ofLp i / (1 - beta1 ^ t)) /
        Real.sqrt ((vHat ω t).ofLp i))

namespace AmsgradAdamTrajectory

variable {Ω : Type*} {d : ℕ} (traj : AmsgradAdamTrajectory Ω d)

/-- Bridge to `Optimization.AdamParams` from `PaperLib.Optimization.FirstOrder.Adam` at step `t`
with stabilization offset `ε > 0`. -/
noncomputable def toAdamParams (t : ℕ) (eps : ℝ) : Optimization.AdamParams where
  lr := 1 / Real.sqrt (t : ℝ)
  beta1 := traj.beta1Sched t
  beta2 := traj.beta2
  eps := eps

/-- Bridge to `Optimization.AdamState` from `PaperLib.Optimization.FirstOrder.Adam`. -/
def toAdamState (ω : Ω) (t : ℕ) : Optimization.AdamState (Fin d) where
  step := t
  params := fun i ↦ (traj.w ω t).ofLp i
  firstMoment := fun i ↦ (traj.m ω t).ofLp i
  secondMoment := fun i ↦ (traj.v ω t).ofLp i

/-- Effective bias-corrected step size `η̃_t = (1 / √t) / (1 - β₁ ^ t)`. -/
noncomputable def effStep (t : ℕ) : ℝ :=
  (1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1 ^ t)

lemma one_sub_beta1_pow_pos {t : ℕ} (ht : 1 ≤ t) : 0 < 1 - traj.beta1 ^ t := by
  linarith [pow_lt_one₀ traj.beta1_nonneg traj.beta1_lt_one (by omega : t ≠ 0)]

lemma one_sub_beta2_pow_pos {t : ℕ} (ht : 1 ≤ t) : 0 < 1 - traj.beta2 ^ t := by
  linarith [pow_lt_one₀ traj.beta2_nonneg traj.beta2_lt_one (by omega : t ≠ 0)]

lemma effStep_pos {t : ℕ} (ht : 1 ≤ t) : 0 < traj.effStep t :=
  div_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
    (traj.one_sub_beta1_pow_pos ht)

lemma effStep_ge_inv_sqrt {t : ℕ} (ht : 1 ≤ t) :
    1 / Real.sqrt (t : ℝ) ≤ traj.effStep t := by
  rw [effStep, le_div_iff₀ (traj.one_sub_beta1_pow_pos ht)]
  have hpow : 0 ≤ traj.beta1 ^ t := pow_nonneg traj.beta1_nonneg t
  nlinarith [one_div_nonneg.mpr (Real.sqrt_nonneg (t : ℝ))]

lemma effStep_le_inv_sqrt_div {t : ℕ} (ht : 1 ≤ t) :
    traj.effStep t ≤ (1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1) := by
  rw [effStep]
  have h1 : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hpow : traj.beta1 ^ t ≤ traj.beta1 ^ 1 :=
    pow_le_pow_of_le_one traj.beta1_nonneg traj.beta1_lt_one.le ht
  rw [pow_one] at hpow
  exact div_le_div_of_nonneg_left (one_div_nonneg.mpr (Real.sqrt_nonneg (t : ℝ))) h1 (by linarith)

lemma effStep_anti {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    traj.effStep t ≤ traj.effStep s := by
  rw [effStep, effStep]
  have hsqrt : Real.sqrt (s : ℝ) ≤ Real.sqrt (t : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hst)
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hpow : traj.beta1 ^ t ≤ traj.beta1 ^ s :=
    pow_le_pow_of_le_one traj.beta1_nonneg traj.beta1_lt_one.le hst
  exact div_le_div₀ (one_div_nonneg.mpr (Real.sqrt_nonneg (s : ℝ)))
    (one_div_le_one_div_of_le hsqrt_pos hsqrt)
    (traj.one_sub_beta1_pow_pos hs) (by linarith)

lemma w_succ_eq_effStep (ω : Ω) {t : ℕ} (i : Fin d) (ht : 1 ≤ t) :
    (traj.w ω (t + 1)).ofLp i =
      (traj.w ω t).ofLp i -
        traj.effStep t * ((traj.m ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) := by
  rw [traj.w_succ ω i ht, effStep]
  ring

/-- Euclidean norm bound `‖m^{(t)}(ω)‖ ≤ G` along the trajectory. -/
theorem norm_firstMoment_le {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : ℝ} (hG : HasBoundedGradients gradF traj.w traj.g G) (ω : Ω) (t : ℕ) :
    ‖traj.m ω t‖ ≤ G := by
  induction t with
  | zero =>
    rw [traj.m_zero, norm_zero]
    exact hG.1.le
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hm_eq : traj.m ω (k + 1) =
        traj.beta1Sched (k + 1) • traj.m ω k +
          (1 - traj.beta1Sched (k + 1)) • traj.g ω (k + 1) := by
      ext i
      simpa using traj.m_succ ω i hk1
    have hb0 : 0 ≤ traj.beta1Sched (k + 1) := traj.beta1Sched_nonneg (k + 1)
    have hb1 : 0 ≤ 1 - traj.beta1Sched (k + 1) := by
      linarith [traj.beta1Sched_le (k + 1), traj.beta1_lt_one]
    calc
      ‖traj.m ω (k + 1)‖
          = ‖traj.beta1Sched (k + 1) • traj.m ω k +
              (1 - traj.beta1Sched (k + 1)) • traj.g ω (k + 1)‖ := by rw [hm_eq]
      _ ≤ ‖traj.beta1Sched (k + 1) • traj.m ω k‖ +
            ‖(1 - traj.beta1Sched (k + 1)) • traj.g ω (k + 1)‖ := norm_add_le _ _
      _ = traj.beta1Sched (k + 1) * ‖traj.m ω k‖ +
            (1 - traj.beta1Sched (k + 1)) * ‖traj.g ω (k + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg hb1]
      _ ≤ traj.beta1Sched (k + 1) * G + (1 - traj.beta1Sched (k + 1)) * G := by
          gcongr
          exact (hG.2 ω hk1).2
      _ = G := by ring

/-- Monotonicity of `v̂_i^{(t)}(ω)` in `t`. -/
theorem secondMomentHat_mono (ω : Ω) {s t : ℕ} (hst : s ≤ t) (i : Fin d) :
    (traj.vHat ω s).ofLp i ≤ (traj.vHat ω t).ofLp i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep := traj.vHat_succ ω i (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at hstep
    exact ih.trans (hstep ▸ le_max_left _ _)

/-- Lower bound `c ≤ √v̂_i^{(t)}(ω)` for all `t : ℕ` under Assumption 4. -/
theorem c_le_sqrt_secondMomentHat {c G : ℝ} (hc : HasCoordLowerBound traj.vHat c G)
    (ω : Ω) (t : ℕ) (i : Fin d) :
    c ≤ Real.sqrt ((traj.vHat ω t).ofLp i) :=
  (hc.2.2 ω i).1.trans (Real.sqrt_le_sqrt (traj.secondMomentHat_mono ω (Nat.zero_le t) i))

/-- Upper bound `√v̂_i^{(t)}(ω) ≤ G` for all `t : ℕ` under Assumptions 2 and 4. -/
theorem sqrt_secondMomentHat_le_G
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) (t : ℕ) (i : Fin d) :
    Real.sqrt ((traj.vHat ω t).ofLp i) ≤ G := by
  have hv_le : ∀ k : ℕ, (traj.v ω k).ofLp i ≤ (1 - traj.beta2 ^ k) * G ^ 2 := by
    intro k
    induction k with
    | zero => simp [traj.v_zero]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      rw [traj.v_succ ω i hm1, Nat.add_sub_cancel]
      have hg_sq : ((traj.g ω (m + 1)).ofLp i) ^ 2 ≤ G ^ 2 := by
        have habs : |(traj.g ω (m + 1)).ofLp i| ≤ G :=
          (abs_ofLp_le_norm (traj.g ω (m + 1)) i).trans (hG.2 ω hm1).2
        nlinarith [abs_nonneg ((traj.g ω (m + 1)).ofLp i), hG.1,
          sq_abs ((traj.g ω (m + 1)).ofLp i)]
      have hb0 : 0 ≤ traj.beta2 := traj.beta2_nonneg
      have hb1 : 0 ≤ 1 - traj.beta2 := sub_nonneg.mpr traj.beta2_lt_one.le
      calc
        traj.beta2 * (traj.v ω m).ofLp i + (1 - traj.beta2) * ((traj.g ω (m + 1)).ofLp i) ^ 2
            ≤ traj.beta2 * ((1 - traj.beta2 ^ m) * G ^ 2) + (1 - traj.beta2) * G ^ 2 := by gcongr
        _ = (1 - traj.beta2 ^ (m + 1)) * G ^ 2 := by rw [pow_succ]; ring
  have hvhat_le : ∀ k : ℕ, (traj.vHat ω k).ofLp i ≤ G ^ 2 := by
    intro k
    induction k with
    | zero =>
      have h0 := (hc.2.2 ω i).2
      have hpos : 0 < (traj.vHat ω 0).ofLp i := by
        by_contra hnonpos
        push Not at hnonpos
        have hz : Real.sqrt ((traj.vHat ω 0).ofLp i) = 0 := Real.sqrt_eq_zero_of_nonpos hnonpos
        linarith [hc.1, (hc.2.2 ω i).1]
      have hsq : Real.sqrt ((traj.vHat ω 0).ofLp i) ^ 2 = (traj.vHat ω 0).ofLp i :=
        Real.sq_sqrt hpos.le
      nlinarith [hG.1, Real.sqrt_nonneg ((traj.vHat ω 0).ofLp i)]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      rw [traj.vHat_succ ω i hm1, Nat.add_sub_cancel]
      refine max_le ih ?_
      rw [div_le_iff₀ (traj.one_sub_beta2_pow_pos hm1), mul_comm]
      exact hv_le (m + 1)
  calc
    Real.sqrt ((traj.vHat ω t).ofLp i) ≤ Real.sqrt (G ^ 2) := Real.sqrt_le_sqrt (hvhat_le t)
    _ = G := Real.sqrt_sq hG.1.le

/-- Pointwise single-step parameter displacement bound `‖w^{(t+1)} - w^{(t)}‖ ≤ η̃_t * G / c`. -/
theorem norm_w_succ_sub_le {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c G : ℝ} (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {t : ℕ} (ht : 1 ≤ t) :
    ‖traj.w ω (t + 1) - traj.w ω t‖ ≤ traj.effStep t * G / c := by
  have hc_pos : 0 < c := hc.1
  have heff_pos : 0 < traj.effStep t := traj.effStep_pos ht
  have hsq : ‖traj.w ω (t + 1) - traj.w ω t‖ ^ 2 ≤ (traj.effStep t * G / c) ^ 2 := by
    rw [← sum_sq_ofLp_eq_norm_sq]
    have hcoord : ∀ i : Fin d,
        ((traj.w ω (t + 1) - traj.w ω t).ofLp i) ^ 2 ≤
          (traj.effStep t / c) ^ 2 * ((traj.m ω t).ofLp i) ^ 2 := by
      intro i
      have hrew : (traj.w ω (t + 1) - traj.w ω t).ofLp i =
          -(traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) * (traj.m ω t).ofLp i := by
        simp only [PiLp.sub_apply]
        rw [traj.w_succ_eq_effStep ω i ht]
        ring
      have hv_ge : c ≤ Real.sqrt ((traj.vHat ω t).ofLp i) :=
        traj.c_le_sqrt_secondMomentHat hc ω t i
      have hdiv_le : traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤ traj.effStep t / c :=
        div_le_div_of_nonneg_left heff_pos.le hc_pos hv_ge
      rw [hrew, mul_pow, neg_sq]
      gcongr
    calc
      (∑ i : Fin d, ((traj.w ω (t + 1) - traj.w ω t).ofLp i) ^ 2)
          ≤ ∑ i : Fin d, (traj.effStep t / c) ^ 2 * ((traj.m ω t).ofLp i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (traj.effStep t / c) ^ 2 * ‖traj.m ω t‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_ofLp_eq_norm_sq]
      _ ≤ (traj.effStep t / c) ^ 2 * G ^ 2 := by
          gcongr
          exact traj.norm_firstMoment_le hG ω t
      _ = (traj.effStep t * G / c) ^ 2 := by ring
  nlinarith [norm_nonneg (traj.w ω (t + 1) - traj.w ω t),
    div_nonneg (mul_nonneg heff_pos.le hG.1.le) hc_pos.le]

/-- **Appendix C Term A Bound** (Eq. (38), `Main.tex:1367–1379`):
for every `1 ≤ T`,
`∑ t ∈ Icc 1 T, ∑ i, (η̃_t * g_{t,i} / √v̂_i^{(t)}) ^ 2 ≤
  (G ^ 2 / ((1 - β₁) ^ 2 * c ^ 2)) * (1 + log T)`. -/
theorem termA_bound {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
      (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2) ≤
      (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by
  have hc_pos : 0 < c := hc.1
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (∑ i : Fin d,
        (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2) ≤
        (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / (t : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hcoord : ∀ i : Fin d,
        (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2 ≤
          (((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c) ^ 2 * ((traj.g ω t).ofLp i) ^ 2 := by
      intro i
      have hv_ge : c ≤ Real.sqrt ((traj.vHat ω t).ofLp i) :=
        traj.c_le_sqrt_secondMomentHat hc ω t i
      have hdiv_le : traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤
          ((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c := by
        calc
          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)
              ≤ traj.effStep t / c :=
                div_le_div_of_nonneg_left (traj.effStep_pos ht1).le hc_pos hv_ge
          _ ≤ ((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c :=
                div_le_div_of_nonneg_right (traj.effStep_le_inv_sqrt_div ht1) hc_pos.le
      have hrew :
          (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2 =
            (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2 *
              ((traj.g ω t).ofLp i) ^ 2 := by ring
      rw [hrew]
      gcongr
      exact div_nonneg (traj.effStep_pos ht1).le (hc_pos.trans_le hv_ge).le
    calc
      (∑ i : Fin d,
          (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2)
          ≤ ∑ i : Fin d,
              (((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c) ^ 2 *
                ((traj.g ω t).ofLp i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c) ^ 2 * ‖traj.g ω t‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_ofLp_eq_norm_sq]
      _ ≤ (((1 / Real.sqrt (t : ℝ)) / (1 - traj.beta1)) / c) ^ 2 * G ^ 2 := by
          gcongr
          exact (hG.2 ω ht1).2
      _ = (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / (t : ℝ)) := by
          have hsq : (1 / Real.sqrt (t : ℝ)) ^ 2 = 1 / (t : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt ht_pos.le]
          rw [← hsq]
          field_simp [h1b_pos.ne', hc_pos.ne']
  calc
    (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        (traj.effStep t * (traj.g ω t).ofLp i / Real.sqrt ((traj.vHat ω t).ofLp i)) ^ 2)
        ≤ ∑ t ∈ Finset.Icc 1 T, (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 / (t : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (G ^ 2 / ((1 - traj.beta1) ^ 2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by
          gcongr
          exact sum_Icc_inv_le_one_add_log hT

/-- **Appendix C Term B Bound** (Eq. (39), `Main.tex:1384–1394`):
for every `1 ≤ T`,
`∑ t ∈ Icc 2 T, ∑ i, |η̃_t / √v̂_i^{(t)} - η̃_{t-1} / √v̂_i^{(t-1)}| ≤ d / ((1 - β₁) * c)`. -/
theorem termB_bound {c G : ℝ} (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {T : ℕ}
    (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
      |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) ≤
      (d : ℝ) / ((1 - traj.beta1) * c) := by
  have hc_pos : 0 < c := hc.1
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have habs_eq : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| =
      traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
        traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) := by
    intro t ht i
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hle : traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) :=
      div_le_div₀ (traj.effStep_pos (by omega)).le (traj.effStep_anti (by omega) (by omega))
        (hc_pos.trans_le (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i))
        (Real.sqrt_le_sqrt (traj.secondMomentHat_mono ω (by omega) i))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun i _ ↦ habs_eq t ht i,
    Finset.sum_comm]
  have hcoord_sum : ∀ i : Fin d,
      (∑ t ∈ Finset.Icc 2 T,
        (traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) ≤
        1 / ((1 - traj.beta1) * c) := by
    intro i
    rcases eq_or_lt_of_le hT with rfl | hT2
    · simp only [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]
      positivity
    · have htele : ∀ K : ℕ, 2 ≤ K →
          (∑ t ∈ Finset.Icc 2 K,
            (traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
              traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i))) =
            traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i) -
              traj.effStep K / Real.sqrt ((traj.vHat ω K).ofLp i) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [htele T hT2]
      have hnonneg_T : 0 ≤ traj.effStep T / Real.sqrt ((traj.vHat ω T).ofLp i) :=
        div_nonneg (traj.effStep_pos hT).le (Real.sqrt_nonneg _)
      have h1_le : traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i) ≤
          1 / ((1 - traj.beta1) * c) := by
        have heff1 : traj.effStep 1 ≤ 1 / (1 - traj.beta1) := by
          simpa using traj.effStep_le_inv_sqrt_div le_rfl
        calc
          traj.effStep 1 / Real.sqrt ((traj.vHat ω 1).ofLp i)
              ≤ (1 / (1 - traj.beta1)) / c :=
                div_le_div₀ (by positivity) heff1 hc_pos
                  (traj.c_le_sqrt_secondMomentHat hc ω 1 i)
          _ = 1 / ((1 - traj.beta1) * c) := by rw [div_div]
      linarith
  calc
    (∑ i : Fin d, ∑ t ∈ Finset.Icc 2 T,
        (traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) -
          traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i)))
        ≤ ∑ _i : Fin d, (1 / ((1 - traj.beta1) * c)) := Finset.sum_le_sum fun i _ ↦ hcoord_sum i
    _ = (d : ℝ) / ((1 - traj.beta1) * c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- **Appendix C Term C Bound** (Eq. (40), `Main.tex:1399–1407`):
for every `1 ≤ T`,
`∑ t ∈ Icc 2 (T - 1), ∑ i, (η̃_t / √v̂_i^{(t)} - η̃_{t-1} / √v̂_i^{(t-1)}) ^ 2 ≤
  d / ((1 - β₁) ^ 2 * c ^ 2)`. -/
theorem termC_bound {c G : ℝ} (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {T : ℕ}
    (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 2 (T - 1), ∑ i : Fin d,
      (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2) ≤
      (d : ℝ) / ((1 - traj.beta1) ^ 2 * c ^ 2) := by
  have hc_pos : 0 < c := hc.1
  have h1b_pos : 0 < 1 - traj.beta1 := sub_pos.mpr traj.beta1_lt_one
  have hpoint : ∀ t ∈ Finset.Icc 2 (T - 1), ∀ i : Fin d,
      (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2 ≤
      (1 / ((1 - traj.beta1) * c)) *
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
    intro t ht i
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hlow : 0 ≤ traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) :=
      div_nonneg (traj.effStep_pos (by omega)).le (Real.sqrt_nonneg _)
    have hhigh : traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ≤
        1 / ((1 - traj.beta1) * c) := by
      have heff : traj.effStep (t - 1) ≤ 1 / (1 - traj.beta1) := by
        calc
          traj.effStep (t - 1) ≤ traj.effStep 1 := traj.effStep_anti le_rfl (by omega)
          _ ≤ 1 / (1 - traj.beta1) := by simpa using traj.effStep_le_inv_sqrt_div le_rfl
      calc
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)
            ≤ (1 / (1 - traj.beta1)) / c :=
              div_le_div₀ (by positivity) heff hc_pos
                (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)
        _ = 1 / ((1 - traj.beta1) * c) := by rw [div_div]
    have hdiff_le : traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) ≤
        traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) :=
      div_le_div₀ (traj.effStep_pos (by omega)).le (traj.effStep_anti (by omega) (by omega))
        (hc_pos.trans_le (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i))
        (Real.sqrt_le_sqrt (traj.secondMomentHat_mono ω (by omega) i))
    have habs_le :
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| ≤
        1 / ((1 - traj.beta1) * c) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiff_le)]
      linarith
    calc
      (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2
          = |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| *
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
            rw [← sq_abs]
            ring
      _ ≤ (1 / ((1 - traj.beta1) * c)) *
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| := by
            gcongr
  have hsub_sum :
      (∑ t ∈ Finset.Icc 2 (T - 1), ∑ i : Fin d,
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) ≤
      (∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d,
        |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le T 1))
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    (∑ t ∈ Finset.Icc 2 (T - 1), ∑ i : Fin d,
        (traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
          traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)) ^ 2)
        ≤ ∑ t ∈ Finset.Icc 2 (T - 1), ∑ i : Fin d, (1 / ((1 - traj.beta1) * c)) *
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)| :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ hpoint t ht i
    _ = (1 / ((1 - traj.beta1) * c)) *
          (∑ t ∈ Finset.Icc 2 (T - 1), ∑ i : Fin d,
            |traj.effStep t / Real.sqrt ((traj.vHat ω t).ofLp i) -
              traj.effStep (t - 1) / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i)|) := by
          simp_rw [← Finset.mul_sum]
    _ ≤ (1 / ((1 - traj.beta1) * c)) * ((d : ℝ) / ((1 - traj.beta1) * c)) := by
          gcongr
          exact hsub_sum.trans (traj.termB_bound hc ω hT)
    _ = (d : ℝ) / ((1 - traj.beta1) ^ 2 * c ^ 2) := by
          field_simp [h1b_pos.ne', hc_pos.ne']

/-- **Appendix C Left-Hand-Side Lower Bound** (Eq. (42), `\label{eq43}`, `Main.tex:1422–1432`):
for every `1 ≤ T` and `ω : Ω`,
`(√T / G) * (1 / T) * ∑ t ∈ Icc 1 T, ‖∇F(w^{(t)}(ω))‖ ^ 2 ≤
  ∑ t ∈ Icc 1 T, η̃_t * ∑ i, (∇_i F(w^{(t)}(ω))) ^ 2 / √v̂_i^{(t-1)}(ω)`. -/
theorem pointwise_lhs_lower_bound
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c G : ℝ}
    (hG : HasBoundedGradients gradF traj.w traj.g G)
    (hc : HasCoordLowerBound traj.vHat c G) (ω : Ω) {T : ℕ} (hT : 1 ≤ T) :
    (Real.sqrt (T : ℝ) / G) * ((∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2) / (T : ℝ)) ≤
      ∑ t ∈ Finset.Icc 1 T, traj.effStep t *
        ∑ i : Fin d,
          (gradF (traj.w ω t)).ofLp i ^ 2 / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
  have hG_pos : 0 < G := hG.1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (1 / (G * Real.sqrt (T : ℝ))) * ‖gradF (traj.w ω t)‖ ^ 2 ≤
        traj.effStep t *
          ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
            Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hcoord : ∀ i : Fin d,
        (1 / G) * ((gradF (traj.w ω t)).ofLp i) ^ 2 ≤
          ((gradF (traj.w ω t)).ofLp i) ^ 2 / Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
      intro i
      have hv_pos : 0 < Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) :=
        hc.1.trans_le (traj.c_le_sqrt_secondMomentHat hc ω (t - 1) i)
      have hv_le : Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) ≤ G :=
        traj.sqrt_secondMomentHat_le_G hG hc ω (t - 1) i
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hv_pos hv_le
    have hsum_coord :
        (1 / G) * ‖gradF (traj.w ω t)‖ ^ 2 ≤
          ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
            Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
      rw [← sum_sq_ofLp_eq_norm_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcoord i
    have heff_ge : 1 / Real.sqrt (T : ℝ) ≤ traj.effStep t := by
      calc
        1 / Real.sqrt (T : ℝ) ≤ 1 / Real.sqrt (t : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht_pos)
            (Real.sqrt_le_sqrt (Nat.cast_le.mpr htT))
        _ ≤ traj.effStep t := traj.effStep_ge_inv_sqrt ht1
    calc
      (1 / (G * Real.sqrt (T : ℝ))) * ‖gradF (traj.w ω t)‖ ^ 2
          = (1 / Real.sqrt (T : ℝ)) * ((1 / G) * ‖gradF (traj.w ω t)‖ ^ 2) := by ring
      _ ≤ traj.effStep t *
            ∑ i : Fin d, (gradF (traj.w ω t)).ofLp i ^ 2 /
              Real.sqrt ((traj.vHat ω (t - 1)).ofLp i) := by
          gcongr
          exact (traj.effStep_pos ht1).le
  have hrew_lhs :
      (Real.sqrt (T : ℝ) / G) * ((∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2) / (T : ℝ)) =
        ∑ t ∈ Finset.Icc 1 T, (1 / (G * Real.sqrt (T : ℝ))) * ‖gradF (traj.w ω t)‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    calc
      (Real.sqrt (T : ℝ) / G) * ((∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2) / (T : ℝ))
          = (Real.sqrt (T : ℝ) / (G * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)))) *
              ∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2 := by
            rw [hsqT]; ring
      _ = (1 / (G * Real.sqrt (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ‖gradF (traj.w ω t)‖ ^ 2 := by
            field_simp [(Real.sqrt_pos.mpr hT_pos).ne', hG_pos.ne']
  rw [hrew_lhs]
  exact Finset.sum_le_sum hterm

end AmsgradAdamTrajectory

end Papers.arxiv_2312_03252
