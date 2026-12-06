/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Domingo-Enrich, Aram-Alexandre
   Pooladian, "An Explicit Expansion of the Kullback-Leibler Divergence along its Fisher-Rao
   Gradient Flow", arXiv:2302.12229, https://arxiv.org/abs/2302.12229v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12229.CumulantExpansion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexample to Proposition 3 Without a Subcritical Tail Condition

In `arXiv:2302.12229v1` (Section 3, Theorem 1 at `main.tex:297-303` and Proposition 3 at
`main.tex:349-353`),
it is stated that Assumptions **(A1)** ($V_* \in L^1(\pi)$) and **(A2)**
($\exists \alpha \ge 0,\; \inf_x \rho_0(x) / \pi(x)^{1+\alpha} > 0$) imply that the annealed
partition function $F(t) = \int_{\mathbb{R}^d} e^{-t V_*(x)} \, dx$ is differentiable at $t = 1$
and finite on $(1 - 2\varepsilon_1, 1]$, so that
$0 \in \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$ and all cumulants $\kappa_n$ are
finite.

When $\alpha = 0$ (Assumption **(B)**), this holds unconditionally. When $\alpha > 0$, however,
**(A1)** and **(A2)** alone do not constrain the upper tail of $V_*$: on $d = 1$ with
$$V_*(x) = \begin{cases} x^2 & x \le e, \\ \log x + 3 \log(\log x) & x > e, \end{cases}
\qquad V_0(x) = 2 V_*(x),$$
both $e^{-V_*}, e^{-V_0} \in L^1(\mathbb{R})$, Assumption **(A1)** holds
($\int |V_*| \, d\pi < \infty$), and Assumption **(A2)** holds with $\alpha = 1 > 0$
($\rho_0 / \pi^2 = Z_1^2 / Z_0 > 0$), yet for every $\varepsilon > 0$ we have
$\int_{\mathbb{R}} e^{-(1-\varepsilon) V_*(x)} \, dx = +\infty$, so
$0 \notin \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$, $V_* \notin L^2(\pi)$, and
$Y = \mathrm{gibbsLogRatio}\;V_0\;V_* \notin L^2(\pi)$
(`not_memLp_two_gibbsLogRatio_counterexample`), showing $\kappa_2 = \mathrm{Var}_\pi(Y)$ is
infinite.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Real
open scoped Topology ENNReal NNReal

public section

namespace Papers.arxiv_2302_12229

section Counterexample1D

/-- One-dimensional profile $v(t) = t^2$ for $t \le e$ and $v(t) = \log t + 3 \log(\log t)$ for
$t > e$. -/
@[expose]
noncomputable def counterexamplePotential1D (t : ℝ) : ℝ :=
  if t ≤ Real.exp 1 then t ^ 2 else Real.log t + 3 * Real.log (Real.log t)

private lemma measurable_potential1D : Measurable counterexamplePotential1D :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

private lemma log_gt_one_of_exp_one_lt {t : ℝ} (ht : Real.exp 1 < t) : 1 < Real.log t := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) ht

private lemma potential1D_nonneg (t : ℝ) : 0 ≤ counterexamplePotential1D t := by
  unfold counterexamplePotential1D
  split_ifs with ht
  · exact sq_nonneg t
  · push Not at ht
    have hlog1 : 1 < Real.log t := log_gt_one_of_exp_one_lt ht
    have hlog2 : 0 < Real.log (Real.log t) := Real.log_pos hlog1
    linarith

private lemma potential1D_of_gt {t : ℝ} (ht : Real.exp 1 < t) :
    counterexamplePotential1D t = Real.log t + 3 * Real.log (Real.log t) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)

private lemma exp_neg_potential1D_of_gt {t : ℝ} (ht : Real.exp 1 < t) :
    Real.exp (-counterexamplePotential1D t) = (t * (Real.log t) ^ 3)⁻¹ := by
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
  have hlog1 : 1 < Real.log t := log_gt_one_of_exp_one_lt ht
  have hlog_pos : 0 < Real.log t := zero_lt_one.trans hlog1
  rw [potential1D_of_gt ht,
    show -(Real.log t + 3 * Real.log (Real.log t)) =
      -Real.log t + (-3 : ℝ) * Real.log (Real.log t) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log ht_pos, mul_comm (-3 : ℝ),
    Real.exp_mul, Real.exp_log hlog_pos, Real.rpow_neg hlog_pos.le,
    Real.rpow_ofNat, mul_inv]

private lemma integrableOn_inv_mul_log_pow_Ioi {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ (k + 1))⁻¹) (Set.Ioi (Real.exp 1)) := by
  let F : ℝ → ℝ := fun t ↦ -(((k : ℝ) * (Real.log t) ^ k)⁻¹)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  have hd : ∀ t ∈ Set.Ici (Real.exp 1),
      HasDerivAt F ((t * (Real.log t) ^ (k + 1))⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ht
    have hlog_ne : Real.log t ≠ 0 := (zero_lt_one.trans_le hlog1).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * (Real.log s) ^ k)
        ((k : ℝ) * ((k : ℝ) * (Real.log t) ^ (k - 1) * t⁻¹)) t :=
      ((Real.hasDerivAt_log ht_pos.ne').pow k).const_mul (k : ℝ)
    have hden_ne : (k : ℝ) * (Real.log t) ^ k ≠ 0 :=
      mul_ne_zero hk_pos.ne' (pow_ne_zero k hlog_ne)
    have h2 := (h1.inv hden_ne).neg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    convert h2 using 1
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hk_pos.ne', hlog_ne, ht_pos.ne']
  have hf : ∀ t ∈ Set.Ioi (Real.exp 1), 0 ≤ (t * (Real.log t) ^ (k + 1))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans (log_gt_one_of_exp_one_lt ht)
    positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ (k : ℝ) * (Real.log t) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop hk_pos
        ((tendsto_pow_atTop (Nat.ne_of_gt hk)).comp Real.tendsto_log_atTop)
    simpa [F] using (tendsto_inv_atTop_zero.comp hpow).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hd hf hlim

private lemma integrable_exp_neg_potential1D :
    Integrable (fun t : ℝ ↦ Real.exp (-counterexamplePotential1D t)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := Real.exp 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun (fun t ht ↦ ?_)
      measurableSet_Iic
    simp [counterexamplePotential1D, Set.mem_Iic.1 ht]
  · refine (integrableOn_inv_mul_log_pow_Ioi (by omega : 1 ≤ 2)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    exact (exp_neg_potential1D_of_gt ht).symm

private lemma integrable_potential1D_mul_exp_neg :
    Integrable (fun t : ℝ ↦
      counterexamplePotential1D t * Real.exp (-counterexamplePotential1D t)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := Real.exp 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hdom : Integrable (fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    refine hdom.integrableOn.mono'
      ((measurable_potential1D.mul measurable_potential1D.neg.exp).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (potential1D_nonneg t) (Real.exp_pos _).le)]
    have ht_le : t ≤ Real.exp 1 := Set.mem_Iic.1 ht
    simp only [counterexamplePotential1D, ht_le, ↓reduceIte]
    have hexp : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) :=
      le_trans (by linarith [sq_nonneg t]) (Real.add_one_le_exp (t ^ 2 / 2))
    calc t ^ 2 * Real.exp (-t ^ 2)
        = 2 * ((t ^ 2 / 2) * Real.exp (-t ^ 2)) := by ring
      _ ≤ 2 * (Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2)) := by
          gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
  · refine ((integrableOn_inv_mul_log_pow_Ioi le_rfl).const_mul 4).mono'
      ((measurable_potential1D.mul measurable_potential1D.neg.exp).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (potential1D_nonneg t) (Real.exp_pos _).le),
      exp_neg_potential1D_of_gt ht, potential1D_of_gt ht]
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans (log_gt_one_of_exp_one_lt ht)
    have hlog2 : Real.log (Real.log t) ≤ Real.log t :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hinv_nonneg : 0 ≤ (t * (Real.log t) ^ 3)⁻¹ := by positivity
    calc (Real.log t + 3 * Real.log (Real.log t)) * (t * (Real.log t) ^ 3)⁻¹
        ≤ (4 * Real.log t) * (t * (Real.log t) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hinv_nonneg
      _ = 4 * (t * (Real.log t) ^ 2)⁻¹ := by
          field_simp [ht_pos.ne', hlog_pos.ne']

private lemma not_integrable_exp_neg_sub_potential1D {ε : ℝ} (hε : 0 < ε) :
    ¬ Integrable (fun t : ℝ ↦ Real.exp (-(1 - ε) * counterexamplePotential1D t)) volume := by
  intro hint
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hint_δ : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 - δ) * counterexamplePotential1D t))
      (Set.Ioi (Real.exp 1)) := by
    refine hint.integrableOn.mono'
      ((measurable_const.mul measurable_potential1D).exp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (potential1D_nonneg t))
  have hbound : ∀ᶠ t in atTop, (Real.log t) ^ (3 * (1 - δ)) ≤ t ^ (δ / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (3 * (1 - δ)) (half_pos hδ_pos)).bound zero_lt_one
    filter_upwards [ho, eventually_gt_atTop (Real.exp 1)] with t ht1 ht2
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans (log_gt_one_of_exp_one_lt ht2)
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht2
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at ht1
    exact ht1
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T₀, hT₀⟩ := hbound
  let T : ℝ := max T₀ (Real.exp 1)
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le (le_max_right _ _)
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (δ / 2 - 1)) (Set.Ioi T) := by
    refine (hint_δ.mono_set (Set.Ioi_subset_Ioi (le_max_right _ _))).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_gt : Real.exp 1 < t := (le_max_right _ _).trans_lt ht
    have ht_ge : T₀ ≤ t := ((le_max_left _ _).trans_lt ht).le
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans (log_gt_one_of_exp_one_lt ht_gt)
    have hneg : -3 * (1 - δ) = -(3 * (1 - δ)) := by ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), potential1D_of_gt ht_gt,
      show -(1 - δ) * (Real.log t + 3 * Real.log (Real.log t)) =
        -(1 - δ) * Real.log t + (-3 * (1 - δ)) * Real.log (Real.log t) by ring,
      Real.exp_add, mul_comm (-(1 - δ)), Real.exp_mul, Real.exp_log ht_pos,
      mul_comm (-3 * (1 - δ)), Real.exp_mul, Real.exp_log hlog_pos,
      hneg, Real.rpow_neg hlog_pos.le]
    have hlog_bound : (Real.log t) ^ (3 * (1 - δ)) ≤ t ^ (δ / 2) := by
      simpa [mul_comm] using hT₀ t ht_ge
    have hinv_le : (t ^ (δ / 2))⁻¹ ≤ ((Real.log t) ^ (3 * (1 - δ)))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hlog_bound
    calc t ^ (δ / 2 - 1)
        = t ^ (-(1 - δ)) * (t ^ (δ / 2))⁻¹ := by
          rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
          congr 1
          ring
      _ ≤ t ^ (-(1 - δ)) * ((Real.log t) ^ (3 * (1 - δ)))⁻¹ := by
          gcongr
  have hlt : δ / 2 - 1 < -1 := (integrableOn_Ioi_rpow_iff hT_pos).1 hint_rpow
  linarith

private lemma not_integrable_potential1D_sq_mul_exp_neg :
    ¬ Integrable (fun t : ℝ ↦
      counterexamplePotential1D t ^ 2 * Real.exp (-counterexamplePotential1D t)) volume := by
  intro hint
  have hint_log : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Ioi (Real.exp 1)) := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
    have hlog1 : 1 < Real.log t := log_gt_one_of_exp_one_lt ht
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans hlog1
    have hlog2 : 0 < Real.log (Real.log t) := Real.log_pos hlog1
    rw [Real.norm_of_nonneg (by positivity), exp_neg_potential1D_of_gt ht, potential1D_of_gt ht]
    calc (t * Real.log t)⁻¹
        = (Real.log t) ^ 2 * (t * (Real.log t) ^ 3)⁻¹ := by
          field_simp [ht_pos.ne', hlog_pos.ne']
      _ ≤ (Real.log t + 3 * Real.log (Real.log t)) ^ 2 * (t * (Real.log t) ^ 3)⁻¹ := by
          gcongr
          linarith
  have htend := intervalIntegral_tendsto_integral_Ioi (Real.exp 1) hint_log tendsto_id
  have heval : ∀ᶠ t in atTop,
      (∫ u in Real.exp 1..t, (u * Real.log u)⁻¹) = Real.log (Real.log t) := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
    have hderiv : ∀ u ∈ Set.uIcc (Real.exp 1) t,
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.log s)) ((u * Real.log u)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le ht.le] at hu
      have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu.1
      have hlog1 : 1 ≤ Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hu.1
      have hlog_ne : Real.log u ≠ 0 := (zero_lt_one.trans_le hlog1).ne'
      convert (Real.hasDerivAt_log hlog_ne).comp u (Real.hasDerivAt_log hu_pos.ne') using 1
      · rfl
      · ring
    have hint_uIcc :
        IntervalIntegrable (fun u : ℝ ↦ (u * Real.log u)⁻¹) volume (Real.exp 1) t := by
      have hici := (integrableOn_Ici_iff_integrableOn_Ioi).2 hint_log
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      exact hici.mono_set (fun _ h ↦ h.1.le)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_uIcc]
    simp [Real.log_exp]
  have hlim_top : Tendsto (fun t : ℝ ↦ ∫ u in Real.exp 1..t, (u * Real.log u)⁻¹) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).congr'
      (heval.mono fun _ h ↦ h.symm)
  exact not_tendsto_atTop_of_tendsto_nhds htend hlim_top

/-- One-dimensional potential $V_* : \mathbb{R}^1 \to \mathbb{R}$ defined by $V_*(x) = x^2$ for
$x \le e$ and $V_*(x) = \log x + 3 \log(\log x)$ for $x > e$. -/
@[expose]
noncomputable def counterexampleVstar (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  counterexamplePotential1D (x 0)

/-- Initial potential $V_0(x) = 2 V_*(x)$ on $\mathbb{R}^1$, satisfying Assumption **(A2)** with
exponent $\alpha = 1 > 0$. -/
@[expose]
noncomputable def counterexampleV₀ (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 * counterexampleVstar x

private lemma measurePreserving_coordZero :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma measurableEmbedding_coordZero :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  ((Homeomorph.funUnique (Fin 1) ℝ).measurableEmbedding).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toHomeomorph.measurableEmbedding

private lemma integrable_exp_neg_counterexampleVstar :
    Integrable (fun x ↦ Real.exp (-counterexampleVstar x)) volume :=
  show Integrable ((fun t : ℝ ↦ Real.exp (-counterexamplePotential1D t)) ∘
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) volume from
    (measurePreserving_coordZero.integrable_comp_emb measurableEmbedding_coordZero).2
      integrable_exp_neg_potential1D

private lemma integrable_exp_neg_counterexampleV₀ :
    Integrable (fun x ↦ Real.exp (-counterexampleV₀ x)) volume := by
  have h2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * counterexamplePotential1D t)) volume := by
    refine integrable_exp_neg_potential1D.mono'
      ((measurable_const.mul measurable_potential1D).exp.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [potential1D_nonneg t])
  have hcomp : Integrable ((fun t : ℝ ↦ Real.exp (-2 * counterexamplePotential1D t)) ∘
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) volume :=
    (measurePreserving_coordZero.integrable_comp_emb measurableEmbedding_coordZero).2 h2
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [Function.comp_def, counterexampleV₀, counterexampleVstar]
  ring_nf

private lemma not_integrable_counterexampleVstar_sq :
    ¬ Integrable (fun x ↦ counterexampleVstar x ^ 2) (gibbsMeasure counterexampleVstar) := by
  rw [gibbsMeasure_def, integrable_tilted_iff integrable_exp_neg_counterexampleVstar]
  intro hint
  have h1d : Integrable (fun t : ℝ ↦
      counterexamplePotential1D t ^ 2 * Real.exp (-counterexamplePotential1D t)) volume := by
    refine (measurePreserving_coordZero.integrable_comp_emb measurableEmbedding_coordZero).1 ?_
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change Real.exp (-counterexampleVstar x) * counterexampleVstar x ^ 2 =
      counterexampleVstar x ^ 2 * Real.exp (-counterexampleVstar x)
    ring
  exact not_integrable_potential1D_sq_mul_exp_neg h1d

/-- **Counterexample to Proposition 3 without a subcritical
partition-tail hypothesis**: on $d = 1$, `counterexampleV₀` and `counterexampleVstar` have
integrable Gibbs densities, satisfy Assumption **(A1)** ($V_* \in L^1(\pi)$) and Assumption **(A2)**
with $\alpha = 1 > 0$, yet $0 \notin \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$ and
$V_*^2 \notin L^1(\pi)$ (so $\kappa_2 = \mathrm{Var}_\pi(Y)$ is not finite). -/
theorem exists_counterexample_assumptionA1_assumptionA2_not_integrableExpSet :
    ∃ (V₀ Vstar : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable (fun x ↦ Real.exp (-V₀ x)) volume ∧
      Integrable (fun x ↦ Real.exp (-Vstar x)) volume ∧
      SatisfiesAssumptionA1 Vstar ∧
      SatisfiesAssumptionA2 V₀ Vstar 1 ∧
      0 ∉ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) ∧
      ¬ Integrable (fun x ↦ Vstar x ^ 2) (gibbsMeasure Vstar) := by
  have hVstar := integrable_exp_neg_counterexampleVstar
  have hV₀ := integrable_exp_neg_counterexampleV₀
  refine ⟨counterexampleV₀, counterexampleVstar, hV₀, hVstar, ?_, ?_, ?_,
    not_integrable_counterexampleVstar_sq⟩
  · have hmul : Integrable
        (fun x ↦ counterexampleVstar x * Real.exp (-counterexampleVstar x)) volume :=
      show Integrable ((fun t : ℝ ↦
          counterexamplePotential1D t * Real.exp (-counterexamplePotential1D t)) ∘
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) volume from
        (measurePreserving_coordZero.integrable_comp_emb measurableEmbedding_coordZero).2
          integrable_potential1D_mul_exp_neg
    rw [satisfiesAssumptionA1_iff, gibbsMeasure_def, integrable_tilted_iff hVstar]
    refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change counterexampleVstar x * Real.exp (-counterexampleVstar x) =
      Real.exp (-counterexampleVstar x) * counterexampleVstar x
    ring
  · rw [satisfiesAssumptionA2_iff]
    refine ⟨zero_le_one,
      (lt_ciInf_gibbsDensity_div_rpow_iff hVstar (1 + 1)).2
        ((exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub hV₀ hVstar (1 + 1)).2
          ⟨0, fun x ↦ ?_⟩)⟩
    dsimp [counterexampleV₀]
    linarith
  · intro h0
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    have hs_mem : -(δ / 2) ∈ integrableExpSet (gibbsLogRatio counterexampleV₀ counterexampleVstar)
        (gibbsMeasure counterexampleVstar) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    rw [mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar] at hs_mem
    have heq : (fun x ↦ Real.exp (-annealedPotential counterexampleV₀ counterexampleVstar
          (1 - -(δ / 2)) x)) =
        (fun t : ℝ ↦ Real.exp (-(1 - δ / 2) * counterexamplePotential1D t)) ∘
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
      ext x
      rw [annealedPotential_def]
      dsimp [Function.comp_def, counterexampleV₀, counterexampleVstar]
      congr 1
      ring
    rw [heq] at hs_mem
    have h1d : Integrable (fun t : ℝ ↦
        Real.exp (-(1 - δ / 2) * counterexamplePotential1D t)) volume :=
      (measurePreserving_coordZero.integrable_comp_emb measurableEmbedding_coordZero).1 hs_mem
    exact not_integrable_exp_neg_sub_potential1D (half_pos hδ_pos) h1d

/-- Companion to Theorem 1 on the 1D counterexample: since
$Y(x) = \log(\rho_0(x) / \pi(x)) = -V_*(x) + c$ differs from $-V_*$ by a constant $c$ and
$V_*^2 \notin L^1(\pi)$, we have $Y \notin L^2(\pi)$, so the second cumulant
$\kappa_2 = \mathrm{Var}_\pi(Y)$ is infinite without `HasSubcriticalPartitionTail`. -/
theorem not_memLp_two_gibbsLogRatio_counterexample :
    ¬ MemLp (gibbsLogRatio counterexampleV₀ counterexampleVstar) 2
      (gibbsMeasure counterexampleVstar) := by
  intro hmem
  have _ := isProbabilityMeasure_gibbsMeasure integrable_exp_neg_counterexampleVstar
  let c : ℝ :=
    Real.log (gibbsPartition counterexampleVstar) - Real.log (gibbsPartition counterexampleV₀)
  have hsub : MemLp (fun x ↦ gibbsLogRatio counterexampleV₀ counterexampleVstar x - c) 2
      (gibbsMeasure counterexampleVstar) :=
    hmem.sub (memLp_const c)
  have heq : (fun x ↦ -(gibbsLogRatio counterexampleV₀ counterexampleVstar x - c)) =
      counterexampleVstar := by
    ext x
    rw [gibbsLogRatio_eq integrable_exp_neg_counterexampleV₀
      integrable_exp_neg_counterexampleVstar x]
    dsimp [c, counterexampleV₀]
    ring
  have hVstar_memLp : MemLp counterexampleVstar 2 (gibbsMeasure counterexampleVstar) :=
    hsub.neg.ae_eq (Filter.Eventually.of_forall (congr_fun heq))
  exact not_integrable_counterexampleVstar_sq hVstar_memLp.integrable_sq

end Counterexample1D

end Papers.arxiv_2302_12229
