module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ConstrainedLQTOptimality

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pontryagin Maximum Principle Necessity for Input-Constrained LQT Control

Formalization in Lean with standard axioms of the forward Pontryagin Maximum Principle necessity
direction of Section III.B Theorem 1 of Sunbochen Tang and Anuradha M. Annaswamy,
*Indirect Adaptive Optimal Control in the Presence of Input Saturation*, `arXiv:2303.06221`:

1. `Papers.arxiv_2303_06221.isAdjointSol_and_weightedProj_of_isMinOn_lqtCost`: on a
   non-degenerate finite horizon `t₀ < t₁`, any continuous admissible optimal control pair
   `(x*, u*)` minimizing `lqtCost` over admissible controls admits a backward adjoint trajectory
   `p` satisfying `IsAdjointSol` such that `u*(τ)` equals the `R`-weighted metric projection
   `Optimization.weightedProj (admissibleBall n_u u_max) R`
   `(pmpUnconstrainedControl R B_p lam (p τ))` at every `τ ∈ Set.Icc t₀ t₁`.
2. `Papers.arxiv_2303_06221.not_weightedProj_of_isMinOn_lqtCost_degenerate_horizon`: sharpness
   witness showing that the strict horizon hypothesis `t₀ < t₁` (`T = t₁ - t₀ > 0`) cannot be
   relaxed to `t₀ ≤ t₁`, because at `t₀ = t₁` the Bolza cost depends only on `x(t₁)` and is
   insensitive to `u(t₀)`.

## Source correspondence

Anchored to `main.tex` (line 112 for the prediction horizon
`T = t₁ - t₀`, and lines 189–219 for Theorem 1). Complements the global sufficiency theorem
`Papers.arxiv_2303_06221.lqtCost_sub_lqtCost_ge_of_isAdjointSol` in
`Papers/arxiv_2303_06221/ConstrainedLQTOptimality.lean`.

## Formalization notes

None on the Theorem 1 statement itself (note that the proof-only adjoint/transversality display at
`main.tex:214–216` contains sign, terminal-matrix `2 Q` vs. `2 Q_f`, and free-time `H(t₁) = 0`
typos; `IsAdjointSol` uses the exact fixed-horizon adjoint ODE and terminal condition `2 Q_f`).
-/

public section

open Filter MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2303_06221

section Helpers

private lemma inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ :=
  Optimization.isAdjointPair_toEuclideanLin_transpose M x y

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private noncomputable def extendIcc {E : Type*} (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (f : ℝ → E) :
    ℝ → E :=
  fun t ↦ f (Set.projIcc t₀ t₁ ht t)

private lemma extendIcc_of_mem {E : Type*} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (f : ℝ → E)
    {t : ℝ} (h : t ∈ Icc t₀ t₁) : extendIcc t₀ t₁ ht f t = f t := by
  simp [extendIcc, Set.projIcc_of_mem ht h]

private lemma continuous_extendIcc {E : Type*} [TopologicalSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {f : ℝ → E} (hf : ContinuousOn f (Icc t₀ t₁)) : Continuous (extendIcc t₀ t₁ ht f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t ↦ Subtype.coe_prop (Set.projIcc t₀ t₁ ht t)

private lemma exists_const_backward_ode_sol_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (A : E →L[ℝ] E) (g : ℝ → E) (hg : Continuous g) (p₁ : E) :
    ∃ p : ℝ → E,
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt p (A (p τ) + g τ) τ) ∧
      p t₁ = p₁ := by
  let f : ℝ → E → E := fun t x ↦ A x + g t
  have ha1 : t₀ - 1 ≤ t₁ := by linarith
  have hb1 : t₁ ≤ t₁ + 1 := by linarith
  have hab1 : t₀ - 1 ≤ t₁ + 1 := ha1.trans hb1
  have hf1 : ODE.IsCaratheodoryLipschitzOn f (t₀ - 1) t₁ (fun _ ↦ ‖A‖) :=
    ODE.isCaratheodoryLipschitzOn_linear ha1
      (continuous_const.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      continuous_const.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc
  have hf2 : ODE.IsCaratheodoryLipschitzOn f t₁ (t₁ + 1) (fun _ ↦ ‖A‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hb1
      (continuous_const.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      continuous_const.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc
  let pBwd : ℝ → E := hf1.backwardSol p₁
  let pFwd : ℝ → E := hf2.forwardSol p₁
  let p : ℝ → E := fun t ↦ if t ≤ t₁ then pBwd t else pFwd t
  have hp_bwd_eq : EqOn p pBwd (Icc (t₀ - 1) t₁) := fun _ h ↦
    ite_eq_left_iff.mpr fun hn ↦ absurd h.2 hn
  have hp_fwd_eq : EqOn p pFwd (Icc t₁ (t₁ + 1)) := fun t h ↦ by
    rcases eq_or_lt_of_le h.1 with rfl | hlt
    · simp [p, pBwd, pFwd]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)
  have hp_cont1 : ContinuousOn p (Icc (t₀ - 1) t₁) :=
    (hf1.continuousOn_backwardSol p₁).congr hp_bwd_eq
  have hp_cont2 : ContinuousOn p (Icc t₁ (t₁ + 1)) :=
    (hf2.continuousOn_forwardSol p₁).congr hp_fwd_eq
  have hp_cont_all : ContinuousOn p (Icc (t₀ - 1) (t₁ + 1)) := by
    rw [← Icc_union_Icc_eq_Icc ha1 hb1]
    exact hp_cont1.union_of_isClosed hp_cont2 isClosed_Icc isClosed_Icc
  have hp_int_eq1 : ∀ t ∈ Icc (t₀ - 1) t₁, p t = p₁ - ∫ s in t..t₁, f s (p s) := by
    intro t h
    rw [hp_bwd_eq h]
    dsimp only [pBwd]
    rw [hf1.backwardSol_eq_sub_intervalIntegral p₁ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.2] at hs
    rw [hp_bwd_eq ⟨h.1.trans hs.1, hs.2⟩]
  have hp_int_eq2 : ∀ t ∈ Icc t₁ (t₁ + 1), p t = p₁ + ∫ s in t₁..t, f s (p s) := by
    intro t h
    rw [hp_fwd_eq h]
    dsimp only [pFwd]
    rw [hf2.forwardSol_eq_add_intervalIntegral p₁ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.1] at hs
    rw [hp_fwd_eq ⟨hs.1, hs.2.trans h.2⟩]
  refine ⟨p, ?_, by simp [p, pBwd]⟩
  intro τ hτ
  have hf_cont_on : ContinuousOn (fun s ↦ f s (p s)) (Icc (t₀ - 1) (t₁ + 1)) :=
    (A.continuous.comp_continuousOn hp_cont_all).add hg.continuousOn
  have hint_all : IntervalIntegrable (fun s ↦ f s (p s)) volume (t₀ - 1) (t₁ + 1) :=
    ((uIcc_of_le hab1).symm ▸ hf_cont_on).intervalIntegrable
  have hmem_u : ∀ {s : ℝ}, s ∈ Icc (t₀ - 1) (t₁ + 1) → s ∈ uIcc (t₀ - 1) (t₁ + 1) := by
    intro s hs; rwa [uIcc_of_le hab1]
  have hp_fwd_all : ∀ t ∈ Icc (t₀ - 1) (t₁ + 1),
      p t = p (t₀ - 1) + ∫ s in (t₀ - 1)..t, f s (p s) := by
    intro t h
    have h0 := hp_int_eq1 (t₀ - 1) ⟨le_rfl, ha1⟩
    rcases le_total t t₁ with ht1 | ht1
    · have ht_sub := hp_int_eq1 t ⟨h.1, ht1⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u h)))
        (hint_all.mono_set (uIcc_subset_uIcc (hmem_u h) (hmem_u ⟨ha1, hb1⟩)))
      rw [h0, ht_sub, ← hadj]
      abel
    · have ht_sub := hp_int_eq2 t ⟨ht1, h.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u ⟨ha1, hb1⟩)))
        (hint_all.mono_set (uIcc_subset_uIcc (hmem_u ⟨ha1, hb1⟩) (hmem_u h)))
      rw [h0, ht_sub, ← hadj]
      abel
  have hτ_int : τ ∈ Ioo (t₀ - 1) (t₁ + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hF_deriv : HasDerivAt (fun t ↦ p (t₀ - 1) + ∫ s in (t₀ - 1)..t, f s (p s))
      (f τ (p τ)) τ := by
    have hcont_at : ContinuousAt (fun s ↦ f s (p s)) τ :=
      (hf_cont_on τ (Ioo_subset_Icc_self hτ_int)).continuousAt
        (Icc_mem_nhds hτ_int.1 hτ_int.2)
    have hstrong : StronglyMeasurableAtFilter (fun s ↦ f s (p s)) (𝓝 τ) volume :=
      ⟨Ioo (t₀ - 1) (t₁ + 1), Ioo_mem_nhds hτ_int.1 hτ_int.2,
        (hf_cont_on.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hint_τ : IntervalIntegrable (fun s ↦ f s (p s)) volume (t₀ - 1) τ :=
      hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem_u (Ioo_subset_Icc_self hτ_int)))
    simpa using (intervalIntegral.integral_hasDerivAt_right hint_τ hstrong hcont_at).const_add
      (p (t₀ - 1))
  refine hF_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ_int.1 hτ_int.2] with t ht_mem
  exact hp_fwd_all t (Ioo_subset_Icc_self ht_mem)

private lemma exists_const_forward_ode_sol_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (A : E →L[ℝ] E) (g : ℝ → E) (hg : Continuous g) (x₀ : E) :
    ∃ x : ℝ → E,
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt x (A (x τ) + g τ) τ) ∧
      x t₀ = x₀ := by
  let gRev : ℝ → E := fun s ↦ -g (t₀ + t₁ - s)
  have hgRev : Continuous gRev := (hg.comp (continuous_const.sub continuous_id)).neg
  obtain ⟨q, hq_deriv, hq_t1⟩ := exists_const_backward_ode_sol_Icc ht (-A) gRev hgRev x₀
  refine ⟨fun t ↦ q (t₀ + t₁ - t), fun τ hτ ↦ ?_, by simpa using hq_t1⟩
  have hτ' : t₀ + t₁ - τ ∈ Icc t₀ t₁ := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev : HasDerivAt (fun t : ℝ ↦ t₀ + t₁ - t) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub (t₀ + t₁)
  have hcomp := (hq_deriv (t₀ + t₁ - τ) hτ').scomp τ hrev
  refine hcomp.congr_deriv ?_
  simp only [gRev, neg_apply, smul_add, neg_one_smul, neg_neg, sub_sub_cancel]

private lemma nonneg_linear_of_nonneg_quadratic {a b : ℝ}
    (h : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ ε * a + ε ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  set ε : ℝ := min 1 (-a / (2 * (|b| + 1)))
  have hden : 0 < 2 * (|b| + 1) := by positivity
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hden)
  have hε_le_one : ε ≤ 1 := min_le_left 1 _
  have hε_le_div : ε ≤ -a / (2 * (|b| + 1)) := min_le_right 1 _
  have hquad := h ε hε_pos.le hε_le_one
  have hdiv : 0 ≤ a + ε * b := by
    have hmul : 0 ≤ ε * (a + ε * b) := by
      linarith [show ε * a + ε ^ 2 * b = ε * (a + ε * b) by ring]
    exact nonneg_of_mul_nonneg_right hmul hε_pos
  have hεb : ε * b ≤ -a / 2 := by
    have h1 : ε * b ≤ ε * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hε_pos.le
    have h2 : ε * |b| ≤ (-a / (2 * (|b| + 1))) * (|b| + 1) :=
      mul_le_mul hε_le_div (by linarith) (abs_nonneg b)
        (div_nonneg (neg_nonneg.mpr ha.le) hden.le)
    have hne : |b| + 1 ≠ 0 := by linarith [abs_nonneg b]
    have h3 : (-a / (2 * (|b| + 1))) * (|b| + 1) = -a / 2 := by field_simp [hne]
    linarith
  linarith

private lemma variational_integral_nonneg_of_isMinOn {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ u_max : ℝ}
    {x_star p : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (ht : t₀ ≤ t₁) (hQf : Q_f.IsSymm) (hQ : Q.IsSymm) (hR : R.PosDef)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁))
    (hu_star_cont : ContinuousOn u_star (Icc t₀ t₁))
    (hu_star_adm : ∀ τ ∈ Icc t₀ t₁, u_star τ ∈ admissibleBall n_u u_max)
    (hx_star_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt x_star (plantRHS A_p B_p lam u_max (x_star τ) (u_star τ)) τ)
    (hp_adj : IsAdjointSol Q_f Q A_p x_d t₀ t₁ x_star p)
    (hmin : ∀ (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)),
      x t₀ = x_star t₀ →
      (∀ τ ∈ Icc t₀ t₁, u τ ∈ admissibleBall n_u u_max) →
      ContinuousOn u (Icc t₀ t₁) →
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt x (plantRHS A_p B_p lam u_max (x τ) (u τ)) τ) →
      lqtCost Q_f Q R x_d t₀ t₁ x_star u_star ≤ lqtCost Q_f Q R x_d t₀ t₁ x u)
    {v : EuclideanSpace ℝ (Fin n_u)} (hv : v ∈ admissibleBall n_u u_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ)
    (hχ_bound : ∀ τ ∈ Icc t₀ t₁, 0 ≤ χ τ ∧ χ τ ≤ 1) :
    0 ≤ ∫ τ in t₀..t₁, χ τ *
      (2 * Optimization.weightedInner R (u_star τ) (v - u_star τ) +
        ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (v - u_star τ)⟫_ℝ) := by
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  let δu : ℝ → EuclideanSpace ℝ (Fin n_u) := fun τ ↦ χ τ • (v - u_star τ)
  have hδu_cont : ContinuousOn δu (Icc t₀ t₁) :=
    hχ_cont.continuousOn.smul (continuousOn_const.sub hu_star_cont)
  let δuE := extendIcc t₀ t₁ ht δu
  have hδuE_cont : Continuous δuE := continuous_extendIcc ht hδu_cont
  let B_eff := effInputMatrix B_p lam
  obtain ⟨δx, hδx_deriv, hδx_t0⟩ := exists_const_forward_ode_sol_Icc ht (matCLM A_p)
    (fun τ ↦ B_eff.toEuclideanLin (δuE τ))
    ((matCLM B_eff).continuous.comp hδuE_cont) 0
  have hδx_deriv' : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt δx (A_p.toEuclideanLin (δx τ) + B_eff.toEuclideanLin (δu τ)) τ := by
    intro τ hτ
    simpa only [matCLM_apply, δuE, extendIcc_of_mem ht δu hτ] using hδx_deriv τ hτ
  have hx_star_cont : ContinuousOn x_star (Icc t₀ t₁) :=
    fun τ hτ ↦ (hx_star_deriv τ hτ).continuousAt.continuousWithinAt
  have hδx_cont : ContinuousOn δx (Icc t₀ t₁) :=
    fun τ hτ ↦ (hδx_deriv' τ hτ).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Icc t₀ t₁) :=
    fun τ hτ ↦ (hp_adj.1 τ hτ).continuousAt.continuousWithinAt
  let linInt : ℝ → ℝ := fun τ ↦
    2 * Optimization.weightedInner Q (x_star τ - x_d τ) (δx τ) +
      2 * Optimization.weightedInner R (u_star τ) (δu τ)
  let quadInt : ℝ → ℝ := fun τ ↦
    Optimization.weightedNormSq Q (δx τ) + Optimization.weightedNormSq R (δu τ)
  have hlin_cont : ContinuousOn linInt (Icc t₀ t₁) :=
    (continuousOn_const.mul ((hx_star_cont.sub hxd_cont).inner
      ((matCLM Q).continuous.comp_continuousOn hδx_cont))).add
      (continuousOn_const.mul (hu_star_cont.inner
        ((matCLM R).continuous.comp_continuousOn hδu_cont)))
  have hquad_cont : ContinuousOn quadInt (Icc t₀ t₁) :=
    (hδx_cont.inner ((matCLM Q).continuous.comp_continuousOn hδx_cont)).add
      (hδu_cont.inner ((matCLM R).continuous.comp_continuousOn hδu_cont))
  have hint_lin : IntervalIntegrable linInt volume t₀ t₁ :=
    ((uIcc_of_le ht).symm ▸ hlin_cont).intervalIntegrable
  have hint_quad : IntervalIntegrable quadInt volume t₀ t₁ :=
    ((uIcc_of_le ht).symm ▸ hquad_cont).intervalIntegrable
  let I₁ : ℝ := 2 * Optimization.weightedInner Q_f (x_star t₁ - x_d t₁) (δx t₁) +
    ∫ τ in t₀..t₁, linInt τ
  let I₂ : ℝ := Optimization.weightedNormSq Q_f (δx t₁) + ∫ τ in t₀..t₁, quadInt τ
  have hquad_nonneg : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ ε * I₁ + ε ^ 2 * I₂ := by
    intro ε hε0 hε1
    let u_ε : ℝ → EuclideanSpace ℝ (Fin n_u) := fun τ ↦ u_star τ + ε • δu τ
    let x_ε : ℝ → EuclideanSpace ℝ (Fin n_x) := fun τ ↦ x_star τ + ε • δx τ
    have hxε_t0 : x_ε t₀ = x_star t₀ := by simp [x_ε, hδx_t0]
    have huε_adm : ∀ τ ∈ Icc t₀ t₁, u_ε τ ∈ admissibleBall n_u u_max := by
      intro τ hτ
      have hχ := hχ_bound τ hτ
      have hconv : u_ε τ = (1 - ε * χ τ) • u_star τ + (ε * χ τ) • v := by
        simp only [u_ε, δu, smul_smul]; module
      rw [hconv]
      exact convex_admissibleBall n_u u_max (hu_star_adm τ hτ) hv
        (by nlinarith) (mul_nonneg hε0 hχ.1) (by ring)
    have huε_cont : ContinuousOn u_ε (Icc t₀ t₁) :=
      hu_star_cont.add (hδu_cont.const_smul ε)
    have hxε_deriv : ∀ τ ∈ Icc t₀ t₁,
        HasDerivAt x_ε (plantRHS A_p B_p lam u_max (x_ε τ) (u_ε τ)) τ := by
      intro τ hτ
      have hx_lin : HasDerivAt x_star (linearPlantRHS A_p B_p lam (x_star τ) (u_star τ)) τ := by
        have h := hx_star_deriv τ hτ
        rwa [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x_star τ)
          (hu_star_adm τ hτ)] at h
      have hsum := hx_lin.add ((hδx_deriv' τ hτ).const_smul ε)
      rw [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x_ε τ) (huε_adm τ hτ)]
      convert hsum using 1
      simp only [linearPlantRHS_def, x_ε, u_ε, B_eff, map_add, map_smul, smul_add]
      abel
    have hle := hmin x_ε u_ε hxε_t0 huε_adm huε_cont hxε_deriv
    have hdiff_term : terminalCost Q_f (x_d t₁) (x_ε t₁) - terminalCost Q_f (x_d t₁) (x_star t₁) =
        ε * (2 * Optimization.weightedInner Q_f (x_star t₁ - x_d t₁) (δx t₁)) +
          ε ^ 2 * Optimization.weightedNormSq Q_f (δx t₁) := by
      simp only [terminalCost_def, x_ε]
      rw [show x_star t₁ + ε • δx t₁ - x_d t₁ = (x_star t₁ - x_d t₁) + ε • δx t₁ by abel,
        Optimization.weightedNormSq_add_eq hQf.eq, Optimization.weightedInner_smul_right,
        Optimization.weightedNormSq_smul]
      ring
    have hstage_eps_cont : ContinuousOn (fun τ ↦ stageCost Q R x_d (x_ε τ) (u_ε τ) τ)
        (Icc t₀ t₁) := by
      have hxε_cont : ContinuousOn x_ε (Icc t₀ t₁) :=
        fun τ hτ ↦ (hxε_deriv τ hτ).continuousAt.continuousWithinAt
      exact ((hxε_cont.sub hxd_cont).inner
        ((matCLM Q).continuous.comp_continuousOn (hxε_cont.sub hxd_cont))).add
        (huε_cont.inner ((matCLM R).continuous.comp_continuousOn huε_cont))
    have hstage_star_cont : ContinuousOn (fun τ ↦ stageCost Q R x_d (x_star τ) (u_star τ) τ)
        (Icc t₀ t₁) :=
      ((hx_star_cont.sub hxd_cont).inner
        ((matCLM Q).continuous.comp_continuousOn (hx_star_cont.sub hxd_cont))).add
        (hu_star_cont.inner ((matCLM R).continuous.comp_continuousOn hu_star_cont))
    have hint_eps : IntervalIntegrable (fun τ ↦ stageCost Q R x_d (x_ε τ) (u_ε τ) τ) volume t₀ t₁ :=
      ((uIcc_of_le ht).symm ▸ hstage_eps_cont).intervalIntegrable
    have hint_star : IntervalIntegrable (fun τ ↦ stageCost Q R x_d (x_star τ) (u_star τ) τ)
        volume t₀ t₁ :=
      ((uIcc_of_le ht).symm ▸ hstage_star_cont).intervalIntegrable
    have hstage_diff : ∀ τ : ℝ,
        stageCost Q R x_d (x_ε τ) (u_ε τ) τ - stageCost Q R x_d (x_star τ) (u_star τ) τ =
          ε * linInt τ + ε ^ 2 * quadInt τ := fun τ ↦ by
      simp only [stageCost_def, x_ε, u_ε, linInt, quadInt]
      rw [show x_star τ + ε • δx τ - x_d τ = (x_star τ - x_d τ) + ε • δx τ by abel,
        Optimization.weightedNormSq_add_eq hQ.eq, Optimization.weightedNormSq_add_eq hR_sym,
        Optimization.weightedInner_smul_right, Optimization.weightedInner_smul_right,
        Optimization.weightedNormSq_smul, Optimization.weightedNormSq_smul]
      ring
    have hint_diff : (∫ τ in t₀..t₁, stageCost Q R x_d (x_ε τ) (u_ε τ) τ) -
        (∫ τ in t₀..t₁, stageCost Q R x_d (x_star τ) (u_star τ) τ) =
        ε * (∫ τ in t₀..t₁, linInt τ) + ε ^ 2 * (∫ τ in t₀..t₁, quadInt τ) := by
      rw [← intervalIntegral.integral_sub hint_eps hint_star]
      simp_rw [hstage_diff]
      rw [intervalIntegral.integral_add (hint_lin.const_mul ε) (hint_quad.const_mul (ε ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [lqtCost_def, lqtCost_def] at hle
    have hJdiff : lqtCost Q_f Q R x_d t₀ t₁ x_ε u_ε -
        lqtCost Q_f Q R x_d t₀ t₁ x_star u_star = ε * I₁ + ε ^ 2 * I₂ := by
      rw [lqtCost_def, lqtCost_def]
      dsimp only [I₁, I₂]
      linarith [hdiff_term, hint_diff]
    linarith [show 0 ≤ lqtCost Q_f Q R x_d t₀ t₁ x_ε u_ε -
      lqtCost Q_f Q R x_d t₀ t₁ x_star u_star from sub_nonneg.mpr hle]
  have hI1_nonneg : 0 ≤ I₁ := nonneg_linear_of_nonneg_quadratic hquad_nonneg
  let dφ : ℝ → ℝ := fun τ ↦
    ⟪p τ, B_eff.toEuclideanLin (δu τ)⟫_ℝ -
      2 * Optimization.weightedInner Q (x_star τ - x_d τ) (δx τ)
  have hφ_deriv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun s ↦ ⟪p s, δx s⟫_ℝ) (dφ τ) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    convert (hp_adj.1 τ hτ).inner ℝ (hδx_deriv' τ hτ) using 1
    have hAp_cancel :
        ⟪-A_pᵀ.toEuclideanLin (p τ), δx τ⟫_ℝ + ⟪p τ, A_p.toEuclideanLin (δx τ)⟫_ℝ = 0 := by
      rw [inner_neg_left, inner_toEuclideanLin_left, Matrix.transpose_transpose]; ring
    have hQ_eq :
        ⟪(2 : ℝ) • Q.toEuclideanLin (x_star τ - x_d τ), δx τ⟫_ℝ =
          2 * Optimization.weightedInner Q (x_star τ - x_d τ) (δx τ) := by
      rw [real_inner_smul_left, Optimization.weightedInner_def]
      congr 1
      rw [inner_toEuclideanLin_left, hQ.eq, real_inner_comm]
    rw [inner_add_right, inner_sub_left, hQ_eq]
    dsimp only [dφ]
    linarith
  have hdφ_cont : ContinuousOn dφ (Icc t₀ t₁) :=
    (hp_cont.inner ((matCLM B_eff).continuous.comp_continuousOn hδu_cont)).sub
      (continuousOn_const.mul ((hx_star_cont.sub hxd_cont).inner
        ((matCLM Q).continuous.comp_continuousOn hδx_cont)))
  have hint_dφ : IntervalIntegrable dφ volume t₀ t₁ :=
    ((uIcc_of_le ht).symm ▸ hdφ_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint_dφ
  have hφ0 : ⟪p t₀, δx t₀⟫_ℝ = 0 := by rw [hδx_t0, inner_zero_right]
  have hφ1 : ⟪p t₁, δx t₁⟫_ℝ = 2 * Optimization.weightedInner Q_f (x_star t₁ - x_d t₁) (δx t₁) := by
    rw [hp_adj.2, real_inner_smul_left, Optimization.weightedInner_def]
    congr 1
    rw [inner_toEuclideanLin_left, hQf.eq, real_inner_comm]
  have hI1_eq : I₁ = ∫ τ in t₀..t₁, χ τ *
      (2 * Optimization.weightedInner R (u_star τ) (v - u_star τ) +
        ⟪p τ, B_eff.toEuclideanLin (v - u_star τ)⟫_ℝ) := by
    have hsum_int : (∫ τ in t₀..t₁, dφ τ) + (∫ τ in t₀..t₁, linInt τ) =
        ∫ τ in t₀..t₁, (dφ τ + linInt τ) :=
      (intervalIntegral.integral_add hint_dφ hint_lin).symm
    have hpt_eq : ∀ τ : ℝ, dφ τ + linInt τ = χ τ *
        (2 * Optimization.weightedInner R (u_star τ) (v - u_star τ) +
          ⟪p τ, B_eff.toEuclideanLin (v - u_star τ)⟫_ℝ) := fun τ ↦ by
      dsimp only [dφ, linInt, δu]
      rw [Optimization.weightedInner_smul_right, map_smul, real_inner_smul_right]
      ring
    dsimp only [I₁]
    rw [← hφ1, ← sub_zero ⟪p t₁, δx t₁⟫_ℝ, ← hφ0, ← hftc, hsum_int]
    exact intervalIntegral.integral_congr fun τ _ ↦ hpt_eq τ
  rw [← hI1_eq]
  exact hI1_nonneg

private lemma pointwise_nonneg_of_tent_integral_nonneg {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hint : ∀ {χ : ℝ → ℝ}, Continuous χ → (∀ τ ∈ Icc t₀ t₁, 0 ≤ χ τ ∧ χ τ ≤ 1) →
      0 ≤ ∫ τ in t₀..t₁, χ τ * g τ) :
    ∀ τ ∈ Icc t₀ t₁, 0 ≤ g τ := by
  have hIoo : ∀ τ₀ ∈ Ioo t₀ t₁, 0 ≤ g τ₀ := by
    intro τ₀ hτ₀
    by_contra hneg
    push Not at hneg
    have hcontAt : ContinuousAt g τ₀ :=
      (hg_cont τ₀ (Ioo_subset_Icc_self hτ₀)).continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcontAt (-g τ₀ / 2) (by linarith)
    let δ : ℝ := min (min (τ₀ - t₀) (t₁ - τ₀)) (r / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hτ₀.1) (sub_pos.mpr hτ₀.2)) (by linarith)
    have hδ_r : δ < r := (min_le_right _ _).trans_lt (by linarith)
    have ht₀_le : t₀ ≤ τ₀ - δ / 2 := by
      have : δ ≤ τ₀ - t₀ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have ht₁_ge : τ₀ + δ / 2 ≤ t₁ := by
      have : δ ≤ t₁ - τ₀ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    let χ : ℝ → ℝ := fun τ ↦ max 0 (1 - |τ - τ₀| / δ)
    have hχ_cont : Continuous χ :=
      continuous_const.max
        (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const δ))
    have hχ_bound : ∀ τ ∈ Icc t₀ t₁, 0 ≤ χ τ ∧ χ τ ≤ 1 := fun τ _ ↦ by
      refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
      have hdiv_nn : 0 ≤ |τ - τ₀| / δ := div_nonneg (abs_nonneg _) hδ_pos.le
      linarith
    have hnonneg := hint hχ_cont hχ_bound
    have hχg_cont : ContinuousOn (fun τ ↦ χ τ * g τ) (Icc t₀ t₁) :=
      hχ_cont.continuousOn.mul hg_cont
    have hint_all : IntervalIntegrable (fun τ ↦ χ τ * g τ) volume t₀ t₁ :=
      ((uIcc_of_le ht.le).symm ▸ hχg_cont).intervalIntegrable
    have hle_mid : τ₀ - δ / 2 ≤ τ₀ + δ / 2 := by linarith
    have hint1 : IntervalIntegrable (fun τ ↦ χ τ * g τ) volume t₀ (τ₀ - δ / 2) :=
      hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (uIcc_of_le ht.le ▸ ⟨ht₀_le, hle_mid.trans ht₁_ge⟩))
    have hint2 : IntervalIntegrable (fun τ ↦ χ τ * g τ) volume (τ₀ - δ / 2) (τ₀ + δ / 2) :=
      hint_all.mono_set (uIcc_subset_uIcc
        (uIcc_of_le ht.le ▸ ⟨ht₀_le, hle_mid.trans ht₁_ge⟩)
        (uIcc_of_le ht.le ▸ ⟨ht₀_le.trans hle_mid, ht₁_ge⟩))
    have hint3 : IntervalIntegrable (fun τ ↦ χ τ * g τ) volume (τ₀ + δ / 2) t₁ :=
      hint_all.mono_set (uIcc_subset_uIcc
        (uIcc_of_le ht.le ▸ ⟨ht₀_le.trans hle_mid, ht₁_ge⟩) right_mem_uIcc)
    have hsplit : (∫ τ in t₀..t₁, χ τ * g τ) =
        (∫ τ in t₀..(τ₀ - δ / 2), χ τ * g τ) +
        (∫ τ in (τ₀ - δ / 2)..(τ₀ + δ / 2), χ τ * g τ) +
        (∫ τ in (τ₀ + δ / 2)..t₁, χ τ * g τ) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have h123 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
      linarith
    have hpt_nonpos : ∀ τ ∈ Icc t₀ t₁, χ τ * g τ ≤ 0 := by
      intro τ hτ
      by_cases hlt : |τ - τ₀| < δ
      · have hg_lt : g τ < g τ₀ / 2 := by
          have hdist := hr_ball (show dist τ τ₀ < r from by
            simpa only [Real.dist_eq] using hlt.trans hδ_r)
          rw [Real.dist_eq] at hdist
          linarith [abs_lt.mp hdist]
        exact mul_nonpos_of_nonneg_of_nonpos (hχ_bound τ hτ).1 (by linarith)
      · have hle1 : 1 ≤ |τ - τ₀| / δ := (one_le_div hδ_pos).mpr (not_lt.mp hlt)
        have hχ0 : χ τ = 0 := max_eq_left (sub_nonpos.mpr hle1)
        rw [hχ0, zero_mul]
    have hi1 : (∫ τ in t₀..(τ₀ - δ / 2), χ τ * g τ) ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := t₀) (b := τ₀ - δ / 2)]
      exact intervalIntegral.integral_mono_on ht₀_le hint1 intervalIntegrable_const
        fun τ hτ ↦ hpt_nonpos τ ⟨hτ.1, hτ.2.trans (hle_mid.trans ht₁_ge)⟩
    have hi3 : (∫ τ in (τ₀ + δ / 2)..t₁, χ τ * g τ) ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := τ₀ + δ / 2) (b := t₁)]
      exact intervalIntegral.integral_mono_on ht₁_ge hint3 intervalIntegrable_const
        fun τ hτ ↦ hpt_nonpos τ ⟨(ht₀_le.trans hle_mid).trans hτ.1, hτ.2⟩
    have hi2 : (∫ τ in (τ₀ - δ / 2)..(τ₀ + δ / 2), χ τ * g τ) ≤ δ * (g τ₀ / 4) := by
      have hmid_le : ∀ τ ∈ Icc (τ₀ - δ / 2) (τ₀ + δ / 2), χ τ * g τ ≤ g τ₀ / 4 := by
        intro τ hτ
        have habs : |τ - τ₀| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hχ_ge : (1 / 2 : ℝ) ≤ χ τ := by
          have hdiv_le : |τ - τ₀| / δ ≤ 1 / 2 := by
            rw [div_le_iff₀ hδ_pos]; linarith
          exact le_trans (by linarith) (le_max_right 0 (1 - |τ - τ₀| / δ))
        have hg_lt : g τ < g τ₀ / 2 := by
          have hdist := hr_ball (show dist τ τ₀ < r from by
            rw [Real.dist_eq]; linarith)
          rw [Real.dist_eq] at hdist
          linarith [abs_lt.mp hdist]
        calc χ τ * g τ ≤ (1 / 2 : ℝ) * g τ := by nlinarith
          _ ≤ (1 / 2 : ℝ) * (g τ₀ / 2) := by linarith
          _ = g τ₀ / 4 := by ring
      have hmono := intervalIntegral.integral_mono_on hle_mid hint2
        (intervalIntegrable_const (c := g τ₀ / 4)) hmid_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith [show (τ₀ + δ / 2 - (τ₀ - δ / 2)) * (g τ₀ / 4) = δ * (g τ₀ / 4) by ring]
    have hneg_int : δ * (g τ₀ / 4) < 0 := mul_neg_of_pos_of_neg hδ_pos (by linarith)
    linarith
  intro τ hτ
  have hmem_clos : τ ∈ closure (Ioo t₀ t₁) := closure_Ioo ht.ne ▸ hτ
  have : NeBot (𝓝[Ioo t₀ t₁] τ) := mem_closure_iff_nhdsWithin_neBot.mp hmem_clos
  have htend : Tendsto g (𝓝[Ioo t₀ t₁] τ) (𝓝 (g τ)) :=
    (hg_cont τ hτ).tendsto.mono_left (nhdsWithin_mono τ Ioo_subset_Icc_self)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hIoo s hs)

end Helpers

/-- **Pontryagin Maximum Principle necessity for input-constrained LQT (`Theorem 1`)**:
on a non-degenerate horizon `t₀ < t₁`, if `(x*, u*)` minimizes `lqtCost` among all continuous
admissible controls on `Set.Icc t₀ t₁` with `x t₀ = x* t₀`, then there exists an adjoint trajectory
`p` solving `IsAdjointSol Q_f Q A_p x_d t₀ t₁ x* p` such that `u*(τ)` equals the `R`-weighted
metric projection `Optimization.weightedProj (admissibleBall n_u u_max) R`
`(pmpUnconstrainedControl R B_p lam (p τ))` at every `τ ∈ Set.Icc t₀ t₁`. -/
theorem isAdjointSol_and_weightedProj_of_isMinOn_lqtCost {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ u_max : ℝ}
    {x_star : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (ht : t₀ < t₁) (hu_max : 0 ≤ u_max)
    (hQf : Q_f.IsSymm) (hQ : Q.IsSymm) (hR : R.PosDef)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁))
    (hu_star_cont : ContinuousOn u_star (Icc t₀ t₁))
    (hu_star_adm : ∀ τ ∈ Icc t₀ t₁, u_star τ ∈ admissibleBall n_u u_max)
    (hx_star_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt x_star (plantRHS A_p B_p lam u_max (x_star τ) (u_star τ)) τ)
    (hmin : ∀ (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)),
      x t₀ = x_star t₀ →
      (∀ τ ∈ Icc t₀ t₁, u τ ∈ admissibleBall n_u u_max) →
      ContinuousOn u (Icc t₀ t₁) →
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt x (plantRHS A_p B_p lam u_max (x τ) (u τ)) τ) →
      lqtCost Q_f Q R x_d t₀ t₁ x_star u_star ≤ lqtCost Q_f Q R x_d t₀ t₁ x u) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin n_x),
      IsAdjointSol Q_f Q A_p x_d t₀ t₁ x_star p ∧
      ∀ τ ∈ Icc t₀ t₁,
        u_star τ = Optimization.weightedProj (admissibleBall n_u u_max) R
          (pmpUnconstrainedControl R B_p lam (p τ)) := by
  have hx_star_cont : ContinuousOn x_star (Icc t₀ t₁) :=
    fun τ hτ ↦ (hx_star_deriv τ hτ).continuousAt.continuousWithinAt
  let gAdj : ℝ → EuclideanSpace ℝ (Fin n_x) := fun τ ↦
    -((2 : ℝ) • Q.toEuclideanLin
      (extendIcc t₀ t₁ ht.le x_star τ - extendIcc t₀ t₁ ht.le x_d τ))
  have hgAdj_cont : Continuous gAdj :=
    (((matCLM Q).continuous.comp
      ((continuous_extendIcc ht.le hx_star_cont).sub
        (continuous_extendIcc ht.le hxd_cont))).const_smul (2 : ℝ)).neg
  obtain ⟨p, hp_deriv, hp_t1⟩ := exists_const_backward_ode_sol_Icc ht.le (-(matCLM A_pᵀ))
    gAdj hgAdj_cont ((2 : ℝ) • Q_f.toEuclideanLin (x_star t₁ - x_d t₁))
  have hp_adj : IsAdjointSol Q_f Q A_p x_d t₀ t₁ x_star p := by
    rw [isAdjointSol_iff]
    refine ⟨fun τ hτ ↦ ?_, hp_t1⟩
    have hd := hp_deriv τ hτ
    simpa only [neg_apply, matCLM_apply, gAdj,
      extendIcc_of_mem ht.le x_star hτ, extendIcc_of_mem ht.le x_d hτ, sub_eq_add_neg] using hd
  have hp_cont : ContinuousOn p (Icc t₀ t₁) :=
    fun τ hτ ↦ (hp_adj.1 τ hτ).continuousAt.continuousWithinAt
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  refine ⟨p, hp_adj, fun τ hτ ↦ ?_⟩
  rw [Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu_max)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) hR]
  refine ⟨hu_star_adm τ hτ, fun v hv ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦
    2 * Optimization.weightedInner R (u_star s) (v - u_star s) +
      ⟪p s, (effInputMatrix B_p lam).toEuclideanLin (v - u_star s)⟫_ℝ
  have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
    (continuousOn_const.mul (hu_star_cont.inner
      ((matCLM R).continuous.comp_continuousOn (continuousOn_const.sub hu_star_cont)))).add
      (hp_cont.inner ((matCLM (effInputMatrix B_p lam)).continuous.comp_continuousOn
        (continuousOn_const.sub hu_star_cont)))
  have hg_nonneg := pointwise_nonneg_of_tent_integral_nonneg ht hg_cont
    (fun hχ_cont hχ_bound ↦ variational_integral_nonneg_of_isMinOn ht.le hQf hQ hR
      hxd_cont hu_star_cont hu_star_adm hx_star_deriv hp_adj hmin hv hχ_cont hχ_bound) τ hτ
  have hcross : Optimization.weightedInner R (pmpUnconstrainedControl R B_p lam (p τ))
      (v - u_star τ) =
      -(1 / 2 : ℝ) * ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (v - u_star τ)⟫_ℝ := by
    rw [Optimization.weightedInner_symm hR_sym, pmpUnconstrainedControl_def,
      Optimization.weightedInner_neg_right, Optimization.weightedInner_smul_right,
      toEuclideanLin_mul_apply, Optimization.weightedInner_inv_cancel_right hR_unit,
      ← inner_toEuclideanLin_left, real_inner_comm]
    ring
  have hrel : g τ =
      -2 * Optimization.weightedInner R
        (pmpUnconstrainedControl R B_p lam (p τ) - u_star τ) (v - u_star τ) := by
    rw [Optimization.weightedInner_sub_left, hcross]
    dsimp only [g]
    ring
  linarith

/-- Sharpness witness for the strict horizon assumption `t₀ < t₁`: on the degenerate horizon
`t₀ = t₁ = 0`, `lqtCost` reduces to `terminalCost` alone and is independent of the control input
`u(0)`, so `(x*, u*)` with `x* ≡ !₂[1]` and `u* ≡ 0` minimizes `lqtCost` on `[0, 0]`, yet
`u* 0 ≠ weightedProj (admissibleBall 1 1) 1 (pmpUnconstrainedControl 1 1 ![1] (p 0))` for every
adjoint solution `p`. -/
theorem not_weightedProj_of_isMinOn_lqtCost_degenerate_horizon :
    let Q_f : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![1]
    let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[(1 : ℝ)]
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    Q_f.IsSymm ∧ Q.IsSymm ∧ R.PosDef ∧
      ContinuousOn x_d (Icc (0 : ℝ) 0) ∧
      ContinuousOn u_star (Icc (0 : ℝ) 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) 0, u_star τ ∈ admissibleBall 1 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 0,
        HasDerivAt x_star (plantRHS A_p B_p lam 1 (x_star τ) (u_star τ)) τ) ∧
      (∀ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (u : ℝ → EuclideanSpace ℝ (Fin 1)),
        x 0 = x_star 0 →
        (∀ τ ∈ Icc (0 : ℝ) 0, u τ ∈ admissibleBall 1 1) →
        ContinuousOn u (Icc (0 : ℝ) 0) →
        (∀ τ ∈ Icc (0 : ℝ) 0, HasDerivAt x (plantRHS A_p B_p lam 1 (x τ) (u τ)) τ) →
        lqtCost Q_f Q R x_d 0 0 x_star u_star ≤ lqtCost Q_f Q R x_d 0 0 x u) ∧
      ∀ p : ℝ → EuclideanSpace ℝ (Fin 1),
        IsAdjointSol Q_f Q A_p x_d 0 0 x_star p →
        u_star 0 ≠ Optimization.weightedProj (admissibleBall 1 1) R
          (pmpUnconstrainedControl R B_p lam (p 0)) := by
  intro Q_f Q R A_p B_p lam x_d x_star u_star
  refine ⟨by simp [Q_f, Matrix.IsSymm], by simp [Q, Matrix.IsSymm], Matrix.PosDef.one,
    continuousOn_const, continuousOn_const, fun τ _ ↦ by simp [u_star, mem_admissibleBall_iff],
    fun τ _ ↦ ?_, fun x u hx0 _ _ _ ↦ ?_, fun p hp heq ↦ ?_⟩
  · have hzero : plantRHS A_p B_p lam 1 (x_star τ) (u_star τ) = 0 := by
      rw [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x_star τ)
        (by simp [u_star, mem_admissibleBall_iff])]
      simp [linearPlantRHS_def, A_p, u_star]
    rw [hzero]
    exact hasDerivAt_const τ (!₂[(1 : ℝ)])
  · simp only [lqtCost_def, intervalIntegral.integral_same, add_zero, hx0, le_rfl]
  · have hp0 : p 0 = (2 : ℝ) • !₂[(1 : ℝ)] := by
      simpa [Q_f, x_star, x_d] using hp.2
    have huc : pmpUnconstrainedControl R B_p lam (p 0) = -!₂[(1 : ℝ)] := by
      ext i; fin_cases i
      simp [pmpUnconstrainedControl_def, hp0, R, effInputMatrix_def, B_p, lam,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hmem : (-!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ admissibleBall 1 1 := by
      rw [mem_admissibleBall_iff, norm_neg, EuclideanSpace.norm_eq]
      simp
    rw [huc, Optimization.weightedProj_eq_self hmem] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [u_star] at h0

end Papers.arxiv_2303_06221
