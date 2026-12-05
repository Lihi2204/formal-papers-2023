module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v1), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13093.LyapunovStability

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Small-Learning-Rate Stability at Positive-Definite Expected Hessians

Formalization of Section 4.4, Eqs. (13)--(14) (`version5_arxiv.tex:298-305`) of Ziyin, Li,
Galanti, and Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v1`):

- `Papers.arxiv_2303_13093.maximalLyapunovExponent_neg_of_posDef_expectation_small_lr`:
  for an i.i.d. bounded sequence of symmetric random Hessians $\hat{H}_t$ whose expectation
  $H = \mathbb{E}[\hat{H}_0]$ satisfies $\langle v, H v \rangle \ge \mu_0 \|v\|^2$ ($\mu_0 > 0$),
  there exists $\lambda_0 > 0$ such that for every $0 < \lambda < \lambda_0$, the maximal Lyapunov
  exponent $\Lambda$ of $A_t = I - \lambda \hat{H}_t$ is strictly negative and linearized SGD is
  probabilistically stable at $\theta^*$ for every initialization $\theta_0 \in E$.
- `Papers.arxiv_2303_13093.exists_posDef_small_lr_witness`: unconditional non-degenerate
  joint-hypothesis witness on $E = \mathbb{R}$ under `bernoulliProductMeasure`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

/-! ### 1. Measurability and Product-Law Helpers -/

section ProductLawHelpers

variable {Ω E : Type*}

private lemma measurable_ringInverse_clm [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] :
    Measurable (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) := by
  classical
  let U : Set (E →L[ℝ] E) := Set.range (Units.val : (E →L[ℝ] E)ˣ → (E →L[ℝ] E))
  have hopen : IsOpen U := (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpen_range
  have hcont : ContinuousOn (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U := by
    rw [continuousOn_iff]; intro x hx V hV hfxV; rcases hx with ⟨u, rfl⟩
    let invVal : (E →L[ℝ] E)ˣ → (E →L[ℝ] E) := fun w ↦ ((w⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
    have hinv_cont : Continuous invVal :=
      MulOpposite.continuous_unop.comp (continuous_snd.comp Units.continuous_embedProduct)
    refine ⟨Units.val '' (invVal ⁻¹' V),
      (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpenMap _ (hinv_cont.isOpen_preimage V hV),
      ⟨u, ?_, rfl⟩, ?_⟩
    · change invVal u ∈ V; dsimp only [invVal]; rw [← Ring.inverse_unit u]; exact hfxV
    · rintro y ⟨⟨w, hwS, rfl⟩, _⟩; change Ring.inverse (w : E →L[ℝ] E) ∈ V
      rw [Ring.inverse_unit w]; exact hwS
  have hp : (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) =
      U.piecewise (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) 0 := by
    ext x : 1; by_cases hx : x ∈ U
    · simp [Set.piecewise, hx]
    · simp only [Set.piecewise, hx, ↓reduceIte, Pi.zero_apply]; exact Ring.inverse_non_unit x hx
  rw [hp]; exact hcont.measurable_piecewise continuousOn_const hopen.measurableSet

private lemma measurable_coe_symm_of_measurable_coe [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) :
    Measurable (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) := by
  have heq : (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) =
      Ring.inverse ∘ (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)) := by
    ext e : 1; change (e.symm : E →L[ℝ] E) = Ring.inverse (e : E →L[ℝ] E)
    have hunit : (e.toUnit : E →L[ℝ] E) = (e : E →L[ℝ] E) := rfl
    have hinv : ((e.toUnit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = (e.symm : E →L[ℝ] E) := rfl
    rw [← hunit, Ring.inverse_unit, hinv]
  rw [heq]; exact measurable_ringInverse_clm.comp hcoe_meas

private lemma pathLaw_eq_infinitePi_const [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E ≃L[ℝ] E)]
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P) :
    TauCeti.Probability.pathLaw P A = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦ (hident n).aemeasurable_fst
  rw [TauCeti.Probability.pathLaw_def, hindep.map_fun_eq_infinitePi_map₀' hA_meas]
  congr 1; ext n : 1; exact (hident n).map_eq

private lemma integrable_log_norm_op_coord0 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableSpace (E ≃L[ℝ] E)]
    {φ : (E ≃L[ℝ] E) → (E →L[ℝ] E)} (hφ : Measurable φ)
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P)
    (hint : Integrable (fun ω ↦ Real.log ‖φ (A 0 ω)‖) P) :
    Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖φ (x 0)‖)
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hsm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖φ e‖) :=
    (Real.measurable_log.comp hφ.stronglyMeasurable.norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun e : E ≃L[ℝ] E ↦ Real.log ‖φ e‖) (P.map (A 0)) :=
    (integrable_map_measure hsm.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint
  have hmap0 :
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))).map (fun x : ℕ → E ≃L[ℝ] E ↦ x 0) =
        P.map (A 0) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map (A 0)) 0
  rw [← hmap0] at hint_Q
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp hint_Q

end ProductLawHelpers

/-! ### 2. Small-Learning-Rate Stability at Positive-Definite Expected Hessians (Eqs. (13)--(14)) -/

section SmallLearningRateStability

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {mCLM : MeasurableSpace (E →L[ℝ] E)}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E] mCLM in
private lemma symmetric_opNorm_le_of_abs_inner_self_le
    {T : E →L[ℝ] E} (hsymm : ∀ u v : E, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hquad : ∀ w : E, abs (⟪w, T w⟫_ℝ) ≤ C * ‖w‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC_nonneg fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u' : E := ‖u‖⁻¹ • u
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_pos.ne']
    have h4' : 4 * ‖T u'‖ ≤ 2 * C * (1 + ‖u'‖ ^ 2) := by
      set v' : E := ‖T u'‖⁻¹ • T u'
      by_cases hTu' : T u' = 0
      · simp only [hTu', norm_zero, mul_zero]; positivity
      · have hv'_norm : ‖v'‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTu')]
        have hinner' : ⟪v', T u'⟫_ℝ = ‖T u'‖ := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTu'), one_mul]
        have hpol' : 4 * ⟪v', T u'⟫_ℝ =
            ⟪v' + u', T (v' + u')⟫_ℝ - ⟪v' - u', T (v' - u')⟫_ℝ := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right]
          rw [← hsymm u' v', real_inner_comm (T u') v']; ring
        have hpar' : ‖v' + u'‖ ^ 2 + ‖v' - u'‖ ^ 2 = 2 * (‖v'‖ ^ 2 + ‖u'‖ ^ 2) := by
          linarith [norm_add_sq_real v' u', norm_sub_sq_real v' u']
        calc
          4 * ‖T u'‖ = 4 * ⟪v', T u'⟫_ℝ := by rw [hinner']
          _ ≤ abs (⟪v' + u', T (v' + u')⟫_ℝ) + abs (⟪v' - u', T (v' - u')⟫_ℝ) := by
            rw [hpol']
            linarith [le_abs_self (⟪v' + u', T (v' + u')⟫_ℝ - ⟪v' - u', T (v' - u')⟫_ℝ),
              abs_sub (⟪v' + u', T (v' + u')⟫_ℝ) (⟪v' - u', T (v' - u')⟫_ℝ)]
          _ ≤ C * ‖v' + u'‖ ^ 2 + C * ‖v' - u'‖ ^ 2 :=
            add_le_add (hquad (v' + u')) (hquad (v' - u'))
          _ = 2 * C * (1 + ‖u'‖ ^ 2) := by
            linear_combination C * hpar' + 2 * C * (hv'_norm ▸ rfl : ‖v'‖ ^ 2 = 1 ^ 2)
    rw [hu'_norm, one_pow] at h4'
    have hTu'_le : ‖T u'‖ ≤ C := by linarith
    have hTu_eq : ‖T u‖ = ‖u‖ * ‖T u'‖ := by
      have h : u = ‖u‖ • u' := by simp only [u', smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      conv_lhs => rw [h, map_smul, norm_smul, Real.norm_eq_abs, abs_norm]
    rw [hTu_eq, mul_comm]; exact mul_le_mul_of_nonneg_right hTu'_le (norm_nonneg u)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E] mCLM in
private lemma norm_stepCocycle_sub_linear_le {A : ℕ → Ω → E ≃L[ℝ] E}
    {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    {ω : Ω} {k : ℕ} (hk_small : (k : ℝ) * (lam * M) ≤ 1)
    (hbound : ∀ j < k, ‖H_hat j ω‖ ≤ M) :
    ‖stepCocycle A k ω -
      (ContinuousLinearMap.id ℝ E - lam • ∑ j ∈ Finset.range k, H_hat j ω)‖ ≤
      (k : ℝ) ^ 2 * (lam * M) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_small : (m : ℝ) * (lam * M) ≤ 1 := by
      have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      exact (mul_le_mul_of_nonneg_right this (mul_nonneg hlam hM)).trans hk_small
    have hbound_m : ∀ j < m, ‖H_hat j ω‖ ≤ M := fun j hj ↦ hbound j (Nat.lt_succ_of_lt hj)
    have hHm : ‖H_hat m ω‖ ≤ M := hbound m (Nat.lt_succ_self m)
    set S_m := ∑ j ∈ Finset.range m, H_hat j ω
    set R_m := stepCocycle A m ω - (ContinuousLinearMap.id ℝ E - lam • S_m)
    have hRm : ‖R_m‖ ≤ (m : ℝ) ^ 2 * (lam * M) ^ 2 := ih hm_small hbound_m
    have hSm : ‖S_m‖ ≤ (m : ℝ) * M :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
        hbound_m j (Finset.mem_range.mp hj)).trans_eq (by simp))
    have hdecomp :
        stepCocycle A (m + 1) ω -
          (ContinuousLinearMap.id ℝ E - lam • ∑ j ∈ Finset.range (m + 1), H_hat j ω) =
          R_m - lam • ((H_hat m ω).comp R_m) + (lam ^ 2) • ((H_hat m ω).comp S_m) := by
      have hFk : stepCocycle A m ω = ContinuousLinearMap.id ℝ E - lam • S_m + R_m := by simp [R_m]
      rw [stepCocycle_succ, hstep m ω, hFk, Finset.sum_range_succ]; ext v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
      module
    rw [hdecomp]
    have ht1 : ‖lam • ((H_hat m ω).comp R_m)‖ ≤ (m : ℝ) * (lam * M) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
      calc
        lam * ‖(H_hat m ω).comp R_m‖ ≤ lam * (‖H_hat m ω‖ * ‖R_m‖) :=
          mul_le_mul_of_nonneg_left ((H_hat m ω).opNorm_comp_le R_m) hlam
        _ ≤ lam * (M * ((m : ℝ) ^ 2 * (lam * M) ^ 2)) := by gcongr
        _ = ((m : ℝ) * ((m : ℝ) * (lam * M))) * (lam * M) ^ 2 := by ring
        _ ≤ ((m : ℝ) * 1) * (lam * M) ^ 2 := by gcongr
        _ = (m : ℝ) * (lam * M) ^ 2 := by ring
    have ht2 : ‖(lam ^ 2) • ((H_hat m ω).comp S_m)‖ ≤ (m : ℝ) * (lam * M) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)]
      calc
        lam ^ 2 * ‖(H_hat m ω).comp S_m‖ ≤ lam ^ 2 * (‖H_hat m ω‖ * ‖S_m‖) :=
          mul_le_mul_of_nonneg_left ((H_hat m ω).opNorm_comp_le S_m) (sq_nonneg lam)
        _ ≤ lam ^ 2 * (M * ((m : ℝ) * M)) := by gcongr
        _ = (m : ℝ) * (lam * M) ^ 2 := by ring
    calc
      ‖R_m - lam • ((H_hat m ω).comp R_m) + (lam ^ 2) • ((H_hat m ω).comp S_m)‖ ≤
          (‖R_m‖ + ‖lam • ((H_hat m ω).comp R_m)‖) + ‖(lam ^ 2) • ((H_hat m ω).comp S_m)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ((m : ℝ) ^ 2 * (lam * M) ^ 2 + (m : ℝ) * (lam * M) ^ 2) + (m : ℝ) * (lam * M) ^ 2 := by
        gcongr
      _ = ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (lam * M) ^ 2 := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (lam * M) ^ 2 := by push_cast; gcongr; nlinarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [FiniteDimensional ℝ E] mCLM in
private lemma norm_stepCocycle_le_pow {A : ℕ → Ω → E ≃L[ℝ] E}
    {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    {ω : Ω} {k : ℕ} (hbound : ∀ j < k, ‖H_hat j ω‖ ≤ M) :
    ‖stepCocycle A k ω‖ ≤ (1 + lam * M) ^ k := by
  induction k with
  | zero => simp [ContinuousLinearMap.norm_id]
  | succ m ih =>
    have ih' := ih fun j hj ↦ hbound j (Nat.lt_succ_of_lt hj)
    have hHm : ‖H_hat m ω‖ ≤ M := hbound m (Nat.lt_succ_self m)
    have hstep_norm : ‖(A m ω : E →L[ℝ] E)‖ ≤ 1 + lam * M := by
      rw [hstep m ω]; refine (norm_sub_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_id, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]; gcongr
    rw [stepCocycle_succ, pow_succ']
    exact ((A m ω : E →L[ℝ] E).opNorm_comp_le (stepCocycle A m ω)).trans
      (mul_le_mul hstep_norm ih' (norm_nonneg _) (by positivity))

omit [Nontrivial E] in
private lemma integral_inner_self_eq {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hH_ident : ∀ t, IdentDistrib (H_hat t) (H_hat 0) P P)
    {M : ℝ} (hH_bound : ∀ᵐ ω ∂P, ‖H_hat 0 ω‖ ≤ M)
    {H : E →L[ℝ] E} (hH_exp : ∫ ω, H_hat 0 ω ∂P = H) (j : ℕ) (u : E) :
    ∫ ω, ⟪u, H_hat j ω u⟫_ℝ ∂P = ⟪u, H u⟫_ℝ := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hH0_int : Integrable (H_hat 0) P :=
    Integrable.of_bound (hH_ident 0).aemeasurable_fst.aestronglyMeasurable M hH_bound
  have heval_cont : Continuous (fun T : E →L[ℝ] E ↦ ⟪u, T u⟫_ℝ) :=
    (innerSL ℝ u).continuous.comp (ContinuousLinearMap.apply ℝ E u).continuous
  have hident_inner :
      IdentDistrib (fun ω ↦ ⟪u, H_hat j ω u⟫_ℝ) (fun ω ↦ ⟪u, H_hat 0 ω u⟫_ℝ) P P :=
    (hH_ident j).comp heval_cont.measurable
  rw [hident_inner.integral_eq, ← hH_exp, ContinuousLinearMap.integral_apply hH0_int u]
  change ∫ x, (innerSL ℝ u) (H_hat 0 x u) ∂P = (innerSL ℝ u) (∫ x, H_hat 0 x u ∂P)
  exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) (hH0_int.apply_continuousLinearMap u)

omit [Nontrivial E] in
private lemma measureReal_bad_quadratic_sum_le {hbCLM : BorelSpace (E →L[ℝ] E)}
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hH_indep : iIndepFun H_hat P)
    (hH_ident : ∀ t, IdentDistrib (H_hat t) (H_hat 0) P P)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hH_bound : ∀ᵐ ω ∂P, ‖H_hat 0 ω‖ ≤ M)
    {H : E →L[ℝ] E} (hH_exp : ∫ ω, H_hat 0 ω ∂P = H)
    {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (F : Finset E) (hF_unit : ∀ u ∈ F, ‖u‖ = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    P.real (⋃ u ∈ F,
      {ω | (k : ℝ) * (μ₀ / 2) ≤
        abs (⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)}) ≤
      (F.card : ℝ) * (4 * M ^ 2) / ((k : ℝ) * (μ₀ / 2) ^ 2) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hH_bound_j : ∀ j, ∀ᵐ ω ∂P, ‖H_hat j ω‖ ≤ M := fun j ↦
    ((hH_ident j).symm.ae_mem_snd (isClosed_le continuous_norm continuous_const).measurableSet)
      hH_bound
  have hsingle : ∀ u ∈ F,
      P.real {ω | (k : ℝ) * (μ₀ / 2) ≤
        abs (⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)} ≤
        (4 * M ^ 2) / ((k : ℝ) * (μ₀ / 2) ^ 2) := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := hF_unit u hu
    let Y : ℕ → Ω → ℝ := fun j ω ↦ ⟪u, H_hat j ω u⟫_ℝ - ⟪u, H u⟫_ℝ
    have heval_meas : Measurable (fun T : E →L[ℝ] E ↦ ⟪u, T u⟫_ℝ - ⟪u, H u⟫_ℝ) :=
      ((innerSL ℝ u).continuous.comp (ContinuousLinearMap.apply ℝ E u).continuous).measurable.sub
        measurable_const
    have hY_indep : iIndepFun Y P := hH_indep.comp (fun _ ↦ _) (fun _ ↦ heval_meas)
    have hY_ae : ∀ j, AEStronglyMeasurable (Y j) P :=
      fun j ↦ (heval_meas.comp_aemeasurable (hH_ident j).aemeasurable_fst).aestronglyMeasurable
    have h1 : ∀ j, ∀ᵐ ω ∂P, abs (⟪u, H_hat j ω u⟫_ℝ) ≤ M := fun j ↦
      (hH_bound_j j).mono fun ω hω ↦ (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left ((H_hat j ω).le_opNorm u) (norm_nonneg _)).trans
          (by rw [hu_norm]; linarith))
    have hHu_bound : abs (⟪u, H u⟫_ℝ) ≤ M := by
      rw [← integral_inner_self_eq (hbCLM := hbCLM) hH_ident hH_bound hH_exp 0 u]
      have h0_ae : AEStronglyMeasurable (fun ω ↦ ⟪u, H_hat 0 ω u⟫_ℝ) P :=
        (((innerSL ℝ u).continuous.comp (ContinuousLinearMap.apply ℝ E u).continuous).measurable
          |>.comp_aemeasurable (hH_ident 0).aemeasurable_fst).aestronglyMeasurable
      have h0_int : Integrable (fun ω ↦ ⟪u, H_hat 0 ω u⟫_ℝ) P :=
        Integrable.mono' (integrable_const M) h0_ae
          ((h1 0).mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
      exact abs_integral_le_integral_abs.trans
        ((integral_mono_ae h0_int.abs (integrable_const M) (h1 0)).trans_eq (by simp))
    have hY_bound : ∀ j, ∀ᵐ ω ∂P, |Y j ω| ≤ 2 * M := fun j ↦
      (h1 j).mono fun ω hω ↦ by linarith [abs_sub (⟪u, H_hat j ω u⟫_ℝ) (⟪u, H u⟫_ℝ)]
    have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
      Integrable.mono' (integrable_const (2 * M)) (hY_ae j)
        ((hY_bound j).mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
    have hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0 := by
      intro j
      have h1 : Integrable (fun ω ↦ ⟪u, H_hat j ω u⟫_ℝ) P := by
        convert (hY_int j).add (integrable_const (⟪u, H u⟫_ℝ)) using 1; ext ω; simp [Y]
      rw [integral_sub h1 (integrable_const _),
        integral_inner_self_eq (hbCLM := hbCLM) hH_ident hH_bound hH_exp j u,
        integral_const, probReal_univ, one_smul, sub_self]
    let Z : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, Y j ω
    have hZ_eq : ∀ ω, Z ω = ⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ := by
      intro ω; simp only [Z, Y, sum_apply, inner_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P := by
      have hZ_ae : AEStronglyMeasurable Z P := by
        have hZ_fun : Z = ∑ j ∈ Finset.range k, Y j := by ext ω; simp [Z]
        rw [hZ_fun]; exact Finset.aestronglyMeasurable_sum _ fun j _ ↦ hY_ae j
      have hZ_bound : ∀ᵐ ω ∂P, |Z ω| ≤ (k : ℝ) * (2 * M) :=
        (ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦ hY_bound j).mono fun ω hω ↦
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j hj ↦ hω j hj).trans_eq (by simp))
      refine Integrable.mono' (integrable_const (((k : ℝ) * (2 * M)) ^ 2)) (hZ_ae.pow 2)
        (hZ_bound.mono fun ω hω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hZ_sq_exp : ∫ ω, Z ω ^ 2 ∂P ≤ (k : ℝ) * (4 * M ^ 2) := by
      have hsq_expand : (fun ω ↦ Z ω ^ 2) =
          fun ω ↦ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, Y i ω * Y j ω := by
        ext ω; simp only [Z, sq, Finset.sum_mul_sum]
      have hpair_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
        Integrable.mono' (integrable_const ((2 * M) * (2 * M))) ((hY_ae i).mul (hY_ae j))
          (by filter_upwards [hY_bound i, hY_bound j] with ω hi hj
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hi hj (abs_nonneg _) (by positivity))
      have hint_int_sum : ∀ (s : Finset ℕ) (g : ℕ → Ω → ℝ),
          (∀ a ∈ s, Integrable (g a) P) → Integrable (fun ω ↦ ∑ a ∈ s, g a ω) P := fun s g hg ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hg a (Finset.mem_insert_self a s)).add
            (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
      have hint_sum : ∀ (s : Finset ℕ) (g : ℕ → Ω → ℝ),
          (∀ a ∈ s, Integrable (g a) P) → ∫ ω, ∑ a ∈ s, g a ω ∂P = ∑ a ∈ s, ∫ ω, g a ω ∂P :=
            fun s g hg ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add (hg a (Finset.mem_insert_self a s))
            (hint_int_sum s g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
            ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
      rw [hsq_expand, hint_sum _ _ fun i _ ↦ hint_int_sum _ _ fun j _ ↦ hpair_int i j]
      calc
        ∑ i ∈ Finset.range k, ∫ ω, ∑ j ∈ Finset.range k, Y i ω * Y j ω ∂P
            = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, ∫ ω, Y i ω * Y j ω ∂P :=
              Finset.sum_congr rfl fun i _ ↦ hint_sum _ _ fun j _ ↦ hpair_int i j
        _ = ∑ i ∈ Finset.range k, ∫ ω, Y i ω * Y i ω ∂P := by
              refine Finset.sum_congr rfl fun i hi_mem ↦
                Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd hi_mem hi)
              have hmul := (hY_indep.indepFun hji.symm).integral_mul_eq_mul_integral
                (hY_ae i) (hY_ae j)
              change ∫ ω, Y i ω * Y j ω ∂P = (∫ ω, Y i ω ∂P) * (∫ ω, Y j ω ∂P) at hmul
              rw [hmul, hY_mean i, zero_mul]
        _ ≤ ∑ _ ∈ Finset.range k, (4 * M ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦
                (integral_mono_ae (hpair_int i i) (integrable_const (4 * M ^ 2)) ?_).trans_eq
                  (by simp)
              refine (hY_bound i).mono fun ω hω ↦ ?_
              have hsq : Y i ω * Y i ω = |Y i ω| ^ 2 := by rw [← sq, sq_abs]
              dsimp only; rw [hsq]; nlinarith [abs_nonneg (Y i ω)]
        _ = (k : ℝ) * (4 * M ^ 2) := by simp
    set thresh := (k : ℝ) * (μ₀ / 2)
    have hthresh_pos : 0 < thresh := mul_pos hk_pos (half_pos hμ₀_pos)
    have hset_eq :
        {ω | thresh ≤ abs (⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)} =
          {ω | thresh ^ 2 ≤ Z ω ^ 2} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hZ_eq ω, ← sq_abs (Z ω)]
      exact ⟨fun h ↦ pow_le_pow_left₀ hthresh_pos.le h 2,
        fun h ↦ (sq_le_sq₀ hthresh_pos.le (abs_nonneg _)).mp h⟩
    rw [hset_eq]
    calc
      P.real {ω | thresh ^ 2 ≤ Z ω ^ 2} ≤ (∫ ω, Z ω ^ 2 ∂P) / thresh ^ 2 :=
        (le_div_iff₀' (sq_pos_of_pos hthresh_pos)).mpr (mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω)) hZ_sq_int (thresh ^ 2))
      _ ≤ ((k : ℝ) * (4 * M ^ 2)) / (((k : ℝ) * (μ₀ / 2)) ^ 2) := by gcongr
      _ = (4 * M ^ 2) / ((k : ℝ) * (μ₀ / 2) ^ 2) := by field_simp [hk_pos.ne']
  exact (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hsingle).trans_eq (by simp [mul_div_assoc]))

omit [Nontrivial E] [FiniteDimensional ℝ E] in
private lemma integral_lt_zero_of_good_bad_event
    {f : Ω → ℝ} (hf_int : Integrable f P) {B : Set Ω} (hB_meas : MeasurableSet B)
    {L_pos U_bad : ℝ} (hL_pos : 0 < L_pos) (hU_nonneg : 0 ≤ U_bad)
    (hB_prob : P.real B ≤ L_pos / (2 * (L_pos + U_bad)))
    (hgood : ∀ᵐ ω ∂P, ω ∉ B → f ω ≤ -L_pos) (hbad : ∀ᵐ ω ∂P, f ω ≤ U_bad) :
    ∫ ω, f ω ∂P < 0 := by
  let dom : Ω → ℝ := fun ω ↦ B.indicator (fun _ ↦ U_bad) ω + Bᶜ.indicator (fun _ ↦ -L_pos) ω
  have hdom_int : Integrable dom P :=
    (integrable_const U_bad).indicator hB_meas |>.add
      ((integrable_const (-L_pos)).indicator hB_meas.compl)
  have hmono := integral_mono_ae hf_int hdom_int (by
    filter_upwards [hgood, hbad] with ω hg hb; by_cases hω : ω ∈ B <;> simp [dom, hω, hg, hb])
  have hdom_eq : ∫ ω, dom ω ∂P = U_bad * P.real B + (-L_pos) * P.real Bᶜ := by
    simp only [dom]
    rw [integral_add ((integrable_const _).indicator hB_meas)
          ((integrable_const _).indicator hB_meas.compl),
        integral_indicator_const U_bad hB_meas, integral_indicator_const (-L_pos) hB_meas.compl,
        smul_eq_mul, smul_eq_mul, mul_comm (P.real B), mul_comm (P.real Bᶜ)]
  have hcompl : P.real B + P.real Bᶜ = 1 := probReal_add_probReal_compl hB_meas
  have hcalc : U_bad * P.real B + (-L_pos) * P.real Bᶜ =
      (L_pos + U_bad) * P.real B - L_pos := by linear_combination -L_pos * hcompl
  have hmul_le : (L_pos + U_bad) * P.real B ≤ L_pos / 2 :=
    (mul_le_mul_of_nonneg_left hB_prob (by positivity)).trans_eq
      (by field_simp [(by positivity : L_pos + U_bad ≠ 0)])
  linarith

omit [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E] in
/-- **Small-learning-rate stability at a positive-definite expected Hessian (Eqs. (13)--(14),
lines 298--305)**: let `H_hat` be a bounded, symmetric i.i.d. sequence of random Hessians whose
expectation `H = ∫ ω, H_hat 0 ω ∂P` satisfies `μ₀ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ` with `0 < μ₀`. Then
there exists `lam₀ > 0` such that for every learning rate `0 < lam < lam₀` and any invertible
realization `A` of `I - lam • H_hat`, `maximalLyapunovExponent (P.map (A 0)) < 0` and linearized
SGD is probabilistically stable at `θ_star` for every initialization `θ₀ : E`. -/
theorem maximalLyapunovExponent_neg_of_posDef_expectation_small_lr
    [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {hbCLM : BorelSpace (E →L[ℝ] E)} {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hH_indep : iIndepFun H_hat P)
    (hH_ident : ∀ t, IdentDistrib (H_hat t) (H_hat 0) P P)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hH_bound : ∀ᵐ ω ∂P, ‖H_hat 0 ω‖ ≤ M)
    (hH_symm : ∀ ω u v, ⟪H_hat 0 ω u, v⟫_ℝ = ⟪u, H_hat 0 ω v⟫_ℝ)
    {H : E →L[ℝ] E} (hH_exp : ∫ ω, H_hat 0 ω ∂P = H)
    {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hH_coercive : ∀ v : E, μ₀ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {θ_star : E} :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ∀ (A : ℕ → Ω → E ≃L[ℝ] E),
          iIndepFun A P → (∀ t, IdentDistrib (A t) (A 0) P P) →
          Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P →
          Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P →
          (∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω) →
          maximalLyapunovExponent (P.map (A 0)) < 0 ∧
            ∀ θ₀ : E,
              IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1).mpr zero_le_one
  rw [mem_sphere_zero_iff_norm] at hv₀
  have hμ₀_le_M : μ₀ ≤ M := by
    have h0_ae : AEStronglyMeasurable (fun ω ↦ ⟪v₀, H_hat 0 ω v₀⟫_ℝ) P :=
      (((innerSL ℝ v₀).continuous.comp (ContinuousLinearMap.apply ℝ E v₀).continuous).measurable
        |>.comp_aemeasurable (hH_ident 0).aemeasurable_fst).aestronglyMeasurable
    have h0_pt : ∀ᵐ ω ∂P, abs (⟪v₀, H_hat 0 ω v₀⟫_ℝ) ≤ M :=
      hH_bound.mono fun ω hω ↦ (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left ((H_hat 0 ω).le_opNorm v₀) (norm_nonneg _)).trans
          (by rw [hv₀]; linarith))
    have h0_int : Integrable (fun ω ↦ ⟪v₀, H_hat 0 ω v₀⟫_ℝ) P :=
      Integrable.mono' (integrable_const M) h0_ae
        (h0_pt.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
    calc
      μ₀ = μ₀ * ‖v₀‖ ^ 2 := by rw [hv₀, one_pow, mul_one]
      _ ≤ ⟪v₀, H v₀⟫_ℝ := hH_coercive v₀
      _ = ∫ ω, ⟪v₀, H_hat 0 ω v₀⟫_ℝ ∂P :=
        (integral_inner_self_eq (hbCLM := hbCLM) hH_ident hH_bound hH_exp 0 v₀).symm
      _ ≤ M := (integral_mono_ae h0_int (integrable_const M)
        (h0_pt.mono fun ω hω ↦ (le_abs_self _).trans hω)).trans_eq (by simp)
  set δ : ℝ := μ₀ / (8 * (M + 1))
  have hδ_pos : 0 < δ := div_pos hμ₀_pos (by positivity)
  obtain ⟨F, hF_sub, hF_cov⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun u ↦ Metric.ball u δ) (fun u _ ↦ Metric.ball_mem_nhds u hδ_pos)
  have hF_unit : ∀ u ∈ F, ‖u‖ = 1 := fun u hu ↦ mem_sphere_zero_iff_norm.mp (hF_sub u hu)
  set c₀ : ℝ := min (1 / (4 * (M + 1))) (μ₀ / (8 * (M + 1) ^ 2))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_M1 : c₀ * (M + 1) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : M + 1 ≠ 0)])
  have hc₀_M : c₀ * M ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le).trans hc₀_M1
  have hc₀_M_sq : c₀ * M ^ 2 ≤ μ₀ / 8 :=
    (mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hM_nonneg (by linarith : M ≤ M + 1) 2)
      (sq_nonneg M) (by positivity)).trans_eq (by field_simp [(by positivity : (M + 1) ^ 2 ≠ 0)])
  set α : ℝ := c₀ * (μ₀ / 16)
  have hα_pos : 0 < α := mul_pos hc₀_pos (by positivity)
  have hα_lt_one : α < 1 := by
    have : c₀ * μ₀ ≤ c₀ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
    dsimp only [α]; linarith
  set L_neg : ℝ := -Real.log (1 - α)
  have hL_pos : 0 < L_neg := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  set B_const : ℝ := (F.card : ℝ) * (4 * M ^ 2) / ((μ₀ / 2) ^ 2)
  set K_req : ℝ := 2 * B_const * (L_neg + c₀ * M) / L_neg + 3
  set lam₀ : ℝ := min (c₀ / 2) (c₀ / K_req)
  have hK_pos : 0 < K_req := by positivity
  have hlam₀_pos : 0 < lam₀ := lt_min (half_pos hc₀_pos) (div_pos hc₀_pos hK_pos)
  refine ⟨lam₀, hlam₀_pos, fun lam hlam_pos hlam_lt A hindep hident hint_A hint_symm hstep ↦ ?_⟩
  have hlam_le_half : lam ≤ c₀ / 2 := hlam_lt.le.trans (min_le_left _ _)
  have hlam_lt_K : lam < c₀ / K_req := hlam_lt.trans_le (min_le_right _ _)
  set k : ℕ := Nat.floor (c₀ / lam)
  have hk_ge_two : 2 ≤ k := by
    rw [Nat.le_floor_iff (div_nonneg hc₀_pos.le hlam_pos.le), Nat.cast_ofNat]
    exact (le_div_iff₀ hlam_pos).mpr (by linarith)
  have hk_pos : 1 ≤ k := by omega
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_lam_le : (k : ℝ) * lam ≤ c₀ :=
    (le_div_iff₀ hlam_pos).mp (Nat.floor_le (div_nonneg hc₀_pos.le hlam_pos.le))
  have hk_lam_ge : c₀ / 2 ≤ (k : ℝ) * lam := by
    have hlt : c₀ / lam - 1 < (k : ℝ) := Nat.sub_one_lt_floor (c₀ / lam)
    have h1 : 1 ≤ c₀ / (2 * lam) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : c₀ / (2 * lam) ≤ (k : ℝ) := by
      have : c₀ / (2 * lam) = c₀ / lam - c₀ / (2 * lam) := by ring
      linarith
    linarith [(div_le_iff₀ (by positivity)).mp h2]
  have hk_ge_K : K_req - 1 ≤ (k : ℝ) := by
    have hlt : c₀ / lam - 1 < (k : ℝ) := Nat.sub_one_lt_floor (c₀ / lam)
    have hK_lt_div : K_req < c₀ / lam :=
      (lt_div_iff₀ hlam_pos).mpr (by linarith [(lt_div_iff₀ hK_pos).mp hlam_lt_K])
    linarith
  have hH_bound_j : ∀ j, ∀ᵐ ω ∂P, ‖H_hat j ω‖ ≤ M := fun j ↦
    ((hH_ident j).symm.ae_mem_snd (isClosed_le continuous_norm continuous_const).measurableSet)
      hH_bound
  have hH_bound_all : ∀ᵐ ω ∂P, ∀ j < k, ‖H_hat j ω‖ ≤ M :=
    ae_ball_iff (Set.to_countable (Set.Iio k)) |>.mpr fun j _ ↦ hH_bound_j j
  let B_raw : Set Ω := ⋃ u ∈ F,
    {ω | (k : ℝ) * (μ₀ / 2) ≤
      abs (⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)}
  have hB_null : NullMeasurableSet B_raw P := by
    refine NullMeasurableSet.biUnion (Finset.countable_toSet F) fun u _ ↦ ?_
    have hsum_ae : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range k, H_hat j ω) P := by
      have hfun : (fun ω ↦ ∑ j ∈ Finset.range k, H_hat j ω) = ∑ j ∈ Finset.range k, H_hat j := by
        ext ω; simp
      rw [hfun]
      exact Finset.aestronglyMeasurable_sum _ fun j _ ↦
        (hH_ident j).aemeasurable_fst.aestronglyMeasurable
    have hquad_ae : AEStronglyMeasurable
        (fun ω ↦ abs (⟪u, (∑ j ∈ Finset.range k, H_hat j ω) u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)) P :=
      (((innerSL ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ E u).continuous).comp_aestronglyMeasurable hsum_ae).sub
        aestronglyMeasurable_const |>.norm
    exact nullMeasurableSet_le aemeasurable_const hquad_ae.aemeasurable
  obtain ⟨B_bad, hB_meas, hB_ae⟩ := hB_null
  have hB_prob_le : P.real B_bad ≤ L_neg / (2 * (L_neg + c₀ * M)) := by
    rw [← measureReal_congr hB_ae]
    have hcheb := measureReal_bad_quadratic_sum_le (hbCLM := hbCLM) hH_indep hH_ident hM_nonneg
      hH_bound hH_exp hμ₀_pos F hF_unit hk_pos
    have hrewrite : (F.card : ℝ) * (4 * M ^ 2) / ((k : ℝ) * (μ₀ / 2) ^ 2) = B_const / (k : ℝ) := by
      simp only [B_const]; ring
    rw [hrewrite] at hcheb
    have hK_bound : B_const / (k : ℝ) ≤ L_neg / (2 * (L_neg + c₀ * M)) := by
      rw [div_le_div_iff₀ hk_real_pos (by positivity)]
      have h1 : B_const * (2 * (L_neg + c₀ * M)) ≤ L_neg * (K_req - 1) := by
        dsimp only [K_req]; field_simp [hL_pos.ne']; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hk_ge_K hL_pos.le)
    exact hcheb.trans hK_bound
  have hH_symm_j : ∀ j, ∀ᵐ ω ∂P, ∀ a b : E, ⟪H_hat j ω a, b⟫_ℝ = ⟪a, H_hat j ω b⟫_ℝ := by
    intro j
    have hclosed : IsClosed {T : E →L[ℝ] E | ∀ a b : E, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ} := by
      have heq : {T : E →L[ℝ] E | ∀ a b : E, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ} =
          ⋂ (a : E) (b : E), {T : E →L[ℝ] E | ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ} := by ext T; simp
      rw [heq]
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq ?_ ?_
      · exact ((innerSL ℝ b).continuous.comp (ContinuousLinearMap.apply ℝ E a).continuous).congr
          fun T ↦ real_inner_comm _ _
      · exact (innerSL ℝ a).continuous.comp (ContinuousLinearMap.apply ℝ E b).continuous
    exact ((hH_ident j).symm.ae_mem_snd hclosed.measurableSet)
      (Eventually.of_forall fun ω' a b ↦ hH_symm ω' a b)
  have hH_symm_all : ∀ᵐ ω ∂P, ∀ j < k, ∀ a b : E, ⟪H_hat j ω a, b⟫_ℝ = ⟪a, H_hat j ω b⟫_ℝ :=
    ae_ball_iff (Set.to_countable (Set.Iio k)) |>.mpr fun j _ ↦ hH_symm_j j
  have hgood_log : ∀ᵐ ω ∂P, ω ∉ B_bad → Real.log ‖stepCocycle A k ω‖ ≤ -L_neg := by
    filter_upwards [hH_bound_all, hH_symm_all, hB_ae] with ω hbound hsymm_k hB_iff hnotB
    have hnotRaw : ω ∉ B_raw := fun hraw ↦ hnotB (hB_iff.mp hraw)
    set S_k := ∑ j ∈ Finset.range k, H_hat j ω
    have hSk_norm : ‖S_k‖ ≤ (k : ℝ) * M :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
        hbound j (Finset.mem_range.mp hj)).trans_eq (by simp))
    have hSk_symm : ∀ u v : E, ⟪S_k u, v⟫_ℝ = ⟪u, S_k v⟫_ℝ := by
      intro u v; simp only [S_k, sum_apply, inner_sum, sum_inner]
      exact Finset.sum_congr rfl fun j hj ↦ hsymm_k j (Finset.mem_range.mp hj) u v
    have hF_lower : ∀ u ∈ F, (k : ℝ) * (μ₀ / 2) ≤ ⟪u, S_k u⟫_ℝ := by
      intro u hu
      have habs_lt : abs (⟪u, S_k u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ) < (k : ℝ) * (μ₀ / 2) :=
        not_le.mp fun hmem ↦ hnotRaw (Set.mem_iUnion₂.mpr ⟨u, hu, hmem⟩)
      have hsub_le : (k : ℝ) * ⟪u, H u⟫_ℝ - ⟪u, S_k u⟫_ℝ ≤ (k : ℝ) * (μ₀ / 2) := by
        linarith [neg_abs_le (⟪u, S_k u⟫_ℝ - (k : ℝ) * ⟪u, H u⟫_ℝ)]
      have hHu_ge : μ₀ ≤ ⟪u, H u⟫_ℝ := by
        simpa only [hF_unit u hu, one_pow, mul_one] using hH_coercive u
      have hkHu : (k : ℝ) * μ₀ ≤ (k : ℝ) * ⟪u, H u⟫_ℝ :=
        mul_le_mul_of_nonneg_left hHu_ge hk_real_pos.le
      linarith
    have hsphere_bounds : ∀ v : E, ‖v‖ = 1 →
        (k : ℝ) * (μ₀ / 4) ≤ ⟪v, S_k v⟫_ℝ ∧ ⟪v, S_k v⟫_ℝ ≤ (k : ℝ) * M := by
      intro v hv
      obtain ⟨u, huF, hvu⟩ := Set.mem_iUnion₂.mp (hF_cov (mem_sphere_zero_iff_norm.mpr hv))
      rw [Metric.mem_ball, dist_eq_norm] at hvu
      have hu_norm : ‖u‖ = 1 := hF_unit u huF
      have huv : ‖u - v‖ ≤ δ := (norm_sub_rev u v).trans_le hvu.le
      have hprod_le : ‖u - v‖ * ‖S_k‖ ≤ δ * ((k : ℝ) * M) :=
        mul_le_mul huv hSk_norm (norm_nonneg S_k) hδ_pos.le
      have hdiff : ⟪u, S_k u⟫_ℝ - ⟪v, S_k v⟫_ℝ = ⟪u - v, S_k u⟫_ℝ + ⟪v, S_k (u - v)⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right, map_sub]; ring
      have h1 : abs (⟪u - v, S_k u⟫_ℝ) ≤ δ * ((k : ℝ) * M) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (S_k.le_opNorm u) (norm_nonneg _)).trans
            (by simpa only [hu_norm, mul_one] using hprod_le))
      have h2 : abs (⟪v, S_k (u - v)⟫_ℝ) ≤ δ * ((k : ℝ) * M) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (S_k.le_opNorm (u - v)) (norm_nonneg _)).trans
            (by simpa only [hv, one_mul, mul_comm ‖S_k‖] using hprod_le))
      have h2d : 2 * δ * M ≤ μ₀ / 4 :=
        (by simp only [δ]; field_simp; ring : 2 * δ * M = (μ₀ / 4) * (M / (M + 1))).trans_le
          ((mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)).trans_eq (mul_one _))
      have hdiff_le : ⟪u, S_k u⟫_ℝ - ⟪v, S_k v⟫_ℝ ≤ (k : ℝ) * (μ₀ / 4) := by
        have htri : ⟪u, S_k u⟫_ℝ - ⟪v, S_k v⟫_ℝ ≤ (k : ℝ) * (2 * δ * M) := by
          rw [hdiff]; linarith [le_abs_self (⟪u - v, S_k u⟫_ℝ), le_abs_self (⟪v, S_k (u - v)⟫_ℝ)]
        exact htri.trans (mul_le_mul_of_nonneg_left h2d hk_real_pos.le)
      refine ⟨by linarith [hF_lower u huF],
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (S_k.le_opNorm v) (norm_nonneg _)).trans
          (by rw [hv, one_mul, mul_one]; exact hSk_norm)))⟩
    let T_lin : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - lam • S_k
    have hT_symm : ∀ u v : E, ⟪T_lin u, v⟫_ℝ = ⟪u, T_lin v⟫_ℝ := by
      intro u v; simp only [T_lin, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hSk_symm u v]
    have hq_nonneg : 0 ≤ 1 - (k : ℝ) * lam * (μ₀ / 4) := by
      have h1 : (k : ℝ) * lam * (μ₀ / 4) ≤ 1 / 4 :=
        (mul_le_mul hk_lam_le (by linarith) (by positivity) hc₀_pos.le).trans hc₀_M1
      linarith
    have hT_norm : ‖T_lin‖ ≤ 1 - (k : ℝ) * lam * (μ₀ / 4) := by
      refine symmetric_opNorm_le_of_abs_inner_self_le hT_symm hq_nonneg fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let v : E := ‖w‖⁻¹ • w
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
        obtain ⟨hlo, hhi⟩ := hsphere_bounds v hv
        have hv_inner : ⟪v, T_lin v⟫_ℝ = 1 - lam * ⟪v, S_k v⟫_ℝ := by
          simp only [T_lin, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow]
        have hlo_lam : (k : ℝ) * lam * (μ₀ / 4) ≤ lam * ⟪v, S_k v⟫_ℝ :=
          (by ring : (k : ℝ) * lam * (μ₀ / 4) = lam * ((k : ℝ) * (μ₀ / 4))).trans_le
            (mul_le_mul_of_nonneg_left hlo hlam_pos.le)
        have hhi_lam : lam * ⟪v, S_k v⟫_ℝ ≤ (k : ℝ) * lam * M :=
          (mul_le_mul_of_nonneg_left hhi hlam_pos.le).trans_eq (by ring)
        have hnonneg_v : 0 ≤ 1 - lam * ⟪v, S_k v⟫_ℝ := by
          have : (k : ℝ) * lam * M ≤ 1 / 4 :=
            (mul_le_mul_of_nonneg_right hk_lam_le hM_nonneg).trans hc₀_M
          linarith
        have hv_abs : abs (⟪v, T_lin v⟫_ℝ) ≤ 1 - (k : ℝ) * lam * (μ₀ / 4) := by
          rw [hv_inner, abs_of_nonneg hnonneg_v]; linarith
        have hw_eq : w = ‖w‖ • v := by
          simp only [v, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        have hquad_scale : abs (⟪w, T_lin w⟫_ℝ) = abs (⟪v, T_lin v⟫_ℝ) * ‖w‖ ^ 2 := by
          conv_lhs => rw [hw_eq, map_smul, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, abs_mul, abs_mul, abs_norm]
          ring
        rw [hquad_scale]; exact mul_le_mul_of_nonneg_right hv_abs (sq_nonneg _)
    have hk_small : (k : ℝ) * (lam * M) ≤ 1 :=
      (by ring : (k : ℝ) * (lam * M) = ((k : ℝ) * lam) * M).trans_le
        ((mul_le_mul_of_nonneg_right hk_lam_le hM_nonneg).trans (hc₀_M.trans (by norm_num)))
    have hrem : ‖stepCocycle A k ω - T_lin‖ ≤ (k : ℝ) * lam * (μ₀ / 8) := by
      have hkl_nn : 0 ≤ (k : ℝ) * lam := mul_nonneg hk_real_pos.le hlam_pos.le
      calc
        ‖stepCocycle A k ω - T_lin‖ ≤ (k : ℝ) ^ 2 * (lam * M) ^ 2 :=
          norm_stepCocycle_sub_linear_le hlam_pos.le hM_nonneg hstep hk_small hbound
        _ = ((k : ℝ) * lam) * (((k : ℝ) * lam) * M ^ 2) := by ring
        _ ≤ ((k : ℝ) * lam) * (c₀ * M ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_lam_le (sq_nonneg M)) hkl_nn
        _ ≤ ((k : ℝ) * lam) * (μ₀ / 8) := mul_le_mul_of_nonneg_left hc₀_M_sq hkl_nn
    have hFk_le : ‖stepCocycle A k ω‖ ≤ 1 - α := by
      have htri : ‖stepCocycle A k ω‖ ≤ ‖T_lin‖ + ‖stepCocycle A k ω - T_lin‖ := by
        simpa only [add_sub_cancel] using norm_add_le T_lin (stepCocycle A k ω - T_lin)
      have h1 : 1 - ((k : ℝ) * lam) * (μ₀ / 8) ≤ 1 - (c₀ / 2) * (μ₀ / 8) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hk_lam_ge (by positivity)) 1
      have h2 : 1 - (c₀ / 2) * (μ₀ / 8) = 1 - α := by simp only [α]; ring
      linarith
    exact (Real.log_le_log (norm_operatorCocycle_pos (TauCeti.Probability.shift (E ≃L[ℝ] E))
      (fun x ↦ x 0) k (fun j ↦ A j ω)) hFk_le).trans_eq (by dsimp only [L_neg]; ring)
  have hbad_log : ∀ᵐ ω ∂P, Real.log ‖stepCocycle A k ω‖ ≤ c₀ * M := by
    refine hH_bound_all.mono fun ω hbound ↦ ?_
    have hpow : ‖stepCocycle A k ω‖ ≤ Real.exp (c₀ * M) := by
      calc
        ‖stepCocycle A k ω‖ ≤ (1 + lam * M) ^ k :=
          norm_stepCocycle_le_pow hlam_pos.le hM_nonneg hstep hbound
        _ ≤ (Real.exp (lam * M)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (lam * M)]) k
        _ = Real.exp (((k : ℝ) * lam) * M) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (c₀ * M) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_lam_le hM_nonneg)
    exact (Real.log_le_log (norm_operatorCocycle_pos (TauCeti.Probability.shift (E ≃L[ℝ] E))
      (fun x ↦ x 0) k (fun j ↦ A j ω)) hpow).trans_eq (Real.log_exp _)
  have hint_Fk : Integrable (fun ω ↦ Real.log ‖stepCocycle A k ω‖) P := by
    have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦ (hident n).aemeasurable_fst
    have : IsProbabilityMeasure (P.map (A 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hA_meas 0)).mpr inferInstance
    let μ_path : Measure (ℕ → E ≃L[ℝ] E) := Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))
    have hmp : MeasurePreserving (TauCeti.Probability.shift (E ≃L[ℝ] E)) μ_path μ_path :=
      (Measure.ergodic_shift_infinitePi_const (P.map (A 0))).toMeasurePreserving
    have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
      hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
    have hint_path := hmp.integrable_logOperatorCocycle hcoord0_sm.aestronglyMeasurable
      (integrable_log_norm_op_coord0 hcoe_meas (hident 0) hint_A)
      (integrable_log_norm_op_coord0 (measurable_coe_symm_of_measurable_coe hcoe_meas)
        (hident 0) hint_symm) k
    have hpath : P.map (fun ω j ↦ A j ω) = μ_path := by
      rw [← TauCeti.Probability.pathLaw_def]; exact pathLaw_eq_infinitePi_const hindep hident
    rw [← hpath] at hint_path
    exact (integrable_map_measure (hcoord0_sm.measurable_logOperatorCocycle
      TauCeti.Probability.measurable_shift k).aestronglyMeasurable
      (AEMeasurable.of_eval hA_meas)).mp hint_path
  have hint_Fk_neg : ∫ ω, Real.log ‖stepCocycle A k ω‖ ∂P < 0 :=
    integral_lt_zero_of_good_bad_event hint_Fk hB_meas hL_pos (by positivity)
      hB_prob_le hgood_log hbad_log
  have hΛ_neg : maximalLyapunovExponent (P.map (A 0)) < 0 :=
    (maximalLyapunovExponent_map_le_integral_log_stepCocycle_div (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hk_pos).trans_lt
        (div_neg_of_neg_of_pos hint_Fk_neg hk_real_pos)
  exact ⟨hΛ_neg,
    isProbabilisticallyStable_of_maximalLyapunovExponent_neg (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hstep hΛ_neg _⟩

end SmallLearningRateStability

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private lemma exists_posDef_small_lr_witness_aux
    {mCLM : MeasurableSpace (ℝ →L[ℝ] ℝ)} (hbCLM : BorelSpace (ℝ →L[ℝ] ℝ)) :
    ∃ (_ : MeasurableSpace (ℝ ≃L[ℝ] ℝ)) (lam : ℝ)
      (A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ)) (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      0 < lam ∧ iIndepFun A bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (A t) (A 0) bernoulliProductMeasure bernoulliProductMeasure) ∧
      H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) ∧
      Integrable (fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      (∀ t ω, (A t ω : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ - lam • H_hat t ω) ∧
      maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0 ∧
      ∀ θ₀ : ℝ, IsProbabilisticallyStable bernoulliProductMeasure
        (linearizedSGDIterate lam H_hat 0 θ₀) 0 := by
  let mCLE : MeasurableSpace (ℝ ≃L[ℝ] ℝ) :=
    MeasurableSpace.comap (fun e : ℝ ≃L[ℝ] ℝ ↦ (e : ℝ →L[ℝ] ℝ)) mCLM
  have hcoe_meas : Measurable (fun e : ℝ ≃L[ℝ] ℝ ↦ (e : ℝ →L[ℝ] ℝ)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hmp0 : MeasurePreserving (Function.eval 0) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hident_bool : ∀ {α : Type} [MeasurableSpace α] (g : Bool → α) (t : ℕ),
      IdentDistrib (fun ω ↦ g (ω t)) (fun ω ↦ g (ω 0))
        bernoulliProductMeasure bernoulliProductMeasure := fun g t ↦ by
    have hg : Measurable g := Measurable.of_discrete
    have hmp_t : MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
    refine ⟨(hg.comp (measurable_pi_apply t)).aemeasurable,
      (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (g ∘ Function.eval t) bernoulliProductMeasure =
      Measure.map (g ∘ Function.eval 0) bernoulliProductMeasure
    rw [← Measure.map_map hg hmp_t.measurable, ← Measure.map_map hg hmp0.measurable,
      hmp_t.map_eq, hmp0.map_eq]
  have hindep_bool : ∀ {α : Type} [MeasurableSpace α] (g : Bool → α),
      iIndepFun (fun t ω ↦ g (ω t)) bernoulliProductMeasure := fun g ↦
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ g)
      (fun _ ↦ Measurable.of_discrete)
  let gH : Bool → (ℝ →L[ℝ] ℝ) :=
    fun b ↦ (if b then (1 / 2 : ℝ) else (3 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  let H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) := fun t ω ↦ gH (ω t)
  have hH_bound : ∀ᵐ ω ∂bernoulliProductMeasure, ‖H_hat 0 ω‖ ≤ 2 :=
    Filter.Eventually.of_forall fun ω ↦ by
      cases hω0 : ω 0 <;> simp only [H_hat, gH, hω0, ↓reduceIte, Bool.false_eq_true, norm_smul,
        ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one] <;> norm_num
  have hH_symm : ∀ ω u v, ⟪H_hat 0 ω u, v⟫_ℝ = ⟪u, H_hat 0 ω v⟫_ℝ := fun ω u v ↦ by
    simp only [H_hat, gH, smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply,
      conj_trivial]; ring
  have hH_exp : ∫ ω, H_hat 0 ω ∂bernoulliProductMeasure = ContinuousLinearMap.id ℝ ℝ := by
    have hcomp :
        (∫ ω, H_hat 0 ω ∂bernoulliProductMeasure) = ∫ b : Bool, gH b ∂uniformBoolMeasure := by
      rw [← hmp0.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hcomp, uniformBoolMeasure_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; ext
    simp only [gH, ↓reduceIte, Bool.false_eq_true, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul]; ring
  obtain ⟨lam₀, hlam₀_pos, hsmall⟩ :=
    maximalLyapunovExponent_neg_of_posDef_expectation_small_lr
      (mCLM := mCLM) (hbCLM := hbCLM) hcoe_meas (hindep_bool gH) (hident_bool gH)
      (by norm_num : (0 : ℝ) ≤ 2) hH_bound hH_symm hH_exp zero_lt_one
      (fun v ↦ by simp) (θ_star := 0)
  let lam : ℝ := min (lam₀ / 2) (1 / 4)
  have hlam_pos : 0 < lam := lt_min (half_pos hlam₀_pos) (by norm_num)
  have hlam_lt : lam < lam₀ := (min_le_left _ _).trans_lt (half_lt_self hlam₀_pos)
  have hlam_le : lam ≤ 1 / 4 := min_le_right _ _
  let gA : Bool → (ℝ ≃L[ℝ] ℝ) := fun b ↦ ContinuousLinearEquiv.smulLeft
    (if b then Units.mk0 (1 - lam * (1 / 2)) (by linarith)
      else Units.mk0 (1 - lam * (3 / 2)) (by linarith))
  let A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ) := fun t ω ↦ gA (ω t)
  have hne_const : H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) := fun h ↦ by
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h; simp [H_hat, gH] at h1; norm_num at h1
  have hint_bool : ∀ φ : Bool → ℝ, Integrable (fun ω ↦ φ (ω 0)) bernoulliProductMeasure :=
    fun φ ↦ by
      have hb : Integrable φ uniformBoolMeasure := Integrable.of_finite
      rw [← hmp0.map_eq] at hb
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mp hb
  have hint_A := hint_bool fun b ↦ Real.log ‖(gA b : ℝ →L[ℝ] ℝ)‖
  have hint_symm := hint_bool fun b ↦ Real.log ‖((gA b).symm : ℝ →L[ℝ] ℝ)‖
  have hstep : ∀ t ω, (A t ω : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ - lam • H_hat t ω :=
    fun t ω ↦ by ext; cases hωt : ω t <;> simp [A, gA, H_hat, gH, hωt, Units.smul_def]
  obtain ⟨hΛ, hstab⟩ :=
    hsmall lam hlam_pos hlam_lt A (hindep_bool gA) (hident_bool gA) hint_A hint_symm hstep
  exact ⟨mCLE, lam, A, H_hat, hlam_pos, hindep_bool gA, hident_bool gA, hne_const, hint_A,
    hint_symm, hstep, hΛ, hstab⟩

/-- **Unconditional non-degenerate witness for small-learning-rate stability
(`maximalLyapunovExponent_neg_of_posDef_expectation_small_lr`, Eqs. (13)--(14))**: on `E = ℝ`
under `bernoulliProductMeasure`, the non-constant symmetric i.i.d. Hessian
`H_hat t ω = (if ω t then 1 / 2 else 3 / 2) • I` has positive-definite expectation `H = I`,
yielding a concrete `lam > 0` and invertible step operators `A t ω = I - lam • H_hat t ω`
with `maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0` and global probabilistic
stability `∀ θ₀ : ℝ, IsProbabilisticallyStable bernoulliProductMeasure
(linearizedSGDIterate lam H_hat 0 θ₀) 0`. -/
theorem exists_posDef_small_lr_witness :
    ∃ (_ : MeasurableSpace (ℝ ≃L[ℝ] ℝ)) (lam : ℝ)
      (A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ)) (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      0 < lam ∧ iIndepFun A bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (A t) (A 0) bernoulliProductMeasure bernoulliProductMeasure) ∧
      H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) ∧
      Integrable (fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      (∀ t ω, (A t ω : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ - lam • H_hat t ω) ∧
      maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0 ∧
      ∀ θ₀ : ℝ, IsProbabilisticallyStable bernoulliProductMeasure
        (linearizedSGDIterate lam H_hat 0 θ₀) 0 :=
  exists_posDef_small_lr_witness_aux (mCLM := borel (ℝ →L[ℝ] ℝ))
    (@BorelSpace.mk (ℝ →L[ℝ] ℝ) _ (borel (ℝ →L[ℝ] ℝ)) rfl)

end Papers.arxiv_2303_13093
