module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.LimitTheorems
public import Papers.arxiv_2306_16502.Moments

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2306_16502.BiasTaylor

/-!
# SGDA Bias Expansion and Richardson–Romberg Refinement

First-order step-size expansion of the stationary expectation for constant step-size SGDA on
zero-shift (`lam = 0`) WQSM variational inequalities
together with the Richardson–Romberg bias refinement scheme (`Body/Extra.tex:27-32`) combining
independent chains at step-sizes `gamma` and `2 * gamma`, all formalized under standard Lean
axioms.

## Main declarations

- **Vector-valued Cesàro averages**: `vecCesaroMean`, `vecCesaroMeanIcc` (with `_def` and
  `@[simp, grind =]` `_apply` lemmas).
- **Stationary bias expansion**: `thm_bias_expansion`.
- **Richardson–Romberg refinement**: `richardsonRomberg_bias_refinement`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Body/Extra.tex:7`: fixes the zero-shift quasi-monotone regime (`lam = 0`) for Section 3.2
  (which `Appendix/App-extrapolation.tex:113` omits when restating the theorem).
- `Body/Extra.tex:15-32`: `\label{thm:bias_expansion}`, and the
  Richardson–Romberg bias refinement discussion.
- `Appendix/App-extrapolation.tex:113-233`: `\label{thm:app-bias_expansion}`, and its proof.
  Benign typographical omissions in intermediate
  displays (`Appendix/App-extrapolation.tex:156,161` omit `\nabla` in `I - \gamma \nabla V(x^*)`,
  and line `218` writes `[x - x^*]^2` for `[x - x^*]^3`) do not affect the theorem statement or
  proof argument.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

/-! ### 1. Vector-Valued Cesàro Averages -/

section VectorCesaro
variable {d : ℕ}

/-- Vector-valued Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T + 1), ω t` over
`0 ≤ t ≤ T`. -/
def vecCesaroMean (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T + 1), ω t

/-- Definitional unfolding of `vecCesaroMean`. -/
theorem vecCesaroMean_def (ω : ℕ → EuclideanSpace ℝ (Fin d)) :
    vecCesaroMean ω = fun (T : ℕ) ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T + 1), ω t := by rfl

@[simp, grind =]
theorem vecCesaroMean_apply (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    vecCesaroMean ω T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T + 1), ω t := by rfl

/-- Vector-valued positive-time Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ω t` over
`1 ≤ t ≤ T`. -/
def vecCesaroMeanIcc (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ω t

/-- Definitional unfolding of `vecCesaroMeanIcc`. -/
theorem vecCesaroMeanIcc_def (ω : ℕ → EuclideanSpace ℝ (Fin d)) :
    vecCesaroMeanIcc ω = fun (T : ℕ) ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ω t := by rfl

@[simp, grind =]
theorem vecCesaroMeanIcc_apply (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    vecCesaroMeanIcc ω T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ω t := by rfl

private lemma ae_tendsto_vecCesaro_of_coord
    {P : Measure (ℕ → EuclideanSpace ℝ (Fin d))} {π : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (fun x ↦ x) π)
    (hcoord : ∀ i : Fin d,
      (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ cesaroMeanIcc (fun x ↦ x i) ω T) atTop
        (𝓝 (∫ x, x i ∂π))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ cesaroMean (fun x ↦ x i) ω T) atTop
        (𝓝 (∫ x, x i ∂π)))) :
    (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ vecCesaroMeanIcc ω T) atTop (𝓝 (∫ x, x ∂π))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ vecCesaroMean ω T) atTop (𝓝 (∫ x, x ∂π))) := by
  have hproj : ∀ i : Fin d, ∫ x, x i ∂π = (∫ x, x ∂π) i := fun i ↦ by
    simpa using (EuclideanSpace.proj i).integral_comp_comm hint
  have toVec : ∀ {f : ℕ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)},
      (∀ i : Fin d, Tendsto (fun T ↦ f T i) atTop (𝓝 (v i))) → Tendsto f atTop (𝓝 v) := fun h ↦
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr h)).congr fun _ ↦ rfl
  refine ⟨(ae_all_iff.mpr fun i ↦ (hcoord i).1.mono fun ω hω ↦ by
      simpa [vecCesaroMeanIcc_apply, cesaroMeanIcc_apply, cesaroSumIcc_apply, hproj i] using hω
    ).mono fun _ h ↦ toVec h,
    (ae_all_iff.mpr fun i ↦ (hcoord i).2.mono fun ω hω ↦ by
      simpa [vecCesaroMean_apply, cesaroMean_apply, cesaroSum_apply, hproj i] using hω
    ).mono fun _ h ↦ toVec h⟩

end VectorCesaro

/-! ### 2. Jacobian Bounds, Contraction, and Tensor Maps -/

section LinearAndTensorTools
variable {d : ℕ}

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a + b) c, norm_add_le a b]
private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c e : E) :
    ‖a + b + c + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by
  linarith [norm_add_le (a + b + c) e, norm_add3_le a b c]
private lemma int_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Vec d)}
    {f : Vec d → E} (c : ℝ) (hf : Integrable f μ) : Integrable (fun x ↦ c • f x) μ := hf.smul c
private lemma int_add {E : Type*} [NormedAddCommGroup E] {μ : Measure (Vec d)}
    {f g : Vec d → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg
private lemma int_sub {E : Type*} [NormedAddCommGroup E] {μ : Measure (Vec d)}
    {f g : Vec d → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg
private lemma int_id_of {μ : Measure (Vec d)} (h : Integrable id μ) :
    Integrable (fun u ↦ u) μ := h

private lemma tendsto_ray_slope {V : Vec d → Vec d} {xStar : Vec d}
    (hdiff : DifferentiableAt ℝ V xStar) (v : Vec d) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (V (xStar + t • v) - V xStar))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ V xStar v)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
  have hd0 : HasFDerivAt V (fderiv ℝ V xStar) (xStar + (0 : ℝ) • v) := by
    simpa using hdiff.hasFDerivAt
  simpa [zero_smul, add_zero] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd0.comp_hasDerivAt 0 h1)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ show t ≠ 0 from ne_of_gt ht)

private lemma norm_fderiv_le_of_lipschitz {V : Vec d → Vec d} {xStar : Vec d} {ell : ℝ}
    (hlip : IsLipschitzOp V ell) (hdiff : DifferentiableAt ℝ V xStar) :
    ‖fderiv ℝ V xStar‖ ≤ ell := by
  refine ContinuousLinearMap.opNorm_le_bound _ hlip.pos.le fun v ↦
    le_of_tendsto (tendsto_ray_slope hdiff v).norm
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hl := hlip.bound xStar (xStar + t • v)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hl
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ht.le)).trans_eq (by field_simp [ht.ne'])

private lemma coercive_fderiv_of_wqsm {V : Vec d → Vec d} {xStar : Vec d} {mu : ℝ}
    (hwqsm : IsWQSM V xStar mu 0) (hdiff : DifferentiableAt ℝ V xStar) (v : Vec d) :
    mu * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ V xStar v) v := by
  have hVx : V xStar = 0 := mem_viSolutions_iff.mp hwqsm.mem_viSolutions
  refine ge_of_tendsto ((tendsto_ray_slope hdiff v).inner tendsto_const_nhds)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hb := hwqsm.bound (xStar + t • v)
  rw [add_sub_cancel_left, sub_zero, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht.le, mul_pow] at hb
  rw [hVx, sub_zero, real_inner_smul_left]
  have h1 : mu * (t * ‖v‖ ^ 2) ≤ inner ℝ (V (xStar + t • v)) v := by nlinarith
  exact (show mu * ‖v‖ ^ 2 = t⁻¹ * (mu * (t * ‖v‖ ^ 2)) by field_simp [ht.ne']).trans_le
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le))

private lemma norm_id_sub_smul_le {J : Vec d →L[ℝ] Vec d} {mu ell gamma : ℝ}
    (hmu : 0 < mu) (hell : 0 < ell) (hmul : mu ≤ ell)
    (hJ_coerc : ∀ v, mu * ‖v‖ ^ 2 ≤ inner ℝ (J v) v) (hJ_norm : ‖J‖ ≤ ell)
    (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2)) :
    let T := ContinuousLinearMap.id ℝ (Vec d) - gamma • J
    0 < mu * gamma ∧ ‖T‖ ^ 2 ≤ 1 - mu * gamma ∧ ‖T‖ ≤ 1 := by
  intro T
  have hmg_pos : 0 < mu * gamma := mul_pos hmu hg0
  have hmg_le : mu * gamma ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hgle hmu.le).trans
    (by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith)
  have h1mg : 0 ≤ 1 - mu * gamma := by linarith
  have hT_le : ‖T‖ ≤ Real.sqrt (1 - mu * gamma) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖T v‖ ^ 2 ≤ (1 - mu * gamma) * ‖v‖ ^ 2 := by
      have hexp := norm_sub_sq_real v (gamma • J v)
      rw [real_inner_smul_right, real_inner_comm (J v) v, norm_smul,
        Real.norm_of_nonneg hg0.le, mul_pow] at hexp
      have hJv : ‖J v‖ ^ 2 ≤ ell ^ 2 * ‖v‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((J.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJ_norm (norm_nonneg v))) 2
      have hge : gamma ^ 2 * ell ^ 2 ≤ mu * gamma := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * ell ^ 2)).mp hgle; nlinarith [hg0.le]
      have := mul_le_mul_of_nonneg_left hJv (sq_nonneg gamma)
      have := mul_le_mul_of_nonneg_left (hJ_coerc v) hg0.le
      have := mul_le_mul_of_nonneg_right hge (sq_nonneg ‖v‖)
      change ‖v - gamma • J v‖ ^ 2 ≤ _; rw [hexp]; linarith
    have hsq' : ‖T v‖ ^ 2 ≤ (Real.sqrt (1 - mu * gamma) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mg]; exact hsq
    nlinarith [norm_nonneg (T v), mul_nonneg (Real.sqrt_nonneg (1 - mu * gamma)) (norm_nonneg v)]
  exact ⟨hmg_pos, by simpa [Real.sq_sqrt h1mg] using pow_le_pow_left₀ (norm_nonneg T) hT_le 2,
    hT_le.trans (Real.sqrt_le_one.mpr (by linarith))⟩

private lemma norm_le_inv_mul_norm_sub_of_contraction {W : Type*} [NormedAddCommGroup W]
    {L : W → W} {c : ℝ} (hc : 0 < c) {A : W} (hL : ‖L A‖ ≤ (1 - c) * ‖A‖) :
    ‖A‖ ≤ c⁻¹ * ‖A - L A‖ := by
  have h1 : c * ‖A‖ ≤ ‖A - L A‖ := by linarith [norm_sub_norm_le A (L A)]
  exact (show ‖A‖ = c⁻¹ * (c * ‖A‖) by field_simp [hc.ne']).trans_le
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le))

private def insMode (e : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d)) :
    Vec d →L[ℝ] Tensor2 d →L[ℝ] Tensor3 d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ WithLp.toLp 2 fun p ↦ a (e p).1 * A (e p).2
          map_add' := fun _ _ ↦ by ext p; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
      map_add' := fun _ _ ↦ by ext A p; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext A p; simp [mul_assoc] }

private lemma norm_insMode (e : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d))
    (a : Vec d) (A : Tensor2 d) : ‖insMode e a A‖ = ‖a‖ * ‖A‖ := by
  have hsq : ‖insMode e a A‖ ^ 2 = (‖a‖ * ‖A‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ p : Fin d × Fin d × Fin d, ‖insMode e a A p‖ ^ 2
        = ∑ q : Fin d × (Fin d × Fin d), ‖a q.1 * A q.2‖ ^ 2 :=
            e.sum_comp (fun q : Fin d × (Fin d × Fin d) ↦ ‖a q.1 * A q.2‖ ^ 2)
      _ = ∑ i : Fin d, ∑ r : Fin d × Fin d, ‖a i‖ ^ 2 * ‖A r‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              rw [norm_mul, mul_pow]
      _ = (∑ i : Fin d, ‖a i‖ ^ 2) * ∑ r : Fin d × Fin d, ‖A r‖ ^ 2 :=
            (Finset.sum_mul_sum _ _ _ _).symm
  nlinarith [norm_nonneg (insMode e a A), mul_nonneg (norm_nonneg a) (norm_nonneg A), hsq]

private def insEquiv1 (d : ℕ) : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d) := Equiv.refl _
private def insEquiv2 (d : ℕ) : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d) where
  toFun p := (p.2.1, p.1, p.2.2); invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl; right_inv _ := rfl
private def insEquiv3 (d : ℕ) : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d) where
  toFun p := (p.2.2, p.1, p.2.1); invFun q := (q.2.1, q.2.2, q.1)
  left_inv _ := rfl; right_inv _ := rfl

private lemma insMode_equiv1_tensor2 (a u v : Vec d) :
    insMode (insEquiv1 d) a (tensor2 u v) = tensor3 a u v := by
  ext p; change a p.1 * tensor2 u v (p.2.1, p.2.2) = _; simp [mul_assoc]
private lemma insMode_equiv2_tensor2 (a u v : Vec d) :
    insMode (insEquiv2 d) a (tensor2 u v) = tensor3 u a v := by
  ext p; change a p.2.1 * tensor2 u v (p.1, p.2.2) = _; simp; ring
private lemma insMode_equiv3_tensor2 (a u v : Vec d) :
    insMode (insEquiv3 d) a (tensor2 u v) = tensor3 u v a := by
  ext p; change a p.2.2 * tensor2 u v (p.1, p.2.1) = _; simp; ring

private def symm2 (d : ℕ) : Tensor2 d →L[ℝ] Tensor2 d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun p ↦ A p + A (p.2, p.1)
      map_add' := fun _ _ ↦ by ext p; simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_add] }

private lemma symm2_tensor2 (u v : Vec d) : symm2 d (tensor2 u v) = tensor2 u v + tensor2 v u := by
  ext p; change tensor2 u v p + tensor2 u v (p.2, p.1) = _; simp [mul_comm]

private lemma norm_symm2_le (A : Tensor2 d) : ‖symm2 d A‖ ≤ 2 * ‖A‖ := by
  let At : Tensor2 d := WithLp.toLp 2 fun p ↦ A (p.2, p.1)
  have hAt : ‖At‖ = ‖A‖ := by
    have hsq : ‖At‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (Equiv.prodComm (Fin d) (Fin d)).sum_comp (fun p ↦ ‖A p‖ ^ 2)
    nlinarith [norm_nonneg At, norm_nonneg A, hsq]
  have heq : symm2 d A = A + At := by ext p; rfl
  rw [heq]; linarith [norm_add_le A At, hAt]

private def contractR23
    (M2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Vec d) (Vec d)) : Tensor3 d →L[ℝ] Tensor2 d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ ∑ p : Fin d × Fin d × Fin d,
        B p • tensor2 (EuclideanSpace.single p.1 (1 : ℝ))
          (M2 ![EuclideanSpace.single p.2.1 (1 : ℝ), EuclideanSpace.single p.2.2 (1 : ℝ)])
      map_add' := fun _ _ ↦ by simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp_rw [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

private lemma contractR23_tensor3
    (M2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Vec d) (Vec d)) (y : Vec d) :
    contractR23 M2 (tensor3 y y y) = tensor2 y (M2 (fun _ ↦ y)) := by
  have hsum : ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) = y := by
    ext j; simp [Pi.single_apply]
  have h2 : ∑ q : Fin d × Fin d, (y q.1 * y q.2) •
      M2 ![EuclideanSpace.single q.1 (1 : ℝ), EuclideanSpace.single q.2 (1 : ℝ)] =
      M2 (fun _ ↦ y) := by simpa [evalIterated2OnT2_def] using evalIterated2OnT2_tensor2 M2 y
  change ∑ p : Fin d × Fin d × Fin d, tensor3 y y y p •
    tensor2 (EuclideanSpace.single p.1 (1 : ℝ))
      (M2 ![EuclideanSpace.single p.2.1 (1 : ℝ), EuclideanSpace.single p.2.2 (1 : ℝ)]) = _
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : Fin d, ∑ q : Fin d × Fin d, tensor3 y y y (i, q) •
      tensor2 (EuclideanSpace.single i (1 : ℝ))
        (M2 ![EuclideanSpace.single q.1 (1 : ℝ), EuclideanSpace.single q.2 (1 : ℝ)]) =
      y i • tensor2 (EuclideanSpace.single i (1 : ℝ)) (M2 (fun _ ↦ y)) := fun i ↦ by
    let L : Vec d →ₗ[ℝ] Tensor2 d :=
      { toFun := tensor2 (EuclideanSpace.single i (1 : ℝ))
        map_add' := tensor2_add_right _, map_smul' := fun c v ↦ tensor2_smul_right c _ v }
    have hs : ∀ q : Fin d × Fin d, tensor3 y y y (i, q) •
        tensor2 (EuclideanSpace.single i (1 : ℝ))
          (M2 ![EuclideanSpace.single q.1 (1 : ℝ), EuclideanSpace.single q.2 (1 : ℝ)]) =
        y i • L ((y q.1 * y q.2) •
          M2 ![EuclideanSpace.single q.1 (1 : ℝ), EuclideanSpace.single q.2 (1 : ℝ)]) := fun q ↦ by
      change _ = y i • tensor2 _ _; rw [tensor3_apply, mul_assoc, tensor2_smul_right, smul_smul]
    simp_rw [hs, ← Finset.smul_sum, ← map_sum, h2]; rfl
  let R : Vec d →ₗ[ℝ] Tensor2 d :=
    { toFun := fun u ↦ tensor2 u (M2 (fun _ ↦ y))
      map_add' := fun u₁ u₂ ↦ tensor2_add_left u₁ u₂ _
      map_smul' := fun c u ↦ tensor2_smul_left c u _ }
  have hl : ∀ i : Fin d, y i • tensor2 (EuclideanSpace.single i (1 : ℝ)) (M2 (fun _ ↦ y)) =
      R (y i • EuclideanSpace.single i (1 : ℝ)) := fun i ↦ (map_smul R (y i) _).symm
  simp_rw [hterm, hl, ← map_sum, hsum]; rfl

end LinearAndTensorTools

/-! ### 3. Stationarity Identities and Moment-Tensor Expansions -/

section BiasExpansionProof
variable {d : ℕ}

private lemma pow_le_one_add_pow4 {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : k ≤ 4) :
    r ^ k ≤ 1 + r ^ 4 := by
  by_cases h1 : r ≤ 1
  · exact (pow_le_one₀ hr h1).trans (le_add_of_nonneg_right (by positivity))
  · push Not at h1; exact (pow_le_pow_right₀ h1.le hk).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_of_poly4 {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {xStar : Vec d}
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) μ) {Φ : Vec d → E} (hcont : Continuous Φ)
    {K : ℝ} (hbd : ∀ x, ‖Φ x‖ ≤ K * (1 + ‖x - xStar‖ ^ 4)) : Integrable Φ μ :=
  (((integrable_const (1 : ℝ)).add h4).const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hbd)

private lemma integrable_sub_xStar {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {xStar : Vec d}
    (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) μ) : Integrable (fun x ↦ x - xStar) μ :=
  integrable_of_poly4 h4 (continuous_id.sub continuous_const) (K := 1) fun x ↦ by
    simpa using pow_le_one_add_pow4 (norm_nonneg (x - xStar)) (k := 1) (by norm_num)

private lemma integrable_norm_sq_of_pow4 {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    {xStar : Vec d} (h4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) μ) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) μ :=
  integrable_norm_pow_of_le (continuous_id.sub continuous_const).aestronglyMeasurable
    (by norm_num : 2 ≤ 4) h4

private lemma covTensor_norm_le {sigma : ℝ} {νU : Kernel (Vec d) (Vec d)}
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (x : Vec d) :
    ‖covTensor νU x‖ ≤ ‖covToT2 (d := d)‖ * sigma ^ 2 := by
  obtain ⟨_, _, _, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  rw [covTensor_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_noiseCovOp_le (hvar x).1).trans (hvar x).2) (norm_nonneg _))

private lemma norm_integral_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Vec d)} {f : Vec d → E} {g : Vec d → ℝ} {c M : ℝ} (hc : 0 ≤ c)
    (hf : Integrable f μ) (hg : Integrable g μ) (hbd : ∀ x, ‖f x‖ ≤ c * g x)
    (hM : ∫ x, g x ∂μ ≤ M) : ‖∫ x, f x ∂μ‖ ≤ c * M :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono hf.norm (hg.const_mul c) hbd).trans <| by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM hc

private lemma sgda_invariant_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Vec d → Vec d} {xStar : Vec d} {νU : Kernel (Vec d) (Vec d)}
    [IsMarkovKernel νU] {π : Measure (Vec d)} [IsProbabilityMeasure π] (hV : Measurable V)
    (gamma : ℝ) (hπ : (sgdaKernel V gamma νU).Invariant π)
    (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π) {Φ : Vec d → E} (hcont : Continuous Φ)
    {K : ℝ} (hbd : ∀ x, ‖Φ x‖ ≤ K * (1 + ‖x - xStar‖ ^ 4)) :
    ∫ x, Φ x ∂π = ∫ x, ∫ u, Φ (sgdaStep V gamma x u) ∂(νU x) ∂π := by
  have hint' : Integrable Φ ((sgdaKernel V gamma νU) ∘ₘ π) := by
    rw [hπ]; exact integrable_of_poly4 h4π hcont hbd
  rw [Measure.comp_eq_comp_const_apply] at hint'
  have heq : ∫ y, Φ y ∂π = ∫ x, ∫ y, Φ y ∂(sgdaKernel V gamma νU x) ∂π := by
    conv_lhs => rw [← hπ, Measure.comp_eq_comp_const_apply]
    simpa [Kernel.const_apply] using Kernel.integral_comp hint'
  rw [heq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hm : Measurable (sgdaStep V gamma x) :=
    (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
  rw [sgdaKernel_apply hV gamma νU x, integral_map hm.aemeasurable hcont.aestronglyMeasurable]

private lemma sgda_invariant_integral_V_eq_zero {V : Vec d → Vec d} {xStar : Vec d}
    {ell sigma gamma : ℝ} {νU : Kernel (Vec d) (Vec d)} {π : Measure (Vec d)}
    [IsProbabilityMeasure π] (hlip : IsLipschitzOp V ell) (hVx : V xStar = 0)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hg0 : 0 < gamma)
    (hπ : (sgdaKernel V gamma νU).Invariant π) (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π) :
    Integrable (fun x ↦ x - xStar) π ∧ Integrable V π ∧ ∫ x, V x ∂π = 0 := by
  obtain ⟨_, _, hmean, _⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hint_y := integrable_sub_xStar h4π
  have hint_V : Integrable V π := integrable_of_poly4 h4π hlip.continuous (K := ell) fun x ↦ by
    have h1 : ‖V x‖ ≤ ell * ‖x - xStar‖ := by simpa [hVx] using hlip.bound xStar x
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_one_add_pow4 (norm_nonneg (x - xStar)) (k := 1) (by norm_num))
      hlip.pos.le)
  have hstat := sgda_invariant_integral_eq hlip.measurable gamma hπ h4π
    (Φ := fun x ↦ x - xStar) (continuous_id.sub continuous_const) (K := 1) fun x ↦ by
      simpa using pow_le_one_add_pow4 (norm_nonneg (x - xStar)) (k := 1) (by norm_num)
  have hinner : ∀ x, ∫ u, (sgdaStep V gamma x u - xStar) ∂(νU x) =
      (x - xStar) - gamma • V x := fun x ↦ by
    have hrew : (fun u ↦ sgdaStep V gamma x u - xStar) =
        fun u ↦ ((x - xStar) - gamma • V x) - gamma • u := funext fun u ↦ by
      simp [sgdaStep_apply]; abel
    rw [hrew, integral_sub (integrable_const _) (int_smul gamma (int_id_of (hmean x).1)),
      integral_const, probReal_univ, one_smul, integral_smul, (hmean x).2, smul_zero, sub_zero]
  simp_rw [hinner] at hstat
  rw [integral_sub hint_y (int_smul gamma hint_V), integral_smul] at hstat
  exact ⟨hint_y, hint_V, (smul_eq_zero.mp (sub_eq_self.mp hstat.symm)).resolve_left hg0.ne'⟩

private lemma insMode_cov_integral_bound {xStar : Vec d} {sigma G gamma B2 M2_c K1 : ℝ}
    {νU : Kernel (Vec d) (Vec d)} {π : Measure (Vec d)} [IsProbabilityMeasure π]
    (e : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d)) (hcov_cd : ContDiff ℝ 3 (covTensor νU))
    (hcov_d1 : ∀ z, ‖iteratedFDeriv ℝ 1 (covTensor νU) z‖ ≤ ‖covToT2 (d := d)‖ * G)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hB2 : 0 ≤ B2) (hG : 0 < G)
    (hg0 : 0 < gamma) (hg1 : gamma ≤ 1) {T : Vec d →L[ℝ] Vec d} (hT1 : ‖T‖ ≤ 1)
    {R2 : Vec d → Vec d} (hR2_cont : Continuous R2) (hR2_bd : ∀ x, ‖R2 x‖ ≤ B2 * ‖x - xStar‖ ^ 2)
    (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π) (hm2_le : ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ M2_c * gamma)
    (hm1_le : ‖∫ x, (x - xStar) ∂π‖ ≤ K1 * gamma) :
    let a := fun x ↦ T (x - xStar) - gamma • R2 x
    Integrable (fun x ↦ insMode e (a x) (covTensor νU x)) π ∧
      ‖∫ x, insMode e (a x) (covTensor νU x) ∂π‖ ≤
        (‖covTensor νU xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
          ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c) * gamma := by
  intro a
  have hC_lip : ∀ x, ‖covTensor νU x - covTensor νU xStar‖ ≤
      (‖covToT2 (d := d)‖ * G) * ‖x - xStar‖ := fun x ↦ by
    simpa [add_sub_cancel, iteratedFDeriv_zero_apply] using taylor_order_norm_le (n := 0)
      (B := ‖covToT2 (d := d)‖ * G) (hcov_cd.of_le (by norm_num)) hcov_d1 xStar (x - xStar)
  have hint_y := integrable_sub_xStar h4π; have h2π := integrable_norm_sq_of_pow4 h4π
  let f1 := fun x ↦ insMode e (T (x - xStar)) (covTensor νU xStar)
  let f2 := fun x ↦ insMode e (T (x - xStar)) (covTensor νU x - covTensor νU xStar)
  let f3 := fun x ↦ gamma • insMode e (R2 x) (covTensor νU x)
  have hT_cont : Continuous (fun x ↦ T (x - xStar)) :=
    T.continuous.comp (continuous_id.sub continuous_const)
  have hTy_le : ∀ x, ‖T (x - xStar)‖ ≤ ‖x - xStar‖ := fun x ↦
    (T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hT1 (norm_nonneg (x - xStar)))
  have hf1_int : Integrable f1 π :=
    ((insMode e).flip (covTensor νU xStar) ∘L T).integrable_comp hint_y
  have hf2_bd : ∀ x, ‖f2 x‖ ≤ (‖covToT2 (d := d)‖ * G) * ‖x - xStar‖ ^ 2 := fun x ↦ by
    rw [show ‖f2 x‖ = ‖T (x - xStar)‖ * ‖covTensor νU x - covTensor νU xStar‖ from
      norm_insMode e _ _]
    exact (mul_le_mul (hTy_le x) (hC_lip x) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hf3_bd : ∀ x, ‖f3 x‖ ≤ (‖covToT2 (d := d)‖ * sigma ^ 2 * B2) * ‖x - xStar‖ ^ 2 := fun x ↦ by
    rw [show ‖f3 x‖ = gamma * (‖R2 x‖ * ‖covTensor νU x‖) by
      simp [f3, norm_smul, Real.norm_of_nonneg hg0.le, norm_insMode]]
    have := mul_le_mul (hR2_bd x) (covTensor_norm_le hνU x) (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : 0 ≤ ‖R2 x‖ * ‖covTensor νU x‖); linarith
  have hf2_int : Integrable f2 π := (h2π.const_mul _).mono'
    (((insMode e).continuous.comp hT_cont).clm_apply
      (hcov_cd.continuous.sub continuous_const)).aestronglyMeasurable (Eventually.of_forall hf2_bd)
  have hf3_int : Integrable f3 π := (h2π.const_mul _).mono'
    ((((insMode e).continuous.comp hR2_cont).clm_apply
      hcov_cd.continuous).const_smul gamma).aestronglyMeasurable (Eventually.of_forall hf3_bd)
  have h12_int := int_add hf1_int hf2_int
  have hsplit : (fun x ↦ insMode e (a x) (covTensor νU x)) = fun x ↦ f1 x + f2 x - f3 x :=
    funext fun x ↦ by simp [a, f1, f2, f3]; abel
  refine ⟨hsplit ▸ int_sub h12_int hf3_int, ?_⟩
  rw [hsplit, integral_sub h12_int hf3_int, integral_add hf1_int hf2_int]
  have hn1 : ‖∫ x, f1 x ∂π‖ ≤ ‖covTensor νU xStar‖ * K1 * gamma := by
    rw [show ∫ x, f1 x ∂π = insMode e (T (∫ x, (x - xStar) ∂π)) (covTensor νU xStar) from
        ((insMode e).flip (covTensor νU xStar) ∘L T).integral_comp_comm hint_y, norm_insMode]
    have hTv := ((T.le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right hT1 (norm_nonneg _))).trans hm1_le
    exact (mul_le_mul_of_nonneg_right hTv (norm_nonneg _)).trans_eq (by ring)
  have hn2 : ‖∫ x, f2 x ∂π‖ ≤ ‖covToT2 (d := d)‖ * G * M2_c * gamma :=
    (norm_integral_le_mul (by positivity) hf2_int h2π hf2_bd hm2_le).trans_eq (by ring)
  have hn3 : ‖∫ x, f3 x ∂π‖ ≤ ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c * gamma :=
    (norm_integral_le_mul (by positivity) hf3_int h2π hf3_bd hm2_le).trans_eq (by ring)
  linarith [norm_sub_le ((∫ x, f1 x ∂π) + ∫ x, f2 x ∂π) (∫ x, f3 x ∂π),
    norm_add_le (∫ x, f1 x ∂π) (∫ x, f2 x ∂π)]

private lemma covTensor_sub_integral_bound {xStar : Vec d} {G M2_c K1 gamma : ℝ}
    {νU : Kernel (Vec d) (Vec d)} {π : Measure (Vec d)} [IsProbabilityMeasure π]
    (hG : 0 < G) (hcov_cd : ContDiff ℝ 3 (covTensor νU))
    (hcov_d2 : ∀ z, ‖iteratedFDeriv ℝ 2 (covTensor νU) z‖ ≤ ‖covToT2 (d := d)‖ * G)
    (hcov_int : Integrable (fun x ↦ covTensor νU x) π)
    (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π)
    (hm2_le : ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ M2_c * gamma)
    (hm1_le : ‖∫ x, (x - xStar) ∂π‖ ≤ K1 * gamma) :
    ‖gamma ^ 2 • ∫ x, (covTensor νU x - covTensor νU xStar) ∂π‖ ≤
      (‖fderiv ℝ (covTensor νU) xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c) * gamma ^ 3 := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg gamma)]
  have hint_y := integrable_sub_xStar h4π; have h2π := integrable_norm_sq_of_pow4 h4π
  let dC := fderiv ℝ (covTensor νU) xStar
  let RC := fun x ↦ (covTensor νU x - covTensor νU xStar) - dC (x - xStar)
  have hRC_bd : ∀ x, ‖RC x‖ ≤ (‖covToT2 (d := d)‖ * G) * ‖x - xStar‖ ^ 2 := fun x ↦ by
    simpa [RC, dC, add_sub_cancel, sub_add_eq_sub_sub] using
      taylor_order1_norm_le (hcov_cd.of_le (by norm_num)) hcov_d2 xStar (x - xStar)
  have hRC_int : Integrable RC π :=
    (hcov_int.sub (integrable_const _)).sub (dC.integrable_comp hint_y)
  have h1 : ‖∫ x, (covTensor νU x - covTensor νU xStar) ∂π‖ ≤
      (‖dC‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c) * gamma := by
    rw [show (fun x ↦ covTensor νU x - covTensor νU xStar) = fun x ↦ dC (x - xStar) + RC x from
        funext fun x ↦ by simp [RC],
      integral_add (dC.integrable_comp hint_y) hRC_int, dC.integral_comp_comm hint_y]
    have := (dC.le_opNorm _).trans (mul_le_mul_of_nonneg_left hm1_le (norm_nonneg dC))
    have : ‖∫ x, RC x ∂π‖ ≤ ‖covToT2 (d := d)‖ * G * M2_c * gamma :=
      (norm_integral_le_mul (by positivity) hRC_int h2π hRC_bd hm2_le).trans_eq (by ring)
    linarith [norm_add_le (dC (∫ x, (x - xStar) ∂π)) (∫ x, RC x ∂π)]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg gamma)).trans_eq (by ring)

private lemma tensor3_expand_sub_smul (a u : Vec d) (gamma : ℝ) :
    tensor3 (a - gamma • u) (a - gamma • u) (a - gamma • u) =
      tensor3 a a a - gamma • (tensor3 a a u + tensor3 a u a + tensor3 u a a)
      + gamma ^ 2 • (insMode (insEquiv1 d) a (tensor2 u u) +
          insMode (insEquiv2 d) a (tensor2 u u) + insMode (insEquiv3 d) a (tensor2 u u))
      - gamma ^ 3 • tensor3 u u u := by
  rw [insMode_equiv1_tensor2, insMode_equiv2_tensor2, insMode_equiv3_tensor2]
  ext p
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tensor3_apply]; ring

private lemma tensor3_det_diff_norm_le {z r : Vec d} {y ell B2 gamma : ℝ}
    (hy : 0 ≤ y) (hell : 0 ≤ ell) (hB2 : 0 ≤ B2) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1)
    (hz : ‖z‖ ≤ y) (hr1 : ‖r‖ ≤ gamma * (2 * ell * y)) (hr2 : ‖r‖ ≤ gamma * (B2 * y ^ 2)) :
    ‖tensor3 (z - r) (z - r) (z - r) - tensor3 z z z‖ ≤
      gamma * (3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2) * y ^ 4 := by
  have hexp : tensor3 (z - r) (z - r) (z - r) - tensor3 z z z =
      - (tensor3 z z r + tensor3 z r z + tensor3 r z z)
      + (tensor3 z r r + tensor3 r z r + tensor3 r r z) - tensor3 r r r := by
    ext p; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, tensor3_apply]; ring
  rw [hexp]
  have ht1 : ‖z‖ * ‖z‖ * ‖r‖ ≤ gamma * B2 * y ^ 4 :=
    (mul_le_mul (mul_le_mul hz hz (norm_nonneg _) hy) hr2 (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht2 : ‖z‖ * ‖r‖ * ‖r‖ ≤ gamma * (2 * ell * B2) * y ^ 4 :=
    ((mul_le_mul (mul_le_mul hz hr1 (norm_nonneg _) hy) hr2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (by nlinarith : gamma ^ 2 ≤ gamma)
        (by positivity : 0 ≤ 2 * ell * B2 * y ^ 4)).trans_eq (by ring))
  have ht3 : ‖r‖ * ‖r‖ * ‖r‖ ≤ gamma * (4 * ell ^ 2 * B2) * y ^ 4 :=
    ((mul_le_mul (mul_le_mul hr1 hr1 (norm_nonneg _) (by positivity)) hr2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg gamma] : gamma ^ 3 ≤ gamma)
        (by positivity : 0 ≤ 4 * ell ^ 2 * B2 * y ^ 4)).trans_eq (by ring))
  have h1 := norm_sub_le (-(tensor3 z z r + tensor3 z r z + tensor3 r z z) +
    (tensor3 z r r + tensor3 r z r + tensor3 r r z)) (tensor3 r r r)
  have h2 := norm_add_le (-(tensor3 z z r + tensor3 z r z + tensor3 r z z))
    (tensor3 z r r + tensor3 r z r + tensor3 r r z)
  rw [norm_neg] at h2
  have h3 := norm_add3_le (tensor3 z z r) (tensor3 z r z) (tensor3 r z z)
  have h4 := norm_add3_le (tensor3 z r r) (tensor3 r z r) (tensor3 r r z)
  simp only [norm_tensor3] at h1 h2 h3 h4
  have : ‖z‖ * ‖r‖ * ‖z‖ = ‖z‖ * ‖z‖ * ‖r‖ := by ring
  have : ‖r‖ * ‖z‖ * ‖z‖ = ‖z‖ * ‖z‖ * ‖r‖ := by ring
  have : ‖r‖ * ‖z‖ * ‖r‖ = ‖z‖ * ‖r‖ * ‖r‖ := by ring
  have : ‖r‖ * ‖r‖ * ‖z‖ = ‖z‖ * ‖r‖ * ‖r‖ := by ring
  linarith

private lemma integrable_tensor3_of_pow4 {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun u ↦ ‖u‖ ^ 4) μ) : Integrable (fun u ↦ tensor3 u u u) μ :=
  (int_add (integrable_const (1 : ℝ)) h4).mono'
    (continuous_tensor3.comp (continuous_id.prodMk
      (continuous_id.prodMk continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      rw [show ‖tensor3 u u u‖ = ‖u‖ ^ 3 by simp [norm_tensor3, pow_succ]]
      exact pow_le_one_add_pow4 (norm_nonneg u) (by norm_num))

private lemma sgda_invariant_moment3_bound {V : Vec d → Vec d} {xStar : Vec d}
    {mu ell sigma deltaKyrt G B2 M2_c M4_c K1 gamma : ℝ} {νU : Kernel (Vec d) (Vec d)}
    {π : Measure (Vec d)} [IsProbabilityMeasure π] (hmu : 0 < mu) (hlip : IsLipschitzOp V ell)
    (hVx : V xStar = 0) (hV_cd4 : ContDiff ℝ 4 V) (hB2 : 0 ≤ B2)
    (hB2_bd : ∀ z, ‖iteratedFDeriv ℝ 2 V z‖ ≤ B2) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hG : 0 < G)
    (h4 : ∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) < deltaKyrt ^ 4)
    (hcov_cd : ContDiff ℝ 3 (covTensor νU))
    (hcov_d1 : ∀ z, ‖iteratedFDeriv ℝ 1 (covTensor νU) z‖ ≤ ‖covToT2 (d := d)‖ * G)
    (hJ_coerc : ∀ v, mu * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ V xStar v) v)
    (hJ_norm : ‖fderiv ℝ V xStar‖ ≤ ell) (hmul : mu ≤ ell)
    (hg0 : 0 < gamma) (hg1 : gamma ≤ 1) (hgle : gamma ≤ mu / (2 * ell ^ 2))
    (hπ : (sgdaKernel V gamma νU).Invariant π) (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π)
    (hm2_le : ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ M2_c * gamma)
    (hm4_le : ∫ x, ‖x - xStar‖ ^ 4 ∂π ≤ M4_c * gamma ^ 2)
    (hm1_le : ‖∫ x, (x - xStar) ∂π‖ ≤ K1 * gamma) :
    let K3 := mu⁻¹ * ((3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2) * M4_c +
      3 * (‖covTensor νU xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
        ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c) + (1 + deltaKyrt ^ 4))
    Integrable (fun x ↦ tensor3 (x - xStar) (x - xStar) (x - xStar)) π ∧
      ‖∫ x, tensor3 (x - xStar) (x - xStar) (x - xStar) ∂π‖ ≤ K3 * gamma ^ 2 := by
  intro K3
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  let J := fderiv ℝ V xStar; let T := ContinuousLinearMap.id ℝ (Vec d) - gamma • J
  have hT := norm_id_sub_smul_le hmu hlip.pos hmul hJ_coerc hJ_norm hg0 hgle
  let R2 := fun x ↦ V x - J (x - xStar)
  have hR2_cont : Continuous R2 :=
    hlip.continuous.sub (J.continuous.comp (continuous_id.sub continuous_const))
  have hR2_lip : ∀ x, ‖R2 x‖ ≤ 2 * ell * ‖x - xStar‖ := fun x ↦ by
    have h1 : ‖V x‖ ≤ ell * ‖x - xStar‖ := by simpa [hVx] using hlip.bound xStar x
    have h2 := (J.le_opNorm (x - xStar)).trans (mul_le_mul_of_nonneg_right hJ_norm (norm_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith)
  have hR2_quad : ∀ x, ‖R2 x‖ ≤ B2 * ‖x - xStar‖ ^ 2 := fun x ↦ by
    simpa [R2, J, hVx, add_sub_cancel] using
      taylor_order1_norm_le (hV_cd4.of_le (by norm_num)) hB2_bd xStar (x - xStar)
  let Φ3 := fun x ↦ tensor3 (x - xStar) (x - xStar) (x - xStar)
  have hΦ3_cont : Continuous Φ3 :=
    continuous_tensor3.comp ((continuous_id.sub continuous_const).prodMk
      ((continuous_id.sub continuous_const).prodMk (continuous_id.sub continuous_const)))
  have hΦ3_bd : ∀ x, ‖Φ3 x‖ ≤ 1 * (1 + ‖x - xStar‖ ^ 4) := fun x ↦ by
    rw [show ‖Φ3 x‖ = ‖x - xStar‖ ^ 3 by simp [Φ3, norm_tensor3, pow_succ], one_mul]
    exact pow_le_one_add_pow4 (norm_nonneg _) (by norm_num)
  have hΦ3_int : Integrable Φ3 π := integrable_of_poly4 h4π hΦ3_cont hΦ3_bd
  refine ⟨hΦ3_int, ?_⟩
  let M3 : Tensor3 d := ∫ x, Φ3 x ∂π; let a := fun x ↦ T (x - xStar) - gamma • R2 x
  have hstat := sgda_invariant_integral_eq hlip.measurable gamma hπ h4π hΦ3_cont hΦ3_bd
  have hinner : ∀ x, ∫ u, Φ3 (sgdaStep V gamma x u) ∂(νU x) =
      tensor3 (a x) (a x) (a x) + gamma ^ 2 • (insMode (insEquiv1 d) (a x) (covTensor νU x) +
        insMode (insEquiv2 d) (a x) (covTensor νU x) + insMode (insEquiv3 d) (a x) (covTensor νU x))
      - gamma ^ 3 • ∫ u, tensor3 u u u ∂(νU x) := fun x ↦ by
    let L : Vec d →L[ℝ] Tensor3 d := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ tensor3 (a x) (a x) u + tensor3 (a x) u (a x) + tensor3 u (a x) (a x)
        map_add' := fun _ _ ↦ by rw [tensor3_add_right, tensor3_add_mid, tensor3_add_left]; abel
        map_smul' := fun _ _ ↦ by
          simp only [tensor3_smul_right, tensor3_smul_mid, tensor3_smul_left,
            RingHom.id_apply, smul_add] }
    let Q : Tensor2 d →L[ℝ] Tensor3 d :=
      insMode (insEquiv1 d) (a x) + insMode (insEquiv2 d) (a x) + insMode (insEquiv3 d) (a x)
    have hrew : (fun u ↦ Φ3 (sgdaStep V gamma x u)) = fun u ↦
        tensor3 (a x) (a x) (a x) - gamma • L u + gamma ^ 2 • Q (tensor2 u u) -
          gamma ^ 3 • tensor3 u u u := funext fun u ↦ by
      have hstep : sgdaStep V gamma x u - xStar = a x - gamma • u := by
        simp [sgdaStep_apply, a, T, R2, smul_add, smul_sub]; abel
      simp only [Φ3, hstep, L, Q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, add_apply]
      exact tensor3_expand_sub_smul (a x) u gamma
    have hL_int := int_smul gamma (L.integrable_comp (int_id_of (hmean x).1))
    have hL_zero : ∫ u, L u ∂(νU x) = 0 := by
      simpa [(hmean x).2] using L.integral_comp_comm (hmean x).1
    have ht2 := integral_tensor2_eq_covTensor (hvar x).1
    have hQ_int := int_smul (gamma ^ 2) (Q.integrable_comp ht2.1)
    have hQ_eq : ∫ u, Q (tensor2 u u) ∂(νU x) = Q (covTensor νU x) := by
      simpa [ht2.2] using Q.integral_comp_comm ht2.1
    have h01 := int_sub (integrable_const (tensor3 (a x) (a x) (a x))) hL_int
    rw [hrew, integral_sub (int_add h01 hQ_int)
        (int_smul (gamma ^ 3) (integrable_tensor3_of_pow4 (h4 x).1)),
      integral_add h01 hQ_int, integral_sub (integrable_const _) hL_int, integral_const,
      probReal_univ, one_smul, integral_smul, hL_zero, smul_zero, sub_zero,
      integral_smul, hQ_eq, integral_smul]; rfl
  let D3 := fun x ↦
    tensor3 (a x) (a x) (a x) - tensor3 (T (x - xStar)) (T (x - xStar)) (T (x - xStar))
  let C3 := fun x ↦ insMode (insEquiv1 d) (a x) (covTensor νU x) +
    insMode (insEquiv2 d) (a x) (covTensor νU x) + insMode (insEquiv3 d) (a x) (covTensor νU x)
  let U3 := fun x ↦ ∫ u, tensor3 u u u ∂(νU x)
  have hD3_bd : ∀ x, ‖D3 x‖ ≤
      (gamma * (3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2)) * ‖x - xStar‖ ^ 4 := fun x ↦
    tensor3_det_diff_norm_le (norm_nonneg _) hlip.pos.le hB2 hg0.le hg1
      ((T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hT.2.2 (norm_nonneg _)))
      (by rw [norm_smul, Real.norm_of_nonneg hg0.le]
          exact mul_le_mul_of_nonneg_left (hR2_lip x) hg0.le)
      (by rw [norm_smul, Real.norm_of_nonneg hg0.le]
          exact mul_le_mul_of_nonneg_left (hR2_quad x) hg0.le)
  have hT_cont : Continuous (fun x ↦ T (x - xStar)) :=
    T.continuous.comp (continuous_id.sub continuous_const)
  have ha_cont : Continuous a := hT_cont.sub (hR2_cont.const_smul gamma)
  have hD3_int : Integrable D3 π := (h4π.const_mul _).mono'
    ((continuous_tensor3.comp (ha_cont.prodMk (ha_cont.prodMk ha_cont))).sub
      (continuous_tensor3.comp (hT_cont.prodMk (hT_cont.prodMk hT_cont)))).aestronglyMeasurable
    (Eventually.of_forall hD3_bd)
  have hc1 := insMode_cov_integral_bound (insEquiv1 d) hcov_cd hcov_d1 hνU hB2 hG hg0 hg1 hT.2.2
    hR2_cont hR2_quad h4π hm2_le hm1_le
  have hc2 := insMode_cov_integral_bound (insEquiv2 d) hcov_cd hcov_d1 hνU hB2 hG hg0 hg1 hT.2.2
    hR2_cont hR2_quad h4π hm2_le hm1_le
  have hc3 := insMode_cov_integral_bound (insEquiv3 d) hcov_cd hcov_d1 hνU hB2 hG hg0 hg1 hT.2.2
    hR2_cont hR2_quad h4π hm2_le hm1_le
  have hC12_int := int_add hc1.1 hc2.1; have hC3_int : Integrable C3 π := int_add hC12_int hc3.1
  have hU3_bd : ∀ x, ‖U3 x‖ ≤ 1 + deltaKyrt ^ 4 := fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono (integrable_tensor3_of_pow4 (h4 x).1).norm
        (int_add (integrable_const (1 : ℝ)) (h4 x).1) fun u ↦ by
          rw [show ‖tensor3 u u u‖ = ‖u‖ ^ 3 by simp [norm_tensor3, pow_succ]]
          exact pow_le_one_add_pow4 (norm_nonneg u) (by norm_num)).trans ?_
    rw [integral_add (integrable_const _) (h4 x).1, integral_const, probReal_univ, smul_eq_mul,
      mul_one]; linarith [(h4 x).2]
  have hU3_int : Integrable U3 π := (integrable_const (1 + deltaKyrt ^ 4)).mono'
    (continuous_tensor3.comp (continuous_id.prodMk
      (continuous_id.prodMk continuous_id))).stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (Eventually.of_forall hU3_bd)
  have hT3_int : Integrable (fun x ↦ tensor3 (T (x - xStar)) (T (x - xStar)) (T (x - xStar))) π :=
    ((mapTensor3 T).integrable_comp hΦ3_int).congr
      (Eventually.of_forall fun x ↦ mapTensor3_tensor3 T _ _ _)
  have ha3_int : Integrable (fun x ↦ tensor3 (a x) (a x) (a x)) π :=
    (int_add hD3_int hT3_int).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
  have hdiff_eq : M3 - mapTensor3 T M3 =
      (∫ x, D3 x ∂π) + gamma ^ 2 • (∫ x, C3 x ∂π) - gamma ^ 3 • (∫ x, U3 x ∂π) := by
    have hmapM3 : mapTensor3 T M3 =
        ∫ x, tensor3 (T (x - xStar)) (T (x - xStar)) (T (x - xStar)) ∂π := by
      rw [← (mapTensor3 T).integral_comp_comm hΦ3_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mapTensor3_tensor3 T _ _ _)
    have hM3 : M3 = (∫ x, tensor3 (a x) (a x) (a x) ∂π) + gamma ^ 2 • (∫ x, C3 x ∂π) -
        gamma ^ 3 • (∫ x, U3 x ∂π) := by
      change ∫ x, Φ3 x ∂π = _; rw [hstat]; simp_rw [hinner]
      rw [integral_sub (int_add ha3_int (int_smul (gamma ^ 2) hC3_int))
          (int_smul (gamma ^ 3) hU3_int),
        integral_add ha3_int (int_smul (gamma ^ 2) hC3_int), integral_smul, integral_smul]
    rw [hmapM3, hM3, show ∫ x, D3 x ∂π = (∫ x, tensor3 (a x) (a x) (a x) ∂π) -
        ∫ x, tensor3 (T (x - xStar)) (T (x - xStar)) (T (x - xStar)) ∂π from
      integral_sub ha3_int hT3_int]; abel
  have hnorm_D3 : ‖∫ x, D3 x ∂π‖ ≤ (3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2) * M4_c * gamma ^ 3 :=
    (norm_integral_le_mul (by have := hlip.pos.le; positivity) hD3_int h4π hD3_bd hm4_le).trans_eq
      (by ring)
  have hnorm_C3 : ‖gamma ^ 2 • ∫ x, C3 x ∂π‖ ≤
      3 * (‖covTensor νU xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
        ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c) * gamma ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg gamma), show ∫ x, C3 x ∂π =
        (∫ x, insMode (insEquiv1 d) (a x) (covTensor νU x) ∂π) +
        (∫ x, insMode (insEquiv2 d) (a x) (covTensor νU x) ∂π) +
        (∫ x, insMode (insEquiv3 d) (a x) (covTensor νU x) ∂π) by
      dsimp only [C3]; rw [integral_add hC12_int hc3.1, integral_add hc1.1 hc2.1]]
    have := norm_add3_le (∫ x, insMode (insEquiv1 d) (a x) (covTensor νU x) ∂π)
      (∫ x, insMode (insEquiv2 d) (a x) (covTensor νU x) ∂π)
      (∫ x, insMode (insEquiv3 d) (a x) (covTensor νU x) ∂π)
    nlinarith [sq_nonneg gamma, hc1.2, hc2.2, hc3.2]
  have hnorm_U3 : ‖gamma ^ 3 • ∫ x, U3 x ∂π‖ ≤ (1 + deltaKyrt ^ 4) * gamma ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hg0.le 3)]
    have h1 : ‖∫ x, U3 x ∂π‖ ≤ 1 + deltaKyrt ^ 4 := (norm_integral_le_integral_norm _).trans <|
      (integral_mono hU3_int.norm (integrable_const _) hU3_bd).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hg0.le 3)).trans_eq (by ring)
  have hdiff_le : ‖M3 - mapTensor3 T M3‖ ≤
      ((3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2) * M4_c +
        3 * (‖covTensor νU xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
          ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c) + (1 + deltaKyrt ^ 4)) * gamma ^ 3 := by
    rw [hdiff_eq]
    linarith [norm_sub_le ((∫ x, D3 x ∂π) + gamma ^ 2 • ∫ x, C3 x ∂π) (gamma ^ 3 • ∫ x, U3 x ∂π),
      norm_add_le (∫ x, D3 x ∂π) (gamma ^ 2 • ∫ x, C3 x ∂π)]
  have hcontr : ‖mapTensor3 T M3‖ ≤ (1 - mu * gamma) * ‖M3‖ := by
    have hT3 : ‖T‖ ^ 3 ≤ 1 - mu * gamma := by
      calc ‖T‖ ^ 3 = ‖T‖ ^ 2 * ‖T‖ := by ring
        _ ≤ ‖T‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hT.2.2 (sq_nonneg _)
        _ ≤ 1 - mu * gamma := by linarith [hT.2.1]
    exact (norm_mapTensor3_le T M3).trans (mul_le_mul_of_nonneg_right hT3 (norm_nonneg M3))
  exact ((norm_le_inv_mul_norm_sub_of_contraction hT.1 hcontr).trans
    (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hT.1.le))).trans_eq
    (by dsimp only [K3]; field_simp [hmu.ne', hg0.ne'])

private lemma sgda_invariant_moment2_sub_bound {V : Vec d → Vec d} {xStar : Vec d}
    {mu ell sigma G B2 B3 M2_c M4_c K1 K3 gamma : ℝ} {νU : Kernel (Vec d) (Vec d)}
    {π : Measure (Vec d)} [IsProbabilityMeasure π] (hmu : 0 < mu) (hlip : IsLipschitzOp V ell)
    (hVx : V xStar = 0) (hV_cd4 : ContDiff ℝ 4 V) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3)
    (hB2_bd : ∀ z, ‖iteratedFDeriv ℝ 2 V z‖ ≤ B2) (hB3_bd : ∀ z, ‖iteratedFDeriv ℝ 3 V z‖ ≤ B3)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hG : 0 < G) (hcov_cd : ContDiff ℝ 3 (covTensor νU))
    (hcov_d2 : ∀ z, ‖iteratedFDeriv ℝ 2 (covTensor νU) z‖ ≤ ‖covToT2 (d := d)‖ * G)
    (hJ_coerc : ∀ v, mu * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ V xStar v) v)
    (hJ_norm : ‖fderiv ℝ V xStar‖ ≤ ell) (hmul : mu ≤ ell)
    (hg0 : 0 < gamma) (hg1 : gamma ≤ 1) (hgle : gamma ≤ mu / (2 * ell ^ 2))
    (hπ : (sgdaKernel V gamma νU).Invariant π) (h4π : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π)
    (hm2_le : ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ M2_c * gamma)
    (hm4_le : ∫ x, ‖x - xStar‖ ^ 4 ∂π ≤ M4_c * gamma ^ 2)
    (hm1_le : ‖∫ x, (x - xStar) ∂π‖ ≤ K1 * gamma)
    (hm3_int : Integrable (fun x ↦ tensor3 (x - xStar) (x - xStar) (x - xStar)) π)
    (hm3_le : ‖∫ x, tensor3 (x - xStar) (x - xStar) (x - xStar) ∂π‖ ≤ K3 * gamma ^ 2)
    {S0 : Tensor2 d}
    (hS0 : leftMap2 (fderiv ℝ V xStar) S0 + rightMap2 (fderiv ℝ V xStar) S0 = covTensor νU xStar) :
    let K2 := mu⁻¹ * (‖contractR23 (iteratedFDeriv ℝ 2 V xStar)‖ * K3 + B3 * M4_c +
      B2 ^ 2 * M4_c + ‖fderiv ℝ (covTensor νU) xStar‖ * K1 +
      ‖covToT2 (d := d)‖ * G * M2_c + ‖mapTensor2 (fderiv ℝ V xStar) S0‖)
    Integrable (fun x ↦ tensor2 (x - xStar) (x - xStar)) π ∧
      ‖(∫ x, tensor2 (x - xStar) (x - xStar) ∂π) - gamma • S0‖ ≤ K2 * gamma ^ 2 := by
  intro K2
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  let J := fderiv ℝ V xStar; let T := ContinuousLinearMap.id ℝ (Vec d) - gamma • J
  have hT := norm_id_sub_smul_le hmu hlip.pos hmul hJ_coerc hJ_norm hg0 hgle
  let M2op := iteratedFDeriv ℝ 2 V xStar
  let R2 := fun x ↦ V x - J (x - xStar); let Q2 := fun x ↦ (1 / 2 : ℝ) • M2op (fun _ ↦ x - xStar)
  let R3 := fun x ↦ V x - (J (x - xStar) + Q2 x)
  have hR2_quad : ∀ x, ‖R2 x‖ ≤ B2 * ‖x - xStar‖ ^ 2 := fun x ↦ by
    simpa [R2, J, hVx, add_sub_cancel] using
      taylor_order1_norm_le (hV_cd4.of_le (by norm_num)) hB2_bd xStar (x - xStar)
  have hR3_cub : ∀ x, ‖R3 x‖ ≤ (B3 / 2) * ‖x - xStar‖ ^ 3 := fun x ↦ by
    simpa [R3, Q2, J, M2op, hVx, add_sub_cancel] using
      taylor_order2_norm_le (hV_cd4.of_le (by norm_num)) hB3_bd xStar (x - xStar)
  have hT_cont : Continuous (fun x ↦ T (x - xStar)) :=
    T.continuous.comp (continuous_id.sub continuous_const)
  have hR2_cont : Continuous R2 :=
    hlip.continuous.sub (J.continuous.comp (continuous_id.sub continuous_const))
  have hR3_cont : Continuous R3 := hlip.continuous.sub
    ((J.continuous.comp (continuous_id.sub continuous_const)).add
      ((M2op.cont.comp (continuous_pi fun _ ↦ continuous_id.sub continuous_const)).const_smul
        (1 / 2 : ℝ)))
  let Φ2 := fun x ↦ tensor2 (x - xStar) (x - xStar)
  have hΦ2_cont : Continuous Φ2 := continuous_tensor2.comp
    ((continuous_id.sub continuous_const).prodMk (continuous_id.sub continuous_const))
  have hΦ2_bd : ∀ x, ‖Φ2 x‖ ≤ 1 * (1 + ‖x - xStar‖ ^ 4) := fun x ↦ by
    rw [show ‖Φ2 x‖ = ‖x - xStar‖ ^ 2 by simp [Φ2, norm_tensor2, sq], one_mul]
    exact pow_le_one_add_pow4 (norm_nonneg _) (by norm_num)
  have hΦ2_int : Integrable Φ2 π := integrable_of_poly4 h4π hΦ2_cont hΦ2_bd
  refine ⟨hΦ2_int, ?_⟩
  let M2 : Tensor2 d := ∫ x, Φ2 x ∂π; let a := fun x ↦ T (x - xStar) - gamma • R2 x
  have hstat := sgda_invariant_integral_eq hlip.measurable gamma hπ h4π hΦ2_cont hΦ2_bd
  have hinner : ∀ x, ∫ u, Φ2 (sgdaStep V gamma x u) ∂(νU x) =
      tensor2 (a x) (a x) + gamma ^ 2 • covTensor νU x := fun x ↦ by
    let L : Vec d →L[ℝ] Tensor2 d := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ tensor2 (a x) u + tensor2 u (a x)
        map_add' := fun _ _ ↦ by rw [tensor2_add_right, tensor2_add_left]; abel
        map_smul' := fun _ _ ↦ by
          simp only [tensor2_smul_right, tensor2_smul_left, RingHom.id_apply, smul_add] }
    have hrew : (fun u ↦ Φ2 (sgdaStep V gamma x u)) = fun u ↦
        tensor2 (a x) (a x) - gamma • L u + gamma ^ 2 • tensor2 u u := funext fun u ↦ by
      have hstep : sgdaStep V gamma x u - xStar = a x - gamma • u := by
        simp [sgdaStep_apply, a, T, R2, smul_add, smul_sub]; abel
      simp only [Φ2, hstep]; ext p
      simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tensor2_apply]; ring
    have hL_int := int_smul gamma (L.integrable_comp (int_id_of (hmean x).1))
    have hL_zero : ∫ u, L u ∂(νU x) = 0 := by
      simpa [(hmean x).2] using L.integral_comp_comm (hmean x).1
    have ht2 := integral_tensor2_eq_covTensor (hvar x).1
    rw [hrew, integral_add (int_sub (integrable_const _) hL_int) (int_smul (gamma ^ 2) ht2.1),
      integral_sub (integrable_const _) hL_int, integral_const, probReal_univ, one_smul,
      integral_smul, hL_zero, smul_zero, sub_zero, integral_smul, ht2.2]
  have hTy_le : ∀ x, ‖T (x - xStar)‖ ≤ ‖x - xStar‖ := fun x ↦
    (T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hT.2.2 (norm_nonneg _))
  let F_q := fun x ↦ tensor2 (T (x - xStar)) (Q2 x)
  let F_r := fun x ↦ tensor2 (T (x - xStar)) (R3 x)
  let F_rr := fun x ↦ tensor2 (R2 x) (R2 x)
  have hFq_eq : F_q = fun x ↦ ((1 / 2 : ℝ) • (leftMap2 T ∘L contractR23 M2op))
      (tensor3 (x - xStar) (x - xStar) (x - xStar)) := funext fun x ↦ by
    simp [F_q, Q2, contractR23_tensor3, leftMap2_tensor2, tensor2_smul_right]
  have hFq_int : Integrable F_q π :=
    hFq_eq ▸ ((1 / 2 : ℝ) • (leftMap2 T ∘L contractR23 M2op)).integrable_comp hm3_int
  have hFr_bd : ∀ x, ‖F_r x‖ ≤ (B3 / 2) * ‖x - xStar‖ ^ 4 := fun x ↦ by
    rw [show ‖F_r x‖ = ‖T (x - xStar)‖ * ‖R3 x‖ from norm_tensor2 _ _]
    exact (mul_le_mul (hTy_le x) (hR3_cub x) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hFrr_bd : ∀ x, ‖F_rr x‖ ≤ B2 ^ 2 * ‖x - xStar‖ ^ 4 := fun x ↦ by
    rw [show ‖F_rr x‖ = ‖R2 x‖ * ‖R2 x‖ from norm_tensor2 _ _]
    exact (mul_le_mul (hR2_quad x) (hR2_quad x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hFr_int : Integrable F_r π := (h4π.const_mul _).mono'
    (continuous_tensor2.comp (hT_cont.prodMk hR3_cont)).aestronglyMeasurable
    (Eventually.of_forall hFr_bd)
  have hFrr_int : Integrable F_rr π := (h4π.const_mul _).mono'
    (continuous_tensor2.comp (hR2_cont.prodMk hR2_cont)).aestronglyMeasurable
    (Eventually.of_forall hFrr_bd)
  have hcov_int : Integrable (fun x ↦ covTensor νU x) π :=
    (integrable_const (‖covToT2 (d := d)‖ * sigma ^ 2)).mono'
      hcov_cd.continuous.aestronglyMeasurable (Eventually.of_forall (covTensor_norm_le hνU))
  have hT2_int : Integrable (fun x ↦ tensor2 (T (x - xStar)) (T (x - xStar))) π :=
    ((mapTensor2 T).integrable_comp hΦ2_int).congr
      (Eventually.of_forall fun x ↦ mapTensor2_tensor2 T _ _)
  have hdet_split : ∀ x, tensor2 (a x) (a x) - tensor2 (T (x - xStar)) (T (x - xStar)) =
      - gamma • symm2 d (F_q x + F_r x) + gamma ^ 2 • F_rr x := fun x ↦ by
    have hR2_eq : R2 x = Q2 x + R3 x := by dsimp [R2, Q2, R3]; abel
    rw [map_add, symm2_tensor2, symm2_tensor2]; simp only [a, F_rr, hR2_eq]; ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tensor2_apply]; ring
  have hqr_int := int_add hFq_int hFr_int; have hSqr_int := (symm2 d).integrable_comp hqr_int
  have ha2_int : Integrable (fun x ↦ tensor2 (a x) (a x)) π :=
    (int_add (int_add (int_smul (-gamma) hSqr_int) (int_smul (gamma ^ 2) hFrr_int)) hT2_int).congr
      (Eventually.of_forall fun x ↦ (eq_add_of_sub_eq (hdet_split x)).symm)
  have hmain_eq : (M2 - gamma • S0) - mapTensor2 T (M2 - gamma • S0) =
      - gamma • symm2 d ((∫ x, F_q x ∂π) + ∫ x, F_r x ∂π) + gamma ^ 2 • (∫ x, F_rr x ∂π)
      + gamma ^ 2 • (∫ x, (covTensor νU x - covTensor νU xStar) ∂π)
      + gamma ^ 3 • mapTensor2 J S0 := by
    have hmapM2 : mapTensor2 T M2 = ∫ x, tensor2 (T (x - xStar)) (T (x - xStar)) ∂π := by
      rw [← (mapTensor2 T).integral_comp_comm hΦ2_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mapTensor2_tensor2 T _ _)
    have hlyap : gamma • S0 - mapTensor2 T (gamma • S0) =
        gamma ^ 2 • covTensor νU xStar - gamma ^ 3 • mapTensor2 J S0 := by
      rw [map_smul, ← smul_sub, lyap_sub_mapTensor2 J gamma S0, hS0, smul_sub, smul_smul, smul_smul]
      congr 1 <;> ring_nf
    have hM2 : M2 = (∫ x, tensor2 (a x) (a x) ∂π) + gamma ^ 2 • (∫ x, covTensor νU x ∂π) := by
      change ∫ x, Φ2 x ∂π = _; rw [hstat]; simp_rw [hinner]
      rw [integral_add ha2_int (int_smul (gamma ^ 2) hcov_int), integral_smul]
    have hdet_int : (∫ x, tensor2 (a x) (a x) ∂π) -
        (∫ x, tensor2 (T (x - xStar)) (T (x - xStar)) ∂π) =
        - gamma • symm2 d ((∫ x, F_q x ∂π) + ∫ x, F_r x ∂π) + gamma ^ 2 • (∫ x, F_rr x ∂π) := by
      rw [← integral_sub ha2_int hT2_int]; simp_rw [hdet_split]
      rw [integral_add (int_smul (-gamma) hSqr_int) (int_smul (gamma ^ 2) hFrr_int), integral_smul,
        integral_smul, (symm2 d).integral_comp_comm hqr_int, integral_add hFq_int hFr_int]
    have hcov_diff : (∫ x, covTensor νU x ∂π) - covTensor νU xStar =
        ∫ x, (covTensor νU x - covTensor νU xStar) ∂π := by
      rw [integral_sub hcov_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [map_sub, show (M2 - gamma • S0) - (mapTensor2 T M2 - mapTensor2 T (gamma • S0)) =
        (M2 - mapTensor2 T M2) - (gamma • S0 - mapTensor2 T (gamma • S0)) by abel,
      hmapM2, hM2, hlyap]
    rw [show (∫ x, tensor2 (a x) (a x) ∂π) + gamma ^ 2 • (∫ x, covTensor νU x ∂π) -
        (∫ x, tensor2 (T (x - xStar)) (T (x - xStar)) ∂π) -
        (gamma ^ 2 • covTensor νU xStar - gamma ^ 3 • mapTensor2 J S0) =
        ((∫ x, tensor2 (a x) (a x) ∂π) - (∫ x, tensor2 (T (x - xStar)) (T (x - xStar)) ∂π)) +
        gamma ^ 2 • ((∫ x, covTensor νU x ∂π) - covTensor νU xStar) +
        gamma ^ 3 • mapTensor2 J S0 by rw [smul_sub]; abel, hdet_int, hcov_diff]
  have hn_q : ‖∫ x, F_q x ∂π‖ ≤ (1 / 2) * ‖contractR23 M2op‖ * K3 * gamma ^ 2 := by
    rw [hFq_eq, ((1 / 2 : ℝ) • (leftMap2 T ∘L contractR23 M2op)).integral_comp_comm hm3_int]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hM3_c := ((contractR23 M2op).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hm3_le (norm_nonneg _))
    have := (norm_leftMap2_le T _).trans (mul_le_mul hT.2.2 hM3_c (norm_nonneg _) zero_le_one)
    linarith
  have hn_r : ‖∫ x, F_r x ∂π‖ ≤ (B3 / 2) * M4_c * gamma ^ 2 :=
    (norm_integral_le_mul (by positivity) hFr_int h4π hFr_bd hm4_le).trans_eq (by ring)
  have hn_rr : ‖gamma ^ 2 • ∫ x, F_rr x ∂π‖ ≤ B2 ^ 2 * M4_c * gamma ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg gamma)]
    have h1 : ‖∫ x, F_rr x ∂π‖ ≤ B2 ^ 2 * M4_c * gamma ^ 2 :=
      (norm_integral_le_mul (by positivity) hFrr_int h4π hFrr_bd hm4_le).trans_eq (by ring)
    have hM4_nn : 0 ≤ M4_c := by
      have : 0 ≤ ∫ x, ‖x - xStar‖ ^ 4 ∂π := integral_nonneg fun _ ↦ by positivity
      nlinarith [sq_pos_of_pos hg0]
    calc gamma ^ 2 * ‖∫ x, F_rr x ∂π‖ ≤ B2 ^ 2 * M4_c * gamma ^ 4 := by nlinarith [sq_nonneg gamma]
      _ ≤ B2 ^ 2 * M4_c * gamma ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hg0.le 3]) (by positivity)
  have hn_cov := covTensor_sub_integral_bound hG hcov_cd hcov_d2 hcov_int h4π hm2_le hm1_le
  have hn_lyap : ‖gamma ^ 3 • mapTensor2 J S0‖ ≤ ‖mapTensor2 J S0‖ * gamma ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hg0.le 3), mul_comm]
  have hA : ‖-gamma • symm2 d ((∫ x, F_q x ∂π) + ∫ x, F_r x ∂π)‖ ≤
      (‖contractR23 M2op‖ * K3 + B3 * M4_c) * gamma ^ 3 := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hg0.le]
    have hsum : ‖symm2 d ((∫ x, F_q x ∂π) + ∫ x, F_r x ∂π)‖ ≤
        (‖contractR23 M2op‖ * K3 + B3 * M4_c) * gamma ^ 2 := by
      linarith [norm_symm2_le ((∫ x, F_q x ∂π) + ∫ x, F_r x ∂π),
        norm_add_le (∫ x, F_q x ∂π) (∫ x, F_r x ∂π)]
    exact (mul_le_mul_of_nonneg_left hsum hg0.le).trans_eq (by ring)
  have hdiff_le : ‖(M2 - gamma • S0) - mapTensor2 T (M2 - gamma • S0)‖ ≤
      (‖contractR23 M2op‖ * K3 + B3 * M4_c + B2 ^ 2 * M4_c +
        ‖fderiv ℝ (covTensor νU) xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
        ‖mapTensor2 J S0‖) * gamma ^ 3 := by
    rw [hmain_eq]
    exact (norm_add4_le _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add hA hn_rr) hn_cov) hn_lyap).trans_eq (by ring))
  have hcontr : ‖mapTensor2 T (M2 - gamma • S0)‖ ≤ (1 - mu * gamma) * ‖M2 - gamma • S0‖ :=
    (norm_mapTensor2_le T _).trans (mul_le_mul_of_nonneg_right hT.2.1 (norm_nonneg _))
  exact ((norm_le_inv_mul_norm_sub_of_contraction hT.1 hcontr).trans
    (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hT.1.le))).trans_eq
    (by dsimp only [K2, M2op, J]; field_simp [hmu.ne', hg0.ne'])

end BiasExpansionProof

/-! ### 4. Bias Expansion and Richardson–Romberg Refinement -/

section MainTheorems
variable {d : ℕ}

/-- **First-order step-size bias expansion for constant step-size SGDA**: in the zero-shift
quasi-monotone regime (`lam = 0`), there exist a threshold `thres > 0`, a step-size-independent
bias vector `Δ`, and a constant `C ≥ 0` such that for every `gamma ∈ (0, thres)`,
`sgdaKernel V gamma νU` admits a unique invariant probability measure `π` with
`‖(∫ x, x ∂π - xStar) - gamma • Δ‖ ≤ C * gamma ^ 2`. -/
theorem thm_bias_expansion
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu L ell sigma deltaKyrt G : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu 0) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G) :
    ∃ thres > 0, ∃ (Δ : EuclideanSpace ℝ (Fin d)) (C : ℝ), 0 ≤ C ∧
      ∀ gamma ∈ Set.Ioo (0 : ℝ) thres,
        ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
          IsProbabilityMeasure π ∧ (sgdaKernel V gamma νU).Invariant π ∧
          (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
          Integrable (fun x ↦ x) π ∧
          ‖(∫ x, x ∂π - xStar) - gamma • Δ‖ ≤ C * gamma ^ 2 := by
  obtain ⟨hlip, hV_cd4, hV_bd, _, h4, hG, _, _⟩ := hasFourthOrderSmoothNoise_iff.mp hfourth
  obtain ⟨_, _, _, _⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, 0, 0, le_rfl, fun gamma _ ↦ ?_⟩
    have huniq : ∀ μ : Measure (Vec 0), IsProbabilityMeasure μ → μ = Measure.dirac 0 := fun μ _ ↦ by
      ext s _
      by_cases h0 : (0 : Vec 0) ∈ s
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun (x : Vec 0) ↦ Subsingleton.elim x 0 ▸ h0
        rw [hs, measure_univ, measure_univ]
      · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun (x : Vec 0) hx ↦
          h0 (Subsingleton.elim x 0 ▸ hx)
        rw [hs, measure_empty, measure_empty]
    refine ⟨Measure.dirac 0, inferInstance, huniq _ inferInstance, fun π' hπ' _ ↦ huniq π' hπ',
      integrable_dirac (by simp), ?_⟩
    rw [Subsingleton.elim ((∫ x, x ∂Measure.dirac 0 - xStar) - gamma • 0) 0, norm_zero]; simp
  · have hmu := hwqsm.mu_pos; have hVx : V xStar = 0 := mem_viSolutions_iff.mp hwqsm.mem_viSolutions
    have hmul : mu ≤ ell := wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip
    have hdiff := (hV_cd4.differentiable (by norm_num)).differentiableAt (x := xStar)
    let J := fderiv ℝ V xStar; have hJ_coerc := coercive_fderiv_of_wqsm hwqsm hdiff
    have hJ_norm := norm_fderiv_le_of_lipschitz hlip hdiff
    obtain ⟨B2, hB2, hB2_bd⟩ := hV_bd 2 (by simp)
    obtain ⟨B3, hB3, hB3_bd⟩ := hV_bd 3 (by simp)
    obtain ⟨B4, hB4, hB4_bd⟩ := hV_bd 4 (by simp)
    have hcov_cd : ContDiff ℝ 3 (covTensor νU) := contDiff_covTensor hfourth
    have hcov_d1 := norm_iteratedFDeriv_covTensor_le hfourth (i := 1) (by simp)
    have hcov_d2 := norm_iteratedFDeriv_covTensor_le hfourth (i := 2) (by simp)
    let L2 : Tensor2 d →L[ℝ] Tensor2 d := leftMap2 J + rightMap2 J
    have hL2_coerc : ∀ A : Tensor2 d, (2 * mu) * ‖A‖ ^ 2 ≤ inner ℝ (L2 A) A := fun A ↦ by
      simp only [L2, add_apply, inner_add_left]
      linarith [coercive_leftMap2 hJ_coerc A, coercive_rightMap2 hJ_coerc A]
    let S0 : Tensor2 d := coerciveInv L2 (by positivity) hL2_coerc (covTensor νU xStar)
    have hS0 : leftMap2 J S0 + rightMap2 J S0 = covTensor νU xStar :=
      coerciveInv_apply L2 (by positivity) hL2_coerc (covTensor νU xStar)
    let M2op := iteratedFDeriv ℝ 2 V xStar; let M3op := iteratedFDeriv ℝ 3 V xStar
    let Δ := - coerciveInv J hmu hJ_coerc ((1 / 2 : ℝ) • evalIterated2OnT2 M2op S0)
    have hJΔ : J Δ = - ((1 / 2 : ℝ) • evalIterated2OnT2 M2op S0) := by simp [Δ, coerciveInv_apply]
    let M2_c : ℝ := sigma ^ 2 / mu
    let M4_c : ℝ := 32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)
    let K1 : ℝ := mu⁻¹ * B2 * M2_c
    let K3 : ℝ := mu⁻¹ * ((3 * B2 + 6 * ell * B2 + 4 * ell ^ 2 * B2) * M4_c +
      3 * (‖covTensor νU xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c +
        ‖covToT2 (d := d)‖ * sigma ^ 2 * B2 * M2_c) + (1 + deltaKyrt ^ 4))
    let K2 : ℝ := mu⁻¹ * (‖contractR23 M2op‖ * K3 + B3 * M4_c + B2 ^ 2 * M4_c +
      ‖fderiv ℝ (covTensor νU) xStar‖ * K1 + ‖covToT2 (d := d)‖ * G * M2_c + ‖mapTensor2 J S0‖)
    let C : ℝ := mu⁻¹ * ((1 / 2) * ‖evalIterated2OnT2 M2op‖ * K2 +
      (1 / 6) * ‖evalIterated3OnT3 M3op‖ * K3 + (B4 / 6) * M4_c)
    have hC_nn : 0 ≤ C := by
      have := hlip.pos
      have : 0 ≤ M2_c := by dsimp [M2_c]; positivity
      have : 0 ≤ M4_c := by dsimp [M4_c]; positivity
      have : 0 ≤ K1 := by dsimp [K1]; positivity
      have : 0 ≤ K3 := by dsimp [K3]; positivity
      have : 0 ≤ K2 := by dsimp [K2]; positivity
      dsimp [C]; positivity
    let thres : ℝ := min 1 (min (mu / L ^ 2) (mu / (2 * ell ^ 2)))
    have hthres_pos : 0 < thres := by
      have := hlg.pos; have := hlip.pos
      exact lt_min zero_lt_one (lt_min (div_pos hmu (sq_pos_of_pos hlg.pos))
        (div_pos hmu (by positivity)))
    refine ⟨thres, hthres_pos, Δ, C, hC_nn, fun gamma hgamma ↦ ?_⟩
    have hg0 : 0 < gamma := hgamma.1
    have hg1 : gamma ≤ 1 := (hgamma.2.trans_le (min_le_left _ _)).le
    have hgL : gamma < mu / L ^ 2 := hgamma.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hgle : gamma ≤ mu / (2 * ell ^ 2) :=
      (hgamma.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    obtain ⟨_, π, hπ_prob, hπ_inv, hπ_uniq, _⟩ :=
      cor_LLN_sgda hlip.measurable hwqsm hlg hνU hdecomp hg0 hgL
    have hm2 := sgda_invariant_moment2_le hwqsm hlip hνU hg0 hgle hπ_inv
    have hm4 := sgda_invariant_moment4_le hwqsm hfourth hνU hg0 hgle hπ_inv
    have hV0 := sgda_invariant_integral_V_eq_zero hlip hVx hνU hg0 hπ_inv hm4.1
    have hint_id : Integrable (fun x ↦ x) π :=
      (int_add hV0.1 (integrable_const xStar)).congr
        (Eventually.of_forall fun x ↦ sub_add_cancel x xStar)
    refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hint_id, ?_⟩
    let m1 : Vec d := ∫ x, (x - xStar) ∂π
    have hm1_eq : m1 = (∫ x, x ∂π) - xStar := by
      rw [show m1 = ∫ x, (x - xStar) ∂π from rfl, integral_sub hint_id (integrable_const xStar),
        integral_const, probReal_univ, one_smul]
    have hm1_le : ‖m1‖ ≤ K1 * gamma := by
      let R2 := fun x ↦ V x - J (x - xStar)
      have hR2_int : Integrable R2 π := int_sub hV0.2.1 (J.integrable_comp hV0.1)
      have hR2_bd : ∀ x, ‖R2 x‖ ≤ B2 * ‖x - xStar‖ ^ 2 := fun x ↦ by
        simpa [R2, J, hVx, add_sub_cancel] using
          taylor_order1_norm_le (hV_cd4.of_le (by norm_num)) hB2_bd xStar (x - xStar)
      have hJm1 : J m1 = - ∫ x, R2 x ∂π := by
        have h1 : ∫ x, V x ∂π = J m1 + ∫ x, R2 x ∂π := by
          rw [show V = fun x ↦ J (x - xStar) + R2 x from funext fun x ↦ by simp [R2],
            integral_add (J.integrable_comp hV0.1) hR2_int, J.integral_comp_comm hV0.1]
        rw [hV0.2.2] at h1; exact eq_neg_of_add_eq_zero_left h1.symm
      calc ‖m1‖ = ‖coerciveInv J hmu hJ_coerc (J m1)‖ := by rw [apply_coerciveInv]
        _ ≤ mu⁻¹ * ‖∫ x, R2 x ∂π‖ := by
          simpa [hJm1, norm_neg] using norm_coerciveInv_le J hmu hJ_coerc (J m1)
        _ ≤ mu⁻¹ * (B2 * (M2_c * gamma)) := mul_le_mul_of_nonneg_left
          (norm_integral_le_mul hB2 hR2_int hm2.1 hR2_bd hm2.2) (inv_nonneg.mpr hmu.le)
        _ = K1 * gamma := by dsimp [K1]; ring
    have hm3 := sgda_invariant_moment3_bound hmu hlip hVx hV_cd4 hB2 hB2_bd hνU hG h4 hcov_cd
      hcov_d1 hJ_coerc hJ_norm hmul hg0 hg1 hgle hπ_inv hm4.1 hm2.2 hm4.2 hm1_le
    have hm2_t := sgda_invariant_moment2_sub_bound hmu hlip hVx hV_cd4 hB2 hB3 hB2_bd hB3_bd
      hνU hG hcov_cd hcov_d2 hJ_coerc hJ_norm hmul hg0 hg1 hgle hπ_inv hm4.1 hm2.2 hm4.2 hm1_le
      hm3.1 hm3.2 hS0
    let M2_t : Tensor2 d := ∫ x, tensor2 (x - xStar) (x - xStar) ∂π
    let M3_t : Tensor3 d := ∫ x, tensor3 (x - xStar) (x - xStar) (x - xStar) ∂π
    let R4 := fun x ↦ V x - (J (x - xStar) +
      (1 / 2 : ℝ) • evalIterated2OnT2 M2op (tensor2 (x - xStar) (x - xStar)) +
      (1 / 6 : ℝ) • evalIterated3OnT3 M3op (tensor3 (x - xStar) (x - xStar) (x - xStar)))
    have hR4_bd : ∀ x, ‖R4 x‖ ≤ (B4 / 6) * ‖x - xStar‖ ^ 4 := fun x ↦ by
      simpa [R4, J, M2op, M3op, hVx, add_sub_cancel, evalIterated2OnT2_tensor2,
        evalIterated3OnT3_tensor3] using taylor_order3_norm_le hV_cd4 hB4_bd xStar (x - xStar)
    have h1_int := J.integrable_comp hV0.1
    have h2_int := int_smul (1 / 2 : ℝ) ((evalIterated2OnT2 M2op).integrable_comp hm2_t.1)
    have h3_int := int_smul (1 / 6 : ℝ) ((evalIterated3OnT3 M3op).integrable_comp hm3.1)
    have h12_int := int_add h1_int h2_int; have h123_int := int_add h12_int h3_int
    have hR4_int : Integrable R4 π := int_sub hV0.2.1 h123_int
    have hzero_exp : J m1 + (1 / 2 : ℝ) • evalIterated2OnT2 M2op M2_t +
        (1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t + ∫ x, R4 x ∂π = 0 := by
      have hint_V0 := hV0.2.2
      rw [show V = fun x ↦ J (x - xStar) +
          (1 / 2 : ℝ) • evalIterated2OnT2 M2op (tensor2 (x - xStar) (x - xStar)) +
          (1 / 6 : ℝ) • evalIterated3OnT3 M3op (tensor3 (x - xStar) (x - xStar) (x - xStar)) +
          R4 x from funext fun x ↦ by simp [R4],
        integral_add h123_int hR4_int, integral_add h12_int h3_int, integral_add h1_int h2_int,
        J.integral_comp_comm hV0.1, integral_smul, integral_smul,
        (evalIterated2OnT2 M2op).integral_comp_comm hm2_t.1,
        (evalIterated3OnT3 M3op).integral_comp_comm hm3.1] at hint_V0
      exact hint_V0
    have hJdiff : J (m1 - gamma • Δ) =
        - ((1 / 2 : ℝ) • evalIterated2OnT2 M2op (M2_t - gamma • S0) +
           (1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t + ∫ x, R4 x ∂π) := by
      have hJm1 : J m1 = - ((1 / 2 : ℝ) • evalIterated2OnT2 M2op M2_t +
          (1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t + ∫ x, R4 x ∂π) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hzero_exp)
      rw [map_sub, map_smul, hJΔ, hJm1, map_sub, map_smul, smul_sub,
        smul_neg, sub_neg_eq_add, smul_comm gamma (1 / 2 : ℝ)]; abel
    have hn_R4 : ‖∫ x, R4 x ∂π‖ ≤ (B4 / 6) * M4_c * gamma ^ 2 :=
      (norm_integral_le_mul (by positivity) hR4_int hm4.1 hR4_bd hm4.2).trans_eq (by ring)
    have hn_2 : ‖(1 / 2 : ℝ) • evalIterated2OnT2 M2op (M2_t - gamma • S0)‖ ≤
        (1 / 2) * ‖evalIterated2OnT2 M2op‖ * K2 * gamma ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left ((evalIterated2OnT2 M2op).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_left hm2_t.2 (norm_nonneg _))) (by norm_num)).trans_eq (by ring)
    have hn_3 : ‖(1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t‖ ≤
        (1 / 6) * ‖evalIterated3OnT3 M3op‖ * K3 * gamma ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left ((evalIterated3OnT3 M3op).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_left hm3.2 (norm_nonneg _))) (by norm_num)).trans_eq (by ring)
    rw [← hm1_eq]
    calc ‖m1 - gamma • Δ‖ = ‖coerciveInv J hmu hJ_coerc (J (m1 - gamma • Δ))‖ := by
          rw [apply_coerciveInv]
      _ ≤ mu⁻¹ * ‖(1 / 2 : ℝ) • evalIterated2OnT2 M2op (M2_t - gamma • S0) +
            (1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t + ∫ x, R4 x ∂π‖ :=
          (norm_coerciveInv_le J hmu hJ_coerc (J (m1 - gamma • Δ))).trans_eq
            (by rw [hJdiff, norm_neg])
      _ ≤ C * gamma ^ 2 := by
          dsimp [C]
          have htot : ‖(1 / 2 : ℝ) • evalIterated2OnT2 M2op (M2_t - gamma • S0) +
              (1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t + ∫ x, R4 x ∂π‖ ≤
              ((1 / 2) * ‖evalIterated2OnT2 M2op‖ * K2 +
                (1 / 6) * ‖evalIterated3OnT3 M3op‖ * K3 + (B4 / 6) * M4_c) * gamma ^ 2 := by
            have := norm_add3_le ((1 / 2 : ℝ) • evalIterated2OnT2 M2op (M2_t - gamma • S0))
              ((1 / 6 : ℝ) • evalIterated3OnT3 M3op M3_t) (∫ x, R4 x ∂π); linarith
          exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hmu.le)).trans_eq (by ring)

/-- **Richardson–Romberg bias refinement**: running two SGDA chains with step-sizes `gamma` and
`2 * gamma` cancels the first-order bias `gamma • Δ`, yielding
`‖(2 • ∫ x, x ∂π₁ - ∫ y, y ∂π₂) - xStar‖ ≤ (6 * C) * gamma ^ 2`, and the corresponding
Richardson–Romberg Cesàro estimators converge almost surely to `2 • ∫ x, x ∂π₁ - ∫ y, y ∂π₂`
under the product law of any two initializations `μ₁, μ₂`. -/
theorem richardsonRomberg_bias_refinement
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu L ell sigma deltaKyrt G : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu 0) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G) :
    ∃ thres > 0, ∃ C ≥ 0,
      ∀ gamma ∈ Set.Ioo (0 : ℝ) (thres / 2),
        ∃ (_ : IsMarkovKernel (sgdaKernel V gamma νU))
          (_ : IsMarkovKernel (sgdaKernel V (2 * gamma) νU))
          (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))),
          IsProbabilityMeasure π₁ ∧ (sgdaKernel V gamma νU).Invariant π₁ ∧
          (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π₁) ∧
          IsProbabilityMeasure π₂ ∧ (sgdaKernel V (2 * gamma) νU).Invariant π₂ ∧
          (∀ π', IsProbabilityMeasure π' → (sgdaKernel V (2 * gamma) νU).Invariant π' → π' = π₂) ∧
          Integrable (fun x ↦ x) π₁ ∧ Integrable (fun x ↦ x) π₂ ∧
          ‖((2 : ℝ) • ∫ x, x ∂π₁ - ∫ y, y ∂π₂) - xStar‖ ≤ (6 * C) * gamma ^ 2 ∧
          ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
            [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
            (∀ᵐ p ∂((markovChainLaw μ₁ (sgdaKernel V gamma νU)).prod
                (markovChainLaw μ₂ (sgdaKernel V (2 * gamma) νU))),
              Tendsto (fun T : ℕ ↦ (2 : ℝ) • vecCesaroMeanIcc p.1 T - vecCesaroMeanIcc p.2 T)
                atTop (𝓝 ((2 : ℝ) • ∫ x, x ∂π₁ - ∫ y, y ∂π₂))) ∧
            (∀ᵐ p ∂((markovChainLaw μ₁ (sgdaKernel V gamma νU)).prod
                (markovChainLaw μ₂ (sgdaKernel V (2 * gamma) νU))),
              Tendsto (fun T : ℕ ↦ (2 : ℝ) • vecCesaroMean p.1 T - vecCesaroMean p.2 T)
                atTop (𝓝 ((2 : ℝ) • ∫ x, x ∂π₁ - ∫ y, y ∂π₂))) := by
  obtain ⟨hlip, _⟩ := hasFourthOrderSmoothNoise_iff.mp hfourth
  obtain ⟨thres₀, hthres₀, Δ, C, hC, hbias⟩ := thm_bias_expansion hwqsm hlg hνU hdecomp hfourth
  let thres : ℝ := min thres₀ (mu / L ^ 2)
  refine ⟨thres, lt_min hthres₀ (div_pos hwqsm.mu_pos (sq_pos_of_pos hlg.pos)), C, hC,
    fun gamma hgamma ↦ ?_⟩
  have hg0 : 0 < gamma := hgamma.1
  have h2g_lt : 2 * gamma < thres := by linarith [hgamma.2]
  have hg_lt0 : gamma < thres₀ := by linarith [min_le_left thres₀ (mu / L ^ 2)]
  have h2g_lt0 : 2 * gamma < thres₀ := h2g_lt.trans_le (min_le_left _ _)
  have hg_L : gamma < mu / L ^ 2 := by linarith [min_le_right thres₀ (mu / L ^ 2)]
  have h2g_L : 2 * gamma < mu / L ^ 2 := h2g_lt.trans_le (min_le_right _ _)
  obtain ⟨π₁, hπ₁_prob, hπ₁_inv, hπ₁_uniq, hπ₁_int, hπ₁_bd⟩ := hbias gamma ⟨hg0, hg_lt0⟩
  obtain ⟨π₂, hπ₂_prob, hπ₂_inv, hπ₂_uniq, hπ₂_int, hπ₂_bd⟩ :=
    hbias (2 * gamma) ⟨by linarith, h2g_lt0⟩
  obtain ⟨hM₁, π₁', hπ₁'_prob, hπ₁'_inv, _, hlln₁⟩ :=
    cor_LLN_sgda hlip.measurable hwqsm hlg hνU hdecomp hg0 hg_L
  obtain ⟨hM₂, π₂', hπ₂'_prob, hπ₂'_inv, _, hlln₂⟩ :=
    cor_LLN_sgda hlip.measurable hwqsm hlg hνU hdecomp (by linarith) h2g_L
  rw [hπ₁_uniq π₁' hπ₁'_prob hπ₁'_inv] at hlln₁; rw [hπ₂_uniq π₂' hπ₂'_prob hπ₂'_inv] at hlln₂
  refine ⟨hM₁, hM₂, π₁, π₂, hπ₁_prob, hπ₁_inv, hπ₁_uniq, hπ₂_prob, hπ₂_inv, hπ₂_uniq,
    hπ₁_int, hπ₂_int, ?_, fun μ₁ μ₂ _ _ ↦ ?_⟩
  · have hcancel : ((2 : ℝ) • ∫ x, x ∂π₁ - ∫ y, y ∂π₂) - xStar =
        (2 : ℝ) • ((∫ x, x ∂π₁ - xStar) - gamma • Δ) -
        ((∫ y, y ∂π₂ - xStar) - (2 * gamma) • Δ) := by module
    rw [hcancel]
    have htri := norm_sub_le ((2 : ℝ) • ((∫ x, x ∂π₁ - xStar) - gamma • Δ))
      ((∫ y, y ∂π₂ - xStar) - (2 * gamma) • Δ)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri; nlinarith
  · have hproj_int : ∀ (π : Measure (Vec d)), Integrable (fun x ↦ x) π →
        ∀ i : Fin d, Integrable (fun x ↦ x i) π := fun _ hπ i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hπ).congr (Eventually.of_forall fun _ ↦ rfl)
    have hvec₁ := ae_tendsto_vecCesaro_of_coord (P := markovChainLaw μ₁ (sgdaKernel V gamma νU))
      hπ₁_int fun i ↦ hlln₁ (fun x ↦ x i) (hproj_int π₁ hπ₁_int i) μ₁
    have hvec₂ := ae_tendsto_vecCesaro_of_coord
      (P := markovChainLaw μ₂ (sgdaKernel V (2 * gamma) νU)) hπ₂_int fun i ↦
        hlln₂ (fun x ↦ x i) (hproj_int π₂ hπ₂_int i) μ₂
    have hfst := Measure.quasiMeasurePreserving_fst (μ := markovChainLaw μ₁ (sgdaKernel V gamma νU))
      (ν := markovChainLaw μ₂ (sgdaKernel V (2 * gamma) νU))
    have hsnd := Measure.quasiMeasurePreserving_snd (μ := markovChainLaw μ₁ (sgdaKernel V gamma νU))
      (ν := markovChainLaw μ₂ (sgdaKernel V (2 * gamma) νU))
    exact ⟨by filter_upwards [hfst.ae hvec₁.1, hsnd.ae hvec₂.1] with p hp1 hp2
              exact (hp1.const_smul (2 : ℝ)).sub hp2,
           by filter_upwards [hfst.ae hvec₁.2, hsnd.ae hvec₂.2] with p hp1 hp2
              exact (hp1.const_smul (2 : ℝ)).sub hp2⟩

end MainTheorems

end Papers.arxiv_2306_16502
