module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01515.Chapter4Convergence
public import Papers.arxiv_2303_01515.Chapter5Multimodal

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card

/-!
# Concrete Counterexamples to Literal Errata in `arXiv:2303.01515v1`

Verified, standard-Lean-axioms-only counterexamples establishing the falsehood of literal
intermediate statements in Chapters 4 and 5 of Wanyu Bian's dissertation *Optimization-Based Deep
learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis*
(`arXiv:2303.01515v1`), under all standing hypotheses and valid `vanillaCnn` / `Real.sigmoid`
models. Each erratum is paired with its sharp repair in the main formalization (logged in
`README.md#formalization-notes`).

## Main declarations

- `chapter4_envelope_and_phi_decay_counterexample`: refutes the literal Chapter 4 smoothing bounds
  `R_ε(x) ≤ R(x) ≤ R_ε(x) + ε` (`tex/chapter4.tex:362`), `φ_ε(x) ≥ φ(x) - ε`
  (`tex/chapter4.tex:1277`), and Lemma 4 `lem:phi_decay` (`tex/chapter4.tex:1291`) under
  `κ = Real.sigmoid 0`, `m = 4`, and a `vanillaCnn` regularizer for all valid Algorithm 1
  hyperparameters.
- `chapter4_lem_inner_part2_missing_kappa_m_counterexample`: refutes Lemma 3 Part 2
  (`lem:inner`, `tex/chapter4.tex:1202`) due to the omitted `κ * m` factor in `+ ε`, even when
  `δ / L_ε ≤ min αMin (ρ / (2 / a + L_ε))` holds.
- `chapter4_lem_inner_part2_unguarded_alpha_counterexample`: refutes Lemma 3 Part 2 even after
  restoring `+ κ * m * ε`, because Algorithm 1 allows arbitrarily small `α_t < δ / L_ε`.
- `chapter5_r_lips_counterexample`: refutes global Lipschitz continuity of `∇Ψ^ε` claimed in
  Chapter 5 Lemma `r_lips_chp5` (`tex/chapter5.tex:114`) on a coercive `vanillaCnn` model.
- `chapter5_envelope_and_phi_decay_counterexample`: refutes both `Ψ(X) ≤ Ψ^ε(X) + m ε`
  (`tex/chapter5.tex:161`) and Chapter 5 Lemma `lem:phi_decay_chp5` (`tex/chapter5.tex:141`) due
  to the omitted modality factor `3` in `+ 3 m ε`, for all valid Algorithm 2 hyperparameters.

## Source correspondence

- `tex/chapter4.tex`: lines 362, 1197–1204 (`lem:inner`), 1277, and 1291–1294 (`lem:phi_decay`).
- `tex/chapter5.tex`: lines 114–116 (`r_lips_chp5`), 141–143 (`lem:phi_decay_chp5`), and 161.
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

section SharedBuilders

private noncomputable def equivEuclid1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private noncomputable def cnn1In : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  equivEuclid1.symm.toContinuousLinearMap

private noncomputable def cnn1Out : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  equivEuclid1.toContinuousLinearMap

private noncomputable def cnn1 (x : ℝ) : ℝ :=
  vanillaCnn 1 cnn1In [] cnn1Out x

private theorem cnn1_eq_smoothRelu (x : ℝ) : cnn1 x = smoothRelu 1 x := by
  have he (u : EuclideanSpace ℝ (Fin 1)) : equivEuclid1 u = u 0 := by simp [equivEuclid1]
  have hsr (u : EuclideanSpace ℝ (Fin 1)) :
      equivEuclid1 (smoothReluVec 1 u) = smoothRelu 1 (equivEuclid1 u) := by
    rw [he, he, smoothReluVec_apply]
  dsimp only [cnn1, cnn1In, cnn1Out]
  rw [vanillaCnn_def, cnnHiddenLayers_nil]
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [hsr, equivEuclid1.apply_symm_apply]

private theorem hasDerivAt_cnn1 (x : ℝ) : HasDerivAt cnn1 (smoothReluDeriv 1 x) x :=
  (hasDerivAt_smoothRelu zero_lt_one x).congr_of_eventuallyEq
    (Eventually.of_forall cnn1_eq_smoothRelu)

private theorem differentiable_cnn1 : Differentiable ℝ cnn1 :=
  fun x ↦ (hasDerivAt_cnn1 x).differentiableAt

private theorem fderiv_cnn1_apply (x v : ℝ) :
    fderiv ℝ cnn1 x v = smoothReluDeriv 1 x * v := by
  rw [(hasDerivAt_cnn1 x).hasFDerivAt.fderiv]
  simp [smul_eq_mul, mul_comm]

private theorem norm_fderiv_cnn1_le (x : ℝ) : ‖fderiv ℝ cnn1 x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [fderiv_cnn1_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul,
    abs_of_nonneg (smoothReluDeriv_nonneg zero_lt_one x)]
  exact mul_le_of_le_one_left (abs_nonneg v) (smoothReluDeriv_le_one zero_lt_one x)

private theorem norm_fderiv_cnn1_sub_le (x y : ℝ) :
    ‖fderiv ℝ cnn1 x - fderiv ℝ cnn1 y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, fderiv_cnn1_apply, fderiv_cnn1_apply, ← sub_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_right (abs_smoothReluDeriv_sub_le zero_lt_one x y) (abs_nonneg v)

private theorem adjoint_fderiv_cnn1_apply (x w : ℝ) :
    (fderiv ℝ cnn1 x).adjoint w = smoothReluDeriv 1 x * w := by
  have h := ContinuousLinearMap.adjoint_inner_right (fderiv ℝ cnn1 x) 1 w
  simp only [RCLike.inner_apply, conj_trivial, mul_one, fderiv_cnn1_apply] at h
  simpa [mul_comm] using h

private theorem loaSmoothedGrad_const_cnn1_of_ge_one {n : ℕ} {gradf : ℝ → ℝ} {κ ε x : ℝ}
    (hx : 1 ≤ x) :
    loaSmoothedGrad gradf (fun _ : Fin n ↦ cnn1) κ ε x =
      gradf x + κ * (n : ℝ) * (x / Real.sqrt (ε ^ 2 + x ^ 2)) := by
  rw [loaSmoothedGrad_def, smoothedRegGrad_def, smul_eq_mul]
  have hcnn : cnn1 x = x := by rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one hx]
  have hderiv : smoothReluDeriv 1 x = 1 := smoothReluDeriv_of_ge zero_lt_one hx
  have hnorm : ‖x‖ = x := Real.norm_of_nonneg (by linarith)
  simp only [adjoint_fderiv_cnn1_apply, smoothedUnitVec_def, Optimization.smoothedNorm_def,
    hcnn, hderiv, hnorm, one_mul, smul_eq_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private noncomputable def quadLoss (c x : ℝ) : ℝ := (x - c) ^ 2 / 2

private noncomputable def quadGrad (c x : ℝ) : ℝ := x - c

private theorem hasLipschitzGrad_quadLoss (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (quadLoss c) (quadGrad c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [quadGrad, Real.norm_eq_abs]⟩
  have hd : HasDerivAt (quadLoss c) (quadGrad c x) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id' x).sub_const c
    have hd' : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2 / 2) (x - c) x := by
      convert (hsub.pow 2).div_const 2 using 1
      ring
    exact hd'
  convert hd.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [quadGrad]; ring

private theorem isCoercive_quadLoss (c : ℝ) :
    VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (quadLoss c x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨|c| + max (2 * M) 1, fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_⟩
  rw [Real.norm_eq_abs] at hx
  have htri : |x| - |c| ≤ |x - c| := by simpa using abs_sub_abs_le_abs_sub x c
  have h1 : 1 ≤ |x - c| := by linarith [le_max_right (2 * M) 1]
  have h2 : max (2 * M) 1 ≤ |x - c| := by linarith
  have hsq : |x - c| ≤ (x - c) ^ 2 := by
    rw [← sq_abs]; exact le_self_pow₀ h1 (by norm_num)
  dsimp only [quadLoss]
  linarith [le_max_left (2 * M) 1]

end SharedBuilders

section Chapter4Counterexamples

private noncomputable def cChp4 : ℝ := 10 + 20 / Real.sqrt 101

private theorem sqrt101_gt_ten : 10 < Real.sqrt 101 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt101_lt : Real.sqrt 101 < 101 / 10 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101 / 10)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem cChp4_bounds : (1198 / 100 : ℝ) < cChp4 ∧ cChp4 < 12 := by
  have hs0 := sqrt101_gt_ten
  have hs1 := sqrt101_lt
  have hpos : 0 < Real.sqrt 101 := by linarith
  have hlo : 20 / (101 / 10 : ℝ) < 20 / Real.sqrt 101 :=
    div_lt_div_of_pos_left (by norm_num) hpos hs1
  have hhi : 20 / Real.sqrt 101 < 20 / (10 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hs0
  dsimp only [cChp4]
  constructor <;> linarith

private theorem phi1_ten_lt (y : ℝ) (hy : y ≠ 10) :
    loaSmoothedObjective (quadLoss cChp4) (fun _ : Fin 4 ↦ cnn1) (Real.sigmoid 0) 1 10 <
      loaSmoothedObjective (quadLoss cChp4) (fun _ : Fin 4 ↦ cnn1) (Real.sigmoid 0) 1 y := by
  have h10 : loaSmoothedObjective (quadLoss cChp4) (fun _ : Fin 4 ↦ cnn1) (Real.sigmoid 0) 1 10 =
      quadLoss cChp4 10 + 2 * (Real.sqrt 101 - 1) := by
    rw [loaSmoothedObjective_def, smoothedGroupL21Reg_eq_sum_sqrt, Real.sigmoid_zero]
    have hc : cnn1 10 = 10 := by
      rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one (by norm_num)]
    simp only [hc, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring_nf
  have h10_lt : loaSmoothedObjective (quadLoss cChp4) (fun _ : Fin 4 ↦ cnn1)
      (Real.sigmoid 0) 1 10 < 21 := by
    have hcb := cChp4_bounds
    have hq : quadLoss cChp4 10 < 2 := by
      dsimp only [quadLoss]; nlinarith [hcb.1, hcb.2]
    have hs := sqrt101_lt
    linarith
  by_cases hy1 : y < 1
  · have hge : 59 ≤ loaSmoothedObjective (quadLoss cChp4) (fun _ : Fin 4 ↦ cnn1)
        (Real.sigmoid 0) 1 y := by
      rw [loaSmoothedObjective_def]
      have hreg : 0 ≤ Real.sigmoid 0 * smoothedGroupL21Reg (fun _ : Fin 4 ↦ cnn1) 1 y :=
        mul_nonneg (Real.sigmoid_pos 0).le (smoothedGroupL21Reg_nonneg _ zero_le_one y)
      have hq : 59 ≤ quadLoss cChp4 y := by
        have hcb := cChp4_bounds
        dsimp only [quadLoss]
        nlinarith [hcb.1, hy1]
      linarith
    linarith
  · push Not at hy1
    rw [h10, loaSmoothedObjective_def, smoothedGroupL21Reg_eq_sum_sqrt, Real.sigmoid_zero]
    have hcy : cnn1 y = y := by rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one hy1]
    simp only [hcy, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hs0 : 0 < Real.sqrt 101 := by linarith [sqrt101_gt_ten]
    have hcs_sq : ((10 * y + 1) / Real.sqrt 101) ^ 2 < y ^ 2 + 1 := by
      have hsq : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
      have hpos_diff : 0 < (y - 10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
      rw [div_pow, hsq, div_lt_iff₀ (by positivity)]
      nlinarith
    have hlin_sqrt : (10 * y + 1) / Real.sqrt 101 < Real.sqrt (y ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (10 * y + 1) / Real.sqrt 101)]
      exact Real.sqrt_lt_sqrt (by positivity) hcs_sq
    have h_id : 2 * ((10 * y + 1) / Real.sqrt 101 - Real.sqrt 101) =
        (20 / Real.sqrt 101) * (y - 10) := by
      have hsq : Real.sqrt 101 * Real.sqrt 101 = 101 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs0.ne']
      nlinarith [hsq]
    have hq_diff : quadLoss cChp4 y - quadLoss cChp4 10 =
        (y - 10) ^ 2 / 2 - (20 / Real.sqrt 101) * (y - 10) := by
      dsimp only [quadLoss, cChp4]
      ring
    have hy_diff_pos : 0 < (y - 10) ^ 2 / 2 := by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr hy); positivity
    linarith

/-- Concrete counterexample refuting Chapter 4's literal smoothing bounds
`R_ε(x) ≤ R(x) ≤ R_ε(x) + ε` (`tex/chapter4.tex:362`), `φ_ε(x) ≥ φ(x) - ε`
(`tex/chapter4.tex:1277`), and Lemma 4 (`lem:phi_decay`, `tex/chapter4.tex:1291`) under all
standing hypotheses `(a1)`–`(a4)` with `κ =
  Real.sigmoid 0` and bias-free `vanillaCnn` regularizers. -/
theorem chapter4_envelope_and_phi_decay_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let W_in : Fin 4 → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ e.symm.toContinuousLinearMap
    let hidden : Fin 4 → List (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ []
    let W_out : Fin 4 → (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      fun _ ↦ e.toContinuousLinearMap
    let g : Fin 4 → ℝ → ℝ := fun j ↦ vanillaCnn 1 (W_in j) (hidden j) (W_out j)
    let κ : ℝ := Real.sigmoid 0
    let c : ℝ := 10 + 20 / Real.sqrt 101
    let f : ℝ → ℝ := fun x ↦ (x - c) ^ 2 / 2
    let gradf : ℝ → ℝ := fun x ↦ x - c
    let x₀ : ℝ := 10
    let ε₀ : ℝ := 1
    let γ : ℝ := 1 / 2
    TauCeti.HasLipschitzGrad 1 f gradf ∧
      (∀ j : Fin 4, Differentiable ℝ (g j)) ∧
      (∀ (j : Fin 4) (x y : ℝ), ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
      (∀ (j : Fin 4) (x : ℝ), ‖fderiv ℝ (g j) x‖ ≤ 1) ∧
      VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (loaObjective f g κ x : EReal)) ∧
      (κ * smoothedGroupL21Reg g ε₀ x₀ + ε₀ < κ * groupL21Reg g x₀) ∧
      (loaSmoothedObjective f g κ ε₀ x₀ < loaObjective f g κ x₀ - ε₀) ∧
      ∀ {αInit τ : ℕ → ℝ} {ρ a σ : ℝ},
        0 < ρ → ρ < 1 → 0 < a → 0 < σ → (∀ t, 0 < αInit t) → (∀ t, 0 < τ t) →
          loaSmoothedObjective f g κ
              (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0)
              (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0) +
              loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 <
            loaSmoothedObjective f g κ
              (loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 1)
              (loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 1) +
              loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 1 := by
  intro e W_in hidden W_out g κ c f gradf x₀ ε₀ γ
  have h_eq : g = fun _ : Fin 4 ↦ cnn1 := rfl
  have hf_eq : f = quadLoss cChp4 := rfl
  have hgf_eq : gradf = quadGrad cChp4 := rfl
  have hcoer : VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (loaObjective f g κ x : EReal)) := by
    rw [hf_eq]
    exact isCoercive_loaObjective_of_isCoercive (quadLoss cChp4) g (Real.sigmoid_pos 0).le
      (isCoercive_quadLoss cChp4)
  have hcnn10 : cnn1 10 = 10 := by
    rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one (by norm_num)]
  have hreg_lt : κ * smoothedGroupL21Reg g ε₀ x₀ + ε₀ < κ * groupL21Reg g x₀ := by
    rw [h_eq]
    simp only [κ, Real.sigmoid_zero, smoothedGroupL21Reg_eq_sum_sqrt, groupL21Reg_def, x₀, ε₀,
      hcnn10,
      Real.norm_eq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
    linarith [sqrt101_lt]
  have hobj_lt : loaSmoothedObjective f g κ ε₀ x₀ < loaObjective f g κ x₀ - ε₀ := by
    rw [loaSmoothedObjective_def, loaObjective_def]; linarith
  refine ⟨by rw [hf_eq, hgf_eq]; exact hasLipschitzGrad_quadLoss cChp4,
    fun _ ↦ differentiable_cnn1, fun _ ↦ norm_fderiv_cnn1_sub_le, fun _ ↦ norm_fderiv_cnn1_le,
    hcoer, hreg_lt, hobj_lt, ?_⟩
  intro αInit τ ρ a σ hρ0 hρ1 ha hσ _ _
  have hgrad0 : loaSmoothedGrad gradf g κ 1 10 = 0 := by
    rw [hgf_eq, h_eq, loaSmoothedGrad_const_cnn1_of_ge_one (by norm_num : (1 : ℝ) ≤ 10)]
    simp only [quadGrad, cChp4, κ, Real.sigmoid_zero]
    norm_num; ring
  have hstate1 : loaState f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 1 = 10 := by
    rw [loaState_succ, loaEps_zero, loaState_zero, loaFixedStep_def]
    split_ifs with hacc
    · by_contra hne
      have hlt := phi1_ten_lt _ hne
      rw [← hf_eq, ← h_eq] at hlt
      rw [loaAcceptU_iff] at hacc
      have hdec := hacc.2
      have hnonpos : -(1 / a) * ‖loaCandidateU gradf g κ 1 10 (αInit 0) (τ 0) - 10‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
      linarith
    · rw [loaCandidateV_def]
      change 10 - gdBacktrackStep (loaSmoothedObjective f g κ 1)
          (loaSmoothedGrad gradf g κ 1) 10 (αInit 0) ρ a •
        loaSmoothedGrad gradf g κ 1 10 = 10
      rw [hgrad0, smul_zero, sub_zero]
  have hred0 : loaReducesAt f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 0 := by
    rw [loaReducesAt_iff, loaEps_zero, hstate1]
    change ‖loaSmoothedGrad gradf g κ 1 10‖ < σ * γ * 1
    rw [hgrad0, norm_zero]
    dsimp only [γ]; positivity
  have heps1 : loaEps f gradf g κ αInit τ ρ γ a σ ε₀ x₀ 1 = 1 / 2 := by
    rw [loaEps_succ_of_reduces hred0, loaEps_zero]; dsimp only [γ, ε₀]; ring
  rw [loaEps_zero, loaState_zero, hstate1, heps1]
  simp only [ε₀, x₀, loaSmoothedObjective_def, h_eq, smoothedGroupL21Reg_eq_sum_sqrt, hcnn10,
    Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, κ, Real.sigmoid_zero]
  have h10025 : (10 : ℝ) < Real.sqrt (100 + 1 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs101 := sqrt101_lt
  ring_nf at *
  linarith

/-- Concrete counterexample refuting Chapter 4 Lemma 3 Part 2 (`lem:inner`,
`tex/chapter4.tex:1202`) even when `0 < δ < L_ε / (2 / a + L_ε) < 1` and the intended stepsize
lower bound `δ / L_ε ≤ min αMin (ρ / (2 / a + L_ε))` holds: omitting `κ * m` in `+ ε` makes
the literal RHS strictly negative while `0 ∈ S` (`S.Nonempty`, `1 ≤ S.ncard`, `0 ≤ sSup S`). -/
theorem chapter4_lem_inner_part2_missing_kappa_m_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let W_in : Fin 4 → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ e.symm.toContinuousLinearMap
    let hidden : Fin 4 → List (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ []
    let W_out : Fin 4 → (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      fun _ ↦ e.toContinuousLinearMap
    let g : Fin 4 → ℝ → ℝ := fun j ↦ vanillaCnn 1 (W_in j) (hidden j) (W_out j)
    let κ : ℝ := Real.sigmoid 0
    let c : ℝ := 10 + 20 / Real.sqrt 101
    let f : ℝ → ℝ := fun x ↦ (x - c) ^ 2 / 2
    let gradf : ℝ → ℝ := fun x ↦ x - c
    let Lf : ℝ := 1
    let Lg : ℝ := 1 / 2
    let M : ℝ := 1
    let ε : ℝ := 1
    let L_ε : ℝ := Lf + (Fintype.card (Fin 4) : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let αMin : ℝ := 1 / 10
    let αInit : ℕ → ℝ := fun _ ↦ 1 / 10
    let τ : ℕ → ℝ := fun _ ↦ 1 / 10
    let ρ : ℝ := 1 / 2
    let a : ℝ := 1
    let η : ℝ := 1 / 100
    let x₀ : ℝ := 21 / 2
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let φStar := sInf (Set.range (loaObjective f g κ))
    let S : Set ℕ := {t : ℕ | η ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖}
    TauCeti.HasLipschitzGrad Lf f gradf ∧
      (∀ j : Fin 4, Differentiable ℝ (g j)) ∧
      (∀ (j : Fin 4) (y₁ y₂ : ℝ), ‖fderiv ℝ (g j) y₁ - fderiv ℝ (g j) y₂‖ ≤ Lg * ‖y₁ - y₂‖) ∧
      (∀ (j : Fin 4) (y : ℝ), ‖fderiv ℝ (g j) y‖ ≤ M) ∧
      VariationalAnalysis.IsCoercive (fun y : ℝ ↦ (loaObjective f g κ y : EReal)) ∧
      (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < L_ε / (2 / a + L_ε) ∧ L_ε / (2 / a + L_ε) < 1 ∧
      (1 / 20 : ℝ) / L_ε ≤ αMin ∧ (1 / 20 : ℝ) / L_ε ≤ ρ / (2 / a + L_ε) ∧
      0 ∈ S ∧ S.Finite ∧ (1 : ℝ) ≤ (S.ncard : ℝ) ∧
      ∀ {δ : ℝ}, 0 < δ →
        max (a * L_ε ^ 2 / (δ ^ 2 * η ^ 2)) (a ^ 3 / η ^ 2) *
          (loaSmoothedObjective f g κ ε x₀ - φStar + ε) < 0 := by
  intro e W_in hidden W_out g κ c f gradf Lf Lg M ε L_ε αMin αInit τ ρ a η x₀ x φStar S
  have h_eq : g = fun _ : Fin 4 ↦ cnn1 := rfl
  have hf_eq : f = quadLoss cChp4 := rfl
  have hgf_eq : gradf = quadGrad cChp4 := rfl
  have hf_lip : TauCeti.HasLipschitzGrad Lf f gradf := by
    rw [hf_eq, hgf_eq]; exact hasLipschitzGrad_quadLoss cChp4
  have hcoer : VariationalAnalysis.IsCoercive (fun y : ℝ ↦ (loaObjective f g κ y : EReal)) := by
    rw [hf_eq]
    exact isCoercive_loaObjective_of_isCoercive (quadLoss cChp4) g (Real.sigmoid_pos 0).le
      (isCoercive_quadLoss cChp4)
  have hLε : L_ε = 11 := by simp only [L_ε, Lf, Lg, M, ε, Fintype.card_fin]; norm_num
  have h11125_lo : (21 / 2 : ℝ) < Real.sqrt (111 + 1 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h11125_hi : Real.sqrt (111 + 1 / 4) < 106 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 106 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx0_grad : (48 / 100 : ℝ) < loaSmoothedGrad gradf g κ ε x₀ ∧
      loaSmoothedGrad gradf g κ ε x₀ < 52 / 100 := by
    rw [hgf_eq, h_eq, loaSmoothedGrad_const_cnn1_of_ge_one (by norm_num : (1 : ℝ) ≤ x₀)]
    simp only [quadGrad, x₀, κ, Real.sigmoid_zero, ε, Nat.cast_ofNat]
    have hcb := cChp4_bounds
    have hsq_eq : (1 : ℝ) ^ 2 + (21 / 2 : ℝ) ^ 2 = 111 + 1 / 4 := by norm_num
    rw [hsq_eq]
    have hq_lo : 21 / Real.sqrt (111 + 1 / 4) > 21 / (106 / 10 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) h11125_hi
    have hq_hi : 21 / Real.sqrt (111 + 1 / 4) < 21 / (21 / 2 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h11125_lo
    have hmul : (1 / 2 : ℝ) * 4 * ((21 / 2 : ℝ) / Real.sqrt (111 + 1 / 4)) =
        21 / Real.sqrt (111 + 1 / 4) := by ring
    constructor <;> linarith [hcb.1, hcb.2, hq_lo, hq_hi, hmul]
  have haccept_false : ¬ loaAcceptU f gradf g κ ε a x₀
      (loaCandidateU gradf g κ ε x₀ (αInit 0) (τ 0)) := by
    intro hacc
    rw [loaAcceptU_iff] at hacc
    have hnorm := hacc.1
    rw [loaCandidateU_def] at hnorm
    set z := x₀ - αInit 0 • gradf x₀
    set u := z - τ 0 • (κ • smoothedRegGrad g ε z)
    have hreg_bd : |κ • smoothedRegGrad g ε z| ≤ 2 := by
      rw [h_eq]
      have hterm : ∀ j : Fin 4,
          |(fderiv ℝ cnn1 z).adjoint (smoothedUnitVec ε (cnn1 z))| ≤ 1 := fun _ ↦ by
        rw [adjoint_fderiv_cnn1_apply, abs_mul,
          abs_of_nonneg (smoothReluDeriv_nonneg zero_lt_one z)]
        have h1 := smoothReluDeriv_le_one zero_lt_one z
        have h2 : |smoothedUnitVec ε (cnn1 z)| ≤ 1 := by
          simpa [Real.norm_eq_abs] using norm_smoothedUnitVec_le_one zero_lt_one (cnn1 z)
        nlinarith [abs_nonneg (smoothedUnitVec ε (cnn1 z))]
      rw [smoothedRegGrad_def, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sigmoid_pos 0).le]
      have hsum : |∑ j : Fin 4, (fderiv ℝ cnn1 z).adjoint (smoothedUnitVec ε (cnn1 z))| ≤ 4 := by
        calc |∑ j : Fin 4, (fderiv ℝ cnn1 z).adjoint (smoothedUnitVec ε (cnn1 z))|
            ≤ ∑ _j : Fin 4, |(fderiv ℝ cnn1 z).adjoint (smoothedUnitVec ε (cnn1 z))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 4 := by norm_num
      rw [Real.sigmoid_zero]
      linarith
    have hu_diff : |u - x₀| ≤ 4 / 10 := by
      have hcb := cChp4_bounds
      have hg_bd : |gradf x₀| ≤ 2 := by
        dsimp only [gradf, c, x₀]
        rw [abs_le]
        change -(2 : ℝ) ≤ 21 / 2 - cChp4 ∧ 21 / 2 - cChp4 ≤ 2
        constructor <;> linarith [hcb.1, hcb.2]
      have hsub : u - x₀ = -(αInit 0 * gradf x₀ + τ 0 * (κ • smoothedRegGrad g ε z)) := by
        dsimp only [u, z, smul_eq_mul]; ring
      rw [hsub, abs_neg]
      have htri := abs_add_le (αInit 0 * gradf x₀) (τ 0 * (κ • smoothedRegGrad g ε z))
      have ha1 : αInit 0 = 1 / 10 := rfl
      have ht1 : τ 0 = 1 / 10 := rfl
      rw [abs_mul, abs_of_pos (by norm_num : 0 < αInit 0), abs_mul,
        abs_of_pos (by norm_num : 0 < τ 0), ha1, ht1] at htri
      linarith
    have hgrad_le : |loaSmoothedGrad gradf g κ ε x₀| ≤ 4 / 10 := by
      simpa [Real.norm_eq_abs, a, one_mul] using hnorm.trans (mul_le_mul_of_nonneg_left hu_diff
        zero_le_one)
    rw [abs_of_pos (by linarith [hx0_grad.1])] at hgrad_le
    linarith [hx0_grad.1]
  have hx1_eq : x 1 = x₀ - gdBacktrackStep (loaSmoothedObjective f g κ ε)
      (loaSmoothedGrad gradf g κ ε) x₀ (αInit 0) ρ a • loaSmoothedGrad gradf g κ ε x₀ := by
    dsimp only [x]
    rw [show (1 : ℕ) = 0 + 1 from rfl, loaFixedSeq_succ, loaFixedSeq_zero, loaFixedStep_def]
    split_ifs
    rw [loaCandidateV_def]
  have hx1_ge : (104 / 10 : ℝ) ≤ x 1 := by
    have hα_pos : 0 ≤ gdBacktrackStep (loaSmoothedObjective f g κ ε)
        (loaSmoothedGrad gradf g κ ε) x₀ (αInit 0) ρ a :=
      (gdBacktrackStep_pos _ _ _ (by norm_num) (by norm_num)).le
    have hα_le : gdBacktrackStep (loaSmoothedObjective f g κ ε)
        (loaSmoothedGrad gradf g κ ε) x₀ (αInit 0) ρ a ≤ 1 / 10 :=
      gdBacktrackStep_le_init _ _ _ (by norm_num) (by norm_num) (by norm_num)
    rw [hx1_eq, smul_eq_mul]
    nlinarith [hx0_grad.1, hx0_grad.2]
  have hx1_le : x 1 ≤ 21 / 2 := by
    have hα_pos : 0 ≤ gdBacktrackStep (loaSmoothedObjective f g κ ε)
        (loaSmoothedGrad gradf g κ ε) x₀ (αInit 0) ρ a :=
      (gdBacktrackStep_pos _ _ _ (by norm_num) (by norm_num)).le
    rw [hx1_eq, smul_eq_mul]
    nlinarith [hx0_grad.1]
  have hgrad1_ge : (36 / 100 : ℝ) < loaSmoothedGrad gradf g κ ε (x 1) := by
    rw [hgf_eq, h_eq, loaSmoothedGrad_const_cnn1_of_ge_one (by linarith)]
    simp only [quadGrad, κ, Real.sigmoid_zero, ε, Nat.cast_ofNat]
    have hcb := cChp4_bounds
    have hs_pos : 0 < Real.sqrt (1 ^ 2 + x 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_lt : Real.sqrt (1 ^ 2 + x 1 ^ 2) < 106 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 106 / 10)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      nlinarith [hx1_ge, hx1_le]
    have hdiv : 2 * x 1 / (106 / 10 : ℝ) < 2 * x 1 / Real.sqrt (1 ^ 2 + x 1 ^ 2) :=
      div_lt_div_of_pos_left (by linarith) hs_pos hs_lt
    have hmul : 2 * (104 / 10 : ℝ) / (106 / 10) ≤ 2 * x 1 / (106 / 10) := by linarith
    have heq2 : (1 / 2 : ℝ) * 4 * (x 1 / Real.sqrt (1 ^ 2 + x 1 ^ 2)) =
        2 * x 1 / Real.sqrt (1 ^ 2 + x 1 ^ 2) := by ring
    linarith [hcb.2]
  have h0_mem : 0 ∈ S := by
    dsimp only [S, η]
    rw [Set.mem_ofPred_eq, zero_add, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hfin_ncard := loaFixedSeq_exceedance_le (ρ := ρ) (a := a) (αMin := αMin) (τ := τ)
    (x₀ := x₀) hf_lip (Real.sigmoid_pos 0).le zero_lt_one (by norm_num : 0 ≤ Lg) zero_le_one
    (fun _ ↦ differentiable_cnn1) (fun _ ↦ norm_fderiv_cnn1_sub_le)
    (fun _ ↦ norm_fderiv_cnn1_le) hcoer (by norm_num : 0 < ρ) (by norm_num : ρ < 1)
    (by norm_num : 0 < a) (by norm_num : 0 < αMin) (fun _ ↦ le_rfl) (by norm_num : 0 < η)
  have hS_fin : S.Finite := hfin_ncard.1
  have hS_card : (1 : ℝ) ≤ (S.ncard : ℝ) := by
    have hpos : 0 < S.ncard := (Set.ncard_pos hS_fin).mpr ⟨0, h0_mem⟩
    exact_mod_cast hpos
  have hphiStar_ge : 2 * cChp4 - 2 ≤ φStar := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [loaObjective_def, h_eq, hf_eq]
    by_cases hy : y ≤ 1
    · have hcb := cChp4_bounds
      have hreg : 0 ≤ κ * groupL21Reg (fun _ : Fin 4 ↦ cnn1) y :=
        mul_nonneg (Real.sigmoid_pos 0).le (groupL21Reg_nonneg _ y)
      have hq : 2 * cChp4 - 2 ≤ quadLoss cChp4 y := by
        dsimp only [quadLoss]; nlinarith [hcb.1, hcb.2]
      linarith
    · push Not at hy
      have hcy : cnn1 y = y := by rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one hy.le]
      simp only [groupL21Reg_def, hcy, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < y),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, κ, Real.sigmoid_zero]
      dsimp only [quadLoss]
      nlinarith [sq_nonneg (y - (cChp4 - 2))]
  have hgap_neg : loaSmoothedObjective f g κ ε x₀ - φStar + ε < 0 := by
    have hcb := cChp4_bounds
    have hc40 : 2196 / 100 < 2 * cChp4 - 2 := by
      have hs0 : 0 < Real.sqrt 101 := by linarith [sqrt101_gt_ten]
      have hdiv : 40 / (101 / 10 : ℝ) < 40 / Real.sqrt 101 :=
        div_lt_div_of_pos_left (by norm_num) hs0 sqrt101_lt
      have hmul40 : 2 * (10 + 20 / Real.sqrt 101) - 2 = 18 + 40 / Real.sqrt 101 := by ring
      dsimp only [cChp4]
      linarith
    have hobj_hi : loaSmoothedObjective f g κ ε x₀ < 204 / 10 := by
      dsimp only [κ]
      rw [loaSmoothedObjective_def, h_eq, hf_eq, smoothedGroupL21Reg_eq_sum_sqrt, Real.sigmoid_zero]
      have hc0 : cnn1 x₀ = x₀ := by
        rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one (by norm_num : (1 : ℝ) ≤ x₀)]
      simp only [hc0, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ε, x₀]
      have hq : quadLoss cChp4 (21 / 2) < 113 / 100 := by
        dsimp only [quadLoss]; nlinarith [hcb.1, hcb.2]
      have hsq : (1 : ℝ) ^ 2 + (21 / 2 : ℝ) ^ 2 = 111 + 1 / 4 := by norm_num
      linarith [h11125_hi]
    dsimp only [ε] at *
    linarith
  refine ⟨hf_lip, fun _ ↦ differentiable_cnn1, fun _ ↦ norm_fderiv_cnn1_sub_le,
    fun _ ↦ norm_fderiv_cnn1_le, hcoer, by norm_num, ?_, ?_, ?_, ?_, h0_mem, hS_fin, hS_card, ?_⟩
  · rw [hLε]; norm_num
  · rw [hLε]; norm_num
  · rw [hLε]; norm_num
  · rw [hLε]; norm_num
  · intro δ _
    have hCpos : 0 < max (a * L_ε ^ 2 / (δ ^ 2 * η ^ 2)) (a ^ 3 / η ^ 2) :=
      lt_of_lt_of_le (by dsimp only [a, η]; positivity) (le_max_right _ _)
    exact mul_neg_of_pos_of_neg hCpos hgap_neg

/-- Concrete counterexample refuting Chapter 4 Lemma 3 Part 2 (`lem:inner`,
`tex/chapter4.tex:1202`) **even after** repairing `+ ε` to `+ κ * m * ε`, because Algorithm 1
omits any stepsize lower bound `δ / L_ε ≤ α_t`: with `αInit _ = 1 / 10000 < δ / L_ε`,
`4000 ≤ S.ncard` and `3999 ≤ sSup S`, strictly exceeding the repaired bound `≤ 2965`. -/
theorem chapter4_lem_inner_part2_unguarded_alpha_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let W_in : Fin 1 → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ e.symm.toContinuousLinearMap
    let hidden : Fin 1 → List (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ []
    let W_out : Fin 1 → (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      fun _ ↦ e.toContinuousLinearMap
    let g : Fin 1 → ℝ → ℝ := fun j ↦ vanillaCnn 1 (W_in j) (hidden j) (W_out j)
    let κ : ℝ := Real.sigmoid 0
    let f : ℝ → ℝ := fun x ↦ (x - 10) ^ 2 / 2
    let gradf : ℝ → ℝ := fun x ↦ x - 10
    let Lf : ℝ := 1
    let Lg : ℝ := 1 / 2
    let M : ℝ := 1
    let ε : ℝ := 1
    let L_ε : ℝ := Lf + (Fintype.card (Fin 1) : ℝ) * (Lg + 2 * M ^ 2 / ε)
    let αInit : ℕ → ℝ := fun _ ↦ 1 / 10000
    let τ : ℕ → ℝ := fun _ ↦ 1 / 10000
    let ρ : ℝ := 1 / 2
    let a : ℝ := 1
    let δ : ℝ := 1 / 2
    let η : ℝ := 1
    let x₀ : ℝ := 20
    let x := loaFixedSeq f gradf g κ ε αInit τ ρ a x₀
    let φStar := sInf (Set.range (loaObjective f g κ))
    let S : Set ℕ := {t : ℕ | η ≤ ‖loaSmoothedGrad gradf g κ ε (x (t + 1))‖}
    TauCeti.HasLipschitzGrad Lf f gradf ∧
      (∀ j : Fin 1, Differentiable ℝ (g j)) ∧
      (∀ (j : Fin 1) (y₁ y₂ : ℝ), ‖fderiv ℝ (g j) y₁ - fderiv ℝ (g j) y₂‖ ≤ Lg * ‖y₁ - y₂‖) ∧
      (∀ (j : Fin 1) (y : ℝ), ‖fderiv ℝ (g j) y‖ ≤ M) ∧
      VariationalAnalysis.IsCoercive (fun y : ℝ ↦ (loaObjective f g κ y : EReal)) ∧
      0 < δ ∧ δ < L_ε / (2 / a + L_ε) ∧ L_ε / (2 / a + L_ε) < 1 ∧
      S.Finite ∧ 3999 ∈ S ∧ (3999 : ℝ) ≤ ((sSup S : ℕ) : ℝ) ∧ (4000 : ℝ) ≤ (S.ncard : ℝ) ∧
      max (a * L_ε ^ 2 / (δ ^ 2 * η ^ 2)) (a ^ 3 / η ^ 2) *
          (loaSmoothedObjective f g κ ε x₀ - φStar + κ * (Fintype.card (Fin 1) : ℝ) * ε) <
        3999 := by
  intro e W_in hidden W_out g κ f gradf Lf Lg M ε L_ε αInit τ ρ a δ η x₀ x φStar S
  have h_eq : g = fun _ : Fin 1 ↦ cnn1 := rfl
  have hf_eq : f = quadLoss 10 := rfl
  have hgf_eq : gradf = quadGrad 10 := rfl
  have hf_lip : TauCeti.HasLipschitzGrad Lf f gradf := by
    rw [hf_eq, hgf_eq]; exact hasLipschitzGrad_quadLoss 10
  have hcoer : VariationalAnalysis.IsCoercive (fun y : ℝ ↦ (loaObjective f g κ y : EReal)) := by
    rw [hf_eq]
    exact isCoercive_loaObjective_of_isCoercive (quadLoss 10) g (Real.sigmoid_pos 0).le
      (isCoercive_quadLoss 10)
  have hLε : L_ε = 7 / 2 := by simp only [L_ε, Lf, Lg, M, ε, Fintype.card_fin]; norm_num
  have hgrad_bounds : ∀ y : ℝ, 12 ≤ y → y ≤ 20 →
      2 ≤ loaSmoothedGrad gradf g κ ε y ∧ loaSmoothedGrad gradf g κ ε y ≤ 11 := by
    intro y hy12 hy20
    rw [hgf_eq, h_eq, loaSmoothedGrad_const_cnn1_of_ge_one (by linarith)]
    simp only [quadGrad, κ, Real.sigmoid_zero, ε, Nat.cast_one, mul_one]
    have hs_pos : 0 < Real.sqrt (1 ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hgt : y < Real.sqrt (1 ^ 2 + y ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq (by linarith : 0 ≤ y)]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    have hfrac_pos : 0 < y / Real.sqrt (1 ^ 2 + y ^ 2) := div_pos (by linarith) hs_pos
    have hfrac_lt : y / Real.sqrt (1 ^ 2 + y ^ 2) < 1 := (div_lt_one hs_pos).mpr hgt
    constructor <;> linarith
  have hxt_inv : ∀ t : ℕ, t ≤ 4000 → 20 - (t : ℝ) * (1 / 500) ≤ x t ∧ x t ≤ 20 := by
    intro t ht
    induction t with
    | zero => simp [x, x₀]
    | succ t ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_of_succ_le ht)
      have ht_le : (t : ℝ) ≤ 3999 := by exact_mod_cast Nat.le_pred_of_lt ht
      have hxt12 : 12 ≤ x t := by linarith
      obtain ⟨hg_lo, hg_hi⟩ := hgrad_bounds (x t) hxt12 ih_hi
      have hacc_false : ¬ loaAcceptU f gradf g κ ε a (x t)
          (loaCandidateU gradf g κ ε (x t) (αInit t) (τ t)) := by
        intro hacc
        rw [loaAcceptU_iff] at hacc
        have hnorm := hacc.1
        rw [loaCandidateU_def] at hnorm
        set z := x t - αInit t • gradf (x t)
        set u := z - τ t • (κ • smoothedRegGrad g ε z)
        have hreg_bd : |κ • smoothedRegGrad g ε z| ≤ 1 / 2 := by
          rw [h_eq, smoothedRegGrad_def, smul_eq_mul, abs_mul,
            abs_of_nonneg (Real.sigmoid_pos 0).le]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            adjoint_fderiv_cnn1_apply]
          have h1 : |smoothReluDeriv 1 z * smoothedUnitVec ε (cnn1 z)| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (smoothReluDeriv_nonneg zero_lt_one z)]
            have hd := smoothReluDeriv_le_one zero_lt_one z
            have hs : |smoothedUnitVec ε (cnn1 z)| ≤ 1 := by
              simpa [Real.norm_eq_abs] using norm_smoothedUnitVec_le_one zero_lt_one (cnn1 z)
            nlinarith [abs_nonneg (smoothedUnitVec ε (cnn1 z))]
          rw [Real.sigmoid_zero]
          linarith
        have hu_diff : |u - x t| ≤ 1 := by
          have hg_f : |gradf (x t)| ≤ 10 := by
            dsimp only [gradf]; rw [abs_le]; constructor <;> linarith
          have hsub : u - x t = -(αInit t * gradf (x t) + τ t * (κ • smoothedRegGrad g ε z)) := by
            dsimp only [u, z, smul_eq_mul]; ring
          rw [hsub, abs_neg]
          have htri := abs_add_le (αInit t * gradf (x t)) (τ t * (κ • smoothedRegGrad g ε z))
          have ha1 : αInit t = 1 / 10000 := rfl
          have ht1 : τ t = 1 / 10000 := rfl
          rw [abs_mul, abs_of_pos (by norm_num : 0 < αInit t), abs_mul,
            abs_of_pos (by norm_num : 0 < τ t), ha1, ht1] at htri
          linarith
        have hgrad_le : loaSmoothedGrad gradf g κ ε (x t) ≤ 1 := by
          have h := hnorm.trans (mul_le_mul_of_nonneg_left hu_diff zero_le_one)
          simpa [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < loaSmoothedGrad gradf g κ ε (x t)),
            a, one_mul] using h
        linarith
      have hsucc : x (t + 1) = x t - gdBacktrackStep (loaSmoothedObjective f g κ ε)
          (loaSmoothedGrad gradf g κ ε) (x t) (αInit t) ρ a •
          loaSmoothedGrad gradf g κ ε (x t) := by
        dsimp only [x]
        rw [loaFixedSeq_succ, loaFixedStep_def]
        split_ifs with hacc
        · exact absurd hacc hacc_false
        · rw [loaCandidateV_def]
      have hα_pos : 0 ≤ gdBacktrackStep (loaSmoothedObjective f g κ ε)
          (loaSmoothedGrad gradf g κ ε) (x t) (αInit t) ρ a :=
        (gdBacktrackStep_pos _ _ _ (by norm_num) (by norm_num)).le
      have hα_le : gdBacktrackStep (loaSmoothedObjective f g κ ε)
          (loaSmoothedGrad gradf g κ ε) (x t) (αInit t) ρ a ≤ 1 / 10000 :=
        gdBacktrackStep_le_init _ _ _ (by norm_num) (by norm_num) (by norm_num)
      rw [hsucc, smul_eq_mul, Nat.cast_succ]
      constructor <;> nlinarith
  have hrange_sub : ∀ t ∈ Finset.range 4000, t ∈ S := by
    intro t ht
    have ht4 : t < 4000 := Finset.mem_range.mp ht
    obtain ⟨hlo, hhi⟩ := hxt_inv (t + 1) ht4
    have ht1 : ((t + 1 : ℕ) : ℝ) ≤ 4000 := by exact_mod_cast ht4
    obtain ⟨hg_lo, _⟩ := hgrad_bounds (x (t + 1)) (by linarith) hhi
    dsimp only [S]
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (by linarith)]
    dsimp only [η]; linarith
  have h3999_mem : 3999 ∈ S := hrange_sub 3999 (Finset.mem_range.mpr (by norm_num))
  have hfin_ncard := loaFixedSeq_exceedance_le (ρ := ρ) (a := a) (αMin := 1 / 10000) (τ := τ)
    (x₀ := x₀) hf_lip (Real.sigmoid_pos 0).le zero_lt_one (by norm_num : 0 ≤ Lg) zero_le_one
    (fun _ ↦ differentiable_cnn1) (fun _ ↦ norm_fderiv_cnn1_sub_le)
    (fun _ ↦ norm_fderiv_cnn1_le) hcoer (by norm_num : 0 < ρ) (by norm_num : ρ < 1)
    (by norm_num : 0 < a) (by norm_num : (0 : ℝ) < 1 / 10000) (fun _ ↦ le_rfl)
    (by norm_num : 0 < η)
  have hS_fin : S.Finite := hfin_ncard.1
  have hsSup_ge : (3999 : ℝ) ≤ ((sSup S : ℕ) : ℝ) := by
    exact_mod_cast le_csSup hS_fin.bddAbove h3999_mem
  have hcard_ge : (4000 : ℝ) ≤ (S.ncard : ℝ) := by
    have hsub : (↑(Finset.range 4000) : Set ℕ) ⊆ S := fun t ht ↦ hrange_sub t ht
    have hle := Set.ncard_le_ncard hsub hS_fin
    rw [Set.ncard_coe_finset, Finset.card_range] at hle
    exact_mod_cast hle
  have hphiStar_nonneg : 0 ≤ φStar := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [loaObjective_def]
    have hq : 0 ≤ f y := by dsimp only [f]; positivity
    have hreg := mul_nonneg (Real.sigmoid_pos 0).le (groupL21Reg_nonneg g y)
    linarith
  have hx0_obj_le : loaSmoothedObjective f g κ ε x₀ ≤ 60 := by
    dsimp only [κ]
    rw [loaSmoothedObjective_def, h_eq, hf_eq, smoothedGroupL21Reg_eq_sum_sqrt, Real.sigmoid_zero]
    have hc20 : cnn1 20 = 20 := by
      rw [cnn1_eq_smoothRelu, smoothRelu_of_ge zero_lt_one (by norm_num)]
    simp only [x₀, ε, hc20, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_one]
    have hq : quadLoss 10 20 = 50 := by dsimp only [quadLoss]; norm_num
    have hsq : Real.sqrt (20 ^ 2 + 1 ^ 2) < 21 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hq, one_mul]
    norm_num at hsq ⊢
    linarith
  have hC_eq : max (a * L_ε ^ 2 / (δ ^ 2 * η ^ 2)) (a ^ 3 / η ^ 2) = 49 := by
    rw [hLε]; dsimp only [a, δ, η]; norm_num
  have h_rhs_lt : max (a * L_ε ^ 2 / (δ ^ 2 * η ^ 2)) (a ^ 3 / η ^ 2) *
      (loaSmoothedObjective f g κ ε x₀ - φStar + κ * (Fintype.card (Fin 1) : ℝ) * ε) < 3999 := by
    rw [hC_eq]
    have hkm : κ * (Fintype.card (Fin 1) : ℝ) * ε = 1 / 2 := by
      simp only [κ, Real.sigmoid_zero, Fintype.card_fin, Nat.cast_one, ε]; norm_num
    linarith
  refine ⟨hf_lip, fun _ ↦ differentiable_cnn1, fun _ ↦ norm_fderiv_cnn1_sub_le,
    fun _ ↦ norm_fderiv_cnn1_le, hcoer, by norm_num, ?_, ?_, hS_fin, h3999_mem, hsSup_ge,
    hcard_ge, h_rhs_lt⟩
  · rw [hLε]; norm_num
  · rw [hLε]; norm_num

end Chapter4Counterexamples

section Chapter5Counterexamples

private noncomputable def basisState0 : MultimodalState ℝ :=
  WithLp.toLp 2 ![1, 0, 0]

private noncomputable def basisState1 : MultimodalState ℝ :=
  WithLp.toLp 2 ![0, 1, 0]

private noncomputable def basisState2 : MultimodalState ℝ :=
  WithLp.toLp 2 ![0, 0, 1]

private noncomputable def synthIn1 :
    WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p.fst 0 + p.snd 0)
      map_add' := fun p q ↦ by ext i; simp; ring
      map_smul' := fun c p ↦ by ext i; simp; ring }

private noncomputable def synthCnn1 :
    WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ :=
  vanillaCnn 1 synthIn1 [] cnn1Out

private theorem synthCnn1_eq (p : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ)) :
    synthCnn1 p = smoothRelu 1 (p.fst 0 + p.snd 0) := by
  have he (u : EuclideanSpace ℝ (Fin 1)) : equivEuclid1 u = u 0 := by simp [equivEuclid1]
  have hsr (u : EuclideanSpace ℝ (Fin 1)) :
      equivEuclid1 (smoothReluVec 1 u) = smoothRelu 1 (equivEuclid1 u) := by
    rw [he, he, smoothReluVec_apply]
  dsimp only [synthCnn1, cnn1Out]
  rw [vanillaCnn_def, cnnHiddenLayers_nil]
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [hsr]
  rfl

private theorem synthMap_cnn1_eq (X : MultimodalState ℝ) :
    multimodalSynthMap (fun _ _ ↦ cnn1) synthCnn1 X =
      smoothRelu 1 (smoothRelu 1 (X 0) + smoothRelu 1 (X 1)) := by
  rw [multimodalSynthMap_def, synthCnn1_eq, cnn1_eq_smoothRelu, cnn1_eq_smoothRelu]
  rfl

private theorem inner_basisState0 (v : MultimodalState ℝ) : ⟪v, basisState0⟫_ℝ = v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [basisState0]

private theorem inner_basisState1 (v : MultimodalState ℝ) : ⟪v, basisState1⟫_ℝ = v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [basisState1]

private theorem inner_basisState2 (v : MultimodalState ℝ) : ⟪v, basisState2⟫_ℝ = v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [basisState2]

private theorem hasDerivAt_multimodal_slice
    {A₁ : ℝ →L[ℝ] ℝ} {A₂ : ℝ →L[ℝ] ℝ} {f₁ f₂ : ℝ}
    {h : Fin 3 → Fin 1 → ℝ → ℝ}
    {gSyn : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ}
    {γ ε : ℝ} (hε : 0 < ε)
    (hh_diff : ∀ i j, Differentiable ℝ (h i j)) (hg_diff : Differentiable ℝ gSyn)
    (Z v : MultimodalState ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε (Z + t • v))
      ⟪multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε Z, v⟫_ℝ 0 := by
  have hfderiv : HasFDerivAt (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
      (innerSL ℝ (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε Z)) (Z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_multimodalSmoothedObjective (A₁ := A₁) (A₂ := A₂) (f₁ := f₁)
        (f₂ := f₂) (γ := γ) hε (fun i j ↦ hh_diff i j (Z i))
        (hg_diff (multimodalFeatMap h Z))
  have hline : HasDerivAt (fun t : ℝ ↦ Z + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) Z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hcomp := hfderiv.comp_hasDerivAt 0 hline
  change HasDerivAt (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε ∘ fun t ↦ Z + t • v)
    ⟪multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε Z, v⟫_ℝ 0
  simpa only [innerSL_apply_apply] using hcomp

private theorem chp5_system_regularity_and_coercive
    (f₁ f₂ : ℝ) :
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let h : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ ↦ cnn1
    let gSyn : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ := synthCnn1
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      (∀ i j, Differentiable ℝ (h i j)) ∧
      Differentiable ℝ gSyn ∧
      VariationalAnalysis.IsCoercive
        (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X : EReal)) := by
  intro A₁ A₂ h gSyn
  have hA : A₁ ≠ 0 := fun h0 ↦ by have := DFunLike.congr_fun h0 1; simp [A₁] at this
  obtain ⟨_, _, _, _, hg_diff, _, _⟩ :=
    vanillaCnn_regularity (zero_lt_one' ℝ) synthIn1 [] cnn1Out
  have hcoer : VariationalAnalysis.IsCoercive
      (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro B
    set K : ℝ := 14 * (f₁ ^ 2 + f₂ ^ 2) + 54 + 28 * max B 0
    have hK_nonneg : 0 ≤ K := by positivity
    refine ⟨Real.sqrt K, fun X hX ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    set s := multimodalSynthMap h gSyn X
    have hs_formula : s = smoothRelu 1 (smoothRelu 1 (X 0) + smoothRelu 1 (X 1)) :=
      synthMap_cnn1_eq X
    have h_abs1 (u : ℝ) : |smoothRelu 1 u| ≤ |u| + 1 := by
      have hsub := abs_smoothRelu_sub_le (zero_lt_one' ℝ) u 0
      have h0 : smoothRelu 1 0 = 1 / 4 := by
        rw [smoothRelu_of_mem_Ioo (by norm_num) (by norm_num)]; norm_num
      rw [sub_zero, h0] at hsub
      have htri : |smoothRelu 1 u| ≤ |smoothRelu 1 u - 1 / 4| + |1 / 4| := by
        simpa [sub_add_cancel] using abs_add_le (smoothRelu 1 u - 1 / 4) (1 / 4 : ℝ)
      norm_num at htri; linarith
    have hs_abs : |s| ≤ |X 0| + |X 1| + 3 := by
      rw [hs_formula]
      have h1 := h_abs1 (smoothRelu 1 (X 0) + smoothRelu 1 (X 1))
      have h2 := abs_add_le (smoothRelu 1 (X 0)) (smoothRelu 1 (X 1))
      have h3 := h_abs1 (X 0)
      have h4 := h_abs1 (X 1)
      linarith
    have hs_sq : s ^ 2 ≤ 3 * (X 0 ^ 2 + X 1 ^ 2 + 9) := by
      have h2 : |s| ^ 2 ≤ (|X 0| + |X 1| + 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
      have h3 : (|X 0| + |X 1| + 3) ^ 2 ≤ 3 * (|X 0| ^ 2 + |X 1| ^ 2 + 9) := by
        nlinarith [sq_nonneg (|X 0| - |X 1|), sq_nonneg (|X 0| - 3), sq_nonneg (|X 1| - 3)]
      rw [sq_abs] at h2
      rw [sq_abs, sq_abs] at h3
      linarith
    have hX2_sq : X 2 ^ 2 ≤ 2 * (s - X 2) ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (2 * s - X 2)]
    have hX0_sq : X 0 ^ 2 ≤ 2 * (X 0 - f₁) ^ 2 + 2 * f₁ ^ 2 := by
      nlinarith [sq_nonneg (X 0 - 2 * f₁)]
    have hX1_sq : X 1 ^ 2 ≤ 2 * (X 1 - f₂) ^ 2 + 2 * f₂ ^ 2 := by
      nlinarith [sq_nonneg (X 1 - 2 * f₂)]
    have hnorm_sq : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hobj_ge : multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X ≥
        (1 / 2 : ℝ) * (X 0 - f₁) ^ 2 + (1 / 2 : ℝ) * (X 1 - f₂) ^ 2 +
          (1 / 2 : ℝ) * (s - X 2) ^ 2 := by
      rw [multimodalObjective_def, multimodalSmoothPart_def, multimodalRegPart_def]
      have hreg0 : 0 ≤ ∑ i : Fin 3, groupL21Reg (h i) (X i) :=
        Finset.sum_nonneg fun _ _ ↦ groupL21Reg_nonneg _ _
      simp only [A₁, A₂, ContinuousLinearMap.id_apply, s, Real.norm_eq_abs, sq_abs]
      linarith
    have hX_sq : K ≤ ‖X‖ ^ 2 :=
      ((Real.sq_sqrt hK_nonneg).symm.le).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hX 2)
    have hB_le : B ≤ max B 0 := le_max_left B 0
    dsimp only [K] at hX_sq
    linarith [sq_nonneg (s - X 2)]
  exact ⟨hA, hA, fun _ _ ↦ differentiable_cnn1, hg_diff, hcoer⟩

private theorem hasDerivAt_smoothedNorm_one (f : ℝ → ℝ) {fd t : ℝ} (hf : HasDerivAt f fd t) :
    HasDerivAt (fun x ↦ Real.sqrt ((f x) ^ 2 + 1 ^ 2) - 1)
      ((f t / Real.sqrt ((f t) ^ 2 + 1 ^ 2)) * fd) t := by
  have hpos : (f t) ^ 2 + 1 ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x ↦ (f x) ^ 2 + 1 ^ 2) (2 * f t * fd) t := by
    simpa [pow_one] using ((hf.pow 2).add_const (1 ^ 2 : ℝ))
  have hsqrt := (h1.sqrt hpos).sub_const (1 : ℝ)
  convert hsqrt using 1
  field_simp

/-- Concrete counterexample refuting Chapter 5 Lemma `r_lips_chp5` (`tex/chapter5.tex:114`):
on a coercive `vanillaCnn` Chapter 5 model, `∇Ψ^1` is not globally Lipschitz continuous. -/
theorem chapter5_r_lips_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f₁ : ℝ := 1
    let f₂ : ℝ := -1
    let W_in_h : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := e.symm.toContinuousLinearMap
    let W_out_h : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := e.toContinuousLinearMap
    let h : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ ↦ vanillaCnn 1 W_in_h [] W_out_h
    let W_in_g : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p.fst 0 + p.snd 0)
          map_add' := fun p q ↦ by ext i; simp; ring
          map_smul' := fun c p ↦ by ext i; simp; ring }
    let gSyn : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ :=
      vanillaCnn 1 W_in_g [] W_out_h
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      VariationalAnalysis.IsCoercive
        (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X : EReal)) ∧
      ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L
        (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn 1 1)
        (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1) := by
  intro e A₁ A₂ f₁ f₂ W_in_h W_out_h h W_in_g gSyn
  have hh_eq : h = fun _ _ ↦ cnn1 := rfl
  have hg_eq : gSyn = synthCnn1 := rfl
  obtain ⟨hA₁, hA₂, hh_diff_cnn, hg_diff_syn, hcoer_syn⟩ :=
    chp5_system_regularity_and_coercive f₁ f₂
  have hh_diff : ∀ i j, Differentiable ℝ (h i j) := by rw [hh_eq]; exact hh_diff_cnn
  have hg_diff : Differentiable ℝ gSyn := by rw [hg_eq]; exact hg_diff_syn
  have hcoer : VariationalAnalysis.IsCoercive
      (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X : EReal)) := by
    rw [hh_eq, hg_eq]; exact hcoer_syn
  refine ⟨hA₁, hA₂, hcoer, ?_⟩
  rintro ⟨L, hL⟩
  set R : ℝ := 4 * |L| + 8
  set X : MultimodalState ℝ := WithLp.toLp 2 ![-2, 0, R]
  set Y : MultimodalState ℝ := WithLp.toLp 2 ![2, 0, R]
  have hXY_norm : ‖Y - X‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [X, Y, Real.norm_eq_abs, sq_abs]
    norm_num
  have hconst0 : smoothRelu 1 0 = 1 / 4 := by
    rw [smoothRelu_of_mem_Ioo (by norm_num) (by norm_num)]; norm_num
  have hGX0 : multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 X 0 = -3 := by
    have hslice := hasDerivAt_multimodal_slice (A₁ := A₁) (A₂ := A₂) (f₁ := f₁) (f₂ := f₂)
      (h := h) (gSyn := gSyn) (γ := 1) zero_lt_one hh_diff hg_diff X basisState0
    rw [inner_basisState0] at hslice
    have hloc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn 1 1 (X + t • basisState0) =
          (1 / 2 : ℝ) * (-2 + t - 1) ^ 2 +
            ((1 / 2 : ℝ) * (0 + 1) ^ 2 +
              (1 / 2 : ℝ) * (smoothRelu 1 (1 / 4) - R) ^ 2 +
              (0 + (Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1 ^ 2) - 1) +
                (Real.sqrt ((smoothRelu 1 R) ^ 2 + 1 ^ 2) - 1))) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)] with t ht
      have ht1 : -2 + t ≤ -1 := by linarith [ht.2]
      have hx0_eval : (X + t • basisState0) 0 = -2 + t := by simp [X, basisState0]
      have hx1_eval : (X + t • basisState0) 1 = 0 := by simp [X, basisState0]
      have hx2_eval : (X + t • basisState0) 2 = R := by simp [X, basisState0]
      rw [multimodalSmoothedObjective_def, multimodalSmoothPart_def, multimodalSmoothedRegPart_def,
        Fin.sum_univ_three]
      simp only [A₁, A₂, ContinuousLinearMap.id_apply, f₁, f₂, sub_neg_eq_add, one_div,
        hx0_eval, hx1_eval, hx2_eval, Real.norm_eq_abs, sq_abs]
      rw [hh_eq, hg_eq, synthMap_cnn1_eq, hx0_eval, hx1_eval]
      simp only [smoothedGroupL21Reg_eq_sum_sqrt, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, cnn1_eq_smoothRelu]
      rw [smoothRelu_of_le_neg ht1, hconst0]
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num; ring
    have hd : HasDerivAt (fun t : ℝ ↦
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn 1 1 (X + t • basisState0)) (-3) 0 := by
      have hq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (-2 + t - 1) ^ 2) (-3) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -2 + t - 1) 1 0 := by
          simpa using ((hasDerivAt_const 0 (-2 : ℝ)).fun_add (hasDerivAt_id 0)).sub_const 1
        convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; norm_num
      exact (hq.add_const _).congr_of_eventuallyEq hloc
    exact hslice.unique hd
  have hGY0 : multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 Y 0 =
      13 / 4 + 2 / Real.sqrt 5 - R := by
    have hslice := hasDerivAt_multimodal_slice (A₁ := A₁) (A₂ := A₂) (f₁ := f₁) (f₂ := f₂)
      (h := h) (gSyn := gSyn) (γ := 1) zero_lt_one hh_diff hg_diff Y basisState0
    rw [inner_basisState0] at hslice
    have hloc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn 1 1 (Y + t • basisState0) =
          (1 / 2 : ℝ) * (2 + t - 1) ^ 2 + (1 / 2 : ℝ) * (0 + 1) ^ 2 +
            (1 / 2 : ℝ) * ((2 + t + 1 / 4) - R) ^ 2 +
            ((Real.sqrt ((2 + t) ^ 2 + 1 ^ 2) - 1) +
              (Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1 ^ 2) - 1) +
              (Real.sqrt ((smoothRelu 1 R) ^ 2 + 1 ^ 2) - 1)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht_lo : 1 ≤ 2 + t := by linarith [ht.1]
      have ht_sum : 1 ≤ (2 + t) + 1 / 4 := by linarith [ht.1]
      have hy0_eval : (Y + t • basisState0) 0 = 2 + t := by simp [Y, basisState0]
      have hy1_eval : (Y + t • basisState0) 1 = 0 := by simp [Y, basisState0]
      have hy2_eval : (Y + t • basisState0) 2 = R := by simp [Y, basisState0]
      rw [multimodalSmoothedObjective_def, multimodalSmoothPart_def, multimodalSmoothedRegPart_def,
        Fin.sum_univ_three]
      simp only [A₁, A₂, ContinuousLinearMap.id_apply, f₁, f₂, sub_neg_eq_add,
        hy0_eval, hy1_eval, hy2_eval, Real.norm_eq_abs, sq_abs]
      rw [hh_eq, hg_eq, synthMap_cnn1_eq, hy0_eval, hy1_eval]
      simp only [smoothedGroupL21Reg_eq_sum_sqrt, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, cnn1_eq_smoothRelu]
      rw [smoothRelu_of_ge zero_lt_one ht_lo, hconst0, smoothRelu_of_ge zero_lt_one ht_sum]
      simp only [Real.norm_eq_abs, sq_abs]
    have hd : HasDerivAt (fun t : ℝ ↦
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn 1 1 (Y + t • basisState0))
        (13 / 4 + 2 / Real.sqrt 5 - R) 0 := by
      have hq1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 + t - 1) ^ 2) 1 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 + t - 1) 1 0 := by
          simpa using ((hasDerivAt_const 0 (2 : ℝ)).fun_add (hasDerivAt_id 0)).sub_const 1
        convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; norm_num
      have hq2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((2 + t + 1 / 4) - R) ^ 2)
          (9 / 4 - R) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (2 + t + 1 / 4) - R) 1 0 := by
          simpa using (((hasDerivAt_const 0 (2 : ℝ)).fun_add (hasDerivAt_id 0)).add_const
            (1 / 4 : ℝ)).sub_const R
        convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
      have hsr : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((2 + t) ^ 2 + 1 ^ 2) - 1)
          (2 / Real.sqrt 5) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 0 := by
          simpa using (hasDerivAt_const 0 (2 : ℝ)).fun_add (hasDerivAt_id 0)
        convert hasDerivAt_smoothedNorm_one (fun t : ℝ ↦ 2 + t) h1 using 1
        norm_num [div_eq_mul_inv]
      have hsum :=
        (((hq1.add_const ((1 / 2 : ℝ) * (0 + 1) ^ 2)).fun_add hq2).fun_add
          ((hsr.add_const (Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1 ^ 2) - 1)).add_const
            (Real.sqrt ((smoothRelu 1 R) ^ 2 + 1 ^ 2) - 1))).congr_of_eventuallyEq hloc
      convert hsum using 1; ring
    exact hslice.unique hd
  have hlip := hL.lipschitz Y X
  have hcoord : |multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 Y 0 -
      multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 X 0| ≤
      ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 Y -
        multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 X‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 Y -
        multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn 1 1 X) 0
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv5_lt : 2 / Real.sqrt 5 < 1 := (div_lt_one hsqrt5_pos).mpr hsqrt5_gt
  have hdiv5_pos : 0 < 2 / Real.sqrt 5 := div_pos (by norm_num) hsqrt5_pos
  have hL_le : L ≤ |L| := le_abs_self L
  rw [hXY_norm] at hlip
  rw [hGY0, hGX0] at hcoord
  have habs_val : R - (25 / 4 + 2 / Real.sqrt 5) ≤ |13 / 4 + 2 / Real.sqrt 5 - R - -3| := by
    have : 13 / 4 + 2 / Real.sqrt 5 - R - -3 = -(R - (25 / 4 + 2 / Real.sqrt 5)) := by ring
    rw [this, abs_neg]
    exact le_abs_self _
  dsimp only [R] at habs_val
  linarith

/-- Concrete counterexample refuting both `Ψ(X) ≤ Ψ^ε(X) + m ε` (`tex/chapter5.tex:161`) and
Chapter 5 Lemma `lem:phi_decay_chp5` (`tex/chapter5.tex:141`) on a coercive `vanillaCnn` model
for all valid Algorithm 2 hyperparameters (`αInit`, `0 < ρ < 1`, `a > 0`, `σ > 0`). -/
theorem chapter5_envelope_and_phi_decay_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let c₁ : ℝ := 5 + 5 / Real.sqrt 101
    let f₁ : ℝ := c₁ + 10 / Real.sqrt 101 + c₁ / Real.sqrt (c₁ ^ 2 + 1)
    let f₂ : ℝ := f₁
    let W_in_h : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := e.symm.toContinuousLinearMap
    let W_out_h : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := e.toContinuousLinearMap
    let h : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ ↦ vanillaCnn 1 W_in_h [] W_out_h
    let W_in_g : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p.fst 0 + p.snd 0)
          map_add' := fun p q ↦ by ext i; simp; ring
          map_smul' := fun c p ↦ by ext i; simp; ring }
    let gSyn : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ :=
      vanillaCnn 1 W_in_g [] W_out_h
    let γ : ℝ := 1
    let X₀ : MultimodalState ℝ := WithLp.toLp 2 ![c₁, c₁, 10]
    let ε₀ : ℝ := 1
    let η : ℝ := 1 / 2
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      VariationalAnalysis.IsCoercive
        (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X : EReal)) ∧
      (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε₀ X₀ + (1 : ℝ) * ε₀ <
        multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X₀) ∧
      ∀ {αInit : ℕ → ℝ} {ρ a σ : ℝ},
        0 < ρ → ρ < 1 → 0 < a → 0 < σ → (∀ t, 0 < αInit t) →
          multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
              (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0)
              (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0) +
              (1 : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0 <
            multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
              (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 1)
              (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 1) +
              (1 : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 1 := by
  intro e A₁ A₂ c₁ f₁ f₂ W_in_h W_out_h h W_in_g gSyn γ X₀ ε₀ η
  have hh_eq : h = fun _ _ ↦ cnn1 := rfl
  have hg_eq : gSyn = synthCnn1 := rfl
  obtain ⟨hA₁, hA₂, hh_diff_cnn, hg_diff_syn, hcoer_syn⟩ :=
    chp5_system_regularity_and_coercive f₁ f₂
  have hh_diff : ∀ i j, Differentiable ℝ (h i j) := by rw [hh_eq]; exact hh_diff_cnn
  have hg_diff : Differentiable ℝ gSyn := by rw [hg_eq]; exact hg_diff_syn
  have hcoer : VariationalAnalysis.IsCoercive
      (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X : EReal)) := by
    change VariationalAnalysis.IsCoercive
      (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn 1 X : EReal))
    rw [hh_eq, hg_eq]; exact hcoer_syn
  have hc₁_gt : 5 < c₁ := by
    have : 0 < 5 / Real.sqrt 101 := div_pos (by norm_num) (by linarith [sqrt101_gt_ten])
    dsimp only [c₁]; linarith
  have hX0_eval0 : X₀ 0 = c₁ := rfl
  have hX0_eval1 : X₀ 1 = c₁ := rfl
  have hX0_eval2 : X₀ 2 = 10 := rfl
  have hX0_grad : multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ 1 X₀ = 0 := by
    ext i
    have hloc (v : MultimodalState ℝ) :
        ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ 1 (X₀ + t • v) =
            (1 / 2 : ℝ) * (c₁ + t * v 0 - f₁) ^ 2 +
              (1 / 2 : ℝ) * (c₁ + t * v 1 - f₂) ^ 2 +
              (1 / 2 : ℝ) * ((c₁ + t * v 0 + (c₁ + t * v 1)) - (10 + t * v 2)) ^ 2 +
              ((Real.sqrt ((c₁ + t * v 0) ^ 2 + 1 ^ 2) - 1) +
                (Real.sqrt ((c₁ + t * v 1) ^ 2 + 1 ^ 2) - 1) +
                (Real.sqrt ((10 + t * v 2) ^ 2 + 1 ^ 2) - 1)) := by
      have hcont : Continuous (fun t : ℝ ↦ X₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h_open : IsOpen {Z : MultimodalState ℝ | 1 < Z 0 ∧ 1 < Z 1 ∧ 1 < Z 2} := by
        have hc (k : Fin 3) : Continuous (fun Z : MultimodalState ℝ ↦ Z k) :=
          PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k
        rw [Set.ofPred_and, Set.ofPred_and]
        exact (isOpen_lt continuous_const (hc 0)).inter
          ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt continuous_const (hc 2)))
      have h0_mem : X₀ + (0 : ℝ) • v ∈ {Z : MultimodalState ℝ | 1 < Z 0 ∧ 1 < Z 1 ∧ 1 < Z 2} := by
        simp only [zero_smul, add_zero, Set.mem_ofPred_eq, hX0_eval0, hX0_eval1, hX0_eval2]
        exact ⟨by linarith, by linarith, by norm_num⟩
      filter_upwards [(h_open.preimage hcont).mem_nhds h0_mem] with t ht
      obtain ⟨ht0, ht1, ht2⟩ := ht
      have hz0 : (X₀ + t • v) 0 = c₁ + t * v 0 := by simp [X₀]
      have hz1 : (X₀ + t • v) 1 = c₁ + t * v 1 := by simp [X₀]
      have hz2 : (X₀ + t • v) 2 = 10 + t * v 2 := by simp [X₀]
      rw [hz0] at ht0; rw [hz1] at ht1; rw [hz2] at ht2
      have ht_sum : 1 ≤ (c₁ + t * v 0) + (c₁ + t * v 1) := by linarith
      rw [multimodalSmoothedObjective_def, multimodalSmoothPart_def, multimodalSmoothedRegPart_def,
        Fin.sum_univ_three]
      simp only [A₁, A₂, ContinuousLinearMap.id_apply, γ, one_div, hz0, hz1, hz2,
        Real.norm_eq_abs, sq_abs]
      rw [hh_eq, hg_eq, synthMap_cnn1_eq, hz0, hz1]
      simp only [smoothedGroupL21Reg_eq_sum_sqrt, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, cnn1_eq_smoothRelu]
      rw [smoothRelu_of_ge zero_lt_one ht0.le, smoothRelu_of_ge zero_lt_one ht1.le,
        smoothRelu_of_ge zero_lt_one ht2.le, smoothRelu_of_ge zero_lt_one ht_sum]
      simp only [Real.norm_eq_abs, sq_abs]
    have hcoord_zero (v : MultimodalState ℝ)
        (hv_res : (c₁ - f₁) * v 0 + (c₁ - f₂) * v 1 +
          (c₁ + c₁ - 10) * (v 0 + v 1 - v 2) +
          ((c₁ / Real.sqrt (c₁ ^ 2 + 1)) * v 0 + (c₁ / Real.sqrt (c₁ ^ 2 + 1)) * v 1 +
            (10 / Real.sqrt 101) * v 2) = 0) :
        ⟪multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ 1 X₀, v⟫_ℝ = 0 := by
      have hslice := hasDerivAt_multimodal_slice (A₁ := A₁) (A₂ := A₂) (f₁ := f₁) (f₂ := f₂)
        (h := h) (gSyn := gSyn) (γ := γ) zero_lt_one hh_diff hg_diff X₀ v
      have hlin (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)
      have hq0 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (c₁ + t * v 0 - f₁) ^ 2)
          ((c₁ - f₁) * v 0) 0 := by
        convert (((hlin c₁ (v 0)).sub_const f₁).pow 2).const_mul (1 / 2 : ℝ) using 1
        norm_num; ring
      have hq1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (c₁ + t * v 1 - f₂) ^ 2)
          ((c₁ - f₂) * v 1) 0 := by
        convert (((hlin c₁ (v 1)).sub_const f₂).pow 2).const_mul (1 / 2 : ℝ) using 1
        norm_num; ring
      have hq2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) *
            ((c₁ + t * v 0 + (c₁ + t * v 1)) - (10 + t * v 2)) ^ 2)
          ((c₁ + c₁ - 10) * (v 0 + v 1 - v 2)) 0 := by
        have hlin2 := ((hlin c₁ (v 0)).fun_add (hlin c₁ (v 1))).fun_sub (hlin 10 (v 2))
        convert (hlin2.pow 2).const_mul (1 / 2 : ℝ) using 1
        norm_num; ring
      have hr0 := hasDerivAt_smoothedNorm_one (fun t : ℝ ↦ c₁ + t * v 0) (hlin c₁ (v 0))
      have hr1 := hasDerivAt_smoothedNorm_one (fun t : ℝ ↦ c₁ + t * v 1) (hlin c₁ (v 1))
      have hr2 := hasDerivAt_smoothedNorm_one (fun t : ℝ ↦ 10 + t * v 2) (hlin 10 (v 2))
      have htot := (((hq0.fun_add hq1).fun_add hq2).fun_add
        ((hr0.fun_add hr1).fun_add hr2)).congr_of_eventuallyEq (hloc v)
      simp only [zero_mul, add_zero] at htot
      have hzero_deriv : ((c₁ - f₁) * v 0 + (c₁ - f₂) * v 1 +
          (c₁ + c₁ - 10) * (v 0 + v 1 - v 2) +
          ((c₁ / Real.sqrt (c₁ ^ 2 + 1 ^ 2)) * v 0 +
            (c₁ / Real.sqrt (c₁ ^ 2 + 1 ^ 2)) * v 1 +
            (10 / Real.sqrt (10 ^ 2 + 1 ^ 2)) * v 2)) = 0 := by
        have hs0 : (10 : ℝ) ^ 2 + 1 ^ 2 = 101 := by norm_num
        have hs1 : c₁ ^ 2 + 1 ^ 2 = c₁ ^ 2 + 1 := by norm_num
        rw [hs0, hs1]; exact hv_res
      rw [hzero_deriv] at htot
      exact hslice.unique htot
    fin_cases i <;> dsimp
    · rw [← inner_basisState0]
      apply hcoord_zero basisState0
      simp only [basisState0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, f₁, f₂, c₁]
      ring
    · rw [← inner_basisState1]
      apply hcoord_zero basisState1
      simp only [basisState1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, f₁, f₂, c₁]
      ring
    · rw [← inner_basisState2]
      apply hcoord_zero basisState2
      simp only [basisState2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, f₁, f₂, c₁]
      ring
  have hsqrt_gap_one (u : ℝ) (hu : 5 ≤ u) : Real.sqrt (u ^ 2 + 1) - u < 1 / 10 := by
    rw [sub_lt_iff_lt_add']
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u + 1 / 10)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hsqrt_gap_half (u : ℝ) (hu : 5 ≤ u) :
      Real.sqrt (u ^ 2 + 1) - Real.sqrt (u ^ 2 + 1 / 4) < 1 / 10 := by
    have hlo : u ≤ Real.sqrt (u ^ 2 + 1 / 4) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (by linarith : 0 ≤ u)).symm
        _ ≤ Real.sqrt (u ^ 2 + 1 / 4) := Real.sqrt_le_sqrt (by linarith)
    rw [sub_lt_iff_lt_add']
    rw [← Real.sqrt_sq (by linarith [Real.sqrt_nonneg (u ^ 2 + 1 / 4)] :
      0 ≤ Real.sqrt (u ^ 2 + 1 / 4) + 1 / 10)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq : Real.sqrt (u ^ 2 + 1 / 4) ^ 2 = u ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
    nlinarith
  have hreg_eval (ε : ℝ) : multimodalSmoothedRegPart h ε X₀ =
      (Real.sqrt (c₁ ^ 2 + ε ^ 2) - ε) + (Real.sqrt (c₁ ^ 2 + ε ^ 2) - ε) +
        (Real.sqrt (10 ^ 2 + ε ^ 2) - ε) := by
    rw [multimodalSmoothedRegPart_def, Fin.sum_univ_three, hh_eq]
    simp only [smoothedGroupL21Reg_eq_sum_sqrt, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, cnn1_eq_smoothRelu, hX0_eval0, hX0_eval1, hX0_eval2]
    rw [smoothRelu_of_ge zero_lt_one (by linarith), smoothRelu_of_ge zero_lt_one (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hreg_nonsmooth : multimodalRegPart h X₀ = c₁ + c₁ + 10 := by
    rw [multimodalRegPart_def, Fin.sum_univ_three, hh_eq]
    simp only [groupL21Reg_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      cnn1_eq_smoothRelu, hX0_eval0, hX0_eval1, hX0_eval2]
    rw [smoothRelu_of_ge zero_lt_one (by linarith), smoothRelu_of_ge zero_lt_one (by norm_num)]
    simp only [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < c₁),
      abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  have henv : multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε₀ X₀ + (1 : ℝ) * ε₀ <
      multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X₀ := by
    rw [multimodalSmoothedObjective_def, multimodalObjective_def, hreg_eval ε₀, hreg_nonsmooth]
    have h1 : Real.sqrt (c₁ ^ 2 + 1) - c₁ < 1 / 10 := hsqrt_gap_one c₁ hc₁_gt.le
    have h2 : Real.sqrt ((10 : ℝ) ^ 2 + 1) - 10 < 1 / 10 := hsqrt_gap_one 10 (by norm_num)
    have h10_sq : (10 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = (10 : ℝ) ^ 2 + 1 := by norm_num
    have hc_sq : c₁ ^ 2 + (1 : ℝ) ^ 2 = c₁ ^ 2 + 1 := by norm_num
    dsimp only [ε₀]
    rw [h10_sq, hc_sq, one_mul, add_assoc]
    have hreg_lt : ((Real.sqrt (c₁ ^ 2 + 1) - 1) + (Real.sqrt (c₁ ^ 2 + 1) - 1) +
        (Real.sqrt ((10 : ℝ) ^ 2 + 1) - 1)) + 1 < c₁ + c₁ + 10 := by
      have h1' : Real.sqrt (c₁ ^ 2 + 1) < c₁ + 1 / 10 := sub_lt_iff_lt_add'.mp h1
      have h2' : Real.sqrt ((10 : ℝ) ^ 2 + 1) < 10 + 1 / 10 := sub_lt_iff_lt_add'.mp h2
      have h3 : ((Real.sqrt (c₁ ^ 2 + 1) - 1) + (Real.sqrt (c₁ ^ 2 + 1) - 1) +
          (Real.sqrt ((10 : ℝ) ^ 2 + 1) - 1)) + 1 <
          ((c₁ + 1 / 10 - 1) + (c₁ + 1 / 10 - 1) + (10 + 1 / 10 - 1)) + 1 := by gcongr
      have h4 : ((c₁ + 1 / 10 - 1) + (c₁ + 1 / 10 - 1) + (10 + 1 / 10 - 1)) + 1 =
          (c₁ + c₁ + 10) - 17 / 10 := by ring
      rw [h4] at h3
      exact h3.trans (sub_lt_self _ (by norm_num))
    gcongr
  refine ⟨hA₁, hA₂, hcoer, henv, ?_⟩
  intro αInit ρ a σ hρ0 hρ1 ha hσ hα
  have hX1 : multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 1 = X₀ := by
    rw [multimodalState_succ, ← multimodalEps_def, ← multimodalState_def, multimodalEps_zero,
      multimodalState_zero, multimodalStep_def]
    dsimp only [ε₀]
    rw [hX0_grad, smul_zero, sub_zero]
  have hred0 : multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0 := by
    rw [multimodalReducesAt_def, multimodalEps_zero, hX1]
    dsimp only [ε₀]
    rw [hX0_grad, norm_zero]
    dsimp only [η]; positivity
  have heps1 : multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 1 = 1 / 2 := by
    rw [multimodalEps_succ_of_reduces hred0, multimodalEps_zero]
    dsimp only [η, ε₀]; ring
  rw [multimodalEps_zero, multimodalState_zero, heps1, hX1, multimodalSmoothedObjective_def,
    multimodalSmoothedObjective_def, hreg_eval ε₀, hreg_eval (1 / 2)]
  have h10_1 : (10 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = (10 : ℝ) ^ 2 + 1 := by norm_num
  have hc_1 : c₁ ^ 2 + (1 : ℝ) ^ 2 = c₁ ^ 2 + 1 := by norm_num
  have h10_h : (10 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (10 : ℝ) ^ 2 + 1 / 4 := by norm_num
  have hc_h : c₁ ^ 2 + (1 / 2 : ℝ) ^ 2 = c₁ ^ 2 + 1 / 4 := by norm_num
  have h1 : Real.sqrt (c₁ ^ 2 + 1) - Real.sqrt (c₁ ^ 2 + 1 / 4) < 1 / 10 :=
    hsqrt_gap_half c₁ hc₁_gt.le
  have h2 : Real.sqrt ((10 : ℝ) ^ 2 + 1) - Real.sqrt ((10 : ℝ) ^ 2 + 1 / 4) < 1 / 10 :=
    hsqrt_gap_half 10 (by norm_num)
  dsimp only [ε₀]
  rw [h10_1, hc_1, h10_h, hc_h]
  linarith [h1, h2]

end Chapter5Counterexamples

end Papers.arxiv_2303_01515
