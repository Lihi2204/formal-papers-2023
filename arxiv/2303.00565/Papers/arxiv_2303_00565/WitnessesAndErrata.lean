module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.Convergence
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witness and Errata Counterexamples for AdaSAM

Provides genuine `EuclideanSpace ℝ (Fin d)` witnesses and errata counterexamples for
`arXiv:2303.00565v1`:

1. **Counterexamples to literal errata** (all built on genuine smooth bounded-gradient functions
   on `EuclideanSpace ℝ (Fin d)` satisfying every standing assumption of the paper):
   - `erratum_lemma10_missing_L_factor`: Lemma 10 (`6-appendix.tex`, ,
     lines 354–389) prints `L ρ_t² / ε` instead of `L² ρ_t² / ε` (whereas Theorem 1's printed
     bound at `3-method.tex` line 119 still holds verbatim via `45 G L² ρ² / ε`); we construct
     a `10×` strict violation of Lemma 10 with `L = 200`, `G = 2`, `ε = 1`, `γ = 1 / 3200`,
     `ρ = 99 / 10000`, `β₁ = 0`, `β₂ = 1`, `σ = 0`, `b = 1`, `β = 3` at `t = 0`.
   - `erratum_auxSeq_x_neg_one_zero`: `6-appendix.tex` (line 56) sets `x_{-1} = 0` alongside
     `m_{-1} = 0`, which violates `z₀ = x₀`, `x₀ - x_{-1} = -γ m_{-1} ⊙ η_{-1}`, the `t = 0`
     increment identity (`6-appendix.tex`, lines 62–64), and `f(z₀) - f(z_T) ≤ f(x₀) - f*`
     (`6-appendix.tex`, lines 181–183) whenever `x₀ ≠ 0` and `β₁ ∈ (0, 1)`.
   - `erratum_one_step_x_in_place_of_z`: `6-appendix.tex` (lines 167, 175) and `3-method.tex`
     (lines 332, 350) write `𝔼 f(x_{t+1}) - 𝔼 f(x_t)` instead of `𝔼 f(z_{t+1}) - 𝔼 f(z_t)`; we
     show this literal inequality fails at `t = 0` for `f(x) = sin(x₀)` with `β₁ = 3 / 4`.
2. **Exponent sharpness & boundary-case step schedule checks**:
   - `adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one`: confirms that under Algorithm 1 with
     `β₂ = 1`, `η_t` stays constant (`ε⁻¹`), rather than diminishing (`3-method.tex`, Remark 1).
   - `not_norm_hadamard_sq_le_norm_mul_norm`: verifies sharpness of the squared exponents in
     `norm_hadamard_sq_le_norm_sq_mul_norm_sq` (`‖x‖² * ‖y‖_∞² ≤ ‖x‖ * ‖y‖` fails at
     `x = y = (2, 0)`).
3. **Intended-domain joint non-vacuity witness** (`adaSAM_intended_domain_witness`):
   - Non-convex `L`-smooth stochastic objective on `EuclideanSpace ℝ (Fin 2)` (`d = 2`, `b = 2`,
     `T = 2`), `F true x = (3 / 2) sin(x₀) + cos(x₁)`, `F false x = (1 / 2) sin(x₀) + cos(x₁)`,
     `f x = sin(x₀) + cos(x₁)` with `L = 2`, `G = 2`, `σ = 1 / 2 > 0`, `f* = -2`, non-zero
     initial gradient `grad x₀ = (1, 0) ≠ 0`, `¬ ConvexOn ℝ Set.univ f`, strictly positive
     hyperparameters `γ = 1 / 64`, `ρ = 1 / 4`, `β₁ = 1 / 2`, `β₂ = 1 / 2`, `ε = 1 / 2`,
     and derives the `adaSAM_convergence_rate` inequality directly on this witness.

## Main declarations

- `Papers.arxiv_2303_00565.paperLiteralAuxSeq`
- `Papers.arxiv_2303_00565.erratum_lemma10_missing_L_factor`
- `Papers.arxiv_2303_00565.erratum_auxSeq_x_neg_one_zero`
- `Papers.arxiv_2303_00565.erratum_one_step_x_in_place_of_z`
- `Papers.arxiv_2303_00565.adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one`
- `Papers.arxiv_2303_00565.not_norm_hadamard_sq_le_norm_mul_norm`
- `Papers.arxiv_2303_00565.adaSAM_intended_domain_witness`
-/

public section

namespace Papers.arxiv_2303_00565

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

/-! ### Helper Calculus & 1D Deterministic Setup for Errata Counterexamples -/

section ErrataHelpers

private lemma norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_sum_sq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

private lemma innerSL_fin_one_eq (a : ℝ) :
    a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 =
      innerSL ℝ (WithLp.toLp 2 ![a]) := by
  ext v
  simp [innerSL_apply_apply, inner_eq_sum_mul]

private lemma samPerturb_fin_one_of_pos {ρ : ℝ} {s : EuclideanSpace ℝ (Fin 1)} (hs : 0 < s 0) :
    samPerturb ρ s = WithLp.toLp 2 ![ρ] := by
  ext j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [samPerturb_def, norm_fin_one_eq_abs, abs_of_pos hs, hs.ne']

private lemma unit_indep (B : ℕ → Unit → Fin 1 → Unit)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (t : ℕ) :
    Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) (Measure.dirac ()) := by
  rw [Indep_iff]
  intro s₁ s₂ hs₁ hs₂
  by_cases h1 : () ∈ s₁ <;> by_cases h2 : () ∈ s₂
  · have e1 : s₁ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by rwa [Subsingleton.elim x ()]
    have e2 : s₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by rwa [Subsingleton.elim x ()]
    simp [e1, e2]
  · have e2 : s₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ↦ by
      rw [Subsingleton.elim x ()]; exact h2
    simp [e2]
  · have e1 : s₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ↦ by
      rw [Subsingleton.elim x ()]; exact h1
    simp [e1]
  · have e1 : s₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ↦ by
      rw [Subsingleton.elim x ()]; exact h1
    simp [e1]

private lemma unit_iIndepFun (B : ℕ → Unit → Fin 1 → Unit) (t : ℕ) :
    iIndepFun (fun ℓ ω ↦ B t ω ℓ) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ ℓ ∈ S, () ∈ (fun ω ↦ B t ω ℓ) ⁻¹' sets ℓ
  · have hinter : (⋂ ℓ ∈ S, (fun ω ↦ B t ω ℓ) ⁻¹' sets ℓ) = Set.univ := by
      ext ω
      rw [Subsingleton.elim ω ()]
      simpa using hmem
    have hprod : ∏ ℓ ∈ S, (Measure.dirac ()) ((fun ω ↦ B t ω ℓ) ⁻¹' sets ℓ) = 1 := by
      refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
      have hs : (fun ω ↦ B t ω ℓ) ⁻¹' sets ℓ = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω ↦ by rw [Subsingleton.elim ω ()]; exact hmem ℓ hℓ
      rw [hs, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at hmem
    obtain ⟨ℓ₀, hℓ₀S, hnot⟩ := hmem
    have hinter : (⋂ ℓ ∈ S, (fun ω ↦ B t ω ℓ) ⁻¹' sets ℓ) = ∅ := by
      ext ω
      rw [Subsingleton.elim ω ()]
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hall
      exact hnot (hall ℓ₀ hℓ₀S)
    have hzero : (Measure.dirac ()) ((fun ω ↦ B t ω ℓ₀) ⁻¹' sets ℓ₀) = 0 := by
      have hs : (fun ω ↦ B t ω ℓ₀) ⁻¹' sets ℓ₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω ↦ by rw [Subsingleton.elim ω ()]; exact hnot
      rw [hs, measure_empty]
    rw [hinter, measure_empty, Finset.prod_eq_zero hℓ₀S hzero]

private lemma unit_map_dirac (B : ℕ → Unit → Fin 1 → Unit) (t : ℕ) (ℓ : Fin 1) :
    Measure.map (fun ω ↦ B t ω ℓ) (Measure.dirac ()) = Measure.dirac () := by
  have hfn : (fun ω ↦ B t ω ℓ) = fun _ : Unit ↦ () := rfl
  rw [hfn, Measure.map_const, measure_univ, one_smul]

/-- 1D smooth bounded-gradient objective `f(x) = (1 / 50) (1 - cos(100 x₀))` with `L = 200` and
`G = 2`, used to construct 1D counterexamples. -/
private noncomputable def ceTrigObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 50 : ℝ) * (1 - Real.cos (100 * x 0))

private noncomputable def ceTrigGrad (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![2 * Real.sin (100 * x 0)]

private lemma ceTrig_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 200 ceTrigObj ceTrigGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hmul : HasDerivAt (fun u : ℝ ↦ 100 * u) 100 (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul (100 : ℝ)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (100 * u))
        (-Real.sin (100 * x 0) * 100) (x 0) :=
      (Real.hasDerivAt_cos (100 * x 0)).comp (x 0) hmul
    have h1d : HasDerivAt (fun u : ℝ ↦ (1 / 50 : ℝ) * (1 - Real.cos (100 * u)))
        (2 * Real.sin (100 * x 0)) (x 0) := by
      have hd := ((hasDerivAt_const (x 0) (1 : ℝ)).sub hcos).const_mul (1 / 50 : ℝ)
      convert hd using 1
      ring
    have hf : HasFDerivAt ((fun u : ℝ ↦ (1 / 50 : ℝ) * (1 - Real.cos (100 * u))) ∘ π)
        ((2 * Real.sin (100 * x 0)) • π) x :=
      h1d.comp_hasFDerivAt x π.hasFDerivAt
    rwa [innerSL_fin_one_eq] at hf
  · have hdiff : ceTrigGrad x - ceTrigGrad y =
        WithLp.toLp 2 ![2 * Real.sin (100 * x 0) - 2 * Real.sin (100 * y 0)] := by
      ext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [ceTrigGrad]
    rw [hdiff, norm_fin_one_eq_abs, norm_fin_one_eq_abs]
    simp only [Matrix.cons_val_zero, PiLp.sub_apply]
    change |2 * Real.sin (100 * x 0) - 2 * Real.sin (100 * y 0)| ≤ 200 * |x 0 - y 0|
    calc |2 * Real.sin (100 * x 0) - 2 * Real.sin (100 * y 0)|
        = 2 * |Real.sin (100 * x 0) - Real.sin (100 * y 0)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * |100 * x 0 - 100 * y 0| :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) zero_le_two
      _ = 200 * |x 0 - y 0| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
            ring

private lemma ceTrig_abs_grad_le (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    |ceTrigGrad x j| ≤ 2 := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change |2 * Real.sin (100 * x 0)| ≤ 2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |Real.sin (100 * x 0)| ≤ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two
    _ = 2 := by ring

private lemma ceTrig_nonneg (x : EuclideanSpace ℝ (Fin 1)) : (0 : ℝ) ≤ ceTrigObj x := by
  have hcos : Real.cos (100 * x 0) ≤ 1 := Real.cos_le_one _
  dsimp only [ceTrigObj]
  linarith

end ErrataHelpers

/-! ### Exponent Sharpness and Constant-Step Boundary Schedule (`β₂ = 1`) -/

section ExponentSharpnessAndStepSchedule

/-- Sharpness of the squared exponents in `norm_hadamard_sq_le_norm_sq_mul_norm_sq`: the unsquared
bound `‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 ≤ ‖x‖ * ‖y‖` fails on `EuclideanSpace ℝ (Fin 2)` at
`x = y = (2, 0)`. -/
theorem not_norm_hadamard_sq_le_norm_mul_norm :
    ∃ x y : EuclideanSpace ℝ (Fin 2), ¬ (‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 ≤ ‖x‖ * ‖y‖) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  refine ⟨v, v, ?_⟩
  have hv_norm : ‖v‖ = 2 := by
    have hsq : ‖v‖ ^ 2 = 4 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [v]
      norm_num
    nlinarith [norm_nonneg v]
  have hv_pi : ‖v.ofLp‖ = 2 := by
    have hle : ‖v.ofLp‖ ≤ 2 := (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun j ↦ by
      fin_cases j <;> simp [v]
    have hge : 2 ≤ ‖v.ofLp‖ := by
      simpa [v] using norm_le_pi_norm v.ofLp 0
    linarith
  rw [hv_norm, hv_pi]
  norm_num

/-- Under `adaSAMTraj`, setting `cfg.beta2 = 1` keeps the second moment identically zero, the
monotone running maximum equal to `cfg.eps ^ 2`, and the effective step size constant at
`cfg.eps⁻¹` for all `t ≥ 0`. -/
theorem adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one {d b : ℕ} {Ξ Ω : Type*}
    {cfg : AdaSAMParams} (hcfg : cfg.IsAdmissible) (hβ₂ : cfg.beta2 = 1)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) :
    (adaSAMTraj cfg gradF B x₀ t ω).effStep j = cfg.eps⁻¹ := by
  have hv0 : ∀ s, (adaSAMTraj cfg gradF B x₀ s ω).secondMoment j = 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => simp [adaSAMTraj_succ, adaSAMStep_secondMoment, hβ₂, ih]
  have hvHat : ∀ s, (adaSAMTraj cfg gradF B x₀ s ω).maxSecondMoment j = cfg.eps ^ 2 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h0 := hv0 (s + 1)
      rw [adaSAMTraj_succ] at h0 ⊢
      rw [adaSAMStep_maxSecondMoment, ih, h0]
      exact max_eq_left (sq_nonneg cfg.eps)
  cases t with
  | zero => simp [Real.sqrt_sq hcfg.eps_pos.le]
  | succ t =>
    have hv := hvHat (t + 1)
    rw [adaSAMTraj_succ] at hv ⊢
    rw [adaSAMStep_effStep, hv, Real.sqrt_sq hcfg.eps_pos.le]

end ExponentSharpnessAndStepSchedule

/-! ### Compiled Errata Counterexamples -/

section ErrataCounterexamples

/-- Auxiliary momentum-extrapolated sequence using the boundary convention `x_{-1} = 0` at `t = 0`
instead of `x_{-1} = x₀`. -/
@[expose] noncomputable def paperLiteralAuxSeq {Ξ Ω : Type*} {d b : ℕ} (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀ + (cfg.beta1 / (1 - cfg.beta1)) • (x₀ - 0)
  | t + 1, ω =>
    let xNext := (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params
    let xPrev := (adaSAMTraj cfg gradF B x₀ t ω).params
    xNext + (cfg.beta1 / (1 - cfg.beta1)) • (xNext - xPrev)

/-- Counterexample showing that setting `x_{-1} = 0` alongside `m_{-1} = 0` on a `200`-smooth
bounded-gradient problem in `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions yields
`z₀ ≠ x₀`, breaks `x₀ - x_{-1} = -γ m_{-1} ⊙ η_{-1}`, breaks the `t = 0` increment identity, and
strictly violates `f(z₀) - 𝔼[f(z_T)] ≤ f(x₀) - f*`. -/
theorem erratum_auxSeq_x_neg_one_zero :
    ∃ (cfg : AdaSAMParams) (L G σ fStar : ℝ)
      (F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (B : ℕ → Unit → Fin 1 → Unit)
      (x₀ xNegOne : EuclideanSpace ℝ (Fin 1))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      let D : Measure Unit := Measure.dirac ()
      let P : Measure Unit := Measure.dirac ()
      cfg.IsAdmissible ∧ (0 : ℝ) < cfg.beta1 ∧ cfg.beta1 < 1 ∧
      cfg.eps ≤ G ∧ 16 * L * cfg.lr ≤ cfg.eps ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ)) ∧ TauCeti.HasLipschitzGrad L f grad ∧
      (∀ x, Measurable (fun ξ ↦ gradF ξ x)) ∧ (∀ x, (∫ ξ, gradF ξ x ∂D) = grad x) ∧
      (∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2) ∧ (∀ ξ x j, |gradF ξ x j| ≤ G) ∧
      (∀ x, fStar ≤ f x) ∧
      (∀ s < 1, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) ∧
      (∀ t < 1, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P) ∧
      (∀ t < 1, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P) ∧
      (∀ t < 1, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) ∧
      xNegOne = 0 ∧
      let zLit := paperLiteralAuxSeq cfg gradF B x₀
      zLit 0 () ≠ x₀ ∧
      x₀ - xNegOne ≠
        -cfg.lr • hadamard (adaSAMTraj cfg gradF B x₀ 0 ()).firstMoment
          (adaSAMTraj cfg gradF B x₀ 0 ()).effStep ∧
      zLit 1 () - zLit 0 () ≠
        (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
            hadamard (adaSAMTraj cfg gradF B x₀ 0 ()).firstMoment
              ((adaSAMTraj cfg gradF B x₀ 0 ()).effStep -
                (adaSAMTraj cfg gradF B x₀ 1 ()).effStep) -
          cfg.lr •
            hadamard
              (batchGrad gradF (B 0 ())
                ((adaSAMTraj cfg gradF B x₀ 0 ()).params +
                  samPerturb cfg.rho
                    (batchGrad gradF (B 0 ()) (adaSAMTraj cfg gradF B x₀ 0 ()).params)))
              (adaSAMTraj cfg gradF B x₀ 1 ()).effStep ∧
      f x₀ - fStar < ∫ ω, f (zLit 0 ω) - f (zLit 1 ω) ∂P := by
  let cfg : AdaSAMParams :=
    { lr := 1 / 3200, rho := 1 / 100, beta1 := 1 / 3, beta2 := 1, eps := 1 }
  let F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ceTrigObj
  let gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ceTrigGrad
  let B : ℕ → Unit → Fin 1 → Unit := fun _ _ _ ↦ ()
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi / 50]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  refine ⟨cfg, 200, 2, 0, 0, F, gradF, ceTrigObj, ceTrigGrad, B, x₀, 0, ℱ, ?_⟩
  have hcfg : cfg.IsAdmissible := by norm_num [cfg]
  have hgrad0 : ceTrigGrad x₀ = 0 := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hmul : 100 * x₀ 0 = 2 * Real.pi := by
      simp [x₀]
      ring
    simp [ceTrigGrad, hmul]
  have hgrad0_coord : ceTrigGrad x₀ 0 = 0 := by
    rw [hgrad0]
    rfl
  have hs0 : batchGrad gradF (B 0 ()) x₀ = 0 := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [batchGrad_apply, gradF, hgrad0_coord]
  have hg0 : batchGrad gradF (B 0 ()) (x₀ + samPerturb cfg.rho (batchGrad gradF (B 0 ()) x₀)) =
      0 := by
    rw [hs0, samPerturb_zero, add_zero, hs0]
  have hm1 : (adaSAMStep cfg gradF (B 0 ()) (AdaSAMState.init cfg x₀)).firstMoment = 0 := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [adaSAMStep_firstMoment, hg0]
  have hx1 : (adaSAMTraj cfg gradF B x₀ 1 ()).params = x₀ := by
    rw [adaSAMTraj_succ, adaSAMStep_params, adaSAMTraj_zero, AdaSAMState.init_params, hm1,
      hadamard_zero_left, smul_zero, sub_zero]
  have hzLit0 : paperLiteralAuxSeq cfg gradF B x₀ 0 () = (3 / 2 : ℝ) • x₀ := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [paperLiteralAuxSeq, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cfg]
    ring
  have hzLit1 : paperLiteralAuxSeq cfg gradF B x₀ 1 () = x₀ := by
    dsimp only [paperLiteralAuxSeq]
    rw [hx1, adaSAMTraj_zero, AdaSAMState.init_params, sub_self, smul_zero, add_zero]
  have hx0_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [PiLp.zero_apply, x₀, Matrix.cons_val_zero] at h0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  have hz0_ne : paperLiteralAuxSeq cfg gradF B x₀ 0 () ≠ x₀ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hzLit0] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, x₀, Matrix.cons_val_zero] at h0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  have hfz0 : ceTrigObj (paperLiteralAuxSeq cfg gradF B x₀ 0 ()) = 1 / 25 := by
    rw [hzLit0]
    have hmul : 100 * ((3 / 2 : ℝ) • x₀) 0 = 3 * Real.pi := by
      simp [x₀]
      ring
    have hcos : Real.cos (3 * Real.pi) = -1 := by
      rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_pi]
    simp only [ceTrigObj, hmul, hcos]
    norm_num
  have hfx0 : ceTrigObj x₀ = 0 := by
    have hmul : 100 * x₀ 0 = 2 * Real.pi := by
      simp [x₀]
      ring
    simp only [ceTrigObj, hmul, Real.cos_two_pi]
    norm_num
  refine ⟨hcfg, by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    fun _ ↦ ceTrig_hasLipschitzGrad, ceTrig_hasLipschitzGrad, fun _ ↦ measurable_const,
    fun x ↦ by simp [gradF], fun x ↦ by simp [gradF], fun _ ↦ ceTrig_abs_grad_le,
    ceTrig_nonneg, fun _ _ _ ↦ measurable_const, fun t _ ↦ unit_indep B ℱ t,
    fun t _ ↦ unit_iIndepFun B t, fun t _ ↦ unit_map_dirac B t, rfl, hz0_ne, ?_, ?_, ?_⟩
  · simpa [adaSAMTraj_zero] using hx0_ne
  · rw [hzLit1, hzLit0]
    simp only [adaSAMTraj_zero, AdaSAMState.init_params, AdaSAMState.init_firstMoment,
      hadamard_zero_left, smul_zero, zero_sub, hg0, neg_zero]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, x₀,
      Matrix.cons_val_zero] at h0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  · rw [integral_dirac' (fun ω ↦ ceTrigObj (paperLiteralAuxSeq cfg gradF B x₀ 0 ω) -
      ceTrigObj (paperLiteralAuxSeq cfg gradF B x₀ 1 ω)) () (by simp)]
    rw [hzLit1, hfz0, hfx0]
    norm_num

/-- Counterexample showing that on a `200`-smooth bounded-gradient problem in
`EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions (`cfg.IsAdmissible`, `cfg.eps ≤ G`,
`16 * L * cfg.lr ≤ cfg.eps`, and `0 < beta`), the quadratic auxiliary-step upper bound with
`L * cfg.rho ^ 2 / cfg.eps` in place of `L ^ 2 * cfg.rho ^ 2 / cfg.eps` is strictly smaller than
`(L / 2) * ∫ ω, ‖z₁ - z₀‖² ∂P`. -/
theorem erratum_lemma10_missing_L_factor :
    ∃ (cfg : AdaSAMParams) (L G σ beta : ℝ)
      (F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (B : ℕ → Unit → Fin 1 → Unit)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      let D : Measure Unit := Measure.dirac ()
      let P : Measure Unit := Measure.dirac ()
      let t : ℕ := 0
      cfg.IsAdmissible ∧ cfg.eps ≤ G ∧ 16 * L * cfg.lr ≤ cfg.eps ∧ 0 < beta ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ)) ∧ TauCeti.HasLipschitzGrad L f grad ∧
      (∀ x, Measurable (fun ξ ↦ gradF ξ x)) ∧ (∀ x, (∫ ξ, gradF ξ x ∂D) = grad x) ∧
      (∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2) ∧ (∀ ξ x j, |gradF ξ x j| ≤ G) ∧
      (∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) ∧
      Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P ∧
      iIndepFun (fun ℓ ω ↦ B t ω ℓ) P ∧
      (∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) ∧
      (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P +
        cfg.lr ^ 2 * L *
          (3 * (1 + beta) / (beta * cfg.eps) *
              (∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
                  (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
                L * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((1 : ℝ) * cfg.eps)) +
            (1 + beta) * G ^ 2 *
              ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
                (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P) <
      (L / 2) * ∫ ω, ‖auxSeq cfg gradF B x₀ (t + 1) ω -
        auxSeq cfg gradF B x₀ t ω‖ ^ 2 ∂P := by
  let cfg : AdaSAMParams :=
    { lr := 1 / 3200, rho := 99 / 10000, beta1 := 0, beta2 := 1, eps := 1 }
  let F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ceTrigObj
  let gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ceTrigGrad
  let B : ℕ → Unit → Fin 1 → Unit := fun _ _ _ ↦ ()
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10000]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  refine ⟨cfg, 200, 2, 0, 3, F, gradF, ceTrigObj, ceTrigGrad, B, x₀, ℱ, ?_⟩
  have hcfg : cfg.IsAdmissible := by norm_num [cfg]
  have hs0 : batchGrad gradF (B 0 ()) x₀ = ceTrigGrad x₀ := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [batchGrad_apply, gradF]
  have hsin_small : 0 < Real.sin (1 / 100) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 100)
    linarith
  have hs0_pos : 0 < (batchGrad gradF (B 0 ()) x₀) 0 := by
    rw [hs0]
    change 0 < 2 * Real.sin (100 * x₀ 0)
    have hmul : (100 : ℝ) * x₀ 0 = 1 / 100 := by
      simp [x₀]
      norm_num
    rw [hmul]
    linarith
  have hpert : samPerturb cfg.rho (batchGrad gradF (B 0 ()) x₀) = WithLp.toLp 2 ![cfg.rho] :=
    samPerturb_fin_one_of_pos hs0_pos
  have hg0 : batchGrad gradF (B 0 ())
      ((adaSAMTraj cfg gradF B x₀ 0 ()).params + samPerturb cfg.rho
        (batchGrad gradF (B 0 ()) (adaSAMTraj cfg gradF B x₀ 0 ()).params)) =
      WithLp.toLp 2 ![2 * Real.sin 1] := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [adaSAMTraj_zero, AdaSAMState.init_params, hpert]
    have hadd : (x₀ + WithLp.toLp 2 ![cfg.rho]) 0 = 1 / 100 := by
      simp [x₀, cfg]
      norm_num
    simp [batchGrad_apply, gradF, ceTrigGrad, hadd]
  have heta0 : (adaSAMTraj cfg gradF B x₀ 0 ()).effStep = WithLp.toLp 2 ![1] := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [cfg]
  have heta1 : (adaSAMTraj cfg gradF B x₀ 1 ()).effStep = WithLp.toLp 2 ![1] := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h := adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one hcfg rfl gradF B x₀ 1 () 0
    change (adaSAMTraj cfg gradF B x₀ 1 ()).effStep 0 = 1
    rw [h]
    simp [cfg]
  have hz_diff : auxSeq cfg gradF B x₀ 1 () - auxSeq cfg gradF B x₀ 0 () =
      WithLp.toLp 2 ![-(2 * Real.sin 1 / 3200)] := by
    rw [auxSeq_succ_sub hcfg gradF B x₀ 0 ()]
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [hg0, heta1]
    simp [cfg]
    ring
  have hlhs_val : (200 / 2 : ℝ) * ∫ ω, ‖auxSeq cfg gradF B x₀ 1 ω -
      auxSeq cfg gradF B x₀ 0 ω‖ ^ 2 ∂(Measure.dirac ()) =
      100 * (2 * Real.sin 1 / 3200) ^ 2 := by
    rw [integral_dirac' _ () (by simp), hz_diff, norm_fin_one_eq_abs]
    change (200 / 2 : ℝ) * |-(2 * Real.sin 1 / 3200)| ^ 2 = 100 * (2 * Real.sin 1 / 3200) ^ 2
    rw [sq_abs]
    ring
  have hsin1 : (5 / 6 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (zero_lt_one' ℝ)
    linarith
  have hlhs_gt : (25 / 9 : ℝ) * 100 / 3200 ^ 2 <
      (200 / 2 : ℝ) * ∫ ω, ‖auxSeq cfg gradF B x₀ 1 ω -
        auxSeq cfg gradF B x₀ 0 ω‖ ^ 2 ∂(Measure.dirac ()) := by
    rw [hlhs_val]
    have hsq : (25 / 9 : ℝ) < (2 * Real.sin 1) ^ 2 := by nlinarith
    have h1 : (25 / 9 : ℝ) / 3200 ^ 2 < (2 * Real.sin 1 / 3200) ^ 2 := by
      rw [div_pow]
      exact div_lt_div_of_pos_right hsq (by norm_num : (0 : ℝ) < 3200 ^ 2)
    linarith
  have hrhs_grad : ∫ ω, ‖hadamard (ceTrigGrad (adaSAMTraj cfg gradF B x₀ 0 ω).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ 0 ω).effStep)‖ ^ 2 ∂(Measure.dirac ()) ≤
      4 / 10000 := by
    rw [integral_dirac' _ () (by simp)]
    have hinit_eta : (AdaSAMState.init cfg x₀).effStep = WithLp.toLp 2 ![1] := heta0
    change ‖hadamard (ceTrigGrad (adaSAMTraj cfg gradF B x₀ 0 ()).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ 0 ()).effStep)‖ ^ 2 ≤ 4 / 10000
    rw [adaSAMTraj_zero, AdaSAMState.init_params, hinit_eta]
    have hnorm : ‖hadamard (ceTrigGrad x₀) (elemSqrt (WithLp.toLp 2 ![1]))‖ ^ 2 =
        (2 * Real.sin (1 / 100)) ^ 2 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_one]
      have hmul : (100 : ℝ) * x₀ 0 = 1 / 100 := by
        simp [x₀]
        norm_num
      simp [ceTrigGrad, hmul]
    rw [hnorm]
    have hsin_le : Real.sin (1 / 100) ≤ 1 / 100 := Real.sin_le (by norm_num)
    nlinarith [hsin_small.le]
  have hrhs_eta : ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ 1 ω).effStep -
      (adaSAMTraj cfg gradF B x₀ 0 ω).effStep‖ ^ 2 ∂(Measure.dirac ()) = 0 := by
    rw [integral_dirac' _ () (by simp), heta1, heta0, sub_self, norm_zero, sq, mul_zero]
  refine ⟨hcfg, by norm_num [cfg], by norm_num [cfg], by norm_num,
    fun _ ↦ ceTrig_hasLipschitzGrad, ceTrig_hasLipschitzGrad, fun _ ↦ measurable_const,
    fun x ↦ by simp [gradF], fun x ↦ by simp [gradF], fun _ ↦ ceTrig_abs_grad_le,
    fun _ _ _ ↦ measurable_const, unit_indep B ℱ 0, unit_iIndepFun B 0,
    unit_map_dirac B 0, ?_⟩
  rw [hrhs_eta]
  have hrhs_lt : cfg.lr ^ 2 * 200 * (3 * (1 + 3) / (3 * cfg.eps) *
      (∫ ω, ‖hadamard (ceTrigGrad (adaSAMTraj cfg gradF B x₀ 0 ω).params)
          (elemSqrt (adaSAMTraj cfg gradF B x₀ 0 ω).effStep)‖ ^ 2 ∂(Measure.dirac ()) +
        200 * cfg.rho ^ 2 / cfg.eps + 0 ^ 2 / ((1 : ℝ) * cfg.eps)) +
      (1 + 3) * 2 ^ 2 * 0) ≤
      (800 : ℝ) / 3200 ^ 2 * (4 / 10000 + 200 * (99 / 10000) ^ 2) := by
    simp only [cfg]
    linarith [hrhs_grad]
  linarith [hlhs_gt, hrhs_lt]

/-- Counterexample showing that the one-step descent inequality does not hold with the iterate
difference `𝔼 f(x_{t+1}) - 𝔼 f(x_t)` in place of `𝔼 f(z_{t+1}) - 𝔼 f(z_t)`: on `f(x) = sin(x₀)`
with `L = 1`, `G = 1`, `β₁ = 3 / 4`, `β₂ = 1`, `γ = 1 / 1000`, `ρ = 0`, `σ = 0`, `ε = 1` at
`t = 0`, the literal `x`-difference inequality fails strictly. -/
theorem erratum_one_step_x_in_place_of_z :
    ∃ (cfg : AdaSAMParams) (L G σ : ℝ)
      (F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (B : ℕ → Unit → Fin 1 → Unit)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      let D : Measure Unit := Measure.dirac ()
      let P : Measure Unit := Measure.dirac ()
      let t : ℕ := 0
      cfg.IsAdmissible ∧ cfg.eps ≤ G ∧ 16 * L * cfg.lr ≤ cfg.eps ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ)) ∧ TauCeti.HasLipschitzGrad L f grad ∧
      (∀ x, Measurable (fun ξ ↦ gradF ξ x)) ∧ (∀ x, (∫ ξ, gradF ξ x ∂D) = grad x) ∧
      (∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2) ∧ (∀ ξ x j, |gradF ξ x j| ≤ G) ∧
      (∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) ∧
      Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P ∧
      iIndepFun (fun ℓ ω ↦ B t ω ℓ) P ∧
      (∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) ∧
      -∫ ω, f (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params ∂P +
          ∫ ω, f (adaSAMTraj cfg gradF B x₀ t ω).params ∂P +
        45 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) +
        (cfg.lr / (1 - cfg.beta1)) * G ^ 2 *
          ∫ ω, EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ∂P +
        (4 * cfg.lr ^ 2 * L / cfg.eps) *
          (L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((1 : ℝ) * cfg.eps)) +
        (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
          ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P +
        (3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((1 : ℝ) * G ^ 2 / cfg.eps ^ 3) <
      (cfg.lr / 2) * ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
        (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P := by
  let cfg : AdaSAMParams :=
    { lr := 1 / 1000, rho := 0, beta1 := 3 / 4, beta2 := 1, eps := 1 }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
  let grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (x 0)]
  let F : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ f
  let gradF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ grad
  let B : ℕ → Unit → Fin 1 → Unit := fun _ _ _ ↦ ()
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  have hfSmooth : TauCeti.HasLipschitzGrad 1 f grad := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
      have hf : HasFDerivAt (Real.sin ∘ π) ((Real.cos (x 0)) • π) x :=
        (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x π.hasFDerivAt
      rwa [innerSL_fin_one_eq] at hf
    · have hdiff : grad x - grad y = WithLp.toLp 2 ![Real.cos (x 0) - Real.cos (y 0)] := by
        ext j
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp [grad]
      rw [hdiff, norm_fin_one_eq_abs, norm_fin_one_eq_abs]
      simpa [one_mul] using Real.abs_cos_sub_cos_le (x 0) (y 0)
  have hG_bd : ∀ (_ : Unit) (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1), |gradF () x j| ≤ 1 := by
    intro _ x j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa [gradF, grad] using Real.abs_cos_le_one (x 0)
  have hcfg : cfg.IsAdmissible := by norm_num [cfg]
  have heta0 : (adaSAMTraj cfg gradF B x₀ 0 ()).effStep = WithLp.toLp 2 ![1] := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [cfg]
  have heta1 : (adaSAMTraj cfg gradF B x₀ 1 ()).effStep = WithLp.toLp 2 ![1] := by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h := adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one hcfg rfl gradF B x₀ 1 () 0
    change (adaSAMTraj cfg gradF B x₀ 1 ()).effStep 0 = 1
    rw [h]
    simp [cfg]
  have hx1_coord : (adaSAMTraj cfg gradF B x₀ 1 ()).params 0 = -(1 / 4000 : ℝ) := by
    have hg0 :
        batchGrad gradF (B 0 ()) (x₀ + samPerturb cfg.rho (batchGrad gradF (B 0 ()) x₀)) 0 =
          1 := by
      simp [cfg, samPerturb_def, batchGrad_apply, gradF, grad, x₀]
    have h1 : (adaSAMStep cfg gradF (B 0 ()) (AdaSAMState.init cfg x₀)).effStep 0 = 1 := by
      simpa [adaSAMTraj_succ] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heta1
    rw [adaSAMTraj_succ, adaSAMStep_params]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamard_apply, adaSAMTraj_zero,
      AdaSAMState.init_params, PiLp.zero_apply, adaSAMStep_firstMoment,
      AdaSAMState.init_firstMoment, mul_zero, zero_add]
    rw [hg0, h1]
    simp [cfg, x₀]
    norm_num
  refine ⟨cfg, 1, 1, 0, F, gradF, f, grad, B, x₀, ℱ, hcfg, by norm_num [cfg],
    by norm_num [cfg], fun _ ↦ hfSmooth, hfSmooth, fun _ ↦ measurable_const,
    fun x ↦ by simp [gradF], fun x ↦ by simp [gradF], hG_bd,
    fun _ _ _ ↦ measurable_const, unit_indep B ℱ 0, unit_iIndepFun B 0,
    unit_map_dirac B 0, ?_⟩
  rw [integral_dirac' _ () (by simp), integral_dirac' _ () (by simp),
    integral_dirac' _ () (by simp), integral_dirac' _ () (by simp),
    integral_dirac' _ () (by simp)]
  change -f (adaSAMTraj cfg gradF B x₀ 1 ()).params + f (adaSAMTraj cfg gradF B x₀ 0 ()).params +
      45 * cfg.lr * 1 ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) +
      (cfg.lr / (1 - cfg.beta1)) * 1 ^ 2 *
        EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ 0 ()).effStep -
          (adaSAMTraj cfg gradF B x₀ 1 ()).effStep) +
      (4 * cfg.lr ^ 2 * 1 / cfg.eps) *
        (1 ^ 2 * cfg.rho ^ 2 / cfg.eps + 0 ^ 2 / ((1 : ℝ) * cfg.eps)) +
      (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * 1 * 1 ^ 2 *
        ‖(adaSAMTraj cfg gradF B x₀ 1 ()).effStep -
          (adaSAMTraj cfg gradF B x₀ 0 ()).effStep‖ ^ 2 +
      (3 * cfg.lr ^ 3 * 1 ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
        ((1 : ℝ) * 1 ^ 2 / cfg.eps ^ 3) <
    (cfg.lr / 2) * ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ 0 ()).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ 0 ()).effStep)‖ ^ 2
  rw [heta1, heta0, sub_self, norm_zero, EuclideanSpace.l1Norm_zero]
  have hfx0 : f (adaSAMTraj cfg gradF B x₀ 0 ()).params = 0 := by
    simp [f, x₀]
  have hfx1_neg : -f (adaSAMTraj cfg gradF B x₀ 1 ()).params = Real.sin (1 / 4000) := by
    change -Real.sin ((adaSAMTraj cfg gradF B x₀ 1 ()).params 0) = Real.sin (1 / 4000)
    rw [hx1_coord, Real.sin_neg, neg_neg]
  have hsin_le : Real.sin (1 / 4000) ≤ 1 / 4000 := Real.sin_le (by norm_num)
  have hlhs_grad : ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ 0 ()).params)
      (elemSqrt (WithLp.toLp 2 ![1]))‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_one]
    simp [grad, x₀]
  rw [hfx0, hfx1_neg, hlhs_grad]
  simp only [cfg]
  linarith

end ErrataCounterexamples

/-! ### Non-Convex `EuclideanSpace ℝ (Fin 2)` Model and Intended-Domain Witness -/

section IntendedDomainWitness

/-- Sample distribution `(1/2) δ_true + (1/2) δ_false` on `Bool` for the intended-domain
non-convex witness. -/
@[expose] noncomputable def witnessD : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `witnessD`. -/
theorem witnessD_def :
    witnessD = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

/-- `witnessD` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_witnessD : IsProbabilityMeasure witnessD := by
  refine ⟨?_⟩
  rw [witnessD_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_witnessD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ ξ, φ ξ ∂witnessD = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have hint : ∀ a : Bool, Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [witnessD_def, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure,
    integral_dirac φ true, integral_dirac φ false]
  simp [one_div]

/-- Stochastic component function on `EuclideanSpace ℝ (Fin 2)`:
`F true x = (3 / 2) sin(x₀) + cos(x₁)` and `F false x = (1 / 2) sin(x₀) + cos(x₁)`. -/
@[expose] noncomputable def witnessF (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1) +
    (if ξ then (1 / 2 : ℝ) * Real.sin (x 0) else -(1 / 2 : ℝ) * Real.sin (x 0))

/-- Definitional unfolding of `witnessF`. -/
theorem witnessF_def (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessF ξ x = Real.sin (x 0) + Real.cos (x 1) +
      (if ξ then (1 / 2 : ℝ) * Real.sin (x 0) else -(1 / 2 : ℝ) * Real.sin (x 0)) := rfl

/-- Exact gradient `∇F_ξ(x)` of `witnessF`. -/
@[expose] noncomputable def witnessGradF (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(if ξ then (3 / 2 : ℝ) else (1 / 2 : ℝ)) * Real.cos (x 0), -Real.sin (x 1)]

/-- Definitional unfolding of `witnessGradF`. -/
theorem witnessGradF_def (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessGradF ξ x = WithLp.toLp 2
      ![(if ξ then (3 / 2 : ℝ) else (1 / 2 : ℝ)) * Real.cos (x 0), -Real.sin (x 1)] := rfl

/-- Coordinatewise evaluation of `witnessGradF`. -/
@[simp, grind =]
theorem witnessGradF_apply (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    witnessGradF ξ x j =
      ![(if ξ then (3 / 2 : ℝ) else (1 / 2 : ℝ)) * Real.cos (x 0), -Real.sin (x 1)] j := rfl

/-- Population objective `f(x) = sin(x₀) + cos(x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1)

/-- Definitional unfolding of `witnessObj`. -/
theorem witnessObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObj x = Real.sin (x 0) + Real.cos (x 1) := rfl

/-- Exact gradient `∇f(x) = (cos(x₀), -sin(x₁))` of `witnessObj`. -/
@[expose] noncomputable def witnessGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (x 0), -Real.sin (x 1)]

/-- Definitional unfolding of `witnessGrad`. -/
theorem witnessGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessGrad x = WithLp.toLp 2 ![Real.cos (x 0), -Real.sin (x 1)] := rfl

/-- Coordinatewise evaluation of `witnessGrad`. -/
@[simp, grind =]
theorem witnessGrad_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    witnessGrad x j = ![Real.cos (x 0), -Real.sin (x 1)] j := rfl

private lemma innerSL_fin_two_eq (a b : ℝ) :
    a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      b • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 =
      innerSL ℝ (WithLp.toLp 2 ![a, b]) := by
  ext v
  simp [innerSL_apply_apply, inner_eq_sum_mul, Fin.sum_univ_two]

private lemma witness_hasFDeriv_trig (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₁ * Real.sin (y 0) + c₂ * Real.cos (y 1))
      (innerSL ℝ (WithLp.toLp 2 ![c₁ * Real.cos (x 0), -(c₂ * Real.sin (x 1))])) x := by
  let π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₁ * Real.sin (y 0))
      ((c₁ * Real.cos (x 0)) • π₀) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ c₁ * Real.sin u) (c₁ * Real.cos (x 0)) (x 0) :=
      (Real.hasDerivAt_sin (x 0)).const_mul c₁
    exact hd.comp_hasFDerivAt x (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) π₀.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₂ * Real.cos (y 1))
      ((-(c₂ * Real.sin (x 1))) • π₁) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ c₂ * Real.cos u) (-(c₂ * Real.sin (x 1))) (x 1) := by
      simpa [mul_neg] using (Real.hasDerivAt_cos (x 1)).const_mul c₂
    exact hd.comp_hasFDerivAt x (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) π₁.hasFDerivAt
  have hadd := h0.add h1
  rw [innerSL_fin_two_eq] at hadd
  exact hadd

/-- Non-convexity of `witnessObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_not_convexOn : ¬ ConvexOn ℝ Set.univ witnessObj := by
  intro hconv
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(Real.pi / 2)]
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
  have hineq := hconv.2 (Set.mem_univ y₀) (Set.mem_univ y₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₁ = 0 := by
    ext j
    fin_cases j <;> simp [y₀, y₁]
  have hy₀ : witnessObj y₀ = 0 := by
    simp [witnessObj_def, y₀, Real.cos_neg, Real.cos_pi_div_two]
  have hy₁ : witnessObj y₁ = 0 := by
    simp [witnessObj_def, y₁, Real.cos_pi_div_two]
  have h0 : witnessObj 0 = 1 := by simp [witnessObj_def]
  rw [hmid, h0, hy₀, hy₁] at hineq
  norm_num at hineq

/-- Uniform lower bound `(-2 : ℝ) ≤ witnessObj x` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_bounded_below (x : EuclideanSpace ℝ (Fin 2)) : (-2 : ℝ) ≤ witnessObj x := by
  have hs := Real.neg_one_le_sin (x 0)
  have hc := Real.neg_one_le_cos (x 1)
  dsimp only [witnessObj]
  linarith

/-- Each stochastic component `witnessF ξ` has `2`-Lipschitz gradient `witnessGradF ξ`. -/
theorem witness_hasLipschitzGrad_F (ξ : Bool) :
    TauCeti.HasLipschitzGrad 2 (witnessF ξ) (witnessGradF ξ) := by
  refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
  · cases ξ
    · have hfn : witnessF false = fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * Real.sin (y 0) + 1 * Real.cos (y 1) := by
        ext y; simp [witnessF_def]; ring
      rw [hfn]
      simpa [witnessGradF_def] using witness_hasFDeriv_trig (1 / 2) 1 x
    · have hfn : witnessF true = fun y : EuclideanSpace ℝ (Fin 2) ↦
          (3 / 2 : ℝ) * Real.sin (y 0) + 1 * Real.cos (y 1) := by
        ext y; simp [witnessF_def]; ring
      rw [hfn]
      simpa [witnessGradF_def] using witness_hasFDeriv_trig (3 / 2) 1 x
  · let c : ℝ := if ξ then 3 / 2 else 1 / 2
    have hc_sq : c ^ 2 ≤ 4 := by
      cases ξ <;> norm_num [c]
    have hsq : ‖witnessGradF ξ x - witnessGradF ξ y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two, mul_pow, norm_sq_eq_sum_sq, Fin.sum_univ_two]
      have h0 : (witnessGradF ξ x 0 - witnessGradF ξ y 0) ^ 2 ≤ 4 * (x 0 - y 0) ^ 2 := by
        have hd : witnessGradF ξ x 0 - witnessGradF ξ y 0 =
            c * (Real.cos (x 0) - Real.cos (y 0)) := by
          simp only [witnessGradF_apply, Matrix.cons_val_zero, c]
          ring
        rw [hd, mul_pow]
        have hcos : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_cos_sub_cos_le (x 0) (y 0)) 2
        calc c ^ 2 * (Real.cos (x 0) - Real.cos (y 0)) ^ 2
            ≤ 4 * (Real.cos (x 0) - Real.cos (y 0)) ^ 2 :=
              mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
          _ ≤ 4 * (x 0 - y 0) ^ 2 := mul_le_mul_of_nonneg_left hcos (by norm_num)
      have h1 : (witnessGradF ξ x 1 - witnessGradF ξ y 1) ^ 2 ≤ 4 * (x 1 - y 1) ^ 2 := by
        have hd : witnessGradF ξ x 1 - witnessGradF ξ y 1 =
            -(Real.sin (x 1) - Real.sin (y 1)) := by
          simp only [witnessGradF_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [hd, neg_sq]
        have hsin : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_sin_sub_sin_le (x 1) (y 1)) 2
        linarith [sq_nonneg (x 1 - y 1)]
      simp only [PiLp.sub_apply]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg zero_le_two (norm_nonneg _))

/-- The population objective `witnessObj` has `2`-Lipschitz gradient `witnessGrad`. -/
theorem witness_hasLipschitzGrad_f :
    TauCeti.HasLipschitzGrad 2 witnessObj witnessGrad := by
  refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfn : witnessObj =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * Real.sin (y 0) + 1 * Real.cos (y 1) := by
      ext y; simp [witnessObj_def]
    rw [hfn]
    simpa [witnessGrad_def] using witness_hasFDeriv_trig 1 1 x
  · have hsq : ‖witnessGrad x - witnessGrad y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two, mul_pow, norm_sq_eq_sum_sq, Fin.sum_univ_two]
      have h0 : (witnessGrad x 0 - witnessGrad y 0) ^ 2 ≤ 4 * (x 0 - y 0) ^ 2 := by
        have hcos : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_cos_sub_cos_le (x 0) (y 0)) 2
        simp only [witnessGrad_apply, Matrix.cons_val_zero]
        linarith [sq_nonneg (x 0 - y 0)]
      have h1 : (witnessGrad x 1 - witnessGrad y 1) ^ 2 ≤ 4 * (x 1 - y 1) ^ 2 := by
        have hsin : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_sin_sub_sin_le (x 1) (y 1)) 2
        have hd : witnessGrad x 1 - witnessGrad y 1 = -(Real.sin (x 1) - Real.sin (y 1)) := by
          simp only [witnessGrad_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        simp only [hd, neg_sq]
        linarith [sq_nonneg (x 1 - y 1)]
      simp only [PiLp.sub_apply]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg zero_le_two (norm_nonneg _))

/-- Uniform coordinatewise gradient bound `|witnessGradF ξ x j| ≤ 2`. -/
theorem witness_abs_gradF_le (ξ : Bool) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |witnessGradF ξ x j| ≤ 2 := by
  fin_cases j
  · cases ξ
    · change |(1 / 2 : ℝ) * Real.cos (x 0)| ≤ 2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [Real.abs_cos_le_one (x 0)]
    · change |(3 / 2 : ℝ) * Real.cos (x 0)| ≤ 2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      linarith [Real.abs_cos_le_one (x 0)]
  · change |-Real.sin (x 1)| ≤ 2
    rw [abs_neg]
    linarith [Real.abs_sin_le_one (x 1)]

/-- Exact unbiasedness `𝔼_{ξ ~ witnessD}[witnessGradF ξ x] = witnessGrad x`. -/
theorem witness_unbiased (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ ξ, witnessGradF ξ x ∂witnessD) = witnessGrad x := by
  rw [integral_witnessD]
  ext j
  fin_cases j <;> simp [witnessGradF_apply, witnessGrad_apply] <;> ring

/-- Exact variance bound `𝔼_{ξ ~ witnessD}‖witnessGradF ξ x - witnessGrad x‖² ≤ (1 / 2)²`. -/
theorem witness_variance_le (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ, ‖witnessGradF ξ x - witnessGrad x‖ ^ 2 ∂witnessD ≤ (1 / 2 : ℝ) ^ 2 := by
  rw [integral_witnessD, smul_eq_mul, smul_eq_mul]
  have ht : ‖witnessGradF true x - witnessGrad x‖ ^ 2 = ((1 / 2 : ℝ) * Real.cos (x 0)) ^ 2 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, witnessGradF_apply, witnessGrad_apply, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    ring
  have hf : ‖witnessGradF false x - witnessGrad x‖ ^ 2 = ((1 / 2 : ℝ) * Real.cos (x 0)) ^ 2 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, witnessGradF_apply, witnessGrad_apply, Bool.false_eq_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [ht, hf]
  have hcos : (Real.cos (x 0)) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (x 0)) 2
  nlinarith

/-- Sample space `Ω = Fin 2 → Fin 2 → Bool` for the two-step, batch-size-2 non-convex witness. -/
abbrev WitnessOmega : Type := Fin 2 → Fin 2 → Bool

/-- Product probability measure `P = ⨂_{t < 2} ⨂_{ℓ < 2} witnessD` on `WitnessOmega`. -/
@[expose] noncomputable def witnessP : Measure WitnessOmega :=
  Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ witnessD

/-- Definitional unfolding of `witnessP`. -/
theorem witnessP_def :
    witnessP = Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ witnessD := rfl

/-- `witnessP` is a probability measure on `WitnessOmega`. -/
theorem isProbabilityMeasure_witnessP : IsProbabilityMeasure witnessP := by
  let _ : IsProbabilityMeasure witnessD := isProbabilityMeasure_witnessD
  rw [witnessP_def]
  infer_instance

/-- Mini-batch process `witnessBatch t ω ℓ = ω t ℓ` for `t < 2` (and `true` for `t ≥ 2`). -/
@[expose] def witnessBatch (t : ℕ) (ω : WitnessOmega) (ℓ : Fin 2) : Bool :=
  if ht : t < 2 then ω ⟨t, ht⟩ ℓ else true

/-- Definitional evaluation of `witnessBatch` for `t < 2`. -/
@[simp, grind =]
theorem witnessBatch_of_lt {t : ℕ} (ht : t < 2) (ω : WitnessOmega) (ℓ : Fin 2) :
    witnessBatch t ω ℓ = ω ⟨t, ht⟩ ℓ := by
  simp [witnessBatch, ht]

/-- Natural filtration `ℱ t` for the two-step witness
(`ℱ 0 = ⊥`, `ℱ 1 = σ(B₀)`, `ℱ (t+2) = pi`). -/
@[expose] def witnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace WitnessOmega) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (fun ω : WitnessOmega ↦ ω 0) inferInstance
    | _ + 2 => inferInstance
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · exact absurd hij (by omega)
    · exact le_rfl
    · exact (measurable_pi_apply (0 : Fin 2)).comap_le
    · exact absurd hij (by omega)
    · exact absurd hij (by omega)
    · exact le_rfl
  le' t := by
    rcases t with _ | _ | t
    · exact bot_le
    · exact (measurable_pi_apply (0 : Fin 2)).comap_le
    · exact le_rfl

/-- `witnessBatch s · ℓ` is `witnessFiltration (s + 1)`-measurable for `s < 2`. -/
theorem witness_batch_measurable {s : ℕ} (hs : s < 2) (ℓ : Fin 2) :
    Measurable[witnessFiltration (s + 1)] (fun ω ↦ witnessBatch s ω ℓ) := by
  rcases s with _ | _ | s
  · have heq : (fun ω ↦ witnessBatch 0 ω ℓ) =
        (fun y : Fin 2 → Bool ↦ y ℓ) ∘ (fun ω : WitnessOmega ↦ ω 0) := by
      ext ω
      simp
    have hcomap : Measurable[witnessFiltration 1] (fun ω : WitnessOmega ↦ ω 0) :=
      comap_measurable _
    rw [heq]
    exact (measurable_pi_apply ℓ).comp hcomap
  · have heq : (fun ω ↦ witnessBatch 1 ω ℓ) =
        (fun y : Fin 2 → Bool ↦ y ℓ) ∘ (fun ω : WitnessOmega ↦ ω 1) := by
      ext ω
      simp
    change Measurable (fun ω ↦ witnessBatch 1 ω ℓ)
    rw [heq]
    exact (measurable_pi_apply ℓ).comp (measurable_pi_apply (1 : Fin 2))
  · exact absurd hs (by omega)

/-- For `t < 2`, `witnessBatch t` is independent of the past filtration `witnessFiltration t`. -/
theorem witness_batch_indep {t : ℕ} (ht : t < 2) :
    Indep (MeasurableSpace.pi.comap (witnessBatch t)) (witnessFiltration t) witnessP := by
  let _ : IsProbabilityMeasure witnessD := isProbabilityMeasure_witnessD
  let _ : IsProbabilityMeasure witnessP := isProbabilityMeasure_witnessP
  have heq_fn : witnessBatch t = fun ω : WitnessOmega ↦ ω ⟨t, ht⟩ := by
    ext ω ℓ
    simp [ht]
  have hcomap : MeasurableSpace.pi.comap (witnessBatch t) =
      MeasurableSpace.comap (fun ω : WitnessOmega ↦ ω ⟨t, ht⟩) inferInstance := by
    rw [heq_fn]
  rw [hcomap]
  rcases t with _ | _ | t
  · change Indep _ ⊥ witnessP
    exact ProbabilityTheory.indep_bot_right _
  · have hi : iIndepFun (fun i : Fin 2 ↦ fun ω : WitnessOmega ↦ ω i) witnessP :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ witnessD)
        (fun _ ↦ aemeasurable_id)
    change Indep _ (MeasurableSpace.comap (fun ω : WitnessOmega ↦ ω 0) inferInstance) witnessP
    exact hi.indepFun (by decide : (1 : Fin 2) ≠ 0)
  · exact absurd ht (by omega)

/-- For `t < 2`, the batch coordinates `(ω ↦ witnessBatch t ω ℓ)` are mutually independent. -/
theorem witness_batch_iid {t : ℕ} (ht : t < 2) :
    iIndepFun (fun ℓ ω ↦ witnessBatch t ω ℓ) witnessP := by
  let _ : IsProbabilityMeasure witnessD := isProbabilityMeasure_witnessD
  let ν : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ witnessD
  let evalT : WitnessOmega → (Fin 2 → Bool) := fun ω ↦ ω ⟨t, ht⟩
  have hmp : MeasurePreserving evalT witnessP ν :=
    MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ witnessD) ⟨t, ht⟩
  have hi_nu : iIndepFun (fun ℓ : Fin 2 ↦ fun y : Fin 2 → Bool ↦ y ℓ) ν :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ witnessD) (fun _ ↦ aemeasurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : (⋂ ℓ ∈ S, (fun ω ↦ witnessBatch t ω ℓ) ⁻¹' sets ℓ) =
      evalT ⁻¹' (⋂ ℓ ∈ S, (fun y : Fin 2 → Bool ↦ y ℓ) ⁻¹' sets ℓ) := by
    ext ω
    simp [evalT, ht]
  have hm_inter : MeasurableSet (⋂ ℓ ∈ S, (fun y : Fin 2 → Bool ↦ y ℓ) ⁻¹' sets ℓ) :=
    Finset.measurableSet_biInter S fun ℓ hℓ ↦ (measurable_pi_apply ℓ) (hsets ℓ hℓ)
  have hL : witnessP (⋂ ℓ ∈ S, (fun ω ↦ witnessBatch t ω ℓ) ⁻¹' sets ℓ) =
      ν (⋂ ℓ ∈ S, (fun y : Fin 2 → Bool ↦ y ℓ) ⁻¹' sets ℓ) := by
    rw [hinter, hmp.measure_preimage hm_inter.nullMeasurableSet]
  have hR : ∏ ℓ ∈ S, witnessP ((fun ω ↦ witnessBatch t ω ℓ) ⁻¹' sets ℓ) =
      ∏ ℓ ∈ S, ν ((fun y : Fin 2 → Bool ↦ y ℓ) ⁻¹' sets ℓ) := by
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hpre : (fun ω ↦ witnessBatch t ω ℓ) ⁻¹' sets ℓ =
        evalT ⁻¹' ((fun y : Fin 2 → Bool ↦ y ℓ) ⁻¹' sets ℓ) := by
      ext ω
      simp [evalT, ht]
    rw [hpre, hmp.measure_preimage
      ((measurable_pi_apply ℓ) (hsets ℓ hℓ)).nullMeasurableSet]
  rw [hL, hR]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi_nu) S
    (fun ℓ hℓ ↦ hsets ℓ hℓ)

/-- For `t < 2`, every sample `witnessBatch t · ℓ` has marginal law `witnessD`. -/
theorem witness_batch_law {t : ℕ} (ht : t < 2) (ℓ : Fin 2) :
    Measure.map (fun ω ↦ witnessBatch t ω ℓ) witnessP = witnessD := by
  let _ : IsProbabilityMeasure witnessD := isProbabilityMeasure_witnessD
  let evalT : WitnessOmega → (Fin 2 → Bool) := fun ω ↦ ω ⟨t, ht⟩
  have hfn : (fun ω ↦ witnessBatch t ω ℓ) = Function.eval ℓ ∘ evalT := by
    ext ω
    simp [evalT, ht]
  have hmp1 : MeasurePreserving evalT witnessP (Measure.pi fun _ : Fin 2 ↦ witnessD) :=
    MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ witnessD) ⟨t, ht⟩
  have hmp2 : MeasurePreserving (Function.eval ℓ) (Measure.pi fun _ : Fin 2 ↦ witnessD)
      witnessD :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ witnessD) ℓ
  rw [hfn]
  exact (hmp2.comp hmp1).map_eq

/-- Concrete admissible hyperparameters `γ = 1 / 64`, `ρ = 1 / 4`, `β₁ = 1 / 2`, `β₂ = 1 / 2`,
`ε = 1 / 2` for the intended-domain witness. -/
@[expose] noncomputable def witnessCfg : AdaSAMParams where
  lr := 1 / 64
  rho := 1 / 4
  beta1 := 1 / 2
  beta2 := 1 / 2
  eps := 1 / 2

/-- Definitional unfolding of `witnessCfg`. -/
theorem witnessCfg_def :
    witnessCfg =
      { lr := 1 / 64, rho := 1 / 4, beta1 := 1 / 2, beta2 := 1 / 2, eps := 1 / 2 } :=
  rfl

/-- Concrete initial iterate `x₀ = (0, 0)` on `EuclideanSpace ℝ (Fin 2)` with
`∇f(x₀) = (1, 0) ≠ 0`. -/
@[expose] noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) := 0

/-- Non-zero initial gradient `witnessGrad witnessX0 ≠ 0`. -/
theorem witness_grad_init_ne_zero : witnessGrad witnessX0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [witnessGrad_apply, witnessX0] at h0

/-- **Intended-domain joint non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)`:
simultaneously instantiates all hypotheses of `adaSAM_convergence_rate` on a genuinely non-convex,
non-degenerate stochastic problem (`d = 2`, `b = 2`, `T = 2`, `L = 2`, `G = 2`, `σ = 1 / 2 > 0`,
`f* = -2`, `0 < cfg.rho`, `0 < cfg.beta1 < 1`, `0 < cfg.beta2 < 1`, `¬ ConvexOn ℝ Set.univ f`,
`grad x₀ ≠ 0`, `16 * L * cfg.lr ≤ cfg.eps`) and derives the `adaSAM_convergence_rate` bound on
this concrete trajectory. -/
theorem adaSAM_intended_domain_witness :
    let D : Measure Bool := witnessD
    let P : Measure WitnessOmega := witnessP
    let L : ℝ := 2
    let G : ℝ := 2
    let σ : ℝ := 1 / 2
    let fStar : ℝ := -2
    let d : ℕ := 2
    let b : ℕ := 2
    let T : ℕ := 2
    IsProbabilityMeasure D ∧ IsProbabilityMeasure P ∧
    witnessCfg.IsAdmissible ∧ 0 < b ∧ 0 < T ∧
    0 < σ ∧ 0 < L ∧ 0 < witnessCfg.rho ∧
    0 < witnessCfg.beta1 ∧ witnessCfg.beta1 < 1 ∧
    0 < witnessCfg.beta2 ∧ witnessCfg.beta2 < 1 ∧
    witnessCfg.eps ≤ G ∧ 16 * L * witnessCfg.lr ≤ witnessCfg.eps ∧
    ¬ ConvexOn ℝ Set.univ witnessObj ∧ witnessGrad witnessX0 ≠ 0 ∧
    (∀ ξ, TauCeti.HasLipschitzGrad L (witnessF ξ) (witnessGradF ξ)) ∧
    TauCeti.HasLipschitzGrad L witnessObj witnessGrad ∧
    (∀ x, Measurable (fun ξ ↦ witnessGradF ξ x)) ∧
    (∀ x, (∫ ξ, witnessGradF ξ x ∂D) = witnessGrad x) ∧
    (∀ x, ∫ ξ, ‖witnessGradF ξ x - witnessGrad x‖ ^ 2 ∂D ≤ σ ^ 2) ∧
    (∀ ξ x j, |witnessGradF ξ x j| ≤ G) ∧
    (∀ x, fStar ≤ witnessObj x) ∧
    (∀ s < T, ∀ ℓ, Measurable[witnessFiltration (s + 1)] (fun ω ↦ witnessBatch s ω ℓ)) ∧
    (∀ t < T, Indep (MeasurableSpace.pi.comap (witnessBatch t)) (witnessFiltration t) P) ∧
    (∀ t < T, iIndepFun (fun ℓ ω ↦ witnessBatch t ω ℓ) P) ∧
    (∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ witnessBatch t ω ℓ) P = D) ∧
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖witnessGrad (adaSAMTraj witnessCfg witnessGradF witnessBatch
          witnessX0 t ω).params‖ ^ 2 ∂P ≤
      2 * G * (witnessObj witnessX0 - fStar) / (witnessCfg.lr * (T : ℝ)) +
        (8 * G * witnessCfg.lr * L / witnessCfg.eps) * (σ ^ 2 / ((b : ℝ) * witnessCfg.eps)) +
        45 * G * L ^ 2 * witnessCfg.rho ^ 2 / witnessCfg.eps +
        2 * G ^ 3 / ((1 - witnessCfg.beta1) * (T : ℝ)) * (d : ℝ) *
          (witnessCfg.eps⁻¹ - G⁻¹) +
        (6 * witnessCfg.lr ^ 2 * L ^ 2 * witnessCfg.beta1 ^ 2 / (1 - witnessCfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 3 / witnessCfg.eps ^ 3) +
        2 * (4 + (witnessCfg.beta1 / (1 - witnessCfg.beta1)) ^ 2) *
            witnessCfg.lr * L * G ^ 3 / (T : ℝ) *
          (d : ℝ) * ((witnessCfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
        (8 * G * witnessCfg.lr * L / witnessCfg.eps) *
          (L * witnessCfg.rho ^ 2 / witnessCfg.eps) := by
  have hcfg : witnessCfg.IsAdmissible := by norm_num [witnessCfg]
  have hεG : witnessCfg.eps ≤ 2 := by norm_num [witnessCfg]
  have hStep : 16 * (2 : ℝ) * witnessCfg.lr ≤ witnessCfg.eps := by norm_num [witnessCfg]
  let _ : IsProbabilityMeasure witnessD := isProbabilityMeasure_witnessD
  let _ : IsProbabilityMeasure witnessP := isProbabilityMeasure_witnessP
  have hrate := adaSAM_convergence_rate (d := 2) (b := 2) (T := 2) witnessFiltration
    (cfg := witnessCfg) (L := 2) (G := 2) (σ := 1 / 2) (fStar := -2)
    (F := witnessF) (gradF := witnessGradF) (f := witnessObj) (grad := witnessGrad)
    (B := witnessBatch) (x₀ := witnessX0) hcfg (by norm_num) (by norm_num) hεG hStep
    witness_hasLipschitzGrad_F witness_hasLipschitzGrad_f (fun _ ↦ Measurable.of_discrete)
    witness_unbiased witness_variance_le witness_abs_gradF_le witness_bounded_below
    (fun _ hs ℓ ↦ witness_batch_measurable hs ℓ) (fun _ ht ↦ witness_batch_indep ht)
    (fun _ ht ↦ witness_batch_iid ht) (fun _ ht ℓ ↦ witness_batch_law ht ℓ)
  refine ⟨isProbabilityMeasure_witnessD, isProbabilityMeasure_witnessP, hcfg, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [witnessCfg], by norm_num [witnessCfg],
    by norm_num [witnessCfg], by norm_num [witnessCfg], by norm_num [witnessCfg], hεG, hStep,
    witness_not_convexOn, witness_grad_init_ne_zero, witness_hasLipschitzGrad_F,
    witness_hasLipschitzGrad_f, fun _ ↦ Measurable.of_discrete, witness_unbiased,
    witness_variance_le, witness_abs_gradF_le, witness_bounded_below,
    fun _ hs ℓ ↦ witness_batch_measurable hs ℓ, fun _ ht ↦ witness_batch_indep ht,
    fun _ ht ↦ witness_batch_iid ht, fun _ ht ℓ ↦ witness_batch_law ht ℓ, hrate⟩

end IntendedDomainWitness

end Papers.arxiv_2303_00565

end
