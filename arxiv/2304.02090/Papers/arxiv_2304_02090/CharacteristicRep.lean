module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.FourierParseval

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Sturm–Liouville Operators with Frozen Argument: Characteristic Representation

Reduced $L_2(0, \pi; \mathbb{C})$-kernel representation `\eqref{Delta}` of $\Delta(\lambda)$ and
its entire analyticity in Lean with standard Lean axioms for Maria Kuznetsova, *Uniform stability
of recovering the Sturm-Liouville operators with frozen argument* (`arXiv:2304.02090v1`,
`main.tex`).

## Main declarations

* **Even-power kernel**: `Papers.arxiv_2304_02090.cosDiffSqrt`,
  `Papers.arxiv_2304_02090.mul_cosDiffSqrt`,
  `Papers.arxiv_2304_02090.cosDiffSqrt_sq_of_ne_zero`,
  `Papers.arxiv_2304_02090.cosDiffSqrt_zero`.
* **Kernel characteristic function**: `Papers.arxiv_2304_02090.charFunFromW`,
  `Papers.arxiv_2304_02090.charFunFromW_zero`,
  `Papers.arxiv_2304_02090.charFunFromW_sq_of_ne_zero`,
  `Papers.arxiv_2304_02090.differentiable_charFunFromW`.
* **Folded kernel and `\eqref{Delta}`**: `Papers.arxiv_2304_02090.kernelW`,
  `Papers.arxiv_2304_02090.integral_kernelW_eq_zero`,
  `Papers.arxiv_2304_02090.charFun_eq_charFunFromW`.
* **Asymptotic-node evaluations and `\eqref{main relation}`**:
  `Papers.arxiv_2304_02090.unperturbedCharFun_asympNode_sq_eq_zero`,
  `Papers.arxiv_2304_02090.charFunFromW_asympNode_sq_mul_eq`,
  `Papers.arxiv_2304_02090.charFun_asympNode_sq_mul_eq`,
  `Papers.arxiv_2304_02090.charFun_asympNode_sq_eq_zero_of_mem_zeroTriggerSet`,
  `Papers.arxiv_2304_02090.potentialCoeff_eq_of_mem_activeSpecSet`,
  `Papers.arxiv_2304_02090.ell2SeqNorm_potentialCoeff_sub_active_eq`.
* **Lemma 2 (`\eqref{est}`) and kernel-difference bound `\eqref{g1}`**:
  `Papers.arxiv_2304_02090.exists_charFunFromW_perturbation_bound`,
  `Papers.arxiv_2304_02090.exists_charFunFromW_sub_bound`,
  `Papers.arxiv_2304_02090.lemma2_charFunFromW_bound`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 2, `\eqref{Delta}` (`lines 143–150`): `cosDiffSqrt`, `charFunFromW`, `kernelW`,
    `integral_kernelW_eq_zero`, `charFun_eq_charFunFromW`.
  - Section 2, **Lemma 2** / `\eqref{est}` (`lines 172–197`): `lemma2_charFunFromW_bound`.
  - Section 3, active Fourier formula and `\eqref{main relation}` (`lines 210–217`):
    `charFun_asympNode_sq_mul_eq`, `potentialCoeff_eq_of_mem_activeSpecSet`,
    `ell2SeqNorm_potentialCoeff_sub_active_eq`.
  - Section 3, kernel perturbation estimate `\eqref{g1}` (`lines 246–250`):
    `exists_charFunFromW_perturbation_bound`, `exists_charFunFromW_sub_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology lp

/-! ### 1. Even-power kernel `cosDiffSqrt` -/

/-- Even-power entire kernel corresponding to $(\cos(c \rho) - 1) / \rho^2$. -/
noncomputable def cosDiffSqrt (c : ℝ) (μ : ℂ) : ℂ :=
  -((c : ℂ) ^ 2) *
    ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m + 2) : ℂ)

theorem cosDiffSqrt_def (c : ℝ) (μ : ℂ) :
    cosDiffSqrt c μ = -((c : ℂ) ^ 2) *
      ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m + 2) : ℂ) := by
  rfl

private lemma summable_cosDiffSqrt_series (c : ℝ) (μ : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m + 2) : ℂ)) := by
  refine Summable.of_norm ((Real.summable_pow_div_factorial ‖(c : ℂ) ^ 2 * μ‖).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_)
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 2)
  have hpos : (0 : ℝ) < Nat.factorial m := by positivity
  gcongr

private lemma summable_cosSqrt_series (c : ℝ) (μ : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m) : ℂ)) := by
  refine Summable.of_norm ((Real.summable_pow_div_factorial ‖(c : ℂ) ^ 2 * μ‖).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_)
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
  have hpos : (0 : ℝ) < Nat.factorial m := by positivity
  gcongr

/-- Value of `cosDiffSqrt c` at `μ = 0`. -/
@[simp] theorem cosDiffSqrt_zero (c : ℝ) : cosDiffSqrt c 0 = -((c : ℂ) ^ 2) / 2 := by
  rw [cosDiffSqrt_def, tsum_eq_single (0 : ℕ)]
  · norm_num; ring
  · intro m hm; simp [zero_pow hm]

/-- Fundamental algebraic relation `μ * cosDiffSqrt c μ = cosSqrt c μ - 1`. -/
theorem mul_cosDiffSqrt (c : ℝ) (μ : ℂ) : μ * cosDiffSqrt c μ = cosSqrt c μ - 1 := by
  rw [cosDiffSqrt_def, cosSqrt_def, (summable_cosSqrt_series c μ).tsum_eq_zero_add]
  have h0 : (-1 : ℂ) ^ 0 * ((c : ℂ) ^ 2 * μ) ^ 0 / (Nat.factorial (2 * 0) : ℂ) = 1 := by
    norm_num
  rw [h0, add_sub_cancel_left, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ, pow_succ]
  ring

/-- Away from `ρ = 0`, `cosDiffSqrt c (ρ ^ 2) = (Complex.cos (c * ρ) - 1) / ρ ^ 2`. -/
theorem cosDiffSqrt_sq_of_ne_zero (c : ℝ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    cosDiffSqrt c (ρ ^ 2) = (Complex.cos ((c : ℂ) * ρ) - 1) / ρ ^ 2 := by
  have h := mul_cosDiffSqrt c (ρ ^ 2)
  rw [cosSqrt_sq] at h
  exact (eq_div_iff (pow_ne_zero 2 hρ)).mpr (by rw [mul_comm, h])

private lemma cosDiffSqrt_eq_unit (c : ℝ) (μ : ℂ) :
    cosDiffSqrt c μ = (c : ℂ) ^ 2 * cosDiffSqrt 1 ((c : ℂ) ^ 2 * μ) := by
  simp [cosDiffSqrt_def]

private lemma cosSqrt_eq_unit (c : ℝ) (μ : ℂ) :
    cosSqrt c μ = cosSqrt 1 ((c : ℂ) ^ 2 * μ) := by
  simp [cosSqrt_def]

private lemma sincSqrt_eq_unit (c : ℝ) (μ : ℂ) :
    sincSqrt c μ = (c : ℂ) * sincSqrt 1 ((c : ℂ) ^ 2 * μ) := by
  simp [sincSqrt_def]

private lemma contDiff_of_factorial_bound {coeff : ℕ → ℂ} {f : ℂ → ℂ}
    (hbound : ∀ m : ℕ, ‖coeff m‖ ≤ (Nat.factorial m : ℝ)⁻¹)
    (hf : ∀ y : ℂ, f y = ∑' m : ℕ, coeff m * y ^ m) : ContDiff ℂ ⊤ f := by
  let p := FormalMultilinearSeries.ofScalars ℂ coeff
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul_of_nonneg_right (hbound m) (by positivity)).trans_eq (by ring)
  have hfps : HasFPowerSeriesOnBall f p 0 ⊤ := by
    refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
    rw [zero_add, hf y]
    have hsum : Summable (fun m : ℕ ↦ coeff m * y ^ m) := by
      refine Summable.of_norm ((Real.summable_pow_div_factorial ‖y‖).of_nonneg_of_le
        (fun _ ↦ by positivity) fun m ↦ ?_)
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (hbound m) (by positivity)).trans_eq (by ring)
    exact hsum.hasSum.congr_fun fun m ↦ by dsimp [p]; simp [mul_comm]
  exact contDiff_iff_contDiffAt.mpr fun z ↦ (hfps.analyticAt_of_mem (by simp)).contDiffAt

private lemma contDiff_cosDiffSqrt_one : ContDiff ℂ ⊤ (cosDiffSqrt 1) := by
  refine contDiff_of_factorial_bound
    (coeff := fun m ↦ (-1 : ℂ) ^ (m + 1) / (Nat.factorial (2 * m + 2) : ℂ))
    (fun m ↦ ?_) (fun y ↦ ?_)
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 2)
    have hpos : (0 : ℝ) < Nat.factorial m := by positivity
    gcongr
  · rw [cosDiffSqrt_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; simp [pow_succ]; ring

private lemma contDiff_cosSqrt_one : ContDiff ℂ ⊤ (cosSqrt 1) := by
  refine contDiff_of_factorial_bound
    (coeff := fun m ↦ (-1 : ℂ) ^ m / (Nat.factorial (2 * m) : ℂ)) (fun m ↦ ?_) (fun y ↦ ?_)
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
    have hpos : (0 : ℝ) < Nat.factorial m := by positivity
    gcongr
  · rw [cosSqrt_def]; simp [div_mul_eq_mul_div]

private lemma contDiff_sincSqrt_one : ContDiff ℂ ⊤ (sincSqrt 1) := by
  refine contDiff_of_factorial_bound
    (coeff := fun m ↦ (-1 : ℂ) ^ m / (Nat.factorial (2 * m + 1) : ℂ)) (fun m ↦ ?_) (fun y ↦ ?_)
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)
    have hpos : (0 : ℝ) < Nat.factorial m := by positivity
    gcongr
  · rw [sincSqrt_def]; simp [div_mul_eq_mul_div]

/-- For every `c : ℝ`, `cosDiffSqrt c` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_cosDiffSqrt (c : ℝ) : Differentiable ℂ (cosDiffSqrt c) := by
  rw [funext (cosDiffSqrt_eq_unit c)]
  exact ((contDiff_cosDiffSqrt_one.differentiable (by simp)).comp (by fun_prop)).const_mul _

/-- Joint continuity of `(c, μ) ↦ cosDiffSqrt c μ` on `ℝ × ℂ`. -/
@[fun_prop] theorem continuous_uncurry_cosDiffSqrt :
    Continuous (fun p : ℝ × ℂ ↦ cosDiffSqrt p.1 p.2) := by
  rw [show (fun p : ℝ × ℂ ↦ cosDiffSqrt p.1 p.2) =
      fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ 2 * cosDiffSqrt 1 ((p.1 : ℂ) ^ 2 * p.2) from
    funext fun p ↦ cosDiffSqrt_eq_unit p.1 p.2]
  exact ((Complex.continuous_ofReal.comp continuous_fst).pow 2).mul
    (contDiff_cosDiffSqrt_one.continuous.comp (by fun_prop))

/-! ### 2. Reduced characteristic function `charFunFromW` -/

/-- Characteristic function $\Delta(\mu)$ expressed via an $L_2(0, \pi; \mathbb{C})$ kernel $W$,
matching `\eqref{Delta}` smoothly across $\mu = 0$. -/
noncomputable def charFunFromW (α β : Fin 2) (W : PotentialL2) (μ : ℂ) : ℂ :=
  match α, β with
  | 0, 0 => unperturbedCharFun 0 0 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosDiffSqrt t μ
  | 0, 1 => unperturbedCharFun 0 1 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ
  | 1, 0 => unperturbedCharFun 1 0 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ
  | 1, 1 => unperturbedCharFun 1 1 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosSqrt t μ

theorem charFunFromW_def (α β : Fin 2) (W : PotentialL2) (μ : ℂ) :
    charFunFromW α β W μ =
      match α, β with
      | 0, 0 => unperturbedCharFun 0 0 μ +
          ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosDiffSqrt t μ
      | 0, 1 => unperturbedCharFun 0 1 μ +
          ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ
      | 1, 0 => unperturbedCharFun 1 0 μ +
          ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ
      | 1, 1 => unperturbedCharFun 1 1 μ +
          ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosSqrt t μ := by rfl

@[simp, grind =] theorem charFunFromW_zero_zero (W : PotentialL2) (μ : ℂ) :
    charFunFromW 0 0 W μ = unperturbedCharFun 0 0 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosDiffSqrt t μ := by rfl

@[simp, grind =] theorem charFunFromW_zero_one (W : PotentialL2) (μ : ℂ) :
    charFunFromW 0 1 W μ = unperturbedCharFun 0 1 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ := by rfl

@[simp, grind =] theorem charFunFromW_one_zero (W : PotentialL2) (μ : ℂ) :
    charFunFromW 1 0 W μ = unperturbedCharFun 1 0 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ := by rfl

@[simp, grind =] theorem charFunFromW_one_one (W : PotentialL2) (μ : ℂ) :
    charFunFromW 1 1 W μ = unperturbedCharFun 1 1 μ +
      ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosSqrt t μ := by rfl

/-- For the zero kernel $W = 0$, `charFunFromW α β 0 μ` reduces to `unperturbedCharFun α β μ`. -/
@[simp] theorem charFunFromW_zero (α β : Fin 2) (μ : ℂ) :
    charFunFromW α β 0 μ = unperturbedCharFun α β μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [charFunFromW_zero_zero, integral_potentialL2_zero_mul h0 hpi, add_zero]
  · rw [charFunFromW_zero_one, integral_potentialL2_zero_mul h0 hpi, add_zero]
  · rw [charFunFromW_one_zero, integral_potentialL2_zero_mul h0 hpi, add_zero]
  · rw [charFunFromW_one_one, integral_potentialL2_zero_mul h0 hpi, add_zero]

/-- Difference of two `charFunFromW` values equals the perturbation of `W₁ - W₂`. -/
theorem charFunFromW_sub_eq (α β : Fin 2) (W₁ W₂ : PotentialL2) (μ : ℂ) :
    charFunFromW α β W₁ μ - charFunFromW α β W₂ μ =
      charFunFromW α β (W₁ - W₂) μ - unperturbedCharFun α β μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hsub : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc (0 : ℝ) Real.pi) →
      (∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t * g t) -
        (∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t * g t) =
        ∫ t in (0 : ℝ)..Real.pi, ((W₁ - W₂ : PotentialL2) : ℝ → ℂ) t * g t := by
    intro g hg
    rw [sub_eq_add_neg, ← integral_potentialL2_neg_mul W₂ h0 hpi g,
      ← integral_potentialL2_add_mul W₁ (-W₂) h0 hpi hg, sub_eq_add_neg]
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [charFunFromW_zero_zero]; rw [add_sub_add_left_eq_sub, hsub]
    · ring
    · exact (continuous_uncurry_cosDiffSqrt.comp (Continuous.prodMk_left μ)).continuousOn
  · simp only [charFunFromW_zero_one]; rw [add_sub_add_left_eq_sub, hsub]
    · ring
    · exact (continuous_uncurry_sincSqrt.comp (Continuous.prodMk_left μ)).continuousOn
  · simp only [charFunFromW_one_zero]; rw [add_sub_add_left_eq_sub, hsub]
    · ring
    · exact (continuous_uncurry_sincSqrt.comp (Continuous.prodMk_left μ)).continuousOn
  · simp only [charFunFromW_one_one]; rw [add_sub_add_left_eq_sub, hsub]
    · ring
    · exact (continuous_uncurry_cosSqrt.comp (Continuous.prodMk_left μ)).continuousOn

private lemma differentiable_parametric_pi (W : PotentialL2)
    {K dK : ℝ → ℂ → ℂ} (hK : Continuous (fun p : ℝ × ℂ ↦ K p.1 p.2))
    (hdK : Continuous (fun p : ℝ × ℂ ↦ dK p.1 p.2))
    (hderiv : ∀ t : ℝ, ∀ μ : ℂ, HasDerivAt (K t) (dK t μ) μ) :
    Differentiable ℂ (fun μ : ℂ ↦ ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * K t μ) := by
  intro μ₀
  let F : ℂ → ℝ → ℂ := fun μ t ↦ (W : ℝ → ℂ) t * K t μ
  let F' : ℂ → ℝ → ℂ := fun μ t ↦ (W : ℝ → ℂ) t * dK t μ
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall μ₀ 1)).exists_bound_of_continuousOn
    hdK.continuousOn
  have hW := intervalIntegrable_potentialL2_pi W
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) (volume.restrict (Ι 0 Real.pi)) :=
    Eventually.of_forall fun μ ↦ (intervalIntegrable_iff.mp
      (hW.mul_continuousOn (hK.comp (Continuous.prodMk_left μ)).continuousOn)).aestronglyMeasurable
  have hF_int := hW.mul_continuousOn (hK.comp (Continuous.prodMk_left μ₀)).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' μ₀) (volume.restrict (Ι 0 Real.pi)) :=
    (intervalIntegrable_iff.mp
      (hW.mul_continuousOn (hdK.comp (Continuous.prodMk_left μ₀)).continuousOn)
      ).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) Real.pi → ∀ μ ∈ Metric.closedBall μ₀ 1,
      ‖F' μ t‖ ≤ M * ‖(W : ℝ → ℂ) t‖ :=
    ae_of_all _ fun t ht μ hμ ↦ by
      calc ‖F' μ t‖ = ‖(W : ℝ → ℂ) t‖ * ‖dK t μ‖ := norm_mul _ _
        _ ≤ ‖(W : ℝ → ℂ) t‖ * M :=
            mul_le_mul_of_nonneg_left (hM (t, μ) ⟨Ioc_subset_Icc_self ht, hμ⟩) (norm_nonneg _)
        _ = M * ‖(W : ℝ → ℂ) t‖ := mul_comm _ _
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) Real.pi → ∀ μ ∈ Metric.closedBall μ₀ 1,
      HasDerivAt (fun z ↦ F z t) (F' μ t) μ :=
    ae_of_all _ fun t _ μ _ ↦ (hderiv t μ).const_mul ((W : ℝ → ℂ) t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds μ₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (hW.norm.const_mul M) h_diff).2.differentiableAt

/-- For every `α, β : Fin 2` and `W : PotentialL2`, `charFunFromW α β W` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_charFunFromW (α β : Fin 2) (W : PotentialL2) :
    Differentiable ℂ (charFunFromW α β W) := by
  have hd_cosDiff : Differentiable ℂ
      (fun μ : ℂ ↦ ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosDiffSqrt t μ) := by
    have hd1 := contDiff_cosDiffSqrt_one.continuous_deriv (by simp)
    have hC : Continuous (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    refine differentiable_parametric_pi W
      (dK := fun t μ ↦ (t : ℂ) ^ 2 * (deriv (cosDiffSqrt 1) ((t : ℂ) ^ 2 * μ) * (t : ℂ) ^ 2))
      continuous_uncurry_cosDiffSqrt
      ((hC.pow 2).mul ((hd1.comp ((hC.pow 2).mul continuous_snd)).mul (hC.pow 2))) fun t μ ↦ ?_
    rw [funext (cosDiffSqrt_eq_unit t)]
    exact ((contDiff_cosDiffSqrt_one.differentiable (by simp)).differentiableAt.hasDerivAt.comp μ
      (by simpa using (hasDerivAt_id μ).const_mul ((t : ℂ) ^ 2))).const_mul ((t : ℂ) ^ 2)
  have hd_sinc : Differentiable ℂ
      (fun μ : ℂ ↦ ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * sincSqrt t μ) := by
    have hd1 := contDiff_sincSqrt_one.continuous_deriv (by simp)
    have hC : Continuous (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    refine differentiable_parametric_pi W
      (dK := fun t μ ↦ (t : ℂ) * (deriv (sincSqrt 1) ((t : ℂ) ^ 2 * μ) * (t : ℂ) ^ 2))
      continuous_uncurry_sincSqrt
      (hC.mul ((hd1.comp ((hC.pow 2).mul continuous_snd)).mul (hC.pow 2))) fun t μ ↦ ?_
    rw [funext (sincSqrt_eq_unit t)]
    exact ((contDiff_sincSqrt_one.differentiable (by simp)).differentiableAt.hasDerivAt.comp μ
      (by simpa using (hasDerivAt_id μ).const_mul ((t : ℂ) ^ 2))).const_mul (t : ℂ)
  have hd_cos : Differentiable ℂ
      (fun μ : ℂ ↦ ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * cosSqrt t μ) := by
    have hd1 := contDiff_cosSqrt_one.continuous_deriv (by simp)
    have hC : Continuous (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    refine differentiable_parametric_pi W
      (dK := fun t μ ↦ deriv (cosSqrt 1) ((t : ℂ) ^ 2 * μ) * (t : ℂ) ^ 2)
      continuous_uncurry_cosSqrt
      ((hd1.comp ((hC.pow 2).mul continuous_snd)).mul (hC.pow 2)) fun t μ ↦ ?_
    rw [funext (cosSqrt_eq_unit t)]
    exact (contDiff_cosSqrt_one.differentiable (by simp)).differentiableAt.hasDerivAt.comp μ
      (by simpa using (hasDerivAt_id μ).const_mul ((t : ℂ) ^ 2))
  fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact (differentiable_unperturbedCharFun 0 0).add hd_cosDiff
  · exact (differentiable_unperturbedCharFun 0 1).add hd_sinc
  · exact (differentiable_unperturbedCharFun 1 0).add hd_sinc
  · exact (differentiable_unperturbedCharFun 1 1).add hd_cos

/-- Trigonometric representation of `unperturbedCharFun α β (ρ ^ 2)` for `ρ ≠ 0`. -/
theorem unperturbedCharFun_sq_of_ne_zero (α β : Fin 2) {ρ : ℂ} (hρ : ρ ≠ 0) :
    unperturbedCharFun α β (ρ ^ 2) =
      (-1 : ℂ) ^ ((α : ℕ) * (1 - (β : ℕ))) * trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ) /
        ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have h := charFun_sq_of_ne_zero 0 0 α β hρ
  rw [charFun_zero_potential h0, integral_potentialL2_zero_mul h0 h0,
    integral_potentialL2_zero_mul h0 hpi] at h
  simpa using h

/-- Representation of `charFunFromW α β W (ρ ^ 2)` for `ρ ≠ 0` under the `(0, 0)` zero-mean
condition `\eqref{Delta}`. -/
theorem charFunFromW_sq_of_ne_zero (α β : Fin 2) (W : PotentialL2)
    (hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0)
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    charFunFromW α β W (ρ ^ 2) = unperturbedCharFun α β (ρ ^ 2) +
      ρ ^ ((α : ℤ) + (β : ℤ) - 2) *
        ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t *
          trigMode (modeComplDiff α β) ((t : ℂ) * ρ) := by
  have hW := intervalIntegrable_potentialL2_pi W
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [charFunFromW_zero_zero, modeComplDiff_zero_zero]
    have hcos : (fun t : ℝ ↦ (W : ℝ → ℂ) t * cosDiffSqrt t (ρ ^ 2)) =
        fun t : ℝ ↦ ((W : ℝ → ℂ) t * trigMode 1 ((t : ℂ) * ρ) - (W : ℝ → ℂ) t) / ρ ^ 2 := by
      ext t; rw [cosDiffSqrt_sq_of_ne_zero t hρ, trigMode_one]; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (W : ℝ → ℂ) t * trigMode 1 ((t : ℂ) * ρ))
        volume 0 Real.pi :=
      hW.mul_continuousOn ((continuous_trigMode 1).comp
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    rw [hcos, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hW,
      hW0 rfl rfl, sub_zero]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, zero_sub, zpow_neg, zpow_two, div_eq_mul_inv]
    ring
  · rw [charFunFromW_zero_one, modeComplDiff_zero_one]
    have hsinc : (fun t : ℝ ↦ (W : ℝ → ℂ) t * sincSqrt t (ρ ^ 2)) =
        fun t : ℝ ↦ ((W : ℝ → ℂ) t * trigMode 0 ((t : ℂ) * ρ)) / ρ := by
      ext t; rw [sincSqrt_sq_of_ne_zero hρ t, trigMode_zero, mul_div_assoc]
    rw [hsinc, intervalIntegral.integral_div]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
      show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one, div_eq_mul_inv]
    ring
  · rw [charFunFromW_one_zero, modeComplDiff_one_zero]
    have hsinc : (fun t : ℝ ↦ (W : ℝ → ℂ) t * sincSqrt t (ρ ^ 2)) =
        fun t : ℝ ↦ ((W : ℝ → ℂ) t * trigMode 0 ((t : ℂ) * ρ)) / ρ := by
      ext t; rw [sincSqrt_sq_of_ne_zero hρ t, trigMode_zero, mul_div_assoc]
    rw [hsinc, intervalIntegral.integral_div]
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, add_zero,
      show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one, div_eq_mul_inv]
    ring
  · rw [charFunFromW_one_one, modeComplDiff_one_one]
    have hcos : (fun t : ℝ ↦ (W : ℝ → ℂ) t * cosSqrt t (ρ ^ 2)) =
        fun t : ℝ ↦ (W : ℝ → ℂ) t * trigMode 1 ((t : ℂ) * ρ) := by
      ext t; rw [cosSqrt_sq, trigMode_one]
    rw [hcos]
    simp only [Fin.val_one, Nat.cast_one, show (1 : ℤ) + 1 - 2 = 0 by norm_num, zpow_zero, one_mul]

/-! ### 3. Folded kernel `kernelW` and representation `\eqref{Delta}` -/

private noncomputable def kernelPiece1 (q : PotentialL2) (a : ℝ) : ℝ → ℂ :=
  (Ioo 0 a).indicator ((Ioo 0 Real.pi).indicator (q : ℝ → ℂ))

private noncomputable def kernelPiece2 (q : PotentialL2) (a : ℝ) : ℝ → ℂ :=
  (Ioo a Real.pi).indicator ((Ioo 0 Real.pi).indicator (q : ℝ → ℂ))

private def kernelSigns (α β : Fin 2) : ℂ × ℂ × ℂ × ℂ :=
  match α, β with
  | 0, 0 => (1, -1, 1, -1)
  | 0, 1 => (-1, 1, 1, 1)
  | 1, 0 => (-1, -1, 1, -1)
  | 1, 1 => (-1, -1, -1, -1)

private lemma memLp_comp_sub_left {f : ℝ → ℂ} (hf : MemLp f 2 volume) (c : ℝ) :
    MemLp (fun s : ℝ ↦ f (c - s)) 2 volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume c)

private lemma memLp_comp_add_right {f : ℝ → ℂ} (hf : MemLp f 2 volume) (c : ℝ) :
    MemLp (fun s : ℝ ↦ f (s + c)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume c)

private lemma memLp_kernelPiece1 (q : PotentialL2) (a : ℝ) : MemLp (kernelPiece1 q a) 2 volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (memLp_potentialL2 q)).indicator measurableSet_Ioo.nullMeasurableSet

private lemma memLp_kernelPiece2 (q : PotentialL2) (a : ℝ) : MemLp (kernelPiece2 q a) 2 volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (memLp_potentialL2 q)).indicator measurableSet_Ioo.nullMeasurableSet

private noncomputable def kernelPreF (q : PotentialL2) (a : ℝ) (α β : Fin 2) (s : ℝ) : ℂ :=
  let (c₁, c₂, c₃, c₄) := kernelSigns α β
  (1 / 2 : ℂ) * (c₁ * kernelPiece1 q a (Real.pi - a - s) +
    c₂ * kernelPiece1 q a (s + (a - Real.pi)) +
    c₃ * kernelPiece2 q a (s + (Real.pi - a)) +
    c₄ * kernelPiece2 q a (a + Real.pi - s))

private noncomputable def kernelRawW (q : PotentialL2) (a : ℝ) (α β : Fin 2) (s : ℝ) : ℂ :=
  kernelPreF q a α β s + (if α = β then (1 : ℂ) else -1) * kernelPreF q a α β (-s)

private lemma memLp_kernelPreF (q : PotentialL2) (a : ℝ) (α β : Fin 2) :
    MemLp (kernelPreF q a α β) 2 volume :=
  (((((memLp_comp_sub_left (memLp_kernelPiece1 q a) (Real.pi - a)).const_mul _).add
      ((memLp_comp_add_right (memLp_kernelPiece1 q a) (a - Real.pi)).const_mul _)).add
      ((memLp_comp_add_right (memLp_kernelPiece2 q a) (Real.pi - a)).const_mul _)).add
      ((memLp_comp_sub_left (memLp_kernelPiece2 q a) (a + Real.pi)).const_mul _)).const_mul _

private lemma memLp_kernelRawW (q : PotentialL2) (a : ℝ) (α β : Fin 2) :
    MemLp (kernelRawW q a α β) 2 volume :=
  (memLp_kernelPreF q a α β).add
    (((memLp_kernelPreF q a α β).comp_measurePreserving
      (Measure.measurePreserving_neg volume)).const_mul _)

/-- Folded characteristic-function kernel $W \in L_2(0, \pi; \mathbb{C})$ from `\eqref{Delta}`
obtained by translating and folding $q|_{(0, a)}$ and $q|_{(a, \pi)}$ across $0$. -/
noncomputable def kernelW (q : PotentialL2) (a : ℝ) (α β : Fin 2) : PotentialL2 :=
  potentialL2OfMemLp (kernelRawW q a α β)
    ((memLp_kernelRawW q a α β).restrict (Ioo 0 Real.pi))

private lemma intervalIntegrable_mul_of_memLp {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : Continuous g) (u v : ℝ) : IntervalIntegrable (fun t ↦ f t * g t) volume u v := by
  have hfin : IsFiniteMeasure (volume.restrict (Ι u v)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  exact (intervalIntegrable_iff.mpr
    ((hf.mono_measure Measure.restrict_le_self).integrable one_le_two)).mul_continuousOn
      hg.continuousOn

private lemma integral_Ioo_indicator_eq_of_subset {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : Continuous g) {u u₀ v₀ v : ℝ} (hu : u ≤ u₀) (huv₀ : u₀ ≤ v₀) (hv : v₀ ≤ v)
    (hsupp : ∀ t, t ∉ Ioo u₀ v₀ → f t = 0) :
    (∫ t in u..v, f t * g t) = ∫ t in u₀..v₀, f t * g t := by
  have hfg := intervalIntegrable_mul_of_memLp hf hg u v
  obtain ⟨h1, h23⟩ := intervalIntegrable_split hu (huv₀.trans hv) hfg
  obtain ⟨h2, h3⟩ := intervalIntegrable_split huv₀ hv h23
  have hz1 : (∫ t in u..u₀, f t * g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := u) (b := u₀) (μ := volume) (E := ℂ)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hu] at ht; rw [hsupp t (fun hm ↦ not_lt.mpr ht.2 hm.1), zero_mul]
  have hz3 : (∫ t in v₀..v, f t * g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := v₀) (b := v) (μ := volume) (E := ℂ)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hv] at ht; rw [hsupp t (fun hm ↦ lt_asymm ht.1 hm.2), zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h23,
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3, hz1, hz3, zero_add, add_zero]

private lemma integral_kernelPiece1_mul (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    {u v : ℝ} (hu : u ≤ 0) (hv : a ≤ v) {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ t in u..v, kernelPiece1 q a t * g t) = ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g t := by
  rw [integral_Ioo_indicator_eq_of_subset (memLp_kernelPiece1 q a) hg hu ha.1 hv
    (fun t ht ↦ Set.indicator_of_notMem ht _)]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff]
  filter_upwards [hne] with t hta hm
  rw [uIoc_of_le ha.1] at hm
  have ht0a : t ∈ Ioo 0 a := ⟨hm.1, lt_of_le_of_ne hm.2 hta⟩
  have ht0pi : t ∈ Ioo 0 Real.pi := ⟨ht0a.1, lt_of_lt_of_le ht0a.2 ha.2⟩
  rw [kernelPiece1, Set.indicator_of_mem ht0a, Set.indicator_of_mem ht0pi]

private lemma integral_kernelPiece2_mul (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    {u v : ℝ} (hu : u ≤ a) (hv : Real.pi ≤ v) {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ t in u..v, kernelPiece2 q a t * g t) =
      ∫ t in a..Real.pi, (q : ℝ → ℂ) t * g t := by
  rw [integral_Ioo_indicator_eq_of_subset (memLp_kernelPiece2 q a) hg hu ha.2 hv
    (fun t ht ↦ Set.indicator_of_notMem ht _)]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ Real.pi := by simp [ae_iff]
  filter_upwards [hne] with t htpi hm
  rw [uIoc_of_le ha.2] at hm
  have htapi : t ∈ Ioo a Real.pi := ⟨hm.1, lt_of_le_of_ne hm.2 htpi⟩
  have ht0pi : t ∈ Ioo 0 Real.pi := ⟨lt_of_le_of_lt ha.1 htapi.1, htapi.2⟩
  rw [kernelPiece2, Set.indicator_of_mem htapi, Set.indicator_of_mem ht0pi]

private lemma coeFn_kernelW_ae (q : PotentialL2) (a : ℝ) (α β : Fin 2) :
    (kernelW q a α β : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      kernelRawW q a α β :=
  coeFn_potentialL2OfMemLp_ae (kernelRawW q a α β)
    ((memLp_kernelRawW q a α β).restrict (Ioo 0 Real.pi))

private lemma integral_kernelW_mul_of_sym (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) {g : ℝ → ℂ} (hg : Continuous g)
    (hgsym : ∀ s : ℝ, g (-s) = (if α = β then (1 : ℂ) else -1) * g s) :
    (∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t * g t) =
      (1 / 2 : ℂ) *
        ((kernelSigns α β).1 * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g (Real.pi - a - t)) +
         (kernelSigns α β).2.1 * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g (t + Real.pi - a)) +
         (kernelSigns α β).2.2.1 * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * g (t + a - Real.pi)) +
         (kernelSigns α β).2.2.2 * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * g (a + Real.pi - t))) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hfold : (∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t * g t) =
      ∫ s in (-Real.pi)..Real.pi, kernelPreF q a α β s * g s := by
    have hcongr : (∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t * g t) =
        ∫ s in (0 : ℝ)..Real.pi, kernelRawW q a α β s * g s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_kernelW_ae q a α β) h0 hpi] with t ht hm
      rw [ht hm]
    have hF_int := intervalIntegrable_mul_of_memLp (memLp_kernelPreF q a α β) hg
      (-Real.pi) Real.pi
    obtain ⟨hL, hR⟩ := intervalIntegrable_split (by linarith [Real.pi_pos]) Real.pi_pos.le hF_int
    have hneg_sub : (∫ s in (-Real.pi)..0, kernelPreF q a α β s * g s) =
        ∫ s in (0 : ℝ)..Real.pi,
          ((if α = β then (1 : ℂ) else -1) * kernelPreF q a α β (-s)) * g s := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun s : ℝ ↦ kernelPreF q a α β (-s) * g (-s)) (a := -Real.pi) (b := 0)
      simp only [neg_neg, neg_zero] at hsub
      rw [hsub]; refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hgsym s]; ring
    have hi2' : IntervalIntegrable
        (fun s ↦ (if α = β then (1 : ℂ) else -1) * kernelPreF q a α β (-s) * g s)
        volume 0 Real.pi := by
      simpa only [mul_assoc, Function.comp_def] using
        (intervalIntegrable_mul_of_memLp ((memLp_kernelPreF q a α β).comp_measurePreserving
          (Measure.measurePreserving_neg volume)) hg 0 Real.pi).const_mul
          (if α = β then (1 : ℂ) else -1)
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hL hR, hneg_sub,
      ← intervalIntegral.integral_add hi2' hR]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [kernelRawW]; ring
  rw [hfold]
  have h1 := memLp_kernelPiece1 q a; have h2 := memLp_kernelPiece2 q a
  have hi1a := (intervalIntegrable_mul_of_memLp (memLp_comp_sub_left h1 (Real.pi - a))
    hg (-Real.pi) Real.pi).const_mul (kernelSigns α β).1
  have hi1b := (intervalIntegrable_mul_of_memLp (memLp_comp_add_right h1 (a - Real.pi))
    hg (-Real.pi) Real.pi).const_mul (kernelSigns α β).2.1
  have hi2a := (intervalIntegrable_mul_of_memLp (memLp_comp_add_right h2 (Real.pi - a))
    hg (-Real.pi) Real.pi).const_mul (kernelSigns α β).2.2.1
  have hi2b := (intervalIntegrable_mul_of_memLp (memLp_comp_sub_left h2 (a + Real.pi))
    hg (-Real.pi) Real.pi).const_mul (kernelSigns α β).2.2.2
  have hpre : (fun s : ℝ ↦ kernelPreF q a α β s * g s) = fun s : ℝ ↦ (1 / 2 : ℂ) *
      (((kernelSigns α β).1 * (kernelPiece1 q a (Real.pi - a - s) * g s) +
        (kernelSigns α β).2.1 * (kernelPiece1 q a (s + (a - Real.pi)) * g s)) +
       ((kernelSigns α β).2.2.1 * (kernelPiece2 q a (s + (Real.pi - a)) * g s) +
        (kernelSigns α β).2.2.2 * (kernelPiece2 q a (a + Real.pi - s) * g s))) := by
    ext s; dsimp [kernelPreF]; ring
  rw [hpre, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1a.add hi1b) (hi2a.add hi2b),
    intervalIntegral.integral_add hi1a hi1b, intervalIntegral.integral_add hi2a hi2b,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have he1a : (∫ s in (-Real.pi)..Real.pi, kernelPiece1 q a (Real.pi - a - s) * g s) =
      ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g (Real.pi - a - t) := by
    rw [show (fun s : ℝ ↦ kernelPiece1 q a (Real.pi - a - s) * g s) =
        fun s : ℝ ↦ kernelPiece1 q a (Real.pi - a - s) * g (Real.pi - a - (Real.pi - a - s)) from
        funext fun s ↦ by rw [sub_sub_cancel],
      intervalIntegral.integral_comp_sub_left
        (fun t ↦ kernelPiece1 q a t * g (Real.pi - a - t)) (Real.pi - a)]
    exact integral_kernelPiece1_mul q ha (by linarith [ha.1]) (by linarith [ha.2])
      (hg.comp (continuous_const.sub continuous_id))
  have he1b : (∫ s in (-Real.pi)..Real.pi, kernelPiece1 q a (s + (a - Real.pi)) * g s) =
      ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g (t + Real.pi - a) := by
    rw [show (fun s : ℝ ↦ kernelPiece1 q a (s + (a - Real.pi)) * g s) =
        fun s : ℝ ↦ kernelPiece1 q a (s + (a - Real.pi)) *
          g ((s + (a - Real.pi)) + Real.pi - a) from funext fun s ↦ by congr 2; ring,
      intervalIntegral.integral_comp_add_right
        (fun t ↦ kernelPiece1 q a t * g (t + Real.pi - a)) (a - Real.pi)]
    exact integral_kernelPiece1_mul q ha (by linarith [Real.pi_pos, ha.2])
      (by linarith [Real.pi_pos])
      (hg.comp ((continuous_id.add continuous_const).sub continuous_const))
  have he2a : (∫ s in (-Real.pi)..Real.pi, kernelPiece2 q a (s + (Real.pi - a)) * g s) =
      ∫ t in a..Real.pi, (q : ℝ → ℂ) t * g (t + a - Real.pi) := by
    rw [show (fun s : ℝ ↦ kernelPiece2 q a (s + (Real.pi - a)) * g s) =
        fun s : ℝ ↦ kernelPiece2 q a (s + (Real.pi - a)) *
          g ((s + (Real.pi - a)) + a - Real.pi) from funext fun s ↦ by congr 2; ring,
      intervalIntegral.integral_comp_add_right
        (fun t ↦ kernelPiece2 q a t * g (t + a - Real.pi)) (Real.pi - a)]
    exact integral_kernelPiece2_mul q ha (by linarith [ha.1]) (by linarith [ha.2])
      (hg.comp ((continuous_id.add continuous_const).sub continuous_const))
  have he2b : (∫ s in (-Real.pi)..Real.pi, kernelPiece2 q a (a + Real.pi - s) * g s) =
      ∫ t in a..Real.pi, (q : ℝ → ℂ) t * g (a + Real.pi - t) := by
    rw [show (fun s : ℝ ↦ kernelPiece2 q a (a + Real.pi - s) * g s) =
        fun s : ℝ ↦ kernelPiece2 q a (a + Real.pi - s) * g (a + Real.pi - (a + Real.pi - s)) from
        funext fun s ↦ by rw [sub_sub_cancel],
      intervalIntegral.integral_comp_sub_left
        (fun t ↦ kernelPiece2 q a t * g (a + Real.pi - t)) (a + Real.pi)]
    exact integral_kernelPiece2_mul q ha (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos, ha.1]) (hg.comp (continuous_const.sub continuous_id))
  rw [he1a, he1b, he2a, he2b]; ring

/-- For $(\alpha, \beta) = (0, 0)$ and $a \in [0, \pi]$, the folded kernel `kernelW q a 0 0` has
vanishing integral over $(0, \pi)$. -/
theorem integral_kernelW_eq_zero {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (q : PotentialL2) :
    (∫ t in (0 : ℝ)..Real.pi, (kernelW q a 0 0 : ℝ → ℂ) t) = 0 := by
  have h := integral_kernelW_mul_of_sym q ha 0 0 (g := fun _ ↦ (1 : ℂ)) continuous_const
    fun _ ↦ by simp
  simp only [mul_one, kernelSigns] at h
  rw [h]; ring

private lemma trig_fold_integrands (a : ℝ) (α β : Fin 2) (ρ : ℂ) :
    (∀ t : ℝ, (-1 : ℂ) ^ (α : ℕ) * trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ) *
        trigMode α ((t : ℂ) * ρ) =
      (1 / 2 : ℂ) * ((kernelSigns α β).1 *
          trigMode (modeComplDiff α β) (((Real.pi - a - t : ℝ) : ℂ) * ρ) +
        (kernelSigns α β).2.1 *
          trigMode (modeComplDiff α β) (((t + Real.pi - a : ℝ) : ℂ) * ρ))) ∧
    (∀ t : ℝ, (-1 : ℂ) ^ (α : ℕ) * trigMode α ((a : ℂ) * ρ) *
        trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ) =
      (1 / 2 : ℂ) * ((kernelSigns α β).2.2.1 *
          trigMode (modeComplDiff α β) (((t + a - Real.pi : ℝ) : ℂ) * ρ) +
        (kernelSigns α β).2.2.2 *
          trigMode (modeComplDiff α β) (((a + Real.pi - t : ℝ) : ℂ) * ρ))) := by
  constructor <;> intro t <;> rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      trigMode_zero, trigMode_one, modeComplDiff_zero_zero, modeComplDiff_zero_one,
      modeComplDiff_one_zero, modeComplDiff_one_one, kernelSigns] <;>
    push_cast
  · rw [show ((Real.pi : ℂ) - a - t) * ρ = (Real.pi - a) * ρ - t * ρ by ring,
      show (t + (Real.pi : ℂ) - a) * ρ = (Real.pi - a) * ρ + t * ρ by ring,
      Complex.cos_sub, Complex.cos_add]; ring
  · rw [show ((Real.pi : ℂ) - a - t) * ρ = (Real.pi - a) * ρ - t * ρ by ring,
      show (t + (Real.pi : ℂ) - a) * ρ = (Real.pi - a) * ρ + t * ρ by ring,
      Complex.sin_sub, Complex.sin_add]; ring
  · rw [show ((Real.pi : ℂ) - a - t) * ρ = (Real.pi - a) * ρ - t * ρ by ring,
      show (t + (Real.pi : ℂ) - a) * ρ = (Real.pi - a) * ρ + t * ρ by ring,
      Complex.sin_sub, Complex.sin_add]; ring
  · rw [show ((Real.pi : ℂ) - a - t) * ρ = (Real.pi - a) * ρ - t * ρ by ring,
      show (t + (Real.pi : ℂ) - a) * ρ = (Real.pi - a) * ρ + t * ρ by ring,
      Complex.cos_sub, Complex.cos_add]; ring
  · rw [show (t + a - (Real.pi : ℂ)) * ρ = a * ρ - (Real.pi - t) * ρ by ring,
      show (a + (Real.pi : ℂ) - t) * ρ = a * ρ + (Real.pi - t) * ρ by ring,
      Complex.cos_sub, Complex.cos_add]; ring
  · rw [show (t + a - (Real.pi : ℂ)) * ρ = a * ρ - (Real.pi - t) * ρ by ring,
      show (a + (Real.pi : ℂ) - t) * ρ = a * ρ + (Real.pi - t) * ρ by ring,
      Complex.sin_sub, Complex.sin_add]; ring
  · rw [show (t + a - (Real.pi : ℂ)) * ρ = a * ρ - (Real.pi - t) * ρ by ring,
      show (a + (Real.pi : ℂ) - t) * ρ = a * ρ + (Real.pi - t) * ρ by ring,
      Complex.sin_sub, Complex.sin_add]; ring
  · rw [show (t + a - (Real.pi : ℂ)) * ρ = a * ρ - (Real.pi - t) * ρ by ring,
      show (a + (Real.pi : ℂ) - t) * ρ = a * ρ + (Real.pi - t) * ρ by ring,
      Complex.cos_sub, Complex.cos_add]; ring

private lemma integral_kernelW_trigMode_complDiff (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) (ρ : ℂ) :
    (∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t *
        trigMode (modeComplDiff α β) ((t : ℂ) * ρ)) =
      (-1 : ℂ) ^ (α : ℕ) *
        (trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ) *
            (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ)) +
          trigMode α ((a : ℂ) * ρ) *
            (∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ))) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hsym := integral_kernelW_mul_of_sym q ha α β
    (g := fun s : ℝ ↦ trigMode (modeComplDiff α β) ((s : ℂ) * ρ)) (by fun_prop) fun s ↦ by
      fin_cases α <;> fin_cases β <;> simp [neg_mul]
  obtain ⟨hF1, hF2⟩ := trig_fold_integrands a α β ρ
  have hq0a := intervalIntegrable_potentialL2 q h0 ha
  have hqapi := intervalIntegrable_potentialL2 q ha hpi
  have hi_cont : ∀ g : ℝ → ℝ, Continuous g →
      Continuous (fun t : ℝ ↦ trigMode (modeComplDiff α β) (((g t : ℝ) : ℂ) * ρ)) :=
    fun g hg ↦ (continuous_trigMode _).comp
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  have hL : (-1 : ℂ) ^ (α : ℕ) * trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ) *
      (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ)) =
      (1 / 2 : ℂ) * ((kernelSigns α β).1 *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t *
            trigMode (modeComplDiff α β) (((Real.pi - a - t : ℝ) : ℂ) * ρ)) +
        (kernelSigns α β).2.1 *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t *
            trigMode (modeComplDiff α β) (((t + Real.pi - a : ℝ) : ℂ) * ρ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((hq0a.mul_continuousOn (hi_cont _ (by fun_prop)).continuousOn).const_mul _)
        ((hq0a.mul_continuousOn (hi_cont _ (by fun_prop)).continuousOn).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    linear_combination ((q : ℝ → ℂ) t) * hF1 t
  have hR : (-1 : ℂ) ^ (α : ℕ) * trigMode α ((a : ℂ) * ρ) *
      (∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ)) =
      (1 / 2 : ℂ) * ((kernelSigns α β).2.2.1 *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t *
            trigMode (modeComplDiff α β) (((t + a - Real.pi : ℝ) : ℂ) * ρ)) +
        (kernelSigns α β).2.2.2 *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t *
            trigMode (modeComplDiff α β) (((a + Real.pi - t : ℝ) : ℂ) * ρ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((hqapi.mul_continuousOn (hi_cont _ (by fun_prop)).continuousOn).const_mul _)
        ((hqapi.mul_continuousOn (hi_cont _ (by fun_prop)).continuousOn).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    linear_combination ((q : ℝ → ℂ) t) * hF2 t
  rw [hsym, show ∀ w x y z : ℂ, (1 / 2 : ℂ) * (w + x + y + z) =
    (1 / 2 : ℂ) * (w + x) + (1 / 2 : ℂ) * (y + z) from fun _ _ _ _ ↦ by ring,
    ← hL, ← hR]; ring

/-- Kernel representation `\eqref{Delta}`: for every $a \in [0, \pi]$, `charFun q a α β`
coincides identically on $\mathbb{C}$ with `charFunFromW α β (kernelW q a α β)`. -/
theorem charFun_eq_charFunFromW (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) (μ : ℂ) :
    charFun q a α β μ = charFunFromW α β (kernelW q a α β) μ := by
  have hsq : ∀ {ρ : ℂ}, ρ ≠ 0 →
      charFun q a α β (ρ ^ 2) = charFunFromW α β (kernelW q a α β) (ρ ^ 2) := by
    intro ρ hρ
    rw [charFun_sq_of_ne_zero q a α β hρ,
      charFunFromW_sq_of_ne_zero α β (kernelW q a α β)
        (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q) hρ,
      ← unperturbedCharFun_sq_of_ne_zero α β hρ,
      integral_kernelW_trigMode_complDiff q ha α β ρ]
    have hpow : ρ ^ ((α : ℤ) + (β : ℤ) - 2) =
        (ρ ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)))⁻¹ := by
      rw [← zpow_neg]; congr 1; ring
    rw [hpow]; ring
  by_cases hμ : μ = 0
  · subst hμ
    let u : ℕ → ℂ := fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ)⁻¹ ^ 2
    have hu_eq : ∀ k : ℕ, charFun q a α β (u k) =
        charFunFromW α β (kernelW q a α β) (u k) := fun k ↦
      hsq (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k))
    have htu_r : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have htu : Tendsto u atTop (𝓝 0) := by
      simpa only [u, Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        ((Complex.continuous_ofReal.tendsto 0).comp htu_r).pow 2
    exact tendsto_nhds_unique
      (((differentiable_charFun q ha α β).continuous.tendsto 0).comp htu)
      ((((differentiable_charFunFromW α β (kernelW q a α β)).continuous.tendsto 0).comp htu).congr
        fun k ↦ (hu_eq k).symm)
  · let ρ : ℂ := Complex.exp (Complex.log μ / 2)
    have hρ2 : ρ ^ 2 = μ := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by
        push_cast; ring, Complex.exp_log hμ]
    rw [← hρ2]; exact hsq (Complex.exp_ne_zero _)

/-! ### 4. Evaluations at $z_n^2$ and active Fourier relation `\eqref{main relation}` -/

private lemma trigMode_modeDiff_pi_asympNode (α β : Fin 2) (n : ℕ+) :
    trigMode (modeDiff α β) ((Real.pi : ℂ) * (asympNode α β n : ℂ)) = 0 := by
  let k : ℕ := (n : ℕ) - 1
  have hnk : (n : ℕ) = k + 1 := (Nat.sub_add_cancel n.pos).symm
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [modeDiff_zero_zero, asympNode_zero_zero, trigMode_zero, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin, mul_comm, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  · rw [modeDiff_zero_one, asympNode_zero_one, trigMode_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos]
    have harg : Real.pi * (((n : ℕ) : ℝ) - 1 / 2) = Real.pi / 2 + (k : ℝ) * Real.pi := by
      rw [hnk]; push_cast; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
  · rw [modeDiff_one_zero, asympNode_one_zero, trigMode_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos]
    have harg : Real.pi * (((n : ℕ) : ℝ) - 1 / 2) = Real.pi / 2 + (k : ℝ) * Real.pi := by
      rw [hnk]; push_cast; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
  · rw [modeDiff_one_one, asympNode_one_one, trigMode_zero, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin]
    have harg : Real.pi * (((n : ℕ) : ℝ) - 1) = (k : ℝ) * Real.pi := by
      rw [hnk]; push_cast; ring
    rw [harg, Real.sin_nat_mul_pi, Complex.ofReal_zero]

/-- Every squared asymptotic node $z_n^2$ is a root of `unperturbedCharFun α β`. -/
theorem unperturbedCharFun_asympNode_sq_eq_zero (α β : Fin 2) (n : ℕ+) :
    unperturbedCharFun α β (((asympNode α β n : ℝ) : ℂ) ^ 2) = 0 := by
  by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
  · rcases hn1 with ⟨rfl, rfl, rfl⟩; simp
  · have hzn : ((asympNode α β n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hn1).ne'
    rw [unperturbedCharFun_sq_of_ne_zero α β hzn, trigMode_modeDiff_pi_asympNode, mul_zero,
      zero_div]

/-- Evaluation of $z_n^{2 - \alpha - \beta} \Delta(z_n^2)$ for `charFunFromW` across all
$\alpha, \beta \in \{0, 1\}$ and $n \in \mathbb{N}_+$. -/
theorem charFunFromW_asympNode_sq_mul_eq (α β : Fin 2) (W : PotentialL2)
    (hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) (n : ℕ+) :
    ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        charFunFromW α β W (((asympNode α β n : ℝ) : ℂ) ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi,
        (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ) := by
  by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
  · rcases hn1 with ⟨rfl, rfl, rfl⟩
    have hc0 : ∀ t : ℝ, cosSqrt t 0 = 1 := fun t ↦ by simpa using cosSqrt_sq t 0
    simp [charFunFromW_one_one, unperturbedCharFun_one_one, hc0]
  · have hzn : ((asympNode α β n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hn1).ne'
    rw [charFunFromW_sq_of_ne_zero α β W hW0 hzn, unperturbedCharFun_asympNode_sq_eq_zero,
      zero_add, ← mul_assoc]
    have hpow : ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        ((asympNode α β n : ℝ) : ℂ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2) = 1 := by
      have hexp : (((2 - (α : ℕ) - (β : ℕ) : ℕ) : ℤ) +
          (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2)) = 0 := by
        fin_cases α <;> fin_cases β <;> decide
      rw [← zpow_natCast, ← zpow_add₀ hzn, hexp, zpow_zero]
    rw [hpow, one_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.ofReal_mul, mul_comm (t : ℂ)]

private lemma trigMode_pi_sub_mul_asympNode (α β : Fin 2) (n : ℕ+) (x : ℝ) :
    trigMode β (((Real.pi - x : ℝ) : ℂ) * (asympNode α β n : ℂ)) =
      (-1 : ℂ) ^ ((n : ℕ) + 1) * trigMode α ((asympNode α β n * x : ℝ) : ℂ) := by
  let k : ℕ := (n : ℕ) - 1
  have hnk : (n : ℕ) = k + 1 := (Nat.sub_add_cancel n.pos).symm
  have hpow : (-1 : ℝ) ^ ((n : ℕ) + 1) = (-1 : ℝ) ^ k := by
    rw [hnk, show k + 1 + 1 = k + 2 by ring, pow_add]; norm_num
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [trigMode_zero, asympNode_zero_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    have hreal : Real.sin ((Real.pi - x) * ((n : ℕ) : ℝ)) =
        (-1 : ℝ) ^ ((n : ℕ) + 1) * Real.sin (((n : ℕ) : ℝ) * x) := by
      rw [show (Real.pi - x) * ((n : ℕ) : ℝ) = -(((n : ℕ) : ℝ) * x) + (n : ℕ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_neg, pow_succ]; ring
    rw [hreal]; push_cast; rfl
  · rw [trigMode_one, trigMode_zero, asympNode_zero_one, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    have hreal : Real.cos ((Real.pi - x) * (((n : ℕ) : ℝ) - 1 / 2)) =
        (-1 : ℝ) ^ ((n : ℕ) + 1) * Real.sin ((((n : ℕ) : ℝ) - 1 / 2) * x) := by
      have harg : (Real.pi - x) * (((n : ℕ) : ℝ) - 1 / 2) =
          (Real.pi / 2 - (((n : ℕ) : ℝ) - 1 / 2) * x) + (k : ℝ) * Real.pi := by
        rw [hnk]; push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub, hpow]
    rw [hreal]; push_cast; rfl
  · rw [trigMode_zero, trigMode_one, asympNode_one_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos]
    have hreal : Real.sin ((Real.pi - x) * (((n : ℕ) : ℝ) - 1 / 2)) =
        (-1 : ℝ) ^ ((n : ℕ) + 1) * Real.cos ((((n : ℕ) : ℝ) - 1 / 2) * x) := by
      have harg : (Real.pi - x) * (((n : ℕ) : ℝ) - 1 / 2) =
          (Real.pi / 2 - (((n : ℕ) : ℝ) - 1 / 2) * x) + (k : ℝ) * Real.pi := by
        rw [hnk]; push_cast; ring
      rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, hpow]
    rw [hreal]; push_cast; rfl
  · simp only [trigMode_one, asympNode_one_one, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    have hreal : Real.cos ((Real.pi - x) * (((n : ℕ) : ℝ) - 1)) =
        (-1 : ℝ) ^ ((n : ℕ) + 1) * Real.cos ((((n : ℕ) : ℝ) - 1) * x) := by
      have harg : (Real.pi - x) * (((n : ℕ) : ℝ) - 1) =
          -((((n : ℕ) : ℝ) - 1) * x) + (k : ℝ) * Real.pi := by
        rw [hnk]; push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi, Real.cos_neg, hpow]
    rw [hreal]; push_cast; rfl

/-- Exact evaluation of `charFun q a α β (z_n^2)` in terms of `potentialCoeff q α β n` for all
$a \in [0, \pi]$, $\alpha, \beta \in \{0, 1\}$, and $n \in \mathbb{N}_+$. -/
theorem charFun_asympNode_sq_mul_eq (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) (n : ℕ+) :
    (-1 : ℂ) ^ ((n : ℕ) + 1 - (α : ℕ)) * ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        charFun q a α β (((asympNode α β n : ℝ) : ℂ) ^ 2) =
      trigMode α ((a * asympNode α β n : ℝ) : ℂ) * potentialCoeff q α β n := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  rw [charFun_eq_charFunFromW q ha α β, mul_assoc,
    charFunFromW_asympNode_sq_mul_eq α β (kernelW q a α β)
      (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q) n]
  have hconv : (∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t *
      trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..Real.pi, (kernelW q a α β : ℝ → ℂ) t *
        trigMode (modeComplDiff α β) ((t : ℂ) * (asympNode α β n : ℂ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [Complex.ofReal_mul, mul_comm (t : ℂ)]
  rw [hconv, integral_kernelW_trigMode_complDiff q ha α β (asympNode α β n : ℂ),
    trigMode_pi_sub_mul_asympNode α β n a]
  have hint1 : (∫ t in (0 : ℝ)..a,
      (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * (asympNode α β n : ℂ))) =
      ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [Complex.ofReal_mul, mul_comm (t : ℂ)]
  have hint2 : (∫ t in a..Real.pi,
      (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ))) =
      (-1 : ℂ) ^ ((n : ℕ) + 1) *
        ∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [trigMode_pi_sub_mul_asympNode α β n t]; ring
  have hsplit : potentialCoeff q α β n =
      (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)) +
        ∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ) := by
    rw [potentialCoeff_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2_mul_continuousOn q h0 ha (by fun_prop))
      (intervalIntegrable_potentialL2_mul_continuousOn q ha hpi (by fun_prop))).symm
  have hsign : (-1 : ℂ) ^ ((n : ℕ) + 1 - (α : ℕ)) * (-1 : ℂ) ^ (α : ℕ) *
      (-1 : ℂ) ^ ((n : ℕ) + 1) = 1 := by
    have hα : (α : ℕ) ≤ (n : ℕ) + 1 := Nat.le_trans (Nat.lt_succ_iff.mp α.isLt) (by omega)
    rw [← pow_add, Nat.sub_add_cancel hα, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hint1, hint2, hsplit, show ((a : ℂ) * (asympNode α β n : ℂ)) =
    ((a * asympNode α β n : ℝ) : ℂ) by push_cast; rfl,
    show ((asympNode α β n * a : ℝ) : ℂ) = ((a * asympNode α β n : ℝ) : ℂ) by
      congr 1; ring]
  linear_combination (trigMode α ((a * asympNode α β n : ℝ) : ℂ) *
    ((∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)) +
      ∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ))) * hsign

/-- On the uninformative index set $\Omega$, `charFun q a α β` vanishes at $z_n^2$. -/
theorem charFun_asympNode_sq_eq_zero_of_mem_zeroTriggerSet (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) {α β : Fin 2} {n : ℕ+} (hn : n ∈ zeroTriggerSet a α β) :
    charFun q a α β (((asympNode α β n : ℝ) : ℂ) ^ 2) = 0 := by
  have hn1 : ¬ (α = 1 ∧ β = 1 ∧ n = 1) := by
    rintro ⟨rfl, rfl, rfl⟩
    have h0 := mem_zeroTriggerSet_iff.mp hn
    simp at h0
  have hzn : ((asympNode α β n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hn1).ne'
  have hrel := charFun_asympNode_sq_mul_eq q ha α β n
  rw [mem_zeroTriggerSet_iff.mp hn, zero_mul] at hrel
  have hcoef : (-1 : ℂ) ^ ((n : ℕ) + 1 - (α : ℕ)) *
      ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hzn)
  exact (mul_eq_zero.mp hrel).resolve_left hcoef

/-- Active Fourier formula (`main.tex:210`): for $n \in \overline{\Omega}$,
$\xi_n = (-1)^{n + 1 - \alpha} z_n^{2 - \alpha - \beta} \Delta(z_n^2) / \varphi_\alpha(a z_n)$. -/
theorem potentialCoeff_eq_of_mem_activeSpecSet (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) {α β : Fin 2} (n : activeSpecSet a α β) :
    potentialCoeff q α β n.1 =
      (-1 : ℂ) ^ ((n.1 : ℕ) + 1 - (α : ℕ)) *
        ((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        charFun q a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) /
        trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ) := by
  have hφ := trigMode_ne_zero_of_mem_activeSpecSet n
  rw [charFun_asympNode_sq_mul_eq q ha α β n.1, mul_div_cancel_left₀ _ hφ]

/-- Active norm identity `\eqref{main relation}` (`main.tex:217`):
$\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \overline{\Omega}}\|_{\ell_2} =
\|\{(\Delta_1(z_n^2) - \Delta_2(z_n^2))
  z_n^{2 - \alpha - \beta}\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$. -/
theorem ell2SeqNorm_potentialCoeff_sub_active_eq (q₁ q₂ : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    ell2SeqNorm (fun n : activeSpecSet a α β ↦
        potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) =
      weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
        ((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
          (charFun q₁ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) -
            charFun q₂ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2))) := by
  rw [weightedSpecNorm_def]
  refine ell2SeqNorm_congr_norm fun n ↦ ?_
  rw [potentialCoeff_eq_of_mem_activeSpecSet q₁ ha n,
    potentialCoeff_eq_of_mem_activeSpecSet q₂ ha n, weightedSpecSeq_apply, ← sub_div,
    show (-1 : ℂ) ^ ((n.1 : ℕ) + 1 - (α : ℕ)) *
        ((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        charFun q₁ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) -
      (-1 : ℂ) ^ ((n.1 : ℕ) + 1 - (α : ℕ)) *
        ((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        charFun q₂ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) =
      (-1 : ℂ) ^ ((n.1 : ℕ) + 1 - (α : ℕ)) *
        (((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
          (charFun q₁ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) -
            charFun q₂ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2))) by ring,
    norm_div, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ### 5. Lemma 2 (`\eqref{est}`) and kernel perturbation bound `\eqref{g1}` -/

private lemma integral_norm_potentialL2_le (W : PotentialL2) :
    (∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖) ≤ Real.sqrt Real.pi * ‖W‖ := by
  by_cases hW : ‖W‖ = 0
  · have hW0 : W = 0 := norm_eq_zero.mp hW
    subst hW0
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hpi := right_mem_Icc.mpr Real.pi_pos.le
    have hcongr : (∫ t in (0 : ℝ)..Real.pi, ‖((0 : PotentialL2) : ℝ → ℂ) t‖) =
        ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_zero ℂ 2 _) h0 hpi] with t ht hm
      rw [ht hm, Pi.zero_apply, norm_zero]
    rw [hcongr, intervalIntegral.integral_zero, norm_zero, mul_zero]
  · have hW_pos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg W) (Ne.symm hW)
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    let s : ℝ := ‖W‖ / Real.sqrt Real.pi
    have hs_pos : 0 < s := div_pos hW_pos hsqrt_pos
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖(W : ℝ → ℂ) t‖) volume 0 Real.pi :=
      (intervalIntegrable_potentialL2_pi W).norm
    have h2 : IntervalIntegrable (fun t : ℝ ↦ ‖(W : ℝ → ℂ) t‖ ^ 2) volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
        ((memLp_Ioc_potentialL2 W).integrable_norm_pow' (p := 2))
    have hmono : (∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖) ≤
        ∫ t in (0 : ℝ)..Real.pi, (‖(W : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le h1
        ((h2.div_const (2 * s)).add intervalIntegrable_const) fun t _ ↦ ?_
      have hsq : 0 ≤ (‖(W : ℝ → ℂ) t‖ - s) ^ 2 := sq_nonneg _
      have hmul : 2 * s * ‖(W : ℝ → ℂ) t‖ ≤ ‖(W : ℝ → ℂ) t‖ ^ 2 + s ^ 2 := by nlinarith
      have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * s)).mpr hmul
      calc ‖(W : ℝ → ℂ) t‖ ≤ (‖(W : ℝ → ℂ) t‖ ^ 2 + s ^ 2) / (2 * s) := hdiv
        _ = ‖(W : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2 := by field_simp [hs_pos.ne']
    rw [intervalIntegral.integral_add (h2.div_const (2 * s)) intervalIntegrable_const,
      intervalIntegral.integral_div, ← norm_sq_potentialL2_eq_intervalIntegral W,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    let w := ‖W‖
    let r := Real.sqrt Real.pi
    have hr2 : r ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    change w ^ 2 / (2 * (w / r)) + Real.pi * (w / r / 2) = r * w
    calc w ^ 2 / (2 * (w / r)) + Real.pi * (w / r / 2)
        = w ^ 2 / (2 * (w / r)) + r ^ 2 * (w / r / 2) := by rw [hr2]
      _ = r * w := by field_simp [hW_pos.ne', hsqrt_pos.ne']; ring

private lemma norm_integral_W_mul_le (W : PotentialL2) {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖g t‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * g t‖ ≤ B * Real.sqrt Real.pi * ‖W‖ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hWg := (intervalIntegrable_potentialL2_mul_continuousOn W h0 hpi hg.continuousOn).norm
  have hWn := (intervalIntegrable_potentialL2_pi W).norm
  calc ‖∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t * g t‖
      ≤ ∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t * g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
    _ ≤ ∫ t in (0 : ℝ)..Real.pi, B * ‖(W : ℝ → ℂ) t‖ := by
        refine intervalIntegral.integral_mono_on Real.pi_pos.le hWg (hWn.const_mul B) fun t ht ↦ ?_
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
    _ = B * ∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖ := intervalIntegral.integral_const_mul B _
    _ ≤ B * (Real.sqrt Real.pi * ‖W‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_potentialL2_le W) hB0
    _ = B * Real.sqrt Real.pi * ‖W‖ := (mul_assoc _ _ _).symm

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x, Real.cosh_eq, Real.cosh_eq]
  let a := Real.exp |x|
  let b := Real.exp y
  have ha1 : 1 ≤ a := Real.one_le_exp (abs_nonneg x)
  have hab : a ≤ b := Real.exp_le_exp.mpr h
  have ha_pos : 0 < a := Real.exp_pos |x|
  have hb_pos : 0 < b := Real.exp_pos y
  have haneg : Real.exp (-|x|) = a⁻¹ := Real.exp_neg |x|
  have hbneg : Real.exp (-y) = b⁻¹ := Real.exp_neg y
  rw [haneg, hbneg]
  have hdiff : (b + b⁻¹) / 2 - (a + a⁻¹) / 2 = (b - a) * (a * b - 1) / (2 * a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hnn : 0 ≤ (b - a) * (a * b - 1) / (2 * a * b) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

/-- Uniform bound on the kernel perturbation
`charFunFromW α β W (ρ^2) - unperturbedCharFun α β (ρ^2)` on disks `‖ρ - z_n‖ ≤ M`. -/
theorem exists_charFunFromW_perturbation_bound (M : ℝ) (α β : Fin 2) :
    ∃ C > (0 : ℝ), ∀ (W : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) →
      ∀ (n : ℕ+) (ρ : ℂ), ‖ρ - (asympNode α β n : ℂ)‖ ≤ M →
        ‖charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)‖ ≤
          C / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W‖ := by
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let R : ℝ := (3 * M₀ + 2) ^ 2
  have hK_cont : Continuous (fun p : ℝ × ℂ ↦
      match α, β with
      | 0, 0 => cosDiffSqrt p.1 p.2
      | 0, 1 => sincSqrt p.1 p.2
      | 1, 0 => sincSqrt p.1 p.2
      | 1, 1 => cosSqrt p.1 p.2) := by
    fin_cases α <;> fin_cases β
    · exact continuous_uncurry_cosDiffSqrt
    · exact continuous_uncurry_sincSqrt
    · exact continuous_uncurry_sincSqrt
    · exact continuous_uncurry_cosSqrt
  obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) R) |>.exists_bound_of_continuousOn hK_cont.continuousOn
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK (0, 0)
    ⟨left_mem_Icc.mpr Real.pi_pos.le, Metric.mem_closedBall_self (by positivity)⟩)
  let C₁ : ℝ := (BK + 1) * Real.sqrt Real.pi * (2 * M₀ + 2) ^ 2
  let C₂ : ℝ := 4 * Real.cosh (Real.pi * M₀) * Real.sqrt Real.pi
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity : 0 < C₂) (le_max_right _ _),
    fun W hW0 n ρ hρM ↦ ?_⟩
  have hρM₀ : ‖ρ - (asympNode α β n : ℂ)‖ ≤ M₀ := hρM.trans (le_max_left M 1)
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  by_cases hn_le : ((n : ℕ) : ℝ) ≤ 2 * M₀ + 2
  · have hρ_norm : ‖ρ‖ ≤ 3 * M₀ + 2 := by
      have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
        rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
      have h1 := norm_le_norm_sub_add ρ (asympNode α β n : ℂ)
      linarith [asympNode_le_nat α β n]
    have hμ_ball : ρ ^ 2 ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg ρ) hρ_norm 2
    have hdiff_le : ‖charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)‖ ≤
        (BK + 1) * Real.sqrt Real.pi * ‖W‖ := by
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;>
        simp only [charFunFromW_zero_zero, charFunFromW_zero_one, charFunFromW_one_zero,
          charFunFromW_one_one, add_sub_cancel_left]
      · exact norm_integral_W_mul_le W (by fun_prop) (by positivity) fun t ht ↦
          (hBK (t, ρ ^ 2) ⟨ht, hμ_ball⟩).trans (by linarith)
      · exact norm_integral_W_mul_le W (by fun_prop) (by positivity) fun t ht ↦
          (hBK (t, ρ ^ 2) ⟨ht, hμ_ball⟩).trans (by linarith)
      · exact norm_integral_W_mul_le W (by fun_prop) (by positivity) fun t ht ↦
          (hBK (t, ρ ^ 2) ⟨ht, hμ_ball⟩).trans (by linarith)
      · exact norm_integral_W_mul_le W (by fun_prop) (by positivity) fun t ht ↦
          (hBK (t, ρ ^ 2) ⟨ht, hμ_ball⟩).trans (by linarith)
    have hpow_le : (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) ≤ (2 * M₀ + 2) ^ 2 := by
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
      · rw [show (2 - ((0 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 2 by decide]
        exact pow_le_pow_left₀ hn_pos.le hn_le 2
      · rw [show (2 - ((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 1 by decide, pow_one]; nlinarith
      · rw [show (2 - ((1 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 1 by decide, pow_one]; nlinarith
      · rw [show (2 - ((1 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 0 by decide, pow_zero]; nlinarith
    have hfac : (BK + 1) * Real.sqrt Real.pi ≤
        max C₁ C₂ / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) := by
      rw [le_div_iff₀ (pow_pos hn_pos _)]
      calc (BK + 1) * Real.sqrt Real.pi * (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)))
          ≤ (BK + 1) * Real.sqrt Real.pi * (2 * M₀ + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C₁ := rfl
        _ ≤ max C₁ C₂ := le_max_left _ _
    exact hdiff_le.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg W))
  · push Not at hn_le
    have hzn_ge : ((n : ℕ) : ℝ) - 1 ≤ asympNode α β n := by
      rw [asympNode_def]
      have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
      have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
      linarith
    have hρ_lb : ((n : ℕ) : ℝ) / 2 ≤ ‖ρ‖ := by
      have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
        rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
      have htri := norm_le_norm_sub_add (asympNode α β n : ℂ) ρ
      rw [norm_sub_rev, hz_norm] at htri
      linarith
    have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by positivity) hρ_lb
    have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp hρ_pos.ne'
    rw [charFunFromW_sq_of_ne_zero α β W hW0 hρ_ne, add_sub_cancel_left, norm_mul]
    have him_le : ∀ t ∈ Icc (0 : ℝ) Real.pi,
        ‖trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖ ≤ Real.cosh (Real.pi * M₀) := by
      intro t ht
      have him_ρ : |ρ.im| ≤ M₀ := by
        have him_sub : (ρ - (asympNode α β n : ℂ)).im = ρ.im := by simp
        rw [← him_sub]; exact (Complex.abs_im_le_norm _).trans hρM₀
      have him_prod : |((t : ℂ) * ρ).im| ≤ Real.pi * M₀ := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul ht.2 him_ρ (abs_nonneg _) Real.pi_pos.le
      exact (norm_trigMode_le_cosh_im _ _).trans (cosh_le_cosh_of_abs_le him_prod)
    have hint_bd := norm_integral_W_mul_le W (by fun_prop) (Real.cosh_pos _).le him_le
    have hpow_bd : ‖ρ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2)‖ ≤
        4 / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) := by
      have hexp : (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2) = -(((2 - (α : ℕ) - (β : ℕ) : ℕ) : ℤ)) := by
        fin_cases α <;> fin_cases β <;> decide
      rw [hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;> simp only [Fin.val_zero,
          Fin.val_one, Nat.sub_zero, Nat.sub_self]
      · calc (‖ρ‖ ^ 2)⁻¹ ≤ ((((n : ℕ) : ℝ) / 2) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hρ_lb 2)
          _ = 4 / ((n : ℕ) : ℝ) ^ 2 := by ring
      · calc (‖ρ‖ ^ 1)⁻¹ ≤ (((n : ℕ) : ℝ) / 2)⁻¹ := by
              rw [pow_one]; exact inv_anti₀ (by positivity) hρ_lb
          _ = 2 / ((n : ℕ) : ℝ) ^ 1 := by ring
          _ ≤ 4 / ((n : ℕ) : ℝ) ^ 1 := by gcongr; norm_num
      · calc (‖ρ‖ ^ 1)⁻¹ ≤ (((n : ℕ) : ℝ) / 2)⁻¹ := by
              rw [pow_one]; exact inv_anti₀ (by positivity) hρ_lb
          _ = 2 / ((n : ℕ) : ℝ) ^ 1 := by ring
          _ ≤ 4 / ((n : ℕ) : ℝ) ^ 1 := by gcongr; norm_num
      · norm_num
    calc ‖ρ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2)‖ *
          ‖∫ t in (0 : ℝ)..Real.pi,
            (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖
        ≤ (4 / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)))) *
            (Real.cosh (Real.pi * M₀) * Real.sqrt Real.pi * ‖W‖) :=
          mul_le_mul hpow_bd hint_bd (norm_nonneg _) (by positivity)
      _ = C₂ / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W‖ := by dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W‖ := by
          gcongr; exact le_max_right _ _

/-- Kernel-difference bound `\eqref{g1}` (`main.tex:250`): on disks `‖ρ - z_n‖ ≤ M`,
`‖charFunFromW α β W₁ (ρ^2) - charFunFromW α β W₂ (ρ^2)‖ ≤ C / n^{2 - α - β} * ‖W₁ - W₂‖`. -/
theorem exists_charFunFromW_sub_bound (M : ℝ) (α β : Fin 2) :
    ∃ C > (0 : ℝ), ∀ (W₁ W₂ : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t = 0) →
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t = 0) →
      ∀ (n : ℕ+) (ρ : ℂ), ‖ρ - (asympNode α β n : ℂ)‖ ≤ M →
        ‖charFunFromW α β W₁ (ρ ^ 2) - charFunFromW α β W₂ (ρ ^ 2)‖ ≤
          C / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W₁ - W₂‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_charFunFromW_perturbation_bound M α β
  refine ⟨C, hC_pos, fun W₁ W₂ hW₁ hW₂ n ρ hρ ↦ ?_⟩
  rw [charFunFromW_sub_eq]
  refine hC (W₁ - W₂) (fun hα hβ ↦ ?_) n ρ hρ
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hsub := integral_potentialL2_add_mul W₁ (-W₂) h0 hpi (g := fun _ ↦ (1 : ℂ))
    continuousOn_const
  have hneg := integral_potentialL2_neg_mul W₂ h0 hpi (fun _ ↦ (1 : ℂ))
  simp only [mul_one, ← sub_eq_add_neg] at hsub hneg
  rw [hsub, hneg, hW₁ hα hβ, hW₂ hα hβ, zero_add, neg_zero]

/-- **Lemma 2** (`\eqref{est}`, `main.tex:172–176`): for $M > 0$ and $\|W\|_{L_2(0, \pi)} \le M$
satisfying `\eqref{Delta}`, $|\Delta(\rho^2)| \le C_M n^{\alpha + \beta - 1}$ whenever
$|\rho - z_n| \le M$ ($n \in \mathbb{N}_+$). -/
theorem lemma2_charFunFromW_bound {M : ℝ} (hM : 0 < M) (α β : Fin 2) :
    ∃ C > (0 : ℝ), ∀ (W : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) →
      ‖W‖ ≤ M →
      ∀ (n : ℕ+) (ρ : ℂ), ‖ρ - (asympNode α β n : ℂ)‖ ≤ M →
        ‖charFunFromW α β W (ρ ^ 2)‖ ≤
          C * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_charFunFromW_perturbation_bound M α β
  let R : ℝ := (3 * M₀ + 2) ^ 2
  obtain ⟨BU, hBU⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (differentiable_unperturbedCharFun α β).continuous.continuousOn
  have hBU0 : 0 ≤ BU := (norm_nonneg _).trans
    (hBU 0 (Metric.mem_closedBall_self (by positivity)))
  let CU₁ : ℝ := (BU + 1) * (2 * M₀ + 2)
  let CU₂ : ℝ := (2 + M₀) * Real.cosh (Real.pi * M₀)
  let CU : ℝ := max CU₁ CU₂
  have hCU_pos : 0 < CU := lt_of_lt_of_le (by positivity : 0 < CU₂) (le_max_right _ _)
  refine ⟨CU + Cp * M, by positivity, fun W hW0 hWM n ρ hρM ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hρM₀ : ‖ρ - (asympNode α β n : ℂ)‖ ≤ M₀ := hρM.trans (le_max_left M 1)
  have hunp : ‖unperturbedCharFun α β (ρ ^ 2)‖ ≤
      CU * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
    by_cases hn_le : ((n : ℕ) : ℝ) ≤ 2 * M₀ + 2
    · have hρ_norm : ‖ρ‖ ≤ 3 * M₀ + 2 := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have h1 := norm_le_norm_sub_add ρ (asympNode α β n : ℂ)
        linarith [asympNode_le_nat α β n]
      have hμ_ball : ρ ^ 2 ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg ρ) hρ_norm 2
      have hbd0 : ‖unperturbedCharFun α β (ρ ^ 2)‖ ≤ BU + 1 :=
        (hBU (ρ ^ 2) hμ_ball).trans (by linarith)
      have h1_le : (1 : ℝ) ≤ (2 * M₀ + 2) *
          (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
        · rw [show (((0 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = -1 by decide,
            zpow_neg_one, ← div_eq_mul_inv]
          exact (le_div_iff₀ hn_pos).mpr (by linarith)
        · rw [show (((0 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide, zpow_zero]
          linarith
        · rw [show (((1 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide, zpow_zero]
          linarith
        · rw [show (((1 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 1 by decide, zpow_one]
          nlinarith
      calc ‖unperturbedCharFun α β (ρ ^ 2)‖
          ≤ (BU + 1) * 1 := by linarith
        _ ≤ (BU + 1) * ((2 * M₀ + 2) *
              (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = CU₁ * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by ring
        _ ≤ CU * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hn_pos.le _)
    · push Not at hn_le
      have hzn_ge : ((n : ℕ) : ℝ) - 1 ≤ asympNode α β n := by
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hρ_lb : ((n : ℕ) : ℝ) / 2 ≤ ‖ρ‖ := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have htri := norm_le_norm_sub_add (asympNode α β n : ℂ) ρ
        rw [norm_sub_rev, hz_norm] at htri
        linarith
      have hρ_ub : ‖ρ‖ ≤ (2 + M₀) * ((n : ℕ) : ℝ) := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have htri := norm_le_norm_sub_add ρ (asympNode α β n : ℂ)
        have hle := asympNode_le_nat α β n
        nlinarith
      have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by positivity) hρ_lb
      have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp hρ_pos.ne'
      have him_πρ : |((Real.pi : ℂ) * ρ).im| ≤ Real.pi * M₀ := by
        have him_ρ : |ρ.im| ≤ M₀ := by
          have him_sub : (ρ - (asympNode α β n : ℂ)).im = ρ.im := by simp
          rw [← him_sub]; exact (Complex.abs_im_le_norm _).trans hρM₀
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
        exact mul_le_mul_of_nonneg_left him_ρ Real.pi_pos.le
      have htrig_bd : ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ ≤
          Real.cosh (Real.pi * M₀) :=
        (norm_trigMode_le_cosh_im _ _).trans (cosh_le_cosh_of_abs_le him_πρ)
      rw [unperturbedCharFun_sq_of_ne_zero α β hρ_ne, norm_div, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hpow_bd : (‖ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))‖)⁻¹ ≤
          (2 + M₀) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
        · rw [show (1 : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) = 1 by decide,
            show (((0 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = -1 by decide,
            zpow_one, zpow_neg_one]
          calc ‖ρ‖⁻¹ ≤ (((n : ℕ) : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hρ_lb
            _ = 2 * (((n : ℕ) : ℝ))⁻¹ := by ring
            _ ≤ (2 + M₀) * (((n : ℕ) : ℝ))⁻¹ := by gcongr; linarith
        · rw [show (1 : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) = 0 by decide,
            show (((0 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide,
            zpow_zero, zpow_zero, norm_one, inv_one, mul_one]
          linarith
        · rw [show (1 : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) = 0 by decide,
            show (((1 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide,
            zpow_zero, zpow_zero, norm_one, inv_one, mul_one]
          linarith
        · rw [show (1 : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) = -1 by decide,
            show (((1 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 1 by decide,
            zpow_neg_one, zpow_one, norm_inv, inv_inv]
          exact hρ_ub
      rw [div_eq_mul_inv]
      calc ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ *
            (‖ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))‖)⁻¹
          ≤ Real.cosh (Real.pi * M₀) *
              ((2 + M₀) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1))) :=
            mul_le_mul htrig_bd hpow_bd (by positivity) (Real.cosh_pos _).le
        _ = CU₂ * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
            dsimp only [CU₂]; ring
        _ ≤ CU * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hn_pos.le _)
  have hpert := hCp W hW0 n ρ hρM
  have hpert' : Cp / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W‖ ≤
      (Cp * M) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
    have hpow_le : (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)))⁻¹ ≤
        (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
      · rw [show (2 - ((0 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 2 by decide,
          show (((0 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = -1 by decide,
          zpow_neg_one]
        exact inv_anti₀ hn_pos (by nlinarith)
      · rw [show (2 - ((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 1 by decide,
          show (((0 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide,
          pow_one, zpow_zero]
        exact inv_le_one_of_one_le₀ hn1
      · rw [show (2 - ((1 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 1 by decide,
          show (((1 : Fin 2) : ℕ) : ℤ) + (((0 : Fin 2) : ℕ) : ℤ) - 1 = 0 by decide,
          pow_one, zpow_zero]
        exact inv_le_one_of_one_le₀ hn1
      · rw [show (2 - ((1 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 0 by decide,
          show (((1 : Fin 2) : ℕ) : ℤ) + (((1 : Fin 2) : ℕ) : ℤ) - 1 = 1 by decide,
          pow_zero, inv_one, zpow_one]
        exact hn1
    rw [div_eq_mul_inv]
    calc Cp * (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)))⁻¹ * ‖W‖
        ≤ Cp * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) * M := by
          gcongr
      _ = (Cp * M) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by ring
  have hadd : charFunFromW α β W (ρ ^ 2) = unperturbedCharFun α β (ρ ^ 2) +
      (charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)) := by ring
  rw [hadd]
  calc ‖unperturbedCharFun α β (ρ ^ 2) +
          (charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2))‖
      ≤ ‖unperturbedCharFun α β (ρ ^ 2)‖ +
          ‖charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)‖ := norm_add_le _ _
    _ ≤ CU * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) +
          (Cp * M) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) :=
        add_le_add hunp (hpert.trans hpert')
    _ = (CU + Cp * M) * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by ring

end Papers.arxiv_2304_02090
end
