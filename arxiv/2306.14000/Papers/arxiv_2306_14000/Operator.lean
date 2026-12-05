module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Generalized and Classical Hausdorff Operators on $L^2(\mathbb{R})$

This module formalizes Section 1 of E. Liflyand and A. Mirotin, *On Algebras of Hausdorff
Operators on the Real Line* (`main.tex`, `arXiv:2306.14000v1`,
lines 98–131 and Example 1 on lines 243–247): the generalized Hausdorff operator
$\mathcal{H}_{K,a}$, the weighted $L^1$ kernel integrability condition, $L^2(\mathbb{R})$
integral inequality, the classical Hausdorff operator $\mathcal{H}_K$ corresponding to
$a(u) = u^{-1}$, and the operator sets $\mathcal{A}_a$ and $\mathcal{A}$.

## Main declarations

- `HasHausdorffWeight`, `hasHausdorffWeight_def`,
  `HasClassicalHausdorffWeight`,
  `hasClassicalHausdorffWeight_def`,
  `hasClassicalHausdorffWeight_iff_inv`,
  `HasHausdorffWeight.norm_integrable`: weighted kernel integrability
  conditions $K(u) / |a(u)|^{1/2} \in L^1(\mathbb{R})$ and
  $K(u) |u|^{1/2} \in L^1(\mathbb{R})$, closure under linear operations, and norm-weight
  integrability.
- `hausdorffOp_lintegral_enorm_sq_le`,
  `hausdorffOp_integrable_ae`, `memLp_hausdorffOp`:
  generalized Minkowski $L^2(\mathbb{R})$ estimate, almost-everywhere kernel integrability, and
  $L^2(\mathbb{R})$ membership for $\int_{\mathbb{R}} K(u) f(x a(u)) \, du$.
- `hausdorffOp`, `hausdorffOp_apply_ae`,
  `norm_hausdorffOp_le`, `hausdorffOp_zero`,
  `hausdorffOp_add`, `hausdorffOp_smul`,
  `hausdorffOp_neg`, `hausdorffOp_sub`,
  `hausdorffOp_congr_ae`, `hausdorffOp_congr_scale_ae`:
  bounded linear Hausdorff operator on $L^2(\mathbb{R})$, its operator norm bound, linearity in
  the kernel, and almost-everywhere invariance in kernel and scaling function.
- `hausdorffClassicalOp`, `hausdorffClassicalOp_apply_ae`,
  `norm_hausdorffClassicalOp_le`: classical Hausdorff operator
  $\mathcal{H}_K f(x) = \int_{\mathbb{R}} K(u) f(x / u) \, du$ as the specialization
  $a(u) = u^{-1}$.
- `hausdorffAlgebraSet`, `classicalHausdorffAlgebraSet`,
  `mem_hausdorffAlgebraSet_iff`,
  `mem_classicalHausdorffAlgebraSet_iff`,
  `zero_mem_hausdorffAlgebraSet`,
  `add_mem_hausdorffAlgebraSet`,
  `smul_mem_hausdorffAlgebraSet`,
  `neg_mem_hausdorffAlgebraSet`,
  `sub_mem_hausdorffAlgebraSet`: operator sets $\mathcal{A}_a$ and
  $\mathcal{A}$ as complex vector subspaces of $\mathcal{L}(L^2(\mathbb{R}))$.

## Source correspondence

- `main.tex`:
  - Equation `\eqref{ho1}` (`\label{ho1}`, lines 99–102):
    `HasClassicalHausdorffWeight`, `hausdorffClassicalOp`,
    `hausdorffClassicalOp_apply_ae`,
    `norm_hausdorffClassicalOp_le`.
  - Equations `\eqref{ho2}` and `\eqref{ho3}` (`\label{ho2}`, `\label{ho3}`, lines 107–114):
    `HasHausdorffWeight`, `hausdorffOp_lintegral_enorm_sq_le`,
    `hausdorffOp_integrable_ae`, `memLp_hausdorffOp`,
    `hausdorffOp`, `hausdorffOp_apply_ae`,
    `norm_hausdorffOp_le`.
  - Definition of $\mathcal{A}_a$ (lines 127–129) and Example 1 definition of $\mathcal{A}$
    (lines 243–247): `hausdorffAlgebraSet`,
    `classicalHausdorffAlgebraSet`,
    `mem_hausdorffAlgebraSet_iff`,
    `mem_classicalHausdorffAlgebraSet_iff`.

-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_14000

/-! ### Weight Integrability Conditions -/

section Weights

/-- Integrability condition for the generalized Hausdorff operator kernel:
`u ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ)` belongs to $L^1(\mathbb{R})$. -/
def HasHausdorffWeight (K : ℝ → ℂ) (a : ℝ → ℝ) : Prop :=
  Integrable (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ)) volume

/-- Definitional unfolding of `HasHausdorffWeight`. -/
theorem hasHausdorffWeight_def (K : ℝ → ℂ) (a : ℝ → ℝ) :
    HasHausdorffWeight K a ↔
      Integrable (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ)) volume :=
  Iff.rfl

/-- Integrability condition for the classical Hausdorff operator kernel:
`u ↦ K u * ((Real.sqrt |u| : ℝ) : ℂ)` belongs to $L^1(\mathbb{R})$. -/
def HasClassicalHausdorffWeight (K : ℝ → ℂ) : Prop :=
  Integrable (fun u : ℝ ↦ K u * ((Real.sqrt |u| : ℝ) : ℂ)) volume

/-- Definitional unfolding of `HasClassicalHausdorffWeight`. -/
theorem hasClassicalHausdorffWeight_def (K : ℝ → ℂ) :
    HasClassicalHausdorffWeight K ↔
      Integrable (fun u : ℝ ↦ K u * ((Real.sqrt |u| : ℝ) : ℂ)) volume :=
  Iff.rfl

/-- Equivalence between the classical Hausdorff weight condition for `K` and the generalized
weight condition with scaling function `u ↦ u⁻¹`. -/
theorem hasClassicalHausdorffWeight_iff_inv (K : ℝ → ℂ) :
    HasClassicalHausdorffWeight K ↔ HasHausdorffWeight K (fun u ↦ u⁻¹) := by
  have hfun : (fun u : ℝ ↦ K u / ((Real.sqrt |u⁻¹| : ℝ) : ℂ)) =
      fun u : ℝ ↦ K u * ((Real.sqrt |u| : ℝ) : ℂ) := by
    funext u
    rw [abs_inv, Real.sqrt_inv, Complex.ofReal_inv, div_inv_eq_mul]
  rw [hasClassicalHausdorffWeight_def, hasHausdorffWeight_def, hfun]

/-- The zero kernel satisfies `HasHausdorffWeight` for any scaling function `a`. -/
@[simp]
theorem HasHausdorffWeight.zero (a : ℝ → ℝ) : HasHausdorffWeight (0 : ℝ → ℂ) a := by
  simp [hasHausdorffWeight_def]

/-- Closure of `HasHausdorffWeight` under addition of kernels. -/
theorem HasHausdorffWeight.add {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    HasHausdorffWeight (K₁ + K₂) a := by
  rw [hasHausdorffWeight_def] at h₁ h₂ ⊢
  have hfun : (fun u : ℝ ↦ (K₁ + K₂) u / ((Real.sqrt |a u| : ℝ) : ℂ)) =
      (fun u : ℝ ↦ K₁ u / ((Real.sqrt |a u| : ℝ) : ℂ)) +
        (fun u : ℝ ↦ K₂ u / ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    funext fun u ↦ add_div _ _ _
  rw [hfun]
  exact h₁.add h₂

/-- Closure of `HasHausdorffWeight` under negation of kernels. -/
theorem HasHausdorffWeight.neg {K : ℝ → ℂ} {a : ℝ → ℝ} (h : HasHausdorffWeight K a) :
    HasHausdorffWeight (-K) a := by
  rw [hasHausdorffWeight_def] at h ⊢
  have hfun : (fun u : ℝ ↦ (-K) u / ((Real.sqrt |a u| : ℝ) : ℂ)) =
      -(fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    funext fun u ↦ neg_div _ _
  rw [hfun]
  exact h.neg

/-- Closure of `HasHausdorffWeight` under subtraction of kernels. -/
theorem HasHausdorffWeight.sub {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    HasHausdorffWeight (K₁ - K₂) a := by
  rw [hasHausdorffWeight_def] at h₁ h₂ ⊢
  have hfun : (fun u : ℝ ↦ (K₁ - K₂) u / ((Real.sqrt |a u| : ℝ) : ℂ)) =
      (fun u : ℝ ↦ K₁ u / ((Real.sqrt |a u| : ℝ) : ℂ)) -
        (fun u : ℝ ↦ K₂ u / ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    funext fun u ↦ sub_div _ _ _
  rw [hfun]
  exact h₁.sub h₂

/-- Closure of `HasHausdorffWeight` under complex scalar multiplication of kernels. -/
theorem HasHausdorffWeight.smul {K : ℝ → ℂ} {a : ℝ → ℝ} (c : ℂ) (h : HasHausdorffWeight K a) :
    HasHausdorffWeight (c • K) a := by
  rw [hasHausdorffWeight_def] at h ⊢
  have hfun : (fun u : ℝ ↦ (c • K) u / ((Real.sqrt |a u| : ℝ) : ℂ)) =
      c • (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    funext fun u ↦ by simp [mul_div_assoc]
  rw [hfun]
  exact h.smul c

/-- Invariance of `HasHausdorffWeight` under almost-everywhere equality of kernels. -/
theorem HasHausdorffWeight.congr_ae {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : K₁ =ᵐ[volume] K₂) (h : HasHausdorffWeight K₁ a) :
    HasHausdorffWeight K₂ a := by
  rw [hasHausdorffWeight_def] at h ⊢
  exact h.congr (hK.mono fun u hu ↦ by simp [hu])

/-- Invariance of `HasHausdorffWeight` under almost-everywhere equality of scaling functions. -/
theorem HasHausdorffWeight.congr_scale_ae {K : ℝ → ℂ} {a₁ a₂ : ℝ → ℝ}
    (ha : a₁ =ᵐ[volume] a₂) (h : HasHausdorffWeight K a₁) :
    HasHausdorffWeight K a₂ := by
  rw [hasHausdorffWeight_def] at h ⊢
  exact h.congr (ha.mono fun u hu ↦ by simp [hu])

/-- Real-valued norm integrability deduced from `HasHausdorffWeight`. -/
theorem HasHausdorffWeight.norm_integrable {K : ℝ → ℂ} {a : ℝ → ℝ}
    (h : HasHausdorffWeight K a) :
    Integrable (fun u : ℝ ↦ ‖K u‖ / Real.sqrt |a u|) volume := by
  rw [hasHausdorffWeight_def] at h
  have hfun : (fun u : ℝ ↦ ‖K u‖ / Real.sqrt |a u|) =
      fun u : ℝ ↦ ‖K u / ((Real.sqrt |a u| : ℝ) : ℂ)‖ := by
    funext u
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hfun]
  exact h.norm

/-- The zero kernel satisfies `HasClassicalHausdorffWeight`. -/
@[simp]
theorem HasClassicalHausdorffWeight.zero : HasClassicalHausdorffWeight (0 : ℝ → ℂ) := by
  rw [hasClassicalHausdorffWeight_iff_inv]
  exact HasHausdorffWeight.zero _

/-- Closure of `HasClassicalHausdorffWeight` under addition of kernels. -/
theorem HasClassicalHausdorffWeight.add {K₁ K₂ : ℝ → ℂ}
    (h₁ : HasClassicalHausdorffWeight K₁) (h₂ : HasClassicalHausdorffWeight K₂) :
    HasClassicalHausdorffWeight (K₁ + K₂) := by
  rw [hasClassicalHausdorffWeight_iff_inv] at h₁ h₂ ⊢
  exact h₁.add h₂

/-- Closure of `HasClassicalHausdorffWeight` under negation of kernels. -/
theorem HasClassicalHausdorffWeight.neg {K : ℝ → ℂ} (h : HasClassicalHausdorffWeight K) :
    HasClassicalHausdorffWeight (-K) := by
  rw [hasClassicalHausdorffWeight_iff_inv] at h ⊢
  exact h.neg

/-- Closure of `HasClassicalHausdorffWeight` under subtraction of kernels. -/
theorem HasClassicalHausdorffWeight.sub {K₁ K₂ : ℝ → ℂ}
    (h₁ : HasClassicalHausdorffWeight K₁) (h₂ : HasClassicalHausdorffWeight K₂) :
    HasClassicalHausdorffWeight (K₁ - K₂) := by
  rw [hasClassicalHausdorffWeight_iff_inv] at h₁ h₂ ⊢
  exact h₁.sub h₂

/-- Closure of `HasClassicalHausdorffWeight` under complex scalar multiplication of kernels. -/
theorem HasClassicalHausdorffWeight.smul {K : ℝ → ℂ} (c : ℂ)
    (h : HasClassicalHausdorffWeight K) :
    HasClassicalHausdorffWeight (c • K) := by
  rw [hasClassicalHausdorffWeight_iff_inv] at h ⊢
  exact h.smul c

/-- Invariance of `HasClassicalHausdorffWeight` under almost-everywhere equality of kernels. -/
theorem HasClassicalHausdorffWeight.congr_ae {K₁ K₂ : ℝ → ℂ}
    (hK : K₁ =ᵐ[volume] K₂) (h : HasClassicalHausdorffWeight K₁) :
    HasClassicalHausdorffWeight K₂ := by
  rw [hasClassicalHausdorffWeight_iff_inv] at h ⊢
  exact h.congr_ae hK

/-- Real-valued norm integrability deduced from `HasClassicalHausdorffWeight`. -/
theorem HasClassicalHausdorffWeight.norm_integrable {K : ℝ → ℂ}
    (h : HasClassicalHausdorffWeight K) :
    Integrable (fun u : ℝ ↦ ‖K u‖ * Real.sqrt |u|) volume := by
  have hfun : (fun u : ℝ ↦ ‖K u‖ * Real.sqrt |u|) =
      fun u : ℝ ↦ ‖K u‖ / Real.sqrt |u⁻¹| := by
    funext u
    rw [abs_inv, Real.sqrt_inv, div_inv_eq_mul]
  rw [hfun]
  exact ((hasClassicalHausdorffWeight_iff_inv K).mp h).norm_integrable

end Weights

/-! ### Generalized Minkowski Estimate and Operator Construction -/

section OperatorConstruction

private lemma lintegral_comp_mul_right (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ x : ℝ, g (x * c) ∂volume = ENNReal.ofReal |c|⁻¹ * ∫⁻ y : ℝ, g y ∂volume := by
  have h := Measure.lintegral_comp_smul (volume : Measure ℝ) g hc
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv] at h
  simpa only [mul_comm c] using h

private lemma ae_comp_mul_scale_ae {a : ℝ → ℝ} (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) {ϕ₁ ϕ₂ : ℝ → ℂ} (hϕ : ϕ₁ =ᵐ[volume] ϕ₂) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂volume, ϕ₁ (x * a u) = ϕ₂ (x * a u) := by
  let N : Set ℝ := toMeasurable (volume : Measure ℝ) {y : ℝ | ϕ₁ y ≠ ϕ₂ y}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hϕ
  have hsub : {y : ℝ | ϕ₁ y ≠ ϕ₂ y} ⊆ N := subset_toMeasurable _ _
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * a p.2 ∈ N}
  have hEm : MeasurableSet E := hNm.preimage (measurable_fst.mul (ha.comp measurable_snd))
  have hE0 : (volume.prod volume) E = 0 := by
    rw [Measure.prod_apply_symm hEm]
    have hslice : (fun u : ℝ ↦ volume {x : ℝ | (x, u) ∈ E}) =ᵐ[volume] 0 := by
      filter_upwards [ha_ne] with u hu
      have hset : {x : ℝ | (x, u) ∈ E} = (fun x : ℝ ↦ a u • x) ⁻¹' N := by
        ext x
        simp [E, smul_eq_mul, mul_comm x (a u)]
      rw [hset, Measure.addHaar_preimage_smul volume hu N, hN0, mul_zero]
      rfl
    change ∫⁻ u : ℝ, volume {x : ℝ | (x, u) ∈ E} ∂volume = 0
    have hzero : (fun u : ℝ ↦ volume {x : ℝ | (x, u) ∈ E}) =ᵐ[volume] fun _ ↦ 0 := hslice
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 * a p.2 ∉ N := by
    rw [ae_iff]
    convert hE0 using 2
    ext p
    simp [E]
  exact (Measure.ae_ae_of_ae_prod hprod).mono fun x hx ↦
    hx.mono fun u hu ↦ by_contra fun hne ↦ hu (hsub hne)

/-- Generalized Minkowski $L^2(\mathbb{R})$ estimate for the Hausdorff kernel: for any
$f \in L^2(\mathbb{R})$,
$\int_{\mathbb{R}} \left(\int_{\mathbb{R}} \|K(u) f(x a(u))\| \, du\right)^2 \, dx \le
\left(\int_{\mathbb{R}} \frac{\|K(u)\|}{|a(u)|^{1/2}} \, du\right)^2
\int_{\mathbb{R}} \|f(y)\|^2 \, dy$. -/
theorem hausdorffOp_lintegral_enorm_sq_le (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2 ∂volume ≤
      (ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)) ^ 2 *
        ∫⁻ y : ℝ, ‖f y‖ₑ ^ 2 ∂volume := by
  have hf_meas : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ ‖K p.2 * f (p.1 * a p.2)‖ₑ) :=
    ((hK.comp measurable_snd).mul
      (hf_meas.comp (measurable_fst.mul (ha.comp measurable_snd)))).eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := volume)
    (f := fun x u ↦ ‖K u * f (x * a u)‖ₑ) hjoint.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  have hmink_sq :
      ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ (2 : ℝ) ∂volume ≤
        (∫⁻ u : ℝ, (∫⁻ x : ℝ, ‖K u * f (x * a u)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ∂volume) ^
          (2 : ℝ) := by
    have hpow := ENNReal.rpow_le_rpow hmink (by positivity : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
    exact hpow
  have hinner :
      (fun u : ℝ ↦ (∫⁻ x : ℝ, ‖K u * f (x * a u)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) =ᵐ[volume]
        fun u : ℝ ↦ ENNReal.ofReal (‖K u‖ / Real.sqrt |a u|) *
          (∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
    filter_upwards [ha_ne] with u hu
    have hfx : ∀ x : ℝ, ‖K u * f (x * a u)‖ₑ ^ (2 : ℝ) =
        ‖K u‖ₑ ^ (2 : ℝ) * ‖f (x * a u)‖ₑ ^ (2 : ℝ) := fun x ↦ by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hmf : Measurable (fun y : ℝ ↦ ‖f y‖ₑ ^ (2 : ℝ)) :=
      (hf_meas.eNorm).pow_const 2
    have hmfu : Measurable (fun x : ℝ ↦ ‖f (x * a u)‖ₑ ^ (2 : ℝ)) :=
      hmf.comp (measurable_id.mul_const (a u))
    simp_rw [hfx]
    rw [lintegral_const_mul _ hmfu, lintegral_comp_mul_right (fun y : ℝ ↦ ‖f y‖ₑ ^ (2 : ℝ)) hu]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity),
      Real.inv_rpow (abs_nonneg _), ← Real.sqrt_eq_rpow, ← ofReal_norm,
      ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← div_eq_mul_inv]
  have hM_eq : ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|) =
      ∫⁻ u : ℝ, ENNReal.ofReal (‖K u‖ / Real.sqrt |a u|) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hK_int.norm_integrable
      (ae_of_all _ fun u ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hm_w : Measurable (fun u : ℝ ↦ ENNReal.ofReal (‖K u‖ / Real.sqrt |a u|)) :=
    ENNReal.measurable_ofReal.comp (hK.norm.div (continuous_abs.measurable.comp ha).sqrt)
  have hRHS :
      ∫⁻ u : ℝ, (∫⁻ x : ℝ, ‖K u * f (x * a u)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ∂volume =
        ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|) *
          (∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
    rw [lintegral_congr_ae hinner, lintegral_mul_const _ hm_w, hM_eq]
  rw [hRHS, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hmink_sq
  simpa only [ENNReal.rpow_two] using hmink_sq

/-- Almost-everywhere integrability of $u \mapsto K(u) f(x a(u))$ for $f \in L^2(\mathbb{R})$
under the weight condition `HasHausdorffWeight K a`. -/
theorem hausdorffOp_integrable_ae (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂volume, Integrable (fun u : ℝ ↦ K u * f (x * a u)) volume := by
  have hf_meas : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 * a p.2)) :=
    (hK.comp measurable_snd).mul (hf_meas.comp (measurable_fst.mul (ha.comp measurable_snd)))
  have hfin_f : ∫⁻ y : ℝ, ‖f y‖ₑ ^ 2 ∂volume < ∞ := by
    have h2 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)
    have hne : eLpNorm (f : ℝ → ℂ) 2 volume ≠ ∞ := Lp.eLpNorm_ne_top f
    rw [h2, ENNReal.toReal_ofNat] at hne
    have hsq : ((∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by positivity) hne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hsq
    simpa only [ENNReal.rpow_two] using hsq
  have hfin_int : ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2 ∂volume < ∞ :=
    (hausdorffOp_lintegral_enorm_sq_le K a hK ha ha_ne hK_int f).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hfin_f)
  have hm_outer : Measurable fun x : ℝ ↦ (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2 :=
    (hjoint.eNorm.lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top hm_outer hfin_int.ne] with x hx
  have hx1 : ∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hx
    simp at hx
  exact ⟨(hjoint.comp measurable_prodMk_left).aestronglyMeasurable, hx1⟩

private lemma eLpNorm_hausdorffOp_le (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    eLpNorm (fun x : ℝ ↦ ∫ u : ℝ, K u * f (x * a u)) 2 volume ≤
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|) *
        eLpNorm (f : ℝ → ℂ) 2 volume := by
  have hf_meas : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hjoint : StronglyMeasurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 * a p.2)) :=
    ((hK.comp measurable_snd).mul
      (hf_meas.comp (measurable_fst.mul (ha.comp measurable_snd)))).stronglyMeasurable
  have hTf_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∫ u : ℝ, K u * f (x * a u)) volume :=
    hjoint.integral_prod_right'.aestronglyMeasurable
  have hbound := hausdorffOp_lintegral_enorm_sq_le K a hK ha ha_ne hK_int f
  have hpt : ∫⁻ x : ℝ, ‖∫ u : ℝ, K u * f (x * a u)‖ₑ ^ (2 : ℝ) ∂volume ≤
      (ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)) ^ (2 : ℝ) *
        ∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) ∂volume := by
    calc ∫⁻ x : ℝ, ‖∫ u : ℝ, K u * f (x * a u)‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ (2 : ℝ) ∂volume :=
          lintegral_mono fun x ↦
            ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by positivity)
      _ ≤ (ENNReal.ofReal (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)) ^ (2 : ℝ) *
            ∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) ∂volume := by
          simpa only [ENNReal.rpow_two] using hbound
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hTf_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofNat]
  have hpow := ENNReal.rpow_le_rpow hpt (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num), ENNReal.rpow_one] at hpow
  exact hpow

/-- Square-integrability of $x \mapsto \int_{\mathbb{R}} K(u) f(x a(u)) \, du$ for
$f \in L^2(\mathbb{R})$ under `HasHausdorffWeight K a`. -/
theorem memLp_hausdorffOp (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ ∫ u : ℝ, K u * f (x * a u)) 2 volume :=
  (eLpNorm_hausdorffOp_le K a hK ha ha_ne hK_int f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

private lemma norm_toLp_hausdorffOp_le (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖(memLp_hausdorffOp K a hK ha ha_ne hK_int f).toLp _‖ ≤
      (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|) * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hM_nonneg : 0 ≤ ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| :=
    integral_nonneg fun u ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (eLpNorm_hausdorffOp_le K a hK ha ha_ne hK_int f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg] at hle

private def hausdorffLinearMap (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_hausdorffOp K a hK ha ha_ne hK_int f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    refine ((memLp_hausdorffOp K a hK ha ha_ne hK_int (f + g)).coeFn_toLp).trans ?_
    refine .trans ?_ (Lp.coeFn_add _ _).symm
    have hf_int := hausdorffOp_integrable_ae K a hK ha ha_ne hK_int f
    have hg_int := hausdorffOp_integrable_ae K a hK ha ha_ne hK_int g
    have hfg_ae := ae_comp_mul_scale_ae ha ha_ne (Lp.coeFn_add f g)
    have hcoe_f := (memLp_hausdorffOp K a hK ha ha_ne hK_int f).coeFn_toLp
    have hcoe_g := (memLp_hausdorffOp K a hK ha ha_ne hK_int g).coeFn_toLp
    filter_upwards [hf_int, hg_int, hfg_ae, hcoe_f, hcoe_g] with x hfx hgx hfg hx1 hx2
    rw [Pi.add_apply, hx1, hx2, ← integral_add hfx hgx]
    exact integral_congr_ae (hfg.mono fun u hu ↦ by dsimp only; rw [hu, Pi.add_apply, mul_add])
  map_smul' c f := by
    refine Lp.ext ?_
    refine ((memLp_hausdorffOp K a hK ha ha_ne hK_int (c • f)).coeFn_toLp).trans ?_
    refine .trans ?_ (Lp.coeFn_smul _ _).symm
    have hf_int := hausdorffOp_integrable_ae K a hK ha ha_ne hK_int f
    have hcf_ae := ae_comp_mul_scale_ae ha ha_ne (Lp.coeFn_smul c f)
    have hcoe_f := (memLp_hausdorffOp K a hK ha ha_ne hK_int f).coeFn_toLp
    filter_upwards [hf_int, hcf_ae, hcoe_f] with x hfx hcf hx1
    rw [RingHom.id_apply, Pi.smul_apply, hx1, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae
      (hcf.mono fun u hu ↦ by dsimp only; rw [hu, Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Generalized Hausdorff operator $\mathcal{H}_{K,a}$ acting as a bounded linear operator on
$L^2(\mathbb{R})$, given almost everywhere by
$(\mathcal{H}_{K,a} f)(x) = \int_{\mathbb{R}} K(u) f(x a(u)) \, du$. -/
def hausdorffOp (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (hausdorffLinearMap K a hK ha ha_ne hK_int).mkContinuous
    (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)
    (fun f ↦ norm_toLp_hausdorffOp_le K a hK ha ha_ne hK_int f)

/-- Almost-everywhere evaluation formula for `hausdorffOp`:
`(hausdorffOp K a hK ha ha_ne hK_int f : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ u : ℝ, K u * f (x * a u)`. -/
theorem hausdorffOp_apply_ae (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (hausdorffOp K a hK ha ha_ne hK_int f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ∫ u : ℝ, K u * f (x * a u) :=
  (memLp_hausdorffOp K a hK ha ha_ne hK_int f).coeFn_toLp

/-- Operator norm bound for `hausdorffOp`:
`‖hausdorffOp K a hK ha ha_ne hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|`. -/
theorem norm_hausdorffOp_le (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    ‖hausdorffOp K a hK ha ha_ne hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| :=
  LinearMap.mkContinuous_norm_le _
    (integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) _

/-- The generalized Hausdorff operator with zero kernel is the zero operator. -/
@[simp]
theorem hausdorffOp_zero (a : ℝ → ℝ) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) :
    hausdorffOp (0 : ℝ → ℂ) a measurable_zero ha ha_ne (HasHausdorffWeight.zero a) = 0 := by
  ext1 f
  refine Lp.ext ?_
  refine (hausdorffOp_apply_ae _ a measurable_zero ha ha_ne _ f).trans ?_
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx
  rw [zero_apply, hx]
  simp

/-- Additivity of `hausdorffOp` in the kernel `K`. -/
theorem hausdorffOp_add {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    hausdorffOp (K₁ + K₂) a (hK₁.add hK₂) ha ha_ne (h₁.add h₂) =
      hausdorffOp K₁ a hK₁ ha ha_ne h₁ + hausdorffOp K₂ a hK₂ ha ha_ne h₂ := by
  ext1 f
  refine Lp.ext ?_
  rw [add_apply]
  refine (hausdorffOp_apply_ae _ a _ ha ha_ne _ f).trans ?_
  refine .trans ?_ (Lp.coeFn_add _ _).symm
  have h1 := hausdorffOp_integrable_ae K₁ a hK₁ ha ha_ne h₁ f
  have h2 := hausdorffOp_integrable_ae K₂ a hK₂ ha ha_ne h₂ f
  have hae1 := hausdorffOp_apply_ae K₁ a hK₁ ha ha_ne h₁ f
  have hae2 := hausdorffOp_apply_ae K₂ a hK₂ ha ha_ne h₂ f
  filter_upwards [h1, h2, hae1, hae2] with x hx1 hx2 hfx1 hfx2
  rw [Pi.add_apply, hfx1, hfx2]
  simp only [Pi.add_apply, add_mul]
  exact integral_add hx1 hx2

/-- Complex homogeneity of `hausdorffOp` in the kernel `K`. -/
theorem hausdorffOp_smul {K : ℝ → ℂ} {a : ℝ → ℝ} (c : ℂ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    hausdorffOp (c • K) a (hK.const_smul c) ha ha_ne (hK_int.smul c) =
      c • hausdorffOp K a hK ha ha_ne hK_int := by
  ext1 f
  refine Lp.ext ?_
  rw [smul_apply]
  refine (hausdorffOp_apply_ae _ a _ ha ha_ne _ f).trans ?_
  refine .trans ?_ (Lp.coeFn_smul _ _).symm
  have hae := hausdorffOp_apply_ae K a hK ha ha_ne hK_int f
  filter_upwards [hae] with x hx
  rw [Pi.smul_apply, smul_eq_mul, hx]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Negation of `hausdorffOp` in the kernel `K`. -/
theorem hausdorffOp_neg {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    hausdorffOp (-K) a hK.neg ha ha_ne hK_int.neg =
      -hausdorffOp K a hK ha ha_ne hK_int := by
  ext1 f
  refine Lp.ext ?_
  rw [neg_apply]
  refine (hausdorffOp_apply_ae _ a _ ha ha_ne _ f).trans ?_
  refine .trans ?_ (Lp.coeFn_neg _).symm
  have hae := hausdorffOp_apply_ae K a hK ha ha_ne hK_int f
  filter_upwards [hae] with x hx
  rw [Pi.neg_apply, hx]
  simp only [Pi.neg_apply, neg_mul, integral_neg]

/-- Subtraction of `hausdorffOp` in the kernel `K`. -/
theorem hausdorffOp_sub {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    hausdorffOp (K₁ - K₂) a (hK₁.sub hK₂) ha ha_ne (h₁.sub h₂) =
      hausdorffOp K₁ a hK₁ ha ha_ne h₁ - hausdorffOp K₂ a hK₂ ha ha_ne h₂ := by
  ext1 f
  refine Lp.ext ?_
  rw [sub_apply]
  refine (hausdorffOp_apply_ae _ a _ ha ha_ne _ f).trans ?_
  refine .trans ?_ (Lp.coeFn_sub _ _).symm
  have h1 := hausdorffOp_integrable_ae K₁ a hK₁ ha ha_ne h₁ f
  have h2 := hausdorffOp_integrable_ae K₂ a hK₂ ha ha_ne h₂ f
  have hae1 := hausdorffOp_apply_ae K₁ a hK₁ ha ha_ne h₁ f
  have hae2 := hausdorffOp_apply_ae K₂ a hK₂ ha ha_ne h₂ f
  filter_upwards [h1, h2, hae1, hae2] with x hx1 hx2 hfx1 hfx2
  rw [Pi.sub_apply, hfx1, hfx2]
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub hx1 hx2

/-- Almost-everywhere congruence of `hausdorffOp` in the kernel `K`. -/
theorem hausdorffOp_congr_ae {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a)
    (hK : K₁ =ᵐ[volume] K₂) :
    hausdorffOp K₁ a hK₁ ha ha_ne h₁ = hausdorffOp K₂ a hK₂ ha ha_ne h₂ := by
  ext1 f
  refine Lp.ext ?_
  refine (hausdorffOp_apply_ae K₁ a hK₁ ha ha_ne h₁ f).trans ?_
  refine .trans ?_ (hausdorffOp_apply_ae K₂ a hK₂ ha ha_ne h₂ f).symm
  filter_upwards with x
  exact integral_congr_ae (hK.mono fun u hu ↦ by simp [hu])

/-- Almost-everywhere congruence of `hausdorffOp` in the scaling function `a`. -/
theorem hausdorffOp_congr_scale_ae {K : ℝ → ℂ} {a₁ a₂ : ℝ → ℝ}
    (hK : Measurable K) (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (ha₁_ne : ∀ᵐ u ∂volume, a₁ u ≠ 0) (ha₂_ne : ∀ᵐ u ∂volume, a₂ u ≠ 0)
    (h₁ : HasHausdorffWeight K a₁) (h₂ : HasHausdorffWeight K a₂)
    (ha : a₁ =ᵐ[volume] a₂) :
    hausdorffOp K a₁ hK ha₁ ha₁_ne h₁ = hausdorffOp K a₂ hK ha₂ ha₂_ne h₂ := by
  ext1 f
  refine Lp.ext ?_
  refine (hausdorffOp_apply_ae K a₁ hK ha₁ ha₁_ne h₁ f).trans ?_
  refine .trans ?_ (hausdorffOp_apply_ae K a₂ hK ha₂ ha₂_ne h₂ f).symm
  filter_upwards with x
  exact integral_congr_ae (ha.mono fun u hu ↦ by simp [hu])

end OperatorConstruction

/-! ### Classical Hausdorff Operator and Operator Sets -/

section ClassicalAndSets

private lemma ae_inv_ne_zero : ∀ᵐ u : ℝ ∂volume, u⁻¹ ≠ 0 := by
  rw [ae_iff]
  have hset : {u : ℝ | ¬u⁻¹ ≠ 0} = ({0} : Set ℝ) := by
    ext u
    simp
  rw [hset, Real.volume_singleton]

/-- Classical Hausdorff operator $\mathcal{H}_K$ acting on $L^2(\mathbb{R})$, given almost
everywhere by $(\mathcal{H}_K f)(x) = \int_{\mathbb{R}} K(u) f(x / u) \, du$. -/
def hausdorffClassicalOp (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hausdorffOp K (fun u ↦ u⁻¹) hK measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int)

/-- Identification of `hausdorffClassicalOp` with `hausdorffOp` at `a(u) = u⁻¹`. -/
theorem hausdorffClassicalOp_eq_hausdorffOp (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) (ha_ne : ∀ᵐ u : ℝ ∂volume, u⁻¹ ≠ 0) :
    hausdorffClassicalOp K hK hK_int =
      hausdorffOp K (fun u ↦ u⁻¹) hK measurable_inv ha_ne
        ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int) :=
  (rfl)

/-- Almost-everywhere evaluation formula for `hausdorffClassicalOp`:
`(hausdorffClassicalOp K hK hK_int f : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ u : ℝ, K u * f (x / u)`. -/
theorem hausdorffClassicalOp_apply_ae (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (hausdorffClassicalOp K hK hK_int f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ∫ u : ℝ, K u * f (x / u) := by
  rw [hausdorffClassicalOp_eq_hausdorffOp K hK hK_int ae_inv_ne_zero]
  simpa only [div_eq_mul_inv] using
    hausdorffOp_apply_ae K (fun u ↦ u⁻¹) hK measurable_inv ae_inv_ne_zero
      ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int) f

/-- Operator norm bound for `hausdorffClassicalOp`:
`‖hausdorffClassicalOp K hK hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ * Real.sqrt |u|`. -/
theorem norm_hausdorffClassicalOp_le (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) :
    ‖hausdorffClassicalOp K hK hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ * Real.sqrt |u| := by
  rw [hausdorffClassicalOp_eq_hausdorffOp K hK hK_int ae_inv_ne_zero]
  have hfun : (fun u : ℝ ↦ ‖K u‖ / Real.sqrt |u⁻¹|) = fun u : ℝ ↦ ‖K u‖ * Real.sqrt |u| := by
    funext u
    rw [abs_inv, Real.sqrt_inv, div_inv_eq_mul]
  simpa only [hfun] using
    norm_hausdorffOp_le K (fun u ↦ u⁻¹) hK measurable_inv ae_inv_ne_zero
      ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int)

/-- The classical Hausdorff operator with zero kernel is the zero operator. -/
@[simp]
theorem hausdorffClassicalOp_zero :
    hausdorffClassicalOp (0 : ℝ → ℂ) measurable_zero HasClassicalHausdorffWeight.zero = 0 :=
  hausdorffOp_zero (fun u ↦ u⁻¹) measurable_inv ae_inv_ne_zero

/-- Additivity of `hausdorffClassicalOp` in the kernel `K`. -/
theorem hausdorffClassicalOp_add {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasClassicalHausdorffWeight K₁) (h₂ : HasClassicalHausdorffWeight K₂) :
    hausdorffClassicalOp (K₁ + K₂) (hK₁.add hK₂) (h₁.add h₂) =
      hausdorffClassicalOp K₁ hK₁ h₁ + hausdorffClassicalOp K₂ hK₂ h₂ :=
  hausdorffOp_add hK₁ hK₂ measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K₁).mp h₁)
    ((hasClassicalHausdorffWeight_iff_inv K₂).mp h₂)

/-- Complex homogeneity of `hausdorffClassicalOp` in the kernel `K`. -/
theorem hausdorffClassicalOp_smul {K : ℝ → ℂ} (c : ℂ) (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) :
    hausdorffClassicalOp (c • K) (hK.const_smul c) (hK_int.smul c) =
      c • hausdorffClassicalOp K hK hK_int :=
  hausdorffOp_smul c hK measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int)

/-- Negation of `hausdorffClassicalOp` in the kernel `K`. -/
theorem hausdorffClassicalOp_neg {K : ℝ → ℂ} (hK : Measurable K)
    (hK_int : HasClassicalHausdorffWeight K) :
    hausdorffClassicalOp (-K) hK.neg hK_int.neg = -hausdorffClassicalOp K hK hK_int :=
  hausdorffOp_neg hK measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K).mp hK_int)

/-- Subtraction of `hausdorffClassicalOp` in the kernel `K`. -/
theorem hausdorffClassicalOp_sub {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasClassicalHausdorffWeight K₁) (h₂ : HasClassicalHausdorffWeight K₂) :
    hausdorffClassicalOp (K₁ - K₂) (hK₁.sub hK₂) (h₁.sub h₂) =
      hausdorffClassicalOp K₁ hK₁ h₁ - hausdorffClassicalOp K₂ hK₂ h₂ :=
  hausdorffOp_sub hK₁ hK₂ measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K₁).mp h₁)
    ((hasClassicalHausdorffWeight_iff_inv K₂).mp h₂)

/-- Almost-everywhere congruence of `hausdorffClassicalOp` in the kernel `K`. -/
theorem hausdorffClassicalOp_congr_ae {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasClassicalHausdorffWeight K₁) (h₂ : HasClassicalHausdorffWeight K₂)
    (hK : K₁ =ᵐ[volume] K₂) :
    hausdorffClassicalOp K₁ hK₁ h₁ = hausdorffClassicalOp K₂ hK₂ h₂ :=
  hausdorffOp_congr_ae hK₁ hK₂ measurable_inv ae_inv_ne_zero
    ((hasClassicalHausdorffWeight_iff_inv K₁).mp h₁)
    ((hasClassicalHausdorffWeight_iff_inv K₂).mp h₂) hK

/-- The set $\mathcal{A}_a$ of generalized Hausdorff operators `hausdorffOp K a` on
$L^2(\mathbb{R})$ with measurable kernel $K$ satisfying `HasHausdorffWeight K a`. -/
def hausdorffAlgebraSet (a : ℝ → ℝ) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) :
    Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  {T | ∃ (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a),
    T = hausdorffOp K a hK ha ha_ne hK_int}

/-- The set $\mathcal{A}$ of classical Hausdorff operators `hausdorffClassicalOp K` on
$L^2(\mathbb{R})$ with measurable kernel $K$ satisfying `HasClassicalHausdorffWeight K`. -/
def classicalHausdorffAlgebraSet :
    Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  {T | ∃ (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasClassicalHausdorffWeight K),
    T = hausdorffClassicalOp K hK hK_int}

/-- Membership characterization for `hausdorffAlgebraSet`. -/
theorem mem_hausdorffAlgebraSet_iff (a : ℝ → ℝ) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ hausdorffAlgebraSet a ha ha_ne ↔
      ∃ (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a),
        T = hausdorffOp K a hK ha ha_ne hK_int :=
  Iff.rfl

/-- Membership characterization for `classicalHausdorffAlgebraSet`. -/
theorem mem_classicalHausdorffAlgebraSet_iff
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ classicalHausdorffAlgebraSet ↔
      ∃ (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasClassicalHausdorffWeight K),
        T = hausdorffClassicalOp K hK hK_int :=
  Iff.rfl

/-- Membership of `hausdorffOp K a ...` in `hausdorffAlgebraSet a ...`. -/
theorem hausdorffOp_mem_hausdorffAlgebraSet (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    hausdorffOp K a hK ha ha_ne hK_int ∈ hausdorffAlgebraSet a ha ha_ne :=
  ⟨K, hK, hK_int, rfl⟩

/-- Membership of `hausdorffClassicalOp K ...` in `classicalHausdorffAlgebraSet`. -/
theorem hausdorffClassicalOp_mem_classicalHausdorffAlgebraSet (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasClassicalHausdorffWeight K) :
    hausdorffClassicalOp K hK hK_int ∈ classicalHausdorffAlgebraSet :=
  ⟨K, hK, hK_int, rfl⟩

/-- Identification of `classicalHausdorffAlgebraSet` with `hausdorffAlgebraSet` at
`a(u) = u⁻¹`. -/
theorem classicalHausdorffAlgebraSet_eq (ha_ne : ∀ᵐ u : ℝ ∂volume, u⁻¹ ≠ 0) :
    classicalHausdorffAlgebraSet = hausdorffAlgebraSet (fun u ↦ u⁻¹) measurable_inv ha_ne := by
  ext T
  constructor
  · rintro ⟨K, hK, hK_int, rfl⟩
    exact ⟨K, hK, (hasClassicalHausdorffWeight_iff_inv K).mp hK_int,
      hausdorffClassicalOp_eq_hausdorffOp K hK hK_int ha_ne⟩
  · rintro ⟨K, hK, hK_int, rfl⟩
    exact ⟨K, hK, (hasClassicalHausdorffWeight_iff_inv K).mpr hK_int,
      (hausdorffClassicalOp_eq_hausdorffOp K hK _ ha_ne).symm⟩

/-- The zero operator belongs to `hausdorffAlgebraSet a ha ha_ne`. -/
@[simp]
theorem zero_mem_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) :
    (0 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∈
      hausdorffAlgebraSet a ha ha_ne :=
  ⟨0, measurable_zero, HasHausdorffWeight.zero a, (hausdorffOp_zero a ha ha_ne).symm⟩

/-- Closure of `hausdorffAlgebraSet` under operator addition. -/
theorem add_mem_hausdorffAlgebraSet {a : ℝ → ℝ} {ha : Measurable a}
    {ha_ne : ∀ᵐ u ∂volume, a u ≠ 0}
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha ha_ne) (h₂ : T₂ ∈ hausdorffAlgebraSet a ha ha_ne) :
    T₁ + T₂ ∈ hausdorffAlgebraSet a ha ha_ne := by
  rcases h₁ with ⟨K₁, hK₁, hW₁, rfl⟩
  rcases h₂ with ⟨K₂, hK₂, hW₂, rfl⟩
  exact ⟨K₁ + K₂, hK₁.add hK₂, hW₁.add hW₂,
    (hausdorffOp_add hK₁ hK₂ ha ha_ne hW₁ hW₂).symm⟩

/-- Closure of `hausdorffAlgebraSet` under complex scalar multiplication. -/
theorem smul_mem_hausdorffAlgebraSet {a : ℝ → ℝ} {ha : Measurable a}
    {ha_ne : ∀ᵐ u ∂volume, a u ≠ 0} (c : ℂ)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : T ∈ hausdorffAlgebraSet a ha ha_ne) :
    c • T ∈ hausdorffAlgebraSet a ha ha_ne := by
  rcases h with ⟨K, hK, hW, rfl⟩
  exact ⟨c • K, hK.const_smul c, hW.smul c, (hausdorffOp_smul c hK ha ha_ne hW).symm⟩

/-- Closure of `hausdorffAlgebraSet` under operator negation. -/
theorem neg_mem_hausdorffAlgebraSet {a : ℝ → ℝ} {ha : Measurable a}
    {ha_ne : ∀ᵐ u ∂volume, a u ≠ 0}
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : T ∈ hausdorffAlgebraSet a ha ha_ne) :
    -T ∈ hausdorffAlgebraSet a ha ha_ne := by
  rcases h with ⟨K, hK, hW, rfl⟩
  exact ⟨-K, hK.neg, hW.neg, (hausdorffOp_neg hK ha ha_ne hW).symm⟩

/-- Closure of `hausdorffAlgebraSet` under operator subtraction. -/
theorem sub_mem_hausdorffAlgebraSet {a : ℝ → ℝ} {ha : Measurable a}
    {ha_ne : ∀ᵐ u ∂volume, a u ≠ 0}
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha ha_ne) (h₂ : T₂ ∈ hausdorffAlgebraSet a ha ha_ne) :
    T₁ - T₂ ∈ hausdorffAlgebraSet a ha ha_ne := by
  rcases h₁ with ⟨K₁, hK₁, hW₁, rfl⟩
  rcases h₂ with ⟨K₂, hK₂, hW₂, rfl⟩
  exact ⟨K₁ - K₂, hK₁.sub hK₂, hW₁.sub hW₂,
    (hausdorffOp_sub hK₁ hK₂ ha ha_ne hW₁ hW₂).symm⟩

/-- The zero operator belongs to `classicalHausdorffAlgebraSet`. -/
@[simp]
theorem zero_mem_classicalHausdorffAlgebraSet :
    (0 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∈
      classicalHausdorffAlgebraSet :=
  ⟨0, measurable_zero, HasClassicalHausdorffWeight.zero, hausdorffClassicalOp_zero.symm⟩

/-- Closure of `classicalHausdorffAlgebraSet` under operator addition. -/
theorem add_mem_classicalHausdorffAlgebraSet
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ classicalHausdorffAlgebraSet) (h₂ : T₂ ∈ classicalHausdorffAlgebraSet) :
    T₁ + T₂ ∈ classicalHausdorffAlgebraSet := by
  rcases h₁ with ⟨K₁, hK₁, hW₁, rfl⟩
  rcases h₂ with ⟨K₂, hK₂, hW₂, rfl⟩
  exact ⟨K₁ + K₂, hK₁.add hK₂, hW₁.add hW₂, (hausdorffClassicalOp_add hK₁ hK₂ hW₁ hW₂).symm⟩

/-- Closure of `classicalHausdorffAlgebraSet` under complex scalar multiplication. -/
theorem smul_mem_classicalHausdorffAlgebraSet (c : ℂ)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : T ∈ classicalHausdorffAlgebraSet) :
    c • T ∈ classicalHausdorffAlgebraSet := by
  rcases h with ⟨K, hK, hW, rfl⟩
  exact ⟨c • K, hK.const_smul c, hW.smul c, (hausdorffClassicalOp_smul c hK hW).symm⟩

/-- Closure of `classicalHausdorffAlgebraSet` under operator negation. -/
theorem neg_mem_classicalHausdorffAlgebraSet
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : T ∈ classicalHausdorffAlgebraSet) :
    -T ∈ classicalHausdorffAlgebraSet := by
  rcases h with ⟨K, hK, hW, rfl⟩
  exact ⟨-K, hK.neg, hW.neg, (hausdorffClassicalOp_neg hK hW).symm⟩

/-- Closure of `classicalHausdorffAlgebraSet` under operator subtraction. -/
theorem sub_mem_classicalHausdorffAlgebraSet
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ classicalHausdorffAlgebraSet) (h₂ : T₂ ∈ classicalHausdorffAlgebraSet) :
    T₁ - T₂ ∈ classicalHausdorffAlgebraSet := by
  rcases h₁ with ⟨K₁, hK₁, hW₁, rfl⟩
  rcases h₂ with ⟨K₂, hK₂, hW₂, rfl⟩
  exact ⟨K₁ - K₂, hK₁.sub hK₂, hW₁.sub hW₂, (hausdorffClassicalOp_sub hK₁ hK₂ hW₁ hW₂).symm⟩

end ClassicalAndSets

end Papers.arxiv_2306_14000
