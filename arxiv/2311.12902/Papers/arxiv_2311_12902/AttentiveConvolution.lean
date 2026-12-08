module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu,
   "Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant
   Attention in Fourier Neural Operators", arXiv:2311.12902 (v2),
   https://arxiv.org/abs/2311.12902v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12902.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Translation Equivariance of Attentive Convolution (`arXiv:2311.12902v2`)

Formalization of the translation equivariance theory for attentive convolution and factorized
spatial-channel attention in `arXiv:2311.12902v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Translation group action & standard convolution equivariance**: `transAct_zero`,
   `transAct_add`, `transAct_neg_transAct`, `transAct_convKernelIntegralOp`, and
   `transAct_convolution`.
2. **Sufficiency of kernel translation-equivariance**:
   `attentiveConv_equivariant_of_kernel_equivariant` and multi-channel
   `attentiveConvMulti_equivariant_of_kernel_equivariant`.
3. **Counterexample to unrestricted necessity & sharp repaired equivalence**:
   `not_theorem1_necessity_general` constructs an explicit `L²` input-dependent attention
   operator whose attentive convolution is identically zero (hence translation-equivariant) while
   the attention kernel fails equivariance; `kernel_equivariant_iff_attentiveConv_equivariant`
   establishes the sharp `↔` equivalence for continuous input-independent kernels against a
   continuous nonvanishing filter.
4. **Single-argument invariant attention & factorized spatial-channel reduction**:
   `invariant_output_attention_equivariant_iff`, `invariant_input_attention_equivariant_iff`,
   `attentiveConv_equivariant_of_output_attention_equivariant`,
   `attentiveConv_equivariant_of_input_attention_equivariant`,
   `attentiveConvMulti_factorized_eq_conv_reflect`, `attentiveConvMulti_factorized_eq_conv`,
   and `factorizedAttentiveConv_equivariant_of_equivariant`.

## Source correspondence

* `main.tex:294-296` (Equation (4)): `transAct_zero`, `transAct_add`, `transAct_neg_transAct`,
  `transAct_convKernelIntegralOp`, `transAct_convolution`.
* `main.tex:311-314` and `appendix.tex:107-133` (Equations (6) and (18)-(20), Theorem 1):
  `attentiveConv_equivariant_of_kernel_equivariant`,
  `attentiveConvMulti_equivariant_of_kernel_equivariant`, `not_theorem1_necessity_general`,
  `kernel_equivariant_iff_attentiveConv_equivariant`.
* `main.tex:315-316, 323` (Equation (7)): `invariant_output_attention_equivariant_iff`,
  `invariant_input_attention_equivariant_iff`,
  `attentiveConv_equivariant_of_output_attention_equivariant`,
  `attentiveConv_equivariant_of_input_attention_equivariant`,
  `attentiveConvMulti_factorized_eq_conv_reflect`, `attentiveConvMulti_factorized_eq_conv`,
  `factorizedAttentiveConv_equivariant_of_equivariant`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2311_12902

/-! ### Translation Group Action and Standard Convolution Equivariance -/

section TranslationEquivariance

variable {d : ℕ} {α : Type*}

/-- Translation by the zero vector acts as the identity on functions. -/
theorem transAct_zero (f : EuclideanSpace ℝ (Fin d) → α) :
    transAct 0 f = f :=
  funext fun x ↦ by simp

/-- The left translation action is a group action of `(EuclideanSpace ℝ (Fin d), +)`. -/
theorem transAct_add (y₁ y₂ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → α) :
    transAct (y₁ + y₂) f = transAct y₁ (transAct y₂ f) :=
  funext fun x ↦ by simp [sub_sub]

/-- Translating by `-y` inverts translating by `y`. -/
theorem transAct_neg_transAct (y : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → α) :
    transAct (-y) (transAct y f) = f :=
  funext fun x ↦ by simp

/-- Translation-invariant convolution kernel integral operators commute with `transAct`. -/
theorem transAct_convKernelIntegralOp (y : EuclideanSpace ℝ (Fin d))
    (κ f : EuclideanSpace ℝ (Fin d) → ℂ) :
    transAct y (convKernelIntegralOp κ f) = convKernelIntegralOp κ (transAct y f) := by
  funext x
  simp only [transAct_apply, convKernelIntegralOp_apply]
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin d) ↦ κ (x - y - z) * f z) y
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ κ (x - y - (z - y)) * f (z - y)) =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ κ (x - z) * f (z - y)) := by
    funext z
    congr 2
    abel
  rw [hrew] at hshift
  exact hshift.symm

/-- Standard Bochner convolution on `EuclideanSpace ℝ (Fin d)` commutes with left translation. -/
theorem transAct_convolution (y : EuclideanSpace ℝ (Fin d))
    (f ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    transAct y (MeasureTheory.convolution f ψ (ContinuousLinearMap.mul ℂ ℂ) volume) =
      MeasureTheory.convolution (transAct y f) ψ (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  simp only [transAct_apply, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun t : EuclideanSpace ℝ (Fin d) ↦ f t * ψ (x - y - t)) y
  have hrew : (fun t : EuclideanSpace ℝ (Fin d) ↦ f (t - y) * ψ (x - y - (t - y))) =
      (fun t : EuclideanSpace ℝ (Fin d) ↦ f (t - y) * ψ (x - t)) := by
    funext t
    congr 2
    abel
  rw [hrew] at hshift
  exact hshift.symm

end TranslationEquivariance

/-! ### Sufficiency of Attention Kernel Translation-Equivariance -/

section Sufficiency

variable {d : ℕ}

/-- If an attention operator `𝒜` satisfies `𝒜 (transAct xBar f) x x' = 𝒜 f (x - xBar) (x' - xBar)`,
then the single-channel attentive convolution `f ↦ attentiveConv (𝒜 f) ψ f` is
translation-equivariant. -/
theorem attentiveConv_equivariant_of_kernel_equivariant
    (𝒜 : (EuclideanSpace ℝ (Fin d) → ℂ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (h𝒜 : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (xBar x x' : EuclideanSpace ℝ (Fin d)),
      𝒜 (transAct xBar f) x x' = 𝒜 f (x - xBar) (x' - xBar))
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)) :
    attentiveConv (𝒜 (transAct xBar f)) ψ (transAct xBar f) =
      transAct xBar (attentiveConv (𝒜 f) ψ f) := by
  funext x
  simp only [attentiveConv_apply, transAct_apply, h𝒜]
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin d) ↦
      𝒜 f (x - xBar) z * f z * ψ (z - (x - xBar))) xBar
  have hrew :
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        𝒜 f (x - xBar) (x' - xBar) * f (x' - xBar) * ψ ((x' - xBar) - (x - xBar))) =
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        𝒜 f (x - xBar) (x' - xBar) * f (x' - xBar) * ψ (x' - x)) := by
    funext x'
    rw [sub_sub_sub_cancel_right]
  rw [hrew] at hshift
  exact hshift

/-- Multi-channel translation equivariance of attentive convolution under componentwise
translation-equivariance of the multi-channel attention operator `𝒜`. -/
theorem attentiveConvMulti_equivariant_of_kernel_equivariant {C_in C_out : ℕ}
    (𝒜 : (Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ) →
      Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (h𝒜 : ∀ (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
      (xBar : EuclideanSpace ℝ (Fin d)) (c : Fin C_out) (c' : Fin C_in)
      (x x' : EuclideanSpace ℝ (Fin d)),
      𝒜 (fun ch ↦ transAct xBar (f ch)) c c' x x' = 𝒜 f c c' (x - xBar) (x' - xBar))
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (xBar : EuclideanSpace ℝ (Fin d)) (c : Fin C_out) :
    attentiveConvMulti (𝒜 (fun ch ↦ transAct xBar (f ch))) ψ
        (fun ch ↦ transAct xBar (f ch)) c =
      transAct xBar (attentiveConvMulti (𝒜 f) ψ f c) := by
  funext x
  simp only [attentiveConvMulti_apply, transAct_apply, h𝒜]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin d) ↦
      𝒜 f c c' (x - xBar) z * ψ c c' (z - (x - xBar)) * f c' z) xBar
  have hrew :
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        𝒜 f c c' (x - xBar) (x' - xBar) * ψ c c' ((x' - xBar) - (x - xBar)) *
          f c' (x' - xBar)) =
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        𝒜 f c c' (x - xBar) (x' - xBar) * ψ c c' (x' - x) * f c' (x' - xBar)) := by
    funext x'
    rw [sub_sub_sub_cancel_right]
  rw [hrew] at hshift
  exact hshift

end Sufficiency

/-! ### Counterexample to Unrestricted Necessity and Sharp Repaired Equivalence -/

section CounterexampleAndRepairedTheorem

/-- Continuous compactly supported tent function `x ↦ max 0 (1 - ‖x‖)` on
`EuclideanSpace ℝ (Fin 1)` embedded into `ℂ`. -/
private def counterexampleBump1D (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ((max (0 : ℝ) (1 - ‖x‖) : ℝ) : ℂ)

private lemma continuous_counterexampleBump1D : Continuous counterexampleBump1D :=
  Complex.continuous_ofReal.comp (continuous_zero.max (continuous_const.sub continuous_norm))

private lemma hasCompactSupport_counterexampleBump1D :
    HasCompactSupport counterexampleBump1D := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  apply hx
  have hzero : max (0 : ℝ) (1 - ‖x‖) = 0 := max_eq_left (sub_nonpos.mpr hlt.le)
  simp [counterexampleBump1D, hzero]

private lemma memLp_two_counterexampleBump1D : MemLp counterexampleBump1D 2 volume :=
  continuous_counterexampleBump1D.memLp_of_hasCompactSupport
    hasCompactSupport_counterexampleBump1D

private lemma counterexampleBump1D_zero : counterexampleBump1D 0 = 1 := by
  simp [counterexampleBump1D]

private lemma counterexampleBump1D_eq_zero_of_one_lt_norm {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 1 < ‖x‖) : counterexampleBump1D x = 0 := by
  have hzero : max (0 : ℝ) (1 - ‖x‖) = 0 := max_eq_left (sub_nonpos.mpr hx.le)
  simp [counterexampleBump1D, hzero]

private lemma integral_norm_sq_counterexampleBump1D_pos :
    0 < ∫ y : EuclideanSpace ℝ (Fin 1), ‖counterexampleBump1D y‖ ^ 2 := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖counterexampleBump1D y‖ ^ 2) :=
    (continuous_norm.comp continuous_counterexampleBump1D).pow 2
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖counterexampleBump1D y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm memLp_two_counterexampleBump1D.aestronglyMeasurable).mp
      memLp_two_counterexampleBump1D
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg _) hint]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      Function.support (fun y ↦ ‖counterexampleBump1D y‖ ^ 2) := by
    simp [counterexampleBump1D_zero]
  exact (hcont.isOpen_support).measure_pos volume ⟨0, h0⟩

/-- Input-dependent attention operator on `EuclideanSpace ℝ (Fin 1)` whose attentive convolution
with the constant filter `1` vanishes identically on `L²`, while violating kernel
translation-equivariance. -/
private def counterexampleAttention1D
    (f : EuclideanSpace ℝ (Fin 1) → ℂ)
    (x x' : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ)) *
    ((∫ y : EuclideanSpace ℝ (Fin 1), ((‖f y‖ ^ 2 : ℝ) : ℂ)) * counterexampleBump1D x' -
      (∫ y : EuclideanSpace ℝ (Fin 1), counterexampleBump1D y * f y) * star (f x'))

private lemma counterexampleAttention1D_attentiveConv_eq_zero
    {f : EuclideanSpace ℝ (Fin 1) → ℂ} (hf2 : MemLp f 2 volume) :
    attentiveConv (counterexampleAttention1D f) (fun _ ↦ 1) f = 0 := by
  funext x
  simp only [attentiveConv_apply, transAct_apply, mul_one, Pi.zero_apply,
    counterexampleAttention1D]
  have hwf_int : Integrable (fun x' : EuclideanSpace ℝ (Fin 1) ↦
      counterexampleBump1D x' * f x') volume :=
    memLp_two_counterexampleBump1D.integrable_mul hf2
  have hff_int : Integrable (fun x' : EuclideanSpace ℝ (Fin 1) ↦
      star (f x') * f x') volume := by
    have hnorm : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ star (f x') * f x') =
        (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ((‖f x'‖ ^ 2 : ℝ) : ℂ)) := by
      funext x'
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hnorm]
    exact Complex.ofRealCLM.integrable_comp
      ((memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2)
  have hrew :
      (fun x' : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ((∫ y : EuclideanSpace ℝ (Fin 1), ((‖f y‖ ^ 2 : ℝ) : ℂ)) * counterexampleBump1D x' -
            (∫ y : EuclideanSpace ℝ (Fin 1), counterexampleBump1D y * f y) * star (f x')) *
          f x') =
      (fun x' : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ((∫ y : EuclideanSpace ℝ (Fin 1), ((‖f y‖ ^ 2 : ℝ) : ℂ)) *
              (counterexampleBump1D x' * f x') -
            (∫ y : EuclideanSpace ℝ (Fin 1), counterexampleBump1D y * f y) *
              (star (f x') * f x'))) := by
    funext x'
    ring
  rw [hrew, integral_const_mul, integral_sub (hwf_int.const_mul _) (hff_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have hstar_eq :
      (∫ x' : EuclideanSpace ℝ (Fin 1), star (f x') * f x') =
        ∫ y : EuclideanSpace ℝ (Fin 1), ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
    congr 1
    funext x'
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hstar_eq]
  ring

/-- Counterexample disproving the unrestricted necessity (`⇒`) direction when the attention
operator `𝒜` depends on the input function `f`: an input-dependent attention operator on
`EuclideanSpace ℝ (Fin 1)` can induce a translation-equivariant (in fact identically zero)
attentive convolution on all of `L²(ℝ)` (`appendix.tex:113, 130`) against an everywhere-nonzero
continuous filter `ψ`, while failing `𝒜 (transAct xBar f) x x' = 𝒜 f (x - xBar) (x' - xBar)`. -/
theorem not_theorem1_necessity_general :
    ∃ (𝒜 : (EuclideanSpace ℝ (Fin 1) → ℂ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ)
      (ψ : EuclideanSpace ℝ (Fin 1) → ℂ),
      Continuous ψ ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), ψ z ≠ 0) ∧
      (∀ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (xBar : EuclideanSpace ℝ (Fin 1)),
        MemLp f 2 →
        attentiveConv (𝒜 (transAct xBar f)) ψ (transAct xBar f) =
          transAct xBar (attentiveConv (𝒜 f) ψ f)) ∧
      ¬ (∀ (f : EuclideanSpace ℝ (Fin 1) → ℂ)
          (xBar x x' : EuclideanSpace ℝ (Fin 1)),
          MemLp f 2 →
          𝒜 (transAct xBar f) x x' = 𝒜 f (x - xBar) (x' - xBar)) := by
  refine ⟨counterexampleAttention1D, fun _ ↦ 1, continuous_const, fun _ ↦ one_ne_zero, ?_, ?_⟩
  · intro f xBar hf2
    have hf2' : MemLp (transAct xBar f) 2 volume := by
      rw [transAct_def]
      exact hf2.comp_measurePreserving (measurePreserving_sub_right volume xBar)
    rw [counterexampleAttention1D_attentiveConv_eq_zero hf2',
      counterexampleAttention1D_attentiveConv_eq_zero hf2]
    funext x
    simp
  · intro hall
    let xBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
    have hxBar_norm : ‖xBar‖ = 3 := by
      simp [xBar]
    have hneg_norm : 1 < ‖-xBar‖ := by
      rw [norm_neg, hxBar_norm]
      norm_num
    have heq := hall counterexampleBump1D xBar 0 0 memLp_two_counterexampleBump1D
    have hw_neg : counterexampleBump1D (-xBar) = 0 :=
      counterexampleBump1D_eq_zero_of_one_lt_norm hneg_norm
    have hdisj :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          counterexampleBump1D y * transAct xBar counterexampleBump1D y) = 0 := by
      funext y
      by_cases hy : ‖y‖ ≤ 1
      · have hyx : 1 < ‖y - xBar‖ := by
          have htri : ‖xBar‖ ≤ ‖y‖ + ‖y - xBar‖ := by
            calc ‖xBar‖ = ‖y - (y - xBar)‖ := by congr 1; abel
              _ ≤ ‖y‖ + ‖y - xBar‖ := norm_sub_le _ _
          linarith
        simp [transAct_apply, counterexampleBump1D_eq_zero_of_one_lt_norm hyx]
      · push Not at hy
        simp [counterexampleBump1D_eq_zero_of_one_lt_norm hy]
    have hnorm_shift :
        (∫ y : EuclideanSpace ℝ (Fin 1),
          ((‖transAct xBar counterexampleBump1D y‖ ^ 2 : ℝ) : ℂ)) =
        ∫ y : EuclideanSpace ℝ (Fin 1), ((‖counterexampleBump1D y‖ ^ 2 : ℝ) : ℂ) := by
      simp only [transAct_apply]
      exact MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((‖counterexampleBump1D y‖ ^ 2 : ℝ) : ℂ)) xBar
    have hlhs : counterexampleAttention1D (transAct xBar counterexampleBump1D) 0 0 =
        ∫ y : EuclideanSpace ℝ (Fin 1), ((‖counterexampleBump1D y‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [counterexampleAttention1D]
      rw [hdisj, hnorm_shift]
      simp [counterexampleBump1D_zero, transAct_apply, hw_neg]
    have hrhs : counterexampleAttention1D counterexampleBump1D (0 - xBar) (0 - xBar) = 0 := by
      simp [counterexampleAttention1D, hw_neg]
    rw [hlhs, hrhs] at heq
    have hpos := integral_norm_sq_counterexampleBump1D_pos
    have hofReal :
        (∫ y : EuclideanSpace ℝ (Fin 1), ((‖counterexampleBump1D y‖ ^ 2 : ℝ) : ℂ)) =
        (((∫ y : EuclideanSpace ℝ (Fin 1), ‖counterexampleBump1D y‖ ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofReal, Complex.ofReal_eq_zero] at heq
    linarith

/-- Sharp repaired equivalence for attentive convolution with an input-independent continuous
kernel `α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ` and continuous nonvanishing
filter `ψ`: `f ↦ attentiveConv α ψ f` is translation-equivariant on compactly supported continuous
inputs if and only if `α x x' = α (x - xBar) (x' - xBar)` for all `xBar, x, x'`. -/
theorem kernel_equivariant_iff_attentiveConv_equivariant {d : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hα : ∀ x : EuclideanSpace ℝ (Fin d), Continuous (α x))
    (hψ_cont : Continuous ψ)
    (hψ_ne : ∀ z : EuclideanSpace ℝ (Fin d), ψ z ≠ 0) :
    (∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      Continuous f → HasCompactSupport f →
      attentiveConv α ψ (transAct xBar f) = transAct xBar (attentiveConv α ψ f)) ↔
    (∀ xBar x x' : EuclideanSpace ℝ (Fin d), α x x' = α (x - xBar) (x' - xBar)) := by
  constructor
  · intro heq xBar x x'₀
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y' ↦
      (α x y' - α (x - xBar) (y' - xBar)) * ψ (y' - x)
    have hg_cont : Continuous g :=
      ((hα x).sub ((hα (x - xBar)).comp (continuous_id.sub continuous_const))).mul
        (hψ_cont.comp (continuous_id.sub continuous_const))
    let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun y' ↦ max 0 (1 - ‖y' - x'₀‖)
    have hχ_cont : Continuous χ :=
      continuous_zero.max
        (continuous_const.sub (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hχ_supp : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x'₀ 1)
        fun y' hy' ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hlt
      push Not at hlt
      apply hy'
      simp [χ, hlt.le]
    let h : EuclideanSpace ℝ (Fin d) → ℂ := fun y' ↦ χ y' • g y'
    have hh_cont : Continuous h := hχ_cont.smul hg_cont
    have hh_supp : HasCompactSupport h := hχ_supp.smul_right
    have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
    have hh_ae : h =ᵐ[volume] 0 := by
      refine hh_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero ?_
      intro φ hφ_cont hφ_supp
      let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦
        ((φ (z + xBar) * χ (z + xBar) : ℝ) : ℂ)
      have hf₀_cont : Continuous f₀ :=
        Complex.continuous_ofReal.comp
          ((hφ_cont.comp (continuous_id.add continuous_const)).mul
            (hχ_cont.comp (continuous_id.add continuous_const)))
      have hf₀_supp : HasCompactSupport f₀ := by
        have hcomp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (z + xBar)) :=
          hφ_supp.comp_homeomorph (Homeomorph.addRight xBar)
        have hprod : HasCompactSupport
            (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (z + xBar) * χ (z + xBar)) :=
          hcomp.mul_right
        refine HasCompactSupport.of_support_subset_isCompact hprod.isCompact fun z hz ↦ ?_
        apply subset_tsupport _
        simp only [f₀, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hz
        exact hz
      have hconv_eq := congrFun (heq f₀ xBar hf₀_cont hf₀_supp) x
      simp only [attentiveConv_apply, transAct_apply] at hconv_eq
      have hlhs_rew :
          (fun y' : EuclideanSpace ℝ (Fin d) ↦ α x y' * f₀ (y' - xBar) * ψ (y' - x)) =
          (fun y' : EuclideanSpace ℝ (Fin d) ↦
            φ y' • (χ y' • (α x y' * ψ (y' - x)))) := by
        funext y'
        have hf₀y : f₀ (y' - xBar) = ((φ y' * χ y' : ℝ) : ℂ) := by
          simp [f₀]
        rw [hf₀y, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
        ring
      have hrhs_shift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          α (x - xBar) z * f₀ z * ψ (z - (x - xBar))) xBar
      have hrhs_rew :
          (fun y' : EuclideanSpace ℝ (Fin d) ↦
            α (x - xBar) (y' - xBar) * f₀ (y' - xBar) * ψ ((y' - xBar) - (x - xBar))) =
          (fun y' : EuclideanSpace ℝ (Fin d) ↦
            φ y' • (χ y' • (α (x - xBar) (y' - xBar) * ψ (y' - x)))) := by
        funext y'
        have hf₀y : f₀ (y' - xBar) = ((φ y' * χ y' : ℝ) : ℂ) := by
          simp [f₀]
        rw [hf₀y, sub_sub_sub_cancel_right, Complex.real_smul, Complex.real_smul,
          Complex.ofReal_mul]
        ring
      rw [hrhs_rew] at hrhs_shift
      rw [hlhs_rew, ← hrhs_shift] at hconv_eq
      have hsupp_prod : HasCompactSupport (fun y' : EuclideanSpace ℝ (Fin d) ↦ φ y' * χ y') :=
        hφ_supp.mul_right
      have hint₁ : Integrable (fun y' : EuclideanSpace ℝ (Fin d) ↦
          φ y' • (χ y' • (α x y' * ψ (y' - x)))) volume := by
        have hcont₁ : Continuous (fun y' : EuclideanSpace ℝ (Fin d) ↦
            φ y' • (χ y' • (α x y' * ψ (y' - x)))) :=
          hφ_cont.smul
            (hχ_cont.smul ((hα x).mul (hψ_cont.comp (continuous_id.sub continuous_const))))
        refine hcont₁.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hsupp_prod.isCompact fun y' hy' ↦ ?_)
        apply subset_tsupport _
        simp only [Function.mem_support, ne_eq] at hy' ⊢
        intro hzero
        apply hy'
        rw [smul_smul, hzero, zero_smul]
      have hint₂ : Integrable (fun y' : EuclideanSpace ℝ (Fin d) ↦
          φ y' • (χ y' • (α (x - xBar) (y' - xBar) * ψ (y' - x)))) volume := by
        have hcont₂ : Continuous (fun y' : EuclideanSpace ℝ (Fin d) ↦
            φ y' • (χ y' • (α (x - xBar) (y' - xBar) * ψ (y' - x)))) :=
          hφ_cont.smul (hχ_cont.smul
            (((hα (x - xBar)).comp (continuous_id.sub continuous_const)).mul
              (hψ_cont.comp (continuous_id.sub continuous_const))))
        refine hcont₂.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hsupp_prod.isCompact fun y' hy' ↦ ?_)
        apply subset_tsupport _
        simp only [Function.mem_support, ne_eq] at hy' ⊢
        intro hzero
        apply hy'
        rw [smul_smul, hzero, zero_smul]
      have hdiff_int := MeasureTheory.integral_sub hint₁ hint₂
      rw [hconv_eq, sub_self] at hdiff_int
      have hdiff_fun :
          (fun y' : EuclideanSpace ℝ (Fin d) ↦
            φ y' • (χ y' • (α x y' * ψ (y' - x))) -
              φ y' • (χ y' • (α (x - xBar) (y' - xBar) * ψ (y' - x)))) =
          (fun y' : EuclideanSpace ℝ (Fin d) ↦ φ y' • h y') := by
        funext y'
        simp only [h, g]
        rw [← smul_sub, ← smul_sub, sub_mul]
      rw [hdiff_fun] at hdiff_int
      exact hdiff_int
    have hh_zero : h = 0 := (hh_cont.ae_eq_iff_eq (μ := volume) continuous_zero).mp hh_ae
    have hh_at : h x'₀ = 0 := congrFun hh_zero x'₀
    have hχ_at : χ x'₀ = 1 := by simp [χ]
    simp only [h, hχ_at, one_smul] at hh_at
    have hsub_zero : α x x'₀ - α (x - xBar) (x'₀ - xBar) = 0 :=
      (mul_eq_zero.mp hh_at).resolve_right (hψ_ne (x'₀ - x))
    exact sub_eq_zero.mp hsub_zero
  · intro hα_eq f xBar _ _
    exact attentiveConv_equivariant_of_kernel_equivariant (fun _ ↦ α)
      (fun _ yBar y y' ↦ hα_eq yBar y y') ψ f xBar

end CounterexampleAndRepairedTheorem

/-! ### Single-Argument Invariant Attention and Factorized Reduction -/

section InvariantAndFactorizedAttention

variable {d : ℕ}

/-- An output-only attention map `(f, x, x') ↦ β f x` satisfies the kernel equivariance condition
if and only if `β` itself is translation-equivariant:
`β (transAct xBar f) = transAct xBar (β f)`. -/
theorem invariant_output_attention_equivariant_iff
    (β : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar x x' : EuclideanSpace ℝ (Fin d)),
      (fun g y _ ↦ β g y) (transAct xBar f) x x' =
        (fun g y _ ↦ β g y) f (x - xBar) (x' - xBar)) ↔
    (∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      β (transAct xBar f) = transAct xBar (β f)) := by
  constructor
  · intro h f xBar
    funext x
    simpa [transAct_apply] using h f xBar x 0
  · intro h f xBar x _
    simpa [transAct_apply] using congrFun (h f xBar) x

/-- An input-only attention map `(f, x, x') ↦ γ f x'` satisfies the kernel equivariance condition
if and only if `γ` itself is translation-equivariant:
`γ (transAct xBar f) = transAct xBar (γ f)`. -/
theorem invariant_input_attention_equivariant_iff
    (γ : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar x x' : EuclideanSpace ℝ (Fin d)),
      (fun g _ y' ↦ γ g y') (transAct xBar f) x x' =
        (fun g _ y' ↦ γ g y') f (x - xBar) (x' - xBar)) ↔
    (∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      γ (transAct xBar f) = transAct xBar (γ f)) := by
  constructor
  · intro h f xBar
    funext x'
    simpa [transAct_apply] using h f xBar 0 x'
  · intro h f xBar _ x'
    simpa [transAct_apply] using congrFun (h f xBar) x'

/-- Attentive convolution with a translation-equivariant output-only attention map `β` is
translation-equivariant. -/
theorem attentiveConv_equivariant_of_output_attention_equivariant
    (β : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hβ : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      β (transAct xBar f) = transAct xBar (β f))
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)) :
    attentiveConv (fun x _ ↦ β (transAct xBar f) x) ψ (transAct xBar f) =
      transAct xBar (attentiveConv (fun x _ ↦ β f x) ψ f) :=
  attentiveConv_equivariant_of_kernel_equivariant (fun g x _ ↦ β g x)
    ((invariant_output_attention_equivariant_iff β).mpr hβ) ψ f xBar

/-- Attentive convolution with a translation-equivariant input-only attention map `γ` is
translation-equivariant. -/
theorem attentiveConv_equivariant_of_input_attention_equivariant
    (γ : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hγ : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      γ (transAct xBar f) = transAct xBar (γ f))
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)) :
    attentiveConv (fun _ x' ↦ γ (transAct xBar f) x') ψ (transAct xBar f) =
      transAct xBar (attentiveConv (fun _ x' ↦ γ f x') ψ f) :=
  attentiveConv_equivariant_of_kernel_equivariant (fun g _ x' ↦ γ g x')
    ((invariant_input_attention_equivariant_iff γ).mpr hγ) ψ f xBar

/-- Multi-channel attentive convolution with an input-factorized spatial-channel attention map
`α c c' x x' = αX x' * αC c'` reduces to a channel sum of standard convolutions
`factorizedAttentiveConv αX (αC c') (fun z ↦ ψ c c' (-z)) (f c')`. -/
theorem attentiveConvMulti_factorized_eq_conv_reflect {C_in C_out : ℕ}
    (αX : EuclideanSpace ℝ (Fin d) → ℂ) (αC : Fin C_in → ℂ)
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (c : Fin C_out) (x : EuclideanSpace ℝ (Fin d)) :
    attentiveConvMulti (fun _ c' _ x' ↦ αX x' * αC c') ψ f c x =
      ∑ c' : Fin C_in,
        factorizedAttentiveConv αX (αC c') (fun z ↦ ψ c c' (-z)) (f c') x := by
  simp only [attentiveConvMulti_apply, factorizedAttentiveConv_apply,
    MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  congr 1
  funext x'
  have hneg : -(x - x') = x' - x := neg_sub x x'
  rw [hneg]
  ring

/-- When each spatial filter `ψ c c'` is reflection-symmetric (`ψ c c' (-z) = ψ c c' z`),
multi-channel attentive convolution with factorized attention `αX x' * αC c'` reduces directly to
`∑ c', factorizedAttentiveConv αX (αC c') (ψ c c') (f c') x`. -/
theorem attentiveConvMulti_factorized_eq_conv {C_in C_out : ℕ}
    (αX : EuclideanSpace ℝ (Fin d) → ℂ) (αC : Fin C_in → ℂ)
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (hψ : ∀ (c : Fin C_out) (c' : Fin C_in) (z : EuclideanSpace ℝ (Fin d)),
      ψ c c' (-z) = ψ c c' z)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (c : Fin C_out) (x : EuclideanSpace ℝ (Fin d)) :
    attentiveConvMulti (fun _ c' _ x' ↦ αX x' * αC c') ψ f c x =
      ∑ c' : Fin C_in, factorizedAttentiveConv αX (αC c') (ψ c c') (f c') x := by
  rw [attentiveConvMulti_factorized_eq_conv_reflect]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ψ c c' (-z)) = ψ c c' :=
    funext (hψ c c')
  rw [hfun]

/-- Factorized spatial-channel attentive convolution is translation-equivariant whenever the
spatial attention map `αX` is translation-equivariant and the channel attention scalar `αC` is
translation-invariant. -/
theorem factorizedAttentiveConv_equivariant_of_equivariant
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (hαX : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      αX (transAct xBar f) = transAct xBar (αX f))
    (hαC : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)),
      αC (transAct xBar f) = αC f)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (xBar : EuclideanSpace ℝ (Fin d)) :
    factorizedAttentiveConv (αX (transAct xBar f)) (αC (transAct xBar f)) ψ (transAct xBar f) =
      transAct xBar (factorizedAttentiveConv (αX f) (αC f) ψ f) := by
  have hprod :
      (fun x' : EuclideanSpace ℝ (Fin d) ↦
        αX (transAct xBar f) x' * αC (transAct xBar f) * transAct xBar f x') =
      transAct xBar (fun x' : EuclideanSpace ℝ (Fin d) ↦ αX f x' * αC f * f x') := by
    funext x'
    rw [hαX, hαC]
    simp [transAct_apply]
  rw [factorizedAttentiveConv_def, hprod, ← transAct_convolution, factorizedAttentiveConv_def]

end InvariantAndFactorizedAttention

end Papers.arxiv_2311_12902
