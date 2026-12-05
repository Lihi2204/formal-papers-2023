module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Savchuk, S. O. Chaichenko, A. L.
   Shidlich, "Extremal problems of weighted approximation on the real axis", arXiv:2310.13531
   (v1), https://arxiv.org/abs/2310.13531. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Takenaka–Malmquist / Dzhrbashyan Orthonormal System and Upper Half-Plane Hardy Representation

Formalizes the foundational complex-analytic setup of Section 1 of V. V. Savchuk, S. O.
Chaichenko, and A. L. Shidlich, *Extremal problems of weighted approximation on the real axis*
(`arXiv:2310.13531v1`):

1. **Upper half-plane Hardy space $H_2(\mathbb{C}_+)$ and Cauchy reproducing formulas**:
   `IsInUpperHalfPlaneHardy`, `isInUpperHalfPlaneHardy_of_norm_le_div`,
   `cauchy_integral_upperHalfPlaneHardy` (Eq. `(1.3)`), `cauchy_deriv_integral_upperHalfPlaneHardy`,
   `integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I`, and lower half-plane conjugate
   variants.
2. **Blaschke products and the Takenaka–Malmquist / Dzhrbashyan system on $\mathbb{R}$**:
   `blaschkeChi`, `blaschkeProd`, `takenakaMalmquistReal`, `takenakaMalmquistFourierCoeff`,
   `takenakaMalmquistPartialSum`, boundary unimodularity `norm_blaschkeProd_ofReal`,
   orthonormality on $\mathbb{R}$ (`takenakaMalmquistReal_orthonormal`), Dzhrbashyan's
   Christoffel–Darboux-type identity (`dzhrbashyan_identity`), and the $H_2(\mathbb{C}_+)$ partial
   Fourier representation (`takenakaMalmquist_representation`).

## Main declarations

* `IsInUpperHalfPlaneHardy`, `isInUpperHalfPlaneHardy_def`, `isInUpperHalfPlaneHardy_iff`,
  `isInUpperHalfPlaneHardy_of_norm_le_div`: upper half-plane Hardy space $H_2(\mathbb{C}_+)$.
* `cauchy_integral_upperHalfPlaneHardy`, `cauchy_deriv_integral_upperHalfPlaneHardy`,
  `integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I`,
  `cauchy_integral_lowerHalfPlane`, `cauchy_deriv_integral_lowerHalfPlane`,
  `integral_real_eq_zero_of_lowerHalfPlane`: Cauchy integral and residue vanishing lemmas on
  $\mathbb{R}$.
* `blaschkeChi`, `blaschkeProd`, `takenakaMalmquistReal`, `takenakaMalmquistFourierCoeff`,
  `takenakaMalmquistPartialSum`: Blaschke products and Takenaka–Malmquist rational functions.
* `dzhrbashyan_identity`, `dzhrbashyan_identity_of_im_nonneg`: Dzhrbashyan's identity (Lemma 1.1 /
  Eq. `(1.2)`).
* `takenakaMalmquistReal_orthonormal`: orthonormality of $\{\Phi_n\}$ on $\mathbb{R}$.
* `takenakaMalmquist_representation`: $H_2(\mathbb{C}_+)$ representation (Theorem 1.1 /
  Eq. `(1.4)`).

## Source correspondence

In `main.tex` (`arXiv:2310.13531v1`, Section 1):

* Eq. `\label{Phi-system}` — `blaschkeChi`, `blaschkeProd`, `takenakaMalmquistReal`.
* Unnumbered orthonormality display (lines 110–115) — `takenakaMalmquistReal_orthonormal`.
* Lemma 1.1 (`\label{L-Dzhrbsh-ident}`, Eq. `\label{Dzhrbashyan-identity}`) —
  `dzhrbashyan_identity`, `dzhrbashyan_identity_of_im_nonneg`.
* Eq. `\label{Coushy-form}` — `IsInUpperHalfPlaneHardy`, `cauchy_integral_upperHalfPlaneHardy`.
* Theorem 1.1 (`\label{T-represent-f}`, Eq. `\label{represent-f}`) —
  `takenakaMalmquistFourierCoeff`, `takenakaMalmquistPartialSum`,
  `takenakaMalmquist_representation`.

## Formalization Notes

1. In Eq. `\label{Phi-system}`, $B_n$ is written with product index $1 \le k \le n - 1$ (which is
   $B_{n-1}$), whereas the accompanying text ("$n$-th Blaschke product with zeros at $a_k$,
   $k = 1, \ldots, n$"), Dzhrbashyan's identity `\label{Dzhrbashyan-identity}`, Theorem 1.1
   `\label{represent-f}`, and Eq. `\label{I_1_12}` all use the $n$-factor Blaschke product
   `blaschkeProd a n`.
2. In Eq. `\label{Phi-system}`, $\chi_k = |1 + a_k^2|/(1 + a_k^2)$ has $1 + a_k^2 = 0$ at
   $a_k = \mathrm{i}$; `blaschkeChi` extends $\chi_k$ continuously by `1` at $1 + a_k^2 = 0$.
See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2310_13531

/-! ### 1. Upper Half-Plane Hardy Space `H₂(ℂ_+)` and Cauchy Integrals -/

section UpperHalfPlaneHardy

/-- Membership of `f : ℂ → ℂ` in the upper half-plane Hardy space $H_2(\mathbb{C}_+)$, defined via
quarter-turn rotation $s \mapsto \mathrm{i} s$ into `Complex.IsInHalfPlaneHardy` on the open right
half-plane. -/
def IsInUpperHalfPlaneHardy (f : ℂ → ℂ) : Prop :=
  Complex.IsInHalfPlaneHardy (fun s ↦ f (I * s))

/-- Definitional unfolding of `IsInUpperHalfPlaneHardy`. -/
theorem isInUpperHalfPlaneHardy_def (f : ℂ → ℂ) :
    IsInUpperHalfPlaneHardy f ↔ Complex.IsInHalfPlaneHardy (fun s ↦ f (I * s)) :=
  Iff.rfl

private lemma I_mul_add_I_mul_ofReal (y ω : ℝ) :
    I * ((y : ℂ) + I * (ω : ℂ)) = ((-ω : ℝ) : ℂ) + (y : ℂ) * I := by
  apply Complex.ext <;> simp

private lemma I_mul_I_mul_ofReal (ω : ℝ) :
    I * (I * (ω : ℂ)) = ((-ω : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

private lemma integral_comp_neg_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ ω : ℝ, g (-ω)) = ∫ x : ℝ, g x :=
  (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding g

private lemma integrable_comp_neg_iff {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) :
    Integrable (fun ω : ℝ ↦ g (-ω)) volume ↔ Integrable g volume :=
  (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding

private lemma aestronglyMeasurable_comp_neg_iff {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) :
    AEStronglyMeasurable (fun ω : ℝ ↦ g (-ω)) volume ↔ AEStronglyMeasurable g volume :=
  (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).aestronglyMeasurable_comp_iff
    (MeasurableEquiv.neg ℝ).measurableEmbedding

/-- Intrinsic characterization of `IsInUpperHalfPlaneHardy f` on
$\mathbb{C}_+ = \{z : \mathrm{Im}\, z > 0\}$: holomorphicity on $\mathbb{C}_+$, uniform
horizontal $L^2$ energy bound for $y > 0$, measurable square-integrable boundary trace on
$\mathbb{R}$, and $L^2(\mathbb{R})$ convergence as $y \to 0^+$. -/
theorem isInUpperHalfPlaneHardy_iff (f : ℂ → ℂ) :
    IsInUpperHalfPlaneHardy f ↔
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧
        (∃ M : ℝ, ∀ y : ℝ, 0 < y →
          Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume ∧
            (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ≤ M) ∧
        (AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) volume ∧
          Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) volume) ∧
        Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) - f (x : ℂ)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [isInUpperHalfPlaneHardy_def, Complex.isInHalfPlaneHardy_def]
  have hdiff : DifferentiableOn ℂ (fun s ↦ f (I * s)) Complex.openRightHalfPlane ↔
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := by
    constructor
    · intro h z hz
      have hs : -I * z ∈ Complex.openRightHalfPlane := by
        rw [Complex.mem_openRightHalfPlane_iff]
        simpa using hz
      have h1 : DifferentiableAt ℂ (fun s ↦ f (I * s)) (-I * z) :=
        h.differentiableAt (Complex.isOpen_openRightHalfPlane.mem_nhds hs)
      have h2 : DifferentiableAt ℂ (fun w ↦ f (I * (-I * w))) z :=
        h1.comp z (differentiableAt_id.const_mul (-I))
      have heq : (fun w ↦ f (I * (-I * w))) = f := by
        ext w; simp [← mul_assoc]
      rw [heq] at h2
      exact h2.differentiableWithinAt
    · intro h s hs
      have hz : I * s ∈ {z : ℂ | 0 < z.im} := by
        rw [Complex.mem_openRightHalfPlane_iff] at hs
        simpa using hs
      exact ((h.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).comp
        s (differentiableAt_id.const_mul I)).differentiableWithinAt
  have hbound :
      (∃ M : ℝ, ∀ η : ℝ, 0 < η →
        Integrable (fun ω : ℝ ↦ ‖f (I * ((η : ℂ) + I * (ω : ℂ)))‖ ^ 2) volume ∧
          (∫ ω : ℝ, ‖f (I * ((η : ℂ) + I * (ω : ℂ)))‖ ^ 2) ≤ M) ↔
      (∃ M : ℝ, ∀ y : ℝ, 0 < y →
        Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume ∧
          (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ≤ M) := by
    refine exists_congr fun M ↦ forall₂_congr fun y _ ↦ ?_
    simp_rw [I_mul_add_I_mul_ofReal]
    rw [integrable_comp_neg_iff (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2),
      integral_comp_neg_eq_self (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)]
  have hbdy :
      (AEStronglyMeasurable (fun ω : ℝ ↦ f (I * (I * (ω : ℂ)))) volume ∧
        Integrable (fun ω : ℝ ↦ ‖f (I * (I * (ω : ℂ)))‖ ^ 2) volume) ↔
      (AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) volume ∧
        Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) volume) := by
    simp_rw [I_mul_I_mul_ofReal]
    rw [aestronglyMeasurable_comp_neg_iff (fun x : ℝ ↦ f (x : ℂ)),
      integrable_comp_neg_iff (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2)]
  have htend :
      Tendsto
          (fun η : ℝ ↦ ∫ ω : ℝ, ‖f (I * ((η : ℂ) + I * (ω : ℂ))) - f (I * (I * (ω : ℂ)))‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
        Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) - f (x : ℂ)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hfn :
        (fun η : ℝ ↦
          ∫ ω : ℝ, ‖f (I * ((η : ℂ) + I * (ω : ℂ))) - f (I * (I * (ω : ℂ)))‖ ^ 2) =
          fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) - f (x : ℂ)‖ ^ 2 := by
      ext y
      simp_rw [I_mul_add_I_mul_ofReal, I_mul_I_mul_ofReal]
      exact integral_comp_neg_eq_self (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I) - f (x : ℂ)‖ ^ 2)
    rw [hfn]
  exact and_congr hdiff (and_congr hbound (and_congr hbdy htend))

/-- Holomorphicity on the open upper half-plane `{z : ℂ | 0 < z.im}` for
`IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.differentiableOn {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f) :
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} :=
  ((isInUpperHalfPlaneHardy_iff f).mp hf).1

/-- Square-integrability of the real-axis boundary trace for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.integrable_sq_real {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f) :
    Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) volume :=
  ((isInUpperHalfPlaneHardy_iff f).mp hf).2.2.1.2

/-- Strong measurability of the real-axis boundary trace for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.aestronglyMeasurable_real {f : ℂ → ℂ}
    (hf : IsInUpperHalfPlaneHardy f) :
    AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) volume :=
  ((isInUpperHalfPlaneHardy_iff f).mp hf).2.2.1.1

/-- Addition closure for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.add {f g : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f)
    (hg : IsInUpperHalfPlaneHardy g) : IsInUpperHalfPlaneHardy (fun z ↦ f z + g z) :=
  Complex.IsInHalfPlaneHardy.add hf hg

/-- Scalar multiplication closure for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.smul (c : ℂ) {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f) :
    IsInUpperHalfPlaneHardy (fun z ↦ c * f z) :=
  Complex.IsInHalfPlaneHardy.smul c hf

/-- Negation closure for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.neg {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f) :
    IsInUpperHalfPlaneHardy (fun z ↦ -f z) :=
  Complex.IsInHalfPlaneHardy.neg hf

/-- Subtraction closure for `IsInUpperHalfPlaneHardy`. -/
theorem IsInUpperHalfPlaneHardy.sub {f g : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f)
    (hg : IsInUpperHalfPlaneHardy g) : IsInUpperHalfPlaneHardy (fun z ↦ f z - g z) :=
  Complex.IsInHalfPlaneHardy.sub hf hg

/-- Sufficient decay criterion for `IsInUpperHalfPlaneHardy`: any function continuous on the closed
upper half-plane `{z | 0 ≤ z.im}`, holomorphic on `{z | 0 < z.im}`, and bounded by
`C / (1 + ‖z‖)` belongs to `IsInUpperHalfPlaneHardy`. -/
theorem isInUpperHalfPlaneHardy_of_norm_le_div {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {C : ℝ} (hC : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C / (1 + ‖z‖)) :
    IsInUpperHalfPlaneHardy f := by
  rw [isInUpperHalfPlaneHardy_def]
  refine Complex.isInHalfPlaneHardy_of_norm_le_div
    (hcont.comp (continuous_const.mul continuous_id).continuousOn fun s hs ↦ by
      rw [Complex.mem_closedRightHalfPlane_iff] at hs
      simpa using hs)
    (hdiff.comp (differentiable_id.const_mul I).differentiableOn fun s hs ↦ by
      rw [Complex.mem_openRightHalfPlane_iff] at hs
      simpa using hs)
    ⟨C, fun s hs ↦ ?_⟩
  rw [Complex.mem_closedRightHalfPlane_iff] at hs
  have h1 : 0 ≤ (I * s).im := by simpa using hs
  simpa using hC (I * s) h1

/-- **Cauchy integral formula on the upper half-plane** (Eq. `(1.3)`): for `f ∈ H₂(ℂ_+)` and
`z ∈ ℂ_+`,
$f(z) = \frac{1}{2\pi\mathrm{i}} \int_{-\infty}^\infty \frac{f(t)}{t - z}\,\mathrm{d}t$. -/
theorem cauchy_integral_upperHalfPlaneHardy {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z)) volume ∧
      ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z) = f z := by
  let F : ℂ → ℂ := fun s ↦ f (I * s)
  have hF : Complex.IsInHalfPlaneHardy F := hf
  set s₀ : ℂ := -I * z
  have hs₀ : s₀ ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff]
    simpa [s₀] using hz
  have hint0 : Integrable (fun ω : ℝ ↦ (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ))) volume := by
    have h1 := Complex.integrable_imagAxisMeasure_iff.mp
      (Complex.integrable_inv_sub_smul_imagAxisMeasure hF hs₀)
    have h2 : (fun ω : ℝ ↦ -((s₀ - I * (ω : ℂ))⁻¹ • F (I * (ω : ℂ)))) =
        fun ω : ℝ ↦ (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ)) := by
      ext ω
      have hden : I * (ω : ℂ) - s₀ = -(s₀ - I * (ω : ℂ)) := by ring
      rw [hden, inv_neg, neg_smul]
    rw [← h2]
    exact h1.neg
  have heval0 : ∫ ω : ℝ, (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ)) = -(2 * Real.pi) • F s₀ :=
    Complex.integral_inv_sub_imagAxisMeasure_eq hF hs₀
  have hterm : ∀ ω : ℝ,
      (I * (ω : ℂ) - s₀)⁻¹ • F (I * (ω : ℂ)) =
        I * (f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z)) := fun ω ↦ by
    have hFs : F (I * (ω : ℂ)) = f (((-ω : ℝ) : ℂ)) := by
      simp only [F, I_mul_I_mul_ofReal]
    have hden : I * (ω : ℂ) - s₀ = -(I * (((-ω : ℝ) : ℂ) - z)) := by
      simp only [s₀, Complex.ofReal_neg]
      ring
    have hne : (((-ω : ℝ) : ℂ) - z) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    rw [hFs, hden, smul_eq_mul, inv_mul_eq_div]
    field_simp [hne, hI]
    simp [I_sq]
  have hint_neg : Integrable (fun ω : ℝ ↦ I * (f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z)))
      volume := hint0.congr (ae_of_all _ hterm)
  have hint_t : Integrable (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z)) volume := by
    have h1 := (integrable_comp_neg_iff (fun t : ℝ ↦ I * (f (t : ℂ) / ((t : ℂ) - z)))).mp hint_neg
    have h2 : (fun x : ℝ ↦ (-I) * (I * (f (x : ℂ) / ((x : ℂ) - z)))) =
        fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z) := by
      ext t; rw [← mul_assoc]; simp
    rw [← h2]
    exact h1.const_mul (-I)
  refine ⟨hint_t, ?_⟩
  have heval_neg : (∫ ω : ℝ, I * (f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z))) =
      -(2 * Real.pi) • F s₀ := by
    rw [← heval0]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (hterm ω).symm)
  rw [integral_comp_neg_eq_self (fun t : ℝ ↦ I * (f (t : ℂ) / ((t : ℂ) - z))),
    integral_const_mul] at heval_neg
  have hFs₀ : F s₀ = f z := by
    simp only [F, s₀, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [hFs₀] at heval_neg
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [inv_mul_eq_div, div_eq_iff hpi]
  calc ∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z)
      = (-I) * (I * ∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z)) := by
          rw [← mul_assoc]; simp
    _ = (-I) * (-(2 * Real.pi) • f z) := by rw [heval_neg]
    _ = f z * (2 * (Real.pi : ℂ) * I) := by
          simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring

/-- **Derivative Cauchy integral formula on the upper half-plane**: for `f ∈ H₂(ℂ_+)` and
`z ∈ ℂ_+`,
$\frac{1}{2\pi\mathrm{i}} \int_{-\infty}^\infty \frac{f(t)}{(t - z)^2}\,\mathrm{d}t = f'(z)$. -/
theorem cauchy_deriv_integral_upperHalfPlaneHardy {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z) ^ 2) volume ∧
      ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z) ^ 2 = deriv f z := by
  let F : ℂ → ℂ := fun s ↦ f (I * s)
  have hF : Complex.IsInHalfPlaneHardy F := hf
  set s₀ : ℂ := -I * z
  have hs₀ : s₀ ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff]
    simpa [s₀] using hz
  have hint0 : Integrable (fun ω : ℝ ↦ ((s₀ - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ))) volume :=
    Complex.integrable_imagAxisMeasure_iff.mp
      (Complex.integrable_inv_sub_sq_smul_imagAxisMeasure hF hs₀)
  have heval0 : ∫ ω : ℝ, ((s₀ - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ)) =
      -(2 * Real.pi) • deriv F s₀ := by
    have h := Complex.integral_inv_sub_sq_smul_imagAxisMeasure hF hs₀
    rw [Complex.integral_imagAxisMeasure_eq] at h
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have hmul := congrArg (fun v : ℂ ↦ (2 * Real.pi) • v) h
    rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul, smul_neg] at hmul
    simpa [neg_smul] using hmul
  have hterm : ∀ ω : ℝ,
      ((s₀ - I * (ω : ℂ)) ^ 2)⁻¹ • F (I * (ω : ℂ)) =
        -(f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z) ^ 2) := fun ω ↦ by
    have hFs : F (I * (ω : ℂ)) = f (((-ω : ℝ) : ℂ)) := by
      simp only [F, I_mul_I_mul_ofReal]
    have hsq : (s₀ - I * (ω : ℂ)) ^ 2 = -((((-ω : ℝ) : ℂ) - z) ^ 2) := by
      have h1 : s₀ - I * (ω : ℂ) = I * (((-ω : ℝ) : ℂ) - z) := by
        simp only [s₀, Complex.ofReal_neg]; ring
      rw [h1, mul_pow, I_sq]; ring
    rw [hFs, hsq, smul_eq_mul, inv_neg, neg_mul, inv_mul_eq_div]
  have hint_neg : Integrable (fun ω : ℝ ↦ -(f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z) ^ 2))
      volume := hint0.congr (ae_of_all _ hterm)
  have hint_t : Integrable (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z) ^ 2) volume := by
    have hneg2 : Integrable (fun ω : ℝ ↦ f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z) ^ 2) volume := by
      simpa using hint_neg.neg
    exact (integrable_comp_neg_iff (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z) ^ 2)).mp hneg2
  refine ⟨hint_t, ?_⟩
  have heval_neg : (∫ ω : ℝ, -(f (((-ω : ℝ) : ℂ)) / (((-ω : ℝ) : ℂ) - z) ^ 2)) =
      -(2 * Real.pi) • deriv F s₀ := by
    rw [← heval0]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (hterm ω).symm)
  rw [integral_neg, integral_comp_neg_eq_self (fun t : ℝ ↦ f (t : ℂ) / ((t : ℂ) - z) ^ 2)]
    at heval_neg
  have hdiff_f : DifferentiableAt ℂ f z :=
    hf.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  have hderivF : deriv F s₀ = deriv f z * I := by
    have hlin : HasDerivAt (fun s : ℂ ↦ I * s) I s₀ := by
      simpa using (hasDerivAt_id s₀).const_mul I
    have hIs₀ : I * s₀ = z := by
      simp only [s₀, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    have hdf : HasDerivAt f (deriv f (I * s₀)) (I * s₀) := by
      rw [hIs₀]; exact hdiff_f.hasDerivAt
    have hcomp : HasDerivAt F (deriv f z * I) s₀ := by
      have hc := hdf.comp s₀ hlin
      rwa [hIs₀] at hc
    exact hcomp.deriv
  rw [hderivF] at heval_neg
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [inv_mul_eq_div, div_eq_iff hpi]
  have heq : ∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z) ^ 2 =
      (2 * (Real.pi : ℂ)) * (deriv f z * I) := by
    have h1 : -(∫ t : ℝ, f (t : ℂ) / ((t : ℂ) - z) ^ 2) =
        -((2 * (Real.pi : ℂ)) * (deriv f z * I)) := by
      simpa [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
        using heval_neg
    exact neg_inj.mp h1
  rw [heq]; ring

/-- Vanishing of $\int_{-\infty}^\infty g(t)\,\mathrm{d}t$ when $(z - \mathrm{i}) g(z)$ belongs
to $H_2(\mathbb{C}_+)$. -/
theorem integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I {g : ℂ → ℂ}
    (hg : IsInUpperHalfPlaneHardy (fun z ↦ (z - I) * g z)) :
    ∫ t : ℝ, g (t : ℂ) = 0 := by
  have hz : (0 : ℝ) < I.im := by simp
  obtain ⟨_, heval⟩ := cauchy_integral_upperHalfPlaneHardy hg hz
  have hcongr : ∀ t : ℝ, ((t : ℂ) - I) * g (t : ℂ) / ((t : ℂ) - I) = g (t : ℂ) := fun t ↦ by
    have hne : (t : ℂ) - I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp at this
    exact mul_div_cancel_left₀ _ hne
  simp_rw [hcongr] at heval
  have hpi : (2 * (Real.pi : ℂ) * I)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
  simpa using (mul_eq_zero.mp (by simpa using heval)).resolve_left hpi

/-- Conjugate lower-half-plane Cauchy integral formula: if $z \mapsto \overline{g(\overline{z})}$
belongs to $H_2(\mathbb{C}_+)$ and $z \in \mathbb{C}_-$, then
$\frac{1}{2\pi\mathrm{i}} \int_{-\infty}^\infty \frac{g(t)}{t - z}\,\mathrm{d}t = -g(z)$. -/
theorem cauchy_integral_lowerHalfPlane {g : ℂ → ℂ}
    (hg : IsInUpperHalfPlaneHardy (fun z ↦ star (g (star z))))
    {z : ℂ} (hz : z.im < 0) :
    Integrable (fun t : ℝ ↦ g (t : ℂ) / ((t : ℂ) - z)) volume ∧
      ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) = -g z := by
  have hsz : 0 < (star z).im := by simp [hz]
  obtain ⟨hint0, heval0⟩ := cauchy_integral_upperHalfPlaneHardy hg hsz
  have hint_t : Integrable (fun t : ℝ ↦ g (t : ℂ) / ((t : ℂ) - z)) volume := by
    refine hint0.norm.mono'
      ((continuous_star.comp_aestronglyMeasurable hint0.aestronglyMeasurable).congr
        (ae_of_all _ fun t ↦ by simp))
      (ae_of_all _ fun t ↦ ?_)
    have hconj_den : star ((t : ℂ) - z) = (t : ℂ) - star z := by simp
    have hstar_t : star ((t : ℂ)) = (t : ℂ) := by simp
    simp only [norm_div, norm_star, ← hconj_den, hstar_t, le_rfl]
  refine ⟨hint_t, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) heval0
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at hconj
  have hcongr : (∫ t : ℝ, (starRingEnd ℂ) (star (g (star (t : ℂ))) / ((t : ℂ) - star z))) =
      ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hstar_t : star ((t : ℂ)) = (t : ℂ) := by simp
    simp only [map_div₀, ← Complex.star_def, star_star, star_sub, hstar_t]
  rw [← integral_conj, hcongr] at hconj
  simp only [← Complex.star_def, star_star] at hconj
  have h1 : -(2 * (Real.pi : ℂ) * -I) = 2 * (Real.pi : ℂ) * I := by ring
  calc ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z)
      = -((2 * (Real.pi : ℂ) * -I)⁻¹ * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z)) := by
        rw [← neg_mul, ← inv_neg, h1]
    _ = -g z := congrArg Neg.neg hconj

/-- Conjugate lower-half-plane derivative Cauchy integral formula: if
$z \mapsto \overline{g(\overline{z})}$ belongs to $H_2(\mathbb{C}_+)$ and $z \in \mathbb{C}_-$,
then
$\frac{1}{2\pi\mathrm{i}} \int_{-\infty}^\infty \frac{g(t)}{(t - z)^2}\,\mathrm{d}t = -g'(z)$. -/
theorem cauchy_deriv_integral_lowerHalfPlane {g : ℂ → ℂ}
    (hg : IsInUpperHalfPlaneHardy (fun z ↦ star (g (star z))))
    {z : ℂ} (hz : z.im < 0) :
    Integrable (fun t : ℝ ↦ g (t : ℂ) / ((t : ℂ) - z) ^ 2) volume ∧
      ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) ^ 2 = -deriv g z := by
  have hsz : 0 < (star z).im := by simp [hz]
  obtain ⟨hint0, heval0⟩ := cauchy_deriv_integral_upperHalfPlaneHardy hg hsz
  have hint_t : Integrable (fun t : ℝ ↦ g (t : ℂ) / ((t : ℂ) - z) ^ 2) volume := by
    refine hint0.norm.mono'
      ((continuous_star.comp_aestronglyMeasurable hint0.aestronglyMeasurable).congr
        (ae_of_all _ fun t ↦ by simp))
      (ae_of_all _ fun t ↦ ?_)
    have hconj_den : star ((t : ℂ) - z) = (t : ℂ) - star z := by simp
    have hstar_t : star ((t : ℂ)) = (t : ℂ) := by simp
    simp only [norm_div, norm_pow, norm_star, ← hconj_den, hstar_t, le_rfl]
  refine ⟨hint_t, ?_⟩
  let gStar : ℂ → ℂ := fun w ↦ star (g (star w))
  have hdiff_gStar : DifferentiableAt ℂ gStar (star z) :=
    hg.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hsz)
  have hderiv_rel : (starRingEnd ℂ) (deriv gStar (star z)) = deriv g z := by
    suffices h : HasDerivAt g ((starRingEnd ℂ) (deriv gStar (star z))) z from h.deriv.symm
    have h1 : HasDerivAt gStar (deriv gStar (star z)) (star z) := hdiff_gStar.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
    have hcomp := (continuous_star.tendsto _).comp (h1.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (star : ℂ → ℂ)
        (continuous_star.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w (hw : w ∈ ({z} : Set ℂ)ᶜ) h0 ↦
          hw (star_injective h0))))
    refine hcomp.congr fun w ↦ ?_
    simp [gStar, slope, smul_eq_mul]
  have hconj := congrArg (starRingEnd ℂ) heval0
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at hconj
  have hcongr : (∫ t : ℝ, (starRingEnd ℂ) (star (g (star (t : ℂ))) / ((t : ℂ) - star z) ^ 2)) =
      ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hstar_t : star ((t : ℂ)) = (t : ℂ) := by simp
    simp only [map_div₀, map_pow, ← Complex.star_def, star_star, star_sub, hstar_t]
  rw [← integral_conj, hcongr] at hconj
  change (2 * (Real.pi : ℂ) * -I)⁻¹ * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) ^ 2 =
    (starRingEnd ℂ) (deriv gStar (star z)) at hconj
  rw [hderiv_rel] at hconj
  have h1 : -(2 * (Real.pi : ℂ) * -I) = 2 * (Real.pi : ℂ) * I := by ring
  calc ((2 * (Real.pi : ℂ) * I)⁻¹) * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) ^ 2
      = -((2 * (Real.pi : ℂ) * -I)⁻¹ * ∫ t : ℝ, g (t : ℂ) / ((t : ℂ) - z) ^ 2) := by
        rw [← neg_mul, ← inv_neg, h1]
    _ = -deriv g z := congrArg Neg.neg hconj

/-- Vanishing of $\int_{-\infty}^\infty g(t)\,\mathrm{d}t$ when
$(z - \mathrm{i})\overline{g(\overline{z})}$ belongs to $H_2(\mathbb{C}_+)$. -/
theorem integral_real_eq_zero_of_lowerHalfPlane {g : ℂ → ℂ}
    (hg : IsInUpperHalfPlaneHardy (fun z ↦ (z - I) * star (g (star z)))) :
    ∫ t : ℝ, g (t : ℂ) = 0 := by
  have h0 := integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I
    (g := fun z ↦ star (g (star z))) hg
  have h1 := congrArg (starRingEnd ℂ) h0
  rw [← integral_conj] at h1
  simpa using h1

end UpperHalfPlaneHardy

/-! ### 2. Blaschke Products and Takenaka–Malmquist System on `ℝ` -/

section TakenakaMalmquistDefs

/-- The unimodular Blaschke phase factor $\chi_k = \frac{|1 + a_k^2|}{1 + a_k^2}$ (Eq. `(1.1)`),
extended continuously by `1` at $a_k = \mathrm{i}$ where $1 + a_k^2 = 0$. -/
def blaschkeChi (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if 1 + a k ^ 2 = 0 then 1 else ((‖1 + a k ^ 2‖ : ℝ) : ℂ) / (1 + a k ^ 2)

/-- Definitional unfolding of `blaschkeChi`. -/
theorem blaschkeChi_def (a : ℕ → ℂ) (k : ℕ) :
    blaschkeChi a k =
      if 1 + a k ^ 2 = 0 then 1 else ((‖1 + a k ^ 2‖ : ℝ) : ℂ) / (1 + a k ^ 2) :=
  rfl

/-- The $n$-factor upper half-plane Blaschke product
$B_n(z) = \prod_{k < n} \chi_k \frac{z - a_k}{z - \overline{a_k}}$
with zeros at $a_0, \ldots, a_{n-1}$. -/
def blaschkeProd (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, blaschkeChi a k * ((z - a k) / (z - star (a k)))

/-- Definitional unfolding of `blaschkeProd`. -/
theorem blaschkeProd_def (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    blaschkeProd a n z =
      ∏ k ∈ Finset.range n, blaschkeChi a k * ((z - a k) / (z - star (a k))) :=
  rfl

/-- The $n$-th Takenaka–Malmquist / Dzhrbashyan rational function on the real axis:
$\Phi_n(z) = \frac{\sqrt{\mathrm{Im}\, a_n}}{z - \overline{a_n}} B_n(z)$ (Eq. `(1.1)`). -/
def takenakaMalmquistReal (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (a n).im : ℝ) : ℂ) / (z - star (a n)) * blaschkeProd a n z

/-- Definitional unfolding of `takenakaMalmquistReal`. -/
theorem takenakaMalmquistReal_def (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    takenakaMalmquistReal a n z =
      ((Real.sqrt (a n).im : ℝ) : ℂ) / (z - star (a n)) * blaschkeProd a n z :=
  rfl

/-- The $k$-th Fourier coefficient
$c_k(f) = \frac{1}{\pi} \int_{-\infty}^\infty f(t) \overline{\Phi_k(t)}\,\mathrm{d}t$
with respect to the Takenaka–Malmquist system (Eq. `(1.4)`). -/
def takenakaMalmquistFourierCoeff (a : ℕ → ℂ) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ((Real.pi : ℂ)⁻¹) * ∫ t : ℝ, f t * star (takenakaMalmquistReal a k t)

/-- Definitional unfolding of `takenakaMalmquistFourierCoeff`. -/
theorem takenakaMalmquistFourierCoeff_def (a : ℕ → ℂ) (f : ℝ → ℂ) (k : ℕ) :
    takenakaMalmquistFourierCoeff a f k =
      ((Real.pi : ℂ)⁻¹) * ∫ t : ℝ, f t * star (takenakaMalmquistReal a k t) :=
  rfl

/-- The $n$-th partial Fourier sum $S_n(z; f) = \sum_{k < n} c_k(f) \Phi_k(z)$ with respect to
the Takenaka–Malmquist system. -/
def takenakaMalmquistPartialSum (a : ℕ → ℂ) (f : ℝ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, takenakaMalmquistFourierCoeff a f k * takenakaMalmquistReal a k z

/-- Definitional unfolding of `takenakaMalmquistPartialSum`. -/
theorem takenakaMalmquistPartialSum_def (a : ℕ → ℂ) (f : ℝ → ℂ) (n : ℕ) (z : ℂ) :
    takenakaMalmquistPartialSum a f n z =
      ∑ k ∈ Finset.range n, takenakaMalmquistFourierCoeff a f k * takenakaMalmquistReal a k z :=
  rfl

end TakenakaMalmquistDefs

/-! ### 3. Algebraic & Unimodularity Properties of `blaschkeChi`, `blaschkeProd`,
`takenakaMalmquistReal` -/

section TakenakaMalmquistAlgebra

/-- The phase factor `blaschkeChi a k` has unit modulus for every `a : ℕ → ℂ` and `k : ℕ`. -/
theorem norm_blaschkeChi (a : ℕ → ℂ) (k : ℕ) :
    ‖blaschkeChi a k‖ = 1 := by
  rw [blaschkeChi_def]
  split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

/-- Unimodular identity `blaschkeChi a k * star (blaschkeChi a k) = 1`. -/
theorem blaschkeChi_mul_star (a : ℕ → ℂ) (k : ℕ) :
    blaschkeChi a k * star (blaschkeChi a k) = 1 := by
  simp only [Complex.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, norm_blaschkeChi a k]
  simp

/-- If `0 < w.im` and `0 ≤ z.im`, then `z - star w ≠ 0`. -/
theorem sub_star_ne_zero_of_im_nonneg {w z : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im) :
    z - star w ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp only [sub_im, Complex.star_def, Complex.conj_im, zero_im, sub_neg_eq_add] at this
  linarith

/-- If `0 < w.im` and `z.im ≤ 0`, then `z - w ≠ 0`. -/
theorem sub_ne_zero_of_im_nonpos {w z : ℂ} (hw : 0 < w.im) (hz : z.im ≤ 0) :
    z - w ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp only [sub_im, zero_im] at this
  linarith

@[simp]
theorem blaschkeProd_zero (a : ℕ → ℂ) (z : ℂ) : blaschkeProd a 0 z = 1 := by
  simp [blaschkeProd_def]

theorem blaschkeProd_succ (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    blaschkeProd a (n + 1) z =
      blaschkeProd a n z * (blaschkeChi a n * ((z - a n) / (z - star (a n)))) := by
  simp [blaschkeProd_def, Finset.prod_range_succ]

@[simp]
theorem takenakaMalmquistReal_zero (a : ℕ → ℂ) (z : ℂ) :
    takenakaMalmquistReal a 0 z = ((Real.sqrt (a 0).im : ℝ) : ℂ) / (z - star (a 0)) := by
  simp [takenakaMalmquistReal_def]

/-- Boundary unimodularity: `‖blaschkeProd a n (t : ℝ)‖ = 1` for every `t : ℝ`. -/
theorem norm_blaschkeProd_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n : ℕ) (t : ℝ) :
    ‖blaschkeProd a n (t : ℂ)‖ = 1 := by
  rw [blaschkeProd_def, norm_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [norm_mul, norm_blaschkeChi a k, one_mul, norm_div]
  have hden : (t : ℂ) - star (a k) ≠ 0 := sub_star_ne_zero_of_im_nonneg (ha k) (by simp)
  have hnum : ‖(t : ℂ) - a k‖ = ‖(t : ℂ) - star (a k)‖ := by
    have hconj : star ((t : ℂ) - a k) = (t : ℂ) - star (a k) := by simp
    rw [← hconj, norm_star]
  rw [hnum, div_self (norm_ne_zero_iff.mpr hden)]

/-- Boundary unimodular product identity
`blaschkeProd a n (t : ℝ) * star (blaschkeProd a n (t : ℝ)) = 1`. -/
theorem blaschkeProd_mul_star_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n : ℕ) (t : ℝ) :
    blaschkeProd a n (t : ℂ) * star (blaschkeProd a n (t : ℂ)) = 1 := by
  simp only [Complex.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
    norm_blaschkeProd_ofReal ha n t]
  simp

/-- `blaschkeProd a n z ≠ 0` whenever `z.im ≤ 0`, `∀ k, 0 < (a k).im`, and `z` avoids the poles
`star (a k)` for `k < n`. -/
theorem blaschkeProd_ne_zero_of_im_nonpos {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {z : ℂ} (hz : z.im ≤ 0) (hz_pole : ∀ k < n, z ≠ star (a k)) :
    blaschkeProd a n z ≠ 0 := by
  rw [blaschkeProd_def, Finset.prod_ne_zero_iff]
  intro k hk
  refine mul_ne_zero ?_ (div_ne_zero (sub_ne_zero_of_im_nonpos (ha k) hz) ?_)
  · rw [blaschkeChi_def]
    split_ifs with h0
    · exact one_ne_zero
    · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)) h0
  · exact sub_ne_zero.mpr (hz_pole k (Finset.mem_range.mp hk))

/-- **Dzhrbashyan's identity**: for any `a : ℕ → ℂ` in $\mathbb{C}_+$,
any `n : ℕ`, and any `z ζ : ℂ` with `z ≠ star ζ` avoiding the poles `star (a k)` for `k < n`:
$$\frac{1}{2\mathrm{i}(\overline{\zeta} - z)} = \sum_{k < n} \overline{\Phi_k(\zeta)} \Phi_k(z)
  + \frac{\overline{B_n(\zeta)} B_n(z)}{2\mathrm{i}(\overline{\zeta} - z)}.$$ -/
theorem dzhrbashyan_identity {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) {z ζ : ℂ}
    (hzζ : z ≠ star ζ) (n : ℕ) (hz : ∀ k < n, z ≠ star (a k))
    (hζ : ∀ k < n, ζ ≠ star (a k)) :
    (2 * I * (star ζ - z))⁻¹ =
      (∑ k ∈ Finset.range n,
        star (takenakaMalmquistReal a k ζ) * takenakaMalmquistReal a k z) +
      star (blaschkeProd a n ζ) * blaschkeProd a n z / (2 * I * (star ζ - z)) := by
  induction n with
  | zero =>
    simp [div_eq_mul_inv]
  | succ n ih =>
    have hz_n : ∀ k < n, z ≠ star (a k) := fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    have hζ_n : ∀ k < n, ζ ≠ star (a k) := fun k hk ↦ hζ k (Nat.lt_succ_of_lt hk)
    rw [ih hz_n hζ_n, Finset.sum_range_succ, add_assoc]
    congr 1
    have hstep :
        star (takenakaMalmquistReal a n ζ) * takenakaMalmquistReal a n z +
          star (blaschkeProd a (n + 1) ζ) * blaschkeProd a (n + 1) z / (2 * I * (star ζ - z)) =
        star (blaschkeProd a n ζ) * blaschkeProd a n z / (2 * I * (star ζ - z)) := by
      rw [blaschkeProd_succ, blaschkeProd_succ,
        takenakaMalmquistReal_def, takenakaMalmquistReal_def]
      have him : 0 < (a n).im := ha n
      have hsqrt : (((Real.sqrt (a n).im : ℝ) : ℂ) ^ 2) = (((a n).im : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt him.le
      have h2im : (2 * I * (((a n).im : ℝ) : ℂ)) = a n - star (a n) := by
        apply Complex.ext <;> simp
        ring
      have hchi : star (blaschkeChi a n) * blaschkeChi a n = 1 := by
        rw [mul_comm]; exact blaschkeChi_mul_star a n
      have hz_an : z - star (a n) ≠ 0 := sub_ne_zero.mpr (hz n (Nat.lt_succ_self n))
      have hζ_an : star ζ - a n ≠ 0 := by
        intro h0
        apply hζ n (Nat.lt_succ_self n)
        have := congrArg star h0
        simpa [sub_eq_zero] using this
      have hζz : star ζ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzζ)
      have hI : (2 : ℂ) * I ≠ 0 := by simp
      have hsqrt_star : star (((Real.sqrt (a n).im : ℝ) : ℂ)) = ((Real.sqrt (a n).im : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      simp only [star_mul, star_div₀, star_sub, star_star, hsqrt_star]
      have hfactor :
          star (blaschkeProd a n ζ) * (((Real.sqrt (a n).im : ℝ) : ℂ) / (star ζ - a n)) *
              (((Real.sqrt (a n).im : ℝ) : ℂ) / (z - star (a n)) * blaschkeProd a n z) +
            ((star ζ - star (a n)) / (star ζ - a n) * star (blaschkeChi a n) *
                star (blaschkeProd a n ζ)) *
              (blaschkeProd a n z * (blaschkeChi a n * ((z - a n) / (z - star (a n))))) /
              (2 * I * (star ζ - z)) =
            (star (blaschkeProd a n ζ) * blaschkeProd a n z) *
              ((((Real.sqrt (a n).im : ℝ) : ℂ) ^ 2) / ((star ζ - a n) * (z - star (a n))) +
                (star (blaschkeChi a n) * blaschkeChi a n) *
                  (((star ζ - star (a n)) * (z - a n)) /
                    ((star ζ - a n) * (z - star (a n)) * (2 * I * (star ζ - z))))) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hfactor, hsqrt, hchi, one_mul, div_eq_mul_inv]
      congr 1
      field_simp [hI, hζz, hζ_an, hz_an]
      calc (((a n).im : ℝ) : ℂ) * 2 * I * (star ζ - z) +
              (star ζ - star (a n)) * (z - a n)
          = (2 * I * (((a n).im : ℝ) : ℂ)) * (star ζ - z) +
              (star ζ - star (a n)) * (z - a n) := by ring
        _ = (a n - star (a n)) * (star ζ - z) + (star ζ - star (a n)) * (z - a n) := by rw [h2im]
        _ = (star ζ - a n) * (z - star (a n)) := by ring
    exact hstep.symm

/-- **Dzhrbashyan's identity on the closed upper half-plane**: when `0 ≤ z.im` and `0 ≤ ζ.im`
with `z ≠ star ζ`, the poles `star (a k)` lie in $\mathbb{C}_-$ and are automatically avoided. -/
theorem dzhrbashyan_identity_of_im_nonneg {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) {z ζ : ℂ}
    (hz : 0 ≤ z.im) (hζ : 0 ≤ ζ.im) (hzζ : z ≠ star ζ) (n : ℕ) :
    (2 * I * (star ζ - z))⁻¹ =
      (∑ k ∈ Finset.range n,
        star (takenakaMalmquistReal a k ζ) * takenakaMalmquistReal a k z) +
      star (blaschkeProd a n ζ) * blaschkeProd a n z / (2 * I * (star ζ - z)) :=
  dzhrbashyan_identity ha hzζ n
    (fun k _ ↦ sub_ne_zero.mp (sub_star_ne_zero_of_im_nonneg (ha k) hz))
    (fun k _ ↦ sub_ne_zero.mp (sub_star_ne_zero_of_im_nonneg (ha k) hζ))

end TakenakaMalmquistAlgebra

/-! ### 4. Orthonormality on `ℝ` and `H₂(ℂ_+)` Representation (Theorem 1.1) -/

section OrthonormalAndRepresentation

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      ext t; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun z ↦ ∏ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousOn_const
  | insert i s hi ih =>
    have h1 : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableOn_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, norm_mul]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    nlinarith [norm_nonneg (f i), norm_nonneg (∏ j ∈ s, f j)]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Squared $L^2(\mathbb{R})$ norm of `takenakaMalmquistReal a n`:
$\int_{-\infty}^\infty |\Phi_n(t)|^2\,\mathrm{d}t = \pi$. -/
theorem takenakaMalmquistReal_norm_sq_integral {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n : ℕ) :
    Integrable (fun t : ℝ ↦ ‖takenakaMalmquistReal a n (t : ℂ)‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖takenakaMalmquistReal a n (t : ℂ)‖ ^ 2) = Real.pi := by
  set α : ℝ := (a n).re
  set β : ℝ := (a n).im
  have hβ : 0 < β := ha n
  have hnorm : ∀ t : ℝ,
      ‖takenakaMalmquistReal a n (t : ℂ)‖ ^ 2 =
        β⁻¹ * (1 + ((t - α) / β) ^ 2)⁻¹ := fun t ↦ by
    rw [takenakaMalmquistReal_def, norm_mul, mul_pow, norm_blaschkeProd_ofReal ha n t, one_pow,
      mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hβ.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((t : ℂ) - star (a n)).re = t - α := by simp [α]
    have him : ((t : ℂ) - star (a n)).im = β := by simp [β]
    rw [hre, him]
    have hden : (t - α) ^ 2 + β ^ 2 ≠ 0 := by positivity
    field_simp [hβ.ne', hden]
    ring
  have hint : Integrable (fun t : ℝ ↦ ‖takenakaMalmquistReal a n (t : ℂ)‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact ((integrable_inv_one_add_sq.comp_div hβ.ne').comp_sub_right α).const_mul _
  refine ⟨hint, ?_⟩
  simp_rw [hnorm]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / β) ^ 2)⁻¹) α,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) β, smul_eq_mul,
    integral_univ_inv_one_add_sq, abs_of_pos hβ]
  field_simp [hβ.ne']

/-- Integrability of `takenakaMalmquistReal a n t * star (takenakaMalmquistReal a m t)` on `ℝ`. -/
theorem integrable_takenakaMalmquistReal_mul_star {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n m : ℕ) :
    Integrable (fun t : ℝ ↦
      takenakaMalmquistReal a n (t : ℂ) * star (takenakaMalmquistReal a m (t : ℂ))) volume := by
  have h1 := (takenakaMalmquistReal_norm_sq_integral ha n).1
  have h2 := (takenakaMalmquistReal_norm_sq_integral ha m).1
  have haes1 : AEStronglyMeasurable (fun t : ℝ ↦ takenakaMalmquistReal a n (t : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [takenakaMalmquistReal_def, blaschkeProd_def]
    refine (continuous_const.div (continuous_ofReal.sub continuous_const) fun t ↦
      sub_star_ne_zero_of_im_nonneg (ha n) (by simp)).mul
      (continuous_prod_finset _ _ fun k _ ↦ continuous_const.mul
        ((continuous_ofReal.sub continuous_const).div (continuous_ofReal.sub continuous_const)
          fun t ↦ sub_star_ne_zero_of_im_nonneg (ha k) (by simp)))
  have haes2 : AEStronglyMeasurable (fun t : ℝ ↦ takenakaMalmquistReal a m (t : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [takenakaMalmquistReal_def, blaschkeProd_def]
    refine (continuous_const.div (continuous_ofReal.sub continuous_const) fun t ↦
      sub_star_ne_zero_of_im_nonneg (ha m) (by simp)).mul
      (continuous_prod_finset _ _ fun k _ ↦ continuous_const.mul
        ((continuous_ofReal.sub continuous_const).div (continuous_ofReal.sub continuous_const)
          fun t ↦ sub_star_ne_zero_of_im_nonneg (ha k) (by simp)))
  refine ((h1.add h2).div_const 2).mono' (haes1.mul haes2.star) (ae_of_all _ fun t ↦ ?_)
  simp only [Pi.add_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖takenakaMalmquistReal a n (t : ℂ)‖ -
    ‖takenakaMalmquistReal a m (t : ℂ)‖),
    norm_nonneg (takenakaMalmquistReal a n (t : ℂ)),
    norm_nonneg (takenakaMalmquistReal a m (t : ℂ))]

private lemma abs_im_le_norm_sub_of_im_nonneg {w z : ℂ} (hz : 0 ≤ z.im) :
    w.im ≤ ‖z - star w‖ := by
  have h1 : w.im ≤ (z - star w).im := by simp; linarith
  exact h1.trans (Complex.abs_im_le_norm _ |> le_trans (le_abs_self _))

private lemma exists_const_bound_inv_sub_star {w : ℂ} (hw : 0 < w.im) :
    ∃ C > 0, ∀ z : ℂ, 0 ≤ z.im → ‖(z - star w)⁻¹‖ ≤ C / (1 + ‖z‖) := by
  refine ⟨(1 + ‖star w‖) / w.im + 1, by positivity, fun z hz ↦ ?_⟩
  have hge1 : w.im ≤ ‖z - star w‖ := abs_im_le_norm_sub_of_im_nonneg hz
  have htri : ‖z‖ ≤ ‖z - star w‖ + ‖star w‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - star w) (star w)
  have hmul : 1 + ‖star w‖ ≤ (1 + ‖star w‖) / w.im * ‖z - star w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    nlinarith [norm_nonneg (star w)]
  rw [norm_inv, inv_eq_one_div]
  exact (div_le_div_iff₀ (hw.trans_le hge1) (by positivity)).mpr (by linarith)

private lemma norm_sub_le_norm_sub_star_of_im_nonneg {w z : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im) :
    ‖z - w‖ ≤ ‖z - star w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, Complex.star_def, Complex.conj_re, sub_im, Complex.conj_im, sub_neg_eq_add]
  nlinarith

private lemma blaschkeFactor_norm_le_one_of_im_nonneg {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (k : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖blaschkeChi a k * ((z - a k) / (z - star (a k)))‖ ≤ 1 := by
  rw [norm_mul, norm_blaschkeChi a k, one_mul, norm_div]
  have hden : 0 < ‖z - star (a k)‖ :=
    norm_pos_iff.mpr (sub_star_ne_zero_of_im_nonneg (ha k) hz)
  exact (div_le_one hden).mpr (norm_sub_le_norm_sub_star_of_im_nonneg (ha k) hz)

private lemma takenakaMalmquistReal_inner_eq_zero_of_lt {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    {k m : ℕ} (hkm : k < m) :
    (∫ t : ℝ,
      takenakaMalmquistReal a m (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) = 0 := by
  let c₀ : ℂ := ((Real.sqrt (a m).im : ℝ) : ℂ) * ((Real.sqrt (a k).im : ℝ) : ℂ) * blaschkeChi a k
  let tail : ℂ → ℂ := fun z ↦
    ∏ j ∈ Finset.Ico (k + 1) m, blaschkeChi a j * ((z - a j) / (z - star (a j)))
  let g : ℂ → ℂ := fun z ↦ c₀ * ((z - star (a m))⁻¹ * (z - star (a k))⁻¹) * tail z
  have hcongr : ∀ t : ℝ,
      takenakaMalmquistReal a m (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)) = g (t : ℂ) := by
    intro t
    have hsplit : blaschkeProd a m (t : ℂ) =
        blaschkeProd a k (t : ℂ) *
          ((blaschkeChi a k * (((t : ℂ) - a k) / ((t : ℂ) - star (a k)))) * tail (t : ℂ)) := by
      rw [blaschkeProd_def, blaschkeProd_def, ← Finset.prod_range_mul_prod_Ico _ hkm.le]
      congr 1
      exact Finset.prod_eq_prod_Ico_succ_bot hkm
        (fun j ↦ blaschkeChi a j * (((t : ℂ) - a j) / ((t : ℂ) - star (a j))))
    have htak : (t : ℂ) - a k ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [sub_im, Complex.ofReal_im, zero_im, zero_sub, neg_eq_zero] at this
      exact (ha k).ne' this
    have hsqrt_k : star (((Real.sqrt (a k).im : ℝ) : ℂ)) = ((Real.sqrt (a k).im : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hstar_t : star ((t : ℂ)) = (t : ℂ) := Complex.conj_ofReal t
    rw [takenakaMalmquistReal_def, takenakaMalmquistReal_def, hsplit]
    simp only [star_mul, star_div₀, star_sub, star_star, hsqrt_k, hstar_t]
    calc ((Real.sqrt (a m).im : ℝ) : ℂ) / ((t : ℂ) - star (a m)) *
            (blaschkeProd a k (t : ℂ) *
              (blaschkeChi a k * (((t : ℂ) - a k) / ((t : ℂ) - star (a k))) * tail (t : ℂ))) *
          (star (blaschkeProd a k (t : ℂ)) * (((Real.sqrt (a k).im : ℝ) : ℂ) / ((t : ℂ) - a k)))
        = c₀ * (((t : ℂ) - star (a m))⁻¹ * ((t : ℂ) - star (a k))⁻¹) * tail (t : ℂ) *
            (blaschkeProd a k (t : ℂ) * star (blaschkeProd a k (t : ℂ))) *
            (((t : ℂ) - a k) / ((t : ℂ) - a k)) := by
          simp only [c₀, div_eq_mul_inv]; ring
      _ = g (t : ℂ) := by
          rw [blaschkeProd_mul_star_ofReal ha k t, div_self htak, mul_one, mul_one]
  have htail_cont : ContinuousOn tail {z : ℂ | 0 ≤ z.im} :=
    continuousOn_prod_finset _ _ fun j _ ↦
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
        (continuousOn_id.sub continuousOn_const) fun z hz ↦
          sub_star_ne_zero_of_im_nonneg (ha j) hz)
  have htail_diff : DifferentiableOn ℂ tail {z : ℂ | 0 < z.im} :=
    differentiableOn_prod_finset _ _ fun j _ ↦
      (differentiableOn_const _).mul ((differentiableOn_id.sub (differentiableOn_const _)).div
        (differentiableOn_id.sub (differentiableOn_const _)) fun z hz ↦
          sub_star_ne_zero_of_im_nonneg (ha j) (le_of_lt hz))
  have htail_bound : ∀ z : ℂ, 0 ≤ z.im → ‖tail z‖ ≤ 1 := fun z hz ↦
    norm_prod_le_one_of_le_one _ _ fun j _ ↦ blaschkeFactor_norm_le_one_of_im_nonneg ha j hz
  have hg_cont : ContinuousOn (fun z : ℂ ↦ (z - I) * g z) {z : ℂ | 0 ≤ z.im} := by
    refine (continuousOn_id.sub continuousOn_const).mul ?_
    refine (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_star_ne_zero_of_im_nonneg (ha m) hz).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
        sub_star_ne_zero_of_im_nonneg (ha k) hz))).mul htail_cont
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - I) * g z) {z : ℂ | 0 < z.im} := by
    refine (differentiableOn_id.sub (differentiableOn_const _)).mul ?_
    refine ((differentiableOn_const _).mul
      (((differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz ↦
        sub_star_ne_zero_of_im_nonneg (ha m) (le_of_lt hz)).mul
      ((differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz ↦
        sub_star_ne_zero_of_im_nonneg (ha k) (le_of_lt hz)))).mul htail_diff
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_const_bound_inv_sub_star (ha m)
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_const_bound_inv_sub_star (ha k)
  have hg_hardy : IsInUpperHalfPlaneHardy (fun z : ℂ ↦ (z - I) * g z) := by
    refine isInUpperHalfPlaneHardy_of_norm_le_div hg_cont hg_diff
      (C := 2 * ‖c₀‖ * C₁ * C₂) fun z hz ↦ ?_
    have h1 : ‖z - I‖ ≤ 2 * (1 + ‖z‖) := by
      have := norm_sub_le z I
      linarith [norm_I, norm_nonneg z]
    calc ‖(z - I) * g z‖
        = ‖z - I‖ * (‖c₀‖ * (‖(z - star (a m))⁻¹‖ * ‖(z - star (a k))⁻¹‖) * ‖tail z‖) := by
          simp only [g, norm_mul]
      _ ≤ (2 * (1 + ‖z‖)) * (‖c₀‖ * ((C₁ / (1 + ‖z‖)) * (C₂ / (1 + ‖z‖))) * 1) := by
          gcongr
          · exact hbound₁ z hz
          · exact hbound₂ z hz
          · exact htail_bound z hz
      _ = (2 * ‖c₀‖ * C₁ * C₂) / (1 + ‖z‖) := by
          have hpos : (1 + ‖z‖) ≠ 0 := by positivity
          field_simp [hpos]
  rw [integral_congr_ae (ae_of_all _ hcongr)]
  exact integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I hg_hardy

/-- **Orthonormality of the Takenaka–Malmquist system on $\mathbb{R}$**:
$\frac{1}{\pi} \int_{-\infty}^\infty \Phi_n(t) \overline{\Phi_m(t)}\,\mathrm{d}t = \delta_{n,m}$. -/
theorem takenakaMalmquistReal_orthonormal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n m : ℕ) :
    ((Real.pi : ℂ)⁻¹) *
        ∫ t : ℝ, takenakaMalmquistReal a n (t : ℂ) * star (takenakaMalmquistReal a m (t : ℂ)) =
      if n = m then 1 else 0 := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have h0 : (∫ t : ℝ,
        takenakaMalmquistReal a m (t : ℂ) * star (takenakaMalmquistReal a n (t : ℂ))) = 0 :=
      takenakaMalmquistReal_inner_eq_zero_of_lt ha hlt
    have hconj := congrArg (starRingEnd ℂ) h0
    rw [← integral_conj] at hconj
    have hswap : (∫ t : ℝ,
        (starRingEnd ℂ) (takenakaMalmquistReal a m (t : ℂ) *
          star (takenakaMalmquistReal a n (t : ℂ)))) =
        ∫ t : ℝ, takenakaMalmquistReal a n (t : ℂ) * star (takenakaMalmquistReal a m (t : ℂ)) := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [mul_comm]
    rw [hswap, map_zero] at hconj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, hconj, mul_zero]
  · simp only [↓reduceIte]
    have hcongr : ∀ t : ℝ,
        takenakaMalmquistReal a n (t : ℂ) * star (takenakaMalmquistReal a n (t : ℂ)) =
          ((‖takenakaMalmquistReal a n (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun t ↦ by
      simp only [Complex.star_def]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hcongr]
    rw [integral_complex_ofReal, (takenakaMalmquistReal_norm_sq_integral ha n).2]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact inv_mul_cancel₀ hpi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
      takenakaMalmquistReal_inner_eq_zero_of_lt ha hgt, mul_zero]

/-- **Takenaka–Malmquist / Dzhrbashyan representation in $H_2(\mathbb{C}_+)$**:
for any `f ∈ H₂(ℂ_+)`, `n : ℕ`, and `z ∈ ℂ_+`,
$$f(z) = \sum_{k < n} c_k(f)\Phi_k(z)
  + \frac{B_n(z)}{2\pi\mathrm{i}}
    \int_{-\infty}^\infty \frac{f(t)\overline{B_n(t)}}{t - z}\,\mathrm{d}t.$$ -/
theorem takenakaMalmquist_representation {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    {f : ℂ → ℂ} (hf : IsInUpperHalfPlaneHardy f) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (∀ k : ℕ, Integrable (fun t : ℝ ↦ f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)))
      volume) ∧
    Integrable (fun t : ℝ ↦
      f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) volume ∧
    f z = takenakaMalmquistPartialSum a (fun t : ℝ ↦ f (t : ℂ)) n z +
      blaschkeProd a n z * ((2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t : ℝ, f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) := by
  have hint_coeff : ∀ k : ℕ,
      Integrable (fun t : ℝ ↦ f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) volume := by
    intro k
    have h1 := hf.integrable_sq_real
    have h2 := (takenakaMalmquistReal_norm_sq_integral ha k).1
    have haes2 : AEStronglyMeasurable (fun t : ℝ ↦ takenakaMalmquistReal a k (t : ℂ)) volume := by
      refine Continuous.aestronglyMeasurable ?_
      simp only [takenakaMalmquistReal_def, blaschkeProd_def]
      refine (continuous_const.div (continuous_ofReal.sub continuous_const) fun t ↦
        sub_star_ne_zero_of_im_nonneg (ha k) (by simp)).mul
        (continuous_prod_finset _ _ fun j _ ↦ continuous_const.mul
          ((continuous_ofReal.sub continuous_const).div (continuous_ofReal.sub continuous_const)
            fun t ↦ sub_star_ne_zero_of_im_nonneg (ha j) (by simp)))
    refine ((h1.add h2).div_const 2).mono' (hf.aestronglyMeasurable_real.mul haes2.star)
      (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.add_apply, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖f (t : ℂ)‖ - ‖takenakaMalmquistReal a k (t : ℂ)‖),
      norm_nonneg (f (t : ℂ)), norm_nonneg (takenakaMalmquistReal a k (t : ℂ))]
  obtain ⟨hint_cauchy, hcauchy⟩ := cauchy_integral_upperHalfPlaneHardy hf hz
  have haes_B : AEStronglyMeasurable (fun t : ℝ ↦ star (blaschkeProd a n (t : ℂ))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [blaschkeProd_def]
    exact continuous_star.comp (continuous_prod_finset _ _ fun j _ ↦ continuous_const.mul
      ((continuous_ofReal.sub continuous_const).div (continuous_ofReal.sub continuous_const)
        fun t ↦ sub_star_ne_zero_of_im_nonneg (ha j) (by simp)))
  have hint_rem : Integrable (fun t : ℝ ↦
      f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) volume := by
    have haes_den : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) volume :=
      ((continuous_ofReal.sub continuous_const).inv₀ fun t h0 ↦
        hz.ne' (by simpa [sub_eq_zero] using congrArg Complex.im h0)).aestronglyMeasurable
    have h_eq : (fun t : ℝ ↦ f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) =
        fun t : ℝ ↦ (f (t : ℂ) * star (blaschkeProd a n (t : ℂ))) * ((t : ℂ) - z)⁻¹ := by
      ext t; exact div_eq_mul_inv _ _
    rw [h_eq]
    refine hint_cauchy.norm.mono' ((hf.aestronglyMeasurable_real.mul haes_B).mul haes_den)
      (ae_of_all _ fun t ↦ ?_)
    simp only [norm_mul, norm_inv, norm_star, norm_blaschkeProd_ofReal ha n t, mul_one,
      div_eq_mul_inv, le_rfl]
  refine ⟨hint_coeff, hint_rem, ?_⟩
  have h2piI : (2 * (Real.pi : ℂ) * I)⁻¹ = ((Real.pi : ℂ)⁻¹) * (2 * I)⁻¹ := by
    have h2 : (2 : ℂ) * (Real.pi : ℂ) * I = (Real.pi : ℂ) * (2 * I) := by ring
    rw [h2, mul_inv]
  have hpoint : ∀ t : ℝ,
      f (t : ℂ) / ((t : ℂ) - z) =
        (∑ k ∈ Finset.range n,
          (2 * I * takenakaMalmquistReal a k z) *
            (f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)))) +
        blaschkeProd a n z * (f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) := by
    intro t
    have hzζ : z ≠ star ((t : ℝ) : ℂ) := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have hdz := dzhrbashyan_identity_of_im_nonneg ha hz.le (by simp) hzζ n
    have htz : (t : ℂ) - z ≠ 0 := fun h0 ↦
      hz.ne' (by simpa [sub_eq_zero] using congrArg Complex.im h0)
    have hstar_t : star ((t : ℝ) : ℂ) - z = (t : ℂ) - z := by simp
    rw [hstar_t] at hdz
    have h2I : (2 : ℂ) * I ≠ 0 := by simp
    have hdz' : ((t : ℂ) - z)⁻¹ =
        (∑ k ∈ Finset.range n,
          (2 * I * takenakaMalmquistReal a k z) * star (takenakaMalmquistReal a k (t : ℂ))) +
        blaschkeProd a n z * (star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) := by
      have hmul := congrArg (fun w : ℂ ↦ (2 * I) * w) hdz
      have h1 : (2 * I) * (2 * I * ((t : ℂ) - z))⁻¹ = ((t : ℂ) - z)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2I, one_mul]
      rw [h1, mul_add, Finset.mul_sum] at hmul
      refine hmul.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_)
      · ring
      · field_simp [h2I, htz]
    calc f (t : ℂ) / ((t : ℂ) - z)
        = f (t : ℂ) * ((t : ℂ) - z)⁻¹ := div_eq_mul_inv _ _
      _ = f (t : ℂ) * ((∑ k ∈ Finset.range n,
            (2 * I * takenakaMalmquistReal a k z) * star (takenakaMalmquistReal a k (t : ℂ))) +
          blaschkeProd a n z * (star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z))) := by
          rw [hdz']
      _ = (∑ k ∈ Finset.range n,
            (2 * I * takenakaMalmquistReal a k z) *
              (f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)))) +
          blaschkeProd a n z * (f (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - z)) := by
          rw [mul_add, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
          · ring
          · simp only [div_eq_mul_inv]; ring
  rw [← hcauchy, integral_congr_ae (ae_of_all _ hpoint),
    integral_add
      (integrable_sum_finset _ _ fun k _ ↦ (hint_coeff k).const_mul _)
      (hint_rem.const_mul _),
    integral_sum_finset _ _ fun k _ ↦ (hint_coeff k).const_mul _,
    integral_const_mul, mul_add, Finset.mul_sum, takenakaMalmquistPartialSum_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [integral_const_mul, takenakaMalmquistFourierCoeff_def, h2piI]
    have h2I : (2 : ℂ) * I ≠ 0 := by simp
    calc ((Real.pi : ℂ)⁻¹ * (2 * I)⁻¹) *
          ((2 * I * takenakaMalmquistReal a k z) *
            ∫ t : ℝ, f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)))
        = (((2 * I)⁻¹ * (2 * I)) * takenakaMalmquistReal a k z) *
            ((Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) := by
          ring
      _ = ((Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) *
            takenakaMalmquistReal a k z := by
          rw [inv_mul_cancel₀ h2I, one_mul, mul_comm]
  · ring

end OrthonormalAndRepresentation

end Papers.arxiv_2310_13531
