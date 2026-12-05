module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.Defs
public import Papers.arxiv_2311_05998.MirrorSymmetry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Berry Connection and Quantization of the Zak Phase

This module formalizes the geometric phase theory for one-dimensional mirror-symmetric dispersive
photonic crystals studied in Section 4 of Alexopoulos and Davies (`arXiv:2311.05998`):

1. **Floquet inner product properties (`\eqref{def:innerproduct}`)**: Conjugate symmetry
   `⟨g, f⟩ = conj ⟨f, g⟩`, real-valued diagonal `Im ⟨f, f⟩ = 0`, and quadratic form identity
   `Re ⟨f, f⟩ = ∫₀¹ μ₀ ‖f(x)‖² dx`.
2. **Reality of the Berry connection**: When `‖u_n^{[κ]}‖` is constant in `κ`,
   `⟨∂_κ u_n^{[κ]}, u_n^{[κ]}⟩` is purely imaginary, so
   `(A_n(κ) : ℂ) = -i ⟨∂_κ u_n^{[κ]}, u_n^{[κ]}⟩`.
3. **Gauge invariance modulo `2π`**: Under a periodic phase gauge transformation
   `ũ_n^{[κ]} = e^{i ζ κ} u_n^{[κ]}` (`ζ ∈ ℤ`) of a normalized Bloch branch, the Berry connection
   shifts by `ζ` and the Zak phase shifts by `2π ζ`.
4. **Quantization under mirror symmetry**: Under mirror symmetry
   `u(-κ, x) = e^{i δ(κ)} u(κ, 1 - x)` with unit-norm modes, differentiating the mirror identity on
   `[0, π]` yields `A_n(-κ) + A_n(κ) = -δ'(κ)`, the Zak phase evaluates to `Θ_n = δ(0) - δ(π)`,
   and nondegeneracy of the band-edge Bloch modes at `0` and `π` (via `MirrorSymmetry`) forces
   `e^{i δ(0)}, e^{i δ(π)} ∈ {1, -1}` and hence `Θ_n ∈ π ℤ`. (Note on Theorem 4.3 in
   `main.tex`: differentiating `u_n^{[-κ]}(x)` with respect to `κ`
   carries a chain-rule minus sign on `(∂_κ u_n)^{[-κ]}(x)`, giving `A_n(-κ) + A_n(κ) = -δ'(κ)`
   and `Θ_n = δ(0) - δ(π)` rather than `i A_n(-κ) = -i A_n(κ) + i δ'(κ)` and
   `Θ_n = δ(π) - δ(0)`; both signs yield the same quantization conclusion `Θ_n ∈ π ℤ`.)

## Main declarations

* `Papers.arxiv_2311_05998.floquetInner_conj_symm`,
  `Papers.arxiv_2311_05998.floquetInner_self_im`,
  `Papers.arxiv_2311_05998.floquetInner_self_re`
* `Papers.arxiv_2311_05998.berryConnection_eq_neg_I_mul_of_norm_const`,
  `Papers.arxiv_2311_05998.berryConnection_eq_neg_I_mul_of_hasDerivAt`
* `Papers.arxiv_2311_05998.hasDerivAt_gauge_transform`,
  `Papers.arxiv_2311_05998.berryConnection_gauge_transform`,
  `Papers.arxiv_2311_05998.zakPhase_gauge_transform`
* `Papers.arxiv_2311_05998.berryConnection_neg_add`,
  `Papers.arxiv_2311_05998.berryConnection_neg_add_of_hasDerivAt`,
  `Papers.arxiv_2311_05998.zakPhase_eq_sub_phase`,
  `Papers.arxiv_2311_05998.zakPhase_eq_sub_phase_of_hasDerivAt`,
  `Papers.arxiv_2311_05998.zakPhase_quantized`,
  `Papers.arxiv_2311_05998.zakPhase_quantized_of_mirror_bloch`,
  `Papers.arxiv_2311_05998.nonvacuity_zakPhase_quantized`

## References

- `main.tex` Section 4 (`\label{section:ZP}`,
  `\eqref{def:innerproduct}`, Theorem 4.3).
-/

public section

open Filter MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Floquet Inner Product Properties -/

/-- Conjugate symmetry `⟨g, f⟩ = conj ⟨f, g⟩` of the weighted Floquet inner product. -/
theorem floquetInner_conj_symm (μ₀ : ℝ) (f g : ℝ → ℂ) :
    floquetInner μ₀ g f = starRingEnd ℂ (floquetInner μ₀ f g) := by
  have hfun : (fun x ↦ (μ₀ : ℂ) * g x * starRingEnd ℂ (f x)) =
      fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((μ₀ : ℂ) * f x * starRingEnd ℂ (g x)) := by
    ext x
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  rw [floquetInner_def, floquetInner_def, hfun]
  by_cases hint : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * f x * starRingEnd ℂ (g x)) volume 0 1
  · calc
      ∫ x in (0 : ℝ)..1, (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          ((μ₀ : ℂ) * f x * starRingEnd ℂ (g x))
        = (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * f x * starRingEnd ℂ (g x)) :=
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint
      _ = starRingEnd ℂ (∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * f x * starRingEnd ℂ (g x)) :=
          Complex.conjCLE_apply _
  · have hint' : ¬ IntervalIntegrable
        (fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((μ₀ : ℂ) * f x * starRingEnd ℂ (g x)))
        volume 0 1 := by
      intro h
      have hback : IntervalIntegrable
          (fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ((μ₀ : ℂ) * f x * starRingEnd ℂ (g x))))
          volume 0 1 :=
        ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.1,
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.2⟩
      have hid : (fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ((μ₀ : ℂ) * f x * starRingEnd ℂ (g x)))) =
          fun x ↦ (μ₀ : ℂ) * f x * starRingEnd ℂ (g x) := by
        ext x
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_self_apply]
      exact hint (hid ▸ hback)
    rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hint', map_zero]

/-- The diagonal Floquet inner product `⟨f, f⟩` has zero imaginary part. -/
theorem floquetInner_self_im (μ₀ : ℝ) (f : ℝ → ℂ) :
    (floquetInner μ₀ f f).im = 0 := by
  have h := congrArg Complex.im (floquetInner_conj_symm μ₀ f f)
  simp only [Complex.conj_im] at h
  linarith

/-- Real part of the diagonal Floquet inner product `⟨f, f⟩`. -/
theorem floquetInner_self_re (μ₀ : ℝ) (f : ℝ → ℂ) :
    (floquetInner μ₀ f f).re = ∫ x in (0 : ℝ)..1, μ₀ * Complex.normSq (f x) := by
  have hfun : (fun x : ℝ ↦ (μ₀ : ℂ) * f x * starRingEnd ℂ (f x)) =
      fun x : ℝ ↦ ((μ₀ * Complex.normSq (f x) : ℝ) : ℂ) := by
    ext x
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
  rw [floquetInner_def, hfun, integral_ofReal, Complex.ofReal_re]

/-! ### Reality of the Berry Connection -/

/-- When the `κ`-derivative of `⟨u(κ), u(κ)⟩` vanishes, `⟨∂_κ u(κ), u(κ)⟩` is purely imaginary
and `(A(κ) : ℂ) = -i ⟨∂_κ u(κ), u(κ)⟩`. -/
theorem berryConnection_eq_neg_I_mul_of_norm_const {μ₀ κ : ℝ} {u du_dκ : ℝ → ℝ → ℂ}
    (hzero : ∫ x in (0 : ℝ)..1,
      ((μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x) +
        (μ₀ : ℂ) * u κ x * starRingEnd ℂ (du_dκ κ x)) = 0)
    (hint₁ : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x))
      volume 0 1)
    (hint₂ : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (du_dκ κ x))
      volume 0 1) :
    (floquetInner μ₀ (du_dκ κ) (u κ)).re = 0 ∧
      (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)).im = 0 ∧
      ((berryConnection μ₀ u du_dκ κ : ℝ) : ℂ) = -Complex.I * floquetInner μ₀ (du_dκ κ) (u κ) := by
  have hadd : floquetInner μ₀ (du_dκ κ) (u κ) + floquetInner μ₀ (u κ) (du_dκ κ) = 0 := by
    rw [floquetInner_def, floquetInner_def, ← integral_add hint₁ hint₂]
    exact hzero
  rw [floquetInner_conj_symm μ₀ (du_dκ κ) (u κ)] at hadd
  have hre : (floquetInner μ₀ (du_dκ κ) (u κ)).re = 0 := by
    have h := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  have him : (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)).im = 0 := by
    simp [hre]
  refine ⟨hre, him, ?_⟩
  rw [berryConnection_def]
  apply Complex.ext
  · simp
  · simp [hre]

/-- Variant of `berryConnection_eq_neg_I_mul_of_norm_const` taking explicit `HasDerivAt` hypotheses
for `κ ↦ ⟨u(κ), u(κ)⟩` having derivative `0` and differentiating under the integral sign. -/
theorem berryConnection_eq_neg_I_mul_of_hasDerivAt {μ₀ κ : ℝ} {u du_dκ : ℝ → ℝ → ℂ}
    (hnorm : HasDerivAt (fun k ↦ floquetInner μ₀ (u k) (u k)) 0 κ)
    (hint_deriv : HasDerivAt (fun k ↦ floquetInner μ₀ (u k) (u k))
      (∫ x in (0 : ℝ)..1,
        ((μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x) +
          (μ₀ : ℂ) * u κ x * starRingEnd ℂ (du_dκ κ x))) κ)
    (hint₁ : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x))
      volume 0 1)
    (hint₂ : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (du_dκ κ x))
      volume 0 1) :
    (floquetInner μ₀ (du_dκ κ) (u κ)).re = 0 ∧
      (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)).im = 0 ∧
      ((berryConnection μ₀ u du_dκ κ : ℝ) : ℂ) = -Complex.I * floquetInner μ₀ (du_dκ κ) (u κ) :=
  berryConnection_eq_neg_I_mul_of_norm_const (hint_deriv.unique hnorm) hint₁ hint₂

/-! ### Gauge Transformation Invariance Modulo `2π` -/

private theorem exp_I_mul_real_mul_conj (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Derivative rule for the periodic phase gauge transformation `ũ(κ, x) = e^{i ζ κ} u(κ, x)`. -/
theorem hasDerivAt_gauge_transform (ζ : ℤ) {u du_dκ : ℝ → ℝ → ℂ} {κ x : ℝ}
    (hu : HasDerivAt (fun k ↦ u k x) (du_dκ κ x) κ) :
    HasDerivAt (fun k : ℝ ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) * u k x)
      (Complex.exp (Complex.I * (ζ : ℂ) * κ) *
        (du_dκ κ x + Complex.I * (ζ : ℂ) * u κ x)) κ := by
  have harg : HasDerivAt (fun k : ℝ ↦ Complex.I * (ζ : ℂ) * k)
      (Complex.I * (ζ : ℂ)) κ := by
    simpa using ((hasDerivAt_id κ).ofReal_comp.const_mul (Complex.I * (ζ : ℂ)))
  have hexp : HasDerivAt (fun k : ℝ ↦ Complex.exp (Complex.I * (ζ : ℂ) * k))
      (Complex.exp (Complex.I * (ζ : ℂ) * κ) * (Complex.I * (ζ : ℂ))) κ :=
    (Complex.hasDerivAt_exp _).comp κ harg
  convert hexp.mul hu using 1
  ring

/-- Under `ũ(κ, x) = e^{i ζ κ} u(κ, x)` (`ζ ∈ ℤ`) with `⟨u(κ), u(κ)⟩ = 1`, the Berry connection
transforms by `Ã(κ) = A(κ) + ζ`. -/
theorem berryConnection_gauge_transform {μ₀ κ : ℝ} (ζ : ℤ) {u du_dκ : ℝ → ℝ → ℂ}
    (hnorm : floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x))
      volume 0 1)
    (hint_u : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x))
      volume 0 1) :
    berryConnection μ₀
      (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) * u k x)
      (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) *
        (du_dκ k x + Complex.I * (ζ : ℂ) * u k x)) κ =
      berryConnection μ₀ u du_dκ κ + (ζ : ℝ) := by
  have hunit : Complex.exp (Complex.I * ((ζ : ℝ) * κ : ℝ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * ((ζ : ℝ) * κ : ℝ))) = 1 :=
    exp_I_mul_real_mul_conj ((ζ : ℝ) * κ)
  have harg : Complex.I * (ζ : ℂ) * (κ : ℂ) = Complex.I * (((ζ : ℝ) * κ : ℝ) : ℂ) := by
    push_cast
    ring
  have hunit' : Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ))) = 1 := by
    rwa [harg]
  have hintegrand :
      (fun x ↦ (μ₀ : ℂ) *
        (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)) *
          (du_dκ κ x + Complex.I * (ζ : ℂ) * u κ x)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)) * u κ x)) =
      fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x) +
        (Complex.I * (ζ : ℂ)) * ((μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) := by
    ext x
    rw [map_mul]
    calc
      (μ₀ : ℂ) *
          (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)) *
            (du_dκ κ x + Complex.I * (ζ : ℂ) * u κ x)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ))) *
            starRingEnd ℂ (u κ x))
        = (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (ζ : ℂ) * (κ : ℂ)))) *
            ((μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x) +
              (Complex.I * (ζ : ℂ)) * ((μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x))) := by ring
      _ = (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x) +
            (Complex.I * (ζ : ℂ)) * ((μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) := by
          rw [hunit', one_mul]
  rw [berryConnection_def, berryConnection_def, floquetInner_def, hintegrand,
    intervalIntegral.integral_add hint_du (hint_u.const_mul _),
    intervalIntegral.integral_const_mul]
  rw [← floquetInner_def, ← floquetInner_def, hnorm, mul_one]
  have hmul : -Complex.I * (floquetInner μ₀ (du_dκ κ) (u κ) + Complex.I * (ζ : ℂ)) =
      -Complex.I * floquetInner μ₀ (du_dκ κ) (u κ) + (ζ : ℂ) := by
    calc
      -Complex.I * (floquetInner μ₀ (du_dκ κ) (u κ) + Complex.I * (ζ : ℂ))
        = -Complex.I * floquetInner μ₀ (du_dκ κ) (u κ) + (-Complex.I * Complex.I) * (ζ : ℂ) := by
          ring
      _ = -Complex.I * floquetInner μ₀ (du_dκ κ) (u κ) + (ζ : ℂ) := by simp
  rw [hmul, Complex.add_re, Complex.intCast_re]

/-- Under `ũ(κ, x) = e^{i ζ κ} u(κ, x)` (`ζ ∈ ℤ`), the Zak phase shifts by `2π ζ`. -/
theorem zakPhase_gauge_transform {μ₀ : ℝ} (ζ : ℤ) {u du_dκ : ℝ → ℝ → ℂ}
    (hint_A : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) Real.pi)
    (hnorm : ∀ κ : ℝ, floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : ∀ κ : ℝ,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_u : ∀ κ : ℝ,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) volume 0 1) :
    zakPhase μ₀
      (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) * u k x)
      (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) *
        (du_dκ k x + Complex.I * (ζ : ℂ) * u k x)) =
      zakPhase μ₀ u du_dκ + 2 * Real.pi * (ζ : ℝ) := by
  have hcongr :
      (fun κ ↦ berryConnection μ₀
        (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) * u k x)
        (fun k x ↦ Complex.exp (Complex.I * (ζ : ℂ) * k) *
          (du_dκ k x + Complex.I * (ζ : ℂ) * u k x)) κ) =
      fun κ ↦ berryConnection μ₀ u du_dκ κ + (ζ : ℝ) := by
    ext κ
    exact berryConnection_gauge_transform ζ (hnorm κ) (hint_du κ) (hint_u κ)
  rw [zakPhase_def, zakPhase_def, hcongr,
    intervalIntegral.integral_add hint_A intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-! ### Quantization of the Zak Phase Under Mirror Symmetry -/

/-- Under mirror symmetry `u(-κ, x) = e^{i δ(κ)} u(κ, 1 - x)` with unit-norm modes, the Berry
connection satisfies `A(-κ) + A(κ) = -δ'(κ)`. -/
theorem berryConnection_neg_add {μ₀ κ : ℝ} {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hmirror : ∀ x : ℝ, u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hderiv_mirror : ∀ x : ℝ,
      du_dκ (-κ) x = -Complex.exp (Complex.I * (δ κ : ℂ)) *
        (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)))
    (hnorm : floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x))
      volume 0 1)
    (hint_u : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x))
      volume 0 1) :
    berryConnection μ₀ u du_dκ (-κ) + berryConnection μ₀ u du_dκ κ = -δ' κ := by
  have hunit := exp_I_mul_real_mul_conj (δ κ)
  have hintegrand :
      (fun x ↦ (μ₀ : ℂ) * du_dκ (-κ) x * starRingEnd ℂ (u (-κ) x)) =
      fun x ↦ -((Complex.I * (δ' κ : ℂ)) *
          ((μ₀ : ℂ) * u κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) +
        (μ₀ : ℂ) * du_dκ κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) := by
    ext x
    rw [hmirror x, hderiv_mirror x, map_mul]
    calc
      (μ₀ : ℂ) *
          (-Complex.exp (Complex.I * (δ κ : ℂ)) *
            (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x))) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (δ κ : ℂ))) * starRingEnd ℂ (u κ (1 - x)))
        = -(Complex.exp (Complex.I * (δ κ : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (δ κ : ℂ)))) *
            ((Complex.I * (δ' κ : ℂ)) *
                ((μ₀ : ℂ) * u κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) +
              (μ₀ : ℂ) * du_dκ κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) := by ring
      _ = -((Complex.I * (δ' κ : ℂ)) *
              ((μ₀ : ℂ) * u κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) +
            (μ₀ : ℂ) * du_dκ κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) := by
          rw [hunit]
          ring
  have hrefl_u :
      (∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * u κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) =
      floquetInner μ₀ (u κ) (u κ) := by
    have h := integral_comp_sub_left
      (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) (1 : ℝ) (a := 0) (b := 1)
    norm_num at h
    simpa [floquetInner_def] using h
  have hrefl_du :
      (∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * du_dκ κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) =
      floquetInner μ₀ (du_dκ κ) (u κ) := by
    have h := integral_comp_sub_left
      (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) (1 : ℝ) (a := 0) (b := 1)
    norm_num at h
    simpa [floquetInner_def] using h
  have hint_u_refl : IntervalIntegrable
      (fun x ↦ (μ₀ : ℂ) * u κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) volume 0 1 := by
    simpa using (hint_u.comp_sub_left 1).symm
  have hint_du_refl : IntervalIntegrable
      (fun x ↦ (μ₀ : ℂ) * du_dκ κ (1 - x) * starRingEnd ℂ (u κ (1 - x))) volume 0 1 := by
    simpa using (hint_du.comp_sub_left 1).symm
  have hinner_neg : floquetInner μ₀ (du_dκ (-κ)) (u (-κ)) =
      -(Complex.I * (δ' κ : ℂ) + floquetInner μ₀ (du_dκ κ) (u κ)) := by
    rw [floquetInner_def, hintegrand, intervalIntegral.integral_neg,
      intervalIntegral.integral_add (hint_u_refl.const_mul _) hint_du_refl,
      intervalIntegral.integral_const_mul, hrefl_u, hrefl_du, hnorm, mul_one]
  rw [berryConnection_def, berryConnection_def, hinner_neg]
  have hmul : -Complex.I * -(Complex.I * (δ' κ : ℂ) + floquetInner μ₀ (du_dκ κ) (u κ)) =
      -(δ' κ : ℂ) - (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)) := by
    calc
      -Complex.I * -(Complex.I * (δ' κ : ℂ) + floquetInner μ₀ (du_dκ κ) (u κ))
        = (Complex.I * Complex.I) * (δ' κ : ℂ) -
            (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)) := by
          ring
      _ = -(δ' κ : ℂ) - (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)) := by simp
  rw [hmul, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  ring

/-- Under mirror symmetry across `[0, π]`, the Zak phase equals the phase difference
`δ(0) - δ(π)`. -/
theorem zakPhase_eq_sub_phase {μ₀ : ℝ} {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hderiv_mirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      du_dκ (-κ) x = -Complex.exp (Complex.I * (δ κ : ℂ)) *
        (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)))
    (hnorm : ∀ κ ∈ Set.Icc 0 Real.pi, floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_u : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_A : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) Real.pi)
    (hδ : ∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ)
    (hint_δ' : IntervalIntegrable δ' volume 0 Real.pi) :
    zakPhase μ₀ u du_dκ = δ 0 - δ Real.pi := by
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
    Set.mem_uIcc.mpr (Or.inl ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)
  have hsplit : zakPhase μ₀ u du_dκ =
      (∫ κ in (-Real.pi)..0, berryConnection μ₀ u du_dκ κ) +
        ∫ κ in (0 : ℝ)..Real.pi, berryConnection μ₀ u du_dκ κ := by
    rw [zakPhase_def,
      ← integral_add_adjacent_intervals (hint_A.mono_set (Set.uIcc_subset_uIcc_left h0_mem))
        (hint_A.mono_set (Set.uIcc_subset_uIcc_right h0_mem))]
  have hneg_int : (∫ κ in (-Real.pi)..0, berryConnection μ₀ u du_dκ κ) =
      ∫ κ in (0 : ℝ)..Real.pi, berryConnection μ₀ u du_dκ (-κ) := by
    have h := integral_comp_neg (f := berryConnection μ₀ u du_dκ) (a := 0) (b := Real.pi)
    simp [h]
  have hint_pos : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume 0 Real.pi :=
    hint_A.mono_set (Set.uIcc_subset_uIcc_right h0_mem)
  have hint_neg :
      IntervalIntegrable (fun κ ↦ berryConnection μ₀ u du_dκ (-κ)) volume 0 Real.pi := by
    have h1 : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) 0 :=
      hint_A.mono_set (Set.uIcc_subset_uIcc_left h0_mem)
    simpa using (h1.comp_sub_left 0).symm
  have hcongr : Set.EqOn
      (fun κ ↦ berryConnection μ₀ u du_dκ (-κ) + berryConnection μ₀ u du_dκ κ)
      (fun κ ↦ -δ' κ) (Set.uIcc 0 Real.pi) := by
    intro κ hκ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hκ
    exact berryConnection_neg_add (hmirror κ hκ) (hderiv_mirror κ hκ) (hnorm κ hκ)
      (hint_du κ hκ) (hint_u κ hκ)
  rw [hsplit, hneg_int, ← intervalIntegral.integral_add hint_neg hint_pos, integral_congr hcongr,
    intervalIntegral.integral_neg, integral_eq_sub_of_hasDerivAt hδ hint_δ']
  ring

private theorem exists_int_mul_pi_of_exp_mem {θ : ℝ}
    (hexp : Complex.exp (Complex.I * (θ : ℂ)) ∈ ({1, -1} : Set ℂ)) :
    ∃ k : ℤ, θ = (k : ℝ) * Real.pi := by
  have hsq : Complex.exp (2 * (Complex.I * (θ : ℂ))) = 1 := by
    rw [two_mul, Complex.exp_add]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hexp
    rcases hexp with h1 | hm1
    · rw [h1, mul_one]
    · rw [hm1]
      norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsq
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero] at him
  linarith

/-- **Quantization of the Zak phase** (Theorem 4.3): under mirror symmetry, when the band-edge
parity phase factors `e^{i δ(0)}` and `e^{i δ(π)}` lie in `{1, -1}`, the Zak phase `Θ_n` is an
integer multiple of `π`. -/
theorem zakPhase_quantized {μ₀ : ℝ} {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hderiv_mirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      du_dκ (-κ) x = -Complex.exp (Complex.I * (δ κ : ℂ)) *
        (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)))
    (hnorm : ∀ κ ∈ Set.Icc 0 Real.pi, floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_u : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_A : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) Real.pi)
    (hδ : ∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ)
    (hint_δ' : IntervalIntegrable δ' volume 0 Real.pi)
    (h0 : Complex.exp (Complex.I * (δ 0 : ℂ)) ∈ ({1, -1} : Set ℂ))
    (hpi : Complex.exp (Complex.I * (δ Real.pi : ℂ)) ∈ ({1, -1} : Set ℂ)) :
    ∃ k : ℤ, zakPhase μ₀ u du_dκ = (k : ℝ) * Real.pi := by
  obtain ⟨k₀, hk₀⟩ := exists_int_mul_pi_of_exp_mem h0
  obtain ⟨kπ, hkπ⟩ := exists_int_mul_pi_of_exp_mem hpi
  refine ⟨k₀ - kπ, ?_⟩
  rw [zakPhase_eq_sub_phase hmirror hderiv_mirror hnorm hint_du hint_u hint_A hδ hint_δ',
    hk₀, hkπ]
  push_cast
  ring

private theorem deriv_mirror_of_hasDerivAt {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hu_deriv : ∀ κ ∈ Set.Icc (-Real.pi) Real.pi, ∀ x : ℝ,
      HasDerivAt (fun k ↦ u k x) (du_dκ κ x) κ)
    (hδ : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt δ (δ' κ) κ)
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 Real.pi) (x : ℝ) :
    du_dκ (-κ) x = -Complex.exp (Complex.I * (δ κ : ℂ)) *
      (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)) := by
  have hκ_neg_mem : -κ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨neg_le_neg hκ.2, (neg_nonpos.mpr hκ.1).trans Real.pi_pos.le⟩
  have hκ_mem : κ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨(neg_nonpos.mpr Real.pi_pos.le).trans hκ.1, hκ.2⟩
  have hL : HasDerivAt (fun k ↦ u (-k) x) (-du_dκ (-κ) x) κ := by
    simpa [Function.comp_def, neg_smul] using
      (hu_deriv (-κ) hκ_neg_mem x).scomp κ (hasDerivAt_neg κ)
  have hδC : HasDerivAt (fun k : ℝ ↦ Complex.I * (δ k : ℂ)) (Complex.I * (δ' κ : ℂ)) κ := by
    simpa using ((hδ κ hκ).ofReal_comp.const_mul Complex.I)
  have hexp : HasDerivAt (fun k : ℝ ↦ Complex.exp (Complex.I * (δ k : ℂ)))
      (Complex.exp (Complex.I * (δ κ : ℂ)) * (Complex.I * (δ' κ : ℂ))) κ :=
    (Complex.hasDerivAt_exp _).comp κ hδC
  have huR : HasDerivAt (fun k ↦ u k (1 - x)) (du_dκ κ (1 - x)) κ := hu_deriv κ hκ_mem (1 - x)
  have hR : HasDerivAt (fun k ↦ Complex.exp (Complex.I * (δ k : ℂ)) * u k (1 - x))
      (Complex.exp (Complex.I * (δ κ : ℂ)) *
        (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x))) κ := by
    convert hexp.mul huR using 1
    ring
  have hL_w := hL.hasDerivWithinAt (s := Set.Icc 0 Real.pi)
  have hR_w := hR.hasDerivWithinAt (s := Set.Icc 0 Real.pi)
  have hR_eq : HasDerivWithinAt (fun k ↦ u (-k) x)
      (Complex.exp (Complex.I * (δ κ : ℂ)) *
        (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)))
      (Set.Icc 0 Real.pi) κ :=
    hR_w.congr (fun k hk ↦ hmirror k hk x) (hmirror κ hκ x)
  have hu := uniqueDiffOn_Icc Real.pi_pos κ hκ
  have heq : -du_dκ (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) *
      (Complex.I * (δ' κ : ℂ) * u κ (1 - x) + du_dκ κ (1 - x)) :=
    (hL_w.derivWithin hu).symm.trans (hR_eq.derivWithin hu)
  linear_combination -heq

/-- Under mirror symmetry on `[0, π]`, deriving `∂_κ u(-κ, x)` directly from differentiability
in `κ` yields `A(-κ) + A(κ) = -δ'(κ)`. -/
theorem berryConnection_neg_add_of_hasDerivAt {μ₀ κ : ℝ} {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hκ : κ ∈ Set.Icc 0 Real.pi)
    (hmirror : ∀ k ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-k) x = Complex.exp (Complex.I * (δ k : ℂ)) * u k (1 - x))
    (hu_deriv : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ∀ x : ℝ,
      HasDerivAt (fun t ↦ u t x) (du_dκ k x) k)
    (hδ : ∀ k ∈ Set.Icc 0 Real.pi, HasDerivAt δ (δ' k) k)
    (hnorm : floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x))
      volume 0 1)
    (hint_u : IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x))
      volume 0 1) :
    berryConnection μ₀ u du_dκ (-κ) + berryConnection μ₀ u du_dκ κ = -δ' κ :=
  berryConnection_neg_add (hmirror κ hκ)
    (deriv_mirror_of_hasDerivAt hmirror hu_deriv hδ hκ) hnorm hint_du hint_u

/-- Under mirror symmetry on `[0, π]` and differentiability of `u(·, x)` on `[-π, π]`, the Zak
phase evaluates to `δ(0) - δ(π)`. -/
theorem zakPhase_eq_sub_phase_of_hasDerivAt {μ₀ : ℝ} {u du_dκ : ℝ → ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hu_deriv : ∀ κ ∈ Set.Icc (-Real.pi) Real.pi, ∀ x : ℝ,
      HasDerivAt (fun t ↦ u t x) (du_dκ κ x) κ)
    (hnorm : ∀ κ ∈ Set.Icc 0 Real.pi, floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_u : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_A : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) Real.pi)
    (hδ : ∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ)
    (hint_δ' : IntervalIntegrable δ' volume 0 Real.pi) :
    zakPhase μ₀ u du_dκ = δ 0 - δ Real.pi :=
  zakPhase_eq_sub_phase hmirror
    (fun _ hκ ↦ deriv_mirror_of_hasDerivAt hmirror hu_deriv
      (fun k hk ↦ hδ k ((Set.uIcc_of_le Real.pi_pos.le).symm ▸ hk)) hκ)
    hnorm hint_du hint_u hint_A hδ hint_δ'

private theorem exp_mem_pair_of_parity_relation {θ : ℝ} {f g : ℝ → ℂ}
    (hne : ∃ x : ℝ, f x ≠ 0)
    (hpar : IsSymmetricCellFn f ∨ IsAntisymmetricCellFn f)
    (hg_eq : ∀ x : ℝ, g x = f x)
    (hrel : ∀ x : ℝ, g x = Complex.exp (Complex.I * (θ : ℂ)) * f (1 - x)) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ ({1, -1} : Set ℂ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 : f x₀ = Complex.exp (Complex.I * (θ : ℂ)) * f (1 - x₀) :=
    (hg_eq x₀).symm.trans (hrel x₀)
  rcases hpar with hsym | hanti
  · rw [isSymmetricCellFn_iff.mp hsym x₀] at h1
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) = 1 :=
      mul_right_cancel₀ hx₀ (by linear_combination -h1)
    simp [hexp]
  · rw [isAntisymmetricCellFn_iff.mp hanti x₀] at h1
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) = -1 :=
      mul_right_cancel₀ hx₀ (by linear_combination h1)
    simp [hexp]

/-- **Quantization of the Zak phase** (Theorem 4.3) derived end-to-end from mirror symmetry and
nondegenerate band-edge Bloch eigenmodes at `κ = 0` and `κ = π` (`MirrorSymmetry`). -/
theorem zakPhase_quantized_of_mirror_bloch {μ₀ ω₀ ωπ : ℝ} {ε : ℝ → ℝ → ℝ}
    {lam₀ lamπ : ℂ} {u du_dκ : ℝ → ℝ → ℂ} {u₀' uπ' : ℝ → ℂ} {δ δ' : ℝ → ℝ}
    (hε₀ : IsSymmetricCellFn (fun y ↦ ε y ω₀))
    (hεπ : IsSymmetricCellFn (fun y ↦ ε y ωπ))
    (hbloch₀ : IsBlochEigenmode μ₀ ε 0 ω₀ lam₀ (u 0) u₀')
    (hnd₀ : ∀ v v' : ℝ → ℂ, IsBlochEigenmode μ₀ ε 0 ω₀ lam₀ v v' →
      ∃ c : ℂ, v = fun x ↦ c * u 0 x)
    (hblochπ : IsBlochEigenmode μ₀ ε Real.pi ωπ lamπ (u Real.pi) uπ')
    (hndπ : ∀ v v' : ℝ → ℂ, IsBlochEigenmode μ₀ ε Real.pi ωπ lamπ v v' →
      ∃ c : ℂ, v = fun x ↦ c * u Real.pi x)
    (hper_bz : ∀ x : ℝ, u (-Real.pi) x = u Real.pi x)
    (hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x))
    (hu_deriv : ∀ κ ∈ Set.Icc (-Real.pi) Real.pi, ∀ x : ℝ,
      HasDerivAt (fun t ↦ u t x) (du_dκ κ x) κ)
    (hnorm : ∀ κ ∈ Set.Icc 0 Real.pi, floquetInner μ₀ (u κ) (u κ) = 1)
    (hint_du : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * du_dκ κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_u : ∀ κ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun x ↦ (μ₀ : ℂ) * u κ x * starRingEnd ℂ (u κ x)) volume 0 1)
    (hint_A : IntervalIntegrable (berryConnection μ₀ u du_dκ) volume (-Real.pi) Real.pi)
    (hδ : ∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ)
    (hint_δ' : IntervalIntegrable δ' volume 0 Real.pi) :
    ∃ k : ℤ, zakPhase μ₀ u du_dκ = (k : ℝ) * Real.pi := by
  have hpar₀ := bloch_edge_mode_parity_or_antiparity hε₀ (by simp) hbloch₀ hnd₀
  have hparπ := bloch_edge_mode_parity_or_antiparity hεπ (by simp) hblochπ hndπ
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi_mem : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hne₀ : ∃ x : ℝ, u 0 x ≠ 0 := ((isBlochEigenmode_def _ _ _ _ _ _ _).mp hbloch₀).2.2.1
  have hneπ : ∃ x : ℝ, u Real.pi x ≠ 0 := ((isBlochEigenmode_def _ _ _ _ _ _ _).mp hblochπ).2.2.1
  have h0_exp := exp_mem_pair_of_parity_relation hne₀ hpar₀ (fun _ ↦ rfl)
    (fun x ↦ by simpa using hmirror 0 h0_mem x)
  have hpi_exp := exp_mem_pair_of_parity_relation hneπ hparπ hper_bz (hmirror Real.pi hpi_mem)
  exact zakPhase_quantized hmirror
    (fun κ hκ ↦ deriv_mirror_of_hasDerivAt hmirror hu_deriv
      (fun k hk ↦ hδ k ((Set.uIcc_of_le Real.pi_pos.le).symm ▸ hk)) hκ)
    hnorm hint_du hint_u hint_A hδ hint_δ' h0_exp hpi_exp

/-! ### Non-Vacuity Witness on `cePermittivity` -/

private noncomputable def ceZakC0 (κ : ℝ) : ℝ := (1 + Real.cos κ) / 2
private noncomputable def ceZakC0Deriv (κ : ℝ) : ℝ := -(Real.sin κ / 2)

private noncomputable def ceZakCp (κ : ℝ) : ℝ :=
  ((1 - Real.cos κ) / 2) * ((1 + Real.sin (κ / 2)) / 2)

private noncomputable def ceZakCpDeriv (κ : ℝ) : ℝ :=
  (Real.sin κ / 2) * ((1 + Real.sin (κ / 2)) / 2) +
    ((1 - Real.cos κ) / 2) * (Real.cos (κ / 2) / 4)

private noncomputable def ceZakCm (κ : ℝ) : ℝ := ceZakCp (-κ)
private noncomputable def ceZakCmDeriv (κ : ℝ) : ℝ := -ceZakCpDeriv (-κ)

private noncomputable def ceModePiR (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) - (1 / 10 : ℝ) * Real.cos (3 * Real.pi * x)

private noncomputable def ceZakBasisB (x : ℝ) : ℝ := Real.cos (Real.pi * x) * ceModePiR x
private noncomputable def ceZakBasisC (x : ℝ) : ℝ := Real.sin (Real.pi * x) * ceModePiR x

private noncomputable def ceZakQ (κ x : ℝ) : ℂ :=
  (ceZakC0 κ : ℂ) +
    (ceZakCp κ : ℂ) * (Complex.exp (-Complex.I * Real.pi * x) * ceModePi x) +
    (ceZakCm κ : ℂ) * (Complex.exp (Complex.I * Real.pi * x) * ceModePi x)

private noncomputable def ceZakQDeriv (κ x : ℝ) : ℂ :=
  (ceZakC0Deriv κ : ℂ) +
    (ceZakCpDeriv κ : ℂ) * (Complex.exp (-Complex.I * Real.pi * x) * ceModePi x) +
    (ceZakCmDeriv κ : ℂ) * (Complex.exp (Complex.I * Real.pi * x) * ceModePi x)

private noncomputable def ceZakNormSq (κ : ℝ) : ℝ :=
  ceZakC0 κ ^ 2 +
    2 * ceZakC0 κ * (ceZakCp κ + ceZakCm κ) * (∫ x in (0 : ℝ)..1, ceZakBasisB x) +
    (ceZakCp κ + ceZakCm κ) ^ 2 * (∫ x in (0 : ℝ)..1, ceZakBasisB x ^ 2) +
    (ceZakCm κ - ceZakCp κ) ^ 2 * (∫ x in (0 : ℝ)..1, ceZakBasisC x ^ 2)

private noncomputable def ceZakNormSqDeriv (κ : ℝ) : ℝ :=
  2 * ceZakC0 κ * ceZakC0Deriv κ +
    2 * (ceZakC0Deriv κ * (ceZakCp κ + ceZakCm κ) +
        ceZakC0 κ * (ceZakCpDeriv κ + ceZakCmDeriv κ)) *
      (∫ x in (0 : ℝ)..1, ceZakBasisB x) +
    2 * (ceZakCp κ + ceZakCm κ) * (ceZakCpDeriv κ + ceZakCmDeriv κ) *
      (∫ x in (0 : ℝ)..1, ceZakBasisB x ^ 2) +
    2 * (ceZakCm κ - ceZakCp κ) * (ceZakCmDeriv κ - ceZakCpDeriv κ) *
      (∫ x in (0 : ℝ)..1, ceZakBasisC x ^ 2)

private noncomputable def ceZakNorm (κ : ℝ) : ℝ := Real.sqrt (ceZakNormSq κ)

private noncomputable def ceZakNormDeriv (κ : ℝ) : ℝ :=
  ceZakNormSqDeriv κ / (2 * ceZakNorm κ)

private noncomputable def ceZakBranch (κ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * κ * x) * ceZakQ κ x / (ceZakNorm κ : ℂ)

private noncomputable def ceZakBranchDeriv (κ x : ℝ) : ℂ :=
  ((Complex.I * (x : ℂ) * Complex.exp (Complex.I * κ * x) * ceZakQ κ x +
      Complex.exp (Complex.I * κ * x) * ceZakQDeriv κ x) * (ceZakNorm κ : ℂ) -
    Complex.exp (Complex.I * κ * x) * ceZakQ κ x * (ceZakNormDeriv κ : ℂ)) /
    ((ceZakNorm κ : ℂ) ^ 2)

private theorem ceZakQ_re_im (κ x : ℝ) :
    (ceZakQ κ x).re = ceZakC0 κ + (ceZakCp κ + ceZakCm κ) * ceZakBasisB x ∧
      (ceZakQ κ x).im = (ceZakCm κ - ceZakCp κ) * ceZakBasisC x := by
  have hpi : ceModePi x = (ceModePiR x : ℂ) := by
    rw [ceModePi_apply, ceModePiR]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  have hexp_neg : Complex.exp (-Complex.I * (Real.pi : ℂ) * x) =
      ((Real.cos (Real.pi * x) : ℝ) : ℂ) - ((Real.sin (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * (Real.pi : ℂ) * x = ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_pos : Complex.exp (Complex.I * (Real.pi : ℂ) * x) =
      ((Real.cos (Real.pi * x) : ℝ) : ℂ) + ((Real.sin (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) * x = (((Real.pi * x : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [ceZakQ, hpi, hexp_neg, hexp_pos]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ceZakBasisB, ceZakBasisC]
  constructor <;> ring

private theorem ceZakNormSq_eq_integral (κ : ℝ) :
    ceZakNormSq κ = ∫ x in (0 : ℝ)..1, Complex.normSq (ceZakQ κ x) := by
  have hB : Continuous ceZakBasisB := by unfold ceZakBasisB ceModePiR; fun_prop
  have hC : Continuous ceZakBasisC := by unfold ceZakBasisC ceModePiR; fun_prop
  have hfun : (fun x ↦ Complex.normSq (ceZakQ κ x)) = fun x ↦
      (ceZakC0 κ ^ 2 : ℝ) +
        (2 * ceZakC0 κ * (ceZakCp κ + ceZakCm κ) * ceZakBasisB x +
        ((ceZakCp κ + ceZakCm κ) ^ 2 * ceZakBasisB x ^ 2 +
        (ceZakCm κ - ceZakCp κ) ^ 2 * ceZakBasisC x ^ 2)) := by
    ext x
    obtain ⟨hre, him⟩ := ceZakQ_re_im κ x
    rw [Complex.normSq_apply, hre, him]
    ring
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ ceZakC0 κ ^ 2) volume 0 1 := intervalIntegrable_const
  have hintB : IntervalIntegrable (fun x ↦ 2 * ceZakC0 κ * (ceZakCp κ + ceZakCm κ) * ceZakBasisB x)
      volume 0 1 := (hB.const_mul _).intervalIntegrable 0 1
  have hintB2 : IntervalIntegrable (fun x ↦ (ceZakCp κ + ceZakCm κ) ^ 2 * ceZakBasisB x ^ 2)
      volume 0 1 := ((hB.pow 2).const_mul _).intervalIntegrable 0 1
  have hintC2 : IntervalIntegrable (fun x ↦ (ceZakCm κ - ceZakCp κ) ^ 2 * ceZakBasisC x ^ 2)
      volume 0 1 := ((hC.pow 2).const_mul _).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_add hint0 (hintB.add (hintB2.add hintC2)),
    intervalIntegral.integral_add hintB (hintB2.add hintC2),
    intervalIntegral.integral_add hintB2 hintC2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp [ceZakNormSq]
  ring

private theorem ceZakBasisB_integral :
    ∫ x in (0 : ℝ)..1, ceZakBasisB x = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦
    x / 2 + Real.sin (2 * Real.pi * x) / (4 * Real.pi) -
      Real.sin (2 * Real.pi * x) / (40 * Real.pi) -
      Real.sin (4 * Real.pi * x) / (80 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (ceZakBasisB x) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
    have hd := ((((hasDerivAt_id x).div_const 2).add
        (((Real.hasDerivAt_sin (2 * Real.pi * x)).scomp x h2).div_const (4 * Real.pi))).sub
        (((Real.hasDerivAt_sin (2 * Real.pi * x)).scomp x h2).div_const (40 * Real.pi))).sub
        (((Real.hasDerivAt_sin (4 * Real.pi * x)).scomp x h4).div_const (80 * Real.pi))
    refine hd.congr_deriv ?_
    have hcos_sq : Real.cos (Real.pi * x) ^ 2 = (1 + Real.cos (2 * Real.pi * x)) / 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    have hcos_prod : Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * x) =
        (Real.cos (4 * Real.pi * x) + Real.cos (2 * Real.pi * x)) / 2 := by
      have h := Real.two_mul_cos_mul_cos (Real.pi * x) (3 * Real.pi * x)
      rw [show Real.pi * x + 3 * Real.pi * x = 4 * Real.pi * x by ring,
        show Real.pi * x - 3 * Real.pi * x = -(2 * Real.pi * x) by ring, Real.cos_neg] at h
      linarith
    simp only [ceZakBasisB, ceModePiR, mul_sub]
    rw [show Real.cos (Real.pi * x) * (1 / 10 * Real.cos (3 * Real.pi * x)) =
        1 / 10 * (Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * x)) by ring,
      show Real.cos (Real.pi * x) * Real.cos (Real.pi * x) = Real.cos (Real.pi * x) ^ 2 by ring,
      hcos_sq, hcos_prod]
    field_simp [hpi]
    ring
  have hB : Continuous ceZakBasisB := by unfold ceZakBasisB ceModePiR; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hB.intervalIntegrable 0 1)]
  dsimp [F]
  rw [mul_zero, mul_zero, mul_one, mul_one, Real.sin_zero, Real.sin_two_pi,
    show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]
  ring

private theorem ceZakNormSq_ge (κ : ℝ) : 1 / 4 ≤ ceZakNormSq κ := by
  rw [ceZakNormSq_eq_integral]
  have hcont_re : Continuous (fun x ↦ (ceZakQ κ x).re) := by
    have hfn : (fun x ↦ (ceZakQ κ x).re) =
        fun x ↦ ceZakC0 κ + (ceZakCp κ + ceZakCm κ) * ceZakBasisB x :=
      funext fun x ↦ (ceZakQ_re_im κ x).1
    rw [hfn]; unfold ceZakBasisB ceModePiR; fun_prop
  have hcont_ns : Continuous (fun x ↦ Complex.normSq (ceZakQ κ x)) := by
    have hfn : (fun x ↦ Complex.normSq (ceZakQ κ x)) =
        fun x ↦ (ceZakQ κ x).re ^ 2 + (ceZakQ κ x).im ^ 2 := by
      ext x; rw [Complex.normSq_apply]; ring
    rw [hfn]
    have him_cont : Continuous (fun x ↦ (ceZakQ κ x).im) := by
      have hfn2 : (fun x ↦ (ceZakQ κ x).im) =
          fun x ↦ (ceZakCm κ - ceZakCp κ) * ceZakBasisC x :=
        funext fun x ↦ (ceZakQ_re_im κ x).2
      rw [hfn2]; unfold ceZakBasisC ceModePiR; fun_prop
    exact (hcont_re.pow 2).add (him_cont.pow 2)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ceZakQ κ x).re - 1 / 4 ≤ Complex.normSq (ceZakQ κ x) := fun x _ ↦ by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg ((ceZakQ κ x).re - 1 / 2), sq_nonneg (ceZakQ κ x).im]
  have hcont_sub : Continuous (fun x ↦ (ceZakQ κ x).re - 1 / 4) := hcont_re.sub continuous_const
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_sub.intervalIntegrable 0 1) (hcont_ns.intervalIntegrable 0 1) hpt
  have hB : Continuous ceZakBasisB := by unfold ceZakBasisB ceModePiR; fun_prop
  have hint_re : ∫ x in (0 : ℝ)..1, ((ceZakQ κ x).re - 1 / 4) = 1 / 2 + 1 / 4 * Real.cos κ := by
    have hfun : (fun x ↦ (ceZakQ κ x).re - 1 / 4) =
        fun x ↦ (ceZakC0 κ - 1 / 4) + (ceZakCp κ + ceZakCm κ) * ceZakBasisB x := by
      ext x; rw [(ceZakQ_re_im κ x).1]; ring
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
        ((hB.intervalIntegrable 0 1).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ceZakBasisB_integral]
    have hsum : ceZakCp κ + ceZakCm κ = (1 - Real.cos κ) / 2 := by
      dsimp [ceZakCm, ceZakCp]; rw [neg_div, Real.cos_neg, Real.sin_neg]; ring
    rw [hsum]; dsimp [ceZakC0]; simp; ring
  have hcos := Real.neg_one_le_cos κ
  linarith

private theorem ceZakNorm_pos (κ : ℝ) : 0 < ceZakNorm κ :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (ceZakNormSq_ge κ))

private theorem ceZakC0_hasDerivAt (κ : ℝ) : HasDerivAt ceZakC0 (ceZakC0Deriv κ) κ := by
  have hd := ((Real.hasDerivAt_cos κ).const_add (1 : ℝ)).div_const 2
  refine hd.congr_deriv ?_
  rw [ceZakC0Deriv]; ring

private theorem ceZakCp_hasDerivAt (κ : ℝ) : HasDerivAt ceZakCp (ceZakCpDeriv κ) κ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - Real.cos t) / 2) (Real.sin κ / 2) κ := by
    have hd := ((hasDerivAt_const κ (1 : ℝ)).sub (Real.hasDerivAt_cos κ)).div_const 2
    exact hd.congr_deriv (by ring)
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) κ := by
    simpa using (hasDerivAt_id κ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.sin (t / 2)) / 2) (Real.cos (κ / 2) / 4) κ := by
    have hd := (((Real.hasDerivAt_sin (κ / 2)).scomp κ hhalf).const_add (1 : ℝ)).div_const 2
    exact hd.congr_deriv (by simp [smul_eq_mul]; ring)
  change HasDerivAt (fun t : ℝ ↦ ((1 - Real.cos t) / 2) * ((1 + Real.sin (t / 2)) / 2))
    (ceZakCpDeriv κ) κ
  exact (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem ceZakCm_hasDerivAt (κ : ℝ) : HasDerivAt ceZakCm (ceZakCmDeriv κ) κ := by
  change HasDerivAt (fun t ↦ ceZakCp (-t)) (ceZakCmDeriv κ) κ
  refine ((ceZakCp_hasDerivAt (-κ)).scomp κ (hasDerivAt_neg κ)).congr_deriv ?_
  simp [ceZakCmDeriv, smul_eq_mul]

private theorem ceZakNorm_hasDerivAt (κ : ℝ) : HasDerivAt ceZakNorm (ceZakNormDeriv κ) κ := by
  have h0 := ceZakC0_hasDerivAt κ
  have hp := ceZakCp_hasDerivAt κ
  have hm := ceZakCm_hasDerivAt κ
  have hsum : HasDerivAt (fun t ↦ ceZakCp t + ceZakCm t) (ceZakCpDeriv κ + ceZakCmDeriv κ) κ :=
    hp.add hm
  have hdiff : HasDerivAt (fun t ↦ ceZakCm t - ceZakCp t) (ceZakCmDeriv κ - ceZakCpDeriv κ) κ :=
    hm.sub hp
  have h1 : HasDerivAt (fun t ↦ ceZakC0 t ^ 2) (2 * ceZakC0 κ * ceZakC0Deriv κ) κ := by
    convert h0.pow 2 using 1; ring
  have h2 : HasDerivAt
      (fun t ↦ 2 * ceZakC0 t * (ceZakCp t + ceZakCm t) * ∫ x in (0 : ℝ)..1, ceZakBasisB x)
      (2 * (ceZakC0Deriv κ * (ceZakCp κ + ceZakCm κ) +
          ceZakC0 κ * (ceZakCpDeriv κ + ceZakCmDeriv κ)) *
        ∫ x in (0 : ℝ)..1, ceZakBasisB x) κ := by
    have hm1 := (h0.const_mul 2).mul hsum
    have hm2 := hm1.mul_const (∫ x in (0 : ℝ)..1, ceZakBasisB x)
    exact hm2.congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun t ↦ (ceZakCp t + ceZakCm t) ^ 2 * ∫ x in (0 : ℝ)..1, ceZakBasisB x ^ 2)
      (2 * (ceZakCp κ + ceZakCm κ) * (ceZakCpDeriv κ + ceZakCmDeriv κ) *
        ∫ x in (0 : ℝ)..1, ceZakBasisB x ^ 2) κ := by
    have hm1 := (hsum.pow 2).mul_const (∫ x in (0 : ℝ)..1, ceZakBasisB x ^ 2)
    exact hm1.congr_deriv (by ring)
  have h4 : HasDerivAt
      (fun t ↦ (ceZakCm t - ceZakCp t) ^ 2 * ∫ x in (0 : ℝ)..1, ceZakBasisC x ^ 2)
      (2 * (ceZakCm κ - ceZakCp κ) * (ceZakCmDeriv κ - ceZakCpDeriv κ) *
        ∫ x in (0 : ℝ)..1, ceZakBasisC x ^ 2) κ := by
    have hm1 := (hdiff.pow 2).mul_const (∫ x in (0 : ℝ)..1, ceZakBasisC x ^ 2)
    exact hm1.congr_deriv (by ring)
  have hsq_deriv : HasDerivAt ceZakNormSq (ceZakNormSqDeriv κ) κ := by
    have hs := ((h1.add h2).add h3).add h4
    exact hs.congr_deriv (by rw [ceZakNormSqDeriv])
  have hne : ceZakNormSq κ ≠ 0 := (lt_of_lt_of_le (by norm_num) (ceZakNormSq_ge κ)).ne'
  refine (hsq_deriv.sqrt hne).congr_deriv ?_
  rw [ceZakNormDeriv, ceZakNorm]

private theorem ceZakBranch_hasDerivAt (κ x : ℝ) :
    HasDerivAt (fun t ↦ ceZakBranch t x) (ceZakBranchDeriv κ x) κ := by
  have hc0 : HasDerivAt (fun t : ℝ ↦ (ceZakC0 t : ℂ)) (ceZakC0Deriv κ : ℂ) κ :=
    (ceZakC0_hasDerivAt κ).ofReal_comp
  have hcp : HasDerivAt (fun t : ℝ ↦ (ceZakCp t : ℂ)) (ceZakCpDeriv κ : ℂ) κ :=
    (ceZakCp_hasDerivAt κ).ofReal_comp
  have hcm : HasDerivAt (fun t : ℝ ↦ (ceZakCm t : ℂ)) (ceZakCmDeriv κ : ℂ) κ :=
    (ceZakCm_hasDerivAt κ).ofReal_comp
  have hQ : HasDerivAt (fun t ↦ ceZakQ t x) (ceZakQDeriv κ x) κ :=
    ((hc0.add (hcp.mul_const _)).add (hcm.mul_const _))
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (x : ℂ))
      (Complex.I * (x : ℂ)) κ := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) κ := (hasDerivAt_id κ).ofReal_comp
    convert ((hid.const_mul Complex.I).mul_const (x : ℂ)) using 1; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
      (Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) * (Complex.I * (x : ℂ))) κ :=
    (Complex.hasDerivAt_exp _).comp κ hexp_arg
  have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ceZakQ t x)
      (Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) * (Complex.I * (x : ℂ)) * ceZakQ κ x +
        Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) * ceZakQDeriv κ x) κ :=
    (hexp.mul hQ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hden : HasDerivAt (fun t : ℝ ↦ (ceZakNorm t : ℂ)) (ceZakNormDeriv κ : ℂ) κ :=
    (ceZakNorm_hasDerivAt κ).ofReal_comp
  have hden_ne : (ceZakNorm κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ceZakNorm_pos κ).ne'
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [ceZakBranchDeriv]; ring

private theorem ceZakBranch_continuous :
    Continuous (fun p : ℝ × ℝ ↦ ceZakBranch p.1 p.2) := by
  have hc0 : Continuous ceZakC0 := by unfold ceZakC0; fun_prop
  have hcp : Continuous ceZakCp := by unfold ceZakCp; fun_prop
  have hcm : Continuous ceZakCm := by unfold ceZakCm; exact hcp.comp continuous_neg
  have hQ : Continuous (fun p : ℝ × ℝ ↦ ceZakQ p.1 p.2) := by
    unfold ceZakQ
    simp_rw [ceModePi_apply]
    refine ((Complex.continuous_ofReal.comp (hc0.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (hcp.comp continuous_fst)).mul ?_)).add
      ((Complex.continuous_ofReal.comp (hcm.comp continuous_fst)).mul ?_) <;> fun_prop
  have hnsq : Continuous ceZakNormSq := by
    unfold ceZakNormSq
    fun_prop
  have hn : Continuous ceZakNorm := hnsq.sqrt
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    continuous_fst) |>.mul (Complex.continuous_ofReal.comp continuous_snd)) |>.mul hQ).div
    (Complex.continuous_ofReal.comp (hn.comp continuous_fst))
    fun p ↦ Complex.ofReal_ne_zero.mpr (ceZakNorm_pos p.1).ne'

private theorem ceZakBranchDeriv_continuous :
    Continuous (fun p : ℝ × ℝ ↦ ceZakBranchDeriv p.1 p.2) := by
  have hc0 : Continuous ceZakC0 := by unfold ceZakC0; fun_prop
  have hc0' : Continuous ceZakC0Deriv := by unfold ceZakC0Deriv; fun_prop
  have hcp : Continuous ceZakCp := by unfold ceZakCp; fun_prop
  have hcp' : Continuous ceZakCpDeriv := by unfold ceZakCpDeriv; fun_prop
  have hcm : Continuous ceZakCm := by unfold ceZakCm; exact hcp.comp continuous_neg
  have hcm' : Continuous ceZakCmDeriv := by
    unfold ceZakCmDeriv; exact (hcp'.comp continuous_neg).neg
  have hQ : Continuous (fun p : ℝ × ℝ ↦ ceZakQ p.1 p.2) := by
    unfold ceZakQ
    simp_rw [ceModePi_apply]
    refine ((Complex.continuous_ofReal.comp (hc0.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (hcp.comp continuous_fst)).mul ?_)).add
      ((Complex.continuous_ofReal.comp (hcm.comp continuous_fst)).mul ?_) <;> fun_prop
  have hQ' : Continuous (fun p : ℝ × ℝ ↦ ceZakQDeriv p.1 p.2) := by
    unfold ceZakQDeriv
    simp_rw [ceModePi_apply]
    refine ((Complex.continuous_ofReal.comp (hc0'.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (hcp'.comp continuous_fst)).mul ?_)).add
      ((Complex.continuous_ofReal.comp (hcm'.comp continuous_fst)).mul ?_) <;> fun_prop
  have hnsq : Continuous ceZakNormSq := by
    unfold ceZakNormSq
    fun_prop
  have hnsq' : Continuous ceZakNormSqDeriv := by
    unfold ceZakNormSqDeriv
    fun_prop
  have hn : Continuous ceZakNorm := hnsq.sqrt
  have hn' : Continuous ceZakNormDeriv :=
    hnsq'.div (hn.const_mul 2) fun κ ↦ (mul_pos two_pos (ceZakNorm_pos κ)).ne'
  unfold ceZakBranchDeriv
  refine (((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst) |>.mul (Complex.continuous_ofReal.comp continuous_snd)))).mul hQ).add
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst) |>.mul (Complex.continuous_ofReal.comp continuous_snd))).mul hQ')).mul
    (Complex.continuous_ofReal.comp (hn.comp continuous_fst)) |>.sub
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst) |>.mul (Complex.continuous_ofReal.comp continuous_snd))).mul hQ).mul
      (Complex.continuous_ofReal.comp (hn'.comp continuous_fst)))).div
    ((Complex.continuous_ofReal.comp (hn.comp continuous_fst)).pow 2)
    fun p ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ceZakNorm_pos p.1).ne')

private theorem ceZakQ_mirror (κ x : ℝ) : ceZakQ (-κ) x = ceZakQ κ (1 - x) := by
  have hc0 : ceZakC0 (-κ) = ceZakC0 κ := by simp [ceZakC0, Real.cos_neg]
  have hcp : ceZakCp (-κ) = ceZakCm κ := rfl
  have hcm : ceZakCm (-κ) = ceZakCp κ := by simp [ceZakCm]
  have hpi : ceModePi (1 - x) = -ceModePi x := by
    have ha : (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) = Real.pi - (Real.pi : ℂ) * x := by
      push_cast; ring
    have hc3 : Complex.cos ((3 * Real.pi : ℂ) * ((1 - x : ℝ) : ℂ)) =
        -Complex.cos ((3 * Real.pi : ℂ) * x) := by
      rw [show (3 * Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) =
        ((Real.pi - (3 * Real.pi : ℂ) * x) + Real.pi) + Real.pi by push_cast; ring,
        Complex.cos_add_pi, Complex.cos_add_pi, Complex.cos_pi_sub]; ring
    simp only [ceModePi_apply]; rw [ha, Complex.cos_pi_sub, hc3]; ring
  have he1 : Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) := by
    rw [show -Complex.I * (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) =
        -(Real.pi * Complex.I) + Complex.I * (Real.pi : ℂ) * x by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have he2 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (Real.pi : ℂ) * (x : ℂ)) := by
    rw [show Complex.I * (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) =
        (Real.pi * Complex.I) + (-Complex.I * (Real.pi : ℂ) * x) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  simp only [ceZakQ, hc0, hcp, hcm, hpi, he1, he2]
  ring

private theorem ceZakNorm_neg (κ : ℝ) : ceZakNorm (-κ) = ceZakNorm κ := by
  have hsq : ceZakNormSq (-κ) = ceZakNormSq κ := by
    rw [ceZakNormSq_eq_integral, ceZakNormSq_eq_integral]
    have hfun : (fun x ↦ Complex.normSq (ceZakQ (-κ) x)) =
        fun x ↦ Complex.normSq (ceZakQ κ (1 - x)) := funext fun x ↦ by rw [ceZakQ_mirror]
    rw [hfun]
    have h := integral_comp_sub_left (fun x ↦ Complex.normSq (ceZakQ κ x)) (1 : ℝ) (a := 0) (b := 1)
    norm_num at h
    exact h
  dsimp [ceZakNorm]; rw [hsq]

private theorem ceZakBranch_norm (κ : ℝ) :
    floquetInner 1 (ceZakBranch κ) (ceZakBranch κ) = 1 := by
  have hnorm_fun : (fun x ↦ ((1 : ℝ) : ℂ) * ceZakBranch κ x * starRingEnd ℂ (ceZakBranch κ x)) =
      fun x ↦ ((Complex.normSq (ceZakQ κ x) / ceZakNorm κ ^ 2 : ℝ) : ℂ) := by
    ext x
    simp only [Complex.ofReal_one, one_mul, Complex.mul_conj, ceZakBranch]
    have hexp_nsq : Complex.normSq (Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, show Complex.I * (κ : ℂ) * (x : ℂ) =
        (((κ * x : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [Complex.normSq_div, Complex.normSq_mul, hexp_nsq, one_mul, Complex.normSq_ofReal, sq]
  rw [floquetInner_def, hnorm_fun, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_div, ← ceZakNormSq_eq_integral]
  have hsq : ceZakNorm κ ^ 2 = ceZakNormSq κ :=
    Real.sq_sqrt (le_trans (by norm_num) (ceZakNormSq_ge κ))
  have hne : ceZakNormSq κ ≠ 0 := (lt_of_lt_of_le (by norm_num) (ceZakNormSq_ge κ)).ne'
  rw [hsq, div_self hne, Complex.ofReal_one]

/-- Non-vacuity witness for `zakPhase_quantized_of_mirror_bloch`: on the smooth mirror-symmetric
crystal `cePermittivity`, the normalized Bloch branch `ceZakBranch` interpolates continuously from
the symmetric `κ = 0` mode `ceModeZero` to the anti-symmetric `κ = π` mode `ceModePi` with mirror
gauge `δ(κ) = -κ`, periodic Brillouin-zone endpoints `u(-π) = u(π)`, and Zak phase `Θ = π`. -/
theorem nonvacuity_zakPhase_quantized :
    ∃ (u du_dκ : ℝ → ℝ → ℂ) (uπ' : ℝ → ℂ) (δ δ' : ℝ → ℝ),
      IsBlochEigenmode 1 cePermittivity 0 0 0 (u 0) ceModeZeroDeriv ∧
      IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2) (u Real.pi) uπ' ∧
      (∀ x : ℝ, u (-Real.pi) x = u Real.pi x) ∧
      (∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
        u (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * u κ (1 - x)) ∧
      (∀ κ ∈ Set.Icc (-Real.pi) Real.pi, ∀ x : ℝ,
        HasDerivAt (fun t ↦ u t x) (du_dκ κ x) κ) ∧
      (∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ) ∧
      (∀ κ ∈ Set.Icc 0 Real.pi, floquetInner 1 (u κ) (u κ) = 1) ∧
      zakPhase 1 u du_dκ = Real.pi ∧
      (∃ k : ℤ, zakPhase 1 u du_dκ = (k : ℝ) * Real.pi) := by
  let cπ : ℂ := ((1 / ceZakNorm Real.pi : ℝ) : ℂ)
  let uπ' : ℝ → ℂ := fun x ↦ cπ * ceModePiDeriv x
  let δ : ℝ → ℝ := fun κ ↦ -κ
  let δ' : ℝ → ℝ := fun _ ↦ -1
  have h0_c : ceZakC0 0 = 1 := by simp [ceZakC0]
  have hp0_c : ceZakCp 0 = 0 := by simp [ceZakCp]
  have hm0_c : ceZakCm 0 = 0 := by simp [ceZakCm, ceZakCp]
  have hQ0 : ∀ x, ceZakQ 0 x = 1 := fun x ↦ by simp [ceZakQ, h0_c, hp0_c, hm0_c]
  have hn0 : ceZakNorm 0 = 1 := by
    have hsq : ceZakNormSq 0 = 1 := by simp [ceZakNormSq_eq_integral, hQ0]
    dsimp [ceZakNorm]; rw [hsq, Real.sqrt_one]
  have hu0_eq : ceZakBranch 0 = ceModeZero := funext fun x ↦ by
    simp [ceZakBranch, hQ0 x, hn0, ceModeZero_apply]
  have hpi_c : ceZakC0 Real.pi = 0 := by simp [ceZakC0, Real.cos_pi]
  have hppi_c : ceZakCp Real.pi = 1 := by
    simp [ceZakCp, Real.cos_pi, Real.sin_pi_div_two]
  have hmpi_c : ceZakCm Real.pi = 0 := by
    simp [ceZakCm, ceZakCp, Real.cos_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hupi_eq : ceZakBranch Real.pi = fun x ↦ cπ * ceModePi x := funext fun x ↦ by
    have hmul : Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp [mul_comm]
    simp only [ceZakBranch, ceZakQ, hpi_c, hppi_c, hmpi_c, Complex.ofReal_zero, Complex.ofReal_one,
      zero_add, zero_mul, add_zero, one_mul, cπ]
    rw [← mul_assoc, hmul, one_mul, div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_one,
      one_div]
    ring
  have hu_neg_pi : ∀ x, ceZakBranch (-Real.pi) x = ceZakBranch Real.pi x := fun x ↦ by
    have hcm_npi : ceZakCm (-Real.pi) = 1 := by simp [ceZakCm, hppi_c]
    have hcp_npi : ceZakCp (-Real.pi) = 0 := by
      simp [ceZakCp, Real.cos_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hc0_npi : ceZakC0 (-Real.pi) = 0 := by simp [ceZakC0, Real.cos_pi]
    have hmul : Complex.exp (Complex.I * (-Real.pi : ℝ) * (x : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * ((-Real.pi : ℝ) : ℂ) * (x : ℂ) +
        Complex.I * (Real.pi : ℂ) * (x : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    rw [hupi_eq]
    simp only [ceZakBranch, ceZakQ, hc0_npi, hcp_npi, hcm_npi, Complex.ofReal_zero,
      Complex.ofReal_one, zero_add, zero_mul, add_zero, one_mul, ceZakNorm_neg, cπ]
    rw [← mul_assoc, hmul, one_mul, div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_one,
      one_div]
    ring
  have hcπ_ne : cπ ≠ 0 := by
    dsimp [cπ]; rw [Complex.ofReal_div, Complex.ofReal_one]
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (ceZakNorm_pos Real.pi).ne')
  have hbloch0 : IsBlochEigenmode 1 cePermittivity 0 0 0 (ceZakBranch 0) ceModeZeroDeriv :=
    hu0_eq ▸ ceModeZero_isBlochEigenmode
  have hnd0 : ∀ v v' : ℝ → ℂ, IsBlochEigenmode 1 cePermittivity 0 0 0 v v' →
      ∃ c : ℂ, v = fun x ↦ c * ceZakBranch 0 x := fun v v' hv ↦ by
    obtain ⟨c, hc⟩ := ce_kappa_zero_nondegenerate v v' hv
    exact ⟨c, by rw [hu0_eq]; exact hc⟩
  have hblochπ : IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2)
      (ceZakBranch Real.pi) uπ' := by
    have h0 := (isBlochEigenmode_def 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2)
      ceModePi ceModePiDeriv).mp ceModePi_isBlochEigenmode
    rw [isBlochEigenmode_def]
    refine ⟨h0.1, h0.2.1, ?_, fun x ↦ ?_, fun x ↦ ?_, (isQuasiPeriodic_def _ _ _).mpr fun x ↦ ?_,
      fun x ↦ ?_⟩
    · obtain ⟨x0, hx0⟩ := h0.2.2.1
      exact ⟨x0, by rw [hupi_eq]; exact mul_ne_zero hcπ_ne hx0⟩
    · rw [hupi_eq]; exact (h0.2.2.2.1 x).const_mul cπ
    · have hfun : (fun y ↦ ((1 / cePermittivity y Real.pi : ℝ) : ℂ) * uπ' y) =
          fun y ↦ cπ * (((1 / cePermittivity y Real.pi : ℝ) : ℂ) * ceModePiDeriv y) := by
        ext y; dsimp [uπ']; ring
      rw [hfun]
      exact ((ceModePi_flux_hasDerivAt x).const_mul cπ).differentiableAt
    · obtain ⟨hqa, hqb⟩ := (isQuasiPeriodic_def _ _ _).mp h0.2.2.2.2.2.1 x
      rw [hupi_eq]; dsimp [uπ']; constructor <;> [rw [hqa]; rw [hqb]] <;> ring
    · have hfun : (fun y ↦ ((1 / cePermittivity y Real.pi : ℝ) : ℂ) * uπ' y) =
          fun y ↦ cπ * (((1 / cePermittivity y Real.pi : ℝ) : ℂ) * ceModePiDeriv y) := by
        ext y; dsimp [uπ']; ring
      rw [helmholtzOp_apply, hfun,
        (((ceModePi_flux_hasDerivAt x).const_mul cπ).deriv), hupi_eq]
      norm_num
      ring
  have hndπ : ∀ v v' : ℝ → ℂ,
      IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2) v v' →
      ∃ c : ℂ, v = fun x ↦ c * ceZakBranch Real.pi x := fun v v' hv ↦ by
    obtain ⟨c, hc⟩ := ce_kappa_pi_nondegenerate v v' hv
    refine ⟨c / cπ, funext fun x ↦ ?_⟩
    rw [congrFun hc x, hupi_eq]
    field_simp [hcπ_ne]
  have hmirror : ∀ κ ∈ Set.Icc 0 Real.pi, ∀ x : ℝ,
      ceZakBranch (-κ) x = Complex.exp (Complex.I * (δ κ : ℂ)) * ceZakBranch κ (1 - x) :=
    fun κ _ x ↦ by
      have hexp : Complex.exp (Complex.I * (δ κ : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * ((1 - x : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-κ : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; dsimp [δ]; push_cast; ring
      simp only [ceZakBranch, ceZakQ_mirror, ceZakNorm_neg]
      rw [mul_div_assoc', ← mul_assoc, hexp]
  have hint_du : ∀ κ ∈ Set.Icc 0 Real.pi, IntervalIntegrable
      (fun x ↦ ((1 : ℝ) : ℂ) * ceZakBranchDeriv κ x * starRingEnd ℂ (ceZakBranch κ x))
      volume 0 1 := fun κ _ ↦
    ((Complex.continuous_ofReal.comp continuous_const).mul
      (ceZakBranchDeriv_continuous.comp (continuous_const.prodMk continuous_id)) |>.mul
      (Complex.continuous_conj.comp (ceZakBranch_continuous.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  have hint_u : ∀ κ ∈ Set.Icc 0 Real.pi, IntervalIntegrable
      (fun x ↦ ((1 : ℝ) : ℂ) * ceZakBranch κ x * starRingEnd ℂ (ceZakBranch κ x))
      volume 0 1 := fun κ _ ↦
    ((Complex.continuous_ofReal.comp continuous_const).mul
      (ceZakBranch_continuous.comp (continuous_const.prodMk continuous_id)) |>.mul
      (Complex.continuous_conj.comp (ceZakBranch_continuous.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  have hA_cont : Continuous (berryConnection 1 ceZakBranch ceZakBranchDeriv) := by
    have hbc : berryConnection 1 ceZakBranch ceZakBranchDeriv =
        fun κ ↦ (-Complex.I * floquetInner 1 (ceZakBranchDeriv κ) (ceZakBranch κ)).re :=
      funext (berryConnection_def 1 ceZakBranch ceZakBranchDeriv)
    rw [hbc]
    have hF_cont : Continuous (fun κ ↦ floquetInner 1 (ceZakBranchDeriv κ) (ceZakBranch κ)) := by
      simp_rw [floquetInner_def]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun κ x ↦ ((1 : ℝ) : ℂ) * ceZakBranchDeriv κ x * starRingEnd ℂ (ceZakBranch κ x))
        ?_ 0 1
      refine (continuous_const.mul (ceZakBranchDeriv_continuous)).mul
        (Complex.continuous_conj.comp ceZakBranch_continuous)
    exact Complex.continuous_re.comp (continuous_const.mul hF_cont)
  have hint_A : IntervalIntegrable (berryConnection 1 ceZakBranch ceZakBranchDeriv)
      volume (-Real.pi) Real.pi := hA_cont.intervalIntegrable (-Real.pi) Real.pi
  have hδ : ∀ κ ∈ Set.uIcc 0 Real.pi, HasDerivAt δ (δ' κ) κ := fun κ _ ↦
    by simpa [δ, δ'] using (hasDerivAt_neg κ)
  have hint_δ' : IntervalIntegrable δ' volume 0 Real.pi := intervalIntegrable_const
  have hquant := zakPhase_quantized_of_mirror_bloch (cePermittivity_sym 0)
    (cePermittivity_sym Real.pi) hbloch0 hnd0 hblochπ hndπ hu_neg_pi
    hmirror (fun κ _ x ↦ ceZakBranch_hasDerivAt κ x) (fun κ _ ↦ ceZakBranch_norm κ)
    hint_du hint_u hint_A hδ hint_δ'
  have hzak_eq : zakPhase 1 ceZakBranch ceZakBranchDeriv = Real.pi := by
    rw [zakPhase_eq_sub_phase_of_hasDerivAt hmirror (fun κ _ x ↦ ceZakBranch_hasDerivAt κ x)
      (fun κ _ ↦ ceZakBranch_norm κ) hint_du hint_u hint_A hδ hint_δ']
    dsimp [δ]; ring
  exact ⟨ceZakBranch, ceZakBranchDeriv, uπ', δ, δ', hbloch0, hblochπ, hu_neg_pi,
    hmirror, fun κ _ x ↦ ceZakBranch_hasDerivAt κ x, hδ, fun κ _ ↦ ceZakBranch_norm κ,
    hzak_eq, hquant⟩

end Papers.arxiv_2311_05998
