module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Galtier, "A multiple time scale
   approach for anisotropic inertial wave turbulence", arXiv:2310.14640 (v1),
   https://arxiv.org/abs/2310.14640v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14640.MultipleTimeScale
public import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
public import PaperLib.Analysis.Fourier.TruncatedHilbert
public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributional Long-Time Limits of Oscillatory Phase Kernels

This module formalizes the distributional long-time limits (`t → +∞`) of Sections 3.1 and 3.2
of Sébastien Galtier, "A multiple time scale approach for anisotropic inertial wave turbulence"
(`arXiv:2310.14640v1`):

- Real and imaginary decomposition of `Δ(X, t) = (e^{i X t} - 1) / (i X)` into
  `sin(X t) / X + i (1 - cos(X t)) / X`, and identification of `(1 / t) |Δ(X, t)|²` with
  `2 π` times the real-line Fejér–sinc kernel `ProbabilityTheory.fejerSincKernel t X`.
- Poincaré–Bertrand / Fejér Dirac limit (`arxiv-v1.tex:436`, equation (52)):
  `∫ φ(X) Δ(X, t) Δ(-X, t) dX / t → 2 π φ(0)` as `t → +∞`.
- Riemann–Lebesgue / Sokhotski–Plemelj limit (`arxiv-v1.tex:397`, equation (47)):
  `∫ φ(X) Δ(X, t) dX → π φ(0) + i p.v. ∫ (φ(X) / X) dX` as `t → +∞`.
- Secular difference-quotient kernel `K(X, t) = (Δ(X, t) - Δ(0, t)) / (i X)` and its long-time
  limit (`arxiv-v1.tex:505`, equation (60)):
  `∫ φ(X) K(X, t) dX / t → π φ(0) + i p.v. ∫ (φ(X) / X) dX` as `t → +∞`.

## Main declarations

- `Papers.arxiv_2310_14640.phaseDelta_re_eq`,
  `Papers.arxiv_2310_14640.phaseDelta_im_eq`,
  `Papers.arxiv_2310_14640.phaseDelta_eq_re_add_im`: real and imaginary parts of `Δ(X, t)`.
- `Papers.arxiv_2310_14640.phaseDelta_mul_neg_eq_normSq`,
  `Papers.arxiv_2310_14640.normSq_phaseDelta_eq_fejer`: Fejér–sinc representation of
  `Δ(X, t) Δ(-X, t) = |Δ(X, t)|²`.
- `Papers.arxiv_2310_14640.secularKernel`,
  `Papers.arxiv_2310_14640.inv_mul_secularKernel_eq`: secular difference-quotient kernel
  `(Δ(X, t) - Δ(0, t)) / (i X)` and its real/imaginary decomposition.
- `Papers.arxiv_2310_14640.tendsto_integral_mul_fejerSincKernel`,
  `Papers.arxiv_2310_14640.tendsto_integral_phaseDelta_mul_neg`: equation (52) Dirac limit.
- `Papers.arxiv_2310_14640.tendsto_integral_sin_div_mul`,
  `Papers.arxiv_2310_14640.tendsto_integral_one_sub_cos_div_mul`,
  `Papers.arxiv_2310_14640.tendsto_integral_phaseDelta`: equation (47) Sokhotski–Plemelj limit.
- `Papers.arxiv_2310_14640.tendsto_integral_secularKernel`: equation (60) secular kernel limit.

## Source correspondence

- `arxiv-v1.tex` lines 395–399: equation (47) (Riemann–Lebesgue / Sokhotski–Plemelj limit).
- `arxiv-v1.tex` lines 434–437: equation (52) (Poincaré–Bertrand / Fejér Dirac limit).
- `arxiv-v1.tex` lines 503–506: equation (60) (secular difference-quotient kernel limit).

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14640

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Real and Imaginary Decomposition of Δ(X, t) and the Secular Kernel -/

private lemma integral_ofReal_complex (f : ℝ → ℝ) :
    (∫ X : ℝ, (f X : ℂ)) = ((∫ X : ℝ, f X : ℝ) : ℂ) :=
  integral_ofReal

private lemma exp_sub_one_div_I_mul_eq {X θ : ℝ} (hX : X ≠ 0) :
    (Complex.exp (Complex.I * (θ : ℂ)) - 1) / (Complex.I * (X : ℂ)) =
      ((Real.sin θ / X : ℝ) : ℂ) + Complex.I * ((1 - Real.cos θ) / X : ℝ) := by
  have hXc : Complex.I * (X : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hX)
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [div_eq_iff hXc, hexp]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  have hXr : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  field_simp [hXr]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real-imaginary decomposition `Δ(X, t) = sin(X t) / X + i (1 - cos(X t)) / X` for `X ≠ 0`
(`arxiv-v1.tex:397`). -/
theorem phaseDelta_eq_re_add_im {X : ℝ} (hX : X ≠ 0) (t : ℝ) :
    phaseDelta X t =
      ((Real.sin (X * t) / X : ℝ) : ℂ) + Complex.I * ((1 - Real.cos (X * t)) / X : ℝ) := by
  rw [phaseDelta_eq_div hX t, show Complex.I * (X : ℂ) * (t : ℂ) =
      Complex.I * ((X * t : ℝ) : ℂ) by push_cast; ring,
    exp_sub_one_div_I_mul_eq hX]

/-- Real part of the oscillatory phase kernel `Re Δ(X, t) = sin(X t) / X` for `X ≠ 0`
(`arxiv-v1.tex:397`). -/
theorem phaseDelta_re_eq {X : ℝ} (hX : X ≠ 0) (t : ℝ) :
    (phaseDelta X t).re = Real.sin (X * t) / X := by
  rw [phaseDelta_eq_re_add_im hX t]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- Imaginary part of the oscillatory phase kernel `Im Δ(X, t) = (1 - cos(X t)) / X` for `X ≠ 0`
(`arxiv-v1.tex:397`). -/
theorem phaseDelta_im_eq {X : ℝ} (hX : X ≠ 0) (t : ℝ) :
    (phaseDelta X t).im = (1 - Real.cos (X * t)) / X := by
  rw [phaseDelta_eq_re_add_im hX t]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Product with the opposite-frequency kernel: `Δ(X, t) Δ(-X, t) = |Δ(X, t)|²`. -/
theorem phaseDelta_mul_neg_eq_normSq (X t : ℝ) :
    phaseDelta X t * phaseDelta (-X) t = ((Complex.normSq (phaseDelta X t) : ℝ) : ℂ) := by
  rw [phaseDelta_neg X t, Complex.star_def, Complex.mul_conj]

/-- Identification of `(1 / t) |Δ(X, t)|²` with `2 π` times the real-line Fejér–sinc kernel
for `0 < t` and `X ≠ 0` (`arxiv-v1.tex:436`). -/
theorem normSq_phaseDelta_eq_fejer {X t : ℝ} (ht : 0 < t) (hX : X ≠ 0) :
    (1 / t) * Complex.normSq (phaseDelta X t) =
      2 * Real.pi * ProbabilityTheory.fejerSincKernel t X := by
  rw [Complex.normSq_apply, phaseDelta_re_eq hX t, phaseDelta_im_eq hX t,
    ProbabilityTheory.fejerSincKernel_eq_one_sub_cos_div ht.ne' hX]
  have htrig : Real.sin (X * t) ^ 2 + (1 - Real.cos (X * t)) ^ 2 =
      2 * (1 - Real.cos (t * X)) := by
    have h1 := Real.sin_sq_add_cos_sq (X * t)
    have hcomm : Real.cos (X * t) = Real.cos (t * X) := by ring_nf
    linarith
  have hnum : (Real.sin (X * t) / X) * (Real.sin (X * t) / X) +
      ((1 - Real.cos (X * t)) / X) * ((1 - Real.cos (X * t)) / X) =
      (Real.sin (X * t) ^ 2 + (1 - Real.cos (X * t)) ^ 2) / X ^ 2 := by ring
  rw [hnum, htrig]
  field_simp [ht.ne', hX, Real.pi_ne_zero]

/-- Secular difference-quotient kernel `K(X, t) = (Δ(X, t) - Δ(0, t)) / (i X)` extended
continuously at `X = 0` by `t² / 2` (`arxiv-v1.tex:505`, equation (60)). -/
noncomputable def secularKernel (X t : ℝ) : ℂ :=
  if X = 0 then (t : ℂ) ^ 2 / 2
  else (phaseDelta X t - phaseDelta 0 t) / (Complex.I * (X : ℂ))

theorem secularKernel_def (X t : ℝ) :
    secularKernel X t =
      if X = 0 then (t : ℂ) ^ 2 / 2
      else (phaseDelta X t - phaseDelta 0 t) / (Complex.I * (X : ℂ)) := rfl

@[simp]
theorem secularKernel_zero_left (t : ℝ) : secularKernel 0 t = (t : ℂ) ^ 2 / 2 := by
  simp [secularKernel]

theorem secularKernel_of_ne_zero {X : ℝ} (hX : X ≠ 0) (t : ℝ) :
    secularKernel X t = (phaseDelta X t - phaseDelta 0 t) / (Complex.I * (X : ℂ)) := by
  simp [secularKernel, hX]

/-- Real and imaginary decomposition of `(1 / t) K(X, t)` for `0 < t` and `X ≠ 0`
(`arxiv-v1.tex:505`):
`(1 / t) K(X, t) = π fejerSincKernel(t, X) + i (X t - sin(X t)) / (t X²)`. -/
theorem inv_mul_secularKernel_eq {X t : ℝ} (ht : 0 < t) (hX : X ≠ 0) :
    (1 / (t : ℂ)) * secularKernel X t =
      ((Real.pi * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ) +
        Complex.I * (((X * t - Real.sin (X * t)) / (t * X ^ 2) : ℝ) : ℂ) := by
  rw [secularKernel_of_ne_zero hX t, phaseDelta_eq_re_add_im hX t, phaseDelta_zero_left,
    ProbabilityTheory.fejerSincKernel_eq_one_sub_cos_div ht.ne' hX]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hXr : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hpir : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcos : Real.cos (t * X) = Real.cos (X * t) := by ring_nf
  rw [hcos]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp [htc, hXr, hpir, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### 2. Equation (52): Poincaré–Bertrand / Fejér Dirac Limit -/

/-- Approximate identity property of the real-line Fejér–sinc kernel: for any continuous bounded
function `φ : ℝ → ℝ`, `∫ X, φ(X) fejerSincKernel(t, X) → φ(0)` as `t → +∞`. -/
theorem tendsto_integral_mul_fejerSincKernel {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C : ℝ, ∀ x : ℝ, |φ x| ≤ C) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X)
      atTop (𝓝 (φ 0)) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  set M : ℝ := max C 0 + |φ 0| + 1
  have hM_pos : 0 < M := by
    have := le_max_right C 0; have := abs_nonneg (φ 0); linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0)) (ε / 2) (by positivity)
  set s : ℝ := δ / 2
  have hs_pos : 0 < s := by positivity
  refine ⟨max 1 (8 * M / (Real.pi * s * ε) + 1), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le (le_trans (le_max_left _ _) ht)
  have ht_tail : 8 * M / (Real.pi * s * ε) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) ht)
  have hk_int := ProbabilityTheory.integrable_fejerSincKernel t
  have hk_nonneg := ProbabilityTheory.fejerSincKernel_nonneg ht_pos.le
  have hφk_int : Integrable (fun X : ℝ ↦ φ X * ProbabilityTheory.fejerSincKernel t X) volume :=
    hk_int.bdd_mul hφ_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact (hC x).trans (le_max_left C (0 : ℝ)))
  have hdiff_int : Integrable (fun X : ℝ ↦ (φ X - φ 0) * ProbabilityTheory.fejerSincKernel t X)
      volume :=
    (hφk_int.sub (hk_int.const_mul (φ 0))).congr (ae_of_all _ fun X ↦ by
      simp only [Pi.sub_apply]; ring)
  have habs_int : Integrable (fun X : ℝ ↦ |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X)
      volume :=
    hdiff_int.abs.congr (ae_of_all _ fun X ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hk_nonneg X)])
  have hsub_eq : (∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X) - φ 0 =
      ∫ X : ℝ, (φ X - φ 0) * ProbabilityTheory.fejerSincKernel t X := by
    have hconst : ∫ X : ℝ, φ 0 * ProbabilityTheory.fejerSincKernel t X = φ 0 := by
      rw [integral_const_mul, ProbabilityTheory.integral_fejerSincKernel ht_pos, mul_one]
    calc (∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X) - φ 0
        = (∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X) -
            ∫ X : ℝ, φ 0 * ProbabilityTheory.fejerSincKernel t X := by rw [hconst]
      _ = ∫ X : ℝ, (φ X - φ 0) * ProbabilityTheory.fejerSincKernel t X := by
          rw [← integral_sub hφk_int (hk_int.const_mul (φ 0))]
          exact integral_congr_ae (ae_of_all _ fun X ↦ by ring)
  set S_near : Set ℝ := {X : ℝ | |X| ≤ s}
  have hS_meas : MeasurableSet S_near := (isClosed_le continuous_abs continuous_const).measurableSet
  have hsplit : ∫ X : ℝ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X =
      (∫ X in S_near, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X) +
        ∫ X in S_nearᶜ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X :=
    (integral_add_compl hS_meas habs_int).symm
  have hnear_le : (∫ X in S_near, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X) ≤ ε / 2 := by
    have hpt : ∀ X ∈ S_near,
        |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X ≤
          (ε / 2) * ProbabilityTheory.fejerSincKernel t X := fun X hX ↦ by
      have hdist : dist X 0 < δ := by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hX (by dsimp [s]; linarith)
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.dist_eq] using (hδ hdist).le) (hk_nonneg X)
    calc (∫ X in S_near, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X)
        ≤ ∫ X in S_near, (ε / 2) * ProbabilityTheory.fejerSincKernel t X :=
          setIntegral_mono_on habs_int.integrableOn
            (hk_int.const_mul (ε / 2)).integrableOn hS_meas hpt
      _ = (ε / 2) * ∫ X in S_near, ProbabilityTheory.fejerSincKernel t X := integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ X : ℝ, ProbabilityTheory.fejerSincKernel t X :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hk_int (ae_of_all _ hk_nonneg)) (by positivity)
      _ = ε / 2 := by rw [ProbabilityTheory.integral_fejerSincKernel ht_pos, mul_one]
  have hfar_set : S_nearᶜ = {X : ℝ | s < |X|} := by ext X; simp [S_near, not_le]
  have hfar_lt : (∫ X in S_nearᶜ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X) < ε / 2 := by
    have hpt : ∀ X ∈ S_nearᶜ,
        |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X ≤
          M * ProbabilityTheory.fejerSincKernel t X := fun X _ ↦ by
      have hbd : |φ X - φ 0| ≤ M := by
        have h1 : |φ X - φ 0| ≤ |φ X| + |φ 0| := abs_sub _ _
        have h2 : |φ X| ≤ max C 0 := (hC X).trans (le_max_left C (0 : ℝ))
        dsimp [M]; linarith
      exact mul_le_mul_of_nonneg_right hbd (hk_nonneg X)
    have htail : (∫ X in S_nearᶜ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X) ≤
        M * (4 / (Real.pi * t * s)) := by
      calc (∫ X in S_nearᶜ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X)
          ≤ ∫ X in S_nearᶜ, M * ProbabilityTheory.fejerSincKernel t X :=
            setIntegral_mono_on habs_int.integrableOn
              (hk_int.const_mul M).integrableOn hS_meas.compl hpt
        _ = M * ∫ X in {X : ℝ | s < |X|}, ProbabilityTheory.fejerSincKernel t X := by
            rw [integral_const_mul, hfar_set]
        _ ≤ M * (4 / (Real.pi * t * s)) :=
            mul_le_mul_of_nonneg_left
              (ProbabilityTheory.setIntegral_abs_gt_fejerSincKernel_le ht_pos hs_pos) hM_pos.le
    have hlt_eps : M * (4 / (Real.pi * t * s)) < ε / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < Real.pi * t * s)]
      have hmul : 8 * M < t * (Real.pi * s * ε) :=
        (div_lt_iff₀ (by positivity : 0 < Real.pi * s * ε)).mp ht_tail
      have hA : 2 * (ε / 2 * (Real.pi * t * s)) = t * (Real.pi * s * ε) := by ring
      have hB : 2 * (M * 4) = 8 * M := by ring
      exact lt_of_mul_lt_mul_left (by rw [hA, hB]; exact hmul) zero_le_two
    exact lt_of_le_of_lt htail hlt_eps
  rw [Real.dist_eq, hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ X : ℝ, (φ X - φ 0) * ProbabilityTheory.fejerSincKernel t X‖
      ≤ ∫ X : ℝ, ‖(φ X - φ 0) * ProbabilityTheory.fejerSincKernel t X‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ X : ℝ, |φ X - φ 0| * ProbabilityTheory.fejerSincKernel t X :=
        integral_congr_ae (ae_of_all _ fun X ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nonneg X)])
    _ < ε / 2 + ε / 2 := by rw [hsplit]; linarith
    _ = ε := add_halves ε

/-- Distributional Poincaré–Bertrand / Fejér Dirac limit (`arxiv-v1.tex:436`, equation (52)):
for every continuous compactly supported test function `φ : ℝ → ℝ`,
`(1 / t) ∫ φ(X) Δ(X, t) Δ(-X, t) dX → 2 π φ(0)` as `t → +∞`. -/
theorem tendsto_integral_phaseDelta_mul_neg {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦
      ((1 / t : ℝ) : ℂ) * ∫ X : ℝ, (φ X : ℂ) * (phaseDelta X t * phaseDelta (-X) t))
      atTop (𝓝 ((2 * Real.pi * φ 0 : ℝ) : ℂ)) := by
  have hφ_bdd : ∃ C : ℝ, ∀ x : ℝ, |φ x| ≤ C := by
    obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  have hcast : Tendsto (fun t : ℝ ↦
      (((2 * Real.pi) * ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ))
      atTop (𝓝 ((2 * Real.pi * φ 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_integral_mul_fejerSincKernel hφ_cont hφ_bdd).const_mul (2 * Real.pi))
  refine hcast.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hae : (fun X : ℝ ↦ (φ X : ℂ) * (phaseDelta X t * phaseDelta (-X) t)) =ᵐ[volume]
      fun X : ℝ ↦
        (((t * (2 * Real.pi)) * (φ X * ProbabilityTheory.fejerSincKernel t X) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    rw [phaseDelta_mul_neg_eq_normSq]
    have hnorm : Complex.normSq (phaseDelta X t) =
        t * (2 * Real.pi * ProbabilityTheory.fejerSincKernel t X) := by
      have h1 := normSq_phaseDelta_eq_fejer ht hX0
      field_simp [ht.ne'] at h1 ⊢; linarith
    rw [hnorm]; push_cast; ring
  calc (((2 * Real.pi) * ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ)
      = ((1 / t : ℝ) : ℂ) *
          (((t * (2 * Real.pi)) *
            ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ) := by
          push_cast; field_simp [ht.ne']
    _ = ((1 / t : ℝ) : ℂ) * ∫ X : ℝ, (φ X : ℂ) * (phaseDelta X t * phaseDelta (-X) t) := by
          rw [← integral_const_mul, ← integral_ofReal_complex, integral_congr_ae hae]

/-! ### 3. Regularity, Compact Support, and Riemann–Lebesgue Helpers -/

private lemma exists_radius_support {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : ℝ, R < |X| → φ X = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 1, by positivity, fun X hX ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hle : |X| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hmem
  linarith [le_max_left R₀ 1]

private lemma gt_abs_of_notMem_Icc {R X : ℝ} (hR : 0 < R) (hmem : X ∉ Set.Icc (-R) R) :
    R < |X| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with hlt | hgt
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma integral_indicator_Icc_odd_eq_zero {g : ℝ → ℝ} (R : ℝ)
    (hodd : ∀ X : ℝ, g (-X) = -g X) :
    ∫ X : ℝ, (Set.Icc (-R) R).indicator g X = 0 := by
  rcases le_or_gt (-R) R with hR | hR
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR]
    have hcomp := intervalIntegral.integral_comp_neg (a := -R) (b := R) g
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
    linarith
  · simp [Set.Icc_eq_empty (not_le.mpr hR)]

private noncomputable def originSlope (φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  if X = 0 then deriv φ 0 else (φ X - φ 0) / X

private lemma originSlope_of_ne_zero (φ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0) :
    originSlope φ X = (φ X - φ 0) / X := by simp [originSlope, hX]

private lemma continuous_originSlope {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (originSlope φ) := by
  rw [continuous_iff_continuousAt]
  intro X
  by_cases hX : X = 0
  · subst hX
    have hd : HasDerivAt φ (deriv φ 0) 0 :=
      (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hd ε hε
    refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simpa using hε
    · have hslope : originSlope φ y = slope φ 0 y := by
        simp [originSlope, hy0, slope_def_field]
      have h0 : originSlope φ 0 = deriv φ 0 := by simp [originSlope]
      rw [hslope, h0]
      exact hδ hy0 hy
  · have hcont_at : ContinuousAt (fun x : ℝ ↦ (φ x - φ 0) / x) X :=
      ((hφ.continuous.sub continuous_const).continuousAt.div continuousAt_id hX)
    refine hcont_at.congr ?_
    filter_upwards [eventually_ne_nhds hX] with y hy
    simp [originSlope, hy]

private lemma local_lipschitz_at_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (r : ℝ) :
    ∃ M : ℝ, ∀ y : ℝ, |0 - y| ≤ r → |φ y - φ 0| ≤ M * |0 - y| := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|r|) (b := |r|)).exists_bound_of_continuousOn
    (hφ.continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Set.Icc (-|r|) |r| :=
    abs_le.mp ((by simpa using hy : |y| ≤ r).trans (le_abs_self r))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-|r|) |r| := ⟨neg_nonpos.mpr (abs_nonneg r), abs_nonneg r⟩
  have hlip := (convex_Icc (-|r|) |r|).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hφ.differentiable one_ne_zero).differentiableAt)
    (fun x hx ↦ (hM x hx).trans (le_max_left M (0 : ℝ))) h0_mem hy_mem
  simpa [Real.norm_eq_abs, abs_sub_comm] using hlip

private lemma tendsto_integral_exp_mul_atTop (f : ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, Complex.exp (↑(t * X) * Complex.I) * (f X : ℂ))
      atTop (𝓝 0) := by
  have hrl := Real.tendsto_integral_exp_smul_cocompact (fun X : ℝ ↦ (f X : ℂ))
  let homeo : ℝ ≃ₜ ℝ :=
    Homeomorph.mulRight₀ (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (by positivity)))
  have hmap : Tendsto (fun t : ℝ ↦ -t / (2 * Real.pi)) atTop (cocompact ℝ) := by
    have heq : (fun t : ℝ ↦ -t / (2 * Real.pi)) = fun t ↦ homeo t := by
      ext t; simp [homeo, div_eq_mul_inv]
    rw [heq]; exact homeo.toCocompactMap.cocompact_tendsto'.comp atTop_le_cocompact
  refine (hrl.comp hmap).congr fun t ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  have harg : 2 * Real.pi * (-(X * (-t / (2 * Real.pi)))) = t * X := by
    field_simp [Real.pi_ne_zero]
  simp [Circle.smul_def, Real.fourierChar_apply, harg]

private lemma integrable_exp_mul_ofReal {f : ℝ → ℝ} (hf : Integrable f volume) (t : ℝ) :
    Integrable (fun X : ℝ ↦ Complex.exp (↑(t * X) * Complex.I) * (f X : ℂ)) volume := by
  refine hf.norm.mono' ?_ (ae_of_all _ fun X ↦ ?_)
  · exact ((by fun_prop : Continuous fun X : ℝ ↦
      Complex.exp (↑(t * X) * Complex.I)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma tendsto_integral_sin_mul_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, Real.sin (t * X) * f X) atTop (𝓝 0) := by
  have him : Tendsto (fun t : ℝ ↦
      Complex.im (∫ X : ℝ, Complex.exp (↑(t * X) * Complex.I) * (f X : ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_im] using
      (Complex.continuous_im.tendsto 0).comp (tendsto_integral_exp_mul_atTop f)
  refine him.congr fun t ↦ ?_
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (integrable_exp_mul_ofReal hf t)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  rw [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im]

private lemma tendsto_integral_cos_mul_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, Real.cos (t * X) * f X) atTop (𝓝 0) := by
  have hre : Tendsto (fun t : ℝ ↦
      Complex.re (∫ X : ℝ, Complex.exp (↑(t * X) * Complex.I) * (f X : ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (tendsto_integral_exp_mul_atTop f)
  refine hre.congr fun t ↦ ?_
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_exp_mul_ofReal hf t)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma integrable_mul_one_sub_cos_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ X : ℝ, R < |X| → φ X = 0) (t : ℝ) :
    Integrable (fun X : ℝ ↦ φ X * ((1 - Real.cos (X * t)) / X)) volume := by
  have hcont : Continuous (fun X : ℝ ↦
      φ X * (t * Real.sin (X * t / 2) * Real.sinc (X * t / 2))) := by
    have := hφ.continuous; fun_prop
  have hint := (integrable_indicator_iff (s := Set.Icc (-R) R) measurableSet_Icc).2
    (hcont.integrableOn_Icc (a := -R) (b := R) (μ := volume))
  refine hint.congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
  have hX0 : X ≠ 0 := by simpa using hX
  by_cases hmem : X ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem hmem]
    have hcos : 1 - Real.cos (X * t) = 2 * Real.sin (X * t / 2) ^ 2 := by
      conv_lhs => rw [show X * t = 2 * (X * t / 2) by ring]
      rw [Real.cos_two_mul, Real.cos_sq']; linarith
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [hcos, Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hX0 ht0) two_ne_zero)]
      field_simp [hX0, ht0]
  · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem), zero_mul]

private lemma integrable_mul_sin_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ X : ℝ, R < |X| → φ X = 0) (t : ℝ) :
    Integrable (fun X : ℝ ↦ φ X * (Real.sin (X * t) / X)) volume := by
  have hcont : Continuous (fun X : ℝ ↦ φ X * (t * Real.sinc (X * t))) := by
    have := hφ.continuous; fun_prop
  have hint := (integrable_indicator_iff (s := Set.Icc (-R) R) measurableSet_Icc).2
    (hcont.integrableOn_Icc (a := -R) (b := R) (μ := volume))
  refine hint.congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
  have hX0 : X ≠ 0 := by simpa using hX
  by_cases hmem : X ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem hmem]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hX0 ht0)]; field_simp [hX0, ht0]
  · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem), zero_mul]

private lemma abs_sub_sin_le_cube_div_six (u : ℝ) : |u - Real.sin u| ≤ |u| ^ 3 / 6 := by
  rcases le_or_gt 0 u with hu | hu
  · have h1 := Real.sin_ge_sub_cube hu; have h2 := Real.sin_le hu
    rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
  · have hu' : 0 ≤ -u := by linarith
    have h1 := Real.sin_ge_sub_cube hu'; have h2 := Real.sin_le hu'
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hu, abs_of_nonpos (by linarith)]; linarith

private lemma integrableOn_Icc_secular_im {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    IntegrableOn (fun X : ℝ ↦ (X * t - Real.sin (X * t)) / (t * X ^ 2)) (Set.Icc (-R) R) := by
  have hmeas : AEStronglyMeasurable
      (fun X : ℝ ↦ (X * t - Real.sin (X * t)) / (t * X ^ 2))
      (volume.restrict (Set.Icc (-R) R)) :=
    (((measurable_id.mul measurable_const).sub
      (Real.continuous_sin.measurable.comp (measurable_id.mul measurable_const))).div
      (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable
  refine Integrable.of_bound hmeas (t ^ 2 * R / 6) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with X hX
  have hX_abs : |X| ≤ R := abs_le.mpr hX
  rw [Real.norm_eq_abs]
  by_cases hX0 : X = 0
  · subst hX0
    simp only [zero_mul, Real.sin_zero, sub_self, zero_div, abs_zero]
    positivity
  · rw [abs_div, abs_of_pos (by positivity : 0 < t * X ^ 2)]
    have hcub := abs_sub_sin_le_cube_div_six (X * t)
    have hcube_eq : |X * t| ^ 3 = |X| * X ^ 2 * t ^ 3 := by
      rw [abs_mul, abs_of_pos ht, mul_pow, pow_succ |X| 2, sq_abs]; ring
    rw [hcube_eq] at hcub
    rw [div_le_iff₀ (by positivity : 0 < t * X ^ 2)]
    have hpos_xt : 0 ≤ X ^ 2 * t ^ 3 := by positivity
    calc |X * t - Real.sin (X * t)| ≤ |X| * X ^ 2 * t ^ 3 / 6 := hcub
      _ ≤ R * X ^ 2 * t ^ 3 / 6 := by nlinarith
      _ = t ^ 2 * R / 6 * (t * X ^ 2) := by ring

private lemma integrable_mul_secular_im {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ X : ℝ, R < |X| → φ X = 0) {t : ℝ} (ht : 0 < t) :
    Integrable (fun X : ℝ ↦ φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2))) volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  have hint_icc := (integrableOn_Icc_secular_im hR ht).bdd_mul hφ.continuous.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with X hX
        rw [Real.norm_eq_abs]; exact (hC X hX).trans (le_max_left C (0 : ℝ)))
  refine ((integrable_indicator_iff measurableSet_Icc).2 hint_icc).congr (ae_of_all _ fun X ↦ ?_)
  by_cases hmem : X ∈ Set.Icc (-R) R
  · simp [hmem]
  · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem), zero_mul]

/-! ### 4. Equation (47): Riemann–Lebesgue / Sokhotski–Plemelj Limit -/

/-- Sine component of equation (47) (`arxiv-v1.tex:397`): for `φ ∈ C¹_c(ℝ)`,
`∫ φ(X) (sin(X t) / X) dX → π φ(0)` as `t → +∞`. -/
theorem tendsto_integral_sin_div_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, φ X * (Real.sin (X * t) / X)) atTop (𝓝 (Real.pi * φ 0)) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support hφ_supp
  set q : ℝ → ℝ := originSlope φ
  have hq_int : Integrable ((Set.Icc (-R) R).indicator q) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((continuous_originSlope hφ).integrableOn_Icc (a := -R) (b := R) (μ := volume))
  have hdir_scaled : Tendsto (fun t : ℝ ↦ ∫ X in (-R)..R, Real.sin (t * X) / X)
      atTop (𝓝 Real.pi) := by
    have hdir := (TauCeti.Contour.tendsto_integral_sin_mul_div_neg_self_atTop zero_lt_one).comp
      (Tendsto.atTop_mul_const hR tendsto_id)
    refine hdir.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsub := intervalIntegral.integral_comp_mul_left (a := -R) (b := R)
      (fun u : ℝ ↦ Real.sin (1 * u) / u) ht.ne'
    simp only [smul_eq_mul, one_mul, mul_neg] at hsub
    have hrew : ∫ u in (-(t * R))..(t * R), Real.sin u / u =
        t * ∫ X in (-R)..R, Real.sin (t * X) / (t * X) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    change ∫ u in (-(t * R))..(t * R), Real.sin (1 * u) / u = ∫ X in (-R)..R, Real.sin (t * X) / X
    simp only [one_mul]
    rw [hrew, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun X _ ↦ ?_
    by_cases hX0 : X = 0
    · simp [hX0]
    · field_simp [ht.ne', hX0]
  have hsum : Tendsto (fun t : ℝ ↦
      φ 0 * (∫ X in (-R)..R, Real.sin (t * X) / X) +
        ∫ X : ℝ, Real.sin (t * X) * (Set.Icc (-R) R).indicator q X)
      atTop (𝓝 (Real.pi * φ 0)) := by
    simpa [mul_comm, add_zero] using
      (hdir_scaled.const_mul (φ 0)).add (tendsto_integral_sin_mul_atTop hq_int)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hint_sinc : Integrable (fun X : ℝ ↦
      (Set.Icc (-R) R).indicator (fun X : ℝ ↦ φ 0 * (t * Real.sinc (t * X))) X) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((by fun_prop : Continuous fun X : ℝ ↦ φ 0 * (t * Real.sinc (t * X))).integrableOn_Icc
        (a := -R) (b := R) (μ := volume))
  have hint_q : Integrable (fun X : ℝ ↦
      Real.sin (t * X) * (Set.Icc (-R) R).indicator q X) volume :=
    hq_int.norm.mono' (((by fun_prop : Continuous fun X : ℝ ↦
      Real.sin (t * X)).aestronglyMeasurable).mul hq_int.aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
  have hae_main : (fun X : ℝ ↦ φ X * (Real.sin (X * t) / X)) =ᵐ[volume]
      fun X : ℝ ↦
        (Set.Icc (-R) R).indicator (fun X : ℝ ↦ φ 0 * (t * Real.sinc (t * X))) X +
          Real.sin (t * X) * (Set.Icc (-R) R).indicator q X := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    by_cases hmem : X ∈ Set.Icc (-R) R
    · have hsinc : t * Real.sinc (t * X) = Real.sin (t * X) / X := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero ht.ne' hX0)]; field_simp [ht.ne', hX0]
      simp only [Set.indicator_of_mem hmem, hsinc, originSlope_of_ne_zero φ hX0, q]
      have hcomm : Real.sin (X * t) = Real.sin (t * X) := by ring_nf
      rw [hcomm]; field_simp [hX0]; ring
    · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem)]; ring
  have hinterval_sinc :
      φ 0 * (∫ X in (-R)..R, Real.sin (t * X) / X) =
        ∫ X : ℝ, (Set.Icc (-R) R).indicator (fun X : ℝ ↦ φ 0 * (t * Real.sinc (t * X))) X := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX _
    have hX0 : X ≠ 0 := by simpa using hX
    rw [Real.sinc_of_ne_zero (mul_ne_zero ht.ne' hX0)]; field_simp [ht.ne', hX0]
  rw [integral_congr_ae hae_main, integral_add hint_sinc hint_q, hinterval_sinc]

private lemma cauchyPV_div_id_eq_integral_slope {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ X : ℝ, R < |X| → φ X = 0) :
    MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0 =
      ∫ X in Set.Icc (-R) R, originSlope φ X := by
  have hfar_zero : ∀ X ∈ {y : ℝ | R < |0 - y|}, φ X / (0 - X) = 0 := fun X hX ↦ by
    rw [hsupp X (by simpa using hX), zero_div]
  have hfar_int : IntegrableOn (fun y : ℝ ↦ φ y / (0 - y)) {y : ℝ | R < |0 - y|} :=
    (integrableOn_zero (μ := volume)).congr_fun (fun X hX ↦ (hfar_zero X hX).symm)
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  have hpv_neg := MeasureTheory.hasCauchyPV_div_sub_of_lipschitz hR
    hφ.continuous.aestronglyMeasurable (local_lipschitz_at_zero hφ R) hfar_int
  have hpv : MeasureTheory.HasCauchyPV (fun X : ℝ ↦ φ X / X) 0
      (∫ X in Set.Icc (-R) R, originSlope φ X) := by
    have hfar_val : ∫ y in {y : ℝ | R < |0 - y|}, φ y / (0 - y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hfar_zero
    have hball_set : {y : ℝ | |0 - y| ≤ R} = Set.Icc (-R) R := by ext y; simp [abs_le]
    have hval : -((∫ y in {y : ℝ | |0 - y| ≤ R}, (φ y - φ 0) / (0 - y)) +
        ∫ y in {y : ℝ | R < |0 - y|}, φ y / (0 - y)) =
        ∫ X in Set.Icc (-R) R, originSlope φ X := by
      rw [hfar_val, add_zero, hball_set, ← integral_neg]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX _
      rw [originSlope_of_ne_zero φ (by simpa using hX), zero_sub, div_neg, neg_neg]
    simpa only [hval] using hpv_neg.neg.congr_of_eventuallyEq fun y _ ↦ by
      rw [zero_sub, div_neg, neg_neg]
  exact hpv.cauchyPV_eq

/-- Cosine principal-value component of equation (47) (`arxiv-v1.tex:397`): for `φ ∈ C¹_c(ℝ)`,
`∫ φ(X) ((1 - cos(X t)) / X) dX → p.v. ∫ (φ(X) / X) dX` as `t → +∞`. -/
theorem tendsto_integral_one_sub_cos_div_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, φ X * ((1 - Real.cos (X * t)) / X))
      atTop (𝓝 (MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0)) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support hφ_supp
  set q : ℝ → ℝ := originSlope φ
  have hq_int : Integrable ((Set.Icc (-R) R).indicator q) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((continuous_originSlope hφ).integrableOn_Icc (a := -R) (b := R) (μ := volume))
  rw [cauchyPV_div_id_eq_integral_slope hφ hR hsupp, ← integral_indicator measurableSet_Icc]
  have hsub : Tendsto (fun t : ℝ ↦
      (∫ X : ℝ, (Set.Icc (-R) R).indicator q X) -
        ∫ X : ℝ, Real.cos (t * X) * (Set.Icc (-R) R).indicator q X)
      atTop (𝓝 (∫ X : ℝ, (Set.Icc (-R) R).indicator q X)) := by
    simpa using tendsto_const_nhds.sub (tendsto_integral_cos_mul_atTop hq_int)
  refine hsub.congr fun t ↦ ?_
  have hint_cos : Integrable (fun X : ℝ ↦
      Real.cos (t * X) * (Set.Icc (-R) R).indicator q X) volume :=
    hq_int.norm.mono' (((by fun_prop : Continuous fun X : ℝ ↦
      Real.cos (t * X)).aestronglyMeasurable).mul hq_int.aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hodd_cont : Continuous (fun X : ℝ ↦
      φ 0 * (t * Real.sin (t * X / 2) * Real.sinc (t * X / 2))) := by fun_prop
  have hint_odd : Integrable
      ((Set.Icc (-R) R).indicator (fun X : ℝ ↦ φ 0 * ((1 - Real.cos (t * X)) / X))) volume := by
    refine ((integrable_indicator_iff measurableSet_Icc).2
      (hodd_cont.integrableOn_Icc (a := -R) (b := R) (μ := volume))).congr ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    by_cases hmem : X ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hmem]
      have hcos : 1 - Real.cos (t * X) = 2 * Real.sin (t * X / 2) ^ 2 := by
        conv_lhs => rw [show t * X = 2 * (t * X / 2) by ring]
        rw [Real.cos_two_mul, Real.cos_sq']; linarith
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [hcos, Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero ht0 hX0) two_ne_zero)]
        field_simp [ht0, hX0]
    · simp only [Set.indicator_of_notMem hmem]
  have hae_main : (fun X : ℝ ↦ φ X * ((1 - Real.cos (X * t)) / X)) =ᵐ[volume]
      fun X : ℝ ↦
        ((Set.Icc (-R) R).indicator q X -
          Real.cos (t * X) * (Set.Icc (-R) R).indicator q X) +
          (Set.Icc (-R) R).indicator (fun X : ℝ ↦ φ 0 * ((1 - Real.cos (t * X)) / X)) X := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    by_cases hmem : X ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hmem, originSlope_of_ne_zero φ hX0, q]
      have hcomm : Real.cos (X * t) = Real.cos (t * X) := by ring_nf
      rw [hcomm]; field_simp [hX0]; ring
    · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem)]; ring
  have hodd_zero :
      ∫ X : ℝ, (Set.Icc (-R) R).indicator
        (fun X : ℝ ↦ φ 0 * ((1 - Real.cos (t * X)) / X)) X = 0 :=
    integral_indicator_Icc_odd_eq_zero R fun X ↦ by
      rw [mul_neg, Real.cos_neg, div_neg]; ring
  have hsub_int : Integrable (fun X : ℝ ↦
      (Set.Icc (-R) R).indicator q X - Real.cos (t * X) * (Set.Icc (-R) R).indicator q X)
      volume :=
    hq_int.sub hint_cos
  calc (∫ X : ℝ, (Set.Icc (-R) R).indicator q X) -
        ∫ X : ℝ, Real.cos (t * X) * (Set.Icc (-R) R).indicator q X
      = (∫ X : ℝ, ((Set.Icc (-R) R).indicator q X -
          Real.cos (t * X) * (Set.Icc (-R) R).indicator q X)) +
          ∫ X : ℝ, (Set.Icc (-R) R).indicator
            (fun X : ℝ ↦ φ 0 * ((1 - Real.cos (t * X)) / X)) X := by
          rw [integral_sub hq_int hint_cos, hodd_zero, add_zero]
    _ = ∫ X : ℝ, φ X * ((1 - Real.cos (X * t)) / X) := by
          rw [← integral_add hsub_int hint_odd, integral_congr_ae hae_main]

/-- Distributional Riemann–Lebesgue / Sokhotski–Plemelj limit (`arxiv-v1.tex:397`, equation (47)):
for every compactly supported `C¹` test function `φ : ℝ → ℝ`,
`∫ φ(X) Δ(X, t) dX → π φ(0) + i p.v. ∫ (φ(X) / X) dX` as `t → +∞`. -/
theorem tendsto_integral_phaseDelta {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, (φ X : ℂ) * phaseDelta X t)
      atTop
      (𝓝 (((Real.pi * φ 0 : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0 : ℝ) : ℂ))) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support hφ_supp
  have hre : Tendsto (fun t : ℝ ↦ ((∫ X : ℝ, φ X * (Real.sin (X * t) / X) : ℝ) : ℂ))
      atTop (𝓝 ((Real.pi * φ 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_integral_sin_div_mul hφ hφ_supp)
  have him : Tendsto (fun t : ℝ ↦
      Complex.I * ((∫ X : ℝ, φ X * ((1 - Real.cos (X * t)) / X) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I * ((MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0 : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_integral_one_sub_cos_div_mul hφ hφ_supp)).const_mul Complex.I
  refine (hre.add him).congr fun t ↦ ?_
  have hint1 : Integrable (fun X : ℝ ↦ ((φ X * (Real.sin (X * t) / X) : ℝ) : ℂ)) volume :=
    (integrable_mul_sin_div hφ hR hsupp t).ofReal
  have hint2 : Integrable
      (fun X : ℝ ↦ Complex.I * ((φ X * ((1 - Real.cos (X * t)) / X) : ℝ) : ℂ)) volume :=
    ((integrable_mul_one_sub_cos_div hφ hR hsupp t).ofReal).const_mul Complex.I
  have hae : (fun X : ℝ ↦ (φ X : ℂ) * phaseDelta X t) =ᵐ[volume]
      fun X : ℝ ↦ ((φ X * (Real.sin (X * t) / X) : ℝ) : ℂ) +
        Complex.I * ((φ X * ((1 - Real.cos (X * t)) / X) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    rw [phaseDelta_eq_re_add_im (by simpa using hX) t]; push_cast; ring
  calc ((∫ X : ℝ, φ X * (Real.sin (X * t) / X) : ℝ) : ℂ) +
        Complex.I * ((∫ X : ℝ, φ X * ((1 - Real.cos (X * t)) / X) : ℝ) : ℂ)
      = (∫ X : ℝ, ((φ X * (Real.sin (X * t) / X) : ℝ) : ℂ)) +
          ∫ X : ℝ, Complex.I * ((φ X * ((1 - Real.cos (X * t)) / X) : ℝ) : ℂ) := by
          rw [← integral_ofReal_complex, integral_const_mul, ← integral_ofReal_complex]
    _ = ∫ X : ℝ, (φ X : ℂ) * phaseDelta X t := by
          rw [← integral_add hint1 hint2, integral_congr_ae hae]

/-! ### 5. Equation (60): Secular Difference-Quotient Kernel Limit -/

private lemma tendsto_integral_indicator_mul_sinc {q : ℝ → ℝ} (hq_cont : Continuous q) (R : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, (Set.Icc (-R) R).indicator q X * Real.sinc (t * X))
      atTop (𝓝 0) := by
  have hbound_int : Integrable (fun X : ℝ ↦ |(Set.Icc (-R) R).indicator q X|) volume :=
    ((integrable_indicator_iff measurableSet_Icc).2
      (hq_cont.integrableOn_Icc (a := -R) (b := R) (μ := volume))).abs
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X : ℝ ↦ |(Set.Icc (-R) R).indicator q X|) ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    exact (((integrable_indicator_iff measurableSet_Icc).2
      (hq_cont.integrableOn_Icc (a := -R) (b := R) (μ := volume))).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun X : ℝ ↦ Real.sinc (t * X)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    refine ae_of_all _ fun X ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    have hlim : Tendsto (fun t : ℝ ↦ |(Set.Icc (-R) R).indicator q X| / (t * |X|))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Tendsto.atTop_mul_const (abs_pos.mpr hX0) tendsto_id)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.sinc_of_ne_zero (mul_ne_zero ht.ne' hX0),
      abs_div, abs_mul, abs_of_pos ht]
    calc |(Set.Icc (-R) R).indicator q X| * (|Real.sin (t * X)| / (t * |X|))
        ≤ |(Set.Icc (-R) R).indicator q X| * (1 / (t * |X|)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (abs_nonneg _)
      _ = |(Set.Icc (-R) R).indicator q X| / (t * |X|) := by ring

private lemma tendsto_integral_secular_im {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ∫ X : ℝ, φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)))
      atTop (𝓝 (MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0)) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support hφ_supp
  set q : ℝ → ℝ := originSlope φ
  have hq_cont : Continuous q := continuous_originSlope hφ
  have hq_int : Integrable ((Set.Icc (-R) R).indicator q) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (hq_cont.integrableOn_Icc (a := -R) (b := R) (μ := volume))
  rw [cauchyPV_div_id_eq_integral_slope hφ hR hsupp, ← integral_indicator measurableSet_Icc]
  have hsub : Tendsto (fun t : ℝ ↦
      (∫ X : ℝ, (Set.Icc (-R) R).indicator q X) -
        ∫ X : ℝ, (Set.Icc (-R) R).indicator q X * Real.sinc (t * X))
      atTop (𝓝 (∫ X : ℝ, (Set.Icc (-R) R).indicator q X)) := by
    simpa using tendsto_const_nhds.sub (tendsto_integral_indicator_mul_sinc hq_cont R)
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hint_sinc : Integrable (fun X : ℝ ↦
      (Set.Icc (-R) R).indicator q X * Real.sinc (t * X)) volume :=
    hq_int.norm.mono' (hq_int.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun X : ℝ ↦ Real.sinc (t * X)).aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _))
  have hodd_int : Integrable ((Set.Icc (-R) R).indicator
      (fun X : ℝ ↦ φ 0 * ((X * t - Real.sin (X * t)) / (t * X ^ 2)))) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((integrableOn_Icc_secular_im hR ht).const_mul (φ 0))
  have hae_main : (fun X : ℝ ↦ φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2))) =ᵐ[volume]
      fun X : ℝ ↦
        ((Set.Icc (-R) R).indicator q X -
          (Set.Icc (-R) R).indicator q X * Real.sinc (t * X)) +
          (Set.Icc (-R) R).indicator
            (fun X : ℝ ↦ φ 0 * ((X * t - Real.sin (X * t)) / (t * X ^ 2))) X := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have hX0 : X ≠ 0 := by simpa using hX
    by_cases hmem : X ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hmem, originSlope_of_ne_zero φ hX0, q,
        Real.sinc_of_ne_zero (mul_ne_zero ht.ne' hX0)]
      have hsin : Real.sin (t * X) = Real.sin (X * t) := by ring_nf
      rw [hsin]; field_simp [ht.ne', hX0]; ring
    · simp only [Set.indicator_of_notMem hmem, hsupp X (gt_abs_of_notMem_Icc hR hmem)]; ring
  have hodd_zero :
      ∫ X : ℝ, (Set.Icc (-R) R).indicator
        (fun X : ℝ ↦ φ 0 * ((X * t - Real.sin (X * t)) / (t * X ^ 2))) X = 0 :=
    integral_indicator_Icc_odd_eq_zero R fun X ↦ by
      rw [neg_mul, Real.sin_neg, neg_sq, sub_neg_eq_add]; ring
  have hsub_int : Integrable (fun X : ℝ ↦
      (Set.Icc (-R) R).indicator q X - (Set.Icc (-R) R).indicator q X * Real.sinc (t * X))
      volume :=
    hq_int.sub hint_sinc
  calc (∫ X : ℝ, (Set.Icc (-R) R).indicator q X) -
        ∫ X : ℝ, (Set.Icc (-R) R).indicator q X * Real.sinc (t * X)
      = (∫ X : ℝ, ((Set.Icc (-R) R).indicator q X -
          (Set.Icc (-R) R).indicator q X * Real.sinc (t * X))) +
          ∫ X : ℝ, (Set.Icc (-R) R).indicator
            (fun X : ℝ ↦ φ 0 * ((X * t - Real.sin (X * t)) / (t * X ^ 2))) X := by
          rw [integral_sub hq_int hint_sinc, hodd_zero, add_zero]
    _ = ∫ X : ℝ, φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) := by
          rw [← integral_add hsub_int hodd_int, integral_congr_ae hae_main]

/-- Distributional secular kernel limit (`arxiv-v1.tex:505`, equation (60)):
for every compactly supported `C¹` test function `φ : ℝ → ℝ`,
`(1 / t) ∫ φ(X) ((Δ(X, t) - Δ(0, t)) / (i X)) dX → π φ(0) + i p.v. ∫ (φ(X) / X) dX`
as `t → +∞`. -/
theorem tendsto_integral_secularKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * ∫ X : ℝ, (φ X : ℂ) * secularKernel X t)
      atTop
      (𝓝 (((Real.pi * φ 0 : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0 : ℝ) : ℂ))) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support hφ_supp
  obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ.continuous
  have hφ_bdd : ∃ C : ℝ, ∀ x : ℝ, |φ x| ≤ C :=
    ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  have hre : Tendsto (fun t : ℝ ↦
      ((Real.pi * ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ))
      atTop (𝓝 ((Real.pi * φ 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_integral_mul_fejerSincKernel hφ.continuous hφ_bdd).const_mul Real.pi)
  have him : Tendsto (fun t : ℝ ↦
      Complex.I * ((∫ X : ℝ, φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I * ((MeasureTheory.cauchyPV (fun X : ℝ ↦ φ X / X) 0 : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_integral_secular_im hφ hφ_supp)).const_mul Complex.I
  refine (hre.add him).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hint_fejer : Integrable
      (fun X : ℝ ↦ ((Real.pi * (φ X * ProbabilityTheory.fejerSincKernel t X) : ℝ) : ℂ))
      volume :=
    (((ProbabilityTheory.integrable_fejerSincKernel t).bdd_mul hφ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (hC x).trans (le_max_left C (0 : ℝ)))).const_mul Real.pi).ofReal
  have hint_im : Integrable
      (fun X : ℝ ↦ Complex.I * ((φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ))
      volume :=
    ((integrable_mul_secular_im hφ hR hsupp ht).ofReal).const_mul Complex.I
  have hae : (fun X : ℝ ↦ ((1 / t : ℝ) : ℂ) * ((φ X : ℂ) * secularKernel X t)) =ᵐ[volume]
      fun X : ℝ ↦ ((Real.pi * (φ X * ProbabilityTheory.fejerSincKernel t X) : ℝ) : ℂ) +
        Complex.I * ((φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with X hX
    have h1 := inv_mul_secularKernel_eq ht (by simpa using hX)
    calc ((1 / t : ℝ) : ℂ) * ((φ X : ℂ) * secularKernel X t)
        = (φ X : ℂ) * ((1 / (t : ℂ)) * secularKernel X t) := by push_cast; ring
      _ = (φ X : ℂ) * (((Real.pi * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ) +
            Complex.I * (((X * t - Real.sin (X * t)) / (t * X ^ 2) : ℝ) : ℂ)) := by rw [h1]
      _ = ((Real.pi * (φ X * ProbabilityTheory.fejerSincKernel t X) : ℝ) : ℂ) +
            Complex.I * ((φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ) := by
          push_cast; ring
  calc ((Real.pi * ∫ X : ℝ, φ X * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ) +
        Complex.I * ((∫ X : ℝ, φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ)
      = (∫ X : ℝ, ((Real.pi * (φ X * ProbabilityTheory.fejerSincKernel t X) : ℝ) : ℂ)) +
          ∫ X : ℝ, Complex.I * ((φ X * ((X * t - Real.sin (X * t)) / (t * X ^ 2)) : ℝ) : ℂ) := by
          rw [← integral_const_mul, ← integral_ofReal_complex,
            integral_const_mul, ← integral_ofReal_complex]
    _ = ∫ X : ℝ, ((1 / t : ℝ) : ℂ) * ((φ X : ℂ) * secularKernel X t) := by
          rw [← integral_add hint_fejer hint_im, integral_congr_ae hae]
    _ = ((1 / t : ℝ) : ℂ) * ∫ X : ℝ, (φ X : ℂ) * secularKernel X t := integral_const_mul _ _

end Papers.arxiv_2310_14640
