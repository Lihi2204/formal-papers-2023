module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2306_11119.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Regular Cut-off Functions, Heisenberg Shifts, and Shale–Weil Cocycle

This module develops the analytic theory of the regular cut-off spaces `S_η(ℝ^k)` and the
projective Shale–Weil rotation operators `phiTransform` (`R(k_φ)`) for Cellarosi and Osman's paper
*Bounds for Smooth Theta Sums with Rational Parameters* (`arXiv:2306.11119`):

- Integrability of `(1 + ‖v‖²)^{-η/2}` on `ℝ^k` for `η > k`, together with integrability and
  continuity of `f` and `phiTransform φ f` for `f ∈ S_η(ℝ^k)`.
- Monotonicity of `IsRegularCutoff η f` and `kappaNorm η f` with respect to `η`.
- Exact intertwining of `phiTransform φ` with the Schrödinger representation `schrodingerOp h` up to
  a unit-modulus phase, and the quantitative norm shift bound
  `κ_η(W(h) f) ≤ 3^η (1 + ‖ξ₁‖² + ‖ξ₂‖²)^{η/2} κ_η(f)`.
- Projective composition cocycle `phiTransform θ (phiTransform φ f) = c · phiTransform (θ + φ) f`
  (`‖c‖ = 1`) for regular cut-offs `f ∈ S_η(ℝ^k)` (`η > k`).
- Inclusion of all complex- and real-valued Schwartz functions on `ℝ^k` into `S_η(ℝ^k)` for every
  `η : ℝ`.

## Main declarations

- `integrable_inv_one_add_norm_sq_rpow`, `IsRegularCutoff.integrable`,
  `IsRegularCutoff.continuous_phiTransform`, `IsRegularCutoff.integrable_phiTransform`.
- `IsRegularCutoff.mono`, `kappaNorm_mono`.
- `norm_phiTransform_schrodingerOp`, `isRegularCutoff_schrodingerOp`,
  `kappaNorm_schrodingerOp_le`, `kappaNorm_schrodingerOp_le_of_lt`.
- `phiTransform_comp`.
- `schwartzMap_isRegularCutoff`, `schwartzMap_real_isRegularCutoff`.

## Source correspondence

- `background_material-01.tex`:
  `\eqref{rotation-action-on-L2}`–`\eqref{def-S_eta}`, Lemma `\ref{kappa_shift}`
  (lines 222–331), and Marklof's regularity theorem for Schwartz cut-offs (lines 245–246).
-/

@[expose] public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory Filter Topology LineDeriv
open scoped RealInnerProductSpace FourierTransform

/-! ### Phase Kernel and Continuity Helpers -/

private noncomputable def rotKernel {k : ℕ} (φ : ℝ)
    (w v : EuclideanSpace ℝ (Fin k)) : ℂ :=
  eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos φ - inner ℝ w v) / Real.sin φ)

private lemma norm_rotKernel {k : ℕ} (φ : ℝ) (w v : EuclideanSpace ℝ (Fin k)) :
    ‖rotKernel φ w v‖ = 1 :=
  norm_eChar _

private lemma continuous_eChar : Continuous eChar := by
  rw [funext eChar_def]; fun_prop

private lemma continuous_rotKernel_right {k : ℕ} (φ : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    Continuous (fun v ↦ rotKernel φ w v) :=
  continuous_eChar.comp (by fun_prop)

private lemma continuous_rotKernel_left {k : ℕ} (φ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    Continuous (fun w ↦ rotKernel φ w v) :=
  continuous_eChar.comp (by fun_prop)

private lemma continuous_rotKernel_prod {k : ℕ} (φ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      rotKernel φ p.1 p.2) :=
  continuous_eChar.comp (by fun_prop)

/-! ### Section 1: Integrability and Continuity of Regular Cut-offs -/

/-- The Japanese-bracket power `(1 + ‖v‖²)^{-η/2}` is integrable on `ℝ^k` whenever `k < η`. -/
theorem integrable_inv_one_add_norm_sq_rpow {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η) :
    Integrable (fun v : EuclideanSpace ℝ (Fin k) ↦ (1 + ‖v‖ ^ 2) ^ (-(η / 2))) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) < η := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hη
  simpa only [neg_div] using
    integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin k)) (μ := volume) hfin

private lemma norm_phiTransform_le_mul_rpow_neg {k : ℕ} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℂ} (hf : IsRegularCutoff η f)
    (w : EuclideanSpace ℝ (Fin k)) (φ : ℝ) :
    ‖phiTransform φ f w‖ ≤ kappaNorm η f * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) := by
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact norm_phiTransform_le_kappaNorm hf w φ

/-- Every regular cut-off `f ∈ S_η(ℝ^k)` with `k < η` is integrable on `ℝ^k`. -/
theorem IsRegularCutoff.integrable {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hη : (k : ℝ) < η) : Integrable f :=
  ((integrable_inv_one_add_norm_sq_rpow hη).const_mul (kappaNorm η f)).mono'
    ((isRegularCutoff_iff η f).mp hf).1.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by
      simpa only [phiTransform_zero] using norm_phiTransform_le_mul_rpow_neg hf v 0)

private lemma continuous_phiTransform_of_integrable {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (φ : ℝ) :
    Continuous (phiTransform φ f) := by
  have heq : phiTransform φ f =
      if Real.sin φ = 0 then
        if 0 < Real.cos φ then f else fun w ↦ f (-w)
      else
        fun w ↦ ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ v : EuclideanSpace ℝ (Fin k), rotKernel φ w v * f v := by
    ext w; rw [phiTransform_def]; split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact hf_cont
  · exact hf_cont.comp continuous_neg
  · refine continuous_const.mul <| MeasureTheory.continuous_of_dominated
      (bound := fun v : EuclideanSpace ℝ (Fin k) ↦ ‖f v‖)
      (fun w ↦ ((continuous_rotKernel_right φ w).mul hf_cont).aestronglyMeasurable)
      (fun _ ↦ Eventually.of_forall fun v ↦ by simp [norm_rotKernel]) hf_int.norm
      (Eventually.of_forall fun v ↦ (continuous_rotKernel_left φ v).mul continuous_const)

/-- For every `f ∈ S_η(ℝ^k)` with `k < η` and every `φ : ℝ`, `phiTransform φ f` is continuous. -/
theorem IsRegularCutoff.continuous_phiTransform {k : ℕ} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℂ} (hf : IsRegularCutoff η f) (hη : (k : ℝ) < η) (φ : ℝ) :
    Continuous (phiTransform φ f) :=
  continuous_phiTransform_of_integrable ((isRegularCutoff_iff η f).mp hf).1 (hf.integrable hη) φ

/-- For every `f ∈ S_η(ℝ^k)` with `k < η` and every `φ : ℝ`, `phiTransform φ f` is integrable. -/
theorem IsRegularCutoff.integrable_phiTransform {k : ℕ} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℂ} (hf : IsRegularCutoff η f) (hη : (k : ℝ) < η) (φ : ℝ) :
    Integrable (phiTransform φ f) :=
  ((integrable_inv_one_add_norm_sq_rpow hη).const_mul (kappaNorm η f)).mono'
    (hf.continuous_phiTransform hη φ).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ norm_phiTransform_le_mul_rpow_neg hf w φ)

/-! ### Section 2: Monotonicity in `η` -/

private lemma kappaWeight_mono {k : ℕ} {η' η : ℝ} (h : η' ≤ η)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    kappaWeight η' f p ≤ kappaWeight η f p := by
  rw [kappaWeight_def, kappaWeight_def]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
    (norm_nonneg _)

/-- The regularity spaces `S_η(ℝ^k)` are nested: if `f ∈ S_η(ℝ^k)` and `η' ≤ η`, then
`f ∈ S_{η'}(ℝ^k)`. -/
theorem IsRegularCutoff.mono {k : ℕ} {η' η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (h : η' ≤ η) : IsRegularCutoff η' f := by
  have hf_pair := (isRegularCutoff_iff η f).mp hf
  rw [isRegularCutoff_iff]
  refine ⟨hf_pair.1, ⟨kappaNorm η f, ?_⟩⟩
  rintro _ ⟨⟨w, φ⟩, rfl⟩
  exact (kappaWeight_mono h f (w, φ)).trans (kappaWeight_le_kappaNorm hf w φ)

/-- The regularity seminorm `κ_η(f)` is monotone nondecreasing in `η`. -/
theorem kappaNorm_mono {k : ℕ} {η' η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (h : η' ≤ η) : kappaNorm η' f ≤ kappaNorm η f :=
  kappaNorm_le_of_forall fun w φ ↦
    (kappaWeight_mono h f (w, φ)).trans (kappaWeight_le_kappaNorm hf w φ)

/-! ### Section 3: Intertwining with `schrodingerOp` and Shift Bound -/

private lemma cos_eq_of_sin_eq_zero {φ : ℝ} (hs : Real.sin φ = 0) :
    (0 < Real.cos φ → Real.cos φ = 1) ∧ (¬ 0 < Real.cos φ → Real.cos φ = -1) := by
  have hsq : Real.cos φ ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq φ; rw [hs] at h; linarith
  rcases sq_eq_one_iff.mp hsq with hc | hc
  · exact ⟨fun _ ↦ hc, fun hnp ↦ absurd (hc ▸ zero_lt_one) hnp⟩
  · exact ⟨fun hp ↦ absurd hp (by linarith), fun _ ↦ hc⟩

/-- Pointwise modulus intertwining between the Shale–Weil rotation operator `phiTransform φ` and the
Schrödinger representation `schrodingerOp h`. -/
theorem norm_phiTransform_schrodingerOp {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : Integrable f) (h : HeisenbergRk k) (φ : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ‖phiTransform φ (schrodingerOp h f) w‖ =
      ‖phiTransform φ f (w - (Real.sin φ • h.xi₁ + Real.cos φ • h.xi₂))‖ := by
  set w' : EuclideanSpace ℝ (Fin k) := w - (Real.sin φ • h.xi₁ + Real.cos φ • h.xi₂)
  rw [phiTransform_def, phiTransform_def]
  split_ifs with hs hc
  · have hc1 : Real.cos φ = 1 := (cos_eq_of_sin_eq_zero hs).1 hc
    rw [norm_schrodingerOp, show w' = w - h.xi₂ by simp [w', hs, hc1]]
  · have hcm1 : Real.cos φ = -1 := (cos_eq_of_sin_eq_zero hs).2 hc
    have hw' : -w' = -w - h.xi₂ := by
      simp only [w', hs, hcm1, zero_smul, neg_one_smul, zero_add]; abel
    rw [norm_schrodingerOp, hw']
  · let θ₀ : ℝ := h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ h.xi₂ +
      (((1 / 2) * (‖w‖ ^ 2 + ‖h.xi₂‖ ^ 2) * Real.cos φ - inner ℝ w h.xi₂) -
        (1 / 2) * ‖w'‖ ^ 2 * Real.cos φ) / Real.sin φ
    have hshift :
        (∫ v : EuclideanSpace ℝ (Fin k),
          eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos φ - inner ℝ w v) / Real.sin φ) *
            schrodingerOp h f v) =
        eChar θ₀ *
          ∫ u : EuclideanSpace ℝ (Fin k),
            eChar (((1 / 2) * (‖w'‖ ^ 2 + ‖u‖ ^ 2) * Real.cos φ - inner ℝ w' u) / Real.sin φ) *
              f u := by
      have hmap : Measure.map (fun u : EuclideanSpace ℝ (Fin k) ↦ u + h.xi₂) volume = volume :=
        map_add_right_eq_self volume h.xi₂
      have haesm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin k) ↦
          rotKernel φ w v * schrodingerOp h f v)
          (Measure.map (fun u ↦ u + h.xi₂) volume) := by
        rw [hmap]
        have hp : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦
            rotKernel φ w v *
              eChar (h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ v) :=
          (continuous_rotKernel_right φ w).mul (continuous_eChar.comp (by fun_prop))
        have hf_sub : AEStronglyMeasurable (fun v ↦ f (v - h.xi₂)) volume :=
          hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            (MeasureTheory.measurePreserving_sub_right volume h.xi₂).quasiMeasurePreserving
        exact (hp.aestronglyMeasurable.mul hf_sub).congr
          (Eventually.of_forall fun v ↦ by simp [schrodingerOp_def, mul_assoc])
      change (∫ v, rotKernel φ w v * schrodingerOp h f v) = _
      rw [← hmap, MeasureTheory.integral_map (by fun_prop) haesm, hmap,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [rotKernel]
      simp only [schrodingerOp_def, add_sub_cancel_right]
      rw [show eChar (((1 / 2) * (‖w‖ ^ 2 + ‖u + h.xi₂‖ ^ 2) * Real.cos φ -
              inner ℝ w (u + h.xi₂)) / Real.sin φ) *
            (eChar (h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ (u + h.xi₂)) * f u) =
          (eChar (((1 / 2) * (‖w‖ ^ 2 + ‖u + h.xi₂‖ ^ 2) * Real.cos φ -
              inner ℝ w (u + h.xi₂)) / Real.sin φ) *
            eChar (h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ (u + h.xi₂))) *
            f u by ring,
        show eChar θ₀ *
            (eChar (((1 / 2) * (‖w'‖ ^ 2 + ‖u‖ ^ 2) * Real.cos φ - inner ℝ w' u) / Real.sin φ) *
              f u) =
          (eChar θ₀ *
            eChar (((1 / 2) * (‖w'‖ ^ 2 + ‖u‖ ^ 2) * Real.cos φ - inner ℝ w' u) / Real.sin φ)) *
            f u by ring,
        ← eChar_add, ← eChar_add]
      congr 2
      simp only [θ₀, w', norm_add_sq_real, inner_add_right, inner_sub_left, inner_add_left,
        inner_smul_left, conj_trivial]
      rw [real_inner_comm u h.xi₂]
      field_simp [hs]
      ring
    rw [hshift, norm_mul, norm_mul, norm_mul, norm_eChar, one_mul]

private lemma weight_shift_rpow_le {k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (a b u : EuclideanSpace ℝ (Fin k)) (φ : ℝ) :
    (1 + ‖u + (Real.sin φ • a + Real.cos φ • b)‖ ^ 2) ^ (η / 2) ≤
      (3 : ℝ) ^ η * (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (η / 2) * (1 + ‖u‖ ^ 2) ^ (η / 2) := by
  set v : EuclideanSpace ℝ (Fin k) := Real.sin φ • a + Real.cos φ • b
  have hv_norm : ‖v‖ ≤ |Real.sin φ| * ‖a‖ + |Real.cos φ| * ‖b‖ := by
    calc ‖Real.sin φ • a + Real.cos φ • b‖
        ≤ ‖Real.sin φ • a‖ + ‖Real.cos φ • b‖ := norm_add_le _ _
      _ = |Real.sin φ| * ‖a‖ + |Real.cos φ| * ‖b‖ := by simp [norm_smul]
  have hv_sq : ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    nlinarith [sq_nonneg (|Real.sin φ| * ‖b‖ - |Real.cos φ| * ‖a‖), sq_abs (Real.sin φ),
      sq_abs (Real.cos φ), Real.sin_sq_add_cos_sq φ]
  have hbase : 1 + ‖u + v‖ ^ 2 ≤ 9 * (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖u‖ ^ 2) := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖u‖]
  have h9 : (9 : ℝ) ^ (η / 2) = (3 : ℝ) ^ η := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc (1 + ‖u + v‖ ^ 2) ^ (η / 2)
      ≤ (9 * (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖u‖ ^ 2)) ^ (η / 2) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (3 : ℝ) ^ η * (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (η / 2) * (1 + ‖u‖ ^ 2) ^ (η / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), h9]

private lemma kappaWeight_schrodingerOp_le {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hf_int : Integrable f) (hη : 0 ≤ η) (h : HeisenbergRk k)
    (w : EuclideanSpace ℝ (Fin k)) (φ : ℝ) :
    (1 + ‖w‖ ^ 2) ^ (η / 2) * ‖phiTransform φ (schrodingerOp h f) w‖ ≤
      (3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) * kappaNorm η f := by
  set v : EuclideanSpace ℝ (Fin k) := Real.sin φ • h.xi₁ + Real.cos φ • h.xi₂
  set u : EuclideanSpace ℝ (Fin k) := w - v
  rw [norm_phiTransform_schrodingerOp hf_int h φ w]
  change (1 + ‖w‖ ^ 2) ^ (η / 2) * ‖phiTransform φ f u‖ ≤ _
  rw [show w = u + v from (sub_add_cancel w v).symm]
  calc (1 + ‖u + v‖ ^ 2) ^ (η / 2) * ‖phiTransform φ f u‖
      ≤ ((3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) *
          (1 + ‖u‖ ^ 2) ^ (η / 2)) * ‖phiTransform φ f u‖ :=
        mul_le_mul_of_nonneg_right (weight_shift_rpow_le hη h.xi₁ h.xi₂ u φ) (norm_nonneg _)
    _ = (3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) *
          ((1 + ‖u‖ ^ 2) ^ (η / 2) * ‖phiTransform φ f u‖) := by ring
    _ ≤ (3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) * kappaNorm η f := by
        gcongr; exact kappaWeight_le_kappaNorm hf u φ

/-- The regular cut-off space `S_η(ℝ^k)` (`0 ≤ η`) is invariant under `schrodingerOp h` for
integrable `f`. -/
theorem isRegularCutoff_schrodingerOp {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hf_int : Integrable f) (hη : 0 ≤ η) (h : HeisenbergRk k) :
    IsRegularCutoff η (schrodingerOp h f) := by
  have hf_cont : Continuous f := (isRegularCutoff_iff η f |>.mp hf).1
  rw [isRegularCutoff_iff]
  refine ⟨?_, ⟨(3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) * kappaNorm η f, ?_⟩⟩
  · rw [funext (schrodingerOp_def h f)]
    exact (continuous_eChar.comp (by fun_prop)).mul (hf_cont.comp (by fun_prop))
  · rintro _ ⟨⟨w, φ⟩, rfl⟩
    exact kappaWeight_schrodingerOp_le hf hf_int hη h w φ

/-- Quantitative regularity bound for Heisenberg shifts:
`κ_η(W(h) f) ≤ 3^η (1 + ‖ξ₁‖² + ‖ξ₂‖²)^{η/2} κ_η(f)`. -/
theorem kappaNorm_schrodingerOp_le {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hf_int : Integrable f) (hη : 0 ≤ η) (h : HeisenbergRk k) :
    kappaNorm η (schrodingerOp h f) ≤
      (3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) * kappaNorm η f :=
  kappaNorm_le_of_forall fun w φ ↦ kappaWeight_schrodingerOp_le hf hf_int hη h w φ

/-- Convenience specialization of `kappaNorm_schrodingerOp_le` for `k < η`, deriving `Integrable f`
and `0 ≤ η` automatically. -/
theorem kappaNorm_schrodingerOp_le_of_lt {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hη : (k : ℝ) < η) (h : HeisenbergRk k) :
    kappaNorm η (schrodingerOp h f) ≤
      (3 : ℝ) ^ η * (1 + ‖h.xi₁‖ ^ 2 + ‖h.xi₂‖ ^ 2) ^ (η / 2) * kappaNorm η f :=
  kappaNorm_schrodingerOp_le hf (hf.integrable hη) (le_trans (Nat.cast_nonneg k) hη.le) h

/-! ### Section 4: Shale–Weil Rotation Cocycle (`phiTransform_comp`) -/

private noncomputable def chirpMul {k : ℕ} (t : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (v : EuclideanSpace ℝ (Fin k)) : ℂ :=
  eChar ((1 / 2) * ‖v‖ ^ 2 * t) * f v

private lemma continuous_chirpMul {k : ℕ} (t : ℝ) {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : Continuous f) : Continuous (chirpMul t f) :=
  (continuous_eChar.comp (by fun_prop)).mul hf

private lemma integrable_chirpMul {k : ℕ} (t : ℝ) {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) : Integrable (chirpMul t f) :=
  hf_int.norm.mono' (continuous_chirpMul t hf_cont).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by simp [chirpMul])

private lemma phiTransform_eq_fourier {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    {φ : ℝ} (hφ : Real.sin φ ≠ 0) (w : EuclideanSpace ℝ (Fin k)) :
    phiTransform φ f w =
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        eChar ((1 / 2) * ‖w‖ ^ 2 * (Real.cos φ / Real.sin φ)) *
        𝓕 (chirpMul (Real.cos φ / Real.sin φ) f) ((Real.sin φ)⁻¹ • w) := by
  rw [phiTransform_def]
  simp only [hφ, ↓reduceIte, Real.fourier_eq', mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only [chirpMul]
  simp only [smul_eq_mul, inner_smul_right, eChar_def, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [real_inner_comm v w]
  push_cast
  field_simp [hφ]
  ring

private lemma phiTransform_comp_sin_right_zero {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    {φ : ℝ} (hφ : Real.sin φ = 0) (θ : ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w := by
  refine ⟨1, norm_one, fun w ↦ ?_⟩
  rw [one_mul]
  have hfun : phiTransform φ f = if 0 < Real.cos φ then f else fun v ↦ f (-v) := by
    ext v; rw [phiTransform_def]; simp only [hφ, ↓reduceIte]; split_ifs <;> rfl
  rw [hfun]
  split_ifs with hc
  · have hc1 : Real.cos φ = 1 := (cos_eq_of_sin_eq_zero hφ).1 hc
    rw [phiTransform_def, phiTransform_def,
      show Real.sin (θ + φ) = Real.sin θ by simp [Real.sin_add, hφ, hc1],
      show Real.cos (θ + φ) = Real.cos θ by simp [Real.cos_add, hφ, hc1]]
  · have hcm1 : Real.cos φ = -1 := (cos_eq_of_sin_eq_zero hφ).2 hc
    rw [phiTransform_def, phiTransform_def,
      show Real.sin (θ + φ) = -Real.sin θ by simp [Real.sin_add, hφ, hcm1],
      show Real.cos (θ + φ) = -Real.cos θ by simp [Real.cos_add, hφ, hcm1]]
    by_cases hs1 : Real.sin θ = 0
    · simp only [hs1, neg_zero, ↓reduceIte]
      by_cases hc1 : 0 < Real.cos θ
      · simp [hc1, show ¬ 0 < -Real.cos θ by linarith]
      · simp [(cos_eq_of_sin_eq_zero hs1).2 hc1]
    · simp only [hs1, neg_ne_zero.mpr hs1, ↓reduceIte, abs_neg]
      congr 1
      rw [← MeasureTheory.integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [neg_neg, norm_neg, inner_neg_right]
      congr 2; ring

private lemma phiTransform_comp_sin_left_zero {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    {θ φ : ℝ} (hθ : Real.sin θ = 0) (hφ : Real.sin φ ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w := by
  refine ⟨1, norm_one, fun w ↦ ?_⟩
  rw [one_mul, phiTransform_def θ]
  simp only [hθ, ↓reduceIte]
  split_ifs with hc
  · have hc1 : Real.cos θ = 1 := (cos_eq_of_sin_eq_zero hθ).1 hc
    rw [phiTransform_def φ, phiTransform_def (θ + φ),
      show Real.sin (θ + φ) = Real.sin φ by simp [Real.sin_add, hθ, hc1],
      show Real.cos (θ + φ) = Real.cos φ by simp [Real.cos_add, hθ, hc1]]
  · have hcm1 : Real.cos θ = -1 := (cos_eq_of_sin_eq_zero hθ).2 hc
    rw [phiTransform_def φ, phiTransform_def (θ + φ),
      show Real.sin (θ + φ) = -Real.sin φ by simp [Real.sin_add, hθ, hcm1],
      show Real.cos (θ + φ) = -Real.cos φ by simp [Real.cos_add, hθ, hcm1]]
    simp only [hφ, neg_ne_zero.mpr hφ, ↓reduceIte, abs_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [norm_neg, inner_neg_left]
    congr 2; ring

private lemma phiTransform_comp_sin_sum_zero {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) {θ φ : ℝ}
    (hθ : Real.sin θ ≠ 0) (hφ : Real.sin φ ≠ 0) (hsum : Real.sin (θ + φ) = 0)
    (hφ_int : Integrable (phiTransform φ f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w := by
  refine ⟨1, norm_one, fun w ↦ ?_⟩
  rw [one_mul]
  let t : ℝ := Real.cos φ / Real.sin φ
  let h : EuclideanSpace ℝ (Fin k) → ℂ := chirpMul t f
  have hh_cont : Continuous h := continuous_chirpMul t hf_cont
  have hh_int : Integrable h := integrable_chirpMul t hf_cont hf_int
  have hcot : Real.cos θ / Real.sin θ = -t := by
    have h1 : Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ = 0 := by
      simpa [Real.sin_add] using hsum
    simp only [t]; field_simp [hθ, hφ]; linarith
  have hFh_eq : ∀ y : EuclideanSpace ℝ (Fin k),
      𝓕 h y = (((|Real.sin φ| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        eChar (-(1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t)) * phiTransform φ f (Real.sin φ • y) := by
    intro y
    rw [phiTransform_eq_fourier hφ (Real.sin φ • y), inv_smul_smul₀ hφ]
    have hrpow : |Real.sin φ| ^ ((k : ℝ) / 2) * |Real.sin φ| ^ (-(k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hφ)]
      rw [show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hphase : eChar (-(1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t) *
        eChar ((1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t) = 1 := by
      rw [← eChar_add, show -(1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t +
        (1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t = 0 by ring, eChar_zero]
    calc 𝓕 h y
        = ((((|Real.sin φ| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
          (eChar (-(1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t) *
            eChar ((1 / 2) * ‖Real.sin φ • y‖ ^ 2 * t))) * 𝓕 h y := by
          rw [← Complex.ofReal_mul, hrpow, Complex.ofReal_one, one_mul, hphase, one_mul]
      _ = _ := by ring
  have hFh_int : Integrable (𝓕 h) := by
    refine ((hφ_int.comp_smul hφ).norm.const_mul (|Real.sin φ| ^ ((k : ℝ) / 2))).mono'
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hh_int).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [hFh_eq y, norm_mul, norm_mul, norm_eChar, mul_one,
      Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hinv : ∀ x, 𝓕⁻ (𝓕 h) x = h x := fun x ↦
    congrFun (hh_cont.fourierInv_fourier_eq hh_int hFh_int) x
  have hsin_rel :
      (0 < Real.cos (θ + φ) ∧ Real.sin φ = -Real.sin θ) ∨
        (¬ 0 < Real.cos (θ + φ) ∧ Real.sin φ = Real.sin θ) := by
    have hsub : Real.sin φ = Real.sin ((θ + φ) - θ) := congrArg Real.sin (by ring)
    by_cases hc3 : 0 < Real.cos (θ + φ)
    · refine Or.inl ⟨hc3, ?_⟩
      rw [hsub, Real.sin_sub, hsum, (cos_eq_of_sin_eq_zero hsum).1 hc3]; ring
    · refine Or.inr ⟨hc3, ?_⟩
      rw [hsub, Real.sin_sub, hsum, (cos_eq_of_sin_eq_zero hsum).2 hc3]; ring
  have habs_eq : |Real.sin θ| = |Real.sin φ| := by
    rcases hsin_rel with ⟨_, hs⟩ | ⟨_, hs⟩ <;> simp [hs]
  rw [phiTransform_def θ, phiTransform_def (θ + φ)]
  simp only [hθ, hsum, ↓reduceIte]
  have hint_rew :
      (∫ u : EuclideanSpace ℝ (Fin k),
        eChar (((1 / 2) * (‖w‖ ^ 2 + ‖u‖ ^ 2) * Real.cos θ - inner ℝ w u) / Real.sin θ) *
          phiTransform φ f u) =
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) *
        ∫ u : EuclideanSpace ℝ (Fin k),
          eChar (-inner ℝ w u / Real.sin θ) * 𝓕 h ((Real.sin φ)⁻¹ • u) := by
    rw [mul_assoc, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [phiTransform_eq_fourier hφ u]
    have hsplit :
        ((1 / 2) * (‖w‖ ^ 2 + ‖u‖ ^ 2) * Real.cos θ - inner ℝ w u) / Real.sin θ =
          (1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / Real.sin θ) +
            (1 / 2) * ‖u‖ ^ 2 * (Real.cos θ / Real.sin θ) + (-inner ℝ w u / Real.sin θ) := by
      field_simp [hθ]; ring
    rw [hsplit, hcot, eChar_add, eChar_add]
    have hcancel : eChar ((1 / 2) * ‖u‖ ^ 2 * (-t)) * eChar ((1 / 2) * ‖u‖ ^ 2 * t) = 1 := by
      rw [← eChar_add, show (1 / 2) * ‖u‖ ^ 2 * (-t) + (1 / 2) * ‖u‖ ^ 2 * t = 0 by ring,
        eChar_zero]
    calc eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) * eChar ((1 / 2) * ‖u‖ ^ 2 * (-t)) *
          eChar (-inner ℝ w u / Real.sin θ) *
          (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar ((1 / 2) * ‖u‖ ^ 2 * t) *
            𝓕 h ((Real.sin φ)⁻¹ • u))
        = ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) *
            (eChar ((1 / 2) * ‖u‖ ^ 2 * (-t)) * eChar ((1 / 2) * ‖u‖ ^ 2 * t)) *
            (eChar (-inner ℝ w u / Real.sin θ) * 𝓕 h ((Real.sin φ)⁻¹ • u)) := by ring
      _ = _ := by rw [hcancel]; ring
  rw [hint_rew, habs_eq]
  have hchange :
      (∫ u : EuclideanSpace ℝ (Fin k),
        eChar (-inner ℝ w u / Real.sin θ) * 𝓕 h ((Real.sin φ)⁻¹ • u)) =
      ((|Real.sin φ| ^ k : ℝ) : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin k),
          eChar (-inner ℝ w (Real.sin φ • y) / Real.sin θ) * 𝓕 h y := by
    let G : EuclideanSpace ℝ (Fin k) → ℂ := fun y ↦
      eChar (-inner ℝ w (Real.sin φ • y) / Real.sin θ) * 𝓕 h y
    have hG : (fun u ↦ eChar (-inner ℝ w u / Real.sin θ) * 𝓕 h ((Real.sin φ)⁻¹ • u)) =
        fun u ↦ G ((Real.sin φ)⁻¹ • u) := by
      ext u; simp only [G, smul_inv_smul₀ hφ]
    rw [hG, Measure.integral_comp_inv_smul volume G (Real.sin φ),
      finrank_euclideanSpace, Fintype.card_fin, abs_pow, Complex.real_smul]
  rw [hchange]
  have hjac :
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|Real.sin φ| ^ k : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_natCast |Real.sin φ| k,
      ← Real.rpow_add (abs_pos.mpr hφ), ← Real.rpow_add (abs_pos.mpr hφ)]
    rw [show -(k : ℝ) / 2 + (-(k : ℝ) / 2 + (k : ℝ)) = 0 by ring, Real.rpow_zero,
      Complex.ofReal_one]
  rcases hsin_rel with ⟨hc3, hs_eq⟩ | ⟨hc3, hs_eq⟩
  · simp only [hc3, ↓reduceIte]
    have hfourier_inv :
        (∫ y : EuclideanSpace ℝ (Fin k),
          eChar (-inner ℝ w (Real.sin φ • y) / Real.sin θ) * 𝓕 h y) = 𝓕⁻ (𝓕 h) w := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hs_eq, inner_smul_right,
        show -(-Real.sin θ * inner ℝ w y) / Real.sin θ = inner ℝ y w by
          rw [real_inner_comm w y]; field_simp [hθ],
        smul_eq_mul, eChar_def]
      congr 2; push_cast; ring
    rw [hfourier_inv, hinv w]
    simp only [h, chirpMul]
    calc ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) *
            (((|Real.sin φ| ^ k : ℝ) : ℂ) * (eChar ((1 / 2) * ‖w‖ ^ 2 * t) * f w)))
        = (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|Real.sin φ| ^ k : ℝ) : ℂ))) *
          (eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) * eChar ((1 / 2) * ‖w‖ ^ 2 * t)) * f w := by ring
      _ = f w := by
          rw [hjac, one_mul, ← eChar_add,
            show (1 / 2) * ‖w‖ ^ 2 * (-t) + (1 / 2) * ‖w‖ ^ 2 * t = 0 by ring,
            eChar_zero, one_mul]
  · simp only [hc3, ↓reduceIte]
    have hfourier_inv :
        (∫ y : EuclideanSpace ℝ (Fin k),
          eChar (-inner ℝ w (Real.sin φ • y) / Real.sin θ) * 𝓕 h y) = 𝓕⁻ (𝓕 h) (-w) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hs_eq, inner_smul_right, inner_neg_right,
        show -(Real.sin θ * inner ℝ w y) / Real.sin θ = -inner ℝ y w by
          rw [real_inner_comm w y]; field_simp [hθ],
        smul_eq_mul, eChar_def]
      congr 2; push_cast; ring
    rw [hfourier_inv, hinv (-w)]
    simp only [h, chirpMul, norm_neg]
    calc ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) *
            (((|Real.sin φ| ^ k : ℝ) : ℂ) * (eChar ((1 / 2) * ‖w‖ ^ 2 * t) * f (-w))))
        = (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|Real.sin φ| ^ k : ℝ) : ℂ))) *
          (eChar ((1 / 2) * ‖w‖ ^ 2 * (-t)) * eChar ((1 / 2) * ‖w‖ ^ 2 * t)) * f (-w) := by ring
      _ = f (-w) := by
          rw [hjac, one_mul, ← eChar_add,
            show (1 / 2) * ‖w‖ ^ 2 * (-t) + (1 / 2) * ‖w‖ ^ 2 * t = 0 by ring,
            eChar_zero, one_mul]

private lemma integrable_exp_neg_mul_norm_sq {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin k) ↦ Real.exp (-δ * ‖u‖ ^ 2)) := by
  have hpi : Integrable (fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-δ * x i ^ 2)) :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hδ
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  refine ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hpi).congr
    (Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, ← Real.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]
  rfl

private lemma norm_sq_cast_eq_sum {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    (‖u‖ : ℂ) ^ 2 = ∑ i : Fin k, (u i : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

private lemma integral_cexp_quadratic_euclidean {k : ℕ} {b : ℂ} (hb : b.re < 0)
    (z : EuclideanSpace ℝ (Fin k)) :
    (∫ u : EuclideanSpace ℝ (Fin k),
      Complex.exp (b * (‖u‖ ^ 2 : ℂ) - 2 * Real.pi * Complex.I * (inner ℝ z u : ℂ))) =
      ((Real.pi / -b) ^ (1 / 2 : ℂ)) ^ k *
        Complex.exp ((Real.pi : ℂ) ^ 2 * (‖z‖ ^ 2 : ℂ) / b) := by
  let g : Fin k → ℝ → ℂ := fun i x ↦
    Complex.exp (b * (x : ℂ) ^ 2 + (-2 * Real.pi * Complex.I * (z i : ℂ)) * (x : ℂ) + 0)
  let G : (Fin k → ℝ) → ℂ := fun x ↦ ∏ i : Fin k, g i (x i)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have heq : (fun u : EuclideanSpace ℝ (Fin k) ↦
      Complex.exp (b * (‖u‖ ^ 2 : ℂ) - 2 * Real.pi * Complex.I * (inner ℝ z u : ℂ))) =
      fun u ↦ G ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm u) := by
    ext u
    have hzu : (inner ℝ z u : ℂ) = ∑ i : Fin k, (z i : ℂ) * (u i : ℂ) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [G, g, add_zero, ← Complex.exp_sum, norm_sq_cast_eq_sum u, hzu]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change b * (u i : ℂ) ^ 2 - 2 * Real.pi * Complex.I * ((z i : ℂ) * (u i : ℂ)) =
      b * (u i : ℂ) ^ 2 + (-2 * Real.pi * Complex.I * (z i : ℂ)) * (u i : ℂ)
    ring
  rw [heq, hmp.integral_comp', MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  have h1d : ∀ i : Fin k, (∫ x : ℝ, g i x) =
      (Real.pi / -b) ^ (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) ^ 2 * (z i : ℂ) ^ 2 / b) := by
    intro i
    have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0] at hb; simp at hb
    rw [_root_.integral_cexp_quadratic hb]
    congr 2
    field_simp [hb_ne]
    linear_combination -4 * (Real.pi : ℂ) ^ 2 * (z i : ℂ) ^ 2 * Complex.I_sq
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]
  congr 2
  rw [norm_sq_cast_eq_sum z, Finset.mul_sum, Finset.sum_div]

private lemma generic_phase_identity {k : ℕ} {θ φ : ℝ}
    (hs1 : Real.sin θ ≠ 0) (hs2 : Real.sin φ ≠ 0) (hs3 : Real.sin (θ + φ) ≠ 0)
    (w v : EuclideanSpace ℝ (Fin k)) :
    (1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / Real.sin θ) +
      (1 / 2) * ‖v‖ ^ 2 * (Real.cos φ / Real.sin φ) -
      (1 / 2) * (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) *
        ‖(Real.sin θ)⁻¹ • w + (Real.sin φ)⁻¹ • v‖ ^ 2 =
    ((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (θ + φ) - inner ℝ w v) / Real.sin (θ + φ) := by
  have hsub2 : Real.sin φ = Real.sin (θ + φ) * Real.cos θ - Real.cos (θ + φ) * Real.sin θ := by
    calc Real.sin φ = Real.sin ((θ + φ) - θ) := congrArg Real.sin (by ring)
      _ = Real.sin (θ + φ) * Real.cos θ - Real.cos (θ + φ) * Real.sin θ := Real.sin_sub _ _
  have hsub1 : Real.sin θ = Real.sin (θ + φ) * Real.cos φ - Real.cos (θ + φ) * Real.sin φ := by
    calc Real.sin θ = Real.sin ((θ + φ) - φ) := congrArg Real.sin (by ring)
      _ = Real.sin (θ + φ) * Real.cos φ - Real.cos (θ + φ) * Real.sin φ := Real.sin_sub _ _
  have hc1_id : Real.cos θ / Real.sin θ -
      (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) / Real.sin θ ^ 2 =
      Real.cos (θ + φ) / Real.sin (θ + φ) := by
    field_simp [hs1, hs3]; linarith [hsub2]
  have hc2_id : Real.cos φ / Real.sin φ -
      (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) / Real.sin φ ^ 2 =
      Real.cos (θ + φ) / Real.sin (θ + φ) := by
    field_simp [hs2, hs3]; linarith [hsub1]
  have hmid : (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) *
      ((Real.sin θ)⁻¹ * (Real.sin φ)⁻¹) = (Real.sin (θ + φ))⁻¹ := by
    field_simp [hs1, hs2, hs3]
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inv_pow, inv_pow]
  simp only [conj_trivial]
  calc (1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / Real.sin θ) +
        (1 / 2) * ‖v‖ ^ 2 * (Real.cos φ / Real.sin φ) -
        (1 / 2) * (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) *
          ((Real.sin θ ^ 2)⁻¹ * ‖w‖ ^ 2 +
            2 * ((Real.sin θ)⁻¹ * ((Real.sin φ)⁻¹ * inner ℝ w v)) +
            (Real.sin φ ^ 2)⁻¹ * ‖v‖ ^ 2)
      = (1 / 2) * ‖w‖ ^ 2 *
          (Real.cos θ / Real.sin θ -
            (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) / Real.sin θ ^ 2) +
        (1 / 2) * ‖v‖ ^ 2 *
          (Real.cos φ / Real.sin φ -
            (Real.sin θ * Real.sin φ / Real.sin (θ + φ)) / Real.sin φ ^ 2) -
        ((Real.sin θ * Real.sin φ / Real.sin (θ + φ)) *
          ((Real.sin θ)⁻¹ * (Real.sin φ)⁻¹)) * inner ℝ w v := by ring
    _ = ((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (θ + φ) - inner ℝ w v) /
          Real.sin (θ + φ) := by
        rw [hc1_id, hc2_id, hmid]; ring

/-- Fubini + complex Gaussian evaluation for the regularized `phiTransform` composition integral. -/
private lemma regularized_phiTransform_fubini {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_int : Integrable f) {θ φ δ : ℝ}
    (hs1 : Real.sin θ ≠ 0) (hs2 : Real.sin φ ≠ 0) (hδ : 0 < δ)
    (w : EuclideanSpace ℝ (Fin k)) :
    let A : ℝ := Real.pi * (Real.cos θ / Real.sin θ + Real.cos φ / Real.sin φ)
    let b : ℂ := -(δ : ℂ) + (A : ℂ) * Complex.I
    (∫ u, ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * (rotKernel θ w u * phiTransform φ f u)) =
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((Real.pi / -b) ^ (1 / 2 : ℂ)) ^ k *
        ∫ v, eChar ((1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / Real.sin θ) +
              (1 / 2) * ‖v‖ ^ 2 * (Real.cos φ / Real.sin φ)) *
            Complex.exp ((Real.pi : ℂ) ^ 2 *
              (‖(Real.sin θ)⁻¹ • w + (Real.sin φ)⁻¹ • v‖ ^ 2 : ℂ) / b) * f v) := by
  intro A b
  have hb_re : b.re < 0 := by simpa [b] using hδ
  have hexp_int : Integrable (fun u : EuclideanSpace ℝ (Fin k) ↦ Real.exp (-δ * ‖u‖ ^ 2)) :=
    integrable_exp_neg_mul_norm_sq hδ
  let H : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℂ := fun u v ↦
    ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * rotKernel θ w u * rotKernel φ u v * f v
  have hH_prod : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        Real.exp (-δ * ‖p.1‖ ^ 2) * ‖f p.2‖) (volume.prod volume) :=
      hexp_int.mul_prod hf_int.norm
    have hprod_c : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        ((Real.exp (-δ * ‖p.1‖ ^ 2) : ℝ) : ℂ) * f p.2) (volume.prod volume) :=
      hexp_int.ofReal.mul_prod hf_int
    have hker : Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        rotKernel θ w p.1 * rotKernel φ p.1 p.2 :=
      ((continuous_rotKernel_right θ w).comp continuous_fst).mul (continuous_rotKernel_prod φ)
    refine hdom.mono' ((hker.aestronglyMeasurable.mul hprod_c.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by dsimp [Function.uncurry, H]; ring))
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, H, norm_mul, norm_rotKernel, mul_one,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact le_rfl
  have hstep1 :
      (∫ u, ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * (rotKernel θ w u * phiTransform φ f u)) =
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ∫ u, ∫ v, H u v := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [phiTransform_def φ f u]
    simp only [hs2, ↓reduceIte]
    change ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) *
        (rotKernel θ w u * (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ v, rotKernel φ u v * f v)) =
      ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ∫ v, H u v
    rw [show ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) *
            (rotKernel θ w u * (((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
              ∫ v, rotKernel φ u v * f v)) =
          ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            ((((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * rotKernel θ w u) *
              ∫ v, rotKernel φ u v * f v) by ring,
      ← MeasureTheory.integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by dsimp only [H]; ring)
  rw [hstep1, MeasureTheory.integral_integral_swap hH_prod]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  let W₀ : ℂ := eChar ((1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / Real.sin θ) +
    (1 / 2) * ‖v‖ ^ 2 * (Real.cos φ / Real.sin φ))
  let z : EuclideanSpace ℝ (Fin k) := (Real.sin θ)⁻¹ • w + (Real.sin φ)⁻¹ • v
  have hinner :
      (∫ u, H u v) = W₀ *
        (∫ u, Complex.exp (b * (‖u‖ ^ 2 : ℂ) -
          2 * Real.pi * Complex.I * (inner ℝ z u : ℂ))) * f v := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [H, rotKernel, W₀, z]
    simp only [eChar_def, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    simp only [b, A, inner_add_left, inner_smul_left, conj_trivial]
    rw [real_inner_comm u v]
    push_cast
    have hs1c : Complex.sin θ ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs1
    have hs2c : Complex.sin φ ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs2
    field_simp [hs1c, hs2c]
    ring
  rw [hinner, integral_cexp_quadratic_euclidean hb_re z]
  ring

private lemma re_pi_sq_div_neg_add_I_nonpos {R δ A : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ((R : ℂ) / (-(δ : ℂ) + (A : ℂ) * Complex.I)).re ≤ 0 := by
  let b : ℂ := -(δ : ℂ) + (A : ℂ) * Complex.I
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hre : b.re = -δ := by simp [b]
    rw [h0] at hre; linarith [Complex.zero_re]
  have hden_pos : 0 < δ ^ 2 + A ^ 2 := by positivity
  have hden_c : (δ : ℂ) ^ 2 + (A : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
  have heq : (R : ℂ) / b =
      (((-R * δ / (δ ^ 2 + A ^ 2) : ℝ) : ℂ) +
        ((-R * A / (δ ^ 2 + A ^ 2) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [hb_ne, hden_c]
    simp only [b]
    linear_combination (R : ℂ) * (A : ℂ) ^ 2 * Complex.I_sq
  change ((R : ℂ) / b).re ≤ 0
  rw [heq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le

private lemma phiTransform_comp_generic {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_int : Integrable f) {θ φ : ℝ}
    (hs1 : Real.sin θ ≠ 0) (hs2 : Real.sin φ ≠ 0) (hs3 : Real.sin (θ + φ) ≠ 0)
    (hφ_int : Integrable (phiTransform φ f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w := by
  let s₁ := Real.sin θ
  let s₂ := Real.sin φ
  let s₃ := Real.sin (θ + φ)
  let A : ℝ := Real.pi * (Real.cos θ / s₁ + Real.cos φ / s₂)
  have hA_eq : A = Real.pi * s₃ / (s₁ * s₂) := by
    dsimp only [A, s₁, s₂, s₃]
    rw [Real.sin_add]; field_simp [hs1, hs2]; ring
  have hA_ne : A ≠ 0 := by
    rw [hA_eq]; exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hs3) (mul_ne_zero hs1 hs2)
  let z₀ : ℂ := (Real.pi : ℂ) / (-(A : ℂ) * Complex.I)
  let P₀ : ℂ := (z₀ ^ (1 / 2 : ℂ)) ^ k
  let c : ℂ := ((|s₁| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
    ((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * P₀ *
    ((|s₃| ^ ((k : ℝ) / 2) : ℝ) : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    have hz₀_norm : ‖z₀‖ = |s₁| * |s₂| / |s₃| := by
      simp only [z₀, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, hA_eq]
      field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hs1, abs_ne_zero.mpr hs2, abs_ne_zero.mpr hs3]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    simp only [c, P₀, norm_mul, norm_pow, hhalf, Complex.norm_cpow_real, hz₀_norm,
      Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← Real.rpow_natCast ((|s₁| * |s₂| / |s₃|) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have h1 : |s₁| ^ (-(k : ℝ) / 2) * |s₁| ^ ((k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hs1),
        show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h2 : |s₂| ^ (-(k : ℝ) / 2) * |s₂| ^ ((k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hs2),
        show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h3 : |s₃| ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs3) _).ne'
    calc |s₁| ^ (-(k : ℝ) / 2) * |s₂| ^ (-(k : ℝ) / 2) *
          (|s₁| ^ ((k : ℝ) / 2) * |s₂| ^ ((k : ℝ) / 2) / |s₃| ^ ((k : ℝ) / 2)) *
          |s₃| ^ ((k : ℝ) / 2)
        = (|s₁| ^ (-(k : ℝ) / 2) * |s₁| ^ ((k : ℝ) / 2)) *
          (|s₂| ^ (-(k : ℝ) / 2) * |s₂| ^ ((k : ℝ) / 2)) *
          (|s₃| ^ ((k : ℝ) / 2) / |s₃| ^ ((k : ℝ) / 2)) := by ring
      _ = 1 := by rw [h1, h2, div_self h3]; ring
  refine ⟨c, hc_norm, fun w ↦ ?_⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : ℕ → ℂ := fun n ↦ -(δ n : ℂ) + (A : ℂ) * Complex.I
  have hb_lim : Tendsto b atTop (𝓝 ((A : ℂ) * Complex.I)) := by
    simpa [b] using ((Complex.continuous_ofReal.tendsto 0).comp hδ_tendsto).neg.add_const _
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦ ∫ u, ((Real.exp (-δ n * ‖u‖ ^ 2) : ℝ) : ℂ) *
          (rotKernel θ w u * phiTransform φ f u))
        atTop (𝓝 (∫ u, rotKernel θ w u * phiTransform φ f u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖phiTransform φ f u‖)
      (fun n ↦ ?_) hφ_int.norm (fun n ↦ Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · have hexp : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦
          ((Real.exp (-δ n * ‖u‖ ^ 2) : ℝ) : ℂ) * rotKernel θ w u :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2)))).mul (continuous_rotKernel_right θ w)
      exact (hexp.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable).congr
        (Eventually.of_forall fun u ↦ mul_assoc _ _ _)
    · have hexp_le : Real.exp (-δ n * ‖u‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos n, sq_nonneg ‖u‖])
      rw [norm_mul, norm_mul, norm_rotKernel, one_mul,
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
    · have h0 : Tendsto (fun n ↦ -δ n * ‖u‖ ^ 2) atTop (𝓝 0) := by
        simpa using hδ_tendsto.neg.mul_const (‖u‖ ^ 2)
      have hcpx : Tendsto (fun n ↦ ((Real.exp (-δ n * ‖u‖ ^ 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto (Real.exp 0)).comp
            ((Real.continuous_exp.tendsto 0).comp h0)
      simpa only [one_mul] using hcpx.mul_const (rotKernel θ w u * phiTransform φ f u)
  have hlim_pref : Tendsto (fun n ↦ ((Real.pi / -b n) ^ (1 / 2 : ℂ)) ^ k) atTop (𝓝 P₀) := by
    have hb0 : Tendsto (fun n ↦ -b n) atTop (𝓝 (-(A : ℂ) * Complex.I)) := by
      simpa only [neg_mul] using hb_lim.neg
    have harg : Tendsto (fun n ↦ (Real.pi : ℂ) / -b n) atTop (𝓝 z₀) :=
      tendsto_const_nhds.div hb0 (mul_ne_zero (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr hA_ne)) Complex.I_ne_zero)
    have hz₀_im : z₀.im ≠ 0 := by
      have hz₀_eq : z₀ = ((Real.pi / A : ℝ) : ℂ) * Complex.I := by
        simp only [z₀, Complex.ofReal_div]
        field_simp [Complex.ofReal_ne_zero.mpr hA_ne, Complex.I_ne_zero]
        exact Complex.I_sq.symm
      rw [hz₀_eq]
      simp [div_ne_zero Real.pi_ne_zero hA_ne]
    exact ((Complex.continuousAt_cpow_const_of_re_pos (Or.inr hz₀_im)
      (by norm_num)).tendsto.comp harg).pow k
  let W₀ : EuclideanSpace ℝ (Fin k) → ℂ := fun v ↦
    eChar ((1 / 2) * ‖w‖ ^ 2 * (Real.cos θ / s₁) + (1 / 2) * ‖v‖ ^ 2 * (Real.cos φ / s₂))
  let zVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun v ↦
    s₁⁻¹ • w + s₂⁻¹ • v
  have hlim_vint :
      Tendsto (fun n ↦ ∫ v, W₀ v *
          Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / b n) * f v)
        atTop (𝓝 (∫ v, rotKernel (θ + φ) w v * f v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v ↦ ‖f v‖)
      (fun n ↦ ?_) hf_int.norm (fun n ↦ Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall fun v ↦ ?_)
    · have hcont : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦
          W₀ v * Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / b n) := by
        have hW0 : Continuous W₀ := continuous_eChar.comp (by fun_prop)
        have hz : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦
            Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / b n) := by
          dsimp only [zVec]; fun_prop
        exact hW0.mul hz
      exact (hcont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ rfl)
    · rw [norm_mul, norm_mul, norm_eChar, one_mul, Complex.norm_exp]
      rw [show (Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) =
        ((Real.pi ^ 2 * ‖zVec v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (re_pi_sq_div_neg_add_I_nonpos (by positivity) (hδ_pos n)))
    · have hexp_lim :
          Tendsto (fun n ↦ Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / b n))
            atTop (𝓝 (Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) /
              ((A : ℂ) * Complex.I)))) :=
        (Complex.continuous_exp.tendsto _).comp <|
          tendsto_const_nhds.div hb_lim (mul_ne_zero (Complex.ofReal_ne_zero.mpr hA_ne)
            Complex.I_ne_zero)
      have htarget :
          W₀ v * Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) /
              ((A : ℂ) * Complex.I)) = rotKernel (θ + φ) w v := by
        have hquo : (Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / ((A : ℂ) * Complex.I) =
            2 * Real.pi * Complex.I *
              ((-(1 / 2) * (s₁ * s₂ / s₃) * ‖zVec v‖ ^ 2 : ℝ) : ℂ) := by
          have hs1c : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1
          have hs2c : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
          have hs3c : (s₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3
          rw [hA_eq]
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
            Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
          field_simp [Real.pi_ne_zero, hs1c, hs2c, hs3c, Complex.I_ne_zero]
          linear_combination (‖zVec v‖ : ℂ) ^ 2 * Complex.I_sq
        rw [hquo, ← eChar_def]
        dsimp only [W₀, rotKernel]
        rw [← eChar_add]
        congr 1
        simpa only [s₁, s₂, s₃, zVec, sub_eq_add_neg, neg_mul] using
          generic_phase_identity hs1 hs2 hs3 w v
      rw [← htarget]
      exact (hexp_lim.const_mul (W₀ v)).mul_const (f v)
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ ∫ u, ((Real.exp (-δ n * ‖u‖ ^ 2) : ℝ) : ℂ) *
          (rotKernel θ w u * phiTransform φ f u))
        atTop (𝓝 (((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          (P₀ * ∫ v, rotKernel (θ + φ) w v * f v))) := by
    have hfun : (fun n : ℕ ↦ ∫ u, ((Real.exp (-δ n * ‖u‖ ^ 2) : ℝ) : ℂ) *
        (rotKernel θ w u * phiTransform φ f u)) =
      fun n : ℕ ↦ ((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        (((Real.pi / -b n) ^ (1 / 2 : ℂ)) ^ k *
          ∫ v, W₀ v * Complex.exp ((Real.pi : ℂ) ^ 2 * (‖zVec v‖ ^ 2 : ℂ) / b n) * f v) :=
      funext fun n ↦ regularized_phiTransform_fubini hf_int hs1 hs2 (hδ_pos n) w
    rw [hfun]
    exact (hlim_pref.mul hlim_vint).const_mul _
  have heq_int :
      (∫ u, rotKernel θ w u * phiTransform φ f u) =
        ((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          (P₀ * ∫ v, rotKernel (θ + φ) w v * f v) :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [phiTransform_def θ, phiTransform_def (θ + φ)]
  simp only [hs1, hs3, ↓reduceIte]
  change ((|s₁| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (∫ u, rotKernel θ w u * phiTransform φ f u) =
    c * (((|s₃| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ∫ v, rotKernel (θ + φ) w v * f v)
  rw [heq_int]
  have hs3_cancel :
      ((|s₃| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((|s₃| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (abs_pos.mpr hs3),
      show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  dsimp only [c]
  calc ((|s₁| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        (((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (P₀ * ∫ v, rotKernel (θ + φ) w v * f v))
      = ((|s₁| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|s₂| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * P₀ *
          (((|s₃| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((|s₃| ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
          ∫ v, rotKernel (θ + φ) w v * f v := by rw [hs3_cancel]; ring
    _ = _ := by ring

private lemma phiTransform_comp_of_integrable {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) {φ : ℝ}
    (hφ_int : Integrable (phiTransform φ f)) (θ : ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w := by
  by_cases hs2 : Real.sin φ = 0
  · exact phiTransform_comp_sin_right_zero f hs2 θ
  by_cases hs1 : Real.sin θ = 0
  · exact phiTransform_comp_sin_left_zero f hs1 hs2
  by_cases hs3 : Real.sin (θ + φ) = 0
  · exact phiTransform_comp_sin_sum_zero hf_cont hf_int hs1 hs2 hs3 hφ_int
  · exact phiTransform_comp_generic hf_int hs1 hs2 hs3 hφ_int

/-- Projective composition cocycle for the Shale–Weil rotation operators on `S_η(ℝ^k)` (`k < η`):
`phiTransform θ (phiTransform φ f) = c · phiTransform (θ + φ) f` for a phase `c ∈ ℂ` with
`‖c‖ = 1`. -/
theorem phiTransform_comp {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (hη : (k : ℝ) < η) (θ φ : ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ w, phiTransform θ (phiTransform φ f) w = c * phiTransform (θ + φ) f w :=
  phiTransform_comp_of_integrable ((isRegularCutoff_iff η f).mp hf).1 (hf.integrable hη)
    (hf.integrable_phiTransform hη φ) θ

/-! ### Section 5: Schwartz Functions Are Regular Cut-offs -/

private noncomputable def coordMulSchwartz {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ :=
  (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v u) g

private lemma coordMulSchwartz_apply {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) (v : EuclideanSpace ℝ (Fin k)) :
    coordMulSchwartz u g v = (2 * Real.pi * Complex.I) * (inner ℝ v u : ℂ) * g v := by
  have htemp : (fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v u).HasTemperateGrowth :=
    ((innerSL ℝ).flip u).hasTemperateGrowth
  simp only [coordMulSchwartz, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
    Complex.real_smul, smul_eq_mul]
  ring

private lemma hasFDerivAt_chirpMul {k : ℕ} (t : ℝ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) (v : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (chirpMul t g)
      (eChar ((1 / 2) * ‖v‖ ^ 2 * t) • fderiv ℝ g v +
        ((2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t) * g v)) •
          (Complex.ofRealCLM.comp (innerSL ℝ v))) v := by
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hreal : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ (1 / 2) * ‖x‖ ^ 2 * t)
      (t • innerSL ℝ v) v := by
    refine ((hnorm.const_mul (1 / 2 : ℝ)).mul_const t).congr_fderiv ?_
    ext x
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]
    ring
  have hcpx : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin k) ↦ 2 * Real.pi * Complex.I *
        (((1 / 2) * ‖x‖ ^ 2 * t : ℝ) : ℂ))
      ((2 * Real.pi * Complex.I * (t : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ v))) v := by
    have hcomp : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin k) ↦ (((1 / 2) * ‖x‖ ^ 2 * t : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (t • innerSL ℝ v)) v :=
      Complex.ofRealCLM.hasFDerivAt.comp v hreal
    refine (hcomp.const_mul (2 * Real.pi * Complex.I)).congr_fderiv ?_
    ext x
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, smul_eq_mul]
    push_cast; ring
  have hechar : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ eChar ((1 / 2) * ‖x‖ ^ 2 * t))
      ((2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t)) •
        (Complex.ofRealCLM.comp (innerSL ℝ v))) v := by
    have hexp :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ eChar ((1 / 2) * ‖x‖ ^ 2 * t)) _ v :=
      (Complex.hasDerivAt_exp _).comp_hasFDerivAt v hcpx
    refine hexp.congr_fderiv ?_
    ext x
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, eChar_def, smul_eq_mul]
    ring
  have hmul : HasFDerivAt (chirpMul t g) _ v := hechar.mul (g.hasFDerivAt v)
  refine hmul.congr_fderiv ?_
  ext x
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply ℝ,
    smul_eq_mul]
  ring

private lemma fourier_chirpMul_mul_inner {k : ℕ} (t : ℝ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) (u y : EuclideanSpace ℝ (Fin k)) :
    (2 * Real.pi * Complex.I * (inner ℝ y u : ℂ)) * 𝓕 (chirpMul t g) y =
      (t : ℂ) * 𝓕 (chirpMul t (coordMulSchwartz u g)) y +
        𝓕 (chirpMul t (∂_{u} g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ)) y := by
  let dg : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ := ∂_{u} g
  have hh_int : Integrable (chirpMul t g) :=
    integrable_chirpMul t g.continuous (g.integrable (μ := volume))
  have hh_diff : Differentiable ℝ (chirpMul t g) :=
    fun v ↦ (hasFDerivAt_chirpMul t g v).differentiableAt
  have hfderiv_eq : ∀ v, fderiv ℝ (chirpMul t g) v =
      eChar ((1 / 2) * ‖v‖ ^ 2 * t) • fderiv ℝ g v +
        ((2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t) * g v)) •
          (Complex.ofRealCLM.comp (innerSL ℝ v)) :=
    fun v ↦ (hasFDerivAt_chirpMul t g v).fderiv
  have hfderiv_int : Integrable (fderiv ℝ (chirpMul t g)) := by
    have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin k) ↦
        ‖SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin k)) ℂ g v‖ +
          (2 * Real.pi * |t|) * (‖v‖ ^ 1 * ‖g v‖)) :=
      ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin k)) ℂ g).integrable (μ := volume)).norm.add
        ((g.integrable_pow_mul volume 1).const_mul _)
    have hcont : Continuous (fderiv ℝ (chirpMul t g)) := by
      rw [funext hfderiv_eq]
      have hc1 : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦
          eChar ((1 / 2) * ‖v‖ ^ 2 * t) •
            SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin k)) ℂ g v :=
        (continuous_eChar.comp (by fun_prop)).smul
          (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin k)) ℂ g).continuous
      have hc2 : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦
          ((2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t) * g v)) •
            (Complex.ofRealCLM.comp (innerSL ℝ v)) :=
        ((continuous_const.mul (continuous_eChar.comp (by fun_prop))).mul g.continuous).smul
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) ℝ ℂ
            Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous)
      exact hc1.add hc2
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [hfderiv_eq v]
    refine (norm_add_le _ _).trans (add_le_add (by simp [norm_smul]) ?_)
    rw [norm_smul]
    have hsc_norm :
        ‖2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t) * g v‖ =
          (2 * Real.pi * |t|) * ‖g v‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, norm_eChar]; ring
    have hclm_norm : ‖Complex.ofRealCLM.comp (innerSL ℝ v)‖ ≤ ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm v x
    rw [hsc_norm, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (g v), norm_nonneg (Complex.ofRealCLM.comp (innerSL ℝ v))])
      (by positivity)
  have hff := congrArg (fun F ↦ F y u) (Real.fourier_fderiv hh_int hh_diff hfderiv_int)
  rw [Real.fourier_continuousLinearMap_apply hfderiv_int] at hff
  have hff' : 𝓕 (fun x ↦ fderiv ℝ (chirpMul t g) x u) y =
      (2 * Real.pi * Complex.I * (inner ℝ y u : ℂ)) * 𝓕 (chirpMul t g) y := by
    rw [hff]
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hrhs :
      𝓕 (fun x ↦ fderiv ℝ (chirpMul t g) x u) y =
        (t : ℂ) * 𝓕 (chirpMul t (coordMulSchwartz u g)) y + 𝓕 (chirpMul t dg) y := by
    have h1 : Integrable (chirpMul t (coordMulSchwartz u g)) :=
      integrable_chirpMul t (coordMulSchwartz u g).continuous
        ((coordMulSchwartz u g).integrable (μ := volume))
    have h2 : Integrable (chirpMul t dg) :=
      integrable_chirpMul t dg.continuous (dg.integrable (μ := volume))
    simp only [Real.fourier_eq]
    rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (((Real.fourierIntegral_convergent_iff y).mpr h1).const_mul _)
        ((Real.fourierIntegral_convergent_iff y).mpr h2)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [dg]
    rw [hfderiv_eq v]
    change 𝐞 (-inner ℝ v y) •
        (eChar ((1 / 2) * ‖v‖ ^ 2 * t) * fderiv ℝ g v u +
          (2 * Real.pi * Complex.I * (t : ℂ) * eChar ((1 / 2) * ‖v‖ ^ 2 * t) * g v) *
            (inner ℝ v u : ℂ)) =
      (t : ℂ) * (𝐞 (-inner ℝ v y) • (eChar ((1 / 2) * ‖v‖ ^ 2 * t) * coordMulSchwartz u g v)) +
        𝐞 (-inner ℝ v y) • (eChar ((1 / 2) * ‖v‖ ^ 2 * t) * ∂_{u} g v)
    simp only [Circle.smul_def, smul_eq_mul, coordMulSchwartz_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    ring
  rw [← hff', hrhs]

private lemma pow_mul_norm_fourier_chirpMul_le {k : ℕ} :
    ∀ (m : ℕ) (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), |t| ≤ 1 → ∀ y : EuclideanSpace ℝ (Fin k),
        ‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖ ≤ C
  | 0, g => by
      refine ⟨∫ v : EuclideanSpace ℝ (Fin k), ‖g v‖,
        integral_nonneg fun _ ↦ norm_nonneg _, fun t _ y ↦ ?_⟩
      simp only [pow_zero, one_mul]
      exact (Real.norm_fourier_le_integral_norm _ y).trans
        (le_of_eq (integral_congr_ae (Eventually.of_forall fun v ↦ by simp [chirpMul])))
  | m + 1, g => by
      let e : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
      let dg : Fin k → SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ := fun i ↦ ∂_{e i} g
      choose C₁ hC₁_nn hC₁ using fun i : Fin k ↦
        pow_mul_norm_fourier_chirpMul_le m (coordMulSchwartz (e i) g)
      choose C₂ hC₂_nn hC₂ using fun i : Fin k ↦
        pow_mul_norm_fourier_chirpMul_le m (dg i)
      refine ⟨(∑ i : Fin k, (C₁ i + C₂ i)) / (2 * Real.pi),
        div_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg (hC₁_nn i) (hC₂_nn i))
          (by positivity),
        fun t ht y ↦ ?_⟩
      have hy_le : ‖y‖ ≤ ∑ i : Fin k, |inner ℝ y (e i)| := by
        have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin k, |y i|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (y i)
        have hsum_nn : 0 ≤ ∑ i : Fin k, |y i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)
        have h1 : ‖y‖ ≤ ∑ i : Fin k, |y i| := by nlinarith [norm_nonneg y]
        exact h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
          simp [e, EuclideanSpace.inner_single_right]))
      have hcoord : ∀ i : Fin k,
          |inner ℝ y (e i)| * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖) ≤
            (C₁ i + C₂ i) / (2 * Real.pi) := by
        intro i
        have hibp := congrArg norm (fourier_chirpMul_mul_inner t g (e i) y)
        have hnorm_lhs :
            ‖(2 * Real.pi * Complex.I * (inner ℝ y (e i) : ℂ)) * 𝓕 (chirpMul t g) y‖ =
              (2 * Real.pi) * |inner ℝ y (e i)| * ‖𝓕 (chirpMul t g) y‖ := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
        rw [hnorm_lhs] at hibp
        have hrhs_le :
            ‖(t : ℂ) * 𝓕 (chirpMul t (coordMulSchwartz (e i) g)) y +
                𝓕 (chirpMul t (dg i)) y‖ ≤
              ‖𝓕 (chirpMul t (coordMulSchwartz (e i) g)) y‖ +
                ‖𝓕 (chirpMul t (dg i)) y‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) ht
        have hmul_ym :
            (2 * Real.pi) * (|inner ℝ y (e i)| * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖)) ≤
              C₁ i + C₂ i := by
          calc (2 * Real.pi) * (|inner ℝ y (e i)| * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖))
              = ‖y‖ ^ m * ((2 * Real.pi) * |inner ℝ y (e i)| * ‖𝓕 (chirpMul t g) y‖) := by ring
            _ ≤ ‖y‖ ^ m * (‖𝓕 (chirpMul t (coordMulSchwartz (e i) g)) y‖ +
                  ‖𝓕 (chirpMul t (dg i)) y‖) :=
                mul_le_mul_of_nonneg_left (hibp.le.trans hrhs_le) (by positivity)
            _ = ‖y‖ ^ m * ‖𝓕 (chirpMul t (coordMulSchwartz (e i) g)) y‖ +
                  ‖y‖ ^ m * ‖𝓕 (chirpMul t (dg i)) y‖ := mul_add _ _ _
            _ ≤ C₁ i + C₂ i := add_le_add (hC₁ i t ht y) (hC₂ i t ht y)
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      calc ‖y‖ ^ (m + 1) * ‖𝓕 (chirpMul t g) y‖
          = ‖y‖ * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖) := by rw [pow_succ']; ring
        _ ≤ (∑ i : Fin k, |inner ℝ y (e i)|) * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖) :=
            mul_le_mul_of_nonneg_right hy_le (by positivity)
        _ = ∑ i : Fin k, |inner ℝ y (e i)| * (‖y‖ ^ m * ‖𝓕 (chirpMul t g) y‖) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin k, (C₁ i + C₂ i) / (2 * Real.pi) :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (∑ i : Fin k, (C₁ i + C₂ i)) / (2 * Real.pi) := (Finset.sum_div _ _ _).symm

private lemma pow_mul_norm_phiTransform_le_of_sin_ge {k : ℕ} (m : ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ), 1 / Real.sqrt 2 ≤ |Real.sin φ| →
      ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ ^ m * ‖phiTransform φ (fun v ↦ g v) w‖ ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := pow_mul_norm_fourier_chirpMul_le m g
  let S : ℝ := (1 / Real.sqrt 2) ^ (-(k : ℝ) / 2)
  refine ⟨S * C₀, mul_nonneg (Real.rpow_nonneg (by positivity) _) hC₀_nn, fun φ hsin w ↦ ?_⟩
  have hsqrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hsin_pos : 0 < |Real.sin φ| := hsqrt_pos.trans_le hsin
  have hs_ne : Real.sin φ ≠ 0 := abs_pos.mp hsin_pos
  have hcot : |Real.cos φ / Real.sin φ| ≤ 1 := by
    have hsq_half : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hsin_sq : 1 / 2 ≤ Real.sin φ ^ 2 := by
      have := pow_le_pow_left₀ hsqrt_pos.le hsin 2; rwa [hsq_half, sq_abs] at this
    rw [abs_div, div_le_one hsin_pos, ← sq_le_sq]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hpref : |Real.sin φ| ^ (-(k : ℝ) / 2) ≤ S :=
    Real.rpow_le_rpow_of_nonpos hsqrt_pos hsin
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two)
  have hw_le : ‖w‖ ≤ ‖(Real.sin φ)⁻¹ • w‖ := by
    have h1 : ‖w‖ = |Real.sin φ| * ‖(Real.sin φ)⁻¹ • w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ hsin_pos.ne', one_mul]
    rw [h1]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one φ)
  rw [phiTransform_eq_fourier hs_ne w, norm_mul, norm_mul, norm_eChar, mul_one,
    Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc ‖w‖ ^ m * (|Real.sin φ| ^ (-(k : ℝ) / 2) *
        ‖𝓕 (chirpMul (Real.cos φ / Real.sin φ) g) ((Real.sin φ)⁻¹ • w)‖)
      = |Real.sin φ| ^ (-(k : ℝ) / 2) *
          (‖w‖ ^ m * ‖𝓕 (chirpMul (Real.cos φ / Real.sin φ) g) ((Real.sin φ)⁻¹ • w)‖) := by ring
    _ ≤ S * (‖(Real.sin φ)⁻¹ • w‖ ^ m *
          ‖𝓕 (chirpMul (Real.cos φ / Real.sin φ) g) ((Real.sin φ)⁻¹ • w)‖) :=
        mul_le_mul hpref
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_le m) (norm_nonneg _))
          (by positivity) (Real.rpow_nonneg (by positivity) _)
    _ ≤ S * C₀ := mul_le_mul_of_nonneg_left (hC₀ _ hcot _) (Real.rpow_nonneg (by positivity) _)

private lemma phiTransform_pi_div_two_schwartz {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) :
    phiTransform (Real.pi / 2) (fun v ↦ f v) = fun w ↦ (𝓕 f : SchwartzMap _ ℂ) w := by
  ext w
  rw [phiTransform_pi_div_two, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [real_inner_comm w v, smul_eq_mul, eChar_def]
  congr 2; push_cast; ring

private lemma pow_mul_norm_phiTransform_schwartz_le {k : ℕ} (m : ℕ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ) (w : EuclideanSpace ℝ (Fin k)),
      ‖w‖ ^ m * ‖phiTransform φ (fun v ↦ f v) w‖ ≤ C := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := pow_mul_norm_phiTransform_le_of_sin_ge m f
  obtain ⟨C₂, _, hC₂⟩ := pow_mul_norm_phiTransform_le_of_sin_ge m (𝓕 f)
  refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), fun φ w ↦ ?_⟩
  by_cases hsin : 1 / Real.sqrt 2 ≤ |Real.sin φ|
  · exact (hC₁ φ hsin w).trans (le_max_left _ _)
  · push Not at hsin
    have hsin_sub : 1 / Real.sqrt 2 ≤ |Real.sin (φ - Real.pi / 2)| := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp only [mul_zero, mul_one, zero_sub, abs_neg]
      have hsq_half : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hsin_sq : Real.sin φ ^ 2 < 1 / 2 := by
        have := pow_lt_pow_left₀ hsin (abs_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [hsq_half, sq_abs] at this
      have hcos_sq : (1 / Real.sqrt 2) ^ 2 ≤ |Real.cos φ| ^ 2 := by
        rw [hsq_half, sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
      nlinarith [abs_nonneg (Real.cos φ), show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
    have hpi_int : Integrable (phiTransform (Real.pi / 2) (fun v ↦ f v)) := by
      rw [phiTransform_pi_div_two_schwartz]
      exact (𝓕 f : SchwartzMap _ ℂ).integrable (μ := volume)
    obtain ⟨c, hc_norm, hcoc⟩ :=
      phiTransform_comp_of_integrable f.continuous (f.integrable (μ := volume))
        hpi_int (φ - Real.pi / 2)
    have hnorm_eq :
        ‖phiTransform φ (fun v ↦ f v) w‖ =
          ‖phiTransform (φ - Real.pi / 2) (fun v ↦ (𝓕 f : SchwartzMap _ ℂ) v) w‖ := by
      have h := hcoc w
      rw [phiTransform_pi_div_two_schwartz, show φ - Real.pi / 2 + Real.pi / 2 = φ by ring] at h
      rw [h, norm_mul, hc_norm, one_mul]
    rw [hnorm_eq]
    exact (hC₂ (φ - Real.pi / 2) hsin_sub w).trans (le_max_right _ _)

/-- Every complex-valued Schwartz function on `ℝ^k` belongs to `S_η(ℝ^k)` for every `η : ℝ`. -/
theorem schwartzMap_isRegularCutoff {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ) (η : ℝ) :
    IsRegularCutoff η (fun w ↦ f w) := by
  let N : ℕ := Nat.ceil (max 0 (η / 2))
  have hη_le : η ≤ 2 * (N : ℝ) := by
    have h : η / 2 ≤ (N : ℝ) := (le_max_right 0 (η / 2)).trans (Nat.le_ceil _)
    linarith
  suffices h2N : IsRegularCutoff (2 * (N : ℝ)) (fun w ↦ f w) from h2N.mono hη_le
  obtain ⟨C₀, _, hC₀⟩ := pow_mul_norm_phiTransform_schwartz_le 0 f
  obtain ⟨C₁, _, hC₁⟩ := pow_mul_norm_phiTransform_schwartz_le (2 * N) f
  rw [isRegularCutoff_iff]
  refine ⟨f.continuous, ⟨(2 : ℝ) ^ N * max C₀ C₁, ?_⟩⟩
  rintro _ ⟨⟨w, φ⟩, rfl⟩
  rw [kappaWeight_def, show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring, Real.rpow_natCast]
  by_cases hw : ‖w‖ ≤ 1
  · have hw2 : (1 + ‖w‖ ^ 2) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg w]) N
    have h0 := hC₀ φ w; simp only [pow_zero, one_mul] at h0
    exact mul_le_mul hw2 (h0.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · push Not at hw
    have hw2 : (1 + ‖w‖ ^ 2) ^ N ≤ (2 : ℝ) ^ N * ‖w‖ ^ (2 * N) := by
      calc (1 + ‖w‖ ^ 2) ^ N
          ≤ (2 * ‖w‖ ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) N
        _ = (2 : ℝ) ^ N * ‖w‖ ^ (2 * N) := by rw [mul_pow, ← pow_mul]
    calc (1 + ‖w‖ ^ 2) ^ N * ‖phiTransform φ (fun v ↦ f v) w‖
        ≤ ((2 : ℝ) ^ N * ‖w‖ ^ (2 * N)) * ‖phiTransform φ (fun v ↦ f v) w‖ :=
          mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (‖w‖ ^ (2 * N) * ‖phiTransform φ (fun v ↦ f v) w‖) := mul_assoc _ _ _
      _ ≤ (2 : ℝ) ^ N * max C₀ C₁ :=
          mul_le_mul_of_nonneg_left ((hC₁ φ w).trans (le_max_right _ _)) (by positivity)

/-- Every real-valued Schwartz function on `ℝ^k` belongs to `S_η(ℝ^k)` for every `η : ℝ`. -/
theorem schwartzMap_real_isRegularCutoff {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (η : ℝ) :
    IsRegularCutoff η (fun w ↦ (f w : ℂ)) :=
  schwartzMap_isRegularCutoff (f.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) η

end Papers.arxiv_2306_11119
