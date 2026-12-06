module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vazquez, Andrew J. Horning,
   "The limiting distribution of a random variable transformed by Chebyshev Polynomials",
   arXiv:2310.17039, https://arxiv.org/abs/2310.17039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Density
import PaperLib.Probability.Distributions.Scheffe
import Papers.arxiv_2310_17039.Preliminaries
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine

/-!
# Transformed Densities for `Θ = arccos(X)` and `Ψ_k = k arccos(X)`

This module defines the transformed densities and branch sums for Chebyshev-transformed random
variables and establishes the pushforward laws of $\Theta = \arccos(X)$ and
$\Psi_k = k\arccos(X)$ from Section 3 and the Appendix (Section 7) of Javier Chico Vázquez and
Andrew J. Horning, *The limiting distribution of a random variable transformed by Chebyshev
Polynomials* (`arXiv:2310.17039`).

## Main declarations

- `Papers.arxiv_2310_17039.arccosDensity`: density $f_\Theta(\theta) = f_X(\cos\theta)\sin\theta$
  of $\Theta = \arccos(X)$ on $(0, \pi)$.
- `Papers.arxiv_2310_17039.scaledArccosDensity`: density
  $f_{\Psi_k}(\psi) = \frac{1}{k} f_X(\cos(\psi/k))\sin(\psi/k)$ of $\Psi_k = k \arccos(X)$ on
  $(0, k\pi)$.
- `Papers.arxiv_2310_17039.chebyshevSumEven` and `Papers.arxiv_2310_17039.chebyshevSum`: the
  branch sum $S_k(z)$ appearing in the density of $T_k(X)$.
- `Papers.arxiv_2310_17039.chebyshevTransformedPDFReal` and
  `Papers.arxiv_2310_17039.chebyshevTransformedPDF`: the probability density $f_k(z)$ of $T_k(X)$
  on $(-1, 1)$.
- `Papers.arxiv_2310_17039.hasLaw_arccos_of_hasLaw_withDensity`: law of $\Theta = \arccos(X)$.
- `Papers.arxiv_2310_17039.hasLaw_scaled_arccos_of_hasLaw_withDensity`: law of
  $\Psi_k = k\arccos(X)$ for $k \ge 1$.
- `Papers.arxiv_2310_17039.pdf_chebyshevT_even` and
  `Papers.arxiv_2310_17039.pdf_chebyshevT_odd`: closed-form formulas for $f_k(z)$ when $k = 2m$
  is even and when $k = 2m + 1$ is odd.

## Source correspondence

- `main.tex`, Lemma 3.2 (lines 101–120) and Section 7 Appendix (lines 276–305).
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

public section

/-- Density `f_Θ(θ) = f_X(cos θ) * sin θ` of `Θ = arccos(X)` supported on `(0, π)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def arccosDensity (fX : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ∈ Ioo 0 Real.pi then fX (Real.cos θ) * Real.sin θ else 0

/-- Density `f_{Ψ_k}(ψ) = (1 / k) * f_X(cos(ψ / k)) * sin(ψ / k)` of `Ψ_k = k * arccos(X)`
supported on `(0, k * π)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def scaledArccosDensity (fX : ℝ → ℝ) (k : ℕ) (ψ : ℝ) : ℝ :=
  if ψ ∈ Ioo 0 ((k : ℝ) * Real.pi) then
    (1 / (k : ℝ)) * fX (Real.cos (ψ / k)) * Real.sin (ψ / k)
  else 0

/-- Branch sum `S_{2m}(z)` for even degree `k = 2 * m` (Lemma 3.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chebyshevSumEven (fX : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) m,
    (scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
      scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))

/-- Branch sum `S_k(z)` for general degree `k : ℕ` (both even `k = 2m` and odd `k = 2m + 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chebyshevSum (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
    (scaledArccosDensity fX k (2 * Real.pi * (j : ℝ) - Real.arccos z) +
      scaledArccosDensity fX k (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
    if Even k then 0 else
      scaledArccosDensity fX k (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z)

/-- Real-valued probability density `f_k(z) = (1 / √(1 - z^2)) * S_k(z)` of `T_k(X)` on
`(-1, 1)` (Lemma 3.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chebyshevTransformedPDFReal (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if z ∈ Ioo (-1 : ℝ) 1 then √(1 - z ^ 2)⁻¹ * chebyshevSum fX k z else 0

/-- `ℝ≥0∞`-valued probability density of `T_k(X)` with respect to Lebesgue measure. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chebyshevTransformedPDF (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (chebyshevTransformedPDFReal fX k z)

lemma arccosDensity_def (fX : ℝ → ℝ) (θ : ℝ) :
    arccosDensity fX θ = if θ ∈ Ioo 0 Real.pi then fX (Real.cos θ) * Real.sin θ else 0 :=
  rfl

@[simp]
lemma arccosDensity_of_mem_Ioo {fX : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    arccosDensity fX θ = fX (Real.cos θ) * Real.sin θ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[simp]
lemma arccosDensity_of_notMem_Ioo {fX : ℝ → ℝ} {θ : ℝ} (hθ : θ ∉ Ioo 0 Real.pi) :
    arccosDensity fX θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

lemma arccosDensity_nonneg {fX : ℝ → ℝ} (hf : ∀ x, 0 ≤ fX x) (θ : ℝ) :
    0 ≤ arccosDensity fX θ := by
  rw [arccosDensity_def]
  split_ifs with hθ
  · exact mul_nonneg (hf _) (Real.sin_pos_of_mem_Ioo hθ).le
  · exact le_rfl

lemma measurable_arccosDensity {fX : ℝ → ℝ} (hf : Measurable fX) :
    Measurable (arccosDensity fX) := by
  unfold arccosDensity
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact (hf.comp Real.measurable_cos).mul Real.measurable_sin

lemma scaledArccosDensity_def (fX : ℝ → ℝ) (k : ℕ) (ψ : ℝ) :
    scaledArccosDensity fX k ψ =
      if ψ ∈ Ioo 0 ((k : ℝ) * Real.pi) then
        (1 / (k : ℝ)) * fX (Real.cos (ψ / k)) * Real.sin (ψ / k)
      else 0 :=
  rfl

@[simp]
lemma scaledArccosDensity_of_mem_Ioo {fX : ℝ → ℝ} {k : ℕ} {ψ : ℝ}
    (hψ : ψ ∈ Ioo 0 ((k : ℝ) * Real.pi)) :
    scaledArccosDensity fX k ψ = (1 / (k : ℝ)) * fX (Real.cos (ψ / k)) * Real.sin (ψ / k) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hψ h

@[simp]
lemma scaledArccosDensity_of_notMem_Ioo {fX : ℝ → ℝ} {k : ℕ} {ψ : ℝ}
    (hψ : ψ ∉ Ioo 0 ((k : ℝ) * Real.pi)) :
    scaledArccosDensity fX k ψ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hψ

lemma scaledArccosDensity_eq_mul_arccosDensity {fX : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (ψ : ℝ) :
    scaledArccosDensity fX k ψ = (1 / (k : ℝ)) * arccosDensity fX (ψ / k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hiff : ψ ∈ Ioo 0 ((k : ℝ) * Real.pi) ↔ ψ / (k : ℝ) ∈ Ioo 0 Real.pi := by
    simp only [Set.mem_Ioo, div_pos_iff_of_pos_right hkpos, div_lt_iff₀ hkpos]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [scaledArccosDensity_def, arccosDensity_def]
  split_ifs with h1 h2 h2
  · ring
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · ring

lemma scaledArccosDensity_nonneg {fX : ℝ → ℝ} (hf : ∀ x, 0 ≤ fX x) (k : ℕ) (ψ : ℝ) :
    0 ≤ scaledArccosDensity fX k ψ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [scaledArccosDensity_eq_mul_arccosDensity hk]
    exact mul_nonneg (by positivity) (arccosDensity_nonneg hf _)

lemma measurable_scaledArccosDensity {fX : ℝ → ℝ} (hf : Measurable fX) (k : ℕ) :
    Measurable (scaledArccosDensity fX k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : scaledArccosDensity fX 0 = 0 := by ext ψ; simp
    rw [this]; exact measurable_const
  · have : scaledArccosDensity fX k = fun ψ ↦ (1 / (k : ℝ)) * arccosDensity fX (ψ / k) := by
      ext ψ; exact scaledArccosDensity_eq_mul_arccosDensity hk ψ
    rw [this]
    exact measurable_const.mul ((measurable_arccosDensity hf).comp (measurable_id.div_const _))

lemma chebyshevSumEven_def (fX : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    chebyshevSumEven fX m z =
      ∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)) :=
  rfl

lemma chebyshevSum_def (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) :
    chebyshevSum fX k z =
      (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
        (scaledArccosDensity fX k (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX k (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
        if Even k then 0 else
          scaledArccosDensity fX k (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z) :=
  rfl

@[simp]
lemma chebyshevSum_two_mul (fX : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    chebyshevSum fX (2 * m) z = chebyshevSumEven fX m z := by
  simp [chebyshevSum_def, chebyshevSumEven_def]

@[simp]
lemma chebyshevSum_two_mul_add_one (fX : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    chebyshevSum fX (2 * m + 1) z =
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
        scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z) := by
  have hk : (2 * m + 1) / 2 = m := by omega
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp [chebyshevSum_def, hk, hodd]

lemma chebyshevSum_nonneg {fX : ℝ → ℝ} (hf : ∀ x, 0 ≤ fX x) (k : ℕ) (z : ℝ) :
    0 ≤ chebyshevSum fX k z := by
  rw [chebyshevSum_def]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
  · exact add_nonneg (scaledArccosDensity_nonneg hf _ _) (scaledArccosDensity_nonneg hf _ _)
  · split_ifs
    · exact le_rfl
    · exact scaledArccosDensity_nonneg hf _ _

lemma measurable_chebyshevSum {fX : ℝ → ℝ} (hf : Measurable fX) (k : ℕ) :
    Measurable (chebyshevSum fX k) := by
  unfold chebyshevSum
  refine Measurable.add (Finset.measurable_sum _ fun j _ ↦ ?_) ?_
  · refine Measurable.add ?_ ?_
    · exact (measurable_scaledArccosDensity hf k).comp
        (measurable_const.sub Real.measurable_arccos)
    · exact (measurable_scaledArccosDensity hf k).comp
        (measurable_const.add Real.measurable_arccos)
  · split_ifs
    · exact measurable_const
    · exact (measurable_scaledArccosDensity hf k).comp
        (measurable_const.add Real.measurable_arccos)

lemma chebyshevTransformedPDFReal_def (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) :
    chebyshevTransformedPDFReal fX k z =
      if z ∈ Ioo (-1 : ℝ) 1 then √(1 - z ^ 2)⁻¹ * chebyshevSum fX k z else 0 :=
  rfl

@[simp]
lemma chebyshevTransformedPDFReal_of_mem_Ioo {fX : ℝ → ℝ} {k : ℕ} {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    chebyshevTransformedPDFReal fX k z = √(1 - z ^ 2)⁻¹ * chebyshevSum fX k z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp]
lemma chebyshevTransformedPDFReal_of_notMem_Ioo {fX : ℝ → ℝ} {k : ℕ} {z : ℝ}
    (hz : z ∉ Ioo (-1 : ℝ) 1) :
    chebyshevTransformedPDFReal fX k z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

lemma chebyshevTransformedPDF_def (fX : ℝ → ℝ) (k : ℕ) (z : ℝ) :
    chebyshevTransformedPDF fX k z = ENNReal.ofReal (chebyshevTransformedPDFReal fX k z) :=
  rfl

lemma chebyshevTransformedPDFReal_nonneg {fX : ℝ → ℝ} (hf : ∀ x, 0 ≤ fX x) (k : ℕ) (z : ℝ) :
    0 ≤ chebyshevTransformedPDFReal fX k z := by
  rw [chebyshevTransformedPDFReal_def]
  split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) (chebyshevSum_nonneg hf k z)
  · exact le_rfl

lemma measurable_chebyshevTransformedPDFReal {fX : ℝ → ℝ} (hf : Measurable fX) (k : ℕ) :
    Measurable (chebyshevTransformedPDFReal fX k) := by
  unfold chebyshevTransformedPDFReal
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  have hsqrt : Measurable (fun z : ℝ ↦ √(1 - z ^ 2)⁻¹) :=
    (measurable_const.sub (measurable_id.pow_const 2)).inv.sqrt
  exact hsqrt.mul (measurable_chebyshevSum hf k)

lemma measurable_chebyshevTransformedPDF {fX : ℝ → ℝ} (hf : Measurable fX) (k : ℕ) :
    Measurable (chebyshevTransformedPDF fX k) :=
  (measurable_chebyshevTransformedPDFReal hf k).ennreal_ofReal

/-- Explicit formula for `f_k(z)` when `k = 2 * m` is even (Lemma 3.2). -/
theorem pdf_chebyshevT_even (fX : ℝ → ℝ) (m : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    chebyshevTransformedPDFReal fX (2 * m) z =
      √(1 - z ^ 2)⁻¹ *
        ∑ j ∈ Finset.Icc (1 : ℕ) m,
          (scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
            scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)) := by
  rw [chebyshevTransformedPDFReal_of_mem_Ioo hz, chebyshevSum_two_mul, chebyshevSumEven_def]

/-- Explicit formula for `f_k(z)` when `k = 2 * m + 1` is odd (Lemma 3.2). -/
theorem pdf_chebyshevT_odd (fX : ℝ → ℝ) (m : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    chebyshevTransformedPDFReal fX (2 * m + 1) z =
      √(1 - z ^ 2)⁻¹ *
        (∑ j ∈ Finset.Icc (1 : ℕ) m,
          (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
            scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
      √(1 - z ^ 2)⁻¹ *
        scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z) := by
  rw [chebyshevTransformedPDFReal_of_mem_Ioo hz, chebyshevSum_two_mul_add_one]
  ring

lemma setLIntegral_ofReal_zero_of_forall {s : Set ℝ} {g : ℝ → ℝ}
    (hs : MeasurableSet s) (hg : ∀ x ∈ s, g x = 0) :
    ∫⁻ x in s, ENNReal.ofReal (g x) = 0 := by
  have hcongr : ∫⁻ x in s, ENNReal.ofReal (g x) = ∫⁻ _ in s, 0 :=
    setLIntegral_congr_fun hs fun x hx ↦ by simp [hg x hx]
  rw [hcongr]
  simp

lemma integrable_of_hasLaw_withDensity_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) (hf_nn : ∀ x, 0 ≤ fX x)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P) :
    Integrable fX volume := by
  have hfin : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) := by
    rw [← hX.map_eq]
    exact Measure.isFiniteMeasure_map P X
  exact TauCeti.Probability.integrable_of_eq_withDensity (μ := volume) rfl
    hf_meas.aemeasurable (Filter.Eventually.of_forall hf_nn)

lemma ae_mem_Icc_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P) :
    ∀ᵐ ω ∂P, X ω ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  have hmap : P {ω | X ω ∉ Icc (-1 : ℝ) 1} = (P.map X) (Icc (-1 : ℝ) 1)ᶜ :=
    (Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc.compl).symm
  rw [hmap, hX.map_eq, withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_ofReal_zero_of_forall measurableSet_Icc.compl hf_supp

private lemma integral_arccosDensity_Ioc {fX : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫ u in a..b, arccosDensity fX u = ∫ x in (Real.cos b)..(Real.cos a), fX x := by
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (Real.cos_le_cos_of_nonneg_of_le_pi ha hb hab),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Ioo a b, arccosDensity fX u =
      ∫ u in Ioo a b, Real.sin u • fX (Real.cos u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [arccosDensity_of_mem_Ioo ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩,
      smul_eq_mul, mul_comm]
  rw [hcongr]
  have himg : Real.cos '' Ioo a b = Ioo (Real.cos b) (Real.cos a) := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨Real.cos_lt_cos_of_nonneg_of_le_pi (le_trans ha hu1.le) hb hu2,
        Real.cos_lt_cos_of_nonneg_of_le_pi ha (le_trans hu2.le hb) hu1⟩
    · rintro ⟨hx1, hx2⟩
      have hx_mem : x ∈ Icc (-1 : ℝ) 1 :=
        ⟨le_trans (Real.neg_one_le_cos b) hx1.le, le_trans hx2.le (Real.cos_le_one a)⟩
      refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos hx_mem.1 hx_mem.2⟩
      · have h1 := Real.arccos_lt_arccos hx_mem.1 hx2 (Real.cos_le_one a)
        rwa [Real.arccos_cos ha (le_trans hab hb)] at h1
      · have h2 := Real.arccos_lt_arccos (Real.neg_one_le_cos b) hx1 hx_mem.2
        rwa [Real.arccos_cos (le_trans ha hab) hb] at h2
  have hinj : InjOn Real.cos (Ioo a b) := by
    intro u1 hu1 u2 hu2 heq
    rcases lt_trichotomy u1 u2 with hlt | rfl | hgt
    · exact absurd heq (ne_of_gt (Real.cos_lt_cos_of_nonneg_of_le_pi
        (le_trans ha hu1.1.le) (le_trans hu2.2.le hb) hlt))
    · rfl
    · exact absurd heq (ne_of_lt (Real.cos_lt_cos_of_nonneg_of_le_pi
        (le_trans ha hu2.1.le) (le_trans hu1.2.le hb) hgt))
  have hderiv : ∀ u ∈ Ioo a b, HasDerivWithinAt Real.cos (-Real.sin u) (Ioo a b) u :=
    fun u _ ↦ (Real.hasDerivAt_cos u).hasDerivWithinAt
  have habs : ∀ u ∈ Ioo a b, |(-Real.sin u)| = Real.sin u := by
    intro u hu
    have hsin : 0 < Real.sin u :=
      Real.sin_pos_of_mem_Ioo ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    rw [abs_neg, abs_of_pos hsin]
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj fX
  rw [himg] at hjac
  rw [hjac]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [habs u hu]

lemma integrable_and_integral_arccosDensity {fX : ℝ → ℝ}
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hf_int : ∫ x, fX x = 1) (hf_integrable : Integrable fX volume) :
    Integrable (arccosDensity fX) volume ∧ ∫ θ, arccosDensity fX θ = 1 := by
  have hint_0_pi : ∫ u in (0 : ℝ)..Real.pi, arccosDensity fX u = 1 := by
    rw [integral_arccosDensity_Ioc le_rfl Real.pi_pos.le le_rfl,
      Real.cos_pi, Real.cos_zero, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    have hfull : ∫ x in Icc (-1 : ℝ) 1, fX x = ∫ x, fX x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf_supp x hx
    rw [hfull, hf_int]
  have hint_on : IntegrableOn (arccosDensity fX) (Ioo 0 Real.pi) volume := by
    have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
      ext x; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hu.1.le le_rfl hu.2
        · simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.2.le hu.1
      · rintro ⟨hx1, hx2⟩
        refine ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hx2, Real.arccos_lt_pi.mpr hx1⟩,
          Real.cos_arccos hx1.le hx2.le⟩
    have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) := by
      intro u1 hu1 u2 hu2 heq
      rcases lt_trichotomy u1 u2 with hlt | rfl | hgt
      · exact absurd heq (ne_of_gt (Real.cos_lt_cos_of_nonneg_of_le_pi hu1.1.le hu2.2.le hlt))
      · rfl
      · exact absurd heq (ne_of_lt (Real.cos_lt_cos_of_nonneg_of_le_pi hu2.1.le hu1.2.le hgt))
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) Real.pi,
        HasDerivWithinAt Real.cos (-Real.sin u) (Ioo (0 : ℝ) Real.pi) u :=
      fun u _ ↦ (Real.hasDerivAt_cos u).hasDerivWithinAt
    have h1 : IntegrableOn fX (Real.cos '' Ioo (0 : ℝ) Real.pi) volume := by
      rw [himg]; exact hf_integrable.integrableOn
    have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hderiv hinj fX).mp h1
    refine IntegrableOn.congr_fun h2 (fun u hu ↦ ?_) measurableSet_Ioo
    rw [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hu), smul_eq_mul,
      arccosDensity_of_mem_Ioo hu, mul_comm]
  have hint_full : Integrable (arccosDensity fX) volume := by
    rw [← integrableOn_univ]
    have huniv : (univ : Set ℝ) = Ioo 0 Real.pi ∪ (Ioo 0 Real.pi)ᶜ := (union_compl_self _).symm
    rw [huniv]
    refine hint_on.union (IntegrableOn.congr_fun integrableOn_zero (fun u hu ↦ ?_)
      measurableSet_Ioo.compl)
    exact (arccosDensity_of_notMem_Ioo hu).symm
  have h_eq : ∫ θ, arccosDensity fX θ = ∫ u in (0 : ℝ)..Real.pi, arccosDensity fX u := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
      arccosDensity_of_notMem_Ioo hu).symm
  exact ⟨hint_full, h_eq.trans hint_0_pi⟩

/-- Distribution of `Θ = arccos(X)` when `X` has density `f_X` on `[-1, 1]`
(Appendix, Section 7 of `arXiv:2310.17039`). -/
theorem hasLaw_arccos_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) (hf_nn : ∀ x, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0) (hf_int : ∫ x, fX x = 1)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P) :
    HasLaw (fun ω ↦ Real.arccos (X ω))
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (arccosDensity fX θ))) P := by
  have hf_integrable := integrable_of_hasLaw_withDensity_Icc hf_meas hf_nn hX
  have hae_Icc := ae_mem_Icc_of_hasLaw_withDensity hf_supp hX
  obtain ⟨hΘ_int, hΘ_one⟩ :=
    integrable_and_integral_arccosDensity hf_supp hf_int hf_integrable
  let μΘ : Measure ℝ := volume.withDensity (fun θ ↦ ENNReal.ofReal (arccosDensity fX θ))
  have hprobΘ : IsProbabilityMeasure μΘ :=
    isProbabilityMeasure_withDensity_ofReal hΘ_int
      (Filter.Eventually.of_forall (arccosDensity_nonneg hf_nn)) hΘ_one
  have hm : AEMeasurable (fun ω ↦ Real.arccos (X ω)) P :=
    Real.measurable_arccos.comp_aemeasurable hX.aemeasurable
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_Iic _ _ fun θ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
  by_cases hlt : θ < 0
  · have hempty : (fun ω ↦ Real.arccos (X ω)) ⁻¹' Iic θ = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hlt (Real.arccos_nonneg _)
    rw [hempty, measure_empty]
    symm
    rw [withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_ofReal_zero_of_forall measurableSet_Iic fun u hu ↦ ?_
    have hnot : u ∉ Ioo 0 Real.pi := fun h ↦ not_lt.mpr (le_of_lt (lt_of_le_of_lt hu hlt)) h.1
    exact arccosDensity_of_notMem_Ioo hnot
  · push Not at hlt
    by_cases hge : Real.pi ≤ θ
    · have huniv : (fun ω ↦ Real.arccos (X ω)) ⁻¹' Iic θ = univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (Real.arccos_le_pi _) hge
      rw [huniv, measure_univ]
      symm
      have hcompl : μΘ (Iic θ)ᶜ = 0 := by
        rw [withDensity_apply _ measurableSet_Iic.compl]
        refine setLIntegral_ofReal_zero_of_forall measurableSet_Iic.compl fun u hu ↦ ?_
        simp only [mem_compl_iff, mem_Iic, not_le] at hu
        have hnot : u ∉ Ioo 0 Real.pi := fun h ↦ not_lt.mpr (le_trans h.2.le hge) hu
        exact arccosDensity_of_notMem_Ioo hnot
      have hadd := measure_add_measure_compl (μ := μΘ) (s := Iic θ) measurableSet_Iic
      rw [hcompl, add_zero, @measure_univ _ _ μΘ hprobΘ] at hadd
      exact hadd
    · push Not at hge
      have hae_eq : {ω | Real.arccos (X ω) ≤ θ} =ᵐ[P] {ω | Real.cos θ ≤ X ω} := by
        filter_upwards [hae_Icc] with ω hω
        constructor
        · intro h
          have hanti := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hge.le h
          rwa [Real.cos_arccos hω.1 hω.2] at hanti
        · intro h
          have hanti := Real.arccos_le_arccos h
          rwa [Real.arccos_cos hlt hge.le] at hanti
      have hP1 : P ((fun ω ↦ Real.arccos (X ω)) ⁻¹' Iic θ) = P {ω | Real.cos θ ≤ X ω} :=
        measure_congr hae_eq
      rw [hP1]
      have hP2 : P {ω | Real.cos θ ≤ X ω} = (P.map X) (Ici (Real.cos θ)) :=
        (Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici).symm
      rw [hP2, hX.map_eq, withDensity_apply _ measurableSet_Ici]
      rw [← ofReal_integral_eq_lintegral_ofReal hf_integrable.integrableOn
        (Filter.Eventually.of_forall hf_nn)]
      have hIci_eq : ∫ x in Ici (Real.cos θ), fX x = ∫ x in (Real.cos θ)..1, fX x := by
        rw [intervalIntegral.integral_of_le (Real.cos_le_one θ), ← integral_Icc_eq_integral_Ioc]
        have hunion : Ici (Real.cos θ) = Icc (Real.cos θ) 1 ∪ Ioi 1 := by
          ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
          constructor
          · intro h; by_cases h1 : x ≤ 1
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr (not_le.mp h1)
          · rintro (⟨h, _⟩ | h)
            · exact h
            · exact le_trans (Real.cos_le_one θ) h.le
        have hdisj1 : Disjoint (Icc (Real.cos θ) 1) (Ioi (1 : ℝ)) := by
          rw [Set.disjoint_iff_inter_eq_empty]
          ext x
          simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨_, h1⟩ h2; linarith
        rw [hunion, setIntegral_union hdisj1 measurableSet_Ioi
          hf_integrable.integrableOn hf_integrable.integrableOn]
        have hzero : ∫ x in Ioi (1 : ℝ), fX x = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hf_supp x ?_
          simp only [mem_Icc, not_and_or, not_le]
          exact Or.inr hx
        rw [hzero, add_zero]
      rw [hIci_eq, ← Real.cos_zero, ← integral_arccosDensity_Ioc le_rfl hlt hge.le]
      symm
      rw [withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hΘ_int.integrableOn
          (Filter.Eventually.of_forall (arccosDensity_nonneg hf_nn))]
      congr 1
      rw [intervalIntegral.integral_of_le hlt, ← integral_Icc_eq_integral_Ioc]
      have hIic : Iic θ = Icc 0 θ ∪ Iio 0 := by
        ext u; simp only [mem_Iic, mem_union, mem_Icc, mem_Iio]
        constructor
        · intro hu
          rcases le_or_gt 0 u with hu0 | hu0
          · exact Or.inl ⟨hu0, hu⟩
          · exact Or.inr hu0
        · rintro (⟨_, hu⟩ | hu)
          · exact hu
          · exact le_trans hu.le hlt
      have hdisj2 : Disjoint (Icc 0 θ) (Iio (0 : ℝ)) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        ext u; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨h1, _⟩ h2; linarith
      rw [hIic, setIntegral_union hdisj2 measurableSet_Iio
        hΘ_int.integrableOn hΘ_int.integrableOn]
      have hzero2 : ∫ u in Iio (0 : ℝ), arccosDensity fX u = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ arccosDensity_of_notMem_Ioo ?_
        simp only [mem_Ioo, not_and_or, not_lt]
        exact Or.inl (le_of_lt hu)
      rw [hzero2, add_zero]

/-- Distribution of `Ψ_k = k * arccos(X)` for `1 ≤ k` when `X` has density `f_X` on `[-1, 1]`
(Appendix, Section 7 of `arXiv:2310.17039`). -/
theorem hasLaw_scaled_arccos_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) (hf_nn : ∀ x, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0) (hf_int : ∫ x, fX x = 1)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ (k : ℝ) * Real.arccos (X ω))
      (volume.withDensity (fun ψ ↦ ENNReal.ofReal (scaledArccosDensity fX k ψ))) P := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hΘ := hasLaw_arccos_of_hasLaw_withDensity hf_meas hf_nn hf_supp hf_int hX
  have hm : AEMeasurable (fun ω ↦ (k : ℝ) * Real.arccos (X ω)) P :=
    (measurable_const.mul Real.measurable_arccos).comp_aemeasurable hX.aemeasurable
  refine ⟨hm, ?_⟩
  obtain ⟨Y₀, hY₀_meas, hY₀_ae⟩ := hΘ.aemeasurable
  have hae_mul : (fun ω ↦ (k : ℝ) * Real.arccos (X ω)) =ᵐ[P] (fun ω ↦ 0 + (k : ℝ) * Y₀ ω) := by
    filter_upwards [hY₀_ae] with ω hω; rw [hω, zero_add]
  have hcomp : P.map (fun ω ↦ (k : ℝ) * Real.arccos (X ω)) =
      (P.map (fun ω ↦ Real.arccos (X ω))).map (fun θ : ℝ ↦ 0 + (k : ℝ) * θ) := by
    rw [Measure.map_congr hae_mul, Measure.map_congr hY₀_ae,
      ← Function.comp_def (fun θ : ℝ ↦ 0 + (k : ℝ) * θ),
      Measure.map_map (by fun_prop) hY₀_meas]
  rw [hcomp, hΘ.map_eq,
    TauCeti.Probability.map_affine_withDensity_volume (a := 0) (b := (k : ℝ))
      (fun θ ↦ ENNReal.ofReal (arccosDensity fX θ)) hkpos.ne']
  congr 1; ext ψ
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, abs_of_pos hkpos,
    scaledArccosDensity_eq_mul_arccosDensity hk ψ, ENNReal.ofReal_mul (by positivity), one_div]

end

end Papers.arxiv_2310_17039
