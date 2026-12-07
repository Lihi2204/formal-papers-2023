module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.LatticeFlow.Energy
public import Papers.arxiv_2302_09866.RelativeEntropy

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Two-Site Bernoulli IBP, Moving-Particle Bound, and Flow-Divergence Lemma 4.7

This module formalizes the microscopic integration-by-parts, path-comparison, and discrete
flow-divergence machinery of Section 4.1.2 of Barret and Torri (`arXiv:2302.09866v4`) under
standard Lean axioms: two-site inhomogeneous Bernoulli exchange integration by parts (Funaki and
Tsuneda, Lemmas 3.4–3.5) for both $\omega_i^+$ and $\omega_i$, the 1D moving-particle carré du
champ bound along coordinate $0$, the torus flow-divergence summation identity for $\Phi_\ell$,
reusable shifted flow-difference and shifted box-mean master bounds, and Lemma 4.7
(`\label{lem:diff}`) in every dimension $d \ge 1$ together with its 1D `IsNegHalfLine`
specialization.

## Main declarations

- **Two-site exchange IBP**: `integral_mul_omegaPlusSite_sub_le`, `integral_mul_omegaSite_sub_le`.
- **Moving-particle bound**: `abs_sub_intToTorus_smul_latticeBasis_le`,
  `sum_integral_sq_sub_swapCoord_shift_le`.
- **Flow divergence & Lemma 4.7**: `sum_mul_sub_boxUniformConv_eq_smoothedLatticeFlow`,
  `hasCylinderSupport_swapCoord_eq`, `exists_integral_shifted_flow_diff_le`,
  `integral_shifted_boxMean_mul_le`, `exists_integral_schellingVPlus_sub_avg_mul_le`,
  `exists_integral_schellingVPlus_sub_avg_mul_le_dim1`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Lines 1113–1126: `integral_mul_omegaPlusSite_sub_le`, `integral_mul_omegaSite_sub_le`.
- Path-comparison along coordinate $0$ (used in Theorem `\label{prop:UB_V^+}`):
  `abs_sub_intToTorus_smul_latticeBasis_le`, `sum_integral_sq_sub_swapCoord_shift_le`.
- Lemma `\label{lem:diff}` (`\label{eq:VB-VBell}`, `\label{eq:V+-V+l}`, `\label{eq:bound_h^2}`):
  `sum_mul_sub_boxUniformConv_eq_smoothedLatticeFlow`, `exists_integral_shifted_flow_diff_le`,
  `integral_shifted_boxMean_mul_le`, `exists_integral_schellingVPlus_sub_avg_mul_le`,
  `exists_integral_schellingVPlus_sub_avg_mul_le_dim1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Two-site inhomogeneous Bernoulli exchange integration by parts -/

section TwoSiteExchange

private lemma sum_involutive_eq_half {S : Type*} [Fintype S] {τ : S → S}
    (hτ : Function.Involutive τ) (G : S → ℝ) :
    ∑ η : S, G η = (1 / 2 : ℝ) * ∑ η : S, (G η + G (τ η)) := by
  rw [Finset.sum_add_distrib, Fintype.sum_bijective τ hτ.bijective _ _ fun _ ↦ rfl]; ring

private def siteBernoulliWeight {d N : ℕ}
    (u : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) (b : Bool) : ℝ :=
  if b then u z else 1 - u z
private lemma siteBernoulliWeight_ge {d N : ℕ} {ε : ℝ} {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε)) (z : Fin d → ZMod N) (b : Bool) :
    ε ≤ siteBernoulliWeight u z b := by
  dsimp [siteBernoulliWeight]; split_ifs <;> linarith [(hu z).1, (hu z).2]
private lemma siteBernoulliWeight_nonneg {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (z : Fin d → ZMod N) (b : Bool) : 0 ≤ siteBernoulliWeight u z b :=
  hε.le.trans (siteBernoulliWeight_ge hu z b)

private lemma twoSite_diff_scalar_le {h W d f₁ f₂ : ℝ}
    (hW : 0 ≤ W) (hd : |d| ≤ 2) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * h * W * d * (f₁ - f₂)) ≤
      (1 / 2 : ℝ) * (|h| * W * |Real.sqrt f₂ - Real.sqrt f₁| * (Real.sqrt f₁ + Real.sqrt f₂)) := by
  have hf : f₁ - f₂ = (Real.sqrt f₁ + Real.sqrt f₂) * (Real.sqrt f₁ - Real.sqrt f₂) := by
    rw [← sq_sub_sq, Real.sq_sqrt hf₁, Real.sq_sqrt hf₂]
  have hs : 0 ≤ Real.sqrt f₁ + Real.sqrt f₂ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [show |(1 / 2 : ℝ) * ((1 / 2 : ℝ) * h * W * d * (f₁ - f₂))| =
      |d| * ((1 / 4 : ℝ) * |h| * W * |Real.sqrt f₂ - Real.sqrt f₁| *
        (Real.sqrt f₁ + Real.sqrt f₂)) by
    rw [hf]; simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hW, abs_of_nonneg hs, abs_sub_comm (Real.sqrt f₁)]; ring]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)

private lemma twoSite_young_scalar_le {h W w f₁ s₂ ε α' : ℝ}
    (hε : 0 < ε) (hα' : 0 < α') (hw : 0 ≤ w) (hf₁ : 0 ≤ f₁) (hWw : W ≤ w / ε ^ 2) :
    |h| * W * |s₂ - Real.sqrt f₁| * Real.sqrt f₁ ≤
      (α' / 2) * (w * (s₂ - Real.sqrt f₁) ^ 2) + (1 / (2 * ε ^ 4 * α')) * (w * (h ^ 2 * f₁)) := by
  let D := |s₂ - Real.sqrt f₁|; let E := |h| * Real.sqrt f₁ / ε ^ 2
  have h1 : |h| * W * D * Real.sqrt f₁ ≤ w * (D * E) :=
    (by ring : |h| * W * D * Real.sqrt f₁ = W * (|h| * D * Real.sqrt f₁)).trans_le <|
      (mul_le_mul_of_nonneg_right hWw (by positivity)).trans_eq (by dsimp [E]; ring)
  have h2 : D * E ≤ (α' / 2) * D ^ 2 + (1 / (2 * α')) * E ^ 2 := by
    have hsq : 0 ≤ (α' * D - E) ^ 2 / (2 * α') := div_nonneg (sq_nonneg _) (by positivity)
    linarith [show (α' / 2) * D ^ 2 + (1 / (2 * α')) * E ^ 2 - D * E =
      (α' * D - E) ^ 2 / (2 * α') by field_simp [hα'.ne']; ring]
  have hE2 : E ^ 2 = h ^ 2 * f₁ / ε ^ 4 := by
    dsimp [E]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hf₁]; ring
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hw)).trans_eq <| by
    rw [sq_abs, hE2]; field_simp [hε.ne', hα'.ne']

private lemma twoSite_sum_scalar_le {h W s udiff w₁ w₂ f₁ f₂ ε : ℝ}
    (hε : 0 < ε) (hW : 0 ≤ W) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (hWw₁ : W ≤ w₁ / ε ^ 2) (hWw₂ : W ≤ w₂ / ε ^ 2) (hs : |s| ≤ 2 * udiff) :
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * h * W * s * (f₁ + f₂)) ≤
      (udiff / (2 * ε ^ 2)) * (w₁ * (|h| * f₁) + w₂ * (|h| * f₂)) := by
  have hf_nn : 0 ≤ f₁ + f₂ := add_nonneg hf₁ hf₂
  have hWf : W * (f₁ + f₂) ≤ (w₁ / ε ^ 2) * f₁ + (w₂ / ε ^ 2) * f₂ := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hWw₁ hf₁)
      (mul_le_mul_of_nonneg_right hWw₂ hf₂)
  have hudiff : 0 ≤ udiff := by linarith [abs_nonneg s]
  refine (le_abs_self _).trans ?_
  rw [show |(1 / 2 : ℝ) * ((1 / 2 : ℝ) * h * W * s * (f₁ + f₂))| =
      ((1 / 4 : ℝ) * |h| * |s|) * (W * (f₁ + f₂)) by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hW, abs_of_nonneg hf_nn]; ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hWf
    (mul_nonneg hW hf_nn) (by positivity)).trans_eq (by field_simp [hε.ne']; ring)

variable {d N : ℕ} [NeZero N]

private noncomputable def twoSiteRestWeight (u : (Fin d → ZMod N) → ℝ)
    (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  ∏ z ∈ (Finset.univ.erase x).erase y, siteBernoulliWeight u z (η z)
private lemma bernoulliProdProfile_eq_twoSiteRestWeight {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    {x y : Fin d → ZMod N} (hxy : x ≠ y) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {η} =
      siteBernoulliWeight u x (η x) * siteBernoulliWeight u y (η y) *
        twoSiteRestWeight u x y η := by
  classical
  rw [bernoulliProdProfile_real_singleton_eq fun i ↦
    ⟨hε.le.trans (hu i).1, (hu i).2.trans (by linarith [hε])⟩]
  change (∏ z : Fin d → ZMod N, siteBernoulliWeight u z (η z)) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun z ↦ siteBernoulliWeight u z (η z))
    (Finset.mem_univ x), ← Finset.mul_prod_erase (Finset.univ.erase x)
    (fun z ↦ siteBernoulliWeight u z (η z)) (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    mul_assoc]; rfl
private lemma twoSiteRestWeight_swapCoord (u : (Fin d → ZMod N) → ℝ)
    (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    twoSiteRestWeight u x y (swapCoord x y η) = twoSiteRestWeight u x y η := by
  classical
  refine Finset.prod_congr rfl fun _ hz ↦ ?_
  rcases Finset.mem_erase.mp hz with ⟨hzy, hzx'⟩
  rw [swapCoord_of_ne η (Finset.mem_erase.mp hzx').1 hzy]
private lemma twoSiteRestWeight_nonneg {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : 0 ≤ twoSiteRestWeight u x y η :=
  Finset.prod_nonneg fun z _ ↦ siteBernoulliWeight_nonneg hε hu z (η z)
private lemma twoSiteRestWeight_le_div {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    {x y : Fin d → ZMod N} (hxy : x ≠ y) (η : (Fin d → ZMod N) → Bool) :
    twoSiteRestWeight u x y η ≤ (bernoulliProdProfile u).real {η} / ε ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm,
    bernoulliProdProfile_eq_twoSiteRestWeight hε hu hxy η, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (siteBernoulliWeight_ge hu x (η x)) (siteBernoulliWeight_ge hu y (η y))
      hε.le (siteBernoulliWeight_nonneg hε hu x (η x))) (twoSiteRestWeight_nonneg hε hu x y η)

private lemma integral_mul_twoSite_exchange_aux (x y : Fin d → ZMod N)
    {ε : ℝ} (hε : 0 < ε) {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    {ψ : ((Fin d → ZMod N) → Bool) → ℝ} (hself : x = y → ∀ η, ψ η = 0)
    (hsum_le : x ≠ y → ∀ η,
      |siteBernoulliWeight u x (η x) * siteBernoulliWeight u y (η y) * ψ η +
        siteBernoulliWeight u x (η y) * siteBernoulliWeight u y (η x) * ψ (swapCoord x y η)| ≤
          2 * |u x - u y|)
    (hdiff_le : x ≠ y → ∀ η,
      |siteBernoulliWeight u x (η x) * siteBernoulliWeight u y (η y) * ψ η -
        siteBernoulliWeight u x (η y) * siteBernoulliWeight u y (η x) * ψ (swapCoord x y η)| ≤ 2)
    {h : ((Fin d → ZMod N) → Bool) → ℝ} (hinv : ∀ η, h (swapCoord x y η) = h η)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η) {α' : ℝ} (hα' : 0 < α') :
    ∫ η, h η * ψ η * f η ∂bernoulliProdProfile u ≤
      (α' / 2) * ∫ η, (Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)) ^ 2
          ∂bernoulliProdProfile u +
        (1 / (2 * ε ^ 4 * α')) * ∫ η, h η ^ 2 * f η ∂bernoulliProdProfile u +
        (|u x - u y| / ε ^ 2) * ∫ η, |h η| * f η ∂bernoulliProdProfile u := by
  set ν := bernoulliProdProfile u
  by_cases hxy : x = y
  · rw [show ∫ η, h η * ψ η * f η ∂ν = 0 by simp [hself hxy]]
    exact add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun η ↦ mul_nonneg (sq_nonneg _) (hf0 η))))
      (mul_nonneg (by positivity) (integral_nonneg fun η ↦ mul_nonneg (abs_nonneg _) (hf0 η)))
  · rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    have hτ : Function.Involutive (swapCoord x y) := swapCoord_swapCoord x y
    rw [sum_involutive_eq_half hτ (fun η ↦ ν.real {η} * (h η * ψ η * f η))]
    set A : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ siteBernoulliWeight u x (η x) * siteBernoulliWeight u y (η y) * ψ η
    set B : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ siteBernoulliWeight u x (η y) * siteBernoulliWeight u y (η x) * ψ (swapCoord x y η)
    have hpair : ∀ η, ν.real {η} * (h η * ψ η * f η) +
          ν.real {swapCoord x y η} * (h (swapCoord x y η) * ψ (swapCoord x y η) *
            f (swapCoord x y η)) =
        ((1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η - B η) *
            (f η - f (swapCoord x y η))) +
          ((1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η + B η) *
            (f η + f (swapCoord x y η))) := fun η ↦ by
      have hw1 := bernoulliProdProfile_eq_twoSiteRestWeight hε hu hxy η
      have hw2 := bernoulliProdProfile_eq_twoSiteRestWeight hε hu hxy (swapCoord x y η)
      rw [swapCoord_left, swapCoord_right, twoSiteRestWeight_swapCoord] at hw2
      change (bernoulliProdProfile u).real {η} * (h η * ψ η * f η) +
        (bernoulliProdProfile u).real {swapCoord x y η} *
          (h (swapCoord x y η) * ψ (swapCoord x y η) * f (swapCoord x y η)) = _
      rw [hw1, hw2, hinv η]; dsimp only [A, B]; ring
    have hsym_sqrt : ∑ η, |h η| * twoSiteRestWeight u x y η *
          |Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)| * Real.sqrt (f (swapCoord x y η)) =
        ∑ η, |h η| * twoSiteRestWeight u x y η *
          |Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)| * Real.sqrt (f η) :=
      Fintype.sum_bijective (swapCoord x y) hτ.bijective _ _ fun η ↦ by
        rw [hinv η, twoSiteRestWeight_swapCoord, hτ η, abs_sub_comm (Real.sqrt (f η))]
    have hbound1 : (1 / 2 : ℝ) * ∑ η, (1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η - B η) *
          (f η - f (swapCoord x y η)) ≤
        (α' / 2) * ∑ η, ν.real {η} * (Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)) ^ 2 +
          (1 / (2 * ε ^ 4 * α')) * ∑ η, ν.real {η} * (h η ^ 2 * f η) := by
      rw [Finset.mul_sum]
      calc ∑ η, (1 / 2 : ℝ) * ((1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η - B η) *
              (f η - f (swapCoord x y η)))
          ≤ ∑ η, (1 / 2 : ℝ) * (|h η| * twoSiteRestWeight u x y η *
              |Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)| *
              (Real.sqrt (f η) + Real.sqrt (f (swapCoord x y η)))) :=
            Finset.sum_le_sum fun η _ ↦ twoSite_diff_scalar_le
              (twoSiteRestWeight_nonneg hε hu x y η) (hdiff_le hxy η) (hf0 η) (hf0 _)
        _ = ∑ η, |h η| * twoSiteRestWeight u x y η *
              |Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)| * Real.sqrt (f η) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsym_sqrt]; ring
        _ ≤ ∑ η, ((α' / 2) * (ν.real {η} *
                (Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)) ^ 2) +
              (1 / (2 * ε ^ 4 * α')) * (ν.real {η} * (h η ^ 2 * f η))) :=
            Finset.sum_le_sum fun η _ ↦ twoSite_young_scalar_le hε hα' measureReal_nonneg (hf0 η)
              (twoSiteRestWeight_le_div hε hu hxy η)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsym_abs : ∑ η, ν.real {swapCoord x y η} * (|h (swapCoord x y η)| * f (swapCoord x y η)) =
        ∑ η, ν.real {η} * (|h η| * f η) :=
      Fintype.sum_bijective (swapCoord x y) hτ.bijective _ _ fun _ ↦ rfl
    have hbound2 : (1 / 2 : ℝ) * ∑ η, (1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η + B η) *
          (f η + f (swapCoord x y η)) ≤
        (|u x - u y| / ε ^ 2) * ∑ η, ν.real {η} * (|h η| * f η) := by
      rw [Finset.mul_sum]
      calc ∑ η, (1 / 2 : ℝ) * ((1 / 2 : ℝ) * h η * twoSiteRestWeight u x y η * (A η + B η) *
              (f η + f (swapCoord x y η)))
          ≤ ∑ η, (|u x - u y| / (2 * ε ^ 2)) * (ν.real {η} * (|h η| * f η) +
              ν.real {swapCoord x y η} * (|h (swapCoord x y η)| * f (swapCoord x y η))) :=
            Finset.sum_le_sum fun η _ ↦ by
              simpa only [hinv η] using twoSite_sum_scalar_le (h := h η) hε
                (twoSiteRestWeight_nonneg hε hu x y η) (hf0 η) (hf0 (swapCoord x y η))
                (twoSiteRestWeight_le_div hε hu hxy η)
                (by rw [← twoSiteRestWeight_swapCoord u x y η]
                    exact twoSiteRestWeight_le_div hε hu hxy (swapCoord x y η)) (hsum_le hxy η)
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hsym_abs]; ring
    rw [Finset.sum_congr rfl fun η _ ↦ hpair η, Finset.sum_add_distrib, mul_add]; linarith

omit [NeZero N] in
private lemma siteWeight_mul_omegaPlus_val {u : (Fin d → ZMod N) → ℝ} {z : Fin d → ZMod N}
    (huz : u z ≠ 0) (b : Bool) :
    siteBernoulliWeight u z b * ((occInd b - u z) / u z) = if b then 1 - u z else -(1 - u z) := by
  dsimp [siteBernoulliWeight]; cases b <;> simp <;> field_simp [huz]; ring

omit [NeZero N] in
private lemma siteWeight_mul_omega_val {u : (Fin d → ZMod N) → ℝ} {z : Fin d → ZMod N}
    (huz0 : u z ≠ 0) (huz1 : 1 - u z ≠ 0) (b : Bool) :
    siteBernoulliWeight u z b * ((occInd b - u z) / bernoulliVar (u z)) = if b then 1 else -1 := by
  rw [bernoulliVar_def]; dsimp [siteBernoulliWeight]; cases b <;> simp <;> field_simp [huz0, huz1]

/-- Two-site inhomogeneous Bernoulli exchange integration by parts for `omegaPlusSite`. -/
theorem integral_mul_omegaPlusSite_sub_le (x y : Fin d → ZMod N)
    {ε : ℝ} (hε : 0 < ε) {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    {h : ((Fin d → ZMod N) → Bool) → ℝ} (hinv : ∀ η, h (swapCoord x y η) = h η)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η) {α' : ℝ} (hα' : 0 < α') :
    ∫ η, h η * (omegaPlusSite u x η - omegaPlusSite u y η) * f η ∂bernoulliProdProfile u ≤
      (α' / 2) * ∫ η, (Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)) ^ 2
          ∂bernoulliProdProfile u +
        (1 / (2 * ε ^ 4 * α')) * ∫ η, h η ^ 2 * f η ∂bernoulliProdProfile u +
        (|u x - u y| / ε ^ 2) * ∫ η, |h η| * f η ∂bernoulliProdProfile u := by
  have hrew : ∀ (b₁ b₂ : Bool), siteBernoulliWeight u x b₁ * siteBernoulliWeight u y b₂ *
        ((occInd b₁ - u x) / u x - (occInd b₂ - u y) / u y) =
      (if b₁ then 1 - u x else -(1 - u x)) * siteBernoulliWeight u y b₂ -
        siteBernoulliWeight u x b₁ * (if b₂ then 1 - u y else -(1 - u y)) := fun b₁ b₂ ↦ by
    rw [← siteWeight_mul_omegaPlus_val (hε.trans_le (hu x).1).ne' b₁,
      ← siteWeight_mul_omegaPlus_val (hε.trans_le (hu y).1).ne' b₂]; ring
  refine integral_mul_twoSite_exchange_aux x y hε hu
    (fun hxy _ ↦ by subst hxy; ring) (fun _ η ↦ ?_) (fun _ η ↦ ?_) hinv hf0 hα'
  · rw [omegaPlusSite_def, omegaPlusSite_def, omegaPlusSite_def, omegaPlusSite_def,
      swapCoord_left, swapCoord_right, hrew (η x) (η y), hrew (η y) (η x)]
    cases η x <;> cases η y <;>
      simp only [siteBernoulliWeight, ↓reduceIte, Bool.false_eq_true, abs_le] <;>
      constructor <;>
      linarith [le_abs_self (u x - u y), neg_le_abs (u x - u y), abs_nonneg (u x - u y)]
  · rw [omegaPlusSite_def, omegaPlusSite_def, omegaPlusSite_def, omegaPlusSite_def,
      swapCoord_left, swapCoord_right, hrew (η x) (η y), hrew (η y) (η x)]
    cases η x <;> cases η y <;>
      simp only [siteBernoulliWeight, ↓reduceIte, Bool.false_eq_true, abs_le] <;>
      constructor <;> linarith [(hu x).1, (hu x).2, (hu y).1, (hu y).2]

/-- Two-site inhomogeneous Bernoulli exchange integration by parts for `omegaSite`. -/
theorem integral_mul_omegaSite_sub_le (x y : Fin d → ZMod N)
    {ε : ℝ} (hε : 0 < ε) {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    {h : ((Fin d → ZMod N) → Bool) → ℝ} (hinv : ∀ η, h (swapCoord x y η) = h η)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η) {α' : ℝ} (hα' : 0 < α') :
    ∫ η, h η * (omegaSite u x η - omegaSite u y η) * f η ∂bernoulliProdProfile u ≤
      (α' / 2) * ∫ η, (Real.sqrt (f (swapCoord x y η)) - Real.sqrt (f η)) ^ 2
          ∂bernoulliProdProfile u +
        (1 / (2 * ε ^ 4 * α')) * ∫ η, h η ^ 2 * f η ∂bernoulliProdProfile u +
        (|u x - u y| / ε ^ 2) * ∫ η, |h η| * f η ∂bernoulliProdProfile u := by
  have hrew : ∀ (b₁ b₂ : Bool), siteBernoulliWeight u x b₁ * siteBernoulliWeight u y b₂ *
        ((occInd b₁ - u x) / bernoulliVar (u x) - (occInd b₂ - u y) / bernoulliVar (u y)) =
      (if b₁ then 1 else -1) * siteBernoulliWeight u y b₂ -
        siteBernoulliWeight u x b₁ * (if b₂ then 1 else -1) := fun b₁ b₂ ↦ by
    rw [← siteWeight_mul_omega_val (hε.trans_le (hu x).1).ne'
      (sub_pos.mpr (by linarith [(hu x).2, hε])).ne' b₁,
      ← siteWeight_mul_omega_val (hε.trans_le (hu y).1).ne'
      (sub_pos.mpr (by linarith [(hu y).2, hε])).ne' b₂]; ring
  refine integral_mul_twoSite_exchange_aux x y hε hu
    (fun hxy _ ↦ by subst hxy; ring) (fun _ η ↦ ?_) (fun _ η ↦ ?_) hinv hf0 hα'
  · rw [omegaSite_def, omegaSite_def, omegaSite_def, omegaSite_def,
      swapCoord_left, swapCoord_right, hrew (η x) (η y), hrew (η y) (η x)]
    cases η x <;> cases η y <;>
      simp only [siteBernoulliWeight, ↓reduceIte, Bool.false_eq_true, abs_le] <;>
      constructor <;> linarith [le_abs_self (u x - u y), neg_le_abs (u x - u y)]
  · rw [omegaSite_def, omegaSite_def, omegaSite_def, omegaSite_def,
      swapCoord_left, swapCoord_right, hrew (η x) (η y), hrew (η y) (η x)]
    cases η x <;> cases η y <;>
      simp only [siteBernoulliWeight, ↓reduceIte, Bool.false_eq_true, abs_le] <;>
      constructor <;> linarith

end TwoSiteExchange

/-! ### 2. One-dimensional moving-particle estimate along coordinate `0` -/

section MovingParticle

private def coordZeroSite {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) (q : ℕ) : Fin d → ZMod N :=
  i + intToTorus ((q : ℤ) • latticeBasis (0 : Fin d))
private lemma coordZeroSite_zero {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) :
    coordZeroSite i 0 = i := by simp [coordZeroSite]
private lemma coordZeroSite_succ {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) (q : ℕ) :
    coordZeroSite i (q + 1) = coordZeroSite i q + Pi.single (0 : Fin d) 1 := by
  ext m; simp only [coordZeroSite, Pi.add_apply, intToTorus_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, Int.cast_add, latticeBasis_apply,
    Pi.single_apply, add_assoc]; split_ifs <;> simp

private lemma abs_sub_coordZeroSite_le {d N : ℕ} [NeZero d] [NeZero N]
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (m : ℕ) :
    |u (coordZeroSite i m) - u i| ≤ (m : ℝ) * discreteGradSup u := by
  induction m with
  | zero => simp [coordZeroSite_zero]
  | succ m ih =>
    rw [show u (coordZeroSite i (m + 1)) - u i =
        (u (coordZeroSite i m + Pi.single 0 1) - u (coordZeroSite i m)) +
          (u (coordZeroSite i m) - u i) by rw [coordZeroSite_succ]; ring,
      Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans <|
      (add_le_add (abs_sub_le_discreteGradSup u (coordZeroSite i m) 0) ih).trans_eq (by ring)

/-- Telescoping bound along coordinate $0$: shifting $i$ by $m e_0$ changes $u$ by at most
$m \|\nabla u\|_\infty$. -/
theorem abs_sub_intToTorus_smul_latticeBasis_le {d N : ℕ} [NeZero d] [NeZero N]
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (m : ℕ) :
    |u (i + intToTorus ((m : ℤ) • latticeBasis (0 : Fin d))) - u i| ≤
      (m : ℝ) * discreteGradSup u :=
  abs_sub_coordZeroSite_le u i m

private lemma coordZeroSite_ne_of_lt {d N a b : ℕ} [NeZero d] (hab : a < b) (hbN : b < N)
    (i : Fin d → ZMod N) : coordZeroSite i a ≠ coordZeroSite i b := by
  intro heq; have h0 := congrFun heq (0 : Fin d)
  simp only [coordZeroSite, Pi.add_apply, intToTorus_apply, Pi.smul_apply, smul_eq_mul,
    latticeBasis_self, mul_one, Int.cast_natCast] at h0
  have h1 : (a : ZMod N) + ((b - a : ℕ) : ZMod N) = (b : ZMod N) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hab.le]
  rw [← add_left_cancel h0] at h1
  have hval := congrArg ZMod.val (show ((b - a : ℕ) : ZMod N) = 0 by
    simpa using add_left_cancel (h1.trans (add_zero _).symm))
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private noncomputable def applyAdjSteps {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) :
    List ℕ → ((Fin d → ZMod N) → Bool) → ((Fin d → ZMod N) → Bool)
  | [], η => η
  | q :: qs, η => swapCoord (coordZeroSite i q) (coordZeroSite i q + Pi.single (0 : Fin d) 1)
      (applyAdjSteps i qs η)
private lemma applyAdjSteps_append {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) (qs₁ qs₂ : List ℕ)
    (η : (Fin d → ZMod N) → Bool) :
    applyAdjSteps i (qs₁ ++ qs₂) η = applyAdjSteps i qs₁ (applyAdjSteps i qs₂ η) := by
  induction qs₁ with | nil => rfl | cons _ _ ih => simp [applyAdjSteps, ih]
private lemma applyAdjSteps_bijective {d N : ℕ} [NeZero d] (i : Fin d → ZMod N) (qs : List ℕ) :
    Function.Bijective (applyAdjSteps (d := d) (N := N) i qs) := by
  induction qs with
  | nil => exact Function.bijective_id
  | cons q _ ih =>
    have hinv : Function.Involutive
        (swapCoord (coordZeroSite i q) (coordZeroSite i q + Pi.single (0 : Fin d) 1)) :=
      swapCoord_swapCoord _ _
    exact hinv.bijective.comp ih

private noncomputable def adjStepEnergy {d N : ℕ} [NeZero d] (i : Fin d → ZMod N)
    (g : ((Fin d → ZMod N) → Bool) → ℝ) : List ℕ → ((Fin d → ZMod N) → Bool) → ℝ
  | [], _ => 0
  | q :: qs, η =>
      (g (applyAdjSteps i (q :: qs) η) - g (applyAdjSteps i qs η)) ^ 2 + adjStepEnergy i g qs η
private lemma adjStepEnergy_nonneg {d N : ℕ} [NeZero d] (i : Fin d → ZMod N)
    (g : ((Fin d → ZMod N) → Bool) → ℝ) (qs : List ℕ) (η : (Fin d → ZMod N) → Bool) :
    0 ≤ adjStepEnergy i g qs η := by
  induction qs with | nil => exact le_rfl | cons _ _ ih => exact add_nonneg (sq_nonneg _) ih
private lemma sq_sub_applyAdjSteps_le {d N : ℕ} [NeZero d] (i : Fin d → ZMod N)
    (g : ((Fin d → ZMod N) → Bool) → ℝ) (qs : List ℕ) (η : (Fin d → ZMod N) → Bool) :
    (g (applyAdjSteps i qs η) - g η) ^ 2 ≤ (qs.length : ℝ) * adjStepEnergy i g qs η := by
  induction qs with
  | nil => simp [applyAdjSteps, adjStepEnergy]
  | cons q qs ih =>
    set a := g (applyAdjSteps i (q :: qs) η) - g (applyAdjSteps i qs η)
    set b := g (applyAdjSteps i qs η) - g η; set B := adjStepEnergy i g qs η
    have hB0 : 0 ≤ B := adjStepEnergy_nonneg i g qs η
    rw [show g (applyAdjSteps i (q :: qs) η) - g η = a + b by ring]
    change (a + b) ^ 2 ≤ ((qs.length + 1 : ℕ) : ℝ) * (a ^ 2 + B); push_cast
    rcases eq_or_ne qs.length 0 with h0 | hne
    · rw [h0, Nat.cast_zero, zero_mul] at ih
      rw [h0, Nat.cast_zero, sq_eq_zero_iff.mp (le_antisymm ih (sq_nonneg b))]; nlinarith
    · have hn : 0 < (qs.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hprod : 0 ≤ ((qs.length : ℝ) + 1) * ((qs.length : ℝ) * B - b ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg ((qs.length : ℝ) * a - b)]) hn

private def swapStepList : ℕ → List ℕ
  | 0 => [] | 1 => [0] | m + 2 => (m + 1) :: (swapStepList (m + 1) ++ [m + 1])
private lemma length_swapStepList_le (m : ℕ) : (swapStepList m).length ≤ 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      change ((m' + 1) :: (swapStepList (m' + 1) ++ [m' + 1])).length ≤ 2 * (m' + 2)
      simp only [List.length_cons, List.length_append, List.length_nil]; omega

private lemma swapCoord_conj {Λ : Type*} {a b c : Λ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (η : Λ → Bool) : swapCoord b c (swapCoord a b (swapCoord b c η)) = swapCoord a c η := by
  ext z; by_cases hza : z = a
  · subst hza; rw [swapCoord_of_ne _ hab hac, swapCoord_left, swapCoord_left, swapCoord_left]
  · by_cases hzb : z = b
    · subst hzb; rw [swapCoord_left, swapCoord_of_ne _ hac.symm hbc.symm, swapCoord_right,
        swapCoord_of_ne _ hab.symm hbc]
    · by_cases hzc : z = c
      · subst hzc; rw [swapCoord_right, swapCoord_right, swapCoord_of_ne _ hab hac, swapCoord_right]
      · rw [swapCoord_of_ne _ hzb hzc, swapCoord_of_ne _ hza hzb, swapCoord_of_ne _ hzb hzc,
          swapCoord_of_ne _ hza hzc]

private lemma applyAdjSteps_swapStepList {d N m : ℕ} [NeZero d] (hmN : m < N) :
    ∀ (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool),
      applyAdjSteps i (swapStepList m) η = swapCoord i (coordZeroSite i m) η := by
  induction m with
  | zero => intro i η; simp [swapStepList, applyAdjSteps, coordZeroSite_zero]
  | succ m ih =>
    intro i η; cases m with
    | zero => simp only [swapStepList, applyAdjSteps]; rw [← coordZeroSite_succ, coordZeroSite_zero]
    | succ m' =>
      have hm1 : m' + 1 < N := Nat.lt_of_succ_lt hmN
      change swapCoord (coordZeroSite i (m' + 1)) (coordZeroSite i (m' + 1) + Pi.single 0 1)
          (applyAdjSteps i (swapStepList (m' + 1) ++ [m' + 1]) η) =
        swapCoord i (coordZeroSite i (m' + 2)) η
      rw [applyAdjSteps_append, ih hm1 i (applyAdjSteps i [m' + 1] η)]
      simp only [applyAdjSteps, ← coordZeroSite_succ]
      have hab : i ≠ coordZeroSite i (m' + 1) := by
        simpa [coordZeroSite_zero] using coordZeroSite_ne_of_lt (Nat.succ_pos m') hm1 i
      have hac : i ≠ coordZeroSite i (m' + 2) := by
        simpa [coordZeroSite_zero] using coordZeroSite_ne_of_lt (Nat.succ_pos (m' + 1)) hmN i
      exact swapCoord_conj hab hac (coordZeroSite_ne_of_lt (Nat.lt_succ_self _) hmN i) η

variable {d N : ℕ} [NeZero d] [NeZero N]

omit [NeZero d] in
private lemma singleton_le_exp_mul_swapCoord {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (a : Fin d → ZMod N) (k : Fin d) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {η} ≤
      Real.exp (discreteGradSup u / ε ^ 2) *
        (bernoulliProdProfile u).real {swapCoord a (a + Pi.single k 1) η} := by
  set b := a + Pi.single k 1
  by_cases hab : a = b
  · rw [← hab, swapCoord_self]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.one_le_exp (div_nonneg (discreteGradSup_nonneg u) (sq_nonneg ε))) measureReal_nonneg)
  · set ξ := swapCoord a b η
    rw [show η = swapCoord a b ξ from (swapCoord_swapCoord a b η).symm,
      bernoulliProdProfile_eq_twoSiteRestWeight hε hu hab (swapCoord a b ξ),
      bernoulliProdProfile_eq_twoSiteRestWeight hε hu hab ξ,
      swapCoord_left, swapCoord_right, twoSiteRestWeight_swapCoord, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (twoSiteRestWeight_nonneg hε hu a b ξ)
    have hpos : 0 < siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b) :=
      mul_pos (hε.trans_le (siteBernoulliWeight_ge hu a (ξ a)))
        (hε.trans_le (siteBernoulliWeight_ge hu b (ξ b)))
    have hε2 : ε ^ 2 ≤ siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b) := by
      rw [sq]; exact mul_le_mul (siteBernoulliWeight_ge hu a (ξ a))
        (siteBernoulliWeight_ge hu b (ξ b)) hε.le (siteBernoulliWeight_nonneg hε hu a (ξ a))
    have hdiff : siteBernoulliWeight u a (ξ b) * siteBernoulliWeight u b (ξ a) -
        siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b) ≤ |u b - u a| := by
      cases ξ a <;> cases ξ b <;>
        simp only [siteBernoulliWeight, ↓reduceIte, Bool.false_eq_true] <;>
        linarith [le_abs_self (u b - u a), neg_le_abs (u b - u a), abs_nonneg (u b - u a)]
    refine (div_le_iff₀ hpos).mp ?_
    rw [show siteBernoulliWeight u a (ξ b) * siteBernoulliWeight u b (ξ a) /
        (siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b)) =
        1 + (siteBernoulliWeight u a (ξ b) * siteBernoulliWeight u b (ξ a) -
          siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b)) /
          (siteBernoulliWeight u a (ξ a) * siteBernoulliWeight u b (ξ b)) by
      rw [sub_div, div_self hpos.ne']; ring]
    have hdiv_le := (div_le_div_of_nonneg_right hdiff hpos.le).trans
      ((div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hε) hε2).trans
        (div_le_div_of_nonneg_right (abs_sub_le_discreteGradSup u a k) (sq_nonneg ε)))
    linarith [Real.add_one_le_exp (discreteGradSup u / ε ^ 2)]

private lemma singleton_le_exp_mul_applyAdjSteps {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (i : Fin d → ZMod N) (qs : List ℕ) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {η} ≤
      Real.exp ((qs.length : ℝ) * (discreteGradSup u / ε ^ 2)) *
        (bernoulliProdProfile u).real {applyAdjSteps i qs η} := by
  induction qs with
  | nil => simp [applyAdjSteps]
  | cons q qs ih =>
    refine (ih.trans (mul_le_mul_of_nonneg_left (singleton_le_exp_mul_swapCoord hε hu
      (coordZeroSite i q) 0 (applyAdjSteps i qs η)) (Real.exp_nonneg _))).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; simp [add_mul]

private lemma sum_integral_adjStepEnergy_le {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (g : ((Fin d → ZMod N) → Bool) → ℝ) (qs : List ℕ) :
    ∑ i : Fin d → ZMod N, ∫ η, adjStepEnergy i g qs η ∂bernoulliProdProfile u ≤
      (qs.length : ℝ) * Real.exp ((qs.length : ℝ) * (discreteGradSup u / ε ^ 2)) *
        ∫ η, rateCarreDuChamp kawasakiRate g η ∂bernoulliProdProfile u := by
  set ν := bernoulliProdProfile u; set D := discreteGradSup u / ε ^ 2
  have hD0 : 0 ≤ D := div_nonneg (discreteGradSup_nonneg u) (sq_nonneg ε)
  have hK_nn : 0 ≤ ∫ η, rateCarreDuChamp kawasakiRate g η ∂ν :=
    integral_nonneg fun η ↦ rateCarreDuChamp_nonneg hasNonnegOffDiag_kawasakiRate g η
  induction qs with
  | nil => simp [adjStepEnergy]
  | cons q qs ih =>
    have hhead : ∑ i : Fin d → ZMod N,
        ∫ η, (g (applyAdjSteps i (q :: qs) η) - g (applyAdjSteps i qs η)) ^ 2 ∂ν ≤
        Real.exp ((qs.length : ℝ) * D) * ∫ η, rateCarreDuChamp kawasakiRate g η ∂ν := by
      have hpt : ∀ i : Fin d → ZMod N,
          ∫ η, (g (applyAdjSteps i (q :: qs) η) - g (applyAdjSteps i qs η)) ^ 2 ∂ν ≤
            Real.exp ((qs.length : ℝ) * D) * ∫ ξ, (g (swapCoord (coordZeroSite i q)
              (coordZeroSite i q + Pi.single (0 : Fin d) 1) ξ) - g ξ) ^ 2 ∂ν := fun i ↦ by
        rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
          Finset.mul_sum]; simp only [smul_eq_mul, applyAdjSteps]
        refine (Finset.sum_le_sum fun η _ ↦ ?_).trans_eq (Fintype.sum_bijective
          (applyAdjSteps i qs) (applyAdjSteps_bijective i qs) _ _ fun _ ↦ rfl)
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (singleton_le_exp_mul_applyAdjSteps hε hu i qs η) (sq_nonneg _)
      have hshift : ∑ i : Fin d → ZMod N, ∫ ξ, (g (swapCoord (coordZeroSite i q)
            (coordZeroSite i q + Pi.single (0 : Fin d) 1) ξ) - g ξ) ^ 2 ∂ν =
          ∑ j : Fin d → ZMod N, ∫ ξ, (g (swapCoord j (j + Pi.single 0 1) ξ) - g ξ) ^ 2 ∂ν :=
        Fintype.sum_equiv (Equiv.addRight (intToTorus ((q : ℤ) • latticeBasis (0 : Fin d))))
          _ _ fun _ ↦ rfl
      have hle_kaw : ∑ j : Fin d → ZMod N,
          ∫ ξ, (g (swapCoord j (j + Pi.single (0 : Fin d) 1) ξ) - g ξ) ^ 2 ∂ν ≤
          ∫ ξ, rateCarreDuChamp kawasakiRate g ξ ∂ν := by
        rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun ξ ↦ ?_
        rw [rateCarreDuChamp_kawasakiRate]; refine Finset.sum_le_sum fun j _ ↦ ?_
        let Fk (k : Fin d) : ℝ := (g (swapCoord j (j + Pi.single k 1) ξ) - g ξ) ^ 2
        exact Finset.single_le_sum (f := Fk) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin d))
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
      rw [← Finset.mul_sum, hshift]; exact mul_le_mul_of_nonneg_left hle_kaw (Real.exp_nonneg _)
    rw [show ∑ i : Fin d → ZMod N, ∫ η, adjStepEnergy i g (q :: qs) η ∂ν =
        (∑ i : Fin d → ZMod N, ∫ η, (g (applyAdjSteps i (q :: qs) η) -
          g (applyAdjSteps i qs η)) ^ 2 ∂ν) +
        ∑ i : Fin d → ZMod N, ∫ η, adjStepEnergy i g qs η ∂ν by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_add Integrable.of_finite Integrable.of_finite]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact ((add_le_add hhead ih).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) hK_nn)

/-- One-dimensional moving-particle estimate along coordinate $0$: for any shift $0 \le m < N$,
bounding the torus sum of $L^2(\nu_u)$ differences under swapping $i$ and $i + m e_0$ by
$4 m^2 \exp(2 m \|\nabla u\|_\infty / \varepsilon^2)$ times the Kawasaki carré du champ. -/
theorem sum_integral_sq_sub_swapCoord_shift_le {m : ℕ} (hmN : m < N)
    {ε : ℝ} (hε : 0 < ε) {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (g : ((Fin d → ZMod N) → Bool) → ℝ) :
    ∑ i : Fin d → ZMod N,
        ∫ η, (g (swapCoord i (i + intToTorus ((m : ℤ) • latticeBasis (0 : Fin d))) η) - g η) ^ 2
          ∂bernoulliProdProfile u ≤
      4 * (m : ℝ) ^ 2 * Real.exp (2 * (m : ℝ) * discreteGradSup u / ε ^ 2) *
        ∫ η, rateCarreDuChamp kawasakiRate g η ∂bernoulliProdProfile u := by
  set qs := swapStepList m
  have hlen : (qs.length : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast length_swapStepList_le m
  have hlen2 : (qs.length : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) qs.length]
  simp_rw [show ∀ (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool),
      swapCoord i (i + intToTorus ((m : ℤ) • latticeBasis (0 : Fin d))) η = applyAdjSteps i qs η
    from fun i η ↦ (applyAdjSteps_swapStepList hmN i η).symm]
  have hpt : ∀ i : Fin d → ZMod N,
      ∫ η, (g (applyAdjSteps i qs η) - g η) ^ 2 ∂bernoulliProdProfile u ≤
        (qs.length : ℝ) * ∫ η, adjStepEnergy i g qs η ∂bernoulliProdProfile u := fun i ↦ by
    rw [← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite (sq_sub_applyAdjSteps_le i g qs)
  have hD0 : 0 ≤ discreteGradSup u / ε ^ 2 := div_nonneg (discreteGradSup_nonneg u) (sq_nonneg ε)
  have hK_nn : 0 ≤ ∫ η, rateCarreDuChamp kawasakiRate g η ∂bernoulliProdProfile u :=
    integral_nonneg fun η ↦ rateCarreDuChamp_nonneg hasNonnegOffDiag_kawasakiRate g η
  refine ((Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hlen2
      (Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right hlen hD0).trans_eq (by ring))
      (Real.exp_nonneg _) (by positivity)) hK_nn)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_integral_adjStepEnergy_le hε hu g qs)
    (Nat.cast_nonneg _)).trans_eq (by ring)

end MovingParticle

/-! ### 3. Torus flow-divergence summation identity and Lemma 4.7 (`\label{lem:diff}`) -/

section FlowDivergenceAndLemmaDiff

/-- Discrete torus summation by parts via `smoothedLatticeFlow`: for $\ell \ge 1$, the difference
between $\sum_i \phi(i)\psi(i)$ and its `boxUniformConv` average decomposes along nearest-neighbor
bonds weighted by $\Phi_\ell = \Psi_\ell + \Psi_\ell * p_\ell$. -/
theorem sum_mul_sub_boxUniformConv_eq_smoothedLatticeFlow {d N ℓ : ℕ} [NeZero N] (hℓ : 1 ≤ ℓ)
    (ϕ ψ : (Fin d → ZMod N) → ℝ) :
    ∑ i : Fin d → ZMod N,
        (ϕ i * ψ i - ∑ z ∈ latticeBlock d (2 * ℓ - 1),
          ϕ i * ψ (i + intToTorus z) * boxUniformConv d ℓ z) =
      ∑ k : Fin d, ∑ m : Fin d → ZMod N,
        (∑ z ∈ latticeBlock d (2 * ℓ - 1),
          ϕ (m - intToTorus z) * smoothedLatticeFlow d ℓ z (z + latticeBasis k)) *
          (ψ m - ψ (m + Pi.single k 1)) := by
  classical
  set B := latticeBlock d (2 * ℓ - 1)
  have h0B : (0 : Fin d → ℤ) ∈ B := zero_mem_latticeBlock (by omega)
  have hibp_dir : ∀ (i : Fin d → ZMod N) (k : Fin d),
      ∑ z ∈ B, ψ (i + intToTorus z) * (smoothedLatticeFlow d ℓ z (z + latticeBasis k) -
          smoothedLatticeFlow d ℓ (z - latticeBasis k) z) =
        ∑ z ∈ B, smoothedLatticeFlow d ℓ z (z + latticeBasis k) *
          (ψ (i + intToTorus z) - ψ (i + intToTorus z + Pi.single k 1)) := fun i k ↦ by
    let B' := B.filter fun w ↦ w + latticeBasis k ∈ B
    have hshift_sub :
        ∑ z ∈ B, ψ (i + intToTorus z) * smoothedLatticeFlow d ℓ (z - latticeBasis k) z =
          ∑ w ∈ B', smoothedLatticeFlow d ℓ w (w + latticeBasis k) *
            ψ (i + intToTorus w + Pi.single k 1) := by
      have himg_sub : B'.image (fun w ↦ w + latticeBasis k) ⊆ B := fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.mp hw).2
      rw [← Finset.sum_subset himg_sub]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [add_sub_cancel_right, intToTorus_add, intToTorus_latticeBasis, add_assoc, mul_comm]
      · intro z hzB hznot
        have hnotB : z - latticeBasis k ∉ B := fun hmem ↦ hznot (Finset.mem_image.mpr
          ⟨z - latticeBasis k, Finset.mem_filter.mpr ⟨hmem, by simpa using hzB⟩,
            sub_add_cancel _ _⟩)
        have hzero := smoothedLatticeFlow_eq_zero_of_not_mem (d := d) (ℓ := ℓ)
          (x := z - latticeBasis k) (k := k) (fun h ↦ hnotB h.1)
        rw [sub_add_cancel] at hzero; rw [hzero, mul_zero]
    have hfilt : ∑ w ∈ B, smoothedLatticeFlow d ℓ w (w + latticeBasis k) *
          ψ (i + intToTorus w + Pi.single k 1) =
        ∑ w ∈ B', smoothedLatticeFlow d ℓ w (w + latticeBasis k) *
          ψ (i + intToTorus w + Pi.single k 1) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w hwB hwnot ↦ ?_
      have hnot : w + latticeBasis k ∉ B := fun h ↦ hwnot (Finset.mem_filter.mpr ⟨hwB, h⟩)
      rw [smoothedLatticeFlow_eq_zero_of_not_mem (fun h ↦ hnot h.2), zero_mul]
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift_sub, ← hfilt]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlhs_i : ∀ i : Fin d → ZMod N,
      ϕ i * ψ i - ∑ z ∈ B, ϕ i * ψ (i + intToTorus z) * boxUniformConv d ℓ z =
        ∑ k : Fin d, ∑ z ∈ B, ϕ i * smoothedLatticeFlow d ℓ z (z + latticeBasis k) *
          (ψ (i + intToTorus z) - ψ (i + intToTorus z + Pi.single k 1)) := fun i ↦ by
    rw [show ϕ i * ψ i - ∑ z ∈ B, ϕ i * ψ (i + intToTorus z) * boxUniformConv d ℓ z =
        ϕ i * ∑ z ∈ B, ψ (i + intToTorus z) * flowDiv (smoothedLatticeFlow d ℓ) z by
      simp_rw [flowDiv_smoothedLatticeFlow hℓ, mul_sub]; rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      · rw [Finset.sum_eq_single 0]; · simp
        · intro _ _ hz0; simp [hz0]
        · intro h; exact absurd h0B h
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [flowDiv_def, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, hibp_dir i k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hlhs_i]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦
    Fintype.sum_equiv (Equiv.subRight (intToTorus (N := N) z)) _ _ fun _ ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel, mul_assoc]

/-- Any observable with cylinder support $S$ is invariant under `swapCoord a b` whenever
$a \notin S$ and $b \notin S$. -/
theorem hasCylinderSupport_swapCoord_eq {Λ : Type*} {S : Finset Λ}
    {g : (Λ → Bool) → ℝ} (hcs : HasCylinderSupport S g) {a b : Λ}
    (ha : a ∉ S) (hb : b ∉ S) (η : Λ → Bool) : g (swapCoord a b η) = g η :=
  hcs fun _ hz ↦ swapCoord_of_ne η (fun h ↦ ha (h ▸ hz)) (fun h ↦ hb (h ▸ hz))
private lemma torusBall_sub_subset {d N R S₀ : ℕ} [NeZero N] (i s : Fin d → ZMod N)
    (hs : ∀ m : Fin d, (s m).valMinAbs.natAbs ≤ S₀) :
    torusBall (i - s) R ⊆ torusBall i (R + S₀) := fun x hx ↦ by
  rw [mem_torusBall] at hx ⊢; intro m
  rw [show (x - i) m = (x - (i - s)) m + (-s m) by simp only [Pi.sub_apply]; ring]
  have htri :=
    (ZMod.natAbs_valMinAbs_add_le ((x - (i - s)) m) (-s m)).trans (Int.natAbs_add_le _ _)
  rw [ZMod.natAbs_valMinAbs_neg] at htri; exact htri.trans (Nat.add_le_add (hx m) (hs m))

/-- Shifted flow-divergence master bound: controls the difference between a torus bilinear sum
$\sum_i \xi_i \psi_{i + s}$ and its `boxUniformConv` average via `smoothedLatticeFlow`, two-site
Bernoulli exchange IBP on $\psi$, and chromatic sub-Gaussian square concentration on $\xi$. -/
theorem exists_integral_shifted_flow_diff_le (d : ℕ) [NeZero d] :
    ∃ C_d > 0, ∀ {N ℓ R : ℕ} [NeZero N] (_ : 1 ≤ ℓ) (_ : R ≤ ℓ) (_ : 2 * R + 2 * ℓ ≤ N)
      (s : Fin d → ZMod N) {ε C₀ δ : ℝ} (_ : 0 < ε) (_ : 0 < C₀) (_ : 0 < δ)
      {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
      {ξ : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ} {cξ : ℝ≥0} (_ : 0 < cξ)
      (_ : ∀ i, HasCylinderSupport (torusBall i R) (ξ i))
      (_ : ∀ i, HasSubgaussianMGF (ξ i) cξ (bernoulliProdProfile u))
      (_ : ∀ (m : Fin d → ZMod N) (k : Fin d), ∀ z ∈ latticeBlock d (2 * ℓ - 1), ∀ η,
        ξ (m - s - intToTorus z) (swapCoord m (m + Pi.single k 1) η) =
          ξ (m - s - intToTorus z) η)
      {ψ : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ}
      {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1)
      (_ : ∀ (m : Fin d → ZMod N) (k : Fin d) (h : ((Fin d → ZMod N) → Bool) → ℝ),
        (∀ η, h (swapCoord m (m + Pi.single k 1) η) = h η) → ∀ {α' : ℝ}, 0 < α' →
        ∫ η, h η * (ψ m η - ψ (m + Pi.single k 1) η) * f η ∂bernoulliProdProfile u ≤
          (α' / 2) * ∫ η, (Real.sqrt (f (swapCoord m (m + Pi.single k 1) η)) -
              Real.sqrt (f η)) ^ 2 ∂bernoulliProdProfile u +
            (1 / (2 * ε ^ 4 * α')) * ∫ η, h η ^ 2 * f η ∂bernoulliProdProfile u +
            (|u m - u (m + Pi.single k 1)| / ε ^ 2) * ∫ η, |h η| * f η ∂bernoulliProdProfile u),
      ∫ η, (∑ i : Fin d → ZMod N,
          (ξ i η * ψ (i + s) η - ∑ z ∈ latticeBlock d (2 * ℓ - 1),
            ξ i η * ψ (i + s + intToTorus z) η * boxUniformConv d ℓ z)) * f η
          ∂bernoulliProdProfile u ≤
        δ * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
              ∂bernoulliProdProfile u +
          C_d * (1 / (ε ^ 4 * δ) + C₀ / ε ^ 2) * (cξ : ℝ) *
            ((max 1 R : ℕ) : ℝ) ^ d * (jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ)) *
            ((InformationTheory.klDiv
              ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
              (bernoulliProdProfile u)).toReal + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
  rcases exists_smoothedLatticeFlow_l2_bound d with ⟨Cf, hCf_pos, hCf⟩
  refine ⟨4 * (d : ℝ) * (42 : ℝ) ^ d * Cf, by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity, ?_⟩
  intro N ℓ R _ hℓ hRℓ hRN s ε C₀ δ hε hC₀ hδ u hu hgrad ξ cξ hcξ hcs_ξ hsg_ξ hinv ψ f hf0 hf1
    hψ_ibp
  set ν := bernoulliProdProfile u; set B := latticeBlock d (2 * ℓ - 1)
  let hcoeff : Fin d → (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun k m η ↦ ∑ z ∈ B, ξ (m - s - intToTorus z) η * smoothedLatticeFlow d ℓ z (z + latticeBasis k)
  have hflow_id : ∀ η, (∑ i : Fin d → ZMod N, (ξ i η * ψ (i + s) η -
        ∑ z ∈ B, ξ i η * ψ (i + s + intToTorus z) η * boxUniformConv d ℓ z)) =
      ∑ k : Fin d, ∑ m : Fin d → ZMod N, hcoeff k m η * (ψ m η - ψ (m + Pi.single k 1) η) :=
    fun η ↦ by
      have h1 := sum_mul_sub_boxUniformConv_eq_smoothedLatticeFlow hℓ
        (fun m ↦ ξ (m - s) η) (fun m ↦ ψ m η)
      rw [← Fintype.sum_equiv (Equiv.subRight s)
        (fun m ↦ ξ (m - s) η * ψ m η - ∑ z ∈ B, ξ (m - s) η * ψ (m + intToTorus z) η *
          boxUniformConv d ℓ z)
        (fun i ↦ ξ i η * ψ (i + s) η - ∑ z ∈ B, ξ i η * ψ (i + s + intToTorus z) η *
          boxUniformConv d ℓ z) fun _ ↦ by simp only [Equiv.subRight_apply, sub_add_cancel], h1]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_right_comm]
  rw [show ∫ η, (∑ i : Fin d → ZMod N, (ξ i η * ψ (i + s) η -
        ∑ z ∈ B, ξ i η * ψ (i + s + intToTorus z) η * boxUniformConv d ℓ z)) * f η ∂ν =
      ∑ k : Fin d, ∑ m : Fin d → ZMod N,
        ∫ η, hcoeff k m η * (ψ m η - ψ (m + Pi.single k 1) η) * f η ∂ν by
    simp_rw [hflow_id, Finset.sum_mul]; rw [integral_finsetSum Finset.univ fun _ _ ↦
      Integrable.of_finite]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_finsetSum Finset.univ fun _ _ ↦
      Integrable.of_finite]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let α' : ℝ := 2 * δ * (N : ℝ) ^ 2; have hα' : 0 < α' := by positivity
  have hstep_km : ∀ (k : Fin d) (m : Fin d → ZMod N),
      ∫ η, hcoeff k m η * (ψ m η - ψ (m + Pi.single k 1) η) * f η ∂ν ≤
        δ * (N : ℝ) ^ 2 * ∫ η, (Real.sqrt (f (swapCoord m (m + Pi.single k 1) η)) -
            Real.sqrt (f η)) ^ 2 ∂ν +
          (1 / (4 * ε ^ 4 * δ * (N : ℝ) ^ 2) + C₀ / (2 * ε ^ 2 * (N : ℝ))) *
            ∫ η, hcoeff k m η ^ 2 * f η ∂ν + (C₀ / (2 * ε ^ 2 * (N : ℝ))) := fun k m ↦ by
    have hibp := hψ_ibp m k (hcoeff k m)
      (fun η ↦ Finset.sum_congr rfl fun z hz ↦ by rw [hinv m k z hz η]) hα'
    have hgrad_mk : |u m - u (m + Pi.single k 1)| ≤ C₀ / (N : ℝ) := by
      rw [abs_sub_comm]; exact (abs_sub_le_discreteGradSup u m k).trans hgrad
    have habs_le : ∫ η, |hcoeff k m η| * f η ∂ν ≤
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ η, hcoeff k m η ^ 2 * f η ∂ν := by
      have hpt : ∀ η, |hcoeff k m η| * f η ≤
          (1 / 2 : ℝ) * f η + (1 / 2 : ℝ) * (hcoeff k m η ^ 2 * f η) := fun η ↦ by
        have h1 : |hcoeff k m η| ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * hcoeff k m η ^ 2 := by
          nlinarith [sq_nonneg (|hcoeff k m η| - 1), sq_abs (hcoeff k m η)]
        exact (mul_le_mul_of_nonneg_right h1 (hf0 η)).trans_eq (by ring)
      exact (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq (by
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_const_mul, hf1, mul_one])
    have h1 : |u m - u (m + Pi.single k 1)| / ε ^ 2 ≤ C₀ / (ε ^ 2 * (N : ℝ)) :=
      (div_le_div_of_nonneg_right hgrad_mk (sq_nonneg ε)).trans_eq (by ring)
    have hrest := (mul_le_mul h1 habs_le
      (integral_nonneg fun η ↦ mul_nonneg (abs_nonneg _) (hf0 η)) (by positivity)).trans_eq
      (show C₀ / (ε ^ 2 * (N : ℝ)) * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ η, hcoeff k m η ^ 2 * f η ∂ν) =
        C₀ / (2 * ε ^ 2 * (N : ℝ)) + C₀ / (2 * ε ^ 2 * (N : ℝ)) * ∫ η, hcoeff k m η ^ 2 * f η ∂ν
        by ring)
    rw [show α' / 2 = δ * (N : ℝ) ^ 2 by dsimp [α']; ring,
      show 1 / (2 * ε ^ 4 * α') = 1 / (4 * ε ^ 4 * δ * (N : ℝ) ^ 2) by dsimp [α']; ring] at hibp
    linarith
  have hsum_kaw : ∑ k : Fin d, ∑ m : Fin d → ZMod N,
        ∫ η, (Real.sqrt (f (swapCoord m (m + Pi.single k 1) η)) - Real.sqrt (f η)) ^ 2 ∂ν =
      ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν := by
    rw [Finset.sum_comm]
    simp_rw [fun m ↦ (integral_finsetSum Finset.univ (μ := ν)
      (f := fun (k : Fin d) η ↦ (Real.sqrt (f (swapCoord m (m + Pi.single k 1) η)) -
        Real.sqrt (f η)) ^ 2) fun _ _ ↦ Integrable.of_finite).symm]
    rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
      (rateCarreDuChamp_kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η).symm)
  have hsum_const : ∑ _k : Fin d, ∑ _m : Fin d → ZMod N, (C₀ / (2 * ε ^ 2 * (N : ℝ))) =
      ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      ZMod.card, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    have hpow : (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) := by
      cases d with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ _ => rw [Nat.add_sub_cancel, pow_succ']
    rw [hpow]; field_simp [hN_pos.ne', hε.ne']
  set r' : ℕ := max 1 R
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hg_pos : 0 < jaraMenezesGauge d ℓ := jaraMenezesGauge_pos hℓ
  let σ2_real : ℝ := ((3 * r' : ℕ) : ℝ) ^ d * (cξ : ℝ) * Cf * jaraMenezesGauge d ℓ
  have hσ2_pos : 0 < σ2_real := by
    have : (0 : ℝ) < (cξ : ℝ) := hcξ
    have : (0 : ℝ) < ((3 * r' : ℕ) : ℝ) := by
      exact_mod_cast (by have := le_max_left 1 R; omega : 0 < 3 * r')
    positivity
  have hbound_h2 : ∀ k : Fin d, ∑ m : Fin d → ZMod N, ∫ η, hcoeff k m η ^ 2 * f η ∂ν ≤
      4 * σ2_real * (14 : ℝ) ^ d * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := fun k ↦ by
    rw [(Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl).symm]
    let Z : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ := fun m' η ↦ hcoeff k (m' + s) η ^ 2
    have hZ_cs : ∀ m', HasCylinderSupport (torusBall m' (R + 2 * ℓ)) (Z m') := fun m' ↦ by
      have hh_cs : HasCylinderSupport (torusBall m' (R + 2 * ℓ)) (hcoeff k (m' + s)) :=
        fun _ _ h ↦ Finset.sum_congr rfl fun z hz ↦ by
          congr 1
          have hz_le : ∀ j : Fin d, ((-z) j).natAbs ≤ 2 * ℓ := fun j ↦ by
            have := mem_latticeBlock.mp hz j; simp only [Pi.neg_apply, Int.natAbs_neg]; omega
          have hsub : torusBall (m' - intToTorus z) R ⊆ torusBall m' (R + 2 * ℓ) := by
            rw [sub_eq_add_neg, ← intToTorus_neg]; exact torusBall_add_intToTorus_subset m' hz_le
          rw [add_sub_cancel_right]; exact hcs_ξ (m' - intToTorus z) fun x hx ↦ h x (hsub hx)
      simpa only [Z, sq] using hh_cs.mul hh_cs
    let c_hk : ℝ≥0 := (((2 * R + 1) ^ d : ℕ) : ℝ≥0) *
      ∑ z ∈ B, ‖smoothedLatticeFlow d ℓ z (z + latticeBasis k)‖₊ ^ 2 * cξ
    have hhk_sg : ∀ m', HasSubgaussianMGF (hcoeff k (m' + s)) c_hk ν := fun m' ↦
      (hasSubgaussianMGF_sum_latticeBlock_sub_torusBall (L := 2 * ℓ - 1) (R := R) (by omega) u m'
        (fun z ↦ smoothedLatticeFlow d ℓ z (z + latticeBasis k))
        (Y := fun z η ↦ ξ (m' - intToTorus z) η) (fun z _ ↦ hcs_ξ (m' - intToTorus z))
        (fun z _ ↦ hsg_ξ (m' - intToTorus z))).congr (Filter.Eventually.of_forall fun _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by rw [add_sub_cancel_right, mul_comm])
    have hc_hk_le : (c_hk : ℝ) ≤ σ2_real := by
      have hsum_k : ∑ z ∈ B, (smoothedLatticeFlow d ℓ z (z + latticeBasis k)) ^ 2 ≤
          Cf * jaraMenezesGauge d ℓ :=
        (Finset.sum_le_sum fun z _ ↦ Finset.single_le_sum
          (f := fun k' : Fin d ↦ (smoothedLatticeFlow d ℓ z (z + latticeBasis k')) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hCf ℓ hℓ)
      have hc_eq : (c_hk : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ d * (cξ : ℝ) *
          ∑ z ∈ B, (smoothedLatticeFlow d ℓ z (z + latticeBasis k)) ^ 2 := by
        dsimp only [c_hk]; push_cast; simp_rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]; ring
      have h2R : ((2 * R + 1 : ℕ) : ℝ) ^ d ≤ ((3 * r' : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity)
          (by have := le_max_right 1 R; exact_mod_cast (by omega : 2 * R + 1 ≤ 3 * r')) d
      rw [hc_eq]; dsimp only [σ2_real]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right h2R (NNReal.coe_nonneg cξ)) hsum_k
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)
    let γ : ℝ := (4 * σ2_real)⁻¹; have hγ : 0 < γ := by positivity
    have hmgf : ∀ m', Real.log (∫ η, Real.exp (γ * Z m' η) ∂ν) ≤ Real.log 3 := fun m' ↦
      (hhk_sg m').log_integral_exp_mul_sq_le <| (mul_le_mul_of_nonneg_left hc_hk_le
        (by positivity)).trans_eq (by dsimp [γ]; field_simp [hσ2_pos.ne'])
    have hent := sum_integral_mul_le_of_torusBall_hasCylinderSupport
      (R + 2 * ℓ) u hZ_cs hf0 hf1 hγ hmgf
    have h14 : ((4 * (R + 2 * ℓ) + 2 : ℕ) : ℝ) ^ d ≤ (14 : ℝ) ^ d * (ℓ : ℝ) ^ d :=
      (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : 4 * (R + 2 * ℓ) + 2 ≤ 14 * ℓ)) d).trans_eq (mul_pow _ _ _)
    have hlog3 : Real.log 3 ≤ (14 : ℝ) ^ d := by
      have : (14 : ℝ) ≤ (14 : ℝ) ^ d := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 14)
          (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
    calc ∑ m' : Fin d → ZMod N, ∫ η, Z m' η * f η ∂ν
        ≤ 4 * σ2_real * (((4 * (R + 2 * ℓ) + 2 : ℕ) : ℝ) ^ d * H +
            (N : ℝ) ^ d * Real.log 3) := by dsimp [γ] at hent; rwa [inv_inv] at hent
      _ ≤ 4 * σ2_real * ((14 : ℝ) ^ d * (ℓ : ℝ) ^ d * H + (N : ℝ) ^ d * (14 : ℝ) ^ d) := by gcongr
      _ = 4 * σ2_real * (14 : ℝ) ^ d * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
          field_simp [hℓ_pos.ne']
  have hpref_le : 1 / (4 * ε ^ 4 * δ * (N : ℝ) ^ 2) + C₀ / (2 * ε ^ 2 * (N : ℝ)) ≤
      (1 / (ε ^ 4 * δ) + C₀ / ε ^ 2) / (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (NeZero.pos N)
    have hmul : (N : ℝ) * (ε ^ 4 * δ) ≤ 4 * ε ^ 4 * δ * (N : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 by nlinarith)
        (by positivity)).trans_eq (by ring)
    have h1 : 1 / (4 * ε ^ 4 * δ * (N : ℝ) ^ 2) ≤ (1 / (ε ^ 4 * δ)) / (N : ℝ) := by
      rw [div_div, mul_comm (ε ^ 4 * δ) (N : ℝ)]
      exact one_div_le_one_div_of_le (by positivity) hmul
    have h2 : C₀ / (2 * ε ^ 2 * (N : ℝ)) ≤ (C₀ / ε ^ 2) / (N : ℝ) := by
      rw [div_div]; exact div_le_div_of_nonneg_left hC₀.le (by positivity)
        (by nlinarith [mul_pos (sq_pos_of_pos hε) hN_pos])
    rw [add_div]; linarith
  have hsum_h2_all : ∑ k : Fin d, ∑ m : Fin d → ZMod N, ∫ η, hcoeff k m η ^ 2 * f η ∂ν ≤
      4 * (d : ℝ) * (42 : ℝ) ^ d * Cf * (cξ : ℝ) * (r' : ℝ) ^ d *
        jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
    refine (Finset.sum_le_sum fun k _ ↦ hbound_h2 k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, σ2_real]
    have h42 : ((3 * r' : ℕ) : ℝ) ^ d * (14 : ℝ) ^ d = (42 : ℝ) ^ d * (r' : ℝ) ^ d := by
      push_cast; rw [mul_pow, mul_right_comm ((3 : ℝ) ^ d), ← mul_pow]; norm_num
    calc (d : ℝ) * (4 * (((3 * r' : ℕ) : ℝ) ^ d * (cξ : ℝ) * Cf *
          jaraMenezesGauge d ℓ) * (14 : ℝ) ^ d * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d))
        = 4 * (d : ℝ) * (((3 * r' : ℕ) : ℝ) ^ d * (14 : ℝ) ^ d) * Cf * (cξ : ℝ) *
            jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by ring
      _ = 4 * (d : ℝ) * (42 : ℝ) ^ d * Cf * (cξ : ℝ) * (r' : ℝ) ^ d *
            jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
          rw [h42]; ring
  have hsum_h2_nn : 0 ≤ ∑ k : Fin d, ∑ m : Fin d → ZMod N, ∫ η, hcoeff k m η ^ 2 * f η ∂ν :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun η ↦ mul_nonneg (sq_nonneg _) (hf0 η)
  have hcomb : ∑ k : Fin d, ∑ m : Fin d → ZMod N,
        ∫ η, hcoeff k m η * (ψ m η - ψ (m + Pi.single k 1) η) * f η ∂ν ≤
      δ * (N : ℝ) ^ 2 * ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
        ((1 / (ε ^ 4 * δ) + C₀ / ε ^ 2) / (N : ℝ)) *
          (4 * (d : ℝ) * (42 : ℝ) ^ d * Cf * (cξ : ℝ) * (r' : ℝ) ^ d *
            jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d)) +
        ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
    refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ hstep_km k m).trans ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_kaw, hsum_const]
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul hpref_le hsum_h2_all hsum_h2_nn (by positivity))) le_rfl
  exact hcomb.trans_eq (by ring)

/-- Shifted mesoscopic box-average master bound: controls the `boxUniformConv` average of
$\sum_i \xi_i \psi_{i + s + z}$ via `leftBoxMean` × `rightBoxMean` factorization, chromatic
cylinder independence, and sub-Gaussian product MGF bounds. -/
theorem integral_shifted_boxMean_mul_le {d N ℓ R S₀ : ℕ} [NeZero d] [NeZero N]
    (hℓ : 1 ≤ ℓ) (hRℓ : R ≤ ℓ) (hSℓ : S₀ ≤ 3 * ℓ) (hRN : 2 * R + ℓ ≤ N)
    (s : Fin d → ZMod N) (hs : ∀ j : Fin d, (s j).valMinAbs.natAbs ≤ S₀)
    {u : (Fin d → ZMod N) → ℝ}
    {ξ ψ : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ} {cξ cψ : ℝ≥0}
    (hcξ : 0 < cξ) (hcψ : 0 < cψ)
    (hcs_ξ : ∀ i, HasCylinderSupport (torusBall i R) (ξ i))
    (hsg_ξ : ∀ i, HasSubgaussianMGF (ξ i) cξ (bernoulliProdProfile u))
    (hcs_ψ : ∀ i, HasCylinderSupport {i} (ψ i))
    (hsg_ψ : ∀ i, HasSubgaussianMGF (ψ i) cψ (bernoulliProdProfile u))
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) :
    ∫ η, (∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
        ξ i η * ψ (i + s + intToTorus z) η * boxUniformConv d ℓ z) * f η
        ∂bernoulliProdProfile u ≤
      (180 : ℝ) ^ d * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) *
        ((max 1 R : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        ((InformationTheory.klDiv
          ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
          (bernoulliProdProfile u)).toReal + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
  set ν := bernoulliProdProfile u; set r' : ℕ := max 1 R
  have hr'1 : 1 ≤ r' := le_max_left 1 R; have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
  have hr'_pos : (0 : ℝ) < (r' : ℝ) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hr'1) _
  have hc_pos : 0 < Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) := by
    have : (0 : ℝ) < (cξ : ℝ) := hcξ; have : (0 : ℝ) < (cψ : ℝ) := hcψ
    exact Real.sqrt_pos.mpr (by positivity)
  let X : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun x η ↦ leftBoxMean ℓ (fun m ↦ ξ (m - s) η) x
  let Y : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun x η ↦ rightBoxMean ℓ (fun m ↦ ψ m η) x
  have hconv_eq : ∀ η, (∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
        ξ i η * ψ (i + s + intToTorus z) η * boxUniformConv d ℓ z) =
      ∑ x : Fin d → ZMod N, X x η * Y x η := fun η ↦ by
    rw [sum_leftBoxMean_mul_rightBoxMean]
    exact Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]
  simp_rw [hconv_eq]
  let cX : ℝ≥0 := (((2 * R + 1) ^ d : ℕ) : ℝ≥0) *
    ∑ _j ∈ latticeBlock d ℓ, ‖((ℓ : ℝ) ^ d)⁻¹‖₊ ^ 2 * cξ
  let cY : ℝ≥0 := (((2 * 0 + 1) ^ d : ℕ) : ℝ≥0) *
    ∑ _j ∈ latticeBlock d ℓ, ‖((ℓ : ℝ) ^ d)⁻¹‖₊ ^ 2 * cψ
  have hX_sg : ∀ x, HasSubgaussianMGF (X x) cX ν := fun x ↦
    (hasSubgaussianMGF_sum_latticeBlock_sub_torusBall (L := ℓ) (R := R) hRN u (x - s)
      (fun _ ↦ ((ℓ : ℝ) ^ d)⁻¹) (Y := fun j η ↦ ξ (x - s - intToTorus j) η)
      (fun j _ ↦ hcs_ξ (x - s - intToTorus j))
      (fun j _ ↦ hsg_ξ (x - s - intToTorus j))).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp only [X, leftBoxMean_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_right_comm])
  have hY_sg : ∀ x, HasSubgaussianMGF (Y x) cY ν := fun x ↦
    (hasSubgaussianMGF_sum_latticeBlock_add_torusBall (L := ℓ) (R := 0) (by omega) u x
      (fun _ ↦ ((ℓ : ℝ) ^ d)⁻¹) (Y := fun j η ↦ ψ (x + intToTorus j) η)
      (fun j _ ↦ (hcs_ψ (x + intToTorus j)).mono
        (Finset.singleton_subset_iff.mpr (self_mem_torusBall _ 0)))
      (fun j _ ↦ hsg_ψ (x + intToTorus j))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Y, rightBoxMean_def, Finset.mul_sum])
  have hZ_cs : ∀ x, HasCylinderSupport (torusBall x (S₀ + R + ℓ)) (fun η ↦ X x η * Y x η) :=
    fun x ↦ by
      have hX_cs : HasCylinderSupport (torusBall x (S₀ + R + ℓ)) (X x) := fun _ _ h ↦ by
        simp only [X, leftBoxMean_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : ∀ m : Fin d, ((-j) m).natAbs ≤ ℓ := fun m ↦ by
          have := mem_latticeBlock.mp hj m; simp only [Pi.neg_apply, Int.natAbs_neg]; omega
        have hsub1 : torusBall (x - intToTorus j - s) R ⊆ torusBall (x - s) (R + ℓ) := by
          rw [show x - intToTorus (N := N) j - s = (x - s) + intToTorus (N := N) (-j) by
            rw [intToTorus_neg]; abel]
          exact torusBall_add_intToTorus_subset (x - s) hj_le
        have hsub2 : torusBall (x - s) (R + ℓ) ⊆ torusBall x (S₀ + R + ℓ) :=
          (torusBall_sub_subset (R := R + ℓ) x s hs).trans
            (torusBall_mono x (by omega : R + ℓ + S₀ ≤ S₀ + R + ℓ))
        exact hcs_ξ (x - intToTorus j - s) fun y hy ↦ h y (hsub2 (hsub1 hy))
      have hY_cs : HasCylinderSupport (torusBall x (S₀ + R + ℓ)) (Y x) := fun _ _ h ↦ by
        simp only [Y, rightBoxMean_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : ∀ m : Fin d, (j m).natAbs ≤ ℓ := fun m ↦ by
          have := mem_latticeBlock.mp hj m; omega
        have hsub := torusBall_mono x (by omega : 0 + ℓ ≤ S₀ + R + ℓ)
          (torusBall_add_intToTorus_subset x (R := 0) hj_le (self_mem_torusBall _ 0))
        exact hcs_ψ (x + intToTorus j) fun y hy ↦ h y (Finset.mem_singleton.mp hy ▸ hsub)
      exact hX_cs.mul hY_cs
  have hcard := card_latticeBlock d ℓ
  have hcX_le : (cX : ℝ) ≤ (4 : ℝ) ^ d * (r' : ℝ) ^ d * (cξ : ℝ) / (ℓ : ℝ) ^ d := by
    have hcX_eq : (cX : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ d * (cξ : ℝ) / (ℓ : ℝ) ^ d := by
      dsimp only [cX]; push_cast
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, norm_inv, Real.norm_eq_abs,
        abs_of_pos hℓ_pos]; field_simp [hℓ_pos.ne']
    have h2R : ((2 * R + 1 : ℕ) : ℝ) ≤ 4 * (r' : ℝ) := by
      have := le_max_right 1 R; exact_mod_cast (by omega : 2 * R + 1 ≤ 4 * r')
    rw [hcX_eq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) h2R d).trans_eq (mul_pow _ _ _))
      (NNReal.coe_nonneg cξ)) hℓ_pos.le
  have hcY_eq : (cY : ℝ) = (cψ : ℝ) / (ℓ : ℝ) ^ d := by
    dsimp only [cY]; push_cast
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, one_pow, one_mul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hℓ_pos]; field_simp [hℓ_pos.ne']
  let γ : ℝ := (ℓ : ℝ) ^ d /
    (4 * (2 : ℝ) ^ d * (r' : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)))
  have hγ : 0 < γ := by positivity
  have hγ_prod : 4 * |γ| * Real.sqrt ((cX : ℝ) * (cY : ℝ)) ≤ 1 := by
    rw [abs_of_pos hγ]
    have hr'_sq : ((r' : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (r' : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((r' : ℝ) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg r')]; norm_num
    have h4 : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    have hcsq := Real.sq_sqrt (mul_nonneg (NNReal.coe_nonneg cξ) (NNReal.coe_nonneg cψ))
    have hprod_le : (cX : ℝ) * (cY : ℝ) ≤
        ((2 : ℝ) ^ d * (r' : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) /
          (ℓ : ℝ) ^ d) ^ 2 :=
      (mul_le_mul_of_nonneg_right hcX_le (NNReal.coe_nonneg _)).trans_eq <| by
        rw [hcY_eq, div_pow, mul_pow, mul_pow, hr'_sq, h4, hcsq]; field_simp [hℓ_pos.ne']
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩)
      (by positivity)).trans_eq (by dsimp [γ]; field_simp [hℓ_pos.ne', hr'_pos.ne', hc_pos.ne'])
  have hmgf : ∀ x, Real.log (∫ η, Real.exp (γ * (X x η * Y x η)) ∂ν) ≤ Real.log 3 :=
    fun x ↦ (hX_sg x).log_integral_exp_mul_mul_le (hY_sg x) hγ_prod
  have hmain := sum_integral_mul_le_of_torusBall_hasCylinderSupport
    (S₀ + R + ℓ) u hZ_cs hf0 hf1 hγ hmgf
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have h22 : ((4 * (S₀ + R + ℓ) + 2 : ℕ) : ℝ) ^ d ≤ (22 : ℝ) ^ d * (ℓ : ℝ) ^ d :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by omega : 4 * (S₀ + R + ℓ) + 2 ≤ 22 * ℓ)) d).trans_eq (mul_pow _ _ _)
  have hlog3 : Real.log 3 ≤ (22 : ℝ) ^ d := by
    have : (22 : ℝ) ≤ (22 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 22)
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hγ_inv : γ⁻¹ = 4 * (2 : ℝ) ^ d * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) *
      (r' : ℝ) ^ ((d : ℝ) / 2) / (ℓ : ℝ) ^ d := by
    dsimp [γ]; field_simp [hℓ_pos.ne', hr'_pos.ne', hc_pos.ne']
  have h180 : 4 * (2 : ℝ) ^ d * (22 : ℝ) ^ d ≤ (180 : ℝ) ^ d := by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    calc 4 * (2 : ℝ) ^ d * (22 : ℝ) ^ d ≤ (4 : ℝ) ^ d * (2 : ℝ) ^ d * (22 : ℝ) ^ d := by gcongr
      _ = (176 : ℝ) ^ d := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (180 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  calc ∑ x : Fin d → ZMod N, ∫ η, X x η * Y x η * f η ∂ν
      ≤ γ⁻¹ * (((4 * (S₀ + R + ℓ) + 2 : ℕ) : ℝ) ^ d * H + (N : ℝ) ^ d * Real.log 3) := hmain
    _ ≤ γ⁻¹ * ((22 : ℝ) ^ d * (ℓ : ℝ) ^ d * H + (N : ℝ) ^ d * (22 : ℝ) ^ d) := by gcongr
    _ = (4 * (2 : ℝ) ^ d * (22 : ℝ) ^ d) * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) *
          (r' : ℝ) ^ ((d : ℝ) / 2) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
        rw [hγ_inv]; field_simp [hℓ_pos.ne']
    _ ≤ (180 : ℝ) ^ d * Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) *
          (r' : ℝ) ^ ((d : ℝ) / 2) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by gcongr

/-- **Flow-divergence difference bound for $V^+ - V^{+,\ell}$** under the block-avoidance
hypothesis $\mathcal{V}_N \cap \Lambda_{2\ell} = \emptyset$. -/
theorem exists_integral_schellingVPlus_sub_avg_mul_le (d : ℕ) [NeZero d] :
    ∃ C_d > 0, ∀ {N ℓ : ℕ} [NeZero N] {V : Finset (Fin d → ZMod N)} (T : ℝ)
      {ε C₀ δ : ℝ} (_ : 0 < ε) (_ : 0 < C₀) (_ : 0 < δ)
      {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
      (_ : torusBoxRadius V < ℓ) (_ : 2 * torusBoxRadius V + 2 * ℓ ≤ N)
      (_ : ∀ w ∈ latticeBlock d (2 * ℓ), intToTorus w ∉ V)
      {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
      ∫ η, (schellingVPlus V T u η - schellingVPlusAvg V T ℓ u η) * f η
          ∂bernoulliProdProfile u ≤
        δ * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
              ∂bernoulliProdProfile u +
          C_d * (1 / (ε ^ 4 * δ) + C₀ / ε ^ 2) *
            ((max 1 (torusBoxRadius V) : ℕ) : ℝ) ^ d *
            (jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ)) *
            ((InformationTheory.klDiv
              ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
              (bernoulliProdProfile u)).toReal + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
  rcases exists_integral_shifted_flow_diff_le d with ⟨C_d, hCd, hmaster⟩
  refine ⟨C_d / 4, by positivity, ?_⟩
  intro N ℓ _ V T ε C₀ δ hε hC₀ hδ u hu hgrad hrℓ hRN hdisj f hf0 hf1
  have hℓ : 1 ≤ ℓ := by omega
  have hu1 : ∀ i, u i ≠ 1 := fun i ↦ by linarith [(hu i).2, hε]
  have hrew : ∀ η, schellingVPlus V T u η - schellingVPlusAvg V T ℓ u η =
      ∑ i : Fin d → ZMod N, (thetaPlusSite V T u i η * omegaPlusSite u (i + 0) η -
        ∑ z ∈ latticeBlock d (2 * ℓ - 1), thetaPlusSite V T u i η *
          omegaPlusSite u (i + 0 + intToTorus z) η * boxUniformConv d ℓ z) := fun η ↦ by
    rw [schellingVPlus_eq_sum_thetaPlusSite_mul_omegaPlusSite V T hu1 η,
      schellingVPlusAvg_eq_sum_boxUniformConv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  simp_rw [hrew]
  have hinv : ∀ (m : Fin d → ZMod N) (k : Fin d), ∀ z ∈ latticeBlock d (2 * ℓ - 1), ∀ η,
      thetaPlusSite V T u (m - 0 - intToTorus z) (swapCoord m (m + Pi.single k 1) η) =
        thetaPlusSite V T u (m - 0 - intToTorus z) η := fun m k z hz η ↦ by
    refine hasCylinderSupport_swapCoord_eq
      (hasCylinderSupport_thetaPlusSite V T u (m - 0 - intToTorus z)) ?_ ?_ η
    · intro hm_mem; rcases Finset.mem_image.mp hm_mem with ⟨v, hv, hv_eq⟩
      have hvz : v = intToTorus z := by
        have : m - intToTorus z + v = m := by simpa using hv_eq
        calc v = (m - intToTorus z + v) - (m - intToTorus z) := by abel
          _ = intToTorus z := by rw [this]; abel
      exact hdisj z (latticeBlock_mono (by omega) hz) (hvz ▸ hv)
    · intro hmk_mem; rcases Finset.mem_image.mp hmk_mem with ⟨v, hv, hv_eq⟩
      have hvz : v = intToTorus (z + latticeBasis k) := by
        have : m - intToTorus z + v = m + Pi.single k 1 := by simpa using hv_eq
        rw [intToTorus_add, intToTorus_latticeBasis]
        calc v = (m - intToTorus z + v) - (m - intToTorus z) := by abel
          _ = intToTorus z + Pi.single k 1 := by rw [this]; abel
      have hzk : z + latticeBasis k ∈ latticeBlock d (2 * ℓ) := by
        rw [mem_latticeBlock] at hz ⊢; intro j
        have := hz j; simp only [Pi.add_apply, latticeBasis_apply]; split_ifs <;> omega
      exact hdisj (z + latticeBasis k) hzk (hvz ▸ hv)
  exact (hmaster hℓ (by omega) hRN 0 hε hC₀ hδ hu hgrad (cξ := 1 / 4) (by norm_num)
    (fun i ↦ (hasCylinderSupport_thetaPlusSite V T u i).mono
      (image_add_subset_torusBall_torusBoxRadius V i))
    (fun i ↦ hasSubgaussianMGF_thetaPlusSite V T u i) hinv hf0 hf1
    (fun m k _ hh _ hα' ↦ integral_mul_omegaPlusSite_sub_le m (m + Pi.single k 1) hε hu hh hf0 hα')
    ).trans_eq (by push_cast; ring)

/-- One-dimensional specialization of the flow-divergence bound for $V^+ - V^{+,\ell}$ under
`IsNegHalfLine V`. -/
theorem exists_integral_schellingVPlus_sub_avg_mul_le_dim1 :
    ∃ C₁ > 0, ∀ {N ℓ : ℕ} [NeZero N] {V : Finset (Fin 1 → ZMod N)} (_ : IsNegHalfLine V) (T : ℝ)
      {ε C₀ δ : ℝ} (_ : 0 < ε) (_ : 0 < C₀) (_ : 0 < δ)
      {u : (Fin 1 → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
      (_ : torusBoxRadius V < ℓ) (_ : 2 * torusBoxRadius V + 2 * ℓ ≤ N)
      {f : ((Fin 1 → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
      ∫ η, (schellingVPlus V T u η - schellingVPlusAvg V T ℓ u η) * f η
          ∂bernoulliProdProfile u ≤
        δ * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
              ∂bernoulliProdProfile u +
          C₁ * (1 / (ε ^ 4 * δ) + C₀ / ε ^ 2) *
            ((max 1 (torusBoxRadius V) : ℕ) : ℝ) *
            ((ℓ : ℝ) ^ 2 / (N : ℝ)) *
            ((InformationTheory.klDiv
              ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
              (bernoulliProdProfile u)).toReal + (N : ℝ) / (ℓ : ℝ)) +
          (C₀ / (2 * ε ^ 2)) := by
  rcases exists_integral_schellingVPlus_sub_avg_mul_le 1 with ⟨C₁, hC₁, hlem⟩
  refine ⟨C₁, hC₁, ?_⟩
  intro N ℓ _ V hV T ε C₀ δ hε hC₀ hδ u hu hgrad hrℓ hRN f hf0 hf1
  have hdisj : ∀ w ∈ latticeBlock 1 (2 * ℓ), intToTorus w ∉ V := fun w hw hv ↦ by
    have hlt := hV (intToTorus w) hv; have hr := natAbs_valMinAbs_le_torusBoxRadius hv 0
    have hw0 := mem_latticeBlock.mp hw 0
    let a : ℕ := ((intToTorus (N := N) w 0).valMinAbs).natAbs
    have ha_pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hlt.ne)
    have ha_val : (intToTorus (N := N) w 0).valMinAbs = -(a : ℤ) :=
      Int.eq_neg_natAbs_of_nonpos hlt.le
    let k : ℕ := (w 0 + (a : ℤ)).toNat
    have hk_eq : (k : ℤ) = w 0 + (a : ℤ) := Int.toNat_of_nonneg (by omega)
    have hcast : ((k : ℤ) : ZMod N) =
        (w 0 : ZMod N) - ((intToTorus (N := N) w 0).valMinAbs : ZMod N) := by
      rw [hk_eq, ha_val]; push_cast; ring
    rw [ZMod.coe_valMinAbs] at hcast
    have hk_zero : (k : ZMod N) = 0 := by
      simpa using (show ((k : ℤ) : ZMod N) = 0 by simpa [intToTorus_apply] using hcast)
    have hval := congrArg ZMod.val hk_zero
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega
  simpa [jaraMenezesGauge_one, sq] using hlem T hε hC₀ hδ hu hgrad hrℓ hRN hdisj hf0 hf1

end FlowDivergenceAndLemmaDiff

end Papers.arxiv_2302_09866
