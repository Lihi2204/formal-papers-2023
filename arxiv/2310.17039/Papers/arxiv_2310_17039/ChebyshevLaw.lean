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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Probability.Density
public import Papers.arxiv_2310_17039.TransformedDensity

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Probability.Distributions.Scheffe
import Papers.arxiv_2310_17039.Preliminaries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Probability.Density

/-!
# Probability Law and Density of `T_k(X)`

This module completes the proof of Lemma 3.2 from Section 3 and the Appendix
(Section 7) of Javier Chico Vázquez and Andrew J. Horning, *The limiting distribution of a random
variable transformed by Chebyshev Polynomials* (`arXiv:2310.17039`), establishing that for any
$k \ge 1$ and any random variable $X$ supported on $[-1, 1]$ with density $f_X$, the transformed
variable $T_k(X)$ has probability density
$$
  f_k(z) = \frac{1}{\sqrt{1 - z^2}} S_k(z) \mathbf{1}_{(-1, 1)}(z).
$$

## Main declarations

- `Papers.arxiv_2310_17039.hasLaw_chebyshevT_of_hasLaw_withDensity`: explicit probability law of
  $T_k(X)$ for any $k \ge 1$ (Lemma 3.2).
- `Papers.arxiv_2310_17039.hasPDF_chebyshevT_of_hasLaw_withDensity`: `HasPDF` witness for
  $T_k(X)$ with respect to Lebesgue measure (Lemma 3.2).

## Source correspondence

- `main.tex`, Lemma 3.2 (lines 101–120) and Section 7 Appendix (lines 306–333).
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Polynomial.Chebyshev Real Set Filter
open scoped ENNReal Topology

public section

private lemma withDensity_Icc_eq_Ioc {ρ : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) :
    (volume.withDensity ρ) (Icc a b) = (volume.withDensity ρ) (Ioc a b) := by
  have hset : Icc a b = Ioc a b ∪ {a} := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, h2⟩
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1.le, h2⟩
      · exact ⟨le_rfl, hab⟩
  rw [hset, measure_union (by simp) (measurableSet_singleton a),
    withDensity_apply _ (measurableSet_singleton a)]
  simp

private lemma withDensity_Ico_eq_Ioc {ρ : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) :
    (volume.withDensity ρ) (Ico a b) = (volume.withDensity ρ) (Ioc a b) := by
  have h1 : (volume.withDensity ρ) (Ico a b ∪ {b}) = (volume.withDensity ρ) (Icc a b) := by
    congr 1
    ext x; simp only [mem_union, mem_Ico, mem_singleton_iff, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨hab, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨h1, hlt⟩
  rw [measure_union (by simp) (measurableSet_singleton b),
    withDensity_apply _ (measurableSet_singleton b)] at h1
  have hzero : ∫⁻ x in ({b} : Set ℝ), ρ x = 0 := setLIntegral_measure_zero _ _ (by simp)
  rw [hzero, add_zero] at h1
  exact h1.trans (withDensity_Icc_eq_Ioc hab)

private lemma integrable_and_integral_scaledArccosDensity {fX : ℝ → ℝ}
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hf_int : ∫ x, fX x = 1) (hf_integrable : Integrable fX volume) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (scaledArccosDensity fX k) volume ∧ ∫ ψ, scaledArccosDensity fX k ψ = 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hΘ_int, hΘ_one⟩ :=
    integrable_and_integral_arccosDensity hf_supp hf_int hf_integrable
  have heq : scaledArccosDensity fX k = fun ψ ↦ (1 / (k : ℝ)) * arccosDensity fX (ψ / k) := by
    ext ψ; exact scaledArccosDensity_eq_mul_arccosDensity hk ψ
  rw [heq]
  have hint2 : Integrable (fun ψ ↦ (1 / (k : ℝ)) * arccosDensity fX (ψ / k)) volume :=
    Integrable.const_mul (Integrable.comp_div hΘ_int hkpos.ne') (1 / (k : ℝ))
  have hval : ∫ ψ, (1 / (k : ℝ)) * arccosDensity fX (ψ / k) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div (fun θ ↦ arccosDensity fX θ) (k : ℝ),
      abs_of_pos hkpos, hΘ_one]
    simp only [smul_eq_mul]
    field_simp
  exact ⟨hint2, hval⟩

private lemma measureT_eq_map_cos :
    (measureT : Measure ℝ) = (volume.restrict (Ioo (0 : ℝ) Real.pi)).map Real.cos := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply Real.measurable_cos hs]
  have h1 : (measureT s).toReal = ∫ x, s.indicator (1 : ℝ → ℝ) x ∂measureT := by
    rw [integral_indicator_one hs]; rfl
  have h2 : ∫ x, s.indicator (1 : ℝ → ℝ) x ∂measureT =
      ∫ θ in (0 : ℝ)..Real.pi, s.indicator (1 : ℝ → ℝ) (Real.cos θ) :=
    integral_measureT_eq_integral_cos
  have hcomp : (fun θ ↦ s.indicator (1 : ℝ → ℝ) (Real.cos θ)) =
      (Real.cos ⁻¹' s).indicator (1 : ℝ → ℝ) := rfl
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, s.indicator (1 : ℝ → ℝ) (Real.cos θ) =
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)) (Real.cos ⁻¹' s)).toReal := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      hcomp, integral_indicator_one (Real.measurable_cos hs)]
    rfl
  have hfin1 : measureT s ≠ ⊤ := measure_ne_top measureT s
  have hfin2 : (volume.restrict (Ioo (0 : ℝ) Real.pi)) (Real.cos ⁻¹' s) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (h1.trans (h2.trans h3))

private lemma integrableOn_sqrt_inv_comp_arccos {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : IntegrableOn h (Ioo 0 Real.pi) volume) :
    IntegrableOn (fun t ↦ √(1 - t ^ 2)⁻¹ * h (Real.arccos t)) (Ioc (-1 : ℝ) 1) volume := by
  have hint_cos : IntegrableOn (fun θ ↦ h (Real.arccos (Real.cos θ))) (Ioo 0 Real.pi) volume := by
    refine IntegrableOn.congr_fun hh_int (fun θ hθ ↦ ?_) measurableSet_Ioo
    rw [Real.arccos_cos hθ.1.le hθ.2.le]
  have hint_T : Integrable (fun t ↦ h (Real.arccos t)) measureT := by
    rw [measureT_eq_map_cos]
    exact (integrable_map_measure (hh_meas.comp Real.measurable_arccos).aestronglyMeasurable
      Real.measurable_cos.aemeasurable).mpr hint_cos
  rw [TauCeti.chebyshevMeasureT_eq_withDensity,
    integrable_withDensity_iff (by fun_prop) (by simp)] at hint_T
  refine IntegrableOn.congr_fun hint_T (fun t _ ↦ ?_) measurableSet_Ioc
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

private lemma integral_sqrt_inv_comp_arccos {h : ℝ → ℝ}
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∫ t in (-1 : ℝ)..z, √(1 - t ^ 2)⁻¹ * h (Real.arccos t) =
      ∫ θ in (Real.arccos z)..Real.pi, h θ := by
  let f : ℝ → ℝ := (Ioc (-1 : ℝ) z).indicator (fun t ↦ h (Real.arccos t))
  have h1 : ∫ x, f x ∂measureT = ∫ t in (-1 : ℝ)..z, √(1 - t ^ 2)⁻¹ * h (Real.arccos t) := by
    rw [integral_measureT f, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le hz1]
    have hcongr : ∀ t ∈ Ioc (-1 : ℝ) 1,
        f t * √(1 - t ^ 2)⁻¹ = (Ioc (-1 : ℝ) z).indicator
          (fun s ↦ √(1 - s ^ 2)⁻¹ * h (Real.arccos s)) t := by
      intro t _
      by_cases ht : t ∈ Ioc (-1 : ℝ) z
      · simp [f, ht, mul_comm]
      · simp [f, ht]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hz2)]
  have h2 : ∫ x, f x ∂measureT = ∫ θ in (Real.arccos z)..Real.pi, h θ := by
    rw [integral_measureT_eq_integral_cos,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le (Real.arccos_le_pi z),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hae : ∀ᵐ θ ∂volume, θ ∈ Ioo (0 : ℝ) Real.pi →
        f (Real.cos θ) = (Ioo (Real.arccos z) Real.pi).indicator h θ := by
      have hne : ∀ᵐ θ ∂volume, θ ≠ Real.arccos z := ae_iff.mpr (by simp)
      filter_upwards [hne] with θ hneθ hθ
      have harc : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ.1.le hθ.2.le
      have hcos_gt : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
      by_cases hlt : Real.arccos z < θ
      · have hle : Real.cos θ ≤ z := by
          have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg z) hθ.2.le hlt.le
          rwa [Real.cos_arccos hz1 hz2] at this
        simp [f, hcos_gt, hle, harc, hlt, hθ.2]
      · have hgt : z < Real.cos θ := by
          have hlt' : θ < Real.arccos z := lt_of_le_of_ne (not_lt.mp hlt) hneθ
          have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (Real.arccos_le_pi z) hlt'
          rwa [Real.cos_arccos hz1 hz2] at this
        have hnot1 : Real.cos θ ∉ Ioc (-1 : ℝ) z := fun h ↦ not_lt.mpr h.2 hgt
        have hnot2 : θ ∉ Ioo (Real.arccos z) Real.pi := fun h ↦ hlt h.1
        simp [f, hnot1, hnot2]
    rw [setIntegral_congr_ae measurableSet_Ioo hae,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left (Real.arccos_nonneg z))]
  exact h1.symm.trans h2

private lemma integrableOn_finset_sum_Ioc {s : Finset ℕ} {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ j ∈ s, IntegrableOn (F j) (Ioc a b) volume) :
    IntegrableOn (fun t ↦ ∑ j ∈ s, F j t) (Ioc a b) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hrew : (fun t ↦ ∑ j ∈ insert x s, F j t) = fun t ↦ F x t + ∑ j ∈ s, F j t := by
      ext t; exact Finset.sum_insert hx
    rw [hrew]
    exact (hF x (Finset.mem_insert_self x s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_Ioc {s : Finset ℕ} {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ j ∈ s, IntegrableOn (F j) (Ioc a b) volume) :
    ∫ t in Ioc a b, ∑ j ∈ s, F j t = ∑ j ∈ s, ∫ t in Ioc a b, F j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hrew : (fun t ↦ ∑ j ∈ insert x s, F j t) = fun t ↦ F x t + ∑ j ∈ s, F j t := by
      ext t; exact Finset.sum_insert hx
    rw [hrew, Finset.sum_insert hx,
      MeasureTheory.integral_add (hF x (Finset.mem_insert_self x s))
        (integrableOn_finset_sum_Ioc fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private lemma integral_chebyshevTransformedPDFReal_Icc {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) {k : ℕ} (hf_int : Integrable (scaledArccosDensity fX k) volume)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    IntegrableOn (chebyshevTransformedPDFReal fX k) (Ioc (-1 : ℝ) 1) volume ∧
      ∫ t in (-1 : ℝ)..z, chebyshevTransformedPDFReal fX k t =
        (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
          ∫ ψ in (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)..
            (2 * Real.pi * (j : ℝ) - Real.arccos z),
            scaledArccosDensity fX k ψ) +
          if Even k then 0 else
            ∫ ψ in (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z)..((k : ℝ) * Real.pi),
              scaledArccosDensity fX k ψ := by
  let g := scaledArccosDensity fX k
  have hg_meas : Measurable g := measurable_scaledArccosDensity hf_meas k
  have h_sub_term : ∀ c : ℝ,
      IntegrableOn (fun t ↦ √(1 - t ^ 2)⁻¹ * g (c - Real.arccos t)) (Ioc (-1 : ℝ) 1) volume ∧
      ∫ t in (-1 : ℝ)..z, √(1 - t ^ 2)⁻¹ * g (c - Real.arccos t) =
        ∫ ψ in (c - Real.pi)..(c - Real.arccos z), g ψ := by
    intro c
    refine ⟨integrableOn_sqrt_inv_comp_arccos (hg_meas.comp (measurable_const.sub measurable_id))
      (by
        change IntegrableOn (fun θ ↦ g (c - θ)) (Ioo 0 Real.pi) volume
        simpa using ((hf_int.intervalIntegrable (a := c - Real.pi) (b := c)).comp_sub_left
          c).2.mono_set Ioo_subset_Ioc_self), ?_⟩
    rw [integral_sqrt_inv_comp_arccos (h := fun θ ↦ g (c - θ)) hz1 hz2,
      intervalIntegral.integral_comp_sub_left g c]
  have h_add_term : ∀ c : ℝ,
      IntegrableOn (fun t ↦ √(1 - t ^ 2)⁻¹ * g (c + Real.arccos t)) (Ioc (-1 : ℝ) 1) volume ∧
      ∫ t in (-1 : ℝ)..z, √(1 - t ^ 2)⁻¹ * g (c + Real.arccos t) =
        ∫ ψ in (c + Real.arccos z)..(c + Real.pi), g ψ := by
    intro c
    refine ⟨integrableOn_sqrt_inv_comp_arccos (hg_meas.comp (measurable_const.add measurable_id))
      (by
        change IntegrableOn (fun θ ↦ g (c + θ)) (Ioo 0 Real.pi) volume
        simpa using ((hf_int.intervalIntegrable (a := c) (b := c + Real.pi)).comp_add_left
          c).1.mono_set Ioo_subset_Ioc_self), ?_⟩
    rw [integral_sqrt_inv_comp_arccos (h := fun θ ↦ g (c + θ)) hz1 hz2,
      intervalIntegral.integral_comp_add_left g c]
  have hint_main : IntegrableOn (fun t ↦ ∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
      (√(1 - t ^ 2)⁻¹ * g (2 * Real.pi * (j : ℝ) - Real.arccos t) +
        √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos t)))
      (Ioc (-1 : ℝ) 1) volume :=
    integrableOn_finset_sum_Ioc fun j _ ↦ (h_sub_term _).1.add (h_add_term _).1
  have hint_tail : IntegrableOn (fun t ↦ if Even k then 0 else
      √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos t))
      (Ioc (-1 : ℝ) 1) volume := by
    by_cases heven : Even k
    · simp only [heven, ↓reduceIte]; exact integrableOn_zero
    · simp only [heven, ↓reduceIte]; exact (h_add_term _).1
  have hint_sum : IntegrableOn (fun t ↦ √(1 - t ^ 2)⁻¹ * chebyshevSum fX k t)
      (Ioc (-1 : ℝ) 1) volume := by
    have hrew : (fun t ↦ √(1 - t ^ 2)⁻¹ * chebyshevSum fX k t) =
        (fun t ↦ (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
          (√(1 - t ^ 2)⁻¹ * g (2 * Real.pi * (j : ℝ) - Real.arccos t) +
            √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos t))) +
          if Even k then 0 else
            √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos t)) := by
      ext t; simp only [chebyshevSum_def, g]; split_ifs <;> simp [Finset.mul_sum, mul_add]
    rw [hrew]
    exact hint_main.add hint_tail
  have hint_pdf : IntegrableOn (chebyshevTransformedPDFReal fX k) (Ioc (-1 : ℝ) 1) volume := by
    refine hint_sum.congr_fun_ae ?_
    change ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with t hne1 ht
    exact (chebyshevTransformedPDFReal_of_mem_Ioo ⟨ht.1, lt_of_le_of_ne ht.2 hne1⟩).symm
  have hval : ∫ t in (-1 : ℝ)..z, chebyshevTransformedPDFReal fX k t =
      (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
        ∫ ψ in (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)..
          (2 * Real.pi * (j : ℝ) - Real.arccos z),
          g ψ) +
        if Even k then 0 else
          ∫ ψ in (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z)..((k : ℝ) * Real.pi), g ψ := by
    have hcongr : ∫ t in (-1 : ℝ)..z, chebyshevTransformedPDFReal fX k t =
        ∫ t in (-1 : ℝ)..z, √(1 - t ^ 2)⁻¹ * chebyshevSum fX k t := by
      rw [intervalIntegral.integral_of_le hz1, intervalIntegral.integral_of_le hz1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      exact chebyshevTransformedPDFReal_of_mem_Ioo ⟨lt_of_le_of_lt (by norm_num) ht.1,
        lt_of_lt_of_le ht.2 hz2⟩
    rw [hcongr]
    have hrew : (fun t ↦ √(1 - t ^ 2)⁻¹ * chebyshevSum fX k t) =
        (fun t ↦ (∑ j ∈ Finset.Icc (1 : ℕ) (k / 2),
          (√(1 - t ^ 2)⁻¹ * g (2 * Real.pi * (j : ℝ) - Real.arccos t) +
            √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos t))) +
          if Even k then 0 else
            √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos t)) := by
      ext t; simp only [chebyshevSum_def, g]; split_ifs <;> simp [Finset.mul_sum, mul_add]
    rw [hrew, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mpr
        (hint_main.mono_set (Ioc_subset_Ioc_right hz2)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mpr
        (hint_tail.mono_set (Ioc_subset_Ioc_right hz2)))]
    congr 1
    · rw [intervalIntegral.integral_of_le hz1,
        setIntegral_finset_sum_Ioc
          (F := fun j t ↦
            √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * (j : ℝ) - Real.arccos t) +
              √(1 - t ^ 2)⁻¹ * g (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos t))
          fun j _ ↦ ((h_sub_term _).1.add (h_add_term _).1).mono_set
            (Ioc_subset_Ioc_right hz2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_of_le hz1,
        intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mpr
            ((h_sub_term _).1.mono_set (Ioc_subset_Ioc_right hz2)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mpr
            ((h_add_term _).1.mono_set (Ioc_subset_Ioc_right hz2))),
        (h_sub_term _).2, (h_add_term _).2]
      have hmid : 2 * Real.pi * ((j : ℝ) - 1) + Real.pi = 2 * Real.pi * (j : ℝ) - Real.pi := by ring
      rw [hmid, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        hf_int.intervalIntegrable hf_int.intervalIntegrable
    · by_cases heven : Even k
      · simp [heven]
      · simp only [heven, ↓reduceIte]
        rw [(h_add_term _).2]
        have hodd_eq : 2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.pi = (k : ℝ) * Real.pi := by
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp heven
          have hm : (2 * m + 1) / 2 = m := by omega
          rw [hm]; push_cast; ring
        rw [hodd_eq]
  exact ⟨hint_pdf, hval⟩

private lemma cos_le_iff_mem_period {j : ℕ} {ψ z : ℝ}
    (hψ1 : 2 * Real.pi * ((j : ℝ) - 1) < ψ) (hψ2 : ψ < 2 * Real.pi * (j : ℝ))
    (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    Real.cos ψ ≤ z ↔
      ψ ∈ Icc (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)
        (2 * Real.pi * (j : ℝ) - Real.arccos z) := by
  let u := ψ - 2 * Real.pi * ((j : ℝ) - 1)
  have hu0 : 0 < u := sub_pos.mpr hψ1
  have hu2pi : u < 2 * Real.pi := by dsimp [u]; linarith
  have hcos_eq : Real.cos ψ = Real.cos u := by
    have : ψ = u + ((j - 1 : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  by_cases hupi : u ≤ Real.pi
  · constructor
    · intro h
      have harc : Real.arccos z ≤ u := by
        have := Real.arccos_le_arccos h
        rwa [Real.arccos_cos hu0.le hupi] at this
      simp only [mem_Icc]
      constructor
      · dsimp [u] at harc; linarith
      · have hβ : 0 ≤ Real.arccos z := Real.arccos_nonneg z
        dsimp [u] at hupi; linarith
    · rintro ⟨h1, _⟩
      have harc : Real.arccos z ≤ u := by dsimp [u]; linarith
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg z) hupi harc
      rwa [Real.cos_arccos hz1 hz2] at this
  · push Not at hupi
    let v := 2 * Real.pi - u
    have hv0 : 0 < v := by dsimp [v]; linarith
    have hvpi : v < Real.pi := by dsimp [v]; linarith
    have hcos_v : Real.cos u = Real.cos v := by
      have : u = 2 * Real.pi - v := by dsimp [v]; ring
      rw [this, Real.cos_two_pi_sub]
    rw [hcos_v]
    constructor
    · intro h
      have harc : Real.arccos z ≤ v := by
        have := Real.arccos_le_arccos h
        rwa [Real.arccos_cos hv0.le hvpi.le] at this
      simp only [mem_Icc]
      constructor
      · have hβ : Real.arccos z ≤ Real.pi := Real.arccos_le_pi z
        dsimp [u] at hupi; linarith
      · dsimp [u, v] at harc; linarith
    · rintro ⟨_, h2⟩
      have harc : Real.arccos z ≤ v := by dsimp [u, v]; linarith
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg z) hvpi.le harc
      rwa [Real.cos_arccos hz1 hz2] at this

private lemma cos_le_iff_mem_half_period {m : ℕ} {ψ z : ℝ}
    (hψ1 : 2 * Real.pi * (m : ℝ) < ψ) (hψ2 : ψ < ((2 * m + 1 : ℕ) : ℝ) * Real.pi)
    (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    Real.cos ψ ≤ z ↔
      ψ ∈ Ico (2 * Real.pi * (m : ℝ) + Real.arccos z) (((2 * m + 1 : ℕ) : ℝ) * Real.pi) := by
  let u := ψ - 2 * Real.pi * (m : ℝ)
  have hu0 : 0 < u := sub_pos.mpr hψ1
  have hupi : u < Real.pi := by dsimp [u]; push_cast at hψ2; linarith
  have hcos_eq : Real.cos ψ = Real.cos u := by
    have : ψ = u + (m : ℤ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  constructor
  · intro h
    have harc : Real.arccos z ≤ u := by
      have := Real.arccos_le_arccos h
      rwa [Real.arccos_cos hu0.le hupi.le] at this
    exact ⟨by dsimp [u] at harc; linarith, hψ2⟩
  · rintro ⟨h1, _⟩
    have harc : Real.arccos z ≤ u := by dsimp [u]; linarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg z) hupi.le harc
    rwa [Real.cos_arccos hz1 hz2] at this

/-- Probability law of `T_k(X)` for `1 ≤ k` when `X` has density `f_X` on `[-1, 1]`
(Lemma 3.2). -/
theorem hasLaw_chebyshevT_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) (hf_nn : ∀ x, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0) (hf_int : ∫ x, fX x = 1)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ (T ℝ k).eval (X ω))
      (volume.withDensity (chebyshevTransformedPDF fX k)) P := by
  have hf_integrable := integrable_of_hasLaw_withDensity_Icc hf_meas hf_nn hX
  have hae_Icc := ae_mem_Icc_of_hasLaw_withDensity hf_supp hX
  obtain ⟨hΨ_int, hΨ_one⟩ :=
    integrable_and_integral_scaledArccosDensity hf_supp hf_int hf_integrable hk
  let μΨ : Measure ℝ := volume.withDensity (fun ψ ↦ ENNReal.ofReal (scaledArccosDensity fX k ψ))
  have hprobΨ : IsProbabilityMeasure μΨ :=
    isProbabilityMeasure_withDensity_ofReal hΨ_int
      (Filter.Eventually.of_forall (scaledArccosDensity_nonneg hf_nn k)) hΨ_one
  have hΨ := hasLaw_scaled_arccos_of_hasLaw_withDensity hf_meas hf_nn hf_supp hf_int hX hk
  have hTk_meas : Measurable (fun x : ℝ ↦ (T ℝ k).eval x) := (T ℝ k).continuous.measurable
  refine ⟨hTk_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
  have hae_cos : (fun ω ↦ (T ℝ k).eval (X ω)) =ᵐ[P]
      (fun ω ↦ Real.cos ((k : ℝ) * Real.arccos (X ω))) := by
    filter_upwards [hae_Icc] with ω hω
    exact chebyshevT_eq_cos_arccos k hω
  obtain ⟨X₀, hX₀_meas, hX₀_ae⟩ := hX.aemeasurable
  have hae_scaled : (fun ω ↦ (k : ℝ) * Real.arccos (X ω)) =ᵐ[P]
      (fun ω ↦ (k : ℝ) * Real.arccos (X₀ ω)) := by
    filter_upwards [hX₀_ae] with ω hω; rw [hω]
  have hae_cos_X₀ : (fun ω ↦ Real.cos ((k : ℝ) * Real.arccos (X ω))) =ᵐ[P]
      (fun ω ↦ Real.cos ((k : ℝ) * Real.arccos (X₀ ω))) := by
    filter_upwards [hae_scaled] with ω hω; rw [hω]
  have hmap_X₀ : P.map (fun ω ↦ Real.cos ((k : ℝ) * Real.arccos (X₀ ω))) =
      (P.map (fun ω ↦ (k : ℝ) * Real.arccos (X₀ ω))).map Real.cos :=
    (Measure.map_map Real.measurable_cos
      (measurable_const.mul (Real.measurable_arccos.comp hX₀_meas))).symm
  have hmap_eq : P.map (fun ω ↦ (T ℝ k).eval (X ω)) = μΨ.map Real.cos := by
    rw [Measure.map_congr hae_cos, Measure.map_congr hae_cos_X₀, hmap_X₀,
      ← Measure.map_congr hae_scaled, hΨ.map_eq]
  rw [hmap_eq]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_cdf_Ico : ∀ z ∈ Ico (-1 : ℝ) 1,
      (μΨ.map Real.cos) (Iic z) =
        ENNReal.ofReal (∫ t in (-1 : ℝ)..z, chebyshevTransformedPDFReal fX k t) := by
    intro z ⟨hz1, hz2⟩
    have hβpos : 0 < Real.arccos z := Real.arccos_pos.mpr hz2
    have hβpi : Real.arccos z ≤ Real.pi := Real.arccos_le_pi z
    rw [Measure.map_apply Real.measurable_cos measurableSet_Iic]
    have hμΨ_supp : μΨ (Ioo 0 ((k : ℝ) * Real.pi))ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo.compl]
      exact setLIntegral_ofReal_zero_of_forall measurableSet_Ioo.compl fun ψ hψ ↦
        scaledArccosDensity_of_notMem_Ioo hψ
    let m := k / 2
    let S_even : Finset ℕ := Finset.Icc (1 : ℕ) m
    let A : ℕ → Set ℝ := fun j ↦ Ioo (2 * Real.pi * ((j : ℝ) - 1)) (2 * Real.pi * (j : ℝ))
    let B : Set ℝ := if Even k then ∅ else Ioo (2 * Real.pi * (m : ℝ)) ((k : ℝ) * Real.pi)
    have hB_meas : MeasurableSet B := by
      dsimp [B]; split_ifs <;> simp [measurableSet_Ioo]
    have h_ae_partition : (Real.cos ⁻¹' Iic z) =ᵐ[μΨ]
        ((⋃ j ∈ S_even, (A j ∩ (Real.cos ⁻¹' Iic z))) ∪ (B ∩ (Real.cos ⁻¹' Iic z))) := by
      have h_null_diff : μΨ (Ioo 0 ((k : ℝ) * Real.pi) \
          ((⋃ j ∈ S_even, A j) ∪ B)) = 0 := by
        refine measure_mono_null (fun ψ hψ ↦ ?_)
          ((Set.countable_range (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ))).measure_zero μΨ)
        rcases hψ with ⟨⟨hψ0, hψk⟩, hnot⟩
        simp only [mem_union, mem_iUnion, exists_prop, not_or, not_exists, not_and] at hnot
        rcases hnot with ⟨hnotA, hnotB⟩
        by_contra hnot_mult
        simp only [mem_range, not_exists] at hnot_mult
        rcases Nat.even_or_odd k with heven | hodd
        · obtain ⟨r, rfl⟩ := heven
          have hm : (r + r) / 2 = r := by omega
          have hlt_r : ψ < (r : ℝ) * (2 * Real.pi) := by push_cast at hψk; linarith
          let n := ⌊ψ / (2 * Real.pi)⌋₊ + 1
          have hdiv0 : 0 ≤ ψ / (2 * Real.pi) := div_nonneg hψ0.le h2pi.le
          have hn_ge1 : 1 ≤ n := by omega
          have hn_le_r : n ≤ r := by
            have hfloor_lt : (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) < (r : ℝ) :=
              lt_of_le_of_lt (Nat.floor_le hdiv0) ((div_lt_iff₀ h2pi).mpr hlt_r)
            have : ⌊ψ / (2 * Real.pi)⌋₊ < r := Nat.cast_lt.mp hfloor_lt
            omega
          refine hnotA n (by
            dsimp [S_even, m]; rw [hm]; exact Finset.mem_Icc.mpr ⟨hn_ge1, hn_le_r⟩) ⟨?_, ?_⟩
          · have h1 : 2 * Real.pi * ((n : ℝ) - 1) ≤ ψ := by
              have : ((n : ℝ) - 1) = (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) := by dsimp [n]; push_cast; ring
              rw [this, mul_comm]
              exact (le_div_iff₀ h2pi).mp (Nat.floor_le hdiv0)
            refine lt_of_le_of_ne h1 fun heq ↦ hnot_mult (n - 1) ?_
            have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_ge1, Nat.cast_one]
            rw [this, heq]
          · have : (n : ℝ) = (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) + 1 := by dsimp [n]; push_cast; ring
            rw [this, mul_comm]
            exact (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one _)
        · obtain ⟨r, rfl⟩ := hodd
          have hm : (2 * r + 1) / 2 = r := by omega
          by_cases hlt_r : ψ < 2 * Real.pi * (r : ℝ)
          · let n := ⌊ψ / (2 * Real.pi)⌋₊ + 1
            have hdiv0 : 0 ≤ ψ / (2 * Real.pi) := div_nonneg hψ0.le h2pi.le
            have hn_ge1 : 1 ≤ n := by omega
            have hn_le_r : n ≤ r := by
              have hfloor_lt : (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) < (r : ℝ) :=
                lt_of_le_of_lt (Nat.floor_le hdiv0)
                  ((div_lt_iff₀ h2pi).mpr (by linarith))
              have : ⌊ψ / (2 * Real.pi)⌋₊ < r := Nat.cast_lt.mp hfloor_lt
              omega
            refine hnotA n (Finset.mem_Icc.mpr ⟨hn_ge1, by dsimp [m]; omega⟩) ⟨?_, ?_⟩
            · have h1 : 2 * Real.pi * ((n : ℝ) - 1) ≤ ψ := by
                have : ((n : ℝ) - 1) = (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) := by dsimp [n]; push_cast; ring
                rw [this, mul_comm]
                exact (le_div_iff₀ h2pi).mp (Nat.floor_le hdiv0)
              refine lt_of_le_of_ne h1 fun heq ↦ hnot_mult (n - 1) ?_
              have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_ge1, Nat.cast_one]
              rw [this, heq]
            · have : (n : ℝ) = (⌊ψ / (2 * Real.pi)⌋₊ : ℝ) + 1 := by dsimp [n]; push_cast; ring
              rw [this, mul_comm]
              exact (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one _)
          · push Not at hlt_r
            have hgt_r : 2 * Real.pi * (r : ℝ) < ψ :=
              lt_of_le_of_ne hlt_r fun heq ↦ hnot_mult r heq
            have hB : ψ ∈ B := by
              dsimp [B, m]
              rw [ite_eq_right_iff.mpr (by simp), hm]
              exact ⟨hgt_r, hψk⟩
            exact hnotB hB
      change ∀ᵐ ψ ∂μΨ, _
      rw [ae_iff]
      refine measure_mono_null (fun ψ hψ ↦ ?_) (measure_union_null hμΨ_supp h_null_diff)
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic,
        exists_prop] at hψ
      by_cases h0k : ψ ∈ Ioo 0 ((k : ℝ) * Real.pi)
      · right
        refine ⟨h0k, fun hpart ↦ ?_⟩
        apply hψ
        constructor
        · intro hcos
          simp only [mem_union, mem_iUnion, exists_prop] at hpart
          rcases hpart with ⟨j, hj, hAj⟩ | hBj
          · exact Or.inl ⟨j, hj, hAj, hcos⟩
          · exact Or.inr ⟨hBj, hcos⟩
        · rintro (⟨_, _, _, hcos⟩ | ⟨_, hcos⟩) <;> exact hcos
      · exact Or.inl h0k
    rw [measure_congr h_ae_partition]
    have h_disj_A : (S_even : Set ℕ).PairwiseDisjoint (fun j ↦ A j ∩ (Real.cos ⁻¹' Iic z)) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      ext ψ
      simp only [A, mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        nlinarith [h1.1.1, h1.1.2, h2.1, h2.2, Real.pi_pos]
      · exact hij rfl
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        nlinarith [h1.1.1, h1.1.2, h2.1, h2.2, Real.pi_pos]
    have h_disj_AB : Disjoint (⋃ j ∈ S_even, (A j ∩ (Real.cos ⁻¹' Iic z)))
        (B ∩ (Real.cos ⁻¹' Iic z)) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext ψ
      simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨j, hj, hAj, _⟩ hB _
      dsimp [B] at hB
      split_ifs at hB with heven
      · exact hB
      · have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        have h1 : ψ < 2 * Real.pi * (j : ℝ) := hAj.2
        have h2 : 2 * Real.pi * (m : ℝ) < ψ := hB.1
        nlinarith [Real.pi_pos]
    rw [measure_union h_disj_AB (hB_meas.inter (Real.measurable_cos measurableSet_Iic)),
      measure_biUnion_finset h_disj_A (fun j _ ↦
        measurableSet_Ioo.inter (Real.measurable_cos measurableSet_Iic))]
    have h_term_A : ∀ j ∈ S_even,
        μΨ (A j ∩ (Real.cos ⁻¹' Iic z)) =
          ENNReal.ofReal (∫ ψ in (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)..
            (2 * Real.pi * (j : ℝ) - Real.arccos z), scaledArccosDensity fX k ψ) := by
      intro j _
      have hset : A j ∩ (Real.cos ⁻¹' Iic z) =
          Icc (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)
            (2 * Real.pi * (j : ℝ) - Real.arccos z) := by
        ext ψ
        simp only [A, mem_inter_iff, mem_Ioo, mem_preimage, mem_Iic]
        constructor
        · rintro ⟨⟨h1, h2⟩, hcos⟩
          exact (cos_le_iff_mem_period h1 h2 hz1 hz2.le).mp hcos
        · intro hmem
          have h1 : 2 * Real.pi * ((j : ℝ) - 1) < ψ := by linarith [hmem.1]
          have h2 : ψ < 2 * Real.pi * (j : ℝ) := by linarith [hmem.2]
          exact ⟨⟨h1, h2⟩, (cos_le_iff_mem_period h1 h2 hz1 hz2.le).mpr hmem⟩
      have hab : 2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z ≤
          2 * Real.pi * (j : ℝ) - Real.arccos z := by linarith
      rw [hset, withDensity_Icc_eq_Ioc hab, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hΨ_int.integrableOn
          (Filter.Eventually.of_forall (scaledArccosDensity_nonneg hf_nn k)),
        intervalIntegral.integral_of_le hab]
    have h_term_B : μΨ (B ∩ (Real.cos ⁻¹' Iic z)) =
        ENNReal.ofReal (if Even k then 0 else
          ∫ ψ in (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z)..((k : ℝ) * Real.pi),
            scaledArccosDensity fX k ψ) := by
      dsimp [B]
      split_ifs with heven
      · simp
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp heven
        have hm : (2 * r + 1) / 2 = r := by omega
        have hset : Ioo (2 * Real.pi * (m : ℝ)) (((2 * r + 1 : ℕ) : ℝ) * Real.pi) ∩
            (Real.cos ⁻¹' Iic z) =
            Ico (2 * Real.pi * (r : ℝ) + Real.arccos z) (((2 * r + 1 : ℕ) : ℝ) * Real.pi) := by
          ext ψ
          simp only [m, hm, mem_inter_iff, mem_Ioo, mem_preimage, mem_Iic, mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2⟩, hcos⟩
            exact (cos_le_iff_mem_half_period h1 h2 hz1 hz2.le).mp hcos
          · intro hmem
            have h1 : 2 * Real.pi * (r : ℝ) < ψ := by linarith [hmem.1]
            exact ⟨⟨h1, hmem.2⟩, (cos_le_iff_mem_half_period h1 hmem.2 hz1 hz2.le).mpr hmem⟩
        have hab : 2 * Real.pi * (r : ℝ) + Real.arccos z ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; linarith
        rw [hset, withDensity_Ico_eq_Ioc hab, withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hΨ_int.integrableOn
            (Filter.Eventually.of_forall (scaledArccosDensity_nonneg hf_nn (2 * r + 1))),
          ← intervalIntegral.integral_of_le hab, hm]
    have hterm_nn : ∀ j ∈ S_even,
        0 ≤ ∫ ψ in (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)..
          (2 * Real.pi * (j : ℝ) - Real.arccos z), scaledArccosDensity fX k ψ := by
      intro j _
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_nonneg measurableSet_Ioc fun ψ _ ↦ scaledArccosDensity_nonneg hf_nn k ψ
    have hB_nn : 0 ≤ (if Even k then 0 else
        ∫ ψ in (2 * Real.pi * ((k / 2 : ℕ) : ℝ) + Real.arccos z)..((k : ℝ) * Real.pi),
          scaledArccosDensity fX k ψ) := by
      by_cases heven : Even k
      · simp [heven]
      · simp only [heven, ↓reduceIte]
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp heven
        have hm : (2 * r + 1) / 2 = r := by omega
        have hab : 2 * Real.pi * (((2 * r + 1) / 2 : ℕ) : ℝ) + Real.arccos z ≤
            ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
          rw [hm]; push_cast; nlinarith [Real.pi_pos]
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_nonneg measurableSet_Ioc fun ψ _ ↦
          scaledArccosDensity_nonneg hf_nn (2 * r + 1) ψ
    rw [Finset.sum_congr rfl h_term_A, h_term_B,
      ← ENNReal.ofReal_sum_of_nonneg hterm_nn,
      ← ENNReal.ofReal_add (Finset.sum_nonneg hterm_nn) hB_nn,
      (integral_chebyshevTransformedPDFReal_Icc hf_meas hΨ_int hz1 hz2.le).2]
  have hint_Ioc := (integral_chebyshevTransformedPDFReal_Icc hf_meas hΨ_int
    (by norm_num : (-1 : ℝ) ≤ 1) le_rfl).1
  have hint_full : Integrable (chebyshevTransformedPDFReal fX k) volume := by
    rw [← integrableOn_univ]
    have huniv : (univ : Set ℝ) = Ioc (-1 : ℝ) 1 ∪ (Ioc (-1 : ℝ) 1)ᶜ := (union_compl_self _).symm
    rw [huniv]
    refine hint_Ioc.union (IntegrableOn.congr_fun integrableOn_zero (fun t ht ↦ ?_)
      measurableSet_Ioc.compl)
    have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ ht ⟨h.1, h.2.le⟩
    exact (chebyshevTransformedPDFReal_of_notMem_Ioo hnot).symm
  have hint_one : ∫ t, chebyshevTransformedPDFReal fX k t = 1 := by
    let zseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hzseq_mem : ∀ n, zseq n ∈ Ico (-1 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      have hgt : 0 < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by dsimp [zseq]; linarith, by dsimp [zseq]; linarith⟩
    have hzseq_mono : Monotone zseq := by
      intro a b hab
      dsimp [zseq]
      have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
      linarith
    have hunion_Iio : Iio (1 : ℝ) = ⋃ n, Iic (zseq n) := by
      ext t; simp only [Set.mem_Iio, mem_iUnion, Set.mem_Iic]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - t))
        refine ⟨n, ?_⟩
        have h1t : 0 < 1 - t := sub_pos.mpr ht
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle1 : 1 ≤ (n : ℝ) * (1 - t) := (div_le_iff₀ h1t).mp hn.le
        have hle2 : 1 / ((n : ℝ) + 2) ≤ 1 - t :=
          (div_le_iff₀ hpos).mpr (by nlinarith)
        dsimp [zseq]; linarith
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (hzseq_mem n).2
    have hlhs : Tendsto (fun n ↦ (μΨ.map Real.cos) (Iic (zseq n))) atTop
        (𝓝 ((μΨ.map Real.cos) (Iio 1))) := by
      rw [hunion_Iio]
      exact tendsto_measure_iUnion_atTop fun a b hab ↦ Iic_subset_Iic.mpr (hzseq_mono hab)
    have hIio_eq_one : (μΨ.map Real.cos) (Iio 1) = 1 := by
      have hsingle : (μΨ.map Real.cos) {1} = 0 := by
        rw [Measure.map_apply Real.measurable_cos (measurableSet_singleton 1)]
        refine measure_mono_null (fun ψ hψ ↦ ?_)
          ((Set.countable_range (fun n : ℤ ↦ (n : ℝ) * (2 * Real.pi))).measure_zero μΨ)
        simp only [Set.mem_preimage, mem_singleton_iff] at hψ
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (x := ψ)).mp hψ
        exact ⟨n, by linarith⟩
      have hIic1 : (μΨ.map Real.cos) (Iic 1) = 1 := by
        rw [Measure.map_apply Real.measurable_cos measurableSet_Iic]
        have huniv : Real.cos ⁻¹' Iic 1 = Set.univ := by
          ext ψ; simp [Real.cos_le_one]
        rw [huniv, @measure_univ _ _ μΨ hprobΨ]
      rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton 1),
        hsingle, add_zero] at hIic1
      exact hIic1
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal
        (∫ t in (-1 : ℝ)..(zseq n), chebyshevTransformedPDFReal fX k t)) atTop
        (𝓝 (ENNReal.ofReal (∫ t, chebyshevTransformedPDFReal fX k t))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hunion_Ioo : (⋃ n, Ioc (-1 : ℝ) (zseq n)) = Ioo (-1 : ℝ) 1 := by
        ext t; simp only [mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨n, h1, h2⟩; exact ⟨h1, lt_of_le_of_lt h2 (hzseq_mem n).2⟩
        · rintro ⟨h1, h2⟩
          have ht : t ∈ ⋃ n, Iic (zseq n) := by rw [← hunion_Iio]; exact h2
          obtain ⟨n, hn⟩ := mem_iUnion.mp ht
          exact ⟨n, h1, hn⟩
      have hfull_eq : ∫ t, chebyshevTransformedPDFReal fX k t =
          ∫ t in Ioo (-1 : ℝ) 1, chebyshevTransformedPDFReal fX k t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          chebyshevTransformedPDFReal_of_notMem_Ioo ht).symm
      rw [hfull_eq, ← hunion_Ioo]
      have hseq_eq : (fun n ↦ ∫ t in (-1 : ℝ)..(zseq n), chebyshevTransformedPDFReal fX k t) =
          fun n ↦ ∫ t in Ioc (-1 : ℝ) (zseq n), chebyshevTransformedPDFReal fX k t := by
        ext n; exact intervalIntegral.integral_of_le (hzseq_mem n).1
      rw [hseq_eq]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
        (fun a b hab ↦ Ioc_subset_Ioc_right (hzseq_mono hab))
        (by rw [hunion_Ioo]; exact hint_full.integrableOn)
    have heq_seq : (fun n ↦ (μΨ.map Real.cos) (Iic (zseq n))) =
        (fun n ↦
          ENNReal.ofReal (∫ t in (-1 : ℝ)..(zseq n), chebyshevTransformedPDFReal fX k t)) := by
      ext n; exact h_cdf_Ico (zseq n) (hzseq_mem n)
    rw [heq_seq] at hlhs
    have hlim_eq := tendsto_nhds_unique hlhs hrhs
    rw [hIio_eq_one] at hlim_eq
    exact ENNReal.ofReal_eq_one.mp hlim_eq.symm
  let ν : Measure ℝ := volume.withDensity (chebyshevTransformedPDF fX k)
  have hprobν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal hint_full
      (Filter.Eventually.of_forall (chebyshevTransformedPDFReal_nonneg hf_nn k)) hint_one
  refine Measure.ext_of_Iic _ _ fun z ↦ ?_
  by_cases hlt : z < -1
  · have h1 : (μΨ.map Real.cos) (Iic z) = 0 := by
      rw [Measure.map_apply Real.measurable_cos measurableSet_Iic]
      have hempty : Real.cos ⁻¹' Iic z = ∅ := by
        ext ψ; simp only [Set.mem_preimage, Set.mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hlt (Real.neg_one_le_cos ψ)
      rw [hempty, measure_empty]
    have h2 : ν (Iic z) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic]
      refine setLIntegral_ofReal_zero_of_forall measurableSet_Iic fun t ht ↦ ?_
      have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ not_lt.mpr (le_of_lt (lt_of_le_of_lt ht hlt)) h.1
      exact chebyshevTransformedPDFReal_of_notMem_Ioo hnot
    exact h1.trans h2.symm
  · push Not at hlt
    by_cases hge : 1 ≤ z
    · have h1 : (μΨ.map Real.cos) (Iic z) = 1 := by
        rw [Measure.map_apply Real.measurable_cos measurableSet_Iic]
        have huniv : Real.cos ⁻¹' Iic z = Set.univ := by
          ext ψ; simp [le_trans (Real.cos_le_one ψ) hge]
        rw [huniv, @measure_univ _ _ μΨ hprobΨ]
      have h2 : ν (Iic z) = 1 := by
        have hcompl : ν (Iic z)ᶜ = 0 := by
          rw [withDensity_apply _ measurableSet_Iic.compl]
          refine setLIntegral_ofReal_zero_of_forall measurableSet_Iic.compl fun t ht ↦ ?_
          simp only [mem_compl_iff, Set.mem_Iic, not_le] at ht
          have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ not_lt.mpr (le_trans h.2.le hge) ht
          exact chebyshevTransformedPDFReal_of_notMem_Ioo hnot
        have hadd := measure_add_measure_compl (μ := ν) (s := Iic z) measurableSet_Iic
        rw [hcompl, add_zero, @measure_univ _ _ ν hprobν] at hadd
        exact hadd
      exact h1.trans h2.symm
    · push Not at hge
      rw [h_cdf_Ico z ⟨hlt, hge⟩]
      symm
      have hpdf_fn : chebyshevTransformedPDF fX k =
          fun z ↦ ENNReal.ofReal (chebyshevTransformedPDFReal fX k z) :=
        funext (chebyshevTransformedPDF_def fX k)
      rw [hpdf_fn, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
          (Filter.Eventually.of_forall (chebyshevTransformedPDFReal_nonneg hf_nn k))]
      congr 1
      rw [intervalIntegral.integral_of_le hlt]
      have hIic : Iic z = Ioc (-1 : ℝ) z ∪ Iic (-1 : ℝ) := by
        ext t; simp only [Set.mem_Iic, mem_union, Set.mem_Ioc]
        constructor
        · intro ht
          rcases le_or_gt t (-1) with ht1 | ht1
          · exact Or.inr ht1
          · exact Or.inl ⟨ht1, ht⟩
        · rintro (⟨_, ht⟩ | ht)
          · exact ht
          · exact le_trans ht hlt
      have hdisj : Disjoint (Ioc (-1 : ℝ) z) (Iic (-1 : ℝ)) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        ext t; simp only [mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, mem_empty_iff_false, iff_false,
          not_and]
        rintro ⟨h1, _⟩ h2; linarith
      rw [hIic,
        setIntegral_union hdisj measurableSet_Iic hint_full.integrableOn hint_full.integrableOn]
      have hzero2 : ∫ t in Iic (-1 : ℝ), chebyshevTransformedPDFReal fX k t = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          chebyshevTransformedPDFReal_of_notMem_Ioo ?_
        simp only [mem_Ioo, not_and_or, not_lt]
        exact Or.inl ht
      rw [hzero2, add_zero]

/-- `T_k(X)` admits a probability density with respect to Lebesgue measure for `1 ≤ k`,
equal Lebesgue-a.e. to `chebyshevTransformedPDF fX k` (Lemma 3.2). -/
theorem hasPDF_chebyshevT_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hf_meas : Measurable fX) (hf_nn : ∀ x, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0) (hf_int : ∫ x, fX x = 1)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasPDF (fun ω ↦ (T ℝ k).eval (X ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_chebyshevTransformedPDF hf_meas k).aemeasurable
    (hasLaw_chebyshevT_of_hasLaw_withDensity hf_meas hf_nn hf_supp hf_int hX hk)

end

end Papers.arxiv_2310_17039
