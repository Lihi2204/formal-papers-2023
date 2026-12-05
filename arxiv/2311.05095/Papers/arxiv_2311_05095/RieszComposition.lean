module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselComposition

import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The Riesz Composition Formula (Theorem 4.2), Necessity (Remark 4.3), and Remark 4.4

This module formalizes the Riesz composition formula (Theorem 4.2, equations `(4.5)`–`(4.7)`
and `(1.1)`–`(1.2)`) derived via the `λ ↓ 0` limit of the Bessel composition formula, the
necessity of the parameter bounds `Re(α), Re(β), Re(α + β) ∈ (0, n / 2)` (Remark 4.3), and the
independent heat-kernel subordination proof (Remark 4.4) from Section 4 (`main.tex:1149–1243`) of
Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the Riesz
Composition Formula"* (`arXiv:2311.05095v1`, `main.tex`), under
standard Lean axioms.

## Main declarations

* **The Riesz composition formula (Theorem 4.2)**:
  `rieszPotentialKernel_convolution`, `rieszComposition`, `rieszComposition_real`.
* **Necessity of parameter bounds (Remark 4.3)**:
  `not_integrableOn_subord_limit_of_ge`, `not_integrable_rieszComposition_of_nonpos_left`,
  `not_integrable_rieszComposition_of_nonpos_right`, `not_integrable_rieszComposition_of_sum_ge`,
  `integrable_rieszComposition_iff`.
* **Heat-kernel subordination proof of Riesz composition (Remark 4.4)**:
  `rieszPotentialKernel_convolution_via_heatKernel`, `rieszComposition_via_heatKernel`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 1, eqs. `(1.1)`–`(1.2)` and Section 4, Theorem 4.2 (eqs. `(4.5)`–`(4.7)`,
  lines 1150–1177): `rieszPotentialKernel_convolution`, `rieszComposition`,
  `rieszComposition_real`.
* Section 4, Remark 4.3 (lines 1181–1189):
  `not_integrableOn_subord_limit_of_ge`, `not_integrable_rieszComposition_of_nonpos_left`,
  `not_integrable_rieszComposition_of_nonpos_right`, `not_integrable_rieszComposition_of_sum_ge`,
  `integrable_rieszComposition_iff`.
* Section 4, Remark 4.4 (lines 1193–1243):
  `rieszPotentialKernel_convolution_via_heatKernel`, `rieszComposition_via_heatKernel`.

## Formalization notes

None (the Remark 4.5 `(4.17)` discrepancy is documented in `BesselComposition.lean`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform Laplacian LinearPMap Real

namespace Papers.arxiv_2311_05095

/-! ### 2. The Riesz Composition Formula `(4.5)`–`(4.7)` (Theorem 4.2) -/

section RieszComposition

private lemma norm_sub_bounds_of_mem_closedBall {n : ℕ}
    {x y x' : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hxy : 2 * r ≤ ‖x - y‖) (hx' : x' ∈ closedBall x r) :
    r ≤ ‖x' - y‖ ∧ ‖x' - y‖ ≤ ‖x - y‖ + r := by
  have h1 : ‖x' - x‖ ≤ r := by simpa [dist_eq_norm] using hx'
  have h2 : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y‖ :=
    (show ‖x - y‖ = ‖-(x' - x) + (x' - y)‖ by congr 1; abel) ▸
      (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have h3 : ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - y‖ :=
    (show ‖x' - y‖ = ‖(x' - x) + (x - y)‖ by congr 1; abel) ▸ norm_add_le _ _
  exact ⟨by linarith, by linarith⟩

private lemma norm_sub_bounds_of_far {n : ℕ} (x y x' : EuclideanSpace ℝ (Fin n))
    (hx' : x' ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * max ‖x‖ ‖y‖ + 1))ᶜ) :
    ‖x'‖ / 2 ≤ ‖x - x'‖ ∧ ‖x - x'‖ ≤ 2 * ‖x'‖ ∧
      ‖x'‖ / 2 ≤ ‖x' - y‖ ∧ ‖x' - y‖ ≤ 2 * ‖x'‖ := by
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx'
  have hx : ‖x‖ ≤ ‖x'‖ / 2 := by linarith [le_max_left ‖x‖ ‖y‖]
  have hy : ‖y‖ ≤ ‖x'‖ / 2 := by linarith [le_max_right ‖x‖ ‖y‖]
  have h1 : ‖x'‖ - ‖x‖ ≤ ‖x - x'‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le x' x
  have h2 : ‖x - x'‖ ≤ ‖x‖ + ‖x'‖ := norm_sub_le x x'
  have h3 : ‖x'‖ - ‖y‖ ≤ ‖x' - y‖ := norm_sub_norm_le x' y
  have h4 : ‖x' - y‖ ≤ ‖x'‖ + ‖y‖ := norm_sub_le x' y
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma rpow_bounds_of_Icc {u₁ u₂ t : ℝ} (hu₁ : 0 < u₁)
    (ht₁ : u₁ ≤ t) (ht₂ : t ≤ u₂) (p : ℝ) :
    min (u₁ ^ p) (u₂ ^ p) ≤ t ^ p ∧ t ^ p ≤ max (u₁ ^ p) (u₂ ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hu₁.le ht₁ hp),
      (Real.rpow_le_rpow (hu₁.trans_le ht₁).le ht₂ hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hu₁.trans_le ht₁) ht₂ hp),
      (Real.rpow_le_rpow_of_nonpos hu₁ ht₁ hp).trans (le_max_left _ _)⟩

private lemma integrable_norm_sub_rpow_mul_norm_sub_rpow {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      ‖x - x'‖ ^ (2 * a - (n : ℝ)) * ‖x' - y‖ ^ (2 * b - (n : ℝ))) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_pos hn
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by simp
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦
    ‖x - x'‖ ^ (2 * a - (n : ℝ)) * ‖x' - y‖ ^ (2 * b - (n : ℝ))
  have hmeas : AEStronglyMeasurable f volume :=
    ((((continuous_const.sub continuous_id).norm.measurable.pow_const _).mul
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _))).aestronglyMeasurable
  let r : ℝ := ‖x - y‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  let R : ℝ := 2 * max ‖x‖ ‖y‖ + 1
  have hR : 0 < R := by positivity
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall x r
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) := closedBall y r
  let S₃ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ (S₁ ∪ S₂)
  let S₄ : Set (EuclideanSpace ℝ (Fin n)) := (closedBall 0 R)ᶜ
  have hS₁ : IntegrableOn f S₁ := by
    let M₁ : ℝ := max (r ^ (2 * b - (n : ℝ))) ((‖x - y‖ + r) ^ (2 * b - (n : ℝ)))
    have hint1 : IntegrableOn (fun x' ↦ M₁ * ‖x - x'‖ ^ (2 * a - (n : ℝ))) (ball x (r + 1)) :=
      (TauCeti.integrableOn_norm_sub_rpow_ball (by rw [hfin]; linarith) x).const_mul M₁
    refine (hint1.mono_set (closedBall_subset_ball (by linarith))).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x' hx'
    obtain ⟨hlo, hhi⟩ := norm_sub_bounds_of_mem_closedBall (y := y) (by dsimp [r]; linarith) hx'
    have hbd := (rpow_bounds_of_Icc hr hlo hhi (2 * b - (n : ℝ))).2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc ‖x - x'‖ ^ (2 * a - (n : ℝ)) * ‖x' - y‖ ^ (2 * b - (n : ℝ))
        ≤ ‖x - x'‖ ^ (2 * a - (n : ℝ)) * M₁ :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M₁ * ‖x - x'‖ ^ (2 * a - (n : ℝ)) := mul_comm _ _
  have hS₂ : IntegrableOn f S₂ := by
    let M₂ : ℝ := max (r ^ (2 * a - (n : ℝ))) ((‖y - x‖ + r) ^ (2 * a - (n : ℝ)))
    have hint2 : IntegrableOn (fun x' ↦ M₂ * ‖y - x'‖ ^ (2 * b - (n : ℝ))) (ball y (r + 1)) :=
      (TauCeti.integrableOn_norm_sub_rpow_ball (by rw [hfin]; linarith) y).const_mul M₂
    refine (hint2.mono_set (closedBall_subset_ball (by linarith))).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x' hx'
    obtain ⟨hlo, hhi⟩ := norm_sub_bounds_of_mem_closedBall (y := x)
      (by dsimp [r]; rw [norm_sub_rev]; linarith) hx'
    have hbd := (rpow_bounds_of_Icc hr hlo hhi (2 * a - (n : ℝ))).2
    rw [norm_sub_rev] at hbd
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)), ← norm_sub_rev y x']
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (norm_nonneg _) _)
  have hS₃ : IntegrableOn f S₃ := by
    let M₃ : ℝ := max (r ^ (2 * a - (n : ℝ))) ((‖x‖ + R) ^ (2 * a - (n : ℝ))) *
      max (r ^ (2 * b - (n : ℝ))) ((R + ‖y‖) ^ (2 * b - (n : ℝ)))
    have hS₃_meas : MeasurableSet S₃ :=
      isClosed_closedBall.measurableSet.diff
        (isClosed_closedBall.measurableSet.union isClosed_closedBall.measurableSet)
    have hS₃_fin : volume S₃ < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := M₃) (hs := hS₃_fin.ne)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS₃_meas] with x' hx'
    simp only [S₃, S₁, S₂, Set.mem_sdiff, mem_union, mem_closedBall,
      dist_eq_norm, sub_zero, not_or, not_le] at hx'
    have h1_hi : ‖x - x'‖ ≤ ‖x‖ + R := (norm_sub_le x x').trans (by linarith [hx'.1])
    have h2_hi : ‖x' - y‖ ≤ R + ‖y‖ := (norm_sub_le x' y).trans (by linarith [hx'.1])
    have hb1 := (rpow_bounds_of_Icc hr (by simpa [norm_sub_rev] using hx'.2.1.le)
      h1_hi (2 * a - (n : ℝ))).2
    have hb2 := (rpow_bounds_of_Icc hr hx'.2.2.le h2_hi (2 * b - (n : ℝ))).2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul hb1 hb2 (Real.rpow_nonneg (norm_nonneg _) _)
      ((le_max_left _ _).trans' (Real.rpow_nonneg hr.le _))
  have hS₄ : IntegrableOn f S₄ := by
    let C₁ : ℝ := max ((1 / 2 : ℝ) ^ (2 * a - (n : ℝ))) ((2 : ℝ) ^ (2 * a - (n : ℝ)))
    let C₂ : ℝ := max ((1 / 2 : ℝ) ^ (2 * b - (n : ℝ))) ((2 : ℝ) ^ (2 * b - (n : ℝ)))
    have hint4 : IntegrableOn (fun x' : EuclideanSpace ℝ (Fin n) ↦
        (C₁ * C₂) * ‖x'‖ ^ (2 * (a + b) - 2 * (n : ℝ))) S₄ :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mpr
        (by rw [hfin]; linarith)).const_mul (C₁ * C₂)
    refine hint4.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x' hx'
    have hx'0 : 0 < ‖x'‖ := by
      simp only [S₄, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx'; linarith
    obtain ⟨h1a, h1b, h2a, h2b⟩ := norm_sub_bounds_of_far x y x' hx'
    have hbd1 : ‖x - x'‖ ^ (2 * a - (n : ℝ)) ≤ C₁ * ‖x'‖ ^ (2 * a - (n : ℝ)) := by
      have hb1 := (rpow_bounds_of_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        ((le_div_iff₀ hx'0).mpr (by linarith))
        ((div_le_iff₀ hx'0).mpr h1b) (2 * a - (n : ℝ))).2
      rw [Real.div_rpow (norm_nonneg _) hx'0.le, div_le_iff₀ (Real.rpow_pos_of_pos hx'0 _)] at hb1
      exact hb1
    have hbd2 : ‖x' - y‖ ^ (2 * b - (n : ℝ)) ≤ C₂ * ‖x'‖ ^ (2 * b - (n : ℝ)) := by
      have hb2 := (rpow_bounds_of_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        ((le_div_iff₀ hx'0).mpr (by linarith))
        ((div_le_iff₀ hx'0).mpr h2b) (2 * b - (n : ℝ))).2
      rw [Real.div_rpow (norm_nonneg _) hx'0.le, div_le_iff₀ (Real.rpow_pos_of_pos hx'0 _)] at hb2
      exact hb2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc ‖x - x'‖ ^ (2 * a - (n : ℝ)) * ‖x' - y‖ ^ (2 * b - (n : ℝ))
        ≤ (C₁ * ‖x'‖ ^ (2 * a - (n : ℝ))) * (C₂ * ‖x'‖ ^ (2 * b - (n : ℝ))) :=
          mul_le_mul hbd1 hbd2 (Real.rpow_nonneg (norm_nonneg _) _)
            (mul_nonneg ((le_max_right _ _).trans' (Real.rpow_nonneg zero_le_two _))
              (Real.rpow_nonneg (norm_nonneg _) _))
      _ = (C₁ * C₂) * (‖x'‖ ^ (2 * a - (n : ℝ)) * ‖x'‖ ^ (2 * b - (n : ℝ))) := by ring
      _ = (C₁ * C₂) * ‖x'‖ ^ (2 * (a + b) - 2 * (n : ℝ)) := by
          rw [← Real.rpow_add hx'0]; congr 2; ring
  have huniv : S₁ ∪ S₂ ∪ S₃ ∪ S₄ = univ := by
    ext x'; simp only [S₃, S₄, mem_union, Set.mem_sdiff, mem_compl_iff, mem_univ, iff_true]; tauto
  rw [← integrableOn_univ, ← huniv]
  exact ((hS₁.union hS₂).union hS₃).union hS₄

/-- **Theorem 4.2 (Normalized Kernel Form)**: for all `n ≥ 1`, `0 < α.re, 0 < β.re`,
`(α + β).re < n / 2`, and `x ≠ y`, `(R_{2α} * R_{2β})(x - y) = R_{2(α+β)}(x - y)`. -/
theorem rieszPotentialKernel_convolution {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hαβ : (α + β).re < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
        rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y)) volume ∧
      ∫ x' : EuclideanSpace ℝ (Fin n),
        rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y) =
      rieszPotentialKernel n (α + β) (x - y) := by
  have hαn : α.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hβn : β.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  let Cα : ℝ := Real.pi ^ (-(n : ℝ) / 2) *
    (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖))
  let Cβ : ℝ := Real.pi ^ (-(n : ℝ) / 2) *
    (Real.Gamma ((n : ℝ) / 2 - β.re) / (2 ^ (2 * β.re) * ‖Complex.Gamma β‖))
  have hCα : 0 ≤ Cα := mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
    (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hαn)).le
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)))
  have hCβ : 0 ≤ Cβ := mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
    (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hβn)).le
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)))
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦
    (Cα * Cβ) * (‖x - x'‖ ^ (2 * α.re - (n : ℝ)) * ‖x' - y‖ ^ (2 * β.re - (n : ℝ)))
  have hF_int : Integrable F volume :=
    (integrable_norm_sub_rpow_mul_norm_sub_rpow hn hα hβ hαβ hxy).const_mul (Cα * Cβ)
  let u : ℕ → ℂ := fun k ↦ -(((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)
  have hu_re : ∀ k : ℕ, (u k).re < 0 := fun k ↦ by
    simp only [u, Complex.neg_re, Complex.ofReal_re, neg_lt_zero, inv_pos]; positivity
  have hu_lim : Tendsto u atTop (𝓝[{z : ℂ | z.re < 0}] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hu_re⟩
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using (Complex.continuous_ofReal.tendsto 0).comp h0 |>.neg
  have hlim_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦
        besselPotentialKernel n α (u k) (x - x') * besselPotentialKernel n β (u k) (x' - y))
        atTop (𝓝 (rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y))) :=
    (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦
      ((tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel hα hαn
        (sub_ne_zero.mpr hx'x.symm)).comp hu_lim).mul
        ((tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel hβ hβn
          (sub_ne_zero.mpr hx'y)).comp hu_lim)
  have hbound : ∀ k : ℕ, ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      ‖besselPotentialKernel n α (u k) (x - x') * besselPotentialKernel n β (u k) (x' - y)‖ ≤
        F x' := fun k ↦
    (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦ by
      rw [norm_mul]
      have h1 := (norm_besselPotentialKernel_lt_sharp hα hαn (hu_re k)
        (sub_ne_zero.mpr hx'x.symm)).le
      have h2 := (norm_besselPotentialKernel_lt_sharp hβ hβn (hu_re k)
        (sub_ne_zero.mpr hx'y)).le
      calc ‖besselPotentialKernel n α (u k) (x - x')‖ *
              ‖besselPotentialKernel n β (u k) (x' - y)‖
          ≤ (Cα * ‖x - x'‖ ^ (2 * α.re - (n : ℝ))) *
              (Cβ * ‖x' - y‖ ^ (2 * β.re - (n : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCα (Real.rpow_nonneg (norm_nonneg _) _))
        _ = F x' := by dsimp only [F]; ring
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      besselPotentialKernel n α (u k) (x - x') * besselPotentialKernel n β (u k) (x' - y))
      volume := fun k ↦
    (integrable_besselPotentialKernel_mul_besselPotentialKernel hα hβ
      (neg_ofReal_notMem_Ici (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)) hxy).1
  have hdct := tendsto_integral_filter_of_dominated_convergence F
    (Eventually.of_forall hmeas_k) (Eventually.of_forall hbound) hF_int hlim_ae
  have hint_eq : ∀ k : ℕ,
      (∫ x' : EuclideanSpace ℝ (Fin n),
        besselPotentialKernel n α (u k) (x - x') * besselPotentialKernel n β (u k) (x' - y)) =
      besselPotentialKernel n (α + β) (u k) (x - y) := fun k ↦
    besselPotentialKernel_convolution hα hβ
      (neg_ofReal_notMem_Ici (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)) hxy
  have hrhs_lim : Tendsto (fun k : ℕ ↦ besselPotentialKernel n (α + β) (u k) (x - y))
      atTop (𝓝 (rieszPotentialKernel n (α + β) (x - y))) :=
    (tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel
      (add_pos hα hβ) hαβ (sub_ne_zero.mpr hxy)).comp hu_lim
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas_k hlim_ae,
    hasFiniteIntegral_of_dominated_convergence hF_int.2 hbound hlim_ae⟩, ?_⟩
  simp_rw [hint_eq] at hdct
  exact tendsto_nhds_unique hdct hrhs_lim

/-- **Theorem 4.2 (`(4.5)`–`(4.7)`, The Riesz Composition Formula)**:
for all `n ≥ 1`, `α, β ∈ ℂ` with `Re(α), Re(β), Re(α + β) ∈ (0, n / 2)`, and `x ≠ y`,
`∫ x', |x - x'|^{2α - n} |x' - y|^{2β - n} dx' = k_{α,β,n} |x - y|^{2α + 2β - n}`. -/
theorem rieszComposition {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hαβ : (α + β).re < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ)) =
      rieszCompConst α β n * (‖x - y‖ : ℂ) ^ (2 * α + 2 * β - (n : ℂ)) := by
  have hαn : α.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hβn : β.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hGa : rieszGamma α n ≠ 0 := rieszGamma_ne_zero hα hαn
  have hGb : rieszGamma β n ≠ 0 := rieszGamma_ne_zero hβ hβn
  have hconv := (rieszPotentialKernel_convolution hn hα hβ hαβ hxy).2
  have hmul := congrArg (fun w : ℂ ↦ (rieszGamma α n * rieszGamma β n) * w) hconv
  have hL : (rieszGamma α n * rieszGamma β n) *
      ∫ x' : EuclideanSpace ℝ (Fin n),
        rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y) =
      ∫ x' : EuclideanSpace ℝ (Fin n),
        (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x' ↦ ?_)
    simp only [rieszPotentialKernel_apply]
    calc (rieszGamma α n * rieszGamma β n) *
          (((rieszGamma α n)⁻¹ * (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ))) *
            ((rieszGamma β n)⁻¹ * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))))
        = (rieszGamma α n * (rieszGamma α n)⁻¹) * (rieszGamma β n * (rieszGamma β n)⁻¹) *
            ((‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hGa, mul_inv_cancel₀ hGb, one_mul, one_mul]
  have hR : (rieszGamma α n * rieszGamma β n) * rieszPotentialKernel n (α + β) (x - y) =
      rieszCompConst α β n * (‖x - y‖ : ℂ) ^ (2 * α + 2 * β - (n : ℂ)) := by
    rw [rieszPotentialKernel_apply, rieszCompConst_eq_div_rieszGamma hα hβ hαβ, div_eq_mul_inv]
    have hexp : 2 * (α + β) - (n : ℂ) = 2 * α + 2 * β - (n : ℂ) := by ring
    rw [hexp]; ring
  exact hL.symm.trans (hmul.trans hR)

/-- Real-valued Riesz composition formula `(4.5)`–`(4.7)` for `α, β, α + β ∈ (0, n / 2)`. -/
theorem rieszComposition_real {n : ℕ} (hn : 0 < n) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      ‖x - x'‖ ^ (2 * α - (n : ℝ)) * ‖x' - y‖ ^ (2 * β - (n : ℝ)) =
      rieszCompConstReal α β n * ‖x - y‖ ^ (2 * α + 2 * β - (n : ℝ)) := by
  have hC := congrArg Complex.re (rieszComposition hn (α := (α : ℂ)) (β := (β : ℂ))
    (by simpa using hα) (by simpa using hβ) (by simpa using hαβ) hxy)
  have hL : (∫ x' : EuclideanSpace ℝ (Fin n),
      (‖x - x'‖ : ℂ) ^ (2 * (α : ℂ) - (n : ℂ)) *
        (‖x' - y‖ : ℂ) ^ (2 * (β : ℂ) - (n : ℂ))).re =
      ∫ x' : EuclideanSpace ℝ (Fin n),
        ‖x - x'‖ ^ (2 * α - (n : ℝ)) * ‖x' - y‖ ^ (2 * β - (n : ℝ)) := by
    rw [← RCLike.re_to_complex, ← integral_re]
    · refine integral_congr_ae (.of_forall fun x' ↦ ?_)
      have h1 : (‖x - x'‖ : ℂ) ^ (2 * (α : ℂ) - (n : ℂ)) =
          ((‖x - x'‖ ^ (2 * α - (n : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (norm_nonneg _)]; simp
      have h2 : (‖x' - y‖ : ℂ) ^ (2 * (β : ℂ) - (n : ℂ)) =
          ((‖x' - y‖ ^ (2 * β - (n : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (norm_nonneg _)]; simp
      dsimp only; rw [h1, h2, ← Complex.ofReal_mul]; simp
    · have hmeas : AEStronglyMeasurable (fun x' : EuclideanSpace ℝ (Fin n) ↦
          (‖x - x'‖ : ℂ) ^ (2 * (α : ℂ) - (n : ℂ)) *
            (‖x' - y‖ : ℂ) ^ (2 * (β : ℂ) - (n : ℂ))) volume :=
        (((measurable_cpow_const_left _).comp
          (Complex.continuous_ofReal.comp
            (continuous_const.sub continuous_id).norm).measurable).mul
          ((measurable_cpow_const_left _).comp
            (Complex.continuous_ofReal.comp
              (continuous_id.sub continuous_const).norm).measurable)).aestronglyMeasurable
      refine ⟨hmeas, (integrable_norm_sub_rpow_mul_norm_sub_rpow hn hα hβ hαβ hxy).2.congr' ?_⟩
      filter_upwards with x'
      have h1 : (‖x - x'‖ : ℂ) ^ (2 * (α : ℂ) - (n : ℂ)) =
          ((‖x - x'‖ ^ (2 * α - (n : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (norm_nonneg _)]; simp
      have h2 : (‖x' - y‖ : ℂ) ^ (2 * (β : ℂ) - (n : ℂ)) =
          ((‖x' - y‖ ^ (2 * β - (n : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (norm_nonneg _)]; simp
      rw [h1, h2, ← Complex.ofReal_mul]; exact (Complex.norm_real _).symm
  have hR : (rieszCompConst (α : ℂ) (β : ℂ) n *
      (‖x - y‖ : ℂ) ^ (2 * (α : ℂ) + 2 * (β : ℂ) - (n : ℂ))).re =
      rieszCompConstReal α β n * ‖x - y‖ ^ (2 * α + 2 * β - (n : ℝ)) := by
    have hp : (‖x - y‖ : ℂ) ^ (2 * (α : ℂ) + 2 * (β : ℂ) - (n : ℂ)) =
        ((‖x - y‖ ^ (2 * α + 2 * β - (n : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (norm_nonneg _)]; simp
    rw [rieszCompConst_ofReal, hp, ← Complex.ofReal_mul]; simp
  exact hL.symm.trans (hC.trans hR)

end RieszComposition

/-! ### 3. Necessity of `Re(α), Re(β), Re(α + β) ∈ (0, n / 2)` (Remark 4.3) -/

section Remark43

private lemma rpow_integrableOn_Ioc_imp_neg_one_lt {s : ℝ}
    (hs : IntegrableOn (fun t : ℝ ↦ t ^ s) (Ioc 0 1)) : -1 < s := by
  have hball : IntegrableOn (fun t : ℝ ↦ ‖t‖ ^ s) (ball (0 : ℝ) 1) := by
    have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ s) (Ioo 0 1) :=
      (hs.mono_set Ioo_subset_Ioc_self).congr_fun (fun t ht ↦ by rw [abs_of_pos ht.1])
        measurableSet_Ioo
    have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ s) (Ioo (-1) 0) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun t : ℝ ↦ |t| ^ s) (s := Ioo (0 : ℝ) 1)
        (MeasurableEquiv.neg ℝ).measurableEmbedding
      have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by ext t; simp [neg_lt]
      rw [hpre] at hmp
      exact (hmp.mpr hpos).congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 ∪ {0} = ball (0 : ℝ) 1 := by
      ext t; simp only [mem_union, mem_Ioo, mem_singleton_iff, Real.ball_eq_Ioo, zero_sub, zero_add]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩; rcases lt_trichotomy t 0 with h | rfl | h
        · exact Or.inl (Or.inl ⟨h1, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨h, h2⟩)
    rw [← hunion]
    exact ((hneg.union hpos).union
      (integrableOn_singleton (f := fun t : ℝ ↦ |t| ^ s) (x := (0 : ℝ))
        (by simp) (by simp))).congr_fun
      (fun t _ ↦ by rw [Real.norm_eq_abs])
      ((measurableSet_Ioo.union measurableSet_Ioo).union (measurableSet_singleton 0))
  simpa using (TauCeti.integrableOn_norm_rpow_ball_iff (E := ℝ) zero_lt_one).mp hball

/-- **Remark 4.3 (Subordination Divergence)**: for `x ≠ 0` and `α ≥ n / 2`,
`∫_0^∞ exp(-|x|^2 t / 4) t^{(n - 2)/2 - α} dt` diverges (`¬ IntegrableOn` on `(0, ∞)`). -/
theorem not_integrableOn_subord_limit_of_ge {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) {α : ℝ} (hα : (n : ℝ) / 2 ≤ α) :
    ¬ IntegrableOn (fun t : ℝ ↦
      Real.exp (-‖x‖ ^ 2 * t / 4) * t ^ (((n : ℝ) - 2) / 2 - α)) (Ioi 0) := by
  intro hint
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-‖x‖ ^ 2 / 4) * t ^ (((n : ℝ) - 2) / 2 - α))
      (Ioc 0 1) := by
    refine (hint.mono_set hsub).mono'
      (continuous_const.aestronglyMeasurable.mul
        (continuous_id.measurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith [hx2.le]
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (((n : ℝ) - 2) / 2 - α)) (Ioc 0 1) :=
    (h1.const_mul (Real.exp (-‖x‖ ^ 2 / 4))⁻¹).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul])
  linarith [rpow_integrableOn_Ioc_imp_neg_one_lt h2]

/-- **Remark 4.3 (Singularity at `x' = x`)**: the Riesz composition integral
diverges whenever `Re(α) ≤ 0` (`x ≠ y`, `n ≥ 1`). -/
theorem not_integrable_rieszComposition_of_nonpos_left {n : ℕ} (hn : 0 < n)
    {α β : ℂ} (hα : α.re ≤ 0) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ¬ Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) volume := by
  intro hint
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_pos hn
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by simp
  let r : ℝ := ‖x - y‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  let c : ℝ := min (r ^ (2 * β.re - (n : ℝ))) ((‖x - y‖ + r) ^ (2 * β.re - (n : ℝ)))
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos hr _)
    (Real.rpow_pos_of_pos (by linarith [norm_nonneg (x - y)]) _)
  have hball : IntegrableOn (fun x' : EuclideanSpace ℝ (Fin n) ↦
      ‖x - x'‖ ^ (2 * α.re - (n : ℝ))) (ball x r) := by
    have hsm : IntegrableOn (fun x' : EuclideanSpace ℝ (Fin n) ↦
        c * ‖x - x'‖ ^ (2 * α.re - (n : ℝ))) (ball x r) := by
      refine hint.norm.integrableOn.mono'
        (((continuous_const.sub continuous_id).norm.measurable.pow_const
          _).aestronglyMeasurable.const_mul c) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_two_points hn x y)] with x' hx' ⟨hx'x, _⟩
      obtain ⟨hlo, hhi⟩ := norm_sub_bounds_of_mem_closedBall (y := y) (by dsimp [r]; linarith)
        (ball_subset_closedBall hx')
      have hxx' : 0 < ‖x - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'x.symm)
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hxx',
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre1 : (2 * α - (n : ℂ)).re = 2 * α.re - (n : ℝ) := by simp
      have hre2 : (2 * β - (n : ℂ)).re = 2 * β.re - (n : ℝ) := by simp
      rw [hre1, hre2, mul_comm c]
      exact mul_le_mul_of_nonneg_left ((rpow_bounds_of_Icc hr hlo hhi (2 * β.re - (n : ℝ))).1)
        (Real.rpow_nonneg (norm_nonneg _) _)
    exact (hsm.const_mul c⁻¹).congr (Eventually.of_forall fun u ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  have h0 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin n) ↦
      ‖u‖ ^ (2 * α.re - (n : ℝ))) (ball 0 r) := by
    have hmp := measurePreserving_add_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) x
    have hpre : (fun u : EuclideanSpace ℝ (Fin n) ↦ x + u) ⁻¹' ball x r = ball 0 r := by
      ext u; simp [dist_eq_norm]
    have htr : IntegrableOn (fun u : EuclideanSpace ℝ (Fin n) ↦
        ‖x - (x + u)‖ ^ (2 * α.re - (n : ℝ))) (ball 0 r) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage
        (f := fun x' : EuclideanSpace ℝ (Fin n) ↦ ‖x - x'‖ ^ (2 * α.re - (n : ℝ)))
        (s := ball x r) (MeasurableEquiv.addLeft x).measurableEmbedding).mpr hball
    exact htr.congr_fun (fun u _ ↦ by simp) measurableSet_ball
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff hr).mp h0
  rw [hfin] at hlt; linarith

/-- **Remark 4.3 (Singularity at `x' = y`)**: the Riesz composition integral
diverges whenever `Re(β) ≤ 0` (`x ≠ y`, `n ≥ 1`). -/
theorem not_integrable_rieszComposition_of_nonpos_right {n : ℕ} (hn : 0 < n)
    {α β : ℂ} (hβ : β.re ≤ 0) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ¬ Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) volume := by
  intro hint
  have hswap : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      (‖y - u‖ : ℂ) ^ (2 * β - (n : ℂ)) * (‖u - x‖ : ℂ) ^ (2 * α - (n : ℂ))) volume :=
    hint.congr (Eventually.of_forall fun u ↦ by
      dsimp only; rw [norm_sub_rev x u, norm_sub_rev u y, mul_comm])
  exact not_integrable_rieszComposition_of_nonpos_left hn hβ hxy.symm hswap

/-- **Remark 4.3 (Tail Divergence at `|x'| → ∞`)**: the Riesz composition
integral diverges whenever `Re(α + β) ≥ n / 2` (`x ≠ y`, `n ≥ 1`). -/
theorem not_integrable_rieszComposition_of_sum_ge {n : ℕ} (hn : 0 < n)
    {α β : ℂ} (hαβ : (n : ℝ) / 2 ≤ (α + β).re)
    {x y : EuclideanSpace ℝ (Fin n)} :
    ¬ Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) volume := by
  intro hint
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_pos hn
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by simp
  let R : ℝ := 2 * max ‖x‖ ‖y‖ + 1
  have hR : 0 < R := by positivity
  let c₁ : ℝ := min ((1 / 2 : ℝ) ^ (2 * α.re - (n : ℝ))) ((2 : ℝ) ^ (2 * α.re - (n : ℝ)))
  let c₂ : ℝ := min ((1 / 2 : ℝ) ^ (2 * β.re - (n : ℝ))) ((2 : ℝ) ^ (2 * β.re - (n : ℝ)))
  have hc : 0 < c₁ * c₂ := mul_pos
    (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos zero_lt_two _))
    (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos zero_lt_two _))
  have hcompl : IntegrableOn (fun x' : EuclideanSpace ℝ (Fin n) ↦
      ‖x'‖ ^ (2 * (α + β).re - 2 * (n : ℝ))) (closedBall 0 R)ᶜ := by
    have hsm : IntegrableOn (fun x' : EuclideanSpace ℝ (Fin n) ↦
        (c₁ * c₂) * ‖x'‖ ^ (2 * (α + β).re - 2 * (n : ℝ))) (closedBall 0 R)ᶜ := by
      refine hint.norm.integrableOn.mono'
        ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.const_mul (c₁ * c₂)) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x' hx'
      have hx'0 : 0 < ‖x'‖ := by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx'; linarith
      obtain ⟨h1a, h1b, h2a, h2b⟩ := norm_sub_bounds_of_far x y x' hx'
      have hb1 := (rpow_bounds_of_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        ((le_div_iff₀ hx'0).mpr (by linarith))
        ((div_le_iff₀ hx'0).mpr h1b) (2 * α.re - (n : ℝ))).1
      rw [Real.div_rpow (norm_nonneg _) hx'0.le, le_div_iff₀ (Real.rpow_pos_of_pos hx'0 _)] at hb1
      have hb2 := (rpow_bounds_of_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        ((le_div_iff₀ hx'0).mpr (by linarith))
        ((div_le_iff₀ hx'0).mpr h2b) (2 * β.re - (n : ℝ))).1
      rw [Real.div_rpow (norm_nonneg _) hx'0.le, le_div_iff₀ (Real.rpow_pos_of_pos hx'0 _)] at hb2
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre1 : (2 * α - (n : ℂ)).re = 2 * α.re - (n : ℝ) := by simp
      have hre2 : (2 * β - (n : ℂ)).re = 2 * β.re - (n : ℝ) := by simp
      rw [hre1, hre2]
      have hc2_nonneg : 0 ≤ c₂ :=
        le_min (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg zero_le_two _)
      calc (c₁ * c₂) * ‖x'‖ ^ (2 * (α + β).re - 2 * (n : ℝ))
          = (c₁ * ‖x'‖ ^ (2 * α.re - (n : ℝ))) * (c₂ * ‖x'‖ ^ (2 * β.re - (n : ℝ))) := by
            rw [show 2 * (α + β).re - 2 * (n : ℝ) =
              (2 * α.re - (n : ℝ)) + (2 * β.re - (n : ℝ)) by simp; ring, Real.rpow_add hx'0]
            ring
        _ ≤ ‖x - x'‖ ^ (2 * α.re - (n : ℝ)) * ‖x' - y‖ ^ (2 * β.re - (n : ℝ)) :=
            mul_le_mul hb1 hb2 (mul_nonneg hc2_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
              (Real.rpow_nonneg (norm_nonneg _) _)
    exact (hsm.const_mul (c₁ * c₂)⁻¹).congr (Eventually.of_forall fun u ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mp hcompl
  rw [hfin] at hlt; linarith

/-- **Remark 4.3 (Complete Integrability Characterization)**: for `n ≥ 1` and
`x ≠ y`, `|x - x'|^{2α - n} |x' - y|^{2β - n}` is integrable iff
`0 < Re(α)`, `0 < Re(β)`, and `Re(α + β) < n / 2`. -/
theorem integrable_rieszComposition_iff {n : ℕ} (hn : 0 < n)
    {α β : ℂ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
        (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) volume ↔
      0 < α.re ∧ 0 < β.re ∧ (α + β).re < (n : ℝ) / 2 := by
  refine ⟨fun hint ↦ ?_, fun ⟨hα, hβ, hαβ⟩ ↦ ?_⟩
  · refine ⟨
      by_contra fun h ↦
        not_integrable_rieszComposition_of_nonpos_left hn (not_lt.mp h) hxy hint,
      by_contra fun h ↦
        not_integrable_rieszComposition_of_nonpos_right hn (not_lt.mp h) hxy hint,
      by_contra fun h ↦
        not_integrable_rieszComposition_of_sum_ge hn (not_lt.mp h) hint⟩
  · have hmeas : AEStronglyMeasurable (fun x' : EuclideanSpace ℝ (Fin n) ↦
        (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) volume :=
      (((measurable_cpow_const_left _).comp
        (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id).norm).measurable).mul
        ((measurable_cpow_const_left _).comp
          (Complex.continuous_ofReal.comp
            (continuous_id.sub continuous_const).norm).measurable)).aestronglyMeasurable
    refine ⟨hmeas, (integrable_norm_sub_rpow_mul_norm_sub_rpow hn hα hβ hαβ hxy).2.congr' ?_⟩
    filter_upwards [ae_ne_two_points hn x y] with x' ⟨hx'x, hx'y⟩
    have hre1 : (2 * α - (n : ℂ)).re = 2 * α.re - (n : ℝ) := by simp
    have hre2 : (2 * β - (n : ℂ)).re = 2 * β.re - (n : ℝ) := by simp
    rw [norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx'x.symm)),
      Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hre1, hre2]

end Remark43

/-! ### 4. Direct Heat-Kernel Subordination Proof of Riesz Composition (Remark 4.4) -/

section Remark44

/-- **Remark 4.4 (Independent Heat-Kernel Subordination Proof)**: proves the
Riesz composition formula directly from Bochner's subordination identity `(4.13)`
(`rieszPotentialKernel_eq_integral_heatKernel`), `heatKernel_convolution_heatKernel`, Fubini,
and the Euler Beta integral without passing through `besselPotentialKernel_convolution`. -/
theorem rieszPotentialKernel_convolution_via_heatKernel {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hαβ : (α + β).re < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y) =
      rieszPotentialKernel n (α + β) (x - y) := by
  have hαn : α.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hβn : β.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hae : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y)) =ᵐ[volume]
      fun x' ↦
        ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (α - 1) * Complex.exp (0 * (t : ℂ)) *
            (TauCeti.heatKernel t (x - x') : ℂ)) *
        ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (β - 1) * Complex.exp (0 * (s : ℂ)) *
            (TauCeti.heatKernel s (x' - y) : ℂ)) :=
    (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦ by
      simp only [zero_mul, Complex.exp_zero, mul_one]
      rw [rieszPotentialKernel_eq_integral_heatKernel hα hαn (sub_ne_zero.mpr hx'x.symm),
        rieszPotentialKernel_eq_integral_heatKernel hβ hβn (sub_ne_zero.mpr hx'y)]
  have hint_u : IntegrableOn (fun u : ℝ ↦
      u ^ (α.re + β.re - 1) * Real.exp ((0 : ℂ).re * u) *
        TauCeti.heatKernel u (x - y)) (Ioi 0) volume := by
    simpa only [Complex.zero_re, Complex.add_re, neg_zero, zero_mul, Real.exp_zero, mul_one] using
      integrableOn_rpow_mul_exp_neg_mul_heatKernel le_rfl (Or.inr hαβ) (sub_ne_zero.mpr hxy)
  rw [integral_congr_ae hae, convolution_heatKernel_laplace_subord hα hβ hxy hint_u]
  simp only [zero_mul, Complex.exp_zero, mul_one]
  exact (rieszPotentialKernel_eq_integral_heatKernel (add_pos hα hβ) hαβ
    (sub_ne_zero.mpr hxy)).symm

/-- Unnormalized Riesz composition formula `(4.5)` deduced via Remark 4.4's heat-kernel
subordination proof. -/
theorem rieszComposition_via_heatKernel {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hαβ : (α + β).re < (n : ℝ) / 2)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ)) =
      rieszCompConst α β n * (‖x - y‖ : ℂ) ^ (2 * α + 2 * β - (n : ℂ)) := by
  have hαn : α.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hβn : β.re < (n : ℝ) / 2 := by simp at hαβ; linarith
  have hGa : rieszGamma α n ≠ 0 := rieszGamma_ne_zero hα hαn
  have hGb : rieszGamma β n ≠ 0 := rieszGamma_ne_zero hβ hβn
  have hconv := rieszPotentialKernel_convolution_via_heatKernel hn hα hβ hαβ hxy
  have hmul := congrArg (fun w : ℂ ↦ (rieszGamma α n * rieszGamma β n) * w) hconv
  have hL : (rieszGamma α n * rieszGamma β n) *
      ∫ x' : EuclideanSpace ℝ (Fin n),
        rieszPotentialKernel n α (x - x') * rieszPotentialKernel n β (x' - y) =
      ∫ x' : EuclideanSpace ℝ (Fin n),
        (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x' ↦ ?_)
    simp only [rieszPotentialKernel_apply]
    calc (rieszGamma α n * rieszGamma β n) *
          (((rieszGamma α n)⁻¹ * (‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ))) *
            ((rieszGamma β n)⁻¹ * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))))
        = (rieszGamma α n * (rieszGamma α n)⁻¹) * (rieszGamma β n * (rieszGamma β n)⁻¹) *
            ((‖x - x'‖ : ℂ) ^ (2 * α - (n : ℂ)) * (‖x' - y‖ : ℂ) ^ (2 * β - (n : ℂ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hGa, mul_inv_cancel₀ hGb, one_mul, one_mul]
  have hR : (rieszGamma α n * rieszGamma β n) * rieszPotentialKernel n (α + β) (x - y) =
      rieszCompConst α β n * (‖x - y‖ : ℂ) ^ (2 * α + 2 * β - (n : ℂ)) := by
    rw [rieszPotentialKernel_apply, rieszCompConst_eq_div_rieszGamma hα hβ hαβ, div_eq_mul_inv]
    have hexp : 2 * (α + β) - (n : ℂ) = 2 * α + 2 * β - (n : ℂ) := by ring
    rw [hexp]; ring
  exact hL.symm.trans (hmul.trans hR)

end Remark44


end Papers.arxiv_2311_05095
end
