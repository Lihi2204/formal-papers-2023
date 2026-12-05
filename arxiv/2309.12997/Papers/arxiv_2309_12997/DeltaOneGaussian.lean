module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.DeltaOneOffDiag

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Homogeneous Gaussian `Δ₁` Diagonal Bounds and Two-Component Reduction

This module proves quantitative upper and lower bounds on diagonal entries `(G_W)_{ii}` of the
1D Gaussian mixture Wasserstein information matrix (`arXiv:2309.12997v1`, Proposition 1) and
establishes the homogeneous `Δ₁` reduction `((G_W)_{ii} - I_i) / K(σ) = O(σ⁴)` as `σ → 0⁺`.

## Main declarations

- `Papers.arxiv_2309_12997.gmmWassersteinMatrix_diag_le`,
  `Papers.arxiv_2309_12997.gmmWassersteinMatrix_homog_diag_ge`,
  `Papers.arxiv_2309_12997.isBigO_gmmWassersteinMatrix_homog_diag_sub`: quantitative upper and
  lower bounds and `O(σ⁴)` `Δ₁` reduction for homogeneous 1D GMMs.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{prop:Delta-1}`, `\label{equ:Delta-2-integral}` (L305–317, L416–468):
    `gmmWassersteinMatrix_diag_le`, `gmmWassersteinMatrix_homog_diag_ge`,
    `isBigO_gmmWassersteinMatrix_homog_diag_sub`.

## Formalization notes

In `arXiv:2309.12997v1` Proposition 1 (`\label{prop:Delta-1}`, L310), L396 writes `σ² M` instead
of `σ M`; eq. (310) includes a spurious positive term `σ⁴ M² / (2 max{p_i, p_{i+1}})` on the
lower bound; and L461 omits a factor of `2` when combining both Gaussian tails. See
`## Formalization Notes` in `Papers/arxiv_2309_12997/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-- Diagonal upper bound on `gmmWassersteinMatrix p μ σ i i` (`prop:Delta-1` upper bound). -/
theorem gmmWassersteinMatrix_diag_le {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (i : Fin n) :
    gmmWassersteinMatrix p μ σ i i ≤
      gmmTwoCompIntegral p μ σ i +
        gaussianTailDensityConst ^ 2 *
          ((σ i.castSucc) ^ 2 / (2 * p i.castSucc) + (σ i.succ) ^ 2 / (2 * p i.succ)) := by
  have hab : μ i.castSucc ≤ μ i.succ := (hμ i.castSucc_lt_succ).le
  let g : ℝ → ℝ := fun x ↦ (gmmThetaTangentCDF μ σ i x) ^ 2 / gmmPDF p μ σ x
  have hg_int : Integrable g := by
    simpa only [g, sq] using integrable_gmmWassersteinMatrix_entry hp hσ i i
  let S2 : ℝ → ℝ := fun x ↦
    p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x +
      p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x
  have hS2_pos : ∀ x, 0 < S2 x := fun x ↦
    add_pos (mul_pos (hp i.castSucc) (gaussianCompPDF_pos (hσ i.castSucc) x))
      (mul_pos (hp i.succ) (gaussianCompPDF_pos (hσ i.succ) x))
  have hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹) :=
    (((continuous_gaussianCompPDF_of_pos (hσ i.castSucc)).const_mul _).add
      ((continuous_gaussianCompPDF_of_pos (hσ i.succ)).const_mul _)).inv₀
      fun x ↦ (hS2_pos x).ne'
  have hIoc : (∫ x in Set.Ioc (μ i.castSucc) (μ i.succ), g x) ≤ gmmTwoCompIntegral p μ σ i := by
    rw [gmmTwoCompIntegral_apply, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on hg_int.integrableOn
      (hS2_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun x _ ↦ ?_
    have hS2_le : S2 x ≤ gmmPDF p μ σ x := by
      rw [gmmPDF_apply, univ_sum_eq_pair_add_sdiff _ i]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k).le (gaussianCompPDF_nonneg _ _ _))
    have hsq1 : (gmmThetaTangentCDF μ σ i x) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_gmmThetaTangentCDF_le_one μ σ i x)
    exact (div_le_div_of_nonneg_right hsq1 (gmmPDF_pos hp (fun m ↦ (hσ m).ne') x).le).trans
      ((one_div_le_one_div_of_le (hS2_pos x) hS2_le).trans (one_div _).le)
  let dom : ℝ → ℝ := fun x ↦ (Real.pi / 2) *
    ((σ i.castSucc) ^ 2 / p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x +
      (σ i.succ) ^ 2 / p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x)
  have hdom_int : Integrable dom :=
    (((integrable_gaussianCompPDF _ _).const_mul _).add
      ((integrable_gaussianCompPDF _ _).const_mul _)).const_mul _
  have hq_pdf : ∀ {y : ℝ}, 0 ≤ y →
      gaussianQ y ≤ Real.sqrt (Real.pi / 2) * gaussianPDFReal 0 1 y := fun hy ↦ by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, ← millsRatio_zero]
    exact mul_le_mul_of_nonneg_right (antitone_millsRatio hy) (gaussianPDFReal_nonneg 0 1 _)
  have hpdf_z : ∀ (a : Fin (n + 1)) (s x : ℝ), s ^ 2 = (x - μ a) ^ 2 →
      gaussianPDFReal 0 1 (s / σ a) = σ a * gaussianCompPDF (μ a) (σ a) x := fun a s x hs_sq ↦ by
    let va : ℝ≥0 := ⟨(σ a) ^ 2, sq_nonneg (σ a)⟩
    rw [gaussianCompPDF_apply, show (⟨(σ a) ^ 2, sq_nonneg (σ a)⟩ : ℝ≥0) = va from rfl,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (μ a) va x,
      show √(va : ℝ) = σ a from Real.sqrt_sq (hσ a).le,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, div_pow, hs_sq, ← div_pow]
    field_simp [(hσ a).ne']
  have hsp_sq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hdom_bd : ∀ x ∈ Set.Iic (μ i.castSucc) ∪ Set.Ioi (μ i.succ), g x ≤ dom x := fun x hx ↦ by
    have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun m ↦ (hσ m).ne') x
    have hsq : (gmmThetaTangentCDF μ σ i x) ^ 2 ≤ (Real.pi / 2) *
        ((σ i.castSucc) ^ 2 * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x ^ 2 +
          (σ i.succ) ^ 2 * gaussianCompPDF (μ i.succ) (σ i.succ) x ^ 2) := by
      rcases hx with hxl | hxr
      · have hl : ∀ a : Fin (n + 1), x ≤ μ a → gaussianCompCDF (μ a) (σ a) x ≤
            Real.sqrt (Real.pi / 2) * σ a * gaussianCompPDF (μ a) (σ a) x := fun a hxa ↦ by
          rw [gaussianCompCDF_eq_zero_one (hσ a), show (x - μ a) / σ a = -((μ a - x) / σ a) by ring,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
          exact (hq_pdf (div_nonneg (sub_nonneg.mpr hxa) (hσ a).le)).trans_eq
            (by rw [hpdf_z a (μ a - x) x (by ring)]; ring)
        have h1 := pow_le_pow_left₀ (gaussianCompCDF_mem_Icc _ _ x).1 (hl i.castSucc hxl) 2
        have h2 := pow_le_pow_left₀ (gaussianCompCDF_mem_Icc _ _ x).1 (hl i.succ (hxl.trans hab)) 2
        rw [mul_pow, mul_pow, hsp_sq] at h1 h2; rw [gmmThetaTangentCDF_apply]
        nlinarith [(gaussianCompCDF_mem_Icc (μ i.castSucc) (σ i.castSucc) x).1,
          (gaussianCompCDF_mem_Icc (μ i.succ) (σ i.succ) x).1]
      · have hr : ∀ a : Fin (n + 1), μ a ≤ x → 1 - gaussianCompCDF (μ a) (σ a) x ≤
            Real.sqrt (Real.pi / 2) * σ a * gaussianCompPDF (μ a) (σ a) x := fun a hxa ↦ by
          rw [gaussianCompCDF_eq_zero_one (hσ a), ← gaussianQ_eq_one_sub_cdf]
          exact (hq_pdf (div_nonneg (sub_nonneg.mpr hxa) (hσ a).le)).trans_eq
            (by rw [hpdf_z a (x - μ a) x rfl]; ring)
        have h1 := pow_le_pow_left₀
          (sub_nonneg.mpr (gaussianCompCDF_mem_Icc _ _ x).2) (hr i.castSucc (hab.trans hxr.le)) 2
        have h2 := pow_le_pow_left₀
          (sub_nonneg.mpr (gaussianCompCDF_mem_Icc _ _ x).2) (hr i.succ hxr.le) 2
        rw [mul_pow, mul_pow, hsp_sq] at h1 h2; rw [gmmThetaTangentCDF_apply]
        nlinarith [(gaussianCompCDF_mem_Icc (μ i.castSucc) (σ i.castSucc) x).2,
          (gaussianCompCDF_mem_Icc (μ i.succ) (σ i.succ) x).2]
    have hdiv : ∀ a : Fin (n + 1), gaussianCompPDF (μ a) (σ a) x ^ 2 / gmmPDF p μ σ x ≤
        gaussianCompPDF (μ a) (σ a) x / p a := fun a ↦ by
      rw [div_le_div_iff₀ hden_pos (hp a), sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_comm _ _).trans_le (mul_gaussianCompPDF_le_gmmPDF μ σ (fun m ↦ (hp m).le) a x))
        (gaussianCompPDF_nonneg _ _ _)
    exact (div_le_div_of_nonneg_right hsq hden_pos.le).trans
      ((by ring_nf : _ = (Real.pi / 2) * ((σ i.castSucc) ^ 2 *
          (gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x ^ 2 / gmmPDF p μ σ x) +
          (σ i.succ) ^ 2 *
          (gaussianCompPDF (μ i.succ) (σ i.succ) x ^ 2 / gmmPDF p μ σ x))).le.trans
        ((mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hdiv i.castSucc) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (hdiv i.succ) (sq_nonneg _)))
          (by positivity)).trans_eq (by dsimp only [dom]; ring)))
  have hdisj : Disjoint (Set.Iic (μ i.castSucc)) (Set.Ioi (μ i.succ)) :=
    Disjoint.mono_left (Set.Iic_subset_Iic.mpr hab) (Set.Iic_disjoint_Ioi le_rfl)
  have hM2 : Real.pi / 2 ≤ gaussianTailDensityConst ^ 2 / 2 := by
    rw [gaussianTailDensityConst_def, div_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos, Real.exp_one_gt_d9]
  have htails : (∫ x in Set.Iic (μ i.castSucc), g x) + (∫ x in Set.Ioi (μ i.succ), g x) ≤
      gaussianTailDensityConst ^ 2 *
        ((σ i.castSucc) ^ 2 / (2 * p i.castSucc) + (σ i.succ) ^ 2 / (2 * p i.succ)) := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    calc (∫ x in Set.Iic (μ i.castSucc) ∪ Set.Ioi (μ i.succ), g x)
        ≤ ∫ x in Set.Iic (μ i.castSucc) ∪ Set.Ioi (μ i.succ), dom x :=
          setIntegral_mono_on hg_int.integrableOn hdom_int.integrableOn
            (measurableSet_Iic.union measurableSet_Ioi) hdom_bd
      _ ≤ ∫ x : ℝ, dom x := setIntegral_le_integral hdom_int (ae_of_all _ fun x ↦ mul_nonneg
            (by positivity) (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (hp _).le)
              (gaussianCompPDF_nonneg _ _ _))
            (mul_nonneg (div_nonneg (sq_nonneg _) (hp _).le) (gaussianCompPDF_nonneg _ _ _))))
      _ = (Real.pi / 2) * ((σ i.castSucc) ^ 2 / p i.castSucc + (σ i.succ) ^ 2 / p i.succ) := by
          dsimp only [dom]
          rw [integral_const_mul, integral_add ((integrable_gaussianCompPDF _ _).const_mul _)
              ((integrable_gaussianCompPDF _ _).const_mul _),
            integral_const_mul, integral_const_mul, integral_gaussianCompPDF (hσ i.castSucc),
            integral_gaussianCompPDF (hσ i.succ)]; ring
      _ ≤ (gaussianTailDensityConst ^ 2 / 2) *
            ((σ i.castSucc) ^ 2 / p i.castSucc + (σ i.succ) ^ 2 / p i.succ) :=
          mul_le_mul_of_nonneg_right hM2 (add_nonneg
            (div_nonneg (sq_nonneg _) (hp i.castSucc).le)
            (div_nonneg (sq_nonneg _) (hp i.succ).le))
      _ = gaussianTailDensityConst ^ 2 *
            ((σ i.castSucc) ^ 2 / (2 * p i.castSucc) + (σ i.succ) ^ 2 / (2 * p i.succ)) := by ring
  rw [gmmWassersteinMatrix_apply]
  have hsplit : (∫ x : ℝ, gmmThetaTangentCDF μ σ i x * gmmThetaTangentCDF μ σ i x /
      gmmPDF p μ σ x) = (∫ x in Set.Iic (μ i.castSucc), g x) +
        (∫ x in Set.Ioc (μ i.castSucc) (μ i.succ), g x) + (∫ x in Set.Ioi (μ i.succ), g x) := by
    simpa only [g, sq] using integral_split_three hab hg_int
  linarith

lemma gmmPDF_homog_le_on_Icc {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hσ : 0 < σ) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc (μ i.castSucc) (μ i.succ)) :
    gmmPDF p μ (fun _ ↦ σ) x ≤
      (1 + (∑ k, p k) * Real.exp (-d ^ 2 / (2 * σ ^ 2)) / min (p i.castSucc) (p i.succ)) *
        (p i.castSucc * gaussianCompPDF (μ i.castSucc) σ x +
          p i.succ * gaussianCompPDF (μ i.succ) σ x) := by
  set p0 := min (p i.castSucc) (p i.succ)
  set S2 := p i.castSucc * gaussianCompPDF (μ i.castSucc) σ x +
    p i.succ * gaussianCompPDF (μ i.succ) σ x
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  have hS2 : 0 < S2 := add_pos (mul_pos (hp _) (gaussianCompPDF_pos hσ x))
    (mul_pos (hp _) (gaussianCompPDF_pos hσ x))
  have hterm : ∀ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
      p k * gaussianCompPDF (μ k) σ x ≤ p k * (Real.exp (-d ^ 2 / (2 * σ ^ 2)) * (S2 / p0)) := by
    intro k hk
    have htri := mem_sdiff_pair_lt_or_gt hk
    have hstep : ∀ (a : Fin (n + 1)), p0 ≤ p a → p a * gaussianCompPDF (μ a) σ x ≤ S2 →
        (x - μ a) ^ 2 + d ^ 2 ≤ (x - μ k) ^ 2 →
        gaussianCompPDF (μ k) σ x ≤ Real.exp (-d ^ 2 / (2 * σ ^ 2)) * (S2 / p0) := by
      intro a hpa haS hsq
      have h1 : gaussianCompPDF (μ k) σ x ≤
          Real.exp (-d ^ 2 / (2 * σ ^ 2)) * gaussianCompPDF (μ a) σ x := by
        rw [gaussianCompPDF_eq hσ, gaussianCompPDF_eq hσ, mul_comm (Real.exp _), mul_assoc,
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : gaussianCompPDF (μ a) σ x ≤ S2 / p0 := by
        rw [le_div_iff₀ hp0]
        exact (mul_le_mul_of_nonneg_left hpa (gaussianCompPDF_nonneg _ _ _)).trans
          ((mul_comm _ _).trans_le haS)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    refine mul_le_mul_of_nonneg_left ?_ (hp k).le
    rcases htri with hlt | hgt
    · have hd1 : d ≤ μ i.castSucc - μ k := by
        rw [hμ.apply_eq i.castSucc, hμ.apply_eq k, Fin.val_castSucc]
        have : ((k.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast (hlt : k.val + 1 ≤ i.val)
        nlinarith
      exact hstep i.castSucc (min_le_left _ _)
        (le_add_of_nonneg_right (mul_nonneg (hp _).le (gaussianCompPDF_nonneg _ _ _)))
        (by nlinarith [hx.1])
    · have hd2 : d ≤ μ k - μ i.succ := by
        rw [hμ.apply_eq k, hμ.apply_eq i.succ, Fin.val_succ]; push_cast
        have : ((i.val : ℝ) + 2) ≤ (k.val : ℝ) := by exact_mod_cast (hgt : i.val + 1 + 1 ≤ k.val)
        nlinarith
      exact hstep i.succ (min_le_right _ _)
        (le_add_of_nonneg_left (mul_nonneg (hp _).le (gaussianCompPDF_nonneg _ _ _)))
        (by nlinarith [hx.2])
  rw [gmmPDF_apply, univ_sum_eq_pair_add_sdiff (fun k ↦ p k * gaussianCompPDF (μ k) σ x) i]
  have hrest : (∑ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
        p k * gaussianCompPDF (μ k) σ x) ≤
      (∑ k, p k) * Real.exp (-d ^ 2 / (2 * σ ^ 2)) / p0 * S2 :=
    ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hp k).le)
        (mul_nonneg (Real.exp_pos _).le (div_nonneg hS2.le hp0.le))).trans_eq (by ring))
  change S2 + _ ≤ _; linarith

/-- Repaired Proposition 1 (`prop:Delta-1`, L443–466) quantitative diagonal lower bound for a
homogeneous 1D Gaussian mixture model when `0 < σ ≤ 1` and `2 * √σ < d`. -/
theorem gmmWassersteinMatrix_homog_diag_ge {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (hp_sum : (∑ k, p k) = 1) (hσ : 0 < σ) (hδ : 2 * Real.sqrt σ < d) (hσ1 : σ ≤ 1)
    (i : Fin n) :
    (1 - 2 * Real.sqrt (2 * σ / Real.pi) * Real.exp (-1 / (2 * σ))) /
        (1 + Real.exp (-d ^ 2 / (2 * σ ^ 2)) / min (p i.castSucc) (p i.succ)) *
      (gmmTwoCompIntegral p μ (fun _ ↦ σ) i -
        (1 / p i.castSucc + 1 / p i.succ) * Real.sqrt (2 * Real.pi * σ ^ 3) *
          Real.exp (1 / (2 * σ))) ≤
      gmmWassersteinMatrix p μ (fun _ ↦ σ) i i := by
  have hrσ : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  set η : ℝ := Real.sqrt (2 * σ / Real.pi) * Real.exp (-1 / (2 * σ))
  have hc_pos : 0 < 1 - 2 * η := by
    have hexp_le : Real.exp (-1 / (2 * σ)) ≤ Real.exp (-(1 : ℝ) / 2) := by
      rw [neg_div, neg_div]
      exact Real.exp_le_exp.mpr
        (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith)))
    have hsqrt_le : Real.sqrt (2 * σ / Real.pi) ≤ Real.sqrt (2 / Real.pi) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
    have hprod_le : 2 * η ≤ 2 * Real.sqrt (2 / Real.pi) * Real.exp (-(1 : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity))
        zero_le_two).trans_eq (by ring)
    set u := 2 * Real.sqrt (2 / Real.pi) * Real.exp (-(1 : ℝ) / 2)
    have hu_sq : u ^ 2 < 1 := by
      have heq : u ^ 2 = 8 / (Real.pi * Real.exp 1) := by
        dsimp only [u]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _),
          ← Real.exp_add, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring, Real.exp_neg]; ring
      rw [heq, div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have hu_nn : 0 ≤ u := by positivity
    linarith [show u < 1 by nlinarith]
  set p0 := min (p i.castSucc) (p i.succ)
  have hp0_pos : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  let S2 : ℝ → ℝ := fun x ↦
    p i.castSucc * gaussianCompPDF (μ i.castSucc) σ x + p i.succ * gaussianCompPDF (μ i.succ) σ x
  have hS2_pos : ∀ x, 0 < S2 x := fun x ↦
    add_pos (mul_pos (hp i.castSucc) (gaussianCompPDF_pos hσ x))
      (mul_pos (hp i.succ) (gaussianCompPDF_pos hσ x))
  have hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹) :=
    (((continuous_gaussianCompPDF_of_pos hσ).const_mul _).add
      ((continuous_gaussianCompPDF_of_pos hσ).const_mul _)).inv₀ fun x ↦ (hS2_pos x).ne'
  have hq_inv : gaussianQ (1 / Real.sqrt σ) ≤ η / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (mul_gaussianQ_lt_gaussianPDFReal (1 / Real.sqrt σ)).le
      hrσ.le
    rw [← mul_assoc, mul_one_div_cancel hrσ.ne', one_mul,
      TauCeti.Probability.gaussianPDFReal_zero_one, div_pow, one_pow, Real.sq_sqrt hσ.le,
      show -(1 / σ / 2) = -1 / (2 * σ) by ring] at hmul
    have hsp : Real.sqrt σ * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * σ / Real.pi) / 2 := by
      rw [show (2 : ℝ) * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two, mul_inv,
        show Real.sqrt σ * (2⁻¹ * (Real.sqrt (Real.pi / 2))⁻¹) =
          (Real.sqrt σ / Real.sqrt (Real.pi / 2)) / 2 by ring,
        ← Real.sqrt_div hσ.le, show σ / (Real.pi / 2) = 2 * σ / Real.pi by ring]
    exact hmul.trans_eq (by rw [← mul_assoc, hsp]; dsimp only [η]; ring)
  have hnum : ∀ x ∈ Set.Icc (μ i.castSucc + Real.sqrt σ) (μ i.succ - Real.sqrt σ),
      1 - 2 * η ≤ (gmmThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 := by
    intro x ⟨hx1, hx2⟩
    have hdiv_eq : Real.sqrt σ / σ = 1 / Real.sqrt σ := by
      rw [div_eq_div_iff hσ.ne' hrσ.ne']; nlinarith [Real.sq_sqrt hσ.le]
    have ht1 : 1 - gaussianCompCDF (μ i.castSucc) σ x ≤ η / 2 := by
      rw [gaussianCompCDF_eq_zero_one hσ, ← gaussianQ_eq_one_sub_cdf]
      exact (antitone_gaussianQ (hdiv_eq.symm.trans_le
        (div_le_div_of_nonneg_right (by linarith) hσ.le))).trans hq_inv
    have ht2 : gaussianCompCDF (μ i.succ) σ x ≤ η / 2 := by
      rw [gaussianCompCDF_eq_zero_one hσ,
        show (x - μ i.succ) / σ = -((μ i.succ - x) / σ) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
      exact (antitone_gaussianQ (hdiv_eq.symm.trans_le
        (div_le_div_of_nonneg_right (by linarith) hσ.le))).trans hq_inv
    have hη_nn : 0 ≤ η := by positivity
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - η)
      (by linarith : 1 - η ≤ gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x) 2
    rw [gmmThetaTangentCDF_apply]; nlinarith
  have hmain := diag_ge_of_strip (F := gmmThetaTangentCDF μ (fun _ ↦ σ) i)
    (ρ := gmmPDF p μ (fun _ ↦ σ)) (S2 := S2) (a := μ i.castSucc) (b := μ i.succ)
    (δ₁ := Real.sqrt σ) (δ₂ := Real.sqrt σ)
    (B₁ := (Real.sqrt (2 * Real.pi) * σ / p i.castSucc) * Real.exp (1 / (2 * σ)))
    (B₂ := (Real.sqrt (2 * Real.pi) * σ / p i.succ) * Real.exp (1 / (2 * σ)))
    (M₁ := 1 + Real.exp (-d ^ 2 / (2 * σ ^ 2)) / p0)
    (c := 1 - 2 * η) hrσ hrσ (by rw [isHomogeneousMeans_iff.mp hμ i]; linarith)
    (by positivity) hc_pos.le (fun x ↦ gmmPDF_pos hp (fun _ ↦ hσ.ne') x) hS2_pos hS2_cont
    (by simpa only [sq] using integrable_gmmWassersteinMatrix_entry hp (fun _ ↦ hσ) i i)
    (fun x ⟨hx1, hx2⟩ ↦ by
      simpa only [max_self] using inv_twoComp_gaussian_le (hp i.castSucc) (hp i.castSucc)
        (hp i.succ) hσ hσ (Or.inl ⟨le_rfl, by
          have : (x - μ i.castSucc) ^ 2 ≤ σ := by nlinarith [Real.sq_sqrt hσ.le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩))
    (fun x ⟨hx1, hx2⟩ ↦ by
      simpa only [max_self] using inv_twoComp_gaussian_le (hp i.succ) (hp i.castSucc)
        (hp i.succ) hσ hσ (Or.inr ⟨le_rfl, by
          have : (x - μ i.succ) ^ 2 ≤ σ := by nlinarith [Real.sq_sqrt hσ.le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩))
    (fun x hx ↦ by
      have h := gmmPDF_homog_le_on_Icc hμ hd hp hσ i hx
      rwa [hp_sum, one_mul] at h)
    hnum
  have hsqrt_pow : Real.sqrt σ * Real.sqrt (2 * Real.pi) * σ = Real.sqrt (2 * Real.pi * σ ^ 3) := by
    symm
    rw [show 2 * Real.pi * σ ^ 3 = (2 * Real.pi) * (σ ^ 2 * σ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]; ring
  rw [← gmmTwoCompIntegral_apply p μ (fun _ ↦ σ) i] at hmain
  rw [gmmWassersteinMatrix_apply]
  refine (le_of_eq ?_).trans (hmain.trans_eq (by simp_rw [sq]))
  rw [← hsqrt_pow]; ring

/-- Homogeneous `Δ₁` diagonal reduction: `((G_W)_{ii} - I_i) / homogScalingFactor d σ = O(σ⁴)`. -/
theorem isBigO_gmmWassersteinMatrix_homog_diag_sub {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) :
    (fun σ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i -
        gmmTwoCompIntegral p μ (fun _ ↦ σ) i) / homogScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
  set S : ℝ := ∑ k, p k
  have hS : 0 < S := Finset.sum_pos (fun k _ ↦ hp k) Finset.univ_nonempty
  let p' : Fin (n + 1) → ℝ := fun k ↦ p k / S
  have hp' : ∀ k, 0 < p' k := fun k ↦ div_pos (hp k) hS
  have hp'_sum : (∑ k, p' k) = 1 := by
    dsimp only [p']; rw [← Finset.sum_div, div_self hS.ne']
  have hscale : ∀ σ : ℝ,
      gmmWassersteinMatrix p μ (fun _ ↦ σ) i i - gmmTwoCompIntegral p μ (fun _ ↦ σ) i =
        S⁻¹ * (gmmWassersteinMatrix p' μ (fun _ ↦ σ) i i -
          gmmTwoCompIntegral p' μ (fun _ ↦ σ) i) := fun σ ↦ by
    have hpdf : ∀ x, gmmPDF p μ (fun _ ↦ σ) x = S * gmmPDF p' μ (fun _ ↦ σ) x := fun x ↦ by
      simp_rw [gmmPDF_apply, p', Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hS.ne']
    have hG : gmmWassersteinMatrix p μ (fun _ ↦ σ) i i =
        S⁻¹ * gmmWassersteinMatrix p' μ (fun _ ↦ σ) i i := by
      simp_rw [gmmWassersteinMatrix_apply, hpdf,
        show ∀ a b : ℝ, a / (S * b) = S⁻¹ * (a / b) from fun _ _ ↦ by ring, integral_const_mul]
    have hI : gmmTwoCompIntegral p μ (fun _ ↦ σ) i =
        S⁻¹ * gmmTwoCompIntegral p' μ (fun _ ↦ σ) i := by
      simp_rw [gmmTwoCompIntegral_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ ?_)
      simp only [p']; field_simp [hS.ne']
    rw [hG, hI, mul_sub]
  set p0' := min (p' i.castSucc) (p' i.succ)
  have hp0' : 0 < p0' := lt_min (hp' i.castSucc) (hp' i.succ)
  set c := min (1 / 2 : ℝ) (d ^ 2 / 16)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  set CI := d * Real.sqrt (2 * Real.pi) / p0'
  set Ctail := gaussianTailDensityConst ^ 2 * (1 / (2 * p' i.castSucc) + 1 / (2 * p' i.succ))
  set Cstrip := (1 / p' i.castSucc + 1 / p' i.succ) * Real.sqrt (2 * Real.pi)
  have hCI_nn : 0 ≤ CI := by dsimp only [CI]; positivity
  have hCtail_nn : 0 ≤ Ctail := by
    dsimp only [Ctail]
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two (hp' _)).le)
        (div_nonneg zero_le_one (mul_pos zero_lt_two (hp' _)).le))
  have hCstrip_nn : 0 ≤ Cstrip := by
    dsimp only [Cstrip]
    exact mul_nonneg (add_nonneg (div_nonneg zero_le_one (hp' _).le)
      (div_nonneg zero_le_one (hp' _).le)) (Real.sqrt_nonneg _)
  have hsmall : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      σ ≤ 1 ∧ 2 * Real.sqrt σ < d ∧ 1 / (2 * σ) ≤ d ^ 2 / (16 * σ ^ 2) := by
    have h1 : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ < min (min 1 (d ^ 2 / 4)) (d ^ 2 / 8) :=
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, h1] with σ (hσ : 0 < σ) hlt
    have hsq : Real.sqrt σ ^ 2 < (d / 2) ^ 2 := by
      rw [Real.sq_sqrt hσ.le]; linarith [hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
    have hdiv : 1 / (2 * σ) ≤ d ^ 2 / (16 * σ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlt.trans_le (min_le_right _ _)]
    exact ⟨(hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le,
      by nlinarith [Real.sqrt_nonneg σ], hdiv⟩
  refine isBigO_exp_div hc_pos 2 4
    (C := S⁻¹ * (Ctail + (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * CI + Cstrip) * d /
      Real.sqrt (2 * Real.pi ^ 3)) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with σ (hσ : 0 < σ) ⟨hσ1, hδ, hσ_d8⟩
  have hI_nn : 0 ≤ gmmTwoCompIntegral p' μ (fun _ ↦ σ) i := by
    rw [gmmTwoCompIntegral_apply]
    exact intervalIntegral.integral_nonneg (hμ.strictMono hd i.castSucc_lt_succ).le fun x _ ↦
      (inv_pos.mpr (add_pos (mul_pos (hp' _) (gaussianCompPDF_pos hσ x))
        (mul_pos (hp' _) (gaussianCompPDF_pos hσ x)))).le
  have hI_le : gmmTwoCompIntegral p' μ (fun _ ↦ σ) i ≤
      CI * σ * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by
    rw [gmmTwoCompIntegral_apply]
    let S2' : ℝ → ℝ := fun x ↦
      p' i.castSucc * gaussianCompPDF (μ i.castSucc) σ x +
        p' i.succ * gaussianCompPDF (μ i.succ) σ x
    have hS2'_cont : Continuous (fun x ↦ (S2' x)⁻¹) :=
      (((continuous_gaussianCompPDF_of_pos hσ).const_mul (p' i.castSucc)).add
        ((continuous_gaussianCompPDF_of_pos hσ).const_mul (p' i.succ))).inv₀
        fun x ↦ (add_pos (mul_pos (hp' _) (gaussianCompPDF_pos hσ x))
          (mul_pos (hp' _) (gaussianCompPDF_pos hσ x))).ne'
    have hpt : ∀ x ∈ Set.Icc (μ i.castSucc) (μ i.succ),
        (S2' x)⁻¹ ≤ (Real.sqrt (2 * Real.pi) * σ / p0') * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by
      intro x ⟨hx1, hx2⟩
      have hmin : x - μ i.castSucc ≤ d / 2 ∨ μ i.succ - x ≤ d / 2 := by
        by_contra! h; linarith [isHomogeneousMeans_iff.mp hμ i]
      simpa only [max_self] using inv_twoComp_gaussian_le hp0' (hp' i.castSucc) (hp' i.succ) hσ hσ
        (hmin.imp (fun hl ↦ ⟨min_le_left _ _, (div_le_div_of_nonneg_right
            (by nlinarith : (x - μ i.castSucc) ^ 2 ≤ d ^ 2 / 4) (by positivity)).trans_eq
            (by ring)⟩)
          (fun hr ↦ ⟨min_le_right _ _, (div_le_div_of_nonneg_right
            (by nlinarith : (x - μ i.succ) ^ 2 ≤ d ^ 2 / 4) (by positivity)).trans_eq
            (by ring)⟩))
    exact (intervalIntegral.integral_mono_on (hμ.strictMono hd i.castSucc_lt_succ).le
      (hS2'_cont.intervalIntegrable _ _) intervalIntegrable_const hpt).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, isHomogeneousMeans_iff.mp hμ i]
          dsimp only [CI]; ring)
  set ε₁ := Real.exp (-d ^ 2 / (2 * σ ^ 2)) / p0'
  set ε₂ := 2 * Real.sqrt (2 * σ / Real.pi) * Real.exp (-1 / (2 * σ))
  set Sstrip := Cstrip * Real.sqrt (σ ^ 3) * Real.exp (1 / (2 * σ))
  have hε₁_nn : 0 ≤ ε₁ := div_nonneg (Real.exp_pos _).le hp0'.le
  have hε₂_nn : 0 ≤ ε₂ := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (Real.exp_pos _).le
  have hSstrip_nn : 0 ≤ Sstrip := mul_nonneg (mul_nonneg hCstrip_nn (Real.sqrt_nonneg _))
    (Real.exp_pos _).le
  have hlow' : ((1 - ε₂) / (1 + ε₁)) * (gmmTwoCompIntegral p' μ (fun _ ↦ σ) i - Sstrip) ≤
      gmmWassersteinMatrix p' μ (fun _ ↦ σ) i i := by
    have hsq_split : Real.sqrt (2 * Real.pi * σ ^ 3) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (σ ^ 3) :=
      Real.sqrt_mul (by positivity) (σ ^ 3)
    refine (le_of_eq ?_).trans (gmmWassersteinMatrix_homog_diag_ge hμ hd hp' hp'_sum hσ hδ hσ1 i)
    dsimp only [ε₁, ε₂, Sstrip, Cstrip, p0']
    rw [hsq_split]; ring
  have hup : gmmWassersteinMatrix p' μ (fun _ ↦ σ) i i ≤
      gmmTwoCompIntegral p' μ (fun _ ↦ σ) i + Ctail * σ ^ 2 :=
    (gmmWassersteinMatrix_diag_le (hμ.strictMono hd) hp' (fun _ ↦ hσ) i).trans_eq
      (by dsimp only [Ctail]; ring)
  have habs := abs_sub_le_of_bounds hup (mul_nonneg hCtail_nn (sq_nonneg _)) hI_nn hSstrip_nn
    hε₁_nn hε₂_nn hlow'
  have he_sq : Real.exp (-d ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-c / σ) := by
    refine Real.exp_le_exp.mpr ?_
    have hc1 : c ≤ d ^ 2 / 16 := min_le_right _ _
    have hcσ : c * σ ≤ d ^ 2 / 16 := by nlinarith [hc1, hσ1, hc_pos]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he_1 : Real.exp (-1 / (2 * σ)) ≤ Real.exp (-c / σ) := by
    refine Real.exp_le_exp.mpr ?_
    have hc1 : c ≤ 1 / 2 := min_le_left _ _
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he_K : 1 ≤ Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by
    rw [← Real.exp_add]; refine Real.one_le_exp ?_
    have hc1 : c ≤ d ^ 2 / 16 := min_le_right _ _
    have hcσ : 8 * (c * σ) ≤ d ^ 2 := by
      have h1 : c * σ ≤ (d ^ 2 / 16) * 1 := mul_le_mul hc1 hσ1 hσ.le (by positivity)
      linarith
    rw [neg_div, add_comm, ← sub_eq_add_neg, div_sub_div _ _ (by positivity) hσ.ne']
    exact div_nonneg (sub_nonneg.mpr (by
      calc 8 * σ ^ 2 * c = 8 * (c * σ) * σ := by ring
        _ ≤ d ^ 2 * σ := mul_le_mul_of_nonneg_right hcσ hσ.le)) (by positivity)
  have hσ_eq : σ = σ⁻¹ ^ 2 * σ ^ 3 := by field_simp [hσ.ne']
  have hσ_mul : ∀ x : ℝ, x * σ = x * (σ⁻¹ ^ 2 * σ ^ 3) := fun x ↦ by congr 1
  have hpow_nn : 0 ≤ σ⁻¹ ^ 2 * σ ^ 3 := by positivity
  have ht1 : Ctail * σ ^ 2 ≤
      Ctail * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
        (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by
    have hpow : Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 2 * σ ^ 3) := by field_simp [hσ.ne']
    calc Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 2 * σ ^ 3) := hpow
      _ ≤ Ctail * 1 * (σ⁻¹ ^ 2 * σ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1 hCtail_nn) hpow_nn
      _ ≤ Ctail * (Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2))) *
            (σ⁻¹ ^ 2 * σ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_K hCtail_nn) hpow_nn
      _ = Ctail * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by ring
  have ht2 : (ε₁ + ε₂) * gmmTwoCompIntegral p' μ (fun _ ↦ σ) i ≤
      (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * CI * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
        (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by
    have hsqrt_le : Real.sqrt (2 * σ / Real.pi) ≤ Real.sqrt (2 / Real.pi) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
    have hε₁_le : ε₁ ≤ p0'⁻¹ * Real.exp (-c / σ) := by
      dsimp only [ε₁]; rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left he_sq (inv_nonneg.mpr hp0'.le)
    have hε₂_le : ε₂ ≤ 2 * Real.sqrt (2 / Real.pi) * Real.exp (-c / σ) := by
      dsimp only [ε₂]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two) he_1 (Real.exp_pos _).le
        (by positivity)
    have hsum_e : ε₁ + ε₂ ≤ (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * Real.exp (-c / σ) :=
      (add_le_add hε₁_le hε₂_le).trans_eq (by ring)
    calc (ε₁ + ε₂) * gmmTwoCompIntegral p' μ (fun _ ↦ σ) i
        ≤ ((p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * Real.exp (-c / σ)) *
            (CI * σ * Real.exp (d ^ 2 / (8 * σ ^ 2))) :=
          mul_le_mul hsum_e hI_le hI_nn (by positivity)
      _ = ((p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * Real.exp (-c / σ) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) * CI) * σ := by ring
      _ = ((p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * Real.exp (-c / σ) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) * CI) * (σ⁻¹ ^ 2 * σ ^ 3) := hσ_mul _
      _ = (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * CI *
            ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) * (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by ring
  have ht3 : Sstrip ≤
      Cstrip * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
        (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by
    have hsq3 : Real.sqrt (σ ^ 3) ≤ σ :=
      (Real.sqrt_le_sqrt (by
        calc σ ^ 3 = σ * σ ^ 2 := by ring
          _ ≤ 1 * σ ^ 2 := mul_le_mul_of_nonneg_right hσ1 (sq_nonneg _)
          _ = σ ^ 2 := one_mul _)).trans_eq (Real.sqrt_sq hσ.le)
    have hexp_s : Real.exp (1 / (2 * σ)) ≤
        Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hc1 : c ≤ d ^ 2 / 16 := min_le_right _ _
      have hcσ : 16 * (c * σ) ≤ d ^ 2 := by
        have h1 : c * σ ≤ (d ^ 2 / 16) * 1 := mul_le_mul hc1 hσ1 hσ.le (by positivity)
        linarith
      have h2 : c / σ ≤ d ^ 2 / (16 * σ ^ 2) := by
        rw [div_le_div_iff₀ hσ (by positivity)]
        calc c * (16 * σ ^ 2) = 16 * (c * σ) * σ := by ring
          _ ≤ d ^ 2 * σ := mul_le_mul_of_nonneg_right hcσ hσ.le
      have hhalf : d ^ 2 / (8 * σ ^ 2) = d ^ 2 / (16 * σ ^ 2) + d ^ 2 / (16 * σ ^ 2) := by ring
      rw [neg_div]; linarith
    calc Sstrip ≤ Cstrip * σ * (Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by
          dsimp only [Sstrip]; exact mul_le_mul (mul_le_mul_of_nonneg_left hsq3 hCstrip_nn)
            hexp_s (Real.exp_pos _).le (mul_nonneg hCstrip_nn hσ.le)
      _ = (Cstrip * (Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2)))) * σ := by ring
      _ = (Cstrip * (Real.exp (-c / σ) * Real.exp (d ^ 2 / (8 * σ ^ 2)))) *
            (σ⁻¹ ^ 2 * σ ^ 3) := hσ_mul _
      _ = Cstrip * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by ring
  have hK_pos : 0 < homogScalingFactor d σ := homogScalingFactor_pos hd hσ
  rw [abs_div, abs_of_pos hK_pos, div_le_iff₀ hK_pos, hscale, abs_mul,
    abs_of_pos (inv_pos.mpr hS)]
  calc S⁻¹ * |gmmWassersteinMatrix p' μ (fun _ ↦ σ) i i -
          gmmTwoCompIntegral p' μ (fun _ ↦ σ) i|
      ≤ S⁻¹ * ((Ctail + (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * CI + Cstrip) *
          ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) * (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left (habs.trans ?_) (by positivity); linarith
    _ = (S⁻¹ * (Ctail + (p0'⁻¹ + 2 * Real.sqrt (2 / Real.pi)) * CI + Cstrip) * d /
          Real.sqrt (2 * Real.pi ^ 3)) * ((σ⁻¹) ^ 2 * Real.exp (-c / σ)) *
          homogScalingFactor d σ := by
        rw [homogScalingFactor_apply]
        have : Real.sqrt (2 * Real.pi ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hd.ne', hσ.ne']

end Papers.arxiv_2309_12997

end
