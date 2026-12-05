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

/-!
# Laplace `Δ₁` Domain and Two-Component Reduction Bounds

This module proves integrability and all-order `Δ₁` domain/two-component reduction bounds for the
1D Laplace mixture Wasserstein information matrix (`arXiv:2309.12997v1`, Remark 3 `L-limit` and
L711 all-order exactness): off-diagonal entries decay as `O(σ)` (hence `O(σ ^ m)` relative to
`laplaceScalingFactor d σ`), and diagonal differences `(G_W^{Lap})_{ii} - I_i^{Lap}` also decay
faster than any polynomial power of `σ` relative to `laplaceScalingFactor d σ`.

## Main declarations

- `Papers.arxiv_2309_12997.integrable_laplaceWassersteinMatrix_entry`: integrability of all
  entries of `laplaceWassersteinMatrix`.
- `Papers.arxiv_2309_12997.laplaceWassersteinMatrix_homog_offDiag_le`,
  `Papers.arxiv_2309_12997.isBigO_laplaceWassersteinMatrix_homog_offDiag`,
  `Papers.arxiv_2309_12997.isBigO_laplaceWassersteinMatrix_homog_offDiag_div`: `O(σ)` and
  rescaled all-order off-diagonal decay bounds.
- `Papers.arxiv_2309_12997.isBigO_laplaceWassersteinMatrix_homog_diag_sub`: all-order
  homogeneous Laplace `Δ₁` diagonal reduction.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{L-limit}` (Remark 3, L356–376) and all-order exactness (Section 3.2, L711):
    `integrable_laplaceWassersteinMatrix_entry`, `laplaceWassersteinMatrix_homog_offDiag_le`,
    `isBigO_laplaceWassersteinMatrix_homog_offDiag`,
    `isBigO_laplaceWassersteinMatrix_homog_offDiag_div`,
    `isBigO_laplaceWassersteinMatrix_homog_diag_sub`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

private lemma laplaceCompPDF_pos {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) :
    0 < laplaceCompPDF μ₀ σ₀ x := by
  rw [laplaceCompPDF_apply]
  exact TauCeti.Probability.laplacePDFReal_pos hσ _ _

private lemma laplaceCompPDF_nonneg (μ₀ σ₀ x : ℝ) : 0 ≤ laplaceCompPDF μ₀ σ₀ x := by
  rw [laplaceCompPDF_apply]
  exact TauCeti.Probability.laplacePDFReal_nonneg _ _ _

private lemma continuous_laplaceCompPDF_of_pos {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    Continuous (laplaceCompPDF μ₀ σ₀) := by
  have heq : laplaceCompPDF μ₀ σ₀ =
      fun x ↦ (2 * σ₀)⁻¹ * Real.exp (-|x - μ₀| / σ₀) :=
    funext fun x ↦ by rw [laplaceCompPDF_apply, TauCeti.Probability.laplacePDFReal_of_pos hσ]
  rw [heq]
  fun_prop

private lemma integrable_laplaceCompPDF (μ₀ σ₀ : ℝ) : Integrable (laplaceCompPDF μ₀ σ₀) := by
  rw [laplaceCompPDF_def]
  exact TauCeti.Probability.integrable_laplacePDFReal _

private lemma laplaceCompCDF_tail_left {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) {x : ℝ} (hx : x ≤ μ₀) :
    laplaceCompCDF μ₀ σ₀ x = σ₀ * laplaceCompPDF μ₀ σ₀ x := by
  rw [laplaceCompCDF_apply, laplaceCompPDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq hσ,
    TauCeti.Probability.laplacePDFReal_of_pos hσ]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [sub_self, Real.exp_zero, hσ.ne']; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, abs_of_neg (sub_neg.mpr hlt)]
    field_simp [hσ.ne']

private lemma laplaceCompCDF_tail_right {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) {x : ℝ} (hx : μ₀ ≤ x) :
    1 - laplaceCompCDF μ₀ σ₀ x = σ₀ * laplaceCompPDF μ₀ σ₀ x := by
  rw [laplaceCompCDF_apply, laplaceCompPDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq hσ,
    TauCeti.Probability.laplacePDFReal_of_pos hσ,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), sub_sub_cancel,
    abs_of_nonneg (sub_nonneg.mpr hx)]
  field_simp [hσ.ne']

private lemma laplaceCompCDF_mem_Icc (μ₀ σ₀ x : ℝ) :
    laplaceCompCDF μ₀ σ₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [laplaceCompCDF_apply]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

private lemma laplaceCompCDF_le_of_le {μ₁ μ₂ σ₀ : ℝ} (hμ : μ₁ ≤ μ₂) (hσ : 0 < σ₀) (x : ℝ) :
    laplaceCompCDF μ₂ σ₀ x ≤ laplaceCompCDF μ₁ σ₀ x := by
  rcases le_or_gt x μ₁ with hx1 | hx1
  · rw [laplaceCompCDF_tail_left hσ hx1, laplaceCompCDF_tail_left hσ (hx1.trans hμ),
      laplaceCompPDF_apply, laplaceCompPDF_apply, TauCeti.Probability.laplacePDFReal_of_pos hσ,
      TauCeti.Probability.laplacePDFReal_of_pos hσ,
      abs_of_nonpos (sub_nonpos.mpr (hx1.trans hμ)), abs_of_nonpos (sub_nonpos.mpr hx1)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) hσ.le
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · rcases le_or_gt μ₂ x with hx2 | hx2
    · have h1 := laplaceCompCDF_tail_right hσ (hμ.trans hx2)
      have h2 := laplaceCompCDF_tail_right hσ hx2
      have hexp : laplaceCompPDF μ₁ σ₀ x ≤ laplaceCompPDF μ₂ σ₀ x := by
        rw [laplaceCompPDF_apply, laplaceCompPDF_apply,
          TauCeti.Probability.laplacePDFReal_of_pos hσ,
          TauCeti.Probability.laplacePDFReal_of_pos hσ,
          abs_of_nonneg (sub_nonneg.mpr hx2),
          abs_of_nonneg (sub_nonneg.mpr (hμ.trans hx2))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by linarith) hσ.le)) (by positivity)
      nlinarith [hσ]
    · have h1 : (1 : ℝ) / 2 ≤ laplaceCompCDF μ₁ σ₀ x := by
        rw [laplaceCompCDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq hσ,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx1.le)]
        linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr hx1.le)) hσ.le)]
      have h2 : laplaceCompCDF μ₂ σ₀ x ≤ 1 / 2 := by
        rw [laplaceCompCDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq hσ,
          ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
        linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hx2.le) hσ.le)]
      linarith

private lemma continuous_laplaceCompCDF {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    Continuous (laplaceCompCDF μ₀ σ₀) := by
  have heq : laplaceCompCDF μ₀ σ₀ = fun x ↦
      if x ≤ μ₀ then Real.exp ((x - μ₀) / σ₀) / 2
      else 1 - Real.exp (-(x - μ₀) / σ₀) / 2 := by
    ext x
    rw [laplaceCompCDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq hσ]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 h1.le
    · have : x = μ₀ := le_antisymm h2 (not_lt.mp h1)
      subst this
      norm_num
    · rfl
  rw [heq]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun x hx ↦ by rw [hx, sub_self, neg_zero, zero_div, Real.exp_zero]; norm_num

private lemma mul_laplaceCompPDF_le_mixture {m : ℕ} {p μ σ : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin m) (x : ℝ) :
    p k * laplaceCompPDF (μ k) (σ k) x ≤ laplaceMixturePDF p μ σ x := by
  rw [laplaceMixturePDF_apply]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp j) (laplaceCompPDF_nonneg _ _ _))
    (Finset.mem_univ k)

private lemma laplaceMixturePDF_pos {m : ℕ} [NeZero m] {p μ σ : Fin m → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (x : ℝ) :
    0 < laplaceMixturePDF p μ σ x := by
  rw [laplaceMixturePDF_def]
  exact mixturePDF_pos (fun k ↦ (hp k).le) (fun k ↦ laplaceCompPDF_nonneg _ _ _)
    ⟨0, hp 0, laplaceCompPDF_pos (hσ 0) x⟩

/-- Integrability of every entry of `laplaceWassersteinMatrix p μ σ` for positive weights and
scales. -/
theorem integrable_laplaceWassersteinMatrix_entry {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (i j : Fin n) :
    Integrable (fun x : ℝ ↦
      laplaceThetaTangentCDF μ σ i x * laplaceThetaTangentCDF μ σ j x /
        laplaceMixturePDF p μ σ x) := by
  have hcont_den : Continuous (laplaceMixturePDF p μ σ) := by
    have heq : laplaceMixturePDF p μ σ =
        fun x ↦ ∑ k, p k * laplaceCompPDF (μ k) (σ k) x :=
      funext (laplaceMixturePDF_apply p μ σ)
    rw [heq]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (continuous_laplaceCompPDF_of_pos (hσ k))
  have hcont_t : ∀ a : Fin n, Continuous (laplaceThetaTangentCDF μ σ a) := fun a ↦ by
    have heq : laplaceThetaTangentCDF μ σ a = fun x ↦
        laplaceCompCDF (μ a.succ) (σ a.succ) x -
          laplaceCompCDF (μ a.castSucc) (σ a.castSucc) x :=
      funext (laplaceThetaTangentCDF_apply μ σ a)
    rw [heq]
    exact (continuous_laplaceCompCDF (hσ a.succ)).sub
      (continuous_laplaceCompCDF (hσ a.castSucc))
  have hcont : Continuous (fun x : ℝ ↦
      laplaceThetaTangentCDF μ σ i x * laplaceThetaTangentCDF μ σ j x /
        laplaceMixturePDF p μ σ x) :=
    ((hcont_t i).mul (hcont_t j)).div hcont_den fun x ↦ (laplaceMixturePDF_pos hp hσ x).ne'
  have hpair : ∀ a : Fin n, Integrable (fun x : ℝ ↦
      (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x) := fun a ↦ by
    let L := min (μ a.castSucc) (μ a.succ)
    let R := max (μ a.castSucc) (μ a.succ)
    have hLR : L ≤ R := (min_le_left _ _).trans (le_max_left _ _)
    let dm : ℝ → ℝ := fun x ↦
      2 * (σ a.castSucc) ^ 2 / p a.castSucc *
          laplaceCompPDF (μ a.castSucc) (σ a.castSucc) x +
        2 * (σ a.succ) ^ 2 / p a.succ * laplaceCompPDF (μ a.succ) (σ a.succ) x
    have hdm_int : Integrable dm :=
      ((integrable_laplaceCompPDF _ _).const_mul _).add
        ((integrable_laplaceCompPDF _ _).const_mul _)
    have hbd : ∀ x, |laplaceThetaTangentCDF μ σ a x| ≤
        σ a.castSucc * laplaceCompPDF (μ a.castSucc) (σ a.castSucc) x +
          σ a.succ * laplaceCompPDF (μ a.succ) (σ a.succ) x →
        (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x ≤ dm x := by
      intro x hsum
      have hden := laplaceMixturePDF_pos (μ := μ) hp hσ x
      set u := σ a.castSucc * laplaceCompPDF (μ a.castSucc) (σ a.castSucc) x
      set v := σ a.succ * laplaceCompPDF (μ a.succ) (σ a.succ) x
      have h1 : |laplaceThetaTangentCDF μ σ a x| ^ 2 ≤ (u + v) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsum 2
      rw [sq_abs] at h1
      have hsq : (laplaceThetaTangentCDF μ σ a x) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
        nlinarith [sq_nonneg (u - v)]
      have hdiv : ∀ k : Fin (n + 1),
          (σ k * laplaceCompPDF (μ k) (σ k) x) ^ 2 / laplaceMixturePDF p μ σ x ≤
            (σ k) ^ 2 / p k * laplaceCompPDF (μ k) (σ k) x := fun k ↦ by
        rw [div_le_iff₀ hden, mul_pow]
        have hle := mul_laplaceCompPDF_le_mixture (μ := μ) (σ := σ) (fun m ↦ (hp m).le) k x
        have hpk : 0 < p k := hp k
        have hnn : 0 ≤ laplaceCompPDF (μ k) (σ k) x := laplaceCompPDF_nonneg _ _ _
        calc (σ k) ^ 2 * laplaceCompPDF (μ k) (σ k) x ^ 2 =
              ((σ k) ^ 2 / p k * laplaceCompPDF (μ k) (σ k) x) *
                (p k * laplaceCompPDF (μ k) (σ k) x) := by field_simp [hpk.ne']
          _ ≤ ((σ k) ^ 2 / p k * laplaceCompPDF (μ k) (σ k) x) *
                laplaceMixturePDF p μ σ x :=
              mul_le_mul_of_nonneg_left hle (by positivity)
      calc (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x
          ≤ (2 * u ^ 2 + 2 * v ^ 2) / laplaceMixturePDF p μ σ x :=
            div_le_div_of_nonneg_right hsq hden.le
        _ = 2 * (u ^ 2 / laplaceMixturePDF p μ σ x) +
              2 * (v ^ 2 / laplaceMixturePDF p μ σ x) := by ring
        _ ≤ 2 * ((σ a.castSucc) ^ 2 / p a.castSucc *
              laplaceCompPDF (μ a.castSucc) (σ a.castSucc) x) +
            2 * ((σ a.succ) ^ 2 / p a.succ *
              laplaceCompPDF (μ a.succ) (σ a.succ) x) := by
          dsimp only [u, v]
          linarith [hdiv a.castSucc, hdiv a.succ]
        _ = dm x := by dsimp only [dm]; ring
    have hcont_a : Continuous (fun x ↦
        (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x) :=
      ((hcont_t a).pow 2).div hcont_den fun x ↦ (laplaceMixturePDF_pos hp hσ x).ne'
    have hIic : IntegrableOn (fun x ↦
        (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x) (Set.Iic L) := by
      refine hdm_int.integrableOn.mono' hcont_a.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ L)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (laplaceMixturePDF_pos hp hσ x).le)]
      refine hbd x ?_
      have h1 := laplaceCompCDF_tail_left (hσ a.castSucc) (hx.trans (min_le_left _ _))
      have h2 := laplaceCompCDF_tail_left (hσ a.succ) (hx.trans (min_le_right _ _))
      have h1nn := (laplaceCompCDF_mem_Icc (μ a.castSucc) (σ a.castSucc) x).1
      have h2nn := (laplaceCompCDF_mem_Icc (μ a.succ) (σ a.succ) x).1
      rw [laplaceThetaTangentCDF_apply]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h2nn, abs_of_nonneg h1nn]; linarith)
    have hIoi : IntegrableOn (fun x ↦
        (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x) (Set.Ioi R) := by
      refine hdm_int.integrableOn.mono' hcont_a.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (laplaceMixturePDF_pos hp hσ x).le)]
      refine hbd x ?_
      have h1 := laplaceCompCDF_tail_right (hσ a.castSucc) ((le_max_left _ _).trans hx.le)
      have h2 := laplaceCompCDF_tail_right (hσ a.succ) ((le_max_right _ _).trans hx.le)
      have h1le := (laplaceCompCDF_mem_Icc (μ a.castSucc) (σ a.castSucc) x).2
      have h2le := (laplaceCompCDF_mem_Icc (μ a.succ) (σ a.succ) x).2
      rw [laplaceThetaTangentCDF_apply,
        show laplaceCompCDF (μ a.succ) (σ a.succ) x -
            laplaceCompCDF (μ a.castSucc) (σ a.castSucc) x =
          (1 - laplaceCompCDF (μ a.castSucc) (σ a.castSucc) x) -
            (1 - laplaceCompCDF (μ a.succ) (σ a.succ) x) by ring]
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    have hIoc : IntegrableOn (fun x ↦
        (laplaceThetaTangentCDF μ σ a x) ^ 2 / laplaceMixturePDF p μ σ x) (Set.Ioc L R) :=
      hcont_a.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hunion : (Set.Iic L ∪ Set.Ioc L R) ∪ Set.Ioi R = Set.univ := by
      rw [Set.Iic_union_Ioc_eq_Iic hLR, Set.Iic_union_Ioi]
    rw [← integrableOn_univ, ← hunion, integrableOn_union, integrableOn_union]
    exact ⟨⟨hIic, hIoc⟩, hIoi⟩
  refine ((hpair i).add (hpair j)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden := laplaceMixturePDF_pos (μ := μ) hp hσ x
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden, Pi.add_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [← sq_abs (laplaceThetaTangentCDF μ σ i x), ← sq_abs (laplaceThetaTangentCDF μ σ j x)]
  nlinarith [sq_nonneg (|laplaceThetaTangentCDF μ σ i x| - |laplaceThetaTangentCDF μ σ j x|)]

/-- Quantitative `O(σ)` off-diagonal upper bound for a homogeneous 1D Laplace mixture model. -/
theorem laplaceWassersteinMatrix_homog_offDiag_le {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hσ : 0 < σ)
    {i j : Fin n} (hij : i ≠ j) :
    laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j ≤
      (σ / Finset.univ.inf' Finset.univ_nonempty p) * ((n : ℝ) * d + σ) := by
  have hlt_case : ∀ {a b : Fin n}, a < b →
      laplaceWassersteinMatrix p μ (fun _ ↦ σ) a b ≤
        (σ / Finset.univ.inf' Finset.univ_nonempty p) * ((n : ℝ) * d + σ) := fun {a b} hab ↦ by
    rw [laplaceWassersteinMatrix_apply]
    simp_rw [laplaceThetaTangentCDF_apply, laplaceMixturePDF_def]
    exact homog_offDiag_lt_le_of_tail (fun k x ↦ laplaceCompCDF (μ k) σ x)
      (fun k x ↦ laplaceCompPDF (μ k) σ x) hμ hd hp hσ.le
      (fun k x ↦ laplaceCompPDF_nonneg _ _ _) (fun k x ↦ laplaceCompPDF_pos hσ x)
      (fun _ ↦ integrable_laplaceCompPDF _ _)
      (fun k ↦ by
        simp_rw [laplaceCompPDF_apply]
        rw [TauCeti.Probability.integral_laplacePDFReal_Iic (μ := μ k) hσ le_rfl]
        simp)
      (fun k ↦ by
        simp_rw [laplaceCompPDF_apply]
        rw [TauCeti.Probability.integral_laplacePDFReal_Ioi (μ := μ k) hσ le_rfl]
        simp)
      (fun m x ↦ ⟨(by
        rw [sub_nonneg]
        exact laplaceCompCDF_le_of_le ((hμ.strictMono hd) m.castSucc_lt_succ).le hσ x),
        (by
          linarith [(laplaceCompCDF_mem_Icc (μ m.castSucc) σ x).2,
            (laplaceCompCDF_mem_Icc (μ m.succ) σ x).1])⟩)
      (fun m {x} hx ↦ by
        linarith [laplaceCompCDF_tail_left (μ₀ := μ m.castSucc) hσ hx,
          (laplaceCompCDF_mem_Icc (μ m.succ) σ x).1])
      (fun m {x} hx ↦ by
        linarith [laplaceCompCDF_tail_right (μ₀ := μ m.succ) hσ hx,
          (laplaceCompCDF_mem_Icc (μ m.castSucc) σ x).2]) hab
      (by simpa only [laplaceThetaTangentCDF_apply, laplaceMixturePDF_def] using
        integrable_laplaceWassersteinMatrix_entry hp (fun _ ↦ hσ) a b)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · have hsymm : laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j =
        laplaceWassersteinMatrix p μ (fun _ ↦ σ) j i := by
      rw [laplaceWassersteinMatrix_def]
      simpa only [Matrix.transpose_apply] using
        congrArg (fun M ↦ M j i) (isSymm_pullbackWassersteinMatrix _ _)
    rw [hsymm]
    exact hlt_case hgt

/-- Off-diagonal entries of `laplaceWassersteinMatrix` are `O(σ)` as `σ → 0⁺`. -/
theorem isBigO_laplaceWassersteinMatrix_homog_offDiag {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    {d : ℝ} (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    {i j : Fin n} (hij : i ≠ j) :
    (fun σ ↦ laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun σ ↦ σ) := by
  set pmin := Finset.univ.inf' Finset.univ_nonempty p
  have hpmin : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hp k
  rw [Asymptotics.isBigO_iff]
  refine ⟨((n : ℝ) * d + 1) / pmin, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ ⟨hσ0, hσ1⟩
  have hnn : 0 ≤ laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j := by
    rw [laplaceWassersteinMatrix_apply]
    refine integral_nonneg fun x ↦ div_nonneg (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
      (laplaceMixturePDF_pos hp (fun _ ↦ hσ0) x).le
    · rw [laplaceThetaTangentCDF_apply, sub_nonpos]
      exact laplaceCompCDF_le_of_le ((hμ.strictMono hd) i.castSucc_lt_succ).le hσ0 x
    · rw [laplaceThetaTangentCDF_apply, sub_nonpos]
      exact laplaceCompCDF_le_of_le ((hμ.strictMono hd) j.castSucc_lt_succ).le hσ0 x
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hσ0.le]
  have hle : σ / pmin * ((n : ℝ) * d + σ) ≤ (σ / pmin) * ((n : ℝ) * d + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hσ0.le hpmin.le)
  exact ((laplaceWassersteinMatrix_homog_offDiag_le hμ hd hp hσ0 hij).trans hle).trans_eq (by ring)

/-- Rescaled off-diagonal entries of `laplaceWassersteinMatrix` divided by
`laplaceScalingFactor d σ` decay as `O(σ ^ m)` for every `m : ℕ`. -/
theorem isBigO_laplaceWassersteinMatrix_homog_offDiag_div {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    {d : ℝ} (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    (fun σ ↦ laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j / laplaceScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (isBigO_laplaceWassersteinMatrix_homog_offDiag hμ hd hp hij)
  refine isBigO_exp_div (half_pos hd) 1 m (C := |C| / Real.pi) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with σ (hσ : 0 < σ) hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ] at hle
  have hK : 0 < laplaceScalingFactor d σ := laplaceScalingFactor_pos d hσ
  rw [abs_div, abs_of_pos hK]
  calc |laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j| / laplaceScalingFactor d σ
      ≤ (|C| * σ) / laplaceScalingFactor d σ := div_le_div_of_nonneg_right
          (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hσ.le)) hK.le
    _ = (|C| / Real.pi) * ((σ⁻¹) ^ 1 * Real.exp (-(d / 2) / σ)) := by
        rw [laplaceScalingFactor_apply, show -(d / 2) / σ = -(d / (2 * σ)) by ring, Real.exp_neg]
        have : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hσ.ne']

/-- All-order homogeneous Laplace `Δ₁` diagonal reduction (`L-limit`, L356–376 and L711):
for every `m : ℕ`, `((G_W^{Lap})_{ii} - I_i^{Lap}) / laplaceScalingFactor d σ = O(σ ^ m)`. -/
theorem isBigO_laplaceWassersteinMatrix_homog_diag_sub {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    {d : ℝ} (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (i : Fin n) (m : ℕ) :
    (fun σ ↦ (laplaceWassersteinMatrix p μ (fun _ ↦ σ) i i -
        laplaceTwoCompIntegral p μ (fun _ ↦ σ) i) / laplaceScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  have hsm := hμ.strictMono hd
  set a := μ i.castSucc; set b := μ i.succ
  have hba : b - a = d := isHomogeneousMeans_iff.mp hμ i
  have hab : a ≤ b := (hsm i.castSucc_lt_succ).le
  set p0 := min (p i.castSucc) (p i.succ)
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  set Ctail := (1 / (2 * p i.castSucc) + 1 / (2 * p i.succ))
  set CM := (∑ k, p k) / p0
  set CI := 2 * d / p0
  set Cstrip := (d / 3) * (2 / p i.castSucc + 2 / p i.succ)
  have hCtail_nn : 0 ≤ Ctail := add_nonneg
    (div_nonneg zero_le_one (mul_nonneg zero_le_two (hp _).le))
    (div_nonneg zero_le_one (mul_nonneg zero_le_two (hp _).le))
  have hCM_nn : 0 ≤ CM := div_nonneg (Finset.sum_nonneg fun k _ ↦ (hp k).le) hp0.le
  have hCI_nn : 0 ≤ CI := div_nonneg (mul_nonneg zero_le_two hd.le) hp0.le
  have hCstrip_nn : 0 ≤ Cstrip := mul_nonneg (div_nonneg hd.le (by norm_num))
    (add_nonneg (div_nonneg zero_le_two (hp _).le) (div_nonneg zero_le_two (hp _).le))
  refine isBigO_exp_div (by positivity : 0 < d / 6) 1 m
    (C := (Ctail + (CM + 2) * CI + Cstrip) / Real.pi) ?_
  have hev : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * Real.exp (-d / (6 * σ)) ≤ 1 := by
    have hu : Tendsto (fun σ : ℝ ↦ (d / 6) / σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    have h0 : Tendsto (fun σ : ℝ ↦ 2 * Real.exp (-d / (6 * σ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [Function.comp_def, show ∀ σ, -d / (6 * σ) = -(d / 6 / σ) by intro; ring,
        mul_zero] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul 2
    exact (h0.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev] with σ ⟨hσ, hσ1⟩ hε₂
  let S2 : ℝ → ℝ := fun x ↦
    p i.castSucc * laplaceCompPDF a σ x + p i.succ * laplaceCompPDF b σ x
  have hS2_pos : ∀ x, 0 < S2 x := fun x ↦
    add_pos (mul_pos (hp i.castSucc) (laplaceCompPDF_pos hσ x))
      (mul_pos (hp i.succ) (laplaceCompPDF_pos hσ x))
  have hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹) :=
    ((continuous_const.mul (continuous_laplaceCompPDF_of_pos hσ)).add
      (continuous_const.mul (continuous_laplaceCompPDF_of_pos hσ))).inv₀
      fun x ↦ (hS2_pos x).ne'
  let g : ℝ → ℝ := fun x ↦ (laplaceThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 /
    laplaceMixturePDF p μ (fun _ ↦ σ) x
  have hg_int : Integrable g := by
    simpa only [g, sq] using integrable_laplaceWassersteinMatrix_entry hp (fun _ ↦ hσ) i i
  have hinv_le : ∀ {x p₀ c : ℝ}, 0 < p₀ →
      ((p₀ ≤ p i.castSucc ∧ |x - a| / σ ≤ c) ∨
        (p₀ ≤ p i.succ ∧ |x - b| / σ ≤ c)) →
      (S2 x)⁻¹ ≤ (2 * σ / p₀) * Real.exp c := by
    intro x p₀ c hp₀ hside
    have haux : ∀ {pa pb μa μb : ℝ}, 0 < pa → 0 ≤ pb → p₀ ≤ pa → |x - μa| / σ ≤ c →
        (pa * laplaceCompPDF μa σ x + pb * laplaceCompPDF μb σ x)⁻¹ ≤
          (2 * σ / p₀) * Real.exp c := fun {pa pb μa μb} hpa hpb hpa0 hxc ↦ by
      have hexp : Real.exp (-c) ≤ Real.exp (-|x - μa| / σ) := by
        rw [neg_div]
        exact Real.exp_le_exp.mpr (neg_le_neg hxc)
      have hlow : (p₀ / (2 * σ)) * Real.exp (-c) ≤
          pa * laplaceCompPDF μa σ x + pb * laplaceCompPDF μb σ x :=
        (mul_le_mul (div_le_div_of_nonneg_right hpa0 (by positivity)) hexp (Real.exp_pos _).le
          (by positivity)).trans ((by rw [laplaceCompPDF_apply,
            TauCeti.Probability.laplacePDFReal_of_pos hσ]; ring :
            _ = pa * laplaceCompPDF μa σ x).le.trans
            (le_add_of_nonneg_right (mul_nonneg hpb (laplaceCompPDF_nonneg _ _ _))))
      exact (inv_anti₀ (by positivity) hlow).trans_eq
        (by rw [mul_inv, inv_div, ← Real.exp_neg, neg_neg])
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact haux (hp _) (hp _).le h1 h2
    · dsimp only [S2]; rw [add_comm]
      exact haux (hp _) (hp _).le h1 h2
  have hup : laplaceWassersteinMatrix p μ (fun _ ↦ σ) i i ≤
      laplaceTwoCompIntegral p μ (fun _ ↦ σ) i + Ctail * σ ^ 2 := by
    have hIoc : (∫ x in Set.Ioc a b, g x) ≤ laplaceTwoCompIntegral p μ (fun _ ↦ σ) i := by
      rw [laplaceTwoCompIntegral_apply, intervalIntegral.integral_of_le hab]
      refine setIntegral_mono_on hg_int.integrableOn
        (hS2_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun x _ ↦ ?_
      have hS2_le : S2 x ≤ laplaceMixturePDF p μ (fun _ ↦ σ) x := by
        rw [laplaceMixturePDF_apply, univ_sum_eq_pair_add_sdiff _ i]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k).le (laplaceCompPDF_nonneg _ _ _))
      have hsq1 : (laplaceThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 ≤ 1 := by
        rw [laplaceThetaTangentCDF_apply]
        have h1 := laplaceCompCDF_mem_Icc b σ x
        have h2 := laplaceCompCDF_mem_Icc a σ x
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      exact (div_le_div_of_nonneg_right hsq1 (laplaceMixturePDF_pos hp (fun _ ↦ hσ) x).le).trans
        ((one_div_le_one_div_of_le (hS2_pos x) hS2_le).trans (one_div _).le)
    have htail : ∀ (k : Fin (n + 1)) {s : Set ℝ}, MeasurableSet s →
        (∀ x ∈ s, (laplaceThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 ≤
          (σ * laplaceCompPDF (μ k) σ x) ^ 2) →
        (∫ x in s, g x) ≤ (σ ^ 2 / p k) * ∫ x in s, laplaceCompPDF (μ k) σ x :=
      fun k {s} hs hsq ↦ by
        have hm := setIntegral_mono_on hg_int.integrableOn
          (((integrable_laplaceCompPDF (μ k) σ).const_mul (σ ^ 2 / p k)).integrableOn) hs
          fun x hx ↦ by
            have hden := laplaceMixturePDF_pos (μ := μ) hp (fun _ ↦ hσ) x
            have hdiv : laplaceCompPDF (μ k) σ x ^ 2 / laplaceMixturePDF p μ (fun _ ↦ σ) x ≤
                laplaceCompPDF (μ k) σ x / p k := by
              rw [div_le_div_iff₀ hden (hp k), sq, mul_assoc]
              exact mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le
                (mul_laplaceCompPDF_le_mixture (μ := μ) (σ := fun _ ↦ σ)
                  (fun m ↦ (hp m).le) k x))
                (laplaceCompPDF_nonneg _ _ _)
            dsimp only [g]
            exact (div_le_div_of_nonneg_right (hsq x hx) hden.le).trans
              ((by ring_nf : _ = σ ^ 2 * (laplaceCompPDF (μ k) σ x ^ 2 /
                  laplaceMixturePDF p μ (fun _ ↦ σ) x)).le.trans
                ((mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)).trans_eq (by ring)))
        rwa [integral_const_mul] at hm
    have hIic : (∫ x in Set.Iic a, g x) ≤ σ ^ 2 / (2 * p i.castSucc) := by
      refine (htail i.castSucc measurableSet_Iic fun x (hx : x ≤ a) ↦ ?_).trans_eq ?_
      · rw [laplaceThetaTangentCDF_apply]
        have h01 := laplaceCompCDF_le_of_le hab hσ x
        have hnn := (laplaceCompCDF_mem_Icc b σ x).1
        have hbd := laplaceCompCDF_tail_left (μ₀ := a) hσ hx
        have h0 : 0 ≤ laplaceCompCDF a σ x - laplaceCompCDF b σ x := by
          dsimp only [a, b] at h01 ⊢; linarith
        have h1 : laplaceCompCDF a σ x - laplaceCompCDF b σ x ≤ σ * laplaceCompPDF a σ x := by
          dsimp only [a, b] at hnn hbd ⊢; linarith
        rw [← neg_sq (laplaceCompCDF (μ i.succ) σ x - laplaceCompCDF (μ i.castSucc) σ x), neg_sub]
        exact pow_le_pow_left₀ h0 h1 2
      · simp_rw [laplaceCompPDF_apply]
        rw [TauCeti.Probability.integral_laplacePDFReal_Iic (μ := a) hσ le_rfl, sub_self,
          zero_div, Real.exp_zero]
        ring
    have hIoi : (∫ x in Set.Ioi b, g x) ≤ σ ^ 2 / (2 * p i.succ) := by
      refine (htail i.succ measurableSet_Ioi fun x (hx : b < x) ↦ ?_).trans_eq ?_
      · rw [laplaceThetaTangentCDF_apply]
        have h01 := laplaceCompCDF_le_of_le hab hσ x
        have hle := (laplaceCompCDF_mem_Icc a σ x).2
        have hbd := laplaceCompCDF_tail_right (μ₀ := b) hσ hx.le
        have h0 : 0 ≤ laplaceCompCDF a σ x - laplaceCompCDF b σ x := by
          dsimp only [a, b] at h01 ⊢; linarith
        have h1 : laplaceCompCDF a σ x - laplaceCompCDF b σ x ≤ σ * laplaceCompPDF b σ x := by
          dsimp only [a, b] at hle hbd ⊢; linarith
        rw [← neg_sq (laplaceCompCDF (μ i.succ) σ x - laplaceCompCDF (μ i.castSucc) σ x), neg_sub]
        exact pow_le_pow_left₀ h0 h1 2
      · simp_rw [laplaceCompPDF_apply]
        rw [TauCeti.Probability.integral_laplacePDFReal_Ioi (μ := b) hσ le_rfl, sub_self,
          neg_zero, zero_div, Real.exp_zero]
        ring
    rw [laplaceWassersteinMatrix_apply]
    have hsplit : (∫ x : ℝ, laplaceThetaTangentCDF μ (fun _ ↦ σ) i x *
          laplaceThetaTangentCDF μ (fun _ ↦ σ) i x / laplaceMixturePDF p μ (fun _ ↦ σ) x) =
        (∫ x in Set.Iic a, g x) + (∫ x in Set.Ioc a b, g x) + (∫ x in Set.Ioi b, g x) := by
      simpa only [g, sq] using integral_split_three hab hg_int
    rw [hsplit]
    calc (∫ x in Set.Iic a, g x) + (∫ x in Set.Ioc a b, g x) + (∫ x in Set.Ioi b, g x)
        ≤ σ ^ 2 / (2 * p i.castSucc) + laplaceTwoCompIntegral p μ (fun _ ↦ σ) i +
            σ ^ 2 / (2 * p i.succ) := add_le_add (add_le_add hIic hIoc) hIoi
      _ = laplaceTwoCompIntegral p μ (fun _ ↦ σ) i + Ctail * σ ^ 2 := by
          dsimp only [Ctail]; ring
  have hI_nn : 0 ≤ laplaceTwoCompIntegral p μ (fun _ ↦ σ) i := by
    rw [laplaceTwoCompIntegral_apply]
    exact intervalIntegral.integral_nonneg hab fun x _ ↦ (inv_pos.mpr (hS2_pos x)).le
  have hI_le : laplaceTwoCompIntegral p μ (fun _ ↦ σ) i ≤ CI * σ * Real.exp (d / (2 * σ)) := by
    rw [laplaceTwoCompIntegral_apply]
    refine (intervalIntegral.integral_mono_on hab (hS2_cont.intervalIntegrable _ _)
      intervalIntegrable_const fun x ⟨hx1, hx2⟩ ↦ hinv_le hp0 ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, hba]; dsimp only [CI]; ring)
    have hmin : x - a ≤ d / 2 ∨ b - x ≤ d / 2 := by by_contra! h; linarith
    exact hmin.imp
      (fun hl ↦ ⟨min_le_left _ _, by
        rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
        exact (div_le_div_of_nonneg_right hl hσ.le).trans_eq (by ring)⟩)
      (fun hr ↦ ⟨min_le_right _ _, by
        rw [show x - b = -(b - x) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx2)]
        exact (div_le_div_of_nonneg_right hr hσ.le).trans_eq (by ring)⟩)
  have hden : ∀ x ∈ Set.Icc a b,
      laplaceMixturePDF p μ (fun _ ↦ σ) x ≤ (1 + CM * Real.exp (-d / σ)) * S2 x := by
    intro x ⟨hx1, hx2⟩
    have hterm : ∀ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
        p k * laplaceCompPDF (μ k) σ x ≤ p k * (Real.exp (-d / σ) * (S2 x / p0)) := by
      intro k hk
      have htri := mem_sdiff_pair_lt_or_gt hk
      have hstep : ∀ m₀ : Fin (n + 1), p0 ≤ p m₀ → p m₀ * laplaceCompPDF (μ m₀) σ x ≤ S2 x →
          |x - μ m₀| + d ≤ |x - μ k| →
          laplaceCompPDF (μ k) σ x ≤ Real.exp (-d / σ) * (S2 x / p0) :=
        fun m₀ hm0 hS hdist ↦ by
          have h1 : laplaceCompPDF (μ k) σ x ≤
              Real.exp (-d / σ) * laplaceCompPDF (μ m₀) σ x := by
            rw [laplaceCompPDF_apply, laplaceCompPDF_apply,
              TauCeti.Probability.laplacePDFReal_of_pos hσ,
              TauCeti.Probability.laplacePDFReal_of_pos hσ, mul_comm (Real.exp _), mul_assoc,
              ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hσ.le
          have h2 : laplaceCompPDF (μ m₀) σ x ≤ S2 x / p0 := by
            rw [le_div_iff₀ hp0]
            exact (mul_le_mul_of_nonneg_left hm0 (laplaceCompPDF_nonneg _ _ _)).trans
              ((mul_comm _ _).trans_le hS)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      refine mul_le_mul_of_nonneg_left ?_ (hp k).le
      rcases htri with hlt | hgt
      · have hd1 : d ≤ a - μ k := by
          dsimp only [a]
          rw [hμ.apply_eq i.castSucc, hμ.apply_eq k, Fin.val_castSucc]
          have : ((k.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast (hlt : k.val + 1 ≤ i.val)
          nlinarith
        exact hstep i.castSucc (min_le_left _ _)
          (le_add_of_nonneg_right (mul_nonneg (hp _).le (laplaceCompPDF_nonneg _ _ _)))
          (by rw [abs_of_nonneg (sub_nonneg.mpr hx1),
                  abs_of_nonneg (by linarith [hsm hlt])]; linarith)
      · have hd2 : d ≤ μ k - b := by
          dsimp only [b]
          rw [hμ.apply_eq k, hμ.apply_eq i.succ, Fin.val_succ]
          push_cast
          have : ((i.val : ℝ) + 2) ≤ (k.val : ℝ) := by exact_mod_cast (hgt : i.val + 1 + 1 ≤ k.val)
          nlinarith
        exact hstep i.succ (min_le_right _ _)
          (le_add_of_nonneg_left (mul_nonneg (hp _).le (laplaceCompPDF_nonneg _ _ _)))
          (by rw [show x - b = -(b - x) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx2),
                  show x - μ k = -(μ k - x) by ring, abs_neg,
                  abs_of_nonneg (by linarith [hsm hgt])]; linarith)
    rw [laplaceMixturePDF_apply,
      univ_sum_eq_pair_add_sdiff (fun k ↦ p k * laplaceCompPDF (μ k) σ x) i]
    have hrest : (∑ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
          p k * laplaceCompPDF (μ k) σ x) ≤ CM * Real.exp (-d / σ) * S2 x :=
      ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hp k).le)
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (hS2_pos x).le hp0.le))).trans_eq
          (by dsimp only [CM]; ring))
    change S2 x + _ ≤ _
    linarith
  set ε₁ := CM * Real.exp (-d / σ)
  set ε₂ := 2 * Real.exp (-d / (6 * σ))
  have hε₁_nn : 0 ≤ ε₁ := mul_nonneg hCM_nn (Real.exp_pos _).le
  have hε₂_nn : 0 ≤ ε₂ := mul_nonneg zero_le_two (Real.exp_pos _).le
  have hnum : ∀ x ∈ Set.Icc (a + d / 3) (b - d / 3),
      1 - ε₂ ≤ (laplaceThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 := by
    intro x ⟨hx1, hx2⟩
    have ht1 : 1 - laplaceCompCDF a σ x ≤ ε₂ / 4 := by
      rw [laplaceCompCDF_tail_right hσ (by linarith), laplaceCompPDF_apply,
        TauCeti.Probability.laplacePDFReal_of_pos hσ, abs_of_nonneg (by linarith)]
      have hexp : Real.exp (-(x - a) / σ) ≤ Real.exp (-d / (6 * σ)) := Real.exp_le_exp.mpr (by
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hσ]; nlinarith)
      have heq : σ * ((2 * σ)⁻¹ * Real.exp (-(x - a) / σ)) =
          Real.exp (-(x - a) / σ) / 2 := by
        field_simp [hσ.ne']
      rw [heq]; dsimp only [ε₂]; linarith
    have ht2 : laplaceCompCDF b σ x ≤ ε₂ / 4 := by
      rw [laplaceCompCDF_tail_left hσ (by linarith), laplaceCompPDF_apply,
        TauCeti.Probability.laplacePDFReal_of_pos hσ, abs_of_nonpos (by linarith)]
      have hexp : Real.exp (-(-(x - b)) / σ) ≤ Real.exp (-d / (6 * σ)) := Real.exp_le_exp.mpr (by
        rw [show -(-(x - b)) / σ = -((b - x) / σ) by ring,
          show -d / (6 * σ) = -(d / (6 * σ)) by ring, neg_le_neg_iff,
          div_le_div_iff₀ (by positivity) hσ]
        nlinarith)
      have heq : σ * ((2 * σ)⁻¹ * Real.exp (-(-(x - b)) / σ)) =
          Real.exp (-(-(x - b)) / σ) / 2 := by field_simp [hσ.ne']
      rw [heq]; dsimp only [ε₂]; linarith
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε₂ / 2)
      (by linarith : 1 - ε₂ / 2 ≤ laplaceCompCDF a σ x - laplaceCompCDF b σ x) 2
    rw [laplaceThetaTangentCDF_apply]
    nlinarith
  have hlow := diag_ge_of_strip (F := laplaceThetaTangentCDF μ (fun _ ↦ σ) i)
    (ρ := laplaceMixturePDF p μ (fun _ ↦ σ)) (S2 := S2) (a := a) (b := b)
    (δ₁ := d / 3) (δ₂ := d / 3)
    (B₁ := (2 * σ / p i.castSucc) * Real.exp (d / (3 * σ)))
    (B₂ := (2 * σ / p i.succ) * Real.exp (d / (3 * σ)))
    (M₁ := 1 + ε₁) (c := 1 - ε₂) (by positivity) (by positivity)
    (by rw [hba]; linarith) (add_pos_of_pos_of_nonneg zero_lt_one hε₁_nn) (sub_nonneg.mpr hε₂)
    (fun x ↦ laplaceMixturePDF_pos hp (fun _ ↦ hσ) x) hS2_pos hS2_cont
    (by simpa only [sq] using integrable_laplaceWassersteinMatrix_entry hp (fun _ ↦ hσ) i i)
    (fun x ⟨hx1, hx2⟩ ↦ hinv_le (hp i.castSucc) (Or.inl ⟨le_rfl, by
      rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
      exact (div_le_div_of_nonneg_right (by linarith : x - a ≤ d / 3) hσ.le).trans_eq (by ring)⟩))
    (fun x ⟨hx1, hx2⟩ ↦ hinv_le (hp i.succ) (Or.inr ⟨le_rfl, by
      rw [show x - b = -(b - x) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx2)]
      exact (div_le_div_of_nonneg_right (by linarith : b - x ≤ d / 3) hσ.le).trans_eq (by ring)⟩))
    hden hnum
  set Sstrip := (d / 3) * ((2 * σ / p i.castSucc) * Real.exp (d / (3 * σ))) +
    (d / 3) * ((2 * σ / p i.succ) * Real.exp (d / (3 * σ)))
  have hSstrip_nn : 0 ≤ Sstrip := add_nonneg
    (mul_nonneg (div_nonneg hd.le (by norm_num))
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hσ.le) (hp _).le) (Real.exp_pos _).le))
    (mul_nonneg (div_nonneg hd.le (by norm_num))
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hσ.le) (hp _).le) (Real.exp_pos _).le))
  have hlow' : ((1 - ε₂) / (1 + ε₁)) * (laplaceTwoCompIntegral p μ (fun _ ↦ σ) i - Sstrip) ≤
      laplaceWassersteinMatrix p μ (fun _ ↦ σ) i i := by
    rw [laplaceWassersteinMatrix_apply]
    refine (le_of_eq ?_).trans (by simpa only [sq] using hlow)
    rw [laplaceTwoCompIntegral_apply]
    dsimp only [Sstrip]
    ring
  have habs := abs_sub_le_of_bounds hup (mul_nonneg hCtail_nn (sq_nonneg σ))
    hI_nn hSstrip_nn hε₁_nn hε₂_nn hlow'
  have he1 : Real.exp (-d / σ) ≤ Real.exp (-(d / 6) / σ) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by linarith) hσ.le)
  have he2 : Real.exp (-d / (6 * σ)) ≤ Real.exp (-(d / 6) / σ) :=
    le_of_eq (by congr 1; ring)
  have hK1 : 1 ≤ Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [neg_div, ← sub_eq_neg_add, show d / (2 * σ) - d / 6 / σ = d / (3 * σ) by ring]
    positivity
  have hσ_mul : ∀ x : ℝ, x * σ = x * (σ⁻¹ ^ 1 * σ ^ 2) := fun x ↦ by congr 1; field_simp [hσ.ne']
  have ht1 : Ctail * σ ^ 2 ≤
      Ctail * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) * (σ ^ 2 * Real.exp (d / (2 * σ))) := by
    have hpow : Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 1 * σ ^ 2) := by field_simp [hσ.ne']
    have hpow_nn : 0 ≤ σ⁻¹ ^ 1 * σ ^ 2 := by positivity
    calc Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 1 * σ ^ 2) := hpow
      _ ≤ Ctail * 1 * (σ⁻¹ ^ 1 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1.le hCtail_nn) hpow_nn
      _ ≤ Ctail * (Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ))) *
            (σ⁻¹ ^ 1 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 hCtail_nn) hpow_nn
      _ = Ctail * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) *
            (σ ^ 2 * Real.exp (d / (2 * σ))) := by ring
  have ht2 : (ε₁ + ε₂) * laplaceTwoCompIntegral p μ (fun _ ↦ σ) i ≤
      (CM + 2) * CI * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) *
        (σ ^ 2 * Real.exp (d / (2 * σ))) := by
    have hsum_e : ε₁ + ε₂ ≤ (CM + 2) * Real.exp (-(d / 6) / σ) :=
      (add_le_add (mul_le_mul_of_nonneg_left he1 hCM_nn)
        (mul_le_mul_of_nonneg_left he2 zero_le_two)).trans_eq (by ring)
    calc (ε₁ + ε₂) * laplaceTwoCompIntegral p μ (fun _ ↦ σ) i
        ≤ ((CM + 2) * Real.exp (-(d / 6) / σ)) * (CI * σ * Real.exp (d / (2 * σ))) :=
          mul_le_mul hsum_e hI_le hI_nn
            (mul_nonneg (add_nonneg hCM_nn zero_le_two) (Real.exp_pos _).le)
      _ = ((CM + 2) * Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) * CI) * σ := by ring
      _ = ((CM + 2) * Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) * CI) *
            (σ⁻¹ ^ 1 * σ ^ 2) := hσ_mul _
      _ = (CM + 2) * CI * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) *
            (σ ^ 2 * Real.exp (d / (2 * σ))) := by ring
  have ht3 : Sstrip ≤
      Cstrip * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) * (σ ^ 2 * Real.exp (d / (2 * σ))) := by
    have hexp : Real.exp (d / (3 * σ)) = Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hSeq : Sstrip = Cstrip * σ * Real.exp (d / (3 * σ)) := by
      dsimp only [Sstrip, Cstrip]; ring
    calc Sstrip = Cstrip * Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) * σ := by
          rw [hSeq, hexp]; ring
      _ = Cstrip * Real.exp (-(d / 6) / σ) * Real.exp (d / (2 * σ)) * (σ⁻¹ ^ 1 * σ ^ 2) :=
          hσ_mul _
      _ ≤ Cstrip * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) *
            (σ ^ 2 * Real.exp (d / (2 * σ))) := le_of_eq (by ring)
  have hK_pos : 0 < laplaceScalingFactor d σ := laplaceScalingFactor_pos d hσ
  rw [abs_div, abs_of_pos hK_pos, div_le_iff₀ hK_pos]
  calc |laplaceWassersteinMatrix p μ (fun _ ↦ σ) i i -
          laplaceTwoCompIntegral p μ (fun _ ↦ σ) i|
      ≤ (Ctail + (CM + 2) * CI + Cstrip) * ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) *
          (σ ^ 2 * Real.exp (d / (2 * σ))) := by linarith
    _ = ((Ctail + (CM + 2) * CI + Cstrip) / Real.pi) *
          ((σ⁻¹) ^ 1 * Real.exp (-(d / 6) / σ)) * laplaceScalingFactor d σ := by
        rw [laplaceScalingFactor_apply]
        have : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp

end Papers.arxiv_2309_12997

end
