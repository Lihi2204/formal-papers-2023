module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Deanna
   Needell, Mojtaba Soltanalian, "One-Bit Quadratic Compressed Sensing: From Sample Abundance to
   Linear Feasibility", arXiv:2303.09594 (v1), https://arxiv.org/abs/2303.09594. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Sketch Matrix Moments and Maximum of i.i.d. Standard Gaussians

This module formalizes the second-moment row-norm identities for sketched blocks under the canonical
standard Gaussian matrix law `TauCeti.Probability.stdGaussianMatrix`, and the logarithmic lower
bound on the expected maximum of i.i.d. standard Gaussian random variables under
`Analysis.stdGaussianPiMeasure` used in the convergence analysis of Gaussian-sketched Block SKM for
one-bit quadratic compressed sensing (`arXiv:2303.09594v1`).

## Main declarations

- `Papers.arxiv_2303_09594.integrable_entry_stdGaussianMatrix`: entrywise integrability under
  `TauCeti.Probability.stdGaussianMatrix k' k'`.
- `Papers.arxiv_2303_09594.integral_entry_stdGaussianMatrix`,
  `Papers.arxiv_2303_09594.integral_entry_sq_stdGaussianMatrix`,
  `Papers.arxiv_2303_09594.integral_entry_mul_entry_stdGaussianMatrix`: entrywise mean,
  variance, and off-diagonal orthogonality of `TauCeti.Probability.stdGaussianMatrix k' k'`.
- `Papers.arxiv_2303_09594.integrable_sketched_entry_sq`,
  `Papers.arxiv_2303_09594.integral_sketched_fixed_row_norm_sq`,
  `Papers.arxiv_2303_09594.integral_sketched_random_row_norm_sq_le`,
  `Papers.arxiv_2303_09594.measure_sketched_col_dot_eq_zero`: integrability and expected squared
  $\ell^2$ norm of a fixed row and an arbitrary selected row of $\mathbf{G}^{\top}\hat{\mathbf{B}}$,
  and almost-sure nonvanishing of nonzero sketched column dot products.
- `Papers.arxiv_2303_09594.tail_sup'_stdGaussianMatrix_row`,
  `Papers.arxiv_2303_09594.exists_const_le_integral_sup_stdGaussianVec`,
  `Papers.arxiv_2303_09594.exists_const_le_integral_sketched_linfty`,
  `Papers.arxiv_2303_09594.exists_const_le_integral_sketched_abs_linfty`: row-maximum tail
  lower bound and universal lower bound
  $\mathbb{E}[\max_{t} \langle \mathbf{g}_t, \mathbf{u} \rangle] \ge c \|\mathbf{u}\|_2
  \sqrt{\log k'}$ for $k' \ge 2$ over `Analysis.stdGaussianPiMeasure k'` and
  `TauCeti.Probability.stdGaussianMatrix k' k'`.

## Source correspondence

`ISIT2023_version.tex`:
- `\eqref{St_3}`: `integral_entry_stdGaussianMatrix`, `integral_entry_sq_stdGaussianMatrix`,
  `integral_entry_mul_entry_stdGaussianMatrix`.
- `\eqref{St_12}`–`\eqref{St_1200}`: `integral_sketched_fixed_row_norm_sq`,
  `integral_sketched_random_row_norm_sq_le`.
- `\eqref{St_14}`: `exists_const_le_integral_sup_stdGaussianVec`,
  `exists_const_le_integral_sketched_linfty`, `exists_const_le_integral_sketched_abs_linfty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_09594

open MeasureTheory Filter Set
open TauCeti.Probability (stdGaussianMatrix stdGaussianMatrix_def
  measurePreserving_of_pi_stdGaussianMatrix)
open PaperLib.Analysis (stdGaussianPiMeasure stdGaussianPiMeasure_def)
open scoped Matrix NNReal

/-! ### Standard Gaussian Sketch Matrix Moments -/

private lemma integral_entry_mul_entry_eq_kron (k' : ℕ) (a₁ b₁ a₂ b₂ : Fin k') :
    ∫ G, G a₁ b₁ * G a₂ b₂ ∂(stdGaussianMatrix k' k') =
      (1 : Matrix (Fin k') (Fin k') ℝ) a₁ a₂ * (1 : Matrix (Fin k') (Fin k') ℝ) b₁ b₂ := by
  rw [stdGaussianMatrix_def]
  have hcov := TauCeti.Probability.covariance_matrixNormalMeasure
    (0 : Matrix (Fin k') (Fin k') ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one a₁ a₂ b₁ b₂
  rw [ProbabilityTheory.covariance_eq_sub
    (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 a₁ b₁ 2)
    (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 a₂ b₂ 2),
    TauCeti.Probability.integral_apply_matrixNormalMeasure,
    TauCeti.Probability.integral_apply_matrixNormalMeasure] at hcov
  simpa using hcov

/-- Each entry of a standard Gaussian matrix has mean zero: $\mathbb{E}[G_{ab}] = 0$. -/
theorem integral_entry_stdGaussianMatrix (k' : ℕ) (a b : Fin k') :
    ∫ G, G a b ∂(stdGaussianMatrix k' k') = 0 := by
  rw [stdGaussianMatrix_def, TauCeti.Probability.integral_apply_matrixNormalMeasure]
  rfl

/-- Each entry of a standard Gaussian matrix has second moment one: $\mathbb{E}[G_{ab}^2] = 1$. -/
theorem integral_entry_sq_stdGaussianMatrix (k' : ℕ) (a b : Fin k') :
    ∫ G, G a b ^ 2 ∂(stdGaussianMatrix k' k') = 1 := by
  simp_rw [sq]
  rw [integral_entry_mul_entry_eq_kron]
  simp

/-- Distinct entries of a standard Gaussian matrix are uncorrelated:
$\mathbb{E}[G_{a_1 b_1} G_{a_2 b_2}] = 0$ for $(a_1, b_1) \ne (a_2, b_2)$. -/
theorem integral_entry_mul_entry_stdGaussianMatrix {k' : ℕ} {a₁ b₁ a₂ b₂ : Fin k'}
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    ∫ G, G a₁ b₁ * G a₂ b₂ ∂(stdGaussianMatrix k' k') = 0 := by
  rw [integral_entry_mul_entry_eq_kron]
  have hdisj : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  rcases hdisj with ha | hb
  · simp [Matrix.one_apply_ne ha]
  · simp [Matrix.one_apply_ne hb]

/-! ### Expected Squared Row Norm of a Sketched Block -/

/-- Each entry projection `G ↦ G a b` is integrable under `stdGaussianMatrix k' k'`. -/
theorem integrable_entry_stdGaussianMatrix (k' : ℕ) (a b : Fin k') :
    Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ G a b) (stdGaussianMatrix k' k') := by
  rw [stdGaussianMatrix_def]
  exact (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 a b 1).integrable le_rfl

private lemma integrable_entry_mul_entry_stdGaussianMatrix (k' : ℕ) (a₁ b₁ a₂ b₂ : Fin k') :
    Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ G a₁ b₁ * G a₂ b₂)
      (stdGaussianMatrix k' k') := by
  have h1 : MemLp (fun G : Matrix (Fin k') (Fin k') ℝ ↦ G a₁ b₁) 2 (stdGaussianMatrix k' k') := by
    simpa [stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 a₁ b₁ 2
  have h2 : MemLp (fun G : Matrix (Fin k') (Fin k') ℝ ↦ G a₂ b₂) 2 (stdGaussianMatrix k' k') := by
    simpa [stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 a₂ b₂ 2
  exact h1.integrable_mul h2

private lemma expand_sketched_entry_sq {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (j : Fin k') (i₂ : Fin n)
    (G : Matrix (Fin k') (Fin k') ℝ) :
    ((Gᵀ * Bhat) j i₂) ^ 2 =
      ∑ i₁ : Fin k', ∑ i₁' : Fin k', (Bhat i₁ i₂ * Bhat i₁' i₂) * (G i₁ j * G i₁' j) := by
  rw [sq, Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₁' _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

/-- Each squared entry `((Gᵀ * Bhat) j i₂)^2` is integrable under `stdGaussianMatrix k' k'`. -/
theorem integrable_sketched_entry_sq {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (j : Fin k') (i₂ : Fin n) :
    Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) j i₂) ^ 2)
      (stdGaussianMatrix k' k') := by
  simp_rw [expand_sketched_entry_sq Bhat j i₂]
  exact integrable_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₁' _ ↦
      (integrable_entry_mul_entry_stdGaussianMatrix k' i₁ j i₁' j).const_mul _

private lemma integral_sketched_entry_sq {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (j : Fin k') (i₂ : Fin n) :
    ∫ G, ((Gᵀ * Bhat) j i₂) ^ 2 ∂(stdGaussianMatrix k' k') =
      ∑ i₁ : Fin k', Bhat i₁ i₂ ^ 2 := by
  simp_rw [expand_sketched_entry_sq Bhat j i₂]
  rw [integral_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₁' _ ↦
      (integrable_entry_mul_entry_stdGaussianMatrix k' i₁ j i₁' j).const_mul _]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finsetSum _ fun i₁' _ ↦
    (integrable_entry_mul_entry_stdGaussianMatrix k' i₁ j i₁' j).const_mul _]
  rw [Finset.sum_eq_single i₁]
  · rw [integral_const_mul,
      show (fun G : Matrix (Fin k') (Fin k') ℝ ↦ G i₁ j * G i₁ j) = fun G ↦ G i₁ j ^ 2 by
        ext G; ring,
      integral_entry_sq_stdGaussianMatrix]
    ring
  · intro i₁' _ hne
    rw [integral_const_mul,
      integral_entry_mul_entry_stdGaussianMatrix (by simp [hne.symm]), mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ i₁)).elim

/-- For any fixed row index $j$ and block $\hat{\mathbf{B}} \in \mathbb{R}^{k' \times n}$,
the expected squared $\ell^2$ norm of row $j$ of $\mathbf{G}^{\top}\hat{\mathbf{B}}$ equals
$\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$. -/
theorem integral_sketched_fixed_row_norm_sq {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (j : Fin k') :
    ∫ G, ∑ i₂ : Fin n, ((Gᵀ * Bhat) j i₂) ^ 2 ∂(stdGaussianMatrix k' k') =
      ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 := by
  rw [integral_finsetSum _ fun i₂ _ ↦ integrable_sketched_entry_sq Bhat j i₂]
  simp_rw [integral_sketched_entry_sq]
  exact Finset.sum_comm

/-- For any row-selection rule $j^{\star}(\mathbf{G})$, the expected squared $\ell^2$ norm of row
$j^{\star}(\mathbf{G})$ of $\mathbf{G}^{\top}\hat{\mathbf{B}}$ is at most
$k' \|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$. -/
theorem integral_sketched_random_row_norm_sq_le {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ)
    (jStar : Matrix (Fin k') (Fin k') ℝ → Fin k') :
    ∫ G, ∑ i₂ : Fin n, ((Gᵀ * Bhat) (jStar G) i₂) ^ 2 ∂(stdGaussianMatrix k' k') ≤
      (k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 := by
  let f : Matrix (Fin k') (Fin k') ℝ → ℝ :=
    fun G ↦ ∑ i₂ : Fin n, ((Gᵀ * Bhat) (jStar G) i₂) ^ 2
  let H : Matrix (Fin k') (Fin k') ℝ → ℝ :=
    fun G ↦ ∑ t : Fin k', ∑ i₂ : Fin n, ((Gᵀ * Bhat) t i₂) ^ 2
  have hH_int : Integrable H (stdGaussianMatrix k' k') :=
    integrable_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ integrable_sketched_entry_sq Bhat t i₂
  have hH_eq : ∫ G, H G ∂(stdGaussianMatrix k' k') =
      (k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 := by
    dsimp only [H]
    rw [integral_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ integrable_sketched_entry_sq Bhat t i₂]
    simp_rw [integral_sketched_fixed_row_norm_sq]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hf_nonneg : ∀ G, 0 ≤ f G := fun G ↦ Finset.sum_nonneg fun i₂ _ ↦ sq_nonneg _
  have hf_le : ∀ G, f G ≤ H G := fun G ↦
    Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun i₂ _ ↦ sq_nonneg _)
      (Finset.mem_univ (jStar G))
  rw [← hH_eq]
  by_cases hmeas : AEStronglyMeasurable f (stdGaussianMatrix k' k')
  · exact integral_mono
      (hH_int.mono' hmeas (ae_of_all _ fun G ↦ by
        rw [Real.norm_of_nonneg (hf_nonneg G)]; exact hf_le G))
      hH_int hf_le
  · rw [integral_undef fun hint ↦ hmeas hint.aestronglyMeasurable]
    exact integral_nonneg fun G ↦ (hf_nonneg G).trans (hf_le G)

/-! ### Universal Lower Bound on Maximum of i.i.d. Standard Gaussians -/

private lemma map_eval_stdGaussianVec (k' : ℕ) (i : Fin k') :
    (stdGaussianPiMeasure k').map (Function.eval i) = ProbabilityTheory.gaussianReal 0 1 := by
  rw [stdGaussianPiMeasure_def, Measure.pi_map_eval]
  simp

private lemma integrable_eval_stdGaussianVec (k' : ℕ) (i : Fin k') :
    Integrable (fun g : Fin k' → ℝ ↦ g i) (stdGaussianPiMeasure k') := by
  refine (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp ?_
  rw [map_eval_stdGaussianVec]
  exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl

private lemma integral_eval_stdGaussianVec (k' : ℕ) (i : Fin k') :
    ∫ g : Fin k' → ℝ, g i ∂(stdGaussianPiMeasure k') = 0 := by
  have h : ∫ x, x ∂((stdGaussianPiMeasure k').map (Function.eval i)) =
      ∫ g : Fin k' → ℝ, g i ∂(stdGaussianPiMeasure k') :=
    integral_map_of_stronglyMeasurable
      (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i) stronglyMeasurable_id
  rw [map_eval_stdGaussianVec, ProbabilityTheory.integral_id_gaussianReal] at h
  exact h.symm

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    Continuous (fun g : ι → ℝ ↦ s.sup' hs g) := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using continuous_apply a
    · have heq : (fun g : ι → ℝ ↦ (Finset.cons a s ha).sup' hs g) =
          fun g ↦ max (g a) (s.sup' hs' g) := by
        ext g
        exact Finset.sup'_cons hs' g
      rw [heq]
      exact (continuous_apply a).max (ih hs')

private lemma integrable_sup'_stdGaussianVec {k' : ℕ}
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) :
    Integrable (fun g : Fin k' → ℝ ↦ Finset.univ.sup' hne g) (stdGaussianPiMeasure k') := by
  have ⟨i₀, _⟩ := hne
  have hsum_int : Integrable (fun g : Fin k' → ℝ ↦ ∑ i : Fin k', |g i|)
      (stdGaussianPiMeasure k') :=
    integrable_finsetSum _ fun i _ ↦ (integrable_eval_stdGaussianVec k' i).norm
  refine hsum_int.mono' (continuous_finset_sup' Finset.univ hne).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hle1 : -g i₀ ≤ |g i₀| := neg_le_abs (g i₀)
    have hle2 : |g i₀| ≤ ∑ i : Fin k', |g i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ i₀)
    have hle3 : g i₀ ≤ Finset.univ.sup' hne g := Finset.le_sup' g (Finset.mem_univ i₀)
    linarith
  · exact Finset.sup'_le hne g fun i _ ↦
      (le_abs_self (g i)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i))

private lemma integral_neg_part_sup'_le_one {k' : ℕ}
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) :
    ∫ g, max (-Finset.univ.sup' hne g) 0 ∂(stdGaussianPiMeasure k') ≤ 1 := by
  have ⟨i₀, _⟩ := hne
  have hle_coord :
      ∫ g, max (-Finset.univ.sup' hne g) 0 ∂(stdGaussianPiMeasure k') ≤
        ∫ g, max (-g i₀) 0 ∂(stdGaussianPiMeasure k') :=
    integral_mono
      ((integrable_sup'_stdGaussianVec hne).neg.sup (integrable_const 0))
      ((integrable_eval_stdGaussianVec k' i₀).neg.sup (integrable_const 0))
      fun g ↦ max_le_max_right 0 (neg_le_neg (Finset.le_sup' g (Finset.mem_univ i₀)))
  have hmap_eq :
      ∫ g, max (-g i₀) 0 ∂(stdGaussianPiMeasure k') =
        ∫ x, max (-x) 0 ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have h := integral_map_of_stronglyMeasurable
      (φ := Function.eval i₀) (μ := stdGaussianPiMeasure k')
      (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₀)
      ((continuous_neg.max (continuous_const (y := (0 : ℝ)))).stronglyMeasurable)
    rw [map_eval_stdGaussianVec] at h
    exact h.symm
  have hmem2 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hquad_le :
      ∫ x, max (-x) 0 ∂(ProbabilityTheory.gaussianReal 0 1) ≤
        ∫ x, (1 + x ^ 2) / 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by
    refine integral_mono ((hmem2.integrable (by norm_num)).neg.sup (integrable_const 0))
      (((integrable_const (1 : ℝ)).add hmem2.integrable_sq).div_const 2) fun x ↦ ?_
    rw [max_le_iff]
    constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg x]
  have hquad_val :
      ∫ x, (1 + x ^ 2) / 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, ProbabilityTheory.integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    rw [integral_div, integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x ^ 2)
      (integrable_const 1) hmem2.integrable_sq, integral_const, probReal_univ, one_smul]
    linarith
  linarith

private lemma tail_sup'_stdGaussianVec {k' : ℕ}
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) (u : ℝ) :
    1 - Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ u) ≤
      (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} := by
  have hset_le :
      {g : Fin k' → ℝ | Finset.univ.sup' hne g ≤ u} =
        Set.univ.pi (fun _ : Fin k' ↦ Set.Iic u) := by
    ext g
    simp [Finset.sup'_le_iff, Pi.le_def]
  have hmeas_le : MeasurableSet {g : Fin k' → ℝ | Finset.univ.sup' hne g ≤ u} := by
    rw [hset_le]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hcompl :
      {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} =
        {g : Fin k' → ℝ | Finset.univ.sup' hne g ≤ u}ᶜ := by
    ext g; simp [not_le]
  have hpi_meas :
      (stdGaussianPiMeasure k') {g : Fin k' → ℝ | Finset.univ.sup' hne g ≤ u} =
        ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic u)) ^ k' := by
    rw [hset_le, stdGaussianPiMeasure_def, Measure.pi_pi]
    simp
  have hIic :
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic u) =
        1 - ProbabilityTheory.gaussianQ u := by
    rw [ProbabilityTheory.gaussianQ_eq_measureReal_Ioi, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
    ring
  have hreal_gt :
      (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} =
        1 - (1 - ProbabilityTheory.gaussianQ u) ^ k' := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas_le]
    simp only [Measure.real, hpi_meas, ENNReal.toReal_pow]
    rw [← Measure.real_def, hIic]
  rw [hreal_gt]
  have hq_nonneg : 0 ≤ 1 - ProbabilityTheory.gaussianQ u := by
    linarith [ProbabilityTheory.gaussianQ_lt_one u]
  have hexp2 : (1 - ProbabilityTheory.gaussianQ u) ^ k' ≤
      Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ u) := by
    calc
      (1 - ProbabilityTheory.gaussianQ u) ^ k' ≤
          (Real.exp (-ProbabilityTheory.gaussianQ u)) ^ k' :=
        pow_le_pow_left₀ hq_nonneg (Real.one_sub_le_exp_neg _) k'
      _ = Real.exp ((k' : ℝ) * -ProbabilityTheory.gaussianQ u) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ u) := by ring_nf
  linarith

private lemma large_k_sup'_bound {k' : ℕ} (hk' : 810000 ≤ k')
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) :
    (1 / 6 : ℝ) * Real.sqrt (Real.log k') ≤
      ∫ g, Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') := by
  have hk'_real : (810000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by linarith
  set r : ℝ := Real.sqrt (Real.sqrt k')
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk'_pos)
  have hr_ge : (30 : ℝ) ≤ r := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _),
      Real.le_sqrt (by norm_num) hk'_pos.le]
    linarith
  have hr4 : r ^ 4 = (k' : ℝ) := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt k') ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (k' : ℝ) := Real.sq_sqrt hk'_pos.le
  have hlog_le : Real.log k' ≤ 4 * r := by
    have h1 : Real.log k' = 4 * Real.log r := by rw [← hr4, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hlog_ge12 : (12 : ℝ) ≤ Real.log k' := by
    have hexp12 : Real.exp 12 ≤ (k' : ℝ) := by
      calc
        Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 12
        _ ≤ (k' : ℝ) := by linarith [show (3 : ℝ) ^ 12 = 531441 by norm_num]
    rw [← Real.log_exp 12]
    exact Real.log_le_log (Real.exp_pos 12) hexp12
  set u : ℝ := Real.sqrt (Real.log k')
  have hu_ge3 : (3 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = Real.log k' := Real.sq_sqrt (by linarith)
  have hu2_le : u ^ 2 + 1 ≤ 5 * r := by linarith
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have hexp_half : Real.exp (-u ^ 2 / 2) = (Real.sqrt k')⁻¹ := by
    have hpos_sq : (Real.exp (u ^ 2 / 2)) ^ 2 = (Real.sqrt k') ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (u ^ 2 / 2) = Real.log k' by linarith,
        Real.exp_log hk'_pos, Real.sq_sqrt hk'_pos.le]
    have heq : Real.exp (u ^ 2 / 2) = Real.sqrt k' := by
      nlinarith [Real.exp_pos (u ^ 2 / 2), Real.sqrt_pos.mpr hk'_pos]
    rw [← heq, show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
  have hkQ : (2 : ℝ) ≤ (k' : ℝ) * ProbabilityTheory.gaussianQ u := by
    have hQ : (u / (u ^ 2 + 1)) * ProbabilityTheory.gaussianPDFReal 0 1 u ≤
        ProbabilityTheory.gaussianQ u := by
      rw [ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
      exact mul_le_mul_of_nonneg_right (ProbabilityTheory.div_add_one_lt_millsRatio u).le
        (ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).le
    have hφ_eq : ProbabilityTheory.gaussianPDFReal 0 1 u =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt k')⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring, hexp_half]
    have hsqrt_k : (k' : ℝ) = Real.sqrt k' * Real.sqrt k' := (Real.mul_self_sqrt hk'_pos.le).symm
    have hs_ne : Real.sqrt k' ≠ 0 := (Real.sqrt_pos.mpr hk'_pos).ne'
    have hr_sq : r ^ 2 = Real.sqrt k' := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      (2 : ℝ) ≤ r / 15 := by linarith
      _ ≤ (Real.sqrt k' * u) / ((u ^ 2 + 1) * Real.sqrt (2 * Real.pi)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hstep1 : (u ^ 2 + 1) * Real.sqrt (2 * Real.pi) ≤ 15 * r := by
          nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
        have hstep2 : r * (15 * r) ≤ Real.sqrt k' * u * 15 := by
          rw [← hr_sq]
          nlinarith [sq_nonneg r]
        have hstep3 : r * ((u ^ 2 + 1) * Real.sqrt (2 * Real.pi)) ≤ r * (15 * r) :=
          mul_le_mul_of_nonneg_left hstep1 hr_pos.le
        linarith
      _ = (k' : ℝ) * ((u / (u ^ 2 + 1)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt k')⁻¹)) := by
        rw [hsqrt_k]
        field_simp [hs_ne]
        rw [Real.sq_sqrt hk'_pos.le, Real.sq_sqrt hk'_pos.le]
      _ ≤ (k' : ℝ) * ProbabilityTheory.gaussianQ u := by
        rw [← hφ_eq]
        exact mul_le_mul_of_nonneg_left hQ hk'_pos.le
  have htail_ge : (1 / 2 : ℝ) ≤
      (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} := by
    have hexp2 : Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ u) ≤ 1 / 2 := by
      rw [show -(k' : ℝ) * ProbabilityTheory.gaussianQ u =
        -((k' : ℝ) * ProbabilityTheory.gaussianQ u) by ring, Real.exp_neg]
      have hge2 : (2 : ℝ) ≤ Real.exp ((k' : ℝ) * ProbabilityTheory.gaussianQ u) := by
        linarith [Real.add_one_le_exp ((k' : ℝ) * ProbabilityTheory.gaussianQ u)]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at hge2 ⊢; exact hge2)
    linarith [tail_sup'_stdGaussianVec hne u]
  have hsup_int := integrable_sup'_stdGaussianVec hne
  have hmax_pos_int := hsup_int.sup (integrable_const (0 : ℝ))
  have hpos_part : (1 / 2 : ℝ) * u ≤
      ∫ g, max (Finset.univ.sup' hne g) 0 ∂(stdGaussianPiMeasure k') := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun g ↦ le_max_right (Finset.univ.sup' hne g) 0) hmax_pos_int u
    have hmeas_le :
        (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} ≤
          (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u ≤ max (Finset.univ.sup' hne g) 0} :=
      measureReal_mono fun g (hg : u < Finset.univ.sup' hne g) ↦
        (le_of_lt hg).trans (le_max_left _ _)
    nlinarith
  have hdecomp :
      (fun g : Fin k' → ℝ ↦ Finset.univ.sup' hne g) =
        fun g ↦ max (Finset.univ.sup' hne g) 0 - max (-Finset.univ.sup' hne g) 0 := by
    ext g
    rcases le_total 0 (Finset.univ.sup' hne g) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [hdecomp, integral_sub (f := fun g ↦ max (Finset.univ.sup' hne g) 0)
    (g := fun g ↦ max (-Finset.univ.sup' hne g) 0)
    hmax_pos_int (hsup_int.neg.sup (integrable_const 0))]
  linarith [integral_neg_part_sup'_le_one hne]

private lemma small_k_sup'_pos {k' : ℕ} (hk' : 2 ≤ k')
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) :
    (ProbabilityTheory.gaussianQ 1 * ProbabilityTheory.gaussianQ 0) / 2 ≤
      ∫ g, Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') := by
  let i₀ : Fin k' := ⟨0, by omega⟩
  let i₁ : Fin k' := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h0_int := integrable_eval_stdGaussianVec k' i₀
  have h1_int := integrable_eval_stdGaussianVec k' i₁
  have habs_int : Integrable (fun g : Fin k' → ℝ ↦ |g i₀ - g i₁|) (stdGaussianPiMeasure k') :=
    (h0_int.sub h1_int).norm
  have hle_sup :
      ∫ g, max (g i₀) (g i₁) ∂(stdGaussianPiMeasure k') ≤
        ∫ g, Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') :=
    integral_mono (h0_int.sup h1_int) (integrable_sup'_stdGaussianVec hne) fun g ↦
      max_le (Finset.le_sup' g (Finset.mem_univ i₀)) (Finset.le_sup' g (Finset.mem_univ i₁))
  have hmax_eq :
      (fun g : Fin k' → ℝ ↦ max (g i₀) (g i₁)) =
        fun g ↦ ((g i₀ + g i₁) + |g i₀ - g i₁|) / 2 := by
    ext g
    rcases le_total (g i₀) (g i₁) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hmax_val :
      ∫ g, max (g i₀) (g i₁) ∂(stdGaussianPiMeasure k') =
        (∫ g, |g i₀ - g i₁| ∂(stdGaussianPiMeasure k')) / 2 := by
    have h01_int : Integrable (fun g : Fin k' → ℝ ↦ g i₀ + g i₁) (stdGaussianPiMeasure k') :=
      h0_int.add h1_int
    have h01_val : ∫ g : Fin k' → ℝ, g i₀ + g i₁ ∂(stdGaussianPiMeasure k') = 0 := by
      rw [integral_add h0_int h1_int, integral_eval_stdGaussianVec, integral_eval_stdGaussianVec,
        add_zero]
    rw [hmax_eq, integral_div, integral_add h01_int habs_int, h01_val, zero_add]
  let E : Set (Fin k' → ℝ) := (fun g ↦ g i₀) ⁻¹' Set.Ioi 1 ∩ (fun g ↦ g i₁) ⁻¹' Set.Iio 0
  have hind : ProbabilityTheory.IndepFun (fun g : Fin k' → ℝ ↦ g i₀)
      (fun g : Fin k' → ℝ ↦ g i₁) (stdGaussianPiMeasure k') :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1)
      fun _ ↦ aemeasurable_id).indepFun hi_ne
  have hE_meas :
      (stdGaussianPiMeasure k').real E =
        ProbabilityTheory.gaussianQ 1 * ProbabilityTheory.gaussianQ 0 := by
    have h1 := congrArg ENNReal.toReal
      ((ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
        (Set.Ioi 1) (Set.Iio 0) measurableSet_Ioi measurableSet_Iio)
    simp only [Measure.real, ENNReal.toReal_mul] at h1 ⊢
    rw [← Measure.map_apply (measurable_pi_apply i₀) measurableSet_Ioi,
      ← Measure.map_apply (measurable_pi_apply i₁) measurableSet_Iio] at h1
    change ((stdGaussianPiMeasure k') E).toReal =
      ((stdGaussianPiMeasure k').map (Function.eval i₀)).real (Set.Ioi 1) *
        ((stdGaussianPiMeasure k').map (Function.eval i₁)).real (Set.Iio 0) at h1
    rw [map_eval_stdGaussianVec, map_eval_stdGaussianVec] at h1
    have hIio : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio 0) =
        ProbabilityTheory.gaussianQ 0 := by
      have hmap_neg := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at hmap_neg
      have h2 : ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x)).real (Set.Ioi 0) =
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio 0) := by
        simp only [Measure.real]
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 2; ext x; simp
      rw [hmap_neg] at h2
      rw [ProbabilityTheory.gaussianQ_eq_measureReal_Ioi, h2]
    rw [h1, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi, hIio]
  have hmarkov : (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | 1 ≤ |g i₀ - g i₁|} ≤
      ∫ g : Fin k' → ℝ, |g i₀ - g i₁| ∂(stdGaussianPiMeasure k') := by
    simpa only [one_mul] using mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun g : Fin k' → ℝ ↦ abs_nonneg (g i₀ - g i₁)) habs_int 1
  have hE_le : (stdGaussianPiMeasure k').real E ≤
      (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | 1 ≤ |g i₀ - g i₁|} := by
    refine measureReal_mono fun g hg ↦ ?_
    have hg0 : (1 : ℝ) < g i₀ := hg.1
    have hg1 : g i₁ < 0 := hg.2
    change 1 ≤ |g i₀ - g i₁|
    rw [abs_of_pos (by linarith)]
    linarith
  have hhalf_le : (ProbabilityTheory.gaussianQ 1 * ProbabilityTheory.gaussianQ 0) / 2 ≤
      ∫ g, max (g i₀) (g i₁) ∂(stdGaussianPiMeasure k') := by
    rw [hmax_val]
    have h1 : ProbabilityTheory.gaussianQ 1 * ProbabilityTheory.gaussianQ 0 ≤
        ∫ g : Fin k' → ℝ, |g i₀ - g i₁| ∂(stdGaussianPiMeasure k') := by
      rw [← hE_meas]
      exact hE_le.trans hmarkov
    exact div_le_div_of_nonneg_right h1 two_pos.le
  exact hhalf_le.trans hle_sup

/-- There exists an absolute constant $c > 0$ such that for every $k' \ge 2$, the expected
maximum of $k'$ i.i.d. $\mathcal{N}(0, 1)$ random variables is at least $c \sqrt{\log k'}$. -/
theorem exists_const_le_integral_sup_stdGaussianVec :
    ∃ c : ℝ, 0 < c ∧ ∀ (k' : ℕ), 2 ≤ k' →
      ∀ (hne : (Finset.univ : Finset (Fin k')).Nonempty),
        c * Real.sqrt (Real.log k') ≤
          ∫ g, Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') := by
  let c₀ : ℝ := (ProbabilityTheory.gaussianQ 1 * ProbabilityTheory.gaussianQ 0) / 2
  have hc₀_pos : 0 < c₀ :=
    div_pos (mul_pos (ProbabilityTheory.gaussianQ_pos 1) (ProbabilityTheory.gaussianQ_pos 0))
      two_pos
  have hden_pos : 0 < Real.sqrt (Real.log (810000 : ℕ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨min (1 / 6) (c₀ / Real.sqrt (Real.log (810000 : ℕ))),
    lt_min (by norm_num) (div_pos hc₀_pos hden_pos), ?_⟩
  intro k' hk' hne
  by_cases hbig : 810000 ≤ k'
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (large_k_sup'_bound hbig hne)
  · have hlog_le : Real.log k' ≤ Real.log (810000 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k' ≤ 810000))
    have hle1 : min (1 / 6) (c₀ / Real.sqrt (Real.log (810000 : ℕ))) * Real.sqrt (Real.log k') ≤
        (c₀ / Real.sqrt (Real.log (810000 : ℕ))) * Real.sqrt (Real.log k') :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
    have hle2 : (c₀ / Real.sqrt (Real.log (810000 : ℕ))) * Real.sqrt (Real.log k') ≤ c₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) hc₀_pos.le
    exact (hle1.trans hle2).trans (small_k_sup'_pos hk' hne)

private lemma map_sum_stdGaussianVec (k' : ℕ) (u : Fin k' → ℝ) :
    (stdGaussianPiMeasure k').map (fun g : Fin k' → ℝ ↦ ∑ i₁ : Fin k', g i₁ * u i₁) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (∑ i₁ : Fin k', u i₁ ^ 2)) := by
  have hind : ProbabilityTheory.iIndepFun
      (fun (i₁ : Fin k') (g : Fin k' → ℝ) ↦ g i₁ * u i₁) (stdGaussianPiMeasure k') :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1)
      fun _ ↦ aemeasurable_id).comp (fun i₁ x ↦ x * u i₁)
      fun i₁ ↦ measurable_id.mul_const (u i₁)
  let termVar : Fin k' → ℝ≥0 := fun i₁ ↦ Real.toNNReal (u i₁ ^ 2)
  have hlaw_term : ∀ i₁ : Fin k',
      ProbabilityTheory.HasLaw (fun g : Fin k' → ℝ ↦ g i₁ * u i₁)
        (ProbabilityTheory.gaussianReal 0 (termVar i₁))
        (stdGaussianPiMeasure k') := by
    intro i₁
    refine ⟨Measurable.aemeasurable
      ((measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁).mul_const (u i₁)), ?_⟩
    have hcomp :
        ((fun g : Fin k' → ℝ ↦ g i₁ * u i₁) : (Fin k' → ℝ) → ℝ) =
          (fun x : ℝ ↦ x * u i₁) ∘ Function.eval i₁ := rfl
    have hmul_meas : Measurable (fun x : ℝ ↦ x * u i₁) := measurable_id.mul_const (u i₁)
    rw [hcomp, ← Measure.map_map hmul_meas (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁),
      map_eval_stdGaussianVec]
    change Measure.map (fun x : ℝ ↦ x * u i₁) (ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 (termVar i₁)
    rw [ProbabilityTheory.gaussianReal_map_mul_const, mul_comm, zero_mul]
    congr 1
    exact NNReal.eq (by simp [termVar, Real.coe_toNNReal _ (sq_nonneg _)])
  have hsum : ∀ s : Finset (Fin k'),
      (stdGaussianPiMeasure k').map (fun g : Fin k' → ℝ ↦ ∑ i₁ ∈ s, g i₁ * u i₁) =
        ProbabilityTheory.gaussianReal 0 (∑ i₁ ∈ s, termVar i₁) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
      exact (ProbabilityTheory.gaussianReal_zero_var 0).symm
    | @insert a s ha ih =>
      have h1 :
          (fun g : Fin k' → ℝ ↦ ∑ i₁ ∈ insert a s, g i₁ * u i₁) =
            (fun g ↦ g a * u a) + (fun g ↦ ∑ i₁ ∈ s, g i₁ * u i₁) := by
        ext g; simp [Finset.sum_insert ha]
      have hind_pair : ProbabilityTheory.IndepFun
          (fun g : Fin k' → ℝ ↦ g a * u a)
          (fun g : Fin k' → ℝ ↦ ∑ i₁ ∈ s, g i₁ * u i₁) (stdGaussianPiMeasure k') := by
        have h2 := (hind.indepFun_finsetSum_of_notMem
          (fun i₁ ↦ (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁).mul_const (u i₁)) ha).symm
        convert h2 using 1
        ext g
        simp
      have hlaw_s : ProbabilityTheory.HasLaw
          (fun g : Fin k' → ℝ ↦ ∑ i₁ ∈ s, g i₁ * u i₁)
          (ProbabilityTheory.gaussianReal 0 (∑ i₁ ∈ s, termVar i₁))
          (stdGaussianPiMeasure k') :=
        ⟨Measurable.aemeasurable (Finset.measurable_sum s fun i₁ _ ↦
          (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁).mul_const (u i₁)), ih⟩
      rw [h1, ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
        hind_pair (hlaw_term a) hlaw_s, zero_add, Finset.sum_insert ha]
  have hvar_sum : Real.toNNReal (∑ i₁ : Fin k', u i₁ ^ 2) = ∑ i₁ : Fin k', termVar i₁ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i₁ _ ↦ sq_nonneg (u i₁)), NNReal.coe_sum]
    simp [termVar, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hvar_sum]
  exact hsum Finset.univ

/-- Lower bound on the expected $\ell^\infty$ norm of a one-sided Gaussian sketch
$\mathbf{G}^{\top}\mathbf{u}$: there exists $c > 0$ such that for all $k' \ge 2$ and
$\mathbf{u} \in \mathbb{R}^{k'}$,
$\mathbb{E}[\max_{t} \sum_{i_1} G_{i_1 t} u_{i_1}] \ge c \|\mathbf{u}\|_2 \sqrt{\log k'}$. -/
theorem exists_const_le_integral_sketched_linfty :
    ∃ c : ℝ, 0 < c ∧ ∀ (k' : ℕ), 2 ≤ k' →
      ∀ (hne : (Finset.univ : Finset (Fin k')).Nonempty) (u : Fin k' → ℝ),
        c * Real.sqrt (∑ i₁ : Fin k', u i₁ ^ 2) * Real.sqrt (Real.log k') ≤
          ∫ G : Matrix (Fin k') (Fin k') ℝ,
            Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * u i₁)
            ∂(stdGaussianMatrix k' k') := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_const_le_integral_sup_stdGaussianVec
  refine ⟨c, hc_pos, ?_⟩
  intro k' hk' hne u
  let ν : Measure (Fin k' → (Fin k' → ℝ)) :=
    Measure.pi fun _ : Fin k' ↦ stdGaussianPiMeasure k'
  let pack : (Fin k' → (Fin k' → ℝ)) → Matrix (Fin k') (Fin k') ℝ :=
    fun h ↦ Matrix.of fun a b ↦ h b a
  let unpack : (Fin k' → (Fin k' → ℝ)) → (Fin k' × Fin k' → ℝ) :=
    fun h p ↦ h p.2 p.1
  let toMat : (Fin k' × Fin k' → ℝ) → Matrix (Fin k') (Fin k') ℝ :=
    fun f ↦ Matrix.of fun a b ↦ f (a, b)
  have htoMat_mp := measurePreserving_of_pi_stdGaussianMatrix k' k'
  have htoMat_meas : Measurable toMat := htoMat_mp.measurable
  have hunpack_meas : Measurable unpack :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  have hpack_meas : Measurable pack :=
    (Matrix.ofMeasurableEquiv (Fin k') (Fin k') ℝ).measurable.comp
      (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        (measurable_pi_apply a).comp (measurable_pi_apply b))
  have hpack_eq : pack = toMat ∘ unpack := by
    ext h a b
    rfl
  have hunpack_law : ν.map unpack =
      Measure.pi fun _ : Fin k' × Fin k' ↦ ProbabilityTheory.gaussianReal 0 1 := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hunpack_meas (MeasurableSet.univ_pi hs)]
    have hpre : unpack ⁻¹' Set.univ.pi s =
        Set.univ.pi fun t : Fin k' ↦ Set.univ.pi fun i₁ : Fin k' ↦ s (i₁, t) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, unpack,
        Prod.forall]
      exact ⟨fun h1 t i₁ ↦ h1 i₁ t, fun h1 i₁ t ↦ h1 t i₁⟩
    rw [hpre]
    dsimp only [ν]
    rw [Measure.pi_pi]
    simp_rw [stdGaussianPiMeasure_def, Measure.pi_pi]
    rw [Fintype.prod_prod_type_right]
  have hmat_eq : stdGaussianMatrix k' k' = ν.map pack := by
    rw [← htoMat_mp.map_eq, ← hunpack_law, Measure.map_map htoMat_meas hunpack_meas, ← hpack_eq]
  let σ : ℝ := Real.sqrt (∑ i₁ : Fin k', u i₁ ^ 2)
  have hmeas1 : Measurable
      (fun (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) :=
    Measurable.of_eval (X := fun _ : Fin k' ↦ ℝ) fun t ↦
      Finset.measurable_sum Finset.univ fun i₁ _ ↦
        (Matrix.measurable_apply (i := i₁) (j := t)).mul_const (u i₁)
  have hmeas2 : Measurable (fun (g : Fin k' → ℝ) (t : Fin k') ↦ σ * g t) :=
    Measurable.of_eval (X := fun _ : Fin k' ↦ ℝ) fun t ↦
      measurable_const.mul (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) t)
  have hmap_law :
      (stdGaussianMatrix k' k').map
        (fun (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) =
      (stdGaussianPiMeasure k').map (fun (g : Fin k' → ℝ) (t : Fin k') ↦ σ * g t) := by
    rw [hmat_eq, Measure.map_map hmeas1 hpack_meas]
    have hcomp :
        ((fun (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) ∘
          pack) =
        fun (h : Fin k' → (Fin k' → ℝ)) (t : Fin k') ↦ ∑ i₁ : Fin k', h t i₁ * u i₁ := by
      ext h t; rfl
    rw [hcomp]
    dsimp only [ν]
    simp_rw [stdGaussianPiMeasure_def]
    have hpi1 := Measure.pi_map_pi
      (μ := fun _ : Fin k' ↦ Measure.pi fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1)
      (f := fun (_ : Fin k') (g : Fin k' → ℝ) ↦ ∑ i₁ : Fin k', g i₁ * u i₁)
      fun _ ↦ (Finset.measurable_sum Finset.univ fun i₁ _ ↦
        (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁).mul_const (u i₁)).aemeasurable
    have hpi2 := Measure.pi_map_pi
      (μ := fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1)
      (f := fun (_ : Fin k') (x : ℝ) ↦ σ * x)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
    change Measure.map (fun (h : Fin k' → (Fin k' → ℝ)) (t : Fin k') ↦ ∑ i₁ : Fin k', h t i₁ * u i₁)
        (Measure.pi fun _ : Fin k' ↦
          Measure.pi fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1) =
      Measure.map (fun (g : Fin k' → ℝ) (t : Fin k') ↦ σ * g t)
        (Measure.pi fun _ : Fin k' ↦ ProbabilityTheory.gaussianReal 0 1)
    rw [hpi1, hpi2]
    congr 1
    funext t
    rw [← stdGaussianPiMeasure_def, map_sum_stdGaussianVec,
      ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact NNReal.eq (by
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i₁ _ ↦ sq_nonneg (u i₁)),
        NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one,
        Real.sq_sqrt (Finset.sum_nonneg fun i₁ _ ↦ sq_nonneg (u i₁))])
  have hsup_cont := (continuous_finset_sup' Finset.univ hne).stronglyMeasurable
  have hint1 :
      ∫ w, Finset.univ.sup' hne w ∂((stdGaussianMatrix k' k').map
        (fun (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') ↦ ∑ i₁ : Fin k', G i₁ t * u i₁)) =
      ∫ G : Matrix (Fin k') (Fin k') ℝ,
        Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * u i₁)
        ∂(stdGaussianMatrix k' k') :=
    integral_map hmeas1.aemeasurable hsup_cont.aestronglyMeasurable
  have hint2 :
      ∫ w, Finset.univ.sup' hne w ∂((stdGaussianPiMeasure k').map
        (fun (g : Fin k' → ℝ) (t : Fin k') ↦ σ * g t)) =
      ∫ g, Finset.univ.sup' hne (fun t : Fin k' ↦ σ * g t) ∂(stdGaussianPiMeasure k') :=
    integral_map hmeas2.aemeasurable hsup_cont.aestronglyMeasurable
  have hsup_mul : ∀ g : Fin k' → ℝ,
      Finset.univ.sup' hne (fun t : Fin k' ↦ σ * g t) = σ * Finset.univ.sup' hne g := by
    intro g
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hne _ fun t _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ t)) (Real.sqrt_nonneg _)
    · obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' hne g
      rw [ht₀]
      exact Finset.le_sup' (fun t : Fin k' ↦ σ * g t) (Finset.mem_univ t₀)
  calc
    c * Real.sqrt (∑ i₁ : Fin k', u i₁ ^ 2) * Real.sqrt (Real.log k') =
        σ * (c * Real.sqrt (Real.log k')) := by dsimp only [σ]; ring
    _ ≤ σ * ∫ g, Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') :=
      mul_le_mul_of_nonneg_left (hc_bound k' hk' hne) (Real.sqrt_nonneg _)
    _ = ∫ g, σ * Finset.univ.sup' hne g ∂(stdGaussianPiMeasure k') :=
      (integral_const_mul σ _).symm
    _ = ∫ g, Finset.univ.sup' hne (fun t : Fin k' ↦ σ * g t) ∂(stdGaussianPiMeasure k') := by
      simp_rw [hsup_mul]
    _ = ∫ G : Matrix (Fin k') (Fin k') ℝ,
          Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * u i₁)
          ∂(stdGaussianMatrix k' k') := by
      rw [← hint2, ← hmap_law, hint1]

private lemma map_row_stdGaussianMatrix (k' : ℕ) (i : Fin k') :
    (stdGaussianMatrix k' k').map (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun t ↦ G i t) =
      stdGaussianPiMeasure k' := by
  rw [stdGaussianPiMeasure_def]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hrow_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun t ↦ G i t) :=
    Measurable.of_eval fun t ↦ Matrix.measurable_apply (i := i) (j := t)
  have htoMat_mp := measurePreserving_of_pi_stdGaussianMatrix k' k'
  rw [Measure.map_apply hrow_meas (MeasurableSet.univ_pi hs), ← htoMat_mp.map_eq,
    Measure.map_apply htoMat_mp.measurable (hrow_meas (MeasurableSet.univ_pi hs))]
  have hpre :
      (fun f : Fin k' × Fin k' → ℝ ↦ Matrix.of fun a b ↦ f (a, b)) ⁻¹'
          ((fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun t ↦ G i t) ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun p : Fin k' × Fin k' ↦ if p.1 = i then s p.2 else Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Matrix.of_apply,
      Prod.forall]
    constructor
    · intro h a b
      by_cases ha : a = i
      · subst ha; simpa using h b
      · simp [ha]
    · intro h t
      simpa using h i t
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  rw [Finset.prod_eq_single i]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_; simp
  · intro a _ ha
    refine Finset.prod_eq_one fun b _ ↦ ?_
    simp [ha]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma map_col_stdGaussianMatrix (k' : ℕ) (t : Fin k') :
    (stdGaussianMatrix k' k').map (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun i₁ ↦ G i₁ t) =
      stdGaussianPiMeasure k' := by
  rw [stdGaussianPiMeasure_def]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hcol_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun i₁ ↦ G i₁ t) :=
    Measurable.of_eval fun i₁ ↦ Matrix.measurable_apply (i := i₁) (j := t)
  have htoMat_mp := measurePreserving_of_pi_stdGaussianMatrix k' k'
  rw [Measure.map_apply hcol_meas (MeasurableSet.univ_pi hs), ← htoMat_mp.map_eq,
    Measure.map_apply htoMat_mp.measurable (hcol_meas (MeasurableSet.univ_pi hs))]
  have hpre :
      (fun f : Fin k' × Fin k' → ℝ ↦ Matrix.of fun a b ↦ f (a, b)) ⁻¹'
          ((fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun i₁ ↦ G i₁ t) ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun p : Fin k' × Fin k' ↦ if p.2 = t then s p.1 else Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Matrix.of_apply,
      Prod.forall]
    constructor
    · intro h a b
      by_cases hb : b = t
      · subst hb; simpa using h a
      · simp [hb]
    · intro h i₁
      simpa using h i₁ t
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type_right]
  rw [Finset.prod_eq_single t]
  · refine Finset.prod_congr rfl fun i₁ _ ↦ ?_; simp
  · intro b _ hb
    refine Finset.prod_eq_one fun i₁ _ ↦ ?_
    simp [hb]
  · intro ht
    exact (ht (Finset.mem_univ t)).elim

/-- Any column dot product `∑ i₁, G i₁ t * u i₁` with `u ≠ 0` vanishes with probability `0` under
`stdGaussianMatrix k' k'`. -/
theorem measure_sketched_col_dot_eq_zero {k' : ℕ} (t : Fin k') {u : Fin k' → ℝ} (hu : u ≠ 0) :
    stdGaussianMatrix k' k'
      {G : Matrix (Fin k') (Fin k') ℝ | ∑ i₁ : Fin k', G i₁ t * u i₁ = 0} = 0 := by
  have hcol_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun i₁ ↦ G i₁ t) :=
    Measurable.of_eval fun i₁ ↦ Matrix.measurable_apply (i := i₁) (j := t)
  have hsum_meas : Measurable (fun g : Fin k' → ℝ ↦ ∑ i₁ : Fin k', g i₁ * u i₁) :=
    Finset.measurable_sum Finset.univ fun i₁ _ ↦
      (measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) i₁).mul_const (u i₁)
  have hlaw :
      (stdGaussianMatrix k' k').map (fun G : Matrix (Fin k') (Fin k') ℝ ↦
        ∑ i₁ : Fin k', G i₁ t * u i₁) =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (∑ i₁ : Fin k', u i₁ ^ 2)) := by
    have hcomp :
        (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) =
          (fun g : Fin k' → ℝ ↦ ∑ i₁ : Fin k', g i₁ * u i₁) ∘ (fun G i₁ ↦ G i₁ t) := rfl
    rw [hcomp, ← Measure.map_map hsum_meas hcol_meas, map_col_stdGaussianMatrix,
      map_sum_stdGaussianVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hsum_pos : 0 < ∑ i₁ : Fin k', u i₁ ^ 2 :=
    Finset.sum_pos' (fun i₁ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hv_ne : Real.toNNReal (∑ i₁ : Fin k', u i₁ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt hsum_pos
  have : NullSingletonClass
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (∑ i₁ : Fin k', u i₁ ^ 2))) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  have htot_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) :=
    hsum_meas.comp hcol_meas
  change stdGaussianMatrix k' k'
      ((fun G : Matrix (Fin k') (Fin k') ℝ ↦ ∑ i₁ : Fin k', G i₁ t * u i₁) ⁻¹' {0}) = 0
  rw [← Measure.map_apply htot_meas (measurableSet_singleton 0), hlaw, measure_singleton]

/-- Tail lower bound for the maximum entry of row `i` of a standard Gaussian matrix:
`1 - exp (-k' * gaussianQ u) ≤ P(u < max_t G i t)`. -/
theorem tail_sup'_stdGaussianMatrix_row {k' : ℕ} (i : Fin k')
    (hne : (Finset.univ : Finset (Fin k')).Nonempty) (u : ℝ) :
    1 - Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ u) ≤
      (stdGaussianMatrix k' k').real
        {G : Matrix (Fin k') (Fin k') ℝ | u < Finset.univ.sup' hne (fun t : Fin k' ↦ G i t)} := by
  have hrow_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ fun t ↦ G i t) :=
    Measurable.of_eval fun t ↦ Matrix.measurable_apply (i := i) (j := t)
  have hopen : IsOpen {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} :=
    isOpen_lt continuous_const (continuous_finset_sup' Finset.univ hne)
  have hmeas_eq :
      (stdGaussianMatrix k' k').real
          {G : Matrix (Fin k') (Fin k') ℝ | u < Finset.univ.sup' hne (fun t : Fin k' ↦ G i t)} =
        (stdGaussianPiMeasure k').real {g : Fin k' → ℝ | u < Finset.univ.sup' hne g} := by
    rw [← map_row_stdGaussianMatrix k' i]
    simp only [Measure.real]
    rw [Measure.map_apply hrow_meas hopen.measurableSet]
    rfl
  rw [hmeas_eq]
  exact tail_sup'_stdGaussianVec hne u

/-- Lower bound from `exists_const_le_integral_sketched_linfty` directly to `‖Gᵀ *ᵥ (B_hat *ᵥ u)‖_∞`
(`\eqref{St_14}` with absolute values): there exists `c > 0` such that for all `k' ≥ 2`,
`c * ‖B_hat *ᵥ u‖₂ * √(log k') ≤ ∫ G, ‖(Gᵀ * B_hat) *ᵥ u‖_∞`. -/
theorem exists_const_le_integral_sketched_abs_linfty :
    ∃ c : ℝ, 0 < c ∧ ∀ (k' n : ℕ), 2 ≤ k' →
      ∀ (hne : (Finset.univ : Finset (Fin k')).Nonempty)
        (Bhat : Matrix (Fin k') (Fin n) ℝ) (u : Fin n → ℝ),
        c * Real.sqrt (∑ i₁ : Fin k', (Bhat *ᵥ u) i₁ ^ 2) * Real.sqrt (Real.log k') ≤
          ∫ G : Matrix (Fin k') (Fin k') ℝ,
            Finset.univ.sup' hne (fun t : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t|)
            ∂(stdGaussianMatrix k' k') := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_const_le_integral_sketched_linfty
  refine ⟨c, hc_pos, fun k' n hk' hne Bhat u ↦ ?_⟩
  have h1 := hc_bound k' hk' hne (Bhat *ᵥ u)
  have hrow : ∀ (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k'),
      ((Gᵀ * Bhat) *ᵥ u) t = ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁ := by
    intro G t
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have hint_abs_sum : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      ∑ t : Fin k', |∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁|) (stdGaussianMatrix k' k') :=
    integrable_finsetSum _ fun t _ ↦
      (integrable_finsetSum _ fun i₁ _ ↦
        (integrable_entry_stdGaussianMatrix k' i₁ t).mul_const _).norm
  have hmeas_vec : Measurable
      (fun (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') ↦
        ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁) :=
    Measurable.of_eval (X := fun _ : Fin k' ↦ ℝ) fun t ↦
      Finset.measurable_sum Finset.univ fun i₁ _ ↦
        (Matrix.measurable_apply (i := i₁) (j := t)).mul_const _
  have ⟨t₀, _⟩ := hne
  have hint_sup : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁))
      (stdGaussianMatrix k' k') := by
    refine hint_abs_sum.mono'
      ((continuous_finset_sup' Finset.univ hne).measurable.comp hmeas_vec).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hle1 : -(∑ i₁ : Fin k', G i₁ t₀ * (Bhat *ᵥ u) i₁) ≤
          |∑ i₁ : Fin k', G i₁ t₀ * (Bhat *ᵥ u) i₁| := neg_le_abs _
      have hle2 : |∑ i₁ : Fin k', G i₁ t₀ * (Bhat *ᵥ u) i₁| ≤
          ∑ t : Fin k', |∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁| :=
        Finset.single_le_sum
          (fun t _ ↦ abs_nonneg (∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁)) (Finset.mem_univ t₀)
      have hle3 : ∑ i₁ : Fin k', G i₁ t₀ * (Bhat *ᵥ u) i₁ ≤
          Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁) :=
        Finset.le_sup' (fun t ↦ ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁) (Finset.mem_univ t₀)
      linarith
    · refine Finset.sup'_le hne _ fun t _ ↦
        (le_abs_self _).trans (Finset.single_le_sum
          (fun t' _ ↦ abs_nonneg (∑ i₁ : Fin k', G i₁ t' * (Bhat *ᵥ u) i₁)) (Finset.mem_univ t))
  have hint_abs_sup : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      Finset.univ.sup' hne (fun t : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t|))
      (stdGaussianMatrix k' k') := by
    have hrew : (fun G : Matrix (Fin k') (Fin k') ℝ ↦
          Finset.univ.sup' hne (fun t : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t|)) =
        fun G ↦ Finset.univ.sup' hne
          (fun t : Fin k' ↦ |∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁|) := by
      ext G; simp_rw [hrow]
    have hmeas_abs : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
        Finset.univ.sup' hne (fun t : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t|)) := by
      rw [hrew]
      exact (continuous_finset_sup' Finset.univ hne).measurable.comp
        (Measurable.of_eval (X := fun _ : Fin k' ↦ ℝ) fun t ↦
          continuous_abs.measurable.comp
            ((measurable_pi_apply (X := fun _ : Fin k' ↦ ℝ) t).comp hmeas_vec))
    refine hint_abs_sum.mono' hmeas_abs.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun t : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t|) (Finset.mem_univ t₀)))]
    refine Finset.sup'_le hne _ fun t _ ↦ ?_
    rw [hrow]
    exact Finset.single_le_sum
      (fun t' _ ↦ abs_nonneg (∑ i₁ : Fin k', G i₁ t' * (Bhat *ᵥ u) i₁)) (Finset.mem_univ t)
  refine h1.trans (integral_mono hint_sup hint_abs_sup fun G ↦ ?_)
  refine Finset.sup'_le hne _ fun t _ ↦ ?_
  rw [← hrow]
  exact (le_abs_self _).trans
    (Finset.le_sup' (fun t' : Fin k' ↦ |((Gᵀ * Bhat) *ᵥ u) t'|) (Finset.mem_univ t))

end Papers.arxiv_2303_09594
