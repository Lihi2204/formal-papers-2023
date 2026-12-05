module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MultivariateSalicru
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.VarianceIdentities

/-!
# Null Plug-In Variance Formulas and Reduced Multinomial Simplex Geometry

This module defines the Section 2 plug-in variance expressions (`plugInPaperV1`, `plugInPaperV2`,
`\hat{\Sigma}_{n,m}`), establishes their exact agreement with `paperV1`, `paperV2`, and `trueV1`
from `Papers.arxiv_2309_13183.VarianceIdentities`, derives their algebraic
variance-plus-chi-squared representation and exact vanishing along the null diagonal `p = q`, and
sets up the `(r - 1)`-dimensional Euclidean simplex parametrization and Mahalanobis quadratic form
needed for the two-sample $\chi^2_{r-1}$ J-divergence test (`arXiv:2309.13183`).

## Main declarations

* `Papers.arxiv_2309_13183.plugInPaperV1`, `plugInPaperV2`, `plugInPaperSigmaHat`,
  `streamPlugInSigmaHat`, `paperRCThreshold`, `paperStudentizedStat`, `trueGradV1`:
  paper plug-in variance expressions, normal-approximation critical threshold, studentized ratio,
  and exact multinomial gradient variance.
* `Papers.arxiv_2309_13183.plugInPaperV1_eq_paperV1`,
  `Papers.arxiv_2309_13183.plugInPaperV2_eq_paperV2`,
  `Papers.arxiv_2309_13183.plugInPaperSigmaHat_eq_paperV`,
  `Papers.arxiv_2309_13183.streamPlugInSigmaHat_eq_paperV`,
  `Papers.arxiv_2309_13183.trueGradV1_eq_trueV1`,
  `Papers.arxiv_2309_13183.stdSimplex_two_le_of_ne`: exact identifications with
  `VarianceIdentities` declarations and minimal dimension bound for distinct simplices.
* `Papers.arxiv_2309_13183.plugInPaperV1_eq_var_add_chi2`, `plugInPaperV1_nonneg`,
  `plugInPaperV1_self`, `plugInPaperV2_self`, `plugInPaperSigmaHat_self`, `trueGradV1_self`:
  exact quadratic representation and null-diagonal vanishing identities.
* `Papers.arxiv_2309_13183.dropLastVec`, `dropLastSimplex`, `embedSimplexVec`,
  `multinomialTruncCov`, `jeffreysSimplexContrast`, `posDef_multinomialTruncCov`,
  `inv_multinomialTruncCov`, `mahalanobisForm_multinomialTruncCov`: canonical `(r - 1)`-dimensional
  simplex coordinates, truncated multinomial covariance, Sherman–Morrison inverse, and Pearson
  $\chi^2$ Mahalanobis equivalence.

## Source correspondence

* `sample.tex` lines 189–197 (`\mathrm{V}_1`, `\mathrm{V}_2`) and
  lines 202–217 (Corollary 1 and `\eqref{RC}`).

## Formalization Notes

* Under $H_0 : \mathbf{p} = \mathbf{q}$, `plugInPaperV1`, `plugInPaperV2`, `plugInPaperSigmaHat`,
  and `trueGradV1` vanish identically (`plugInPaperV1_self`, `plugInPaperV2_self`,
  `plugInPaperSigmaHat_self`, `trueGradV1_self`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_13183

/-! ### 1. Plug-in variance formulas, self-vanishing, and quadratic representation -/

section PlugInVariance

/-- First plug-in variance term `V₁(p, q)` as stated in the source paper. -/
noncomputable def plugInPaperV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  (∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
    ((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 +
      ((q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2)) -
  2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
    ((p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) *
      (1 + Real.log ((p.weights ij.1 : ℝ) / (q.weights ij.1 : ℝ))) *
      (1 + Real.log ((p.weights ij.2 : ℝ) / (q.weights ij.2 : ℝ))) +
      (q.weights ij.1 : ℝ) * (q.weights ij.2 : ℝ))

/-- Second plug-in variance term `V₂(p, q)` as stated in the source paper. -/
noncomputable def plugInPaperV2 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  plugInPaperV1 q p

/-- Combined plug-in variance `\hat{\Sigma}_{n,m} = (m V₁ + n V₂) / (n + m)`. -/
noncomputable def plugInPaperSigmaHat {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r))
    (n m : ℕ) : ℝ :=
  ((m : ℝ) * plugInPaperV1 p q + (n : ℝ) * plugInPaperV2 p q) / ((n : ℝ) + (m : ℝ))

/-- Empirical plug-in variance computed from two coordinate streams of sizes `n` and `m`. -/
noncomputable def streamPlugInSigmaHat {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) : ℝ :=
  if hn : 0 < n then
    if hm : 0 < m then
      plugInPaperSigmaHat (streamSimplex n hn x) (streamSimplex m hm y) n m
    else 0
  else 0

/-- Normal-approximation critical threshold `Q(1 - α)` for `N(0, ((n + m) / (n m)) \hat{\Sigma})`.
-/
noncomputable def paperRCThreshold {r : ℕ} (n m : ℕ) (α : ℝ) (x y : ℕ → Fin r) : ℝ :=
  (gaussianReal 0 (Real.toNNReal (((n : ℝ) + (m : ℝ)) / ((n : ℝ) * (m : ℝ)) *
    streamPlugInSigmaHat n m x y))).quantile (1 - α)

/-- Studentized J-divergence statistic `√(nm / (n + m)) J / √\hat{\Sigma}` (totalized to `0` when
`\hat{\Sigma} ≤ 0`). -/
noncomputable def paperStudentizedStat {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) : ℝ :=
  if 0 < streamPlugInSigmaHat n m x y then
    √(((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))) * streamJeffreysDiv n m x y /
      √(streamPlugInSigmaHat n m x y)
  else 0

/-- Exact multinomial variance of the linear delta-method term `\sum_j \Delta_{p,j} ∂_x \phi(p_j,
q_j)`. -/
noncomputable def trueGradV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  ∑ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
    (q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2 -
  (∑ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
    (q.weights j : ℝ) / (p.weights j : ℝ))) ^ 2

/-- Definitional unfolding of `plugInPaperV1`. -/
theorem plugInPaperV1_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV1 p q =
      (∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
        ((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 +
          ((q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2)) -
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        ((p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) *
          (1 + Real.log ((p.weights ij.1 : ℝ) / (q.weights ij.1 : ℝ))) *
          (1 + Real.log ((p.weights ij.2 : ℝ) / (q.weights ij.2 : ℝ))) +
          (q.weights ij.1 : ℝ) * (q.weights ij.2 : ℝ)) := rfl

/-- Definitional unfolding of `plugInPaperV2`. -/
theorem plugInPaperV2_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV2 p q = plugInPaperV1 q p := rfl

/-- Definitional unfolding of `plugInPaperSigmaHat`. -/
theorem plugInPaperSigmaHat_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (n m : ℕ) :
    plugInPaperSigmaHat p q n m =
      ((m : ℝ) * plugInPaperV1 p q + (n : ℝ) * plugInPaperV2 p q) / ((n : ℝ) + (m : ℝ)) := rfl

/-- Definitional unfolding of `streamPlugInSigmaHat`. -/
theorem streamPlugInSigmaHat_def {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) :
    streamPlugInSigmaHat n m x y =
      if hn : 0 < n then
        if hm : 0 < m then
          plugInPaperSigmaHat (streamSimplex n hn x) (streamSimplex m hm y) n m
        else 0
      else 0 := rfl

/-- Definitional unfolding of `paperRCThreshold`. -/
theorem paperRCThreshold_def {r : ℕ} (n m : ℕ) (α : ℝ) (x y : ℕ → Fin r) :
    paperRCThreshold n m α x y =
      (gaussianReal 0 (Real.toNNReal (((n : ℝ) + (m : ℝ)) / ((n : ℝ) * (m : ℝ)) *
        streamPlugInSigmaHat n m x y))).quantile (1 - α) := rfl

/-- Definitional unfolding of `paperStudentizedStat`. -/
theorem paperStudentizedStat_def {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) :
    paperStudentizedStat n m x y =
      if 0 < streamPlugInSigmaHat n m x y then
        √(((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))) * streamJeffreysDiv n m x y /
          √(streamPlugInSigmaHat n m x y)
      else 0 := rfl

/-- Definitional unfolding of `trueGradV1`. -/
theorem trueGradV1_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueGradV1 p q =
      ∑ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
        (q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2 -
      (∑ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
        (q.weights j : ℝ) / (p.weights j : ℝ))) ^ 2 := rfl

/-- Exact equality between `plugInPaperV1` and `paperV1` (`VarianceIdentities.lean`). -/
theorem plugInPaperV1_eq_paperV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV1 p q = paperV1 p q := by
  rw [plugInPaperV1_def, paperV1_def]
  congr 2
  let f : Fin r → Fin r → ℝ := fun i j ↦
    (p.weights i : ℝ) * (p.weights j : ℝ) *
      (1 + Real.log ((p.weights i : ℝ) / (q.weights i : ℝ))) *
      (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) +
    (q.weights i : ℝ) * (q.weights j : ℝ)
  have hsigma :
      ∑ x ∈ (Finset.univ : Finset (Fin r)).sigma (fun j ↦ Finset.Iio j), f x.2 x.1 =
        ∑ j : Fin r, ∑ i ∈ Finset.Iio j, f i j :=
    (Finset.sum_sigma' (Finset.univ : Finset (Fin r)) (fun j : Fin r ↦ Finset.Iio j)
      (fun j i ↦ f i j)).symm
  rw [← hsigma]
  refine Finset.sum_nbij' (fun ij ↦ ⟨ij.2, ij.1⟩) (fun x ↦ (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    simp [Finset.mem_sigma, Finset.mem_Iio, hij]
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hx
    simp [Finset.mem_filter, hx]
  · intro ij _; rfl
  · intro x _; rfl
  · intro ij _; rfl

/-- Exact equality between `plugInPaperV2` and `paperV2` (`VarianceIdentities.lean`). -/
theorem plugInPaperV2_eq_paperV2 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV2 p q = paperV2 p q := by
  rw [plugInPaperV2_def, paperV2_eq_paperV1, plugInPaperV1_eq_paperV1]

/-- Exact expression for `plugInPaperSigmaHat` in terms of `paperV1` and `paperV2`. -/
theorem plugInPaperSigmaHat_eq_paperV {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r))
    (n m : ℕ) :
    plugInPaperSigmaHat p q n m =
      ((m : ℝ) * paperV1 p q + (n : ℝ) * paperV2 p q) / ((n : ℝ) + (m : ℝ)) := by
  rw [plugInPaperSigmaHat_def, plugInPaperV1_eq_paperV1, plugInPaperV2_eq_paperV2]

/-- Exact expression for `streamPlugInSigmaHat` in terms of `paperV1` and `paperV2` when
`0 < n` and `0 < m`. -/
theorem streamPlugInSigmaHat_eq_paperV {r : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x y : ℕ → Fin r) :
    streamPlugInSigmaHat n m x y =
      ((m : ℝ) * paperV1 (streamSimplex n hn x) (streamSimplex m hm y) +
        (n : ℝ) * paperV2 (streamSimplex n hn x) (streamSimplex m hm y)) /
        ((n : ℝ) + (m : ℝ)) := by
  rw [streamPlugInSigmaHat_def, dite_eq_left hn, dite_eq_left hm, plugInPaperSigmaHat_eq_paperV]

/-- Exact equality between `trueGradV1` and `trueV1` (`VarianceIdentities.lean`). -/
theorem trueGradV1_eq_trueV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueGradV1 p q = trueV1 p q := by
  rw [trueV1_eq_sum, trueGradV1_def]
  let g : Fin r → ℝ := fun j ↦ jeffreysGradP p q j
  let μ : ℝ := ∑ i : Fin r, (p.weights i : ℝ) * g i
  have hsum_p : ∑ j : Fin r, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hexp : ∑ j : Fin r, (p.weights j : ℝ) * (g j - μ) ^ 2 =
      ∑ j : Fin r, ((p.weights j : ℝ) * g j ^ 2 - 2 * μ * ((p.weights j : ℝ) * g j) +
        μ ^ 2 * (p.weights j : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum_p]
  change ∑ j : Fin r, (p.weights j : ℝ) * g j ^ 2 - μ ^ 2 =
    (∑ j : Fin r, (p.weights j : ℝ) * g j ^ 2 - 2 * μ * μ + μ ^ 2 * 1)
  ring

/-- Distinct standard simplices over `Fin r` force `2 ≤ r`. -/
theorem stdSimplex_two_le_of_ne {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hpq : p ≠ q) : 2 ≤ r := by
  have hr1 : 1 ≤ r := stdSimplex_one_le p
  by_contra! hr2
  have hr_eq : r = 1 := by omega
  subst hr_eq
  apply hpq
  refine Convexity.StdSimplex.ext (Finsupp.ext fun j ↦ ?_)
  fin_cases j
  have hp1 : p.weights 0 = 1 := by simp
  have hq1 : q.weights 0 = 1 := by simp
  exact hp1.trans hq1.symm


private lemma sum_prod_eq_diag_add_two_mul_lt {r : ℕ} (f : Fin r → Fin r → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin r, ∑ j : Fin r, f i j =
      (∑ j : Fin r, f j j) +
        2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2), f ij.1 ij.2 := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r × Fin r))
    (fun ij ↦ ij.1 = ij.2) (fun ij ↦ f ij.1 ij.2)).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2)
    (fun ij ↦ ij.1 < ij.2) (fun ij ↦ f ij.1 ij.2)).symm
  have hflt1 : (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2).filter
      (fun ij ↦ ij.1 < ij.2) = Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2) := by
    ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hflt2 : (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2).filter
      (fun ij ↦ ¬ij.1 < ij.2) = Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.2 < ij.1) := by
    ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnlt⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne),
      fun h ↦ ⟨h.ne', not_lt.mpr h.le⟩⟩
  have hdiag : ∑ j : Fin r, f j j =
      (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 = ij.2)).sum
        (fun ij ↦ f ij.1 ij.2) := by
    refine Finset.sum_nbij (fun j : Fin r ↦ (j, j)) (fun j _ ↦ by simp)
      (fun a _ b _ h ↦ (Prod.mk.inj h).1) (fun ij hij ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨ij.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hij⟩
  have hswap : (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.2 < ij.1)).sum
      (fun ij ↦ f ij.1 ij.2) =
      (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2)).sum (fun ij ↦ f ij.1 ij.2) := by
    refine Finset.sum_nbij Prod.swap (fun ij hij ↦ by simpa [Finset.mem_filter] using hij)
      (fun a _ b _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ ⟨ij.swap, by simpa [Finset.mem_filter] using hij, Prod.swap_swap ij⟩)
      (fun ij _ ↦ hf ij.1 ij.2)
  rw [← Fintype.sum_prod_type', h1, h2, hflt1, hflt2, hdiag, hswap]; ring

private lemma plugInPaperV1_vec_identity {r : ℕ} (u v : Fin r → ℝ) (hu_sum : ∑ j, u j = 1)
    (hv_sum : ∑ j, v j = 1) (hu_ne : ∀ j, u j ≠ 0) :
    ((∑ j : Fin r, u j * (1 - u j) * ((1 + Real.log (u j / v j)) ^ 2 + (v j / u j) ^ 2)) -
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        (u ij.1 * u ij.2 * (1 + Real.log (u ij.1 / v ij.1)) *
          (1 + Real.log (u ij.2 / v ij.2)) + v ij.1 * v ij.2)) =
      (∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
        (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2) +
      ∑ j : Fin r, (v j - u j) ^ 2 / u j := by
  let a : Fin r → ℝ := fun j ↦ 1 + Real.log (u j / v j)
  let f : Fin r → Fin r → ℝ := fun i j ↦ u i * u j * a i * a j + v i * v j
  have hprod := sum_prod_eq_diag_add_two_mul_lt f (fun i j ↦ by dsimp [f]; ring)
  have hsum_f : ∑ i : Fin r, ∑ j : Fin r, f i j = (∑ j : Fin r, u j * a j) ^ 2 + 1 := by
    rw [← one_pow 2, ← hv_sum]; simp only [f, Finset.sum_add_distrib, sq, Finset.sum_mul]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  have hdiag : ∑ j : Fin r, u j * (1 - u j) * (a j ^ 2 + (v j / u j) ^ 2) +
      ∑ j : Fin r, (u j * u j * a j * a j + v j * v j) =
      ∑ j : Fin r, u j * a j ^ 2 + ∑ j : Fin r, v j ^ 2 / u j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have hj := hu_ne j; field_simp [hj]; ring
  have hlog : ∑ j : Fin r, u j * a j ^ 2 - (∑ j : Fin r, u j * a j) ^ 2 =
      ∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
        (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 := by
    have ha1 : ∑ j : Fin r, u j * a j ^ 2 = 1 + 2 * ∑ j : Fin r, u j * Real.log (u j / v j) +
        ∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 := by
      simp_rw [show ∀ j, u j * a j ^ 2 = u j + 2 * (u j * Real.log (u j / v j)) +
        u j * (Real.log (u j / v j)) ^ 2 from fun j ↦ by dsimp [a]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum]
    have ha2 : ∑ j : Fin r, u j * a j = 1 + ∑ j : Fin r, u j * Real.log (u j / v j) := by
      simp_rw [show ∀ j, u j * a j = u j + u j * Real.log (u j / v j) from
        fun j ↦ by dsimp [a]; ring, Finset.sum_add_distrib, hu_sum]
    rw [ha1, ha2]; ring
  have hchi : ∑ j : Fin r, v j ^ 2 / u j - 1 = ∑ j : Fin r, (v j - u j) ^ 2 / u j := by
    simp_rw [show ∀ j, (v j - u j) ^ 2 / u j = v j ^ 2 / u j - 2 * v j + u j from
      fun j ↦ by have hj := hu_ne j; field_simp [hj]; ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hu_sum]
    ring
  change (∑ j : Fin r, u j * (1 - u j) * (a j ^ 2 + (v j / u j) ^ 2)) -
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2), f ij.1 ij.2 = _
  have h2lt : 2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2), f ij.1 ij.2 =
      (∑ j : Fin r, u j * a j) ^ 2 + 1 -
        ∑ j : Fin r, (u j * u j * a j * a j + v j * v j) := by linarith [hprod, hsum_f]
  linarith [h2lt, hdiag, hlog, hchi]

/-- Algebraic variance + Pearson-chi-squared identity for `plugInPaperV1` when `p` is positive. -/
theorem plugInPaperV1_eq_var_add_chi2 {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) :
    plugInPaperV1 p q =
      (∑ j : Fin r, (p.weights j : ℝ) * (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 -
        (∑ j : Fin r, (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2) +
      ∑ j : Fin r, ((q.weights j : ℝ) - (p.weights j : ℝ)) ^ 2 / (p.weights j : ℝ) :=
  plugInPaperV1_vec_identity (fun j ↦ (p.weights j : ℝ)) (fun j ↦ (q.weights j : ℝ))
    (by exact_mod_cast p.total_of_fintype) (by exact_mod_cast q.total_of_fintype)
    (fun j ↦ (hp j).ne')

/-- Nonnegativity of `plugInPaperV1 p q` whenever `p` is a positive simplex. -/
theorem plugInPaperV1_nonneg {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) : 0 ≤ plugInPaperV1 p q := by
  rw [plugInPaperV1_eq_var_add_chi2 hp]
  let μ := ∑ j : Fin r, (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
  have hvar : ∑ j : Fin r, (p.weights j : ℝ) *
      (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) - μ) ^ 2 =
      ∑ j : Fin r, (p.weights j : ℝ) * (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 -
        μ ^ 2 := by
    simp_rw [show ∀ j, (p.weights j : ℝ) *
      (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) - μ) ^ 2 =
      (p.weights j : ℝ) * (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 -
        2 * μ * ((p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) +
        μ ^ 2 * (p.weights j : ℝ) from fun j ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      show ∑ j : Fin r, (p.weights j : ℝ) = 1 from by exact_mod_cast p.total_of_fintype]
    dsimp only [μ]; ring
  exact add_nonneg
    (hvar ▸ Finset.sum_nonneg fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))

/-- Exact vanishing of `plugInPaperV1` on the diagonal `q = p`, for every simplex `p`. -/
@[simp]
theorem plugInPaperV1_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV1 p p = 0 := by
  rw [plugInPaperV1_def]
  have hsum_p : ∑ j : Fin r, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have h1 : ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
      ((1 + Real.log ((p.weights j : ℝ) / (p.weights j : ℝ))) ^ 2 +
        ((p.weights j : ℝ) / (p.weights j : ℝ)) ^ 2) =
      2 * ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (p.weights j : ℝ) = 0 <;> simp [hj]; ring
  have h2 : ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
      ((p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) *
        (1 + Real.log ((p.weights ij.1 : ℝ) / (p.weights ij.1 : ℝ))) *
        (1 + Real.log ((p.weights ij.2 : ℝ) / (p.weights ij.2 : ℝ))) +
        (p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ)) =
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        (p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases hi : (p.weights ij.1 : ℝ) = 0 <;> by_cases hj : (p.weights ij.2 : ℝ) = 0 <;>
      simp [hi, hj]; ring
  have hprod := sum_prod_eq_diag_add_two_mul_lt
    (fun i j : Fin r ↦ (p.weights i : ℝ) * (p.weights j : ℝ)) (fun i j ↦ mul_comm _ _)
  have hsq : ∑ i : Fin r, ∑ j : Fin r, (p.weights i : ℝ) * (p.weights j : ℝ) = 1 := by
    simp_rw [← Finset.mul_sum, hsum_p, mul_one, hsum_p]
  have hsplit : ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) =
      1 - ∑ j : Fin r, (p.weights j : ℝ) * (p.weights j : ℝ) := by
    simp_rw [show ∀ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) =
      (p.weights j : ℝ) - (p.weights j : ℝ) * (p.weights j : ℝ) from fun j ↦ by ring,
      Finset.sum_sub_distrib, hsum_p]
  rw [h1, h2, hsplit]; linarith [hprod, hsq]

/-- Exact vanishing of `plugInPaperV2` on the diagonal `q = p`, for every simplex `p`. -/
@[simp]
theorem plugInPaperV2_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    plugInPaperV2 p p = 0 := by
  rw [plugInPaperV2_def, plugInPaperV1_self]

/-- Exact vanishing of `plugInPaperSigmaHat` on the diagonal `q = p`, for every simplex `p`. -/
@[simp]
theorem plugInPaperSigmaHat_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n m : ℕ) :
    plugInPaperSigmaHat p p n m = 0 := by
  simp [plugInPaperSigmaHat_def]

/-- Exact vanishing of the true multinomial gradient variance `trueGradV1` on the diagonal `q = p`.
-/
@[simp]
theorem trueGradV1_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueGradV1 p p = 0 := by
  rw [trueGradV1_def]
  have h1 : ∀ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (p.weights j : ℝ)) -
      (p.weights j : ℝ) / (p.weights j : ℝ)) = 0 := fun j ↦ by
    by_cases hj : (p.weights j : ℝ) = 0 <;> simp [hj]
  have h2 : ∀ j : Fin r, (p.weights j : ℝ) * (1 + Real.log ((p.weights j : ℝ) / (p.weights j : ℝ)) -
      (p.weights j : ℝ) / (p.weights j : ℝ)) ^ 2 = 0 := fun j ↦ by
    by_cases hj : (p.weights j : ℝ) = 0 <;> simp [hj]
  simp_rw [h1, h2, Finset.sum_const_zero]; ring

end PlugInVariance

/-! ### 2. Reduced `(r - 1)`-dimensional Euclidean simplex parametrization and Mahalanobis form -/

section SimplexEuclidean

/-- Projection of a `Fin r → ℝ` vector onto its first `r - 1` coordinates in
`EuclideanSpace ℝ (Fin (r - 1))`. -/
def dropLastVec {r : ℕ} (v : Fin r → ℝ) : EuclideanSpace ℝ (Fin (r - 1)) :=
  WithLp.toLp 2 (fun k : Fin (r - 1) ↦ v (Fin.castLE (Nat.sub_le r 1) k))

/-- Reduced `(r - 1)`-dimensional parameter vector `θ(p)` of a standard simplex `p`. -/
noncomputable def dropLastSimplex {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    EuclideanSpace ℝ (Fin (r - 1)) :=
  dropLastVec (fun j ↦ (p.weights j : ℝ))

/-- Affine reconstruction of a `Fin r → ℝ` probability vector from its first `r - 1` coordinates
`θ : EuclideanSpace ℝ (Fin (r - 1))`, setting the last coordinate to `1 - ∑ k, θ k`. -/
def embedSimplexVec {r : ℕ} (θ : EuclideanSpace ℝ (Fin (r - 1))) (j : Fin r) : ℝ :=
  if hj : (j : ℕ) < r - 1 then θ ⟨j, hj⟩ else 1 - ∑ k : Fin (r - 1), θ k

/-- Truncated `(r - 1) × (r - 1)` multinomial covariance matrix `diag(p') - p' (p')ᵀ`. -/
noncomputable def multinomialTruncCov {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
  Matrix.diagonal (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)) -
    Matrix.vecMulVec (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ))
      (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ))

/-- Jeffreys divergence evaluated on the reduced `(r - 1)`-dimensional simplex coordinates. -/
noncomputable def jeffreysSimplexContrast {r : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1))) : ℝ :=
  ∑ j : Fin r, jeffreysScalarPhi (embedSimplexVec θ₁ j) (embedSimplexVec θ₂ j)

/-- Definitional unfolding of `dropLastVec`. -/
theorem dropLastVec_def {r : ℕ} (v : Fin r → ℝ) :
    dropLastVec v = WithLp.toLp 2 (fun k : Fin (r - 1) ↦ v (Fin.castLE (Nat.sub_le r 1) k)) := rfl

/-- Coordinate formula for `dropLastVec`. -/
@[simp]
theorem dropLastVec_apply {r : ℕ} (v : Fin r → ℝ) (k : Fin (r - 1)) :
    dropLastVec v k = v (Fin.castLE (Nat.sub_le r 1) k) := rfl

/-- Definitional unfolding of `dropLastSimplex`. -/
theorem dropLastSimplex_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    dropLastSimplex p = dropLastVec (fun j ↦ (p.weights j : ℝ)) := rfl

/-- Coordinate formula for `dropLastSimplex`. -/
@[simp]
theorem dropLastSimplex_apply {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (k : Fin (r - 1)) :
    dropLastSimplex p k = (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ) := rfl

/-- Definitional unfolding of `embedSimplexVec`. -/
theorem embedSimplexVec_def {r : ℕ} (θ : EuclideanSpace ℝ (Fin (r - 1))) (j : Fin r) :
    embedSimplexVec θ j =
      if hj : (j : ℕ) < r - 1 then θ ⟨j, hj⟩ else 1 - ∑ k : Fin (r - 1), θ k := rfl

/-- Definitional unfolding of `multinomialTruncCov`. -/
theorem multinomialTruncCov_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    multinomialTruncCov p =
      Matrix.diagonal (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)) -
        Matrix.vecMulVec (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ))
          (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)) := rfl

/-- Definitional unfolding of `jeffreysSimplexContrast`. -/
theorem jeffreysSimplexContrast_def {r : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1))) :
    jeffreysSimplexContrast θ₁ θ₂ =
      ∑ j : Fin r, jeffreysScalarPhi (embedSimplexVec θ₁ j) (embedSimplexVec θ₂ j) := rfl

private lemma sum_range_eq_sub_add {r : ℕ} (hr : 1 ≤ r) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range r, g i = (∑ i ∈ Finset.range (r - 1), g i) + g (r - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hr]
  exact Finset.sum_range_succ g (r - 1)

/-- Splits a finite sum over `Fin r` (`1 ≤ r`) into its first `r - 1` terms plus the last index. -/
theorem sum_fin_eq_sum_castLE_add {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ℝ) :
    ∑ j : Fin r, f j =
      (∑ k : Fin (r - 1), f (Fin.castLE (Nat.sub_le r 1) k)) +
        f ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < r then f ⟨i, hi⟩ else 0
  have h1 : ∑ j : Fin r, f j = ∑ i ∈ Finset.range r, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
  have h2 : ∑ k : Fin (r - 1), f (Fin.castLE (Nat.sub_le r 1) k) =
      ∑ i ∈ Finset.range (r - 1), g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) < r := lt_of_lt_of_le k.isLt (Nat.sub_le r 1)
    simp only [g, hk, ↓reduceDIte]
    exact congrArg f (Fin.ext rfl)
  rw [h1, h2, sum_range_eq_sub_add hr g]
  simp [g, Nat.sub_lt hr zero_lt_one]

/-- Every coordinate of `embedSimplexVec` is continuous in `θ`. -/
theorem continuous_embedSimplexVec {r : ℕ} (j : Fin r) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec θ j) := by
  simp only [embedSimplexVec_def]
  split_ifs <;> fun_prop

/-- `embedSimplexVec` recovers all coordinates of `p` from `dropLastSimplex p`. -/
@[simp]
theorem embedSimplexVec_dropLastSimplex {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r))
    (j : Fin r) : embedSimplexVec (dropLastSimplex p) j = (p.weights j : ℝ) := by
  have hr : 1 ≤ r := stdSimplex_one_le p
  rw [embedSimplexVec_def]
  split_ifs with hj
  · rfl
  · have h1 : (j : ℕ) < r := j.isLt
    have h2 : r - 1 ≤ (j : ℕ) := Nat.not_lt.mp hj
    have hj_val : (j : ℕ) = r - 1 := by clear * - h1 h2 hr; omega
    have hj_eq : j = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := Fin.ext hj_val
    have hsum : ∑ j' : Fin r, (p.weights j' : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    rw [sum_fin_eq_sum_castLE_add hr (fun j' ↦ (p.weights j' : ℝ))] at hsum
    simp only [dropLastSimplex_apply]
    rw [hj_eq]; linarith

/-- Coordinates of `embedSimplexVec θ` sum to `1` whenever `1 ≤ r`. -/
theorem sum_embedSimplexVec {r : ℕ} (hr : 1 ≤ r) (θ : EuclideanSpace ℝ (Fin (r - 1))) :
    ∑ j : Fin r, embedSimplexVec θ j = 1 := by
  rw [sum_fin_eq_sum_castLE_add hr]
  have h1 : ∀ k : Fin (r - 1), embedSimplexVec θ (Fin.castLE (Nat.sub_le r 1) k) = θ k := by
    intro k; rw [embedSimplexVec_def]; simp [k.isLt]
  have h2 : embedSimplexVec θ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ =
      1 - ∑ k : Fin (r - 1), θ k := by
    rw [embedSimplexVec_def]; simp
  simp_rw [h1, h2]; ring

/-- For `0 < n`, `embedSimplexVec (dropLastSimplex (streamSimplex n hn x))` matches `streamFreq`. -/
theorem embedSimplexVec_dropLastSimplex_streamSimplex {r : ℕ} {n : ℕ} (hn : 0 < n)
    (x : ℕ → Fin r) (j : Fin r) :
    embedSimplexVec (dropLastSimplex (streamSimplex n hn x)) j = streamFreq n x j := by
  rw [embedSimplexVec_dropLastSimplex, coe_weights_streamSimplex]

/-- For `0 < n` and `0 < m`, `jeffreysSimplexContrast` on empirical simplices equals
`streamJeffreysDiv`. -/
theorem jeffreysSimplexContrast_streamSimplex {r : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x y : ℕ → Fin r) :
    jeffreysSimplexContrast (dropLastSimplex (streamSimplex n hn x))
        (dropLastSimplex (streamSimplex m hm y)) =
      streamJeffreysDiv n m x y := by
  rw [jeffreysSimplexContrast_def, streamJeffreysDiv_eq_jeffreysDivReal hn hm,
    jeffreysDivReal_eq_sum_phi]
  simp only [embedSimplexVec_dropLastSimplex]

/-- `multinomialTruncCov p` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_multinomialTruncCov {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    (multinomialTruncCov p).IsHermitian := by
  ext i j
  simp only [multinomialTruncCov_def, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, star_trivial]
  by_cases hij : i = j <;> simp [hij, eq_comm]; ring

/-- Quadratic-form identity `x ⬝ᵥ (multinomialTruncCov p).mulVec x = ∑ k, p'_k (x_k - x̄)² +
p_{last} x̄²` where `x̄ = ∑ k, p'_k x_k`. -/
theorem dotProduct_mulVec_multinomialTruncCov {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r))
    (x : Fin (r - 1) → ℝ) :
    star x ⬝ᵥ (multinomialTruncCov p).mulVec x =
      (∑ k : Fin (r - 1), (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ) *
        (x k - ∑ i : Fin (r - 1), (p.weights (Fin.castLE (Nat.sub_le r 1) i) : ℝ) * x i) ^ 2) +
      (p.weights ⟨r - 1, Nat.sub_lt (stdSimplex_one_le p) zero_lt_one⟩ : ℝ) *
        (∑ i : Fin (r - 1), (p.weights (Fin.castLE (Nat.sub_le r 1) i) : ℝ) * x i) ^ 2 := by
  have hr : 1 ≤ r := stdSimplex_one_le p
  let p' : Fin (r - 1) → ℝ := fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)
  let pLast : ℝ := (p.weights ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : ℝ)
  let xbar : ℝ := ∑ i : Fin (r - 1), p' i * x i
  have hsum_p : ∑ k : Fin (r - 1), p' k + pLast = 1 := by
    have ht : ∑ j : Fin r, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    rwa [sum_fin_eq_sum_castLE_add hr (fun j ↦ (p.weights j : ℝ))] at ht
  have hlhs : star x ⬝ᵥ (multinomialTruncCov p).mulVec x =
      ∑ k : Fin (r - 1), p' k * x k ^ 2 - xbar ^ 2 := by
    simp only [multinomialTruncCov_def, dotProduct, star_trivial, Matrix.mulVec, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    · dsimp only [xbar]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [p']; ring
  have hrhs : (∑ k : Fin (r - 1), p' k * (x k - xbar) ^ 2) + pLast * xbar ^ 2 =
      ∑ k : Fin (r - 1), p' k * x k ^ 2 - xbar ^ 2 := by
    have hexp : ∀ k : Fin (r - 1),
        p' k * (x k - xbar) ^ 2 = p' k * x k ^ 2 - 2 * xbar * (p' k * x k) + xbar ^ 2 * p' k :=
      fun k ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsp : ∑ k : Fin (r - 1), p' k = 1 - pLast := by linarith
    rw [hsp]; dsimp only [xbar]; ring
  rw [hlhs, hrhs]

/-- For every positive simplex `p`, `multinomialTruncCov p` is positive definite. -/
theorem posDef_multinomialTruncCov {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) : (multinomialTruncCov p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_multinomialTruncCov p, fun x hx ↦ ?_⟩
  rw [dotProduct_mulVec_multinomialTruncCov]
  have hr : 1 ≤ r := stdSimplex_one_le p
  let p' : Fin (r - 1) → ℝ := fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)
  let pLast : ℝ := (p.weights ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : ℝ)
  let xbar : ℝ := ∑ i : Fin (r - 1), p' i * x i
  have hpLast_pos : 0 < pLast := hp _
  have hp'_pos : ∀ k, 0 < p' k := fun k ↦ hp _
  have hnonneg : 0 ≤ (∑ k : Fin (r - 1), p' k * (x k - xbar) ^ 2) + pLast * xbar ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp'_pos k).le (sq_nonneg _))
      (mul_nonneg hpLast_pos.le (sq_nonneg _))
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have hadd : (∑ k : Fin (r - 1), p' k * (x k - xbar) ^ 2) + pLast * xbar ^ 2 = 0 := heq.symm
  have h1 : ∑ k : Fin (r - 1), p' k * (x k - xbar) ^ 2 = 0 := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        mul_nonneg (hp'_pos k).le (sq_nonneg (x k - xbar)),
      mul_nonneg hpLast_pos.le (sq_nonneg xbar)]
  have hxbar : xbar = 0 := by
    rcases mul_eq_zero.mp (by linarith : pLast * xbar ^ 2 = 0) with hpl | hsq
    · exact absurd hpl hpLast_pos.ne'
    · exact sq_eq_zero_iff.mp hsq
  have hterm : ∀ k ∈ Finset.univ, p' k * (x k - xbar) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hp'_pos k).le (sq_nonneg (x k - xbar))).mp h1
  apply hx; ext k
  rcases mul_eq_zero.mp (hterm k (Finset.mem_univ k)) with hpk | hsq
  · exact absurd hpk (hp'_pos k).ne'
  · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), hxbar]; rfl

/-- Explicit Sherman–Morrison inverse of `multinomialTruncCov p` for a positive simplex `p`. -/
theorem inv_multinomialTruncCov {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) :
    (multinomialTruncCov p)⁻¹ =
      Matrix.diagonal (fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)⁻¹) +
        Matrix.of (fun _ _ ↦ (p.weights ⟨r - 1, Nat.sub_lt (stdSimplex_one_le p) zero_lt_one⟩ :
          ℝ)⁻¹) := by
  have hr : 1 ≤ r := stdSimplex_one_le p
  let p' : Fin (r - 1) → ℝ := fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)
  let pLast : ℝ := (p.weights ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : ℝ)
  have hp'_ne : ∀ k, p' k ≠ 0 := fun k ↦ (hp _).ne'
  have hpLast_ne : pLast ≠ 0 := (hp _).ne'
  have hsum_p : ∑ k : Fin (r - 1), p' k = 1 - pLast := by
    have ht : ∑ j : Fin r, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    rw [sum_fin_eq_sum_castLE_add hr (fun j ↦ (p.weights j : ℝ))] at ht
    linarith
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [multinomialTruncCov_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.one_apply]
  have hsplit : ∑ k : Fin (r - 1),
      ((if i = k then p' i else 0) - p' i * p' k) * ((if k = j then (p' k)⁻¹ else 0) + pLast⁻¹) =
      (∑ k : Fin (r - 1), (if i = k then p' i else 0) * (if k = j then (p' k)⁻¹ else 0)) +
      (∑ k : Fin (r - 1), (if i = k then p' i else 0) * pLast⁻¹) -
      (∑ k : Fin (r - 1), p' i * p' k * (if k = j then (p' k)⁻¹ else 0)) -
      (∑ k : Fin (r - 1), p' i * p' k * pLast⁻¹) := by
    simp only [sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hs1 : ∑ k : Fin (r - 1), (if i = k then p' i else 0) * (if k = j then (p' k)⁻¹ else 0) =
      if i = j then 1 else 0 := by
    have ht : ∀ k : Fin (r - 1),
        (if i = k then p' i else 0) * (if k = j then (p' k)⁻¹ else 0) =
        if k = i then (if i = j then 1 else 0) else 0 := fun k ↦ by
      by_cases hik : i = k
      · subst hik; by_cases hkj : i = j
        · rw [ite_eq_left rfl, ite_eq_left hkj, ite_eq_left rfl, ite_eq_left hkj,
            mul_inv_cancel₀ (hp'_ne i)]
        · simp [hkj]
      · rw [ite_eq_right hik, zero_mul, ite_eq_right (Ne.symm hik)]
    simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  have hs2 : ∑ k : Fin (r - 1), (if i = k then p' i else 0) * pLast⁻¹ = p' i * pLast⁻¹ := by
    have ht : ∀ k : Fin (r - 1),
        (if i = k then p' i else 0) * pLast⁻¹ = if k = i then p' i * pLast⁻¹ else 0 := fun k ↦ by
      by_cases hik : i = k <;> simp [hik, eq_comm]
    simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  have hs3 : ∑ k : Fin (r - 1), p' i * p' k * (if k = j then (p' k)⁻¹ else 0) = p' i := by
    have ht : ∀ k : Fin (r - 1),
        p' i * p' k * (if k = j then (p' k)⁻¹ else 0) = if k = j then p' i else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [hp'_ne k]
      · simp [hkj]
    simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  have hs4 : ∑ k : Fin (r - 1), p' i * p' k * pLast⁻¹ = p' i * (1 - pLast) * pLast⁻¹ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_p]
  change (∑ k : Fin (r - 1), ((if i = k then p' i else 0) - p' i * p' k) *
      ((if k = j then (p' k)⁻¹ else 0) + pLast⁻¹)) = if i = j then 1 else 0
  rw [hsplit, hs1, hs2, hs3, hs4]
  field_simp [hpLast_ne]; ring

/-- The Mahalanobis quadratic form `mahalanobisForm (multinomialTruncCov p) (θ₁ - θ₂)` equals the
full `r`-bin Pearson chi-squared quadratic form
`∑ j, (embedSimplexVec θ₁ j - embedSimplexVec θ₂ j)^2 / p_j`. -/
theorem mahalanobisForm_multinomialTruncCov {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1))) :
    mahalanobisForm (multinomialTruncCov p) (θ₁ - θ₂) =
      ∑ j : Fin r, (embedSimplexVec θ₁ j - embedSimplexVec θ₂ j) ^ 2 / (p.weights j : ℝ) := by
  have hr : 1 ≤ r := stdSimplex_one_le p
  let p' : Fin (r - 1) → ℝ := fun k ↦ (p.weights (Fin.castLE (Nat.sub_le r 1) k) : ℝ)
  let pLast : ℝ := (p.weights ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : ℝ)
  rw [mahalanobisForm_def, inv_multinomialTruncCov hp]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
    PiLp.sub_apply]
  have h1 : (∑ i : Fin (r - 1),
      (∑ j : Fin (r - 1), ((if i = j then (p' i)⁻¹ else 0) + pLast⁻¹) * (θ₁ j - θ₂ j)) *
        (θ₁ i - θ₂ i)) =
      (∑ i : Fin (r - 1), (θ₁ i - θ₂ i) ^ 2 / p' i) +
        (∑ i : Fin (r - 1), (θ₁ i - θ₂ i)) ^ 2 / pLast := by
    have hrow : ∀ i : Fin (r - 1),
        (∑ j : Fin (r - 1), ((if i = j then (p' i)⁻¹ else 0) + pLast⁻¹) * (θ₁ j - θ₂ j)) *
          (θ₁ i - θ₂ i) =
          (θ₁ i - θ₂ i) ^ 2 / p' i +
            (θ₁ i - θ₂ i) * (∑ j : Fin (r - 1), (θ₁ j - θ₂ j)) / pLast := fun i ↦ by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, sq]
  rw [h1, sum_fin_eq_sum_castLE_add hr]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : embedSimplexVec θ₁ (Fin.castLE (Nat.sub_le r 1) k) = θ₁ k := by
      rw [embedSimplexVec_def]; simp [k.isLt]
    have hk2 : embedSimplexVec θ₂ (Fin.castLE (Nat.sub_le r 1) k) = θ₂ k := by
      rw [embedSimplexVec_def]; simp [k.isLt]
    rw [hk1, hk2]
  · have hl1 : embedSimplexVec θ₁ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ =
        1 - ∑ k : Fin (r - 1), θ₁ k := by rw [embedSimplexVec_def]; simp
    have hl2 : embedSimplexVec θ₂ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ =
        1 - ∑ k : Fin (r - 1), θ₂ k := by rw [embedSimplexVec_def]; simp
    rw [hl1, hl2]
    have hdiff : (1 - ∑ k : Fin (r - 1), θ₁ k) - (1 - ∑ k : Fin (r - 1), θ₂ k) =
        - ∑ k : Fin (r - 1), (θ₁ k - θ₂ k) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff, neg_sq]

end SimplexEuclidean

end Papers.arxiv_2309_13183
