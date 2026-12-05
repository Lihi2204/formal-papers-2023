module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02650.AlgorithmRD
public import Papers.arxiv_2305_02650.ComplexityRD
public import Papers.arxiv_2305_02650.ConvergenceRD
public import Papers.arxiv_2305_02650.ConvergenceDR

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distortion Threshold Counterexample, Inexact Witnesses, and Sharpness Counterexamples

This module formalizes finite-alphabet rate-distortion and distortion-rate counterexamples and
joint-hypothesis witnesses from Chen et al. (`arXiv:2305.02650v1`) under standard Lean axioms:

1. **Distortion threshold counterexample**: the binary source $P_X = (1/2, 1/2)$ with distortion
   matrix $((0, 1), (2, 3))$ separating the entrywise minimum $\min_{i,j} d_{ij} = 0$ from the
   minimal achievable expected distortion $D_{\min} = \sum_i p_i \min_j d_{ij} = 1$, and proving
   infeasibility at $D = 1/2 \in [0, 1)$.
2. **Binary Hamming inexact witnesses ($\delta = 0$ and $\delta > 0$)**: on $P_X = (1/2, 1/2)$ with
   `InformationTheory.hammingDistortion (Fin 2)`, we verify unconditional joint satisfiability of
   Theorem 3 (including `theorem3_rd_end_to_end` and `theorem3_rd_exact_end_to_end`) at
   $D = 1/4 \in (0, 1/2)$ and Theorem 4 at $R = 1/4 \in (0, R(D_{\min}))$ with $0 < D(R)$, and
   exhibit an explicit strictly positive tolerance ($\delta = 1/5 > 0$) witness
   `exists_binaryHamming_strict_inexact_witness` inhabiting `theorem3_rd_inexact_best_bound` and
   `theorem4_dr_inexact_best_bound`.
3. **Sharpness counterexamples**: non-monotonicity of $f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)})$
   along $\delta$-inexact trajectories (`inexact_rd_nonmonotone_counterexample`), and unboundedness
   of $\lambda^{(n)}$ under $|G_R(\mathbf{r}^{(n)}, \lambda^{(n)})| \le \delta$ without the
   marginal recurrence (`rdRootFn_unbounded_lambda_counterexample`).

## Main declarations

- `Papers.arxiv_2305_02650.erratumSource`, `Papers.arxiv_2305_02650.erratumDistortion`,
  `Papers.arxiv_2305_02650.inf_erratumDistortion_eq_zero`,
  `Papers.arxiv_2305_02650.minDistortion_erratum_eq_one`,
  `Papers.arxiv_2305_02650.maxDistortion_erratum_eq_one`,
  `Papers.arxiv_2305_02650.erratum_threshold_gap`,
  `Papers.arxiv_2305_02650.erratum_infeasible_below_minDistortion`: distortion threshold
  separation $\min_{i,j} d_{ij} = 0 < 1/2 < 1 = D_{\min}$ and infeasibility at $D = 1/2$.
- `Papers.arxiv_2305_02650.minDistortion_hamming2`,
  `Papers.arxiv_2305_02650.maxDistortion_hamming2`, `Papers.arxiv_2305_02650.uniformFin2`,
  `Papers.arxiv_2305_02650.isProbDist_uniformFin2`,
  `Papers.arxiv_2305_02650.exists_binaryHamming_rd_inexact_witness`,
  `Papers.arxiv_2305_02650.exists_binaryHamming_rd_end_to_end_witness`,
  `Papers.arxiv_2305_02650.exists_binaryHamming_dr_inexact_witness`,
  `Papers.arxiv_2305_02650.exists_binaryHamming_strict_inexact_witness`: joint-hypothesis
  witnesses for Theorems 3 and 4 at $\delta = 0$ and $\delta > 0$.
- `Papers.arxiv_2305_02650.inexact_rd_nonmonotone_counterexample`,
  `Papers.arxiv_2305_02650.rdRootFn_unbounded_lambda_counterexample`: sharpness counterexamples
  for inexact monotonicity and multiplier boundedness.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Section 2 (`\label{Sec_2_CBA}`, line 245): `erratumSource`, `erratumDistortion`,
  `inf_erratumDistortion_eq_zero`, `minDistortion_erratum_eq_one`, `maxDistortion_erratum_eq_one`,
  `erratum_threshold_gap`, `erratum_infeasible_below_minDistortion`.
- Theorem 3 (`\label{thm: 3}`, lines 757 & 1054–1103): `exists_binaryHamming_rd_inexact_witness`,
  `exists_binaryHamming_rd_end_to_end_witness`, `exists_binaryHamming_strict_inexact_witness`,
  `inexact_rd_nonmonotone_counterexample`, `rdRootFn_unbounded_lambda_counterexample`.
- Theorem 4 (`\label{thm: 4}`, line 796): `exists_binaryHamming_dr_inexact_witness`,
  `exists_binaryHamming_strict_inexact_witness`.

## Formalization notes

In Section 2 (line 245 of `csiam_main.tex`), the source defines $D_{\min} \triangleq \min_{i,j}
d_{ij}$, whereas Section 2.1 (line 468) and Section 3.1 (line 1101) use the minimal achievable
expected distortion $D_{\min} = \sum_{i=1}^M p_i \min_j d_{ij}$. The threshold counterexample
shows $\min_{i,j} d_{ij} = 0 < 1/2 < 1 = \sum_i p_i \min_j d_{ij}$ with infeasibility at $1/2$.
Likewise, `inexact_rd_nonmonotone_counterexample` shows that objective monotonicity need not hold
for $\delta > 0$, and `rdRootFn_unbounded_lambda_counterexample` shows that
$|G_R(\mathbf{r}^{(n)}, \lambda^{(n)})| \le \delta$ alone does not bound $\lambda^{(n)}$ without
the marginal recurrence $\mathbf{r}^{(n+1)} = \mathbf{p}\mathbf{w}^{(n)}$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory Finset

namespace Papers.arxiv_2305_02650

section DistortionThresholdCounterexample

/-- Uniform binary source distribution $P_X = (1/2, 1/2)$ for the distortion threshold
counterexample. -/
def erratumSource : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

/-- Distortion matrix $((0, 1), (2, 3))$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ separating
$\min_{i,j} d_{ij} = 0$ from $\sum_i p_i \min_j d_{ij} = 1$. -/
def erratumDistortion : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ match i, j with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 3

/-- Evaluation of `erratumSource` at `0`. -/
@[simp]
lemma erratumSource_zero : erratumSource 0 = 1 / 2 := rfl

/-- Evaluation of `erratumSource` at `1`. -/
@[simp]
lemma erratumSource_one : erratumSource 1 = 1 / 2 := rfl

/-- `erratumSource` is a valid probability distribution on `Fin 2`. -/
lemma isProbDist_erratumSource : IsProbDist erratumSource := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [erratumSource], ?_⟩
  simp [Fin.sum_univ_two]; norm_num

/-- Every entry of `erratumDistortion` is nonnegative. -/
lemma erratumDistortion_nonneg : ∀ x y, 0 ≤ erratumDistortion x y := by
  intro x y; fin_cases x <;> fin_cases y <;> norm_num [erratumDistortion]

/-- The global entrywise minimum $\min_{(i, j)} d_{ij}$ of `erratumDistortion` equals `0`. -/
theorem inf_erratumDistortion_eq_zero :
    (Finset.univ.inf' Finset.univ_nonempty
      fun p : Fin 2 × Fin 2 ↦ erratumDistortion p.1 p.2) = 0 := by
  refine le_antisymm ((Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ erratumDistortion p.1 p.2)
    (mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans_eq rfl) ?_
  rw [Finset.le_inf'_iff]
  exact fun p _ ↦ erratumDistortion_nonneg p.1 p.2

/-- Row-wise minimum distortion $\min_j d(0, j)$ for the first source symbol equals `0`. -/
lemma inf_erratumDistortion_row_zero :
    Finset.univ.inf' Finset.univ_nonempty (erratumDistortion 0) = 0 := by
  refine le_antisymm ((Finset.inf'_le (erratumDistortion 0) (mem_univ (0 : Fin 2))).trans_eq rfl) ?_
  rw [Finset.le_inf'_iff]
  exact fun y _ ↦ erratumDistortion_nonneg 0 y

/-- Row-wise minimum distortion $\min_j d(1, j)$ for the second source symbol equals `2`. -/
lemma inf_erratumDistortion_row_one :
    Finset.univ.inf' Finset.univ_nonempty (erratumDistortion 1) = 2 := by
  refine le_antisymm ((Finset.inf'_le (erratumDistortion 1) (mem_univ (0 : Fin 2))).trans_eq rfl) ?_
  rw [Finset.le_inf'_iff]
  intro y _; fin_cases y <;> norm_num [erratumDistortion]

/-- The minimal achievable expected distortion $\sum_i p_i \min_j d_{ij}$ for `erratumSource`
and `erratumDistortion` equals `1`. -/
theorem minDistortion_erratum_eq_one :
    minDistortion erratumSource erratumDistortion = 1 := by
  rw [minDistortion_def, Fin.sum_univ_two, inf_erratumDistortion_row_zero,
    inf_erratumDistortion_row_one]
  norm_num [erratumSource]

/-- Column-wise expected distortion $\sum_x p(x) d(x, y)$ for the counterexample instance. -/
lemma erratum_col_expected (y : Fin 2) :
    (∑ x : Fin 2, erratumSource x * erratumDistortion x y) =
      match y with | 0 => 1 | 1 => 2 := by
  rw [Fin.sum_univ_two]; fin_cases y <;> norm_num [erratumSource, erratumDistortion]

/-- The upper distortion threshold $D_{\max} = \min_j \sum_i p_i d_{ij}$ for `erratumSource`
and `erratumDistortion` equals `1`. -/
theorem maxDistortion_erratum_eq_one :
    maxDistortion erratumSource erratumDistortion = 1 := by
  rw [maxDistortion_def]
  refine le_antisymm
    ((Finset.inf'_le _ (mem_univ (0 : Fin 2))).trans_eq (erratum_col_expected 0)) ?_
  rw [Finset.le_inf'_iff]
  intro y _; rw [erratum_col_expected y]; fin_cases y <;> norm_num

/-- The target distortion $D = 1/2$ lies strictly between $\min_{i,j} d_{ij} = 0$ and
$D_{\min} = \sum_i p_i \min_j d_{ij} = 1$. -/
lemma erratum_threshold_gap :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < minDistortion erratumSource erratumDistortion := by
  rw [minDistortion_erratum_eq_one]; norm_num

/-- At target distortion $D = 1/2 \in [0, 1)$, no conditional channel `w` satisfies
`expectedDistortion erratumSource w erratumDistortion ≤ 1 / 2`, refuting feasibility for all
$D \ge \min_{i,j} d_{ij}$. -/
theorem erratum_infeasible_below_minDistortion :
    ¬ ∃ w : Fin 2 → Fin 2 → ℝ,
      IsCondChannel w ∧ expectedDistortion erratumSource w erratumDistortion ≤ 1 / 2 := by
  rintro ⟨w, hw, hle⟩
  have hmin := minDistortion_le_expectedDistortion isProbDist_erratumSource hw (d :=
    erratumDistortion)
  rw [minDistortion_erratum_eq_one] at hmin
  linarith

end DistortionThresholdCounterexample

section BinaryHammingWitnesses

/-- Minimal distortion of `(erratumSource, InformationTheory.hammingDistortion (Fin 2))` is
`0`. -/
lemma minDistortion_hamming2 :
    minDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) = 0 := by
  rw [minDistortion_def, Fin.sum_univ_two]
  have hrow : ∀ x : Fin 2, Finset.univ.inf' Finset.univ_nonempty
      (InformationTheory.hammingDistortion (Fin 2) x) = 0 := fun x ↦ by
    refine le_antisymm ((Finset.inf'_le _ (mem_univ x)).trans_eq
      (InformationTheory.hammingDistortion_self (Fin 2) x)) ?_
    rw [Finset.le_inf'_iff]
    exact fun y _ ↦ InformationTheory.hammingDistortion_nonneg (Fin 2) x y
  rw [hrow 0, hrow 1]; norm_num [erratumSource]

/-- Maximal distortion of `(erratumSource, InformationTheory.hammingDistortion (Fin 2))` is
`1 / 2`. -/
lemma maxDistortion_hamming2 :
    maxDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) = 1 / 2 := by
  rw [maxDistortion_def]
  have hcol : ∀ y : Fin 2,
      ∑ x : Fin 2,
        erratumSource x * InformationTheory.hammingDistortion (Fin 2) x y = 1 / 2 := fun y ↦ by
    rw [Fin.sum_univ_two]
    fin_cases y <;> simp [erratumSource, InformationTheory.hammingDistortion_self,
      InformationTheory.hammingDistortion_of_ne]
  refine le_antisymm ((Finset.inf'_le _ (mem_univ (0 : Fin 2))).trans_eq (hcol 0)) ?_
  rw [Finset.le_inf'_iff]
  exact fun y _ ↦ (hcol y).ge

/-- Uniform marginal distribution `(1/2, 1/2)` on `Fin 2`. -/
def uniformFin2 : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- `uniformFin2` is a probability distribution on `Fin 2`. -/
lemma isProbDist_uniformFin2 : IsProbDist uniformFin2 := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num [uniformFin2], ?_⟩
  simp [uniformFin2]

private lemma minDistortion_hamming2_lt_quarter :
    minDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) < 1 / 4 := by
  rw [minDistortion_hamming2]; norm_num

private lemma quarter_lt_maxDistortion_hamming2 :
    (1 / 4 : ℝ) < maxDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) := by
  rw [maxDistortion_hamming2]; norm_num

private lemma gibbsChannel_uniformFin2_hamming (lam : ℝ) (x y : Fin 2) :
    gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) lam x y =
      Real.exp (-lam * InformationTheory.hammingDistortion (Fin 2) x y) /
        (1 + Real.exp (-lam)) := by
  rw [gibbsChannel_apply, Fin.sum_univ_two]
  have hne : (1 + Real.exp (-lam)) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-lam)).ne'
  fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, uniformFin2, InformationTheory.hammingDistortion_self,
      InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
      InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, Real.exp_zero, one_mul, mul_one]
  · have hden : (1 / 2 : ℝ) + Real.exp (-lam) * (1 / 2) =
        (1 + Real.exp (-lam)) * (1 / 2) := by ring
    rw [hden]; field_simp [hne]
  · have hden : Real.exp (-lam) * (1 / 2 : ℝ) + 1 / 2 =
        (1 + Real.exp (-lam)) * (1 / 2) := by ring
    rw [hden]; field_simp [hne]

private lemma marginalOutput_gibbsChannel_uniformFin2_hamming (lam : ℝ) :
    marginalOutput erratumSource
      (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) lam) =
      uniformFin2 := by
  ext y
  rw [marginalOutput_apply, Fin.sum_univ_two,
    gibbsChannel_uniformFin2_hamming lam 0 y, gibbsChannel_uniformFin2_hamming lam 1 y]
  have hne : (1 + Real.exp (-lam)) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-lam)).ne'
  fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, erratumSource_zero, erratumSource_one, uniformFin2,
      InformationTheory.hammingDistortion_self,
      InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
      InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, Real.exp_zero, mul_one]
  · field_simp [hne]
  · field_simp [hne]; ring

private lemma rdRootFn_uniformFin2_hamming (lam : ℝ) :
    rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 lam = Real.exp (-lam) / (1 + Real.exp (-lam)) - 1 / 4 := by
  rw [rdRootFn_def, expectedDistortion_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, gibbsChannel_uniformFin2_hamming,
    InformationTheory.hammingDistortion_self,
    InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
    InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, mul_one, erratumSource_zero, erratumSource_one]
  ring

private lemma rdRootFn_erratum_hamming_log3 :
    rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 (Real.log 3) = 0 := by
  rw [rdRootFn_uniformFin2_hamming]
  have hexp3 : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  rw [hexp3]; norm_num

private lemma cbaRDMarginal_and_multiplier_erratum_hamming
    (hD_min : minDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) < 1 / 4)
    (hD_max :
      (1 / 4 : ℝ) < maxDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2))) :
    ∀ k : ℕ,
      cbaRDMarginal isProbDist_erratumSource hD_min hD_max k = uniformFin2 ∧
      cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k = Real.log 3 := by
  have hmul_of_unif :
      ∀ {r : Fin 2 → ℝ} (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y),
        r = uniformFin2 →
        rdExactMultiplier isProbDist_erratumSource hr hr_pos hD_min hD_max = Real.log 3 := by
    intro r hr hr_pos hr_eq
    have hanti := strictAnti_rdRootFn (p := erratumSource)
      (d := InformationTheory.hammingDistortion (Fin 2))
      isProbDist_erratumSource hr hr_pos (hD_min.trans hD_max) (1 / 4)
    refine hanti.injective ?_
    rw [rdRootFn_rdExactMultiplier_eq_zero, hr_eq, rdRootFn_erratum_hamming_log3]
  intro k
  induction k with
  | zero =>
    have hr0 : cbaRDMarginal isProbDist_erratumSource hD_min hD_max 0 = uniformFin2 := by
      ext y; rw [cbaRDMarginal_zero, Fintype.card_fin]; norm_num [uniformFin2]
    exact ⟨hr0, hmul_of_unif
      (isProbDist_cbaRDMarginal isProbDist_erratumSource hD_min hD_max 0)
      (cbaRDMarginal_pos isProbDist_erratumSource hD_min hD_max 0) hr0⟩
  | succ k ih =>
    have hr_succ : cbaRDMarginal isProbDist_erratumSource hD_min hD_max (k + 1) = uniformFin2 := by
      rw [cbaRDMarginal_succ]
      change marginalOutput erratumSource
        (gibbsChannel (cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
          (InformationTheory.hammingDistortion (Fin 2))
          (cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k)) = uniformFin2
      rw [ih.1, ih.2, marginalOutput_gibbsChannel_uniformFin2_hamming]
    exact ⟨hr_succ, hmul_of_unif
      (isProbDist_cbaRDMarginal isProbDist_erratumSource hD_min hD_max (k + 1))
      (cbaRDMarginal_pos isProbDist_erratumSource hD_min hD_max (k + 1)) hr_succ⟩

/-- Unconditional joint satisfiability witness for `theorem3_rd_inexact_best_bound` and
`theorem3_rd_eps_approx` on `erratumSource` ($P_X = (1/2, 1/2)$) with
`InformationTheory.hammingDistortion (Fin 2)` at $D = 1/4 \in (0, 1/2)$: the exact CBA RD
trajectory with $\delta = 0$, $C = \log 3$, $\varepsilon = 1/2$, and $n = 4$ satisfies all
hypotheses of Theorem 3 on a strictly positive rate-distortion instance ($0 < R(1/4)$). -/
theorem exists_binaryHamming_rd_inexact_witness :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let D : ℝ := 1 / 4
    let C : ℝ := Real.log 3
    let ε : ℝ := 1 / 2
    let δ : ℝ := 0
    let n : ℕ := 4
    minDistortion p d < D ∧ D < maxDistortion p d ∧
    ∃ (r : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 2 → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (wStar : Fin 2 → Fin 2 → ℝ) (rStar : Fin 2 → ℝ),
      0 < rateDistortionFn p d D ∧
      0 < C ∧ 0 < ε ∧ 0 < n ∧
      (∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2)) ∧
      (∀ k, 0 ≤ lam k) ∧
      (∀ k, lam k ≤ C) ∧
      (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) ∧
      (∀ k, w k = gibbsChannel (r k) d (lam k)) ∧
      (∀ k, r (k + 1) = marginalOutput p (w k)) ∧
      IsCondChannel wStar ∧
      expectedDistortion p wStar d ≤ D ∧
      rStar = marginalOutput p wStar ∧
      rdObjective p wStar rStar = rateDistortionFn p d D ∧
      (2 * Real.log (Fintype.card (Fin 2))) / ε ≤ n ∧
      δ ≤ ε / (2 * C) ∧
      (∀ k < n - 1, rdObjective p (w (n - 1)) (r (n - 1)) ≤ rdObjective p (w k) (r k)) ∧
      (∃ k < n,
        rdObjective p (w k) (r k) - rdObjective p wStar rStar ≤
          (Real.log (Fintype.card (Fin 2)) + δ * ∑ k ∈ Finset.range n, lam k) / n) ∧
      rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar ≤ ε := by
  dsimp only
  have hD_min := minDistortion_hamming2_lt_quarter
  have hD_max := quarter_lt_maxDistortion_hamming2
  have hrd_pos := rateDistortionFn_pos_of_lt_maxDistortion isProbDist_erratumSource hD_min.le hD_max
  obtain ⟨wStar, hwStar, hdistStar, hrd_eq, _⟩ := rateDistortionFn_attained
    isProbDist_erratumSource (InformationTheory.hammingDistortion (Fin 2)) hD_min.le
  let r := cbaRDMarginal isProbDist_erratumSource hD_min hD_max
  let w := cbaRDChannel isProbDist_erratumSource hD_min hD_max
  let lam := cbaRDMultiplier isProbDist_erratumSource hD_min hD_max
  have hC : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hn : 0 < (4 : ℕ) := by decide
  have hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2) :=
    cbaRDMarginal_zero isProbDist_erratumSource hD_min hD_max
  have hlam_nonneg : ∀ k, 0 ≤ lam k := fun k ↦
    (cbaRDMultiplier_pos isProbDist_erratumSource hD_min hD_max k).le
  have hlam_le : ∀ k, lam k ≤ Real.log 3 := fun k ↦
    (cbaRDMarginal_and_multiplier_erratum_hamming hD_min hD_max k).2.le
  have hroot : ∀ k, |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (r k) (lam k)| ≤ 0 := fun k ↦ by
    have h0 : rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
        (cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
        (cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k) = 0 :=
      rdRootFn_rdExactMultiplier_eq_zero isProbDist_erratumSource
        (isProbDist_cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
        (cbaRDMarginal_pos isProbDist_erratumSource hD_min hD_max k) hD_min hD_max
    change |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
      (cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k)| ≤ 0
    rw [h0, abs_zero]
  have hw_eq : ∀ k, w k =
    gibbsChannel (r k) (InformationTheory.hammingDistortion (Fin 2)) (lam k) := fun _ ↦ rfl
  have hr_succ : ∀ k, r (k + 1) = marginalOutput erratumSource (w k) := fun _ ↦ rfl
  have hn_ge : (2 * Real.log (Fintype.card (Fin 2))) / (1 / 2) ≤ (4 : ℕ) := by
    rw [Fintype.card_fin]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num; linarith
  have hδ_le : (0 : ℝ) ≤ (1 / 2) / (2 * Real.log 3) := by positivity
  have hmono : ∀ k < 4 - 1, rdObjective erratumSource (w (4 - 1)) (r (4 - 1)) ≤
      rdObjective erratumSource (w k) (r k) := fun k hk ↦
    lemma3_rd_antitone isProbDist_erratumSource hD_min hD_max (by omega)
  refine ⟨hD_min, hD_max, r, w, lam, wStar, marginalOutput erratumSource wStar,
    hrd_pos, hC, hε, hn, hr0, hlam_nonneg, hlam_le, hroot, hw_eq, hr_succ,
    hwStar, hdistStar, rfl, hrd_eq, hn_ge, hδ_le, hmono, ?_, ?_⟩
  · exact theorem3_rd_inexact_best_bound isProbDist_erratumSource hr0 hlam_nonneg hroot
      hw_eq hr_succ hwStar hdistStar rfl hn
  · exact theorem3_rd_eps_approx isProbDist_erratumSource hr0 hlam_nonneg hlam_le hC hroot
      hw_eq hr_succ hwStar hdistStar rfl hn hε hn_ge hδ_le hmono

/-- Unconditional joint satisfiability witness for `theorem3_rd_end_to_end` and
`theorem3_rd_exact_end_to_end` on the binary Hamming source at $D = 1/4 \in (D_{\min}, D_{\max})$:
$D = 1/4$ avoids every subset-minimum distortion threshold `subsetMinDistortion`, $R(1/4) > 0$,
and both the inexact and exact end-to-end complexity bounds are jointly inhabited. -/
theorem exists_binaryHamming_rd_end_to_end_witness :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let D : ℝ := 1 / 4
    minDistortion p d < D ∧ D < maxDistortion p d ∧
    (∀ (S : Finset (Fin 2)) (hS : S.Nonempty), subsetMinDistortion p d S hS ≠ D) ∧
    0 < rateDistortionFn p d D ∧
    ∃ (C δ₀ K : ℝ) (n : ℕ) (ε δ newtonSteps : ℝ)
      (r : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 2 → Fin 2 → ℝ) (lam : ℕ → ℝ),
      0 < C ∧ 0 < δ₀ ∧ 0 < K ∧ 0 < ε ∧ 0 ≤ δ ∧ 0 ≤ newtonSteps ∧
      (∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2)) ∧
      (∀ k, 0 ≤ lam k) ∧
      (∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ) ∧
      (∀ k, w k = gibbsChannel (r k) d (lam k)) ∧
      (∀ k, r (k + 1) = marginalOutput p (w k)) ∧
      (∃ k < n, rdObjective p (w k) (r k) - rateDistortionFn p d D ≤ ε) ∧
      rdCBAOperationCount (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) n newtonSteps ≤
        K * (((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.log (Fintype.card (Fin 2)) / ε) * (1 + Real.log |Real.log ε|)) := by
  dsimp only
  have hD_min := minDistortion_hamming2_lt_quarter
  have hD_max := quarter_lt_maxDistortion_hamming2
  have hrd_pos := rateDistortionFn_pos_of_lt_maxDistortion isProbDist_erratumSource hD_min.le hD_max
  have hD_sub : ∀ (S : Finset (Fin 2)) (hS : S.Nonempty),
      subsetMinDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2)) S hS ≠
        1 / 4 := by
    intro S hS
    have hcases : S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; ext y; fin_cases y <;> simp [h0, h1]
      · left; ext y; fin_cases y <;> simp [h0, h1]
      · right; left; ext y; fin_cases y <;> simp [h0, h1]
      · exfalso; obtain ⟨y, hy⟩ := hS; fin_cases y <;> contradiction
    rcases hcases with rfl | rfl | rfl
    · rw [subsetMinDistortion_def, Fin.sum_univ_two]
      simp [erratumSource, InformationTheory.hammingDistortion_self,
        InformationTheory.hammingDistortion_of_ne]
    · rw [subsetMinDistortion_def, Fin.sum_univ_two]
      simp [erratumSource, InformationTheory.hammingDistortion_self,
        InformationTheory.hammingDistortion_of_ne]
    · rw [subsetMinDistortion_univ, minDistortion_hamming2]
      norm_num
  have hcardY : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨C, δ₀, K, hC, hδ₀, hK, hmain⟩ :=
    theorem3_rd_end_to_end isProbDist_erratumSource hD_min hD_max hD_sub hcardY
      (cNewton := 1) zero_lt_one
  let ε : ℝ := min (1 / 4) (min (C / 2) (2 * C * δ₀))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let target : ℝ := (2 * Real.log (Fintype.card (Fin 2))) / ε
  have htarget_nn : 0 ≤ target := by
    dsimp [target]
    have hlog_pos : 0 < Real.log (Fintype.card (Fin 2) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_pos (by norm_num)
    positivity
  let n : ℕ := Nat.ceil target
  have hn_ge : (2 * Real.log (Fintype.card (Fin 2))) / ε ≤ (n : ℝ) := Nat.le_ceil target
  have hn_le : (n : ℝ) ≤ (2 * Real.log (Fintype.card (Fin 2))) / ε + 1 :=
    (Nat.ceil_lt_add_one htarget_nn).le
  let r := cbaRDMarginal isProbDist_erratumSource hD_min hD_max
  let w := cbaRDChannel isProbDist_erratumSource hD_min hD_max
  let lam := cbaRDMultiplier isProbDist_erratumSource hD_min hD_max
  have hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2) :=
    cbaRDMarginal_zero isProbDist_erratumSource hD_min hD_max
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦
    (cbaRDMultiplier_pos isProbDist_erratumSource hD_min hD_max k).le
  have hroot : ∀ k, |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (r k) (lam k)| ≤ 0 := fun k ↦ by
    have h0 : rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
        (cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
        (cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k) = 0 :=
      rdRootFn_rdExactMultiplier_eq_zero isProbDist_erratumSource
        (isProbDist_cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
        (cbaRDMarginal_pos isProbDist_erratumSource hD_min hD_max k) hD_min hD_max
    change |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (cbaRDMarginal isProbDist_erratumSource hD_min hD_max k)
      (cbaRDMultiplier isProbDist_erratumSource hD_min hD_max k)| ≤ 0
    rw [h0, abs_zero]
  have hw_eq : ∀ k, w k =
      gibbsChannel (r k) (InformationTheory.hammingDistortion (Fin 2)) (lam k) := fun _ ↦ rfl
  have hr_succ : ∀ k, r (k + 1) = marginalOutput erratumSource (w k) := fun _ ↦ rfl
  have hnewton_le : (0 : ℝ) ≤ 1 * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) := by positivity
  have hres := hmain n ε 0 0 r w lam hε_pos le_rfl hn_ge hn_le le_rfl (by positivity)
    hr0 hlam_nn hroot hw_eq hr_succ le_rfl hnewton_le
  exact ⟨hD_min, hD_max, hD_sub, hrd_pos, C, δ₀, K, n, ε, 0, 0, r, w, lam,
    hC, hδ₀, hK, hε_pos, le_rfl, le_rfl, hr0, hlam_nn, hroot, hw_eq, hr_succ, hres.1, hres.2⟩

private lemma rateDistortionFn_erratum_hamming_zero :
    rateDistortionFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) 0 =
      Real.log 2 := by
  rw [rateDistortionFn_eq_rateDistortion isProbDist_erratumSource,
    InformationTheory.rateDistortion_hamming_fin2_zero_eq,
    InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two,
    isProbDist_erratumSource.toReal_toPMF_apply, isProbDist_erratumSource.toReal_toPMF_apply]
  simp only [erratumSource_zero, erratumSource_one, Real.negMulLog_def]
  have hlog2 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [← Real.log_inv]; norm_num
  linarith

private lemma quarter_lt_log_two : (1 / 4 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma hamming2_sum_mul_sup :
    (∑ x : Fin 2, erratumSource x *
      Finset.univ.sup' Finset.univ_nonempty (InformationTheory.hammingDistortion (Fin 2) x)) =
      1 := by
  rw [Fin.sum_univ_two]
  have h0 : Finset.univ.sup' Finset.univ_nonempty
      (InformationTheory.hammingDistortion (Fin 2) 0) = 1 := by
    refine le_antisymm ?_
      ((InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1)).symm.trans_le
        (Finset.le_sup' (InformationTheory.hammingDistortion (Fin 2) 0) (mem_univ (1 : Fin 2))))
    rw [Finset.sup'_le_iff]
    exact fun y _ ↦ InformationTheory.hammingDistortion_le_one (Fin 2) 0 y
  have h1 : Finset.univ.sup' Finset.univ_nonempty
      (InformationTheory.hammingDistortion (Fin 2) 1) = 1 := by
    refine le_antisymm ?_
      ((InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0)).symm.trans_le
        (Finset.le_sup' (InformationTheory.hammingDistortion (Fin 2) 1) (mem_univ (0 : Fin 2))))
    rw [Finset.sup'_le_iff]
    exact fun y _ ↦ InformationTheory.hammingDistortion_le_one (Fin 2) 1 y
  rw [h0, h1]; norm_num [erratumSource]

private lemma distortionRateFn_erratum_hamming_quarter_pos :
    0 < distortionRateFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4) := by
  obtain ⟨wStar, hwStar, hrateStar, hopt, _⟩ := distortionRateFn_attained
    isProbDist_erratumSource (InformationTheory.hammingDistortion (Fin 2)) (by norm_num : (0 : ℝ) ≤
      1 / 4)
  have hdist_nn :
      0 ≤ distortionRateFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4) :=
    hopt ▸ expectedDistortion_nonneg isProbDist_erratumSource hwStar
      (InformationTheory.hammingDistortion_nonneg (Fin 2))
  refine lt_of_le_of_ne hdist_nn fun h0 ↦ ?_
  have hrd_ge :
      Real.log 2 ≤ rdObjective erratumSource wStar (marginalOutput erratumSource wStar) := by
    rw [← rateDistortionFn_erratum_hamming_zero]
    exact rateDistortionFn_le_of_feasible isProbDist_erratumSource hwStar (by linarith)
  linarith [quarter_lt_log_two]

/-- Unconditional joint satisfiability witness for `theorem4_dr_eps_approx_best`,
`theorem4_dr_eps_approx_final`, and `theorem4_dr_end_to_end` on `erratumSource`
($P_X = (1/2, 1/2)$) with `InformationTheory.hammingDistortion (Fin 2)` at
$R = 1/4 \in (0, R(D_{\min}))$, verifying $0 < D(1/4)$ and using
`InformationTheory.rateDistortion_hamming_fin2_zero_eq` and `rateDistortionFn_eq_rateDistortion`
to establish $R(D_{\min}) = R(0) = \log 2 > 1/4$. -/
theorem exists_binaryHamming_dr_inexact_witness :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 4
    let δ : ℝ := 0
    let newtonSteps : ℝ := 0
    0 < R ∧ R < rateDistortionFn p d (minDistortion p d) ∧
    0 < distortionRateFn p d R ∧
    ∃ (n : ℕ) (r : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 2 → Fin 2 → ℝ) (lam : ℕ → ℝ) (K : ℝ),
      0 < n ∧ 0 < K ∧
      (∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2)) ∧
      (∀ k, 0 < lam k) ∧
      (∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ) ∧
      (∀ k, w k = gibbsChannel (r k) d (lam k)) ∧
      (∀ k, r (k + 1) = marginalOutput p (w k)) ∧
      (∃ k < n, expectedDistortion p (w k) d - distortionRateFn p d R ≤ ε) ∧
      expectedDistortion p (w (n - 1)) d - distortionRateFn p d R ≤ ε ∧
      drCBAOperationCount (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) n newtonSteps ≤
        K * (((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.log (Fintype.card (Fin 2)) / ε) * (1 + Real.log |Real.log ε|)) := by
  dsimp only
  have hR_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hR_max :
      (1 / 4 : ℝ) < rateDistortionFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (minDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2))) := by
    rw [minDistortion_hamming2, rateDistortionFn_erratum_hamming_zero]
    exact quarter_lt_log_two
  have hD_pos := distortionRateFn_erratum_hamming_quarter_pos
  have hd_nonneg := InformationTheory.hammingDistortion_nonneg (Fin 2)
  have hdmax_eq := hamming2_sum_mul_sup
  let C : ℝ := 2 * ((∑ x : Fin 2, erratumSource x *
    Finset.univ.sup' Finset.univ_nonempty
      (InformationTheory.hammingDistortion (Fin 2) x)) / (1 / 4))
  have hC_eq : C = 8 := by dsimp [C]; rw [hdmax_eq]; norm_num
  have hlog2_pos : 0 < Real.log (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]; exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let B : ℝ := (2 * C * Real.log (Fintype.card (Fin 2))) / (1 / 4)
  have hB_pos : 0 < B := by dsimp [B]; rw [hC_eq]; positivity
  let n : ℕ := ⌈B⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hB_pos
  have hn_lb : B ≤ (n : ℝ) := Nat.le_ceil B
  have hn_ub : (n : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one hB_pos.le).le
  let r := fun k : ℕ ↦ cbaDRMarginal erratumSource (InformationTheory.hammingDistortion (Fin 2))
    (1 / 4) isProbDist_erratumSource hR_pos hR_max (k + 1)
  let w := fun k : ℕ ↦ cbaDRChannel erratumSource (InformationTheory.hammingDistortion (Fin 2))
    (1 / 4) isProbDist_erratumSource hR_pos hR_max (k + 1)
  let lam := fun k : ℕ ↦ cbaDRMultiplier erratumSource (InformationTheory.hammingDistortion (Fin 2))
    (1 / 4) isProbDist_erratumSource hR_pos hR_max (k + 1)
  have hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2) :=
    cbaDRMarginal_one erratumSource (InformationTheory.hammingDistortion (Fin 2))
      (1 / 4) isProbDist_erratumSource hR_pos hR_max
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦
    cbaDRMultiplier_pos erratumSource (InformationTheory.hammingDistortion (Fin 2))
      (1 / 4) isProbDist_erratumSource hR_pos hR_max (Nat.le_add_left 1 k)
  have hroot : ∀ k, |drRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
      (1 / 4) (r k) (lam k)| ≤ 0 := fun k ↦ by
    rw [drRootFn_cbaDRMultiplier erratumSource (InformationTheory.hammingDistortion (Fin 2))
      (1 / 4) isProbDist_erratumSource hR_pos hR_max (Nat.le_add_left 1 k), abs_zero]
  have hw_eq : ∀ k, w k =
    gibbsChannel (r k) (InformationTheory.hammingDistortion (Fin 2)) (lam k) := fun _ ↦ rfl
  have hr_succ : ∀ k, r (k + 1) = marginalOutput erratumSource (w k) := fun k ↦
    cbaDRMarginal_succ erratumSource (InformationTheory.hammingDistortion (Fin 2))
      (1 / 4) isProbDist_erratumSource hR_pos hR_max (Nat.le_add_left 1 k)
  have hCδ_le_C :
      (∑ x : Fin 2, erratumSource x * Finset.univ.sup' Finset.univ_nonempty
        (InformationTheory.hammingDistortion (Fin 2) x)) / ((1 / 4 : ℝ) - 0) ≤ C := by
    rw [sub_zero, hdmax_eq, hC_eq]; norm_num
  have hn_ge_Cδ :
      (2 * ((∑ x : Fin 2, erratumSource x * Finset.univ.sup' Finset.univ_nonempty
          (InformationTheory.hammingDistortion (Fin 2) x)) / ((1 / 4 : ℝ) - 0)) *
        Real.log (Fintype.card (Fin 2))) / (1 / 4) ≤ (n : ℝ) := by
    have h1 :
        (2 * ((∑ x : Fin 2, erratumSource x * Finset.univ.sup' Finset.univ_nonempty
            (InformationTheory.hammingDistortion (Fin 2) x)) / ((1 / 4 : ℝ) - 0)) *
          Real.log (Fintype.card (Fin 2))) / (1 / 4) ≤ B := by
      dsimp [B]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCδ_le_C (by norm_num))
          hlog2_pos.le) (by norm_num)
    exact h1.trans hn_lb
  have hδ_le_Cδ : (0 : ℝ) ≤ (1 / 4) / (2 * ((∑ x : Fin 2, erratumSource x *
      Finset.univ.sup' Finset.univ_nonempty
        (InformationTheory.hammingDistortion (Fin 2) x)) / ((1 / 4 : ℝ) - 0))) := by
    rw [sub_zero, hdmax_eq]; norm_num
  have hδ_le_final : (0 : ℝ) ≤ (1 / 4) / (2 * (2 * (n : ℝ) + 1) *
      ((∑ x : Fin 2, erratumSource x * Finset.univ.sup' Finset.univ_nonempty
        (InformationTheory.hammingDistortion (Fin 2) x)) / ((1 / 4 : ℝ) - 0))) := by
    rw [sub_zero, hdmax_eq]; positivity
  have hε_le : (1 / 4 : ℝ) ≤ min (1 / 4) (min (C / 2) (C * (1 / 4))) := by
    rw [hC_eq]; norm_num
  have hδ_le : (0 : ℝ) ≤ (1 / 4) / (2 * C) := by rw [hC_eq]; norm_num
  obtain ⟨K, hK_pos, hend⟩ := theorem4_dr_end_to_end isProbDist_erratumSource hd_nonneg
    hR_pos hR_max (by simp) (by norm_num : (0 : ℝ) < 1)
  have hend_inst := hend n (1 / 4) 0 0 r w lam (by norm_num) hε_le hn_lb hn_ub hδ_le
    hr0 hlam_pos hroot hw_eq hr_succ le_rfl (by positivity)
  refine ⟨hR_pos, hR_max, hD_pos, n, r, w, lam, K, hn_pos, hK_pos, hr0, hlam_pos, hroot,
    hw_eq, hr_succ, ?_, ?_, hend_inst.2⟩
  · exact theorem4_dr_eps_approx_best isProbDist_erratumSource hd_nonneg hR_pos hR_max
      (by norm_num) hr0 hlam_pos hroot hw_eq hr_succ hn_pos (by norm_num) hn_ge_Cδ hδ_le_Cδ
  · exact theorem4_dr_eps_approx_final isProbDist_erratumSource hd_nonneg hR_pos hR_max
      (by norm_num) hr0 hlam_pos hroot hw_eq hr_succ hn_pos (by norm_num) hn_ge_Cδ hδ_le_final

private lemma exp_neg_one_bounds :
    (9 / 25 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 37 / 100 := by
  have hexp_ge : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_le : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpos := Real.exp_pos (1 : ℝ)
  have heq : Real.exp (-1) = 1 / Real.exp 1 := by rw [one_div, Real.exp_neg]
  rw [heq]
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩

private lemma rdRootFn_uniformFin2_hamming_one_bounds :
    0 < rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 1 ∧
    |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 1| ≤ 1 / 5 := by
  rw [rdRootFn_uniformFin2_hamming]
  obtain ⟨ht_gt, ht_lt⟩ := exp_neg_one_bounds
  set t : ℝ := Real.exp (-1)
  have hden_pos : 0 < 1 + t := by linarith
  have hlo : (1 / 4 : ℝ) < t / (1 + t) := (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hhi : t / (1 + t) ≤ 9 / 20 := (div_le_iff₀ hden_pos).mpr (by linarith)
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma drRootFn_uniformFin2_hamming_one_bounds :
    drRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 1 < 0 ∧
    |drRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 1| ≤ 1 / 5 := by
  rw [drRootFn_eq_rdObjective_sub _ _ isProbDist_erratumSource isProbDist_uniformFin2
    (fun _ ↦ by norm_num [uniformFin2]), rdObjective_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, gibbsChannel_uniformFin2_hamming,
    InformationTheory.hammingDistortion_self,
    InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
    InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, Real.exp_zero, mul_one, erratumSource_zero, erratumSource_one, uniformFin2]
  obtain ⟨ht_gt, ht_lt⟩ := exp_neg_one_bounds
  set t : ℝ := Real.exp (-1)
  have ht_pos : 0 < t := Real.exp_pos (-1)
  have hden_pos : 0 < 1 + t := by linarith
  have hlog_div : Real.log (1 / (1 + t)) - Real.log (1 / 2) = Real.log 2 - Real.log (1 + t) := by
    rw [one_div, Real.log_inv, show Real.log (1 / 2 : ℝ) =
      -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  have hlog_tdiv :
      Real.log (t / (1 + t)) - Real.log (1 / 2) = Real.log 2 - Real.log (1 + t) - 1 := by
    rw [Real.log_div ht_pos.ne' hden_pos.ne', Real.log_exp,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  have hval :
      1 / (1 + t) * (1 / 2) * (Real.log (1 / (1 + t)) - Real.log (1 / 2)) +
        t / (1 + t) * (1 / 2) * (Real.log (t / (1 + t)) - Real.log (1 / 2)) +
        (t / (1 + t) * (1 / 2) * (Real.log (t / (1 + t)) - Real.log (1 / 2)) +
          1 / (1 + t) * (1 / 2) * (Real.log (1 / (1 + t)) - Real.log (1 / 2))) - 1 / 4 =
      Real.log 2 - Real.log (1 + t) - t / (1 + t) - 1 / 4 := by
    rw [hlog_div, hlog_tdiv]; field_simp [hden_pos.ne']; ring
  have hlog_ub : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
  have hlog_lb : t / (1 + t) ≤ Real.log (1 + t) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + t)⁻¹)
    rw [Real.log_inv] at h1
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [hden_pos.ne']; ring
    linarith
  have hfrac_gt : (9 / 34 : ℝ) < t / (1 + t) := (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hfrac_lt : t / (1 + t) < 37 / 137 := (div_lt_iff₀ hden_pos).mpr (by linarith)
  have hlog2_lt := Real.log_two_lt_d9
  have hlog2_gt := Real.log_two_gt_d9
  rw [hval]
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Explicit strictly positive tolerance (`0 < δ`) trajectory witness inhabiting both
`theorem3_rd_inexact_best_bound` and `theorem4_dr_inexact_best_bound` on `erratumSource`
($P_X = (1/2, 1/2)$) with `InformationTheory.hammingDistortion (Fin 2)` at $D = 1/4$,
$R = 1/4$, tolerance $\delta = 1/5 \in (0, R)$, constant marginal $r_k = \text{uniformFin2}$, and
perturbed constant multiplier $\lambda_k = 1$ (with strictly nonzero root residuals at every
step). -/
theorem exists_binaryHamming_strict_inexact_witness :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let D : ℝ := 1 / 4
    let R : ℝ := 1 / 4
    let δ : ℝ := 1 / 5
    let n : ℕ := 2
    0 < δ ∧ δ < R ∧
    minDistortion p d < D ∧ D < maxDistortion p d ∧ 0 < rateDistortionFn p d D ∧
    0 < R ∧ R < rateDistortionFn p d (minDistortion p d) ∧ 0 < distortionRateFn p d R ∧
    ∃ (r : ℕ → Fin 2 → ℝ) (w : ℕ → Fin 2 → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (wStarRD : Fin 2 → Fin 2 → ℝ) (rStarRD : Fin 2 → ℝ)
      (wStarDR : Fin 2 → Fin 2 → ℝ) (rStarDR : Fin 2 → ℝ),
      0 < n ∧
      (∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2)) ∧
      (∀ k, 0 < lam k) ∧
      (∀ k, 0 < |rdRootFn p d D (r k) (lam k)| ∧ |rdRootFn p d D (r k) (lam k)| ≤ δ) ∧
      (∀ k, 0 < |drRootFn p d R (r k) (lam k)| ∧ |drRootFn p d R (r k) (lam k)| ≤ δ) ∧
      (∀ k, w k = gibbsChannel (r k) d (lam k)) ∧
      (∀ k, r (k + 1) = marginalOutput p (w k)) ∧
      IsCondChannel wStarRD ∧ expectedDistortion p wStarRD d ≤ D ∧
      rStarRD = marginalOutput p wStarRD ∧
      IsCondChannel wStarDR ∧ rdObjective p wStarDR (marginalOutput p wStarDR) ≤ R ∧
      rStarDR = marginalOutput p wStarDR ∧
      (∃ k < n,
        rdObjective p (w k) (r k) - rdObjective p wStarRD rStarRD ≤
          (Real.log (Fintype.card (Fin 2)) + δ * ∑ k ∈ Finset.range n, lam k) / n) ∧
      (∃ k < n,
        expectedDistortion p (w k) d - expectedDistortion p wStarDR d ≤
          ((∑ x : Fin 2, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
            Real.log (Fintype.card (Fin 2)) / n +
          ((∑ x : Fin 2, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ) := by
  dsimp only
  have hD_min := minDistortion_hamming2_lt_quarter
  have hD_max := quarter_lt_maxDistortion_hamming2
  have hrd_pos := rateDistortionFn_pos_of_lt_maxDistortion isProbDist_erratumSource hD_min.le hD_max
  have hR_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hR_max :
      (1 / 4 : ℝ) < rateDistortionFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (minDistortion erratumSource (InformationTheory.hammingDistortion (Fin 2))) := by
    rw [minDistortion_hamming2, rateDistortionFn_erratum_hamming_zero]
    exact quarter_lt_log_two
  have hdr_pos := distortionRateFn_erratum_hamming_quarter_pos
  obtain ⟨wStarRD, hwStarRD, hdistStarRD, _, _⟩ := rateDistortionFn_attained
    isProbDist_erratumSource (InformationTheory.hammingDistortion (Fin 2)) hD_min.le
  obtain ⟨wStarDR, hwStarDR, hrateStarDR, _, _⟩ := distortionRateFn_attained
    isProbDist_erratumSource (InformationTheory.hammingDistortion (Fin 2)) hR_pos.le
  let r : ℕ → Fin 2 → ℝ := fun _ ↦ uniformFin2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let w : ℕ → Fin 2 → Fin 2 → ℝ :=
    fun k ↦ gibbsChannel (r k) (InformationTheory.hammingDistortion (Fin 2)) (lam k)
  have hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card (Fin 2) := fun y ↦ by
    rw [Fintype.card_fin]; norm_num [r, uniformFin2]
  have hlam_pos : ∀ k, 0 < lam k := fun _ ↦ zero_lt_one
  have hrootRD : ∀ k, 0 < |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (1 / 4) (r k) (lam k)| ∧
      |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (1 / 4) (r k) (lam k)| ≤ 1 / 5 := fun _ ↦
    ⟨abs_pos.mpr rdRootFn_uniformFin2_hamming_one_bounds.1.ne',
      rdRootFn_uniformFin2_hamming_one_bounds.2⟩
  have hrootDR : ∀ k, 0 < |drRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (1 / 4) (r k) (lam k)| ∧
      |drRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2))
        (1 / 4) (r k) (lam k)| ≤ 1 / 5 := fun _ ↦
    ⟨abs_pos.mpr drRootFn_uniformFin2_hamming_one_bounds.1.ne,
      drRootFn_uniformFin2_hamming_one_bounds.2⟩
  have hw_eq : ∀ k, w k =
    gibbsChannel (r k) (InformationTheory.hammingDistortion (Fin 2)) (lam k) := fun _ ↦ rfl
  have hr_succ : ∀ k, r (k + 1) = marginalOutput erratumSource (w k) := fun _ ↦
    (marginalOutput_gibbsChannel_uniformFin2_hamming 1).symm
  have hdmax_pos : 0 < ∑ x : Fin 2, erratumSource x *
      Finset.univ.sup' Finset.univ_nonempty (InformationTheory.hammingDistortion (Fin 2) x) := by
    rw [hamming2_sum_mul_sup]; exact zero_lt_one
  refine ⟨by norm_num, by norm_num, hD_min, hD_max, hrd_pos, hR_pos, hR_max, hdr_pos,
    r, w, lam, wStarRD, marginalOutput erratumSource wStarRD,
    wStarDR, marginalOutput erratumSource wStarDR,
    by decide, hr0, hlam_pos, hrootRD, hrootDR, hw_eq, hr_succ,
    hwStarRD, hdistStarRD, rfl, hwStarDR, hrateStarDR, rfl, ?_, ?_⟩
  · exact theorem3_rd_inexact_best_bound isProbDist_erratumSource hr0 (fun k ↦ (hlam_pos k).le)
      (fun k ↦ (hrootRD k).2) hw_eq hr_succ hwStarRD hdistStarRD rfl (by decide : 0 < 2)
  · exact theorem4_dr_inexact_best_bound isProbDist_erratumSource
      (InformationTheory.hammingDistortion_nonneg (Fin 2)) (by norm_num : (1 / 5 : ℝ) < 1 / 4)
      hdmax_pos hr0 hlam_pos (fun k ↦ (hrootDR k).2) hw_eq hr_succ hwStarDR hrateStarDR rfl
      (by decide : 0 < 2)

end BinaryHammingWitnesses

section SharpnessCounterexamples

/-- Along a $\delta$-inexact CBA RD trajectory ($\delta = 1/2$, $D = 1/4 \in (0, 1/2)$) with
$\lambda_0 = 0$ and $\lambda_1 = 2$, both multipliers satisfy $|G_R(\lambda_k)| \le \delta$ and
the marginal stays `uniformFin2`, yet $f_R(\mathbf{w}^{(0)}, \mathbf{r}^{(0)}) = 0 <
f_R(\mathbf{w}^{(1)}, \mathbf{r}^{(1)})$, so the final iterate strictly exceeds the Cesàro
average. -/
theorem inexact_rd_nonmonotone_counterexample :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let D : ℝ := 1 / 4
    let δ : ℝ := 1 / 2
    let r0 := uniformFin2
    let w0 := gibbsChannel r0 d 0
    let r1 := marginalOutput p w0
    let w1 := gibbsChannel r1 d 2
    minDistortion p d < D ∧ D < maxDistortion p d ∧
    |rdRootFn p d D r0 0| ≤ δ ∧
    |rdRootFn p d D r1 2| ≤ δ ∧
    r1 = r0 ∧
    rdObjective p w0 r0 = 0 ∧
    0 < rdObjective p w1 r1 ∧
    (rdObjective p w0 r0 + rdObjective p w1 r1) / 2 < rdObjective p w1 r1 := by
  dsimp only
  have hD_min := minDistortion_hamming2_lt_quarter
  have hD_max := quarter_lt_maxDistortion_hamming2
  have hw0_eq : ∀ x y : Fin 2,
      gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0 x y = 1 / 2 := by
    intro x y; rw [gibbsChannel_uniformFin2_hamming]; norm_num
  have hr1_eq : marginalOutput erratumSource
      (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0) = uniformFin2 :=
    marginalOutput_gibbsChannel_uniformFin2_hamming 0
  have hG0 : |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      uniformFin2 0| ≤ 1 / 2 := by
    rw [rdRootFn_uniformFin2_hamming, neg_zero, Real.exp_zero]; norm_num
  have hG1 : |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (marginalOutput erratumSource
        (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0)) 2| ≤ 1 / 2 := by
    rw [hr1_eq, rdRootFn_uniformFin2_hamming, abs_le]
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 ≤ Real.exp (-2) / (1 + Real.exp (-2)) := div_nonneg hexp_pos.le (by linarith)
    have hlt : Real.exp (-2) / (1 + Real.exp (-2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    constructor <;> linarith
  have hf0 : rdObjective erratumSource
      (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0) uniformFin2 =
      0 := by
    rw [rdObjective_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hw0_eq, uniformFin2, sub_self, mul_zero, add_zero]
  have hf1_pos : 0 < rdObjective erratumSource
      (gibbsChannel (marginalOutput erratumSource
        (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0))
        (InformationTheory.hammingDistortion (Fin 2)) 2)
      (marginalOutput erratumSource
        (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 0)) := by
    rw [hr1_eq]
    have hw1_cond := isCondChannel_gibbsChannel isProbDist_uniformFin2
      (InformationTheory.hammingDistortion (Fin 2)) 2
    have hkl_pos : 0 < InformationTheory.discreteKLDiv
        (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 2 0)
        uniformFin2 := by
      rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]
      simp only [gibbsChannel_uniformFin2_hamming, uniformFin2,
        InformationTheory.hammingDistortion_self,
        InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, Real.exp_zero, mul_one]
      set t : ℝ := Real.exp (-2)
      have ht_pos : 0 < t := Real.exp_pos (-2)
      have ht_lt : t < 1 / 5 := by
        have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        have hexp2 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hgt5 : (5 : ℝ) < Real.exp 2 := by
          rw [hexp2]
          have hsq : (9 / 4 : ℝ) < Real.exp (1 / 2) ^ 2 := by nlinarith
          nlinarith
        rw [show t = 1 / Real.exp 2 by dsimp [t]; rw [one_div, Real.exp_neg],
          div_lt_iff₀ (Real.exp_pos 2)]
        linarith
      have h1t : (1 + t) ≠ 0 := by linarith
      have hdiv0 : (1 / (1 + t)) / (1 / 2 : ℝ) = 2 / (1 + t) := by field_simp [h1t]
      have hdiv1 : (t / (1 + t)) / (1 / 2 : ℝ) = (2 / (1 + t)) * t := by field_simp [h1t]
      rw [hdiv0, hdiv1, Real.log_mul (div_pos (by norm_num) (by linarith)).ne' ht_pos.ne',
        Real.log_exp (-2)]
      have hlog_inv : Real.log ((1 + t) / 2) ≤ (1 + t) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog_2 : (1 - t) / 2 ≤ Real.log (2 / (1 + t)) := by
        have hinv : Real.log (2 / (1 + t)) = -Real.log ((1 + t) / 2) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hcomb : 1 / (1 + t) * Real.log (2 / (1 + t)) +
          t / (1 + t) * (Real.log (2 / (1 + t)) + -2) =
          Real.log (2 / (1 + t)) - 2 * t / (1 + t) := by
        field_simp [h1t]; ring
      rw [hcomb]
      have hstrict : 2 * t / (1 + t) < (1 - t) / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith
    have hkl1_nn : 0 ≤ InformationTheory.discreteKLDiv
        (gibbsChannel uniformFin2 (InformationTheory.hammingDistortion (Fin 2)) 2 1)
        uniformFin2 :=
      InformationTheory.discreteKLDiv_nonneg (hw1_cond 1).nonneg isProbDist_uniformFin2.nonneg
        (hw1_cond 1).sum_eq_one isProbDist_uniformFin2.sum_eq_one
        (fun y hy0 ↦ by simp [uniformFin2] at hy0)
    rw [rdObjective_eq_sum_discreteKLDiv hw1_cond isProbDist_uniformFin2
      (fun _ y hy0 ↦ by simp [uniformFin2] at hy0), Fin.sum_univ_two]
    norm_num [erratumSource]; linarith
  refine ⟨hD_min, hD_max, hG0, hG1, hr1_eq, hf0, hf1_pos, by linarith⟩

/-- Counterexample showing why the CBA recurrence $\mathbf{r}^{(k+1)} = \mathbf{p}\mathbf{w}^{(k)}$
is essential and $|G_R(\mathbf{r}^{(n)}, \lambda^{(n)})| \le \delta$ alone does not bound
$\lambda^{(n)}$ (`csiam_main.tex`, lines 1067–1103): on `erratumSource` ($P_X = (1/2, 1/2)$) with
`InformationTheory.hammingDistortion (Fin 2)` and $D = 1/4 \in (0, 1/2)$, the sequence
$\mathbf{r}^{(n)} = (1 - e^{-(n+2)}, e^{-(n+2)})$ and $\lambda^{(n)} = n + 2$ satisfies
`IsProbDist (r n)`, `0 < r n y`, `0 < lam n`, and $|G_R(\mathbf{r}^{(n)}, \lambda^{(n)})| \le
\delta$ for every $\delta > 0$ and all sufficiently large $n$, while $\lambda^{(n)} \to +\infty$. -/
theorem rdRootFn_unbounded_lambda_counterexample :
    let p := erratumSource
    let d := InformationTheory.hammingDistortion (Fin 2)
    let D : ℝ := 1 / 4
    let r : ℕ → Fin 2 → ℝ := fun n ↦
      ![1 - Real.exp (-((n : ℝ) + 2)), Real.exp (-((n : ℝ) + 2))]
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    minDistortion p d < D ∧ D < maxDistortion p d ∧
    (∀ n : ℕ, IsProbDist (r n)) ∧
    (∀ n : ℕ, ∀ y : Fin 2, 0 < r n y) ∧
    (∀ n : ℕ, 0 < lam n) ∧
    Filter.Tendsto lam Filter.atTop Filter.atTop ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |rdRootFn p d D (r n) (lam n)| ≤ δ) := by
  dsimp only
  have ha_bounds : ∀ n : ℕ, 0 < Real.exp (-((n : ℝ) + 2)) ∧ Real.exp (-((n : ℝ) + 2)) < 1 :=
    fun n ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hr_pos : ∀ (n : ℕ) (y : Fin 2),
      0 < (![1 - Real.exp (-((n : ℝ) + 2)), Real.exp (-((n : ℝ) + 2))] : Fin 2 → ℝ) y := by
    intro n y; obtain ⟨ha0, ha1⟩ := ha_bounds n
    fin_cases y
    · change 0 < 1 - Real.exp (-((n : ℝ) + 2)); linarith
    · change 0 < Real.exp (-((n : ℝ) + 2)); exact ha0
  have hr_prob : ∀ n : ℕ,
      IsProbDist (![1 - Real.exp (-((n : ℝ) + 2)), Real.exp (-((n : ℝ) + 2))] : Fin 2 → ℝ) :=
    fun n ↦ isProbDist_iff.mpr ⟨fun y ↦ (hr_pos n y).le, by rw [Fin.sum_univ_two]; simp⟩
  have hlam_pos : ∀ n : ℕ, 0 < (n : ℝ) + 2 := fun n ↦ by positivity
  have hlam_tendsto : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨⌈b⌉₊, fun n hn ↦ by linarith [Nat.le_ceil b, Nat.cast_le (α := ℝ).mpr hn]⟩
  refine ⟨minDistortion_hamming2_lt_quarter, quarter_lt_maxDistortion_hamming2,
    hr_prob, hr_pos, hlam_pos, hlam_tendsto, ?_⟩
  intro δ hδ
  refine ⟨⌈2 / δ⌉₊, fun n hn ↦ ?_⟩
  set a : ℝ := Real.exp (-((n : ℝ) + 2))
  obtain ⟨ha0, ha1⟩ := ha_bounds n
  have hquad_ge : (1 / 2 : ℝ) ≤ 1 - a + a ^ 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have htwo_sub_ge : (1 : ℝ) ≤ 2 - a := by linarith
  have hroot_eq : rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (![1 - a, a] : Fin 2 → ℝ) ((n : ℝ) + 2) =
      a ^ 2 / (2 * (1 - a + a ^ 2)) - a / (4 * (2 - a)) := by
    rw [rdRootFn_def, expectedDistortion_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, gibbsChannel_apply,
      InformationTheory.hammingDistortion_self,
      InformationTheory.hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
      InformationTheory.hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    change 0 + erratumSource 0 * (a * a / (1 * (1 - a) + a * a)) +
      (erratumSource 1 * (a * (1 - a) / (a * (1 - a) + 1 * a)) + 0) - 1 / 4 =
      a ^ 2 / (2 * (1 - a + a ^ 2)) - a / (4 * (2 - a))
    have herr : erratumSource 0 = 1 / 2 ∧ erratumSource 1 = 1 / 2 := ⟨rfl, rfl⟩
    rw [herr.1, herr.2]
    have hq_ne : 1 - a + a ^ 2 ≠ 0 := by linarith
    have h2a_ne : 2 - a ≠ 0 := by linarith
    rw [show a * (1 - a) + 1 * a = a * (2 - a) by ring,
      mul_div_mul_left (1 - a) (2 - a) ha0.ne']
    field_simp [hq_ne, h2a_ne]; ring
  have habs_le_2a : |rdRootFn erratumSource (InformationTheory.hammingDistortion (Fin 2)) (1 / 4)
      (![1 - a, a] : Fin 2 → ℝ) ((n : ℝ) + 2)| ≤ 2 * a := by
    rw [hroot_eq]
    have ht1_nn : 0 ≤ a ^ 2 / (2 * (1 - a + a ^ 2)) := by positivity
    have ht2_nn : 0 ≤ a / (4 * (2 - a)) := by positivity
    have ht1_le : a ^ 2 / (2 * (1 - a + a ^ 2)) ≤ a := by
      have h1 := div_le_div_of_nonneg_left (sq_nonneg a) zero_lt_one
        (show (1 : ℝ) ≤ 2 * (1 - a + a ^ 2) by linarith)
      rw [div_one] at h1; nlinarith
    have ht2_le : a / (4 * (2 - a)) ≤ a := by
      have h1 := div_le_div_of_nonneg_left ha0.le zero_lt_one
        (show (1 : ℝ) ≤ 4 * (2 - a) by linarith)
      linarith [show a / 1 = a by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha_le_inv : a ≤ 1 / ((n : ℝ) + 2) := by
    have hexp_ge := Real.add_one_le_exp ((n : ℝ) + 2)
    rw [show a = (Real.exp ((n : ℝ) + 2))⁻¹ by dsimp [a]; rw [Real.exp_neg], one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hinv_le : 2 * (1 / ((n : ℝ) + 2)) ≤ δ := by
    have hmul_le : 2 ≤ δ * ((n : ℝ) + 2) := by
      nlinarith [(div_le_iff₀' hδ).mp (Nat.ceil_le.mp hn)]
    calc 2 * (1 / ((n : ℝ) + 2)) = 2 / ((n : ℝ) + 2) := by ring
      _ ≤ δ := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr hmul_le
  linarith

end SharpnessCounterexamples

end Papers.arxiv_2305_02650

end
