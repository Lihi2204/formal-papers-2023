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
public import Papers.arxiv_2305_02650.ConvergenceRD
public import Papers.arxiv_2305_02650.ConvergenceDR

/-!
# Berger-Agmon Bifurcation Benchmark and Convergence Witnesses

This module formalizes the Berger-Agmon bifurcation source-distortion instance from Chen et al.
(`arXiv:2305.02650v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Berger-Agmon bifurcation source**: the binary source $P_X = (2/5, 3/5)$ with ternary
  reproduction distortion matrix having rows $(1, 0, 3/10)$ and $(0, 1, 3/10)$. We compute
  $D_{\min} = 0$ and $D_{\max} = 3/10$, prove the strict lower bound $2/5 < R(D_{\min})$,
  construct an explicit interior conditional channel witness at target distortion $D = 1/5 \in
  (0, 3/10)$ with strictly positive output marginal and rate at most $2/5$, and verify
  unconditional joint satisfiability and non-degeneracy ($0 < R(1/5)$ and $0 < D(2/5)$) of
  Theorem 1 (`theorem1_rd_convergence_rateDistortionFn` and `theorem1_rd_convergence_infoTheory`)
  at $D = 1/5 \in (D_{\min}, D_{\max})$ and Theorem 2
  (`theorem2_dr_convergence_distortionRateFn` and `theorem2_dr_convergence_infoTheory`) at
  $R = 2/5 \in (0, R(D_{\min}))$.

## Main declarations

- `Papers.arxiv_2305_02650.bergerAgmonSource`,
  `Papers.arxiv_2305_02650.bergerAgmonDistortion`: binary source distribution $(2/5, 3/5)$ and
  three-letter Berger-Agmon distortion matrix.
- `Papers.arxiv_2305_02650.minDistortion_bergerAgmon`,
  `Papers.arxiv_2305_02650.maxDistortion_bergerAgmon`: exact distortion thresholds $D_{\min} = 0$
  and $D_{\max} = 3/10$ for the Berger-Agmon instance.
- `Papers.arxiv_2305_02650.exists_bergerAgmon_linearSegment_feasible`: unconditional interior
  feasibility witness at $D = 1/5 \in (D_{\min}, D_{\max})$ with strictly positive output marginal.
- `Papers.arxiv_2305_02650.rateDistortionFn_bergerAgmon_min_gt`: strict lower bound
  $2/5 < R(D_{\min})$ at $D_{\min} = 0$.
- `Papers.arxiv_2305_02650.exists_bergerAgmon_rd_convergence_witness`,
  `Papers.arxiv_2305_02650.exists_bergerAgmon_dr_convergence_witness`: unconditional joint
  satisfiability and non-degeneracy witnesses for Theorem 1 at $D = 1/5 \in (D_{\min}, D_{\max})$
  and Theorem 2 at $R = 2/5 \in (0, R(D_{\min}))$.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Section 4.2 (`\subsection{Convergence Behaviour Near Bifurcations}`, line 1469):
  `bergerAgmonSource`, `bergerAgmonDistortion`, `minDistortion_bergerAgmon`,
  `maxDistortion_bergerAgmon`, `exists_bergerAgmon_linearSegment_feasible`,
  `rateDistortionFn_bergerAgmon_min_gt`.
- Theorem 1 (`\label{thm: 1}`, line 744): `exists_bergerAgmon_rd_convergence_witness`.
- Theorem 2 (`\label{thm: 2}`, line 783): `exists_bergerAgmon_dr_convergence_witness`.

## Formalization notes

None for the Berger-Agmon benchmark and convergence witnesses formalized in this module; see
`## Formalization Notes` in `Papers/arxiv_2305_02650/README.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory Finset

namespace Papers.arxiv_2305_02650

section BergerAgmon

/-- Binary source probability distribution $P_X = (2/5, 3/5)$ of the Berger-Agmon bifurcation
benchmark. -/
def bergerAgmonSource : Fin 2 → ℝ :=
  ![2 / 5, 3 / 5]

/-- Distortion matrix $d : \mathrm{Fin}\,2 \to \mathrm{Fin}\,3 \to \mathbb{R}$ of the
Berger-Agmon bifurcation benchmark with rows $(1, 0, 3/10)$ and $(0, 1, 3/10)$. -/
def bergerAgmonDistortion : Fin 2 → Fin 3 → ℝ :=
  fun i j ↦ match i, j with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 3 / 10
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 3 / 10

/-- Evaluation of `bergerAgmonSource` at `0`. -/
@[simp]
lemma bergerAgmonSource_zero : bergerAgmonSource 0 = 2 / 5 :=
  rfl

/-- Evaluation of `bergerAgmonSource` at `1`. -/
@[simp]
lemma bergerAgmonSource_one : bergerAgmonSource 1 = 3 / 5 :=
  rfl

/-- `bergerAgmonSource` is a valid probability distribution on `Fin 2`. -/
lemma isProbDist_bergerAgmonSource : IsProbDist bergerAgmonSource := by
  rw [isProbDist_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [bergerAgmonSource]
  · simp [Fin.sum_univ_two]
    norm_num

/-- Every entry of `bergerAgmonDistortion` is nonnegative. -/
lemma bergerAgmonDistortion_nonneg : ∀ x y, 0 ≤ bergerAgmonDistortion x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [bergerAgmonDistortion]

/-- Row-wise minimum distortion for `bergerAgmonDistortion` is `0` on both source symbols. -/
lemma inf_bergerAgmonDistortion_row (x : Fin 2) :
    Finset.univ.inf' Finset.univ_nonempty (bergerAgmonDistortion x) = 0 := by
  refine le_antisymm ?_ ?_
  · fin_cases x
    · exact (Finset.inf'_le (bergerAgmonDistortion 0) (mem_univ (1 : Fin 3))).trans_eq rfl
    · exact (Finset.inf'_le (bergerAgmonDistortion 1) (mem_univ (0 : Fin 3))).trans_eq rfl
  · rw [Finset.le_inf'_iff]
    intro y _
    exact bergerAgmonDistortion_nonneg x y

/-- The minimal achievable expected distortion for `bergerAgmonSource` and
`bergerAgmonDistortion` is $D_{\min} = 0$. -/
theorem minDistortion_bergerAgmon :
    minDistortion bergerAgmonSource bergerAgmonDistortion = 0 := by
  simp [minDistortion_def, inf_bergerAgmonDistortion_row]

/-- Column-wise expected distortion $\sum_x p(x) d(x, y)$ for the Berger-Agmon benchmark. -/
lemma bergerAgmon_col_expected (y : Fin 3) :
    (∑ x : Fin 2, bergerAgmonSource x * bergerAgmonDistortion x y) =
      match y with
      | 0 => 2 / 5
      | 1 => 3 / 5
      | 2 => 3 / 10 := by
  rw [Fin.sum_univ_two]
  fin_cases y <;> norm_num [bergerAgmonSource, bergerAgmonDistortion]

/-- The upper distortion threshold for `bergerAgmonSource` and `bergerAgmonDistortion` is
$D_{\max} = 3/10$. -/
theorem maxDistortion_bergerAgmon :
    maxDistortion bergerAgmonSource bergerAgmonDistortion = 3 / 10 := by
  rw [maxDistortion_def]
  refine le_antisymm ?_ ?_
  · calc Finset.univ.inf' Finset.univ_nonempty
          (fun y : Fin 3 ↦ ∑ x : Fin 2, bergerAgmonSource x * bergerAgmonDistortion x y)
        ≤ ∑ x : Fin 2, bergerAgmonSource x * bergerAgmonDistortion x 2 :=
          Finset.inf'_le _ (mem_univ (2 : Fin 3))
      _ = 3 / 10 := bergerAgmon_col_expected 2
  · rw [Finset.le_inf'_iff]
    intro y _
    rw [bergerAgmon_col_expected y]
    fin_cases y <;> norm_num

/-- Explicit interior conditional channel achieving expected distortion $D = 1/5$ for the
Berger-Agmon bifurcation source. -/
def bergerAgmonWitnessChannel : Fin 2 → Fin 3 → ℝ :=
  fun i j ↦ match i, j with
  | 0, 0 => 1 / 20
  | 0, 1 => 9 / 20
  | 0, 2 => 1 / 2
  | 1, 0 => 9 / 20
  | 1, 1 => 1 / 20
  | 1, 2 => 1 / 2

/-- Output marginal distribution induced by `bergerAgmonSource` and `bergerAgmonWitnessChannel`. -/
def bergerAgmonWitnessMarginal : Fin 3 → ℝ :=
  ![29 / 100, 21 / 100, 1 / 2]

/-- `bergerAgmonWitnessChannel` is a valid row-stochastic conditional channel. -/
lemma isCondChannel_bergerAgmonWitnessChannel : IsCondChannel bergerAgmonWitnessChannel := by
  intro x
  rw [isProbDist_iff]
  refine ⟨?_, ?_⟩
  · intro y
    fin_cases x <;> fin_cases y <;> norm_num [bergerAgmonWitnessChannel]
  · rw [Fin.sum_univ_three]
    fin_cases x <;> norm_num [bergerAgmonWitnessChannel]

/-- `bergerAgmonWitnessChannel` achieves expected distortion $1/5$ under `bergerAgmonSource` and
`bergerAgmonDistortion`. -/
lemma expectedDistortion_bergerAgmonWitnessChannel :
    expectedDistortion bergerAgmonSource bergerAgmonWitnessChannel bergerAgmonDistortion =
      1 / 5 := by
  rw [expectedDistortion_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three]
  norm_num [bergerAgmonSource, bergerAgmonWitnessChannel, bergerAgmonDistortion]

/-- The output marginal of `bergerAgmonWitnessChannel` under `bergerAgmonSource` is
`bergerAgmonWitnessMarginal`. -/
lemma marginalOutput_bergerAgmonWitnessChannel :
    marginalOutput bergerAgmonSource bergerAgmonWitnessChannel = bergerAgmonWitnessMarginal := by
  ext y
  rw [marginalOutput_apply, Fin.sum_univ_two]
  fin_cases y <;>
    norm_num [bergerAgmonSource, bergerAgmonWitnessChannel, bergerAgmonWitnessMarginal]

/-- Every entry of `bergerAgmonWitnessMarginal` is strictly positive. -/
lemma bergerAgmonWitnessMarginal_pos : ∀ y : Fin 3, 0 < bergerAgmonWitnessMarginal y := by
  intro y
  fin_cases y <;> norm_num [bergerAgmonWitnessMarginal]

/-- Upper bound on the operational rate-distortion function $R(1/5)$ for the Berger-Agmon source
witnessed by `bergerAgmonWitnessChannel`. -/
theorem rateDistortionFn_bergerAgmon_le :
    rateDistortionFn bergerAgmonSource bergerAgmonDistortion (1 / 5) ≤
      rdObjective bergerAgmonSource bergerAgmonWitnessChannel bergerAgmonWitnessMarginal := by
  rw [← marginalOutput_bergerAgmonWitnessChannel]
  exact rateDistortionFn_le_of_feasible isProbDist_bergerAgmonSource
    isCondChannel_bergerAgmonWitnessChannel expectedDistortion_bergerAgmonWitnessChannel.le

/-- Joint satisfiability witness on the interior distortion interval $(D_{\min}, D_{\max})$ of
the Berger-Agmon benchmark: at $D = 1/5$, `bergerAgmonWitnessChannel` is a conditional channel
achieving expected distortion $1/5$ with strictly positive output marginal `rStar`. -/
theorem exists_bergerAgmon_linearSegment_feasible :
    ∃ (w : Fin 2 → Fin 3 → ℝ) (rStar : Fin 3 → ℝ),
      IsCondChannel w ∧
      expectedDistortion bergerAgmonSource w bergerAgmonDistortion = 1 / 5 ∧
      marginalOutput bergerAgmonSource w = rStar ∧
      (∀ y : Fin 3, 0 < rStar y) ∧
      minDistortion bergerAgmonSource bergerAgmonDistortion < 1 / 5 ∧
      1 / 5 < maxDistortion bergerAgmonSource bergerAgmonDistortion := by
  refine ⟨bergerAgmonWitnessChannel, bergerAgmonWitnessMarginal,
    isCondChannel_bergerAgmonWitnessChannel, expectedDistortion_bergerAgmonWitnessChannel,
    marginalOutput_bergerAgmonWitnessChannel, bergerAgmonWitnessMarginal_pos, ?_, ?_⟩
  · rw [minDistortion_bergerAgmon]
    norm_num
  · rw [maxDistortion_bergerAgmon]
    norm_num

/-- Strict lower bound $2/5 < R(D_{\min})$ at $D_{\min} = 0$ for the Berger-Agmon source: any
zero-distortion channel must map $0 \mapsto 1$ and $1 \mapsto 0$ deterministically, incurring
rate $(2/5)\log(5/2) + (3/5)\log(5/3) \ge 12/25 > 2/5$. -/
theorem rateDistortionFn_bergerAgmon_min_gt :
    (2 / 5 : ℝ) <
      rateDistortionFn bergerAgmonSource bergerAgmonDistortion
        (minDistortion bergerAgmonSource bergerAgmonDistortion) := by
  rw [minDistortion_bergerAgmon, rateDistortionFn_def]
  have hzero_feas :
      ∃ w : Fin 2 → Fin 3 → ℝ, IsCondChannel w ∧
        w 0 0 = 0 ∧ w 0 1 = 1 ∧ w 0 2 = 0 ∧
        w 1 0 = 1 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
        expectedDistortion bergerAgmonSource w bergerAgmonDistortion ≤ 0 ∧
        (12 / 25 : ℝ) ≤ rdObjective bergerAgmonSource w (marginalOutput bergerAgmonSource w) := by
    let w₀ : Fin 2 → Fin 3 → ℝ := fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0
    have hw₀ : IsCondChannel w₀ := by
      intro x
      rw [isProbDist_iff]
      refine ⟨fun y ↦ ?_, ?_⟩
      · fin_cases x <;> fin_cases y <;> norm_num [w₀]
      · rw [Fin.sum_univ_three]; fin_cases x <;> norm_num [w₀]
    have hdist₀ : expectedDistortion bergerAgmonSource w₀ bergerAgmonDistortion ≤ 0 := by
      rw [expectedDistortion_def, Fin.sum_univ_two]
      simp only [Fin.sum_univ_three]
      norm_num [bergerAgmonSource, bergerAgmonDistortion, w₀]
    have hmarg₀ : marginalOutput bergerAgmonSource w₀ = ![3 / 5, 2 / 5, 0] := by
      ext y
      rw [marginalOutput_apply, Fin.sum_univ_two]
      fin_cases y <;> norm_num [bergerAgmonSource, w₀]
    have hlog52 : (3 / 5 : ℝ) ≤ Real.log (5 / 2) := by
      have h1 : Real.log (2 / 5) ≤ (2 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (5 / 2) = -Real.log (2 / 5) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hlog53 : (2 / 5 : ℝ) ≤ Real.log (5 / 3) := by
      have h1 : Real.log (3 / 5) ≤ (3 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (5 / 3) = -Real.log (3 / 5) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hrate₀ :
        (12 / 25 : ℝ) ≤ rdObjective bergerAgmonSource w₀ (marginalOutput bergerAgmonSource w₀) := by
      rw [rdObjective_def, hmarg₀, Fin.sum_univ_two]
      simp only [Fin.sum_univ_three]
      have hval :
          w₀ 0 0 * bergerAgmonSource 0 *
            (Real.log (w₀ 0 0) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 0)) +
          w₀ 0 1 * bergerAgmonSource 0 *
            (Real.log (w₀ 0 1) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 1)) +
          w₀ 0 2 * bergerAgmonSource 0 *
            (Real.log (w₀ 0 2) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 2)) +
          (w₀ 1 0 * bergerAgmonSource 1 *
            (Real.log (w₀ 1 0) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 0)) +
          w₀ 1 1 * bergerAgmonSource 1 *
            (Real.log (w₀ 1 1) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 1)) +
          w₀ 1 2 * bergerAgmonSource 1 *
            (Real.log (w₀ 1 2) - Real.log ((![3 / 5, 2 / 5, 0] : Fin 3 → ℝ) 2))) =
          (2 / 5 : ℝ) * Real.log (5 / 2) + (3 / 5) * Real.log (5 / 3) := by
        simp only [w₀, bergerAgmonSource, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Real.log_zero, Real.log_one, zero_mul, zero_sub, one_mul]
        have hl25 : -Real.log (2 / 5) = Real.log (5 / 2) := by rw [← Real.log_inv]; norm_num
        have hl35 : -Real.log (3 / 5) = Real.log (5 / 3) := by rw [← Real.log_inv]; norm_num
        rw [hl25, hl35]
        ring
      rw [hval]
      nlinarith
    exact ⟨w₀, hw₀, rfl, rfl, rfl, rfl, rfl, rfl, hdist₀, hrate₀⟩
  obtain ⟨w₀, hw₀, hw₀00, hw₀01, hw₀02, hw₀10, hw₀11, hw₀12, hdist₀, hrate₀⟩ := hzero_feas
  have hne : { v : ℝ | ∃ w : Fin 2 → Fin 3 → ℝ, IsCondChannel w ∧
      expectedDistortion bergerAgmonSource w bergerAgmonDistortion ≤ 0 ∧
      v = rdObjective bergerAgmonSource w (marginalOutput bergerAgmonSource w) }.Nonempty :=
    ⟨rdObjective bergerAgmonSource w₀ (marginalOutput bergerAgmonSource w₀), w₀, hw₀, hdist₀, rfl⟩
  have hle :
      (12 / 25 : ℝ) ≤ sInf { v : ℝ | ∃ w : Fin 2 → Fin 3 → ℝ, IsCondChannel w ∧
        expectedDistortion bergerAgmonSource w bergerAgmonDistortion ≤ 0 ∧
        v = rdObjective bergerAgmonSource w (marginalOutput bergerAgmonSource w) } := by
    refine le_csInf hne ?_
    rintro v ⟨w, hw, hdist, rfl⟩
    rw [expectedDistortion_def, Fin.sum_univ_two] at hdist
    simp only [Fin.sum_univ_three] at hdist
    have hnn : ∀ (x : Fin 2) (y : Fin 3),
        0 ≤ bergerAgmonSource x * w x y * bergerAgmonDistortion x y := fun x y ↦
      mul_nonneg (mul_nonneg (isProbDist_bergerAgmonSource.nonneg x) ((hw x).nonneg y))
        (bergerAgmonDistortion_nonneg x y)
    have ht00 : bergerAgmonSource 0 * w 0 0 * bergerAgmonDistortion 0 0 = 0 := by
      linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 1 0, hnn 1 1, hnn 1 2]
    have ht02 : bergerAgmonSource 0 * w 0 2 * bergerAgmonDistortion 0 2 = 0 := by
      linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 1 0, hnn 1 1, hnn 1 2]
    have ht11 : bergerAgmonSource 1 * w 1 1 * bergerAgmonDistortion 1 1 = 0 := by
      linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 1 0, hnn 1 1, hnn 1 2]
    have ht12 : bergerAgmonSource 1 * w 1 2 * bergerAgmonDistortion 1 2 = 0 := by
      linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 1 0, hnn 1 1, hnn 1 2]
    have hw00 : w 0 0 = 0 := by
      norm_num [bergerAgmonSource, bergerAgmonDistortion] at ht00; exact ht00
    have hw02 : w 0 2 = 0 := by
      norm_num [bergerAgmonSource, bergerAgmonDistortion] at ht02; exact ht02
    have hw11 : w 1 1 = 0 := by
      norm_num [bergerAgmonSource, bergerAgmonDistortion] at ht11; exact ht11
    have hw12 : w 1 2 = 0 := by
      norm_num [bergerAgmonSource, bergerAgmonDistortion] at ht12; exact ht12
    have hw01 : w 0 1 = 1 := by
      have hs := (hw 0).sum_eq_one
      rw [Fin.sum_univ_three] at hs
      linarith
    have hw10 : w 1 0 = 1 := by
      have hs := (hw 1).sum_eq_one
      rw [Fin.sum_univ_three] at hs
      linarith
    have hw_eq : w = w₀ := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [hw00, hw01, hw02, hw10, hw11, hw12, hw₀00, hw₀01, hw₀02, hw₀10, hw₀11, hw₀12]
    rw [hw_eq]
    exact hrate₀
  linarith

/-- The interior Berger-Agmon witness channel satisfies `rdObjective ≤ 2/5`, making it rate-feasible
for the DR problem at $R = 2/5$. -/
lemma rdObjective_bergerAgmonWitnessChannel_le :
    rdObjective bergerAgmonSource bergerAgmonWitnessChannel
      (marginalOutput bergerAgmonSource bergerAgmonWitnessChannel) ≤ 2 / 5 := by
  rw [marginalOutput_bergerAgmonWitnessChannel, rdObjective_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three]
  have hl_5_29 : Real.log ((1 / 20 : ℝ) / (29 / 100)) ≤ -24 / 29 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 20) / (29 / 100) by norm_num)
    linarith
  have hl_15_7 : Real.log ((9 / 20 : ℝ) / (21 / 100)) ≤ 8 / 7 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (9 / 20) / (21 / 100) by norm_num)
    linarith
  have hl_45_29 : Real.log ((9 / 20 : ℝ) / (29 / 100)) ≤ 16 / 29 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (9 / 20) / (29 / 100) by norm_num)
    linarith
  have hl_5_21 : Real.log ((1 / 20 : ℝ) / (21 / 100)) ≤ -16 / 21 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 20) / (21 / 100) by norm_num)
    linarith
  have hm0 : bergerAgmonWitnessMarginal 0 = 29 / 100 := rfl
  have hm1 : bergerAgmonWitnessMarginal 1 = 21 / 100 := rfl
  have hm2 : bergerAgmonWitnessMarginal 2 = 1 / 2 := rfl
  rw [hm0, hm1, hm2]
  have hval :
      bergerAgmonWitnessChannel 0 0 * bergerAgmonSource 0 *
        (Real.log (bergerAgmonWitnessChannel 0 0) - Real.log (29 / 100)) +
      bergerAgmonWitnessChannel 0 1 * bergerAgmonSource 0 *
        (Real.log (bergerAgmonWitnessChannel 0 1) - Real.log (21 / 100)) +
      bergerAgmonWitnessChannel 0 2 * bergerAgmonSource 0 *
        (Real.log (bergerAgmonWitnessChannel 0 2) - Real.log (1 / 2)) +
      (bergerAgmonWitnessChannel 1 0 * bergerAgmonSource 1 *
        (Real.log (bergerAgmonWitnessChannel 1 0) - Real.log (29 / 100)) +
      bergerAgmonWitnessChannel 1 1 * bergerAgmonSource 1 *
        (Real.log (bergerAgmonWitnessChannel 1 1) - Real.log (21 / 100)) +
      bergerAgmonWitnessChannel 1 2 * bergerAgmonSource 1 *
        (Real.log (bergerAgmonWitnessChannel 1 2) - Real.log (1 / 2))) =
      (1 / 50 : ℝ) * Real.log ((1 / 20 : ℝ) / (29 / 100)) +
      (9 / 50) * Real.log ((9 / 20 : ℝ) / (21 / 100)) +
      (27 / 100) * Real.log ((9 / 20 : ℝ) / (29 / 100)) +
      (3 / 100) * Real.log ((1 / 20 : ℝ) / (21 / 100)) := by
    simp only [bergerAgmonWitnessChannel, bergerAgmonSource, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, mul_zero, add_zero]
    rw [← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [hval]
  linarith

/-- Unconditional joint satisfiability witness for `theorem1_rd_convergence_rateDistortionFn`
and `theorem1_rd_convergence_infoTheory` on the Berger-Agmon source at $D = 1/5 \in (D_{\min},
D_{\max})$: $R(1/5) > 0$, every exact CBA RD iterate achieves distortion $1/5$, and
$0 \le f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - R(1/5) \le (\log 3) / n$ for all
$n \ge 1$. -/
theorem exists_bergerAgmon_rd_convergence_witness :
    let p := bergerAgmonSource
    let d := bergerAgmonDistortion
    let D : ℝ := 1 / 5
    ∃ (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d),
      0 < rateDistortionFn p d D ∧
      (∀ n : ℕ,
        expectedDistortion p
          (cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max n) d = D) ∧
      (∀ n : ℕ, 0 < n →
        0 ≤ rdObjective p
              (cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max (n - 1))
              (cbaRDMarginal isProbDist_bergerAgmonSource hD_min hD_max (n - 1)) -
            rateDistortionFn p d D ∧
        rdObjective p
              (cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max (n - 1))
              (cbaRDMarginal isProbDist_bergerAgmonSource hD_min hD_max (n - 1)) -
            rateDistortionFn p d D ≤
          Real.log 3 / n ∧
        0 ≤ rdObjective p
              (cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max (n - 1))
              (cbaRDMarginal isProbDist_bergerAgmonSource hD_min hD_max (n - 1)) -
            InformationTheory.rateDistortion
              isProbDist_bergerAgmonSource.toPMF d D ∧
        rdObjective p
              (cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max (n - 1))
              (cbaRDMarginal isProbDist_bergerAgmonSource hD_min hD_max (n - 1)) -
            InformationTheory.rateDistortion
              isProbDist_bergerAgmonSource.toPMF d D ≤
          Real.log 3 / n) := by
  dsimp only
  have hD_min : minDistortion bergerAgmonSource bergerAgmonDistortion < 1 / 5 := by
    rw [minDistortion_bergerAgmon]
    norm_num
  have hD_max : (1 / 5 : ℝ) < maxDistortion bergerAgmonSource bergerAgmonDistortion := by
    rw [maxDistortion_bergerAgmon]
    norm_num
  have hrd_pos :
      0 < rateDistortionFn bergerAgmonSource bergerAgmonDistortion (1 / 5) :=
    rateDistortionFn_pos_of_lt_maxDistortion isProbDist_bergerAgmonSource hD_min.le hD_max
  refine ⟨hD_min, hD_max, hrd_pos, ?_, ?_⟩
  · intro n
    exact expectedDistortion_cbaRDChannel isProbDist_bergerAgmonSource hD_min hD_max n
  · intro n hn
    have h1 := theorem1_rd_convergence_rateDistortionFn
      isProbDist_bergerAgmonSource hD_min hD_max hn
    have h2 := theorem1_rd_convergence_infoTheory
      isProbDist_bergerAgmonSource hD_min hD_max hn
    have hcard : Real.log (Fintype.card (Fin 3)) / n = Real.log 3 / n := by
      rw [Fintype.card_fin]
      norm_num
    exact ⟨h1.1, hcard ▸ h1.2, h2.1, hcard ▸ h2.2⟩

/-- Unconditional joint satisfiability witness for `theorem2_dr_convergence_distortionRateFn`
and `theorem2_dr_convergence_infoTheory` on the Berger-Agmon source at $R = 2/5 \in (0,
R(D_{\min}))$: $0 < D(2/5) \le 1/5$, every exact CBA DR iterate satisfies
$f_R(\mathbf{w}^{(n)}, \mathbf{r}^{(n)}) = 2/5$, and
$0 \le f_D(\mathbf{w}^{(n)}) - D(2/5) \le (5/2)(\log 3) / n$ for all $n \ge 1$. -/
theorem exists_bergerAgmon_dr_convergence_witness :
    let p := bergerAgmonSource
    let d := bergerAgmonDistortion
    let R : ℝ := 2 / 5
    ∃ (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)),
      0 < distortionRateFn p d R ∧
      distortionRateFn p d R ≤ 1 / 5 ∧
      (∀ n : ℕ, 1 ≤ n →
        rdObjective p (cbaDRChannel p d R isProbDist_bergerAgmonSource hR_pos hR_max n)
          (cbaDRMarginal p d R isProbDist_bergerAgmonSource hR_pos hR_max n) = R) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ expectedDistortion p
              (cbaDRChannel p d R isProbDist_bergerAgmonSource hR_pos hR_max n) d -
            distortionRateFn p d R ∧
        expectedDistortion p
              (cbaDRChannel p d R isProbDist_bergerAgmonSource hR_pos hR_max n) d -
            distortionRateFn p d R ≤
          (5 / 2) * Real.log 3 / n ∧
        0 ≤ expectedDistortion p
              (cbaDRChannel p d R isProbDist_bergerAgmonSource hR_pos hR_max n) d -
            InformationTheory.distortionRateNat
              isProbDist_bergerAgmonSource.toPMF d R ∧
        expectedDistortion p
              (cbaDRChannel p d R isProbDist_bergerAgmonSource hR_pos hR_max n) d -
            InformationTheory.distortionRateNat
              isProbDist_bergerAgmonSource.toPMF d R ≤
          (5 / 2) * Real.log 3 / n) := by
  dsimp only
  have hR_pos : (0 : ℝ) < 2 / 5 := by norm_num
  have hR_max :
      (2 / 5 : ℝ) < rateDistortionFn bergerAgmonSource bergerAgmonDistortion
        (minDistortion bergerAgmonSource bergerAgmonDistortion) :=
    rateDistortionFn_bergerAgmon_min_gt
  have hdr_pos :
      0 < distortionRateFn bergerAgmonSource bergerAgmonDistortion (2 / 5) := by
    by_contra hle
    push Not at hle
    obtain ⟨wStar, hwStar, hrate, hdist, _⟩ :=
      distortionRateFn_attained isProbDist_bergerAgmonSource bergerAgmonDistortion hR_pos.le
    have hdist_le :
        expectedDistortion bergerAgmonSource wStar bergerAgmonDistortion ≤
          minDistortion bergerAgmonSource bergerAgmonDistortion := by
      rw [hdist, minDistortion_bergerAgmon]
      exact hle
    have hrd_le :
        rateDistortionFn bergerAgmonSource bergerAgmonDistortion
            (minDistortion bergerAgmonSource bergerAgmonDistortion) ≤
          rdObjective bergerAgmonSource wStar (marginalOutput bergerAgmonSource wStar) :=
      rateDistortionFn_le_of_feasible isProbDist_bergerAgmonSource hwStar hdist_le
    linarith [rateDistortionFn_bergerAgmon_min_gt]
  have hdmax_eq :
      (∑ x : Fin 2, bergerAgmonSource x *
        Finset.univ.sup' Finset.univ_nonempty (bergerAgmonDistortion x)) = 1 := by
    rw [Fin.sum_univ_two]
    have h0 : Finset.univ.sup' Finset.univ_nonempty (bergerAgmonDistortion 0) = 1 := by
      refine le_antisymm ?_
        ((Finset.le_sup' (bergerAgmonDistortion 0) (mem_univ (0 : Fin 3))).trans_eq rfl)
      rw [Finset.sup'_le_iff]
      intro y _
      fin_cases y <;> norm_num [bergerAgmonDistortion]
    have h1 : Finset.univ.sup' Finset.univ_nonempty (bergerAgmonDistortion 1) = 1 := by
      refine le_antisymm ?_
        ((Finset.le_sup' (bergerAgmonDistortion 1) (mem_univ (1 : Fin 3))).trans_eq rfl)
      rw [Finset.sup'_le_iff]
      intro y _
      fin_cases y <;> norm_num [bergerAgmonDistortion]
    rw [h0, h1]
    norm_num [bergerAgmonSource]
  refine ⟨hR_pos, hR_max, hdr_pos, ?_, ?_, ?_⟩
  · calc distortionRateFn bergerAgmonSource bergerAgmonDistortion (2 / 5)
        ≤ expectedDistortion bergerAgmonSource bergerAgmonWitnessChannel bergerAgmonDistortion :=
          distortionRateFn_le_of_feasible isProbDist_bergerAgmonSource
            bergerAgmonDistortion_nonneg isCondChannel_bergerAgmonWitnessChannel
            rdObjective_bergerAgmonWitnessChannel_le
      _ = 1 / 5 := expectedDistortion_bergerAgmonWitnessChannel
  · intro n hn
    exact rdObjective_cbaDRChannel bergerAgmonSource bergerAgmonDistortion (2 / 5)
      isProbDist_bergerAgmonSource hR_pos hR_max hn
  · intro n hn
    have h1 := theorem2_dr_convergence_distortionRateFn isProbDist_bergerAgmonSource
      bergerAgmonDistortion_nonneg hR_pos hR_max hn
    have h2 := theorem2_dr_convergence_infoTheory isProbDist_bergerAgmonSource
      bergerAgmonDistortion_nonneg hR_pos hR_max hn
    have hbound :
        ((∑ x : Fin 2, bergerAgmonSource x *
            Finset.univ.sup' Finset.univ_nonempty (bergerAgmonDistortion x)) / (2 / 5)) *
          Real.log (Fintype.card (Fin 3)) / n = (5 / 2) * Real.log 3 / n := by
      rw [hdmax_eq, Fintype.card_fin]
      norm_num
    exact ⟨h1.1, hbound ▸ h1.2, h2.1, hbound ▸ h2.2⟩

end BergerAgmon

end Papers.arxiv_2305_02650

end
