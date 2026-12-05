module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Overlaps

import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

/-!
# Repaired Site-Wise Talagrand Basis and Off-Diagonal Orthogonality

This module formalizes the site-wise quenched spin means $b_i = \langle \sigma_i \rangle$ and
$\tilde{b}_i = \langle \sigma_i^2 \rangle$, the repaired Talagrand basis
$\{T_{k, l}, T_k, T, S_k, S\}$, overlap decompositions (`overlap_sub_eq_basis`,
`selfOverlap_sub_eq_basis`), uniform bounds, continuity, quenched centering, and quenched,
annealed, and covariance-form off-diagonal orthogonality (`lem_independence_quenched`,
`lem_independence`, `lem_independence_cov`).

## Main declarations

- **Quenched site moments and Talagrand basis**: `quenchedSiteMean`, `quenchedSiteSqMean`,
  `basisTkl`, `basisTk`, `basisTGen`, `basisSl`, `basisSGen`, `basisEvalGen`,
  `abs_basisTkl_le`, `abs_basisTk_le`, `abs_basisTGen_le`, `abs_basisSl_le`,
  `abs_basisSGen_le`, `abs_basisEvalGen_le`, `continuous_basisEvalGen`.
- **Overlap decompositions and orthogonality**: `overlap_sub_eq_basis`,
  `selfOverlap_sub_eq_basis`, `quenchedExpect_basisTkl`, `quenchedExpect_basisTk`,
  `quenchedExpect_basisSl`, `BasisIdx.isCorrelatedPair`, `lem_independence_quenched`,
  `lem_independence`, `lem_independence_cov`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{def:basis}`, `\label{def:expand}`, `\label{lem:independence}`, lines
    312–334): `quenchedSiteMean`, `quenchedSiteSqMean`, `basisTkl`, `basisTk`, `basisTGen`,
    `basisSl`, `basisSGen`, `overlap_sub_eq_basis`, `selfOverlap_sub_eq_basis`,
    `lem_independence_quenched`, `lem_independence`, `lem_independence_cov`.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 1. Quenched Site Moments and Repaired Talagrand Basis -/

/-- Quenched single-site spin mean $b_i = \langle \sigma_i \rangle$ at fixed disorder `g`. -/
noncomputable def quenchedSiteMean {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) : ℝ :=
  quenchedExpect (N := N) (S := S) (n := 1) β D h g (fun σ ↦ Spin.toReal (σ 0 i))

theorem quenchedSiteMean_def {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) :
    quenchedSiteMean (S := S) β D h g i =
      quenchedExpect (N := N) (S := S) (n := 1) β D h g (fun σ ↦ Spin.toReal (σ 0 i)) := by rfl

/-- Quenched single-site squared-spin mean $\tilde{b}_i = \langle \sigma_i^2 \rangle$ at fixed
disorder `g`. -/
noncomputable def quenchedSiteSqMean {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) : ℝ :=
  quenchedExpect (N := N) (S := S) (n := 1) β D h g (fun σ ↦ (Spin.toReal (σ 0 i)) ^ 2)

theorem quenchedSiteSqMean_def {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) :
    quenchedSiteSqMean (S := S) β D h g i =
      quenchedExpect (N := N) (S := S) (n := 1) β D h g
        (fun σ ↦ (Spin.toReal (σ 0 i)) ^ 2) := by rfl

theorem abs_quenchedSiteMean_le {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) :
    |quenchedSiteMean (S := S) β D h g i| ≤ (S : ℝ) :=
  abs_quenchedExpect_le_of_bdd (S := S) β D h g fun σ ↦ Spin.abs_toReal_le (σ 0 i)

theorem abs_quenchedSiteSqMean_le {N S : ℕ} (β D h : ℝ) (g : Disorder N) (i : Fin N) :
    |quenchedSiteSqMean (S := S) β D h g i| ≤ (S : ℝ) ^ 2 :=
  abs_quenchedExpect_le_of_bdd (S := S) β D h g fun σ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Spin.toReal_sq_le (σ 0 i)

theorem continuous_quenchedSiteMean {N S : ℕ} (β D h : ℝ) (i : Fin N) :
    Continuous (fun g : Disorder N ↦ quenchedSiteMean (S := S) β D h g i) :=
  continuous_quenchedExpect (S := S) β D h _

theorem continuous_quenchedSiteSqMean {N S : ℕ} (β D h : ℝ) (i : Fin N) :
    Continuous (fun g : Disorder N ↦ quenchedSiteSqMean (S := S) β D h g i) :=
  continuous_quenchedExpect (S := S) β D h _

/-- Talagrand basis component $T_{k, l} := \frac{1}{N} \sum_{i=1}^N (\sigma_i^k - b_i)
(\sigma_i^l - b_i)$. -/
noncomputable def basisTkl {N S n : ℕ} (β D h : ℝ) (k l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) : ℝ :=
  (∑ i : Fin N,
      (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
        (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)) / (N : ℝ)

theorem basisTkl_def {N S n : ℕ} (β D h : ℝ) (k l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisTkl β D h k l g σ =
      (∑ i : Fin N,
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)) / (N : ℝ) := by rfl

/-- Talagrand basis component $T_k := \frac{1}{N} \sum_{i=1}^N (\sigma_i^k - b_i) b_i$. -/
noncomputable def basisTk {N S n : ℕ} (β D h : ℝ) (k : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) : ℝ :=
  (∑ i : Fin N,
      (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
        quenchedSiteMean (S := S) β D h g i) / (N : ℝ)

theorem basisTk_def {N S n : ℕ} (β D h : ℝ) (k : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisTk β D h k g σ =
      (∑ i : Fin N,
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            quenchedSiteMean (S := S) β D h g i) / (N : ℝ) := by rfl

/-- Disorder-only Talagrand basis component $T(q) := \frac{1}{N} \sum_{i=1}^N b_i^2 - q$. -/
noncomputable def basisTGen {N S : ℕ} (β D h q : ℝ) (g : Disorder N) : ℝ :=
  (∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2) / (N : ℝ) - q

theorem basisTGen_def {N S : ℕ} (β D h q : ℝ) (g : Disorder N) :
    basisTGen (S := S) β D h q g =
      (∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2) / (N : ℝ) - q := by rfl

/-- Talagrand self-overlap basis component $S_l := \frac{1}{N} \sum_{i=1}^N ((\sigma_i^l)^2 -
\tilde{b}_i)$. -/
noncomputable def basisSl {N S n : ℕ} (β D h : ℝ) (l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) : ℝ :=
  (∑ i : Fin N, ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)) / (N : ℝ)

theorem basisSl_def {N S n : ℕ} (β D h : ℝ) (l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisSl β D h l g σ =
      (∑ i : Fin N, ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)) /
        (N : ℝ) := by rfl

/-- Disorder-only Talagrand self-overlap component
$S(p) := \frac{1}{N} \sum_{i=1}^N \tilde{b}_i - p$. -/
noncomputable def basisSGen {N S : ℕ} (β D h p : ℝ) (g : Disorder N) : ℝ :=
  (∑ i : Fin N, quenchedSiteSqMean (S := S) β D h g i) / (N : ℝ) - p

theorem basisSGen_def {N S : ℕ} (β D h p : ℝ) (g : Disorder N) :
    basisSGen (S := S) β D h p g =
      (∑ i : Fin N, quenchedSiteSqMean (S := S) β D h g i) / (N : ℝ) - p := by rfl

/-- Evaluation of a Talagrand basis element indexed by `BasisIdx n` with target parameters `p`
and `q`. -/
noncomputable def basisEvalGen {N S n : ℕ} (β D h p q : ℝ) (idx : BasisIdx n)
    (g : Disorder N) (σ : Fin n → Config N S) : ℝ :=
  match idx with
  | .tkl pair => basisTkl β D h pair.1.1 pair.1.2 g σ
  | .tk k => basisTk β D h k g σ
  | .t => basisTGen (S := S) β D h q g
  | .sk k => basisSl β D h k g σ
  | .s => basisSGen (S := S) β D h p g

@[simp]
theorem basisEvalGen_tkl {N S n : ℕ} (β D h p q : ℝ) (pair : {p : Fin n × Fin n // p.1 < p.2})
    (g : Disorder N) (σ : Fin n → Config N S) :
    basisEvalGen β D h p q (.tkl pair) g σ = basisTkl β D h pair.1.1 pair.1.2 g σ := by rfl

@[simp]
theorem basisEvalGen_tk {N S n : ℕ} (β D h p q : ℝ) (k : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisEvalGen β D h p q (.tk k) g σ = basisTk β D h k g σ := by rfl

@[simp]
theorem basisEvalGen_t {N S n : ℕ} (β D h p q : ℝ) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisEvalGen β D h p q .t g σ = basisTGen (S := S) β D h q g := by rfl

@[simp]
theorem basisEvalGen_sk {N S n : ℕ} (β D h p q : ℝ) (k : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisEvalGen β D h p q (.sk k) g σ = basisSl β D h k g σ := by rfl

@[simp]
theorem basisEvalGen_s {N S n : ℕ} (β D h p q : ℝ) (g : Disorder N)
    (σ : Fin n → Config N S) :
    basisEvalGen β D h p q .s g σ = basisSGen (S := S) β D h p g := by rfl

/-! ### 2. Overlap Decompositions, Uniform Bounds, and Continuity -/

/-- Repaired overlap decomposition (`\label{def:expand}`):
$R_{k, l} - q = T_{k, l} + T_k + T_l + T(q)$. -/
theorem overlap_sub_eq_basis {N S n : ℕ} (β D h q : ℝ) (k l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    overlap k l σ - q =
      basisTkl β D h k l g σ + basisTk β D h k g σ + basisTk β D h l g σ +
        basisTGen (S := S) β D h q g := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [overlap_def, basisTkl, basisTk, basisTGen]
  · simp only [overlap_def, basisTkl, basisTk, basisTGen]
    have hsum : (∑ i : Fin N, Spin.toReal (σ k i) * Spin.toReal (σ l i)) =
        (∑ i : Fin N,
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)) +
        (∑ i : Fin N,
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            quenchedSiteMean (S := S) β D h g i) +
        (∑ i : Fin N,
          (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i) *
            quenchedSiteMean (S := S) β D h g i) +
        (∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    ring

/-- Repaired self-overlap decomposition (`\label{def:expand}`):
$R_{l, l} - p = S_l + S(p)$. -/
theorem selfOverlap_sub_eq_basis {N S n : ℕ} (β D h p : ℝ) (l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    overlap l l σ - p = basisSl β D h l g σ + basisSGen (S := S) β D h p g := by
  simp only [overlap_def, basisSl, basisSGen]
  have hsum : (∑ i : Fin N, Spin.toReal (σ l i) * Spin.toReal (σ l i)) =
      (∑ i : Fin N, ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)) +
        (∑ i : Fin N, quenchedSiteSqMean (S := S) β D h g i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

theorem abs_basisTkl_le {N S n : ℕ} (β D h : ℝ) (k l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    |basisTkl β D h k l g σ| ≤ 4 * (S : ℝ) ^ 2 := by
  rw [basisTkl]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N, (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
          (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)|
        ≤ ∑ i : Fin N, |(Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, 4 * (S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have h1 : |Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i| ≤ 2 * (S : ℝ) :=
            (abs_sub_le _ 0 _).trans (by
              rw [sub_zero, zero_sub, abs_neg]
              linarith [Spin.abs_toReal_le (σ k i), abs_quenchedSiteMean_le (S := S) β D h g i])
          have h2 : |Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i| ≤ 2 * (S : ℝ) :=
            (abs_sub_le _ 0 _).trans (by
              rw [sub_zero, zero_sub, abs_neg]
              linarith [Spin.abs_toReal_le (σ l i), abs_quenchedSiteMean_le (S := S) β D h g i])
          calc
            |Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i| *
                |Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i|
              ≤ (2 * (S : ℝ)) * (2 * (S : ℝ)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = 4 * (S : ℝ) ^ 2 := by ring
      _ = 4 * (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

theorem abs_basisTk_le {N S n : ℕ} (β D h : ℝ) (k : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    |basisTk β D h k g σ| ≤ 2 * (S : ℝ) ^ 2 := by
  rw [basisTk]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N,
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
            quenchedSiteMean (S := S) β D h g i|
        ≤ ∑ i : Fin N,
            |(Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
              quenchedSiteMean (S := S) β D h g i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, 2 * (S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have h1 : |Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i| ≤ 2 * (S : ℝ) :=
            (abs_sub_le _ 0 _).trans (by
              rw [sub_zero, zero_sub, abs_neg]
              linarith [Spin.abs_toReal_le (σ k i), abs_quenchedSiteMean_le (S := S) β D h g i])
          calc
            |Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i| *
                |quenchedSiteMean (S := S) β D h g i|
              ≤ (2 * (S : ℝ)) * (S : ℝ) :=
                mul_le_mul h1 (abs_quenchedSiteMean_le (S := S) β D h g i)
                  (abs_nonneg _) (by positivity)
            _ = 2 * (S : ℝ) ^ 2 := by ring
      _ = 2 * (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

theorem abs_basisTGen_le {N S : ℕ} (β D h q : ℝ) (g : Disorder N) :
    |basisTGen (S := S) β D h q g| ≤ (S : ℝ) ^ 2 + |q| := by
  rw [basisTGen]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2|
        ≤ ∑ i : Fin N, |(quenchedSiteMean (S := S) β D h g i) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_quenchedSiteMean_le (S := S) β D h g i) 2
      _ = (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

theorem abs_basisSl_le {N S n : ℕ} (β D h : ℝ) (l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    |basisSl β D h l g σ| ≤ 2 * (S : ℝ) ^ 2 := by
  rw [basisSl]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N, ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)|
        ≤ ∑ i : Fin N, |(Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, 2 * (S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (abs_sub_le _ 0 _).trans ?_
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
          linarith [Spin.toReal_sq_le (σ l i), abs_quenchedSiteSqMean_le (S := S) β D h g i]
      _ = 2 * (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

theorem abs_basisSGen_le {N S : ℕ} (β D h p : ℝ) (g : Disorder N) :
    |basisSGen (S := S) β D h p g| ≤ (S : ℝ) ^ 2 + |p| := by
  rw [basisSGen]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N, quenchedSiteSqMean (S := S) β D h g i|
        ≤ ∑ i : Fin N, |quenchedSiteSqMean (S := S) β D h g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (S : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ abs_quenchedSiteSqMean_le (S := S) β D h g i
      _ = (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

theorem abs_basisEvalGen_le {N S n : ℕ} (β D h p q : ℝ) (idx : BasisIdx n) (g : Disorder N)
    (σ : Fin n → Config N S) :
    |basisEvalGen β D h p q idx g σ| ≤ 4 * (S : ℝ) ^ 2 + |p| + |q| := by
  cases idx with
  | tkl pair =>
    exact (abs_basisTkl_le β D h pair.1.1 pair.1.2 g σ).trans (by
      have hp := abs_nonneg p; have hq := abs_nonneg q; linarith)
  | tk k =>
    exact (abs_basisTk_le β D h k g σ).trans (by
      have hs : 0 ≤ (S : ℝ) ^ 2 := sq_nonneg _
      have hp := abs_nonneg p; have hq := abs_nonneg q; linarith)
  | t =>
    exact (abs_basisTGen_le (S := S) β D h q g).trans (by
      have hs : 0 ≤ (S : ℝ) ^ 2 := sq_nonneg _
      have hp := abs_nonneg p; linarith)
  | sk k =>
    exact (abs_basisSl_le β D h k g σ).trans (by
      have hs : 0 ≤ (S : ℝ) ^ 2 := sq_nonneg _
      have hp := abs_nonneg p; have hq := abs_nonneg q; linarith)
  | s =>
    exact (abs_basisSGen_le (S := S) β D h p g).trans (by
      have hs : 0 ≤ (S : ℝ) ^ 2 := sq_nonneg _
      have hq := abs_nonneg q; linarith)

theorem continuous_basisEvalGen {N S n : ℕ} (β D h p q : ℝ) (idx : BasisIdx n)
    (σ : Fin n → Config N S) :
    Continuous (fun g : Disorder N ↦ basisEvalGen β D h p q idx g σ) := by
  cases idx with
  | tkl pair =>
    unfold basisEvalGen basisTkl
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact (continuous_const.sub (continuous_quenchedSiteMean (S := S) β D h i)).mul
      (continuous_const.sub (continuous_quenchedSiteMean (S := S) β D h i))
  | tk k =>
    unfold basisEvalGen basisTk
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact (continuous_const.sub (continuous_quenchedSiteMean (S := S) β D h i)).mul
      (continuous_quenchedSiteMean (S := S) β D h i)
  | t =>
    unfold basisEvalGen basisTGen
    exact (Continuous.div_const
      (continuous_finsetSum _ fun i _ ↦
        (continuous_quenchedSiteMean (S := S) β D h i).pow 2) _).sub
      continuous_const
  | sk k =>
    unfold basisEvalGen basisSl
    exact Continuous.div_const
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.sub (continuous_quenchedSiteSqMean (S := S) β D h i)) _
  | s =>
    unfold basisEvalGen basisSGen
    exact (Continuous.div_const
      (continuous_finsetSum _ fun i _ ↦ continuous_quenchedSiteSqMean (S := S) β D h i) _).sub
      continuous_const

/-! ### 3. Quenched Centering and Off-Diagonal Orthogonality (`lem:independence`) -/

/-- Quenched single-site spin centering $\langle (\sigma_i^k - b_i) \rangle = 0$. -/
theorem quenchedExpect_single_site_sub_mean {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (k : Fin n) (i : Fin N) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) =
      0 := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  have h1 : quenchedExpect β D h g (fun σ : Fin n → Config N S ↦ Spin.toReal (σ k i)) =
      quenchedSiteMean (S := S) β D h g i := by
    rw [quenchedSiteMean_def]
    exact quenchedExpect_reindex β D h g e (fun τ : Fin 1 → Config N S ↦ Spin.toReal (τ 0 i))
  rw [quenchedExpect_sub, quenchedExpect_const, h1, sub_self]

/-- Quenched single-site squared-spin centering $\langle ((\sigma_i^k)^2 - \tilde{b}_i) \rangle
= 0$. -/
theorem quenchedExpect_single_site_sq_sub_mean {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (k : Fin n) (i : Fin N) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          (Spin.toReal (σ k i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) =
      0 := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  have h1 : quenchedExpect β D h g (fun σ : Fin n → Config N S ↦ (Spin.toReal (σ k i)) ^ 2) =
      quenchedSiteSqMean (S := S) β D h g i := by
    rw [quenchedSiteSqMean_def]
    exact quenchedExpect_reindex β D h g e
      (fun τ : Fin 1 → Config N S ↦ (Spin.toReal (τ 0 i)) ^ 2)
  rw [quenchedExpect_sub, quenchedExpect_const, h1, sub_self]

/-- Quenched centering against any observable `Ψ` independent of replica `k`:
$\langle (\sigma_i^k - b_i) \Psi \rangle = 0$. -/
theorem quenchedExpect_single_site_sub_mean_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (k : Fin n) (i : Fin N) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ k, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) =
      0 := by
  classical
  let m := Fintype.card {r : Fin n // r ≠ k}
  let e₁ : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  let ec : Fin m ≃ {r : Fin n // r ≠ k} := (Fintype.equivFin {r : Fin n // r ≠ k}).symm
  let e₂ : Fin m ↪ Fin n :=
    ⟨fun j ↦ (ec j).1, fun a b hab ↦ ec.injective (Subtype.ext hab)⟩
  have hdisj : ∀ a b, e₁ a ≠ e₂ b := by
    intro _ b hab
    exact (ec b).2 hab.symm
  let F₂ : (Fin m → Config N S) → ℝ := fun τ ↦
    Ψ (fun r ↦ if hr : r = k then default else τ (ec.symm ⟨r, hr⟩))
  have hΨeq : ∀ σ : Fin n → Config N S, Ψ σ = F₂ (σ ∘ e₂) := by
    intro σ
    refine hΨ σ _ fun r hr ↦ ?_
    simp only [hr, dite_false]
    change σ r = σ (ec (ec.symm ⟨r, hr⟩)).1
    rw [ec.apply_symm_apply]
  simp_rw [hΨeq]
  have hfact := quenchedExpect_mul_of_disjoint β D h g e₁ e₂ hdisj
    (fun τ : Fin 1 → Config N S ↦
      Spin.toReal (τ 0 i) - quenchedSiteMean (S := S) β D h g i)
    F₂
  have hlhs : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ (e₁ 0) i) - quenchedSiteMean (S := S) β D h g i) * F₂ (σ ∘ e₂)) =
      fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) * F₂ (σ ∘ e₂) := rfl
  rw [← hlhs]
  change quenchedExpect β D h g
      (fun σ : Fin n → Config N S ↦
        (fun τ : Fin 1 → Config N S ↦
            Spin.toReal (τ 0 i) - quenchedSiteMean (S := S) β D h g i)
          (σ ∘ e₁) * F₂ (σ ∘ e₂)) = 0
  rw [hfact, quenchedExpect_single_site_sub_mean, zero_mul]

/-- Quenched squared-spin centering against any observable `Ψ` independent of replica `k`:
$\langle ((\sigma_i^k)^2 - \tilde{b}_i) \Psi \rangle = 0$. -/
theorem quenchedExpect_single_site_sq_sub_mean_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (k : Fin n) (i : Fin N) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ k, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          ((Spin.toReal (σ k i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) * Ψ σ) =
      0 := by
  classical
  let m := Fintype.card {r : Fin n // r ≠ k}
  let e₁ : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  let ec : Fin m ≃ {r : Fin n // r ≠ k} := (Fintype.equivFin {r : Fin n // r ≠ k}).symm
  let e₂ : Fin m ↪ Fin n :=
    ⟨fun j ↦ (ec j).1, fun a b hab ↦ ec.injective (Subtype.ext hab)⟩
  have hdisj : ∀ a b, e₁ a ≠ e₂ b := by
    intro _ b hab
    exact (ec b).2 hab.symm
  let F₂ : (Fin m → Config N S) → ℝ := fun τ ↦
    Ψ (fun r ↦ if hr : r = k then default else τ (ec.symm ⟨r, hr⟩))
  have hΨeq : ∀ σ : Fin n → Config N S, Ψ σ = F₂ (σ ∘ e₂) := by
    intro σ
    refine hΨ σ _ fun r hr ↦ ?_
    simp only [hr, dite_false]
    change σ r = σ (ec (ec.symm ⟨r, hr⟩)).1
    rw [ec.apply_symm_apply]
  simp_rw [hΨeq]
  have hfact := quenchedExpect_mul_of_disjoint β D h g e₁ e₂ hdisj
    (fun τ : Fin 1 → Config N S ↦
      (Spin.toReal (τ 0 i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)
    F₂
  change quenchedExpect β D h g
      (fun σ : Fin n → Config N S ↦
        (fun τ : Fin 1 → Config N S ↦
            (Spin.toReal (τ 0 i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)
          (σ ∘ e₁) * F₂ (σ ∘ e₂)) = 0
  rw [hfact, quenchedExpect_single_site_sq_sub_mean, zero_mul]

/-- Quenched expectation of `basisTkl β D h k l g` vanishes whenever `k ≠ l`. -/
@[simp]
theorem quenchedExpect_basisTkl {N S n : ℕ} (β D h : ℝ) {k l : Fin n} (hkl : k ≠ l)
    (g : Disorder N) :
    quenchedExpect β D h g (basisTkl (S := S) β D h k l g) = 0 := by
  have heq : basisTkl (S := S) β D h k l g =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
          (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)) / (N : ℝ) := rfl
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum, Finset.sum_eq_zero, zero_div]
  intro i _
  exact quenchedExpect_single_site_sub_mean_mul β D h g k i
    (fun σ ↦ Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i)
    (fun σ τ hst ↦ by rw [hst l hkl.symm])

/-- Quenched expectation of `basisTk β D h k g` vanishes identically. -/
@[simp]
theorem quenchedExpect_basisTk {N S n : ℕ} (β D h : ℝ) (k : Fin n) (g : Disorder N) :
    quenchedExpect β D h g (basisTk (S := S) β D h k g) = 0 := by
  have heq : basisTk (S := S) β D h k g =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
          quenchedSiteMean (S := S) β D h g i) / (N : ℝ) := rfl
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum, Finset.sum_eq_zero, zero_div]
  intro i _
  rw [quenchedExpect_mul_const, quenchedExpect_single_site_sub_mean, zero_mul]

/-- Quenched expectation of `basisSl β D h l g` vanishes identically. -/
@[simp]
theorem quenchedExpect_basisSl {N S n : ℕ} (β D h : ℝ) (l : Fin n) (g : Disorder N) :
    quenchedExpect β D h g (basisSl (S := S) β D h l g) = 0 := by
  have heq : basisSl (S := S) β D h l g =
      fun σ ↦ (∑ i : Fin N,
        ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i)) / (N : ℝ) := rfl
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum, Finset.sum_eq_zero, zero_div]
  intro i _
  exact quenchedExpect_single_site_sq_sub_mean β D h g l i

/-- The only unordered pairs of distinct Talagrand basis variables that can be correlated under
the Gibbs measure: $\{T_k, S_k\}$ ($k \in [n]$) and $\{T, S\}$. -/
def BasisIdx.isCorrelatedPair {n : ℕ} (X Y : BasisIdx n) : Prop :=
  (∃ k : Fin n, (X = .tk k ∧ Y = .sk k) ∨ (X = .sk k ∧ Y = .tk k)) ∨
    (X = .t ∧ Y = .s) ∨ (X = .s ∧ Y = .t)

theorem BasisIdx.isCorrelatedPair_def {n : ℕ} (X Y : BasisIdx n) :
    BasisIdx.isCorrelatedPair X Y =
      ((∃ k : Fin n, (X = .tk k ∧ Y = .sk k) ∨ (X = .sk k ∧ Y = .tk k)) ∨
        (X = .t ∧ Y = .s) ∨ (X = .s ∧ Y = .t)) := by rfl

theorem BasisIdx.isCorrelatedPair_symm {n : ℕ} {X Y : BasisIdx n} :
    BasisIdx.isCorrelatedPair X Y ↔ BasisIdx.isCorrelatedPair Y X := by
  unfold BasisIdx.isCorrelatedPair
  constructor <;> rintro (⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl ⟨k, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨k, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨k, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨k, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private lemma quenchedExpect_basisTkl_mul_eq_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {k l : Fin n} (hkl : k ≠ l) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ k, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisTkl β D h k l g σ * Ψ σ) = 0 := by
  have heq : (fun σ : Fin n → Config N S ↦ basisTkl β D h k l g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
          ((Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ)) / (N : ℝ) := by
    ext σ
    rw [basisTkl, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum]
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  exact quenchedExpect_single_site_sub_mean_mul β D h g k i
    (fun σ ↦ (Spin.toReal (σ l i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ)
    (fun σ τ hst ↦ by rw [hst l hkl.symm, hΨ σ τ hst])

private lemma quenchedExpect_basisTk_mul_eq_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (k : Fin n) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ k, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisTk β D h k g σ * Ψ σ) = 0 := by
  have heq : (fun σ : Fin n → Config N S ↦ basisTk β D h k g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ k i) - quenchedSiteMean (S := S) β D h g i) *
          (quenchedSiteMean (S := S) β D h g i * Ψ σ)) / (N : ℝ) := by
    ext σ
    rw [basisTk, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum]
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  exact quenchedExpect_single_site_sub_mean_mul β D h g k i
    (fun σ ↦ quenchedSiteMean (S := S) β D h g i * Ψ σ)
    (fun σ τ hst ↦ by rw [hΨ σ τ hst])

private lemma quenchedExpect_basisSl_mul_eq_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (l : Fin n) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ l, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisSl β D h l g σ * Ψ σ) = 0 := by
  have heq : (fun σ : Fin n → Config N S ↦ basisSl β D h l g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        ((Spin.toReal (σ l i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) * Ψ σ) / (N : ℝ) := by
    ext σ
    rw [basisSl, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq, quenchedExpect_div_const, quenchedExpect_finset_sum]
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  exact quenchedExpect_single_site_sq_sub_mean_mul β D h g l i Ψ hΨ

private lemma basisTkl_eq_basisTkl_of_eq {N S n : ℕ} (β D h : ℝ) (k l : Fin n)
    (g : Disorder N) {σ τ : Fin n → Config N S} (hk : σ k = τ k) (hl : σ l = τ l) :
    basisTkl β D h k l g σ = basisTkl β D h k l g τ := by
  simp only [basisTkl, hk, hl]

private lemma basisTk_eq_basisTk_of_eq {N S n : ℕ} (β D h : ℝ) (k : Fin n)
    (g : Disorder N) {σ τ : Fin n → Config N S} (hk : σ k = τ k) :
    basisTk β D h k g σ = basisTk β D h k g τ := by
  simp only [basisTk, hk]

private lemma basisSl_eq_basisSl_of_eq {N S n : ℕ} (β D h : ℝ) (l : Fin n)
    (g : Disorder N) {σ τ : Fin n → Config N S} (hl : σ l = τ l) :
    basisSl β D h l g σ = basisSl β D h l g τ := by
  simp only [basisSl, hl]

private lemma quenchedExpect_basisTkl_mul_basisEvalGen {N S n : ℕ} (β D h p q : ℝ)
    (g : Disorder N) (pair : {p : Fin n × Fin n // p.1 < p.2}) (Y : BasisIdx n)
    (hne : BasisIdx.tkl pair ≠ Y) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          basisTkl β D h pair.1.1 pair.1.2 g σ * basisEvalGen β D h p q Y g σ) =
      0 := by
  cases Y with
  | tkl pair' =>
    have hpair_ne : pair.1 ≠ pair'.1 := fun h0 ↦ hne (congrArg BasisIdx.tkl (Subtype.ext h0))
    by_cases h1 : pair.1.1 ≠ pair'.1.1 ∧ pair.1.1 ≠ pair'.1.2
    · exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne _
        (fun σ τ hst ↦ basisTkl_eq_basisTkl_of_eq β D h _ _ g (hst _ h1.1.symm) (hst _ h1.2.symm))
    · have h2 : pair.1.2 ≠ pair'.1.1 ∧ pair.1.2 ≠ pair'.1.2 := by
        have hp1 := pair.2
        have hp2 := pair'.2
        rcases eq_or_ne pair.1.1 pair'.1.1 with ha | ha
        · constructor
          · exact ha ▸ hp1.ne'
          · intro hb
            apply hpair_ne
            exact Prod.ext ha hb
        · have hb : pair.1.1 = pair'.1.2 := by
            by_contra hc
            exact h1 ⟨ha, hc⟩
          have h2a : pair.1.2 ≠ pair'.1.1 := by
            have hlt : pair'.1.1 < pair.1.2 := lt_trans hp2 (hb ▸ hp1)
            exact hlt.ne'
          have h2b : pair.1.2 ≠ pair'.1.2 := by
            have hlt : pair'.1.2 < pair.1.2 := hb ▸ hp1
            exact hlt.ne'
          exact ⟨h2a, h2b⟩
      have hcomm : (fun σ : Fin n → Config N S ↦
          basisTkl β D h pair.1.1 pair.1.2 g σ *
            basisEvalGen β D h p q (.tkl pair') g σ) =
          fun σ ↦ basisTkl β D h pair.1.2 pair.1.1 g σ *
            basisEvalGen β D h p q (.tkl pair') g σ := by
        ext σ
        congr 1
        simp only [basisTkl]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne' _
        (fun σ τ hst ↦ basisTkl_eq_basisTkl_of_eq β D h _ _ g (hst _ h2.1.symm) (hst _ h2.2.symm))
  | tk k =>
    simp only [basisEvalGen]
    by_cases hk : pair.1.1 = k
    · have hcomm : (fun σ : Fin n → Config N S ↦
          basisTkl β D h pair.1.1 pair.1.2 g σ * basisTk β D h k g σ) =
          fun σ ↦ basisTkl β D h pair.1.2 pair.1.1 g σ * basisTk β D h k g σ := by
        ext σ
        congr 1
        simp only [basisTkl]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne' _
        (fun σ τ hst ↦ basisTk_eq_basisTk_of_eq β D h k g (hst _ (hk ▸ pair.2.ne)))
    · exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne _
        (fun σ τ hst ↦ basisTk_eq_basisTk_of_eq β D h k g (hst _ (Ne.symm hk)))
  | t =>
    simp only [basisEvalGen]
    rw [quenchedExpect_mul_const, quenchedExpect_basisTkl β D h pair.2.ne, zero_mul]
  | sk k =>
    simp only [basisEvalGen]
    by_cases hk : pair.1.1 = k
    · have hcomm : (fun σ : Fin n → Config N S ↦
          basisTkl β D h pair.1.1 pair.1.2 g σ * basisSl β D h k g σ) =
          fun σ ↦ basisTkl β D h pair.1.2 pair.1.1 g σ * basisSl β D h k g σ := by
        ext σ
        congr 1
        simp only [basisTkl]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne' _
        (fun σ τ hst ↦ basisSl_eq_basisSl_of_eq β D h k g (hst _ (hk ▸ pair.2.ne)))
    · exact quenchedExpect_basisTkl_mul_eq_zero β D h g pair.2.ne _
        (fun σ τ hst ↦ basisSl_eq_basisSl_of_eq β D h k g (hst _ (Ne.symm hk)))
  | s =>
    simp only [basisEvalGen]
    rw [quenchedExpect_mul_const, quenchedExpect_basisTkl β D h pair.2.ne, zero_mul]

/-- Quenched off-diagonal orthogonality of the Talagrand basis (`\label{lem:independence}`,
repaired): for fixed disorder `g` and distinct `X ≠ Y` outside `{T_k, S_k}` and `{T, S}`,
$\langle X Y \rangle = 0$. -/
theorem lem_independence_quenched {N S n : ℕ} (β D h p q : ℝ) (g : Disorder N)
    {X Y : BasisIdx n} (hne : X ≠ Y) (hnc : ¬ BasisIdx.isCorrelatedPair X Y) :
    quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦
          basisEvalGen β D h p q X g σ * basisEvalGen β D h p q Y g σ) =
      0 := by
  cases X with
  | tkl pair =>
    exact quenchedExpect_basisTkl_mul_basisEvalGen β D h p q g pair Y hne
  | tk k =>
    cases Y with
    | tkl pair =>
      simp_rw [mul_comm (basisEvalGen β D h p q (.tk k) g _)]
      exact quenchedExpect_basisTkl_mul_basisEvalGen β D h p q g pair (.tk k) hne.symm
    | tk l =>
      have hkl : k ≠ l := fun h0 ↦ hne (congrArg BasisIdx.tk h0)
      exact quenchedExpect_basisTk_mul_eq_zero β D h g k _
        (fun σ τ hst ↦ basisTk_eq_basisTk_of_eq β D h l g (hst _ hkl.symm))
    | t =>
      simp only [basisEvalGen]
      rw [quenchedExpect_mul_const, quenchedExpect_basisTk, zero_mul]
    | sk l =>
      have hkl : k ≠ l := fun h0 ↦ hnc (Or.inl ⟨k, Or.inl ⟨rfl, congrArg BasisIdx.sk h0.symm⟩⟩)
      exact quenchedExpect_basisTk_mul_eq_zero β D h g k _
        (fun σ τ hst ↦ basisSl_eq_basisSl_of_eq β D h l g (hst _ hkl.symm))
    | s =>
      simp only [basisEvalGen]
      rw [quenchedExpect_mul_const, quenchedExpect_basisTk, zero_mul]
  | t =>
    cases Y with
    | tkl pair =>
      simp_rw [mul_comm (basisEvalGen β D h p q .t g _)]
      exact quenchedExpect_basisTkl_mul_basisEvalGen β D h p q g pair .t hne.symm
    | tk l =>
      simp only [basisEvalGen]
      rw [quenchedExpect_const_mul, quenchedExpect_basisTk, mul_zero]
    | t => exact False.elim (hne rfl)
    | sk l =>
      simp only [basisEvalGen]
      rw [quenchedExpect_const_mul, quenchedExpect_basisSl, mul_zero]
    | s => exact False.elim (hnc (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | sk k =>
    cases Y with
    | tkl pair =>
      simp_rw [mul_comm (basisEvalGen β D h p q (.sk k) g _)]
      exact quenchedExpect_basisTkl_mul_basisEvalGen β D h p q g pair (.sk k) hne.symm
    | tk l =>
      have hkl : k ≠ l := fun h0 ↦ hnc (Or.inl ⟨k, Or.inr ⟨rfl, congrArg BasisIdx.tk h0.symm⟩⟩)
      exact quenchedExpect_basisSl_mul_eq_zero β D h g k _
        (fun σ τ hst ↦ basisTk_eq_basisTk_of_eq β D h l g (hst _ hkl.symm))
    | t =>
      simp only [basisEvalGen]
      rw [quenchedExpect_mul_const, quenchedExpect_basisSl, zero_mul]
    | sk l =>
      have hkl : k ≠ l := fun h0 ↦ hne (congrArg BasisIdx.sk h0)
      exact quenchedExpect_basisSl_mul_eq_zero β D h g k _
        (fun σ τ hst ↦ basisSl_eq_basisSl_of_eq β D h l g (hst _ hkl.symm))
    | s =>
      simp only [basisEvalGen]
      rw [quenchedExpect_mul_const, quenchedExpect_basisSl, zero_mul]
  | s =>
    cases Y with
    | tkl pair =>
      simp_rw [mul_comm (basisEvalGen β D h p q .s g _)]
      exact quenchedExpect_basisTkl_mul_basisEvalGen β D h p q g pair .s hne.symm
    | tk l =>
      simp only [basisEvalGen]
      rw [quenchedExpect_const_mul, quenchedExpect_basisTk, mul_zero]
    | t => exact False.elim (hnc (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | sk l =>
      simp only [basisEvalGen]
      rw [quenchedExpect_const_mul, quenchedExpect_basisSl, mul_zero]
    | s => exact False.elim (hne rfl)

/-- Annealed off-diagonal orthogonality of the Talagrand basis (`\label{lem:independence}`,
repaired): for distinct `X ≠ Y` outside `{T_k, S_k}` and `{T, S}`, $\nu(X Y) = 0$. -/
theorem lem_independence {N S n : ℕ} (β D h p q : ℝ) {X Y : BasisIdx n} (hne : X ≠ Y)
    (hnc : ¬ BasisIdx.isCorrelatedPair X Y) :
    nuDisorderReplica β D h
        (fun g (σ : Fin n → Config N S) ↦
          basisEvalGen β D h p q X g σ * basisEvalGen β D h p q Y g σ) =
      0 := by
  rw [nuDisorderReplica_def]
  simp_rw [lem_independence_quenched β D h p q _ hne hnc, integral_zero]

private lemma quenchedExpect_basisEvalGen_eq_zero_or {N S n : ℕ} (β D h p q : ℝ)
    {X Y : BasisIdx n} (hne : X ≠ Y) (hnc : ¬ BasisIdx.isCorrelatedPair X Y) :
    (∀ g : Disorder N,
        quenchedExpect (N := N) (S := S) (n := n) β D h g (basisEvalGen β D h p q X g) = 0) ∨
      (∀ g : Disorder N,
        quenchedExpect (N := N) (S := S) (n := n) β D h g (basisEvalGen β D h p q Y g) = 0) := by
  cases X with
  | tkl pair =>
    left; intro g; exact quenchedExpect_basisTkl β D h pair.2.ne g
  | tk k =>
    left; intro g; exact quenchedExpect_basisTk β D h k g
  | sk k =>
    left; intro g; exact quenchedExpect_basisSl β D h k g
  | t =>
    cases Y with
    | tkl pair => right; intro g; exact quenchedExpect_basisTkl β D h pair.2.ne g
    | tk l => right; intro g; exact quenchedExpect_basisTk β D h l g
    | sk l => right; intro g; exact quenchedExpect_basisSl β D h l g
    | t => exact False.elim (hne rfl)
    | s => exact False.elim (hnc (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | s =>
    cases Y with
    | tkl pair => right; intro g; exact quenchedExpect_basisTkl β D h pair.2.ne g
    | tk l => right; intro g; exact quenchedExpect_basisTk β D h l g
    | sk l => right; intro g; exact quenchedExpect_basisSl β D h l g
    | t => exact False.elim (hnc (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | s => exact False.elim (hne rfl)

/-- Covariance-form off-diagonal orthogonality under `jointGibbsMeasure`
(`\label{lem:independence}`, repaired): for distinct `X ≠ Y` outside `{T_k, S_k}` and `{T, S}`,
$\mathrm{Cov}(X, Y) = 0$. -/
theorem lem_independence_cov {N S n : ℕ} (β D h p q : ℝ) {X Y : BasisIdx n} (hne : X ≠ Y)
    (hnc : ¬ BasisIdx.isCorrelatedPair X Y) :
    covariance
        (fun z : JointSpace N S n ↦ basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2)
        (fun z : JointSpace N S n ↦ basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2)
        (jointGibbsMeasure N S n β D h) =
      0 := by
  let C : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
  have hX_mem : MemLp
      (fun z : JointSpace N S n ↦ basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2) 2
      (jointGibbsMeasure N S n β D h) :=
    memLp_two_jointGibbsMeasure_of_bdd β D h
      (fun σ ↦ continuous_basisEvalGen β D h p q X σ)
      ⟨C, fun g σ ↦ abs_basisEvalGen_le β D h p q X g σ⟩
  have hY_mem : MemLp
      (fun z : JointSpace N S n ↦ basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2) 2
      (jointGibbsMeasure N S n β D h) :=
    memLp_two_jointGibbsMeasure_of_bdd β D h
      (fun σ ↦ continuous_basisEvalGen β D h p q Y σ)
      ⟨C, fun g σ ↦ abs_basisEvalGen_le β D h p q Y g σ⟩
  rw [covariance_eq_sub hX_mem hY_mem]
  have hXY : (∫ z, basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2 *
        basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2
      ∂(jointGibbsMeasure N S n β D h)) = 0 := by
    rw [integral_jointGibbsMeasure_eq_nuDisorderReplica (N := N) (S := S) (n := n) β D h
      (F := fun g σ ↦ basisEvalGen (N := N) (S := S) β D h p q X g σ *
        basisEvalGen (N := N) (S := S) β D h p q Y g σ)
      (fun σ ↦ (continuous_basisEvalGen (S := S) β D h p q X σ).mul
        (continuous_basisEvalGen (S := S) β D h p q Y σ))
      ⟨C * C, fun g σ ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_basisEvalGen_le β D h p q X g σ)
          (abs_basisEvalGen_le β D h p q Y g σ) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_basisEvalGen_le β D h p q X g σ))⟩]
    exact lem_independence β D h p q hne hnc
  change (∫ z, basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2 *
        basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2
      ∂(jointGibbsMeasure N S n β D h)) -
    (∫ z, basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2 ∂(jointGibbsMeasure N S n β D h)) *
      (∫ z, basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2
        ∂(jointGibbsMeasure N S n β D h)) = 0
  rw [hXY, zero_sub]
  rcases quenchedExpect_basisEvalGen_eq_zero_or (N := N) (S := S) β D h p q hne hnc with
    hX0 | hY0
  · have hX_int : (∫ z, basisEvalGen (N := N) (S := S) β D h p q X z.1 z.2
        ∂(jointGibbsMeasure N S n β D h)) = 0 := by
      rw [integral_jointGibbsMeasure_eq_nuDisorderReplica β D h
        (fun σ ↦ continuous_basisEvalGen β D h p q X σ)
        ⟨C, fun g σ ↦ abs_basisEvalGen_le β D h p q X g σ⟩, nuDisorderReplica_def]
      simp_rw [hX0, integral_zero]
    rw [hX_int, zero_mul, neg_zero]
  · have hY_int : (∫ z, basisEvalGen (N := N) (S := S) β D h p q Y z.1 z.2
        ∂(jointGibbsMeasure N S n β D h)) = 0 := by
      rw [integral_jointGibbsMeasure_eq_nuDisorderReplica β D h
        (fun σ ↦ continuous_basisEvalGen β D h p q Y σ)
        ⟨C, fun g σ ↦ abs_basisEvalGen_le β D h p q Y g σ⟩, nuDisorderReplica_def]
      simp_rw [hY0, integral_zero]
    rw [hY_int, mul_zero, neg_zero]

end Papers.arxiv_2312_15774
