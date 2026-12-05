module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "On generalized Li-Yau inequalities", arXiv:2312.16181,
https://arxiv.org/abs/2312.16181. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2312.16181/README.md. -/

public import Papers.arxiv_2312_16181.HeatDerivatives

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Prod
import Papers.arxiv_2312_16181.Jensen

/-!
# Fourth-Order Li–Yau Inequality for the Heat Equation

This module formalizes the five intermediate integral estimates and the main fourth-order
Li–Yau type inequality (Theorem 2.2) for positive solutions $u(x, t) = (K_t * g)(x)$ of the
heat equation on $\mathbb{R}^n$ from Li-Chang Hung, *On generalized Li-Yau inequalities*
(`arXiv:2312.16181v1`), including the corrected off-diagonal pair-count coefficients
$n(n - 1)$ and the corollaries in dimension $n = 2$ and for $n \ge 2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_16181

open MeasureTheory

/-! ## Finset Sum, Continuity, and Bochner Integral Helpers -/

private theorem continuous_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ y, (∑ i ∈ s, f i y) ∂μ = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem sum_offDiag_univ {n : ℕ} (f : Fin n × Fin n → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f (i, j) := by
  have h1 : (Finset.univ : Finset (Fin n)).offDiag =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun p ↦ p.1 ≠ p.2) := by
    ext p
    simp
  rw [h1, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [ne_comm]

/-! ## Euclidean Coordinate Sums and Off-Diagonal Algebraic Identities -/

private theorem norm_sub_sq_eq_sum_coord_sq {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem norm_sub_pow_four_le_card_mul_sum {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 4 ≤ (n : ℝ) * ∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 4 := by
  have hsq : ‖x - y‖ ^ 4 = (∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 2) ^ 2 := by
    rw [← norm_sub_sq_eq_sum_coord_sq]
    ring
  rw [hsq]
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ (x.ofLp i - y.ofLp i) ^ 2)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  convert hcs using 3 with i
  ring

private theorem sum_offdiag_one (n : ℕ) :
    ∑ _i : Fin n, ∑ _j ∈ Finset.univ.erase _i, (1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hn, Nat.cast_one]

private theorem sum_offdiag_left {n : ℕ} (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, c i =
      ((n : ℝ) - 1) * ∑ i : Fin n, c i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hn, Nat.cast_one, Finset.mul_sum]

private theorem sum_offdiag_right {n : ℕ} (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c j =
      ((n : ℝ) - 1) * ∑ i : Fin n, c i := by
  have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, c j = (∑ j : Fin n, c j) - c i := by
    intro i
    exact Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_offdiag_prod_sub {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t)) =
      4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
        4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 := by
  let c : Fin n → ℝ := fun i ↦ (x.ofLp i - y.ofLp i) ^ 2
  have hexp : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      (c i - 2 * t) * (c j - 2 * t) =
        4 * t ^ 2 * (1 : ℝ) - 2 * t * c i - 2 * t * c j + c i * c j := by
    intro i j _
    ring
  calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (c i - 2 * t) * (c j - 2 * t)
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (4 * t ^ 2 * (1 : ℝ) - 2 * t * c i - 2 * t * c j + c i * c j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hexp i j hj
    _ = 4 * t ^ 2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 : ℝ)) -
          2 * t * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c i) -
          2 * t * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c j) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c i * c j := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 4 * t ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
          2 * t * (((n : ℝ) - 1) * ∑ i : Fin n, c i) -
          2 * t * (((n : ℝ) - 1) * ∑ i : Fin n, c i) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c i * c j := by
        rw [sum_offdiag_one, sum_offdiag_left, sum_offdiag_right]
    _ = 4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
          4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c i * c j := by
        rw [norm_sub_sq_eq_sum_coord_sq]
        ring

private theorem sq_sum_offdiag_le {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) *
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) / (16 * t ^ 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let f : Fin n × Fin n → ℝ := fun p ↦
      (x.ofLp p.1 - y.ofLp p.1) * (x.ofLp p.2 - y.ofLp p.2) / (4 * t ^ 2)
    have hsum_eq :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) =
          ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p :=
      (sum_offDiag_univ f).symm
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n)).offDiag) (f := f)
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hcs
    have hcard : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hle : n ≤ n * n := Nat.le_mul_self n
      rw [Nat.cast_sub hle, Nat.cast_mul]
      ring
    rw [hcard] at hcs
    have hsum_sq :
        (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p ^ 2) =
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) / (16 * t ^ 4) := by
      rw [sum_offDiag_univ (fun p ↦ f p ^ 2), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      ring
    rw [hsum_eq]
    calc (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) - 1) *
            ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p ^ 2 := hcs
      _ = (n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) / (16 * t ^ 4) := by
          rw [hsum_sq]
          ring

/-! ## Integrability Helpers for Moments Against the Normalized Heat Weight -/

private theorem integrable_coord_pow_mul_heatWeight {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ k * heatWeight g x t y := by
  have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x - y‖ ^ (k : ℝ) * heatWeight g x t y‖ :=
    (integrable_mul_heatWeight_of_norm_rpow hg_meas hg_bdd ht x (Nat.cast_nonneg k)).norm
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ k * heatWeight g x t y) := by
    have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ k :=
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow k
    exact hcoord.aestronglyMeasurable.mul
      (integrable_heatWeight hg_meas hg_bdd ht x).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hcoord_le : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord_le k)
    (abs_nonneg (heatWeight g x t y))

private theorem integrable_coord_sq_prod_mul_heatWeight {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y := by
  have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x - y‖ ^ (4 : ℝ) * heatWeight g x t y‖ :=
    (integrable_mul_heatWeight_of_norm_rpow hg_meas hg_bdd ht x (by norm_num)).norm
  have hmeas : AEStronglyMeasurable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y := by
    have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ 2 :=
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow 2
    have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp j - y.ofLp j) ^ 2 :=
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow 2
    exact (hc1.mul hc2).aestronglyMeasurable.mul
      (integrable_heatWeight hg_meas hg_bdd ht x).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  have hci : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
  have hcj : |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
  have hpow4 : (‖x - y‖ ^ 4 : ℝ) = ‖x - y‖ ^ (4 : ℝ) := by norm_num
  have hrhs : |‖x - y‖ ^ (4 : ℝ)| = ‖x - y‖ ^ (4 : ℝ) :=
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  calc |x.ofLp i - y.ofLp i| ^ 2 * |x.ofLp j - y.ofLp j| ^ 2 * |heatWeight g x t y|
      ≤ ‖x - y‖ ^ 2 * ‖x - y‖ ^ 2 * |heatWeight g x t y| := by gcongr
    _ = ‖x - y‖ ^ 4 * |heatWeight g x t y| := by ring
    _ = ‖x - y‖ ^ (4 : ℝ) * |heatWeight g x t y| := by rw [hpow4]
    _ = |‖x - y‖ ^ (4 : ℝ)| * |heatWeight g x t y| := by rw [hrhs]

private theorem integrable_norm_sub_pow_mul_heatWeight {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ k * heatWeight g x t y := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ k * heatWeight g x t y) =
      fun y ↦ ‖x - y‖ ^ (k : ℝ) * heatWeight g x t y := by
    ext y
    rw [Real.rpow_natCast]
  rw [heq]
  exact integrable_mul_heatWeight_of_norm_rpow hg_meas hg_bdd ht x (Nat.cast_nonneg k)

private theorem integrable_sum_offdiag_sq_mul_heatWeight {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) * heatWeight g x t y := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) * heatWeight g x t y) =
      fun y ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) := by
    ext y
    simp only [Finset.sum_mul]
  rw [heq]
  refine integrable_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦ ?_
  exact integrable_coord_sq_prod_mul_heatWeight hg_meas hg_bdd ht x i j

/-! ## Step-by-Step Integral Estimates in Theorem 2.2 -/

/-- Step (1) in the proof of Theorem 2.2: lower bound on the sum of fourth-order diagonal
spatial derivatives divided by `u(x, t)`. -/
theorem sum_fourth_diag_div_ge {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
      partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t) ≥
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_w := integrable_heatWeight hg_meas hM ht x
  have hint_term : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    intro i
    have h2 := integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2
    have h4 := integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 4
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (12 * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y -
          (12 * t / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) +
          (1 / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((hint_w.const_mul _).sub (h2.const_mul _)).add (h4.const_mul _)
  have hint_lhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n,
        ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y :=
    integrable_finset_sum _ fun i _ ↦ hint_term i
  have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have hn2 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 2
    have hn4 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 4
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (12 * (n : ℝ) * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y -
          (12 * t / (16 * t ^ 4)) * (‖x - y‖ ^ 2 * heatWeight g x t y) +
          ((1 / (n : ℝ)) / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((hint_w.const_mul _).sub (hn2.const_mul _)).add (hn4.const_mul _)
  have hlhs_eq :
      (∑ i : Fin n,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n,
            ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
              (16 * t ^ 4)) * heatWeight g x t y := by
    simp_rw [heatRep_deriv4_diag_div hg_meas hM ht _ x]
    exact (integral_finset_sum _ fun i _ ↦ hint_term i).symm
  rw [ge_iff_le, hlhs_eq]
  refine integral_mono hint_rhs hint_lhs fun y ↦ ?_
  have hw : 0 ≤ heatWeight g x t y :=
    heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcs : (1 / (n : ℝ)) * ‖x - y‖ ^ 4 ≤ ∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 4 := by
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    exact norm_sub_pow_four_le_card_mul_sum x y
  have hsum_num :
      (∑ i : Fin n,
        (12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4)) =
        12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 +
          ∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 4 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      norm_sub_sq_eq_sum_coord_sq]
    ring
  have hsum_factor :
      (∑ i : Fin n,
        ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        ((∑ i : Fin n,
          (12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4)) /
          (16 * t ^ 4)) * heatWeight g x t y := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [hsum_factor, hsum_num]
  have hden : 0 < 16 * t ^ 4 := by positivity
  gcongr

/-- Step (2) in the proof of Theorem 2.2: exact integral identity for the sum of off-diagonal
fourth-order spatial derivatives `u_{x_i x_i x_j x_j} / u` (`i ≠ j`), featuring the exact
pair-count factors `4 n (n - 1) t²` and `4 (n - 1) t |x - y|²`. -/
theorem sum_fourth_offdiag_div_eq {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
            4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_w := integrable_heatWeight hg_meas hM ht x
  have hint_ij : ∀ i : Fin n, ∀ j : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    intro i j
    have h2i := integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2
    have h2j := integrable_coord_pow_mul_heatWeight hg_meas hM ht x j 2
    have h4 := integrable_coord_sq_prod_mul_heatWeight hg_meas hM ht x i j
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦
          (1 / (16 * t ^ 4)) *
              ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) -
            (2 * t / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) -
            (2 * t / (16 * t ^ 4)) * ((x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) +
            (4 * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
      ext y
      ring
    rw [heq]
    exact (((h4.const_mul _).sub (h2i.const_mul _)).sub (h2j.const_mul _)).add
      (hint_w.const_mul _)
  have hint_i : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ j ∈ Finset.univ.erase i,
        (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4)) * heatWeight g x t y :=
    fun i ↦ integrable_finset_sum _ fun j _ ↦ hint_ij i j
  have hu_pos : 0 < heatRep g x t :=
    heatRep_pos hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have hrewrite :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∫ y : EuclideanSpace ℝ (Fin n),
            (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
              (16 * t ^ 4)) * heatWeight g x t y := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact (div_eq_iff hu_pos.ne').mpr
      ((div_eq_iff hu_pos.ne').mp (heatRep_deriv4_offdiag_div hg_meas hM ht hij x))
  rw [hrewrite]
  have hpull :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∫ y : EuclideanSpace ℝ (Fin n),
          (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
            (16 * t ^ 4)) * heatWeight g x t y) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
              (16 * t ^ 4)) * heatWeight g x t y := by
    have h1 : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i,
          ∫ y : EuclideanSpace ℝ (Fin n),
            (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
              (16 * t ^ 4)) * heatWeight g x t y) =
          ∫ y : EuclideanSpace ℝ (Fin n),
            ∑ j ∈ Finset.univ.erase i,
              (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
                (16 * t ^ 4)) * heatWeight g x t y :=
      fun i ↦ (integral_finset_sum _ fun j _ ↦ hint_ij i j).symm
    simp_rw [h1]
    exact (integral_finset_sum _ fun i _ ↦ hint_i i).symm
  rw [hpull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  simp_rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [sum_offdiag_prod_sub x y t]

private theorem sq_integral_mul_heatWeight_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfw_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      f y ^ 2 * heatWeight g x t y) :
    (∫ y : EuclideanSpace ℝ (Fin n), f y * heatWeight g x t y) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n), f y ^ 2 * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  exact sq_integral_mul_le_integral_sq_mul
    (heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x)
    (integrable_heatWeight hg_cont.aestronglyMeasurable hM ht x)
    hfw_int
    (integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x)

/-- Step (3) in the proof of Theorem 2.2: upper bound on `(|∇u| / u)^4` via two applications of
Jensen's inequality. -/
theorem grad_div_norm_fourth_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hstep1_i : ∀ i : Fin n,
      (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i
    rw [heatRep_deriv_div hg_meas hM ht i x]
    have h2 := integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2
    have hsq_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        (-((x.ofLp i - y.ofLp i) / (2 * t))) ^ 2 * heatWeight g x t y := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (-((x.ofLp i - y.ofLp i) / (2 * t))) ^ 2 * heatWeight g x t y) =
          fun y ↦ (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
        ext y
        ring
      rw [heq]
      exact h2.const_mul _
    have hj := sq_integral_mul_heatWeight_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x hsq_int
    refine hj.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    dsimp only
    ring
  have hint_coord : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
        fun y ↦ (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2).const_mul _
  have hstep1 :
      gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2 ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    rw [gradNormSq_apply, Finset.sum_div]
    calc (∑ i : Fin n, (partialDeriv i (fun z ↦ heatRep g z t) x) ^ 2 / (heatRep g x t) ^ 2)
        = ∑ i : Fin n, (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
            ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
          Finset.sum_le_sum fun i _ ↦ hstep1_i i
      _ = ∫ y : EuclideanSpace ℝ (Fin n),
            ∑ i : Fin n, ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
          (integral_finset_sum _ fun i _ ↦ hint_coord i).symm
      _ = ∫ y : EuclideanSpace ℝ (Fin n),
            (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← Finset.sum_mul, ← Finset.sum_div, norm_sub_sq_eq_sum_coord_sq]
  have hgrad_nonneg : 0 ≤ gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2 := by
    rw [gradNormSq_apply]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hstep2_sq :
      (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 ≤
        (∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) ^ 2 :=
    pow_le_pow_left₀ hgrad_nonneg hstep1 2
  have hnorm4_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖x - y‖ ^ 2 / (4 * t ^ 2)) ^ 2 * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖x - y‖ ^ 2 / (4 * t ^ 2)) ^ 2 * heatWeight g x t y) =
        fun y ↦ (1 / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 4).const_mul _
  have hj2 := sq_integral_mul_heatWeight_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x hnorm4_int
  refine hstep2_sq.trans (hj2.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
  dsimp only
  ring

/-- Step (4) in the proof of Theorem 2.2: upper bound on `(Δu / u)^2` via Jensen's inequality. -/
theorem laplacian_div_sq_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hw_int : Integrable (heatWeight g x t) := integrable_heatWeight hg_meas hM ht x
  have hint_i : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
        fun y ↦ (-1 / (2 * t)) * heatWeight g x t y +
          (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (hw_int.const_mul _).add
      ((integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2).const_mul _)
  have hlap_eq :
      coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) / (4 * t ^ 2)) * heatWeight g x t y := by
    rw [coordLaplacian_apply, Finset.sum_div]
    simp_rw [heatRep_deriv2_diag_div hg_meas hM ht _ x]
    rw [← integral_finset_sum _ fun i _ ↦ hint_i i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, norm_sub_sq_eq_sum_coord_sq]
    field_simp [ht.ne']
    ring
  have hsq_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) / (4 * t ^ 2)) ^ 2 * heatWeight g x t y := by
    have hn2 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 2
    have hn4 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 4
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) / (4 * t ^ 2)) ^ 2 * heatWeight g x t y) =
        fun y ↦ (1 / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) -
          (4 * (n : ℝ) * t / (16 * t ^ 4)) * (‖x - y‖ ^ 2 * heatWeight g x t y) +
          (4 * (n : ℝ) ^ 2 * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
      ext y
      ring
    rw [heq]
    exact ((hn4.const_mul _).sub (hn2.const_mul _)).add (hw_int.const_mul _)
  rw [hlap_eq]
  have hj := sq_integral_mul_heatWeight_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x hsq_int
  refine hj.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  dsimp only
  ring

/-- Step (5) in the proof of Theorem 2.2: upper bound on `(∑_{i ≠ j} u_{x_i x_j} / u)^2` with
the exact off-diagonal pair-count Cauchy–Schwarz factor `n(n - 1)`. -/
theorem sq_sum_offdiag_second_deriv_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hw_nonneg : ∀ y, 0 ≤ heatWeight g x t y :=
    heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have hw_int : Integrable (heatWeight g x t) := integrable_heatWeight hg_meas hM ht x
  have hint_ij : ∀ i : Fin n, ∀ j : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i j
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖(1 / (4 * t ^ 2)) * (‖x - y‖ ^ (2 : ℝ) * heatWeight g x t y)‖ :=
      ((integrable_mul_heatWeight_of_norm_rpow hg_meas hM ht x (by norm_num)).const_mul _).norm
    have hmeas : AEStronglyMeasurable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i - y.ofLp i :=
        continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j - y.ofLp j :=
        continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      exact ((hc1.mul hc2).div_const (4 * t ^ 2)).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_mul]
    have hci : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    have hcj : |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
    have hden : |4 * t ^ 2| = 4 * t ^ 2 := abs_of_pos (by positivity)
    have hpow2 : (‖x - y‖ ^ 2 : ℝ) = ‖x - y‖ ^ (2 : ℝ) := by norm_num
    rw [hden, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * t ^ 2)),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc |x.ofLp i - y.ofLp i| * |x.ofLp j - y.ofLp j| / (4 * t ^ 2) * |heatWeight g x t y|
        ≤ ‖x - y‖ * ‖x - y‖ / (4 * t ^ 2) * |heatWeight g x t y| := by gcongr
      _ = 1 / (4 * t ^ 2) * (‖x - y‖ ^ 2 * |heatWeight g x t y|) := by ring
      _ = 1 / (4 * t ^ 2) * (‖x - y‖ ^ (2 : ℝ) * |heatWeight g x t y|) := by rw [hpow2]
  have hint_i : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ j ∈ Finset.univ.erase i,
        ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y :=
    fun i ↦ integrable_finset_sum _ fun j _ ↦ hint_ij i j
  have hsum_eq :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
            heatWeight g x t y := by
    have hrewrite :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∫ y : EuclideanSpace ℝ (Fin n),
              ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
                heatWeight g x t y := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact heatRep_deriv2_offdiag_div hg_meas hM ht hij x
    rw [hrewrite]
    have h1 : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i,
          ∫ y : EuclideanSpace ℝ (Fin n),
            ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
              heatWeight g x t y) =
          ∫ y : EuclideanSpace ℝ (Fin n),
            ∑ j ∈ Finset.univ.erase i,
              ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
                heatWeight g x t y :=
      fun i ↦ (integral_finset_sum _ fun j _ ↦ hint_ij i j).symm
    simp_rw [h1]
    rw [← integral_finset_sum _ fun i _ ↦ hint_i i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    simp_rw [← Finset.sum_mul]
  have hint_sq : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) ^ 2 *
        heatWeight g x t y := by
    have hdom := (integrable_sum_offdiag_sq_mul_heatWeight hg_meas hM ht x).const_mul
      ((n : ℝ) * ((n : ℝ) - 1) / (16 * t ^ 4))
    have hmeas : AEStronglyMeasurable fun y : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) ^ 2 *
          heatWeight g x t y := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) ^ 2 := by
        refine (continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦ ?_).pow 2
        have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i - y.ofLp i :=
          continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
        have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j - y.ofLp j :=
          continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        exact (hc1.mul hc2).div_const _
      exact hc.aestronglyMeasurable.mul hw_int.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn_lhs : 0 ≤ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) ^ 2 *
        heatWeight g x t y :=
      mul_nonneg (sq_nonneg _) (hw_nonneg y)
    rw [Real.norm_of_nonneg hnn_lhs]
    have hpt := mul_le_mul_of_nonneg_right (sq_sum_offdiag_le x y t) (hw_nonneg y)
    refine hpt.trans_eq ?_
    ring
  have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 1) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ ((n : ℝ) * ((n : ℝ) - 1) / (16 * t ^ 4)) *
          ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (integrable_sum_offdiag_sq_mul_heatWeight hg_meas hM ht x).const_mul _
  rw [hsum_eq]
  have hj := sq_integral_mul_heatWeight_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x hint_sq
  refine hj.trans (integral_mono hint_sq hint_rhs fun y ↦ ?_)
  exact mul_le_mul_of_nonneg_right (sq_sum_offdiag_le x y t) (hw_nonneg y)

/-! ## Main Theorem 2.2: Fourth-Order Li–Yau Inequality and Corollaries -/

private theorem quadratic_poly_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {k₁ k₂ k₃ k₄ t R O : ℝ} (ht : 0 < t)
    (hk23 : -(1 / (n : ℝ)) < k₂ + k₃)
    (hk14 : -(n : ℝ) * ((n : ℝ) - 1) * k₄ ≤ k₁)
    (hO : 0 ≤ O) :
    ((12 * (n : ℝ) * t ^ 2 - 12 * t * R + (1 / (n : ℝ)) * R ^ 2) +
        k₁ * (4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 - 4 * ((n : ℝ) - 1) * t * R + O) +
        k₂ * R ^ 2 + k₃ * (R - 2 * (n : ℝ) * t) ^ 2 +
        k₄ * ((n : ℝ) * ((n : ℝ) - 1) * O)) / (16 * t ^ 4) ≥
      (3 * (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * k₁ + (n : ℝ) ^ 2 * k₃ -
        (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) ^ 2 /
          (1 + (n : ℝ) * (k₂ + k₃))) * (1 / (4 * t ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set A : ℝ := 1 / (n : ℝ) + k₂ + k₃
  set B : ℝ := -12 - 4 * ((n : ℝ) - 1) * k₁ - 4 * (n : ℝ) * k₃
  set C : ℝ := 12 * (n : ℝ) + 4 * (n : ℝ) * ((n : ℝ) - 1) * k₁ + 4 * (n : ℝ) ^ 2 * k₃
  have hA_pos : 0 < A := by
    dsimp only [A]
    linarith
  have hden_pos : 0 < 1 + (n : ℝ) * (k₂ + k₃) := by
    have hmul : -(1 : ℝ) < (n : ℝ) * (k₂ + k₃) := by
      have h1 := mul_lt_mul_of_pos_left hk23 hn_pos
      have h2 : (n : ℝ) * -(1 / (n : ℝ)) = -1 := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  have hsq_id :
      A * (R + B / (2 * A) * t) ^ 2 + ((4 * A * C - B ^ 2) / (4 * A)) * t ^ 2 =
        A * R ^ 2 + B * t * R + C * t ^ 2 := by
    field_simp [hA_pos.ne']
    ring
  have hcomplete :
      (12 * (n : ℝ) * t ^ 2 - 12 * t * R + (1 / (n : ℝ)) * R ^ 2) +
        k₁ * (4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 - 4 * ((n : ℝ) - 1) * t * R + O) +
        k₂ * R ^ 2 + k₃ * (R - 2 * (n : ℝ) * t) ^ 2 +
        k₄ * ((n : ℝ) * ((n : ℝ) - 1) * O) =
      A * (R + B / (2 * A) * t) ^ 2 + ((4 * A * C - B ^ 2) / (4 * A)) * t ^ 2 +
        (k₁ + (n : ℝ) * ((n : ℝ) - 1) * k₄) * O := by
    rw [hsq_id]
    dsimp only [A, B, C]
    ring
  have h4A : 4 * A = 4 * (1 + (n : ℝ) * (k₂ + k₃)) / (n : ℝ) := by
    dsimp only [A]
    field_simp [hn_pos.ne']
    ring
  have hB : B = -4 * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) := by
    dsimp only [B]
    ring
  have hC : C = 4 * (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) := by
    dsimp only [C]
    ring
  have hdisc :
      ((4 * A * C - B ^ 2) / (4 * A)) * t ^ 2 / (16 * t ^ 4) =
        (3 * (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * k₁ + (n : ℝ) ^ 2 * k₃ -
          (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) ^ 2 /
            (1 + (n : ℝ) * (k₂ + k₃))) * (1 / (4 * t ^ 2)) := by
    rw [h4A, hB, hC]
    field_simp [hn_pos.ne', hden_pos.ne', ht.ne']
    ring
  have hsq_nn : 0 ≤ A * (R + B / (2 * A) * t) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
  have hoff_nn : 0 ≤ (k₁ + (n : ℝ) * ((n : ℝ) - 1) * k₄) * O :=
    mul_nonneg (by linarith) hO
  rw [ge_iff_le, ← hdisc, hcomplete]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Theorem 2.2** (`arXiv:2312.16181v1`): Fourth-order Li–Yau type inequality for positive
heat equation solutions $u(x, t) = (K_t * g)(x)$ on $\mathbb{R}^n$ ($n \ge 1$), stated with the
sharp off-diagonal pair-count coefficient $n(n - 1)$ in the parameter condition and right-hand
side. -/
theorem fourth_order_li_yau_inequality {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t)
    {k₁ k₂ k₃ k₄ : ℝ}
    (hk23 : -(1 / (n : ℝ)) < k₂ + k₃)
    (hk14 : -(n : ℝ) * ((n : ℝ) - 1) * k₄ ≤ k₁)
    (hk2 : k₂ ≤ 0) (hk3 : k₃ ≤ 0) (hk4 : k₄ ≤ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₁ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₂ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 +
      k₃ * (coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 +
      k₄ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ^ 2 ≥
      (3 * (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * k₁ + (n : ℝ) ^ 2 * k₃ -
        (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) ^ 2 /
          (1 + (n : ℝ) * (k₂ + k₃))) * (1 / (4 * t ^ 2)) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hk1_nonneg : 0 ≤ k₁ := by
    have hnn : 0 ≤ -(n : ℝ) * ((n : ℝ) - 1) * k₄ := by
      have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (-k₄) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    exact hnn.trans hk14
  have h1 := sum_fourth_diag_div_ge hn hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h2 := sum_fourth_offdiag_div_eq hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h3 := grad_div_norm_fourth_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h4 := laplacian_div_sq_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h5 := sq_sum_offdiag_second_deriv_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have hcomb_lhs :
      (∫ y : EuclideanSpace ℝ (Fin n),
          ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y) +
        k₁ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) +
        k₂ * (∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₃ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₄ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((n : ℝ) * ((n : ℝ) - 1) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) ≤
      (∑ i : Fin n,
          partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
            (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
        k₁ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
            (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
        k₂ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 +
        k₃ * (coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 +
        k₄ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ^ 2 := by
    have ht1 : _ ≤ _ := h1
    have ht2 : k₁ * _ = k₁ * _ := congrArg (k₁ * ·) h2
    have ht3 := mul_le_mul_of_nonpos_left h3 hk2
    have ht4 := mul_le_mul_of_nonpos_left h4 hk3
    have ht5 := mul_le_mul_of_nonpos_left h5 hk4
    linarith
  have hint_w := integrable_heatWeight hg_meas hM ht x
  have hint_n2 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 2
  have hint_n4 := integrable_norm_sub_pow_mul_heatWeight hg_meas hM ht x 4
  have hint_off := integrable_sum_offdiag_sq_mul_heatWeight hg_meas hM ht x
  have hint1 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (12 * (n : ℝ) * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y -
          (12 * t / (16 * t ^ 4)) * (‖x - y‖ ^ 2 * heatWeight g x t y) +
          ((1 / (n : ℝ)) / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((hint_w.const_mul _).sub (hint_n2.const_mul _)).add (hint_n4.const_mul _)
  have hint2 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
          4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
            4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y -
          (4 * ((n : ℝ) - 1) * t / (16 * t ^ 4)) * (‖x - y‖ ^ 2 * heatWeight g x t y) +
          (1 / (16 * t ^ 4)) *
            ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((hint_w.const_mul _).sub (hint_n2.const_mul _)).add (hint_off.const_mul _)
  have hint3 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (1 / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact hint_n4.const_mul _
  have hint4 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ (1 / (16 * t ^ 4)) * (‖x - y‖ ^ 4 * heatWeight g x t y) -
          (4 * (n : ℝ) * t / (16 * t ^ 4)) * (‖x - y‖ ^ 2 * heatWeight g x t y) +
          (4 * (n : ℝ) ^ 2 * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
      ext y
      ring
    rw [heq]
    exact ((hint_n4.const_mul _).sub (hint_n2.const_mul _)).add (hint_w.const_mul _)
  have hint5 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 1) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦ ((n : ℝ) * ((n : ℝ) - 1) / (16 * t ^ 4)) *
          ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact hint_off.const_mul _
  have hint_total : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y +
        k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
            4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) +
        k₂ * ((‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₃ * (((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₄ * (((n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) :=
    (((hint1.add (hint2.const_mul k₁)).add (hint3.const_mul k₂)).add
      (hint4.const_mul k₃)).add (hint5.const_mul k₄)
  have hsum_int :
      (∫ y : EuclideanSpace ℝ (Fin n),
          ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y) +
        k₁ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) +
        k₂ * (∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₃ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₄ * (∫ y : EuclideanSpace ℝ (Fin n),
          ((n : ℝ) * ((n : ℝ) - 1) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y +
          k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) +
          k₂ * ((‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
          k₃ * (((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) +
          k₄ * (((n : ℝ) * ((n : ℝ) - 1) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y)) := by
    have hint12 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y +
          k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y)) :=
      hint1.add (hint2.const_mul k₁)
    have hint123 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y +
          k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) +
          k₂ * ((‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y)) :=
      hint12.add (hint3.const_mul k₂)
    have hint1234 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
            (16 * t ^ 4)) * heatWeight g x t y +
          k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
              4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
            (16 * t ^ 4)) * heatWeight g x t y) +
          k₂ * ((‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
          k₃ * (((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y)) :=
      hint123.add (hint4.const_mul k₃)
    simp only [← integral_const_mul]
    rw [← integral_add hint1 (hint2.const_mul k₁),
      ← integral_add hint12 (hint3.const_mul k₂),
      ← integral_add hint123 (hint4.const_mul k₃),
      ← integral_add hint1234 (hint5.const_mul k₄)]
  set rhsConst : ℝ :=
    (3 * (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * k₁ + (n : ℝ) ^ 2 * k₃ -
      (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) ^ 2 /
        (1 + (n : ℝ) * (k₂ + k₃))) * (1 / (4 * t ^ 2))
  have hrhs_eq :
      rhsConst = ∫ y : EuclideanSpace ℝ (Fin n), rhsConst * heatWeight g x t y := by
    rw [integral_const_mul,
      integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x, mul_one]
  rw [ge_iff_le]
  refine le_trans ?_ hcomb_lhs
  rw [hsum_int, hrhs_eq]
  refine integral_mono (hint_w.const_mul rhsConst) hint_total fun y ↦ ?_
  have hw : 0 ≤ heatWeight g x t y :=
    heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x y
  have hO_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoly := quadratic_poly_lower_bound hn (R := ‖x - y‖ ^ 2) ht hk23 hk14 hO_nn
  have hfactor :
      ((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * ‖x - y‖ ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y +
        k₁ * (((4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 -
            4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) +
        k₂ * ((‖x - y‖ ^ 4 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₃ * (((‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 / (16 * t ^ 4)) * heatWeight g x t y) +
        k₄ * (((n : ℝ) * ((n : ℝ) - 1) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) /
          (16 * t ^ 4)) * heatWeight g x t y) =
      (((12 * (n : ℝ) * t ^ 2 - 12 * t * ‖x - y‖ ^ 2 + (1 / (n : ℝ)) * (‖x - y‖ ^ 2) ^ 2) +
          k₁ * (4 * (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 - 4 * ((n : ℝ) - 1) * t * ‖x - y‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2) +
          k₂ * (‖x - y‖ ^ 2) ^ 2 + k₃ * (‖x - y‖ ^ 2 - 2 * (n : ℝ) * t) ^ 2 +
          k₄ * ((n : ℝ) * ((n : ℝ) - 1) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2)) / (16 * t ^ 4)) *
        heatWeight g x t y := by
    ring
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hpoly hw

/-- Two-dimensional specialization (`n = 2`) of Theorem 2.2 (`arXiv:2312.16181v1`), where
$n(n - 1) = 2$ and the literal formula in the paper holds without modification. -/
theorem fourth_order_li_yau_inequality_dim_two
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t)
    {k₁ k₂ k₃ k₄ : ℝ}
    (hk23 : -(1 / (2 : ℝ)) < k₂ + k₃)
    (hk14 : -(2 : ℝ) * k₄ ≤ k₁)
    (hk2 : k₂ ≤ 0) (hk3 : k₃ ≤ 0) (hk4 : k₄ ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 2,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₁ * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₂ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 +
      k₃ * (coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 +
      k₄ * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ^ 2 ≥
      (6 + 2 * k₁ + 4 * k₃ -
        2 * (3 + k₁ + 2 * k₃) ^ 2 / (1 + 2 * (k₂ + k₃))) * (1 / (4 * t ^ 2)) := by
  have hmain := fourth_order_li_yau_inequality (by decide : 1 ≤ 2) hg_cont hg_bdd hg_nonneg
    hg_ne ht (by norm_num; exact hk23) (by norm_num; linarith) hk2 hk3 hk4 x
  refine hmain.trans_eq' ?_
  norm_num

/-- For $n \ge 2$ and $k_1 \ge -n(n - 1) k_4$ (which implies $k_1 \ge 0$), the sharp bound of
Theorem 2.2 implies the bound with the paper's literal lower-order coefficient $3 n + k_1 + n^2 k_3$
since $n(n - 1) k_1 \ge k_1$. -/
theorem fourth_order_li_yau_inequality_paper_rhs_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t)
    {k₁ k₂ k₃ k₄ : ℝ}
    (hk23 : -(1 / (n : ℝ)) < k₂ + k₃)
    (hk14 : -(n : ℝ) * ((n : ℝ) - 1) * k₄ ≤ k₁)
    (hk2 : k₂ ≤ 0) (hk3 : k₃ ≤ 0) (hk4 : k₄ ≤ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₁ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z t)))) x / heatRep g x t) +
      k₂ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ^ 2 +
      k₃ * (coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 +
      k₄ * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ^ 2 ≥
      (3 * (n : ℝ) + k₁ + (n : ℝ) ^ 2 * k₃ -
        (n : ℝ) * (3 + ((n : ℝ) - 1) * k₁ + (n : ℝ) * k₃) ^ 2 /
          (1 + (n : ℝ) * (k₂ + k₃))) * (1 / (4 * t ^ 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hmain := fourth_order_li_yau_inequality hn1 hg_cont hg_bdd hg_nonneg hg_ne ht
    hk23 hk14 hk2 hk3 hk4 x
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk1_nn : 0 ≤ k₁ := by
    have hnn : 0 ≤ -(n : ℝ) * ((n : ℝ) - 1) * k₄ := by
      have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (-k₄) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    exact hnn.trans hk14
  have hprod_ge_one : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hk1_le : k₁ ≤ (n : ℝ) * ((n : ℝ) - 1) * k₁ := by
    calc k₁ = 1 * k₁ := (one_mul k₁).symm
      _ ≤ ((n : ℝ) * ((n : ℝ) - 1)) * k₁ := mul_le_mul_of_nonneg_right hprod_ge_one hk1_nn
  have hfac : 0 ≤ 1 / (4 * t ^ 2) := by positivity
  rw [ge_iff_le] at hmain ⊢
  refine le_trans ?_ hmain
  exact mul_le_mul_of_nonneg_right (by linarith) hfac

end Papers.arxiv_2312_16181
