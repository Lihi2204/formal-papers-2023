module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain and Benjamin Ward,
   "Weighted Twisted Inhomogeneous Diophantine Approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210 (published in Nonlinearity, 2024-10-28,
   DOI: https://doi.org/10.1088/1361-6544/ad871b). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (and formalization
   discrepancies documented in README.md#formalization-notes); no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13210.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Real.Irrational

/-!
# Kronecker Criterion and Weighted Multivariate Weyl Equidistribution

Formalization of the Kronecker/transpose criterion and weighted multivariate Weyl
equidistribution lemma in Section 2.2 of Mumtaz Hussain and Benjamin Ward,
*Weighted Twisted Inhomogeneous Diophantine Approximation* (`arXiv:2307.13210`):

1. Kronecker/transpose criterion (`transpose_mulVec_notMem_int_of_approx`,
   `transpose_mulVec_notMem_int_of_denseRange`,
   `transpose_mulVec_notMem_int_of_Icc_subset_closure_fractVec`): if `A q mod 1` is dense in
   `[0, 1]^n` (or `(ℝ / ℤ)^n`), then for every nonzero `k : Fin n → ℤ`, the transposed vector
   `Aᵀ k` does not belong to `ℤ^m`.
2. Weighted integer box `weightedIntBall α N = {q ∈ ℤ^m : |q|_α ≤ N}` (`weightedIntBall`,
   `mem_weightedIntBall_iff`, `card_weightedIntBall_eq_prod`) and its asymptotic lattice count
   `#(weightedIntBall α N) / (2^m * N^m) → 1` (`tendsto_card_weightedIntBall_div_two_pow`).
3. Multivariate Weyl exponential-sum cancellation over `weightedIntBall α N`
   (`tendsto_weylSum_weightedIntBall_eq_zero`) whenever `Aᵀ k ∉ ℤ^m`.
4. Multivariate weighted Weyl equidistribution on open balls `Metric.ball x₀ r ⊆ [0, 1]^n`
   (`fractVec`, `tendsto_card_fractVec_mulVec_mem_ball_div_card`,
   `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow`) and concrete witness on
   `Matrix.diagonal ![√2, √2]` (`transpose_mulVec_notMem_int_sqrt_two_diag_finTwo`,
   `tendsto_card_fractVec_sqrt_two_diag_mem_ball_div_card`).

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `transpose_mulVec_notMem_int_of_approx`, `transpose_mulVec_notMem_int_of_denseRange`:
  Kronecker/transpose criterion from inhomogeneous approximation / torus density.
- `weightedIntBall`, `mem_weightedIntBall_iff`, `tendsto_card_weightedIntBall_div_two_pow`:
  weighted lattice box `{q ∈ ℤ^m : |q|_α ≤ N}` and its asymptotic cardinality `(2N)^m`.
- `tendsto_weylSum_weightedIntBall_eq_zero`: exponential-sum cancellation over `weightedIntBall`.
- `fractVec`, `fractVec_def`, `fractVec_apply`, `fractVec_mem_Ico`, `fractVec_mem_Icc`:
  coordinatewise fractional part vector.
- `tendsto_card_fractVec_mulVec_mem_ball_div_card`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow`: weighted multivariate Weyl
  equidistribution on open balls `Metric.ball x₀ r ⊆ [0, 1]^n`.
- `transpose_mulVec_notMem_int_sqrt_two_diag_finTwo`,
  `tendsto_card_fractVec_sqrt_two_diag_mem_ball_div_card`: non-vacuity witnesses for
  `Matrix.diagonal ![√2, √2]`.

## Source correspondence

From `main.tex`:
- Paragraph preceding Lemma `\ref{weyl kim}` (`main.tex:589`):
  `transpose_mulVec_notMem_int_of_approx`, `transpose_mulVec_notMem_int_of_denseRange`.
- Lemma `\ref{weyl kim}` (`main.tex:590-596`): `weightedIntBall`,
  `tendsto_card_weightedIntBall_div_two_pow`, `tendsto_weylSum_weightedIntBall_eq_zero`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_card`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow`.

## Formalization notes

In `main.tex`:
- Line 589 writes `[0,1]^m` for `[0,1]^n` and `{}^{t}A \mathbb{Z}^m + \mathbb{Z}^n \subset
  \mathbb{R}^n` for `{}^{t}A \mathbb{Z}^n + \mathbb{Z}^m \subset \mathbb{R}^m`.
- Line 593 writes `A\mathbf{q} \in B` for the fractional-part vector `\{A\mathbf{q}\} \in B`
  and `\mathbf{q} \in \mathbb{Z}^n` for `\mathbf{q} \in \mathbb{Z}^m` in the denominator.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_13210

/-! ### Coordinatewise fractional part and Kronecker transpose criterion -/

/-- Coordinatewise fractional-part map `y ↦ (Int.fract (y 0), ..., Int.fract (y (n - 1)))` on
`Fin n → ℝ`. -/
noncomputable def fractVec {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Int.fract (y i)

/-- Explicit defining formula for `fractVec`. -/
theorem fractVec_def {n : ℕ} (y : Fin n → ℝ) :
    fractVec y = fun i ↦ Int.fract (y i) :=
  rfl

@[simp, grind =]
theorem fractVec_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    fractVec y i = Int.fract (y i) :=
  rfl

/-- Every coordinate of `fractVec y` lies in `[0, 1)`. -/
theorem fractVec_apply_mem_Ico {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    fractVec y i ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg (y i), Int.fract_lt_one (y i)⟩

/-- Every fractional-part vector `fractVec y` lies in `[0, 1]^n`. -/
theorem fractVec_mem_Icc {n : ℕ} (y : Fin n → ℝ) :
    fractVec y ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
  ⟨fun i ↦ Int.fract_nonneg (y i), fun i ↦ (Int.fract_lt_one (y i)).le⟩

/-- In positive dimension `1 ≤ n`, `fractVec y` lies in `[0, 1)^n` in the product order. -/
theorem fractVec_mem_Ico {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    fractVec y ∈ Set.Ico (0 : Fin n → ℝ) 1 := by
  refine ⟨fun i ↦ Int.fract_nonneg (y i), ?_⟩
  rw [Pi.lt_def]
  refine ⟨fun i ↦ (Int.fract_lt_one (y i)).le, ⟨⟨0, hn⟩, Int.fract_lt_one _⟩⟩

/-- **Kronecker / transpose criterion (inhomogeneous approximation form)**: if for every
`b : Fin n → ℝ` and every `δ > 0`, there exist `q : Fin m → ℤ` and `p : Fin n → ℤ` with
`|(A q)_i - p_i - b_i| < δ` for all `i`, then for every nonzero `k : Fin n → ℤ`, the transposed
vector `Aᵀ k` has at least one non-integer entry. -/
theorem transpose_mulVec_notMem_int_of_approx {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (happrox : ∀ (b : Fin n → ℝ) (δ : ℝ), 0 < δ →
      ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| < δ) :
    ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ) := by
  intro k hk
  by_contra! hmem
  choose z hz using hmem
  have hk_ex : ∃ i₀ : Fin n, k i₀ ≠ 0 := by
    by_contra! hall
    exact hk (funext hall)
  obtain ⟨i₀, hi₀⟩ := hk_ex
  let S : ℝ := ∑ i : Fin n, (k i : ℝ) ^ 2
  let K : ℝ := ∑ i : Fin n, |(k i : ℝ)|
  have hi₀_pos : 0 < (k i₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hi₀_pos
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (k i : ℝ)) (Finset.mem_univ i₀))
  let b : Fin n → ℝ := fun i ↦ (k i : ℝ) / (2 * S)
  let δ : ℝ := 1 / (4 * K)
  have hδ : 0 < δ := by positivity
  obtain ⟨q, p, hqp⟩ := happrox b δ hδ
  have hkb : ∑ i : Fin n, (k i : ℝ) * b i = 1 / 2 := by
    calc ∑ i : Fin n, (k i : ℝ) * ((k i : ℝ) / (2 * S))
        = (∑ i : Fin n, (k i : ℝ) ^ 2) / (2 * S) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = S / (2 * S) := rfl
      _ = 1 / 2 := by field_simp [hS_pos.ne']
  have hdot : ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i =
      ∑ j : Fin m, (z j : ℝ) * (q j : ℝ) := by
    calc ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i
        = (fun i ↦ (k i : ℝ)) ⬝ᵥ (A *ᵥ (fun j ↦ (q j : ℝ))) := rfl
      _ = (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) ⬝ᵥ (fun j ↦ (q j : ℝ)) := by
          rw [dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ∑ j : Fin m, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j * (q j : ℝ) := rfl
      _ = ∑ j : Fin m, (z j : ℝ) * (q j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
  let M : ℤ := (∑ j : Fin m, z j * q j) - ∑ i : Fin n, k i * p i
  have hsum_eq : ∑ i : Fin n, (k i : ℝ) *
      ((A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i) = (M : ℝ) - 1 / 2 := by
    have hsplit : ∑ i : Fin n, (k i : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i) =
        (∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i) -
          (∑ i : Fin n, (k i : ℝ) * (p i : ℝ)) -
          (∑ i : Fin n, (k i : ℝ) * b i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hdot, hkb]
    simp only [M, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  have habs_le : |(M : ℝ) - 1 / 2| ≤ 1 / 4 := by
    rw [← hsum_eq]
    calc |∑ i : Fin n, (k i : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i)|
        ≤ ∑ i : Fin n, |(k i : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |(k i : ℝ)| * |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |(k i : ℝ)| * δ := by
          gcongr with i
          exact (hqp i).le
      _ = K * δ := by rw [← Finset.sum_mul]
      _ = 1 / 4 := by dsimp [δ]; field_simp [hK_pos.ne']
  rcases le_or_gt M 0 with hM | hM
  · have hM' : (M : ℝ) ≤ 0 := Int.cast_nonpos.mpr hM
    linarith [(abs_le.mp habs_le).1]
  · have hM' : (1 : ℝ) ≤ M := by exact_mod_cast Int.add_one_le_iff.mpr hM
    linarith [(abs_le.mp habs_le).2]

/-- Equivalence between dense image of `q ↦ (A q mod 1)` in `(ℝ / ℤ)^n` and simultaneous
inhomogeneous approximation of arbitrary `b : Fin n → ℝ` to arbitrary precision `δ > 0`. -/
theorem denseRange_unitAddCircle_iff_approx {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    DenseRange (fun q : Fin m → ℤ ↦
        (fun i : Fin n ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))) ↔
      ∀ (b : Fin n → ℝ) (δ : ℝ), 0 < δ →
        ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
          ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| < δ := by
  constructor
  · intro hdense b δ hδ
    rw [Metric.denseRange_iff] at hdense
    obtain ⟨q, hq⟩ := hdense (fun i ↦ (b i : UnitAddCircle)) δ hδ
    refine ⟨q, fun i ↦ round ((A *ᵥ (fun j ↦ (q j : ℝ))) i - b i), fun i ↦ ?_⟩
    have hqi : dist (((A *ᵥ (fun j ↦ (q j : ℝ))) i : ℝ) : UnitAddCircle) (b i : UnitAddCircle) <
        δ := by
      rw [dist_comm]
      exact (dist_pi_lt_iff hδ).mp hq i
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hqi
    simpa only [sub_right_comm] using hqi
  · intro happrox
    rw [Metric.denseRange_iff]
    intro x δ hδ
    choose b hb using fun i ↦ QuotientAddGroup.mk_surjective (x i)
    obtain ⟨q, p, hqp⟩ := happrox b δ hδ
    refine ⟨q, (dist_pi_lt_iff hδ).mpr fun i ↦ ?_⟩
    rw [← hb i, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    have hle : |((A *ᵥ (fun j ↦ (q j : ℝ))) i - b i) -
        (round ((A *ᵥ (fun j ↦ (q j : ℝ))) i - b i) : ℝ)| ≤
        |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| :=
      round_le ((A *ᵥ (fun j ↦ (q j : ℝ))) i - b i) (p i)
    refine hle.trans_lt ?_
    simpa only [sub_right_comm] using hqp i

/-- **Kronecker / transpose criterion (torus density form)**: if `q ↦ (A q mod 1)` has dense
range in `(ℝ / ℤ)^n`, then for every nonzero `k : Fin n → ℤ`, `Aᵀ k` has a non-integer entry. -/
theorem transpose_mulVec_notMem_int_of_denseRange {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hdense : DenseRange fun q : Fin m → ℤ ↦
      (fun i : Fin n ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))) :
    ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ) :=
  transpose_mulVec_notMem_int_of_approx A ((denseRange_unitAddCircle_iff_approx A).mp hdense)

/-- **Kronecker / transpose criterion (unit-cube closure form)**: if `[0, 1]^n` lies in the
closure of `{fractVec (A q) : q ∈ ℤ^m}`, then for every nonzero `k : Fin n → ℤ`, `Aᵀ k` has a
non-integer entry. -/
theorem transpose_mulVec_notMem_int_of_Icc_subset_closure_fractVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (hsub : Set.Icc (0 : Fin n → ℝ) 1 ⊆
      closure (Set.range fun q : Fin m → ℤ ↦ fractVec (A *ᵥ (fun j ↦ (q j : ℝ))))) :
    ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ) := by
  refine transpose_mulVec_notMem_int_of_approx A fun b δ hδ ↦ ?_
  have hb_mem : fractVec b ∈ Set.Icc (0 : Fin n → ℝ) 1 := fractVec_mem_Icc b
  obtain ⟨_, ⟨q, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hsub hb_mem) δ hδ
  refine ⟨q, fun i ↦ ⌊(A *ᵥ (fun j ↦ (q j : ℝ))) i⌋ - ⌊b i⌋, fun i ↦ ?_⟩
  have hi : dist (fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) i) (fractVec b i) < δ :=
    (dist_pi_lt_iff hδ).mp (by simpa only [dist_comm] using hdist) i
  rw [Real.dist_eq, fractVec_apply, fractVec_apply] at hi
  convert hi using 2
  simp only [Int.cast_sub, Int.fract]
  ring

/-! ### Weighted integer box and asymptotic lattice-point count -/

/-- The finite box `weightedIntBall α N = {q : Fin m → ℤ | ∀ j, -⌊N ^ α j⌋ ≤ q j ≤ ⌊N ^ α j⌋}`,
which coincides with `{q : Fin m → ℤ | weightedIntSupNorm α q ≤ N}` whenever `0 ≤ N` and every
weight `α j` is strictly positive. -/
noncomputable def weightedIntBall {m : ℕ} (α : Fin m → ℝ) (N : ℝ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun j : Fin m ↦ Finset.Icc (-⌊N ^ α j⌋) ⌊N ^ α j⌋

/-- Explicit defining formula for `weightedIntBall`. -/
theorem weightedIntBall_def {m : ℕ} (α : Fin m → ℝ) (N : ℝ) :
    weightedIntBall α N = Fintype.piFinset fun j : Fin m ↦ Finset.Icc (-⌊N ^ α j⌋) ⌊N ^ α j⌋ :=
  rfl

@[simp, grind =]
theorem mem_weightedIntBall_iff_Icc {m : ℕ} (α : Fin m → ℝ) (N : ℝ) (q : Fin m → ℤ) :
    q ∈ weightedIntBall α N ↔ ∀ j : Fin m, -⌊N ^ α j⌋ ≤ q j ∧ q j ≤ ⌊N ^ α j⌋ := by
  simp [weightedIntBall_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- For strictly positive weights `α` and `0 ≤ N`, membership in `weightedIntBall α N` is
equivalent to `weightedIntSupNorm α q ≤ N`. -/
theorem mem_weightedIntBall_iff {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, 0 < α j)
    {N : ℝ} (hN : 0 ≤ N) (q : Fin m → ℤ) :
    q ∈ weightedIntBall α N ↔ weightedIntSupNorm α q ≤ N := by
  rw [mem_weightedIntBall_iff_Icc, weightedIntSupNorm_le_iff hN]
  refine forall_congr' fun j ↦ ?_
  have haj : 0 < α j := hα j
  have hle_abs : (-⌊N ^ α j⌋ ≤ q j ∧ q j ≤ ⌊N ^ α j⌋) ↔ |(q j : ℝ)| ≤ N ^ α j := by
    rw [← abs_le, Int.le_floor, Int.cast_abs]
  rw [hle_abs]
  constructor
  · intro hq
    have hpow := Real.rpow_le_rpow (abs_nonneg (q j : ℝ)) hq (inv_pos.mpr haj).le
    rwa [← Real.rpow_mul hN, mul_inv_cancel₀ haj.ne', Real.rpow_one] at hpow
  · intro hq
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hq haj.le
    rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ haj.ne', Real.rpow_one] at hpow

/-- For `0 ≤ N`, the origin `0` belongs to `weightedIntBall α N`. -/
theorem zero_mem_weightedIntBall {m : ℕ} (α : Fin m → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (0 : Fin m → ℤ) ∈ weightedIntBall α N := by
  rw [mem_weightedIntBall_iff_Icc]
  intro j
  have hfl : (0 : ℤ) ≤ ⌊N ^ α j⌋ := Int.floor_nonneg.mpr (Real.rpow_nonneg hN (α j))
  exact ⟨neg_nonpos.mpr hfl, hfl⟩

/-- For `0 ≤ N`, `weightedIntBall α N` has strictly positive cardinality. -/
theorem card_weightedIntBall_pos {m : ℕ} (α : Fin m → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 < (weightedIntBall α N).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_weightedIntBall α hN⟩

private lemma card_Icc_neg_self_eq (M : ℤ) (hM : 0 ≤ M) :
    ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
  have hpos : 0 ≤ M + 1 - (-M) := by omega
  have hnat : ((Finset.Icc (-M) M).card : ℤ) = M + 1 - (-M) := by
    rw [Int.card_Icc, Int.toNat_of_nonneg hpos]
  have hreal : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - (-M) : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) hnat
  push_cast at hreal
  linarith

/-- Exact product formula for the cardinality of `weightedIntBall α N` when `0 ≤ N`. -/
theorem card_weightedIntBall_eq_prod {m : ℕ} (α : Fin m → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ((weightedIntBall α N).card : ℝ) = ∏ j : Fin m, (2 * (⌊N ^ α j⌋ : ℝ) + 1) := by
  rw [weightedIntBall_def, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact card_Icc_neg_self_eq _ (Int.floor_nonneg.mpr (Real.rpow_nonneg hN (α j)))

/-- Asymptotic lattice-point count in the weighted box `weightedIntBall α N`:
`#(weightedIntBall α N) / (2^m * N^m) → 1` as `N → ∞` for any weight vector `α`. -/
theorem tendsto_card_weightedIntBall_div_two_pow {m : ℕ} {α : Fin m → ℝ} (hα : IsWeightVec α) :
    Filter.Tendsto
      (fun N : ℝ ↦ ((weightedIntBall α N).card : ℝ) / ((2 : ℝ) ^ m * N ^ m))
      Filter.atTop (nhds 1) := by
  have hfactor : ∀ j : Fin m,
      Filter.Tendsto
        (fun N : ℝ ↦ (2 * (⌊N ^ α j⌋ : ℝ) + 1) / (2 * N ^ α j))
        Filter.atTop (nhds 1) := by
    intro j
    have hpow_top : Filter.Tendsto (fun N : ℝ ↦ N ^ α j) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (hα.pos j)
    have hinv_zero : Filter.Tendsto (fun N : ℝ ↦ 1 / (2 * N ^ α j)) Filter.atTop (nhds 0) := by
      have h2top : Filter.Tendsto (fun N : ℝ ↦ 2 * N ^ α j) Filter.atTop Filter.atTop :=
        hpow_top.const_mul_atTop zero_lt_two
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h2top
    have hlo : Filter.Tendsto (fun N : ℝ ↦ 1 - 1 / (2 * N ^ α j)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv_zero
    have hhi : Filter.Tendsto (fun N : ℝ ↦ 1 + 1 / (2 * N ^ α j)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
      have hNpow : 0 < N ^ α j := Real.rpow_pos_of_pos (by linarith) (α j)
      have hlt : N ^ α j - 1 < (⌊N ^ α j⌋ : ℝ) := Int.sub_one_lt_floor (N ^ α j)
      rw [one_sub_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
      have hNpow : 0 < N ^ α j := Real.rpow_pos_of_pos (by linarith) (α j)
      have hle : (⌊N ^ α j⌋ : ℝ) ≤ N ^ α j := Int.floor_le (N ^ α j)
      rw [one_add_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      linarith
  have hprod : Filter.Tendsto
      (fun N : ℝ ↦ ∏ j : Fin m, ((2 * (⌊N ^ α j⌋ : ℝ) + 1) / (2 * N ^ α j)))
      Filter.atTop (nhds 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ fun j _ ↦ hfactor j
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
  have hNpos : 0 < N := by linarith
  rw [card_weightedIntBall_eq_prod α hNpos.le, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos hNpos, hα.sum_eq, Real.rpow_natCast]

/-! ### Multivariate Weyl exponential-sum cancellation -/

private lemma sum_weightedIntBall_stdExp_eq_prod {n m : ℕ} (α : Fin m → ℝ) (N : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (k : Fin n → ℤ) :
    ∑ q ∈ weightedIntBall α N,
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i) =
      ∏ j : Fin m,
        ∑ z ∈ Finset.Icc (-⌊N ^ α j⌋) ⌊N ^ α j⌋,
          CircleMethod.stdExp ((z : ℝ) * (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j) := by
  have hlin (q : Fin m → ℤ) :
      (∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i) =
        ∑ j : Fin m, (q j : ℝ) * (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j := by
    calc (∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i)
        = (fun i ↦ (k i : ℝ)) ⬝ᵥ (A *ᵥ (fun j ↦ (q j : ℝ))) := rfl
      _ = (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) ⬝ᵥ (fun j ↦ (q j : ℝ)) := by
          rw [dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ∑ j : Fin m, (q j : ℝ) * (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hexp (q : Fin m → ℤ) :
      Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i) =
        ∏ j : Fin m, CircleMethod.stdExp ((q j : ℝ) * (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j) := by
    rw [hlin q, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [CircleMethod.stdExp_def, Complex.ofReal_mul]
  simp_rw [hexp, weightedIntBall_def]
  exact (Finset.prod_univ_sum (fun j : Fin m ↦ Finset.Icc (-⌊N ^ α j⌋) ⌊N ^ α j⌋)
    (fun j z ↦ CircleMethod.stdExp ((z : ℝ) * (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j))).symm

/-- **Multivariate Weyl exponential-sum cancellation over `weightedIntBall α N`**: whenever
`Aᵀ k` has at least one non-integer coordinate, the normalized Weyl average of
`exp (2π i ⟨k, A q⟩)` over `q ∈ weightedIntBall α N` tends to `0` as `N → ∞`. -/
theorem tendsto_weylSum_weightedIntBall_eq_zero {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ) (k : Fin n → ℤ)
    (hk : ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ)) :
    Filter.Tendsto
      (fun N : ℝ ↦
        ‖((weightedIntBall α N).card : ℂ)⁻¹ *
          ∑ q ∈ weightedIntBall α N,
            Complex.exp
              (2 * Real.pi * Complex.I *
                ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := hk
  let θ : Fin m → ℝ := fun j ↦ (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j
  have hdist_pos : 0 < Real.distInt (θ j₀) := by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm ?_)
    rw [ne_eq, Real.distInt_eq_zero_iff]
    exact hj₀
  have hbound : ∀ N : ℝ, 0 ≤ N →
      ‖((weightedIntBall α N).card : ℂ)⁻¹ *
        ∑ q ∈ weightedIntBall α N,
          Complex.exp
            (2 * Real.pi * Complex.I *
              ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i)‖ ≤
        (Real.distInt (θ j₀))⁻¹ / (2 * (⌊N ^ α j₀⌋ : ℝ) + 1) := by
    intro N hN
    let t : Fin m → Finset ℤ := fun j ↦ Finset.Icc (-⌊N ^ α j⌋) ⌊N ^ α j⌋
    have hfl_nonneg (j : Fin m) : 0 ≤ ⌊N ^ α j⌋ :=
      Int.floor_nonneg.mpr (Real.rpow_nonneg hN (α j))
    have ht_card_pos (j : Fin m) : 0 < ((t j).card : ℝ) := by
      rw [card_Icc_neg_self_eq _ (hfl_nonneg j)]
      have hnonneg : (0 : ℝ) ≤ (⌊N ^ α j⌋ : ℝ) := by exact_mod_cast hfl_nonneg j
      linarith
    have hprod_eq :
        ((weightedIntBall α N).card : ℂ)⁻¹ *
          ∑ q ∈ weightedIntBall α N,
            Complex.exp
              (2 * Real.pi * Complex.I *
                ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i) =
          ∏ j : Fin m,
            (((t j).card : ℂ)⁻¹ * ∑ z ∈ t j, CircleMethod.stdExp ((z : ℝ) * θ j)) := by
      rw [sum_weightedIntBall_stdExp_eq_prod]
      have hcard_prod : ((weightedIntBall α N).card : ℂ) = ∏ j : Fin m, ((t j).card : ℂ) := by
        rw [weightedIntBall_def, Fintype.card_piFinset, Nat.cast_prod]
      rw [hcard_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    rw [hprod_eq, norm_prod]
    let f : Fin m → ℝ := fun j ↦
      ‖((t j).card : ℂ)⁻¹ * ∑ z ∈ t j, CircleMethod.stdExp ((z : ℝ) * θ j)‖
    have hf_le_one (j : Fin m) : f j ≤ 1 := by
      dsimp only [f]
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (ht_card_pos j), mul_one]
      calc ‖∑ z ∈ t j, CircleMethod.stdExp ((z : ℝ) * θ j)‖
          ≤ ∑ _z ∈ t j, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            rw [CircleMethod.norm_stdExp]
        _ = ((t j).card : ℝ) := by simp
    have hf_nonneg (j : Fin m) : 0 ≤ f j := norm_nonneg _
    have hle_j0 : ∏ j : Fin m, f j ≤ f j₀ := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j₀)]
      refine mul_le_of_le_one_right (hf_nonneg j₀) ?_
      exact Finset.prod_le_one₀ (fun j _ ↦ hf_nonneg j) (fun j _ ↦ hf_le_one j)
    refine hle_j0.trans ?_
    dsimp only [f]
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div,
      card_Icc_neg_self_eq _ (hfl_nonneg j₀)]
    refine div_le_div_of_nonneg_right ?_ (by
      have hnonneg : (0 : ℝ) ≤ (⌊N ^ α j₀⌋ : ℝ) := by exact_mod_cast hfl_nonneg j₀
      linarith)
    have hIcc_eq_Ioc : t j₀ = Finset.Ioc (-⌊N ^ α j₀⌋ - 1) ⌊N ^ α j₀⌋ := by
      ext z
      simp only [t, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hAB : -⌊N ^ α j₀⌋ - 1 ≤ ⌊N ^ α j₀⌋ := by
      have := hfl_nonneg j₀
      omega
    rw [hIcc_eq_Ioc]
    exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap hAB (θ j₀)).trans
      (Real.expSumCap_le_inv_distInt hdist_pos)
  have hden_top : Filter.Tendsto (fun N : ℝ ↦ 2 * (⌊N ^ α j₀⌋ : ℝ) + 1)
      Filter.atTop Filter.atTop := by
    have hpow_top : Filter.Tendsto (fun N : ℝ ↦ N ^ α j₀) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (hα.pos j₀)
    have hfl_top : Filter.Tendsto (fun N : ℝ ↦ (⌊N ^ α j₀⌋ : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ (Int.sub_one_lt_floor (N ^ α j₀)).le) ?_
      simpa only [sub_eq_add_neg] using hpow_top.atTop_add tendsto_const_nhds
    exact (hfl_top.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  have hrhs_zero : Filter.Tendsto
      (fun N : ℝ ↦ (Real.distInt (θ j₀))⁻¹ / (2 * (⌊N ^ α j₀⌋ : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
  · exact Filter.Eventually.of_forall fun N ↦ norm_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with N hN
    exact hbound N hN

/-! ### Multivariate Weyl equidistribution on open balls in `[0, 1]^n` -/

private lemma integral_unitAddTorus_mFourier {n : ℕ} (k : Fin n → ℤ) :
    ∫ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier k t = if k = 0 then (1 : ℂ) else 0 := by
  have hprod : ∫ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier k t =
      ∏ i : Fin n, ∫ u : UnitAddCircle, @fourier (1 : ℝ) (k i) u :=
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun i u ↦ @fourier (1 : ℝ) (k i) u)
  rw [hprod]
  have h1d (z : ℤ) : ∫ u : UnitAddCircle, @fourier (1 : ℝ) z u = if z = 0 then (1 : ℂ) else 0 := by
    by_cases hz : z = 0
    · subst hz
      simp only [↓reduceIte, fourier_zero, integral_const, Measure.real,
        UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul]
    · have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      rw [hhaar]
      have hfc := congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-z)
      simpa [fourierCoeff, fourier_zero, neg_eq_zero, hz] using hfc
  simp_rw [h1d]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ i : Fin n, k i ≠ 0 := by
      by_contra! hall
      exact hk (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma tendsto_avg_weightedIntBall_continuousMap {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (htrans : ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ))
    (f : C(UnitAddTorus (Fin n), ℂ)) :
    Filter.Tendsto
      (fun N : ℝ ↦
        ((weightedIntBall α N).card : ℂ)⁻¹ *
          ∑ q ∈ weightedIntBall α N,
            f (fun i : Fin n ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)))
      Filter.atTop (nhds (∫ t : UnitAddTorus (Fin n), f t)) := by
  let avg : C(UnitAddTorus (Fin n), ℂ) → ℝ → ℂ := fun g N ↦
    ((weightedIntBall α N).card : ℂ)⁻¹ *
      ∑ q ∈ weightedIntBall α N,
        g (fun i : Fin n ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))
  let disc : C(UnitAddTorus (Fin n), ℂ) → ℝ → ℝ := fun g N ↦
    ‖avg g N - ∫ t : UnitAddTorus (Fin n), g t‖
  have hint_const : volume (Set.univ : Set (UnitAddTorus (Fin n))) = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp only [UnitAddCircle.measure_univ, Finset.prod_const_one]
  have hdisc_le (g : C(UnitAddTorus (Fin n), ℂ)) {N : ℝ} (hN : 0 ≤ N) :
      disc g N ≤ 2 * ‖g‖ := by
    have hcard_pos : (0 : ℝ) < (weightedIntBall α N).card :=
      Nat.cast_pos.mpr (card_weightedIntBall_pos α hN)
    have h1 : ‖avg g N‖ ≤ ‖g‖ := by
      dsimp only [avg]
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos]
      calc ‖∑ q ∈ weightedIntBall α N,
              g (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))‖
          ≤ ∑ _q ∈ weightedIntBall α N, ‖g‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
            exact g.norm_coe_le_norm _
        _ = (weightedIntBall α N).card * ‖g‖ := by simp
    have h2 : ‖∫ t : UnitAddTorus (Fin n), g t‖ ≤ ‖g‖ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun _ : UnitAddTorus (Fin n) ↦ ‖g‖) volume := integrable_const _
      have hm : ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin n))), ‖g t‖ ≤ ‖g‖ :=
        Filter.Eventually.of_forall fun t ↦ g.norm_coe_le_norm t
      calc ∫ t : UnitAddTorus (Fin n), ‖g t‖
          ≤ ∫ _ : UnitAddTorus (Fin n), ‖g‖ :=
            integral_mono_ae ((g.continuous.norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) hi hm
        _ = ‖g‖ := by
            rw [integral_const, smul_eq_mul, Measure.real, hint_const, ENNReal.toReal_one, one_mul]
    linarith [norm_sub_le (avg g N) (∫ t : UnitAddTorus (Fin n), g t)]
  have hdisc_add (g₁ g₂ : C(UnitAddTorus (Fin n), ℂ)) (N : ℝ) :
      disc (g₁ + g₂) N ≤ disc g₁ N + disc g₂ N := by
    have hi (φ : C(UnitAddTorus (Fin n), ℂ)) : Integrable φ volume :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
    dsimp only [disc, avg]
    simp only [ContinuousMap.add_apply]
    rw [MeasureTheory.integral_add (hi g₁) (hi g₂), Finset.sum_add_distrib, mul_add,
      add_sub_add_comm]
    exact norm_add_le _ _
  have hspan : ∀ {g : C(UnitAddTorus (Fin n), ℂ)},
      g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))) →
      Filter.Tendsto (disc g) Filter.atTop (nhds 0) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with N hN
        have hcard_ne : ((weightedIntBall α N).card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (card_weightedIntBall_pos α hN).ne'
        have h0 : UnitAddTorus.mFourier (0 : Fin n → ℤ) = 1 := UnitAddTorus.mFourier_zero
        simp [disc, avg, h0, hint_const, inv_mul_cancel₀ hcard_ne, Measure.real]
      · have hint0 : ∫ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier k t = 0 := by
          rw [integral_unitAddTorus_mFourier k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        have heq (N : ℝ) : disc (UnitAddTorus.mFourier k) N =
            ‖((weightedIntBall α N).card : ℂ)⁻¹ *
              ∑ q ∈ weightedIntBall α N,
                Complex.exp
                  (2 * Real.pi * Complex.I *
                    ∑ i : Fin n, (k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i)‖ := by
          dsimp only [disc, avg]
          rw [hint0, sub_zero]
          congr 2
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change (∏ i : Fin n,
              @fourier (1 : ℝ) (k i) (((A *ᵥ (fun j ↦ (q j : ℝ))) i : ℝ) : UnitAddCircle)) = _
          have hf (i : Fin n) :
              @fourier (1 : ℝ) (k i) (((A *ᵥ (fun j ↦ (q j : ℝ))) i : ℝ) : UnitAddCircle) =
                Complex.exp (2 * Real.pi * Complex.I *
                  (((k i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i : ℝ) : ℂ)) := by
            rw [fourier_coe_apply]
            congr 1
            push_cast
            ring
          simp_rw [hf, ← Complex.exp_sum]
          rw [← Finset.mul_sum, ← Complex.ofReal_sum]
        exact (tendsto_weylSum_weightedIntBall_eq_zero hα A k (htrans k hk)).congr
          fun N ↦ (heq N).symm
    · refine tendsto_const_nhds.congr fun N ↦ ?_
      simp [disc, avg]
    · intro g₁ g₂ _ _ ih₁ ih₂
      have hadd := ih₁.add ih₂
      rw [add_zero] at hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun N ↦ norm_nonneg _) (fun N ↦ hdisc_add g₁ g₂ N)
    · intro c g₁ _ ih₁
      have hsmul := ih₁.const_mul ‖c‖
      rw [mul_zero] at hsmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmul
        (fun N ↦ norm_nonneg _) fun N ↦ ?_
      have hint : ∫ t : UnitAddTorus (Fin n), (c • g₁) t =
          c * ∫ t : UnitAddTorus (Fin n), g₁ t := by
        simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c g₁
      dsimp only [disc, avg]
      rw [hint]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm ((weightedIntBall α N).card : ℂ)⁻¹ c, mul_assoc, ← mul_sub,
        norm_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))) :
      Set C(UnitAddTorus (Fin n), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by positivity)
  rw [dist_eq_norm] at hfg
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan hg) (ε / 2) (half_pos hε)
  refine ⟨max N₀ 0, fun N hN ↦ ?_⟩
  have hN_nonneg : 0 ≤ N := (le_max_right N₀ 0).trans hN
  have hN0_le : N₀ ≤ N := (le_max_left N₀ 0).trans hN
  have hle : disc f N ≤ 2 * ‖f - g‖ + disc g N := by
    calc disc f N = disc ((f - g) + g) N := by congr 1; exact (sub_add_cancel f g).symm
      _ ≤ disc (f - g) N + disc g N := hdisc_add (f - g) g N
      _ ≤ 2 * ‖f - g‖ + disc g N := add_le_add (hdisc_le (f - g) hN_nonneg) le_rfl
  have hN₀' := hN₀ N hN0_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN₀'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  change disc f N < ε
  linarith

private lemma tendsto_avg_weightedIntBall_periodic_prod {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (htrans : ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ))
    (φ : Fin n → ℝ → ℝ) (hcont : ∀ i, Continuous (φ i))
    (hper : ∀ i, Function.Periodic (φ i) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        ((weightedIntBall α N).card : ℝ)⁻¹ *
          ∑ q ∈ weightedIntBall α N,
            ∏ i : Fin n, φ i ((A *ᵥ (fun j ↦ (q j : ℝ))) i))
      Filter.atTop (nhds (∏ i : Fin n, ∫ x in (0 : ℝ)..1, φ i x)) := by
  let ψ : Fin n → C(UnitAddCircle, ℂ) := fun i ↦
    ⟨fun z ↦ ((hper i).lift z : ℂ),
      Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr (hcont i))⟩
  let F : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨fun x ↦ ∏ i : Fin n, ψ i (x i), by fun_prop⟩
  have hF_apply (y : Fin n → ℝ) :
      F (fun i ↦ (y i : UnitAddCircle)) = ((∏ i : Fin n, φ i (y i) : ℝ) : ℂ) := by
    simp only [F, ContinuousMap.coe_mk, ψ, Function.Periodic.lift_coe, Complex.ofReal_prod]
  have hF_int : ∫ t : UnitAddTorus (Fin n), F t =
      ((∏ i : Fin n, ∫ x in (0 : ℝ)..1, φ i x : ℝ) : ℂ) := by
    have hprod : ∫ t : UnitAddTorus (Fin n), F t =
        ∏ i : Fin n, ∫ u : UnitAddCircle, ψ i u :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i u ↦ ψ i u)
    rw [hprod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← UnitAddCircle.intervalIntegral_preimage 0 (fun u ↦ ψ i u), zero_add]
    simp only [ψ, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    exact intervalIntegral.integral_ofReal
  have htend := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_avg_weightedIntBall_continuousMap hα A htrans F)
  have hre : (∫ t : UnitAddTorus (Fin n), F t).re = ∏ i : Fin n, ∫ x in (0 : ℝ)..1, φ i x := by
    rw [hF_int, Complex.ofReal_re]
  rw [hre] at htend
  refine htend.congr' ?_
  refine Filter.Eventually.of_forall fun N ↦ ?_
  simp only [Function.comp_apply, hF_apply, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private noncomputable def unitRamp (c r δ y : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - Real.distInt (y - c)) / δ))

private lemma unitRamp_nonneg (c r δ y : ℝ) : 0 ≤ unitRamp c r δ y :=
  le_max_left 0 _

private lemma unitRamp_le_one (c r δ y : ℝ) : unitRamp c r δ y ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma continuous_unitRamp (c r δ : ℝ) : Continuous (unitRamp c r δ) := by
  have h : unitRamp c r δ = fun y ↦ max 0 (min 1 ((r + δ - Real.distInt (y - c)) / δ)) := rfl
  rw [h]
  fun_prop

private lemma periodic_unitRamp (c r δ : ℝ) : Function.Periodic (unitRamp c r δ) 1 := by
  intro y
  simp only [unitRamp, show y + 1 - c = (y - c) + ((1 : ℤ) : ℝ) by push_cast; ring,
    Real.distInt_add_intCast]

private lemma unitRamp_lower_le_indicator {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ)
    (y : ℝ) :
    unitRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ y ≤
      Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract y) := by
  by_cases hmem : Int.fract y ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem hmem]
    exact unitRamp_le_one _ _ _ _
  · rw [Set.indicator_of_notMem hmem]
    have hge : (b - a) / 2 - 2 * δ + δ ≤ Real.distInt (y - (a + b) / 2) := by
      by_contra! hlt
      apply hmem
      have hd : Real.distInt (Int.fract y - (a + b) / 2) < (b - a) / 2 - δ := by
        rw [show Int.fract y - (a + b) / 2 = (y - (a + b) / 2) - (⌊y⌋ : ℝ) by
            rw [Int.fract]; ring,
          Real.distInt_sub_intCast]
        linarith
      obtain ⟨t, ht⟩ := Real.exists_int_distInt_eq (Int.fract y - (a + b) / 2)
      rw [ht, abs_lt] at hd
      have hf0 := Int.fract_nonneg y
      have hf1 := Int.fract_lt_one y
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · linarith [show (t : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt']
        · linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt']
      subst ht0
      simp only [Int.cast_zero, sub_zero] at hd
      exact ⟨by linarith, by linarith⟩
    exact (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))).le

private lemma indicator_le_unitRamp_upper {a b δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract y) ≤
      unitRamp ((a + b) / 2) ((b - a) / 2) δ y := by
  by_cases hmem : Int.fract y ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem hmem]
    have hdist : Real.distInt (y - (a + b) / 2) ≤ |Int.fract y - (a + b) / 2| := by
      rw [show y - (a + b) / 2 = (Int.fract y - (a + b) / 2) + (⌊y⌋ : ℤ) by
          rw [Int.fract]; ring,
        Real.distInt_add_intCast]
      exact (Real.distInt_le_abs_sub_int _ 0).trans (by simp)
    have habs : |Int.fract y - (a + b) / 2| < (b - a) / 2 :=
      abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h1 : 1 ≤ ((b - a) / 2 + δ - Real.distInt (y - (a + b) / 2)) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    simp [unitRamp, min_eq_left h1]
  · rw [Set.indicator_of_notMem hmem]
    exact unitRamp_nonneg _ _ _ _

private lemma intervalIntegrable_indicator_fract_Ioo (a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract x))
      volume 0 1 := by
  have hint : IntervalIntegrable (Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ioo
  refine (intervalIntegrable_congr_uIoo (a := 0) (b := 1)
    (f := fun x : ℝ ↦ Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract x))
    (g := Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ))) fun x hx ↦ ?_).mpr hint
  rw [Set.uIoo_of_le zero_le_one, Set.mem_Ioo] at hx
  dsimp only
  rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]

private lemma integral_indicator_fract_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in (0 : ℝ)..1,
      Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract x) = b - a := by
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) (Int.fract x) =
        Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hx
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Int.fract_one]
      rw [Set.indicator_of_notMem (fun h : (0 : ℝ) ∈ Set.Ioo a b ↦ ha.not_gt h.1),
        Set.indicator_of_notMem (fun h : (1 : ℝ) ∈ Set.Ioo a b ↦ hb.not_gt h.2)]
    · rw [Int.fract_eq_self.mpr ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb))]
  simp [hab]

private lemma sub_four_mul_le_integral_unitRamp_lower {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hδ : 0 < δ) (hδba : 4 * δ ≤ b - a) :
    b - a - 4 * δ ≤ ∫ x in (0 : ℝ)..1, unitRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ x := by
  let φ := unitRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ
  have hφ : Continuous φ := continuous_unitRamp _ _ _
  have hu : 0 ≤ a + 2 * δ := by linarith
  have huv : a + 2 * δ ≤ b - 2 * δ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (b - 2 * δ)) (hφ.intervalIntegrable (b - 2 * δ) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (a + 2 * δ)) (hφ.intervalIntegrable (a + 2 * δ) (b - 2 * δ))]
  have I1 : 0 ≤ ∫ x in (0 : ℝ)..(a + 2 * δ), φ x :=
    intervalIntegral.integral_nonneg hu fun _ _ ↦ unitRamp_nonneg _ _ _ _
  have I3 : 0 ≤ ∫ x in (b - 2 * δ)..1, φ x :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ unitRamp_nonneg _ _ _ _
  have I2 : ∫ x in (a + 2 * δ)..(b - 2 * δ), φ x = (b - 2 * δ) - (a + 2 * δ) := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le huv]
    intro x hx
    rw [Set.mem_Icc] at hx
    have hd : Real.distInt (x - (a + b) / 2) ≤ (b - a) / 2 - 2 * δ :=
      (Real.distInt_le_abs_sub_int _ 0).trans (by
        simpa using abs_le.mpr ⟨by linarith, by linarith⟩)
    simp [φ, unitRamp, min_eq_left (by rw [le_div_iff₀ hδ]; linarith :
      1 ≤ ((b - a) / 2 - 2 * δ + δ - Real.distInt (x - (a + b) / 2)) / δ)]
  linarith

private lemma distInt_eq_abs_of_abs_le_half_local {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.distInt u = |u| := by
  have h : ‖(u : UnitAddCircle)‖ = |u| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hu)
  rwa [UnitAddCircle.norm_eq, ← Real.distInt_def] at h

private lemma integral_unitRamp_upper_le_add_two_mul {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∫ x in (0 : ℝ)..1, unitRamp ((a + b) / 2) ((b - a) / 2) δ x ≤ (b - a) + 2 * δ := by
  let c : ℝ := (a + b) / 2
  let r₀ : ℝ := (b - a) / 2
  let φ := unitRamp c r₀ δ
  have hφ_cont : Continuous φ := continuous_unitRamp c r₀ δ
  have hφ_per : Function.Periodic φ 1 := periodic_unitRamp c r₀ δ
  by_cases hbig : 1 / 2 ≤ r₀ + δ
  · have h1 : ∫ x in (0 : ℝ)..1, φ x ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (hφ_cont.intervalIntegrable 0 1)
        intervalIntegrable_const fun x _ ↦ unitRamp_le_one c r₀ δ x
    have h1' : ∫ x in (0 : ℝ)..1, φ x ≤ 1 := by simpa using h1
    have h2 : (1 : ℝ) ≤ (b - a) + 2 * δ := by
      dsimp only [r₀] at hbig
      linarith
    exact h1'.trans h2
  · have hsmall : r₀ + δ < 1 / 2 := lt_of_not_ge hbig
    have hshift : ∫ x in (0 : ℝ)..1, φ x = ∫ x in (c - 1 / 2)..(c + 1 / 2), φ x := by
      simpa only [zero_add, show (c - 1 / 2) + 1 = c + 1 / 2 by ring] using
        hφ_per.intervalIntegral_add_eq 0 (c - 1 / 2)
    rw [hshift]
    have hord1 : c - 1 / 2 ≤ c - (r₀ + δ) := by linarith
    have hord2 : c - (r₀ + δ) ≤ c + (r₀ + δ) := by
      have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
      linarith
    have hord3 : c + (r₀ + δ) ≤ c + 1 / 2 := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (c - 1 / 2) (c + (r₀ + δ)))
        (hφ_cont.intervalIntegrable (c + (r₀ + δ)) (c + 1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (c - 1 / 2) (c - (r₀ + δ)))
        (hφ_cont.intervalIntegrable (c - (r₀ + δ)) (c + (r₀ + δ)))]
    have hzero_left : ∫ x in (c - 1 / 2)..(c - (r₀ + δ)), φ x = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hord1, Set.mem_Icc] at hx
      have hd : Real.distInt (x - c) = |x - c| :=
        distInt_eq_abs_of_abs_le_half_local (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hge : r₀ + δ ≤ |x - c| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      dsimp only [φ, unitRamp]
      rw [hd]
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    have hzero_right : ∫ x in (c + (r₀ + δ))..(c + 1 / 2), φ x = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hord3, Set.mem_Icc] at hx
      have hd : Real.distInt (x - c) = |x - c| :=
        distInt_eq_abs_of_abs_le_half_local (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hge : r₀ + δ ≤ |x - c| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      dsimp only [φ, unitRamp]
      rw [hd]
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    have hmid : ∫ x in (c - (r₀ + δ))..(c + (r₀ + δ)), φ x ≤ (b - a) + 2 * δ := by
      have h1 : ∫ x in (c - (r₀ + δ))..(c + (r₀ + δ)), φ x ≤
          ∫ _ in (c - (r₀ + δ))..(c + (r₀ + δ)), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hord2 (hφ_cont.intervalIntegrable _ _)
          intervalIntegrable_const fun x _ ↦ unitRamp_le_one c r₀ δ x
      have h2 : ∫ _ in (c - (r₀ + δ))..(c + (r₀ + δ)), (1 : ℝ) = (b - a) + 2 * δ := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        dsimp only [r₀]
        ring
      exact h1.trans_eq h2
    linarith

private lemma ball_subset_Icc_coords {n : ℕ} {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
    0 ≤ x₀ i - r ∧ x₀ i + r ≤ 1 := by
  classical
  constructor
  · by_contra! hneg
    let ε : ℝ := min (r / 2) ((r - x₀ i) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_lt : ε < r := (min_le_left _ _).trans_lt (by linarith)
    let y : Fin n → ℝ := Function.update x₀ i (x₀ i - (r - ε))
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      by_cases hij : j = i
      · subst hij
        simp only [y, Function.update_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by linarith : 0 < r - ε)]
        linarith
      · simp [y, Function.update_of_ne hij, hr]
    have hy_nonneg : 0 ≤ y i := (hB_sub hy_ball).1 i
    have hy_neg : y i < 0 := by
      dsimp [y]
      rw [Function.update_self]
      have hε_le : ε ≤ (r - x₀ i) / 2 := min_le_right _ _
      linarith
    linarith
  · by_contra! hgt
    let ε : ℝ := min (r / 2) ((x₀ i + r - 1) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_lt : ε < r := (min_le_left _ _).trans_lt (by linarith)
    let y : Fin n → ℝ := Function.update x₀ i (x₀ i + (r - ε))
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      by_cases hij : j = i
      · subst hij
        simp only [y, Function.update_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (by linarith : 0 < r - ε)]
        linarith
      · simp [y, Function.update_of_ne hij, hr]
    have hy_le : y i ≤ 1 := (hB_sub hy_ball).2 i
    have hy_gt : 1 < y i := by
      dsimp [y]
      rw [Function.update_self]
      have hε_le : ε ≤ (x₀ i + r - 1) / 2 := min_le_right _ _
      linarith
    linarith

private lemma mem_ball_iff_forall_mem_Ioo {n : ℕ} {x₀ y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    y ∈ Metric.ball x₀ r ↔ ∀ i : Fin n, y i ∈ Set.Ioo (x₀ i - r) (x₀ i + r) := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma prod_cont_sub_prod_le {n : ℕ} {u v : Fin n → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) (huv : ∀ i, u i ≤ v i) :
    (∏ i : Fin n, v i) - ∏ i : Fin n, u i ≤ ∑ i : Fin n, (v i - u i) := by
  have haux : ∀ s : Finset (Fin n),
      (∏ i ∈ s, v i) - ∏ i ∈ s, u i ≤ ∑ i ∈ s, (v i - u i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hprod_v_le : ∏ i ∈ s, v i ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ (hu0 i).trans (huv i)) (fun i _ ↦ hv1 i)
      have hdiff : v a * ∏ i ∈ s, v i - u a * ∏ i ∈ s, u i =
          (v a - u a) * ∏ i ∈ s, v i + u a * (∏ i ∈ s, v i - ∏ i ∈ s, u i) := by ring
      rw [hdiff]
      have h1 : (v a - u a) * ∏ i ∈ s, v i ≤ v a - u a :=
        mul_le_of_le_one_right (sub_nonneg.mpr (huv a)) hprod_v_le
      have h2 : u a * (∏ i ∈ s, v i - ∏ i ∈ s, u i) ≤ ∑ i ∈ s, (v i - u i) := by
        have hua1 : u a ≤ 1 := (huv a).trans (hv1 a)
        have hsub0 : 0 ≤ ∏ i ∈ s, v i - ∏ i ∈ s, u i :=
          sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ ↦ hu0 i) (fun i _ ↦ huv i))
        exact (mul_le_of_le_one_left hsub0 hua1).trans ih
      linarith
  exact haux Finset.univ

private lemma card_filter_fractVec_ball_div_card_eq {n m : ℕ} (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) {r : ℝ} (N : ℝ) (hr : 0 < r) :
    (((@Finset.filter _ (fun q : Fin m → ℤ ↦
        fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
        (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
      ((weightedIntBall α N).card : ℝ)) =
    ((weightedIntBall α N).card : ℝ)⁻¹ *
      ∑ q ∈ weightedIntBall α N,
        ∏ i : Fin n, Set.indicator (Set.Ioo (x₀ i - r) (x₀ i + r)) (fun _ ↦ (1 : ℝ))
          (Int.fract ((A *ᵥ (fun j ↦ (q j : ℝ))) i)) := by
  classical
  rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hmem : fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Nat.cast_one]
    have hcoords := (mem_ball_iff_forall_mem_Ioo hr).mp hmem
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact Set.indicator_of_mem (hcoords i) _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, Nat.cast_zero]
    rw [mem_ball_iff_forall_mem_Ioo hr, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- **Weighted multivariate Weyl equidistribution on open balls `Metric.ball x₀ r ⊆ [0, 1]^n`**:
if `Aᵀ k ∉ ℤ^m` for every nonzero `k : Fin n → ℤ`, then the proportion of lattice points
`q ∈ weightedIntBall α N` with `fractVec (A q) ∈ Metric.ball x₀ r` converges to
`volume.real (Metric.ball x₀ r)` as `N → ∞`. -/
theorem tendsto_card_fractVec_mulVec_mem_ball_div_card {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (htrans : ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ))
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
          ((weightedIntBall α N).card : ℝ)))
      Filter.atTop (nhds (volume.real (Metric.ball x₀ r))) := by
  classical
  let a : Fin n → ℝ := fun i ↦ x₀ i - r
  let b : Fin n → ℝ := fun i ↦ x₀ i + r
  have ha0 (i : Fin n) : 0 ≤ a i := (ball_subset_Icc_coords hr hB_sub i).1
  have hb1 (i : Fin n) : b i ≤ 1 := (ball_subset_Icc_coords hr hB_sub i).2
  have hab (i : Fin n) : a i < b i := by dsimp [a, b]; linarith
  have hba_eq (i : Fin n) : b i - a i = 2 * r := by dsimp [a, b]; ring
  have hvol : volume.real (Metric.ball x₀ r) = ∏ i : Fin n, (b i - a i) := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hr,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), Fintype.card_fin]
    simp_rw [hba_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hvol, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (r / 4) (ε / (8 * ((n : ℝ) + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδba (i : Fin n) : 4 * δ ≤ b i - a i := by
    rw [hba_eq i]
    have h1 : δ ≤ r / 4 := min_le_left _ _
    linarith
  have hδn : (n : ℝ) * (4 * δ) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (8 * ((n : ℝ) + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * (4 * δ) ≤ (n : ℝ) * (4 * (ε / (8 * ((n : ℝ) + 1)))) := by gcongr
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * (ε / 2) := by field_simp; ring
      _ ≤ 1 * (ε / 2) := by
          gcongr
          rw [div_le_one hpos]
          linarith
      _ = ε / 2 := one_mul _
  let φMinus : Fin n → ℝ → ℝ := fun i ↦ unitRamp ((a i + b i) / 2) ((b i - a i) / 2 - 2 * δ) δ
  let φPlus : Fin n → ℝ → ℝ := fun i ↦ unitRamp ((a i + b i) / 2) ((b i - a i) / 2) δ
  have hI_minus : (∏ i : Fin n, (b i - a i)) -
      ∏ i : Fin n, (∫ x in (0 : ℝ)..1, φMinus i x) ≤ ε / 2 := by
    have hprod_le : (∏ i : Fin n, (b i - a i)) -
        ∏ i : Fin n, (∫ x in (0 : ℝ)..1, φMinus i x) ≤
        ∑ i : Fin n, ((b i - a i) - ∫ x in (0 : ℝ)..1, φMinus i x) := by
      refine prod_cont_sub_prod_le (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
      · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ unitRamp_nonneg _ _ _ _
      · linarith [ha0 i, hb1 i]
      · have h1 : ∫ x in (0 : ℝ)..1, φMinus i x ≤
            ∫ x in (0 : ℝ)..1,
              Set.indicator (Set.Ioo (a i) (b i)) (fun _ ↦ (1 : ℝ)) (Int.fract x) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_unitRamp _ _ _).intervalIntegrable 0 1)
            (intervalIntegrable_indicator_fract_Ioo (a i) (b i))
            fun x _ ↦ unitRamp_lower_le_indicator (ha0 i) (hb1 i) hδ x
        exact h1.trans_eq (integral_indicator_fract_Ioo (ha0 i) (hab i).le (hb1 i))
    refine hprod_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 4 * δ) fun i _ ↦ ?_).trans ?_)
    · linarith [sub_four_mul_le_integral_unitRamp_lower (ha0 i) (hb1 i) hδ (hδba i)]
    · simpa using hδn
  have hI_plus : (∏ i : Fin n, (∫ x in (0 : ℝ)..1, φPlus i x)) -
      ∏ i : Fin n, (b i - a i) ≤ ε / 2 := by
    have hprod_le : (∏ i : Fin n, (∫ x in (0 : ℝ)..1, φPlus i x)) -
        ∏ i : Fin n, (b i - a i) ≤
        ∑ i : Fin n, ((∫ x in (0 : ℝ)..1, φPlus i x) - (b i - a i)) := by
      refine prod_cont_sub_prod_le (fun i ↦ sub_nonneg.mpr (hab i).le) (fun i ↦ ?_) (fun i ↦ ?_)
      · have h1 : ∫ x in (0 : ℝ)..1, φPlus i x ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_unitRamp _ _ _).intervalIntegrable 0 1) intervalIntegrable_const
            fun x _ ↦ unitRamp_le_one _ _ _ x
        simpa using h1
      · have h1 : ∫ x in (0 : ℝ)..1,
              Set.indicator (Set.Ioo (a i) (b i)) (fun _ ↦ (1 : ℝ)) (Int.fract x) ≤
            ∫ x in (0 : ℝ)..1, φPlus i x :=
          intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_indicator_fract_Ioo (a i) (b i))
            ((continuous_unitRamp _ _ _).intervalIntegrable 0 1)
            fun x _ ↦ indicator_le_unitRamp_upper hδ x
        exact (integral_indicator_fract_Ioo (ha0 i) (hab i).le (hb1 i)).symm.trans_le h1
    refine hprod_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * δ) fun i _ ↦ ?_).trans ?_)
    · linarith [integral_unitRamp_upper_le_add_two_mul (hab i) hδ]
    · calc ∑ _i : Fin n, (2 * δ) = (n : ℝ) * (2 * δ) := by simp
        _ ≤ (n : ℝ) * (4 * δ) := by gcongr; linarith
        _ ≤ ε / 2 := hδn
  have ht_minus := Metric.tendsto_atTop.mp
    (tendsto_avg_weightedIntBall_periodic_prod hα A htrans φMinus
      (fun i ↦ continuous_unitRamp _ _ _) (fun i ↦ periodic_unitRamp _ _ _))
    (ε / 2) (half_pos hε)
  have ht_plus := Metric.tendsto_atTop.mp
    (tendsto_avg_weightedIntBall_periodic_prod hα A htrans φPlus
      (fun i ↦ continuous_unitRamp _ _ _) (fun i ↦ periodic_unitRamp _ _ _))
    (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := ht_minus
  obtain ⟨N₂, hN₂⟩ := ht_plus
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hcard_inv_nonneg : 0 ≤ ((weightedIntBall α N).card : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have havg_eq := card_filter_fractVec_ball_div_card_eq α A x₀ N hr
  have hlow_sum :
      ((weightedIntBall α N).card : ℝ)⁻¹ *
        ∑ q ∈ weightedIntBall α N, ∏ i : Fin n, φMinus i ((A *ᵥ (fun j ↦ (q j : ℝ))) i) ≤
      (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
        ((weightedIntBall α N).card : ℝ)) := by
    rw [havg_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) hcard_inv_nonneg
    exact Finset.prod_le_prod₀ (fun i _ ↦ unitRamp_nonneg _ _ _ _)
      (fun i _ ↦ unitRamp_lower_le_indicator (ha0 i) (hb1 i) hδ _)
  have hhigh_sum :
      (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
        ((weightedIntBall α N).card : ℝ)) ≤
      ((weightedIntBall α N).card : ℝ)⁻¹ *
        ∑ q ∈ weightedIntBall α N, ∏ i : Fin n, φPlus i ((A *ᵥ (fun j ↦ (q j : ℝ))) i) := by
    rw [havg_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) hcard_inv_nonneg
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_)
      (fun i _ ↦ indicator_le_unitRamp_upper hδ _)
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hd_minus := hN₁ N hN1
  have hd_plus := hN₂ N hN2
  rw [Real.dist_eq, abs_lt] at hd_minus hd_plus
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Weighted multivariate Weyl equidistribution normalized by `(2N)^m`**: under the transpose
condition `∀ k ≠ 0, Aᵀ k ∉ ℤ^m`, the count `#({q ∈ weightedIntBall α N : fractVec (A q) ∈ B})`
divided by `2^m * N^m` converges to `volume.real B` for every open ball `B ⊆ [0, 1]^n`. -/
theorem tendsto_card_fractVec_mulVec_mem_ball_div_two_pow {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (htrans : ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ))
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
          ((2 : ℝ) ^ m * N ^ m)))
      Filter.atTop (nhds (volume.real (Metric.ball x₀ r))) := by
  have hmul := (tendsto_card_fractVec_mulVec_mem_ball_div_card hα A htrans hr hB_sub).mul
    (tendsto_card_weightedIntBall_div_two_pow hα)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with N hN
  have hcard_ne : ((weightedIntBall α N).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_weightedIntBall_pos α hN)).ne'
  rw [div_mul_div_cancel₀ hcard_ne]

/-- **Weighted multivariate Weyl equidistribution from inhomogeneous approximation**: direct
bridge from the simultaneous inhomogeneous approximation property (e.g. from the transference
corollary for non-singular matrices) to equidistribution on open balls in `[0, 1]^n`. -/
theorem tendsto_card_fractVec_mulVec_mem_ball_div_card_of_approx {n m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (happrox : ∀ (b : Fin n → ℝ) (δ : ℝ), 0 < δ →
      ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| < δ)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
          ((weightedIntBall α N).card : ℝ)))
      Filter.atTop (nhds (volume.real (Metric.ball x₀ r))) :=
  tendsto_card_fractVec_mulVec_mem_ball_div_card hα A
    (transpose_mulVec_notMem_int_of_approx A happrox) hr hB_sub

/-! ### Concrete non-vacuity witnesses -/

/-- For `n = m = 2`, the diagonal matrix `diag(√2, √2)` satisfies the Kronecker transpose
criterion `Aᵀ k ∉ ℤ^2` for all nonzero `k : Fin 2 → ℤ`. -/
theorem transpose_mulVec_notMem_int_sqrt_two_diag_finTwo :
    ∀ k : Fin 2 → ℤ, k ≠ 0 →
      ∃ j : Fin 2, ¬∃ z : ℤ,
        ((Matrix.diagonal ![√2, √2])ᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ) := by
  intro k hk
  have hex : ∃ j : Fin 2, k j ≠ 0 := by
    by_contra! hall
    exact hk (funext hall)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  rintro ⟨z, hz⟩
  have hdiag : ((Matrix.diagonal ![√2, √2])ᵀ *ᵥ (fun i ↦ (k i : ℝ))) j =
      (k j : ℝ) * √2 := by
    rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    have hj_eq : (![√2, √2] : Fin 2 → ℝ) j = √2 := by fin_cases j <;> rfl
    rw [hj_eq, mul_comm]
  rw [hdiag] at hz
  exact (irrational_sqrt_two.intCast_mul hj).ne_int z hz

/-- Concrete non-vacuity witness for weighted multivariate Weyl equidistribution: for
`A = Matrix.diagonal ![√2, √2]` and `α = ![1, 1]`, the proportion of `q ∈ weightedIntBall α N`
with `fractVec (A q) ∈ Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)` converges to `1 / 4`. -/
theorem tendsto_card_fractVec_sqrt_two_diag_mem_ball_div_card :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin 2 → ℤ ↦
          fractVec (Matrix.diagonal ![√2, √2] *ᵥ (fun j ↦ (q j : ℝ))) ∈
            Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4))
          (Classical.decPred _) (weightedIntBall (![1, 1] : Fin 2 → ℝ) N)).card : ℝ) /
          ((weightedIntBall (![1, 1] : Fin 2 → ℝ) N).card : ℝ)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  have hB_sub : Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ⊆
      Set.Icc (0 : Fin 2 → ℝ) 1 := by
    intro y hy
    have hy' := (mem_ball_iff_forall_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 4)).mp hy
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · simp only [Pi.zero_apply, Pi.one_apply]
        linarith [(hy' i).1, (hy' i).2]
  have hvol : volume.real (Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) = (1 / 4 : ℝ) := by
    rw [measureReal_def, Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 1 / 4),
      ENNReal.toReal_ofReal (by norm_num), Fintype.card_fin]
    norm_num
  simpa only [hvol] using tendsto_card_fractVec_mulVec_mem_ball_div_card h11
    (Matrix.diagonal ![√2, √2]) transpose_mulVec_notMem_int_sqrt_two_diag_finTwo
    (by norm_num : (0 : ℝ) < 1 / 4) hB_sub

end Papers.arxiv_2307_13210
