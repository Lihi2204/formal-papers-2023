module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10290.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2303_10290.GeneratingFunctions
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Frobenius Power-Sum, Comtet Generating-Function, and Rising-Factorial Bounds

Analytic and combinatorial inequalities underlying the remainder estimates for the
high-dimensional Bingham normalizing constant and covariance expansion under standard Lean axioms.

## Main declarations

- `frobNorm_sq_eq_trace_sq` and `frobNorm_pow_le`: Frobenius norm identities and submultiplicative
  power bounds for real symmetric matrices.
- `reznick_power_sum_ratio_le`: Reznick's power-sum ratio inequality bounding
  $(\sum_{i=1}^d |\lambda_i|^j)^m$ in terms of $\sum_{i=1}^d |\lambda_i|^2$.
- `symm_trace_prod_bound`: partition-indexed product bound
  $\prod_{j=1}^k |\mathrm{tr}(S^j)|^{i_j} \le d^{i_1/2} \|S\|^k$.
- `partitionWeightedSum`, `comtet_partition_sum_eq`, `risingFactorial_convolution`, and
  `comtet_partition_sum_le_risingFactorial`: Comtet generating-function evaluation and rising
  factorial upper bound for the partition sum $a_k$.
- `abs_zonalPolyOnePart_le`: upper bound $|C_{(k)}(S)| \le \frac{(d^{1/2}/2)_k}{(1/2)_k}\|S\|^k$.
- `risingFactorial_half_sqrt_div_le`: rising-factorial ratio inequality
  $(d^{1/2}/2)_k / (d/2)_k \le \gamma_1^{k-1} ((k-1)!)^{1/2} d^{-k/2}$.

## Source correspondence

- `main.tex` (`arXiv:2303.10290v2`), Appendix A.1 and Appendix A.3:
  `\label{eq_reznick_1}`–`\label{eq_Ck_bound_large_d}`, and
  `\label{eq_rk_bound_1}`–`\label{eq_rj_inequality}`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10290/README.md` (`## Formalization Notes`) for
discrepancies in later displays.
-/

public section

open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_10290

/-! ### Frobenius Norm and Spectral Trace Inequalities -/

/-- For a real symmetric matrix $S$, $\|S\|_F^2 = \mathrm{tr}(S^2)$. -/
theorem frobNorm_sq_eq_trace_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ‖S‖ ^ 2 = (S * S).trace := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : S j i = S i j := by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hS j) i).symm
  rw [sq, hij]

/-- Submultiplicativity of the Frobenius norm on positive powers: $\|S^j\|_F \le \|S\|_F^j$
for $j \ge 1$. -/
theorem frobNorm_pow_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ‖S ^ j‖ ≤ ‖S‖ ^ j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.frobenius_norm_mul (S ^ m) S).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg S))

private lemma power_sum_ge_two_le {d : ℕ} (lam : Fin d → ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ∑ i : Fin d, |lam i| ^ j ≤ (∑ i : Fin d, |lam i| ^ 2) ^ ((j : ℝ) / 2) := by
  set S₂ : ℝ := ∑ i : Fin d, |lam i| ^ 2
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hj_split : j = (j - 2) + 2 := by omega
  have hterm : ∀ i : Fin d, |lam i| ^ j ≤ S₂ ^ (((j - 2 : ℕ) : ℝ) / 2) * |lam i| ^ 2 := by
    intro i
    conv_lhs => rw [hj_split, pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi_le : |lam i| ^ 2 ≤ S₂ :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (|lam r|)) (Finset.mem_univ i)
    have hpow : (|lam i| ^ 2) ^ (((j - 2 : ℕ) : ℝ) / 2) = |lam i| ^ (j - 2) := by
      rw [← Real.rpow_natCast (|lam i|) 2, ← Real.rpow_mul (abs_nonneg _)]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [← hpow]
    exact Real.rpow_le_rpow (sq_nonneg _) hi_le (by positivity)
  calc
    ∑ i : Fin d, |lam i| ^ j
        ≤ ∑ i : Fin d, S₂ ^ (((j - 2 : ℕ) : ℝ) / 2) * |lam i| ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = S₂ ^ (((j - 2 : ℕ) : ℝ) / 2) * S₂ := by
      rw [← Finset.mul_sum]
    _ = S₂ ^ (((j - 2 : ℕ) : ℝ) / 2) * S₂ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    _ = S₂ ^ (((j - 2 : ℕ) : ℝ) / 2 + 1) := by
      rw [← Real.rpow_add' hS₂ (by positivity)]
    _ = S₂ ^ ((j : ℝ) / 2) := by
      congr 1
      have hcast : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := Nat.cast_sub hj
      rw [hcast]
      ring

/-- Reznick's power-sum ratio inequality: for any $j \ge 1$ and $m \ge 0$,
$\big(\sum_{i=1}^d |\lambda_i|^j\big)^m \le d^{\max\{0, (2-j)m/2\}}
\big(\sum_{i=1}^d |\lambda_i|^2\big)^{jm/2}$. -/
theorem reznick_power_sum_ratio_le (d : ℕ) (lam : Fin d → ℝ) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    (∑ i : Fin d, |lam i| ^ j) ^ m ≤
      (d : ℝ) ^ (if j = 1 then (m : ℝ) / 2 else 0) *
        (∑ i : Fin d, |lam i| ^ 2) ^ (((j * m : ℕ) : ℝ) / 2) := by
  by_cases hm : m = 0
  · subst hm
    simp
  set S₂ : ℝ := ∑ i : Fin d, |lam i| ^ 2
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hj1 : j = 1
  · subst hj1
    simp only [↓reduceIte, one_mul, pow_one]
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, |lam i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hcs : (∑ i : Fin d, |lam i|) ^ 2 ≤ (d : ℝ) * S₂ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |lam i|)
      simpa [S₂] using h
    have hrpow := Real.rpow_le_rpow (sq_nonneg _) hcs (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
    have hlhs : ((∑ i : Fin d, |lam i|) ^ 2) ^ ((m : ℝ) / 2) = (∑ i : Fin d, |lam i|) ^ m := by
      rw [← Real.rpow_natCast (∑ i : Fin d, |lam i|) 2, ← Real.rpow_mul hsum_nonneg]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [hlhs, Real.mul_rpow (Nat.cast_nonneg d) hS₂] at hrpow
    exact hrpow
  · have hj2 : 2 ≤ j := by omega
    simp only [hj1, ↓reduceIte, Real.rpow_zero, one_mul]
    have hbase := power_sum_ge_two_le lam hj2
    have hpow :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) j) hbase m
    have hrhs : (S₂ ^ ((j : ℝ) / 2)) ^ m = S₂ ^ (((j * m : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (S₂ ^ ((j : ℝ) / 2)) m, ← Real.rpow_mul hS₂, Nat.cast_mul]
      ring_nf
    exact hpow.trans_eq hrhs

/-- Reznick's power-sum ratio inequality in explicit `max` exponent form: for any $j \ge 1$ and
$m \ge 0$,
$\big(\sum_{i=1}^d |\lambda_i|^j\big)^m \le d^{\max\{0, (2-j)m/2\}}
\big(\sum_{i=1}^d |\lambda_i|^2\big)^{jm/2}$. -/
theorem reznick_power_sum_ratio_max_le (d : ℕ) (lam : Fin d → ℝ) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    (∑ i : Fin d, |lam i| ^ j) ^ m ≤
      (d : ℝ) ^ max 0 ((2 - (j : ℝ)) * (m : ℝ) / 2) *
        (∑ i : Fin d, |lam i| ^ 2) ^ (((j * m : ℕ) : ℝ) / 2) := by
  have h := reznick_power_sum_ratio_le d lam hj m
  have hexp : max 0 ((2 - (j : ℝ)) * (m : ℝ) / 2) = if j = 1 then (m : ℝ) / 2 else 0 := by
    by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.cast_one, ↓reduceIte]
      have hval : (2 - (1 : ℝ)) * (m : ℝ) / 2 = (m : ℝ) / 2 := by ring
      rw [hval, max_eq_right (by positivity)]
    · have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      simp only [hj1, ↓reduceIte]
      have hnonpos : (2 - (j : ℝ)) * (m : ℝ) / 2 ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact max_eq_left hnonpos
  rwa [hexp]

/-- Partition-indexed product bound for traces of powers of a real symmetric matrix:
$\prod_{j=1}^k |\mathrm{tr}(S^j)|^{i_j} \le d^{i_1/2} \|S\|_F^k$ whenever
$\sum_{j=1}^k j i_j = k$. -/
theorem symm_trace_prod_bound {d k : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hk : 1 ≤ k) {idx : Fin k → Fin (k + 1)} (hidx : idx ∈ partitionIndexSet k) :
    ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ (idx j).val ≤
      (d : ℝ) ^ (((idx ⟨0, by omega⟩).val : ℝ) / 2) * ‖S‖ ^ k := by
  rw [mem_partitionIndexSet] at hidx
  by_cases hd0 : d = 0
  · subst hd0
    have hex : ∃ j : Fin k, 1 ≤ (idx j).val := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j : Fin k, (j.val + 1) * (idx j).val = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have h0 : (idx j).val = 0 := by have := hall j; omega
          simp [h0]
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod0 : ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ (idx j).val = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hpos_prod : 1 ≤ (j₀.val + 1) * (idx j₀).val := Nat.mul_pos (by omega) (by omega)
      have hne : (idx j₀).val ≠ 0 := by
        intro h0
        simp [h0] at hpos_prod
      simp [Matrix.trace, zero_pow hne]
    rw [hprod0]
    positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  let lam : Fin d → ℝ := hH.eigenvalues
  have hS2 : ‖S‖ ^ 2 = ∑ i : Fin d, |lam i| ^ 2 := by
    rw [frobNorm_sq_eq_trace_sq hS, ← sq, hH.trace_pow_eq_sum_eigenvalues_pow 2]
    simp [lam, sq_abs]
  have hterm : ∀ j : Fin k,
      |(S ^ (j.val + 1)).trace| ^ (idx j).val ≤
        (d : ℝ) ^ (if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0) *
          ‖S‖ ^ ((j.val + 1) * (idx j).val) := by
    intro j
    have habs : |(S ^ (j.val + 1)).trace| ≤ ∑ i : Fin d, |lam i| ^ (j.val + 1) := by
      rw [hH.trace_pow_eq_sum_eigenvalues_pow (j.val + 1)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ abs_pow (lam i) (j.val + 1))
    calc
      |(S ^ (j.val + 1)).trace| ^ (idx j).val
          ≤ (∑ i : Fin d, |lam i| ^ (j.val + 1)) ^ (idx j).val :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ (d : ℝ) ^ (if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0) *
            (∑ i : Fin d, |lam i| ^ 2) ^ ((((j.val + 1) * (idx j).val : ℕ) : ℝ) / 2) :=
        reznick_power_sum_ratio_le d lam (by omega) (idx j).val
      _ = (d : ℝ) ^ (if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0) *
            ‖S‖ ^ ((j.val + 1) * (idx j).val) := by
        congr 1
        rw [← hS2, ← Real.rpow_natCast ‖S‖ 2, ← Real.rpow_mul (norm_nonneg S)]
        have h2 : ((2 : ℕ) : ℝ) = 2 := rfl
        rw [h2, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  calc
    ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ (idx j).val
        ≤ ∏ j : Fin k,
            ((d : ℝ) ^ (if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0) *
              ‖S‖ ^ ((j.val + 1) * (idx j).val)) := by
      gcongr with j _
      exact hterm j
    _ = (∏ j : Fin k, (d : ℝ) ^ (if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0)) *
          (∏ j : Fin k, ‖S‖ ^ ((j.val + 1) * (idx j).val)) :=
      Finset.prod_mul_distrib
    _ = (d : ℝ) ^ (((idx ⟨0, by omega⟩).val : ℝ) / 2) * ‖S‖ ^ k := by
      congr 1
      · rw [← Real.rpow_sum_of_pos hd_pos]
        congr 1
        have hsum :
            (∑ j : Fin k, if j.val + 1 = 1 then ((idx j).val : ℝ) / 2 else 0) =
              ∑ j : Fin k, if j = ⟨0, by omega⟩ then ((idx j).val : ℝ) / 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = ⟨0, by omega⟩
          · simp [hj0]
          · have hj_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [hj0, hj_val]
        rw [hsum, Finset.sum_ite_eq']
        simp
      · rw [Finset.prod_pow_eq_pow_sum, hidx]

/-! ### Comtet Generating-Function Identity and Rising-Factorial Bound -/

/-- The partition-weighted sum
$a_k(x) = \sum_{i_1 + 2 i_2 + \cdots + k i_k = k} x^{i_1}
\prod_{j=1}^k \frac{1}{i_j! (2j)^{i_j}}$, reducing to $a_k$ when $x = d^{1/2}$. -/
noncomputable def partitionWeightedSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ idx ∈ partitionIndexSet k,
    ∏ j : Fin k,
      (if j.val = 0 then x ^ (idx j).val else 1) /
        (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)

/-- Definition lemma for `partitionWeightedSum`. -/
theorem partitionWeightedSum_def (k : ℕ) (x : ℝ) :
    partitionWeightedSum k x =
      ∑ idx ∈ partitionIndexSet k,
        ∏ j : Fin k,
          (if j.val = 0 then x ^ (idx j).val else 1) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
  rw [partitionWeightedSum]

@[simp]
theorem partitionWeightedSum_zero (x : ℝ) : partitionWeightedSum 0 x = 1 := by
  have huniv : partitionIndexSet 0 = Finset.univ := by
    ext idx
    simp only [mem_partitionIndexSet, Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_univ]
  simp [partitionWeightedSum, huniv]

/-- Comtet's generating-function formula for the partition sum $a_k(x)$:
$a_k(x) = \sum_{l=0}^k \frac{((x-1)/2)^l}{l!} \frac{(1/2)_{k-l}}{(k-l)!}$. -/
theorem comtet_partition_sum_eq (k : ℕ) (x : ℝ) :
    partitionWeightedSum k x =
      ∑ l ∈ Finset.range (k + 1),
        (((x - 1) / 2) ^ l / (l.factorial : ℝ)) *
          (risingFactorial (1 / 2) (k - l) / ((k - l).factorial : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    simp
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  apply Complex.ofReal_injective
  let c : ℂ := x
  let f₁ : ℂ → ℂ := fun u ↦ Complex.exp (((c - 1) / 2) * u) * (1 / (1 - u) ^ (1 / 2 : ℂ))
  let t : Fin k → ℂ := fun j ↦ if j.val = 0 then c else 1
  let f₂ : ℂ → ℂ := fun u ↦
    ∏ j : Fin k, Complex.exp ((t j / (2 * ((j.val + 1 : ℕ) : ℂ))) * u ^ (j.val + 1))
  let a₁ : ℕ → ℂ := fun n ↦
    ∑ l ∈ Finset.range (n + 1),
      (((c - 1) / 2) ^ l / (l.factorial : ℂ)) *
        Ring.choose ((1 / 2 : ℂ) + ((n - l : ℕ) : ℂ) - 1) (n - l)
  have hf₁_ps : HasFPowerSeriesOnBall f₁ (.ofScalars ℂ a₁) 0 1 := by
    have hexp := (hasFPowerSeriesOnBall_exp_monomial ((c - 1) / 2) le_rfl).mono
      zero_lt_one le_top
    have hexp' : HasFPowerSeriesOnBall (fun u : ℂ ↦ Complex.exp (((c - 1) / 2) * u))
        (.ofScalars ℂ fun l ↦ ((c - 1) / 2) ^ l / (l.factorial : ℂ)) 0 1 := by
      have hser :
          (FormalMultilinearSeries.ofScalars ℂ fun l ↦
            if 1 ∣ l then ((c - 1) / 2) ^ (l / 1) / ((l / 1).factorial : ℂ) else 0) =
          FormalMultilinearSeries.ofScalars ℂ fun l ↦ ((c - 1) / 2) ^ l / (l.factorial : ℂ) := by
        congr 1
        ext l
        simp
      simpa [hser] using hexp
    have hbin := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℂ)
    exact hasFPowerSeriesOnBall_ofScalars_mul hexp' hbin
  let b : Fin k → ℕ → ℂ := fun j m ↦
    if (j.val + 1) ∣ m then
      (t j / (2 * ((j.val + 1 : ℕ) : ℂ))) ^ (m / (j.val + 1)) /
        (((m / (j.val + 1)).factorial : ℂ))
    else 0
  let a₂ : ℕ → ℂ := fun n ↦
    ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
      (fun m ↦ ∑ j : Fin k, m j = n),
      ∏ j : Fin k, b j (m j)
  have hf₂_ps : HasFPowerSeriesOnBall f₂ (.ofScalars ℂ a₂) 0 1 :=
    hasFPowerSeriesOnBall_fin_prod k
      (fun j u ↦ Complex.exp ((t j / (2 * ((j.val + 1 : ℕ) : ℂ))) * u ^ (j.val + 1))) b
      zero_lt_one fun j ↦
        (hasFPowerSeriesOnBall_exp_monomial (t j / (2 * ((j.val + 1 : ℕ) : ℂ)))
          (by omega)).mono zero_lt_one le_top
  have hrel : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      f₂ u - f₁ u = f₁ u *
        (Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
          (1 - u) ^ (1 / 2 : ℂ) - 1) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have h1u_ne : 1 - u ≠ 0 := Complex.slitPlane_ne_zero (by
      simpa [sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one (by simpa using hu : ‖-u‖ < 1))
    have hcp_ne : (1 - u) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h1u_ne]
      exact Complex.exp_ne_zero _
    have hsum_t : (∑ j : Fin k, (t j / (2 * ((j.val + 1 : ℕ) : ℂ))) * u ^ (j.val + 1)) =
        ((c - 1) / 2) * u +
          (1 / 2 : ℂ) * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ) := by
      have hsplit0 : ((c - 1) / 2) * u =
          ∑ j : Fin k, if j = ⟨0, hk1⟩ then ((c - 1) / 2) * u ^ (j.val + 1) else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hsplit0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : j.val = 0
      · have hj' : j = ⟨0, hk1⟩ := Fin.ext hj0
        simp [t, hj']
        ring
      · have hj' : j ≠ ⟨0, hk1⟩ := fun h ↦ hj0 (congrArg Fin.val h)
        simp [t, hj0, hj']
        ring
    have hf₂_eq : f₂ u = Complex.exp (((c - 1) / 2) * u) *
        Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) := by
      dsimp only [f₂]
      rw [← Complex.exp_sum, hsum_t, Complex.exp_add]
    rw [hf₂_eq]
    dsimp only [f₁]
    field_simp [hcp_ne]
  have hderiv_k : iteratedDeriv k f₂ 0 = iteratedDeriv k f₁ 0 := by
    have hsub : iteratedDeriv k (fun u : ℂ ↦ f₂ u - f₁ u) 0 = 0 := by
      have hev : (fun u : ℂ ↦ f₂ u - f₁ u) =ᶠ[nhds 0] fun u : ℂ ↦ f₁ u *
          (Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
            (1 - u) ^ (1 / 2 : ℂ) - 1) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) hrel
      rw [hev.iteratedDeriv_eq]
      have hg_an : AnalyticAt ℂ
          (fun u : ℂ ↦
            Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
              (1 - u) ^ (1 / 2 : ℂ) - 1) 0 :=
        ((AnalyticAt.cexp (by fun_prop)).mul
          (one_sub_cpow_hasFPowerSeriesOnBall (1 / 2 : ℂ)).analyticAt).sub analyticAt_const
      rw [iteratedDeriv_fun_mul hf₁_ps.analyticAt.contDiffAt hg_an.contDiffAt]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [exp_log_series_remainder_order (1 / 2 : ℂ) (k - r) (by omega), mul_zero]
    rw [iteratedDeriv_fun_sub hf₂_ps.analyticAt.contDiffAt
      hf₁_ps.analyticAt.contDiffAt] at hsub
    exact sub_eq_zero.mp hsub
  rw [iteratedDeriv_ofScalars_zero hf₂_ps k, iteratedDeriv_ofScalars_zero hf₁_ps k] at hderiv_k
  have ha_eq : a₂ k = a₁ k :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hderiv_k
  have ha₁_cast :
      a₁ k = ((∑ l ∈ Finset.range (k + 1),
        (((x - 1) / 2) ^ l / (l.factorial : ℝ)) *
          (risingFactorial (1 / 2) (k - l) / ((k - l).factorial : ℝ)) : ℝ) : ℂ) := by
    simp only [a₁, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, c]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hfac_ne : (((k - l).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - l))
    rw [eq_div_iff hfac_ne, mul_comm, ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose,
      descPochhammer_smeval_eq_ascPochhammer]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [risingFactorial_def, ← hhalf, ascPochhammer_eval_ofReal]
  have ha₂_cast : a₂ k = (partitionWeightedSum k x : ℂ) := by
    let S_all := (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
      (fun m ↦ ∑ j : Fin k, m j = k)
    let S_dvd := S_all.filter (fun m ↦ ∀ j : Fin k, (j.val + 1) ∣ m j)
    have ha₂_sub : a₂ k = ∑ m ∈ S_dvd, ∏ j : Fin k, b j (m j) := by
      refine (Finset.sum_subset (Finset.filter_subset _ S_all) ?_).symm
      intro m hm hndvd
      rw [Finset.mem_filter] at hndvd
      push Not at hndvd
      obtain ⟨j₀, hj₀⟩ := hndvd hm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [b, hj₀])
    rw [ha₂_sub, sum_piFinset_dvd_eq_partitionIndexSet k fun m ↦ ∏ j : Fin k, b j (m j)]
    simp only [partitionWeightedSum_def, Complex.ofReal_sum, Complex.ofReal_prod,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [b, dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < j.val + 1)]
    by_cases hj0 : j.val = 0
    · simp only [t, c, hj0, ↓reduceIte, zero_add, Nat.cast_one]
      push_cast
      norm_num
      rw [div_pow]
      ring
    · simp only [t, hj0, ↓reduceIte, Complex.ofReal_one]
      push_cast
      ring
  rw [← ha₂_cast, ha_eq, ha₁_cast]

/-- Vandermonde-type convolution identity for rising factorials:
$\sum_{l=0}^k \frac{(v_1)_l}{l!} \frac{(v_2)_{k-l}}{(k-l)!} = \frac{(v_1 + v_2)_k}{k!}$. -/
theorem risingFactorial_convolution (v₁ v₂ : ℝ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
      (risingFactorial v₁ l / (l.factorial : ℝ)) *
        (risingFactorial v₂ (k - l) / ((k - l).factorial : ℝ)) =
      risingFactorial (v₁ + v₂) k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hk_ne
    have hrhs :
        ((k + 1 : ℕ) : ℝ) * (risingFactorial (v₁ + v₂) (k + 1) / ((k + 1).factorial : ℝ)) =
        (v₁ + v₂ + k) * (risingFactorial (v₁ + v₂) k / (k.factorial : ℝ)) := by
      rw [risingFactorial_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [hrhs, ← ih, Finset.mul_sum, Finset.mul_sum]
    have hsplit :
        (∑ l ∈ Finset.range (k + 2),
          ((k + 1 : ℕ) : ℝ) *
            ((risingFactorial v₁ l / (l.factorial : ℝ)) *
              (risingFactorial v₂ (k + 1 - l) / ((k + 1 - l).factorial : ℝ)))) =
        (∑ l ∈ Finset.range (k + 2),
          (l : ℝ) * (risingFactorial v₁ l / (l.factorial : ℝ)) *
            (risingFactorial v₂ (k + 1 - l) / ((k + 1 - l).factorial : ℝ))) +
        (∑ l ∈ Finset.range (k + 2),
          (risingFactorial v₁ l / (l.factorial : ℝ)) *
            (((k + 1 - l : ℕ) : ℝ) *
              (risingFactorial v₂ (k + 1 - l) / ((k + 1 - l).factorial : ℝ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hcast : ((k + 1 : ℕ) : ℝ) = (l : ℝ) + ((k + 1 - l : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).symm
      rw [hcast]
      ring
    rw [hsplit, Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ (k + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, mul_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hsub1 : k + 1 - (l + 1) = k - l := by omega
    have hsub2 : k + 1 - l = (k - l) + 1 := by omega
    rw [hsub1, hsub2, risingFactorial_succ v₁ l, risingFactorial_succ v₂ (k - l),
      Nat.factorial_succ l, Nat.factorial_succ (k - l), Nat.cast_mul, Nat.cast_mul]
    have h1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (((k - l) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have h4 : ((k - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - l))
    field_simp [h1, h2, h3, h4]
    have hlk_cast : (l : ℝ) + ((k - l : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hlk
    rw [← hlk_cast]
    ring

private lemma pow_le_risingFactorial {a : ℝ} (ha : 0 ≤ a) (l : ℕ) :
    a ^ l ≤ risingFactorial a l := by
  induction l with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, risingFactorial_succ]
    exact mul_le_mul ih (by linarith) ha (risingFactorial_pos_of_nonneg ha m)
where
  risingFactorial_pos_of_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ risingFactorial b n := by
    induction n with
    | zero => simp
    | succ r ihr => rw [risingFactorial_succ]; exact mul_nonneg ihr (by positivity)

/-- Upper bound for the partition-weighted sum: for $x \ge 1$,
$a_k(x) \le \frac{(x/2)_k}{k!}$. -/
theorem comtet_partition_sum_le_risingFactorial (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    partitionWeightedSum k x ≤ risingFactorial (x / 2) k / (k.factorial : ℝ) := by
  rw [comtet_partition_sum_eq]
  have hx1 : 0 ≤ (x - 1) / 2 := by linarith
  have hconv := risingFactorial_convolution ((x - 1) / 2) (1 / 2) k
  rw [show (x - 1) / 2 + 1 / 2 = x / 2 by ring] at hconv
  rw [← hconv]
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_risingFactorial hx1 l) (Nat.cast_nonneg _))
    (div_nonneg (risingFactorial_pos (by norm_num) (k - l)).le (Nat.cast_nonneg _))

/-- Upper bound on the one-part zonal polynomial: for $d \ge 1$ and $S$ real symmetric,
$|C_{(k)}(S)| \le \frac{(d^{1/2}/2)_k}{(1/2)_k} \|S\|_F^k$. -/
theorem abs_zonalPolyOnePart_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    |zonalPolyOnePart k S| ≤
      (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial (1 / 2) k) * ‖S‖ ^ k := by
  by_cases hk : k = 0
  · subst hk
    simp
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  rw [zonalPolyOnePart_def]
  have hpref : 0 ≤ (k.factorial : ℝ) / risingFactorial (1 / 2) k :=
    div_nonneg (Nat.cast_nonneg _) (risingFactorial_pos (by norm_num) k).le
  rw [abs_mul, abs_of_nonneg hpref]
  have hsum_le :
      |∑ idx ∈ partitionIndexSet k,
        ∏ j : Fin k,
          ((S ^ (j.val + 1)).trace ^ (idx j).val) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)| ≤
      partitionWeightedSum k (Real.sqrt (d : ℝ)) * ‖S‖ ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [partitionWeightedSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun idx hidx ↦ ?_
    rw [Finset.abs_prod]
    let w : Fin k → ℝ := fun j ↦
      1 / (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)
    have hlhs :
        (∏ j : Fin k,
          |((S ^ (j.val + 1)).trace ^ (idx j).val) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)|) =
        (∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ (idx j).val) * ∏ j : Fin k, w j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hden_pos :
          0 < (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
        positivity
      rw [abs_div, abs_pow, abs_of_pos hden_pos, mul_one_div]
    have hrhs :
        (∏ j : Fin k,
          (if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
          ‖S‖ ^ k =
        ((d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ k) * ∏ j : Fin k, w j := by
      have hprod_d :
          (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) =
            (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) := by
        have heq :
            (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) =
            ∏ j : Fin k, if j = ⟨0, hk1⟩ then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = ⟨0, hk1⟩
          · simp [hj0]
          · simp [hj0, show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
        rw [heq, Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg d)]
        ring_nf
      have hsplit :
          (∏ j : Fin k,
            (if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) /
              (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
          (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) *
            ∏ j : Fin k, w j := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by simp only [w, div_eq_mul_inv, one_mul]
      rw [hsplit, hprod_d]
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right (symm_trace_prod_bound hS hk1 hidx)
      (Finset.prod_nonneg fun j _ ↦ by positivity)
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
  calc
    ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
        |∑ idx ∈ partitionIndexSet k,
          ∏ j : Fin k,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)|
        ≤ ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
            (partitionWeightedSum k (Real.sqrt (d : ℝ)) * ‖S‖ ^ k) :=
      mul_le_mul_of_nonneg_left hsum_le hpref
    _ ≤ ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
          ((risingFactorial (Real.sqrt (d : ℝ) / 2) k / (k.factorial : ℝ)) * ‖S‖ ^ k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (comtet_partition_sum_le_risingFactorial k hsqrt_ge)
          (pow_nonneg (norm_nonneg S) k)) hpref
    _ = (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial (1 / 2) k) * ‖S‖ ^ k := by
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hkf_ne]

/-! ### Rising-Factorial Ratio Inequality -/

private lemma gamma1_gt_one : (1 : ℝ) < gamma1 := by
  rw [gamma1_def]
  have h3 : (1 : ℝ) < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

private lemma two_gamma1_sq_sub_one : 2 * gamma1 ^ 2 - 1 = 2 * gamma1 := by
  rw [gamma1_def]
  linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma step_ratio_bound {j : ℕ} (hj : 1 ≤ j) {d : ℝ} (hd : 1 ≤ d) :
    (Real.sqrt d + 2 * (j : ℝ)) / (d + 2 * (j : ℝ)) ≤
      gamma1 * Real.sqrt (j : ℝ) * d ^ (-(1 : ℝ) / 2) := by
  set t : ℝ := Real.sqrt d
  set s : ℝ := Real.sqrt (j : ℝ)
  have ht_ge : 1 ≤ t := Real.sqrt_one ▸ Real.sqrt_le_sqrt hd
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
  have ht_sq : t ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs_ge : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hj)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hs_sq : s ^ 2 = (j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg j)
  have hd_pos : 0 < d := by linarith
  have hden_pos : 0 < d + 2 * (j : ℝ) := by positivity
  have hrpow_inv : d ^ (-(1 : ℝ) / 2) = t⁻¹ := by
    rw [show t = d ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow d, ← Real.rpow_neg hd_pos.le]
    ring_nf
  rw [hrpow_inv, div_le_iff₀ hden_pos]
  have hg1 := gamma1_gt_one
  have hA : 0 < gamma1 * s - 1 := by nlinarith
  have hdisc :
      4 * (gamma1 * s - 1) *
        ((gamma1 * s - 1) * t ^ 2 - 2 * (j : ℝ) * t + 2 * (j : ℝ) * gamma1 * s) =
      (2 * (gamma1 * s - 1) * t - 2 * (j : ℝ)) ^ 2 +
        8 * (j : ℝ) * gamma1 * s * (s - 1) := by
    have hg2 : gamma1 ^ 2 = gamma1 + 1 / 2 := by linarith [two_gamma1_sq_sub_one]
    ring_nf
    rw [hs_sq, hg2]
    ring
  have hnonneg :
      0 ≤ (2 * (gamma1 * s - 1) * t - 2 * (j : ℝ)) ^ 2 + 8 * (j : ℝ) * gamma1 * s * (s - 1) := by
    have hterm2 : 0 ≤ 8 * (j : ℝ) * gamma1 * s * (s - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hs_ge)
    linarith [sq_nonneg (2 * (gamma1 * s - 1) * t - 2 * (j : ℝ))]
  have hquad : 0 ≤ (gamma1 * s - 1) * t ^ 2 - 2 * (j : ℝ) * t + 2 * (j : ℝ) * gamma1 * s := by
    nlinarith
  have hmul : (t + 2 * (j : ℝ)) * t ≤ (gamma1 * s * t⁻¹ * (t ^ 2 + 2 * (j : ℝ))) * t := by
    have h1 : gamma1 * s * t⁻¹ * (t ^ 2 + 2 * (j : ℝ)) * t =
        gamma1 * s * (t ^ 2 + 2 * (j : ℝ)) := by
      field_simp [ht_pos.ne']
    rw [h1]
    linarith
  rw [← ht_sq]
  exact le_of_mul_le_mul_right hmul ht_pos

/-- Rising-factorial ratio bound: for all $k \ge 1$ and $d \ge 1$,
$\frac{(d^{1/2}/2)_k}{(d/2)_k} \le \gamma_1^{k-1} ((k-1)!)^{1/2} d^{-k/2}$. -/
theorem risingFactorial_half_sqrt_div_le {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 1 ≤ d) :
    risingFactorial (Real.sqrt d / 2) k / risingFactorial (d / 2) k ≤
      gamma1 ^ (k - 1) * Real.sqrt ((k - 1).factorial : ℝ) * d ^ (-(k : ℝ) / 2) := by
  have hd_pos : 0 < d := by linarith
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, one_mul,
      risingFactorial_one]
    rw [show (Real.sqrt d / 2) / (d / 2) = Real.sqrt d / d by ring, Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one d]
    rw [← Real.rpow_sub hd_pos]
    norm_num
  | succ j hj ih =>
    rw [risingFactorial_succ (Real.sqrt d / 2) j, risingFactorial_succ (d / 2) j]
    have hstep_eq :
        (risingFactorial (Real.sqrt d / 2) j * (Real.sqrt d / 2 + (j : ℝ))) /
          (risingFactorial (d / 2) j * (d / 2 + (j : ℝ))) =
        (risingFactorial (Real.sqrt d / 2) j / risingFactorial (d / 2) j) *
          ((Real.sqrt d + 2 * (j : ℝ)) / (d + 2 * (j : ℝ))) := by
      have h1 : risingFactorial (d / 2) j ≠ 0 := (risingFactorial_pos (by linarith) j).ne'
      have h2 : d / 2 + (j : ℝ) ≠ 0 := by positivity
      have h3 : d + 2 * (j : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    rw [hstep_eq]
    have hg1 := gamma1_gt_one
    calc
      (risingFactorial (Real.sqrt d / 2) j / risingFactorial (d / 2) j) *
          ((Real.sqrt d + 2 * (j : ℝ)) / (d + 2 * (j : ℝ)))
          ≤ (gamma1 ^ (j - 1) * Real.sqrt ((j - 1).factorial : ℝ) * d ^ (-(j : ℝ) / 2)) *
              ((Real.sqrt d + 2 * (j : ℝ)) / (d + 2 * (j : ℝ))) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ (gamma1 ^ (j - 1) * Real.sqrt ((j - 1).factorial : ℝ) * d ^ (-(j : ℝ) / 2)) *
            (gamma1 * Real.sqrt (j : ℝ) * d ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (step_ratio_bound hj hd) (by positivity)
      _ = gamma1 ^ (j + 1 - 1) * Real.sqrt ((j + 1 - 1).factorial : ℝ) *
            d ^ (-((j + 1 : ℕ) : ℝ) / 2) := by
        rw [Nat.add_sub_cancel j 1]
        have hpow_g : gamma1 ^ (j - 1) * gamma1 = gamma1 ^ j := by
          conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        have hsqrt_f :
            Real.sqrt ((j - 1).factorial : ℝ) * Real.sqrt (j : ℝ) =
              Real.sqrt (j.factorial : ℝ) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, mul_comm,
            Nat.mul_factorial_pred (by omega)]
        have hrpow_d :
            d ^ (-(j : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) = d ^ (-((j + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add hd_pos, Nat.cast_add, Nat.cast_one]
          ring_nf
        calc
          (gamma1 ^ (j - 1) * Real.sqrt ((j - 1).factorial : ℝ) * d ^ (-(j : ℝ) / 2)) *
              (gamma1 * Real.sqrt (j : ℝ) * d ^ (-(1 : ℝ) / 2))
              = (gamma1 ^ (j - 1) * gamma1) *
                  (Real.sqrt ((j - 1).factorial : ℝ) * Real.sqrt (j : ℝ)) *
                  (d ^ (-(j : ℝ) / 2) * d ^ (-(1 : ℝ) / 2)) := by ring
          _ = gamma1 ^ j * Real.sqrt (j.factorial : ℝ) * d ^ (-((j + 1 : ℕ) : ℝ) / 2) := by
            rw [hpow_g, hsqrt_f, hrpow_d]

end Papers.arxiv_2303_10290
