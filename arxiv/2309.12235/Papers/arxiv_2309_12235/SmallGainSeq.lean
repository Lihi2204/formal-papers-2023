module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Partial $\ell_2$ Sequence Norms, Contraction Small-Gain, and Quadratic Boundedness

This module establishes the scalar sequence inequalities used in the consensus and convergence
analysis of the distributed conjugate gradient algorithm:

1. **Partial $\ell_2$ norm**: `l2PartialNorm u k = √(∑ l ∈ Finset.range (k + 1), (u l) ^ 2)`
   together with its monotonicity, subadditivity (Minkowski), positive homogeneity, Cauchy–Schwarz
   bound, shift bound, and convergence to `0` under uniform partial-norm bounds.
2. **Contraction recurrence bound** (Xu et al. 2015): for a nonnegative sequence `ν` and a real
   sequence `ω` satisfying `ν (k + 1) ≤ lam * ν k + ω k` with `0 ≤ lam < 1`, the partial $\ell_2$
   norm of `ν` is bounded affinely by that of `ω` with gain `√2 / (1 - lam)` and offset
   `ν 0 * √(2 / (1 - lam ^ 2))`.
3. **Small-gain algebraic closure**: elimination of two coupled affine inequalities under the
   small-gain condition `ρ₁ * ρ₃ < 1`.
4. **Quadratic upper bound**: a uniform upper bound on solutions to `0 ≤ a₁ * r ^ 2 + a₂ * r + c`
   with `a₁ < 0` and `0 ≤ c`, yielding convergence to `0` for nonnegative sequences whose partial
   $\ell_2$ norms satisfy such a quadratic inequality.

## Main declarations

- `l2PartialNorm`: partial $\ell_2$ norm of a real sequence up to index `k`.
- `l2PartialNorm_add_le`: Minkowski triangle inequality for `l2PartialNorm`.
- `sum_mul_le_l2PartialNorm_mul`: Cauchy–Schwarz inequality for `l2PartialNorm`.
- `tendsto_zero_of_l2PartialNorm_bdd`: uniform bound on `l2PartialNorm u` implies `u k → 0`.
- `l2PartialNorm_le_of_contraction`: contraction recurrence bound for `l2PartialNorm ν (k + 1)`.
- `l2PartialNorm_le_of_contraction_all`: unified contraction bound for all `t : ℕ`.
- `smallGain_solve_two`: elimination of a two-variable small-gain system.
- `le_quadratic_root_of_nonneg`: explicit root bound for a concave quadratic inequality.
- `tendsto_zero_of_quadratic_l2_bound`: boundedness and convergence to `0` from a quadratic
  inequality on `l2PartialNorm`.

## Source correspondence

- `appendix.tex`, lines 142–217 (partial $\ell_2$ norms,
  contraction lemma citing Xu et al. 2015, and two-variable small-gain elimination).
- `appendix.tex`, lines 331–356 (`\label{eq:R_Sequence_lim}`, quadratic upper bound and
  monotone convergence to `0`).

## Formalization Notes

In `appendix.tex` line 217 of `arXiv:2309.12235v1`, the denominators of `μ_{zr}` and `μ_{zc}`
omit `1 -` before `ρ_{zx} ρ_{xz}`; `smallGain_solve_two` proves the corrected denominator
`1 - ρ₁ * ρ₃` for both variables.
-/

namespace Papers.arxiv_2309_12235

@[expose] public section

/-! ### Partial $\ell_2$ Norm of a Scalar Sequence -/

/-- The partial $\ell_2$ norm `√(∑ l ∈ Finset.range (k + 1), (u l) ^ 2)` of a real sequence `u`
up to index `k`. -/
noncomputable def l2PartialNorm (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.range (k + 1), (u l) ^ 2)

/-- Definitional unfolding of `l2PartialNorm`. -/
theorem l2PartialNorm_def (u : ℕ → ℝ) (k : ℕ) :
    l2PartialNorm u k = Real.sqrt (∑ l ∈ Finset.range (k + 1), (u l) ^ 2) := rfl

private lemma sum_sq_nonneg (u : ℕ → ℝ) (n : ℕ) :
    0 ≤ ∑ l ∈ Finset.range n, (u l) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The partial $\ell_2$ norm is nonnegative. -/
theorem l2PartialNorm_nonneg (u : ℕ → ℝ) (k : ℕ) : 0 ≤ l2PartialNorm u k :=
  Real.sqrt_nonneg _

/-- The square of `l2PartialNorm u k` equals the sum of squares over `0, ..., k`. -/
@[simp, grind =]
theorem l2PartialNorm_sq (u : ℕ → ℝ) (k : ℕ) :
    (l2PartialNorm u k) ^ 2 = ∑ l ∈ Finset.range (k + 1), (u l) ^ 2 :=
  Real.sq_sqrt (sum_sq_nonneg u (k + 1))

/-- At `k = 0`, `l2PartialNorm u 0` equals `|u 0|`. -/
@[simp, grind =]
theorem l2PartialNorm_zero (u : ℕ → ℝ) : l2PartialNorm u 0 = |u 0| := by
  simp [l2PartialNorm_def, Real.sqrt_sq_eq_abs]

/-- At `k = 0`, `l2PartialNorm u 0 = u 0` when `0 ≤ u 0`. -/
theorem l2PartialNorm_zero_of_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u 0) :
    l2PartialNorm u 0 = u 0 := by
  rw [l2PartialNorm_zero, abs_of_nonneg hu]

/-- `l2PartialNorm u` is monotone in the truncation index `k`. -/
theorem l2PartialNorm_mono (u : ℕ → ℝ) : Monotone (l2PartialNorm u) := by
  intro j k hjk
  rw [l2PartialNorm_def, l2PartialNorm_def]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hjk 1))
    fun _ _ _ ↦ sq_nonneg _

/-- Cauchy–Schwarz inequality for partial $\ell_2$ norms. -/
theorem sum_mul_le_l2PartialNorm_mul (u v : ℕ → ℝ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), u l * v l ≤ l2PartialNorm u k * l2PartialNorm v k := by
  have hcs :
      (∑ l ∈ Finset.range (k + 1), u l * v l) ^ 2 ≤
        (∑ l ∈ Finset.range (k + 1), (u l) ^ 2) * (∑ l ∈ Finset.range (k + 1), (v l) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1)) u v
  have hrhs :
      (l2PartialNorm u k * l2PartialNorm v k) ^ 2 =
        (∑ l ∈ Finset.range (k + 1), (u l) ^ 2) * (∑ l ∈ Finset.range (k + 1), (v l) ^ 2) := by
    rw [mul_pow, l2PartialNorm_sq, l2PartialNorm_sq]
  have hnonneg : 0 ≤ l2PartialNorm u k * l2PartialNorm v k :=
    mul_nonneg (l2PartialNorm_nonneg u k) (l2PartialNorm_nonneg v k)
  nlinarith [sq_abs (∑ l ∈ Finset.range (k + 1), u l * v l),
    le_abs_self (∑ l ∈ Finset.range (k + 1), u l * v l)]

/-- Minkowski (triangle) inequality for `l2PartialNorm`. -/
theorem l2PartialNorm_add_le (u v : ℕ → ℝ) (k : ℕ) :
    l2PartialNorm (fun l ↦ u l + v l) k ≤ l2PartialNorm u k + l2PartialNorm v k := by
  have hnonneg := add_nonneg (l2PartialNorm_nonneg u k) (l2PartialNorm_nonneg v k)
  rw [← Real.sqrt_sq hnonneg, l2PartialNorm_def]
  apply Real.sqrt_le_sqrt
  have hexp : ∑ l ∈ Finset.range (k + 1), (u l + v l) ^ 2 =
      (∑ l ∈ Finset.range (k + 1), (u l) ^ 2) + 2 * (∑ l ∈ Finset.range (k + 1), u l * v l) +
      (∑ l ∈ Finset.range (k + 1), (v l) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hcs := sum_mul_le_l2PartialNorm_mul u v k
  have hsq : (l2PartialNorm u k + l2PartialNorm v k) ^ 2 =
      (∑ l ∈ Finset.range (k + 1), (u l) ^ 2) + 2 * (l2PartialNorm u k * l2PartialNorm v k) +
      (∑ l ∈ Finset.range (k + 1), (v l) ^ 2) := by
    rw [add_sq, l2PartialNorm_sq, l2PartialNorm_sq]; ring
  linarith

/-- Homogeneity of `l2PartialNorm` under scalar multiplication. -/
@[simp]
theorem l2PartialNorm_const_mul (c : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    l2PartialNorm (fun l ↦ c * u l) k = |c| * l2PartialNorm u k := by
  rw [l2PartialNorm_def, l2PartialNorm_def]
  have hsum :
      ∑ l ∈ Finset.range (k + 1), (c * u l) ^ 2 =
        c ^ 2 * ∑ l ∈ Finset.range (k + 1), (u l) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Homogeneity of `l2PartialNorm` under multiplication by a nonnegative scalar. -/
theorem l2PartialNorm_const_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) (k : ℕ) :
    l2PartialNorm (fun l ↦ c * u l) k = c * l2PartialNorm u k := by
  rw [l2PartialNorm_const_mul, abs_of_nonneg hc]

/-- Pointwise comparison of nonnegative sequences preserves `l2PartialNorm`. -/
theorem l2PartialNorm_le_of_le {u v : ℕ → ℝ} {k : ℕ}
    (hu : ∀ l ≤ k, 0 ≤ u l) (huv : ∀ l ≤ k, u l ≤ v l) :
    l2PartialNorm u k ≤ l2PartialNorm v k := by
  rw [l2PartialNorm_def, l2PartialNorm_def]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  exact pow_le_pow_left₀ (hu l hlk) (huv l hlk) 2

/-- Shifting a sequence forward by one index does not exceed the next partial $\ell_2$ norm. -/
theorem l2PartialNorm_shift_le (u : ℕ → ℝ) (k : ℕ) :
    l2PartialNorm (fun l ↦ u (l + 1)) k ≤ l2PartialNorm u (k + 1) := by
  rw [l2PartialNorm_def, l2PartialNorm_def]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_range_succ' (fun l ↦ (u l) ^ 2) (k + 1)]
  linarith [sq_nonneg (u 0)]

/-- A uniform upper bound on `l2PartialNorm u` implies summability of `(u l) ^ 2`. -/
theorem summable_sq_of_l2PartialNorm_bdd {u : ℕ → ℝ} (hbdd : ∃ M, ∀ k, l2PartialNorm u k ≤ M) :
    Summable (fun l ↦ (u l) ^ 2) := by
  rcases hbdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (l2PartialNorm_nonneg u 0) (hM 0)
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := M ^ 2) fun n ↦ ?_
  cases n with
  | zero =>
    simp [sq_nonneg M]
  | succ k =>
    calc
      ∑ l ∈ Finset.range (k + 1), (u l) ^ 2 = (l2PartialNorm u k) ^ 2 :=
        (l2PartialNorm_sq u k).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (l2PartialNorm_nonneg u k) (hM k) 2

/-- A uniformly bounded sequence of partial $\ell_2$ norms converges to a finite limit. -/
theorem exists_tendsto_l2PartialNorm_of_bdd {u : ℕ → ℝ}
    (hbdd : ∃ M, ∀ k, l2PartialNorm u k ≤ M) :
    ∃ L, Filter.Tendsto (l2PartialNorm u) Filter.atTop (nhds L) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨⨆ k, l2PartialNorm u k, tendsto_atTop_ciSup (l2PartialNorm_mono u) ?_⟩
  exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩

/-- If `u` is nonnegative and `l2PartialNorm u` is uniformly bounded, then `u k → 0`. -/
theorem tendsto_zero_of_l2PartialNorm_bdd {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hbdd : ∃ M, ∀ k, l2PartialNorm u k ≤ M) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k ↦ (u k) ^ 2) Filter.atTop (nhds 0) :=
    (summable_sq_of_l2PartialNorm_bdd hbdd).tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt ((u k) ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (hu k)

/-! ### Contraction Recurrence Bound (Xu et al. 2015) -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hne : r ≠ 1 := ne_of_lt hr1
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hne n]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have h1 : r - 1 = -(1 - r) := by ring
    rw [h1, div_neg]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)

private lemma contraction_iter_bound {ν ω : ℕ → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hrec : ∀ k, ν (k + 1) ≤ lam * ν k + ω k) :
    ∀ l, ν l ≤ lam ^ l * ν 0 + ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    have hstep := le_trans (hrec l) (add_le_add_left (mul_le_mul_of_nonneg_left ih hlam0) (ω l))
    rw [Finset.sum_range_succ]
    have hmul_sum : lam * ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j =
        ∑ j ∈ Finset.range l, lam ^ (l - j) * ω j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl : j < l := Finset.mem_range.mp hj
      rw [show lam * (lam ^ (l - 1 - j) * ω j) = lam ^ (l - 1 - j + 1) * ω j by
        rw [pow_succ]; ring, show l - 1 - j + 1 = l - j by omega]
    have hpow : lam * (lam ^ l * ν 0) = lam ^ (l + 1) * ν 0 := by rw [pow_succ]; ring
    have hlast : lam ^ (l - l) * ω l = ω l := by simp
    simp only [Nat.add_sub_cancel]
    linarith [mul_add lam (lam ^ l * ν 0) (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j)]

private lemma conv_sq_le {ω : ℕ → ℝ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (l : ℕ) :
    (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j) ^ 2 ≤
      (1 / (1 - lam)) * ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 := by
  have hsplit :
      ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j =
        ∑ j ∈ Finset.range l,
          Real.sqrt (lam ^ (l - 1 - j)) * (Real.sqrt (lam ^ (l - 1 - j)) * ω j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hlam0 _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range l)
    (fun j ↦ Real.sqrt (lam ^ (l - 1 - j)))
    (fun j ↦ Real.sqrt (lam ^ (l - 1 - j)) * ω j)
  rw [← hsplit] at hcs
  have hsum1 :
      ∑ j ∈ Finset.range l, (Real.sqrt (lam ^ (l - 1 - j))) ^ 2 =
        ∑ i ∈ Finset.range l, lam ^ i := by
    have h1 :
        ∑ j ∈ Finset.range l, (Real.sqrt (lam ^ (l - 1 - j))) ^ 2 =
          ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg hlam0 _)
    rw [h1]
    exact Finset.sum_range_reflect (fun i ↦ lam ^ i) l
  have hsum2 :
      ∑ j ∈ Finset.range l, (Real.sqrt (lam ^ (l - 1 - j)) * ω j) ^ 2 =
        ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hlam0 _)]
  rw [hsum1, hsum2] at hcs
  have hgeom : ∑ i ∈ Finset.range l, lam ^ i ≤ 1 / (1 - lam) :=
    geom_sum_le_inv_one_sub hlam0 hlam1 l
  have hnonneg2 : 0 ≤ ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hlam0 _) (sq_nonneg _)
  exact le_trans hcs (mul_le_mul_of_nonneg_right hgeom hnonneg2)

private lemma sum_conv_weighted_le {ω : ℕ → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 2), ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 ≤
      (1 / (1 - lam)) * ∑ j ∈ Finset.range (k + 1), (ω j) ^ 2 := by
  have hswap :
      ∑ l ∈ Finset.range (k + 2), ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 =
        ∑ j ∈ Finset.range (k + 1),
          (∑ i ∈ Finset.range (k + 1 - j), lam ^ i) * (ω j) ^ 2 := by
    have hlhs :
        ∑ l ∈ Finset.range (k + 2), ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 =
          ∑ l ∈ Finset.range (k + 2),
            ∑ j ∈ Finset.range (k + 1), if j < l then lam ^ (l - 1 - j) * (ω j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun l _ ↦ l - 1 - j) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
      omega
    · intro i hi
      refine ⟨i + j + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro l _
      rfl
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (geom_sum_le_inv_one_sub hlam0 hlam1 (k + 1 - j)) (sq_nonneg _)

/-- Contraction recurrence bound for partial $\ell_2$ norms (Xu et al. 2015):
if `0 ≤ lam < 1`, `∀ k, 0 ≤ ν k`, and `∀ k, ν (k + 1) ≤ lam * ν k + ω k`, then for every `k : ℕ`,
`l2PartialNorm ν (k + 1) ≤ (√2 / (1 - lam)) * l2PartialNorm ω k + ν 0 * √(2 / (1 - lam ^ 2))`. -/
theorem l2PartialNorm_le_of_contraction {ν ω : ℕ → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hν : ∀ k, 0 ≤ ν k) (hrec : ∀ k, ν (k + 1) ≤ lam * ν k + ω k) (k : ℕ) :
    l2PartialNorm ν (k + 1) ≤
      (Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω k +
        ν 0 * Real.sqrt (2 / (1 - lam ^ 2)) := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlam2_lt : lam ^ 2 < 1 := by nlinarith
  have h1m2 : 0 < 1 - lam ^ 2 := sub_pos.mpr hlam2_lt
  have hiter := contraction_iter_bound hlam0 hrec
  have hpt : ∀ l, (ν l) ^ 2 ≤ 2 * (lam ^ 2) ^ l * (ν 0) ^ 2 +
      2 * (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j) ^ 2 := fun l ↦ by
    have h1 := pow_le_pow_left₀ (hν l) (hiter l) 2
    have hpow : (lam ^ l * ν 0) ^ 2 = (lam ^ 2) ^ l * (ν 0) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
    nlinarith [sq_nonneg (lam ^ l * ν 0 - ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j)]
  have hsum_ν : ∑ l ∈ Finset.range (k + 2), (ν l) ^ 2 ≤
      2 * (∑ l ∈ Finset.range (k + 2), (lam ^ 2) ^ l) * (ν 0) ^ 2 +
      2 * ∑ l ∈ Finset.range (k + 2), (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j) ^ 2 := by
    have hle := Finset.sum_le_sum fun l (_ : l ∈ Finset.range (k + 2)) ↦ hpt l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at hle
    exact hle
  have hterm1 : 2 * (∑ l ∈ Finset.range (k + 2), (lam ^ 2) ^ l) * (ν 0) ^ 2 ≤
      (ν 0 * Real.sqrt (2 / (1 - lam ^ 2))) ^ 2 := by
    have hg := geom_sum_le_inv_one_sub (sq_nonneg lam) hlam2_lt (k + 2)
    have hsq : (ν 0 * Real.sqrt (2 / (1 - lam ^ 2))) ^ 2 =
        2 * (1 / (1 - lam ^ 2)) * (ν 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt h1m2))]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (ν 0))
  have hterm2 :
      2 * ∑ l ∈ Finset.range (k + 2), (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j) ^ 2 ≤
        ((Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω k) ^ 2 := by
    have hcs_sum : ∑ l ∈ Finset.range (k + 2), (∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * ω j) ^ 2 ≤
        (1 / (1 - lam)) * ∑ l ∈ Finset.range (k + 2),
          ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * (ω j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ conv_sq_le hlam0 hlam1 l
    have hcomb := mul_le_mul_of_nonneg_left (le_trans hcs_sum
      (mul_le_mul_of_nonneg_left (sum_conv_weighted_le (ω := ω) hlam0 hlam1 k)
        (div_nonneg zero_le_one (le_of_lt h1m)))) (by norm_num : (0 : ℝ) ≤ 2)
    have hsq : ((Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω k) ^ 2 =
        2 * ((1 / (1 - lam)) * ((1 / (1 - lam)) * ∑ j ∈ Finset.range (k + 1), (ω j) ^ 2)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), l2PartialNorm_sq]; field_simp
    linarith
  set A := (Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω k
  set B := ν 0 * Real.sqrt (2 / (1 - lam ^ 2))
  have hA0 : 0 ≤ A :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (le_of_lt h1m)) (l2PartialNorm_nonneg ω k)
  have hB0 : 0 ≤ B := mul_nonneg (hν 0) (Real.sqrt_nonneg _)
  rw [l2PartialNorm_def, ← Real.sqrt_sq (add_nonneg hA0 hB0)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hA0 hB0])

/-- At index `0`, `l2PartialNorm ν 0` is bounded by the contraction offset
`ν 0 * √(2 / (1 - lam ^ 2))` for any `0 ≤ lam < 1` and `0 ≤ ν 0`. -/
theorem l2PartialNorm_zero_le_contraction_const {ν : ℕ → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hν0 : 0 ≤ ν 0) :
    l2PartialNorm ν 0 ≤ ν 0 * Real.sqrt (2 / (1 - lam ^ 2)) := by
  rw [l2PartialNorm_zero_of_nonneg hν0]
  have h1m2 : 0 < 1 - lam ^ 2 := sub_pos.mpr (by nlinarith)
  have hle : (1 : ℝ) ≤ 2 / (1 - lam ^ 2) := by
    rw [le_div_iff₀ h1m2]
    nlinarith [sq_nonneg lam]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 / (1 - lam ^ 2)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 / (1 - lam ^ 2)) := Real.sqrt_le_sqrt hle
  nlinarith

/-- Unified contraction recurrence bound holding for every truncation index `t : ℕ`:
if `0 ≤ lam < 1` and `ν`, `ω` satisfy `∀ k, 0 ≤ ν k` and `∀ k, ν (k + 1) ≤ lam * ν k + ω k`,
then for every `t : ℕ`,
`l2PartialNorm ν t ≤ (√2 / (1 - lam)) * l2PartialNorm ω t + ν 0 * √(2 / (1 - lam ^ 2))`. -/
theorem l2PartialNorm_le_of_contraction_all {ν ω : ℕ → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hν : ∀ k, 0 ≤ ν k) (hrec : ∀ k, ν (k + 1) ≤ lam * ν k + ω k) (t : ℕ) :
    l2PartialNorm ν t ≤
      (Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω t +
        ν 0 * Real.sqrt (2 / (1 - lam ^ 2)) := by
  have hgain : 0 ≤ Real.sqrt 2 / (1 - lam) :=
    div_nonneg (Real.sqrt_nonneg 2) (le_of_lt (sub_pos.mpr hlam1))
  cases t with
  | zero =>
    have h0 := l2PartialNorm_zero_le_contraction_const (ν := ν) hlam0 hlam1 (hν 0)
    have hterm : 0 ≤ (Real.sqrt 2 / (1 - lam)) * l2PartialNorm ω 0 :=
      mul_nonneg hgain (l2PartialNorm_nonneg ω 0)
    linarith
  | succ k =>
    have hsucc := l2PartialNorm_le_of_contraction hlam0 hlam1 hν hrec k
    have hmono : l2PartialNorm ω k ≤ l2PartialNorm ω (k + 1) :=
      l2PartialNorm_mono ω (Nat.le_succ k)
    have hmul := mul_le_mul_of_nonneg_left hmono hgain
    linarith

/-! ### Small-Gain Algebraic Closure -/

/-- Two-variable small-gain elimination: if `0 ≤ ρ₁`, `0 ≤ ρ₃`, `ρ₁ * ρ₃ < 1`,
`x ≤ ρ₁ * y + ρ₂ * d + c₁`, and `y ≤ ρ₃ * x + ρ₄ * d + c₂`, then both `x` and `y` are bounded
affinely in `d` with denominator `1 - ρ₁ * ρ₃`. -/
theorem smallGain_solve_two {x y d c₁ c₂ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₃ : 0 ≤ ρ₃) (hsg : ρ₁ * ρ₃ < 1)
    (hx : x ≤ ρ₁ * y + ρ₂ * d + c₁) (hy : y ≤ ρ₃ * x + ρ₄ * d + c₂) :
    x ≤ ((ρ₁ * ρ₄ + ρ₂) / (1 - ρ₁ * ρ₃)) * d + (ρ₁ * c₂ + c₁) / (1 - ρ₁ * ρ₃) ∧
    y ≤ ((ρ₃ * ρ₂ + ρ₄) / (1 - ρ₁ * ρ₃)) * d + (ρ₃ * c₁ + c₂) / (1 - ρ₁ * ρ₃) := by
  have hden : 0 < 1 - ρ₁ * ρ₃ := sub_pos.mpr hsg
  have hx' : (1 - ρ₁ * ρ₃) * x ≤ (ρ₁ * ρ₄ + ρ₂) * d + (ρ₁ * c₂ + c₁) := by
    have h1 : ρ₁ * y ≤ ρ₁ * (ρ₃ * x + ρ₄ * d + c₂) := mul_le_mul_of_nonneg_left hy hρ₁
    linarith
  have hy' : (1 - ρ₁ * ρ₃) * y ≤ (ρ₃ * ρ₂ + ρ₄) * d + (ρ₃ * c₁ + c₂) := by
    have h2 : ρ₃ * x ≤ ρ₃ * (ρ₁ * y + ρ₂ * d + c₁) := mul_le_mul_of_nonneg_left hx hρ₃
    linarith
  constructor
  · have hdiv := div_le_div_of_nonneg_right hx' (le_of_lt hden)
    rw [mul_div_cancel_left₀ x (ne_of_gt hden)] at hdiv
    linarith [show ((ρ₁ * ρ₄ + ρ₂) * d + (ρ₁ * c₂ + c₁)) / (1 - ρ₁ * ρ₃) =
      ((ρ₁ * ρ₄ + ρ₂) / (1 - ρ₁ * ρ₃)) * d + (ρ₁ * c₂ + c₁) / (1 - ρ₁ * ρ₃) by ring]
  · have hdiv := div_le_div_of_nonneg_right hy' (le_of_lt hden)
    rw [mul_div_cancel_left₀ y (ne_of_gt hden)] at hdiv
    linarith [show ((ρ₃ * ρ₂ + ρ₄) * d + (ρ₃ * c₁ + c₂)) / (1 - ρ₁ * ρ₃) =
      ((ρ₃ * ρ₂ + ρ₄) / (1 - ρ₁ * ρ₃)) * d + (ρ₃ * c₁ + c₂) / (1 - ρ₁ * ρ₃) by ring]

/-! ### Quadratic Upper Bound Lemma -/

/-- If `a₁ < 0`, `0 ≤ c`, and `0 ≤ a₁ * r ^ 2 + a₂ * r + c`, then `r` is bounded above by the
larger quadratic root `(a₂ + √(a₂ ^ 2 - 4 * a₁ * c)) / (-2 * a₁)`. -/
theorem le_quadratic_root_of_nonneg {a₁ a₂ c r : ℝ}
    (ha₁ : a₁ < 0) (hc : 0 ≤ c) (hquad : 0 ≤ a₁ * r ^ 2 + a₂ * r + c) :
    r ≤ (a₂ + Real.sqrt (a₂ ^ 2 - 4 * a₁ * c)) / (-2 * a₁) := by
  have hden : 0 < -2 * a₁ := by linarith
  have hdisc : 0 ≤ a₂ ^ 2 - 4 * a₁ * c := by nlinarith [sq_nonneg a₂]
  have hsq : (-2 * a₁ * r - a₂) ^ 2 ≤ (Real.sqrt (a₂ ^ 2 - 4 * a₁ * c)) ^ 2 := by
    rw [Real.sq_sqrt hdisc]
    have hcomp :
        (-2 * a₁ * r - a₂) ^ 2 - (a₂ ^ 2 - 4 * a₁ * c) =
          4 * a₁ * (a₁ * r ^ 2 + a₂ * r + c) := by ring
    nlinarith
  have hlin : -2 * a₁ * r - a₂ ≤ Real.sqrt (a₂ ^ 2 - 4 * a₁ * c) := by
    have hsqrt0 : 0 ≤ Real.sqrt (a₂ ^ 2 - 4 * a₁ * c) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (-2 * a₁ * r - a₂ - Real.sqrt (a₂ ^ 2 - 4 * a₁ * c))]
  rw [le_div_iff₀ hden]
  linarith

/-- If a nonnegative sequence `u` has partial $\ell_2$ norms satisfying a concave quadratic
inequality `0 ≤ a₁ * (l2PartialNorm u t) ^ 2 + a₂ * l2PartialNorm u t + c` with `a₁ < 0` and
`0 ≤ c`, then `l2PartialNorm u` is uniformly bounded by the larger quadratic root
`(a₂ + √(a₂ ^ 2 - 4 * a₁ * c)) / (-2 * a₁)` and `u k → 0`. -/
theorem tendsto_zero_of_quadratic_l2_bound {u : ℕ → ℝ} {a₁ a₂ c : ℝ}
    (hu : ∀ k, 0 ≤ u k) (ha₁ : a₁ < 0) (hc : 0 ≤ c)
    (hquad : ∀ t, 0 ≤ a₁ * (l2PartialNorm u t) ^ 2 + a₂ * l2PartialNorm u t + c) :
    (∀ t, l2PartialNorm u t ≤ (a₂ + Real.sqrt (a₂ ^ 2 - 4 * a₁ * c)) / (-2 * a₁)) ∧
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hbdd : ∀ t, l2PartialNorm u t ≤ (a₂ + Real.sqrt (a₂ ^ 2 - 4 * a₁ * c)) / (-2 * a₁) :=
    fun t ↦ le_quadratic_root_of_nonneg ha₁ hc (hquad t)
  exact ⟨hbdd, tendsto_zero_of_l2PartialNorm_bdd hu ⟨_, hbdd⟩⟩

end

end Papers.arxiv_2309_12235
