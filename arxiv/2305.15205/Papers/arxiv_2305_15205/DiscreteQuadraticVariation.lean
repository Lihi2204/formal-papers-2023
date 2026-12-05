module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.MetricSpace.Basic

/-!
# Discrete First- and Second-Order Quadratic Variations

This module formalizes the discrete uniform-partition quadratic variations `V^n_{1,2}` and
`V^n_{2,2}` used in `arXiv:2305.15205v1` (Notation 3.1, Remark 3.5, and Section 3):

1. **Uniform partition grid and quadratic variations**: defines `uniformPartitionPt`,
   `firstQuadVar` (`V^n_{1,2}`), and `secondQuadVar` (`V^n_{2,2}`), and proves nonnegativity,
   shift invariance, quadratic scaling, and Minkowski triangle inequalities.
2. **Sharp Cauchy inequality**: proves `V^n_{2,2}(f) ≤ 4 V^n_{1,2}(f)` and characterizes the
   equality case `V^n_{2,2}(f) = 4 V^n_{1,2}(f)` as constancy at all partition nodes.
3. **Vanishing on continuous monotone paths**: proves that `V^n_{1,2}(f) → 0` and
   `V^n_{2,2}(f) → 0` as `n → ∞` for any function `f : ℝ → ℝ` that is continuous and monotone
   non-decreasing on `[0, T]`.

## Main declarations

* `Papers.arxiv_2305_15205.uniformPartitionPt`,
  `Papers.arxiv_2305_15205.firstQuadVar`,
  `Papers.arxiv_2305_15205.secondQuadVar`,
  `Papers.arxiv_2305_15205.firstQuadVar_nonneg`,
  `Papers.arxiv_2305_15205.secondQuadVar_nonneg`,
  `Papers.arxiv_2305_15205.firstQuadVar_const_add`,
  `Papers.arxiv_2305_15205.secondQuadVar_const_add`,
  `Papers.arxiv_2305_15205.firstQuadVar_smul`,
  `Papers.arxiv_2305_15205.secondQuadVar_smul`,
  `Papers.arxiv_2305_15205.sqrt_firstQuadVar_add_le`,
  `Papers.arxiv_2305_15205.sqrt_secondQuadVar_add_le`:
  uniform partition grid, first and second quadratic variations, and Minkowski inequalities.
* `Papers.arxiv_2305_15205.secondQuadVar_le_four_mul_firstQuadVar`,
  `Papers.arxiv_2305_15205.secondQuadVar_eq_four_mul_firstQuadVar_iff`:
  sharp factor-of-four Cauchy bound and equality characterization.
* `Papers.arxiv_2305_15205.tendsto_firstQuadVar_of_monotone_continuous`,
  `Papers.arxiv_2305_15205.tendsto_secondQuadVar_of_monotone_continuous`:
  vanishing of discrete quadratic variations on continuous monotone paths.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{eq: 1st variation}`, `\label{eq: 2nd variation}`: `uniformPartitionPt`,
    `firstQuadVar`, `secondQuadVar`, `firstQuadVar_nonneg`, `secondQuadVar_nonneg`,
    `firstQuadVar_const_add`, `secondQuadVar_const_add`, `firstQuadVar_smul`,
    `secondQuadVar_smul`, `sqrt_firstQuadVar_add_le`, `sqrt_secondQuadVar_add_le`.
  * `\label{eq: Cauchy}`: `secondQuadVar_le_four_mul_firstQuadVar`,
    `secondQuadVar_eq_four_mul_firstQuadVar_iff`.
  * Section 3 bounded-variation vanishing for `a L^H`:
    `tendsto_firstQuadVar_of_monotone_continuous`, `tendsto_secondQuadVar_of_monotone_continuous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2305_15205

/-- Uniform partition point `t_k = k * T / n` of `[0, T]` with `n` subintervals. -/
def uniformPartitionPt (T : ℝ) (n k : ℕ) : ℝ :=
  (k : ℝ) * T / (n : ℝ)

/-- Definitional unfolding of `uniformPartitionPt`. -/
theorem uniformPartitionPt_def (T : ℝ) (n k : ℕ) :
    uniformPartitionPt T n k = (k : ℝ) * T / (n : ℝ) :=
  rfl

/-- At `k = 0`, `uniformPartitionPt T n 0 = 0`. -/
@[simp]
theorem uniformPartitionPt_zero (T : ℝ) (n : ℕ) : uniformPartitionPt T n 0 = 0 := by
  simp [uniformPartitionPt_def]

/-- At `k = n` (`n ≠ 0`), `uniformPartitionPt T n n = T`. -/
theorem uniformPartitionPt_self (T : ℝ) {n : ℕ} (hn : n ≠ 0) :
    uniformPartitionPt T n n = T := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [uniformPartitionPt_def, mul_div_cancel_left₀ T hn_pos]

/-- For `0 ≤ T` and `k ≤ n`, `uniformPartitionPt T n k` belongs to `[0, T]`. -/
theorem uniformPartitionPt_mem_Icc {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ n) :
    uniformPartitionPt T n k ∈ Icc 0 T := by
  rw [uniformPartitionPt_def]
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hT]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_iff₀ hn_pos]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hT).trans_eq (mul_comm _ _)

/-- First-order discrete quadratic variation `V^n_{1,2}(f) = ∑_{k=0}^{n-1} (f(t_{k+1}) - f(t_k))^2`
along the uniform `n`-partition of `[0, T]`. -/
def firstQuadVar (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2

/-- Definitional unfolding of `firstQuadVar`. -/
theorem firstQuadVar_def (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    firstQuadVar f T n =
      ∑ k ∈ Finset.range n,
        (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2 :=
  rfl

/-- Second-order discrete quadratic variation
`V^n_{2,2}(f) = ∑_{k=0}^{n-2} (f(t_{k+2}) - 2 f(t_{k+1}) + f(t_k))^2` along the uniform
`n`-partition of `[0, T]`. -/
def secondQuadVar (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1),
    (f (uniformPartitionPt T n (k + 2)) - 2 * f (uniformPartitionPt T n (k + 1)) +
      f (uniformPartitionPt T n k)) ^ 2

/-- Definitional unfolding of `secondQuadVar`. -/
theorem secondQuadVar_def (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    secondQuadVar f T n =
      ∑ k ∈ Finset.range (n - 1),
        (f (uniformPartitionPt T n (k + 2)) - 2 * f (uniformPartitionPt T n (k + 1)) +
          f (uniformPartitionPt T n k)) ^ 2 :=
  rfl

/-- Nonnegativity of `firstQuadVar f T n`. -/
theorem firstQuadVar_nonneg (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : 0 ≤ firstQuadVar f T n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `secondQuadVar f T n`. -/
theorem secondQuadVar_nonneg (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : 0 ≤ secondQuadVar f T n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Additive constant shift invariance of `firstQuadVar`: `V^n_{1,2}(c + f) = V^n_{1,2}(f)`. -/
theorem firstQuadVar_const_add (c : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    firstQuadVar (fun t ↦ c + f t) T n = firstQuadVar f T n := by
  simp only [firstQuadVar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additive constant shift invariance of `secondQuadVar`: `V^n_{2,2}(c + f) = V^n_{2,2}(f)`. -/
theorem secondQuadVar_const_add (c : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    secondQuadVar (fun t ↦ c + f t) T n = secondQuadVar f T n := by
  simp only [secondQuadVar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic scaling of `firstQuadVar`: `V^n_{1,2}(c f) = c^2 V^n_{1,2}(f)`. -/
theorem firstQuadVar_smul (c : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    firstQuadVar (fun t ↦ c * f t) T n = c ^ 2 * firstQuadVar f T n := by
  simp only [firstQuadVar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic scaling of `secondQuadVar`: `V^n_{2,2}(c f) = c^2 V^n_{2,2}(f)`. -/
theorem secondQuadVar_smul (c : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    secondQuadVar (fun t ↦ c * f t) T n = c ^ 2 * secondQuadVar f T n := by
  simp only [secondQuadVar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) +
    Real.sqrt (∑ i ∈ s, b i ^ 2))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    calc ∑ i ∈ s, a i * b i ≤ |∑ i ∈ s, a i * b i| := le_abs_self _
      _ = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b)
      _ = Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := Real.sqrt_mul ha _
  have hsq_rhs : (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) +
        (∑ i ∈ s, b i ^ 2) := by
    ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsq_lhs : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

/-- Minkowski triangle inequality for `√V^n_{1,2}`. -/
theorem sqrt_firstQuadVar_add_le (f g : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Real.sqrt (firstQuadVar (fun t ↦ f t + g t) T n) ≤
      Real.sqrt (firstQuadVar f T n) + Real.sqrt (firstQuadVar g T n) := by
  simp only [firstQuadVar_def]
  have hrew : (∑ k ∈ Finset.range n,
      (f (uniformPartitionPt T n (k + 1)) + g (uniformPartitionPt T n (k + 1)) -
        (f (uniformPartitionPt T n k) + g (uniformPartitionPt T n k))) ^ 2) =
      ∑ k ∈ Finset.range n,
        ((f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) +
          (g (uniformPartitionPt T n (k + 1)) - g (uniformPartitionPt T n k))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; exact sqrt_sum_sq_add_le _ _ _

/-- Minkowski triangle inequality for `√V^n_{2,2}`. -/
theorem sqrt_secondQuadVar_add_le (f g : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Real.sqrt (secondQuadVar (fun t ↦ f t + g t) T n) ≤
      Real.sqrt (secondQuadVar f T n) + Real.sqrt (secondQuadVar g T n) := by
  simp only [secondQuadVar_def]
  have hrew : (∑ k ∈ Finset.range (n - 1),
      (f (uniformPartitionPt T n (k + 2)) + g (uniformPartitionPt T n (k + 2)) -
        2 * (f (uniformPartitionPt T n (k + 1)) + g (uniformPartitionPt T n (k + 1))) +
        (f (uniformPartitionPt T n k) + g (uniformPartitionPt T n k))) ^ 2) =
      ∑ k ∈ Finset.range (n - 1),
        ((f (uniformPartitionPt T n (k + 2)) - 2 * f (uniformPartitionPt T n (k + 1)) +
          f (uniformPartitionPt T n k)) +
          (g (uniformPartitionPt T n (k + 2)) - 2 * g (uniformPartitionPt T n (k + 1)) +
            g (uniformPartitionPt T n k))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; exact sqrt_sum_sq_add_le _ _ _

private lemma four_mul_firstQuadVar_sub_secondQuadVar_eq (f : ℝ → ℝ) (T : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    4 * firstQuadVar f T n - secondQuadVar f T n =
      2 * (f (uniformPartitionPt T n 1) - f (uniformPartitionPt T n 0)) ^ 2 +
      2 * (f (uniformPartitionPt T n n) - f (uniformPartitionPt T n (n - 1))) ^ 2 +
      ∑ k ∈ Finset.range (n - 1),
        ((f (uniformPartitionPt T n (k + 2)) - f (uniformPartitionPt T n (k + 1))) +
          (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k))) ^ 2 := by
  let d : ℕ → ℝ := fun k ↦ f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)
  have hsecond : secondQuadVar f T n = ∑ k ∈ Finset.range (n - 1), (d (k + 1) - d k) ^ 2 := by
    simp only [secondQuadVar_def, d]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit_top : ∑ k ∈ Finset.range n, d k ^ 2 =
      (∑ k ∈ Finset.range (n - 1), d k ^ 2) + d (n - 1) ^ 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  have hsplit_bot : ∑ k ∈ Finset.range n, d k ^ 2 =
      d 0 ^ 2 + ∑ k ∈ Finset.range (n - 1), d (k + 1) ^ 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    rw [add_comm]
  have hsum_id : 2 * (∑ k ∈ Finset.range (n - 1), d k ^ 2) +
      2 * (∑ k ∈ Finset.range (n - 1), d (k + 1) ^ 2) -
      ∑ k ∈ Finset.range (n - 1), (d (k + 1) - d k) ^ 2 =
      ∑ k ∈ Finset.range (n - 1), (d (k + 1) + d k) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [firstQuadVar_def, hsecond]
  dsimp only [d] at hsplit_top hsplit_bot hsum_id ⊢
  simp only [show n - 1 + 1 = n by omega, zero_add, Nat.add_assoc] at hsplit_top hsplit_bot hsum_id
  linarith

/-- **Sharp Cauchy inequality between first and second quadratic variations** (Remark 3.5):
`V^n_{2,2}(f) ≤ 4 V^n_{1,2}(f)` for all `f`, `T`, and `n`. -/
theorem secondQuadVar_le_four_mul_firstQuadVar (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    secondQuadVar f T n ≤ 4 * firstQuadVar f T n := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp [firstQuadVar_def, secondQuadVar_def]
  · simp only [firstQuadVar_def, secondQuadVar_def, tsub_self, Finset.range_zero,
      Finset.sum_empty, Finset.range_one, Finset.sum_singleton]; positivity
  · have hid := four_mul_firstQuadVar_sub_secondQuadVar_eq f T (by omega : 2 ≤ n)
    have hnonneg : 0 ≤ 2 * (f (uniformPartitionPt T n 1) - f (uniformPartitionPt T n 0)) ^ 2 +
        2 * (f (uniformPartitionPt T n n) - f (uniformPartitionPt T n (n - 1))) ^ 2 +
        ∑ k ∈ Finset.range (n - 1),
          ((f (uniformPartitionPt T n (k + 2)) - f (uniformPartitionPt T n (k + 1))) +
            (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k))) ^ 2 :=
      add_nonneg (add_nonneg (by positivity) (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- **Equality case in `V^n_{2,2}(f) ≤ 4 V^n_{1,2}(f)`** (Remark 3.5): for `1 ≤ n`, equality holds
if and only if `f(t_k) = f(0)` at every partition node `0 ≤ k ≤ n`. -/
theorem secondQuadVar_eq_four_mul_firstQuadVar_iff (f : ℝ → ℝ) (T : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    secondQuadVar f T n = 4 * firstQuadVar f T n ↔
      ∀ k ≤ n, f (uniformPartitionPt T n k) = f 0 := by
  constructor
  · intro heq
    have hincr : ∀ k < n,
        f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k) = 0 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp only [firstQuadVar_def, secondQuadVar_def, tsub_self, Finset.range_zero,
          Finset.sum_empty, Finset.range_one, Finset.sum_singleton] at heq
        intro k hk; have : k = 0 := by omega
        subst this
        nlinarith [sq_nonneg (f (uniformPartitionPt T 1 1) - f (uniformPartitionPt T 1 0))]
      · have hid := four_mul_firstQuadVar_sub_secondQuadVar_eq f T hn2
        rw [heq, sub_self] at hid
        have h1 : 0 ≤ 2 * (f (uniformPartitionPt T n 1) - f (uniformPartitionPt T n 0)) ^ 2 := by
          positivity
        have h2 : 0 ≤ 2 * (f (uniformPartitionPt T n n) - f (uniformPartitionPt T n (n - 1))) ^ 2 :=
          by positivity
        have h3 : 0 ≤ ∑ k ∈ Finset.range (n - 1),
            ((f (uniformPartitionPt T n (k + 2)) - f (uniformPartitionPt T n (k + 1))) +
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k))) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hd0 : f (uniformPartitionPt T n 1) - f (uniformPartitionPt T n 0) = 0 := by
          nlinarith [sq_nonneg (f (uniformPartitionPt T n 1) - f (uniformPartitionPt T n 0))]
        have hsum0 : ∑ k ∈ Finset.range (n - 1),
            ((f (uniformPartitionPt T n (k + 2)) - f (uniformPartitionPt T n (k + 1))) +
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k))) ^ 2 = 0 := by
          linarith
        have hstep (k : ℕ) (hk : k < n - 1) :
            (f (uniformPartitionPt T n (k + 2)) - f (uniformPartitionPt T n (k + 1))) +
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) = 0 :=
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0
            k (Finset.mem_range.mpr hk))
        intro k; induction k with
        | zero => intro _; exact hd0
        | succ k ih =>
            intro hk; have hprev := ih (by omega); have hcur := hstep k (by omega); linarith
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; have h0 := hincr k (by omega); have h1 := ih (by omega); linarith
  · intro hconst
    have hfirst0 : firstQuadVar f T n = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      rw [hconst (k + 1) (by omega), hconst k (by omega), sub_self, sq, zero_mul]
    have hsecond0 : secondQuadVar f T n = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      rw [hconst (k + 2) (by omega), hconst (k + 1) (by omega), hconst k (by omega)]; ring
    rw [hfirst0, hsecond0, mul_zero]

/-- For any function `f : ℝ → ℝ` that is continuous and monotone non-decreasing on `[0, T]`
(`0 ≤ T`), the first discrete quadratic variation `firstQuadVar f T n` converges to `0` as
`n → ∞` (Section 3, bounded-variation quadratic variation vanishing). -/
theorem tendsto_firstQuadVar_of_monotone_continuous {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_mono : MonotoneOn f (Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ firstQuadVar f T n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases le_or_gt (f T) (f 0) with hconst | hlt
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (firstQuadVar_nonneg f T n), firstQuadVar_def]
    have hsum0 : ∑ k ∈ Finset.range n,
        (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      have ht0 := uniformPartitionPt_mem_Icc hT (by omega : k ≤ n)
      have ht1 := uniformPartitionPt_mem_Icc hT (by omega : k + 1 ≤ n)
      have hle_pt : uniformPartitionPt T n k ≤ uniformPartitionPt T n (k + 1) := by
        rw [uniformPartitionPt_def, uniformPartitionPt_def]
        gcongr; omega
      have h1 : f (uniformPartitionPt T n k) ≤ f (uniformPartitionPt T n (k + 1)) :=
        hf_mono ht0 ht1 hle_pt
      have h2 : f (uniformPartitionPt T n (k + 1)) ≤ f T :=
        hf_mono ht1 ⟨hT, le_rfl⟩ ht1.2
      have h3 : f 0 ≤ f (uniformPartitionPt T n k) :=
        hf_mono ⟨le_rfl, hT⟩ ht0 ht0.1
      have heq : f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k) = 0 := by
        linarith
      rw [heq]; ring
    linarith
  · set D : ℝ := f T - f 0
    have hD : 0 < D := sub_pos.mpr hlt
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * D)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hstep_lt : T / (n : ℝ) < δ := by
      have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      have h1 : T / δ < n := hN.trans_le hN_le
      rw [div_lt_iff₀ hn_pos]
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (firstQuadVar_nonneg f T n), firstQuadVar_def]
    have hterm_le : ∀ k ∈ Finset.range n,
        (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2 ≤
          (ε / (2 * D)) * (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have ht0 := uniformPartitionPt_mem_Icc hT (by omega : k ≤ n)
      have ht1 := uniformPartitionPt_mem_Icc hT (by omega : k + 1 ≤ n)
      have hdiff_pt : uniformPartitionPt T n (k + 1) - uniformPartitionPt T n k = T / (n : ℝ) := by
        rw [uniformPartitionPt_def, uniformPartitionPt_def]; push_cast; ring
      have hle_pt : uniformPartitionPt T n k ≤ uniformPartitionPt T n (k + 1) := by
        have : 0 ≤ T / (n : ℝ) := by positivity
        linarith
      have hdiff_nonneg :
          0 ≤ f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k) :=
        sub_nonneg.mpr (hf_mono ht0 ht1 hle_pt)
      have hdist_pt : dist (uniformPartitionPt T n (k + 1)) (uniformPartitionPt T n k) < δ := by
        rw [Real.dist_eq, hdiff_pt, abs_of_nonneg (by positivity)]
        exact hstep_lt
      have hdiff_lt :
          f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k) < ε / (2 * D) := by
        have h := hδ _ ht1 _ ht0 hdist_pt
        rw [Real.dist_eq, abs_of_nonneg hdiff_nonneg] at h
        exact h
      calc (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2
          = (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) *
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) := sq _
        _ ≤ (ε / (2 * D)) *
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) :=
            mul_le_mul_of_nonneg_right hdiff_lt.le hdiff_nonneg
    have htele : ∑ k ∈ Finset.range n,
        (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) = D := by
      rw [Finset.sum_range_sub (fun k ↦ f (uniformPartitionPt T n k)) n,
        uniformPartitionPt_self T hn_ne, uniformPartitionPt_zero]
    calc ∑ k ∈ Finset.range n,
          (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) ^ 2
        ≤ ∑ k ∈ Finset.range n,
            (ε / (2 * D)) *
              (f (uniformPartitionPt T n (k + 1)) - f (uniformPartitionPt T n k)) :=
          Finset.sum_le_sum hterm_le
      _ = (ε / (2 * D)) * D := by rw [← Finset.mul_sum, htele]
      _ = ε / 2 := by field_simp [hD.ne']
      _ < ε := half_lt_self hε

/-- For any function `f : ℝ → ℝ` that is continuous and monotone non-decreasing on `[0, T]`
(`0 ≤ T`), the second discrete quadratic variation `secondQuadVar f T n` converges to `0` as
`n → ∞` (Section 3, bounded-variation quadratic variation vanishing). -/
theorem tendsto_secondQuadVar_of_monotone_continuous {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_mono : MonotoneOn f (Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ secondQuadVar f T n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_firstQuadVar_of_monotone_continuous hT hf_cont hf_mono).const_mul 4)
    (fun n ↦ secondQuadVar_nonneg f T n) (fun n ↦ secondQuadVar_le_four_mul_firstQuadVar f T n)

end Papers.arxiv_2305_15205
