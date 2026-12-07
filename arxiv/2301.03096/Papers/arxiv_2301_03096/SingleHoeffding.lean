module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_03096.SupremumHoeffding

import PaperLib.Probability.LogSobolev.Entropy
import Papers.arxiv_2301_03096.InterchangeMLS
import Papers.arxiv_2301_03096.Herbst

/-!
# Concentration Bounds for a Single Hoeffding Statistic

This module formalizes Section 3 ("Concentration for a single Hoeffding statistic") of Bartłomiej
Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

For a real matrix `a : Fin n → Fin n → ℝ` and a uniformly distributed permutation
`σ : Equiv.Perm (Fin n)` under `Equiv.Perm.uniformMeasure (Fin n)`:

1. **Hoeffding statistic and quadratic variation**:
   `hoeffdingStat a σ = ∑ k, a k (σ k)` and `hoeffdingStatSq a σ = ∑ k, a k (σ k) ^ 2`, together
   with their expectations `E[hoeffdingStat a] = n⁻¹ * ∑ i, ∑ j, a i j` and
   `E[hoeffdingStatSq a] = n⁻¹ * ∑ i, ∑ j, a i j ^ 2`.
2. **Bernstein upper-tail bound (`Proposition 3.5`)**: for `a_{ij} ∈ [-1, 1]`, specializing
   `hoeffdingSup_bernstein` to the singleton family `{a}` gives
   `π_n.real {σ | E[f] + t ≤ f σ} ≤ Real.exp (-min (t / 32) (t ^ 2 / (128 * E[Σ^2])))` for `t ≥ 0`.
3. **Non-negative Bennett–Poisson bound (`Theorem 3.3`)**: for `a_{ij} ∈ [0, 1]`, combining the
   transposition-sum bound `∑ i, ∑ j, max (f (σ * swap i j) - f σ) 0 ≤ 2 * n * E[f]` with
   `entropy_exp_le_interchange_posPart` and `herbst_poisson_tail_gt_of_entropy_nonneg` yields
   `π_n.real {σ | E[f] + t < f σ} ≤ Real.exp (-(t / 4) * Real.log (1 + t / (4 * E[f])))`
   for `t ≥ 0`.
4. **General centered Bennett bound (`Theorem 3.1`)**: for `a_{ij} ∈ [-1, 1]` with
   `∑ i, ∑ j, a i j = 0`, truncating at level `ρ` (`f = f^↓ + f^↑`), applying
   `hoeffdingStat_bernstein` to `f^↓ / ρ` and `hoeffdingStat_bennett_nonneg` to `f^↑` for large
   `t` (and `hoeffdingStat_bernstein` directly for moderate `t`) yields
   `π_n.real {σ | t ≤ f σ} ≤ 2 * Real.exp (-(t / 36) * Real.log (1 + t / (36 * E[Σ^2])))`
   for all `t ≥ 0` (as well as the tightened constants `(18, 72)` via `[0, 1/10]` in
   `hoeffdingStat_bennett_tight`).
5. **Double-centering decomposition (`Remark 3.2`)**: `doubleCenterMatrix a` satisfies
   `hoeffdingStat (doubleCenterMatrix a) σ = hoeffdingStat a σ - E[hoeffdingStat a]`,
   `Var(hoeffdingStat a) = (n - 1)⁻¹ * ∑ i, ∑ j, doubleCenterMatrix a i j ^ 2` (`2 ≤ n`),
   `|doubleCenterMatrix a i j| ≤ 2` when `a_{ij} ∈ [0, 1]`, and `|doubleCenterMatrix a i j| ≤ 4`
   for arbitrary `a_{ij} ∈ [-1, 1]`. Applying `hoeffdingStat_bennett_tight` with `c = 4` gives
   literal Eq. (3.2) with outer constant `72` and denominator `18 * E[Σ_d^2] ≤ 18 * Var(f) ≤
   72 * Var(f)` for all `a_{ij} ∈ [-1, 1]`.

## Main declarations

* `Papers.arxiv_2301_03096.hoeffdingStat`, `Papers.arxiv_2301_03096.hoeffdingStatSq`:
  linear and squared Hoeffding statistics of a matrix `a : Fin n → Fin n → ℝ`.
* `Papers.arxiv_2301_03096.hoeffdingStat_bernstein`:
  Bernstein upper-tail bound (`Proposition 3.5`).
* `Papers.arxiv_2301_03096.hoeffdingStat_bennett_nonneg`:
  Bennett–Poisson upper-tail bound for matrices with entries in `[0, 1]` (`Theorem 3.3`).
* `Papers.arxiv_2301_03096.hoeffdingStat_bennett`,
  `Papers.arxiv_2301_03096.hoeffdingStat_bennett_tight`:
  Bennett upper-tail bounds for centered matrices with entries in `[-1, 1]` (`Theorem 3.1`).
* `Papers.arxiv_2301_03096.doubleCenterMatrix`,
  `Papers.arxiv_2301_03096.variance_hoeffdingStat_eq_sum_sq_doubleCenterMatrix`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett_var`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett_var_tight`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett_of_mem_Icc_zero_one`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett_var_of_mem_Icc_zero_one`:
  double-centering decomposition, variance formula, and centered Bennett bounds (`Remark 3.2`).

## Source correspondence

* `sampling.tex`, Section 3 (lines 713–1037):
  - Hoeffding statistic (Eq. (3.1), lines 716–718) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat`, `Papers.arxiv_2301_03096.hoeffdingStatSq`.
  - Proposition 3.5 (lines 876–893, 1074–1076) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bernstein`.
  - Theorem 3.3 (lines 800–816, 831–872) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bennett_nonneg`.
  - Theorem 3.1 (lines 722–744, 894–1036) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bennett`,
    `Papers.arxiv_2301_03096.hoeffdingStat_bennett_tight`.
  - Remark 3.2 (lines 745–798) ↔ `Papers.arxiv_2301_03096.doubleCenterMatrix`,
    `Papers.arxiv_2301_03096.hoeffdingStat_doubleCenterMatrix_eq_sub_integral`,
    `Papers.arxiv_2301_03096.variance_hoeffdingStat_eq_sum_sq_doubleCenterMatrix`,
    `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett`,
    `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett_var`.

## Formalization Notes

* In `Remark 3.2` (`sampling.tex`, lines 769–781, Eq. (3.2)), applying Theorem 3.1 to
  `(f - E[f]) / 2` requires `|doubleCenterMatrix a i j| ≤ 2`, which holds for `a_{ij} ∈ [0, 1]`
  but can fail for arbitrary `a_{ij} ∈ [-1, 1]` (witnessed on `Fin 4` by
  `Papers.arxiv_2301_03096.remark32CounterexampleMat_scaled_abs_gt_two` with `|d_{00}| = 9/4 > 2`).
  The sharp entrywise bound `|doubleCenterMatrix a i j| ≤ 4` combined with the tightened
  `(18, 72)` Theorem 3.1 bound (`hoeffdingStat_bennett_tight`) yields literal Eq. (3.2) with outer
  constant `4 * 18 = 72` and denominator `(72 / 4) * E[Sigma_d^2] = 18 * ((n - 1) / n) * Var(f) ≤
  18 * Var(f) ≤ 72 * Var(f)` for all `a_{ij} ∈ [-1, 1]` in `hoeffdingStat_centered_bennett` and
  `hoeffdingStat_centered_bennett_var`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_2301_03096

/-! ### 1. Definitions, linearity, and expectations of Hoeffding statistics -/

section Definitions

/-- The linear Hoeffding statistic `σ ↦ ∑ k : Fin n, a k (σ k)` associated with a real matrix
`a : Fin n → Fin n → ℝ`. -/
@[expose] def hoeffdingStat {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, a k (σ k)

/-- Definitional unfolding of `hoeffdingStat`. -/
theorem hoeffdingStat_def {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat a σ = ∑ k : Fin n, a k (σ k) :=
  rfl

/-- The squared Hoeffding statistic `σ ↦ ∑ k : Fin n, a k (σ k) ^ 2` associated with a real matrix
`a : Fin n → Fin n → ℝ`. -/
@[expose] def hoeffdingStatSq {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, a k (σ k) ^ 2

/-- Definitional unfolding of `hoeffdingStatSq`. -/
theorem hoeffdingStatSq_def {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStatSq a σ = ∑ k : Fin n, a k (σ k) ^ 2 :=
  rfl

/-- `hoeffdingSup` on a singleton `{a}` coincides with `hoeffdingStat a`. -/
theorem hoeffdingSup_singleton_eq_hoeffdingStat {n : ℕ} (a : Fin n → Fin n → ℝ) :
    hoeffdingSup ({a} : Set (Fin n → Fin n → ℝ)) = hoeffdingStat a :=
  funext fun σ ↦ hoeffdingSup_singleton a σ

/-- `hoeffdingSupSq` on a singleton `{a}` coincides with `hoeffdingStatSq a`. -/
theorem hoeffdingSupSq_singleton_eq_hoeffdingStatSq {n : ℕ} (a : Fin n → Fin n → ℝ) :
    hoeffdingSupSq ({a} : Set (Fin n → Fin n → ℝ)) = hoeffdingStatSq a :=
  funext fun σ ↦ hoeffdingSupSq_singleton a σ

@[simp]
theorem hoeffdingStat_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun _ _ : Fin n ↦ (0 : ℝ)) σ = 0 := by
  simp [hoeffdingStat_def]

theorem hoeffdingStat_neg {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ -a i j) σ = -hoeffdingStat a σ := by
  simp [hoeffdingStat_def, Finset.sum_neg_distrib]

theorem hoeffdingStat_add {n : ℕ} (a b : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ a i j + b i j) σ = hoeffdingStat a σ + hoeffdingStat b σ := by
  simp [hoeffdingStat_def, Finset.sum_add_distrib]

theorem hoeffdingStat_sub {n : ℕ} (a b : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ a i j - b i j) σ = hoeffdingStat a σ - hoeffdingStat b σ := by
  simp [hoeffdingStat_def, Finset.sum_sub_distrib]

theorem hoeffdingStat_const_mul {n : ℕ} (c : ℝ) (a : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ c * a i j) σ = c * hoeffdingStat a σ := by
  simp [hoeffdingStat_def, Finset.mul_sum]

theorem hoeffdingStat_nonneg_of_mem_Icc_zero_one {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingStat a σ :=
  Finset.sum_nonneg fun k _ ↦ (ha k (σ k)).1

theorem hoeffdingStatSq_nonneg {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingStatSq a σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact expectation of `hoeffdingStat a` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_hoeffdingStat {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) :
    (∫ σ : Equiv.Perm (Fin n), hoeffdingStat a σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, a i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
    have hcomm :
        ∑ σ : Equiv.Perm (Fin n), hoeffdingStat a σ =
          ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), a i (σ i) := Finset.sum_comm
    rw [hcomm]
    have hfib : ∀ i : Fin n,
        ∑ σ : Equiv.Perm (Fin n), a i (σ i) = ((n - 1).factorial : ℝ) * ∑ j : Fin n, a i j := by
      intro i
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : Equiv.Perm (Fin n) ↦ σ i) (fun _ _ ↦ Finset.mem_univ _) (fun σ ↦ a i (σ i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), a i (σ i) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), (a i j : ℝ) :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      have hcard :
          #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)) = (n - 1).factorial := by
        have hcard1 := Equiv.Perm.card_filter_eqOn_finset ({i} : Finset (Fin n)) (fun _ ↦ j)
          (by simp)
        simp only [Fintype.card_fin, Finset.card_singleton] at hcard1
        convert hcard1 using 2; ext σ; simp
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    simp_rw [hfib, ← Finset.mul_sum]
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hfac1_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; field_simp [hn_ne, hfac1_ne]

/-- Exact expectation of `hoeffdingStatSq a` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_hoeffdingStatSq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) :
    (∫ σ : Equiv.Perm (Fin n), hoeffdingStatSq a σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 :=
  integral_hoeffdingStat (fun i j ↦ a i j ^ 2)

end Definitions

/-! ### 2. Bernstein upper-tail inequality (`Proposition 3.5`) -/

section SingleBernstein

/-- **Bernstein concentration inequality for a single Hoeffding statistic (`Proposition 3.5`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[-1, 1]` and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[hoeffdingStat a] + t ≤ hoeffdingStat a σ} ≤
  Real.exp (-min (t / 32) (t ^ 2 / (128 * E[hoeffdingStatSq a])))`. -/
theorem hoeffdingStat_bernstein {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      Real.exp (-min (t / 32)
        (t ^ 2 / (128 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  have hR : ∀ r ∈ ({a} : Set (Fin n → Fin n → ℝ)), ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro r rfl i j
    exact ha i j
  have hb := hoeffdingSup_bernstein hR ht
  simpa only [hoeffdingSup_singleton_eq_hoeffdingStat,
    hoeffdingSupSq_singleton_eq_hoeffdingStatSq] using hb

private lemma hoeffdingStat_bernstein_tight {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      Real.exp (-min (t / 20)
        (3 * t ^ 2 / (800 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  have hR : ∀ r ∈ ({a} : Set (Fin n → Fin n → ℝ)), ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro r rfl i j
    exact ha i j
  have hb := hoeffdingSup_bernstein_of_eps hR (ε := 1 / 10) (by norm_num) (by norm_num) ht
  simp only [hoeffdingSup_singleton_eq_hoeffdingStat,
    hoeffdingSupSq_singleton_eq_hoeffdingStatSq] at hb
  refine hb.trans_eq ?_
  congr 3
  · ring
  · rw [show (4 * (24 / (1 - 64 * (1 / 10 : ℝ) ^ 2))) = (800 / 3 : ℝ) by norm_num]
    ring

end SingleBernstein

/-! ### 3. Bennett–Poisson upper-tail inequality for non-negative matrices (`Theorem 3.3`) -/

section NonnegBennett

private lemma hoeffdingStat_swap_sub_of_ne {n : ℕ} (a : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ =
      a i (σ j) + a j (σ i) - a i (σ i) - a j (σ j) := by
  simp only [hoeffdingStat_def, ← Finset.sum_sub_distrib]
  have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
      a k ((σ * Equiv.swap i j) k) - a k (σ k) = 0 := fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hrest,
    Finset.sum_pair hij]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma sum_posPart_hoeffdingStat_swap_le {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
        max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0 ≤
      2 * (n : ℝ) *
        ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · have hterm : ∀ i j : Fin n,
        max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0 ≤
          a i (σ j) + a j (σ i) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [Equiv.swap_self]
        have hrefl : hoeffdingStat a (σ * Equiv.refl (Fin n)) = hoeffdingStat a σ := rfl
        rw [hrefl, sub_self, max_self]; linarith [(ha i (σ i)).1]
      · rw [hoeffdingStat_swap_sub_of_ne a σ hij]
        exact max_le (by linarith [(ha i (σ i)).1, (ha j (σ j)).1])
          (by linarith [(ha i (σ j)).1, (ha j (σ i)).1])
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0
          ≤ ∑ i : Fin n, ∑ j : Fin n, (a i (σ j) + a j (σ i)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, a i (σ j) := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_comm (f := fun i j ↦ a j (σ i)), two_mul]
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, a i j := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ a i j)
      _ = 2 * (n : ℝ) *
            ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
            rw [integral_hoeffdingStat]; field_simp [hn_ne]

private lemma hoeffdingStat_swap_sub_le_two {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ ≤ 2 := by
  by_cases hij : i = j
  · subst hij; rw [Equiv.swap_self]
    have hrefl : hoeffdingStat a (σ * Equiv.refl (Fin n)) = hoeffdingStat a σ := rfl
    rw [hrefl, sub_self]; norm_num
  · rw [hoeffdingStat_swap_sub_of_ne a σ hij]
    linarith [(ha i (σ j)).2, (ha j (σ i)).2, (ha i (σ i)).1, (ha j (σ j)).1]

private lemma entropy_exp_hoeffdingStat_le_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {l : ℝ} (hl : 0 ≤ l) :
    (Equiv.Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * hoeffdingStat a σ)) ≤
      (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) *
        l ^ 2 * Real.exp (2 * l) *
        ∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingStat a σ)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let f : Equiv.Perm (Fin n) → ℝ := hoeffdingStat a
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show (fun σ : Equiv.Perm (Fin 0) ↦ Real.exp (l * hoeffdingStat a σ)) = fun _ ↦ 1 from
      funext fun σ ↦ by simp [hoeffdingStat_def], MeasureTheory.Measure.entropy_const]
    simp [hoeffdingStat_def]
  · have hmls := entropy_exp_le_interchange_posPart hn_pos f hl
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hij_le : ∀ i j : Fin n,
        (∑ σ : Equiv.Perm (Fin n),
          Real.exp (l * f σ) *
            max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
              max (f σ - f (σ * Equiv.swap i j)) 0) ≤
        2 * l * Real.exp (2 * l) * ∑ σ : Equiv.Perm (Fin n),
          Real.exp (l * f σ) * max (f (σ * Equiv.swap i j) - f σ) 0 := by
      intro i j
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)), Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one]
      set d : ℝ := f (σ * Equiv.swap i j) - f σ
      rcases le_or_gt d 0 with hd | hd
      · simp [max_eq_right hd]
      · have h1 : max (1 - Real.exp (-l * d)) 0 = 1 - Real.exp (-l * d) :=
          max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hd.le)))
        have hexp_id : Real.exp (l * d) * Real.exp (-l * d) = 1 := by rw [← Real.exp_add]; simp
        have hfd : Real.exp (l * f (σ * Equiv.swap i j)) * (1 - Real.exp (-l * d)) =
            Real.exp (l * f σ) * (Real.exp (l * d) - 1) := by
          rw [show f (σ * Equiv.swap i j) = f σ + d by dsimp only [d]; ring, mul_add, Real.exp_add]
          calc
            Real.exp (l * f σ) * Real.exp (l * d) * (1 - Real.exp (-l * d))
                = Real.exp (l * f σ) *
                    (Real.exp (l * d) - Real.exp (l * d) * Real.exp (-l * d)) := by ring
            _ = Real.exp (l * f σ) * (Real.exp (l * d) - 1) := by rw [hexp_id]
        have hd2 : d ≤ 2 := hoeffdingStat_swap_sub_le_two ha σ i j
        have hadd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l * d))
          (Real.exp_pos (l * d)).le
        have h3 : Real.exp (l * d) - 1 ≤ l * d * Real.exp (l * d) := by linarith
        have h4 : l * d * Real.exp (l * d) ≤ 2 * l * Real.exp (2 * l) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left hd2 hl).trans_eq (mul_comm _ _))
            (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hd2 hl).trans_eq (mul_comm _ _)))
            (Real.exp_pos _).le (by positivity)
        rw [← mul_assoc, h1, hfd]
        have hnn : 0 ≤ Real.exp (l * f σ) * max d 0 :=
          mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
        exact (calc
          Real.exp (l * f σ) * (Real.exp (l * d) - 1) * max d 0
              = (Real.exp (l * d) - 1) * (Real.exp (l * f σ) * max d 0) := by ring
          _ ≤ (2 * l * Real.exp (2 * l)) * (Real.exp (l * f σ) * max d 0) :=
                mul_le_mul_of_nonneg_right (h3.trans h4) hnn).trans_eq (by ring)
    have hsum_step :
        (∫ σ : Equiv.Perm (Fin n),
          Real.exp (l * f σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                max (f σ - f (σ * Equiv.swap i j)) 0 ∂μ) ≤
        2 * l * Real.exp (2 * l) *
          (2 * (n : ℝ) * ∫ τ : Equiv.Perm (Fin n), f τ ∂μ) *
          ∫ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) ∂μ := by
      dsimp only [μ, f]
      simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
      have hsum_main :
          (∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
              ∑ i : Fin n, ∑ j : Fin n,
                max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                  max (f σ - f (σ * Equiv.swap i j)) 0) ≤
            2 * l * Real.exp (2 * l) *
              (2 * (n : ℝ) * ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) := calc
        ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                max (f σ - f (σ * Equiv.swap i j)) 0
            = ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
                Real.exp (l * f σ) *
                  max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                    max (f σ - f (σ * Equiv.swap i j)) 0 := by
              simp_rw [Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              2 * l * Real.exp (2 * l) * ∑ σ : Equiv.Perm (Fin n),
                Real.exp (l * f σ) * max (f (σ * Equiv.swap i j) - f σ) 0 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij_le i j
        _ = 2 * l * Real.exp (2 * l) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
                ∑ i : Fin n, ∑ j : Fin n, max (f (σ * Equiv.swap i j) - f σ) 0 := by
              simp_rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
                Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * l * Real.exp (2 * l) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
                (2 * (n : ℝ) *
                  ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
                mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
              have hsp := sum_posPart_hoeffdingStat_swap_le ha σ
              rwa [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin] at hsp
        _ = 2 * l * Real.exp (2 * l) *
              (2 * (n : ℝ) * ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) := by
              simp_rw [← Finset.sum_mul]; ring
      exact (mul_le_mul_of_nonneg_left hsum_main (by positivity)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hsum_step (div_nonneg hl (Nat.cast_nonneg n))
    refine hmls.trans (hmul.trans_eq ?_)
    field_simp [hn_ne]; ring

/-- **Bennett–Poisson upper-tail inequality for non-negative Hoeffding statistics (`Theorem 3.3`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[0, 1]` and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[hoeffdingStat a] + t < hoeffdingStat a σ} ≤
  Real.exp (-(t / 4) * Real.log (1 + t / (4 * E[hoeffdingStat a])))`. -/
theorem hoeffdingStat_bennett_nonneg {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t <
            hoeffdingStat a σ} ≤
      Real.exp (-(t / 4) *
        Real.log (1 + t / (4 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let f : Equiv.Perm (Fin n) → ℝ := hoeffdingStat a
  have hm_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), f τ ∂μ :=
    integral_nonneg fun τ ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one ha τ
  have hp := herbst_poisson_tail_gt_of_entropy_nonneg
    (Equiv.Perm.integrable_uniformMeasure f)
    (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)
    (a := 4 * ∫ τ : Equiv.Perm (Fin n), f τ ∂μ)
    (mul_nonneg (by norm_num) hm_nn)
    (b := 2) (by norm_num)
    (fun l hl ↦ entropy_exp_hoeffdingStat_le_of_mem_Icc_zero_one ha hl) ht
  refine hp.trans_eq ?_
  dsimp only [f, μ]
  congr 2
  · ring
  · congr 1
    field_simp

end NonnegBennett

/-! ### 4. General centered Bennett inequality (`Theorem 3.1`) -/

section GeneralBennett

private lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have h2 : Real.log (1 + x) ≤ Real.log ((1 + Real.sqrt x) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  linarith [Real.log_le_sub_one_of_pos (by linarith [Real.sqrt_nonneg x] : 0 < 1 + Real.sqrt x)]

private lemma hoeffdingStat_ge_empty_of_integral_sq_zero {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (hV0 : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)) = 0)
    {t : ℝ} (ht_pos : 0 < t) :
    {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} = ∅ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · ext σ; simp [hoeffdingStat_def, ht_pos]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [integral_hoeffdingStatSq, mul_eq_zero, inv_eq_zero, or_iff_right hn_ne] at hV0
    have ha0 : ∀ i j : Fin n, a i j = 0 := fun i j ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i j)).mp hV0
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg (a i j)).mp (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j))
    ext σ; simp [hoeffdingStat_def, ha0, ht_pos]

private noncomputable def truncDown {n : ℕ} (a : Fin n → Fin n → ℝ) (ρ : ℝ) (i j : Fin n) : ℝ :=
  if |a i j| ≤ ρ then a i j else 0

private noncomputable def truncUp {n : ℕ} (a : Fin n → Fin n → ℝ) (ρ : ℝ) (i j : Fin n) : ℝ :=
  if ρ < |a i j| then |a i j| else 0

private lemma truncDown_scaled_mem_Icc {n : ℕ} (a : Fin n → Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (i j : Fin n) : ρ⁻¹ * truncDown a ρ i j ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [truncDown]; split_ifs with hle
  · refine abs_le.mp ?_
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ, mul_one]
  · simp

private lemma truncUp_mem_Icc {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1) (ρ : ℝ) (i j : Fin n) :
    truncUp a ρ i j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [truncUp]; split_ifs
  · exact ⟨abs_nonneg _, abs_le.mpr ⟨(ha i j).1, (ha i j).2⟩⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hoeffdingStat_le_truncDown_add_truncUp {n : ℕ} (a : Fin n → Fin n → ℝ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat a σ ≤ hoeffdingStat (truncDown a ρ) σ + hoeffdingStat (truncUp a ρ) σ := by
  simp only [hoeffdingStat_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [truncDown, truncUp]; split_ifs with h1 h2 h2
  · linarith
  · linarith [abs_nonneg (a k (σ k))]
  · linarith [le_abs_self (a k (σ k))]
  · exact absurd (lt_of_not_ge h1) h2

private lemma hoeffdingStat_truncDown_sub_le_truncUp {n : ℕ} (a : Fin n → Fin n → ℝ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (truncDown a ρ) σ - hoeffdingStat a σ ≤ hoeffdingStat (truncUp a ρ) σ := by
  simp only [hoeffdingStat_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [truncDown, truncUp]; split_ifs with h1 h2 h2
  · linarith
  · linarith [abs_nonneg (a k (σ k))]
  · linarith [neg_abs_le (a k (σ k))]
  · exact absurd (lt_of_not_ge h1) h2

private lemma hoeffdingStat_truncUp_le_sq {n : ℕ} (a : Fin n → Fin n → ℝ) {ρinv : ℝ}
    (hρinv : 0 < ρinv) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (truncUp a ρinv⁻¹) σ ≤ ρinv * hoeffdingStatSq a σ := by
  simp only [hoeffdingStat_def, hoeffdingStatSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [truncUp]; split_ifs with hgt
  · have h1 : 1 ≤ ρinv * |a k (σ k)| := (inv_le_iff_one_le_mul₀' hρinv).mp hgt.le
    calc |a k (σ k)| = 1 * |a k (σ k)| := (one_mul _).symm
    _ ≤ (ρinv * |a k (σ k)|) * |a k (σ k)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = ρinv * a k (σ k) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · exact mul_nonneg hρinv.le (sq_nonneg _)

private lemma integral_hoeffdingStatSq_truncDown_le {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) (ρinv ρ : ℝ) :
    (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρ i j) τ
        ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ρinv ^ 2 * ∫ τ : Equiv.Perm (Fin n),
        hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hpt : ∀ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρ i j) τ ≤
        ρinv ^ 2 * hoeffdingStatSq a τ := by
    intro τ
    simp only [hoeffdingStatSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [truncDown]
    split_ifs
    · ring_nf; rfl
    · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hint := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt
  rwa [integral_const_mul] at hint

private lemma eq_zero_of_integral_uniformMeasure_nonneg {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {g : Equiv.Perm (Fin n) → ℝ} (hnn : ∀ τ, 0 ≤ g τ)
    (h0 : (∫ τ : Equiv.Perm (Fin n), g τ ∂Equiv.Perm.uniformMeasure (Fin n)) = 0)
    (τ : Equiv.Perm (Fin n)) : g τ = 0 := by
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin, mul_eq_zero,
    inv_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hnn τ').mp h0 τ (Finset.mem_univ τ)

private lemma truncDown_tail_eq_empty_of_sq_zero {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) {ρinv ρ s : ℝ} (hρinv : 0 < ρinv) (hs : 0 < s)
    (h0 : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρ i j) τ
        ∂Equiv.Perm.uniformMeasure (Fin n)) = 0) :
    {σ : Equiv.Perm (Fin n) |
      (∫ τ : Equiv.Perm (Fin n),
        hoeffdingStat (fun i j ↦ ρinv * truncDown a ρ i j) τ
          ∂Equiv.Perm.uniformMeasure (Fin n)) + ρinv * s ≤
        hoeffdingStat (fun i j ↦ ρinv * truncDown a ρ i j) σ} = ∅ := by
  have hpt0 := eq_zero_of_integral_uniformMeasure_nonneg (fun τ' ↦ hoeffdingStatSq_nonneg _ τ') h0
  have haDown0 : ∀ i j : Fin n, truncDown a ρ i j = 0 := fun i j ↦ by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ i = j :=
      ⟨if i = j then 1 else Equiv.swap i j, by split_ifs with h <;> simp [h]⟩
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp (hpt0 σ) i
      (Finset.mem_univ i)
    rwa [hσ, sq_eq_zero_iff, mul_eq_zero, or_iff_right hρinv.ne'] at hk
  have hfDown0 : hoeffdingStat (fun i j ↦ ρinv * truncDown a ρ i j) = fun _ ↦ 0 :=
    funext fun τ ↦ by simp [hoeffdingStat_def, haDown0]
  ext σ; simp only [hfDown0, integral_zero, zero_add, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_le]; positivity

private lemma truncUp_tail_eq_empty_of_mean_zero {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {ρ s : ℝ} (hs : 0 < s)
    (h0 : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) = 0) :
    {σ : Equiv.Perm (Fin n) |
      (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) +
        s < hoeffdingStat (truncUp a ρ) σ} = ∅ := by
  have hpt0 := eq_zero_of_integral_uniformMeasure_nonneg
    (fun τ' ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one (truncUp_mem_Icc ha ρ) τ') h0
  ext σ; simp only [hpt0, integral_zero, zero_add, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_lt]; exact hs.le

private lemma integral_truncUp_le_mul_sq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) {ρinv : ℝ} (hρinv : 0 < ρinv) :
    (∫ τ : Equiv.Perm (Fin n),
        hoeffdingStat (truncUp a ρinv⁻¹) τ ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ρinv * ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) (hoeffdingStat_truncUp_le_sq a hρinv)
  rwa [integral_const_mul] at h1

private lemma integral_truncDown_le_of_mean_zero {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (hmean0 : (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) = 0)
    (ρ : ℝ) :
    (∫ τ : Equiv.Perm (Fin n),
        hoeffdingStat (truncDown a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ τ : Equiv.Perm (Fin n),
        hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hint := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) (hoeffdingStat_truncDown_sub_le_truncUp a ρ)
  rwa [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _), hmean0, sub_zero] at hint

private lemma truncDown_tail_le_of_bernstein {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) {ρinv s t V c1 c2 C1 C2 : ℝ}
    (hρinv : 0 < ρinv) (hs : 0 < s) (hV_pos : 0 < V) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hV_eq : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)) = V)
    (hb : (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n),
            hoeffdingStat (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ
              ∂Equiv.Perm.uniformMeasure (Fin n)) + ρinv * s ≤
            hoeffdingStat (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) σ} ≤
      Real.exp (-min (ρinv * s / c1) ((ρinv * s) ^ 2 / (c2 *
        ∫ τ : Equiv.Perm (Fin n),
          hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ
            ∂Equiv.Perm.uniformMeasure (Fin n)))))
    (hquad : c2 * (ρinv * V) ≤ c1 * s)
    (hcmp : (t / C1) * Real.log (1 + t / (C2 * V)) ≤ ρinv * s / c1) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n),
            hoeffdingStat (truncDown a ρinv⁻¹) τ ∂Equiv.Perm.uniformMeasure (Fin n)) + s ≤
            hoeffdingStat (truncDown a ρinv⁻¹) σ} ≤
      Real.exp (-((t / C1) * Real.log (1 + t / (C2 * V)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hset_eq :
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncDown a ρinv⁻¹) τ ∂μ) + s ≤
          hoeffdingStat (truncDown a ρinv⁻¹) σ} =
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n),
          hoeffdingStat (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ) + ρinv * s ≤
          hoeffdingStat (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, hoeffdingStat_const_mul, integral_const_mul, ← mul_add]
    exact (mul_le_mul_iff_of_pos_left hρinv).symm
  rw [hset_eq]
  have hsq_bound : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ) ≤ ρinv ^ 2 * V :=
    hV_eq ▸ integral_hoeffdingStatSq_truncDown_le a ρinv ρinv⁻¹
  have hVdown_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n),
      hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ :=
    integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg _ τ
  rcases hVdown_nn.eq_or_lt with h0 | hVdown_pos
  · rw [truncDown_tail_eq_empty_of_sq_zero a hρinv hs h0.symm, measureReal_empty]
    exact Real.exp_nonneg _
  · have hmin_eq :
        min (ρinv * s / c1) ((ρinv * s) ^ 2 / (c2 *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ)) =
          ρinv * s / c1 := by
      refine min_eq_left ?_
      have hden_pos : 0 < c2 * ∫ τ : Equiv.Perm (Fin n),
          hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ := mul_pos hc2 hVdown_pos
      have hmul_le : c2 * (ρinv ^ 2 * V) ≤ c1 * ρinv * s := by nlinarith
      calc
        ρinv * s / c1 = (ρinv ^ 2 * s ^ 2) / (c1 * ρinv * s) := by
            field_simp [hρinv.ne', hs.ne']
        _ ≤ (ρinv * s) ^ 2 / (c2 * (ρinv ^ 2 * V)) := by
            rw [show (ρinv * s) ^ 2 = ρinv ^ 2 * s ^ 2 by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_le
        _ ≤ (ρinv * s) ^ 2 / (c2 * ∫ τ : Equiv.Perm (Fin n),
              hoeffdingStatSq (fun i j ↦ ρinv * truncDown a ρinv⁻¹ i j) τ ∂μ) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos
              (mul_le_mul_of_nonneg_left hsq_bound hc2.le)
    rw [hmin_eq] at hb
    exact hb.trans (Real.exp_le_exp.mpr (by linarith))

private lemma truncUp_tail_le_of_cmp {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {ρ s B : ℝ} (hs : 0 < s)
    (hcmp : 0 < ∫ τ : Equiv.Perm (Fin n),
      hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n) →
      B ≤ (s / 4) * Real.log (1 + s / (4 *
        ∫ τ : Equiv.Perm (Fin n),
          hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n),
            hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) + s <
            hoeffdingStat (truncUp a ρ) σ} ≤
      Real.exp (-B) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have haUp_Icc := truncUp_mem_Icc ha ρ
  have hEUp_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρ) τ ∂μ :=
    integral_nonneg fun τ ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one haUp_Icc τ
  rcases hEUp_nn.eq_or_lt with h0 | hEUp_pos
  · rw [truncUp_tail_eq_empty_of_mean_zero ha hs h0.symm, measureReal_empty]
    exact Real.exp_nonneg _
  · exact (hoeffdingStat_bennett_nonneg haUp_Icc hs.le).trans
      (Real.exp_le_exp.mpr (by linarith [hcmp hEUp_pos]))

private lemma hoeffdingStat_union_tail_le {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) {ρ s t B : ℝ}
    (hshift : (∫ τ : Equiv.Perm (Fin n),
      hoeffdingStat (truncDown a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) +
      (∫ τ : Equiv.Perm (Fin n),
        hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) + 2 * s ≤ t)
    (hdown : (Equiv.Perm.uniformMeasure (Fin n)).real
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n),
          hoeffdingStat (truncDown a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) + s ≤
          hoeffdingStat (truncDown a ρ) σ} ≤ Real.exp (-B))
    (hup : (Equiv.Perm.uniformMeasure (Fin n)).real
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n),
          hoeffdingStat (truncUp a ρ) τ ∂Equiv.Perm.uniformMeasure (Fin n)) + s <
          hoeffdingStat (truncUp a ρ) σ} ≤ Real.exp (-B)) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ≤
      2 * Real.exp (-B) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hsub_union :
      {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ⊆
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncDown a ρ) τ ∂μ) + s ≤
            hoeffdingStat (truncDown a ρ) σ} ∪
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρ) τ ∂μ) + s <
            hoeffdingStat (truncUp a ρ) σ} := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hσ ⊢
    by_contra hnot
    push Not at hnot
    linarith [hoeffdingStat_le_truncDown_add_truncUp a ρ σ, hshift, hnot.1, hnot.2]
  have hunion := (measureReal_mono hsub_union (measure_ne_top μ _)).trans
    (measureReal_union_le _ _)
  linarith

/-- **Bennett concentration inequality for a centered Hoeffding statistic (`Theorem 3.1`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[-1, 1]` and total sum
`∑ i, ∑ j, a i j = 0`, and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | t ≤ hoeffdingStat a σ} ≤
  2 * Real.exp (-(t / 36) * Real.log (1 + t / (36 * E[hoeffdingStatSq a])))`. -/
theorem hoeffdingStat_bennett {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : (∑ i : Fin n, ∑ j : Fin n, a i j) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 36) *
        Real.log (1 + t / (36 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let V : ℝ := ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg a τ
  have hmean0 : (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂μ) = 0 := by
    rw [integral_hoeffdingStat, hsum0, mul_zero]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, neg_zero, add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [probReal_univ])
  · rcases hV_nn.eq_or_lt with hV0 | hV_pos
    · rw [hoeffdingStat_ge_empty_of_integral_sq_zero hV0.symm ht_pos, measureReal_empty]
      positivity
    · by_cases ht_small : t ≤ 72 * V
      · have hbern := hoeffdingStat_bernstein ha ht
        rw [hmean0, zero_add] at hbern
        have h1 : t / 36 * Real.log (1 + t / (36 * V)) ≤ t ^ 2 / (128 * V) := by
          have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t / (36 * V))
          calc
            t / 36 * Real.log (1 + t / (36 * V))
                ≤ (t / 36) * (t / (36 * V)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = t ^ 2 / (1296 * V) := by ring
            _ ≤ t ^ 2 / (128 * V) := by gcongr; norm_num
        have h2 : t / 36 * Real.log (1 + t / (36 * V)) ≤ t / 32 := by
          have h1x : 1 + t / (36 * V) ≤ 3 := by
            have : t / (36 * V) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
            linarith
          have hexp3 : (3 : ℝ) ≤ Real.exp (9 / 8) := by
            have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
              Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
            norm_num at hsum; linarith
          have hlog3 : Real.log (1 + t / (36 * V)) ≤ 9 / 8 :=
            (Real.log_le_iff_le_exp (by positivity)).mpr (h1x.trans hexp3)
          nlinarith
        have hmin := Real.exp_le_exp.mpr ((neg_le_neg (le_min h2 h1)).trans_eq (neg_mul _ _).symm)
        dsimp only [V, μ] at hmin
        linarith [hbern.trans hmin, Real.exp_pos (-(t / 36) * Real.log (1 + t / (36 * V)))]
      · push Not at ht_small
        let s : ℝ := (140 / 331 : ℝ) * t
        have hs_pos : 0 < s := by dsimp only [s]; positivity
        have hs_gt_30V : 30 * V < s := by dsimp only [s]; linarith
        let L : ℝ := Real.log (1 + s / (15 * V))
        let ρinv : ℝ := (9 / 4 : ℝ) * L
        have hL_pos : 0 < L := Real.log_pos (by linarith [show 0 < s / (15 * V) by positivity])
        have hρinv_pos : 0 < ρinv := by dsimp only [ρinv]; positivity
        have hρ_pos : 0 < ρinv⁻¹ := inv_pos.mpr hρinv_pos
        have hEUp_le_V := integral_truncUp_le_mul_sq a hρinv_pos
        have hL_le : L ≤ s / (15 * V) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s / (15 * V))
          dsimp only [L]; linarith
        have hEDown_le :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncDown a ρinv⁻¹) τ ∂μ) ≤
              (3 / 20 : ℝ) * s := by
          have hprod : ρinv * V ≤ (3 / 20 : ℝ) * s := calc
            ρinv * V = (9 / 4 : ℝ) * L * V := rfl
            _ ≤ (9 / 4 : ℝ) * (s / (15 * V)) * V := by gcongr
            _ = (3 / 20 : ℝ) * s := by field_simp [hV_pos.ne']; ring
          exact (integral_truncDown_le_of_mean_zero hmean0 ρinv⁻¹).trans (hEUp_le_V.trans hprod)
        have hEUp_sqrt :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) ≤
              (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by
          have hL_sqrt := log_one_add_le_two_sqrt (show 0 ≤ s / (15 * V) by positivity)
          exact hEUp_le_V.trans <| calc
            ρinv * V = (9 / 4 : ℝ) * L * V := rfl
            _ ≤ (9 / 4 : ℝ) * (2 * Real.sqrt (s / (15 * V))) * V := by gcongr
            _ = (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by ring
        have hEUp_le_s :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) <
              (3 / 14 : ℝ) * s := by
          have hsq2 : 21 * (Real.sqrt (s / (15 * V)) * V) < s := by
            have hlhs_nn : 0 ≤ 21 * (Real.sqrt (s / (15 * V)) * V) := by positivity
            have hsq_lt : (21 * (Real.sqrt (s / (15 * V)) * V)) ^ 2 < s ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              have h1 : (21 : ℝ) ^ 2 * ((s / (15 * V)) * V ^ 2) = (441 / 15 : ℝ) * V * s := by
                field_simp [hV_pos.ne']; norm_num
              nlinarith
            nlinarith
          exact hEUp_sqrt.trans_lt (by linarith)
        have hlog_t : Real.log (1 + t / (36 * V)) ≤ L := by
          refine Real.log_le_log (by positivity) ?_
          have h1 : t / (36 * V) ≤ s / (15 * V) := by
            dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
        have htail_down := truncDown_tail_le_of_bernstein a hρinv_pos hs_pos hV_pos
          (c1 := 32) (c2 := 128) (C1 := 36) (C2 := 36) (by norm_num) (by norm_num) rfl
          (by
            have hb := hoeffdingStat_bernstein (truncDown_scaled_mem_Icc a hρ_pos)
              (t := ρinv * s) (mul_nonneg hρinv_pos.le hs_pos.le)
            simpa only [inv_inv] using hb)
          (by
            have h1 : 4 * ρinv * V ≤ s := calc
              4 * ρinv * V = 9 * L * V := by dsimp only [ρinv]; ring
              _ ≤ 9 * (s / (15 * V)) * V := by gcongr
              _ = (3 / 5 : ℝ) * s := by field_simp [hV_pos.ne']; ring
              _ ≤ s := by linarith
            nlinarith)
          (by
            have hcoeff : t / 36 ≤ (9 / 128 : ℝ) * s := by dsimp only [s]; linarith
            rw [show ρinv * s / 32 = ((9 / 128 : ℝ) * s) * L by dsimp only [ρinv]; ring]
            exact mul_le_mul hcoeff hlog_t
              (Real.log_nonneg (by linarith [show 0 < t / (36 * V) by positivity])) (by positivity))
        have htail_up := truncUp_tail_le_of_cmp ha hs_pos
          (B := (t / 36) * Real.log (1 + t / (36 * V))) fun hEUp_pos ↦ by
          set u : ℝ := Real.sqrt (s / (15 * V))
          have hnum_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
          have hdiv_ge : (5 / 6 : ℝ) * u ≤
              s / (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) := by
            have hsqrt_le : (5 / 6 : ℝ) * u ≤ s / (18 * (u * V)) := by
              rw [le_div_iff₀ (by positivity)]
              have hu2 : u ^ 2 = s / (15 * V) := Real.sq_sqrt (by positivity)
              exact le_of_eq <| calc
                (5 / 6 : ℝ) * u * (18 * (u * V)) = 15 * (u ^ 2 * V) := by ring
                _ = s := by rw [hu2]; field_simp [hV_pos.ne']
            have h1 := div_le_div_of_nonneg_left hs_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left hEUp_sqrt (by norm_num : (0 : ℝ) ≤ 4))
            rw [show 4 * ((9 / 2 : ℝ) * (u * V)) = 18 * (u * V) by ring] at h1
            exact hsqrt_le.trans h1
          have hlog_ge : (1 / 3 : ℝ) * L ≤ Real.log (1 + s / (4 *
              ∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ)) := by
            have hx_ge2 : 2 ≤ s / (15 * V) := (le_div_iff₀ (by positivity)).mpr (by linarith)
            have hu_sq : u ^ 2 = s / (15 * V) := Real.sq_sqrt (by positivity)
            have hu_ge1 : 1 ≤ u := by nlinarith [Real.sqrt_nonneg (s / (15 * V))]
            have hu3 : u ^ 3 = s / (15 * V) * u := by rw [show u ^ 3 = u ^ 2 * u by ring, hu_sq]
            have hpoly : 1 + s / (15 * V) ≤ (1 + (5 / 6 : ℝ) * u) ^ 3 := by
              rw [show (1 + (5 / 6 : ℝ) * u) ^ 3 =
                1 + (5 / 2 : ℝ) * u + (25 / 12 : ℝ) * u ^ 2 + (125 / 216 : ℝ) * u ^ 3 by ring,
                hu_sq, hu3]
              nlinarith
            have hlog3 : L ≤ ((3 : ℕ) : ℝ) * Real.log (1 + (5 / 6 : ℝ) * u) := by
              rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpoly
            norm_num at hlog3
            have hmono := Real.log_le_log (by positivity : 0 < 1 + (5 / 6 : ℝ) * u)
              (add_le_add_right hdiv_ge 1)
            linarith
          have hcoeff : t / 36 ≤ (s / 4) * (1 / 3) := by dsimp only [s]; linarith
          have hmul_log := mul_le_mul hcoeff hlog_t
            (Real.log_nonneg (by linarith [show 0 < t / (36 * V) by positivity])) (by positivity)
          have hmul_rhs := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ s / 4)
          linarith
        have hshift :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncDown a ρinv⁻¹) τ ∂μ) +
              (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) + 2 * s ≤ t := by
          have h2 : (331 / 140 : ℝ) * s = t := by dsimp only [s]; ring
          linarith [hEDown_le, hEUp_le_s]
        simpa only [neg_mul] using hoeffdingStat_union_tail_le a hshift
          (by simpa only [neg_mul] using htail_down) htail_up

/-- **Tightened Bennett concentration inequality for a centered Hoeffding statistic
(`Theorem 3.1`, constants `(18, 72)`)**: for any matrix `a : Fin n → Fin n → ℝ` with entries
in `[-1, 1]` and total sum `∑ i, ∑ j, a i j = 0`, and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | t ≤ hoeffdingStat a σ} ≤
  2 * Real.exp (-(t / 18) * Real.log (1 + t / (72 * E[hoeffdingStatSq a])))`. -/
theorem hoeffdingStat_bennett_tight {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : (∑ i : Fin n, ∑ j : Fin n, a i j) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 18) *
        Real.log (1 + t / (72 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let V : ℝ := ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg a τ
  have hmean0 : (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂μ) = 0 := by
    rw [integral_hoeffdingStat, hsum0, mul_zero]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, neg_zero, add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [probReal_univ])
  · rcases hV_nn.eq_or_lt with hV0 | hV_pos
    · rw [hoeffdingStat_ge_empty_of_integral_sq_zero hV0.symm ht_pos, measureReal_empty]
      positivity
    · let s : ℝ := (20 / 43 : ℝ) * t
      have hs_pos : 0 < s := by dsimp only [s]; positivity
      let L : ℝ := Real.log (1 + 3 * s / (100 * V))
      let ρinv : ℝ := (5 / 2 : ℝ) * L
      have hL_pos : 0 < L := Real.log_pos (by linarith [show 0 < 3 * s / (100 * V) by positivity])
      have hρinv_pos : 0 < ρinv := by dsimp only [ρinv]; positivity
      have hρ_pos : 0 < ρinv⁻¹ := inv_pos.mpr hρinv_pos
      have hEUp_le_V := integral_truncUp_le_mul_sq a hρinv_pos
      have hL_le : L ≤ 3 * s / (100 * V) := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 * s / (100 * V))
        dsimp only [L]; linarith
      have hprod_le : ρinv * V ≤ (3 / 40 : ℝ) * s := calc
        ρinv * V = (5 / 2 : ℝ) * L * V := rfl
        _ ≤ (5 / 2 : ℝ) * (3 * s / (100 * V)) * V := by gcongr
        _ = (3 / 40 : ℝ) * s := by field_simp [hV_pos.ne']; ring
      have hEUp_le := hEUp_le_V.trans hprod_le
      have hEDown_le := (integral_truncDown_le_of_mean_zero hmean0 ρinv⁻¹).trans hEUp_le
      have hexp_cmp : (t / 18) * Real.log (1 + t / (72 * V)) ≤ (s / 8) * L := by
        have harg_le : 1 + t / (72 * V) ≤ 1 + 3 * s / (100 * V) := by
          have h1 : t / (72 * V) ≤ 3 * s / (100 * V) := by
            dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
        exact mul_le_mul (by dsimp only [s]; linarith) (Real.log_le_log (by positivity) harg_le)
          (Real.log_nonneg (by linarith [show 0 < t / (72 * V) by positivity])) (by positivity)
      have htail_down := truncDown_tail_le_of_bernstein a hρinv_pos hs_pos hV_pos
        (c1 := 20) (c2 := 800 / 3) (C1 := 18) (C2 := 72) (by norm_num) (by norm_num) rfl
        (by
          have hb := hoeffdingStat_bernstein_tight (truncDown_scaled_mem_Icc a hρ_pos)
            (t := ρinv * s) (mul_nonneg hρinv_pos.le hs_pos.le)
          simp only [inv_inv] at hb
          exact hb.trans_eq (by congr 3; ring))
        (by
          have h1 : (40 / 3 : ℝ) * ρinv * V ≤ s := calc
            (40 / 3 : ℝ) * ρinv * V = (100 / 3 : ℝ) * L * V := by dsimp only [ρinv]; ring
            _ ≤ (100 / 3 : ℝ) * (3 * s / (100 * V)) * V := by gcongr
            _ = s := by field_simp [hV_pos.ne']
          nlinarith)
        (by rw [show ρinv * s / 20 = (s / 8) * L by dsimp only [ρinv]; ring]; exact hexp_cmp)
      have htail_up := truncUp_tail_le_of_cmp ha hs_pos
        (B := (t / 18) * Real.log (1 + t / (72 * V))) fun hEUp_pos ↦ by
        have hL_sqrt := log_one_add_le_two_sqrt (show 0 ≤ 3 * s / (100 * V) by positivity)
        have hEUp_sqrt :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) ≤
              5 * Real.sqrt (3 * s / (100 * V)) * V := hEUp_le_V.trans <| calc
          ρinv * V = (5 / 2 : ℝ) * L * V := rfl
          _ ≤ (5 / 2 : ℝ) * (2 * Real.sqrt (3 * s / (100 * V))) * V := by gcongr
          _ = 5 * Real.sqrt (3 * s / (100 * V)) * V := by ring
        let r : ℝ := s / (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ)
        have hr_pos : 0 < r := by dsimp only [r]; positivity
        have hEUp_sq :
            16 * (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) ^ 2 ≤
              12 * s * V := by
          have h1 : 16 * (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) ^ 2 ≤
              16 * (5 * Real.sqrt (3 * s / (100 * V)) * V) ^ 2 := by gcongr
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
          have h2 : 16 * (5 ^ 2 * (3 * s / (100 * V)) * V ^ 2) = 12 * s * V := by
            field_simp [hV_pos.ne']; ring
          linarith
        have h12 : s / (12 * V) ≤ r ^ 2 := by
          dsimp only [r]; rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h3100 : 3 * s / (100 * V) ≤ s / (12 * V) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hlog_ge : L ≤ 2 * Real.log (1 + r) := by
          have h2 := Real.log_le_log (by positivity : 0 < 1 + 3 * s / (100 * V))
            (show 1 + 3 * s / (100 * V) ≤ (1 + r) ^ 2 by nlinarith [hr_pos.le, h3100.trans h12])
          rw [Real.log_pow, Nat.cast_ofNat] at h2; exact h2
        have hcmp : (s / 8) * L ≤ (s / 4) * Real.log (1 + r) := by nlinarith
        exact hexp_cmp.trans (by dsimp only [r] at hcmp; exact hcmp)
      have hshift :
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncDown a ρinv⁻¹) τ ∂μ) +
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (truncUp a ρinv⁻¹) τ ∂μ) + 2 * s ≤ t := by
        have h2 : (43 / 20 : ℝ) * s = t := by dsimp only [s]; ring
        linarith [hEDown_le, hEUp_le]
      simpa only [neg_mul] using hoeffdingStat_union_tail_le a hshift
        (by simpa only [neg_mul] using htail_down) htail_up

end GeneralBennett

/-! ### 5. Double-centering decomposition (`Remark 3.2`) -/

section DoubleCentering

/-- The double-centered matrix `d_{ij} = a_{ij} - n⁻¹ ∑_k (a_{ik} + a_{kj}) + n⁻² ∑_{k,l} a_{kl}`
associated with `a : Fin n → Fin n → ℝ` (`Remark 3.2`). -/
@[expose] noncomputable def doubleCenterMatrix {n : ℕ} (a : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, (a i k + a k j) +
    ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l

/-- Definitional unfolding of `doubleCenterMatrix`. -/
theorem doubleCenterMatrix_def {n : ℕ} (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    doubleCenterMatrix a i j =
      a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, (a i k + a k j) +
        ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l :=
  rfl

/-- Every row sum of `doubleCenterMatrix a` vanishes for `1 ≤ n`. -/
theorem sum_doubleCenterMatrix_row {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, doubleCenterMatrix a i j) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [doubleCenterMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k ↦ a k j)]; field_simp [hn_ne]; ring

/-- Every column sum of `doubleCenterMatrix a` vanishes for `1 ≤ n`. -/
theorem sum_doubleCenterMatrix_col {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, doubleCenterMatrix a i j) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [doubleCenterMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k ↦ a i k)]; field_simp [hn_ne]; ring

/-- Total entry sum of `doubleCenterMatrix a` vanishes for every `n : ℕ`. -/
theorem sum_doubleCenterMatrix {n : ℕ} (a : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, doubleCenterMatrix a i j) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · exact Finset.sum_eq_zero fun i _ ↦ sum_doubleCenterMatrix_row hn_pos a i

/-- The Hoeffding statistic of `doubleCenterMatrix a` equals
`hoeffdingStat a σ - E[hoeffdingStat a]` (`Remark 3.2`). -/
theorem hoeffdingStat_doubleCenterMatrix_eq_sub_integral {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (doubleCenterMatrix a) σ =
      hoeffdingStat a σ -
        ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [integral_hoeffdingStat]
    simp only [hoeffdingStat_def, doubleCenterMatrix_def, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hperm : ∑ i : Fin n, ∑ k : Fin n, a k (σ i) = ∑ k : Fin n, ∑ j : Fin n, a k j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp σ (fun j ↦ a k j)
    rw [hperm]; field_simp [hn_ne]; ring

private lemma doubleCenterMatrix_mem_Icc_of_mem_Icc {n : ℕ} {a : Fin n → Fin n → ℝ}
    {lo hi : ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc lo hi) (i j : Fin n) :
    doubleCenterMatrix a i j ∈ Set.Icc (2 * lo - 2 * hi) (2 * hi - 2 * lo) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Fin.elim0 i
  · have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have havg1 : ∀ f : Fin n → ℝ, (∀ k, f k ∈ Set.Icc lo hi) →
        (n : ℝ)⁻¹ * ∑ k : Fin n, f k ∈ Set.Icc lo hi := fun f hf ↦ by
      have hlo := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hf k).1
      have hhi := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hf k).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
      rw [Set.mem_Icc, inv_mul_eq_div, le_div_iff₀ hn_pos', div_le_iff₀ hn_pos']
      exact ⟨by linarith, by linarith⟩
    have hrow := havg1 (a i) (ha i)
    have hcol := havg1 (fun k ↦ a k j) (fun k ↦ ha k j)
    have htot : ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l ∈ Set.Icc lo hi := by
      convert havg1 (fun k ↦ (n : ℝ)⁻¹ * ∑ l : Fin n, a k l) (fun k ↦ havg1 (a k) (ha k)) using 1
      simp_rw [← Finset.mul_sum]; ring
    have hrew : doubleCenterMatrix a i j =
        a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, a i k - (n : ℝ)⁻¹ * ∑ k : Fin n, a k j +
          ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l := by
      simp only [doubleCenterMatrix_def, Finset.sum_add_distrib]; ring
    rw [hrew]
    exact ⟨by linarith [(ha i j).1, hrow.2, hcol.2, htot.1],
      by linarith [(ha i j).2, hrow.1, hcol.1, htot.2]⟩

/-- Entrywise bound `|doubleCenterMatrix a i j| ≤ 2` when `a_{ij} ∈ [0, 1]`. -/
theorem doubleCenterMatrix_mem_Icc_two_of_mem_Icc_zero_one {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1) (i j : Fin n) :
    doubleCenterMatrix a i j ∈ Set.Icc (-2 : ℝ) 2 := by
  have h := doubleCenterMatrix_mem_Icc_of_mem_Icc ha i j
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Sharp entrywise bound `|doubleCenterMatrix a i j| ≤ 4` for arbitrary `a_{ij} ∈ [-1, 1]`. -/
theorem doubleCenterMatrix_mem_Icc_four {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1) (i j : Fin n) :
    doubleCenterMatrix a i j ∈ Set.Icc (-4 : ℝ) 4 := by
  have h := doubleCenterMatrix_mem_Icc_of_mem_Icc ha i j
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hoeffdingStat_centered_bennett_scaled {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ i j : Fin n, doubleCenterMatrix a i j ∈ Set.Icc (-c) c)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / (18 * c)) *
        Real.log (1 + t / ((72 / c) *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let d : Fin n → Fin n → ℝ := fun i j ↦ c⁻¹ * doubleCenterMatrix a i j
  have hd_Icc : ∀ i j : Fin n, d i j ∈ Set.Icc (-1 : ℝ) 1 := fun i j ↦ by
    have h := hbd i j; have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    have h1 := mul_le_mul_of_nonneg_left h.1 hc'
    have h2 := mul_le_mul_of_nonneg_left h.2 hc'
    rw [mul_neg, inv_mul_cancel₀ hc.ne'] at h1; rw [inv_mul_cancel₀ hc.ne'] at h2; exact ⟨h1, h2⟩
  have hd_sum : (∑ i : Fin n, ∑ j : Fin n, d i j) = 0 := by
    simp only [d, ← Finset.mul_sum, sum_doubleCenterMatrix, mul_zero]
  have hb := hoeffdingStat_bennett_tight hd_Icc hd_sum (t := t / c) (div_nonneg ht hc.le)
  have hset :
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
          hoeffdingStat a σ} =
      {σ : Equiv.Perm (Fin n) | t / c ≤ hoeffdingStat d σ} := by
    ext σ; simp only [Set.mem_ofPred_eq, d, hoeffdingStat_const_mul,
      hoeffdingStat_doubleCenterMatrix_eq_sub_integral]
    rw [div_le_iff₀ hc, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul, le_sub_iff_add_le,
      add_comm]
  have hsq_eq :
      (∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq d τ ∂Equiv.Perm.uniformMeasure (Fin n)) =
        c⁻¹ ^ 2 * ∫ τ : Equiv.Perm (Fin n),
          hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [hoeffdingStatSq_def, d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hset]; refine hb.trans_eq ?_; rw [hsq_eq]
  congr 2; congr 1
  · field_simp [hc.ne']
  · congr 1; field_simp [hc.ne']

/-- **Centered Bennett bound for general Hoeffding statistics (`Remark 3.2`)**: for arbitrary
`a_{ij} ∈ [-1, 1]`, `|doubleCenterMatrix a i j| ≤ 4` and `hoeffdingStat_bennett_tight` give
constants `4 * 18 = 72` and `72 / 4 = 18`. -/
theorem hoeffdingStat_centered_bennett {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (18 *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) :=
  (hoeffdingStat_centered_bennett_scaled (by norm_num)
    (doubleCenterMatrix_mem_Icc_four ha) ht).trans_eq (by norm_num)

/-- **Centered Bennett bound for non-negative Hoeffding statistics (`Remark 3.2`)**: when
`a_{ij} ∈ [0, 1]`, gives constants `72` and `18`. -/
theorem hoeffdingStat_centered_bennett_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (18 *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) :=
  hoeffdingStat_centered_bennett (fun i j ↦ ⟨by linarith [(ha i j).1], (ha i j).2⟩) ht

private lemma integral_perm_sum {n : ℕ} {ι : Type*}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    (∫ σ : Equiv.Perm (Fin n), ∑ x ∈ s, f x σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      ∑ x ∈ s, ∫ σ : Equiv.Perm (Fin n), f x σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_comm

private lemma integral_perm_mul_apply_eq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (d : Fin n → Fin n → ℝ) {i k : Fin n} (hik : i ≠ k) :
    (∫ σ : Equiv.Perm (Fin n), d i (σ i) * d k (σ k) ∂Equiv.Perm.uniformMeasure (Fin n)) =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, d i j * d k l := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hexpand : ∀ σ : Equiv.Perm (Fin n),
      d i (σ i) * d k (σ k) =
        ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
          (if σ i = j ∧ σ k = l then (1 : ℝ) else 0) * (d i j * d k l) := fun σ ↦ by
    have hne : σ k ∈ Finset.univ.erase (σ i) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hik (σ.injective h.symm), Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [Ne.symm hj]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (σ k) (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun h ↦ False.elim (h hne))]
    simp
  simp_rw [hexpand, integral_perm_sum, integral_mul_const]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
  have hind :
      (∫ σ : Equiv.Perm (Fin n), (if σ i = j ∧ σ k = l then (1 : ℝ) else 0) ∂μ) =
        1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have heq : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = j ∧ σ k = l then (1 : ℝ) else 0) =
        ({σ : Equiv.Perm (Fin n) | σ i = j ∧ σ k = l}).indicator 1 := by
      ext σ; simp [Set.indicator_apply]
    rw [heq, integral_indicator_one (MeasurableSet.of_discrete)]
    simpa [μ] using Equiv.Perm.uniformMeasure_real_apply_pair_eq hik hjl
  rw [hind, one_div]

private lemma integral_perm_sq_apply_eq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (d : Fin n → Fin n → ℝ) (i : Fin n) :
    (∫ σ : Equiv.Perm (Fin n), d i (σ i) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, d i j ^ 2 := by
  let a : Fin n → Fin n → ℝ := fun r j ↦ if r = i then d i j ^ 2 else 0
  have ha_eq : ∀ σ : Equiv.Perm (Fin n), hoeffdingStat a σ = d i (σ i) ^ 2 := fun σ ↦ by
    simp [hoeffdingStat_def, a]
  simp_rw [← ha_eq, integral_hoeffdingStat]; simp [a]

private lemma variance_hoeffdingStat_eq_integral_sq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) :
    ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)) =
      ∫ σ : Equiv.Perm (Fin n),
        (hoeffdingStat (doubleCenterMatrix a) σ) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  exact integral_congr_ae (ae_of_all _ fun σ ↦ by
    dsimp only; rw [← hoeffdingStat_doubleCenterMatrix_eq_sub_integral a σ])

/-- **Variance formula for Hoeffding statistics (`Remark 3.2`)**: for `2 ≤ n` and any matrix
`a : Fin n → Fin n → ℝ`,
`Var(hoeffdingStat a) = (n - 1)⁻¹ * ∑ i, ∑ j, doubleCenterMatrix a i j ^ 2`. -/
theorem variance_hoeffdingStat_eq_sum_sq_doubleCenterMatrix {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ) :
    ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)) =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, doubleCenterMatrix a i j ^ 2 := by
  let μ := Equiv.Perm.uniformMeasure (Fin n); let d := doubleCenterMatrix a
  have hexpand : ∀ σ : Equiv.Perm (Fin n),
      (hoeffdingStat d σ) ^ 2 = ∑ i : Fin n, ∑ k : Fin n, d i (σ i) * d k (σ k) := fun σ ↦ by
    simp only [hoeffdingStat_def, sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [variance_hoeffdingStat_eq_integral_sq]
  change (∫ σ : Equiv.Perm (Fin n), (hoeffdingStat d σ) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) = _
  simp_rw [hexpand, integral_perm_sum]
  change (∑ i : Fin n, ∑ k : Fin n, ∫ σ, d i (σ i) * d k (σ k) ∂μ) = _
  have hsplit : (∑ i : Fin n, ∑ k : Fin n, ∫ σ, d i (σ i) * d k (σ k) ∂μ) =
      (∑ i : Fin n, ∫ σ, d i (σ i) ^ 2 ∂μ) +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∫ σ, d i (σ i) * d k (σ k) ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ∫ σ, d i (σ i) * d k (σ k) ∂μ)
      (Finset.mem_univ i)]
    congr 1; simp_rw [sq]
  have hoff_term : ∀ i : Fin n, ∀ k ∈ Finset.univ.erase i,
      (∫ σ, d i (σ i) * d k (σ k) ∂μ) =
        ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * (-∑ j : Fin n, d i j * d k j) := fun i k hk ↦ by
    rw [integral_perm_mul_apply_eq d (Finset.mem_erase.mp hk).1.symm]; congr 1
    have hrow : ∀ j : Fin n,
        ∑ l ∈ Finset.univ.erase j, d i j * d k l = -(d i j * d k j) := fun j ↦ by
      have hsum_er : d k j + ∑ l ∈ Finset.univ.erase j, d k l = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun l ↦ d k l) (Finset.mem_univ j)]
        exact sum_doubleCenterMatrix_row (by omega : 1 ≤ n) a k
      rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_right hsum_er]; ring
    simp_rw [hrow, Finset.sum_neg_distrib]
  have hoff_sum : (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (-∑ j : Fin n, d i j * d k j)) =
      ∑ i : Fin n, ∑ j : Fin n, d i j ^ 2 := by
    trans ∑ i : Fin n, ∑ j : Fin n, -(∑ k ∈ Finset.univ.erase i, d i j * d k j)
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_er : d i j + ∑ k ∈ Finset.univ.erase i, d k j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ d k j) (Finset.mem_univ i)]
      exact sum_doubleCenterMatrix_col (by omega : 1 ≤ n) a j
    rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_right hsum_er]; ring
  rw [hsplit, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ hoff_term i k hk]
  simp_rw [← Finset.mul_sum]; rw [hoff_sum]
  change (∑ i : Fin n, ∫ σ, d i (σ i) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) + _ = _
  simp_rw [integral_perm_sq_apply_eq d, ← Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn_ne, hn1_ne]; ring

/-- Identity `E[hoeffdingStatSq (doubleCenterMatrix a)] = ((n - 1) / n) * Var(hoeffdingStat a)`
for `2 ≤ n` (`Remark 3.2`). -/
theorem integral_hoeffdingStatSq_doubleCenterMatrix_eq_variance {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ) :
    (∫ τ : Equiv.Perm (Fin n),
        hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (((n : ℝ) - 1) / (n : ℝ)) *
        ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)) := by
  rw [integral_hoeffdingStatSq, variance_hoeffdingStat_eq_sum_sq_doubleCenterMatrix hn a]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn_ne, hn1_ne]

private lemma log_one_add_div_le_of_le {t D₁ D₂ : ℝ} (ht : 0 ≤ t)
    (hiff : D₁ = 0 ↔ D₂ = 0) (h1 : 0 ≤ D₁) (h12 : D₁ ≤ D₂) :
    Real.log (1 + t / D₂) ≤ Real.log (1 + t / D₁) := by
  rcases eq_or_lt_of_le h1 with rfl | h1_pos
  · have h2 : D₂ = 0 := hiff.mp rfl; subst h2; simp
  · have h2_pos : 0 < D₂ := h1_pos.trans_le h12
    exact Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left ht h1_pos h12) 1)

private lemma log_one_add_div_var_le {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    Real.log (1 + t / (c *
        ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)))) ≤
      Real.log (1 + t / (c *
        ∫ τ : Equiv.Perm (Fin n),
          hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  by_cases hn : 2 ≤ n
  · have heq := integral_hoeffdingStatSq_doubleCenterMatrix_eq_variance hn a
    have hV_nn := ProbabilityTheory.variance_nonneg (hoeffdingStat a) μ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hle_var : (∫ τ, hoeffdingStatSq (doubleCenterMatrix a) τ ∂μ) ≤
        ProbabilityTheory.variance (hoeffdingStat a) μ := by
      rw [heq]; exact mul_le_of_le_one_left hV_nn ((div_le_one hn_pos).mpr (by linarith))
    have hsq_nn : 0 ≤ ∫ τ, hoeffdingStatSq (doubleCenterMatrix a) τ ∂μ :=
      integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg _ τ
    have hiff : (c * ∫ τ, hoeffdingStatSq (doubleCenterMatrix a) τ ∂μ = 0) ↔
        (c * ProbabilityTheory.variance (hoeffdingStat a) μ = 0) := by
      rw [heq]; simp [μ, hc.ne', div_ne_zero hn1_pos.ne' hn_pos.ne']
    exact log_one_add_div_le_of_le ht hiff (mul_nonneg hc.le hsq_nn)
      (mul_le_mul_of_nonneg_left hle_var hc.le)
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [variance_hoeffdingStat_eq_integral_sq, hoeffdingStat_def, hoeffdingStatSq_def]
    · have h1 : hoeffdingStat (doubleCenterMatrix a) = 0 := funext fun σ ↦ by
        simp [hoeffdingStat_def, doubleCenterMatrix, Fin.eq_zero (σ 0)]
      have h2 : hoeffdingStatSq (doubleCenterMatrix a) = 0 := funext fun σ ↦ by
        simp [hoeffdingStatSq_def, doubleCenterMatrix, Fin.eq_zero (σ 0)]
      simp [variance_hoeffdingStat_eq_integral_sq, h1, h2]

/-- **Tightened centered Bennett bound in terms of `Var(f)` (`Remark 3.2`)**: for arbitrary
`a_{ij} ∈ [-1, 1]` and `t ≥ 0`,
`P(f ≥ E[f] + t) ≤ 2 * exp(-(t / 72) * log(1 + t / (18 * Var(f))))`. -/
theorem hoeffdingStat_centered_bennett_var_tight {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (18 *
          ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n))))) :=
  (hoeffdingStat_centered_bennett ha ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (log_one_add_div_var_le a (by norm_num : (0 : ℝ) < 18) ht) (by linarith))) (by norm_num))

/-- **Centered Bennett bound in terms of `Var(f)` (`Remark 3.2`, Eq. (3.2))**: for arbitrary
`a_{ij} ∈ [-1, 1]` and `t ≥ 0`,
`P(f ≥ E[f] + t) ≤ 2 * exp(-(t / 72) * log(1 + t / (72 * Var(f))))`. -/
theorem hoeffdingStat_centered_bennett_var {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (72 *
          ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n))))) := by
  have hV_nn :=
    ProbabilityTheory.variance_nonneg (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n))
  have hlog2 := log_one_add_div_le_of_le
    (D₁ := 18 * ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)))
    (D₂ := 72 * ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n)))
    ht (by simp) (by positivity) (by linarith)
  exact (hoeffdingStat_centered_bennett_var_tight ha ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog2 (by linarith))) (by norm_num))

/-- **Centered Bennett bound in terms of `Var(f)` for non-negative matrices (`Remark 3.2`)**:
for `a_{ij} ∈ [0, 1]` and `t ≥ 0`,
`P(f ≥ E[f] + t) ≤ 2 * exp(-(t / 72) * log(1 + t / (18 * Var(f))))`. -/
theorem hoeffdingStat_centered_bennett_var_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (18 *
          ProbabilityTheory.variance (hoeffdingStat a) (Equiv.Perm.uniformMeasure (Fin n))))) :=
  hoeffdingStat_centered_bennett_var_tight
    (fun i j ↦ ⟨by linarith [(ha i j).1], (ha i j).2⟩) ht

end DoubleCentering

end Papers.arxiv_2301_03096
