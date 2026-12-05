module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. R. Mane, "Factorial moments of the Poisson distribution of order k", arXiv:2311.15184 (v1),
https://arxiv.org/abs/2311.15184. Original paper copyright (c) 2023 S. R. Mane, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_15184.CombinatorialSum
public import Papers.arxiv_2311_15184.GeneratingFunction

/-!
# Polynomial Recurrence, Stabilization, and Low-Order Tables for Order k

This module formalizes the Bell-type polynomial recurrence, degree, leading/constant coefficients,
index-set stabilization, explicit low-order polynomials `M_{(1)} .. M_{(6)}`, FMGF `κ`-bridges,
line 223 discrepancy analysis, and order-`2` single-sum reduction for the factorial moments of the
Poisson distribution of order `k`, following S. R. Mane (`arXiv:2311.15184v1`,
`main.tex`, lines 216–298, 304–307, 373, 390, 418):

1. **Recurrence, degree, and leading/constant coefficients**: `poissonOrderFactorialPoly k 0 = 1`,
   `poissonOrderFactorialPoly_succ` via Leibniz differentiation of the FMGF, vanishing constant term
   for `0 < n`, leading coefficient `κ_1 ^ n = (k * (k + 1) / 2) ^ n`, and degree `n` for `0 < k`.
2. **Universal length-`n` stabilization**: fixed-index-set formulas over
   `poissonOrderPartitionFinset n n`.
3. **Low-order polynomials `M_{(1)} .. M_{(6)}`, FMGF `κ`-bridges, and line 223 counterexamples**:
   closed formulas in `κ_1 .. κ_6`, `factorialMoment` / `poissonOrderFMGF` corollaries, expanded
   `M_{(2)}`, and counterexamples on `poissonOrderMeasure` to `M_{(1)}(k, \lambda) = \lambda`.
4. **Order `k = 2` reduction**: single sum over `0 ≤ s ≤ n / 2` and explicit table for `n = 1 .. 6`.

## Main declarations

- **Recurrence & degree**:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_zero_right`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_succ`,
  `Papers.arxiv_2311_15184.coeff_succ_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_eq_zero_of_lt`,
  `Papers.arxiv_2311_15184.coeff_succ_poissonOrderFactorialPoly_eq_sum_range`,
  `Papers.arxiv_2311_15184.coeff_zero_poissonOrderFactorialPoly_of_pos`,
  `Papers.arxiv_2311_15184.coeff_self_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_self_poissonOrderFactorialPoly_eq_closed`,
  `Papers.arxiv_2311_15184.natDegree_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.degree_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.leadingCoeff_poissonOrderFactorialPoly`.
- **Stabilization**:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_eq_sum_fin_self`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum_fin_self`.
- **Low-order moments, FMGF `κ`-bridges & line 223**:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_one_right` through
  `Papers.arxiv_2311_15184.factorialMoment_six_poissonOrderMeasure_eq_kappa`.
- **Order `k = 2`**:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_two_left` through
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_two_six`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.15184v1`, lines 216–298,
304–307, 373, 390, 418)

- Lines 216–217, 304–307:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_zero_right` through
  `Papers.arxiv_2311_15184.leadingCoeff_poissonOrderFactorialPoly`.
- Lines 218–219:
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_eq_sum_fin_self`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum_fin_self`.
- Lines 221–232 (`\label{eq:M2}`):
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_one_right` through
  `Papers.arxiv_2311_15184.factorialMoment_two_poissonOrderMeasure_one_eq`.
- Lines 239–260 (`\label{eq:facmom_orderk_k2}`):
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_two_left` through
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_two_six`.
- Lines 275–298, 373, 390, 418 (`\label{eq:M2_kappa}`, `\label{eq:M3_kappa}`):
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_succ`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_two_right` through
  `Papers.arxiv_2311_15184.factorialMoment_six_poissonOrderMeasure_eq_kappa`.

## Formalization notes

In `main.tex` (`arXiv:2311.15184v1`, item 1, line 223), the `n = 1`
case of the combinatorial sum is written as `M_{(1)}(k, \lambda) = \lambda` for all `k ≥ 1`,
omitting `\binom{k + 1}{2} = k(k + 1)/2` from the `j = 1` summand (whereas lines 167, 248, 279, and
373 include `\kappa_1 = \binom{k + 1}{2}`). For `2 ≤ k` and `0 < r`, the first factorial moment of
`poissonOrderMeasure k r` strictly exceeds `(r : ℝ)` (equal to `3 ≠ 1` at `k = 2, r = 1`; see
`Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_two_one_eq`,
`Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_two_one_ne`, and
`Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_ne_of_two_le`); the exact
identity valid for all `k` is `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_one_right` /
`Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_eq_kappa`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15184

open ProbabilityTheory Polynomial
open scoped ContDiff NNReal Nat

/-! ### Bell-polynomial recurrence, degree, and constant/leading coefficients -/

section RecurrenceAndDegree

/-- At `n = 0`, `poissonOrderFactorialPoly k 0` is the constant polynomial `1` for every `k : ℕ`. -/
@[simp]
theorem poissonOrderFactorialPoly_zero_right (k : ℕ) : poissonOrderFactorialPoly k 0 = 1 := by
  simp [poissonOrderFactorialPoly_def, poissonOrderPartitionFinset_zero_right]

private lemma poissonOrderFMGF_one_add_eq_exp_range (k N : ℕ) (hkN : k ≤ N) (lam u : ℝ) :
    poissonOrderFMGF k lam (1 + u) =
      Real.exp (lam * ∑ m ∈ Finset.range N, (poissonOrderKappa k (m + 1) : ℝ) * u ^ (m + 1)) := by
  rw [poissonOrderFMGF_def, ← Real.exp_add]
  congr 1
  have hsub : -(k : ℝ) * lam + lam * ∑ j ∈ Finset.Icc 1 k, (1 + u) ^ j =
      lam * ∑ j ∈ Finset.Icc 1 k, ((1 + u) ^ j - 1) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    ring
  rw [hsub, sum_Icc_one_add_pow_sub_one]
  congr 1
  have hbij : ∑ m ∈ Finset.range k, (poissonOrderKappa k (m + 1) : ℝ) * u ^ (m + 1) =
      ∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * u ^ j := by
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ fun _ _ ↦ by rw [poissonOrderKappa_def]
    · exact fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩
    · exact fun _ _ _ _ h ↦ Nat.succ.inj h
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [← hbij]
  refine Finset.sum_subset (Finset.range_mono hkN) fun m _ hmk ↦ ?_
  rw [Finset.mem_range, not_lt] at hmk
  simp [poissonOrderKappa_eq_zero_of_lt (Nat.lt_succ_of_le hmk)]

/-- Bell-type polynomial recurrence for `poissonOrderFactorialPoly k (n + 1)` obtained by Leibniz
differentiation of the shifted factorial moment generating function at `0`. -/
theorem poissonOrderFactorialPoly_succ (k n : ℕ) :
    poissonOrderFactorialPoly k (n + 1) =
      X * ∑ m ∈ Finset.range (n + 1),
        C ((Nat.choose n m : ℝ) * ((m + 1)! : ℝ) * (poissonOrderKappa k (m + 1) : ℝ)) *
          poissonOrderFactorialPoly k (n - m) := by
  symm
  refine eq_poissonOrderFactorialPoly_of_forall_eval fun r ↦ ?_
  let N : ℕ := max k (n + 1)
  let P : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range N, (poissonOrderKappa k (m + 1) : ℝ) * u ^ (m + 1)
  let P' : ℝ → ℝ := fun u ↦
    ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) * u ^ m
  let F : ℝ → ℝ := fun u ↦ poissonOrderFMGF k (r : ℝ) (1 + u)
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (P' u) u := fun u ↦ by
    convert (HasDerivAt.fun_sum fun m (_ : m ∈ Finset.range N) ↦
      (hasDerivAt_pow (m + 1) u).const_mul (poissonOrderKappa k (m + 1) : ℝ)) using 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_sub_cancel]
    ring
  have hF_eq : F = fun u ↦ Real.exp ((r : ℝ) * P u) :=
    funext fun u ↦ poissonOrderFMGF_one_add_eq_exp_range k N (le_max_left _ _) (r : ℝ) u
  have hF_deriv : deriv F = fun u ↦ ((r : ℝ) * P' u) * F u := by
    ext u
    have hd : HasDerivAt F (Real.exp ((r : ℝ) * P u) * ((r : ℝ) * P' u)) u := by
      rw [hF_eq]
      exact ((hP_deriv u).const_mul (r : ℝ)).exp
    rw [hd.deriv, hF_eq, mul_comm]
  have hF_eval : ∀ d : ℕ, iteratedDeriv d F 0 = (poissonOrderFactorialPoly k d).eval (r : ℝ) := by
    intro d
    have htr := congrFun (iteratedDeriv_comp_const_add d (poissonOrderFMGF k (r : ℝ)) 1) 0
    dsimp only [F]
    rw [htr, add_zero, ← factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf,
      eval_poissonOrderFactorialPoly]
  have hP'_iter : ∀ i ∈ Finset.range (n + 1),
      iteratedDeriv i (fun u ↦ (r : ℝ) * P' u) 0 =
        (r : ℝ) * (((i + 1)! : ℝ) * (poissonOrderKappa k (i + 1) : ℝ)) := by
    intro i hi
    have hiN : i ∈ Finset.range N :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_max_right _ _))
    rw [iteratedDeriv_const_mul_field]
    congr 1
    dsimp only [P']
    rw [iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
    have hterm : ∀ m ∈ Finset.range N,
        iteratedDeriv i
            (fun u : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) * u ^ m) 0 =
          if m = i then ((m + 1)! : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) else 0 := by
      intro m _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      rcases eq_or_ne m i with rfl | hmi
      · simp only [↓reduceIte]
        rw [show ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) by exact_mod_cast m.factorial_succ]
        ring
      · simp only [hmi, hmi.symm, ↓reduceIte, Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [hiN, ↓reduceIte]
  have hstep : iteratedDeriv (n + 1) F 0 =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * iteratedDeriv m (fun u ↦ (r : ℝ) * P' u) 0 *
          iteratedDeriv (n - m) F 0 := by
    have hcont1 : ContDiffAt ℝ n (fun u ↦ (r : ℝ) * P' u) 0 := by dsimp only [P']; fun_prop
    have hcont2 : ContDiffAt ℝ n F 0 := by rw [hF_eq]; dsimp only [P]; fun_prop
    rw [iteratedDeriv_succ', hF_deriv]
    exact iteratedDeriv_fun_mul hcont1 hcont2
  rw [← eval_poissonOrderFactorialPoly, ← hF_eval (n + 1), hstep, eval_mul, eval_X,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hP'_iter m hm, hF_eval (n - m), eval_mul, eval_C]
  ring

/-- Coefficient recurrence for `(poissonOrderFactorialPoly k (n + 1)).coeff (j + 1)`. -/
theorem coeff_succ_poissonOrderFactorialPoly (k n j : ℕ) :
    (poissonOrderFactorialPoly k (n + 1)).coeff (j + 1) =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * ((m + 1)! : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) *
          (poissonOrderFactorialPoly k (n - m)).coeff j := by
  rw [poissonOrderFactorialPoly_succ, coeff_X_mul, finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ coeff_C_mul _

/-- Coefficients of `poissonOrderFactorialPoly k n` vanish above degree `n`. -/
theorem coeff_poissonOrderFactorialPoly_eq_zero_of_lt {k n j : ℕ} (hnj : n < j) :
    (poissonOrderFactorialPoly k n).coeff j = 0 := by
  rw [coeff_poissonOrderFactorialPoly]
  have hempty :
      (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = j) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hv hsum
    have hle := sum_le_of_mem_poissonOrderPartitionFinset hv
    omega
  simp [hempty]

/-- Truncated coefficient recurrence for `(poissonOrderFactorialPoly k (n + 1)).coeff (j + 1)` when
`n ≤ j + d`. -/
theorem coeff_succ_poissonOrderFactorialPoly_eq_sum_range (k : ℕ) {n j d : ℕ}
    (hd : d ≤ n) (hnjd : n ≤ j + d) :
    (poissonOrderFactorialPoly k (n + 1)).coeff (j + 1) =
      ∑ m ∈ Finset.range (d + 1),
        (Nat.choose n m : ℝ) * ((m + 1)! : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) *
          (poissonOrderFactorialPoly k (n - m)).coeff j := by
  rw [coeff_succ_poissonOrderFactorialPoly]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun m hm hmd ↦ ?_
  rw [Finset.mem_range] at hm
  rw [Finset.mem_range, not_lt] at hmd
  rw [coeff_poissonOrderFactorialPoly_eq_zero_of_lt (by omega), mul_zero]

/-- For every `k : ℕ` and `0 < n`, `poissonOrderFactorialPoly k n` has zero constant term. -/
theorem coeff_zero_poissonOrderFactorialPoly_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).coeff 0 = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [poissonOrderFactorialPoly_succ, coeff_X_mul_zero]

/-- The `X ^ n` coefficient of `poissonOrderFactorialPoly k n` is `(poissonOrderKappa k 1) ^ n`. -/
theorem coeff_self_poissonOrderFactorialPoly (k n : ℕ) :
    (poissonOrderFactorialPoly k n).coeff n = (poissonOrderKappa k 1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coeff_succ_poissonOrderFactorialPoly_eq_sum_range k (Nat.zero_le n) (by omega),
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, Nat.factorial_one, one_mul,
      Nat.sub_zero, ih]
    ring

/-- Closed-form `X ^ n` coefficient of `poissonOrderFactorialPoly k n`: `(k * (k + 1) / 2) ^ n`. -/
theorem coeff_self_poissonOrderFactorialPoly_eq_closed (k n : ℕ) :
    (poissonOrderFactorialPoly k n).coeff n = ((k * (k + 1) : ℝ) / 2) ^ n := by
  rw [coeff_self_poissonOrderFactorialPoly, poissonOrderKappa_one_cast]

/-- For `0 < k`, the `X ^ n` coefficient of `poissonOrderFactorialPoly k n` is nonzero. -/
theorem coeff_self_poissonOrderFactorialPoly_ne_zero {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (poissonOrderFactorialPoly k n).coeff n ≠ 0 := by
  rw [coeff_self_poissonOrderFactorialPoly]
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr (poissonOrderKappa_pos_of_le hk).ne')

/-- For `0 < k`, `poissonOrderFactorialPoly k n` has `natDegree` equal to `n`. -/
theorem natDegree_poissonOrderFactorialPoly {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (poissonOrderFactorialPoly k n).natDegree = n :=
  le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_poissonOrderFactorialPoly_eq_zero_of_lt hj)
    (le_natDegree_of_ne_zero (coeff_self_poissonOrderFactorialPoly_ne_zero hk n))

/-- For `0 < k`, `poissonOrderFactorialPoly k n` has `degree` equal to `(n : WithBot ℕ)`. -/
theorem degree_poissonOrderFactorialPoly {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (poissonOrderFactorialPoly k n).degree = (n : WithBot ℕ) := by
  have hne : poissonOrderFactorialPoly k n ≠ 0 := fun h0 ↦
    coeff_self_poissonOrderFactorialPoly_ne_zero hk n (by simp [h0])
  rw [degree_eq_natDegree hne, natDegree_poissonOrderFactorialPoly hk n]

/-- For `0 < k`, the leading coefficient of `poissonOrderFactorialPoly k n` is
`((k * (k + 1)) / 2) ^ n`. -/
theorem leadingCoeff_poissonOrderFactorialPoly {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (poissonOrderFactorialPoly k n).leadingCoeff = ((k * (k + 1) : ℝ) / 2) ^ n := by
  rw [leadingCoeff, natDegree_poissonOrderFactorialPoly hk n,
    coeff_self_poissonOrderFactorialPoly_eq_closed]

end RecurrenceAndDegree

/-! ### Index-set stabilization and universal length-`n` formula -/

section Stabilization

@[to_additive]
private lemma prod_extendWeightedPart_eq {M : Type*} [CommMonoid M] {m k : ℕ} (hmk : m ≤ k)
    (u : Fin m → ℕ) (F : ℕ → ℕ → M) (hF0 : ∀ d, F d 0 = 1) :
    ∏ i : Fin k, F i.1 (extendWeightedPart (k := k) u i) = ∏ j : Fin m, F j.1 (u j) := by
  let s : Finset (Fin k) := Finset.univ.image (Fin.castLE hmk)
  have hsub : ∏ i ∈ s, F i.1 (extendWeightedPart (k := k) u i) =
      ∏ i : Fin k, F i.1 (extendWeightedPart (k := k) u i) := by
    refine Finset.prod_subset (Finset.subset_univ s) fun i _ his ↦ ?_
    have hge : m ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      exact his (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [extendWeightedPart_apply_of_le u hge, hF0]
  rw [← hsub, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.val_castLE, j.2]

/-- Universal fixed-index-set representation of `poissonOrderFactorialPoly k n` over
`poissonOrderPartitionFinset n n` for all `k, n : ℕ`: for `n ≤ k` coordinates above `n` vanish by
the partition weight bound, and for `k < n` summands using parts `> k` vanish via
`poissonOrderKappa k (i.1 + 1) = 0`. -/
theorem poissonOrderFactorialPoly_eq_sum_fin_self (k n : ℕ) :
    poissonOrderFactorialPoly k n =
      C (n ! : ℝ) * ∑ u ∈ poissonOrderPartitionFinset n n,
        monomial (∑ i : Fin n, u i)
          (∏ i : Fin n, (poissonOrderKappa k (i.1 + 1) : ℝ) ^ u i / ((u i)! : ℝ)) := by
  let F : ℕ → ℕ → ℝ := fun d c ↦ (poissonOrderKappa k (d + 1) : ℝ) ^ c / (c ! : ℝ)
  have hF0 : ∀ d, F d 0 = 1 := fun d ↦ by simp [F]
  have hw0 : ∀ d, (d + 1) * 0 = 0 := fun _ ↦ mul_zero _
  have hs0 : ∀ _ : ℕ, (0 : ℕ) = 0 := fun _ ↦ rfl
  rw [poissonOrderFactorialPoly_def]
  congr 1
  simp_rw [← poissonOrderKappa_def]
  rcases le_total n k with hnk | hkn
  · rw [sum_poissonOrderPartitionFinset_of_le hnk]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [sum_extendWeightedPart_eq hnk u (fun _ c ↦ c) hs0, prod_extendWeightedPart_eq hnk u F hF0]
  · classical
    let img : Finset (Fin n → ℕ) :=
      (poissonOrderPartitionFinset k n).image (extendWeightedPart (k := n))
    have himg_sub : img ⊆ poissonOrderPartitionFinset n n := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rw [mem_poissonOrderPartitionFinset,
        sum_extendWeightedPart_eq hkn v (fun d c ↦ (d + 1) * c) hw0]
      exact (mem_poissonOrderPartitionFinset k n v).mp hv
    have hzero : ∀ u ∈ poissonOrderPartitionFinset n n, u ∉ img →
        monomial (∑ i : Fin n, u i) (∏ i : Fin n, F i.1 (u i)) = 0 := by
      intro u hu hnmem
      have hex : ∃ i : Fin n, k ≤ i.1 ∧ u i ≠ 0 := by
        by_contra hall
        push Not at hall
        let v : Fin k → ℕ := fun j ↦ u (Fin.castLE hkn j)
        have hveq : extendWeightedPart (k := n) v = u := funext fun i ↦ by
          by_cases hi : i.1 < k
          · simp [v, hi, Fin.castLE]
          · rw [extendWeightedPart_apply_of_le v (not_lt.mp hi), hall i (not_lt.mp hi)]
        have hvmem : v ∈ poissonOrderPartitionFinset k n := by
          rw [mem_poissonOrderPartitionFinset,
            ← sum_extendWeightedPart_eq hkn v (fun d c ↦ (d + 1) * c) hw0, hveq]
          exact (mem_poissonOrderPartitionFinset n n u).mp hu
        exact hnmem (Finset.mem_image.mpr ⟨v, hvmem, hveq⟩)
      rcases hex with ⟨i₀, hi₀k, hi₀ne⟩
      have hprod0 : ∏ i : Fin n, F i.1 (u i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          simp [F, poissonOrderKappa_eq_zero_of_lt (Nat.lt_succ_of_le hi₀k), zero_pow hi₀ne])
      rw [hprod0, monomial_zero_right]
    have hinj : ∀ v₁ ∈ poissonOrderPartitionFinset k n, ∀ v₂ ∈ poissonOrderPartitionFinset k n,
        extendWeightedPart (k := n) v₁ = extendWeightedPart (k := n) v₂ → v₁ = v₂ :=
      fun _ _ _ _ h ↦ funext fun j ↦ by
        simpa [Fin.val_castLE, j.2] using congrFun h (Fin.castLE hkn j)
    rw [← Finset.sum_subset himg_sub hzero, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [sum_extendWeightedPart_eq hkn v (fun _ c ↦ c) hs0, prod_extendWeightedPart_eq hkn v F hF0]

/-- Universal fixed-index-set formula for the `n`-th falling-factorial moment of
`poissonOrderMeasure k r` over `poissonOrderPartitionFinset n n`, valid for all `k, n : ℕ`. -/
theorem factorialMoment_poissonOrderMeasure_eq_sum_fin_self (k n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) * ∑ u ∈ poissonOrderPartitionFinset n n,
        ∏ i : Fin n, (r : ℝ) ^ u i / ((u i)! : ℝ) * (poissonOrderKappa k (i.1 + 1) : ℝ) ^ u i := by
  rw [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_eq_sum_fin_self, eval_mul, eval_C,
    eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_monomial, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

end Stabilization

/-! ### Explicit polynomials `M_{(1)} .. M_{(6)}`, FMGF `κ`-bridges, and line 223 analysis -/

section LowOrderMomentsAndDiscrepancy

/-- Exact first factorial moment polynomial: `poissonOrderFactorialPoly k 1 = C κ_1 * X`. -/
theorem poissonOrderFactorialPoly_one_right (k : ℕ) :
    poissonOrderFactorialPoly k 1 = C (poissonOrderKappa k 1 : ℝ) * X := by
  simp [poissonOrderFactorialPoly_succ, mul_comm]

/-- Exact first falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1`. -/
theorem factorialMoment_one_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) * (r : ℝ) := by
  rw [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_one_right]
  simp

/-- First derivative of `poissonOrderFMGF k lam` at `t = 1` in terms of `poissonOrderKappa k 1`. -/
theorem deriv_poissonOrderFMGF_one_eq_kappa (k : ℕ) (lam : ℝ) :
    deriv (poissonOrderFMGF k lam) 1 = (poissonOrderKappa k 1 : ℝ) * lam := by
  rw [deriv_poissonOrderFMGF_one, poissonOrderKappa_def]

/-- At `k = 2, r = 1`, the first falling-factorial moment of `poissonOrderMeasure 2 1` is `3`. -/
theorem factorialMoment_one_poissonOrderMeasure_two_one_eq :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure 2 1) = 3 := by
  rw [factorialMoment_one_poissonOrderMeasure_eq_kappa, poissonOrderKappa_one_cast]
  norm_num

/-- Concrete intended-domain counterexample (`k = 2, r = 1`) showing that the first
falling-factorial moment of `poissonOrderMeasure 2 1` is not equal to `1`. -/
theorem factorialMoment_one_poissonOrderMeasure_two_one_ne :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure 2 1) ≠ (1 : ℝ) := by
  rw [factorialMoment_one_poissonOrderMeasure_two_one_eq]
  norm_num

/-- For every `2 ≤ k` and `0 < r`, the first falling-factorial moment of `poissonOrderMeasure k r`
is strictly distinct from `(r : ℝ)`. -/
theorem factorialMoment_one_poissonOrderMeasure_ne_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {r : ℝ≥0} (hr : 0 < r) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure k r) ≠ (r : ℝ) := by
  rw [factorialMoment_one_poissonOrderMeasure_eq_kappa, poissonOrderKappa_one_cast]
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hgt : (1 : ℝ) < (k * (k + 1) : ℝ) / 2 := by nlinarith
  exact ne_of_gt (by nlinarith)

/-- Exact second factorial moment polynomial `M_{(2)}` in terms of `κ_1` and `κ_2`. -/
theorem poissonOrderFactorialPoly_two_right (k : ℕ) :
    poissonOrderFactorialPoly k 2 =
      C ((poissonOrderKappa k 1 : ℝ) ^ 2) * X ^ 2 + C (2 * (poissonOrderKappa k 2 : ℝ)) * X := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, poissonOrderFactorialPoly_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [poissonOrderFactorialPoly_one_right]
  simp only [map_ofNat, C_eq_natCast]
  ring

/-- Second falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1` and `κ_2`. -/
theorem factorialMoment_two_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 2 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) ^ 2 * (r : ℝ) ^ 2 +
        2 * (poissonOrderKappa k 2 : ℝ) * (r : ℝ) := by
  simp [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_two_right]

/-- Second derivative of `poissonOrderFMGF k lam` at `t = 1` in terms of `κ_1` and `κ_2`. -/
theorem iteratedDeriv_two_poissonOrderFMGF_one_eq_kappa (k : ℕ) (lam : ℝ) :
    iteratedDeriv 2 (poissonOrderFMGF k lam) 1 =
      (poissonOrderKappa k 1 : ℝ) ^ 2 * lam ^ 2 + 2 * (poissonOrderKappa k 2 : ℝ) * lam := by
  rw [iteratedDeriv_two_poissonOrderFMGF_one_eq_choose, poissonOrderKappa_def,
    poissonOrderKappa_def]
  norm_num [Nat.factorial]
  ring

/-- Closed-form polynomial formula for `poissonOrderFactorialPoly k 2` in terms of `k`. -/
theorem poissonOrderFactorialPoly_two_right_eq_closed (k : ℕ) :
    poissonOrderFactorialPoly k 2 =
      C (((k * (k + 1) : ℝ) / 2) ^ 2) * X ^ 2 +
        C (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3) * X := by
  have h2 : 2 * (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 6) =
      ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3 := by ring
  rw [poissonOrderFactorialPoly_two_right, poissonOrderKappa_one_cast, poissonOrderKappa_two_cast,
    h2]

/-- At `k = 1`, the second falling-factorial moment of `poissonOrderMeasure 1 r` equals `r ^ 2`. -/
theorem factorialMoment_two_poissonOrderMeasure_one_eq (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 2 (poissonOrderMeasure 1 r) = (r : ℝ) ^ 2 :=
  factorialMoment_poissonOrderMeasure_one_left 2 r

/-- Exact third factorial moment polynomial `M_{(3)}` in terms of `κ_1, κ_2, κ_3`. -/
theorem poissonOrderFactorialPoly_three_right (k : ℕ) :
    poissonOrderFactorialPoly k 3 =
      C ((poissonOrderKappa k 1 : ℝ) ^ 3) * X ^ 3 +
        C (6 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 2 : ℝ)) * X ^ 2 +
        C (6 * (poissonOrderKappa k 3 : ℝ)) * X := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, poissonOrderFactorialPoly_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [poissonOrderFactorialPoly_two_right, poissonOrderFactorialPoly_one_right]
  simp only [map_mul, map_pow, map_ofNat, C_eq_natCast]; ring

/-- Third falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1, κ_2, κ_3`. -/
theorem factorialMoment_three_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) ^ 3 * (r : ℝ) ^ 3 +
        6 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 2 : ℝ) * (r : ℝ) ^ 2 +
        6 * (poissonOrderKappa k 3 : ℝ) * (r : ℝ) := by
  simp [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_three_right]

/-- Third derivative of `poissonOrderFMGF k lam` at `t = 1` in terms of `κ_1, κ_2, κ_3`. -/
theorem iteratedDeriv_three_poissonOrderFMGF_one_eq_kappa (k : ℕ) (lam : ℝ) :
    iteratedDeriv 3 (poissonOrderFMGF k lam) 1 =
      (poissonOrderKappa k 1 : ℝ) ^ 3 * lam ^ 3 +
        6 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 2 : ℝ) * lam ^ 2 +
        6 * (poissonOrderKappa k 3 : ℝ) * lam := by
  rw [iteratedDeriv_three_poissonOrderFMGF_one_eq_choose, poissonOrderKappa_def,
    poissonOrderKappa_def, poissonOrderKappa_def]
  norm_num [Nat.factorial]; ring

/-- Exact fourth factorial moment polynomial `M_{(4)}` in terms of `κ_1 .. κ_4`. -/
theorem poissonOrderFactorialPoly_four_right (k : ℕ) :
    poissonOrderFactorialPoly k 4 =
      C ((poissonOrderKappa k 1 : ℝ) ^ 4) * X ^ 4 +
        C (12 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 2 : ℝ)) * X ^ 3 +
        C (12 * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          24 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * X ^ 2 +
        C (24 * (poissonOrderKappa k 4 : ℝ)) * X := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, poissonOrderFactorialPoly_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [poissonOrderFactorialPoly_three_right, poissonOrderFactorialPoly_two_right,
    poissonOrderFactorialPoly_one_right]
  simp only [map_mul, map_pow, map_ofNat, C_eq_natCast]; ring

/-- Fourth falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1 .. κ_4`. -/
theorem factorialMoment_four_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 4 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) ^ 4 * (r : ℝ) ^ 4 +
        12 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 2 : ℝ) * (r : ℝ) ^ 3 +
        (12 * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          24 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * (r : ℝ) ^ 2 +
        24 * (poissonOrderKappa k 4 : ℝ) * (r : ℝ) := by
  simp [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_four_right]

/-- Exact fifth factorial moment polynomial `M_{(5)}` in terms of `κ_1 .. κ_5`. -/
theorem poissonOrderFactorialPoly_five_right (k : ℕ) :
    poissonOrderFactorialPoly k 5 =
      C ((poissonOrderKappa k 1 : ℝ) ^ 5) * X ^ 5 +
        C (20 * (poissonOrderKappa k 1 : ℝ) ^ 3 * (poissonOrderKappa k 2 : ℝ)) * X ^ 4 +
        C (60 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          60 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 3 : ℝ)) * X ^ 3 +
        C (120 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 4 : ℝ) +
          120 * (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * X ^ 2 +
        C (120 * (poissonOrderKappa k 5 : ℝ)) * X := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, poissonOrderFactorialPoly_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [poissonOrderFactorialPoly_four_right, poissonOrderFactorialPoly_three_right,
    poissonOrderFactorialPoly_two_right, poissonOrderFactorialPoly_one_right]
  simp only [map_add, map_mul, map_pow, map_ofNat, C_eq_natCast]; ring

/-- Fifth falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1 .. κ_5`. -/
theorem factorialMoment_five_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 5 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) ^ 5 * (r : ℝ) ^ 5 +
        20 * (poissonOrderKappa k 1 : ℝ) ^ 3 * (poissonOrderKappa k 2 : ℝ) * (r : ℝ) ^ 4 +
        (60 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          60 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 3 : ℝ)) * (r : ℝ) ^ 3 +
        (120 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 4 : ℝ) +
          120 * (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * (r : ℝ) ^ 2 +
        120 * (poissonOrderKappa k 5 : ℝ) * (r : ℝ) := by
  simp [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_five_right]

/-- Exact sixth factorial moment polynomial `M_{(6)}` in terms of `κ_1 .. κ_6`. -/
theorem poissonOrderFactorialPoly_six_right (k : ℕ) :
    poissonOrderFactorialPoly k 6 =
      C ((poissonOrderKappa k 1 : ℝ) ^ 6) * X ^ 6 +
        C (30 * (poissonOrderKappa k 1 : ℝ) ^ 4 * (poissonOrderKappa k 2 : ℝ)) * X ^ 5 +
        C (180 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          120 * (poissonOrderKappa k 1 : ℝ) ^ 3 * (poissonOrderKappa k 3 : ℝ)) * X ^ 4 +
        C (360 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 4 : ℝ) +
          120 * (poissonOrderKappa k 2 : ℝ) ^ 3 + 720 * (poissonOrderKappa k 1 : ℝ) *
            (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * X ^ 3 +
        C (720 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 5 : ℝ) +
          720 * (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 4 : ℝ) +
          360 * (poissonOrderKappa k 3 : ℝ) ^ 2) * X ^ 2 +
        C (720 * (poissonOrderKappa k 6 : ℝ)) * X := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, poissonOrderFactorialPoly_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [poissonOrderFactorialPoly_five_right, poissonOrderFactorialPoly_four_right,
    poissonOrderFactorialPoly_three_right, poissonOrderFactorialPoly_two_right,
    poissonOrderFactorialPoly_one_right]
  simp only [map_add, map_mul, map_pow, map_ofNat, C_eq_natCast]; ring

/-- Sixth falling-factorial moment of `poissonOrderMeasure k r` in terms of `κ_1 .. κ_6`. -/
theorem factorialMoment_six_poissonOrderMeasure_eq_kappa (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 6 (poissonOrderMeasure k r) =
      (poissonOrderKappa k 1 : ℝ) ^ 6 * (r : ℝ) ^ 6 +
        30 * (poissonOrderKappa k 1 : ℝ) ^ 4 * (poissonOrderKappa k 2 : ℝ) * (r : ℝ) ^ 5 +
        (180 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 2 : ℝ) ^ 2 +
          120 * (poissonOrderKappa k 1 : ℝ) ^ 3 * (poissonOrderKappa k 3 : ℝ)) * (r : ℝ) ^ 4 +
        (360 * (poissonOrderKappa k 1 : ℝ) ^ 2 * (poissonOrderKappa k 4 : ℝ) +
          120 * (poissonOrderKappa k 2 : ℝ) ^ 3 + 720 * (poissonOrderKappa k 1 : ℝ) *
            (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 3 : ℝ)) * (r : ℝ) ^ 3 +
        (720 * (poissonOrderKappa k 1 : ℝ) * (poissonOrderKappa k 5 : ℝ) +
          720 * (poissonOrderKappa k 2 : ℝ) * (poissonOrderKappa k 4 : ℝ) +
          360 * (poissonOrderKappa k 3 : ℝ) ^ 2) * (r : ℝ) ^ 2 +
        720 * (poissonOrderKappa k 6 : ℝ) * (r : ℝ) := by
  simp [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_six_right]

end LowOrderMomentsAndDiscrepancy

/-! ### Order `k = 2` single-sum formula and low-order table -/

section OrderTwo

/-- Single-sum representation of `poissonOrderFactorialPoly 2 n` over `0 ≤ s ≤ n / 2`. -/
theorem poissonOrderFactorialPoly_two_left (n : ℕ) :
    poissonOrderFactorialPoly 2 n =
      ∑ s ∈ Finset.range (n / 2 + 1), monomial (n - s)
        ((n ! : ℝ) / (((n - 2 * s)! : ℝ) * (s ! : ℝ)) *
          (poissonOrderKappa 2 1 : ℝ) ^ (n - 2 * s) * (poissonOrderKappa 2 2 : ℝ) ^ s) := by
  rw [poissonOrderFactorialPoly_def, sum_poissonOrderPartitionFinset_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : 2 * s ≤ n := by rw [Finset.mem_range, Nat.lt_succ_iff] at hs; omega
  rw [C_mul_monomial, Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero,
    Fin.val_one, zero_add, ← poissonOrderKappa_def]
  rw [show n - 2 * s + s = n - s by omega]
  congr 1; ring

/-- Single-sum formula for the `n`-th falling-factorial moment of `poissonOrderMeasure 2 r`. -/
theorem factorialMoment_poissonOrderMeasure_two_left (n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure 2 r) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        (n ! : ℝ) / (((n - 2 * s)! : ℝ) * (s ! : ℝ)) *
          (poissonOrderKappa 2 1 : ℝ) ^ (n - 2 * s) * (poissonOrderKappa 2 2 : ℝ) ^ s *
          (r : ℝ) ^ (n - s) := by
  rw [← eval_poissonOrderFactorialPoly, poissonOrderFactorialPoly_two_left, eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ eval_monomial

/-- Order-`2` first factorial moment polynomial `M_{(1)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_one :
    poissonOrderFactorialPoly 2 1 = C (poissonOrderKappa 2 1 : ℝ) * X :=
  poissonOrderFactorialPoly_one_right 2

/-- Order-`2` second factorial moment polynomial `M_{(2)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_two :
    poissonOrderFactorialPoly 2 2 =
      C ((poissonOrderKappa 2 1 : ℝ) ^ 2) * X ^ 2 + C (2 * (poissonOrderKappa 2 2 : ℝ)) * X :=
  poissonOrderFactorialPoly_two_right 2

/-- Order-`2` third factorial moment polynomial `M_{(3)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_three :
    poissonOrderFactorialPoly 2 3 =
      C ((poissonOrderKappa 2 1 : ℝ) ^ 3) * X ^ 3 +
        C (6 * (poissonOrderKappa 2 1 : ℝ) * (poissonOrderKappa 2 2 : ℝ)) * X ^ 2 := by
  simp [poissonOrderFactorialPoly_three_right 2,
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 3)]

/-- Order-`2` fourth factorial moment polynomial `M_{(4)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_four :
    poissonOrderFactorialPoly 2 4 =
      C ((poissonOrderKappa 2 1 : ℝ) ^ 4) * X ^ 4 +
        C (12 * (poissonOrderKappa 2 1 : ℝ) ^ 2 * (poissonOrderKappa 2 2 : ℝ)) * X ^ 3 +
        C (12 * (poissonOrderKappa 2 2 : ℝ) ^ 2) * X ^ 2 := by
  simp [poissonOrderFactorialPoly_four_right 2, poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 3),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 4)]

/-- Order-`2` fifth factorial moment polynomial `M_{(5)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_five :
    poissonOrderFactorialPoly 2 5 =
      C ((poissonOrderKappa 2 1 : ℝ) ^ 5) * X ^ 5 +
        C (20 * (poissonOrderKappa 2 1 : ℝ) ^ 3 * (poissonOrderKappa 2 2 : ℝ)) * X ^ 4 +
        C (60 * (poissonOrderKappa 2 1 : ℝ) * (poissonOrderKappa 2 2 : ℝ) ^ 2) * X ^ 3 := by
  simp [poissonOrderFactorialPoly_five_right 2, poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 3),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 4),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 5)]

/-- Order-`2` sixth factorial moment polynomial `M_{(6)}(2, X)`. -/
theorem poissonOrderFactorialPoly_two_six :
    poissonOrderFactorialPoly 2 6 =
      C ((poissonOrderKappa 2 1 : ℝ) ^ 6) * X ^ 6 +
        C (30 * (poissonOrderKappa 2 1 : ℝ) ^ 4 * (poissonOrderKappa 2 2 : ℝ)) * X ^ 5 +
        C (180 * (poissonOrderKappa 2 1 : ℝ) ^ 2 * (poissonOrderKappa 2 2 : ℝ) ^ 2) * X ^ 4 +
        C (120 * (poissonOrderKappa 2 2 : ℝ) ^ 3) * X ^ 3 := by
  simp [poissonOrderFactorialPoly_six_right 2, poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 3),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 4),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 5),
    poissonOrderKappa_eq_zero_of_lt (by decide : 2 < 6)]

end OrderTwo

end Papers.arxiv_2311_15184
