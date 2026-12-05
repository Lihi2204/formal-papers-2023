module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Papers.arxiv_2307_05866.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Term Somos-N Invariants, 2-Integrals, and Related Volterra-Consistent Equation

Formalization of Section 6 of Andrei K. Svinin, *Somos-4 equation and related equations*
(`arXiv:2307.05866`, `main.tex`), covering:

1. The first integral $H_N$ (`somosNInvariant`) of the autonomous three-term Somos-$N$
   recurrence and its generalization (`nonAutonSomosNInvariant`) to the non-autonomous Somos-$N$
   recurrence with 2-periodic coefficient $\alpha$, together with compatibility at $N = 4$
   (`somosNInvariant_four`), constant specialization (`nonAutonSomosNInvariant_const`),
   step-by-step invariance, and global translation invariance.
2. The discrete integrable equation (`IsRelatedVolterra`) consistent with the Volterra lattice,
   together with its two first integrals $\beta_N$ (`relatedVolterraBeta`) and $\mathcal{I}_N$
   (`relatedVolterraCalI`) over any commutative ring for $N \ge 4$.
3. The factored equation (`IsProdFactorEq`) under $y_n = f_n f_{n+1}$, the 2-integral
   $\alpha_{N, n}$ (`somosNAlphaTwoIntegral`) with its shifted form
   (`somosNAlphaTwoIntegral_add_one`), 2-periodicity (`somosNAlphaTwoIntegral_add_two`),
   product identity $\alpha_{N, 0}\alpha_{N, 1} = \mathcal{I}_N - H_N \beta_N$
   (`somosNAlphaTwoIntegral_zero_mul_one`), and recovery of the non-autonomous Somos-$N$
   recurrence under $f_n = t_n t_{n+2} / t_{n+1}^2$ (`nonAutonSomosN_of_somosNAlphaTwoIntegral`).
4. The main correspondence theorem (`isRelatedVolterra_of_isNonAutonSomosN` and its autonomous
   specialization `isRelatedVolterra_of_isSomosN`) mapping any everywhere nonzero solution of the
   2-periodic non-autonomous or autonomous Somos-$N$ recurrence ($N \ge 4$) via
   $y_n = t_n t_{n+3} / (t_{n+1} t_{n+2})$ to a solution of `IsRelatedVolterra`, plus concrete
   non-vacuity and sharpness witnesses for $N = 4$ and $N = 5$.

## Main declarations

* `Papers.arxiv_2307_05866.nonAutonSomosNInvariant`,
  `Papers.arxiv_2307_05866.nonAutonSomosNInvariant_def`,
  `Papers.arxiv_2307_05866.somosNInvariant`, `Papers.arxiv_2307_05866.somosNInvariant_def`,
  `Papers.arxiv_2307_05866.nonAutonSomosNInvariant_const`,
  `Papers.arxiv_2307_05866.somosNInvariant_four`,
  `Papers.arxiv_2307_05866.nonAutonSomosNInvariant_eq_sum_add`,
  `Papers.arxiv_2307_05866.nonAutonSomosNInvariant_add_one`,
  `Papers.arxiv_2307_05866.nonAutonSomosNInvariant_eq`,
  `Papers.arxiv_2307_05866.somosNInvariant_add_one`,
  `Papers.arxiv_2307_05866.somosNInvariant_eq`: first integrals of the non-autonomous and
  autonomous three-term Somos-$N$ equations.
* `Papers.arxiv_2307_05866.IsRelatedVolterra`, `Papers.arxiv_2307_05866.isRelatedVolterra_def`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_iff`, `Papers.arxiv_2307_05866.relatedVolterraBeta`,
  `Papers.arxiv_2307_05866.relatedVolterraBeta_def`,
  `Papers.arxiv_2307_05866.relatedVolterraBeta_add_one`,
  `Papers.arxiv_2307_05866.relatedVolterraBeta_eq`, `Papers.arxiv_2307_05866.relatedVolterraCalI`,
  `Papers.arxiv_2307_05866.relatedVolterraCalI_def`,
  `Papers.arxiv_2307_05866.relatedVolterraCalI_add_one`,
  `Papers.arxiv_2307_05866.relatedVolterraCalI_eq`: the Volterra-consistent discrete equation and
  its first integrals $\beta_N$ and $\mathcal{I}_N$.
* `Papers.arxiv_2307_05866.IsProdFactorEq`, `Papers.arxiv_2307_05866.isProdFactorEq_def`,
  `Papers.arxiv_2307_05866.isProdFactorEq_iff`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_def`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_add_one`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_add_two`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_mul_add_one`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_zero_mul_one`,
  `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_mul_prod_Ico`,
  `Papers.arxiv_2307_05866.nonAutonSomosN_of_somosNAlphaTwoIntegral`: the factored product
  equation, the 2-integral $\alpha_{N, n}$, and the Somos-$N$ substitution.
* `Papers.arxiv_2307_05866.somosNAlphaTwoIntegral_of_isNonAutonSomosN`,
  `Papers.arxiv_2307_05866.isProdFactorEq_of_isNonAutonSomosN`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_of_isProdFactorEq`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_of_isNonAutonSomosN`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_of_isSomosN`: main correspondence theorem and
  companions.
* `Papers.arxiv_2307_05866.isRelatedVolterra_classicalSomosFour`,
  `Papers.arxiv_2307_05866.relatedVolterraCalI_classicalSomosFour`,
  `Papers.arxiv_2307_05866.nonAutonSomosFour`, `Papers.arxiv_2307_05866.nonAutonSomosFour_def`,
  `Papers.arxiv_2307_05866.nonAutonSomosFour_ne_zero`,
  `Papers.arxiv_2307_05866.isNonAutonSomosN_nonAutonSomosFour`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_nonAutonSomosFour`,
  `Papers.arxiv_2307_05866.classicalSomosFive`,
  `Papers.arxiv_2307_05866.classicalSomosFive_def`,
  `Papers.arxiv_2307_05866.classicalSomosFive_pos`,
  `Papers.arxiv_2307_05866.classicalSomosFive_ne_zero`,
  `Papers.arxiv_2307_05866.isSomosN_classicalSomosFive`,
  `Papers.arxiv_2307_05866.somosNInvariant_classicalSomosFive`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_classicalSomosFive`,
  `Papers.arxiv_2307_05866.isRelatedVolterra_classicalSomosFour_five`,
  `Papers.arxiv_2307_05866.not_isRelatedVolterra_id`: concrete $N = 4$ and $N = 5$ witnesses and
  negative check.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`), Section 6 (`\label{666666}`):
  * `\label{654009}` (lines 683--689): `somosNInvariant`, `somosNInvariant_add_one`,
    `somosNInvariant_eq`.
  * `\label{675430}` (lines 693--698): `IsRelatedVolterra`.
  * `\label{0986504}` (lines 704--708): `relatedVolterraBeta`, `relatedVolterraBeta_add_one`,
    `relatedVolterraBeta_eq`.
  * Lemma (lines 710--716): `relatedVolterraCalI`, `relatedVolterraCalI_add_one`,
    `relatedVolterraCalI_eq`.
  * `\label{0665404}` (lines 718--722): `IsProdFactorEq`.
  * `\label{08804}`, `\label{07434}`, Lemma (lines 723--734): `somosNAlphaTwoIntegral`,
    `somosNAlphaTwoIntegral_add_one`, `somosNAlphaTwoIntegral_add_two`.
  * Lemma (lines 736--738): `somosNAlphaTwoIntegral_zero_mul_one`.
  * `\label{0004}` (lines 739--747): `somosNAlphaTwoIntegral_mul_prod_Ico`,
    `nonAutonSomosN_of_somosNAlphaTwoIntegral`.
  * Theorem `\label{00001}` (lines 749--751): `isRelatedVolterra_of_isNonAutonSomosN`,
    `isRelatedVolterra_of_isSomosN`.
  * `\label{764097}` (lines 753--760): `nonAutonSomosNInvariant`,
    `nonAutonSomosNInvariant_eq_sum_add`, `nonAutonSomosNInvariant_add_one`,
    `nonAutonSomosNInvariant_eq`.
-/

public section

namespace Papers.arxiv_2307_05866

private lemma int_shift_eq_of_add_one {α : Type*} {g : ℤ → α}
    (h : ∀ n : ℤ, g (n + 1) = g n) (m n : ℤ) : g m = g n := by
  have hshift : ∀ a : ℤ, ∀ k : ℕ, g (a + k) = g a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, h (a + k), ih]
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    have hm : m = n + k := by omega
    rw [hm, hshift n k]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm.le)
    have hn : n = m + k := by omega
    rw [hn, hshift m k]

private lemma prod_Ico_one_mul_eq_prod_range {M : Type*} [CommMonoid M] {N : ℕ}
    (hN : 4 ≤ N) (g : ℕ → M) :
    (∏ j ∈ Finset.Ico 1 (N - 2), g j) * g (N - 2) * g (N - 1) =
      ∏ j ∈ Finset.range (N - 1), g (1 + j) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have h1 : N - 2 = (N - 3) + 1 := by omega
  have h2 : N - 1 = (N - 2) + 1 := by omega
  have hi1 : 1 + (N - 3) = N - 2 := by omega
  have hi2 : 1 + (N - 2) = N - 1 := by omega
  rw [Finset.prod_Ico_eq_prod_range, hN21]
  symm
  calc
    ∏ j ∈ Finset.range (N - 1), g (1 + j)
        = (∏ j ∈ Finset.range (N - 2), g (1 + j)) * g (1 + (N - 2)) := by
            rw [h2, Finset.prod_range_succ]
    _ = (∏ j ∈ Finset.range (N - 3), g (1 + j)) * g (1 + (N - 3)) * g (N - 1) := by
            rw [hi2, h1, Finset.prod_range_succ]
    _ = (∏ j ∈ Finset.range (N - 3), g (1 + j)) * g (N - 2) * g (N - 1) := by
            rw [hi1]

/-! ### First integrals of autonomous and non-autonomous Somos-N -/

section Invariant

variable {K : Type*} [Field K]

/-- The first integral `H_N` of the non-autonomous three-term Somos-`N` recurrence with
2-periodic coefficient `α : ℤ → K` and constant `β : K`, evaluated at index `n`. -/
def nonAutonSomosNInvariant (α : ℤ → K) (β : K) (N : ℕ) (t : ℤ → K) (n : ℤ) : K :=
  (∑ j ∈ Finset.range (N - 3),
      t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
    α n * t (n + 1) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 2)) +
    α (n + 1) * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) +
    β * t (n + 2) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 1))

/-- Definitional formula for `Somos.nonAutonSomosNInvariant`. -/
theorem nonAutonSomosNInvariant_def (α : ℤ → K) (β : K) (N : ℕ) (t : ℤ → K) (n : ℤ) :
    nonAutonSomosNInvariant α β N t n =
      (∑ j ∈ Finset.range (N - 3),
          t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
        α n * t (n + 1) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 2)) +
        α (n + 1) * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) +
        β * t (n + 2) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 1)) := by
  rfl

/-- The first integral `H_N` of the autonomous three-term Somos-`N` recurrence with parameters
`(α, β)`, evaluated at index `n`. -/
def somosNInvariant (α β : K) (N : ℕ) (t : ℤ → K) (n : ℤ) : K :=
  (∑ j ∈ Finset.range (N - 3),
      t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
    α * t (n + 1) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 2)) +
    α * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) +
    β * t (n + 2) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 1))

/-- Definitional formula for `Somos.somosNInvariant`. -/
theorem somosNInvariant_def (α β : K) (N : ℕ) (t : ℤ → K) (n : ℤ) :
    somosNInvariant α β N t n =
      (∑ j ∈ Finset.range (N - 3),
          t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
        α * t (n + 1) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 2)) +
        α * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) +
        β * t (n + 2) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 1)) := by
  rfl

/-- With a constant coefficient function `fun _ ↦ α₀`, `Somos.nonAutonSomosNInvariant` reduces
to `Somos.somosNInvariant`. -/
theorem nonAutonSomosNInvariant_const (α₀ β : K) (N : ℕ) (t : ℤ → K) (n : ℤ) :
    nonAutonSomosNInvariant (fun _ ↦ α₀) β N t n = somosNInvariant α₀ β N t n := by
  rfl

/-- For `N = 4`, `Somos.somosNInvariant` agrees with `Somos.somosFourInvariant`. -/
theorem somosNInvariant_four (α β : K) (t : ℤ → K) (n : ℤ) :
    somosNInvariant α β 4 t n = somosFourInvariant α β t n := by
  rw [somosNInvariant_def, somosFourInvariant_def]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
    Nat.cast_ofNat]
  have h1 : n + 4 - 3 = n + 1 := by ring
  have h2 : n + 4 - 2 = n + 2 := by ring
  have h3 : n + 4 - 1 = n + 3 := by ring
  rw [h1, h2, h3]
  ring

/-- Absorbing the `α n` and `β` boundary terms of `Somos.nonAutonSomosNInvariant` into the
summation via the non-autonomous Somos-`N` recurrence at `n`. -/
theorem nonAutonSomosNInvariant_eq_sum_add {α : ℤ → K} {β : K} {N : ℕ} (hN : 4 ≤ N)
    {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (n : ℤ) :
    nonAutonSomosNInvariant α β N t n =
      (∑ j ∈ Finset.range (N - 2),
          t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
        α (n + 1) * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) := by
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  have hrec := (isNonAutonSomosN_iff α β (N : ℤ) t).mp ht n
  have hcombine :
      α n * t (n + 1) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 2)) +
          β * t (n + 2) * t (n + (N : ℤ) - 3) / (t n * t (n + (N : ℤ) - 1)) =
        t (n + (N : ℤ) - 3) * t (n + (N : ℤ)) /
          (t (n + (N : ℤ) - 2) * t (n + (N : ℤ) - 1)) := by
    have h0 := ht_ne n
    have h1 := ht_ne (n + (N : ℤ) - 2)
    have h2 := ht_ne (n + (N : ℤ) - 1)
    field_simp
    linear_combination -t (n + (N : ℤ) - 3) * hrec
  rw [nonAutonSomosNInvariant_def, hN2, Finset.sum_range_succ]
  have hc1 : n + ((N - 3 : ℕ) : ℤ) = n + (N : ℤ) - 3 := by omega
  have hc2 : n + ((N - 3 : ℕ) : ℤ) + 3 = n + (N : ℤ) := by omega
  have hc3 : n + ((N - 3 : ℕ) : ℤ) + 1 = n + (N : ℤ) - 2 := by omega
  have hc4 : n + ((N - 3 : ℕ) : ℤ) + 2 = n + (N : ℤ) - 1 := by omega
  rw [hc2, hc3, hc4, hc1]
  linear_combination hcombine

/-- Step-by-step translation invariance of `Somos.nonAutonSomosNInvariant` when `4 ≤ N`, `α` is
2-periodic, and `t` is an everywhere nonzero solution of `IsNonAutonSomosN α β N t`. -/
theorem nonAutonSomosNInvariant_add_one {α : ℤ → K} {β : K} {N : ℕ} (hN : 4 ≤ N)
    {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (hα : ∀ k : ℤ, α (k + 2) = α k)
    (ht_ne : ∀ k : ℤ, t k ≠ 0) (n : ℤ) :
    nonAutonSomosNInvariant α β N t (n + 1) = nonAutonSomosNInvariant α β N t n := by
  rw [nonAutonSomosNInvariant_eq_sum_add hN ht ht_ne n, nonAutonSomosNInvariant_def]
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  rw [hN2, Finset.sum_range_succ']
  have hsum :
      (∑ j ∈ Finset.range (N - 3),
          t (n + ((j + 1 : ℕ) : ℤ)) * t (n + ((j + 1 : ℕ) : ℤ) + 3) /
            (t (n + ((j + 1 : ℕ) : ℤ) + 1) * t (n + ((j + 1 : ℕ) : ℤ) + 2))) =
        ∑ j ∈ Finset.range (N - 3),
          t (n + 1 + j) * t (n + 1 + j + 3) /
            (t (n + 1 + j + 1) * t (n + 1 + j + 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e0 : n + ((j + 1 : ℕ) : ℤ) = n + 1 + j := by push_cast; ring
    rw [e0]
  rw [hsum]
  have s1 : n + 1 + 1 = n + 2 := by ring
  have s2 : n + 1 + 2 = n + 3 := by ring
  have s3 : n + 1 + (N : ℤ) - 3 = n + (N : ℤ) - 2 := by ring
  have s4 : n + 1 + (N : ℤ) - 2 = n + (N : ℤ) - 1 := by ring
  have s5 : n + 1 + (N : ℤ) - 1 = n + (N : ℤ) := by ring
  rw [s3, s4, s5, s1, s2, Nat.cast_zero, add_zero, hα n]
  have hrec := (isNonAutonSomosN_iff α β (N : ℤ) t).mp ht n
  have hmain :
      α n * t (n + 3) * t (n + (N : ℤ) - 1) / (t (n + 2) * t (n + (N : ℤ))) +
          β * t (n + 3) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ))) =
        t n * t (n + 3) / (t (n + 1) * t (n + 2)) := by
    have h1 := ht_ne (n + 1)
    have h2 := ht_ne (n + 2)
    have hN0 := ht_ne (n + (N : ℤ))
    field_simp
    linear_combination -t (n + 3) * hrec
  linear_combination hmain

/-- Global independence of `Somos.nonAutonSomosNInvariant` from the base index `n` when
`4 ≤ N`, `α` is 2-periodic, and `t` is an everywhere nonzero solution of
`IsNonAutonSomosN α β N t`. -/
theorem nonAutonSomosNInvariant_eq {α : ℤ → K} {β : K} {N : ℕ} (hN : 4 ≤ N)
    {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (hα : ∀ k : ℤ, α (k + 2) = α k)
    (ht_ne : ∀ k : ℤ, t k ≠ 0) (m n : ℤ) :
    nonAutonSomosNInvariant α β N t m = nonAutonSomosNInvariant α β N t n :=
  int_shift_eq_of_add_one (nonAutonSomosNInvariant_add_one hN ht hα ht_ne) m n

/-- Step-by-step translation invariance of `Somos.somosNInvariant` for an everywhere nonzero
solution of the autonomous Somos-`N` recurrence with `4 ≤ N`. -/
theorem somosNInvariant_add_one {α β : K} {N : ℕ} (hN : 4 ≤ N) {t : ℤ → K}
    (ht : IsSomosN α β N t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (n : ℤ) :
    somosNInvariant α β N t (n + 1) = somosNInvariant α β N t n := by
  rw [← nonAutonSomosNInvariant_const, ← nonAutonSomosNInvariant_const]
  exact nonAutonSomosNInvariant_add_one hN ((isNonAutonSomosN_const α β N t).mpr ht)
    (fun _ ↦ rfl) ht_ne n

/-- Global independence of `Somos.somosNInvariant` from the base index `n` for an everywhere
nonzero solution of the autonomous Somos-`N` recurrence with `4 ≤ N`. -/
theorem somosNInvariant_eq {α β : K} {N : ℕ} (hN : 4 ≤ N) {t : ℤ → K}
    (ht : IsSomosN α β N t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (m n : ℤ) :
    somosNInvariant α β N t m = somosNInvariant α β N t n :=
  int_shift_eq_of_add_one (somosNInvariant_add_one hN ht ht_ne) m n

end Invariant

/-! ### Volterra-consistent discrete equation and its first integrals -/

section RelatedVolterra

variable {R : Type*} [CommRing R]

/-- A bi-infinite sequence `y : ℤ → R` satisfies the Volterra-consistent discrete equation with
parameter `(H, N)` if
`y (n + 1) * (∑ j ∈ Finset.range (N - 2), y (n + j) - H) =`
`y (n + N - 2) * (∑ j ∈ Finset.range (N - 2), y (n + j + 2) - H)` for all `n : ℤ`. -/
def IsRelatedVolterra (H : R) (N : ℕ) (y : ℤ → R) : Prop :=
  ∀ n : ℤ,
    y (n + 1) * (∑ j ∈ Finset.range (N - 2), y (n + j) - H) =
      y (n + (N : ℤ) - 2) * (∑ j ∈ Finset.range (N - 2), y (n + j + 2) - H)

/-- Definitional formula for `Somos.IsRelatedVolterra`. -/
theorem isRelatedVolterra_def (H : R) (N : ℕ) (y : ℤ → R) :
    IsRelatedVolterra H N y =
      ∀ n : ℤ,
        y (n + 1) * (∑ j ∈ Finset.range (N - 2), y (n + j) - H) =
          y (n + (N : ℤ) - 2) * (∑ j ∈ Finset.range (N - 2), y (n + j + 2) - H) := by
  rfl

/-- Characterization of `Somos.IsRelatedVolterra`. -/
@[simp, grind =]
theorem isRelatedVolterra_iff (H : R) (N : ℕ) (y : ℤ → R) :
    IsRelatedVolterra H N y ↔
      ∀ n : ℤ,
        y (n + 1) * (∑ j ∈ Finset.range (N - 2), y (n + j) - H) =
          y (n + (N : ℤ) - 2) * (∑ j ∈ Finset.range (N - 2), y (n + j + 2) - H) := by
  exact Iff.rfl

/-- The first integral `β_N` of `Somos.IsRelatedVolterra H N y`, evaluated at index `n`. -/
def relatedVolterraBeta (H : R) (N : ℕ) (y : ℤ → R) (n : ℤ) : R :=
  (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) * (∑ j ∈ Finset.range (N - 1), y (n + j) - H)

/-- Definitional formula for `Somos.relatedVolterraBeta`. -/
theorem relatedVolterraBeta_def (H : R) (N : ℕ) (y : ℤ → R) (n : ℤ) :
    relatedVolterraBeta H N y n =
      (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) * (∑ j ∈ Finset.range (N - 1), y (n + j) - H) := by
  rfl

private lemma prod_Ico_one_split_bot {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) =
      y (n + 1) * ∏ j ∈ Finset.range (N - 4), y (n + 2 + j) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN3 : N - 3 = (N - 4) + 1 := by omega
  rw [Finset.prod_Ico_eq_prod_range, hN21, hN3, Finset.prod_range_succ']
  simp only [add_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hidx : n + ((1 + (j + 1) : ℕ) : ℤ) = n + 2 + j := by push_cast; ring
  rw [hidx]

private lemma prod_Ico_one_shift_split_top {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∏ j ∈ Finset.Ico 1 (N - 2), y (n + 1 + j)) =
      (∏ j ∈ Finset.range (N - 4), y (n + 2 + j)) * y (n + (N : ℤ) - 2) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN3 : N - 3 = (N - 4) + 1 := by omega
  rw [Finset.prod_Ico_eq_prod_range, hN21, hN3, Finset.prod_range_succ]
  have hlast : n + 1 + ((1 + (N - 4) : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
  rw [hlast]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hidx : n + 1 + ((1 + j : ℕ) : ℤ) = n + 2 + j := by push_cast; ring
  rw [hidx]

private lemma sum_range_pred_split_top {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∑ j ∈ Finset.range (N - 1), y (n + j)) =
      (∑ j ∈ Finset.range (N - 2), y (n + j)) + y (n + (N : ℤ) - 2) := by
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ]
  have hlast : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
  rw [hlast]

private lemma sum_range_pred_shift_split_bot {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∑ j ∈ Finset.range (N - 1), y (n + 1 + j)) =
      y (n + 1) + ∑ j ∈ Finset.range (N - 2), y (n + j + 2) := by
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : n + 1 + ((j + 1 : ℕ) : ℤ) = n + j + 2 := by push_cast; ring
  rw [hidx]

/-- Step-by-step translation invariance of `Somos.relatedVolterraBeta` when `4 ≤ N` and
`IsRelatedVolterra H N y`. -/
theorem relatedVolterraBeta_add_one {H : R} {N : ℕ} (hN : 4 ≤ N) {y : ℤ → R}
    (hy : IsRelatedVolterra H N y) (n : ℤ) :
    relatedVolterraBeta H N y (n + 1) = relatedVolterraBeta H N y n := by
  rw [relatedVolterraBeta_def, relatedVolterraBeta_def,
    prod_Ico_one_split_bot hN y n, prod_Ico_one_shift_split_top hN y n,
    sum_range_pred_split_top hN y n, sum_range_pred_shift_split_bot hN y n]
  have hstep := (isRelatedVolterra_iff H N y).mp hy n
  linear_combination -(∏ j ∈ Finset.range (N - 4), y (n + 2 + j)) * hstep

/-- Global independence of `Somos.relatedVolterraBeta` from the base index `n` when `4 ≤ N`
and `IsRelatedVolterra H N y`. -/
theorem relatedVolterraBeta_eq {H : R} {N : ℕ} (hN : 4 ≤ N) {y : ℤ → R}
    (hy : IsRelatedVolterra H N y) (m n : ℤ) :
    relatedVolterraBeta H N y m = relatedVolterraBeta H N y n :=
  int_shift_eq_of_add_one (relatedVolterraBeta_add_one hN hy) m n

/-- The second first integral `I_N` of `Somos.IsRelatedVolterra H N y`, evaluated at index `n`. -/
def relatedVolterraCalI (H : R) (N : ℕ) (y : ℤ → R) (n : ℤ) : R :=
  (∏ j ∈ Finset.range (N - 1), y (n + j)) +
    (∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)) *
      (∑ j ∈ Finset.range (N - 1), y (n + j) - H) *
      (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j))

/-- Definitional formula for `Somos.relatedVolterraCalI`. -/
theorem relatedVolterraCalI_def (H : R) (N : ℕ) (y : ℤ → R) (n : ℤ) :
    relatedVolterraCalI H N y n =
      (∏ j ∈ Finset.range (N - 1), y (n + j)) +
        (∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)) *
          (∑ j ∈ Finset.range (N - 1), y (n + j) - H) *
          (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) := by
  rfl

private lemma prod_range_pred_eq_ends {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∏ j ∈ Finset.range (N - 1), y (n + j)) =
      y n * y (n + (N : ℤ) - 2) * (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) := by
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  rw [Finset.prod_Ico_eq_prod_range, hN21, hN1, Finset.prod_range_succ]
  have hlast : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
  rw [hlast, hN2, Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero]
  have hshift :
      (∏ x ∈ Finset.range (N - 3), y (n + ((x + 1 : ℕ) : ℤ))) =
        ∏ j ∈ Finset.range (N - 3), y (n + ((1 + j : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e : n + ((j + 1 : ℕ) : ℤ) = n + ((1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [hshift]
  ring

private lemma sum_Ico_one_shift_diff {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∑ j ∈ Finset.Ico 1 (N - 2), y (n + 1 + j)) + y (n + 1) =
      (∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)) + y (n + (N : ℤ) - 2) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN3 : N - 3 = (N - 4) + 1 := by omega
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, hN21, hN3,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : n + 1 + ((1 + (N - 4) : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
  have hbot : n + ((1 + 0 : ℕ) : ℤ) = n + 1 := by simp
  have hmid :
      (∑ x ∈ Finset.range (N - 4), y (n + 1 + ((1 + x : ℕ) : ℤ))) =
        ∑ x ∈ Finset.range (N - 4), y (n + ((1 + (x + 1) : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : n + 1 + ((1 + j : ℕ) : ℤ) = n + ((1 + (j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [hlast, hbot, hmid]
  ring

private lemma sum_range_pred_shift_diff {N : ℕ} (hN : 4 ≤ N) (y : ℤ → R) (n : ℤ) :
    (∑ j ∈ Finset.range (N - 1), y (n + 1 + j)) + y n =
      (∑ j ∈ Finset.range (N - 1), y (n + j)) + y (n + (N : ℤ) - 1) := by
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : n + 1 + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 1 := by omega
  have hmid :
      (∑ x ∈ Finset.range (N - 2), y (n + 1 + (x : ℕ))) =
        ∑ x ∈ Finset.range (N - 2), y (n + ((x + 1 : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : n + 1 + (j : ℕ) = n + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [hlast, hmid]
  simp only [Nat.cast_zero, add_zero]
  ring

/-- Step-by-step translation invariance of `Somos.relatedVolterraCalI` when `4 ≤ N` and
`IsRelatedVolterra H N y`. -/
theorem relatedVolterraCalI_add_one {H : R} {N : ℕ} (hN : 4 ≤ N) {y : ℤ → R}
    (hy : IsRelatedVolterra H N y) (n : ℤ) :
    relatedVolterraCalI H N y (n + 1) = relatedVolterraCalI H N y n := by
  have hbeta := relatedVolterraBeta_add_one hN hy n
  rw [relatedVolterraBeta_def, relatedVolterraBeta_def] at hbeta
  have hS := sum_Ico_one_shift_diff hN y n
  have hT := sum_range_pred_shift_diff hN y n
  have hP0 := prod_range_pred_eq_ends hN y n
  have hP1 := prod_range_pred_eq_ends hN y (n + 1)
  have hQ0 := prod_Ico_one_split_bot hN y n
  have hQ1 := prod_Ico_one_shift_split_top hN y n
  have sN1 : n + 1 + (N : ℤ) - 2 = n + (N : ℤ) - 1 := by ring
  rw [sN1] at hP1
  rw [relatedVolterraCalI_def, relatedVolterraCalI_def, hP0, hP1]
  set P := ∏ j ∈ Finset.range (N - 4), y (n + 2 + j)
  set Q0 := ∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)
  set Q1 := ∏ j ∈ Finset.Ico 1 (N - 2), y (n + 1 + j)
  set S0 := ∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)
  set S1 := ∑ j ∈ Finset.Ico 1 (N - 2), y (n + 1 + j)
  set T0 := ∑ j ∈ Finset.range (N - 1), y (n + j)
  set T1 := ∑ j ∈ Finset.range (N - 1), y (n + 1 + j)
  have hdiff : S1 - S0 = y (n + (N : ℤ) - 2) - y (n + 1) := by linear_combination hS
  have hTdiff : T1 - T0 = y (n + (N : ℤ) - 1) - y n := by linear_combination hT
  suffices hsub :
      y (n + 1) * y (n + (N : ℤ) - 1) * Q1 + S1 * (T1 - H) * Q1 -
        (y n * y (n + (N : ℤ) - 2) * Q0 + S0 * (T0 - H) * Q0) = 0 from
    eq_of_sub_eq_zero hsub
  calc
    y (n + 1) * y (n + (N : ℤ) - 1) * Q1 + S1 * (T1 - H) * Q1 -
        (y n * y (n + (N : ℤ) - 2) * Q0 + S0 * (T0 - H) * Q0)
        = (y (n + 1) * y (n + (N : ℤ) - 1) * Q1 - y n * y (n + (N : ℤ) - 2) * Q0) +
            S0 * (Q1 * (T1 - H) - Q0 * (T0 - H)) + (S1 - S0) * (Q1 * (T1 - H)) := by ring
    _ = (y (n + 1) * y (n + (N : ℤ) - 1) * Q1 - y n * y (n + (N : ℤ) - 2) * Q0) +
            y (n + (N : ℤ) - 2) * (Q0 * (T0 - H)) - y (n + 1) * (Q1 * (T1 - H)) := by
          rw [hdiff]
          linear_combination (S0 + y (n + (N : ℤ) - 2)) * hbeta
    _ = y (n + 1) * y (n + (N : ℤ) - 2) * P *
            (y (n + (N : ℤ) - 1) - y n - (T1 - T0)) := by
          rw [hQ0, hQ1]; ring
    _ = 0 := by rw [hTdiff]; ring

/-- Global independence of `Somos.relatedVolterraCalI` from the base index `n` when `4 ≤ N`
and `IsRelatedVolterra H N y`. -/
theorem relatedVolterraCalI_eq {H : R} {N : ℕ} (hN : 4 ≤ N) {y : ℤ → R}
    (hy : IsRelatedVolterra H N y) (m n : ℤ) :
    relatedVolterraCalI H N y m = relatedVolterraCalI H N y n :=
  int_shift_eq_of_add_one (relatedVolterraCalI_add_one hN hy) m n

end RelatedVolterra

/-! ### The factored equation and 2-integral `α_{N, n}` -/

section AlphaTwoIntegral

variable {K : Type*} [Field K]

/-- The factored equation obtained from the first integral `β_N` by substituting
`y_n = f_n * f_{n+1}`. -/
def IsProdFactorEq (β H : K) (N : ℕ) (f : ℤ → K) : Prop :=
  ∀ n : ℤ,
    ∑ j ∈ Finset.range (N - 1), f (n + j) * f (n + j + 1) =
      β / (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j) * f (n + j + 1)) + H

/-- Definitional formula for `Somos.IsProdFactorEq`. -/
theorem isProdFactorEq_def (β H : K) (N : ℕ) (f : ℤ → K) :
    IsProdFactorEq β H N f =
      ∀ n : ℤ,
        ∑ j ∈ Finset.range (N - 1), f (n + j) * f (n + j + 1) =
          β / (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j) * f (n + j + 1)) + H := by
  rfl

/-- Characterization of `Somos.IsProdFactorEq`. -/
@[simp, grind =]
theorem isProdFactorEq_iff (β H : K) (N : ℕ) (f : ℤ → K) :
    IsProdFactorEq β H N f ↔
      ∀ n : ℤ,
        ∑ j ∈ Finset.range (N - 1), f (n + j) * f (n + j + 1) =
          β / (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j) * f (n + j + 1)) + H := by
  exact Iff.rfl

/-- The 2-integral `α_{N, n}` associated to `Somos.IsProdFactorEq β H N f`. -/
def somosNAlphaTwoIntegral (β : K) (N : ℕ) (f : ℤ → K) (n : ℤ) : K :=
  (∏ j ∈ Finset.range (N - 1), f (n + j)) - β / (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j))

/-- Definitional formula for `Somos.somosNAlphaTwoIntegral`. -/
theorem somosNAlphaTwoIntegral_def (β : K) (N : ℕ) (f : ℤ → K) (n : ℤ) :
    somosNAlphaTwoIntegral β N f n =
      (∏ j ∈ Finset.range (N - 1), f (n + j)) - β / (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) := by
  rfl

private lemma prod_Ico_f_ne_zero {f : ℤ → K} (hf_ne : ∀ k : ℤ, f k ≠ 0) (a b : ℕ) (n : ℤ) :
    (∏ j ∈ Finset.Ico a b, f (n + j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf_ne (n + j)

private lemma prod_Ico_mul_next_split (f : ℤ → K) (a b : ℕ) (n : ℤ) :
    (∏ j ∈ Finset.Ico a b, f (n + j) * f (n + j + 1)) =
      (∏ j ∈ Finset.Ico a b, f (n + j)) * ∏ j ∈ Finset.Ico a b, f (n + 1 + j) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have e : n + j + 1 = n + 1 + j := by ring
  rw [e]

private lemma prod_Ico_mul_last_two {N : ℕ} (hN : 4 ≤ N) (f : ℤ → K) (n : ℤ) :
    (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) * (f (n + (N : ℤ) - 2) * f (n + (N : ℤ) - 1)) =
      ∏ j ∈ Finset.range (N - 1), f (n + 1 + j) := by
  have h := prod_Ico_one_mul_eq_prod_range hN (fun j : ℕ ↦ f (n + j))
  have h1 : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
  have h2 : n + ((N - 1 : ℕ) : ℤ) = n + (N : ℤ) - 1 := by omega
  have h3 : (∏ j ∈ Finset.range (N - 1), f (n + ((1 + j : ℕ) : ℤ))) =
      ∏ j ∈ Finset.range (N - 1), f (n + 1 + j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e : n + ((1 + j : ℕ) : ℤ) = n + 1 + j := by push_cast; ring
    rw [e]
  rw [h1, h2, h3] at h
  linear_combination h

private lemma prod_bot_two_mul_Ico {N : ℕ} (hN : 4 ≤ N) (f : ℤ → K) (n : ℤ) :
    f n * f (n + 1) * (∏ j ∈ Finset.Ico 1 (N - 2), f (n + 1 + j)) =
      ∏ j ∈ Finset.range (N - 1), f (n + j) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  rw [Finset.prod_Ico_eq_prod_range, hN21]
  rw [hN1, Finset.prod_range_succ', hN2, Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero]
  have h1 : n + ((0 + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
  have htail :
      (∏ j ∈ Finset.range (N - 3), f (n + 1 + ((1 + j : ℕ) : ℤ))) =
        ∏ j ∈ Finset.range (N - 3), f (n + (((j + 1) + 1 : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e : n + 1 + ((1 + j : ℕ) : ℤ) = n + (((j + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [h1, htail]
  ring

private lemma prod_range_mul_prod_Ico_eq_prod_range_mul {N : ℕ} (hN : 4 ≤ N)
    (f : ℤ → K) (n : ℤ) :
    (∏ j ∈ Finset.range (N - 1), f (n + j)) * (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) =
      ∏ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1) := by
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  rw [Finset.prod_mul_distrib, Finset.prod_Ico_eq_prod_range, hN21, hN1, Finset.prod_range_succ]
  have hshift :
      (∏ j ∈ Finset.range (N - 2), f (n + j + 1)) =
        (∏ j ∈ Finset.range (N - 3), f (n + ((1 + j : ℕ) : ℤ))) * f (n + ((N - 2 : ℕ) : ℤ)) := by
    have hl : n + ((N - 3 : ℕ) : ℤ) + 1 = n + ((N - 2 : ℕ) : ℤ) := by omega
    rw [← hl, hN2, Finset.prod_range_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e : n + (j : ℤ) + 1 = n + ((1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [hshift]
  ring

/-- The shifted formula for the 2-integral `α_{N, n + 1}` in terms of `H` and the truncated sum
of `f (n + j) * f (n + j + 1)`. -/
theorem somosNAlphaTwoIntegral_add_one {β H : K} {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf : IsProdFactorEq β H N f) (hf_ne : ∀ k : ℤ, f k ≠ 0) (n : ℤ) :
    somosNAlphaTwoIntegral β N f (n + 1) =
      (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) *
        (H - ∑ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1)) := by
  have hrec := (isProdFactorEq_iff β H N f).mp hf n
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ] at hrec
  have hlast : f (n + ((N - 2 : ℕ) : ℤ)) * f (n + ((N - 2 : ℕ) : ℤ) + 1) =
      f (n + (N : ℤ) - 2) * f (n + (N : ℤ) - 1) := by
    have e1 : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
    have e2 : n + ((N - 2 : ℕ) : ℤ) + 1 = n + (N : ℤ) - 1 := by omega
    rw [e2, e1]
  rw [hlast, prod_Ico_mul_next_split] at hrec
  have hp0 : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) ≠ 0 := prod_Ico_f_ne_zero hf_ne 1 (N - 2) n
  have hp1 : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + 1 + j)) ≠ 0 :=
    prod_Ico_f_ne_zero hf_ne 1 (N - 2) (n + 1)
  have hdiv :
      (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) *
          (∑ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1) +
            f (n + (N : ℤ) - 2) * f (n + (N : ℤ) - 1) - H) =
        β / ∏ j ∈ Finset.Ico 1 (N - 2), f (n + 1 + j) := by
    field_simp
    field_simp at hrec
    linear_combination hrec
  rw [somosNAlphaTwoIntegral_def, ← prod_Ico_mul_last_two hN f n]
  linear_combination hdiv

/-- 2-periodicity `α_{N, n + 2} = α_{N, n}` of `Somos.somosNAlphaTwoIntegral` for any
everywhere nonzero solution of `Somos.IsProdFactorEq`. -/
theorem somosNAlphaTwoIntegral_add_two {β H : K} {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf : IsProdFactorEq β H N f) (hf_ne : ∀ k : ℤ, f k ≠ 0) (n : ℤ) :
    somosNAlphaTwoIntegral β N f (n + 2) = somosNAlphaTwoIntegral β N f n := by
  have h1 := somosNAlphaTwoIntegral_add_one hN hf hf_ne (n + 1)
  have s2 : n + 1 + 1 = n + 2 := by ring
  rw [s2] at h1
  have hrec := (isProdFactorEq_iff β H N f).mp hf n
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ'] at hrec
  simp only [Nat.cast_zero, add_zero] at hrec
  have hsum :
      (∑ j ∈ Finset.range (N - 2), f (n + ((j + 1 : ℕ) : ℤ)) * f (n + ((j + 1 : ℕ) : ℤ) + 1)) =
        ∑ j ∈ Finset.range (N - 2), f (n + 1 + j) * f (n + 1 + j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e1 : n + ((j + 1 : ℕ) : ℤ) = n + 1 + j := by push_cast; ring
    rw [e1]
  rw [hsum, prod_Ico_mul_next_split] at hrec
  have hp0 : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) ≠ 0 := prod_Ico_f_ne_zero hf_ne 1 (N - 2) n
  have hp1 : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + 1 + j)) ≠ 0 :=
    prod_Ico_f_ne_zero hf_ne 1 (N - 2) (n + 1)
  have hsub :
      H - ∑ j ∈ Finset.range (N - 2), f (n + 1 + j) * f (n + 1 + j + 1) =
        f n * f (n + 1) -
          β / ((∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) *
            ∏ j ∈ Finset.Ico 1 (N - 2), f (n + 1 + j)) := by
    linear_combination -hrec
  rw [h1, hsub, somosNAlphaTwoIntegral_def, ← prod_bot_two_mul_Ico hN f n]
  field_simp

/-- General-index product identity `α_{N, n} * α_{N, n + 1} = I_N - H * β` linking the
2-integral `Somos.somosNAlphaTwoIntegral` to `Somos.relatedVolterraCalI`. -/
theorem somosNAlphaTwoIntegral_mul_add_one {β H : K} {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf : IsProdFactorEq β H N f) (hf_ne : ∀ k : ℤ, f k ≠ 0) (n : ℤ) :
    somosNAlphaTwoIntegral β N f n * somosNAlphaTwoIntegral β N f (n + 1) =
      relatedVolterraCalI H N (fun k ↦ f k * f (k + 1)) n - H * β := by
  let y : ℤ → K := fun k ↦ f k * f (k + 1)
  have hadd1 := somosNAlphaTwoIntegral_add_one hN hf hf_ne n
  have hrec := (isProdFactorEq_iff β H N f).mp hf n
  change ∑ j ∈ Finset.range (N - 1), y (n + j) =
      β / (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) + H at hrec
  have hy_ne : ∀ k : ℤ, y k ≠ 0 := fun k ↦ mul_ne_zero (hf_ne k) (hf_ne (k + 1))
  have hQy_ne : (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hy_ne (n + j)
  have hPf_ne : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) ≠ 0 :=
    prod_Ico_f_ne_zero hf_ne 1 (N - 2) n
  have hbeta :
      β = (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) *
        (∑ j ∈ Finset.range (N - 1), y (n + j) - H) := by
    field_simp at hrec
    linear_combination -hrec
  have hmul :
      somosNAlphaTwoIntegral β N f n * somosNAlphaTwoIntegral β N f (n + 1) =
        ((∏ j ∈ Finset.range (N - 2), y (n + j)) - β) *
          (H - ∑ j ∈ Finset.range (N - 2), y (n + j)) := by
    rw [somosNAlphaTwoIntegral_def, hadd1, ← prod_range_mul_prod_Ico_eq_prod_range_mul hN f n]
    simp only [y]
    field_simp
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hN21 : N - 2 - 1 = N - 3 := by omega
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  have hprod_y :
      (∏ j ∈ Finset.range (N - 1), y (n + j)) =
        (∏ j ∈ Finset.range (N - 2), y (n + j)) * y (n + ((N - 2 : ℕ) : ℤ)) := by
    rw [hN1, Finset.prod_range_succ]
  have hprod_bot :
      (∏ j ∈ Finset.range (N - 2), y (n + j)) =
        y n * ∏ j ∈ Finset.Ico 1 (N - 2), y (n + j) := by
    rw [Finset.prod_Ico_eq_prod_range, hN21, hN2, Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e : n + ((j + 1 : ℕ) : ℤ) = n + ((1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  have hsum_top :
      (∑ j ∈ Finset.range (N - 1), y (n + j)) =
        (∑ j ∈ Finset.range (N - 2), y (n + j)) + y (n + ((N - 2 : ℕ) : ℤ)) := by
    rw [hN1, Finset.sum_range_succ]
  have hsum_bot :
      (∑ j ∈ Finset.range (N - 2), y (n + j)) =
        y n + ∑ j ∈ Finset.Ico 1 (N - 2), y (n + j) := by
    rw [Finset.sum_Ico_eq_sum_range, hN21, hN2, Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : n + ((j + 1 : ℕ) : ℤ) = n + ((1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [e]
  rw [hmul, relatedVolterraCalI_def]
  change ((∏ j ∈ Finset.range (N - 2), y (n + j)) - β) *
      (H - ∑ j ∈ Finset.range (N - 2), y (n + j)) =
    (∏ j ∈ Finset.range (N - 1), y (n + j)) +
      (∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)) *
        (∑ j ∈ Finset.range (N - 1), y (n + j) - H) *
        (∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)) - H * β
  set Ay := ∏ j ∈ Finset.range (N - 2), y (n + j)
  set Qy := ∏ j ∈ Finset.Ico 1 (N - 2), y (n + j)
  set Sy := ∑ j ∈ Finset.range (N - 2), y (n + j)
  set SIy := ∑ j ∈ Finset.Ico 1 (N - 2), y (n + j)
  set Ty := ∑ j ∈ Finset.range (N - 1), y (n + j) - H
  have hHS : H - Sy = y (n + ((N - 2 : ℕ) : ℤ)) - Ty := by linear_combination hsum_top
  rw [hprod_y, hHS]
  calc
    (Ay - β) * (y (n + ((N - 2 : ℕ) : ℤ)) - Ty)
        = Ay * y (n + ((N - 2 : ℕ) : ℤ)) - Ay * Ty -
            β * (y (n + ((N - 2 : ℕ) : ℤ)) - Ty) := by ring
    _ = Ay * y (n + ((N - 2 : ℕ) : ℤ)) - Ay * Ty - β * (H - Sy) := by rw [← hHS]
    _ = Ay * y (n + ((N - 2 : ℕ) : ℤ)) + (-Ay + Qy * Sy) * Ty - H * β := by
          linear_combination Sy * hbeta
    _ = Ay * y (n + ((N - 2 : ℕ) : ℤ)) + SIy * Ty * Qy - H * β := by
          rw [hprod_bot, hsum_bot]
          ring

/-- Product identity `α_{N, 0} * α_{N, 1} = I_N - H * β` at base index `0`. -/
theorem somosNAlphaTwoIntegral_zero_mul_one {β H : K} {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf : IsProdFactorEq β H N f) (hf_ne : ∀ k : ℤ, f k ≠ 0) :
    somosNAlphaTwoIntegral β N f 0 * somosNAlphaTwoIntegral β N f 1 =
      relatedVolterraCalI H N (fun k ↦ f k * f (k + 1)) 0 - H * β := by
  simpa using somosNAlphaTwoIntegral_mul_add_one hN hf hf_ne 0

/-- Cleared-denominator identity for `Somos.somosNAlphaTwoIntegral`. -/
theorem somosNAlphaTwoIntegral_mul_prod_Ico (β : K) {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf_ne : ∀ k : ℤ, f k ≠ 0) (n : ℤ) :
    somosNAlphaTwoIntegral β N f n * (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) =
      (∏ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1)) - β := by
  have hP_ne : (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) ≠ 0 :=
    prod_Ico_f_ne_zero hf_ne 1 (N - 2) n
  rw [somosNAlphaTwoIntegral_def, sub_mul, div_mul_cancel₀ _ hP_ne,
    prod_range_mul_prod_Ico_eq_prod_range_mul hN f n]

private lemma prod_range_f_sub_eq {t : ℤ → K} (ht_ne : ∀ k : ℤ, t k ≠ 0) (a : ℤ) (m : ℕ) :
    (∏ j ∈ Finset.range m, t (a + j) * t (a + j + 2) / t (a + j + 1) ^ 2) =
      t a * t (a + m + 1) / (t (a + 1) * t (a + m)) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
    have h0 := ht_ne a
    have h1 := ht_ne (a + 1)
    field_simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hm0 := ht_ne (a + m)
    have hm1 := ht_ne (a + m + 1)
    have h1 := ht_ne (a + 1)
    have hcast1 : a + ((m + 1 : ℕ) : ℤ) + 1 = a + m + 2 := by push_cast; ring
    have hcast0 : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [hcast1, hcast0]
    field_simp

private lemma prod_range_y_sub_eq {t : ℤ → K} (ht_ne : ∀ k : ℤ, t k ≠ 0) (a : ℤ) (m : ℕ) :
    (∏ j ∈ Finset.range m, t (a + j) * t (a + j + 3) / (t (a + j + 1) * t (a + j + 2))) =
      t a * t (a + m + 2) / (t (a + 2) * t (a + m)) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
    have h0 := ht_ne a
    have h2 := ht_ne (a + 2)
    field_simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hm0 := ht_ne (a + m)
    have hm1 := ht_ne (a + m + 1)
    have hm2 := ht_ne (a + m + 2)
    have h2 := ht_ne (a + 2)
    have hcast2 : a + ((m + 1 : ℕ) : ℤ) + 2 = a + m + 3 := by push_cast; ring
    have hcast0 : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [hcast2, hcast0]
    field_simp

private lemma f_sub_ne_zero {t : ℤ → K} (ht_ne : ∀ k : ℤ, t k ≠ 0) (k : ℤ) :
    t k * t (k + 2) / t (k + 1) ^ 2 ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (ht_ne k) (ht_ne (k + 2))) (pow_ne_zero 2 (ht_ne (k + 1)))

private lemma f_sub_mul_next {t : ℤ → K} (ht_ne : ∀ k : ℤ, t k ≠ 0) (k : ℤ) :
    (t k * t (k + 2) / t (k + 1) ^ 2) *
        (t (k + 1) * t (k + 1 + 2) / t (k + 1 + 1) ^ 2) =
      t k * t (k + 3) / (t (k + 1) * t (k + 2)) := by
  have h1 := ht_ne (k + 1)
  have h2 := ht_ne (k + 2)
  have e2 : k + 1 + 1 = k + 2 := by ring
  have e3 : k + 1 + 2 = k + 3 := by ring
  rw [e2, e3]
  field_simp

/-- Recovery of the non-autonomous three-term Somos-`N` recurrence with coefficient
`somosNAlphaTwoIntegral β N f` under the substitution `f_n = t_n t_{n+2} / t_{n+1}^2`. -/
theorem nonAutonSomosN_of_somosNAlphaTwoIntegral (β : K) {N : ℕ} (hN : 4 ≤ N) {t : ℤ → K}
    (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    IsNonAutonSomosN
      (somosNAlphaTwoIntegral β N (fun k ↦ t k * t (k + 2) / t (k + 1) ^ 2)) β N t := by
  let f : ℤ → K := fun k ↦ t k * t (k + 2) / t (k + 1) ^ 2
  rw [isNonAutonSomosN_iff]
  intro n
  have hmul := somosNAlphaTwoIntegral_mul_prod_Ico β hN (f_sub_ne_zero ht_ne) n
  have hP_Ico :
      (∏ j ∈ Finset.Ico 1 (N - 2), f (n + j)) =
        t (n + 1) * t (n + (N : ℤ) - 1) / (t (n + 2) * t (n + (N : ℤ) - 2)) := by
    have hN21 : N - 2 - 1 = N - 3 := by omega
    rw [Finset.prod_Ico_eq_prod_range, hN21]
    have hs :
        (∏ j ∈ Finset.range (N - 3), f (n + ((1 + j : ℕ) : ℤ))) =
          ∏ j ∈ Finset.range (N - 3),
            t (n + 1 + j) * t (n + 1 + j + 2) / t (n + 1 + j + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have e : n + ((1 + j : ℕ) : ℤ) = n + 1 + j := by push_cast; ring
      simp only [f, e]
    rw [hs, prod_range_f_sub_eq ht_ne (n + 1) (N - 3)]
    have e1 : n + 1 + 1 = n + 2 := by ring
    have e2 : n + 1 + ((N - 3 : ℕ) : ℤ) + 1 = n + (N : ℤ) - 1 := by omega
    have e3 : n + 1 + ((N - 3 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
    rw [e1, e2, e3]
  have hP_range :
      (∏ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1)) =
        t n * t (n + (N : ℤ)) / (t (n + 2) * t (n + (N : ℤ) - 2)) := by
    have hs :
        (∏ j ∈ Finset.range (N - 2), f (n + j) * f (n + j + 1)) =
          ∏ j ∈ Finset.range (N - 2),
            t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2)) := by
      refine Finset.prod_congr rfl fun j _ ↦ f_sub_mul_next ht_ne (n + j)
    rw [hs, prod_range_y_sub_eq ht_ne n (N - 2)]
    have e1 : n + ((N - 2 : ℕ) : ℤ) + 2 = n + (N : ℤ) := by omega
    have e2 : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
    rw [e1, e2]
  rw [hP_Ico, hP_range] at hmul
  have h2 := ht_ne (n + 2)
  have hNm2 := ht_ne (n + (N : ℤ) - 2)
  field_simp at hmul
  linear_combination -hmul

end AlphaTwoIntegral

/-! ### Main correspondence theorem and witnesses -/

section MainTheorem

variable {K : Type*} [Field K]

/-- On `f_k = t_k t_{k+2} / t_{k+1}^2`, the 2-integral `Somos.somosNAlphaTwoIntegral` recovers
the non-autonomous coefficient `α n` of `IsNonAutonSomosN α β N t`. -/
theorem somosNAlphaTwoIntegral_of_isNonAutonSomosN {α : ℤ → K} {β : K} {N : ℕ}
    (hN : 4 ≤ N) {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (n : ℤ) :
    somosNAlphaTwoIntegral β N (fun k ↦ t k * t (k + 2) / t (k + 1) ^ 2) n = α n := by
  have hrec := (isNonAutonSomosN_iff α β (N : ℤ) t).mp ht n
  have hrec' := (isNonAutonSomosN_iff _ β (N : ℤ) t).mp
    (nonAutonSomosN_of_somosNAlphaTwoIntegral β hN ht_ne) n
  have hprod :
      somosNAlphaTwoIntegral β N (fun k ↦ t k * t (k + 2) / t (k + 1) ^ 2) n *
          (t (n + 1) * t (n + (N : ℤ) - 1)) =
        α n * (t (n + 1) * t (n + (N : ℤ) - 1)) := by
    linear_combination hrec - hrec'
  exact mul_right_cancel₀ (mul_ne_zero (ht_ne (n + 1)) (ht_ne (n + (N : ℤ) - 1))) hprod

/-- For an everywhere nonzero 2-periodic solution `t` of `IsNonAutonSomosN α β N t` with
`4 ≤ N`, the ratio sequence `f_n = t_n t_{n+2} / t_{n+1}^2` satisfies `Somos.IsProdFactorEq`
with parameters `(β, nonAutonSomosNInvariant α β N t 0)`. -/
theorem isProdFactorEq_of_isNonAutonSomosN {α : ℤ → K} {β : K} {N : ℕ} (hN : 4 ≤ N)
    {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (hα : ∀ k : ℤ, α (k + 2) = α k)
    (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    IsProdFactorEq β (nonAutonSomosNInvariant α β N t 0) N
      (fun k ↦ t k * t (k + 2) / t (k + 1) ^ 2) := by
  rw [isProdFactorEq_iff]
  intro n
  have hH : nonAutonSomosNInvariant α β N t 0 = nonAutonSomosNInvariant α β N t n :=
    nonAutonSomosNInvariant_eq hN ht hα ht_ne 0 n
  rw [hH, nonAutonSomosNInvariant_eq_sum_add hN ht ht_ne n]
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hsum :
      (∑ j ∈ Finset.range (N - 1),
          (t (n + j) * t (n + j + 2) / t (n + j + 1) ^ 2) *
            (t (n + j + 1) * t (n + j + 1 + 2) / t (n + j + 1 + 1) ^ 2)) =
        (∑ j ∈ Finset.range (N - 2),
            t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2))) +
          t (n + (N : ℤ) - 2) * t (n + (N : ℤ) + 1) /
            (t (n + (N : ℤ) - 1) * t (n + (N : ℤ))) := by
    have hs :
        (∑ j ∈ Finset.range (N - 1),
            (t (n + j) * t (n + j + 2) / t (n + j + 1) ^ 2) *
              (t (n + j + 1) * t (n + j + 1 + 2) / t (n + j + 1 + 1) ^ 2)) =
          ∑ j ∈ Finset.range (N - 1),
            t (n + j) * t (n + j + 3) / (t (n + j + 1) * t (n + j + 2)) :=
      Finset.sum_congr rfl fun j _ ↦ f_sub_mul_next ht_ne (n + j)
    rw [hs, hN1, Finset.sum_range_succ]
    have e0 : n + ((N - 2 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
    have e3 : n + ((N - 2 : ℕ) : ℤ) + 3 = n + (N : ℤ) + 1 := by omega
    have e1 : n + ((N - 2 : ℕ) : ℤ) + 1 = n + (N : ℤ) - 1 := by omega
    have e2 : n + ((N - 2 : ℕ) : ℤ) + 2 = n + (N : ℤ) := by omega
    rw [e3, e1, e2, e0]
  have hprod :
      (∏ j ∈ Finset.Ico 1 (N - 2),
          (t (n + j) * t (n + j + 2) / t (n + j + 1) ^ 2) *
            (t (n + j + 1) * t (n + j + 1 + 2) / t (n + j + 1 + 1) ^ 2)) =
        t (n + 1) * t (n + (N : ℤ)) / (t (n + 3) * t (n + (N : ℤ) - 2)) := by
    have hN21 : N - 2 - 1 = N - 3 := by omega
    rw [Finset.prod_Ico_eq_prod_range, hN21]
    have hs :
        (∏ j ∈ Finset.range (N - 3),
            (t (n + ((1 + j : ℕ) : ℤ)) * t (n + ((1 + j : ℕ) : ℤ) + 2) /
                t (n + ((1 + j : ℕ) : ℤ) + 1) ^ 2) *
              (t (n + ((1 + j : ℕ) : ℤ) + 1) * t (n + ((1 + j : ℕ) : ℤ) + 1 + 2) /
                t (n + ((1 + j : ℕ) : ℤ) + 1 + 1) ^ 2)) =
          ∏ j ∈ Finset.range (N - 3),
            t (n + 1 + j) * t (n + 1 + j + 3) / (t (n + 1 + j + 1) * t (n + 1 + j + 2)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have e : n + ((1 + j : ℕ) : ℤ) = n + 1 + j := by push_cast; ring
      rw [e, f_sub_mul_next ht_ne (n + 1 + j)]
    rw [hs, prod_range_y_sub_eq ht_ne (n + 1) (N - 3)]
    have e1 : n + 1 + 2 = n + 3 := by ring
    have e2 : n + 1 + ((N - 3 : ℕ) : ℤ) + 2 = n + (N : ℤ) := by omega
    have e3 : n + 1 + ((N - 3 : ℕ) : ℤ) = n + (N : ℤ) - 2 := by omega
    rw [e1, e2, e3]
  rw [hsum, hprod]
  have hrec := (isNonAutonSomosN_iff α β (N : ℤ) t).mp ht (n + 1)
  have s1 : n + 1 + (N : ℤ) = n + (N : ℤ) + 1 := by ring
  have s2 : n + 1 + 1 = n + 2 := by ring
  have s3 : n + 1 + (N : ℤ) - 1 = n + (N : ℤ) := by ring
  have s4 : n + 1 + 2 = n + 3 := by ring
  have s5 : n + 1 + (N : ℤ) - 2 = n + (N : ℤ) - 1 := by ring
  rw [s3, s5, s1, s2, s4] at hrec
  have htail :
      β / (t (n + 1) * t (n + (N : ℤ)) / (t (n + 3) * t (n + (N : ℤ) - 2))) +
          α (n + 1) * t (n + 2) * t (n + (N : ℤ) - 2) / (t (n + 1) * t (n + (N : ℤ) - 1)) =
        t (n + (N : ℤ) - 2) * t (n + (N : ℤ) + 1) /
          (t (n + (N : ℤ) - 1) * t (n + (N : ℤ))) := by
    have h1 := ht_ne (n + 1)
    have hNm1 := ht_ne (n + (N : ℤ) - 1)
    have hN0 := ht_ne (n + (N : ℤ))
    field_simp
    linear_combination -t (n + (N : ℤ) - 2) * hrec
  linear_combination -htail

/-- Every everywhere nonzero solution `f` of `Somos.IsProdFactorEq β H N f` with `4 ≤ N`
yields a solution `y_n = f_n f_{n+1}` of `Somos.IsRelatedVolterra H N y`. -/
theorem isRelatedVolterra_of_isProdFactorEq {β H : K} {N : ℕ} (hN : 4 ≤ N) {f : ℤ → K}
    (hf : IsProdFactorEq β H N f) (hf_ne : ∀ k : ℤ, f k ≠ 0) :
    IsRelatedVolterra H N (fun n ↦ f n * f (n + 1)) := by
  let y : ℤ → K := fun n ↦ f n * f (n + 1)
  have hy_ne : ∀ k : ℤ, y k ≠ 0 := fun k ↦ mul_ne_zero (hf_ne k) (hf_ne (k + 1))
  have hbeta_const : ∀ m : ℤ, relatedVolterraBeta H N y m = β := by
    intro m
    have hrec := (isProdFactorEq_iff β H N f).mp hf m
    change ∑ j ∈ Finset.range (N - 1), y (m + j) =
        β / (∏ j ∈ Finset.Ico 1 (N - 2), y (m + j)) + H at hrec
    have hp : (∏ j ∈ Finset.Ico 1 (N - 2), y (m + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hy_ne (m + j)
    rw [relatedVolterraBeta_def]
    field_simp at hrec
    linear_combination hrec
  rw [isRelatedVolterra_iff]
  intro n
  have hstep : relatedVolterraBeta H N y (n + 1) = relatedVolterraBeta H N y n := by
    rw [hbeta_const (n + 1), hbeta_const n]
  rw [relatedVolterraBeta_def, relatedVolterraBeta_def,
    prod_Ico_one_split_bot hN y n, prod_Ico_one_shift_split_top hN y n,
    sum_range_pred_split_top hN y n, sum_range_pred_shift_split_bot hN y n] at hstep
  have hP_ne : (∏ j ∈ Finset.range (N - 4), y (n + 2 + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hy_ne (n + 2 + j)
  have hmul :
      (∏ j ∈ Finset.range (N - 4), y (n + 2 + j)) *
          (y (n + 1) * (∑ j ∈ Finset.range (N - 2), y (n + j) - H)) =
        (∏ j ∈ Finset.range (N - 4), y (n + 2 + j)) *
          (y (n + (N : ℤ) - 2) * (∑ j ∈ Finset.range (N - 2), y (n + j + 2) - H)) := by
    linear_combination -hstep
  exact mul_left_cancel₀ hP_ne hmul

/-- Main correspondence theorem: for any `4 ≤ N`, 2-periodic coefficient `α : ℤ → K`, constant
`β : K`, and everywhere nonzero solution `t : ℤ → K` of `IsNonAutonSomosN α β N t`, the
sequence `y_n = t_n t_{n+3} / (t_{n+1} t_{n+2})` satisfies `Somos.IsRelatedVolterra H N y`
with `H = nonAutonSomosNInvariant α β N t 0`. -/
theorem isRelatedVolterra_of_isNonAutonSomosN {α : ℤ → K} {β : K} {N : ℕ} (hN : 4 ≤ N)
    {t : ℤ → K} (ht : IsNonAutonSomosN α β N t) (hα : ∀ n : ℤ, α (n + 2) = α n)
    (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    IsRelatedVolterra (nonAutonSomosNInvariant α β N t 0) N
      (fun n ↦ t n * t (n + 3) / (t (n + 1) * t (n + 2))) := by
  have hpf := isProdFactorEq_of_isNonAutonSomosN hN ht hα ht_ne
  have hrv := isRelatedVolterra_of_isProdFactorEq hN hpf (f_sub_ne_zero ht_ne)
  have heq :
      (fun n ↦ (t n * t (n + 2) / t (n + 1) ^ 2) *
        (t (n + 1) * t (n + 1 + 2) / t (n + 1 + 1) ^ 2)) =
      fun n ↦ t n * t (n + 3) / (t (n + 1) * t (n + 2)) :=
    funext fun n ↦ f_sub_mul_next ht_ne n
  rwa [heq] at hrv

/-- Autonomous specialization of `Somos.isRelatedVolterra_of_isNonAutonSomosN`: for `4 ≤ N`
and an everywhere nonzero solution `t` of `IsSomosN α β N t`, the sequence
`y_n = t_n t_{n+3} / (t_{n+1} t_{n+2})` satisfies `Somos.IsRelatedVolterra H N y` with
`H = somosNInvariant α β N t 0`. -/
theorem isRelatedVolterra_of_isSomosN {α β : K} {N : ℕ} (hN : 4 ≤ N) {t : ℤ → K}
    (ht : IsSomosN α β N t) (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    IsRelatedVolterra (somosNInvariant α β N t 0) N
      (fun n ↦ t n * t (n + 3) / (t (n + 1) * t (n + 2))) := by
  rw [← nonAutonSomosNInvariant_const]
  exact isRelatedVolterra_of_isNonAutonSomosN hN ((isNonAutonSomosN_const α β N t).mpr ht)
    (fun _ ↦ rfl) ht_ne

end MainTheorem

/-! ### Non-vacuity witnesses for N = 4, N = 5, and negative check -/

section Witness

/-- The classical Somos-4 sequence `(1, 1, 1, 1)` over `ℚ` yields a solution to
`Somos.IsRelatedVolterra 4 4`. -/
theorem isRelatedVolterra_classicalSomosFour :
    IsRelatedVolterra (4 : ℚ) 4
      (fun n ↦ classicalSomosFour n * classicalSomosFour (n + 3) /
        (classicalSomosFour (n + 1) * classicalSomosFour (n + 2))) := by
  have hN : IsSomosN (1 : ℚ) 1 4 classicalSomosFour :=
    (isSomosFour_iff_isSomosN_four (1 : ℚ) 1 classicalSomosFour).mp
      isSomosFour_classicalSomosFour
  have hH : somosNInvariant (1 : ℚ) 1 4 classicalSomosFour 0 = 4 := by
    rw [somosNInvariant_four, somosFourInvariant_classicalSomosFour]
  rw [← hH]
  exact isRelatedVolterra_of_isSomosN (by decide) hN classicalSomosFour_ne_zero

/-- The classical Somos-4 sequence `(1, 1, 1, 1)` over `ℚ` also satisfies the three-term
Somos-5 recurrence `IsSomosN (-1) 5 5`, hence yields a solution to
`Somos.IsRelatedVolterra` at `N = 5`. -/
theorem isRelatedVolterra_classicalSomosFour_five :
    IsRelatedVolterra
        (somosNInvariant (-1 : ℚ) (somosFourI (1 : ℚ) 1 4) 5 classicalSomosFour 0) 5
        (fun n ↦ classicalSomosFour n * classicalSomosFour (n + 3) /
          (classicalSomosFour (n + 1) * classicalSomosFour (n + 2))) ∧
      IsSomosN (-1 : ℚ) 5 5 classicalSomosFour := by
  have h5 : IsSomosN (-1 : ℚ) (somosFourI (1 : ℚ) 1 4) 5 classicalSomosFour :=
    isSomosN_five_of_isSomosFour isSomosFour_classicalSomosFour classicalSomosFour_ne_zero
      somosFourInvariant_classicalSomosFour.symm
  refine ⟨isRelatedVolterra_of_isSomosN (by decide) h5 classicalSomosFour_ne_zero, ?_⟩
  have hI : somosFourI (1 : ℚ) 1 4 = 5 := by rw [somosFourI_def]; norm_num
  rw [hI] at h5
  exact h5

/-- Auxiliary nonnegative-index sequence for `Somos.nonAutonSomosFour`. -/
def nonAutonSomosFourPos : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 =>
    ((if Even n then (1 : ℚ) else 2) * nonAutonSomosFourPos (n + 1) *
        nonAutonSomosFourPos (n + 3) +
      nonAutonSomosFourPos (n + 2) ^ 2) / nonAutonSomosFourPos n

private lemma nonAutonSomosFourPos_pos (n : ℕ) : 0 < nonAutonSomosFourPos n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [nonAutonSomosFourPos]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [nonAutonSomosFourPos]
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hm3 := ih (m + 3) (by omega)
      have hα : 0 < (if Even m then (1 : ℚ) else 2) := by split_ifs <;> norm_num
      positivity

/-- Auxiliary negative-index sequence for `Somos.nonAutonSomosFour`. -/
def nonAutonSomosFourNeg : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 =>
    ((if Even n then (2 : ℚ) else 1) * nonAutonSomosFourNeg (n + 1) *
        nonAutonSomosFourNeg (n + 3) +
      nonAutonSomosFourNeg (n + 2) ^ 2) / nonAutonSomosFourNeg n

private lemma nonAutonSomosFourNeg_pos (n : ℕ) : 0 < nonAutonSomosFourNeg n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [nonAutonSomosFourNeg]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [nonAutonSomosFourNeg]
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hm3 := ih (m + 3) (by omega)
      have hα : 0 < (if Even m then (2 : ℚ) else 1) := by split_ifs <;> norm_num
      positivity

/-- A genuinely non-autonomous 2-periodic Somos-4 sequence over `ℚ` with initial values
`(1, 1, 1, 1)`, `α n = if Even n then 1 else 2`, and `β = 1`. -/
def nonAutonSomosFour (n : ℤ) : ℚ :=
  if 0 ≤ n then nonAutonSomosFourPos n.toNat else nonAutonSomosFourNeg (3 - n).toNat

/-- Definitional formula for `Somos.nonAutonSomosFour`. -/
theorem nonAutonSomosFour_def (n : ℤ) :
    nonAutonSomosFour n =
      if 0 ≤ n then nonAutonSomosFourPos n.toNat else nonAutonSomosFourNeg (3 - n).toNat := by
  rfl

/-- Every term of `Somos.nonAutonSomosFour` is nonzero. -/
theorem nonAutonSomosFour_ne_zero (n : ℤ) : nonAutonSomosFour n ≠ 0 := by
  rw [nonAutonSomosFour_def]
  split_ifs
  · exact (nonAutonSomosFourPos_pos _).ne'
  · exact (nonAutonSomosFourNeg_pos _).ne'

private lemma nonAutonSomosFour_ofNat (n : ℕ) :
    nonAutonSomosFour n = nonAutonSomosFourPos n := by
  simp [nonAutonSomosFour_def]

private lemma nonAutonSomosFour_three_sub (k : ℕ) :
    nonAutonSomosFour (3 - (k : ℤ)) = nonAutonSomosFourNeg k := by
  rw [nonAutonSomosFour_def]
  split_ifs with hk
  · have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl | rfl <;> rfl
  · have hto : (3 - (3 - (k : ℤ))).toNat = k := by omega
    rw [hto]

/-- `Somos.nonAutonSomosFour` satisfies the 2-periodic non-autonomous Somos-4 recurrence with
`α n = if Even n then 1 else 2` and `β = 1`. -/
theorem isNonAutonSomosN_nonAutonSomosFour :
    IsNonAutonSomosN (fun n : ℤ ↦ if Even n then (1 : ℚ) else 2) 1 4 nonAutonSomosFour := by
  rw [isNonAutonSomosN_iff]
  intro n
  have h41 : n + 4 - 1 = n + 3 := by ring
  have h42 : n + 4 - 2 = n + 2 := by ring
  rw [h41, h42, one_mul]
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have s1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have s2 : ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have s3 : ((m : ℤ) + 3) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    have s4 : ((m : ℤ) + 4) = ((m + 4 : ℕ) : ℤ) := by push_cast; ring
    rw [s1, s2, s3, s4]
    simp only [nonAutonSomosFour_ofNat, nonAutonSomosFourPos, Int.even_natCast]
    have hm_ne : nonAutonSomosFourPos m ≠ 0 := (nonAutonSomosFourPos_pos m).ne'
    field_simp [hm_ne]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - n by omega)
    have hn_eq : n = 3 - ((m + 4 : ℕ) : ℤ) := by omega
    have hn1 : n + 1 = 3 - ((m + 3 : ℕ) : ℤ) := by omega
    have hn2 : n + 2 = 3 - ((m + 2 : ℕ) : ℤ) := by omega
    have hn3 : n + 3 = 3 - ((m + 1 : ℕ) : ℤ) := by omega
    have hn4 : n + 4 = 3 - (m : ℤ) := by omega
    have heven : Even n ↔ ¬ Even m := by
      rw [hn_eq]
      have hpar : (3 - ((m + 4 : ℕ) : ℤ)) = -((m : ℤ) + 1) := by push_cast; ring
      rw [hpar, even_neg, Int.even_add_one, ← Int.even_natCast]
    rw [hn4, hn3, hn2, hn1, hn_eq]
    simp only [nonAutonSomosFour_three_sub, nonAutonSomosFourNeg]
    have hα :
        (if Even (3 - ((m + 4 : ℕ) : ℤ)) then (1 : ℚ) else 2) =
          if Even m then (2 : ℚ) else 1 := by
      rw [← hn_eq]
      split_ifs with h1 h2 h2
      · exfalso; exact (heven.mp h1) h2
      · rfl
      · rfl
      · exfalso; exact h1 (heven.mpr h2)
    rw [hα]
    have hm_ne : nonAutonSomosFourNeg m ≠ 0 := (nonAutonSomosFourNeg_pos m).ne'
    field_simp [hm_ne]

/-- The genuinely non-autonomous 2-periodic Somos-4 witness `Somos.nonAutonSomosFour` yields a
solution to `Somos.IsRelatedVolterra 5 4` and recovers `α n` via
`Somos.somosNAlphaTwoIntegral`. -/
theorem isRelatedVolterra_nonAutonSomosFour :
    IsRelatedVolterra (5 : ℚ) 4
        (fun n ↦ nonAutonSomosFour n * nonAutonSomosFour (n + 3) /
          (nonAutonSomosFour (n + 1) * nonAutonSomosFour (n + 2))) ∧
      ∀ n : ℤ,
        somosNAlphaTwoIntegral (1 : ℚ) 4
          (fun k ↦ nonAutonSomosFour k * nonAutonSomosFour (k + 2) /
            nonAutonSomosFour (k + 1) ^ 2) n =
          if Even n then (1 : ℚ) else 2 := by
  have hα : ∀ n : ℤ,
      (if Even (n + 2) then (1 : ℚ) else 2) = if Even n then (1 : ℚ) else 2 := by
    intro n
    have he : Even (n + 2) ↔ Even n := by simp
    simp [he]
  have hH : nonAutonSomosNInvariant (fun n : ℤ ↦ if Even n then (1 : ℚ) else 2) 1 4
      nonAutonSomosFour 0 = 5 := by
    rw [nonAutonSomosNInvariant_def]
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      Nat.cast_ofNat]
    have h0 : nonAutonSomosFour 0 = 1 := by
      simpa [nonAutonSomosFourPos] using nonAutonSomosFour_ofNat 0
    have h1 : nonAutonSomosFour 1 = 1 := by
      simpa [nonAutonSomosFourPos] using nonAutonSomosFour_ofNat 1
    have h2 : nonAutonSomosFour 2 = 1 := by
      simpa [nonAutonSomosFourPos] using nonAutonSomosFour_ofNat 2
    have h3 : nonAutonSomosFour 3 = 1 := by
      simpa [nonAutonSomosFourPos] using nonAutonSomosFour_ofNat 3
    have e1 : (4 : ℤ) - 3 = 1 := by ring
    have e2 : (4 : ℤ) - 2 = 2 := by ring
    have e3 : (4 : ℤ) - 1 = 3 := by ring
    rw [e1, e2, e3, h0, h1, h2, h3]
    norm_num
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [← hH]
    exact isRelatedVolterra_of_isNonAutonSomosN (by decide) isNonAutonSomosN_nonAutonSomosFour hα
      nonAutonSomosFour_ne_zero
  · exact somosNAlphaTwoIntegral_of_isNonAutonSomosN (by decide)
      isNonAutonSomosN_nonAutonSomosFour nonAutonSomosFour_ne_zero n

/-- Auxiliary `ℕ`-indexed classical Somos-5 sequence starting at `(1, 1, 1, 1, 1)` over `ℚ`. -/
def classicalSomosFiveNat : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | n + 5 =>
    (classicalSomosFiveNat (n + 1) * classicalSomosFiveNat (n + 4) +
      classicalSomosFiveNat (n + 2) * classicalSomosFiveNat (n + 3)) /
      classicalSomosFiveNat n

private lemma classicalSomosFiveNat_pos (n : ℕ) : 0 < classicalSomosFiveNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> simp [classicalSomosFiveNat]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [classicalSomosFiveNat]
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hm3 := ih (m + 3) (by omega)
      have hm4 := ih (m + 4) (by omega)
      positivity

/-- The bi-infinite classical Somos-5 sequence `(1, 1, 1, 1, 1)` over `ℚ`, extended
symmetrically via `t (4 - n) = t n`. -/
def classicalSomosFive (n : ℤ) : ℚ :=
  if 0 ≤ n then classicalSomosFiveNat n.toNat else classicalSomosFiveNat (4 - n).toNat

/-- Definitional formula for `Somos.classicalSomosFive`. -/
theorem classicalSomosFive_def (n : ℤ) :
    classicalSomosFive n =
      if 0 ≤ n then classicalSomosFiveNat n.toNat else classicalSomosFiveNat (4 - n).toNat := by
  rfl

private lemma classicalSomosFive_ofNat (n : ℕ) :
    classicalSomosFive n = classicalSomosFiveNat n := by
  simp [classicalSomosFive_def]

/-- Every term of `Somos.classicalSomosFive` is strictly positive. -/
theorem classicalSomosFive_pos (n : ℤ) : 0 < classicalSomosFive n := by
  rw [classicalSomosFive_def]
  split_ifs <;> exact classicalSomosFiveNat_pos _

/-- Every term of `Somos.classicalSomosFive` is nonzero. -/
theorem classicalSomosFive_ne_zero (n : ℤ) : classicalSomosFive n ≠ 0 :=
  (classicalSomosFive_pos n).ne'

private lemma classicalSomosFive_symm (k : ℤ) :
    classicalSomosFive (4 - k) = classicalSomosFive k := by
  rw [classicalSomosFive_def, classicalSomosFive_def]
  split_ifs with h1 h2 h2
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · have hk : (4 - (4 - k)).toNat = k.toNat := by omega
    rw [hk]
  · omega

private lemma classicalSomosFive_rec_nonneg (n : ℤ) (hn : 0 ≤ n) :
    classicalSomosFive n * classicalSomosFive (n + 5) =
      classicalSomosFive (n + 1) * classicalSomosFive (n + 4) +
        classicalSomosFive (n + 2) * classicalSomosFive (n + 3) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have s1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have s2 : ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  have s3 : ((m : ℤ) + 3) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
  have s4 : ((m : ℤ) + 4) = ((m + 4 : ℕ) : ℤ) := by push_cast; ring
  have s5 : ((m : ℤ) + 5) = ((m + 5 : ℕ) : ℤ) := by push_cast; ring
  rw [s1, s2, s3, s4, s5]
  simp only [classicalSomosFive_ofNat, classicalSomosFiveNat]
  have hm_ne : classicalSomosFiveNat m ≠ 0 := (classicalSomosFiveNat_pos m).ne'
  field_simp [hm_ne]

/-- `Somos.classicalSomosFive` satisfies the autonomous three-term Somos-5 recurrence
`IsSomosN (1 : ℚ) 1 5`. -/
theorem isSomosN_classicalSomosFive : IsSomosN (1 : ℚ) 1 5 classicalSomosFive := by
  rw [isSomosN_iff]
  intro n
  have h51 : n + 5 - 1 = n + 4 := by ring
  have h52 : n + 5 - 2 = n + 3 := by ring
  rw [h51, h52, one_mul, one_mul]
  rcases le_or_gt 0 n with hn | hn
  · exact classicalSomosFive_rec_nonneg n hn
  · have hm : 0 ≤ -1 - n := by omega
    have hrec := classicalSomosFive_rec_nonneg (-1 - n) hm
    have s0 : classicalSomosFive (-1 - n) = classicalSomosFive (n + 5) := by
      simpa [show 4 - (-1 - n) = n + 5 by ring] using (classicalSomosFive_symm (-1 - n)).symm
    have s1 : classicalSomosFive (-1 - n + 1) = classicalSomosFive (n + 4) := by
      simpa [show 4 - (-1 - n + 1) = n + 4 by ring] using
        (classicalSomosFive_symm (-1 - n + 1)).symm
    have s2 : classicalSomosFive (-1 - n + 2) = classicalSomosFive (n + 3) := by
      simpa [show 4 - (-1 - n + 2) = n + 3 by ring] using
        (classicalSomosFive_symm (-1 - n + 2)).symm
    have s3 : classicalSomosFive (-1 - n + 3) = classicalSomosFive (n + 2) := by
      simpa [show 4 - (-1 - n + 3) = n + 2 by ring] using
        (classicalSomosFive_symm (-1 - n + 3)).symm
    have s4 : classicalSomosFive (-1 - n + 4) = classicalSomosFive (n + 1) := by
      simpa [show 4 - (-1 - n + 4) = n + 1 by ring] using
        (classicalSomosFive_symm (-1 - n + 4)).symm
    have s5 : classicalSomosFive (-1 - n + 5) = classicalSomosFive n := by
      simpa [show 4 - (-1 - n + 5) = n by ring] using (classicalSomosFive_symm (-1 - n + 5)).symm
    rw [s0, s1, s2, s3, s4, s5] at hrec
    linear_combination hrec

/-- First integral `H_5 = 5` on `Somos.classicalSomosFive`. -/
theorem somosNInvariant_classicalSomosFive :
    somosNInvariant (1 : ℚ) 1 5 classicalSomosFive 0 = 5 := by
  rw [somosNInvariant_def]
  have h0 : classicalSomosFive 0 = 1 := by
    simpa [classicalSomosFiveNat] using classicalSomosFive_ofNat 0
  have h1 : classicalSomosFive 1 = 1 := by
    simpa [classicalSomosFiveNat] using classicalSomosFive_ofNat 1
  have h2 : classicalSomosFive 2 = 1 := by
    simpa [classicalSomosFiveNat] using classicalSomosFive_ofNat 2
  have h3 : classicalSomosFive 3 = 1 := by
    simpa [classicalSomosFiveNat] using classicalSomosFive_ofNat 3
  have h4 : classicalSomosFive 4 = 1 := by
    simpa [classicalSomosFiveNat] using classicalSomosFive_ofNat 4
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_zero, Nat.cast_one, zero_add, Nat.cast_ofNat]
  have e0 : (1 : ℤ) + 3 = 4 := by ring
  have e1 : (1 : ℤ) + 1 = 2 := by ring
  have e2 : (1 : ℤ) + 2 = 3 := by ring
  have e3 : (5 : ℤ) - 3 = 2 := by ring
  have e4 : (5 : ℤ) - 2 = 3 := by ring
  have e5 : (5 : ℤ) - 1 = 4 := by ring
  rw [e0, e1, e2, e3, e4, e5, h0, h1, h2, h3, h4]
  norm_num

/-- The classical Somos-5 sequence `(1, 1, 1, 1, 1)` over `ℚ` yields a solution to
`Somos.IsRelatedVolterra 5 5`. -/
theorem isRelatedVolterra_classicalSomosFive :
    IsRelatedVolterra (5 : ℚ) 5
      (fun n ↦ classicalSomosFive n * classicalSomosFive (n + 3) /
        (classicalSomosFive (n + 1) * classicalSomosFive (n + 2))) := by
  rw [← somosNInvariant_classicalSomosFive]
  exact isRelatedVolterra_of_isSomosN (by decide) isSomosN_classicalSomosFive
    classicalSomosFive_ne_zero

/-- First integrals `β_4 = 1` and `I_4 = 5` evaluated on the classical Somos-4 sequence
`(1, 1, 1, 1)` over `ℚ`. -/
theorem relatedVolterraCalI_classicalSomosFour :
    let y : ℤ → ℚ := fun n ↦
      classicalSomosFour n * classicalSomosFour (n + 3) /
        (classicalSomosFour (n + 1) * classicalSomosFour (n + 2))
    relatedVolterraBeta (4 : ℚ) 4 y 0 = 1 ∧ relatedVolterraCalI (4 : ℚ) 4 y 0 = 5 := by
  intro y
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := classicalSomosFour_values
  have hy0 : y 0 = 1 := by simp [y, h0, h1, h2, h3]
  have hy1 : y 1 = 2 := by simp [y, h1, h2, h3, h4]
  have hy2 : y 2 = 3 / 2 := by simp [y, h2, h3, h4, h5]
  rw [relatedVolterraBeta_def, relatedVolterraCalI_def]
  simp only [Nat.reduceSub, Finset.prod_Ico_eq_prod_range, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Finset.prod_range_succ,
    Finset.prod_empty, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, Nat.cast_ofNat, one_mul]
  rw [hy0, hy1, hy2]
  norm_num

/-- Negative benchmark check: the linear sequence `n ↦ (n : ℚ)` is not a solution of
`Somos.IsRelatedVolterra 0 4`. -/
theorem not_isRelatedVolterra_id : ¬ IsRelatedVolterra (0 : ℚ) 4 (fun n ↦ (n : ℚ)) := by
  rw [isRelatedVolterra_iff]
  intro h
  have h0 := h 0
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_zero, Nat.cast_one, zero_add, Int.cast_one, Nat.cast_ofNat, sub_zero] at h0
  norm_num at h0

end Witness

end Papers.arxiv_2307_05866
