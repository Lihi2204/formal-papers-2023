module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2304_11253.Locality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Ring

/-!
# Linear Transfer-Matrix System for Clean-Word Weight-Enumerators

Establishes the finite linear system satisfied by the prefix-restricted clean-word weight
enumerators in both the bivariate setting (`WtEs`) and the letter-weighted multivariate setting
(`WtEg`), unified over `PowerSeries (LaurentPolynomial R)` for an arbitrary commutative ring `R`
and letter weight function `wt : A → R`.

Because `alphaDiff M v a` can be negative (for instance when `M = {[0, 0, 0], [1, 0, 1]}`), the
intermediate transfer matrix naturally has entries in `LaurentPolynomial R`.

## Main declarations

* `toLaurentPS`, `toLaurentPS_injective`: canonical coefficient-wise ring embedding
  `PowerSeries (Polynomial R) →+* PowerSeries (LaurentPolynomial R)`.
* `shortWordsPS`, `weightedCleanWordPS_eq_short_add_sum`: exact decomposition of the full weight
  enumerator into words of length `< k` plus the sum of all length-`k` prefix enumerators
  (`main.tex:218–221`).
* `prefixBaseTerm`, `weightedCleanWordPrefixPS_eq`: the corrected inhomogeneous linear recurrence
  for each prefix class `v ∈ cleanWordsOfLength M k` (`main.tex:209–213, 228–231` with base term
  `Weight(v)` and length-`k` suffix `v.tail ++ [a]` restored).
* `CleanState`, `transferMatrix`, `transferMatrix_system`: finite-state matrix form
  `(1 - X • T) *ᵥ W = b` on `CleanState M k`.
* `transferSystem_unique`, `transferSystem_scaled_unique`: uniqueness of formal power series
  solutions to `W = b + X • T *ᵥ W` and its `Q`-scaled counterpart.

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Lines 207–213 (Bivariate linear system, corrected): `weightedCleanWordPrefixPS_eq` with
    `wt = fun _ ↦ (1 : ℤ)`, `transferMatrix_system`.
  * Lines 218–221 (Total weight enumerator decomposition): `weightedCleanWordPS_eq_short_add_sum`,
    `cleanWordGF_eq_short_add_sum`.
  * Lines 225–231 (Letter-weighted linear system, with the inhomogeneous base term `Weight(v)` and
    length-`k` shifted prefix `v₂ … v_k a` restored; see `README.md#formalization-notes` and
    `Papers/arxiv_2304_11253/Errata.lean`): `weightedCleanWordPrefixPS_eq` with
    `wt = MvPolynomial.X`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators Matrix

section LaurentEmbedding

/-- Coefficient-wise embedding `PowerSeries (Polynomial R) →+* PowerSeries (LaurentPolynomial R)`
induced by `Polynomial.toLaurent`. -/
noncomputable def toLaurentPS (R : Type*) [CommRing R] :
    PowerSeries (Polynomial R) →+* PowerSeries (LaurentPolynomial R) :=
  PowerSeries.map Polynomial.toLaurent

@[simp]
theorem coeff_toLaurentPS {R : Type*} [CommRing R] (f : PowerSeries (Polynomial R)) (n : ℕ) :
    PowerSeries.coeff n (toLaurentPS R f) = (PowerSeries.coeff n f).toLaurent := by
  simp [toLaurentPS]

theorem toLaurentPS_injective (R : Type*) [CommRing R] :
    Function.Injective (toLaurentPS R) := by
  intro f g hfg
  refine PowerSeries.ext (fun n ↦ ?_)
  have h := congrArg (PowerSeries.coeff n) hfg
  simp only [coeff_toLaurentPS] at h
  exact LaurentPolynomial.leftInverse_trunc_toLaurent.injective h

@[simp]
theorem toLaurentPS_X (R : Type*) [CommRing R] :
    toLaurentPS R (PowerSeries.X : PowerSeries (Polynomial R)) = PowerSeries.X := by
  refine PowerSeries.ext (fun n ↦ ?_)
  simp [PowerSeries.coeff_X]

@[simp]
theorem toLaurentPS_C {R : Type*} [CommRing R] (p : Polynomial R) :
    toLaurentPS R (PowerSeries.C p) = PowerSeries.C p.toLaurent := by
  refine PowerSeries.ext (fun n ↦ ?_)
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

end LaurentEmbedding

/-! ### Decomposition of total enumerator and prefix recurrence -/

section PrefixSystem

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

/-- The finite-degree polynomial part of `weightedCleanWordPS` contributed by clean words of length
strictly less than `k`. -/
noncomputable def shortWordsPS (M : Finset (List A)) (wt : A → R) (k : ℕ) :
    PowerSeries (Polynomial R) :=
  ∑ i ∈ Finset.range k,
    PowerSeries.monomial i
      (∑ w ∈ cleanWordsOfLength M i,
        Polynomial.C (wordLetterWeight wt w) *
          (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w)

@[simp]
theorem coeff_shortWordsPS (M : Finset (List A)) (wt : A → R) (k n : ℕ) :
    PowerSeries.coeff n (shortWordsPS M wt k) =
      if n < k then
        ∑ w ∈ cleanWordsOfLength M n,
          Polynomial.C (wordLetterWeight wt w) *
            (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w
      else 0 := by
  rw [shortWordsPS, map_sum]
  simp only [PowerSeries.coeff_monomial]
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [Ne.symm hin]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hnk) hnot
  · simp only [hnk, ↓reduceIte]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    have hin : n ≠ i := by
      have hilt : i < k := Finset.mem_range.mp hi
      omega
    simp [hin]

/-- Exact decomposition of `weightedCleanWordPS` into short words (length `< k`) plus the sum of
all length-`k` prefix enumerators (`main.tex:218–221`). -/
theorem weightedCleanWordPS_eq_short_add_sum (M : Finset (List A)) (wt : A → R) (k : ℕ) :
    weightedCleanWordPS M wt =
      shortWordsPS M wt k +
        ∑ v ∈ cleanWordsOfLength M k, weightedCleanWordPrefixPS M wt v := by
  refine PowerSeries.ext (fun n ↦ ?_)
  rw [map_add, coeff_weightedCleanWordPS, coeff_shortWordsPS, map_sum]
  simp only [coeff_weightedCleanWordPrefixPS]
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte]
    have hzero : ∑ v ∈ cleanWordsOfLength M k,
        ∑ w ∈ cleanWordsWithPrefix M v n,
          Polynomial.C (wordLetterWeight wt w) *
            (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w = 0 := by
      refine Finset.sum_eq_zero (fun v hv ↦ ?_)
      have hvl : v.length = k := (mem_cleanWordsOfLength.mp hv).1
      rw [cleanWordsWithPrefix_eq_empty_of_lt M (by omega)]
      simp
    rw [hzero, add_zero]
  · simp only [hnk, ↓reduceIte, zero_add]
    have hkn : k ≤ n := Nat.le_of_not_lt hnk
    rw [cleanWordsOfLength_eq_biUnion_prefix M hkn,
      Finset.sum_biUnion (cleanWordsWithPrefix_pairwiseDisjoint M k n)]

/-- Bivariate `MvPowerSeries` version of the total enumerator decomposition (`main.tex:218–221`). -/
theorem cleanWordGF_eq_short_add_sum (M : Finset (List A)) (k : ℕ) :
    cleanWordGF M =
      bivariateToMv ℤ (shortWordsPS M (fun _ ↦ (1 : ℤ)) k) +
        ∑ v ∈ cleanWordsOfLength M k, cleanWordPrefixGF M v := by
  have h := congrArg (bivariateToMv ℤ)
    (weightedCleanWordPS_eq_short_add_sum M (fun _ ↦ (1 : ℤ)) k)
  simpa [map_add, map_sum, bivariateToMv_weightedCleanWordPS,
    bivariateToMv_weightedCleanWordPrefixPS] using h

/-- The inhomogeneous base term `wt(v) t^{|v|} y^{NCN(v)}` contributed by the word `v` itself. -/
noncomputable def prefixBaseTerm (M : Finset (List A)) (wt : A → R) (v : List A) :
    PowerSeries (Polynomial R) :=
  PowerSeries.monomial v.length
    (Polynomial.C (wordLetterWeight wt v) *
      (Polynomial.X : Polynomial R) ^ cleanNeighborCount M v)

@[simp]
theorem coeff_prefixBaseTerm (M : Finset (List A)) (wt : A → R) (v : List A) (n : ℕ) :
    PowerSeries.coeff n (prefixBaseTerm M wt v) =
      if v.length = n then
        Polynomial.C (wordLetterWeight wt v) *
          (Polynomial.X : Polynomial R) ^ cleanNeighborCount M v
      else 0 := by
  simp [prefixBaseTerm, PowerSeries.coeff_monomial, eq_comm]

/-- Corrected inhomogeneous linear recurrence for the prefix weight-enumerator of any clean word
`v` of length `k ≥ max 1 (2 * maxForbiddenLen M - 2)` (unifying `main.tex:209–213` and
`main.tex:228–231`). -/
theorem weightedCleanWordPrefixPS_eq (M : Finset (List A)) (wt : A → R) {k : ℕ}
    (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2)
    {v : List A} (hv : v ∈ cleanWordsOfLength M k) :
    let hvne : v ≠ [] := List.ne_nil_of_length_pos (by rw [(mem_cleanWordsOfLength.mp hv).1]; omega)
    toLaurentPS R (weightedCleanWordPrefixPS M wt v) =
      toLaurentPS R (prefixBaseTerm M wt v) +
        ∑ a ∈ Finset.univ.filter (fun a : A ↦ IsClean M (v ++ [a])),
          PowerSeries.X *
            PowerSeries.C
              (LaurentPolynomial.C (wt (v.head hvne)) * LaurentPolynomial.T (alphaDiff M v a)) *
            toLaurentPS R (weightedCleanWordPrefixPS M wt (v.tail ++ [a])) := by
  intro hvne
  have hvlen : v.length = k := (mem_cleanWordsOfLength.mp hv).1
  have hvcl : IsClean M v := (mem_cleanWordsOfLength.mp hv).2
  have hmv : maxForbiddenLen M ≤ v.length + 1 := by omega
  refine PowerSeries.ext (fun n ↦ ?_)
  rw [map_add, coeff_toLaurentPS, coeff_weightedCleanWordPrefixPS, coeff_toLaurentPS,
    coeff_prefixBaseTerm, map_sum]
  cases n with
  | zero =>
    have hlt : 0 < v.length := by omega
    have hne : v.length ≠ 0 := by omega
    rw [cleanWordsWithPrefix_eq_empty_of_lt M hlt]
    simp [hne]
  | succ m =>
    have hstep_coeff : ∀ a ∈ Finset.univ.filter (fun a : A ↦ IsClean M (v ++ [a])),
        PowerSeries.coeff (m + 1)
          (PowerSeries.X *
            PowerSeries.C
              (LaurentPolynomial.C (wt (v.head hvne)) * LaurentPolynomial.T (alphaDiff M v a)) *
            toLaurentPS R (weightedCleanWordPrefixPS M wt (v.tail ++ [a]))) =
        ∑ w ∈ cleanWordsWithPrefix M (v ++ [a]) (m + 1),
          (Polynomial.C (wordLetterWeight wt w) *
            (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w).toLaurent := by
      intro a ha
      have hva : IsClean M (v ++ [a]) := (Finset.mem_filter.mp ha).2
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_toLaurentPS,
        coeff_weightedCleanWordPrefixPS, map_sum, Finset.mul_sum]
      rw [← cleanWordsWithPrefix_cons_image M hvne hmv a hva m,
        Finset.sum_image (fun w₁ _ w₂ _ h ↦ (List.cons.inj h).2)]
      refine Finset.sum_congr rfl (fun w hw ↦ ?_)
      have hwpre : v.tail ++ [a] <+: w := (mem_cleanWordsWithPrefix.mp hw).2.2
      obtain ⟨t, rfl⟩ := hwpre
      have hcons_eq : v.head hvne :: (v.tail ++ [a] ++ t) = v ++ [a] ++ t := by
        cases v with
        | nil => exact absurd rfl hvne
        | cons c v' => simp [List.append_assoc]
      have hucl : IsClean M (v ++ [a] ++ t) := by
        rw [← hcons_eq]
        have hmem : v.head hvne :: (v.tail ++ [a] ++ t) ∈
            cleanWordsWithPrefix M (v ++ [a]) (m + 1) := by
          rw [← cleanWordsWithPrefix_cons_image M hvne hmv a hva m]
          exact Finset.mem_image_of_mem _ hw
        exact (mem_cleanWordsWithPrefix.mp hmem).2.1
      have hdiff := cleanNeighborCount_prefix_sub M hvne (by omega) a hva t hucl
      have hncn : (cleanNeighborCount M (v.head hvne :: (v.tail ++ [a] ++ t)) : ℤ) =
          alphaDiff M v a + (cleanNeighborCount M (v.tail ++ [a] ++ t) : ℤ) := by
        rw [hcons_eq]
        linarith
      simp only [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
        wordLetterWeight_cons]
      rw [hncn, LaurentPolynomial.T_add]
      ring
    rw [map_sum, Finset.sum_congr rfl hstep_coeff]
    by_cases hlt : m + 1 < v.length
    · have hne : v.length ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, map_zero, zero_add]
      rw [cleanWordsWithPrefix_eq_empty_of_lt M hlt, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero (fun a _ ↦ ?_)
      have hlt' : m + 1 < (v ++ [a]).length := by simp; omega
      rw [cleanWordsWithPrefix_eq_empty_of_lt M hlt', Finset.sum_empty]
    · by_cases heq : v.length = m + 1
      · simp only [heq, ↓reduceIte]
        rw [← heq, cleanWordsWithPrefix_eq_self M hvcl, Finset.sum_singleton]
        have hzero : ∑ a ∈ Finset.univ.filter (fun a : A ↦ IsClean M (v ++ [a])),
            ∑ w ∈ cleanWordsWithPrefix M (v ++ [a]) v.length,
              (Polynomial.C (wordLetterWeight wt w) *
                (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w).toLaurent = 0 := by
          refine Finset.sum_eq_zero (fun a _ ↦ ?_)
          have hlt' : v.length < (v ++ [a]).length := by simp
          rw [cleanWordsWithPrefix_eq_empty_of_lt M hlt', Finset.sum_empty]
        rw [hzero, add_zero]
      · have hgt : v.length < m + 1 := by omega
        simp only [heq, ↓reduceIte, map_zero, zero_add]
        rw [cleanWordsWithPrefix_step_biUnion M v hgt,
          Finset.sum_biUnion (cleanWordsWithPrefix_step_pairwiseDisjoint M v (m + 1))]

end PrefixSystem

/-! ### Finite-state transfer matrix and uniqueness of solutions -/

section TransferMatrix

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

/-- The finite state space of clean words of length `k` with respect to `M`. -/
abbrev CleanState (M : Finset (List A)) (k : ℕ) : Type _ :=
  {v : List A // v ∈ cleanWordsOfLength M k}

/-- Every state in `CleanState M k` for `1 ≤ k` is nonempty. -/
theorem cleanState_ne_nil {M : Finset (List A)} {k : ℕ} (hk1 : 1 ≤ k) (u : CleanState M k) :
    u.1 ≠ [] :=
  List.ne_nil_of_length_pos (by rw [(mem_cleanWordsOfLength.mp u.2).1]; omega)

/-- The transfer matrix `T(y)` on `CleanState M k` with entries in `LaurentPolynomial R`.
Entry `(u, w)` is `wt(u₀) * T^{α(u, a)}` when `w = u.tail ++ [a]` with `u ++ [a]` clean (where
`a` is the last letter of `w`), and `0` otherwise. -/
noncomputable def transferMatrix (M : Finset (List A)) (wt : A → R) {k : ℕ} (hk1 : 1 ≤ k) :
    Matrix (CleanState M k) (CleanState M k) (LaurentPolynomial R) :=
  Matrix.of fun u w ↦
    let a : A := w.1.getLast (cleanState_ne_nil hk1 w)
    if IsClean M (u.1 ++ [a]) ∧ u.1.tail ++ [a] = w.1 then
      LaurentPolynomial.C (wt (u.1.head (cleanState_ne_nil hk1 u))) *
        LaurentPolynomial.T (alphaDiff M u.1 a)
    else 0

theorem transferMatrix_apply (M : Finset (List A)) (wt : A → R) {k : ℕ} (hk1 : 1 ≤ k)
    (u w : CleanState M k) :
    transferMatrix M wt hk1 u w =
      if IsClean M (u.1 ++ [w.1.getLast (cleanState_ne_nil hk1 w)]) ∧
          u.1.tail ++ [w.1.getLast (cleanState_ne_nil hk1 w)] = w.1 then
        LaurentPolynomial.C (wt (u.1.head (cleanState_ne_nil hk1 u))) *
          LaurentPolynomial.T (alphaDiff M u.1 (w.1.getLast (cleanState_ne_nil hk1 w)))
      else 0 := by
  rfl

/-- Matrix-vector form of the prefix linear system on `CleanState M k`. -/
theorem transferMatrix_system (M : Finset (List A)) (wt : A → R) {k : ℕ}
    (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2) (u : CleanState M k) :
    toLaurentPS R (weightedCleanWordPrefixPS M wt u.1) =
      toLaurentPS R (prefixBaseTerm M wt u.1) +
        ∑ w : CleanState M k,
          PowerSeries.X * PowerSeries.C (transferMatrix M wt hk1 u w) *
            toLaurentPS R (weightedCleanWordPrefixPS M wt w.1) := by
  rw [weightedCleanWordPrefixPS_eq M wt hk1 h2m u.2]
  congr 1
  have hne_u : u.1 ≠ [] := cleanState_ne_nil hk1 u
  -- Reindex the sum over `w : CleanState M k` via `a ↦ u.1.tail ++ [a]`
  symm
  rw [← Finset.sum_filter_of_ne (p := fun w : CleanState M k ↦
      IsClean M (u.1 ++ [w.1.getLast (cleanState_ne_nil hk1 w)]) ∧
        u.1.tail ++ [w.1.getLast (cleanState_ne_nil hk1 w)] = w.1)]
  · refine Finset.sum_bij
      (fun w _ ↦ w.1.getLast (cleanState_ne_nil hk1 w))
      ?_ ?_ ?_ ?_
    · intro w hw
      have hcond := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1⟩
    · intro w₁ hw₁ w₂ hw₂ hlast
      have hc1 := (Finset.mem_filter.mp hw₁).2.2
      have hc2 := (Finset.mem_filter.mp hw₂).2.2
      exact Subtype.ext (hc1.symm.trans (by rw [hlast]; exact hc2))
    · intro a ha
      have hva : IsClean M (u.1 ++ [a]) := (Finset.mem_filter.mp ha).2
      have hmem : u.1.tail ++ [a] ∈ cleanWordsOfLength M k := by
        rw [mem_cleanWordsOfLength]
        have hlen : u.1.length = k := (mem_cleanWordsOfLength.mp u.2).1
        refine ⟨by simp [hlen]; omega, ?_⟩
        exact hva.of_isSuffix (by
          cases hu : u.1 with
          | nil => exact absurd hu hne_u
          | cons c u' => simp)
      refine ⟨⟨u.1.tail ++ [a], hmem⟩, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa using hva
      · simp
    · intro w hw
      have hcond := (Finset.mem_filter.mp hw).2
      rw [transferMatrix_apply]
      simp [hcond.1, hcond.2]
  · intro w _ hne
    by_contra hnot
    apply hne
    rw [transferMatrix_apply]
    simp [hnot]

/-- Uniqueness of formal power series solutions to `W i = b i + ∑ j, X * C (T i j) * W j`. -/
theorem transferSystem_unique {ι S : Type*} [Fintype ι] [CommRing S]
    (T : Matrix ι ι S) (b W₁ W₂ : ι → PowerSeries S)
    (h₁ : ∀ i, W₁ i = b i + ∑ j, PowerSeries.X * PowerSeries.C (T i j) * W₁ j)
    (h₂ : ∀ i, W₂ i = b i + ∑ j, PowerSeries.X * PowerSeries.C (T i j) * W₂ j) :
    W₁ = W₂ := by
  have hcoeff : ∀ n i, PowerSeries.coeff n (W₁ i) = PowerSeries.coeff n (W₂ i) := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [h₁ i, h₂ i, map_add, map_add, map_sum, map_sum]
      simp
    | succ n ih =>
      intro i
      rw [h₁ i, h₂ i, map_add, map_add, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih j]
  funext i
  ext n
  exact hcoeff n i

/-- Scaled uniqueness: if `W` solves `W = b + X • T *ᵥ W` and `U` solves
`U = Q • b + X • T *ᵥ U`, then `Q * W i = U i` for all `i`. -/
theorem transferSystem_scaled_unique {ι S : Type*} [Fintype ι] [CommRing S]
    (T : Matrix ι ι S) (b W U : ι → PowerSeries S) (Q : PowerSeries S)
    (hW : ∀ i, W i = b i + ∑ j, PowerSeries.X * PowerSeries.C (T i j) * W j)
    (hU : ∀ i, U i = Q * b i + ∑ j, PowerSeries.X * PowerSeries.C (T i j) * U j) :
    ∀ i, Q * W i = U i := by
  have hQW : ∀ i, Q * W i = Q * b i + ∑ j, PowerSeries.X * PowerSeries.C (T i j) * (Q * W j) := by
    intro i
    conv_lhs => rw [hW i]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring
  intro i
  exact congrFun (transferSystem_unique T (fun j ↦ Q * b j) (fun j ↦ Q * W j) U hQW hU) i

end TransferMatrix

end Papers.arxiv_2304_11253
