module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Power Product Expansions and Lambert Series

Formalization of Section 3 of N. S. Witte, *An Infinite Product of the Incomplete
Beta Function-type Hypergeometric Function and its Probabilistic Origins* (`arXiv:2306.10655v2`,
`2f1_products_v-4.tex`, lines 630–1046) on `PowerSeries R`.

## Main declarations

* **Formal power product expansion**: `ppePartialProd`, `ppePartialProd_def`,
  `ppeSeries`, `ppeSeries_def`,
  `coeff_ppePartialProd_eq_coeff_ppeSeries`, `constantCoeff_ppeSeries`,
  `isUnit_ppeSeries`, `coeff_ppeSeries_eq_sum_strictPartitions`,
  `coeff_succ_ppeSeries`, `ppeCoeffOfSeries`, `ppeCoeffOfSeries_zero`,
  `ppeCoeffOfSeries_succ`, `ppeSeries_ppeCoeffOfSeries`,
  `ppeCoeffOfSeries_ppeSeries`, `eq_of_ppeSeries_eq`,
  `coeff_one_ppeSeries`..`coeff_six_ppeSeries`,
  `ppeCoeffOfSeries_one`..`ppeCoeffOfSeries_six`.
* **Inversion, Toeplitz matrices, and logarithmic derivatives**:
  `inv_inv_of_constantCoeff_eq_one`, `ringInverse_eq_inv`,
  `sum_range_coeff_mul_coeff_inv_eq_zero`, `neg_coeff_succ_eq_sum_mul_inv`,
  `lowerToeplitzMatrix`, `isToeplitz_lowerToeplitzMatrix`, `lowerToeplitzMatrix_mul_inv`,
  `lowerToeplitzMatrix_mulVec_coeff_inv`,
  `coeff_inv_eq_neg_lowerToeplitzMatrix_inv_mulVec`, `weightedMultiplicitySet`,
  `coeff_inv_eq_sum_multinomial`, `coeff_inv_eq_neg_coeff_sub_one_mul_inv`,
  `coeff_one_inv`..`coeff_six_inv`, `logDerivX`,
  `logDerivX_def`, `constantCoeff_logDerivX`, `logDerivX_inv`,
  `neg_natCast_mul_coeff_eq_sum_logDerivX_inv`, `coeff_logDerivX_inv_recur`,
  `natCast_mul_coeff_eq_coeff_logDerivX_add_sum`.
* **Lambert series divisor identity and concrete rational witness**:
  `ppeCoeffOfSeries_inv_one`..`ppeCoeffOfSeries_inv_six`,
  `coeff_logDerivX_ppeSeries`, `mul_eq_coeff_logDerivX_ppeSeries_add`,
  `ppeCoeff_eq_logDeriv_div_add_sum_divisors`, `ppe_witness_rat`.

## Source correspondence

* `2f1_products_v-4.tex`:
  `\label{AGF}`, `\label{a1}`..`\label{a6}`, `\label{f1<-a}`..`\label{f6<-a}`, Eq. (3.17),
  `\label{a1<-t}`..`\label{a6<-t}`, `\label{f1<-t}`..`\label{f6<-t}`, and `\label{fCoeff<-dCoeff}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Finset PowerSeries

section PowerProduct

variable {R : Type*} [CommRing R]

private lemma isUnit_of_constantCoeff_eq_one {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) : IsUnit T :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (hT ▸ isUnit_one)

private lemma mul_ringInverse_of_constantCoeff_eq_one {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) : T * Ring.inverse T = 1 :=
  Ring.mul_inverse_cancel T (isUnit_of_constantCoeff_eq_one hT)

private lemma ringInverse_mul_of_constantCoeff_eq_one {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) : Ring.inverse T * T = 1 :=
  Ring.inverse_mul_cancel T (isUnit_of_constantCoeff_eq_one hT)

private lemma constantCoeff_ringInverse_of_eq_one {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.constantCoeff (Ring.inverse T) = 1 := by
  have h := congrArg (PowerSeries.constantCoeff (R := R))
    (mul_ringInverse_of_constantCoeff_eq_one hT)
  rwa [map_mul, map_one, hT, one_mul] at h

/-- Finite partial product `\prod_{n = 1}^N (1 + f_n X^n)` in `PowerSeries R`. -/
noncomputable def ppePartialProd (f : ℕ → R) (N : ℕ) : PowerSeries R :=
  ∏ n ∈ Finset.Icc 1 N, (1 + PowerSeries.C (f n) * PowerSeries.X ^ n)

/-- Definitional expansion of `ppePartialProd`. -/
theorem ppePartialProd_def (f : ℕ → R) (N : ℕ) :
    ppePartialProd f N = ∏ n ∈ Finset.Icc 1 N, (1 + PowerSeries.C (f n) * PowerSeries.X ^ n) :=
  rfl

/-- The empty partial power product `ppePartialProd f 0` is `1`. -/
@[simp, grind =]
theorem ppePartialProd_zero (f : ℕ → R) : ppePartialProd f 0 = 1 := by simp [ppePartialProd]

/-- Inductive step for `ppePartialProd`: appending the `(N + 1)`-st factor. -/
theorem ppePartialProd_succ (f : ℕ → R) (N : ℕ) :
    ppePartialProd f (N + 1) =
      ppePartialProd f N * (1 + PowerSeries.C (f (N + 1)) * PowerSeries.X ^ (N + 1)) := by
  rw [ppePartialProd, ppePartialProd]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Every finite partial product `ppePartialProd f N` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_ppePartialProd (f : ℕ → R) (N : ℕ) :
    PowerSeries.constantCoeff (ppePartialProd f N) = 1 := by
  rw [ppePartialProd_def, map_prod]
  refine Finset.prod_eq_one fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [hn0]

/-- Formal power product expansion `\prod_{n \ge 1} (1 + f_n X^n)` as a `PowerSeries R`, whose
`m`-th coefficient stabilizes at the `m`-th partial product. -/
noncomputable def ppeSeries (f : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m (ppePartialProd f m)

/-- Definitional expansion of `ppeSeries`. -/
theorem ppeSeries_def (f : ℕ → R) :
    ppeSeries f = PowerSeries.mk fun m ↦ PowerSeries.coeff m (ppePartialProd f m) :=
  rfl

private lemma coeff_ppePartialProd_succ_eq (f : ℕ → R) (N m : ℕ) :
    PowerSeries.coeff m (ppePartialProd f (N + 1)) =
      PowerSeries.coeff m (ppePartialProd f N) +
        f (N + 1) *
          if N + 1 ≤ m then PowerSeries.coeff (m - (N + 1)) (ppePartialProd f N) else 0 := by
  rw [ppePartialProd_succ, mul_add, mul_one, map_add, mul_comm (PowerSeries.C (f (N + 1))),
    ← mul_assoc, PowerSeries.coeff_mul_C]
  congr 1; rw [PowerSeries.coeff_mul_X_pow']; split_ifs <;> ring

private lemma coeff_ppePartialProd_add (f : ℕ → R) (m k : ℕ) :
    PowerSeries.coeff m (ppePartialProd f (m + k)) =
      PowerSeries.coeff m (ppePartialProd f m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, coeff_ppePartialProd_succ_eq]
    have hnot : ¬ (m + k + 1 ≤ m) := by omega
    simp [hnot, ih]

/-- Coefficient stabilization: for all `m ≤ N`, the `m`-th coefficient of `ppePartialProd f N`
agrees with the `m`-th coefficient of `ppeSeries f`. -/
theorem coeff_ppePartialProd_eq_coeff_ppeSeries {f : ℕ → R} {m N : ℕ} (hmN : m ≤ N) :
    PowerSeries.coeff m (ppePartialProd f N) = PowerSeries.coeff m (ppeSeries f) := by
  rw [ppeSeries_def, PowerSeries.coeff_mk, ← Nat.add_sub_of_le hmN, coeff_ppePartialProd_add]

/-- The constant coefficient of `ppeSeries f` is `1`. -/
@[simp, grind =]
theorem constantCoeff_ppeSeries (f : ℕ → R) : PowerSeries.constantCoeff (ppeSeries f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ppeSeries_def, PowerSeries.coeff_mk,
    ppePartialProd_zero, PowerSeries.coeff_one, ite_eq_left rfl]

/-- Every formal power product `ppeSeries f` is a unit in `PowerSeries R`. -/
theorem isUnit_ppeSeries (f : ℕ → R) : IsUnit (ppeSeries f) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_ppeSeries f)

/-- Strict-partition formula for the coefficients of `ppeSeries f`: for every `m : ℕ`, the
`m`-th coefficient equals the sum of products `\prod_{l \in S} f_l` over strict partitions `S`
of `m`. -/
theorem coeff_ppeSeries_eq_sum_strictPartitions (f : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (ppeSeries f) =
      ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m), ∏ l ∈ S, f l := by
  rw [ppeSeries_def, PowerSeries.coeff_mk, ppePartialProd_def, Finset.prod_one_add, map_sum]
  have hterm (S : Finset ℕ) :
      PowerSeries.coeff m (∏ l ∈ S, (PowerSeries.C (f l) * PowerSeries.X ^ l)) =
        if S.sum id = m then ∏ l ∈ S, f l else 0 := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  simp_rw [hterm, Finset.sum_filter]

/-- Splitting off the singleton partition `{m + 1}` from `coeff (m + 1) (ppeSeries f)`. -/
theorem coeff_succ_ppeSeries (f : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (ppeSeries f) =
      f (m + 1) +
        ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m + 1), ∏ l ∈ S, f l := by
  rw [coeff_ppeSeries_eq_sum_strictPartitions]
  have hmem : {m + 1} ∈ (Finset.Icc 1 (m + 1)).powerset.filter (fun S ↦ S.sum id = m + 1) := by
    simp
  rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_singleton]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Icc]
  refine ⟨fun ⟨hne, hsub, hsum⟩ ↦ ⟨fun l hl ↦ ⟨(hsub hl).1, ?_⟩, hsum⟩,
    fun ⟨hsub, hsum⟩ ↦ ⟨fun heq ↦ ?_,
      fun l hl ↦ ⟨(hsub hl).1, Nat.le_succ_of_le (hsub hl).2⟩, hsum⟩⟩
  · by_contra hlt
    have hlm : l = m + 1 := by have := (hsub hl).2; omega
    subst hlm
    have hadd := Finset.add_sum_erase S id hl
    change (m + 1) + (S.erase (m + 1)).sum id = S.sum id at hadd
    have heq : S.erase (m + 1) = ∅ := by
      by_contra hne0
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne0
      have hx1 : 1 ≤ x := (hsub (Finset.mem_of_mem_erase hx)).1
      have hxle := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
      change x ≤ (S.erase (m + 1)).sum id at hxle
      omega
    exact hne (by simpa [heq] using (Finset.insert_erase hl).symm)
  · have hm1 : m + 1 ∈ S := by rw [heq]; exact Finset.mem_singleton_self _
    have := hsub hm1; omega

/-- Strong-recursive inversion of a power product expansion: given `A : PowerSeries R`, defines the
unique coefficient sequence `f` with `f 0 = 1` such that `ppeSeries f = A` when
`constantCoeff A = 1`. -/
noncomputable def ppeCoeffOfSeries (A : PowerSeries R) : ℕ → R
  | 0 => 1
  | m + 1 =>
    PowerSeries.coeff (m + 1) A -
      ∑ S ∈ ((Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m + 1)).attach,
        ∏ l ∈ S.1.attach, ppeCoeffOfSeries A l.1
termination_by n => n
decreasing_by
  have hS := Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1
  have hl := Finset.mem_Icc.mp (hS l.2)
  omega

/-- The `0`-th coefficient of `ppeCoeffOfSeries A` is `1`. -/
@[simp, grind =]
theorem ppeCoeffOfSeries_zero (A : PowerSeries R) : ppeCoeffOfSeries A 0 = 1 := by
  simp [ppeCoeffOfSeries]

/-- Unfolding recurrence for `ppeCoeffOfSeries A (m + 1)`. -/
theorem ppeCoeffOfSeries_succ (A : PowerSeries R) (m : ℕ) :
    ppeCoeffOfSeries A (m + 1) =
      PowerSeries.coeff (m + 1) A -
        ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m + 1),
          ∏ l ∈ S, ppeCoeffOfSeries A l := by
  rw [ppeCoeffOfSeries]; congr 1; simp_rw [Finset.prod_attach]
  exact Finset.sum_attach _ (fun S ↦ ∏ l ∈ S, ppeCoeffOfSeries A l)

/-- Every positive-degree coefficient of `ppeSeries (ppeCoeffOfSeries A)` agrees with `A`. -/
theorem coeff_succ_ppeSeries_ppeCoeffOfSeries (A : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (ppeSeries (ppeCoeffOfSeries A)) = PowerSeries.coeff (m + 1) A := by
  rw [coeff_succ_ppeSeries, ppeCoeffOfSeries_succ, sub_add_cancel]

/-- Right-inverse property: if `PowerSeries.constantCoeff A = 1`, then
`ppeSeries (ppeCoeffOfSeries A) = A`. -/
theorem ppeSeries_ppeCoeffOfSeries {A : PowerSeries R} (hA : PowerSeries.constantCoeff A = 1) :
    ppeSeries (ppeCoeffOfSeries A) = A := by
  ext (_ | m)
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hA.symm
  · exact coeff_succ_ppeSeries_ppeCoeffOfSeries A m

/-- Left-inverse property: for every `n ≥ 1`, `ppeCoeffOfSeries (ppeSeries f) n = f n`. -/
theorem ppeCoeffOfSeries_ppeSeries (f : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    ppeCoeffOfSeries (ppeSeries f) n = f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [ppeCoeffOfSeries_succ, coeff_succ_ppeSeries]
    have hsum :
        ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m + 1),
            ∏ l ∈ S, ppeCoeffOfSeries (ppeSeries f) l =
          ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = m + 1), ∏ l ∈ S, f l := by
      refine Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun l hl ↦ ?_
      have hmem := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hl)
      exact ih l (by omega) hmem.1
    rw [hsum, add_sub_cancel_right]

/-- Uniqueness of the power product expansion coefficients on positive indices. -/
theorem eq_of_ppeSeries_eq {f g : ℕ → R} (h : ppeSeries f = ppeSeries g) {n : ℕ} (hn : 1 ≤ n) :
    f n = g n := by
  rw [← ppeCoeffOfSeries_ppeSeries f hn, h, ppeCoeffOfSeries_ppeSeries g hn]

private lemma coeff_ppeSeries_le_six (f : ℕ → R) {m : ℕ} (hm : m ≤ 6) :
    PowerSeries.coeff m (ppeSeries f) = PowerSeries.coeff m (ppePartialProd f 6) :=
  (coeff_ppePartialProd_eq_coeff_ppeSeries hm).symm

/-- Low-order PPE coefficient `a_1 = f_1`. -/
theorem coeff_one_ppeSeries (f : ℕ → R) : PowerSeries.coeff 1 (ppeSeries f) = f 1 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]

/-- Low-order PPE coefficient `a_2 = f_2`. -/
theorem coeff_two_ppeSeries (f : ℕ → R) : PowerSeries.coeff 2 (ppeSeries f) = f 2 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]

/-- Low-order PPE coefficient `a_3 = f_3 + f_2 f_1`. -/
theorem coeff_three_ppeSeries (f : ℕ → R) :
    PowerSeries.coeff 3 (ppeSeries f) = f 3 + f 2 * f 1 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]; ring

/-- Low-order PPE coefficient `a_4 = f_4 + f_3 f_1`. -/
theorem coeff_four_ppeSeries (f : ℕ → R) :
    PowerSeries.coeff 4 (ppeSeries f) = f 4 + f 3 * f 1 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]; ring

/-- Low-order PPE coefficient `a_5 = f_5 + f_4 f_1 + f_3 f_2`. -/
theorem coeff_five_ppeSeries (f : ℕ → R) :
    PowerSeries.coeff 5 (ppeSeries f) = f 5 + f 4 * f 1 + f 3 * f 2 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]; ring

/-- Low-order PPE coefficient `a_6 = f_6 + f_5 f_1 + f_4 f_2 + f_3 f_2 f_1`. -/
theorem coeff_six_ppeSeries (f : ℕ → R) :
    PowerSeries.coeff 6 (ppeSeries f) = f 6 + f 5 * f 1 + f 4 * f 2 + f 3 * f 2 * f 1 := by
  rw [coeff_ppeSeries_le_six f (by decide)]; simp [coeff_ppePartialProd_succ_eq]; ring

private lemma coeff_ppeSeries_ppeCoeffOfSeries_eq (A : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (m + 1) A = PowerSeries.coeff (m + 1) (ppeSeries (ppeCoeffOfSeries A)) :=
  (coeff_succ_ppeSeries_ppeCoeffOfSeries A m).symm

/-- Low-order inverse PPE coefficient `f_1 = a_1`. -/
theorem ppeCoeffOfSeries_one (A : PowerSeries R) :
    ppeCoeffOfSeries A 1 = PowerSeries.coeff 1 A := by
  have h1 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 0; rw [coeff_one_ppeSeries] at h1; exact h1.symm

/-- Low-order inverse PPE coefficient `f_2 = a_2`. -/
theorem ppeCoeffOfSeries_two (A : PowerSeries R) :
    ppeCoeffOfSeries A 2 = PowerSeries.coeff 2 A := by
  have h2 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 1; rw [coeff_two_ppeSeries] at h2; exact h2.symm

/-- Low-order inverse PPE coefficient `f_3 = a_3 - a_2 a_1`. -/
theorem ppeCoeffOfSeries_three (A : PowerSeries R) :
    ppeCoeffOfSeries A 3 =
      PowerSeries.coeff 3 A - PowerSeries.coeff 2 A * PowerSeries.coeff 1 A := by
  have h3 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 2
  rw [coeff_three_ppeSeries, ppeCoeffOfSeries_two, ppeCoeffOfSeries_one] at h3; rw [h3]; ring

/-- Low-order inverse PPE coefficient `f_4 = a_4 - a_3 a_1 + a_2 a_1^2`. -/
theorem ppeCoeffOfSeries_four (A : PowerSeries R) :
    ppeCoeffOfSeries A 4 =
      PowerSeries.coeff 4 A - PowerSeries.coeff 3 A * PowerSeries.coeff 1 A +
        PowerSeries.coeff 2 A * PowerSeries.coeff 1 A ^ 2 := by
  have h4 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 3
  rw [coeff_four_ppeSeries, ppeCoeffOfSeries_three, ppeCoeffOfSeries_one] at h4; rw [h4]; ring

/-- Low-order inverse PPE coefficient
`f_5 = a_5 - a_4 a_1 - a_3 a_2 + a_3 a_1^2 + a_2^2 a_1 - a_1^3 a_2`. -/
theorem ppeCoeffOfSeries_five (A : PowerSeries R) :
    ppeCoeffOfSeries A 5 =
      PowerSeries.coeff 5 A - PowerSeries.coeff 4 A * PowerSeries.coeff 1 A -
        PowerSeries.coeff 3 A * PowerSeries.coeff 2 A +
        PowerSeries.coeff 3 A * PowerSeries.coeff 1 A ^ 2 +
        PowerSeries.coeff 2 A ^ 2 * PowerSeries.coeff 1 A -
        PowerSeries.coeff 1 A ^ 3 * PowerSeries.coeff 2 A := by
  have h5 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 4
  rw [coeff_five_ppeSeries, ppeCoeffOfSeries_four, ppeCoeffOfSeries_three,
    ppeCoeffOfSeries_two, ppeCoeffOfSeries_one] at h5; rw [h5]; ring

/-- Low-order inverse PPE coefficient
`f_6 = a_2 a_1^4 - a_3 a_1^3 - a_2^2 a_1^2 + a_4 a_1^2 + a_2 a_3 a_1 - a_5 a_1 - a_2 a_4 + a_6`.
-/
theorem ppeCoeffOfSeries_six (A : PowerSeries R) :
    ppeCoeffOfSeries A 6 =
      PowerSeries.coeff 2 A * PowerSeries.coeff 1 A ^ 4 -
        PowerSeries.coeff 3 A * PowerSeries.coeff 1 A ^ 3 -
        PowerSeries.coeff 2 A ^ 2 * PowerSeries.coeff 1 A ^ 2 +
        PowerSeries.coeff 4 A * PowerSeries.coeff 1 A ^ 2 +
        PowerSeries.coeff 2 A * PowerSeries.coeff 3 A * PowerSeries.coeff 1 A -
        PowerSeries.coeff 5 A * PowerSeries.coeff 1 A -
        PowerSeries.coeff 2 A * PowerSeries.coeff 4 A + PowerSeries.coeff 6 A := by
  have h6 := coeff_ppeSeries_ppeCoeffOfSeries_eq A 5
  rw [coeff_six_ppeSeries, ppeCoeffOfSeries_five, ppeCoeffOfSeries_four,
    ppeCoeffOfSeries_three, ppeCoeffOfSeries_two, ppeCoeffOfSeries_one] at h6; rw [h6]; ring

end PowerProduct

section InversionAndToeplitz

variable {R : Type*} [CommRing R]

private lemma ico_one_nat_succ (m : ℕ) : Finset.Ico 1 m.succ = Finset.Icc 1 m := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 (m + 1), g l = (∑ l ∈ Finset.Icc 1 m, g l) + g (m + 1) :=
  Finset.sum_Icc_succ_top (a := 1) (b := m) (Nat.le_add_left 1 m) g

/-- Reflexivity of formal power series inversion for series with constant coefficient `1`. -/
theorem inv_inv_of_constantCoeff_eq_one {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) : Ring.inverse (Ring.inverse T) = T :=
  Ring.inverse_inverse (isUnit_of_constantCoeff_eq_one hT)

/-- Over a field `K`, `Ring.inverse` on `PowerSeries K` agrees with `Inv.inv`. -/
theorem ringInverse_eq_inv {K : Type*} [Field K] (T : PowerSeries K) : Ring.inverse T = T⁻¹ := by
  by_cases hT : PowerSeries.constantCoeff T = 0
  · have hnu : ¬IsUnit T := by rw [PowerSeries.isUnit_iff_constantCoeff, hT]; exact not_isUnit_zero
    rw [Ring.inverse_non_unit T hnu, PowerSeries.inv_eq_zero.mpr hT]
  · have hmul : T * Ring.inverse T = 1 :=
      Ring.mul_inverse_cancel T (PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit hT))
    exact ((PowerSeries.inv_eq_iff_mul_eq_one hT).mpr (by rwa [mul_comm])).symm

/-- Linear convolution relation between `T` and `Ring.inverse T`:
`\sum_{l=0}^{m+1} t_l a_{m+1-l} = 0`. -/
theorem sum_range_coeff_mul_coeff_inv_eq_zero {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 2),
      PowerSeries.coeff l T * PowerSeries.coeff (m + 1 - l) (Ring.inverse T) = 0 := by
  have h := congrArg (PowerSeries.coeff (m + 1)) (mul_ringInverse_of_constantCoeff_eq_one hT)
  rwa [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)] at h

/-- Truncated convolution relation `-t_{m+1} = \sum_{l=0}^m t_l a_{m+1-l}`. -/
theorem neg_coeff_succ_eq_sum_mul_inv {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (m : ℕ) :
    -PowerSeries.coeff (m + 1) T =
      ∑ l ∈ Finset.range (m + 1),
        PowerSeries.coeff l T * PowerSeries.coeff (m + 1 - l) (Ring.inverse T) := by
  have h := sum_range_coeff_mul_coeff_inv_eq_zero hT m
  rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_ringInverse_of_eq_one hT, mul_one] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- Forward recurrence for `a_{m+1}` from `t_1, ..., t_{m+1}` and `a_1, ..., a_m`. -/
theorem coeff_succ_inv_eq_neg_sub_sum {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (m : ℕ) :
    PowerSeries.coeff (m + 1) (Ring.inverse T) =
      -PowerSeries.coeff (m + 1) T -
        ∑ l ∈ Finset.Icc 1 m,
          PowerSeries.coeff l T * PowerSeries.coeff (m + 1 - l) (Ring.inverse T) := by
  have h := neg_coeff_succ_eq_sum_mul_inv hT m
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), Nat.sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hT, one_mul, ico_one_nat_succ] at h
  rw [h]; ring

/-- The `N × N` lower-triangular Toeplitz matrix associated with a power series `T`,
constructed from `Matrix.toeplitz`. -/
noncomputable def lowerToeplitzMatrix (T : PowerSeries R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.toeplitz N fun k : ℤ ↦ if k ≤ 0 then PowerSeries.coeff k.natAbs T else 0

/-- Definitional expansion of `lowerToeplitzMatrix` in terms of `Matrix.toeplitz`. -/
theorem lowerToeplitzMatrix_def (T : PowerSeries R) (N : ℕ) :
    lowerToeplitzMatrix T N =
      Matrix.toeplitz N fun k : ℤ ↦ if k ≤ 0 then PowerSeries.coeff k.natAbs T else 0 :=
  rfl

/-- Every `lowerToeplitzMatrix` satisfies `Matrix.IsToeplitz`. -/
theorem isToeplitz_lowerToeplitzMatrix (T : PowerSeries R) (N : ℕ) :
    (lowerToeplitzMatrix T N).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N _

/-- Entrywise evaluation of `lowerToeplitzMatrix`. -/
@[simp, grind =]
theorem lowerToeplitzMatrix_apply (T : PowerSeries R) (N : ℕ) (i j : Fin N) :
    lowerToeplitzMatrix T N i j =
      if j.1 ≤ i.1 then PowerSeries.coeff (i.1 - j.1) T else 0 := by
  rw [lowerToeplitzMatrix, Matrix.toeplitz_apply]
  by_cases h : j.1 ≤ i.1
  · have hle : (j : ℤ) - (i : ℤ) ≤ 0 := by omega
    have hnat : ((j : ℤ) - (i : ℤ)).natAbs = i.1 - j.1 := by omega
    simp [h, hle, hnat]
  · have hgt : ¬ ((j : ℤ) - (i : ℤ) ≤ 0) := by omega
    simp [h, hgt]

/-- The lower-triangular Toeplitz matrix of `1` is the identity matrix. -/
@[simp]
theorem lowerToeplitzMatrix_one (N : ℕ) : lowerToeplitzMatrix (1 : PowerSeries R) N = 1 := by
  ext i j
  rw [lowerToeplitzMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : j.1 ≤ i.1
    · have hne : i.1 - j.1 ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
      simp [hij, hle, hne]
    · simp [hij, hle]

/-- `lowerToeplitzMatrix` preserves multiplication of formal power series. -/
theorem lowerToeplitzMatrix_mul (T U : PowerSeries R) (N : ℕ) :
    lowerToeplitzMatrix (T * U) N = lowerToeplitzMatrix T N * lowerToeplitzMatrix U N := by
  ext i j
  rw [lowerToeplitzMatrix_apply, Matrix.mul_apply]
  simp only [lowerToeplitzMatrix_apply]
  have hrewrite :
      ∑ k : Fin N,
          (if k.1 ≤ i.1 then PowerSeries.coeff (i.1 - k.1) T else 0) *
            (if j.1 ≤ k.1 then PowerSeries.coeff (k.1 - j.1) U else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.1 ≤ k.1 ∧ k.1 ≤ i.1),
          PowerSeries.coeff (i.1 - k.1) T * PowerSeries.coeff (k.1 - j.1) U := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp_all
  rw [hrewrite]
  by_cases hji : j.1 ≤ i.1
  · rw [ite_eq_left hji, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_bij' (fun k _ ↦ (i.1 - k.1, k.1 - j.1))
      (fun p hp ↦ ⟨j.1 + p.2, by have := Finset.mem_antidiagonal.mp hp; omega⟩)
      (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; rw [Finset.mem_antidiagonal]; omega)
      (fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; exact Fin.ext (by dsimp only; omega))
      (fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      (fun _ _ ↦ rfl)
  · rw [ite_eq_right hji]
    exact (Finset.sum_eq_zero fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega).symm

/-- Right-inverse identity for the lower-triangular Toeplitz matrix of `T`. -/
theorem lowerToeplitzMatrix_mul_inv {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (N : ℕ) :
    lowerToeplitzMatrix T N * lowerToeplitzMatrix (Ring.inverse T) N = 1 := by
  rw [← lowerToeplitzMatrix_mul, mul_ringInverse_of_constantCoeff_eq_one hT,
    lowerToeplitzMatrix_one]

/-- Left-inverse identity for the lower-triangular Toeplitz matrix of `T`. -/
theorem lowerToeplitzMatrix_inv_mul {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (N : ℕ) :
    lowerToeplitzMatrix (Ring.inverse T) N * lowerToeplitzMatrix T N = 1 := by
  rw [← lowerToeplitzMatrix_mul, ringInverse_mul_of_constantCoeff_eq_one hT,
    lowerToeplitzMatrix_one]

/-- The lower-triangular Toeplitz matrix of a series with constant coefficient `1` is a unit. -/
theorem isUnit_lowerToeplitzMatrix {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (N : ℕ) : IsUnit (lowerToeplitzMatrix T N) :=
  ⟨⟨lowerToeplitzMatrix T N, lowerToeplitzMatrix (Ring.inverse T) N,
    lowerToeplitzMatrix_mul_inv hT N, lowerToeplitzMatrix_inv_mul hT N⟩, rfl⟩

/-- Lower-triangular Toeplitz matrix form of the linear relation between `t_n` and `a_n`. -/
theorem lowerToeplitzMatrix_mulVec_coeff_inv {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (N : ℕ) :
    (lowerToeplitzMatrix T N).mulVec
        (fun i : Fin N ↦ PowerSeries.coeff (i.1 + 1) (Ring.inverse T)) =
      -(fun i : Fin N ↦ PowerSeries.coeff (i.1 + 1) T) := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.neg_apply, neg_coeff_succ_eq_sum_mul_inv hT i.1]
  simp only [lowerToeplitzMatrix_apply]
  have hfilt :
      ∑ j : Fin N,
          (if j.1 ≤ i.1 then PowerSeries.coeff (i.1 - j.1) T else 0) *
            PowerSeries.coeff (j.1 + 1) (Ring.inverse T) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1),
          PowerSeries.coeff (i.1 - j.1) T * PowerSeries.coeff (j.1 + 1) (Ring.inverse T) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_bij' (fun j _ ↦ i.1 - j.1)
    (fun l hl ↦ ⟨i.1 - l, by have := Finset.mem_range.mp hl; omega⟩)
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Finset.mem_range.mp hl; omega)
    (fun j hj ↦ Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega))
    (fun l hl ↦ by dsimp only; have := Finset.mem_range.mp hl; omega)
    (fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2
      rw [show j.1 + 1 = i.1 + 1 - (i.1 - j.1) by omega])

/-- Explicit inverse Toeplitz matrix solution for `(a_1, ..., a_N)`. -/
theorem coeff_inv_eq_neg_lowerToeplitzMatrix_inv_mulVec {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (N : ℕ) :
    (fun i : Fin N ↦ PowerSeries.coeff (i.1 + 1) (Ring.inverse T)) =
      -((lowerToeplitzMatrix (Ring.inverse T) N).mulVec
        (fun i : Fin N ↦ PowerSeries.coeff (i.1 + 1) T)) := by
  have h := congrArg (Matrix.mulVec (lowerToeplitzMatrix (Ring.inverse T) N))
    (lowerToeplitzMatrix_mulVec_coeff_inv hT N)
  rwa [Matrix.mulVec_mulVec, lowerToeplitzMatrix_inv_mul hT N, Matrix.one_mulVec,
    Matrix.mulVec_neg] at h

/-- Finite set of multiplicity tuples `(m_1, ..., m_n)` satisfying `\sum_{i=1}^n i m_i = n`. -/
def weightedMultiplicitySet (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    fun m ↦ ∑ i : Fin n, (i.1 + 1) * m i = n

/-- Definitional expansion of `weightedMultiplicitySet`. -/
theorem weightedMultiplicitySet_def (n : ℕ) :
    weightedMultiplicitySet n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
        fun m ↦ ∑ i : Fin n, (i.1 + 1) * m i = n :=
  rfl

/-- Membership characterization for `weightedMultiplicitySet`. -/
@[simp, grind =]
theorem mem_weightedMultiplicitySet {n : ℕ} {m : Fin n → ℕ} :
    m ∈ weightedMultiplicitySet n ↔ ∑ i : Fin n, (i.1 + 1) * m i = n := by
  rw [weightedMultiplicitySet, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : m i ≤ (i.1 + 1) * m i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
  have hle := Finset.single_le_sum (f := fun j : Fin n ↦ (j.1 + 1) * m j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Multinomial partition formula for the coefficients of `Ring.inverse T` when
`constantCoeff T = 1`. -/
theorem coeff_inv_eq_sum_multinomial {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) (n : ℕ) :
    PowerSeries.coeff n (Ring.inverse T) =
      ∑ m ∈ weightedMultiplicitySet n,
        (-1 : R) ^ (∑ i : Fin n, m i) *
          (Nat.multinomial Finset.univ m : R) *
          ∏ i : Fin n, (PowerSeries.coeff (i.1 + 1) T) ^ m i := by
  let S : PowerSeries R := T - 1
  have hS0 : PowerSeries.constantCoeff S = 0 := by simp [S, hT]
  let G : PowerSeries R := ∑ k ∈ Finset.range (n + 1), (-S) ^ k
  have hTG : T * G = 1 - (-S) ^ (n + 1) := by
    calc
      T * G = -(G * (-S - 1)) := by rw [show T = 1 - (-S) by simp [S]]; ring
      _ = -((-S) ^ (n + 1) - 1) := by rw [geom_sum_mul (-S) (n + 1)]
      _ = 1 - (-S) ^ (n + 1) := by ring
  have hG : G = Ring.inverse T - Ring.inverse T * (-S) ^ (n + 1) := by
    calc
      G = Ring.inverse T * (T * G) := by
        rw [← mul_assoc, ringInverse_mul_of_constantCoeff_eq_one hT, one_mul]
      _ = Ring.inverse T - Ring.inverse T * (-S) ^ (n + 1) := by rw [hTG]; ring
  have hord : ((n : ℕ∞)) < ((-S) ^ (n + 1)).order :=
    lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) (by simp [hS0]))
  have hcoeffG : PowerSeries.coeff n (Ring.inverse T) = PowerSeries.coeff n G := by
    have := congrArg (PowerSeries.coeff n) hG
    rwa [map_sub, PowerSeries.coeff_mul_of_lt_order (φ := Ring.inverse T) hord, sub_zero,
      eq_comm] at this
  let P : PowerSeries R :=
    ∑ i : Fin n, PowerSeries.C (PowerSeries.coeff (i.1 + 1) T) * PowerSeries.X ^ (i.1 + 1)
  have hSP_dvd : PowerSeries.X ^ (n + 1) ∣ S - P := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hP0 : PowerSeries.coeff 0 P = 0 := by simp [P]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0, hP0, sub_zero]
    · let i₀ : Fin n := ⟨j - 1, by omega⟩
      have hPj : PowerSeries.coeff j P = PowerSeries.coeff j T := by
        simp only [P, map_sum, PowerSeries.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i₀]
        · have heq : j = i₀.1 + 1 := by dsimp [i₀]; omega
          rw [ite_eq_left heq, ← heq]
        · intro i _ hi; exact ite_eq_right fun heq ↦ hi (Fin.ext (by dsimp [i₀]; omega))
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hSj : PowerSeries.coeff j S = PowerSeries.coeff j T := by
        simp [S, PowerSeries.coeff_one, Nat.ne_of_gt hjpos]
      rw [hSj, hPj, sub_self]
  have hcoeff_pow (k : ℕ) : PowerSeries.coeff n (S ^ k) = PowerSeries.coeff n (P ^ k) := by
    have hz := PowerSeries.X_pow_dvd_iff.mp
      (dvd_trans hSP_dvd (sub_dvd_pow_sub_pow S P k)) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hz
  have hcoeff_Pk (k : ℕ) :
      PowerSeries.coeff n (P ^ k) =
        ∑ m ∈ (Finset.piAntidiag Finset.univ k).filter
            (fun m ↦ ∑ i : Fin n, (i.1 + 1) * m i = n),
          (Nat.multinomial Finset.univ m : R) *
            ∏ i : Fin n, (PowerSeries.coeff (i.1 + 1) T) ^ m i := by
    simp only [P]
    rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod :
        ∏ i : Fin n, (PowerSeries.C (PowerSeries.coeff (i.1 + 1) T) * PowerSeries.X ^ (i.1 + 1)) ^
            m i =
          PowerSeries.C (∏ i : Fin n, (PowerSeries.coeff (i.1 + 1) T) ^ m i) *
            PowerSeries.X ^ (∑ i : Fin n, (i.1 + 1) * m i) := by
      simp_rw [mul_pow, ← pow_mul, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← map_natCast (PowerSeries.C (R := R)), ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul_X_pow]
    split_ifs with heq1 heq2 heq2
    · rfl
    · exact absurd heq1.symm heq2
    · exact absurd heq2.symm heq1
    · rfl
  have hG_sum :
      PowerSeries.coeff n G =
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * PowerSeries.coeff n (P ^ k) := by
    simp only [G, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one (PowerSeries.C (R := R)), ← map_neg, ← map_pow,
      PowerSeries.coeff_C_mul, hcoeff_pow k]
  rw [hcoeffG, hG_sum]
  simp_rw [hcoeff_Pk, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin n → ℕ ↦ ∑ i : Fin n, m i)
    (t := Finset.range (n + 1)) (fun m hm ↦ ?_)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset :
        (weightedMultiplicitySet n).filter (fun m ↦ ∑ i : Fin n, m i = k) =
          (Finset.piAntidiag Finset.univ k).filter
            (fun m ↦ ∑ i : Fin n, (i.1 + 1) * m i = n) := by
      ext m
      simp only [Finset.mem_filter, mem_weightedMultiplicitySet, Finset.mem_piAntidiag,
        Finset.mem_univ, implies_true, and_true]
      tauto
    rw [hset]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [(Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hm).1).1, mul_assoc]
  · rw [mem_weightedMultiplicitySet] at hm; rw [Finset.mem_range]
    have := Finset.sum_le_sum (s := Finset.univ) (f := m) (g := fun i ↦ (i.1 + 1) * m i)
      fun i _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
    omega

/-- Geometric-series shift identity for `a_n` (`n ≥ 1`):
`a_n = -[x^n] ((T - 1) * T⁻¹)`. -/
theorem coeff_inv_eq_neg_coeff_sub_one_mul_inv {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (Ring.inverse T) = -PowerSeries.coeff n ((T - 1) * Ring.inverse T) := by
  have hmul : (T - 1) * Ring.inverse T = 1 - Ring.inverse T := by
    rw [sub_mul, one_mul, mul_ringInverse_of_constantCoeff_eq_one hT]
  rw [hmul, map_sub, show PowerSeries.coeff n (1 : PowerSeries R) = 0 by
    simp [PowerSeries.coeff_one, Nat.ne_of_gt hn], zero_sub, neg_neg]

/-- Low-order inversion formula `a_1 = -t_1`. -/
theorem coeff_one_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 1 (Ring.inverse T) = -PowerSeries.coeff 1 T := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 0]; simp

/-- Low-order inversion formula `a_2 = -t_2 + t_1^2`. -/
theorem coeff_two_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 2 (Ring.inverse T) = -PowerSeries.coeff 2 T + PowerSeries.coeff 1 T ^ 2 := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 1, Finset.Icc_self, Finset.sum_singleton,
    Nat.add_sub_cancel, coeff_one_inv hT]; ring

/-- Low-order inversion formula `a_3 = -t_3 + 2 t_2 t_1 - t_1^3`. -/
theorem coeff_three_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 3 (Ring.inverse T) =
      -PowerSeries.coeff 3 T + 2 * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T -
        PowerSeries.coeff 1 T ^ 3 := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 2, sum_Icc_one_succ _ 1, Finset.Icc_self,
    Finset.sum_singleton, coeff_two_inv hT, coeff_one_inv hT]; ring

/-- Low-order inversion formula `a_4 = -t_4 + 2 t_3 t_1 + t_2^2 - 3 t_2 t_1^2 + t_1^4`. -/
theorem coeff_four_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 4 (Ring.inverse T) =
      -PowerSeries.coeff 4 T + 2 * PowerSeries.coeff 3 T * PowerSeries.coeff 1 T +
        PowerSeries.coeff 2 T ^ 2 - 3 * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T ^ 2 +
        PowerSeries.coeff 1 T ^ 4 := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 3, sum_Icc_one_succ _ 2, sum_Icc_one_succ _ 1,
    Finset.Icc_self, Finset.sum_singleton, coeff_three_inv hT, coeff_two_inv hT,
    coeff_one_inv hT]; ring

/-- Low-order inversion formula
`a_5 = -t_5 + 2 t_4 t_1 + 2 t_3 t_2 - 3 t_3 t_1^2 - 3 t_2^2 t_1 + 4 t_2 t_1^3 - t_1^5`. -/
theorem coeff_five_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 5 (Ring.inverse T) =
      -PowerSeries.coeff 5 T + 2 * PowerSeries.coeff 4 T * PowerSeries.coeff 1 T +
        2 * PowerSeries.coeff 3 T * PowerSeries.coeff 2 T -
        3 * PowerSeries.coeff 3 T * PowerSeries.coeff 1 T ^ 2 -
        3 * PowerSeries.coeff 2 T ^ 2 * PowerSeries.coeff 1 T +
        4 * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T ^ 3 - PowerSeries.coeff 1 T ^ 5 := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 4, sum_Icc_one_succ _ 3, sum_Icc_one_succ _ 2,
    sum_Icc_one_succ _ 1, Finset.Icc_self, Finset.sum_singleton, coeff_four_inv hT,
    coeff_three_inv hT, coeff_two_inv hT, coeff_one_inv hT]; ring

/-- Low-order inversion formula
`a_6 = -t_6 + 2 t_5 t_1 + 2 t_4 t_2 - 3 t_4 t_1^2 + t_3^2 - 6 t_3 t_2 t_1 + 4 t_3 t_1^3 - t_2^3 +`
`6 t_2^2 t_1^2 - 5 t_2 t_1^4 + t_1^6`. -/
theorem coeff_six_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    PowerSeries.coeff 6 (Ring.inverse T) =
      -PowerSeries.coeff 6 T + 2 * PowerSeries.coeff 5 T * PowerSeries.coeff 1 T +
        2 * PowerSeries.coeff 4 T * PowerSeries.coeff 2 T -
        3 * PowerSeries.coeff 4 T * PowerSeries.coeff 1 T ^ 2 + PowerSeries.coeff 3 T ^ 2 -
        6 * PowerSeries.coeff 3 T * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T +
        4 * PowerSeries.coeff 3 T * PowerSeries.coeff 1 T ^ 3 - PowerSeries.coeff 2 T ^ 3 +
        6 * PowerSeries.coeff 2 T ^ 2 * PowerSeries.coeff 1 T ^ 2 -
        5 * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T ^ 4 + PowerSeries.coeff 1 T ^ 6 := by
  rw [coeff_succ_inv_eq_neg_sub_sum hT 5, sum_Icc_one_succ _ 4, sum_Icc_one_succ _ 3,
    sum_Icc_one_succ _ 2, sum_Icc_one_succ _ 1, Finset.Icc_self, Finset.sum_singleton,
    coeff_five_inv hT, coeff_four_inv hT, coeff_three_inv hT, coeff_two_inv hT,
    coeff_one_inv hT]; ring

/-- Formal logarithmic derivative `X * A' * Ring.inverse A` of `A : PowerSeries R`. -/
noncomputable def logDerivX (A : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative A * Ring.inverse A

/-- Definitional expansion of `logDerivX`. -/
theorem logDerivX_def (A : PowerSeries R) :
    logDerivX A = PowerSeries.X * PowerSeries.derivative A * Ring.inverse A :=
  rfl

/-- The constant coefficient of `logDerivX A` is always `0`. -/
@[simp, grind =]
theorem constantCoeff_logDerivX (A : PowerSeries R) :
    PowerSeries.constantCoeff (logDerivX A) = 0 := by simp [logDerivX]

/-- The logarithmic derivative of `1` is `0`. -/
@[simp]
theorem logDerivX_one : logDerivX (1 : PowerSeries R) = 0 := by simp [logDerivX]

/-- Additivity of `logDerivX` on products of unit power series. -/
theorem logDerivX_mul {U V : PowerSeries R} (hU : IsUnit U) (hV : IsUnit V) :
    logDerivX (U * V) = logDerivX U + logDerivX V := by
  rw [logDerivX, logDerivX, logDerivX, Derivation.leibniz, Ring.inverse_mul (Or.inl hU)]
  calc
    PowerSeries.X * (U • PowerSeries.derivative V + V • PowerSeries.derivative U) *
        (Ring.inverse V * Ring.inverse U)
      = PowerSeries.X * (U * Ring.inverse U) * PowerSeries.derivative V * Ring.inverse V +
          PowerSeries.X * (V * Ring.inverse V) * PowerSeries.derivative U * Ring.inverse U := by
        simp only [smul_eq_mul]; ring
    _ = PowerSeries.X * PowerSeries.derivative U * Ring.inverse U +
          PowerSeries.X * PowerSeries.derivative V * Ring.inverse V := by
        rw [Ring.mul_inverse_cancel U hU, Ring.mul_inverse_cancel V hV]; ring

/-- Additivity of `logDerivX` over finite products of unit power series. -/
theorem logDerivX_prod {ι : Type*} (s : Finset ι) (g : ι → PowerSeries R)
    (hg : ∀ i ∈ s, IsUnit (g i)) :
    logDerivX (∏ i ∈ s, g i) = ∑ i ∈ s, logDerivX (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, IsUnit (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      logDerivX_mul (hg a (Finset.mem_insert_self a s)) (IsUnit.prod_iff.mpr hgs), ih hgs]

/-- Logarithmic derivative of the inverse: `logDerivX (Ring.inverse T) = -logDerivX T` when
`constantCoeff T = 1`. -/
theorem logDerivX_inv {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    logDerivX (Ring.inverse T) = -logDerivX T := by
  have hu : IsUnit T := isUnit_of_constantCoeff_eq_one hT
  have hsum : logDerivX T + logDerivX (Ring.inverse T) = 0 := by
    rw [← logDerivX_mul hu hu.ringInverse, mul_ringInverse_of_constantCoeff_eq_one hT,
      logDerivX_one]
  exact eq_neg_of_add_eq_zero_right hsum

private lemma coeff_X_mul_derivative (A : PowerSeries R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative A) =
      (n : R) * PowerSeries.coeff n A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_add_one]

/-- Convolution relation between `t_m` and `d_n`:
`-m t_m = \sum_{n=1}^m t_{m-n} d_n` for `m ≥ 1`. -/
theorem neg_natCast_mul_coeff_eq_sum_logDerivX_inv {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) {m : ℕ} (hm : 1 ≤ m) :
    -(m : R) * PowerSeries.coeff m T =
      ∑ n ∈ Finset.Icc 1 m,
        PowerSeries.coeff (m - n) T * PowerSeries.coeff n (logDerivX (Ring.inverse T)) := by
  have hprod : T * logDerivX (Ring.inverse T) = -(PowerSeries.X * PowerSeries.derivative T) := by
    rw [logDerivX_inv hT, mul_neg, logDerivX]
    calc
      -(T * (PowerSeries.X * PowerSeries.derivative T * Ring.inverse T))
        = -(PowerSeries.X * PowerSeries.derivative T * (T * Ring.inverse T)) := by ring
      _ = -(PowerSeries.X * PowerSeries.derivative T) := by
        rw [mul_ringInverse_of_constantCoeff_eq_one hT, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff m) hprod
  rw [map_neg, coeff_X_mul_derivative T hm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hrange :
      ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff (m - n) T * PowerSeries.coeff n (logDerivX (Ring.inverse T)) =
        ∑ n ∈ Finset.Icc 1 m,
          PowerSeries.coeff (m - n) T * PowerSeries.coeff n (logDerivX (Ring.inverse T)) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logDerivX, mul_zero,
      zero_add, ico_one_nat_succ]
  have hswap :
      ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff n T * PowerSeries.coeff (m - n) (logDerivX (Ring.inverse T)) =
        ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff (m - n) T * PowerSeries.coeff n (logDerivX (Ring.inverse T)) := by
    rw [← Finset.sum_range_reflect (fun n ↦ PowerSeries.coeff n T *
      PowerSeries.coeff (m - n) (logDerivX (Ring.inverse T))) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [← hrange, ← hswap, hcoeff]; ring

/-- Forward recurrence for `d_m`:
`d_m = - \sum_{n=1}^{m-1} t_{m-n} d_n - m t_m` for `m ≥ 1`. -/
theorem coeff_logDerivX_inv_recur {T : PowerSeries R}
    (hT : PowerSeries.constantCoeff T = 1) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (logDerivX (Ring.inverse T)) =
      -(∑ n ∈ Finset.Icc 1 (m - 1),
          PowerSeries.coeff (m - n) T * PowerSeries.coeff n (logDerivX (Ring.inverse T))) -
        (m : R) * PowerSeries.coeff m T := by
  have h := neg_natCast_mul_coeff_eq_sum_logDerivX_inv hT hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hT, one_mul] at h
  rw [Nat.add_sub_cancel]
  calc
    PowerSeries.coeff (k + 1) (logDerivX (Ring.inverse T))
      = (∑ n ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - n) T *
            PowerSeries.coeff n (logDerivX (Ring.inverse T)) +
          PowerSeries.coeff (k + 1) (logDerivX (Ring.inverse T))) -
          ∑ n ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - n) T *
            PowerSeries.coeff n (logDerivX (Ring.inverse T)) := by ring
    _ = -((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) T -
          ∑ n ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - n) T *
            PowerSeries.coeff n (logDerivX (Ring.inverse T)) := by rw [← h]
    _ = -(∑ n ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - n) T *
            PowerSeries.coeff n (logDerivX (Ring.inverse T))) -
          ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) T := by ring

/-- Convolution relation between `a_n` and `d_n`:
`n a_n = d_n + \sum_{k=1}^{n-1} d_k a_{n-k}` for `n ≥ 1`. -/
theorem natCast_mul_coeff_eq_coeff_logDerivX_add_sum {A : PowerSeries R}
    (hA : PowerSeries.constantCoeff A = 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * PowerSeries.coeff n A =
      PowerSeries.coeff n (logDerivX A) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          PowerSeries.coeff k (logDerivX A) * PowerSeries.coeff (n - k) A := by
  have hprod : logDerivX A * A = PowerSeries.X * PowerSeries.derivative A := by
    rw [logDerivX, mul_assoc, ringInverse_mul_of_constantCoeff_eq_one hA, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hprod
  rw [coeff_X_mul_derivative A hn, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [← hcoeff]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)),
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logDerivX, zero_mul, zero_add,
    ico_one_nat_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hA, mul_one, Nat.add_sub_cancel, add_comm]

end InversionAndToeplitz

section LambertAndLowOrder

variable {R : Type*} [CommRing R]

/-- Low-order PPE coefficient `f_1 = -t_1` in terms of `T`. -/
theorem ppeCoeffOfSeries_inv_one {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 1 = -PowerSeries.coeff 1 T := by
  rw [ppeCoeffOfSeries_one, coeff_one_inv hT]

/-- Low-order PPE coefficient `f_2 = t_1^2 - t_2` in terms of `T`. -/
theorem ppeCoeffOfSeries_inv_two {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 2 = PowerSeries.coeff 1 T ^ 2 - PowerSeries.coeff 2 T := by
  rw [ppeCoeffOfSeries_two, coeff_two_inv hT]; ring

/-- Low-order PPE coefficient `f_3 = t_1 t_2 - t_3` in terms of `T`. -/
theorem ppeCoeffOfSeries_inv_three {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 3 =
      PowerSeries.coeff 1 T * PowerSeries.coeff 2 T - PowerSeries.coeff 3 T := by
  rw [ppeCoeffOfSeries_three, coeff_three_inv hT, coeff_two_inv hT, coeff_one_inv hT]; ring

/-- Low-order PPE coefficient `f_4 = t_1^4 - 2 t_2 t_1^2 + t_3 t_1 + t_2^2 - t_4`. -/
theorem ppeCoeffOfSeries_inv_four {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 4 =
      PowerSeries.coeff 1 T ^ 4 - 2 * PowerSeries.coeff 2 T * PowerSeries.coeff 1 T ^ 2 +
        PowerSeries.coeff 3 T * PowerSeries.coeff 1 T + PowerSeries.coeff 2 T ^ 2 -
        PowerSeries.coeff 4 T := by
  rw [ppeCoeffOfSeries_four, coeff_four_inv hT, coeff_three_inv hT, coeff_two_inv hT,
    coeff_one_inv hT]; ring

/-- Low-order PPE coefficient
`f_5 = t_2 t_1^3 - t_3 t_1^2 - t_2^2 t_1 + t_4 t_1 + t_2 t_3 - t_5`. -/
theorem ppeCoeffOfSeries_inv_five {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 5 =
      PowerSeries.coeff 2 T * PowerSeries.coeff 1 T ^ 3 -
        PowerSeries.coeff 3 T * PowerSeries.coeff 1 T ^ 2 -
        PowerSeries.coeff 2 T ^ 2 * PowerSeries.coeff 1 T +
        PowerSeries.coeff 4 T * PowerSeries.coeff 1 T +
        PowerSeries.coeff 2 T * PowerSeries.coeff 3 T - PowerSeries.coeff 5 T := by
  rw [ppeCoeffOfSeries_five, coeff_five_inv hT, coeff_four_inv hT, coeff_three_inv hT,
    coeff_two_inv hT, coeff_one_inv hT]; ring

/-- Low-order PPE coefficient
`f_6 = t_3 t_1^3 + t_2^2 t_1^2 - t_4 t_1^2 - 3 t_2 t_3 t_1 + t_5 t_1 + t_3^2 + t_2 t_4 - t_6`. -/
theorem ppeCoeffOfSeries_inv_six {T : PowerSeries R} (hT : PowerSeries.constantCoeff T = 1) :
    ppeCoeffOfSeries (Ring.inverse T) 6 =
      PowerSeries.coeff 3 T * PowerSeries.coeff 1 T ^ 3 +
        PowerSeries.coeff 2 T ^ 2 * PowerSeries.coeff 1 T ^ 2 -
        PowerSeries.coeff 4 T * PowerSeries.coeff 1 T ^ 2 -
        3 * PowerSeries.coeff 2 T * PowerSeries.coeff 3 T * PowerSeries.coeff 1 T +
        PowerSeries.coeff 5 T * PowerSeries.coeff 1 T + PowerSeries.coeff 3 T ^ 2 +
        PowerSeries.coeff 2 T * PowerSeries.coeff 4 T - PowerSeries.coeff 6 T := by
  rw [ppeCoeffOfSeries_six, coeff_six_inv hT, coeff_five_inv hT, coeff_four_inv hT,
    coeff_three_inv hT, coeff_two_inv hT, coeff_one_inv hT]; ring

private lemma coeff_logDerivX_eq_of_coeff_eq {A B : PowerSeries R}
    (hA : PowerSeries.constantCoeff A = 1) (n : ℕ)
    (hcoeff : ∀ m ≤ n, PowerSeries.coeff m A = PowerSeries.coeff m B) :
    PowerSeries.coeff n (logDerivX A) = PowerSeries.coeff n (logDerivX B) := by
  have hB : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hcoeff 0 (Nat.zero_le n),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hA]
  have hdvdAB : PowerSeries.X ^ (n + 1) ∣ A - B := PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
    rw [map_sub, hcoeff m (Nat.lt_succ_iff.mp hm), sub_self]
  have hinv_diff : Ring.inverse A - Ring.inverse B =
      Ring.inverse A * (B - A) * Ring.inverse B := by
    calc
      Ring.inverse A - Ring.inverse B
        = Ring.inverse A * (B * Ring.inverse B) - (Ring.inverse A * A) * Ring.inverse B := by
          rw [mul_ringInverse_of_constantCoeff_eq_one hB,
            ringInverse_mul_of_constantCoeff_eq_one hA, mul_one, one_mul]
      _ = Ring.inverse A * (B - A) * Ring.inverse B := by ring
  have hdvd_inv : PowerSeries.X ^ (n + 1) ∣ Ring.inverse A - Ring.inverse B := by
    rw [hinv_diff, show B - A = -(A - B) by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_neg.mpr hdvdAB) _) _
  have hdvd_deriv : PowerSeries.X ^ (n + 1) ∣
      PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [map_sub, coeff_X_mul_derivative A hmpos, coeff_X_mul_derivative B hmpos,
        hcoeff m (Nat.lt_succ_iff.mp hm), sub_self]
  have hdiff : logDerivX A - logDerivX B =
      (PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B) *
          Ring.inverse A +
        (PowerSeries.X * PowerSeries.derivative B) * (Ring.inverse A - Ring.inverse B) := by
    rw [logDerivX, logDerivX]; ring
  have hz := PowerSeries.X_pow_dvd_iff.mp
    (hdiff ▸ dvd_add (dvd_mul_of_dvd_left hdvd_deriv _) (dvd_mul_of_dvd_right hdvd_inv _))
    n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hz

private lemma div_sub_self_of_dvd {k r : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ r) :
    (r - k) / k = r / k - 1 := by
  have hmul : r - k = k * (r / k - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_div_cancel' hdvd]
  rw [hmul, Nat.mul_div_right _ hk]

private lemma dvd_sub_self_iff {k r : ℕ} (hkr : k ≤ r) : k ∣ r - k ↔ k ∣ r :=
  ⟨fun h ↦ (Nat.sub_add_cancel hkr) ▸ dvd_add h (dvd_refl k), fun h ↦ Nat.dvd_sub h (dvd_refl k)⟩

private lemma coeff_logDerivX_one_add_C_mul_X_pow (c : R) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivX (1 + PowerSeries.C c * PowerSeries.X ^ k)) =
      if k ∣ n then -((k : R) * (-c) ^ (n / k)) else 0 := by
  let u : PowerSeries R := 1 + PowerSeries.C c * PowerSeries.X ^ k
  let v : PowerSeries R := PowerSeries.mk fun r ↦ if k ∣ r then (-c) ^ (r / k) else 0
  have huv : u * v = 1 := by
    ext r
    rw [show u * v = v + PowerSeries.C c * (PowerSeries.X ^ k * v) by simp only [u]; ring,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [v, show ¬ (k ≤ 0) by omega]
    · rw [PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hr)]
      by_cases hkr : k ≤ r
      · rw [ite_eq_left hkr]
        by_cases hdvd : k ∣ r
        · have hdvd' : k ∣ r - k := (dvd_sub_self_iff hkr).mpr hdvd
          simp only [v, PowerSeries.coeff_mk, ite_eq_left hdvd, ite_eq_left hdvd',
            div_sub_self_of_dvd hk hdvd]
          rw [show (-c) ^ (r / k) = (-c) * (-c) ^ (r / k - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.div_pos hkr hk)]]
          ring
        · simp [v, hdvd, mt (dvd_sub_self_iff hkr).mp hdvd]
      · have hndvd : ¬ k ∣ r := fun h ↦ hkr (Nat.le_of_dvd hr h)
        simp [v, hkr, hndvd]
  have hu1 : PowerSeries.constantCoeff u = 1 := by simp [u, Nat.ne_of_gt hk]
  have hinv_u : Ring.inverse u = v := by
    calc
      Ring.inverse u = (Ring.inverse u * u) * v := by rw [mul_assoc, huv, mul_one]
      _ = v := by rw [ringInverse_mul_of_constantCoeff_eq_one hu1, one_mul]
  have hderiv_u :
      PowerSeries.X * PowerSeries.derivative u =
        PowerSeries.C ((k : R) * c) * PowerSeries.X ^ k := by
    have hdc : PowerSeries.derivative (PowerSeries.C c * PowerSeries.X ^ k) =
        PowerSeries.C c * ((k : PowerSeries R) * PowerSeries.X ^ (k - 1)) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    rw [show u = 1 + PowerSeries.C c * PowerSeries.X ^ k from rfl, map_add,
      PowerSeries.derivative_one, zero_add, hdc]
    calc
      PowerSeries.X * (PowerSeries.C c * ((k : PowerSeries R) * PowerSeries.X ^ (k - 1)))
        = PowerSeries.C c * (k : PowerSeries R) * (PowerSeries.X * PowerSeries.X ^ (k - 1)) := by
          ring
      _ = PowerSeries.C ((k : R) * c) * PowerSeries.X ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk, ← map_natCast (PowerSeries.C (R := R)), ← map_mul,
            mul_comm c (k : R)]
  rw [logDerivX, hderiv_u, hinv_u, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hdvd : k ∣ n
  · have hkn : k ≤ n := Nat.le_of_dvd hn hdvd
    have hdvd' : k ∣ n - k := (dvd_sub_self_iff hkn).mpr hdvd
    simp only [v, PowerSeries.coeff_mk, ite_eq_left hkn, ite_eq_left hdvd, ite_eq_left hdvd',
      div_sub_self_of_dvd hk hdvd]
    rw [show (-c) ^ (n / k) = (-c) * (-c) ^ (n / k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.div_pos hkn hk)]]
    ring
  · rw [ite_eq_right hdvd]
    by_cases hkn : k ≤ n
    · simp [v, hkn, mt (dvd_sub_self_iff hkn).mp hdvd]
    · simp [hkn]

/-- Ring-level Lambert series divisor identity for the logarithmic derivative of `ppeSeries f`. -/
theorem coeff_logDerivX_ppeSeries (f : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivX (ppeSeries f)) =
      -∑ k ∈ n.divisors, (k : R) * (-f k) ^ (n / k) := by
  have hstab := coeff_logDerivX_eq_of_coeff_eq (constantCoeff_ppeSeries f) n fun m hm ↦
    (coeff_ppePartialProd_eq_coeff_ppeSeries hm).symm
  have hunits : ∀ k ∈ Finset.Icc 1 n, IsUnit (1 + PowerSeries.C (f k) * PowerSeries.X ^ k) :=
    fun k hk ↦ isUnit_of_constantCoeff_eq_one (by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0])
  rw [hstab, ppePartialProd_def, logDerivX_prod (Finset.Icc 1 n) _ hunits, map_sum]
  have hterms :
      ∑ k ∈ Finset.Icc 1 n,
          PowerSeries.coeff n (logDerivX (1 + PowerSeries.C (f k) * PowerSeries.X ^ k)) =
        ∑ k ∈ Finset.Icc 1 n, if k ∣ n then -((k : R) * (-f k) ^ (n / k)) else 0 :=
    Finset.sum_congr rfl fun k hk ↦
      coeff_logDerivX_one_add_C_mul_X_pow (f k) (Finset.mem_Icc.mp hk).1 hn
  have hdiv : (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, _⟩, hdvd⟩ ↦ ⟨hdvd, Nat.ne_of_gt hn⟩,
      fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩, hdvd⟩⟩
  rw [hterms, ← Finset.sum_filter, hdiv, Finset.sum_neg_distrib]

/-- Ring-level divisor recurrence relating `n * f n` to `coeff n (logDerivX (ppeSeries f))`. -/
theorem mul_eq_coeff_logDerivX_ppeSeries_add (f : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * f n =
      PowerSeries.coeff n (logDerivX (ppeSeries f)) +
        ∑ d ∈ n.divisors.erase 1, ((n / d : ℕ) : R) * (-f (n / d)) ^ d := by
  have hlam := coeff_logDerivX_ppeSeries f hn
  rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors_self n (Nat.ne_of_gt hn)),
    Nat.div_self hn, pow_one] at hlam
  have hbij :
      ∑ k ∈ n.divisors.erase n, (k : R) * (-f k) ^ (n / k) =
        ∑ d ∈ n.divisors.erase 1, ((n / d : ℕ) : R) * (-f (n / d)) ^ d :=
    Finset.sum_bij' (fun k _ ↦ n / k) (fun d _ ↦ n / d)
      (fun k hk ↦ by
        rw [Finset.mem_erase, Nat.mem_divisors] at hk ⊢
        refine ⟨fun hdiv1 ↦ hk.1 ?_, Nat.div_dvd_of_dvd hk.2.1, hk.2.2⟩
        have hmul := Nat.div_mul_cancel hk.2.1; rwa [hdiv1, one_mul] at hmul)
      (fun d hd ↦ by
        rw [Finset.mem_erase, Nat.mem_divisors] at hd ⊢
        refine ⟨fun hdivn ↦ hd.1 ?_, Nat.div_dvd_of_dvd hd.2.1, hd.2.2⟩
        have hmul := Nat.mul_div_cancel' hd.2.1; rw [hdivn] at hmul
        exact mul_right_cancel₀ hd.2.2 (by rw [hmul, one_mul]))
      (fun k hk ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hk))
        (Nat.ne_of_gt hn))
      (fun d hd ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
        (Nat.ne_of_gt hn))
      (fun k hk ↦ by
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hk))
          (Nat.ne_of_gt hn)])
  rw [hbij] at hlam; rw [hlam]; ring

/-- Field-level divisor recurrence for the PPE coefficients in characteristic zero:
`f n = n⁻¹ * d_n + \sum_{d \mid n, d > 1} d⁻¹ * (-f_{n/d})^d`. -/
theorem ppeCoeff_eq_logDeriv_div_add_sum_divisors {K : Type*} [Field K] [CharZero K]
    (f : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    f n =
      (n : K)⁻¹ * PowerSeries.coeff n (logDerivX (ppeSeries f)) +
        ∑ d ∈ n.divisors.erase 1, (d : K)⁻¹ * (-f (n / d)) ^ d := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hmul := congrArg (fun x : K ↦ (n : K)⁻¹ * x) (mul_eq_coeff_logDerivX_ppeSeries_add f hn)
  rw [← mul_assoc, inv_mul_cancel₀ hnK, one_mul, mul_add, Finset.mul_sum] at hmul
  rw [hmul]; congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hmuln : (n : K) = (d : K) * ((n / d : ℕ) : K) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))).symm
  rw [← mul_assoc]; congr 1
  rw [hmuln, mul_inv_rev, mul_assoc, mul_comm ((d : K)⁻¹), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr fun hdiv ↦ by
      rw [hdiv, Nat.cast_zero, mul_zero] at hmuln; exact hnK hmuln),
    one_mul]

/-- Concrete non-vacuity witness on `ℚ` corresponding to `α = 1/2, γ = 1` up to degree `4`. -/
theorem ppe_witness_rat :
    let T : PowerSeries ℚ :=
      1 - PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 -
        PowerSeries.C 13 * PowerSeries.X ^ 3 + PowerSeries.C 75 * PowerSeries.X ^ 4
    let A : PowerSeries ℚ := T⁻¹
    let f : ℕ → ℚ := ppeCoeffOfSeries A
    PowerSeries.constantCoeff T = 1 ∧
      ppeSeries f = A ∧
      f 1 = 1 ∧ f 2 = -2 ∧ f 3 = 10 ∧ f 4 = -58 ∧
      (lowerToeplitzMatrix T 3).IsToeplitz ∧
      lowerToeplitzMatrix T 3 * lowerToeplitzMatrix A 3 = 1 ∧
      f 4 = (4 : ℚ)⁻¹ * PowerSeries.coeff 4 (logDerivX (ppeSeries f)) +
        ∑ d ∈ (4 : ℕ).divisors.erase 1, (d : ℚ)⁻¹ * (-f (4 / d)) ^ d := by
  intro T A f
  have hT : PowerSeries.constantCoeff T = 1 := by simp [T]
  have ht1 : PowerSeries.coeff 1 T = -1 := by simp [T, PowerSeries.coeff_X]
  have ht2 : PowerSeries.coeff 2 T = 3 := by simp [T, PowerSeries.coeff_X]
  have ht3 : PowerSeries.coeff 3 T = -13 := by simp [T, PowerSeries.coeff_X]
  have ht4 : PowerSeries.coeff 4 T = 75 := by simp [T, PowerSeries.coeff_X]
  have hA_eq : A = Ring.inverse T := (ringInverse_eq_inv T).symm
  have hA0 : PowerSeries.constantCoeff A = 1 := hA_eq ▸ constantCoeff_ringInverse_of_eq_one hT
  refine ⟨hT, ppeSeries_ppeCoeffOfSeries hA0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show f 1 = ppeCoeffOfSeries (Ring.inverse T) 1 by rw [← hA_eq],
      ppeCoeffOfSeries_inv_one hT, ht1]; norm_num
  · rw [show f 2 = ppeCoeffOfSeries (Ring.inverse T) 2 by rw [← hA_eq],
      ppeCoeffOfSeries_inv_two hT, ht1, ht2]; norm_num
  · rw [show f 3 = ppeCoeffOfSeries (Ring.inverse T) 3 by rw [← hA_eq],
      ppeCoeffOfSeries_inv_three hT, ht1, ht2, ht3]; norm_num
  · rw [show f 4 = ppeCoeffOfSeries (Ring.inverse T) 4 by rw [← hA_eq],
      ppeCoeffOfSeries_inv_four hT, ht1, ht2, ht3, ht4]; norm_num
  · exact isToeplitz_lowerToeplitzMatrix T 3
  · rw [hA_eq]; exact lowerToeplitzMatrix_mul_inv hT 3
  · exact ppeCoeff_eq_logDeriv_div_add_sum_divisors f (n := 4) (by decide)

end LambertAndLowOrder

end Papers.arxiv_2306_10655
