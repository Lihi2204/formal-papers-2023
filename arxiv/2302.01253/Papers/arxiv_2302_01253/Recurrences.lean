module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.QuintupleRestricted

import PaperLib.NumberTheory.QSeries.Lebesgue
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Recurrences and Partition Expansions for $6$-Regular Partitions

This module formalizes, in Lean with standard axioms, the partition-number expansion and linear
recurrence relations for the $6$-regular partition function $b_6(n)$ in Sections 1 and 6 of
Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new combinatorial properties,
congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Expansion of $b_6(n)$ in terms of $p(n)$**:
  `b6_eq_sum_Icc_pInt`, `b6_eq_sum_Icc_pInt_mul`, `b6_eq_finsum_pInt`, `b6_eq_tsum_pInt`.
- **Euler-type pentagonal recurrence for $b_6(n)$ and $p_{<6}(n)$**:
  `sum_Icc_neg_one_pow_mul_b6Int`, `finsum_neg_one_pow_mul_b6Int`,
  `tsum_neg_one_pow_mul_b6Int`, `sum_Icc_neg_one_pow_mul_countRestricted`.
- **Triangular-number $\rho$-series and generating-series identity**:
  `rhoTriSeries`, `coeff_rhoTriSeries`, `coeff_rhoTriSeries_tri`, `coeff_rhoTriSeries_eq_zero`,
  `hasSum_rhoTriSeries`, `rhoTriSeries_eq_tsum`,
  `pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries`,
  `bRegularSeries_six_mul_rhoTriSeries`.
- **Triangular-number recurrence for $b_6(n)$ and parity corollary**:
  `sum_range_rho_mul_b6Int`, `finsum_rho_mul_b6Int`, `tsum_rho_mul_b6Int`,
  `sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal`,
  `finsum_b6Int_mod_two_iff_isGeneralizedOctagonal`,
  `tsum_b6Int_mod_two_iff_isGeneralizedOctagonal`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 378–380 (`\eqref{eq:4}`): `b6_eq_sum_Icc_pInt`, `b6_eq_sum_Icc_pInt_mul`,
  `b6_eq_finsum_pInt`, `b6_eq_tsum_pInt`.
- Lines 401–410 (`\eqref{eq:5}`, Remark 1): `sum_Icc_neg_one_pow_mul_b6Int`,
  `finsum_neg_one_pow_mul_b6Int`, `tsum_neg_one_pow_mul_b6Int`,
  `sum_Icc_neg_one_pow_mul_countRestricted`.
- Lines 424–433, 757–778 (`\ref{Th:6}`, Section 6): `rhoTriSeries`,
  `pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries`, `bRegularSeries_six_mul_rhoTriSeries`,
  `sum_range_rho_mul_b6Int`, `finsum_rho_mul_b6Int`, `tsum_rho_mul_b6Int`.
- Lines 437–443 (Corollary of Theorem `\ref{Th:6}`):
  `sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal`,
  `finsum_b6Int_mod_two_iff_isGeneralizedOctagonal`,
  `tsum_b6Int_mod_two_iff_isGeneralizedOctagonal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_01253

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Arithmetic and Triangular-Index Helpers -/

section Helpers

private lemma lt_abs_of_notMem_Icc {B j : ℤ} (hj : j ∉ Finset.Icc (-B) B) : B < |j| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with h | h
  · exact lt_of_lt_of_le (by omega) (neg_le_abs j)
  · exact lt_of_lt_of_le h (le_abs_self j)

private lemma hasFiniteSupport_Icc {M : Type*} [Zero M] (B : ℤ) {f : ℤ → M}
    (hf : ∀ j : ℤ, B < |j| → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.Icc (-B) B).finite_toSet.subset fun j hj ↦
    by_contra fun hnot ↦ hj (hf j (lt_abs_of_notMem_Icc hnot))

private lemma hasFiniteSupport_range {M : Type*} [Zero M] (B : ℕ) {f : ℕ → M}
    (hf : ∀ j : ℕ, B ≤ j → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.range B).finite_toSet.subset fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! h; exact hj (hf j h)

private lemma three_mul_sub_one_eq_six_mul_pentagonal (j : ℤ) :
    3 * j * (3 * j - 1) = 6 * (pentagonal j : ℤ) := by
  have hp := two_mul_natCast_pentagonal j; linarith

private lemma nat_lt_pentagonal_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    n < pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk; nlinarith
  · rw [abs_of_neg h0] at hk; nlinarith

private lemma nat_lt_six_mul_pentagonal {n : ℕ} {j : ℤ} (hj : (n : ℤ) < |j|) :
    n < 6 * pentagonal j := by
  have h := nat_lt_pentagonal_of_lt_abs hj; omega

private lemma nat_lt_three_mul_pentagonal {n : ℕ} {j : ℤ} (hj : (n : ℤ) < |j|) :
    n < 3 * pentagonal j := by
  have h := nat_lt_pentagonal_of_lt_abs hj; omega

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h := two_mul_tri k; rcases k with _ | m <;> [simp; nlinarith]

private lemma tri_strictMono : StrictMono fun k : ℕ ↦ k * (k + 1) / 2 :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_tri k; have h2 := two_mul_tri (k + 1); nlinarith

private lemma sqrt_eight_mul_tri_add_one (k : ℕ) :
    (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
  have h := two_mul_tri k
  have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by linarith
  rw [he, Nat.sqrt_eq]; omega

private def threePentTriIdx : ℤ → ℕ
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) => 3 * m + 2
  | Int.negSucc m => 3 * (m + 1)

private lemma threePentTriIdx_tri (n : ℤ) :
    threePentTriIdx n * (threePentTriIdx n + 1) / 2 = 3 * pentagonal n := by
  have ht := two_mul_tri (threePentTriIdx n); have hp := two_mul_natCast_pentagonal n
  suffices hz : ((threePentTriIdx n * (threePentTriIdx n + 1) : ℕ) : ℤ) =
      6 * (pentagonal n : ℤ) by omega
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp [threePentTriIdx, pentagonal_def]
    | succ m =>
      simp only [threePentTriIdx]
      have hk : (Int.ofNat (m + 1) : ℤ) = (m : ℤ) + 1 := rfl
      rw [show (6 : ℤ) * (pentagonal (Int.ofNat (m + 1)) : ℤ) =
          3 * (2 * (pentagonal (Int.ofNat (m + 1)) : ℤ)) by ring, hp, hk]
      push_cast; ring
  | negSucc m =>
    simp only [threePentTriIdx]
    have hk : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
    rw [show (6 : ℤ) * (pentagonal (Int.negSucc m) : ℤ) =
        3 * (2 * (pentagonal (Int.negSucc m) : ℤ)) by ring, hp, hk]
    push_cast; ring

private lemma threePentTriIdx_injective : Function.Injective threePentTriIdx := by
  intro a b h
  have ht : threePentTriIdx a * (threePentTriIdx a + 1) / 2 =
      threePentTriIdx b * (threePentTriIdx b + 1) / 2 := congrArg (fun k ↦ k * (k + 1) / 2) h
  rw [threePentTriIdx_tri, threePentTriIdx_tri] at ht
  exact pentagonal_injective (by omega)

private lemma threePentTriIdx_mod_three_ne_one (n : ℤ) : threePentTriIdx n % 3 ≠ 1 := by
  cases n with
  | ofNat k => cases k <;> simp [threePentTriIdx]
  | negSucc m => simp [threePentTriIdx]

private lemma exists_threePentTriIdx_of_mod_three_ne_one {k : ℕ} (hk : k % 3 ≠ 1) :
    ∃ n : ℤ, threePentTriIdx n = k := by
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 2) with h0 | h2
  · rcases eq_or_ne k 0 with rfl | hne
    · exact ⟨0, rfl⟩
    · exact ⟨Int.negSucc (k / 3 - 1), by simp only [threePentTriIdx]; omega⟩
  · exact ⟨Int.ofNat (k / 3 + 1), by simp only [threePentTriIdx]; omega⟩

private def oneModThreeTriIdx : ℤ → ℕ
  | Int.ofNat m => 3 * m + 1
  | Int.negSucc m => 3 * m + 1

private lemma oneModThreeTriIdx_mod_three (n : ℤ) : oneModThreeTriIdx n % 3 = 1 := by
  cases n <;> simp only [oneModThreeTriIdx] <;> omega

private lemma oneModThreeTriIdx_eq_iff (n : ℤ) (m : ℕ) :
    oneModThreeTriIdx n = 3 * m + 1 ↔ n = (m : ℤ) ∨ n = -((m : ℤ) + 1) := by
  cases n with
  | ofNat k => simp only [oneModThreeTriIdx, Int.ofNat_eq_natCast]; omega
  | negSucc k => simp only [oneModThreeTriIdx, Int.negSucc_eq]; omega

private lemma tri_oneModThreeTriIdx (n : ℤ) :
    (3 * (pentagonal (-n) : ℤ) + (3 * n + 1)).toNat =
      oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2 := by
  have ht := two_mul_tri (oneModThreeTriIdx n); have hp := two_mul_natCast_pentagonal_neg n
  suffices hz : 2 * (3 * (pentagonal (-n) : ℤ) + (3 * n + 1)) =
      ((oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) : ℕ) : ℤ) by omega
  cases n with
  | ofNat m =>
    simp only [oneModThreeTriIdx]
    have hk : (Int.ofNat m : ℤ) = m := rfl
    rw [show 2 * (3 * (pentagonal (-Int.ofNat m) : ℤ) + (3 * Int.ofNat m + 1)) =
        3 * (2 * (pentagonal (-Int.ofNat m) : ℤ)) + 6 * Int.ofNat m + 2 by ring, hp, hk]
    push_cast; ring
  | negSucc m =>
    simp only [oneModThreeTriIdx]
    have hk : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
    rw [show 2 * (3 * (pentagonal (-Int.negSucc m) : ℤ) + (3 * Int.negSucc m + 1)) =
        3 * (2 * (pentagonal (-Int.negSucc m) : ℤ)) + 6 * Int.negSucc m + 2 by ring, hp, hk]
    push_cast; ring

end Helpers

/-! ### 2. Expansion of $b_6(n)$ in Terms of $p(n)$ and Pentagonal Recurrence -/

section B6Pentagonal

private lemma coeff_mul_expand_six_pentagonalSeries {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    (f * PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R)).coeff n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j.negOnePow : R) *
        Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - ↑(6 * pentagonal j)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hsum : HasSum (fun j : ℤ ↦ ((j.negOnePow : ℤ) : R) •
      (PowerSeries.X : R⟦X⟧) ^ (6 * pentagonal j))
      (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R)) := by
    refine (PowerSeries.hasSum_expand
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R) 6 (NeZero.ne 6)).congr_fun
      fun j ↦ ?_
    rw [map_mul, map_intCast, map_pow, PowerSeries.expand_X, ← pow_mul, Algebra.smul_def,
      PowerSeries.algebraMap_eq, PowerSeries.C_eq_algebraMap, map_intCast]
  rw [← hsum.tsum_eq]
  exact PowerSeries.coeff_mul_tsum_int_eq_sum_Icc f hsum.summable (n := n) (B := n)
    fun _ hj ↦ nat_lt_six_mul_pentagonal hj

/-- Alternating pentagonal-sum expansion of $b_6(n)$ in terms of `pInt` with $6 \cdot j(3j-1)/2$
shifts. -/
theorem b6_eq_sum_Icc_pInt (n : ℕ) :
    (b6 n : ℤ) = ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      j.negOnePow * (pInt ((n : ℤ) - 6 * (pentagonal j : ℤ)) : ℤ) := by
  have hser := congrArg (PowerSeries.coeff n) (bRegularSeries_six_eq_expand_mul_partitionSeries ℤ)
  rw [mul_comm, coeff_bRegularSeries, ← b6_def, coeff_mul_expand_six_pentagonalSeries] at hser
  rw [hser]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Int.cast_id]; congr 1
  have hfun : (fun m : ℕ ↦ (Nat.Partition.partitionSeries ℤ).coeff m) =
      fun m ↦ (partitionCount m : ℤ) := funext fun m ↦ coeff_partitionSeries_eq ℤ m
  rw [hfun, ← Int.natCast_extendZero partitionCount, pInt_def]; push_cast; rfl

/-- Alternating sum formula for $b_6(n)$ with shifts $3j(3j - 1)$ over `Finset.Icc (-n) n`. -/
theorem b6_eq_sum_Icc_pInt_mul (n : ℕ) :
    (b6 n : ℤ) = ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [b6_eq_sum_Icc_pInt n]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [three_mul_sub_one_eq_six_mul_pentagonal]

/-- Bilateral `finsum` expansion of $b_6(n)$ in terms of `pInt` with $3j(3j - 1)$ shifts. -/
theorem b6_eq_finsum_pInt (n : ℕ) :
    (b6 n : ℤ) = ∑ᶠ j : ℤ, j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [b6_eq_sum_Icc_pInt_mul n, ← Int.finsum_eq_sum_Icc_symm]
  intro j hj
  rw [three_mul_sub_one_eq_six_mul_pentagonal,
    pInt_of_neg (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero, mul_zero]

/-- Bilateral `tsum` expansion of $b_6(n)$ in terms of `pInt` with $3j(3j - 1)$ shifts. -/
theorem b6_eq_tsum_pInt (n : ℕ) :
    (b6 n : ℤ) = ∑' j : ℤ, j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [three_mul_sub_one_eq_six_mul_pentagonal,
      pInt_of_neg (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero, mul_zero])]
  exact b6_eq_finsum_pInt n

private lemma coeff_expand_six_pentagonalSeries (n : ℕ) :
    (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ)).coeff n =
      alphaSeq n := by
  by_cases hd : 6 ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [PowerSeries.coeff_expand_mul]
    by_cases hq : q ∈ Set.range pentagonal
    · obtain ⟨m, hm⟩ := hq
      rw [← hm, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id,
        show ((6 * pentagonal m : ℕ) : ℤ) = 3 * m * (3 * m - 1) by
          rw [Nat.cast_mul, Nat.cast_ofNat, three_mul_sub_one_eq_six_mul_pentagonal],
        alphaSeq_eval]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hq, alphaSeq_eq_zero_of_forall_ne]
      intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
      exact hq ⟨m, Nat.mul_left_cancel (by decide : 0 < 6) (by exact_mod_cast heq.symm)⟩
  · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hd, alphaSeq_eq_zero_of_forall_ne]
    intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
    exact hd ⟨pentagonal m, by exact_mod_cast heq⟩

/-- Linear pentagonal recurrence for $b_6(n)$ as a `finsum` over $\mathbb{Z}$. -/
theorem finsum_neg_one_pow_mul_b6Int (n : ℕ) :
    ∑ᶠ j : ℤ, j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) = alphaSeq n := by
  have hser := congrArg (PowerSeries.coeff n) (bRegularSeries_six_mul_pentagonalSeries ℤ)
  rw [PowerSeries.coeff_mul_pentagonalSeries, coeff_expand_six_pentagonalSeries] at hser
  rw [← hser]; refine finsum_congr fun j ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]; congr 1
  have hfun : (fun m : ℕ ↦ (bRegularSeries ℤ 6).coeff m) = fun m ↦ (b6 m : ℤ) :=
    funext fun m ↦ by rw [coeff_bRegularSeries, b6_def]
  rw [hfun, ← Int.natCast_extendZero b6, b6Int_def]

/-- Linear pentagonal recurrence for $b_6(n)$ over `Finset.Icc (-n) n`. -/
theorem sum_Icc_neg_one_pow_mul_b6Int (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) = alphaSeq n := by
  rw [← finsum_neg_one_pow_mul_b6Int n, Int.finsum_eq_sum_Icc_symm]
  intro j hj
  rw [b6Int_of_neg (by have := nat_lt_pentagonal_of_lt_abs hj; omega), Nat.cast_zero, mul_zero]

/-- Linear pentagonal recurrence for $b_6(n)$ as a `tsum` over $\mathbb{Z}$. -/
theorem tsum_neg_one_pow_mul_b6Int (n : ℕ) :
    ∑' j : ℤ, j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) = alphaSeq n := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [b6Int_of_neg (by have := nat_lt_pentagonal_of_lt_abs hj; omega), Nat.cast_zero, mul_zero])]
  exact finsum_neg_one_pow_mul_b6Int n

/-- Linear pentagonal recurrence for $p_{< 6}(n)$ (partitions with parts occurring at most five
times), via Glaisher's identity $b_6(n) = p_{< 6}(n)$. -/
theorem sum_Icc_neg_one_pow_mul_countRestricted (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        j.negOnePow *
          ((Int.extendZero (fun m ↦ #(Nat.Partition.countRestricted m 6))
            ((n : ℤ) - (pentagonal j : ℤ)) : ℕ) : ℤ) = alphaSeq n := by
  have hfun : b6 = fun m ↦ #(Nat.Partition.countRestricted m 6) :=
    funext b6_eq_card_countRestricted
  simpa only [b6Int_def, hfun] using sum_Icc_neg_one_pow_mul_b6Int n

end B6Pentagonal

/-! ### 3. Triangular-Number Series `rhoTriSeries` and Recurrence for $b_6(n)$ -/

section RhoTriangular

/-- Formal power series $\sum_{k = 0}^{\infty} \rho_k X^{k(k+1)/2} \in R\llbracket X \rrbracket$.
-/
noncomputable def rhoTriSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    let k := (Nat.sqrt (8 * n + 1) - 1) / 2
    if k * (k + 1) / 2 = n then (rho k : R) else 0

/-- Definitional unfolding of `rhoTriSeries`. -/
theorem rhoTriSeries_def (R : Type*) [CommRing R] :
    rhoTriSeries R = PowerSeries.mk fun n ↦
      let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then (rho k : R) else 0 := by
  ext n; rw [PowerSeries.coeff_mk]; exact PowerSeries.coeff_mk n _

/-- Coefficient formula for `rhoTriSeries`. -/
theorem coeff_rhoTriSeries (R : Type*) [CommRing R] (n : ℕ) :
    (rhoTriSeries R).coeff n =
      let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then (rho k : R) else 0 :=
  PowerSeries.coeff_mk n _

/-- At the $k$-th triangular index, `rhoTriSeries R` has coefficient `(rho k : R)`. -/
@[simp] theorem coeff_rhoTriSeries_tri (R : Type*) [CommRing R] (k : ℕ) :
    (rhoTriSeries R).coeff (k * (k + 1) / 2) = (rho k : R) := by
  rw [coeff_rhoTriSeries]; dsimp only; rw [sqrt_eight_mul_tri_add_one]; simp

/-- At non-triangular indices, `rhoTriSeries R` has coefficient `0`. -/
theorem coeff_rhoTriSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) : (rhoTriSeries R).coeff n = 0 := by
  rw [coeff_rhoTriSeries]; dsimp only; simp only [hn, ↓reduceIte]

/-- Constant coefficient of `rhoTriSeries R` is `1`. -/
@[simp] theorem constantCoeff_rhoTriSeries (R : Type*) [CommRing R] :
    (rhoTriSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simpa using coeff_rhoTriSeries_tri R 0

/-- Ring homomorphisms commute with `rhoTriSeries`. -/
@[simp] theorem map_rhoTriSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rhoTriSeries R) = rhoTriSeries S := by
  ext n; rw [PowerSeries.coeff_map, coeff_rhoTriSeries, coeff_rhoTriSeries]; dsimp only
  split_ifs <;> simp

/-- `HasSum` expansion of `rhoTriSeries R` over triangular monomials. -/
theorem hasSum_rhoTriSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (rho k : R) • (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2))
      (rhoTriSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsingle : ∀ k : ℕ,
      PowerSeries.coeff n ((rho k : R) • (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2)) =
        if k * (k + 1) / 2 = n then (rho k : R) else 0 := fun k ↦ by
    rw [map_smul, PowerSeries.coeff_X_pow]; split_ifs with h1 h2 <;> simp_all [eq_comm]
  simp_rw [hsingle]
  suffices h : ∑ k ∈ Finset.range (n + 1),
      (if k * (k + 1) / 2 = n then (rho k : R) else 0) = (rhoTriSeries R).coeff n by
    rw [← h]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk; have := le_tri k; simp [show k * (k + 1) / 2 ≠ n by omega]
  by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, hk⟩ := htri
    rw [Finset.sum_eq_single k]
    · rw [← hk, coeff_rhoTriSeries_tri]; simp
    · intro j _ hne
      simp [show j * (j + 1) / 2 ≠ n from fun h ↦ hne (tri_strictMono.injective (h.trans hk.symm))]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by have := le_tri k; omega)) hnot
  · push Not at htri; rw [coeff_rhoTriSeries_eq_zero R htri]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [htri k]

/-- Convergent `tsum` representation of `rhoTriSeries R`. -/
theorem rhoTriSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rhoTriSeries R = ∑' k : ℕ, (rho k : R) • (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) :=
  (hasSum_rhoTriSeries R).tsum_eq.symm

private lemma hasSum_watson_three_one_eq_rhoTriSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ (PowerSeries.X : R⟦X⟧) ^ (3 * pentagonal n) -
      (PowerSeries.X : R⟦X⟧) ^ (oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2))
      (rhoTriSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  set B : ℤ := (d : ℤ) + 1
  have hout : ∀ n ∉ Finset.Icc (-B) B, PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^
      (3 * pentagonal n) - (PowerSeries.X : R⟦X⟧) ^
      (oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2)) = 0 := fun n hn ↦ by
    have habs : (d : ℤ) < |n| := by have := lt_abs_of_notMem_Icc hn; omega
    have hp := nat_lt_three_mul_pentagonal habs
    have hidx : d + 1 ≤ oneModThreeTriIdx n := by
      cases n with
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast, oneModThreeTriIdx] at habs ⊢
        rw [abs_of_nonneg (Int.natCast_nonneg m)] at habs; omega
      | negSucc m =>
        simp only [Int.negSucc_eq, oneModThreeTriIdx] at habs ⊢
        rw [abs_of_neg (by omega)] at habs; omega
    have ht := lt_of_lt_of_le (Nat.lt_of_succ_le hidx) (le_tri _)
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega, sub_zero]
  suffices h : ∑ n ∈ Finset.Icc (-B) B, PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^
      (3 * pentagonal n) - (PowerSeries.X : R⟦X⟧) ^
      (oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2)) = (rhoTriSeries R).coeff d by
    rw [← h]; exact hasSum_sum_of_ne_finset_zero hout
  simp_rw [map_sub, PowerSeries.coeff_X_pow]
  by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = d
  · obtain ⟨k, rfl⟩ := htri; rw [coeff_rhoTriSeries_tri]
    by_cases hk1 : k % 3 = 1
    · set m : ℕ := k / 3
      have hkm : k = 3 * m + 1 := by omega
      have hle_d : (m : ℤ) ≤ (k * (k + 1) / 2 : ℕ) := by
        have := le_tri k; exact_mod_cast (by omega : m ≤ k * (k + 1) / 2)
      have hm1 : (m : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm2 : -((m : ℤ) + 1) ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsub : ({(m : ℤ), -((m : ℤ) + 1)} : Finset ℤ) ⊆ Finset.Icc (-B) B := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hfirst : ∀ n : ℤ, k * (k + 1) / 2 ≠ 3 * pentagonal n := fun n heq ↦ by
        rw [← threePentTriIdx_tri n] at heq
        have := tri_strictMono.injective heq
        have := threePentTriIdx_mod_three_ne_one n; omega
      have hsecond : ∀ n : ℤ, k * (k + 1) / 2 =
          oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2 ↔
          n = (m : ℤ) ∨ n = -((m : ℤ) + 1) := fun n ↦ by
        rw [tri_strictMono.injective.eq_iff, hkm, eq_comm, oneModThreeTriIdx_eq_iff]
      have hrew : ∑ n ∈ Finset.Icc (-B) B, ((if k * (k + 1) / 2 = 3 * pentagonal n then
          (1 : R) else 0) - if k * (k + 1) / 2 = oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2
          then 1 else 0) = ∑ n ∈ Finset.Icc (-B) B,
          (if n = (m : ℤ) ∨ n = -((m : ℤ) + 1) then (-1 : R) else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hfirst n), zero_sub]
          by_cases hn : n = (m : ℤ) ∨ n = -((m : ℤ) + 1)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hsecond n).mpr hn) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hn h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hsecond n).mp h) hn,
              ite_eq_right_iff.mpr fun h ↦ absurd h hn, neg_zero]
      rw [hrew, ← Finset.sum_subset hsub (fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx),
        Finset.sum_pair (by omega : (m : ℤ) ≠ -((m : ℤ) + 1))]
      simp only [true_or, or_true, ↓reduceIte]
      rw [hkm]; push_cast; rw [rho_three_mul_add_one]; push_cast; ring
    · obtain ⟨n0, hn0⟩ := exists_threePentTriIdx_of_mod_three_ne_one hk1
      have hrho : rho k = 1 := rho_def (k : ℤ) ▸ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hk1
      rw [hrho, Int.cast_one]
      have hn0_tri : 3 * pentagonal n0 = k * (k + 1) / 2 := by rw [← threePentTriIdx_tri n0, hn0]
      have hn0_mem : n0 ∈ Finset.Icc (-B) B := by
        have hb := neg_le_and_le_of_pentagonal_le (by omega : pentagonal n0 ≤ k * (k + 1) / 2)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsecond : ∀ n : ℤ, k * (k + 1) / 2 ≠
          oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2 := fun n heq ↦ by
        have := tri_strictMono.injective heq; have := oneModThreeTriIdx_mod_three n; omega
      symm
      rw [Finset.sum_eq_single n0]
      · simp [hn0_tri, hsecond n0]
      · intro n _ hne
        have hfirst : k * (k + 1) / 2 ≠ 3 * pentagonal n := fun heq ↦ by
          rw [← threePentTriIdx_tri n, ← hn0] at heq
          exact hne (threePentTriIdx_injective (tri_strictMono.injective heq.symm))
        simp [hfirst, hsecond n]
      · exact fun h ↦ absurd hn0_mem h
  · push Not at htri; rw [coeff_rhoTriSeries_eq_zero R htri]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have h1 : d ≠ 3 * pentagonal n := threePentTriIdx_tri n ▸ (htri (threePentTriIdx n)).symm
    have h2 : d ≠ oneModThreeTriIdx n * (oneModThreeTriIdx n + 1) / 2 :=
      (htri (oneModThreeTriIdx n)).symm
    simp [h1, h2]

/-- Factorized infinite-product form of `rhoTriSeries`:
`(X; X)_∞ (X; X^6)_∞ (X^5; X^6)_∞ = rhoTriSeries R`. -/
theorem pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.pentagonalSeries R *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) = rhoTriSeries R := by
  have hwqp := watson_quintuple_product_X R (M := 3) (L := 1) (by decide) (by decide)
  have hL :
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * k + (3 - 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * 3 * k + (3 + 2 * 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * 3 * k + (3 - 2 * 1)))) =
        PowerSeries.pentagonalSeries R *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) := by
    have hsplit := PowerSeries.tprod_one_sub_mod_three_mul_expand_three (R := R)
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 3)] at hsplit
    rw [show (3 - 1 : ℕ) = 2 by decide, hsplit]; ring
  have hR :
      (∑' n : ℤ,
        ((PowerSeries.X : R⟦X⟧) ^
            (((3 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) - 3 * ((1 : ℕ) : ℤ) * n).toNat -
          (PowerSeries.X : R⟦X⟧) ^
            (((3 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) + ((1 : ℕ) : ℤ) * (3 * n + 1)).toNat)) =
        rhoTriSeries R := by
    rw [← (hasSum_watson_three_one_eq_rhoTriSeries R).tsum_eq]
    congr 1; funext n
    have hp1 := two_mul_natCast_pentagonal n; have hp2 := two_mul_natCast_pentagonal_neg n
    have he1 : (((3 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) - 3 * ((1 : ℕ) : ℤ) * n).toNat =
        3 * pentagonal n := by
      have hz : ((3 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) - 3 * ((1 : ℕ) : ℤ) * n =
          3 * (pentagonal n : ℤ) := by simp only [Nat.cast_ofNat, Nat.cast_one]; linarith
      rw [hz]; omega
    rw [he1]; simpa using congrArg (fun e ↦ (PowerSeries.X : R⟦X⟧) ^ e) (tri_oneModThreeTriIdx n)
  rw [← hL, hwqp, hR]

private lemma jacobiTerm_neg_X_neg_X_five (k : ℤ) :
    QAnalogue.jacobiTerm (-PowerSeries.X : ℤ⟦X⟧) (-(PowerSeries.X ^ 5)) k =
      (k.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (k * (3 * k - 2)).toNat := by
  rw [QAnalogue.jacobiTerm_neg_neg, zsmul_eq_mul, Int.coe_negOnePow]; congr 1
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri n
    rcases n with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, show m + 1 + 1 = m + 2 by omega]
      have hz1 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
          ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
        exact_mod_cast (show 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) by omega)
      have hz2 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) =
          (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_tri m
      have hz : (2 : ℤ) * (((m + 1) * (m + 2) / 2 + 5 * (m * (m + 1) / 2) : ℕ) : ℤ) =
          2 * (((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 2)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination hz1 + 5 * hz2 + (by push_cast; ring :
          ((m : ℤ) + 1) * ((m : ℤ) + 2) + 5 * ((m : ℤ) * ((m : ℤ) + 1)) -
            2 * (((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 2)) = 0)
      have h0 : 0 ≤ ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 2) := by
        have : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
        nlinarith
      omega
  | negSucc m =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have hz1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) =
        (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_tri m
    have hz2 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
        ((m : ℤ) + 1) * ((m : ℤ) + 2) := by exact_mod_cast two_mul_tri (m + 1)
    rw [Int.negSucc_eq]
    have hz : (2 : ℤ) * ((m * (m + 1) / 2 + 5 * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) =
        2 * (-(m + 1 : ℤ) * (3 * -(m + 1 : ℤ) - 2)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination hz1 + 5 * hz2 + (by ring :
        (m : ℤ) * ((m : ℤ) + 1) + 5 * (((m : ℤ) + 1) * ((m : ℤ) + 2)) -
          2 * (-(m + 1 : ℤ) * (3 * -(m + 1 : ℤ) - 2)) = 0)
    omega

private lemma tsum_jacobiTerm_neg_X_neg_X_five_eq_beta :
    (∑' k : ℤ, QAnalogue.jacobiTerm (-PowerSeries.X : ℤ⟦X⟧) (-(PowerSeries.X ^ 5)) k) =
      PowerSeries.mk fun n ↦ (betaSeq n : ℤ) := by
  ext n
  have ha0 : PowerSeries.constantCoeff (-PowerSeries.X : ℤ⟦X⟧) = 0 := by simp
  have hb0 : PowerSeries.constantCoeff (-(PowerSeries.X ^ 5 : ℤ⟦X⟧)) = 0 := by simp
  rw [PowerSeries.coeff_tsum_jacobiTerm ha0 hb0, map_sum, PowerSeries.coeff_mk]
  simp_rw [jacobiTerm_neg_X_neg_X_five, map_zsmul, zsmul_eq_mul, PowerSeries.coeff_X_pow]
  have hnonneg : ∀ k : ℤ, 0 ≤ k * (3 * k - 2) := fun k ↦ by
    rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith
  by_cases hmem : ∃ k : ℤ, k * (3 * k - 2) = (n : ℤ)
  · obtain ⟨k, hk⟩ := hmem
    have hk_mem : k ∈ Finset.Icc (-(n : ℤ)) n :=
      Finset.mem_Icc.mpr ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩
    rw [Finset.sum_eq_single k]
    · simp only [show (k * (3 * k - 2)).toNat = n by omega, ↓reduceIte, mul_one, ← hk,
        betaSeq_eval]
      rfl
    · intro j _ hne
      have hj_ne : n ≠ (j * (3 * j - 2)).toNat := fun heq ↦
        hne (betaArg_injective (show j * (3 * j - 2) = k * (3 * k - 2) by
          have := hnonneg j; omega))
      simp [hj_ne]
    · exact fun hnot ↦ absurd hk_mem hnot
  · push Not at hmem; rw [betaSeq_eq_zero_of_forall_ne fun k hk ↦ hmem k hk.symm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show n ≠ (k * (3 * k - 2)).toNat from fun heq ↦ hmem k (by have := hnonneg k; omega)]

private lemma bRegularSeries_six_mul_rhoTriSeries_int :
    bRegularSeries ℤ 6 * rhoTriSeries ℤ = PowerSeries.mk fun n ↦ (betaSeq n : ℤ) := by
  have ha0 : PowerSeries.constantCoeff (-PowerSeries.X : ℤ⟦X⟧) = 0 := by simp
  have hb0 : PowerSeries.constantCoeff (-(PowerSeries.X ^ 5 : ℤ⟦X⟧)) = 0 := by simp
  calc
    bRegularSeries ℤ 6 * rhoTriSeries ℤ
      = (bRegularSeries ℤ 6 * PowerSeries.pentagonalSeries ℤ) *
          (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5))) := by
        rw [← pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries ℤ]; ring
    _ = PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ) *
          (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5))) := by
        rw [bRegularSeries_six_mul_pentagonalSeries ℤ]
    _ = (∏' k : ℕ, (1 - ((-PowerSeries.X : ℤ⟦X⟧) * (-(PowerSeries.X ^ 5))) ^ (k + 1))) *
          (∏' k : ℕ, (1 + (-PowerSeries.X : ℤ⟦X⟧) *
            ((-PowerSeries.X : ℤ⟦X⟧) * (-(PowerSeries.X ^ 5))) ^ k)) *
          (∏' k : ℕ, (1 + (-(PowerSeries.X ^ 5) : ℤ⟦X⟧) *
            ((-PowerSeries.X : ℤ⟦X⟧) * (-(PowerSeries.X ^ 5))) ^ k)) := by
        rw [PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 6),
          show (-PowerSeries.X : ℤ⟦X⟧) * (-(PowerSeries.X ^ 5)) = PowerSeries.X ^ 6 by ring]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · congr 1; funext k; rw [← pow_mul]
        · congr 1; funext k; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
        · congr 1; funext k
          rw [← pow_mul, neg_mul, ← pow_add, add_comm 5 (6 * k), ← sub_eq_add_neg]
    _ = ∑' k : ℤ, QAnalogue.jacobiTerm (-PowerSeries.X : ℤ⟦X⟧) (-(PowerSeries.X ^ 5)) k :=
        PowerSeries.jacobi_triple_product ha0 hb0
    _ = PowerSeries.mk fun n ↦ (betaSeq n : ℤ) := tsum_jacobiTerm_neg_X_neg_X_five_eq_beta

/-- Generating-series identity for $b_6(n)$ and $\rho_k$ over any commutative ring `R`:
`bRegularSeries R 6 * rhoTriSeries R = PowerSeries.mk fun n ↦ (betaSeq n : R)`. -/
theorem bRegularSeries_six_mul_rhoTriSeries (R : Type*) [CommRing R] :
    bRegularSeries R 6 * rhoTriSeries R = PowerSeries.mk fun n ↦ (betaSeq n : R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) bRegularSeries_six_mul_rhoTriSeries_int
  rw [map_mul, map_bRegularSeries, map_rhoTriSeries] at h
  rw [h]; ext n; simp

/-- Triangular-number linear recurrence for $b_6(n)$ over `Finset.range (n + 1)`. -/
theorem sum_range_rho_mul_b6Int (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) =
      betaSeq n := by
  have hser := congrArg (PowerSeries.coeff n) (bRegularSeries_six_mul_rhoTriSeries ℤ)
  have hsum := hasSum_rhoTriSeries ℤ
  have hcoeff := PowerSeries.coeff_mul_tsum_nat_eq_sum_range (bRegularSeries ℤ 6) hsum.summable
    (n := n) (B := n + 1) fun k hk ↦ by have := le_tri k; omega
  rw [hsum.tsum_eq] at hcoeff; rw [hcoeff, PowerSeries.coeff_mk, Int.cast_id] at hser
  rw [← hser]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Int.cast_id]; congr 1
  have hfun : (fun m : ℕ ↦ (bRegularSeries ℤ 6).coeff m) = fun m ↦ (b6 m : ℤ) :=
    funext fun m ↦ by rw [coeff_bRegularSeries, b6_def]
  rw [hfun, ← Int.natCast_extendZero b6, b6Int_def]

/-- Triangular-number linear recurrence for $b_6(n)$ as a `finsum` over $\mathbb{N}$. -/
theorem finsum_rho_mul_b6Int (n : ℕ) :
    ∑ᶠ j : ℕ, rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) = betaSeq n := by
  rw [← sum_range_rho_mul_b6Int n, Int.finsum_eq_sum_range]
  intro j hj; rw [b6Int_of_neg (by have := le_tri j; omega), Nat.cast_zero, mul_zero]

/-- Triangular-number linear recurrence for $b_6(n)$ as a `tsum` over $\mathbb{N}$. -/
theorem tsum_rho_mul_b6Int (n : ℕ) :
    ∑' j : ℕ, rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) = betaSeq n := by
  rw [tsum_eq_finsum (hasFiniteSupport_range (n + 1) fun j hj ↦ by
    rw [b6Int_of_neg (by have := le_tri j; omega), Nat.cast_zero, mul_zero])]
  exact finsum_rho_mul_b6Int n

end RhoTriangular

/-! ### 4. Parity Corollary and Concrete Non-Vacuity Checks -/

section ParityAndWitnesses

private lemma betaSeq_emod_two_eq_one_iff (n : ℕ) :
    betaSeq n % 2 = 1 ↔ IsGeneralizedOctagonal n := by
  constructor
  · intro hmod; by_contra hnot; rw [isGeneralizedOctagonal_def] at hnot; push Not at hnot
    rw [betaSeq_eq_zero_of_forall_ne fun k hk ↦ hnot k hk.symm] at hmod; revert hmod; decide
  · intro hoct; rw [isGeneralizedOctagonal_def] at hoct; obtain ⟨k, hk⟩ := hoct
    rw [← hk, betaSeq_eval]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring, Int.negOnePow_two_mul]; decide
    · rw [Int.negOnePow_two_mul_add_one]; decide

private lemma sum_range_rho_mul_b6Int_emod_two (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ)) % 2 =
      (∑ j ∈ Finset.Icc (-(n : ℤ)) n, (b6Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 := by
  let g : ℕ → ℤ := fun j ↦
    if j % 3 = 1 then 0 else (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ)
  have hmod :
      (∑ j ∈ Finset.range (n + 1), rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ)) % 2 =
        (∑ j ∈ Finset.range (n + 1), g j) % 2 := by
    have hdvd : (2 : ℤ) ∣
        (∑ j ∈ Finset.range (n + 1), rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ)) -
          ∑ j ∈ Finset.range (n + 1), g j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun j _ ↦ ?_; dsimp only [g]
      by_cases hj : (j : ℤ) % 3 = 1
      · rw [rho_of_mod_three_eq_one hj, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), sub_zero]
        exact ⟨-(b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ), by ring⟩
      · rw [rho_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), one_mul, sub_self]
        exact dvd_zero 2
    obtain ⟨q, hq⟩ := hdvd; omega
  have hpad : ∑ j ∈ Finset.range (n + 1), g j = ∑ j ∈ Finset.range (3 * n + 3), g j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj; dsimp only [g]
    rw [b6Int_of_neg (by have := le_tri j; omega), Nat.cast_zero, ite_self]
  have hreidx : ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      (b6Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      ∑ j ∈ Finset.range (3 * n + 3), g j := by
    refine Finset.sum_of_injOn threePentTriIdx threePentTriIdx_injective.injOn ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢
      cases j with
      | ofNat m =>
        cases m with
        | zero => simp [threePentTriIdx]
        | succ k => simp only [threePentTriIdx, Int.ofNat_eq_natCast] at hj ⊢; omega
      | negSucc k => simp only [threePentTriIdx, Int.negSucc_eq] at hj ⊢; omega
    · intro k _ hnot
      by_cases hk1 : k % 3 = 1
      · simp [g, hk1]
      · obtain ⟨m, rfl⟩ := exists_threePentTriIdx_of_mod_three_ne_one hk1
        have habs := lt_abs_of_notMem_Icc fun hm ↦ hnot ⟨m, hm, rfl⟩
        dsimp only [g]
        rw [threePentTriIdx_tri, b6Int_of_neg (by have := nat_lt_three_mul_pentagonal habs; omega),
          Nat.cast_zero, ite_self]
    · intro j _; dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (threePentTriIdx_mod_three_ne_one j),
        threePentTriIdx_tri]
      push_cast; rfl
  rw [hmod, hpad, hreidx]

/-- Parity characterization of generalized octagonal numbers via $b_6$:
$\sum_{j = -n}^n b_6(n - 3j(3j - 1)/2) \equiv 1 \pmod{2}$ if and only if $n$ is a generalized
octagonal number. -/
theorem sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) n, (b6Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 = 1 ↔
      IsGeneralizedOctagonal n := by
  rw [← sum_range_rho_mul_b6Int_emod_two n, sum_range_rho_mul_b6Int n,
    betaSeq_emod_two_eq_one_iff]

/-- Bilateral `finsum` form of the parity characterization of generalized octagonal numbers via
$b_6$. -/
theorem finsum_b6Int_mod_two_iff_isGeneralizedOctagonal (n : ℕ) :
    (∑ᶠ j : ℤ, (b6Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 = 1 ↔
      IsGeneralizedOctagonal n := by
  rw [Int.finsum_eq_sum_Icc_symm (B := n) fun j hj ↦ ?_]
  · exact sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal n
  · rw [b6Int_of_neg (by have := nat_lt_three_mul_pentagonal hj; omega), Nat.cast_zero]

/-- Bilateral `tsum` form of the parity characterization of generalized octagonal numbers via
$b_6$. -/
theorem tsum_b6Int_mod_two_iff_isGeneralizedOctagonal (n : ℕ) :
    (∑' j : ℤ, (b6Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 = 1 ↔
      IsGeneralizedOctagonal n := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [b6Int_of_neg (by have := nat_lt_three_mul_pentagonal hj; omega), Nat.cast_zero])]
  exact finsum_b6Int_mod_two_iff_isGeneralizedOctagonal n

/-- Concrete non-vacuity check: $5$ is generalized octagonal, $3$ is not, $b_6(7) = p(7) - p(1) =
14$, and the parity characterization distinguishes $5$ and $3$. -/
theorem recurrences_concrete_witnesses :
    IsGeneralizedOctagonal 5 ∧ ¬ IsGeneralizedOctagonal 3 ∧
      (b6 7 : ℤ) = (pInt 7 : ℤ) - (pInt 1 : ℤ) ∧
      (∑ j ∈ Finset.Icc (-5 : ℤ) 5, (b6Int (5 - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 = 1 ∧
      (∑ j ∈ Finset.Icc (-3 : ℤ) 3, (b6Int (3 - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 ≠ 1 := by
  have h5 : IsGeneralizedOctagonal 5 := ⟨-1, by decide⟩
  have h3 : ¬ IsGeneralizedOctagonal 3 := by decide
  have hb7 : (b6 7 : ℤ) = (pInt 7 : ℤ) - (pInt 1 : ℤ) := by
    have h := b6_eq_sum_Icc_pInt_mul 7
    simp only [Nat.cast_ofNat] at h
    have hsub : ({0, 1} : Finset ℤ) ⊆ Finset.Icc (-7 : ℤ) 7 := by decide
    have hzero : ∀ j ∈ Finset.Icc (-7 : ℤ) 7, j ∉ ({0, 1} : Finset ℤ) →
        j.negOnePow * (pInt (7 - 3 * j * (3 * j - 1)) : ℤ) = 0 := by
      intro j hj hnot
      rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hge : 12 ≤ 3 * j * (3 * j - 1) := by
        rcases le_or_gt j (-1) with _ | _
        · nlinarith
        · have : 2 ≤ j := by omega
          nlinarith
      rw [pInt_of_neg (by omega), Nat.cast_zero, mul_zero]
    have hz0 : (7 : ℤ) - 3 * 0 * (3 * 0 - 1) = 7 := by decide
    have hz1 : (7 : ℤ) - 3 * 1 * (3 * 1 - 1) = 1 := by decide
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by decide), hz0, hz1,
      Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, Units.val_one,
      one_mul, neg_one_mul, ← sub_eq_add_neg] at h
    exact h
  have hp5 := (sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal 5).mpr h5
  have hp3 : (∑ j ∈ Finset.Icc (-3 : ℤ) 3, (b6Int (3 - 3 * (pentagonal j : ℤ)) : ℤ)) % 2 ≠ 1 :=
    fun h ↦ h3 ((sum_Icc_b6Int_mod_two_iff_isGeneralizedOctagonal 3).mp h)
  exact ⟨h5, h3, hb7, hp5, hp3⟩

end ParityAndWitnesses

end Papers.arxiv_2302_01253
