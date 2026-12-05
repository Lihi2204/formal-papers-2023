module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs of
   Congruences for POND and PEND Partitions", arXiv:2308.09999,
   https://arxiv.org/abs/2308.09999. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Foundations for POND and PEND Partitions and $q$-Pochhammer Products

Core combinatorial definitions, generating power series, $q$-Pochhammer product series $f_r$, and
binomial-divisibility congruences for Sellers' study of POND and PEND partitions.

## Main declarations

* `Papers.arxiv_2308_09999.IsPondPartition`, `Papers.arxiv_2308_09999.pond`:
  partitions of $n$ in which odd parts cannot appear with multiplicity $1$, and their count
  $\mathrm{pond}(n)$.
* `Papers.arxiv_2308_09999.IsPendPartition`, `Papers.arxiv_2308_09999.pend`:
  partitions of $n$ in which even parts cannot appear with multiplicity $1$, and their count
  $\mathrm{pend}(n)$.
* `Papers.arxiv_2308_09999.pondSeries`, `Papers.arxiv_2308_09999.pendSeries`:
  ordinary generating series $\sum_{n \ge 0} \mathrm{pond}(n) X^n$ and
  $\sum_{n \ge 0} \mathrm{pend}(n) X^n$, plus their `Nat.Partition.genFun` representations.
* `Papers.arxiv_2308_09999.fSeries`, `Papers.arxiv_2308_09999.invFSeries`:
  the formal $q$-Pochhammer series $f_r = (X^r; X^r)_\infty$ and its multiplicative inverse
  $f_r^{-1}$ in $R\llbracket X \rrbracket$, with unit, product, `map`, `expand`, and `rescale` APIs.
* `Papers.arxiv_2308_09999.binthm_divisibility`:
  Lemma 14, the congruence
  $f_m^{p^j k} \equiv f_{pm}^{p^{j-1} k} \pmod{p^j}$ for primes $p$ and $j, k, m \ge 1$.

## Source correspondence

Corresponds to Section 1 (definitions of $\mathrm{pond}(n)$ and $\mathrm{pend}(n)$) and Section 2
(definition of $f_r$ and Lemma 14 `\label{lemma:binthm_divisibility}`) of `main.tex`
(`arXiv:2308.09999`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09999

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### POND and PEND Partitions -/

section PartitionDefs

/-- A partition `p` of `n` is a POND partition if no odd part appears with multiplicity `1`. -/
def IsPondPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ k : ℕ, Odd k → p.parts.count k ≠ 1

lemma isPondPartition_def {n : ℕ} (p : Nat.Partition n) :
    IsPondPartition p ↔ ∀ k : ℕ, Odd k → p.parts.count k ≠ 1 :=
  Iff.rfl

@[simp, grind =]
lemma isPondPartition_iff {n : ℕ} {p : Nat.Partition n} :
    IsPondPartition p ↔ ∀ k : ℕ, Odd k → p.parts.count k ≠ 1 :=
  Iff.rfl

lemma isPondPartition_iff_forall_mem {n : ℕ} {p : Nat.Partition n} :
    IsPondPartition p ↔ ∀ k ∈ p.parts.toFinset, Odd k → p.parts.count k ≠ 1 := by
  refine ⟨fun h k _ hk ↦ h k hk, fun h k hk ↦ ?_⟩
  by_cases hmem : k ∈ p.parts.toFinset
  · exact h k hmem hk
  · have hc : p.parts.count k = 0 := Multiset.count_eq_zero.mpr (by simpa using hmem)
    omega

/-- Decidability of `IsPondPartition` via bounded quantification over `p.parts.toFinset`. -/
instance instDecidablePredIsPondPartition {n : ℕ} : DecidablePred (@IsPondPartition n) :=
  fun _ ↦ decidable_of_iff _ isPondPartition_iff_forall_mem.symm

/-- Number `pond n` of POND partitions of weight `n`. -/
noncomputable def pond (n : ℕ) : ℕ :=
  Fintype.card { p : Nat.Partition n // IsPondPartition p }

lemma pond_def (n : ℕ) :
    pond n = Fintype.card { p : Nat.Partition n // IsPondPartition p } :=
  rfl

lemma pond_eq_sum_ite (n : ℕ) :
    pond n = ∑ p : Nat.Partition n, if IsPondPartition p then 1 else 0 := by
  rw [pond_def, Fintype.card_subtype, Finset.card_filter]

@[simp]
lemma pond_zero : pond 0 = 1 := by
  rw [pond_def, Fintype.card_eq_one_iff]
  exact ⟨⟨default, fun k _ ↦ by simp⟩, fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim a default)⟩

@[simp]
lemma pond_one : pond 1 = 0 := by
  rw [pond_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  have h1 : p.parts.count 1 = 1 := by simp
  exact hp 1 odd_one h1

/-- A partition `p` of `n` is a PEND partition if no even part appears with multiplicity `1`. -/
def IsPendPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ k : ℕ, Even k → p.parts.count k ≠ 1

lemma isPendPartition_def {n : ℕ} (p : Nat.Partition n) :
    IsPendPartition p ↔ ∀ k : ℕ, Even k → p.parts.count k ≠ 1 :=
  Iff.rfl

@[simp, grind =]
lemma isPendPartition_iff {n : ℕ} {p : Nat.Partition n} :
    IsPendPartition p ↔ ∀ k : ℕ, Even k → p.parts.count k ≠ 1 :=
  Iff.rfl

lemma isPendPartition_iff_forall_mem {n : ℕ} {p : Nat.Partition n} :
    IsPendPartition p ↔ ∀ k ∈ p.parts.toFinset, Even k → p.parts.count k ≠ 1 := by
  refine ⟨fun h k _ hk ↦ h k hk, fun h k hk ↦ ?_⟩
  by_cases hmem : k ∈ p.parts.toFinset
  · exact h k hmem hk
  · have hc : p.parts.count k = 0 := Multiset.count_eq_zero.mpr (by simpa using hmem)
    omega

/-- Decidability of `IsPendPartition` via bounded quantification over `p.parts.toFinset`. -/
instance instDecidablePredIsPendPartition {n : ℕ} : DecidablePred (@IsPendPartition n) :=
  fun _ ↦ decidable_of_iff _ isPendPartition_iff_forall_mem.symm

/-- Number `pend n` of PEND partitions of weight `n`. -/
noncomputable def pend (n : ℕ) : ℕ :=
  Fintype.card { p : Nat.Partition n // IsPendPartition p }

lemma pend_def (n : ℕ) :
    pend n = Fintype.card { p : Nat.Partition n // IsPendPartition p } :=
  rfl

lemma pend_eq_sum_ite (n : ℕ) :
    pend n = ∑ p : Nat.Partition n, if IsPendPartition p then 1 else 0 := by
  rw [pend_def, Fintype.card_subtype, Finset.card_filter]

@[simp]
lemma pend_zero : pend 0 = 1 := by
  rw [pend_def, Fintype.card_eq_one_iff]
  exact ⟨⟨default, fun k _ ↦ by simp⟩, fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim a default)⟩

@[simp]
lemma pend_one : pend 1 = 1 := by
  rw [pend_def, Fintype.card_eq_one_iff]
  refine ⟨⟨default, fun k hk ↦ ?_⟩, fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim a default)⟩
  rw [Nat.Partition.partition_one_parts default, Multiset.count_singleton]
  split_ifs with hk1
  · subst hk1; exact absurd hk (by decide)
  · exact zero_ne_one

end PartitionDefs

/-! ### Generating Power Series for POND and PEND Partitions -/

section GeneratingSeriesDefs

/-- Ordinary generating series `∑_{n ≥ 0} pond n X^n` in `R⟦X⟧`. -/
noncomputable def pondSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pond n : R)

lemma pondSeries_def (R : Type*) [Semiring R] :
    pondSeries R = PowerSeries.mk fun n ↦ (pond n : R) :=
  rfl

@[simp, grind =]
lemma coeff_pondSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (pondSeries R) = (pond n : R) :=
  coeff_mk n _

@[simp]
lemma constantCoeff_pondSeries (R : Type*) [Semiring R] :
    constantCoeff (pondSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pondSeries, pond_zero, Nat.cast_one]

@[simp]
lemma map_pondSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (pondSeries R) = pondSeries S := by
  ext n; simp

/-- Ordinary generating series `∑_{n ≥ 0} pend n X^n` in `R⟦X⟧`. -/
noncomputable def pendSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pend n : R)

lemma pendSeries_def (R : Type*) [Semiring R] :
    pendSeries R = PowerSeries.mk fun n ↦ (pend n : R) :=
  rfl

@[simp, grind =]
lemma coeff_pendSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (pendSeries R) = (pend n : R) :=
  coeff_mk n _

@[simp]
lemma constantCoeff_pendSeries (R : Type*) [Semiring R] :
    constantCoeff (pendSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pendSeries, pend_zero, Nat.cast_one]

@[simp]
lemma map_pendSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (pendSeries R) = pendSeries S := by
  ext n; simp

private def pondChar (R : Type*) [Semiring R] (i c : ℕ) : R :=
  if Odd i ∧ c = 1 then 0 else 1

private def pendChar (R : Type*) [Semiring R] (i c : ℕ) : R :=
  if Even i ∧ c = 1 then 0 else 1

private lemma prod_pondChar_eq_ite {R : Type*} [CommSemiring R] {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (pondChar R) = if IsPondPartition p then (1 : R) else 0 := by
  classical
  by_cases hp : IsPondPartition p
  · simp only [hp, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h : Odd i ∧ p.parts.count i = 1
    · exact absurd h.2 (hp i h.1)
    · simp [Multiset.toFinsupp_apply, pondChar, h]
  · simp only [hp, ↓reduceIte]
    simp only [isPondPartition_iff, not_forall, not_ne_iff] at hp
    obtain ⟨k, hk_odd, hk_cnt⟩ := hp
    refine Finset.prod_eq_zero (i := k) ?_ ?_
    · rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
      omega
    · simp [Multiset.toFinsupp_apply, pondChar, hk_odd, hk_cnt]

private lemma prod_pendChar_eq_ite {R : Type*} [CommSemiring R] {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (pendChar R) = if IsPendPartition p then (1 : R) else 0 := by
  classical
  by_cases hp : IsPendPartition p
  · simp only [hp, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h : Even i ∧ p.parts.count i = 1
    · exact absurd h.2 (hp i h.1)
    · simp [Multiset.toFinsupp_apply, pendChar, h]
  · simp only [hp, ↓reduceIte]
    simp only [isPendPartition_iff, not_forall, not_ne_iff] at hp
    obtain ⟨k, hk_even, hk_cnt⟩ := hp
    refine Finset.prod_eq_zero (i := k) ?_ ?_
    · rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
      omega
    · simp [Multiset.toFinsupp_apply, pendChar, hk_even, hk_cnt]

/-- `pondSeries R` equals `Nat.Partition.genFun` for the odd-multiplicity-not-one character. -/
theorem pondSeries_eq_genFun (R : Type*) [CommSemiring R] :
    pondSeries R = Nat.Partition.genFun (fun i c ↦ if Odd i ∧ c = 1 then (0 : R) else 1) := by
  ext n
  rw [coeff_pondSeries, Nat.Partition.coeff_genFun, pond_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← prod_pondChar_eq_ite (R := R) p]
  rfl

/-- `pendSeries R` equals `Nat.Partition.genFun` for the even-multiplicity-not-one character. -/
theorem pendSeries_eq_genFun (R : Type*) [CommSemiring R] :
    pendSeries R = Nat.Partition.genFun (fun i c ↦ if Even i ∧ c = 1 then (0 : R) else 1) := by
  ext n
  rw [coeff_pendSeries, Nat.Partition.coeff_genFun, pend_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← prod_pendChar_eq_ite (R := R) p]
  rfl

end GeneratingSeriesDefs

/-! ### Formal $q$-Pochhammer Products $f_r = (X^r; X^r)_\infty$ and Inverses -/

section FSeriesDefs

/-- Formal $q$-Pochhammer product $f_r := (X^r; X^r)_\infty = \prod_{n \ge 1} (1 - X^{rn})$ in
`R⟦X⟧`, defined as `expand r hr (pentagonalSeries R)`. -/
noncomputable def fSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0 := by omega) : R⟦X⟧ :=
  expand r hr (pentagonalSeries R)

lemma fSeries_def (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    fSeries R r hr = expand r hr (pentagonalSeries R) :=
  rfl

@[simp]
lemma constantCoeff_fSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    constantCoeff (fSeries R r hr) = 1 := by
  rw [fSeries_def, ← coeff_zero_eq_constantCoeff_apply]
  simp

/-- Every `fSeries R r hr` is a unit in `R⟦X⟧`. -/
theorem isUnit_fSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    IsUnit (fSeries R r hr) :=
  isUnit_expand_pentagonalSeries R hr

/-- Multiplicative inverse $f_r^{-1}$ of `fSeries R r hr` in `R⟦X⟧` over any commutative ring `R`.
-/
noncomputable def invFSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0 := by omega) :
    R⟦X⟧ :=
  PowerSeries.invOfUnit (fSeries R r hr) 1

lemma invFSeries_def (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    invFSeries R r hr = PowerSeries.invOfUnit (fSeries R r hr) 1 :=
  rfl

@[simp]
lemma constantCoeff_invFSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    constantCoeff (invFSeries R r hr) = 1 := by
  rw [invFSeries_def, constantCoeff_invOfUnit]; simp

/-- Every `invFSeries R r hr` is a unit in `R⟦X⟧`. -/
theorem isUnit_invFSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    IsUnit (invFSeries R r hr) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_invFSeries]; exact isUnit_one

@[simp]
lemma fSeries_mul_invFSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    fSeries R r hr * invFSeries R r hr = 1 :=
  PowerSeries.mul_invOfUnit (fSeries R r hr) 1 (by simp)

@[simp]
lemma invFSeries_mul_fSeries (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    invFSeries R r hr * fSeries R r hr = 1 :=
  PowerSeries.invOfUnit_mul (fSeries R r hr) 1 (by simp)

lemma invFSeries_eq_ringInverse (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    invFSeries R r hr = Ring.inverse (fSeries R r hr) := by
  have hu : IsUnit (fSeries R r hr) := isUnit_fSeries R r hr
  calc invFSeries R r hr
      = invFSeries R r hr * (fSeries R r hr * Ring.inverse (fSeries R r hr)) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (invFSeries R r hr * fSeries R r hr) * Ring.inverse (fSeries R r hr) :=
        (mul_assoc _ _ _).symm
    _ = Ring.inverse (fSeries R r hr) := by rw [invFSeries_mul_fSeries, one_mul]

@[simp]
lemma invFSeries_eq_inv (K : Type*) [Field K] (r : ℕ) (hr : r ≠ 0) :
    invFSeries K r hr = (fSeries K r hr)⁻¹ :=
  PowerSeries.invOfUnit_eq' (fSeries K r hr) 1 (by simp)

/-- Infinite product expansion $f_r = \prod_{n \ge 0} (1 - X^{r(n+1)})$ in
`PowerSeries.WithPiTopology`. -/
theorem fSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) (hr : r ≠ 0) :
    fSeries R r hr = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (r * (n + 1))) :=
  expand_pentagonalSeries_eq_tprod hr

/-- Parity splitting $f_r = \left(\prod_{n \ge 0} (1 - X^{r(2n+1)})\right) f_{2r}$. -/
theorem fSeries_eq_tprod_odd_mul_two_mul (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (hr : r ≠ 0) :
    fSeries R r hr =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (r * (2 * n + 1)))) *
        fSeries R (2 * r) (mul_ne_zero (by decide) hr) := by
  have h := congrArg (expand r hr) (tprod_one_sub_odd_mul_expand_two (R := R))
  have hm : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
  rw [map_mul, expand_tprod hm r hr] at h
  rw [fSeries_def, ← h]; congr 1
  · congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
  · rw [fSeries_def]; ext d
    by_cases hd : 2 * r ∣ d
    · obtain ⟨k, rfl⟩ := hd
      rw [coeff_expand_mul (2 * r) (mul_ne_zero (by decide) hr) _ k,
        show 2 * r * k = r * (2 * k) by ring,
        coeff_expand_mul r hr _ (2 * k), coeff_expand_mul 2 (NeZero.ne 2) _ k]
    · rw [coeff_expand_of_not_dvd (2 * r) (mul_ne_zero (by decide) hr) _ hd]
      by_cases hdr : r ∣ d
      · obtain ⟨k, rfl⟩ := hdr
        rw [coeff_expand_mul r hr _ k]
        exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨m, hm'⟩ ↦ hd ⟨m, by rw [hm']; ring⟩
      · exact coeff_expand_of_not_dvd r hr _ hdr

@[simp]
lemma map_fSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ) (hr : r ≠ 0) :
    PowerSeries.map φ (fSeries R r hr) = fSeries S r hr := by
  ext n
  rw [coeff_map, fSeries_def, fSeries_def]
  by_cases hn : r ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul r hr _ k, coeff_expand_mul r hr _ k]
    by_cases hk : k ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hk
      rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
    · rw [coeff_pentagonalSeries_eq_zero R hk, coeff_pentagonalSeries_eq_zero S hk, map_zero]
  · rw [coeff_expand_of_not_dvd r hr _ hn, coeff_expand_of_not_dvd r hr _ hn, map_zero]

@[simp]
lemma map_invFSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ) (hr : r ≠ 0) :
    PowerSeries.map φ (invFSeries R r hr) = invFSeries S r hr := by
  have h1 : fSeries S r hr * PowerSeries.map φ (invFSeries R r hr) = 1 := by
    rw [← map_fSeries φ r hr, ← map_mul, fSeries_mul_invFSeries, map_one]
  calc PowerSeries.map φ (invFSeries R r hr)
      = invFSeries S r hr * (fSeries S r hr * PowerSeries.map φ (invFSeries R r hr)) := by
        rw [← mul_assoc, invFSeries_mul_fSeries, one_mul]
    _ = invFSeries S r hr := by rw [h1, mul_one]

lemma expand_fSeries (R : Type*) [CommRing R] {m r : ℕ} (hm : m ≠ 0) (hr : r ≠ 0) :
    expand m hm (fSeries R r hr) = fSeries R (m * r) (mul_ne_zero hm hr) := by
  ext d
  by_cases hd : m * r ∣ d
  · obtain ⟨k, rfl⟩ := hd
    rw [fSeries_def, fSeries_def, coeff_expand_mul (m * r) (mul_ne_zero hm hr) _ k,
      show m * r * k = m * (r * k) by ring,
      coeff_expand_mul m hm _ (r * k), coeff_expand_mul r hr _ k]
  · rw [fSeries_def, fSeries_def, coeff_expand_of_not_dvd (m * r) (mul_ne_zero hm hr) _ hd]
    by_cases hdm : m ∣ d
    · obtain ⟨k, rfl⟩ := hdm
      rw [coeff_expand_mul m hm _ k]
      exact coeff_expand_of_not_dvd r hr _ fun ⟨j, hj⟩ ↦ hd ⟨j, by rw [hj]; ring⟩
    · exact coeff_expand_of_not_dvd m hm _ hdm

lemma expand_invFSeries (R : Type*) [CommRing R] {m r : ℕ} (hm : m ≠ 0) (hr : r ≠ 0) :
    expand m hm (invFSeries R r hr) = invFSeries R (m * r) (mul_ne_zero hm hr) := by
  have h1 : fSeries R (m * r) (mul_ne_zero hm hr) * expand m hm (invFSeries R r hr) = 1 := by
    rw [← expand_fSeries R hm hr, ← map_mul, fSeries_mul_invFSeries, map_one]
  calc expand m hm (invFSeries R r hr)
      = invFSeries R (m * r) (mul_ne_zero hm hr) *
          (fSeries R (m * r) (mul_ne_zero hm hr) * expand m hm (invFSeries R r hr)) := by
        rw [← mul_assoc, invFSeries_mul_fSeries, one_mul]
    _ = invFSeries R (m * r) (mul_ne_zero hm hr) := by rw [h1, mul_one]

lemma expand_rescale (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (a : R) (f : R⟦X⟧) :
    expand m hm (rescale (a ^ m) f) = rescale a (expand m hm f) := by
  ext d
  by_cases hd : m ∣ d
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_expand_mul m hm (rescale (a ^ m) f) k, coeff_rescale f (a ^ m) k,
      coeff_rescale (expand m hm f) a (m * k),
      coeff_expand_mul m hm f k, ← pow_mul]
  · rw [coeff_expand_of_not_dvd m hm _ hd, coeff_rescale, coeff_expand_of_not_dvd m hm _ hd,
      mul_zero]

lemma rescale_even_fSeries (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) (heven : Even r) :
    rescale (-1 : R) (fSeries R r hr) = fSeries R r hr := by
  ext d
  rw [coeff_rescale, fSeries_def]
  by_cases hd : r ∣ d
  · obtain ⟨k, rfl⟩ := hd
    have hev : Even (r * k) := heven.mul_right k
    rw [hev.neg_one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd r hr _ hd, mul_zero]

lemma rescale_even_invFSeries (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) (heven : Even r) :
    rescale (-1 : R) (invFSeries R r hr) = invFSeries R r hr := by
  have h1 : fSeries R r hr * rescale (-1 : R) (invFSeries R r hr) = 1 := by
    nth_rw 1 [← rescale_even_fSeries R hr heven]
    rw [← map_mul, fSeries_mul_invFSeries, map_one]
  calc rescale (-1 : R) (invFSeries R r hr)
      = invFSeries R r hr * (fSeries R r hr * rescale (-1 : R) (invFSeries R r hr)) := by
        rw [← mul_assoc, invFSeries_mul_fSeries, one_mul]
    _ = invFSeries R r hr := by rw [h1, mul_one]

lemma rescale_neg_one_fSeries_one_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (fSeries R 1) * fSeries R 1 * fSeries R 4 = fSeries R 2 ^ 3 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 : rescale (-1 : R) (fSeries R 1) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 2 := by
    rw [fSeries_def, expand_one]
    exact (tprod_one_add_odd_mul_expand_two (R := R)).symm
  have h2 : fSeries R 1 = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 2 := by
    rw [fSeries_def, expand_one]
    exact (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have h3 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 4 = fSeries R 2 := by
    rw [tprod_one_add_odd_mul_tprod_one_sub_odd]
    exact tprod_one_sub_four_add_two_mul_expand_four (R := R)
  calc rescale (-1 : R) (fSeries R 1) * fSeries R 1 * fSeries R 4
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 4) * fSeries R 2 ^ 2 := by
        rw [h1, h2]; ring
    _ = fSeries R 2 ^ 3 := by rw [h3]; ring

private lemma fSeries_congr (R : Type*) [CommRing R] {a b : ℕ} (h : a = b) (ha : a ≠ 0)
    (hb : b ≠ 0) : fSeries R a ha = fSeries R b hb := by
  subst h; rfl

lemma rescale_neg_one_fSeries_odd (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) (hodd : Odd r) :
    rescale (-1 : R) (fSeries R r hr) =
      fSeries R (2 * r) (mul_ne_zero (by decide) hr) ^ 3 * invFSeries R r hr *
        invFSeries R (4 * r) (mul_ne_zero (by decide) hr) := by
  have hexp := congrArg (expand r hr) (rescale_neg_one_fSeries_one_mul R)
  rw [map_mul, map_mul, map_pow,
    show rescale (-1 : R) (fSeries R 1) = rescale ((-1 : R) ^ r) (fSeries R 1) by
      rw [hodd.neg_one_pow],
    expand_rescale R hr (-1 : R),
    expand_fSeries R hr one_ne_zero, expand_fSeries R hr (by decide),
    expand_fSeries R hr (by decide),
    fSeries_congr R (mul_one r) (mul_ne_zero hr one_ne_zero) hr,
    fSeries_congr R (mul_comm r 2) (mul_ne_zero hr (by decide)) (mul_ne_zero (by decide) hr),
    fSeries_congr R (mul_comm r 4) (mul_ne_zero hr (by decide))
      (mul_ne_zero (by decide) hr)] at hexp
  set A := rescale (-1 : R) (fSeries R r hr)
  set F1 := fSeries R r hr
  set I1 := invFSeries R r hr
  set F4 := fSeries R (4 * r) (mul_ne_zero (by decide) hr)
  set I4 := invFSeries R (4 * r) (mul_ne_zero (by decide) hr)
  have hi1 : F1 * I1 = 1 := fSeries_mul_invFSeries R r hr
  have hi4 : F4 * I4 = 1 := fSeries_mul_invFSeries R (4 * r) (mul_ne_zero (by decide) hr)
  calc A = A * (F1 * I1) * (F4 * I4) := by rw [hi1, hi4, mul_one, mul_one]
    _ = (A * F1 * F4) * I1 * I4 := by ring
    _ = fSeries R (2 * r) (mul_ne_zero (by decide) hr) ^ 3 * I1 * I4 := by rw [hexp]

lemma rescale_neg_one_invFSeries_odd (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) (hodd : Odd r) :
    rescale (-1 : R) (invFSeries R r hr) =
      fSeries R r hr * fSeries R (4 * r) (mul_ne_zero (by decide) hr) *
        invFSeries R (2 * r) (mul_ne_zero (by decide) hr) ^ 3 := by
  have hexp := congrArg (expand r hr) (rescale_neg_one_fSeries_one_mul R)
  rw [map_mul, map_mul, map_pow,
    show rescale (-1 : R) (fSeries R 1) = rescale ((-1 : R) ^ r) (fSeries R 1) by
      rw [hodd.neg_one_pow],
    expand_rescale R hr (-1 : R),
    expand_fSeries R hr one_ne_zero, expand_fSeries R hr (by decide),
    expand_fSeries R hr (by decide),
    fSeries_congr R (mul_one r) (mul_ne_zero hr one_ne_zero) hr,
    fSeries_congr R (mul_comm r 2) (mul_ne_zero hr (by decide)) (mul_ne_zero (by decide) hr),
    fSeries_congr R (mul_comm r 4) (mul_ne_zero hr (by decide))
      (mul_ne_zero (by decide) hr)] at hexp
  have hres_inv : rescale (-1 : R) (fSeries R r hr) * rescale (-1 : R) (invFSeries R r hr) = 1 := by
    rw [← map_mul, fSeries_mul_invFSeries, map_one]
  set A := rescale (-1 : R) (fSeries R r hr)
  set B := rescale (-1 : R) (invFSeries R r hr)
  set F1 := fSeries R r hr
  set F2 := fSeries R (2 * r) (mul_ne_zero (by decide) hr)
  set I2 := invFSeries R (2 * r) (mul_ne_zero (by decide) hr)
  set F4 := fSeries R (4 * r) (mul_ne_zero (by decide) hr)
  have hi2 : F2 ^ 3 * I2 ^ 3 = 1 := by
    rw [← mul_pow, fSeries_mul_invFSeries, one_pow]
  calc B = B * (F2 ^ 3 * I2 ^ 3) := by rw [hi2, mul_one]
    _ = B * ((A * F1 * F4) * I2 ^ 3) := by rw [hexp]
    _ = (A * B) * (F1 * F4 * I2 ^ 3) := by ring
    _ = F1 * F4 * I2 ^ 3 := by rw [hres_inv, one_mul]

end FSeriesDefs

/-! ### Binomial Divisibility Congruence -/

section BinomialDivisibility

private lemma prime_pow_dvd_choose_mul_pow {p j r : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hr1 : 1 ≤ r) :
    p ^ j ∣ Nat.choose (p ^ (j - 1)) r * p ^ r := by
  have hp2 : 2 ≤ p := hp.two_le
  set v := r.factorization p
  set u := ordCompl[p] r
  have hr0 : r ≠ 0 := by omega
  have hru : p ^ v * u = r := Nat.ordProj_mul_ordCompl_eq_self r p
  have hcop : Nat.Coprime p u := Nat.coprime_ordCompl hp hr0
  have hv_lt_pow : v < p ^ v := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp2 v)
  have hvr : v + 1 ≤ r := by
    have hpv_le : p ^ v ≤ r := by
      rw [← hru]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Nat.ordCompl_pos p hr0).ne')
    omega
  by_cases hvj : j - 1 ≤ v
  · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
  · push Not at hvj
    have hmul : r * Nat.choose (p ^ (j - 1)) r =
        p ^ (j - 1) * Nat.choose (p ^ (j - 1) - 1) (r - 1) := by
      have h1 : p ^ (j - 1) = (p ^ (j - 1) - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm
      have h2 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
      rw [mul_comm r, h1, h2]
      exact (Nat.add_one_mul_choose_eq (p ^ (j - 1) - 1) (r - 1)).symm
    have hdvd1 : p ^ (j - 1) ∣ (p ^ v * u) * Nat.choose (p ^ (j - 1)) r := by
      rw [hru, hmul]; exact dvd_mul_right _ _
    have hpj_split : p ^ (j - 1) = p ^ v * p ^ (j - 1 - v) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    conv_lhs at hdvd1 => rw [hpj_split]
    rw [mul_assoc] at hdvd1
    have hdvd2 : p ^ (j - 1 - v) ∣ u * Nat.choose (p ^ (j - 1)) r :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hdvd1
    have hdvd3 : p ^ (j - 1 - v) ∣ Nat.choose (p ^ (j - 1)) r :=
      (hcop.pow_left (j - 1 - v)).dvd_of_dvd_mul_left hdvd2
    have hdvd4 : p ^ (j - 1 - v) * p ^ r ∣ Nat.choose (p ^ (j - 1)) r * p ^ r :=
      mul_dvd_mul_right hdvd3 (p ^ r)
    rw [← pow_add] at hdvd4
    exact (pow_dvd_pow p (by omega)).trans hdvd4

private lemma pow_prime_pow_sub_pow_dvd {A : Type*} [CommRing A] {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) {a b : A} (hab : (p : A) ∣ a - b) :
    (p ^ j : A) ∣ a ^ (p ^ (j - 1)) - b ^ (p ^ (j - 1)) := by
  obtain ⟨c, hc⟩ := hab
  have ha : a = b + (p : A) * c := by linear_combination hc
  rw [ha, add_pow]
  set N := p ^ (j - 1)
  have hN : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
  rw [← Finset.add_sum_erase _ _ hN, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, add_sub_cancel_left]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hm_mem := Finset.mem_erase.mp hm
  have hm_lt : m < N := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem.2)
    omega
  have hr_pos : 1 ≤ N - m := by omega
  have hdvd : (p ^ j : A) ∣ ((Nat.choose N (N - m) * p ^ (N - m) : ℕ) : A) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast (prime_pow_dvd_choose_mul_pow hp hj hr_pos)
  have hchoose : Nat.choose N (N - m) = Nat.choose N m := Nat.choose_symm (by omega)
  have hterm : ((Nat.choose N (N - m) * p ^ (N - m) : ℕ) : A) * (b ^ m * c ^ (N - m)) =
      b ^ m * ((p : A) * c) ^ (N - m) * (Nat.choose N m : A) := by
    rw [hchoose]; push_cast; rw [mul_pow]; ring
  rw [← hterm]
  exact dvd_mul_of_dvd_left hdvd _

private lemma one_sub_pow_prime_sub_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) (q : A) :
    (p : A) ∣ (1 - q) ^ p - (1 - q ^ p) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨-q + q ^ 2, ?_⟩
    push_cast
    ring
  · rw [sub_eq_neg_add (1 : A) q, add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
    have hp_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hp.ne_zero, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hp_mem]
    simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_pow, Nat.cast_one, mul_one,
      Nat.choose_self, Nat.sub_self, hodd.neg_pow]
    rw [show 1 + (-q ^ p + ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase p,
        (-q) ^ x * (Nat.choose p x : A)) - (1 - q ^ p) =
      ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase p,
        (-q) ^ x * (Nat.choose p x : A) by ring]
    refine Finset.dvd_sum fun r hr ↦ ?_
    have hr1 := Finset.mem_erase.mp hr
    have hr2 := Finset.mem_erase.mp hr1.2
    have hr_lt : r < p := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr2.2)
      omega
    have hdvd : (p : A) ∣ (Nat.choose p r : A) :=
      Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp hr2.1 hr_lt)
    exact dvd_mul_of_dvd_right hdvd _

private lemma dvd_prod_sub_prod_aux {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    {f g : ι → A} {d : A} (h : ∀ r ∈ s, d ∣ f r - g r) :
    d ∣ (∏ r ∈ s, f r) - ∏ r ∈ s, g r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * (∏ r ∈ t, f r) - g a * (∏ r ∈ t, g r) =
        (f a - g a) * (∏ r ∈ t, f r) + g a * ((∏ r ∈ t, f r) - ∏ r ∈ t, g r) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a t)) _)
      (dvd_mul_of_dvd_right (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr)) _)

private lemma coeff_fSeries_pow_eq_coeff_finprod {m : ℕ} (hm : 1 ≤ m) (e d : ℕ) :
    coeff d (fSeries ℤ m (by omega) ^ e) =
      coeff d ((∏ i ∈ Finset.range (d + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) ^ e) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      fSeries ℤ m (by omega) - ∏ i ∈ Finset.range (d + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) := by
    rw [fSeries_eq_tprod ℤ m (by omega), X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero]
    have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (R := ℤ) (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))
      (fun n ↦ Finset.range (n + 1)) fun n i hi ↦ by
        rw [sub_sub_cancel_left]
        refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
        have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        have hmul : n + 1 ≤ m * (i + 1) := by nlinarith
        exact hmul
    rw [hprod.tprod_eq, coeff_mk]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (R := ℤ)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))
      (Finset.range_mono (by omega : k + 1 ≤ d + 1)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    rw [sub_sub_cancel_left]
    refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
    nlinarith
  have hdvd : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      fSeries ℤ m (by omega) ^ e -
        (∏ i ∈ Finset.range (d + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) ^ e :=
    dvd_trans h1 (sub_dvd_pow_sub_pow _ _ e)
  have hc := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at hc

/-- Binomial-coefficient divisibility congruence:
for every prime $p$ and all $j, k, m \ge 1$, $f_m^{p^j k} \equiv f_{pm}^{p^{j-1} k} \pmod{p^j}$
coefficientwise in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem binthm_divisibility {p j k m : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (n : ℕ) :
    coeff n (fSeries ℤ m (by omega) ^ (p ^ j * k)) ≡
      coeff n (fSeries ℤ (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^ (p ^ (j - 1) * k))
        [ZMOD (p ^ j : ℤ)] := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
  have hpm1 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr hpm0
  have hdvd_k1 : ((p ^ j : ℕ) : ℤ⟦X⟧) ∣
      (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) ^ (p ^ j) -
        (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (p * m * (i + 1)))) ^ (p ^ (j - 1)) := by
    have hj_split : p ^ j = p * p ^ (j - 1) := by
      have : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [this, pow_succ']
    have hlhs_eq :
        (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) ^ (p ^ j) =
          ∏ i ∈ Finset.range (n + 1),
            ((1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) ^ p) ^ (p ^ (j - 1)) := by
      rw [hj_split, pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
    have hrhs_eq :
        (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (p * m * (i + 1)))) ^ (p ^ (j - 1)) =
          ∏ i ∈ Finset.range (n + 1),
            (1 - (X : ℤ⟦X⟧) ^ (p * m * (i + 1))) ^ (p ^ (j - 1)) :=
      (Finset.prod_pow _ _ _).symm
    rw [hlhs_eq, hrhs_eq]
    refine dvd_prod_sub_prod_aux (A := ℤ⟦X⟧) (Finset.range (n + 1)) fun i _ ↦ ?_
    have hstep := pow_prime_pow_sub_pow_dvd (A := ℤ⟦X⟧) hp hj
      (one_sub_pow_prime_sub_dvd (A := ℤ⟦X⟧) hp ((X : ℤ⟦X⟧) ^ (m * (i + 1))))
    have hpow_eq : ((X : ℤ⟦X⟧) ^ (m * (i + 1))) ^ p = (X : ℤ⟦X⟧) ^ (p * m * (i + 1)) := by
      rw [← pow_mul]; congr 1; ring
    have hcast : ((p ^ j : ℕ) : ℤ⟦X⟧) = (p : ℤ⟦X⟧) ^ j := by push_cast; rfl
    rwa [hpow_eq, ← hcast] at hstep
  have hdvd_k : ((p ^ j : ℕ) : ℤ⟦X⟧) ∣
      ((∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) ^ (p ^ j)) ^ (k' + 1) -
        ((∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (p * m * (i + 1)))) ^ (p ^ (j - 1))) ^
          (k' + 1) :=
    dvd_trans hdvd_k1 (sub_dvd_pow_sub_pow _ _ (k' + 1))
  rw [← pow_mul, ← pow_mul] at hdvd_k
  obtain ⟨Q, hQ⟩ := hdvd_k
  have hc := congrArg (coeff n) hQ
  rw [map_sub, ← coeff_fSeries_pow_eq_coeff_finprod hm (p ^ j * (k' + 1)) n,
    ← coeff_fSeries_pow_eq_coeff_finprod hpm1 (p ^ (j - 1) * (k' + 1)) n] at hc
  have hcast_eq : ((p ^ j : ℕ) : ℤ⟦X⟧) = C ((p ^ j : ℕ) : ℤ) := by
    rw [map_natCast]
  rw [hcast_eq, coeff_C_mul] at hc
  rw [Int.modEq_iff_dvd]
  push_cast at hc ⊢
  exact ⟨-coeff n Q, by linarith⟩

/-- In `(ZMod (p ^ j))⟦X⟧`, $f_m^{p^j k} = f_{pm}^{p^{j-1} k}$ for $p$ prime and $j, k, m \ge 1$. -/
theorem fSeries_pow_eq_in_zmod {p j k m : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm : 1 ≤ m) :
    fSeries (ZMod (p ^ j)) m (by omega) ^ (p ^ j * k) =
      fSeries (ZMod (p ^ j)) (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^ (p ^ (j - 1) * k) := by
  ext n
  have h1 : coeff n (fSeries (ZMod (p ^ j)) m (by omega) ^ (p ^ j * k)) =
      ((coeff n (fSeries ℤ m (by omega) ^ (p ^ j * k)) : ℤ) : ZMod (p ^ j)) := by
    have hm1 := congrArg (coeff n)
      (by rw [map_pow, map_fSeries] :
        PowerSeries.map (Int.castRingHom (ZMod (p ^ j))) (fSeries ℤ m (by omega) ^ (p ^ j * k)) =
          fSeries (ZMod (p ^ j)) m (by omega) ^ (p ^ j * k))
    rw [coeff_map] at hm1
    exact hm1.symm
  have h2 : coeff n (fSeries (ZMod (p ^ j)) (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^
        (p ^ (j - 1) * k)) =
      ((coeff n (fSeries ℤ (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^
        (p ^ (j - 1) * k)) : ℤ) : ZMod (p ^ j)) := by
    have hm2 := congrArg (coeff n)
      (by rw [map_pow, map_fSeries] :
        PowerSeries.map (Int.castRingHom (ZMod (p ^ j)))
            (fSeries ℤ (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^ (p ^ (j - 1) * k)) =
          fSeries (ZMod (p ^ j)) (p * m) (mul_ne_zero hp.ne_zero (by omega)) ^
            (p ^ (j - 1) * k))
    rw [coeff_map] at hm2
    exact hm2.symm
  rw [h1, h2]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (binthm_divisibility hp hj hk hm n)

/-- Modulo `3`, $f_{3m} = f_m^3$ in `(ZMod 3)⟦X⟧` for every $m \ge 1$. -/
theorem fSeries_three_mul_zmod3 {m : ℕ} (hm : 1 ≤ m) :
    fSeries (ZMod 3) (3 * m) (by omega) = fSeries (ZMod 3) m (by omega) ^ 3 := by
  have h := fSeries_pow_eq_in_zmod (p := 3) (j := 1) (k := 1) (m := m)
    Nat.prime_three le_rfl le_rfl hm
  simpa using h.symm

/-- Modulo `3`, $f_{3m}^{-1} = (f_m^{-1})^3$ in `(ZMod 3)⟦X⟧` for every $m \ge 1$. -/
theorem invFSeries_three_mul_zmod3 {m : ℕ} (hm : 1 ≤ m) :
    invFSeries (ZMod 3) (3 * m) (by omega) = invFSeries (ZMod 3) m (by omega) ^ 3 := by
  have hm0 : m ≠ 0 := by omega
  have h3m0 : 3 * m ≠ 0 := by omega
  have h1 : fSeries (ZMod 3) m hm0 ^ 3 * invFSeries (ZMod 3) m hm0 ^ 3 = 1 := by
    rw [← mul_pow, fSeries_mul_invFSeries, one_pow]
  calc invFSeries (ZMod 3) (3 * m) h3m0
      = invFSeries (ZMod 3) (3 * m) h3m0 *
          (fSeries (ZMod 3) m hm0 ^ 3 * invFSeries (ZMod 3) m hm0 ^ 3) := by
        rw [h1, mul_one]
    _ = (invFSeries (ZMod 3) (3 * m) h3m0 * fSeries (ZMod 3) (3 * m) h3m0) *
          invFSeries (ZMod 3) m hm0 ^ 3 := by
        rw [fSeries_three_mul_zmod3 hm]; ring
    _ = invFSeries (ZMod 3) m hm0 ^ 3 := by rw [invFSeries_mul_fSeries, one_mul]

end BinomialDivisibility

end Papers.arxiv_2308_09999
