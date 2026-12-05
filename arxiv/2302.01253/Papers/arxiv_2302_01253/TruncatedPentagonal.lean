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

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2302_01253.Defs

import PaperLib.NumberTheory.QSeries.Lebesgue
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Pentagonal Number Theorems and Euler's First $q$-Exponential Theorem

This module formalizes, under standard Lean axioms, the Andrews--Merca and Xia--Zhao truncated
pentagonal series and tail identities, Euler's first $q$-exponential theorem, and the truncated
pentagonal quotient expansions used in Cristina Ballantine and Mircea Merca,
"$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`).

## Main declarations

- **Truncated pentagonal sums and combinatorial series**: `truncAMSeries`, `truncXZSeries`,
  `mkSeries`, `pTildeSeries`, with coefficient-extraction and ring-homomorphism APIs
  (`coeff_mul_truncAMSeries`, `coeff_mul_expand_truncAMSeries`, `coeff_mul_truncXZSeries`,
  `coeff_mul_expand_truncXZSeries`, `mCount_zero`, `pTildeCount_zero`).
- **Formal power-series convergence helpers**: `coeff_mul_X_pow_eq_extendZero`,
  `coeff_eq_of_X_pow_dvd_sub`, `summable_of_X_pow_dvd`, `X_pow_dvd_tsum_sub`,
  `tsum_pow_mul_one_sub`, `constantCoeff_qPochhammer_X`, `constantCoeff_tprod_tail`.
- **Telescoping tail identities**: `amTailSeries`, `xzTailSeries`, `xzTailSeries_zero`,
  `xzTailSeries_pred_sub_amTailSeries`, `amTailSeries_add_xzTailSeries`,
  `xzTailSeries_eq_truncXZSeries_sub`, `amTailSeries_eq_truncAMSeries_sub`,
  `xzTailSeries_eq_amTailSeries_add`.
- **Euler's first $q$-exponential theorem and truncated quotients**:
  `invOfUnit_tprod_one_sub_mul_pow`, `partitionSeries_mul_amTailSeries_eq_tsum_qBinom`,
  `partitionSeries_mul_xzTailSeries_eq_tsum`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 362–375: `mkSeries`, `pTildeSeries`, `mCount_zero`, `pTildeCount_zero`.
- Lines 688–695 (`\label{eq:9}`): `truncAMSeries`, `amTailSeries`,
  `amTailSeries_eq_truncAMSeries_sub`, `invOfUnit_tprod_one_sub_mul_pow`,
  `partitionSeries_mul_amTailSeries_eq_tsum_qBinom`.
- Lines 732–738 (`\label{TPNTa}`): `truncXZSeries`, `xzTailSeries`,
  `xzTailSeries_eq_truncXZSeries_sub`, `partitionSeries_mul_xzTailSeries_eq_tsum`.

## Formalization notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Truncated Pentagonal Sums and Combinatorial Generating Series -/

/-- Andrews--Merca truncated pentagonal sum
$\sum_{j = -(k - 1)}^k (-1)^j X^{j(3j-1)/2} \in R\llbracket X \rrbracket$. -/
noncomputable def truncAMSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) k, j.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal j

theorem truncAMSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    truncAMSeries R k =
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) k, j.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal j :=
  by rfl

@[simp] theorem truncAMSeries_zero (R : Type*) [CommRing R] : truncAMSeries R 0 = 0 := by
  rw [truncAMSeries_def]
  have h : Finset.Icc (-(((0 : ℕ) : ℤ) - 1)) ((0 : ℕ) : ℤ) = ∅ := by decide
  rw [h, Finset.sum_empty]

@[simp] theorem truncAMSeries_one (R : Type*) [CommRing R] :
    truncAMSeries R 1 = 1 - (PowerSeries.X : R⟦X⟧) := by
  rw [truncAMSeries_def]
  have hIcc : Finset.Icc (-(((1 : ℕ) : ℤ) - 1)) ((1 : ℕ) : ℤ) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [pentagonal_def, sub_eq_add_neg]

@[simp] theorem map_truncAMSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (truncAMSeries R k) = truncAMSeries S k := by
  rw [truncAMSeries_def, truncAMSeries_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul, map_pow, PowerSeries.map_X, ← Units.smul_def]

@[simp] theorem constantCoeff_truncAMSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (truncAMSeries R k).constantCoeff = 1 := by
  rw [truncAMSeries_def, map_sum, Finset.sum_eq_single (0 : ℤ)]
  · simp [pentagonal_def]
  · intro j _ hj0
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_pow, PowerSeries.constantCoeff_X]
    have hp : pentagonal j ≠ 0 := fun h0 ↦
      hj0 (pentagonal_injective (h0.trans (by simp [pentagonal_def])))
    simp [hp]
  · intro h0; exfalso; apply h0; simp only [Finset.mem_Icc]; omega

/-- Xia--Zhao symmetric truncated pentagonal sum
$\sum_{j = -k}^k (-1)^j X^{j(3j-1)/2} \in R\llbracket X \rrbracket$. -/
noncomputable def truncXZSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.Icc (-(k : ℤ)) k, j.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal j

theorem truncXZSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    truncXZSeries R k =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, j.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal j := by
  rfl

@[simp] theorem truncXZSeries_zero (R : Type*) [CommRing R] : truncXZSeries R 0 = 1 := by
  rw [truncXZSeries_def]; simp [pentagonal_def]

@[simp] theorem map_truncXZSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (truncXZSeries R k) = truncXZSeries S k := by
  rw [truncXZSeries_def, truncXZSeries_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul, map_pow, PowerSeries.map_X, ← Units.smul_def]

@[simp] theorem constantCoeff_truncXZSeries (R : Type*) [CommRing R] (k : ℕ) :
    (truncXZSeries R k).constantCoeff = 1 := by
  rw [truncXZSeries_def, map_sum, Finset.sum_eq_single (0 : ℤ)]
  · simp [pentagonal_def]
  · intro j _ hj0
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_pow, PowerSeries.constantCoeff_X]
    have hp : pentagonal j ≠ 0 := fun h0 ↦
      hj0 (pentagonal_injective (h0.trans (by simp [pentagonal_def])))
    simp [hp]
  · intro h0; exfalso; apply h0; simp only [Finset.mem_Icc]; omega

/-- Step relation between `truncXZSeries R k` and `truncAMSeries R (k + 1)`. -/
theorem truncAMSeries_succ (R : Type*) [CommRing R] (k : ℕ) :
    truncAMSeries R (k + 1) =
      truncXZSeries R k +
        (k + 1 : ℤ).negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) := by
  rw [truncAMSeries_def, truncXZSeries_def]
  have hIcc : Finset.Icc (-(((k + 1 : ℕ) : ℤ) - 1)) ((k + 1 : ℕ) : ℤ) =
      insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Step relation between `truncAMSeries R k` and `truncXZSeries R k` for `1 ≤ k`. -/
theorem truncXZSeries_eq_truncAMSeries_add (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    truncXZSeries R k =
      truncAMSeries R k +
        (-(k : ℤ)).negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) := by
  rw [truncXZSeries_def, truncAMSeries_def]
  have hIcc : Finset.Icc (-(k : ℤ)) k =
      insert (-(k : ℤ)) (Finset.Icc (-((k : ℤ) - 1)) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

/-- Coefficient of $X^n$ in $f \cdot X^d$, expressed via `Int.extendZero`. -/
theorem coeff_mul_X_pow_eq_extendZero {R : Type*} [CommRing R] (f : R⟦X⟧) (d n : ℕ) :
    (f * (PowerSeries.X : R⟦X⟧) ^ d).coeff n =
      Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - (d : ℤ)) := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [show (n : ℤ) - (d : ℤ) = ((n - d : ℕ) : ℤ) by omega, Int.extendZero_natCast]
  · rw [Int.extendZero_of_neg _ (by omega)]

/-- Coefficient extraction for a product with `truncAMSeries`. -/
theorem coeff_mul_truncAMSeries (R : Type*) [CommRing R] (f : R⟦X⟧) (k n : ℕ) :
    (f * truncAMSeries R k).coeff n =
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) k,
        ((j.negOnePow : ℤ) : R) *
          Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - (pentagonal j : ℤ)) := by
  rw [truncAMSeries_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, mul_smul_comm, map_zsmul, zsmul_eq_mul, coeff_mul_X_pow_eq_extendZero]

/-- Coefficient extraction for a product with `PowerSeries.expand m _ (truncAMSeries R k)`. -/
theorem coeff_mul_expand_truncAMSeries (R : Type*) [CommRing R] (f : R⟦X⟧) {m : ℕ} (hm : m ≠ 0)
    (k n : ℕ) :
    (f * PowerSeries.expand m hm (truncAMSeries R k)).coeff n =
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) k,
        ((j.negOnePow : ℤ) : R) *
          Int.extendZero (fun r ↦ f.coeff r) ((n : ℤ) - (m : ℤ) * (pentagonal j : ℤ)) := by
  rw [truncAMSeries_def, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul, map_pow, PowerSeries.expand_X, ← pow_mul, mul_smul_comm,
    map_zsmul, zsmul_eq_mul, coeff_mul_X_pow_eq_extendZero]
  push_cast; rfl

/-- Coefficient extraction for a product with `truncXZSeries`. -/
theorem coeff_mul_truncXZSeries (R : Type*) [CommRing R] (f : R⟦X⟧) (k n : ℕ) :
    (f * truncXZSeries R k).coeff n =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        ((j.negOnePow : ℤ) : R) *
          Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - (pentagonal j : ℤ)) := by
  rw [truncXZSeries_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, mul_smul_comm, map_zsmul, zsmul_eq_mul, coeff_mul_X_pow_eq_extendZero]

/-- Coefficient extraction for a product with `PowerSeries.expand m _ (truncXZSeries R k)`. -/
theorem coeff_mul_expand_truncXZSeries (R : Type*) [CommRing R] (f : R⟦X⟧) {m : ℕ} (hm : m ≠ 0)
    (k n : ℕ) :
    (f * PowerSeries.expand m hm (truncXZSeries R k)).coeff n =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        ((j.negOnePow : ℤ) : R) *
          Int.extendZero (fun r ↦ f.coeff r) ((n : ℤ) - (m : ℤ) * (pentagonal j : ℤ)) := by
  rw [truncXZSeries_def, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul, map_pow, PowerSeries.expand_X, ← pow_mul, mul_smul_comm,
    map_zsmul, zsmul_eq_mul, coeff_mul_X_pow_eq_extendZero]
  push_cast; rfl

@[simp] theorem mCount_zero (k : ℕ) : mCount k 0 = 0 := by
  rw [mCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [mem_mkPartitions] at hp
  have hlt := hp.2.2; simp at hlt

@[simp] theorem pTildeCount_zero (k : ℕ) : pTildeCount k 0 = 0 := by
  rw [pTildeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [mem_pTildePartitions] at hp
  obtain ⟨a, ha, _⟩ := hp.2; simp at ha

/-- Ordinary generating series $\sum_{n \ge 0} M_k(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def mkSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (mCount k n : R)

theorem mkSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    mkSeries R k = PowerSeries.mk fun n ↦ (mCount k n : R) := by rfl

@[simp] theorem coeff_mkSeries (R : Type*) [CommRing R] (k n : ℕ) :
    (mkSeries R k).coeff n = (mCount k n : R) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_mkSeries (R : Type*) [CommRing R] (k : ℕ) :
    (mkSeries R k).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mkSeries, mCount_zero, Nat.cast_zero]

@[simp] theorem map_mkSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (mkSeries R k) = mkSeries S k := by ext n; simp

/-- Ordinary generating series
$\sum_{n \ge 0} \widetilde{P}_k(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def pTildeSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pTildeCount k n : R)

theorem pTildeSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    pTildeSeries R k = PowerSeries.mk fun n ↦ (pTildeCount k n : R) := by rfl

@[simp] theorem coeff_pTildeSeries (R : Type*) [CommRing R] (k n : ℕ) :
    (pTildeSeries R k).coeff n = (pTildeCount k n : R) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_pTildeSeries (R : Type*) [CommRing R] (k : ℕ) :
    (pTildeSeries R k).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_pTildeSeries, pTildeCount_zero,
    Nat.cast_zero]

@[simp] theorem map_pTildeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (pTildeSeries R k) = pTildeSeries S k := by ext n; simp

/-! ### 2. Algebraic Truncated Pentagonal Tail Identities -/

section AlgebraicTails

/-- Two formal power series congruent modulo $X^{d + 1}$ agree at coefficient $d$. -/
theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f - g) : f.coeff d = g.coeff d := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- Summability in `R⟦X⟧` under the coefficientwise product topology from $X^{d + 1}$-divisibility
of tails. -/
theorem summable_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {g : ℕ → R⟦X⟧}
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    Summable g := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d; obtain ⟨B, hB⟩ := hg d
  refine summable_of_hasFiniteSupport ((Set.finite_Iio B).subset fun n hn ↦ ?_)
  rw [Function.mem_support] at hn; rw [Set.mem_Iio]; by_contra! hle
  exact hn (PowerSeries.X_pow_dvd_iff.mp (hB n hle) d (Nat.lt_succ_self d))

/-- Divisibility by $X^{d + 1}$ of the remainder between a `tsum` and a finite `Finset.range`
partial sum. -/
theorem X_pow_dvd_tsum_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hs : Summable g) {d B : ℕ}
    (hB : ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∑' n : ℕ, g n) - ∑ n ∈ Finset.range B, g n := by
  rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hs.hasSum e).unique
    (hasSum_sum_of_ne_finset_zero fun n hn ↦ PowerSeries.X_pow_dvd_iff.mp
      (hB n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) e he)

private lemma X_pow_dvd_tsum_of_forall {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧}
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n)
    {d : ℕ} (h : ∀ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ ∑' n : ℕ, g n := by
  simpa using X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hg) (d := d) (B := 0) fun n _ ↦ h n

private lemma tsum_eq_zero_add_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    ∑' n : ℕ, g n = g 0 + ∑' n : ℕ, g (n + 1) := by
  have hs1 := summable_of_X_pow_dvd hg
  have hs2 := summable_of_X_pow_dvd fun d ↦
    let ⟨B, hB⟩ := hg d; ⟨B, fun n hn ↦ hB (n + 1) (by omega)⟩
  ext d; obtain ⟨B, hB⟩ := hg d
  have h1 := X_pow_dvd_tsum_sub hs1 (d := d) (B := B + 1) fun n hn ↦ hB n (by omega)
  have h2 := X_pow_dvd_tsum_sub hs2 (d := d) (B := B) fun n hn ↦ hB (n + 1) (by omega)
  rw [Finset.sum_range_succ'] at h1
  have hcomb := dvd_sub h1 h2
  rw [show (∑' n, g n - (∑ k ∈ Finset.range B, g (k + 1) + g 0)) -
      (∑' n, g (n + 1) - ∑ k ∈ Finset.range B, g (k + 1)) =
      ∑' n, g n - (g 0 + ∑' n, g (n + 1)) by ring] at hcomb
  exact coeff_eq_of_X_pow_dvd_sub hcomb

private lemma tsum_add_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : ℕ → R⟦X⟧}
    (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f n)
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    (∑' n : ℕ, f n) + ∑' n : ℕ, g n = ∑' n : ℕ, (f n + g n) := by
  have hfg : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f n + g n := fun d ↦
    let ⟨Bf, hBf⟩ := hf d; let ⟨Bg, hBg⟩ := hg d
    ⟨max Bf Bg, fun n hn ↦ dvd_add (hBf n (le_of_max_le_left hn)) (hBg n (le_of_max_le_right hn))⟩
  ext d; obtain ⟨Bf, hBf⟩ := hf d; obtain ⟨Bg, hBg⟩ := hg d; set B := max Bf Bg
  have h1 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hf) (d := d) (B := B)
    fun n hn ↦ hBf n (le_of_max_le_left hn)
  have h2 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hg) (d := d) (B := B)
    fun n hn ↦ hBg n (le_of_max_le_right hn)
  have h3 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hfg) (d := d) (B := B)
    fun n hn ↦ dvd_add (hBf n (le_of_max_le_left hn)) (hBg n (le_of_max_le_right hn))
  have hsum := dvd_sub (dvd_add h1 h2) h3
  rw [Finset.sum_add_distrib, show (∑' n, f n - ∑ n ∈ Finset.range B, f n +
      (∑' n, g n - ∑ n ∈ Finset.range B, g n)) -
      (∑' n, (f n + g n) - (∑ n ∈ Finset.range B, f n + ∑ n ∈ Finset.range B, g n)) =
      (∑' n, f n + ∑' n, g n) - ∑' n, (f n + g n) by ring] at hsum
  exact coeff_eq_of_X_pow_dvd_sub hsum

private lemma mul_tsum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (f : R⟦X⟧) {g : ℕ → R⟦X⟧}
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    f * ∑' n : ℕ, g n = ∑' n : ℕ, (f * g n) := by
  have hs1 := summable_of_X_pow_dvd hg
  have hs2 := summable_of_X_pow_dvd fun d ↦
    let ⟨B, hB⟩ := hg d; ⟨B, fun n hn ↦ dvd_mul_of_dvd_right (hB n hn) f⟩
  ext d; obtain ⟨B, hB⟩ := hg d
  have h1 := dvd_mul_of_dvd_right (X_pow_dvd_tsum_sub hs1 hB) f
  rw [mul_sub, Finset.mul_sum] at h1
  have h2 := X_pow_dvd_tsum_sub hs2 (d := d) (B := B) fun n hn ↦ dvd_mul_of_dvd_right (hB n hn) f
  exact (coeff_eq_of_X_pow_dvd_sub h1).trans (coeff_eq_of_X_pow_dvd_sub h2).symm

private lemma tsum_swap_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → ℕ → R⟦X⟧}
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ r m, B ≤ r ∨ B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g r m) :
    (∑' r : ℕ, ∑' m : ℕ, g r m) = ∑' m : ℕ, ∑' r : ℕ, g r m := by
  have hr_sum : ∀ r d, ∃ B, ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g r m :=
    fun r d ↦ let ⟨B, hB⟩ := hg d; ⟨B, fun m hm ↦ hB r m (Or.inr hm)⟩
  have hm_sum : ∀ m d, ∃ B, ∀ r, B ≤ r → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g r m :=
    fun m d ↦ let ⟨B, hB⟩ := hg d; ⟨B, fun r hr ↦ hB r m (Or.inl hr)⟩
  have hs_r : ∀ d, ∃ B, ∀ r, B ≤ r → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ ∑' m : ℕ, g r m :=
    fun d ↦ let ⟨B, hB⟩ := hg d; ⟨B, fun r hr ↦
      X_pow_dvd_tsum_of_forall (hr_sum r) fun m ↦ hB r m (Or.inl hr)⟩
  have hs_m : ∀ d, ∃ B, ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ ∑' r : ℕ, g r m :=
    fun d ↦ let ⟨B, hB⟩ := hg d; ⟨B, fun m hm ↦
      X_pow_dvd_tsum_of_forall (hm_sum m) fun r ↦ hB r m (Or.inr hm)⟩
  ext d; obtain ⟨B, hB⟩ := hg d
  have hL1 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hs_r) (d := d) (B := B)
    fun r hr ↦ X_pow_dvd_tsum_of_forall (hr_sum r) fun m ↦ hB r m (Or.inl hr)
  have hL2 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∑ r ∈ Finset.range B, ∑' m : ℕ, g r m) -
      ∑ r ∈ Finset.range B, ∑ m ∈ Finset.range B, g r m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun r _ ↦ X_pow_dvd_tsum_sub (summable_of_X_pow_dvd (hr_sum r))
      (d := d) (B := B) fun m hm ↦ hB r m (Or.inr hm)
  have hR1 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hs_m) (d := d) (B := B)
    fun m hm ↦ X_pow_dvd_tsum_of_forall (hm_sum m) fun r ↦ hB r m (Or.inr hm)
  have hR2 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∑ m ∈ Finset.range B, ∑' r : ℕ, g r m) -
      ∑ m ∈ Finset.range B, ∑ r ∈ Finset.range B, g r m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun m _ ↦ X_pow_dvd_tsum_sub (summable_of_X_pow_dvd (hm_sum m))
      (d := d) (B := B) fun r hr ↦ hB r m (Or.inl hr)
  have hLsum := dvd_add hL1 hL2; rw [sub_add_sub_cancel] at hLsum
  have hRsum := dvd_add hR1 hR2; rw [sub_add_sub_cancel] at hRsum
  rw [coeff_eq_of_X_pow_dvd_sub hLsum, coeff_eq_of_X_pow_dvd_sub hRsum, Finset.sum_comm]

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (B k) N)) fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (B k) N)) fun i hi ↦
      (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma tprod_one_sub_X_pow_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : ℕ) (ha : 1 ≤ a) :
    PowerSeries.pentagonalSeries R =
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1) *
        ∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + m)) := by
  rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]; ext d; set N := d + 1
  have hA := X_pow_dvd_tprod_sub_prod_range
    (g := fun i : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1))
    (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩)
    d (a - 1 + N) fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  have hB := X_pow_dvd_tprod_sub_prod_range
    (g := fun m : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (a + m))
    (fun e ↦ ⟨e + 1, fun m hm ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩)
    d N fun m hm ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  have hfin : ∏ i ∈ Finset.range (a - 1 + N), (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) =
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1) *
        ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + m)) := by
    rw [Finset.prod_range_add, QAnalogue.qPochhammer_self_eq_prod_range]
    congr 1; exact Finset.prod_congr rfl fun m _ ↦ by rw [show a - 1 + m + 1 = a + m by omega]
  have hBm := dvd_mul_of_dvd_right hB
    (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1))
  rw [mul_sub, ← hfin] at hBm
  have hcomb := dvd_sub hA hBm; rw [sub_sub_sub_cancel_right] at hcomb
  exact coeff_eq_of_X_pow_dvd_sub hcomb

/-- Geometric series identity $(1 - f) \sum_{n \ge 0} f^n = 1$ in `R⟦X⟧` when `f.constantCoeff = 0`.
-/
theorem tsum_pow_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : R⟦X⟧} (hf : f.constantCoeff = 0) : (1 - f) * ∑' n : ℕ, f ^ n = 1 := by
  have hXf := PowerSeries.X_dvd_iff.mpr hf
  have hfdvd : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f ^ n := fun d ↦
    ⟨d + 1, fun n hn ↦ (pow_dvd_pow _ hn).trans (pow_dvd_pow_of_dvd hXf n)⟩
  ext d
  have h1 := dvd_mul_of_dvd_right
    (X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hfdvd) (d := d) (B := d + 1)
      fun n hn ↦ (pow_dvd_pow _ hn).trans (pow_dvd_pow_of_dvd hXf n)) (1 - f)
  rw [mul_sub, show (1 - f) * ∑ n ∈ Finset.range (d + 1), f ^ n = 1 - f ^ (d + 1) by
    rw [mul_comm, geom_sum_mul_neg]] at h1
  have h3 := dvd_add h1 (dvd_neg.mpr (pow_dvd_pow_of_dvd hXf (d + 1)))
  rw [show (1 - f) * (∑' n : ℕ, f ^ n) - (1 - f ^ (d + 1)) + -f ^ (d + 1) =
      (1 - f) * (∑' n : ℕ, f ^ n) - 1 by ring] at h3
  exact coeff_eq_of_X_pow_dvd_sub h3

private lemma invOfUnit_one_sub_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : R⟦X⟧} (hf : f.constantCoeff = 0) :
    PowerSeries.invOfUnit (1 - f) 1 = ∑' n : ℕ, f ^ n := by
  have hcc : (1 - f).constantCoeff = 1 := by simp [hf]
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcc, tsum_pow_mul_one_sub hf]

/-- The finite $q$-Pochhammer product $(X; X)_m \in R\llbracket X \rrbracket$ has constant
coefficient $1$. -/
theorem constantCoeff_qPochhammer_X (m : ℕ) {R : Type*} [CommRing R] :
    (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m).constantCoeff = 1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- The shifted infinite product $\prod_{m \ge 0} (1 - X^{a + m}) \in R\llbracket X \rrbracket$
has constant coefficient $1$ for $1 \le a$. -/
theorem constantCoeff_tprod_tail {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : ℕ) (ha : 1 ≤ a) :
    (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + m))).constantCoeff = 1 := by
  have heq : (fun m : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (a + m))) =
      fun m : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ a * (PowerSeries.X : R⟦X⟧) ^ m := by
    funext m; rw [← pow_add]
  rw [heq, PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ PowerSeries.constantCoeff_X]
  simp [show a ≠ 0 by omega]

end AlgebraicTails

/-- Andrews--Merca truncated pentagonal tail series
$X^{k(3k+1)/2} \sum_{r \ge 0} X^{r k} (X^k; X)_{r + 1}$. -/
noncomputable def amTailSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) : R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) *
    ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ (r * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1)

theorem amTailSeries_def (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    amTailSeries R k = (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) *
      ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ (r * k) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1) := by rfl

/-- Xia--Zhao truncated pentagonal tail series
$X^{(k+1)(3k+2)/2} \sum_{r \ge 0} X^{r (k + 1)} (X^{k + 1}; X)_r$. -/
noncomputable def xzTailSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) : R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) *
    ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r

theorem xzTailSeries_def (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    xzTailSeries R k = (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) *
      ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r := by rfl

private lemma amTail_term_dvd {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ B, ∀ r, B ≤ r → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (PowerSeries.X : R⟦X⟧) ^ (r * k) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1) :=
  ⟨d + 1, fun r hr ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩

private lemma xzTail_term_dvd {R : Type*} [CommRing R] (k d : ℕ) :
    ∃ B, ∀ r, B ≤ r → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r :=
  ⟨d + 1, fun r hr ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _⟩

/-- Base identity `xzTailSeries R 0 = 1 - PowerSeries.pentagonalSeries R`. -/
theorem xzTailSeries_zero (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    xzTailSeries R 0 = 1 - PowerSeries.pentagonalSeries R := by
  rw [xzTailSeries_def, show pentagonal ((0 : ℕ) + 1 : ℤ) = 1 by simp [pentagonal_def]]
  ext d
  have hs := summable_of_X_pow_dvd (xzTail_term_dvd (R := R) 0)
  have h1 := dvd_mul_of_dvd_right (X_pow_dvd_tsum_sub hs (d := d) (B := d + 1) fun r hr ↦
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) (PowerSeries.X : R⟦X⟧)
  simp only [pow_one, Nat.zero_add, mul_one] at h1 ⊢
  have htel : (PowerSeries.X : R⟦X⟧) * ∑ r ∈ Finset.range (d + 1),
      (PowerSeries.X : R⟦X⟧) ^ r * QAnalogue.qPochhammer PowerSeries.X PowerSeries.X r =
      1 - QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (d + 1) := by
    rw [Finset.mul_sum]
    have hdiff : ∀ r : ℕ, (PowerSeries.X : R⟦X⟧) * ((PowerSeries.X : R⟦X⟧) ^ r *
        QAnalogue.qPochhammer PowerSeries.X PowerSeries.X r) =
        QAnalogue.qPochhammer PowerSeries.X PowerSeries.X r -
          QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (r + 1) := fun r ↦ by
      rw [QAnalogue.qPochhammer_succ_right, ← pow_succ']; ring
    simp_rw [hdiff, Finset.sum_range_sub' (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) _)]; simp
  rw [mul_sub, htel] at h1
  have hpent : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ PowerSeries.pentagonalSeries R -
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (d + 1) := by
    rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
      QAnalogue.qPochhammer_self_eq_prod_range]
    exact X_pow_dvd_tprod_sub_prod_range
      (g := fun k : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))
      (fun e ↦ ⟨e + 1, fun k hk ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩)
      d (d + 1) fun k hk ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  have hcomb := dvd_add h1 hpent
  rw [show PowerSeries.X * ∑' r, PowerSeries.X ^ r *
      QAnalogue.qPochhammer PowerSeries.X PowerSeries.X r -
      (1 - QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (d + 1)) +
      (PowerSeries.pentagonalSeries R -
        QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (d + 1)) =
      PowerSeries.X * ∑' r, PowerSeries.X ^ r *
        QAnalogue.qPochhammer PowerSeries.X PowerSeries.X r -
        (1 - PowerSeries.pentagonalSeries R) by ring] at hcomb
  exact coeff_eq_of_X_pow_dvd_sub hcomb

private lemma pentagonal_neg_eq_pentagonal_add (k : ℕ) :
    pentagonal (-(k : ℤ)) = pentagonal (k : ℤ) + k := by
  have h1 := two_mul_natCast_pentagonal (k : ℤ)
  have h2 := two_mul_natCast_pentagonal_neg (k : ℤ)
  exact Nat.cast_injective (R := ℤ) (by push_cast; linarith)

private lemma pentagonal_succ_eq_pentagonal_neg_add (k : ℕ) :
    pentagonal (k + 1 : ℤ) = pentagonal (-(k : ℤ)) + 2 * k + 1 := by
  have h1 := two_mul_natCast_pentagonal (k + 1 : ℤ)
  have h2 := two_mul_natCast_pentagonal_neg (k : ℤ)
  exact Nat.cast_injective (R := ℤ) (by push_cast; linarith)

/-- Predecessor-tail step identity `xzTailSeries R (k - 1) - amTailSeries R k = X ^ pentagonal k`
for `1 ≤ k`. -/
theorem xzTailSeries_pred_sub_amTailSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    xzTailSeries R (k - 1) - amTailSeries R k = (PowerSeries.X : R⟦X⟧) ^ pentagonal (k : ℤ) := by
  rw [xzTailSeries_def, amTailSeries_def,
    tsum_eq_zero_add_of_X_pow_dvd (xzTail_term_dvd (R := R) (k - 1)),
    show (k - 1 : ℕ) + 1 = k by omega, show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega]
  simp only [zero_mul, pow_zero, QAnalogue.qPochhammer_zero, mul_add, mul_one]
  have hmul : ∀ r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((r + 1) * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1) =
      (PowerSeries.X : R⟦X⟧) ^ k * ((PowerSeries.X : R⟦X⟧) ^ (r * k) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1)) := fun r ↦ by
    rw [← mul_assoc, ← pow_add, show k + r * k = (r + 1) * k by ring]
  simp_rw [hmul, ← mul_tsum_of_X_pow_dvd ((PowerSeries.X : R⟦X⟧) ^ k) (amTail_term_dvd hk),
    ← mul_assoc, ← pow_add, pentagonal_neg_eq_pentagonal_add]; ring

/-- Complementary-tail telescoping identity
`amTailSeries R k + xzTailSeries R k = X ^ pentagonal (-k)` for `1 ≤ k`. -/
theorem amTailSeries_add_xzTailSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    amTailSeries R k + xzTailSeries R k = (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) := by
  rw [amTailSeries_def, xzTailSeries_def, pentagonal_succ_eq_pentagonal_neg_add k, add_assoc,
    pow_add, mul_assoc,
    mul_tsum_of_X_pow_dvd ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1)) (xzTail_term_dvd k), ← mul_add,
    tsum_add_of_X_pow_dvd (amTail_term_dvd hk) fun d ↦
      let ⟨B, hB⟩ := xzTail_term_dvd (R := R) k d
      ⟨B, fun r hr ↦ dvd_mul_of_dvd_right (hB r hr) _⟩]
  have htel : ∀ r : ℕ, (PowerSeries.X : R⟦X⟧) ^ (r * k) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1) +
      (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r) =
      (PowerSeries.X : R⟦X⟧) ^ (r * k) *
          QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r -
        (PowerSeries.X : R⟦X⟧) ^ ((r + 1) * k) *
          QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X (r + 1) := by
    intro r
    rw [QAnalogue.qPochhammer_succ_left ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X r,
      ← pow_succ, QAnalogue.qPochhammer_succ_right ((PowerSeries.X : R⟦X⟧) ^ (k + 1))
        PowerSeries.X r, ← pow_add, show k + 1 + r = r + 1 + k by omega]
    have hp1 : (PowerSeries.X : R⟦X⟧) ^ (r * k) * ((PowerSeries.X : R⟦X⟧) ^ k *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r) =
        (PowerSeries.X : R⟦X⟧) ^ ((r + 1) * k) *
          QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r := by
      rw [← mul_assoc, ← pow_add, show r * k + k = (r + 1) * k by ring]
    have hp2 : (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r) =
        (PowerSeries.X : R⟦X⟧) ^ ((r + 1) * k) * ((PowerSeries.X : R⟦X⟧) ^ (r + 1 + k) *
          QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; ring
    rw [hp2, show (PowerSeries.X : R⟦X⟧) ^ (r * k) *
        ((1 - PowerSeries.X ^ k) *
          QAnalogue.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X r) =
        PowerSeries.X ^ (r * k) *
          QAnalogue.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X r -
        PowerSeries.X ^ (r * k) *
          (PowerSeries.X ^ k *
            QAnalogue.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X r) by ring, hp1]
    ring
  have hsum : (∑' r : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (r * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1) +
      (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r))) = 1 := by
    simp_rw [htel]
    have hfg_bound : ∀ d' r : ℕ, d' + 1 ≤ r →
        (PowerSeries.X : R⟦X⟧) ^ (d' + 1) ∣
          (PowerSeries.X : R⟦X⟧) ^ (r * k) *
              QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r -
            (PowerSeries.X : R⟦X⟧) ^ ((r + 1) * k) *
              QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X (r + 1) :=
      fun d' r hr ↦ dvd_sub
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)
    ext d
    have hdvd := X_pow_dvd_tsum_sub
      (summable_of_X_pow_dvd fun d' ↦ ⟨d' + 1, hfg_bound d'⟩) (d := d) (B := d + 1) (hfg_bound d)
    rw [Finset.sum_range_sub' (fun r ↦ (PowerSeries.X : R⟦X⟧) ^ (r * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X r)] at hdvd
    simp only [zero_mul, pow_zero, QAnalogue.qPochhammer_zero, mul_one] at hdvd
    set rem : R⟦X⟧ := (PowerSeries.X : R⟦X⟧) ^ ((d + 1) * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X (d + 1)
    have hdvd2 := dvd_add hdvd (dvd_neg.mpr (dvd_mul_of_dvd_left
      (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by nlinarith : d + 1 ≤ (d + 1) * k))
      (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X (d + 1))))
    have hsimp : ∀ S : R⟦X⟧, S - (1 - rem) + -rem = S - 1 := fun S ↦ by ring
    rw [hsimp] at hdvd2; exact coeff_eq_of_X_pow_dvd_sub hdvd2
  rw [hsum, mul_one]

/-- Exact truncated-pentagonal formula for `xzTailSeries R k`. -/
theorem xzTailSeries_eq_truncXZSeries_sub (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    xzTailSeries R k = (-1 : R) ^ k • (truncXZSeries R k - PowerSeries.pentagonalSeries R) := by
  induction k with
  | zero => simp [xzTailSeries_zero]
  | succ k ih =>
    have hstep := xzTailSeries_pred_sub_amTailSeries R (by omega : 1 ≤ k + 1)
    rw [show k + 1 - 1 = k by omega] at hstep
    have ham_eq : amTailSeries R (k + 1) =
        xzTailSeries R k - (PowerSeries.X : R⟦X⟧) ^ pentagonal ((k + 1 : ℕ) : ℤ) := by
      rw [← hstep]; abel
    have ham : amTailSeries R (k + 1) =
        (-1 : R) ^ k • (truncAMSeries R (k + 1) - PowerSeries.pentagonalSeries R) := by
      rw [ham_eq, ih, truncAMSeries_succ,
        Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow,
        show ((k : ℤ) + 1).natAbs = k + 1 by omega]
      have hcast : (-1 : R⟦X⟧) ^ (k + 1) *
          (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) =
          (-1 : R) ^ (k + 1) • (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) := by
        rw [Algebra.smul_def, map_pow, map_neg, map_one]
      have hodd : Odd (k + (k + 1)) := ⟨k, by omega⟩
      rw [Nat.cast_add, Nat.cast_one, hcast, add_sub_right_comm, smul_add, smul_smul, ← pow_add,
        hodd.neg_one_pow, neg_one_smul]; abel
    have hcomp := amTailSeries_add_xzTailSeries R (by omega : 1 ≤ k + 1)
    rw [eq_sub_of_add_eq' hcomp, ham, truncXZSeries_eq_truncAMSeries_add R (by omega : 1 ≤ k + 1),
      add_sub_right_comm, smul_add, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow,
      Int.natAbs_neg, Int.natAbs_natCast]
    have hcast2 : (-1 : R⟦X⟧) ^ (k + 1) *
        (PowerSeries.X : R⟦X⟧) ^ pentagonal (-((k + 1 : ℕ) : ℤ)) =
        (-1 : R) ^ (k + 1) • (PowerSeries.X : R⟦X⟧) ^ pentagonal (-((k + 1 : ℕ) : ℤ)) := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hcast2, smul_smul, ← pow_add, Even.neg_one_pow ⟨k + 1, rfl⟩, one_smul,
      pow_succ', mul_smul, neg_one_smul]; abel

/-- Exact truncated-pentagonal formula for `amTailSeries R k` (`1 ≤ k`). -/
theorem amTailSeries_eq_truncAMSeries_sub (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    amTailSeries R k =
      (-1 : R) ^ (k - 1) • (truncAMSeries R k - PowerSeries.pentagonalSeries R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hstep := xzTailSeries_pred_sub_amTailSeries R (by omega : 1 ≤ m + 1)
  rw [show m + 1 - 1 = m by omega] at hstep ⊢
  have ham_eq : amTailSeries R (m + 1) =
      xzTailSeries R m - (PowerSeries.X : R⟦X⟧) ^ pentagonal ((m + 1 : ℕ) : ℤ) := by
    rw [← hstep]; abel
  rw [ham_eq, xzTailSeries_eq_truncXZSeries_sub,
    truncAMSeries_succ, add_sub_right_comm, smul_add, Units.smul_def, zsmul_eq_mul,
    Int.coe_negOnePow, show ((m : ℤ) + 1).natAbs = m + 1 by omega]
  have hcast : (-1 : R⟦X⟧) ^ (m + 1) *
      (PowerSeries.X : R⟦X⟧) ^ pentagonal (m + 1 : ℤ) =
      (-1 : R) ^ (m + 1) • (PowerSeries.X : R⟦X⟧) ^ pentagonal (m + 1 : ℤ) := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hodd : Odd (m + (m + 1)) := ⟨m, by omega⟩
  rw [Nat.cast_add, Nat.cast_one, hcast, smul_smul, ← pow_add,
    hodd.neg_one_pow, neg_one_smul]; abel

/-- Direct recurrence between `xzTailSeries` and `amTailSeries`. -/
theorem xzTailSeries_eq_amTailSeries_add (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    xzTailSeries R k =
      amTailSeries R (k + 1) + (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) := by
  have h := xzTailSeries_pred_sub_amTailSeries R (k := k + 1) (Nat.succ_pos k)
  rw [show k + 1 - 1 = k by omega, Nat.cast_add, Nat.cast_one] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-! ### 3. Euler's First $q$-Exponential Theorem and Truncated Pentagonal Quotients -/

section EulerFirstQExp

private noncomputable def eulerQExpDenom {R : Type*} [CommRing R] [TopologicalSpace R]
    (v : R⟦X⟧) : R⟦X⟧ :=
  ∏' j : ℕ, (1 - v * (PowerSeries.X : R⟦X⟧) ^ j)

private noncomputable def eulerQExpSum {R : Type*} [CommRing R] [TopologicalSpace R]
    (v : R⟦X⟧) : R⟦X⟧ :=
  ∑' m : ℕ, v ^ m *
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1

private lemma eulerQExpSum_dvd {R : Type*} [CommRing R] {v : R⟦X⟧} (hv : v.constantCoeff = 0)
    (d : ℕ) : ∃ B : ℕ, ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ v ^ m *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 :=
  ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left
    ((pow_dvd_pow _ hm).trans (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hv) m)) _⟩

private lemma eulerQExpDenom_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (v : R⟦X⟧) :
    eulerQExpDenom v = (1 - v) * eulerQExpDenom (v * PowerSeries.X) := by
  ext d
  have h1 := X_pow_dvd_tprod_sub_prod_range
    (g := fun j : ℕ ↦ 1 - v * (PowerSeries.X : R⟦X⟧) ^ j)
    (fun e ↦ ⟨e + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hj) v)⟩)
    d (d + 2) fun j hj ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) v)
  have h2 := X_pow_dvd_tprod_sub_prod_range
    (g := fun j : ℕ ↦ 1 - (v * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ j)
    (fun e ↦ ⟨e + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hj) (v * PowerSeries.X))⟩)
    d (d + 1) fun j hj ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) (v * PowerSeries.X))
  have hfin : (∏ j ∈ Finset.range (d + 2), (1 - v * (PowerSeries.X : R⟦X⟧) ^ j)) =
      (1 - v) * ∏ j ∈ Finset.range (d + 1),
        (1 - (v * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ j) := by
    rw [Finset.prod_range_succ']; simp only [pow_zero, mul_one]
    rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ', mul_assoc]
  have h2m := dvd_mul_of_dvd_right h2 (1 - v); rw [mul_sub, ← hfin] at h2m
  have hcomb := dvd_sub h1 h2m; rw [sub_sub_sub_cancel_right] at hcomb
  exact coeff_eq_of_X_pow_dvd_sub hcomb

private lemma eulerQExpSum_shift_fin {R : Type*} [CommRing R] (v : R⟦X⟧) (d : ℕ) :
    let I : ℕ → R⟦X⟧ := fun m ↦
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1
    (1 - v) * (∑ m ∈ Finset.range (d + 1), v ^ m * I m) -
        ∑ m ∈ Finset.range (d + 1), (v * PowerSeries.X) ^ m * I m =
      -(v ^ (d + 1) * I d) := by
  intro I
  have hsub_term : ∀ m : ℕ, v ^ (m + 1) * I (m + 1) - (v * PowerSeries.X) ^ (m + 1) * I (m + 1) =
      v ^ (m + 1) * I m := fun m ↦ by
    have hq : (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) * I (m + 1) = I m := by
      refine (PowerSeries.isUnit_iff_constantCoeff.mpr
        (constantCoeff_qPochhammer_X (R := R) m ▸ isUnit_one)).mul_left_cancel ?_
      rw [← mul_assoc, pow_succ', ← QAnalogue.qPochhammer_succ_right,
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X (R := R) (m + 1)),
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X (R := R) m)]
    rw [mul_pow]
    calc v ^ (m + 1) * I (m + 1) - v ^ (m + 1) * PowerSeries.X ^ (m + 1) * I (m + 1)
        = v ^ (m + 1) * ((1 - PowerSeries.X ^ (m + 1)) * I (m + 1)) := by ring
      _ = v ^ (m + 1) * I m := by rw [hq]
  rw [one_sub_mul, sub_right_comm]
  have hd0 : (∑ m ∈ Finset.range (d + 1), v ^ m * I m) -
      ∑ m ∈ Finset.range (d + 1), (v * PowerSeries.X) ^ m * I m =
      ∑ m ∈ Finset.range d, v ^ (m + 1) * I m := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, one_mul, pow_zero, one_mul,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hsub_term m
  rw [hd0, Finset.mul_sum, Finset.sum_range_succ (fun m ↦ v * (v ^ m * I m)) d]
  have hmul : ∑ m ∈ Finset.range d, v * (v ^ m * I m) =
      ∑ m ∈ Finset.range d, v ^ (m + 1) * I m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring
  rw [hmul, pow_succ']; ring

private lemma eulerQExpSum_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {v : R⟦X⟧} (hv : v.constantCoeff = 0) :
    (1 - v) * eulerQExpSum v = eulerQExpSum (v * PowerSeries.X) := by
  have hvX : (v * PowerSeries.X).constantCoeff = 0 := by simp [hv]
  ext d
  let I : ℕ → R⟦X⟧ := fun m ↦
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1
  have h1 := dvd_mul_of_dvd_right (X_pow_dvd_tsum_sub (summable_of_X_pow_dvd (eulerQExpSum_dvd hv))
    (d := d) (B := d + 1) fun m hm ↦ dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hm).trans (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hv) m)) _) (1 - v)
  have h2 := X_pow_dvd_tsum_sub (summable_of_X_pow_dvd (eulerQExpSum_dvd hvX)) (d := d) (B := d + 1)
    fun m hm ↦ dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hm).trans (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hvX) m)) _
  have hrem : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ -(v ^ (d + 1) * I d) :=
    dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hv) _) _)
  have hcomb := dvd_add (dvd_sub h1 h2) hrem
  rw [← eulerQExpSum_shift_fin v d] at hcomb
  change (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - v) * (eulerQExpSum v - ∑ m ∈ Finset.range (d + 1),
    v ^ m * I m) - (eulerQExpSum (v * PowerSeries.X) - ∑ m ∈ Finset.range (d + 1),
      (v * PowerSeries.X) ^ m * I m) + ((1 - v) * ∑ m ∈ Finset.range (d + 1), v ^ m * I m -
        ∑ m ∈ Finset.range (d + 1), (v * PowerSeries.X) ^ m * I m) at hcomb
  rw [show (1 - v) * (eulerQExpSum v - ∑ m ∈ Finset.range (d + 1), v ^ m * I m) -
      (eulerQExpSum (v * PowerSeries.X) -
        ∑ m ∈ Finset.range (d + 1), (v * PowerSeries.X) ^ m * I m) +
      ((1 - v) * ∑ m ∈ Finset.range (d + 1), v ^ m * I m -
        ∑ m ∈ Finset.range (d + 1), (v * PowerSeries.X) ^ m * I m) =
      (1 - v) * eulerQExpSum v - eulerQExpSum (v * PowerSeries.X) by ring] at hcomb
  exact coeff_eq_of_X_pow_dvd_sub hcomb

private lemma X_pow_dvd_eulerQExpDenom_sub_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {u : R⟦X⟧} (hu : u.constantCoeff = 0) (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ eulerQExpDenom (u * (PowerSeries.X : R⟦X⟧) ^ k) - 1 := by
  simpa [eulerQExpDenom] using X_pow_dvd_tprod_sub_prod_range
    (g := fun j : ℕ ↦ 1 - (u * (PowerSeries.X : R⟦X⟧) ^ k) * (PowerSeries.X : R⟦X⟧) ^ j)
    (fun e ↦ ⟨e + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _)⟩)
    k 0 fun j _ ↦ by
      rw [sub_sub_cancel_left, pow_succ']
      exact dvd_neg.mpr (dvd_mul_of_dvd_left
        (mul_dvd_mul (PowerSeries.X_dvd_iff.mpr hu) (dvd_refl _)) _)

private lemma X_pow_dvd_eulerQExpSum_sub_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {u : R⟦X⟧} (hu : u.constantCoeff = 0) (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ eulerQExpSum (u * (PowerSeries.X : R⟦X⟧) ^ k) - 1 := by
  have huk : (u * (PowerSeries.X : R⟦X⟧) ^ k).constantCoeff = 0 := by rw [map_mul, hu, zero_mul]
  have hdvd1 : (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ u * (PowerSeries.X : R⟦X⟧) ^ k := by
    rw [pow_succ' (PowerSeries.X : R⟦X⟧) k]
    exact mul_dvd_mul (PowerSeries.X_dvd_iff.mpr hu) (dvd_refl _)
  have hsplit := tsum_eq_zero_add_of_X_pow_dvd (eulerQExpSum_dvd huk)
  have h0 : (u * (PowerSeries.X : R⟦X⟧) ^ k) ^ 0 *
      PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X 0) 1 = 1 := by
    rw [pow_zero, one_mul]
    have hm := PowerSeries.mul_invOfUnit
      (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X 0) 1
      (constantCoeff_qPochhammer_X (R := R) 0)
    rwa [QAnalogue.qPochhammer_zero, one_mul] at hm
  have htail : eulerQExpSum (u * (PowerSeries.X : R⟦X⟧) ^ k) - 1 =
      ∑' m : ℕ, (u * (PowerSeries.X : R⟦X⟧) ^ k) ^ (m + 1) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m + 1)) 1 := by
    rw [eulerQExpSum, hsplit, h0, add_sub_cancel_left]
  rw [htail]
  refine X_pow_dvd_tsum_of_forall
    (fun d ↦ let ⟨B, hB⟩ := eulerQExpSum_dvd huk d; ⟨B, fun m hm ↦ hB (m + 1) (by omega)⟩)
    fun m ↦ ?_
  rw [pow_succ' (u * (PowerSeries.X : R⟦X⟧) ^ k) m]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd1 _) _

/-- **Euler's first $q$-exponential theorem** in `R⟦X⟧`:
$\frac{1}{(u; X)_\infty} = \sum_{m \ge 0} \frac{u^m}{(X; X)_m}$ whenever `u.constantCoeff = 0`. -/
theorem invOfUnit_tprod_one_sub_mul_pow {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {u : R⟦X⟧} (hu : u.constantCoeff = 0) :
    PowerSeries.invOfUnit (∏' j : ℕ, (1 - u * (PowerSeries.X : R⟦X⟧) ^ j)) 1 =
      ∑' m : ℕ, u ^ m *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 := by
  let X : R⟦X⟧ := PowerSeries.X
  change PowerSeries.invOfUnit (eulerQExpDenom u) 1 = eulerQExpSum u
  have hPG_pow : ∀ k : ℕ, eulerQExpDenom u * eulerQExpSum u =
      eulerQExpDenom (u * X ^ k) * eulerQExpSum (u * X ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, pow_succ, ← mul_assoc, eulerQExpDenom_shift (u * X ^ k),
        mul_assoc, mul_left_comm (1 - u * X ^ k),
        eulerQExpSum_shift (by rw [map_mul, hu, zero_mul])]
  have hPG_one : eulerQExpDenom u * eulerQExpSum u = 1 := by
    ext k; rw [hPG_pow k]
    have hd : X ^ (k + 1) ∣
        eulerQExpDenom (u * X ^ k) * eulerQExpSum (u * X ^ k) - 1 := by
      rw [show eulerQExpDenom (u * X ^ k) * eulerQExpSum (u * X ^ k) - 1 =
        (eulerQExpDenom (u * X ^ k) - 1) * eulerQExpSum (u * X ^ k) +
          (eulerQExpSum (u * X ^ k) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (X_pow_dvd_eulerQExpDenom_sub_one hu k) _)
        (X_pow_dvd_eulerQExpSum_sub_one hu k)
    exact coeff_eq_of_X_pow_dvd_sub hd
  have hcc : (eulerQExpDenom u).constantCoeff = 1 := by
    rw [eulerQExpDenom,
      PowerSeries.constantCoeff_tprod_one_sub_mul_pow u PowerSeries.constantCoeff_X, hu, sub_zero]
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcc, hPG_one]

end EulerFirstQExp

private lemma partitionSeries_mul_qPochhammer_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a b : ℕ) (ha : 1 ≤ a) :
    Nat.Partition.partitionSeries R * QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ a)
        PowerSeries.X b =
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1)) 1 *
        PowerSeries.invOfUnit
          (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b) * PowerSeries.X ^ j)) 1 := by
  have hfac : PowerSeries.pentagonalSeries R =
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ a) PowerSeries.X b *
        ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b) * PowerSeries.X ^ j) := by
    rw [tprod_one_sub_X_pow_shift (a + b) (by omega), show a + b - 1 = (a - 1) + b by omega,
      QAnalogue.qPochhammer_add, ← pow_succ', show a - 1 + 1 = a by omega]
    congr 2; funext j; rw [← pow_add]
  have hcc2 : (∏' j : ℕ,
      (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b) * PowerSeries.X ^ j)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ PowerSeries.constantCoeff_X, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hunit : IsUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1) *
      ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b) * PowerSeries.X ^ j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_qPochhammer_X, hcc2, mul_one]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  calc (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (a - 1) *
        ∏' j : ℕ, (1 - PowerSeries.X ^ (a + b) * PowerSeries.X ^ j)) *
        (Nat.Partition.partitionSeries R *
          QAnalogue.qPochhammer (PowerSeries.X ^ a) PowerSeries.X b)
      = Nat.Partition.partitionSeries R * PowerSeries.pentagonalSeries R := by rw [hfac]; ring
    _ = 1 := Nat.Partition.partitionSeries_mul_pentagonalSeries R
    _ = (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (a - 1) * PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (a - 1)) 1) *
        ((∏' j : ℕ, (1 - PowerSeries.X ^ (a + b) * PowerSeries.X ^ j)) * PowerSeries.invOfUnit
            (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b) * PowerSeries.X ^ j)) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X _),
          PowerSeries.mul_invOfUnit _ 1 hcc2, mul_one]
    _ = _ := by ring

private lemma invOfUnit_qPochhammer_mul_qPochhammer_mul_one_sub {R : Type*} [CommRing R] {k m : ℕ}
    (hk : 1 ≤ k) :
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 *
      PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + k)) 1 =
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m + k)) 1 *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (m + k - 1) (k - 1) := by
  let X : R⟦X⟧ := PowerSeries.X
  have hqmk : QAnalogue.qPochhammer X X (m + k) =
      QAnalogue.qPochhammer X X (m + k - 1) * (1 - X ^ (m + k)) := by
    conv_lhs => rw [show m + k = (m + k - 1) + 1 by omega, QAnalogue.qPochhammer_succ_right,
      ← pow_succ', show m + k - 1 + 1 = m + k by omega]
  have hbin := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer X
    (show k - 1 ≤ m + k - 1 by omega)
  rw [show m + k - 1 - (k - 1) = m by omega] at hbin
  have hcc_sub : (1 - X ^ (m + k)).constantCoeff = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hunit : IsUnit (QAnalogue.qPochhammer X X (k - 1) *
      QAnalogue.qPochhammer X X m * (1 - X ^ (m + k))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_mul, constantCoeff_qPochhammer_X,
      constantCoeff_qPochhammer_X, hcc_sub, mul_one, mul_one]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  calc (QAnalogue.qPochhammer X X (k - 1) * QAnalogue.qPochhammer X X m * (1 - X ^ (m + k))) *
        (PowerSeries.invOfUnit (QAnalogue.qPochhammer X X (k - 1)) 1 *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer X X m) 1 *
        PowerSeries.invOfUnit (1 - X ^ (m + k)) 1)
      = (QAnalogue.qPochhammer X X (k - 1) *
            PowerSeries.invOfUnit (QAnalogue.qPochhammer X X (k - 1)) 1) *
          (QAnalogue.qPochhammer X X m * PowerSeries.invOfUnit (QAnalogue.qPochhammer X X m) 1) *
          ((1 - X ^ (m + k)) * PowerSeries.invOfUnit (1 - X ^ (m + k)) 1) := by ring
    _ = (1 : R⟦X⟧) := by
        rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X _),
          PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X _),
          PowerSeries.mul_invOfUnit _ 1 hcc_sub, mul_one, mul_one]
    _ = QAnalogue.qPochhammer X X (m + k) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer X X (m + k)) 1 :=
        (PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X _)).symm
    _ = _ := by rw [hqmk, ← hbin]; ring

/-- Andrews--Merca truncated pentagonal quotient expansion in `R⟦X⟧` for `1 ≤ k`:
$\frac{\mathrm{amTailSeries}\, R\, k}{(X; X)_\infty} = \sum_{n \ge k}
\frac{X^{\binom{k}{2} + (k + 1) n}}{(X; X)_n} \binom{n - 1}{k - 1}_X$. -/
theorem partitionSeries_mul_amTailSeries_eq_tsum_qBinom (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.partitionSeries R * amTailSeries R k =
      ∑' n : ℕ, if k ≤ n then
        (PowerSeries.X : R⟦X⟧) ^ (k.choose 2 + (k + 1) * n) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X n) 1 *
          QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (n - 1) (k - 1) else 0 := by
  rw [amTailSeries_def, mul_left_comm,
    mul_tsum_of_X_pow_dvd (Nat.Partition.partitionSeries R) (amTail_term_dvd hk)]
  have hterm : ∀ r : ℕ, Nat.Partition.partitionSeries R * ((PowerSeries.X : R⟦X⟧) ^ (r * k) *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ k) PowerSeries.X (r + 1)) =
      ∑' m : ℕ, PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
        (PowerSeries.X : R⟦X⟧) ^ (r * k + (k + r + 1) * m) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 := by
    intro r
    rw [mul_left_comm, partitionSeries_mul_qPochhammer_eq k (r + 1) hk,
      show k + (r + 1) = k + r + 1 by omega, invOfUnit_tprod_one_sub_mul_pow (by simp)]
    have hsub_dvd : ∀ d, ∃ B, ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        ((PowerSeries.X : R⟦X⟧) ^ (k + r + 1)) ^ m * PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 := fun d ↦
      ⟨d + 1, fun m hm ↦
        dvd_mul_of_dvd_left (by rw [← pow_mul]; exact pow_dvd_pow _ (by nlinarith)) _⟩
    rw [mul_tsum_of_X_pow_dvd _ hsub_dvd, mul_tsum_of_X_pow_dvd _ fun d ↦
      let ⟨B, hB⟩ := hsub_dvd d; ⟨B, fun m hm ↦ dvd_mul_of_dvd_right (hB m hm) _⟩]
    refine tsum_congr fun m ↦ ?_
    rw [← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm ((PowerSeries.X : R⟦X⟧) ^ (r * k)),
      mul_assoc _ ((PowerSeries.X : R⟦X⟧) ^ (r * k)), ← pow_add, mul_assoc]
  simp_rw [hterm]
  have hswap_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ r m : ℕ, B ≤ r ∨ B ≤ m →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
        (PowerSeries.X : R⟦X⟧) ^ (r * k + (k + r + 1) * m) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 :=
    fun d ↦ ⟨d + 1, fun r m hrm ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by rcases hrm with hr | hm <;> nlinarith)) _) _⟩
  rw [tsum_swap_of_X_pow_dvd hswap_dvd]
  have hr_sum_dvd : ∀ m d : ℕ, ∃ B, ∀ r, B ≤ r → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      ((PowerSeries.X : R⟦X⟧) ^ (m + k)) ^ r := fun m d ↦
    ⟨d + 1, fun r hr ↦ by rw [← pow_mul]; exact pow_dvd_pow _ (by nlinarith)⟩
  have hm_sum_dvd : ∀ d : ℕ, ∃ B, ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      ∑' r : ℕ, PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
        (PowerSeries.X : R⟦X⟧) ^ (r * k + (k + r + 1) * m) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 :=
    fun d ↦ ⟨d + 1, fun m hm ↦ X_pow_dvd_tsum_of_forall
      (fun d' ↦ ⟨d' + 1, fun r hr ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (by nlinarith)) _) _⟩)
      fun r ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _⟩
  rw [mul_tsum_of_X_pow_dvd _ hm_sum_dvd]
  have hm_eq : ∀ m : ℕ, (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) *
      (∑' r : ℕ, PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
        (PowerSeries.X : R⟦X⟧) ^ (r * k + (k + r + 1) * m) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1) =
      (PowerSeries.X : R⟦X⟧) ^ (k.choose 2 + (k + 1) * (m + k)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m + k))
          1 *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (m + k - 1) (k - 1) := by
    intro m
    have hsplit : ∀ r : ℕ, PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
        (PowerSeries.X : R⟦X⟧) ^ (r * k + (k + r + 1) * m) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 =
        (PowerSeries.X : R⟦X⟧) ^ ((k + 1) * m) *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 *
          ((PowerSeries.X : R⟦X⟧) ^ (m + k)) ^ r := fun r ↦ by
      rw [← pow_mul, show r * k + (k + r + 1) * m = (k + 1) * m + (m + k) * r by ring, pow_add]
      ring
    have hcc_mk : ((PowerSeries.X : R⟦X⟧) ^ (m + k)).constantCoeff = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    simp_rw [hsplit, ← mul_tsum_of_X_pow_dvd _ (hr_sum_dvd m),
      ← invOfUnit_one_sub_eq_tsum hcc_mk]
    have hexp : pentagonal (-(k : ℤ)) + (k + 1) * m = k.choose 2 + (k + 1) * (m + k) := by
      have hpent := two_mul_natCast_pentagonal_neg (k : ℤ)
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h1 : 2 * pentagonal (-(k : ℤ)) = k * (3 * k + 1) :=
        Nat.cast_injective (R := ℤ) (by push_cast; linarith)
      have h2 : k * (3 * k + 1) + 2 * ((k + 1) * m) = k * (k - 1) + 2 * ((k + 1) * (m + k)) := by
        cases k with | zero => omega | succ k' => simp; ring
      omega
    calc (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) * ((PowerSeries.X : R⟦X⟧) ^ ((k + 1) * m) *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 *
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + k)) 1)
        = (PowerSeries.X : R⟦X⟧) ^ (pentagonal (-(k : ℤ)) + (k + 1) * m) *
            (PowerSeries.invOfUnit
              (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1)) 1 *
            PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 *
            PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + k)) 1) := by
            rw [pow_add]; ring
      _ = _ := by rw [hexp, invOfUnit_qPochhammer_mul_qPochhammer_mul_one_sub hk]; ring
  let G : ℕ → R⟦X⟧ := fun n ↦ if k ≤ n then
    (PowerSeries.X : R⟦X⟧) ^ (k.choose 2 + (k + 1) * n) *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X n) 1 *
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (n - 1) (k - 1) else 0
  change (∑' m : ℕ, (PowerSeries.X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) * _) = ∑' n : ℕ, G n
  simp_rw [hm_eq]
  have hG : ∀ m : ℕ, G (m + k) =
      (PowerSeries.X : R⟦X⟧) ^ (k.choose 2 + (k + 1) * (m + k)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m + k))
          1 *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (m + k - 1) (k - 1) := fun m ↦ by
    dsimp [G]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k m) h
  simp_rw [← hG]
  refine Function.Injective.tsum_eq (f := G) (g := (· + k))
    (fun a b h ↦ by dsimp only at h; omega) ?_
  intro n hn; rw [Function.mem_support] at hn; dsimp [G] at hn
  split_ifs at hn with hkn
  · exact ⟨n - k, by dsimp only; omega⟩
  · exact absurd rfl hn

/-- Xia--Zhao truncated pentagonal quotient expansion in `R⟦X⟧`:
$\frac{\mathrm{xzTailSeries}\, R\, k}{(X; X)_\infty} = \frac{1}{(X; X)_k}
\sum_{n \ge 0} \frac{X^{k(k + 1)/2 + (n + k + 1)(k + 1)}}{(X^{n + k + 1}; X)_\infty}$. -/
theorem partitionSeries_mul_xzTailSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    Nat.Partition.partitionSeries R * xzTailSeries R k =
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
        ∑' n : ℕ, (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2 + (n + k + 1) * (k + 1)) *
          PowerSeries.invOfUnit (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + k + 1 + m))) 1 := by
  rw [xzTailSeries_def, mul_left_comm,
    mul_tsum_of_X_pow_dvd (Nat.Partition.partitionSeries R) (xzTail_term_dvd k)]
  have hexp : ∀ n : ℕ, pentagonal (k + 1 : ℤ) + n * (k + 1) =
      k * (k + 1) / 2 + (n + k + 1) * (k + 1) := fun n ↦ by
    have h1 : 2 * pentagonal (k + 1 : ℤ) = (k + 1) * (3 * k + 2) := by
      have hp := two_mul_natCast_pentagonal (k + 1 : ℤ)
      exact_mod_cast (by linarith :
        (2 : ℤ) * (pentagonal (k + 1 : ℤ) : ℤ) = (k + 1 : ℤ) * (3 * k + 2))
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    nlinarith
  have hterm : ∀ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) *
      (Nat.Partition.partitionSeries R * ((PowerSeries.X : R⟦X⟧) ^ (n * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X n)) =
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
        ((PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2 + (n + k + 1) * (k + 1)) *
          PowerSeries.invOfUnit (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + k + 1 + m))) 1) :=
    fun n ↦ by
      have hp := partitionSeries_mul_qPochhammer_eq (R := R) (k + 1) n (Nat.succ_pos k)
      rw [Nat.add_sub_cancel, show k + 1 + n = n + k + 1 by omega] at hp
      simp_rw [← pow_add] at hp
      calc (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) *
            (Nat.Partition.partitionSeries R * ((PowerSeries.X : R⟦X⟧) ^ (n * (k + 1)) *
              QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X n))
          = (PowerSeries.X : R⟦X⟧) ^ (pentagonal (k + 1 : ℤ) + n * (k + 1)) *
              (Nat.Partition.partitionSeries R *
                QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X n) := by
              rw [pow_add]; ring
        _ = _ := by rw [hexp n, hp]; ring
  have hdvd1 : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      Nat.Partition.partitionSeries R * ((PowerSeries.X : R⟦X⟧) ^ (n * (k + 1)) *
        QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X n) := fun d ↦
    ⟨d + 1, fun n hn ↦
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _⟩
  have hdvd2 : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2 + (n + k + 1) * (k + 1)) *
        PowerSeries.invOfUnit (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + k + 1 + m))) 1 :=
    fun d ↦ ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by
      have h1 : n ≤ (n + k + 1) * (k + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
      omega)) _⟩
  rw [mul_tsum_of_X_pow_dvd _ hdvd1, mul_tsum_of_X_pow_dvd _ hdvd2]
  exact tsum_congr hterm

end Papers.arxiv_2302_01253
