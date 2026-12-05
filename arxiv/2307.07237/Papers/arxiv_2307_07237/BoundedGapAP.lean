module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "On arithmetic sums of
   Cantor-type sequences of integers", arXiv:2307.07237, https://arxiv.org/abs/2307.07237.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_07237/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_07237.SumsetBinary

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Bounded-Gap Arithmetic Progressions in Cantor-Type Sumsets

This module formalizes the bounded-gap arithmetic progression lemma and the quantitative
almost-everywhere arithmetic progression theorem for `C_{p, α} + (p - 1) C_{p, α}` from Norbert
Hegyvári's paper *On arithmetic sums of Cantor-type sequences of integers* (`arXiv:2307.07237`).

## Main declarations

- `HasArithProgIn`, `hasArithProgIn_def`, `hasArithProgIn_iff`, `HasArithProgIn.mono`:
  positive-step arithmetic progressions of length `k` inside `S : Set ℤ`.
- `HasArithProgUpTo`, `hasArithProgUpTo_def`, `hasArithProgUpTo_iff`,
  `HasArithProgUpTo.mono_length`, `HasArithProgUpTo.mono_bound`: positive-step arithmetic
  progressions of length `k` inside `S ∩ Set.Iic N` for `S : Set ℕ`.
- `mem_cantorSumsetSet_add_dilate_iff`, `cantorPrefixSum_sub_cantorDelta_mem`:
  characterization of `C_{p, α} + (p - 1) C_{p, α}` (`((p - 1) * ·) '' C_{p, α}`) and
  membership of the complement values `sₙ - Δₖ`.
- `hasArithProgIn_range_of_bounded_step`, `hasArithProgUpTo_range_of_bounded_step_nat`: every
  strictly increasing integer sequence of length `m` with adjacent gaps at most `K > 0` contains
  an arithmetic progression of length `Nat.inverseVanDerWaerden K (m / K)`.
- `cantorSumset_arithProg_ae`, `cantorSumset_arithProg_ae_const`: for every integer `p > 1` and
  Lebesgue-almost every `α ∈ (1, 2)`, for every sequence `c : ℕ → ℝ` converging to `(p - 1) / p`,
  the sumset `C_{p, α} + (p - 1) C_{p, α}` eventually contains a positive-step arithmetic
  progression of length `Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log p)⌋₊`
  inside `[0, N]`.

## Source correspondence

- `main.tex` (Section 2, lines 106–108, 110–139):
  - Lines 133–136 (Lemma 2.3): `hasArithProgIn_range_of_bounded_step`,
    `hasArithProgUpTo_range_of_bounded_step_nat`.
  - Lines 106–108, 110–139 (Theorem 2.1): `cantorPrefixSum_sub_cantorDelta_mem`,
    `cantorSumset_arithProg_ae`, `cantorSumset_arithProg_ae_const`.

## Formalization Notes

- Lemma 2.3 and Theorem 2.1 themselves hold as stated (`cantorSumset_arithProg_ae` establishes
  Theorem 2.1 for `p > 1` on a full-measure subset of `(1, 2)` independent of `c`, using `C₂ + C₂
  = ℕ` for `p = 2` and a Borel–Cantelli block-density argument together with the Lovász Local
  Lemma upper bound on `Nat.inverseVanDerWaerden` for `p ≥ 3`).
- In the proof sketch of Lemma 2.3 (`main.tex` line 136), indexing intervals `[iK, (i + 1)K)` by
  `1 ≤ i ≤ ⌊m / K⌋` after normalizing `z₁ = 0` makes the top interval `[⌊m / K⌋ K, (⌊m / K⌋ +
  1)K)` empty when `z_s = s - 1` and `K ∣ m` (witnessed by `m = 4, K = 2` in
  `lemma23_top_interval_empty_witness`); shifting the index to `0 ≤ i < ⌊m / K⌋` resolves this.
- In the proof of Theorem 2.1 (`main.tex` line 126), the complement identity writes
  `sₙ - 1 - ∑_{i=0}^{k-1} ηᵢ` in place of `sₙ - Δₖ = sₙ - 1 - ∑_{i=1}^k ηᵢ` (witnessed at
  `p = 3, α = 5 / 3, k = 1` in `theorem21_complement_index_witness`), and line 110 asserts
  `n ≥ log N / log p` when `sₙ ≤ N < s_{n+1}` (which reverses when `sₙ > pⁿ`, e.g. `p = 2, α =
  3 / 2, N = 2` in `theorem21_prefix_log_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2307_07237

open PaperLib
open scoped Pointwise

/-! ### 1. Arithmetic Progressions and Complement Membership -/

/-- A set `S : Set ℤ` contains a positive-step arithmetic progression of length `k` if there exist
`a, d : ℤ` with `0 < d` such that `a + u * d ∈ S` for all `u < k`. -/
def HasArithProgIn (S : Set ℤ) (k : ℕ) : Prop :=
  ∃ a d : ℤ, 0 < d ∧ ∀ u < k, a + (u : ℤ) * d ∈ S

/-- Definitional equality for `HasArithProgIn`. -/
theorem hasArithProgIn_def (S : Set ℤ) (k : ℕ) :
    HasArithProgIn S k = (∃ a d : ℤ, 0 < d ∧ ∀ u < k, a + (u : ℤ) * d ∈ S) :=
  rfl

/-- Characterization of `HasArithProgIn`. -/
@[simp, grind =]
theorem hasArithProgIn_iff {S : Set ℤ} {k : ℕ} :
    HasArithProgIn S k ↔ ∃ a d : ℤ, 0 < d ∧ ∀ u < k, a + (u : ℤ) * d ∈ S :=
  Iff.rfl

/-- Downward length monotonicity for `HasArithProgIn`. -/
theorem HasArithProgIn.mono {S : Set ℤ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasArithProgIn S k₂) : HasArithProgIn S k₁ := by
  obtain ⟨a, d, hd, hap⟩ := h
  exact ⟨a, d, hd, fun u hu ↦ hap u (lt_of_lt_of_le hu hk)⟩

/-- A set `S : Set ℕ` contains a positive-step arithmetic progression of length `k` up to `N` if
there exist `a, d : ℕ` with `0 < d` such that `a + u * d ∈ S` and `a + u * d ≤ N` for all
`u < k`. -/
def HasArithProgUpTo (S : Set ℕ) (k N : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ u < k, a + u * d ∈ S ∧ a + u * d ≤ N

/-- Definitional equality for `HasArithProgUpTo`. -/
theorem hasArithProgUpTo_def (S : Set ℕ) (k N : ℕ) :
    HasArithProgUpTo S k N = (∃ a d : ℕ, 0 < d ∧ ∀ u < k, a + u * d ∈ S ∧ a + u * d ≤ N) :=
  rfl

/-- Characterization of `HasArithProgUpTo`. -/
@[simp, grind =]
theorem hasArithProgUpTo_iff {S : Set ℕ} {k N : ℕ} :
    HasArithProgUpTo S k N ↔ ∃ a d : ℕ, 0 < d ∧ ∀ u < k, a + u * d ∈ S ∧ a + u * d ≤ N :=
  Iff.rfl

/-- Downward length monotonicity for `HasArithProgUpTo`. -/
theorem HasArithProgUpTo.mono_length {S : Set ℕ} {k₁ k₂ N : ℕ} (hk : k₁ ≤ k₂)
    (h : HasArithProgUpTo S k₂ N) : HasArithProgUpTo S k₁ N := by
  obtain ⟨a, d, hd, hap⟩ := h
  exact ⟨a, d, hd, fun u hu ↦ hap u (lt_of_lt_of_le hu hk)⟩

/-- Upward bound monotonicity for `HasArithProgUpTo`. -/
theorem HasArithProgUpTo.mono_bound {S : Set ℕ} {k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : HasArithProgUpTo S k N₁) : HasArithProgUpTo S k N₂ := by
  obtain ⟨a, d, hd, hap⟩ := h
  exact ⟨a, d, hd, fun u hu ↦ ⟨(hap u hu).1, (hap u hu).2.trans hN⟩⟩

/-- Membership characterization of `C_{p, α} + (p - 1) C_{p, α}`, where `(p - 1) C_{p, α}` is
the integer dilation `((p - 1) * ·) '' C_{p, α}`. -/
theorem mem_cantorSumsetSet_add_dilate_iff (p : ℕ) (α : ℝ) (n : ℕ) :
    n ∈ cantorSumsetSet p α + ((p - 1) * ·) '' cantorSumsetSet p α ↔
      ∃ x₁ ∈ cantorSumsetSet p α, ∃ x₂ ∈ cantorSumsetSet p α, x₁ + (p - 1) * x₂ = n := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨x₁, hx₁, b, hb, rfl⟩
    rcases hb with ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact ⟨x₁, hx₁, (p - 1) * x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩

/-- Complement-sum identity inside `C_{p, α} + (p - 1) C_{p, α}`: for `1 ≤ α < 2` and `k ≤ n`,
`cantorPrefixSum p α n - cantorDelta p α k` belongs to `C_{p, α} + (p - 1) C_{p, α}` and is
bounded above by `cantorPrefixSum p α n`. -/
theorem cantorPrefixSum_sub_cantorDelta_mem {p : ℕ} {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {k n : ℕ} (hkn : k ≤ n) :
    cantorPrefixSum p α n - cantorDelta p α k ∈
        cantorSumsetSet p α + ((p - 1) * ·) '' cantorSumsetSet p α ∧
      cantorDelta p α k ≤ cantorPrefixSum p α n := by
  have hxk_mem : cantorFloorSeq p α k ∈ Nat.prefixSubsetSums (cantorFloorSeq p α) (n + 1) := by
    refine Nat.mem_prefixSubsetSums_iff.mpr ⟨{k}, ?_, by simp⟩
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact Finset.mem_range.mpr (by omega)
  have hcomp_mem :
      cantorPrefixSum p α n - cantorFloorSeq p α k ∈ cantorSumsetSet p α :=
    prefixSubsetSums_subset_cantorSumsetSet p α (n + 1)
      (cantorPrefixSum_sub_mem_prefixSubsetSums p α hxk_mem)
  have hsum_mem :
      ∑ i ∈ Finset.range k, cantorFloorSeq p α i ∈ cantorSumsetSet p α :=
    prefixSubsetSums_subset_cantorSumsetSet p α k
      (Nat.mem_prefixSubsetSums_iff.mpr ⟨Finset.range k, Set.Subset.rfl, rfl⟩)
  have hxk_le_sn : cantorFloorSeq p α k ≤ cantorPrefixSum p α n := by
    rw [cantorPrefixSum_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hsub_le : (p - 1) * ∑ i ∈ Finset.range k, cantorFloorSeq p α i ≤ cantorFloorSeq p α k :=
    sub_one_mul_sum_range_le_cantorFloorSeq p hα1 hα2 k
  have hdelta_le_sn : cantorDelta p α k ≤ cantorPrefixSum p α n := by
    rw [cantorDelta_def]
    omega
  refine ⟨(mem_cantorSumsetSet_add_dilate_iff p α _).mpr ?_, hdelta_le_sn⟩
  refine ⟨cantorPrefixSum p α n - cantorFloorSeq p α k, hcomp_mem,
    ∑ i ∈ Finset.range k, cantorFloorSeq p α i, hsum_mem, ?_⟩
  rw [cantorDelta_def]
  omega

/-! ### 2. Bounded-Gap Integer Sequences -/

private lemma nat_le_toNat_sub_of_strictMono {m : ℕ} {z : Fin m → ℤ} (hz_mono : StrictMono z)
    (hm : 0 < m) :
    ∀ (j : ℕ) (hj : j < m), j ≤ (z ⟨j, hj⟩ - z ⟨0, hm⟩).toNat
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have ih := nat_le_toNat_sub_of_strictMono hz_mono hm j hj'
    have hlt : z ⟨j, hj'⟩ < z ⟨j + 1, hj⟩ := hz_mono (Nat.lt_succ_self j)
    have h0 : z ⟨0, hm⟩ ≤ z ⟨j, hj'⟩ := hz_mono.monotone (Nat.zero_le j)
    omega

/-- Any strictly increasing sequence of `m` integers with consecutive differences at most `K > 0`
contains a positive-step arithmetic progression of length `Nat.inverseVanDerWaerden K (m / K)`. -/
theorem hasArithProgIn_range_of_bounded_step {m K : ℕ} (hK : 0 < K)
    {z : Fin m → ℤ} (hz_mono : StrictMono z)
    (hz_step : ∀ (i : ℕ) (hi : i + 1 < m), z ⟨i + 1, hi⟩ - z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ K) :
    HasArithProgIn (Set.range z) (Nat.inverseVanDerWaerden K (m / K)) := by
  set q : ℕ := m / K
  by_cases hq : q = 0
  · rw [hq, Nat.inverseVanDerWaerden_zero_right]
    exact ⟨0, 1, one_pos, fun u hu ↦ False.elim (Nat.not_lt_zero u hu)⟩
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hqm : q * K ≤ m := Nat.div_mul_le_self m K
    have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hq_pos hK) hqm
    let z₀ : ℤ := z ⟨0, hm⟩
    let w : Fin m → ℕ := fun i ↦ (z i - z₀).toNat
    have hw_cast : ∀ i : Fin m, (w i : ℤ) = z i - z₀ := fun i ↦ by
      have h0 : z₀ ≤ z i := hz_mono.monotone (Nat.zero_le i.1)
      exact Int.toNat_of_nonneg (sub_nonneg.mpr h0)
    have hw_last : m - 1 ≤ w ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
      nat_le_toNat_sub_of_strictMono hz_mono hm (m - 1) (Nat.sub_lt hm one_pos)
    have hw_step : ∀ (j : ℕ) (hj : j + 1 < m),
        w ⟨j + 1, hj⟩ ≤ w ⟨j, Nat.lt_of_succ_lt hj⟩ + K := by
      intro j hj
      have h1 := hw_cast ⟨j + 1, hj⟩
      have h2 := hw_cast ⟨j, Nat.lt_of_succ_lt hj⟩
      have hs := hz_step j hj
      omega
    let S : Fin q → Finset (Fin m) := fun u ↦ Finset.univ.filter fun i : Fin m ↦ u.1 * K ≤ w i
    have hS_ne : ∀ u : Fin q, (S u).Nonempty := fun u ↦ by
      refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hu1 : (u.1 + 1) * K ≤ q * K := Nat.mul_le_mul_right K u.2
      have hu2 : u.1 * K + K ≤ m := by
        simpa [Nat.succ_mul] using hu1.trans hqm
      omega
    let j₀ : Fin q → Fin m := fun u ↦ (S u).min' (hS_ne u)
    have hj₀_lo : ∀ u : Fin q, u.1 * K ≤ w (j₀ u) := fun u ↦
      (Finset.mem_filter.mp ((S u).min'_mem (hS_ne u))).2
    have hj₀_hi : ∀ u : Fin q, w (j₀ u) < (u.1 + 1) * K := fun u ↦ by
      cases hval : (j₀ u).1 with
      | zero =>
        have hz0 : j₀ u = ⟨0, hm⟩ := Fin.ext hval
        have hw0 : w ⟨0, hm⟩ = 0 := by simp [w, z₀]
        rw [hz0, hw0]
        exact Nat.mul_pos (Nat.succ_pos u.1) hK
      | succ j =>
        have hj_lt : j < m := by
          have : (j₀ u).1 < m := (j₀ u).2
          omega
        let j' : Fin m := ⟨j, hj_lt⟩
        have hj'_notMem : j' ∉ S u := by
          intro hmem
          have hle : j₀ u ≤ j' := (S u).min'_le j' hmem
          have hle_val : (j₀ u).1 ≤ j := hle
          omega
        have hw_j' : w j' < u.1 * K := by
          by_contra hge
          push Not at hge
          exact hj'_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hge⟩)
        have hstep := hw_step j (by omega)
        have hj₀_eq : (⟨j + 1, by omega⟩ : Fin m) = j₀ u := Fin.ext hval.symm
        rw [hj₀_eq] at hstep
        have : w (j₀ u) < u.1 * K + K := lt_of_le_of_lt hstep (Nat.add_lt_add_right hw_j' K)
        simpa [Nat.succ_mul] using this
    let c : Fin q → Fin K := fun u ↦ ⟨w (j₀ u) - u.1 * K, by
      have hlo := hj₀_lo u
      have hhi := hj₀_hi u
      rw [Nat.succ_mul] at hhi
      omega⟩
    obtain ⟨r, a₀, d₀, hd₀, hap⟩ :=
      Nat.isArithProgRamsey_inverseVanDerWaerden (.inl hK) c
    refine ⟨z₀ + ((a₀ * K + r.1 : ℕ) : ℤ), ((d₀ * K : ℕ) : ℤ),
      by exact_mod_cast Nat.mul_pos hd₀ hK, ?_⟩
    intro v hv
    obtain ⟨hv_lt, hc_eq⟩ := hap v hv
    have hw_eq : w (j₀ ⟨a₀ + v * d₀, hv_lt⟩) = (a₀ * K + r.1) + v * (d₀ * K) := by
      have hlo := hj₀_lo ⟨a₀ + v * d₀, hv_lt⟩
      dsimp only at hlo
      have hval : w (j₀ ⟨a₀ + v * d₀, hv_lt⟩) - (a₀ + v * d₀) * K = r.1 :=
        congrArg Fin.val hc_eq
      have hsub : w (j₀ ⟨a₀ + v * d₀, hv_lt⟩) = (a₀ + v * d₀) * K + r.1 := by omega
      rw [hsub]
      ring
    refine ⟨j₀ ⟨a₀ + v * d₀, hv_lt⟩, ?_⟩
    have hcast := hw_cast (j₀ ⟨a₀ + v * d₀, hv_lt⟩)
    have hcast' : ((w (j₀ ⟨a₀ + v * d₀, hv_lt⟩) : ℕ) : ℤ) =
        ((a₀ * K + r.1 : ℕ) : ℤ) + (v : ℤ) * ((d₀ * K : ℕ) : ℤ) := by
      exact_mod_cast hw_eq
    linarith

/-- Natural-number bounded-interval corollary of the bounded-gap progression lemma: any strictly
increasing sequence `z : Fin m → ℕ` bounded by `N` with consecutive gaps at most `K > 0`
contains an arithmetic progression of length `Nat.inverseVanDerWaerden K (m / K)` up to `N`. -/
theorem hasArithProgUpTo_range_of_bounded_step_nat {m K N : ℕ} (hK : 0 < K)
    {z : Fin m → ℕ} (hz_mono : StrictMono z) (hz_le : ∀ i : Fin m, z i ≤ N)
    (hz_step : ∀ (i : ℕ) (hi : i + 1 < m),
      z ⟨i + 1, hi⟩ - z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ K) :
    HasArithProgUpTo (Set.range z) (Nat.inverseVanDerWaerden K (m / K)) N := by
  set L : ℕ := Nat.inverseVanDerWaerden K (m / K)
  rcases Nat.eq_zero_or_pos L with hL | hL
  · rw [hL]
    exact ⟨0, 1, one_pos, fun u hu ↦ False.elim (Nat.not_lt_zero u hu)⟩
  · have hz_int_mono : StrictMono (fun i : Fin m ↦ (z i : ℤ)) :=
      fun _ _ h ↦ Int.ofNat_lt.mpr (hz_mono h)
    have hz_int_step : ∀ (i : ℕ) (hi : i + 1 < m),
        (z ⟨i + 1, hi⟩ : ℤ) - (z ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ) ≤ K := by
      intro i hi
      have hlt : z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ z ⟨i + 1, hi⟩ :=
        (hz_mono (Nat.lt_succ_self i)).le
      have hs := hz_step i hi
      omega
    obtain ⟨a, d, hd, hap⟩ :=
      hasArithProgIn_range_of_bounded_step hK hz_int_mono hz_int_step
    obtain ⟨i₀, hi₀⟩ := hap 0 hL
    have ha_nn : 0 ≤ a := by
      have : a = (z i₀ : ℤ) := by simpa using hi₀.symm
      omega
    refine ⟨a.toNat, d.toNat, Int.lt_toNat.mpr hd, fun u hu ↦ ?_⟩
    obtain ⟨iu, hiu⟩ := hap u hu
    have hu_eq : a.toNat + u * d.toNat = z iu := by
      have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nn
      have hd_cast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
      have hint : ((a.toNat + u * d.toNat : ℕ) : ℤ) = (z iu : ℤ) := by
        push_cast
        rw [ha_cast, hd_cast]
        exact hiu.symm
      exact Int.ofNat.inj hint
    exact ⟨⟨iu, hu_eq.symm⟩, hu_eq ▸ hz_le iu⟩

/-! ### 3. Sum-Two Digit Chains and Borel–Cantelli Block Density (`p ≥ 3`) -/

private def HasTwoSumChain {p R : ℕ} (L : ℕ) (w : Fin R → Fin p) : Prop :=
  ∃ k : Fin (L + 1) → Fin (R + 1),
    k 0 = 0 ∧ StrictMono k ∧
      ∀ r : Fin L,
        ∑ i ∈ Finset.Ico (k r.castSucc : ℕ) (k r.succ : ℕ),
          (if h : i < R then (w ⟨i, h⟩ : ℕ) else 0) = 2

private lemma hasTwoSumChain_zero {p R : ℕ} (w : Fin R → Fin p) :
    HasTwoSumChain 0 w :=
  ⟨fun _ ↦ 0, rfl, fun a b hab ↦ False.elim (by omega), fun r ↦ Fin.elim0 r⟩

private def prepend1 {p R : ℕ} (hR : 1 ≤ R) (d : Fin p)
    (w : Fin (R - 1) → Fin p) : Fin R → Fin p :=
  fun i ↦ if h : i.1 = 0 then d else w ⟨i.1 - 1, by omega⟩

private lemma prepend1_zero {p R : ℕ} (hR : 1 ≤ R) (d : Fin p) (w : Fin (R - 1) → Fin p) :
    prepend1 hR d w ⟨0, hR⟩ = d := by
  simp [prepend1]

private lemma prepend1_succ {p R : ℕ} (hR : 1 ≤ R) (d : Fin p) (w : Fin (R - 1) → Fin p)
    (i : Fin (R - 1)) :
    prepend1 hR d w ⟨i.1 + 1, by omega⟩ = w i := by
  simp [prepend1]

private lemma prepend1_injective {p R : ℕ} (hR : 1 ≤ R) (d : Fin p) :
    Function.Injective (prepend1 hR d) := by
  intro w₁ w₂ h
  ext i
  have h' := congrFun h ⟨i.1 + 1, by omega⟩
  rw [prepend1_succ, prepend1_succ] at h'
  exact congrArg Fin.val h'

private def prepend2 {p R : ℕ} (hR : 2 ≤ R) (d₀ d₁ : Fin p)
    (w : Fin (R - 2) → Fin p) : Fin R → Fin p :=
  fun i ↦ if h0 : i.1 = 0 then d₀ else if h1 : i.1 = 1 then d₁ else w ⟨i.1 - 2, by omega⟩

private lemma prepend2_zero {p R : ℕ} (hR : 2 ≤ R) (d₀ d₁ : Fin p)
    (w : Fin (R - 2) → Fin p) :
    prepend2 hR d₀ d₁ w ⟨0, by omega⟩ = d₀ := by
  simp [prepend2]

private lemma prepend2_one {p R : ℕ} (hR : 2 ≤ R) (d₀ d₁ : Fin p)
    (w : Fin (R - 2) → Fin p) :
    prepend2 hR d₀ d₁ w ⟨1, hR⟩ = d₁ := by
  simp [prepend2]

private lemma prepend2_succ_succ {p R : ℕ} (hR : 2 ≤ R) (d₀ d₁ : Fin p)
    (w : Fin (R - 2) → Fin p) (i : Fin (R - 2)) :
    prepend2 hR d₀ d₁ w ⟨i.1 + 2, by omega⟩ = w i := by
  simp [prepend2]

private lemma prepend2_injective {p R : ℕ} (hR : 2 ≤ R) (d₀ d₁ : Fin p) :
    Function.Injective (prepend2 hR d₀ d₁) := by
  intro w₁ w₂ h
  ext i
  have h' := congrFun h ⟨i.1 + 2, by omega⟩
  rw [prepend2_succ_succ, prepend2_succ_succ] at h'
  exact congrArg Fin.val h'

private lemma hasTwoSumChain_prepend1 {p R L : ℕ} (hp : 3 ≤ p) (hR : 1 ≤ R)
    {w : Fin (R - 1) → Fin p} (hw : HasTwoSumChain L w) :
    HasTwoSumChain (L + 1) (prepend1 hR ⟨2, by omega⟩ w) := by
  obtain ⟨k, hk0, hk_mono, hk_sum⟩ := hw
  let k' : Fin (L + 2) → Fin (R + 1) := Fin.cons 0 fun r ↦ ⟨(k r).1 + 1, by omega⟩
  refine ⟨k', rfl, ?_, fun r ↦ ?_⟩
  · intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact False.elim (lt_irrefl 0 hab)
      · change (0 : ℕ) < (k b').1 + 1
        omega
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact False.elim (Nat.not_lt_zero _ hab)
      · have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        change (k a').1 + 1 < (k b').1 + 1
        exact Nat.add_lt_add_right (hk_mono hlt) 1
  · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have hk0_val : (k 0 : ℕ) = 0 := congrArg Fin.val hk0
      have hico : Finset.Ico (k' (0 : Fin (L + 1)).castSucc : ℕ)
          (k' (0 : Fin (L + 1)).succ : ℕ) = {0} := by
        change Finset.Ico 0 ((k 0).1 + 1) = {0}
        rw [hk0_val, Nat.zero_add, Nat.Ico_zero_eq_range, Finset.range_one]
      rw [hico, Finset.sum_singleton]
      split_ifs
      · exact congrArg Fin.val (prepend1_zero hR ⟨2, by omega⟩ w)
      · omega
    · have hcast : r'.succ.castSucc = r'.castSucc.succ := rfl
      have hshift :
          Finset.Ico (k' r'.succ.castSucc : ℕ) (k' r'.succ.succ : ℕ) =
            (Finset.Ico (k r'.castSucc : ℕ) (k r'.succ : ℕ)).image (· + 1) := by
        ext x
        simp only [hcast, k', Fin.cons_succ, Finset.mem_Ico, Finset.mem_image]
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hcongr : ∀ y ∈ Finset.Ico (k r'.castSucc : ℕ) (k r'.succ : ℕ),
          (if h : y + 1 < R then
              ((prepend1 hR ⟨2, by omega⟩ w ⟨y + 1, h⟩ : Fin p) : ℕ)
            else 0) =
            (if h : y < R - 1 then (w ⟨y, h⟩ : ℕ) else 0) := by
        intro y _
        split_ifs with hy1 hy2 hy2
        · exact congrArg Fin.val (prepend1_succ hR ⟨2, by omega⟩ w ⟨y, hy2⟩)
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hcongr]
      exact hk_sum r'

private lemma hasTwoSumChain_prepend2 {p R L : ℕ} (hR : 2 ≤ R) {d₀ d₁ : Fin p}
    (hd : (d₀ : ℕ) + (d₁ : ℕ) = 2) {w : Fin (R - 2) → Fin p} (hw : HasTwoSumChain L w) :
    HasTwoSumChain (L + 1) (prepend2 hR d₀ d₁ w) := by
  obtain ⟨k, hk0, hk_mono, hk_sum⟩ := hw
  let k' : Fin (L + 2) → Fin (R + 1) := Fin.cons 0 fun r ↦ ⟨(k r).1 + 2, by omega⟩
  refine ⟨k', rfl, ?_, fun r ↦ ?_⟩
  · intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact False.elim (lt_irrefl 0 hab)
      · change (0 : ℕ) < (k b').1 + 2
        omega
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact False.elim (Nat.not_lt_zero _ hab)
      · have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        change (k a').1 + 2 < (k b').1 + 2
        exact Nat.add_lt_add_right (hk_mono hlt) 2
  · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have hk0_val : (k 0 : ℕ) = 0 := congrArg Fin.val hk0
      have hico : Finset.Ico (k' (0 : Fin (L + 1)).castSucc : ℕ)
          (k' (0 : Fin (L + 1)).succ : ℕ) = Finset.range 2 := by
        change Finset.Ico 0 ((k 0).1 + 2) = Finset.range 2
        rw [hk0_val, Nat.zero_add, Nat.Ico_zero_eq_range]
      rw [hico, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : (if h : 0 < R then (prepend2 hR d₀ d₁ w ⟨0, h⟩ : ℕ) else 0) = (d₀ : ℕ) := by
        split_ifs
        · exact congrArg Fin.val (prepend2_zero hR d₀ d₁ w)
        · omega
      have h1 : (if h : 1 < R then (prepend2 hR d₀ d₁ w ⟨1, h⟩ : ℕ) else 0) = (d₁ : ℕ) := by
        split_ifs
        · exact congrArg Fin.val (prepend2_one hR d₀ d₁ w)
        · omega
      rw [h0, h1]
      exact hd
    · have hcast : r'.succ.castSucc = r'.castSucc.succ := rfl
      have hshift :
          Finset.Ico (k' r'.succ.castSucc : ℕ) (k' r'.succ.succ : ℕ) =
            (Finset.Ico (k r'.castSucc : ℕ) (k r'.succ : ℕ)).image (· + 2) := by
        ext x
        simp only [hcast, k', Fin.cons_succ, Finset.mem_Ico, Finset.mem_image]
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨x - 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hcongr : ∀ y ∈ Finset.Ico (k r'.castSucc : ℕ) (k r'.succ : ℕ),
          (if h : y + 2 < R then
              ((prepend2 hR d₀ d₁ w ⟨y + 2, h⟩ : Fin p) : ℕ)
            else 0) =
            (if h : y < R - 2 then (w ⟨y, h⟩ : ℕ) else 0) := by
        intro y _
        split_ifs with hy1 hy2 hy2
        · exact congrArg Fin.val (prepend2_succ_succ hR d₀ d₁ w ⟨y, hy2⟩)
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hcongr]
      exact hk_sum r'

private lemma exists_finset_hasTwoSumChain {p : ℕ} (hp : 3 ≤ p) :
    ∀ L R : ℕ, 2 * L ≤ R →
      ∃ S : Finset (Fin R → Fin p),
        (∀ w ∈ S, HasTwoSumChain L w) ∧ (p + 2) ^ L * p ^ (R - 2 * L) ≤ S.card
  | 0, R, _ => by
    refine ⟨Finset.univ, fun w _ ↦ hasTwoSumChain_zero w, ?_⟩
    simp [Finset.card_univ, Fintype.card_fin]
  | L + 1, R, hLR => by
    have hR2 : 2 ≤ R := by omega
    have hR1 : 1 ≤ R := by omega
    obtain ⟨S₁, hS₁_chain, hS₁_card⟩ :=
      exists_finset_hasTwoSumChain hp L (R - 1) (by omega)
    obtain ⟨S₂, hS₂_chain, hS₂_card⟩ :=
      exists_finset_hasTwoSumChain hp L (R - 2) (by omega)
    let f₁ : (Fin (R - 1) → Fin p) ↪ (Fin R → Fin p) :=
      ⟨prepend1 hR1 ⟨2, by omega⟩, prepend1_injective hR1 _⟩
    let f₂ : (Fin (R - 2) → Fin p) ↪ (Fin R → Fin p) :=
      ⟨prepend2 hR2 ⟨0, by omega⟩ ⟨2, by omega⟩, prepend2_injective hR2 _ _⟩
    let f₃ : (Fin (R - 2) → Fin p) ↪ (Fin R → Fin p) :=
      ⟨prepend2 hR2 ⟨1, by omega⟩ ⟨1, by omega⟩, prepend2_injective hR2 _ _⟩
    let T₁ := S₁.map f₁
    let T₂ := S₂.map f₂
    let T₃ := S₂.map f₃
    have hd12 : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      rintro w hw1 hw2
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_map.mp hw1
      obtain ⟨w₂, _, hw_eq⟩ := Finset.mem_map.mp hw2
      have h0 : (f₂ w₂ ⟨0, hR1⟩ : ℕ) = (f₁ w₁ ⟨0, hR1⟩ : ℕ) :=
        congrArg Fin.val (congrFun hw_eq ⟨0, hR1⟩)
      change (prepend2 hR2 ⟨0, by omega⟩ ⟨2, by omega⟩ w₂ ⟨0, by omega⟩ : ℕ) =
          (prepend1 hR1 ⟨2, by omega⟩ w₁ ⟨0, hR1⟩ : ℕ) at h0
      rw [prepend2_zero, prepend1_zero] at h0
      norm_num at h0
    have hd13 : Disjoint T₁ T₃ := by
      rw [Finset.disjoint_left]
      rintro w hw1 hw3
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_map.mp hw1
      obtain ⟨w₃, _, hw_eq⟩ := Finset.mem_map.mp hw3
      have h0 : (f₃ w₃ ⟨0, hR1⟩ : ℕ) = (f₁ w₁ ⟨0, hR1⟩ : ℕ) :=
        congrArg Fin.val (congrFun hw_eq ⟨0, hR1⟩)
      change (prepend2 hR2 ⟨1, by omega⟩ ⟨1, by omega⟩ w₃ ⟨0, by omega⟩ : ℕ) =
          (prepend1 hR1 ⟨2, by omega⟩ w₁ ⟨0, hR1⟩ : ℕ) at h0
      rw [prepend2_zero, prepend1_zero] at h0
      norm_num at h0
    have hd23 : Disjoint T₂ T₃ := by
      rw [Finset.disjoint_left]
      rintro w hw2 hw3
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_map.mp hw2
      obtain ⟨w₃, _, hw_eq⟩ := Finset.mem_map.mp hw3
      have h0 : (f₃ w₃ ⟨0, hR1⟩ : ℕ) = (f₂ w₂ ⟨0, hR1⟩ : ℕ) :=
        congrArg Fin.val (congrFun hw_eq ⟨0, hR1⟩)
      change (prepend2 hR2 ⟨1, by omega⟩ ⟨1, by omega⟩ w₃ ⟨0, by omega⟩ : ℕ) =
          (prepend2 hR2 ⟨0, by omega⟩ ⟨2, by omega⟩ w₂ ⟨0, by omega⟩ : ℕ) at h0
      rw [prepend2_zero, prepend2_zero] at h0
      norm_num at h0
    refine ⟨T₁ ∪ (T₂ ∪ T₃), fun w hw ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hw1 | hw23
      · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp hw1
        exact hasTwoSumChain_prepend1 hp hR1 (hS₁_chain w₁ hw₁)
      · rcases Finset.mem_union.mp hw23 with hw2 | hw3
        · obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_map.mp hw2
          exact hasTwoSumChain_prepend2 hR2 (by simp) (hS₂_chain w₂ hw₂)
        · obtain ⟨w₃, hw₃, rfl⟩ := Finset.mem_map.mp hw3
          exact hasTwoSumChain_prepend2 hR2 (by simp) (hS₂_chain w₃ hw₃)
    · have hcard : (T₁ ∪ (T₂ ∪ T₃)).card = S₁.card + 2 * S₂.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.card_union_of_disjoint hd23, Finset.card_map, Finset.card_map,
          Finset.card_map]
        ring
      have hpow1 : p ^ (R - 1 - 2 * L) = p * p ^ (R - 2 * (L + 1)) := by
        rw [show R - 1 - 2 * L = (R - 2 * (L + 1)) + 1 by omega, pow_succ']
      have hpow2 : p ^ (R - 2 - 2 * L) = p ^ (R - 2 * (L + 1)) := by
        congr 1
        omega
      rw [hpow1] at hS₁_card
      rw [hpow2] at hS₂_card
      calc
        (p + 2) ^ (L + 1) * p ^ (R - 2 * (L + 1))
          = (p + 2) ^ L * p * p ^ (R - 2 * (L + 1)) +
              2 * ((p + 2) ^ L * p ^ (R - 2 * (L + 1))) := by
              rw [pow_succ']
              ring
        _ ≤ S₁.card + 2 * S₂.card := by nlinarith
        _ = (T₁ ∪ (T₂ ∪ T₃)).card := hcard.symm

private def HasBlockTwoSumChain (p : ℕ) [NeZero p] (M L : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Ico (0 : ℝ) 1 ∧
    ∃ j : Fin M, HasTwoSumChain L (fun t : Fin (2 * L) ↦ Real.digits x p (j.1 * (2 * L) + t.1))

private lemma volume_not_hasBlockTwoSumChain_le {p : ℕ} [NeZero p] (hp : 3 ≤ p) (M L : ℕ) :
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | ¬ HasBlockTwoSumChain p M L x} ≤
      ENNReal.ofReal ((1 - ((p + 2 : ℝ) / (p : ℝ) ^ 2) ^ L) ^ M) := by
  classical
  obtain ⟨S, hS_chain, hS_card⟩ := exists_finset_hasTwoSumChain hp L (2 * L) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hS_card
  let B : Finset (Fin (2 * L) → Fin p) := Finset.univ \ S
  let blockEquiv : (Fin M → Fin (2 * L) → Fin p) ≃ (Fin (M * (2 * L)) → Fin p) :=
    (Equiv.curry (Fin M) (Fin (2 * L)) (Fin p)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin p)))
  let W_bad : Finset (Fin (M * (2 * L)) → Fin p) :=
    (Fintype.piFinset fun _ : Fin M ↦ B).map blockEquiv.toEmbedding
  have hsub : {x ∈ Set.Ico (0 : ℝ) 1 | ¬ HasBlockTwoSumChain p M L x} ⊆
      ⋃ w ∈ W_bad, Real.radixCylinder p w := by
    intro x hx
    rcases hx with ⟨hxIco, hx_not⟩
    let w : Fin (M * (2 * L)) → Fin p := fun i ↦ Real.digits x p i.1
    have hw_mem : w ∈ W_bad := by
      refine Finset.mem_map.mpr ⟨blockEquiv.symm w, Fintype.mem_piFinset.mpr fun j ↦ ?_,
        blockEquiv.apply_symm_apply w⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS ↦ hx_not ⟨hxIco, j, ?_⟩⟩
      have heq : blockEquiv.symm w j =
          fun t : Fin (2 * L) ↦ Real.digits x p (j.1 * (2 * L) + t.1) := by
        ext t
        have hval : (finProdFinEquiv (j, t) : ℕ) = j.1 * (2 * L) + t.1 := by
          simp [finProdFinEquiv, add_comm, mul_comm]
        simp [blockEquiv, w, hval]
      rw [← heq]
      exact hS_chain _ hjS
    exact Set.mem_biUnion hw_mem ⟨hxIco, fun _ ↦ rfl⟩
  have hmeas_bad : MeasureTheory.volume (⋃ w ∈ W_bad, Real.radixCylinder p w) =
      (W_bad.card : ENNReal) * ENNReal.ofReal (1 / (p : ℝ) ^ (M * (2 * L))) := by
    rw [MeasureTheory.measure_biUnion_finset
      ((Real.pairwiseDisjoint_radixCylinder p (M * (2 * L))).subset (Set.subset_univ _))
      (fun w _ ↦ Real.measurableSet_radixCylinder p w)]
    simp [Real.volume_radixCylinder]
  have hS_le : (p + 2) ^ L ≤ p ^ (2 * L) := by
    calc
      (p + 2) ^ L ≤ S.card := hS_card
      _ ≤ (Finset.univ : Finset (Fin (2 * L) → Fin p)).card := Finset.card_le_univ S
      _ = p ^ (2 * L) := by simp [Fintype.card_fin]
  have hB_card : B.card ≤ p ^ (2 * L) - (p + 2) ^ L := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hW_card : W_bad.card ≤ (p ^ (2 * L) - (p + 2) ^ L) ^ M := by
    rw [Finset.card_map, Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left hB_card M
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2L_pos : (0 : ℝ) < (p : ℝ) ^ (2 * L) := pow_pos hp_pos (2 * L)
  have hreal_eq :
      ((p ^ (2 * L) - (p + 2) ^ L : ℕ) : ℝ) ^ M * (1 / (p : ℝ) ^ (M * (2 * L))) =
        (1 - ((p + 2 : ℝ) / (p : ℝ) ^ 2) ^ L) ^ M := by
    rw [Nat.cast_sub hS_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    have hpowM : (1 / (p : ℝ) ^ (M * (2 * L))) = (1 / (p : ℝ) ^ (2 * L)) ^ M := by
      rw [mul_comm M (2 * L), pow_mul, one_div_pow]
    rw [hpowM, ← mul_pow]
    congr 1
    rw [sub_mul, one_div, mul_inv_cancel₀ hp2L_pos.ne', div_pow, ← pow_mul, mul_comm 2 L,
      div_eq_mul_inv]
  calc
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | ¬ HasBlockTwoSumChain p M L x}
      ≤ MeasureTheory.volume (⋃ w ∈ W_bad, Real.radixCylinder p w) :=
        MeasureTheory.measure_mono hsub
    _ = (W_bad.card : ENNReal) * ENNReal.ofReal (1 / (p : ℝ) ^ (M * (2 * L))) := hmeas_bad
    _ ≤ (((p ^ (2 * L) - (p + 2) ^ L) ^ M : ℕ) : ENNReal) *
          ENNReal.ofReal (1 / (p : ℝ) ^ (M * (2 * L))) := by
        gcongr
    _ = ENNReal.ofReal (((p ^ (2 * L) - (p + 2) ^ L : ℕ) : ℝ) ^ M *
          (1 / (p : ℝ) ^ (M * (2 * L)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
    _ = ENNReal.ofReal ((1 - ((p + 2 : ℝ) / (p : ℝ) ^ 2) ^ L) ^ M) := by rw [hreal_eq]

private noncomputable def chainScale (p : ℕ) : ℝ :=
  (1 / Real.log ((p : ℝ) - 1) + 1 / Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2))) / 2

private lemma chainScale_bounds {p : ℕ} (hp : 3 ≤ p) :
    0 < 1 / Real.log ((p : ℝ) - 1) ∧
      1 / Real.log ((p : ℝ) - 1) < chainScale p ∧
      chainScale p < 1 / Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (1 : ℝ) < (p : ℝ) ^ 2 / ((p : ℝ) + 2) := by
    rw [one_lt_div (by positivity)]
    nlinarith
  have h2 : (p : ℝ) ^ 2 / ((p : ℝ) + 2) < (p : ℝ) - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlog1 : 0 < Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) := Real.log_pos h1
  have hlog_lt : Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) < Real.log ((p : ℝ) - 1) :=
    Real.log_lt_log (by positivity) h2
  have hlog2 : 0 < Real.log ((p : ℝ) - 1) := hlog1.trans hlog_lt
  have hinv_lt : 1 / Real.log ((p : ℝ) - 1) < 1 / Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) :=
    one_div_lt_one_div_of_lt hlog1 hlog_lt
  refine ⟨one_div_pos.mpr hlog2, ?_, ?_⟩ <;> simp only [chainScale] <;> linarith

private noncomputable def chainLen (p n : ℕ) : ℕ :=
  ⌊chainScale p * Real.log n⌋₊

private noncomputable def chainBlocks (p n : ℕ) : ℕ :=
  n / (2 * chainLen p n)

private lemma tendsto_chainLen {p : ℕ} (hp : 3 ≤ p) :
    Filter.Tendsto (chainLen p) Filter.atTop Filter.atTop := by
  have hθ : 0 < chainScale p := (chainScale_bounds hp).1.trans (chainScale_bounds hp).2.1
  have hreal : Filter.Tendsto (fun n : ℕ ↦ chainScale p * Real.log n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hθ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact Filter.Tendsto.comp tendsto_nat_floor_atTop hreal

private lemma ae_eventually_hasBlockTwoSumChain {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ico (0 : ℝ) 1 →
        ∀ᶠ n in Filter.atTop, HasBlockTwoSumChain p (chainBlocks p n) (chainLen p n) x := by
  let q : ℝ := ((p : ℝ) + 2) / (p : ℝ) ^ 2
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hq_inv : q⁻¹ = (p : ℝ) ^ 2 / ((p : ℝ) + 2) := by
    simp [q, inv_div]
  have hθ_pos : 0 < chainScale p := (chainScale_bounds hp).1.trans (chainScale_bounds hp).2.1
  have hθ_lt : chainScale p < 1 / Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) :=
    (chainScale_bounds hp).2.2
  have hlog_inv_pos : 0 < Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]
    nlinarith
  let η : ℝ := chainScale p * Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2))
  have hη_pos : 0 < η := mul_pos hθ_pos hlog_inv_pos
  have hη_lt : η < 1 := by
    simpa [η, mul_one_div] using (lt_div_iff₀ hlog_inv_pos).mp hθ_lt
  let δ : ℝ := (1 - η) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlog_o : (fun n : ℕ ↦ Real.log n) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ δ :=
    (isLittleO_log_rpow_atTop hδ_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have hL_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ chainLen p n :=
    (tendsto_chainLen hp).eventually_ge_atTop 1
  have hlog_bound : ∀ᶠ n : ℕ in Filter.atTop,
      2 * chainScale p * Real.log n ≤ (n : ℝ) ^ δ / 2 := by
    have hconst : 0 < (1 / (4 * chainScale p)) := by positivity
    filter_upwards [(hlog_o.bound hconst), Filter.eventually_ge_atTop 2] with n hn hn2
    have hnn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnr : 0 ≤ (n : ℝ) ^ δ := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnr] at hn
    calc
      2 * chainScale p * Real.log n
        ≤ 2 * chainScale p * ((1 / (4 * chainScale p)) * (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (n : ℝ) ^ δ / 2 := by
          have : chainScale p ≠ 0 := hθ_pos.ne'
          field_simp [this]
          ring
  have hdiv_ge2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 - δ) / 2 := by
    have h1δ : 0 < 1 - δ := by dsimp only [δ]; linarith
    have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const zero_lt_two
        ((tendsto_rpow_atTop h1δ).comp tendsto_natCast_atTop_atTop)
    exact htend.eventually_ge_atTop 2
  let bound : ℕ → ℝ := fun n ↦ Real.exp (- (1 / 4 : ℝ) * (n : ℝ) ^ δ)
  have h_ev_le : ∀ᶠ n : ℕ in Filter.atTop,
      (1 - q ^ chainLen p n) ^ chainBlocks p n ≤ bound n := by
    filter_upwards [hL_ge1, hlog_bound, hdiv_ge2, Filter.eventually_ge_atTop 2] with
      n hL1 hlogb hdiv2 hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hqL_nonneg : 0 ≤ 1 - q ^ chainLen p n := by
      have : q ^ chainLen p n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt.le
      linarith
    have hexp1 : (1 - q ^ chainLen p n) ^ chainBlocks p n ≤
        Real.exp (- ((chainBlocks p n : ℝ) * q ^ chainLen p n)) := by
      calc
        (1 - q ^ chainLen p n) ^ chainBlocks p n
          ≤ (Real.exp (- q ^ chainLen p n)) ^ chainBlocks p n :=
            pow_le_pow_left₀ hqL_nonneg (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (- ((chainBlocks p n : ℝ) * q ^ chainLen p n)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have hL_le : (chainLen p n : ℝ) ≤ chainScale p * Real.log n :=
      Nat.floor_le (mul_nonneg hθ_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    have hqL_ge : (n : ℝ) ^ (- η) ≤ q ^ chainLen p n := by
      have h1 : (n : ℝ) ^ (- η) = Real.exp (- (chainScale p * Real.log n) *
          Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2))) := by
        rw [Real.rpow_def_of_pos hn_pos]
        congr 1
        simp only [η]
        ring
      have h2 : q ^ chainLen p n =
          Real.exp (- (chainLen p n : ℝ) * Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, ← hq_inv, Real.log_inv]
        ring_nf
      rw [h1, h2, Real.exp_le_exp]
      have : (chainLen p n : ℝ) * Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) ≤
          chainScale p * Real.log n * Real.log ((p : ℝ) ^ 2 / ((p : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hL_le hlog_inv_pos.le
      linarith
    have hM_ge : (n : ℝ) ^ (1 - δ) / 2 ≤ (chainBlocks p n : ℝ) := by
      have h2L_pos : 0 < 2 * chainLen p n := by omega
      have hnat : n < (chainBlocks p n + 1) * (2 * chainLen p n) := by
        simpa [chainBlocks, Nat.add_one_mul] using Nat.lt_div_mul_add h2L_pos
      have hreal_lt : (n : ℝ) < ((chainBlocks p n : ℝ) + 1) * (2 * (chainLen p n : ℝ)) := by
        exact_mod_cast hnat
      have h2L_real_pos : (0 : ℝ) < 2 * (chainLen p n : ℝ) := by positivity
      have hdiv_lt : (n : ℝ) / (2 * (chainLen p n : ℝ)) - 1 < (chainBlocks p n : ℝ) := by
        have := (div_lt_iff₀ h2L_real_pos).mpr hreal_lt
        linarith
      have h2L_le : 2 * (chainLen p n : ℝ) ≤ (n : ℝ) ^ δ / 2 := by
        calc
          2 * (chainLen p n : ℝ) ≤ 2 * (chainScale p * Real.log n) := by linarith
          _ = 2 * chainScale p * Real.log n := by ring
          _ ≤ (n : ℝ) ^ δ / 2 := hlogb
      have hratio : 2 * (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) / (2 * (chainLen p n : ℝ)) := by
        rw [le_div_iff₀ h2L_real_pos]
        calc
          2 * (n : ℝ) ^ (1 - δ) * (2 * (chainLen p n : ℝ))
            ≤ 2 * (n : ℝ) ^ (1 - δ) * ((n : ℝ) ^ δ / 2) :=
              mul_le_mul_of_nonneg_left h2L_le (by positivity)
          _ = (n : ℝ) ^ ((1 - δ) + δ) := by
              rw [Real.rpow_add hn_pos]
              ring
          _ = (n : ℝ) := by
              simp
      have hhalf : (n : ℝ) ^ (1 - δ) / 2 + 1 ≤ 2 * (n : ℝ) ^ (1 - δ) := by linarith
      linarith
    have hprod_ge : (1 / 4 : ℝ) * (n : ℝ) ^ δ ≤ (chainBlocks p n : ℝ) * q ^ chainLen p n := by
      calc
        (1 / 4 : ℝ) * (n : ℝ) ^ δ
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 - δ) + (- η))) := by
              have : (1 - δ) + (- η) = δ := by simp only [δ]; ring
              rw [this]
              ring
        _ = ((n : ℝ) ^ (1 - δ) / 2) * (n : ℝ) ^ (- η) / 2 := by
              rw [Real.rpow_add hn_pos]
              ring
        _ ≤ ((n : ℝ) ^ (1 - δ) / 2) * (n : ℝ) ^ (- η) := by
              have : 0 ≤ ((n : ℝ) ^ (1 - δ) / 2) * (n : ℝ) ^ (- η) := by positivity
              linarith
        _ ≤ (chainBlocks p n : ℝ) * q ^ chainLen p n :=
              mul_le_mul hM_ge hqL_ge (by positivity) (by positivity)
    exact hexp1.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_o : bound =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) := by
    have h0 : (fun y : ℝ ↦ Real.exp (- (1 / 4 : ℝ) * y)) =o[Filter.atTop]
        fun y : ℝ ↦ y ^ (- (2 / δ)) :=
      isLittleO_exp_neg_mul_rpow_atTop (by norm_num) (- (2 / δ))
    have htend_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    refine (h0.comp_tendsto htend_rpow).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    change ((n : ℝ) ^ δ) ^ (- (2 / δ)) = (n : ℝ) ^ (-2 : ℝ)
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp [hδ_pos.ne']
  have hsum_inv2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    simp [Real.rpow_neg (Nat.cast_nonneg _), (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two]
  have hsum_bound : Summable bound := by
    refine Summable.of_norm_bounded_eventually_nat hsum_inv2 ?_
    filter_upwards [hexp_o.bound zero_lt_one] with n hn
    simpa [bound, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) (-2 : ℝ))] using hn
  have hsum_main : Summable (fun n : ℕ ↦ (1 - q ^ chainLen p n) ^ chainBlocks p n) := by
    refine Summable.of_norm_bounded_eventually_nat hsum_bound ?_
    filter_upwards [h_ev_le] with n hn
    have hnn : 0 ≤ (1 - q ^ chainLen p n) ^ chainBlocks p n :=
      pow_nonneg (by have : q ^ chainLen p n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt.le; linarith) _
    simpa [bound, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le] using hn
  have htsum_ne_top :
      (∑' n : ℕ, MeasureTheory.volume
          {x ∈ Set.Ico (0 : ℝ) 1 |
            ¬ HasBlockTwoSumChain p (chainBlocks p n) (chainLen p n) x}) ≠
        (⊤ : ENNReal) := by
    refine ne_top_of_le_ne_top hsum_main.tsum_ofReal_ne_top ?_
    exact tsum_le_tsum fun n ↦ volume_not_hasBlockTwoSumChain_le hp (chainBlocks p n)
      (chainLen p n)
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with x hx hxIco
  filter_upwards [hx] with n hn
  by_contra hnot
  exact hn ⟨hxIco, hnot⟩

/-! ### 4. Main Quantitative Arithmetic Progression Theorem -/

private lemma cantorPrefixSum_le_of_floor_div {p : ℕ} (hp : 3 ≤ p) {α : ℝ}
    (hα2 : α < 2) {N : ℕ} (hN : p ≤ N) :
    cantorPrefixSum p α (⌊Real.log N / Real.log p⌋₊ - 1) ≤ N := by
  set m : ℕ := ⌊Real.log N / Real.log p⌋₊
  have hp1 : 1 < p := by omega
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_real
  have hN_real : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_pos : 1 ≤ m := by
    rw [Nat.one_le_floor_iff, one_le_div hlogp_pos]
    exact Real.log_le_log (by positivity) hN_real
  have hpow_le : p ^ m ≤ N := by
    have hm_le : (m : ℝ) ≤ Real.log N / Real.log p :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlogp_pos.le)
    have hmul : (m : ℝ) * Real.log p ≤ Real.log N := (le_div_iff₀ hlogp_pos).mp hm_le
    have hexp : Real.exp ((m : ℝ) * Real.log p) ≤ N := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log hNpos] at this
    have hpow_real : ((p ^ m : ℕ) : ℝ) = Real.exp ((m : ℝ) * Real.log p) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      ring_nf
    exact_mod_cast hpow_real ▸ hexp
  have hsum_geom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (p - 1) * p ^ i + 1 = p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have : (p - 1) * p ^ k + p ^ k = p * p ^ k := by
        cases p with
        | zero => omega
        | succ p' =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
  have hterm : ∀ i : ℕ, cantorFloorSeq p α i ≤ (p - 1) * p ^ i := fun i ↦ by
    have hlt_real : (p : ℝ) ^ i * α < ((2 * p ^ i : ℕ) : ℝ) := by
      push_cast
      nlinarith [pow_pos (by positivity : (0 : ℝ) < p) i]
    have hlt_nat : cantorFloorSeq p α i < 2 * p ^ i :=
      Nat.floor_lt' (by positivity) |>.mpr hlt_real
    have h2p : 2 ≤ p - 1 := by omega
    calc
      cantorFloorSeq p α i ≤ 2 * p ^ i := hlt_nat.le
      _ ≤ (p - 1) * p ^ i := Nat.mul_le_mul_right _ h2p
  have hsum_le : cantorPrefixSum p α (m - 1) ≤ ∑ i ∈ Finset.range m, (p - 1) * p ^ i := by
    rw [cantorPrefixSum_def, Nat.sub_add_cancel hm_pos]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hgeom := hsum_geom m
  omega

private lemma eventually_inverseVanDerWaerden_lt_chainLen {p : ℕ} (hp : 3 ≤ p) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Nat.inverseVanDerWaerden (p - 1) (2 * n) < chainLen p n := by
  have hθ_gt : 1 / Real.log ((p : ℝ) - 1) < chainScale p := (chainScale_bounds hp).2.1
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((p : ℝ) - 1) := Real.log_pos (by linarith)
  let μ : ℝ := chainScale p * Real.log ((p : ℝ) - 1)
  have hμ_gt : 1 < μ := by
    calc
      (1 : ℝ) = (1 / Real.log ((p : ℝ) - 1)) * Real.log ((p : ℝ) - 1) :=
        (one_div_mul_cancel hlog_pos.ne').symm
      _ < chainScale p * Real.log ((p : ℝ) - 1) :=
        mul_lt_mul_of_pos_right hθ_gt hlog_pos
  let ε : ℝ := (μ - 1) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hlog_sq_o : (fun n : ℕ ↦ (Real.log n) ^ 2) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ε := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have hL_ge2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ chainLen p n :=
    (tendsto_chainLen hp).eventually_ge_atTop 2
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (chainLen p n) ^ 2 * (2 * n) ≤ (p - 1) ^ (chainLen p n - 1) := by
    have hθ_pos : 0 < chainScale p := (chainScale_bounds hp).1.trans (chainScale_bounds hp).2.1
    have hlog_le : ∀ᶠ n : ℕ in Filter.atTop,
        8 * (chainScale p) ^ 2 * (Real.log n) ^ 2 ≤ ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ ε := by
      have hc2_pos : 0 < ((p : ℝ) - 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hp1R (-2)
      have hc2 : 0 < ((p : ℝ) - 1) ^ (-2 : ℝ) / (8 * (chainScale p) ^ 2) := by positivity
      filter_upwards [hlog_sq_o.bound hc2, Filter.eventually_ge_atTop 1] with n hn _
      have hsq_nn : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
      have hr_nn : 0 ≤ (n : ℝ) ^ ε := by positivity
      rw [Real.norm_of_nonneg hsq_nn, Real.norm_of_nonneg hr_nn] at hn
      calc
        8 * (chainScale p) ^ 2 * (Real.log n) ^ 2
          ≤ 8 * (chainScale p) ^ 2 * (((p : ℝ) - 1) ^ (-2 : ℝ) / (8 * (chainScale p) ^ 2) *
              (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ ε := by
            have hcs : chainScale p ≠ 0 := hθ_pos.ne'
            field_simp [hcs]
    filter_upwards [hL_ge2, hlog_le, Filter.eventually_ge_atTop 2] with n hL2 hlogb hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hL_le : (chainLen p n : ℝ) ≤ chainScale p * Real.log n :=
      Nat.floor_le (mul_nonneg hθ_pos.le (Real.log_nonneg hn_ge1))
    have hL_gt : chainScale p * Real.log n - 1 < (chainLen p n : ℝ) :=
      Nat.sub_one_lt_floor _
    have hpow_ge : ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ (1 + ε) ≤
        (((p - 1) ^ (chainLen p n - 1) : ℕ) : ℝ) := by
      have hexp_ge : chainScale p * Real.log n - 2 ≤ ((chainLen p n - 1 : ℕ) : ℝ) := by
        have : ((chainLen p n - 1 : ℕ) : ℝ) = (chainLen p n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hc2_nn : 0 ≤ ((p : ℝ) - 1) ^ (-2 : ℝ) := Real.rpow_nonneg hp1R.le (-2)
      have h1 : ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ (1 + ε) ≤
          ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ μ := by
        refine mul_le_mul_of_nonneg_left ?_ hc2_nn
        have h1e : 1 + ε ≤ μ := by dsimp only [ε]; linarith
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 h1e
      have h2 : ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ μ =
          Real.exp ((chainScale p * Real.log n - 2) * Real.log ((p : ℝ) - 1)) := by
        rw [Real.rpow_def_of_pos hp1R, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
        congr 1
        simp only [μ]
        ring
      have h3 : (((p - 1) ^ (chainLen p n - 1) : ℕ) : ℝ) =
          Real.exp (((chainLen p n - 1 : ℕ) : ℝ) * Real.log ((p : ℝ) - 1)) := by
        rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_natCast,
          Real.rpow_def_of_pos hp1R, mul_comm]
      rw [h3]
      refine h1.trans ?_
      rw [h2, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right hexp_ge hlog_pos.le
    have h4_le : ((4 * (chainLen p n) ^ 2 * (2 * n) : ℕ) : ℝ) ≤
        ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ (1 + ε) := by
      push_cast
      calc
        4 * (chainLen p n : ℝ) ^ 2 * (2 * (n : ℝ))
          ≤ 4 * (chainScale p * Real.log n) ^ 2 * (2 * (n : ℝ)) := by
            have : (chainLen p n : ℝ) ^ 2 ≤ (chainScale p * Real.log n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
            nlinarith
        _ = (8 * (chainScale p) ^ 2 * (Real.log n) ^ 2) * (n : ℝ) := by ring
        _ ≤ (((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ ε) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlogb hn_pos.le
        _ = ((p : ℝ) - 1) ^ (-2 : ℝ) * (n : ℝ) ^ (1 + ε) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
            ring
    exact_mod_cast h4_le.trans hpow_ge
  filter_upwards [hL_ge2, hbound] with n hL2 hb
  exact Nat.inverseVanDerWaerden_lt_of_pow_ge (by omega) hL2 hb

private lemma cantorSumset_arithProg_ae_ge_three {p : ℕ} (hp : 3 ≤ p) :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 2)),
      ∀ (c : ℕ → ℝ), Filter.Tendsto c Filter.atTop (nhds (((p : ℝ) - 1) / p)) →
        ∀ᶠ N : ℕ in Filter.atTop,
          HasArithProgUpTo
            (cantorSumsetSet p α + ((p - 1) * ·) '' cantorSumsetSet p α)
            (Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log p)⌋₊)
            N := by
  have hp_ne : NeZero p := ⟨by omega⟩
  have hae_x := ae_eventually_hasBlockTwoSumChain (p := p) hp
  have hae_shift :
      ∀ᵐ α ∂MeasureTheory.volume,
        α - 1 ∈ Set.Ico (0 : ℝ) 1 →
          ∀ᶠ n in Filter.atTop,
            HasBlockTwoSumChain p (chainBlocks p n) (chainLen p n) (α - 1) := by
    have hae_neg1 : ∀ᵐ α ∂MeasureTheory.volume,
        (α + (-1 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 →
          ∀ᶠ n in Filter.atTop,
            HasBlockTwoSumChain p (chainBlocks p n) (chainLen p n) (α + (-1 : ℝ)) :=
      (MeasureTheory.eventually_add_right_iff MeasureTheory.volume (-1)).mpr hae_x
    filter_upwards [hae_neg1] with α hα
    simpa [sub_eq_add_neg] using hα
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae_shift] with α hα hα_mem
  have hα1 : 1 < α := hα_mem.1
  have hα2 : α < 2 := hα_mem.2
  have hfloor_α : ⌊α⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hα2⟩
  have hfract_eq : Int.fract α = α - 1 := by rw [Int.fract, hfloor_α, Int.cast_one]
  have hfract_Ico : Int.fract α ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
  have hα_chain : ∀ᶠ n in Filter.atTop,
      HasBlockTwoSumChain p (chainBlocks p n) (chainLen p n) (Int.fract α) := by
    rw [hfract_eq]
    exact hα (hfract_eq ▸ hfract_Ico)
  intro c hc
  have hpR : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hpR
  let nFn : ℕ → ℕ := fun N ↦ ⌊Real.log N / Real.log p⌋₊ - 1
  have htend_nFn : Filter.Tendsto nFn Filter.atTop Filter.atTop := by
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ Real.log N / Real.log p) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hlogp_pos
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_nat_floor_atTop.comp hdiv)
      (b + 1)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hfloor := hN₀ N hN
    dsimp only [Function.comp_apply, nFn] at hfloor ⊢
    omega
  have hc_lt1 : ∀ᶠ N : ℕ in Filter.atTop, c N < 1 := by
    have hlim_lt : (((p : ℝ) - 1) / p) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact hc.eventually (gt_mem_nhds hlim_lt)
  have h_chain_N : ∀ᶠ N in Filter.atTop,
      HasBlockTwoSumChain p (chainBlocks p (nFn N)) (chainLen p (nFn N)) (Int.fract α) :=
    htend_nFn.eventually hα_chain
  have h_lll_N : ∀ᶠ N in Filter.atTop,
      Nat.inverseVanDerWaerden (p - 1) (2 * nFn N) < chainLen p (nFn N) :=
    htend_nFn.eventually (eventually_inverseVanDerWaerden_lt_chainLen hp)
  have hnFn_ge1 : ∀ᶠ N in Filter.atTop, 1 ≤ nFn N := htend_nFn.eventually_ge_atTop 1
  have hN_ge_p2 : ∀ᶠ N in Filter.atTop, p ^ 2 ≤ N := Filter.eventually_ge_atTop (p ^ 2)
  filter_upwards [hc_lt1, h_chain_N, h_lll_N, hnFn_ge1, hN_ge_p2] with
    N hc1 hchain hlll hn1 hNp2
  have hNp : p ≤ N := le_trans (by nlinarith : p ≤ p ^ 2) hNp2
  have hm_ge2 : 2 ≤ ⌊Real.log N / Real.log p⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogp_pos]
    have hp2R : (p : ℝ) ^ 2 ≤ N := by exact_mod_cast hNp2
    calc
      (2 : ℝ) * Real.log p = Real.log ((p : ℝ) ^ 2) := by
          rw [Real.log_pow]; ring
      _ ≤ Real.log N := Real.log_le_log (by positivity) hp2R
  have hsn_le_N : cantorPrefixSum p α (nFn N) ≤ N :=
    cantorPrefixSum_le_of_floor_div hp hα2 hNp
  have hM_le_2n : ⌊c N * (Real.log N / Real.log p)⌋₊ ≤ 2 * nFn N := by
    have hfloor_le : ⌊c N * (Real.log N / Real.log p)⌋₊ ≤ ⌊Real.log N / Real.log p⌋₊ := by
      by_cases hcn : c N ≤ 0
      · have hlog_nn : 0 ≤ Real.log N / Real.log p :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlogp_pos.le
        have hprod_np : c N * (Real.log N / Real.log p) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcn hlog_nn
        rw [Nat.floor_of_nonpos hprod_np]
        exact Nat.zero_le _
      · push Not at hcn
        refine Nat.floor_mono ?_
        have hlog_nn : 0 ≤ Real.log N / Real.log p :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlogp_pos.le
        simpa using mul_le_of_le_one_left hlog_nn hc1.le
    dsimp only [nFn] at hn1 ⊢
    omega
  have hvdw_lt :
      Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log p)⌋₊ <
        chainLen p (nFn N) + 1 := by
    calc
      Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log p)⌋₊
        ≤ Nat.inverseVanDerWaerden (p - 1) (2 * nFn N) :=
          Nat.inverseVanDerWaerden_mono_right (by omega) hM_le_2n
      _ < chainLen p (nFn N) := hlll
      _ < chainLen p (nFn N) + 1 := Nat.lt_succ_self _
  set L : ℕ := chainLen p (nFn N)
  set K : ℕ := 2 * L
  obtain ⟨_, j, k, hk0, hk_mono, hk_sum⟩ := hchain
  let idx : Fin (L + 1) → ℕ := fun r ↦ j.1 * K + (k r : ℕ)
  have hidx_mono : StrictMono idx := by
    intro a b hab
    dsimp only [idx]
    exact Nat.add_lt_add_left (hk_mono hab) (j.1 * K)
  have hidx_le : ∀ r : Fin (L + 1), idx r ≤ nFn N := fun r ↦ by
    have hk_le : (k r : ℕ) ≤ K := Nat.lt_succ_iff.mp (k r).isLt
    have hj_succ : j.1 + 1 ≤ chainBlocks p (nFn N) := j.isLt
    have hmul : (j.1 + 1) * K ≤ chainBlocks p (nFn N) * K := Nat.mul_le_mul_right K hj_succ
    have hdiv : chainBlocks p (nFn N) * K ≤ nFn N := Nat.div_mul_le_self (nFn N) K
    have : j.1 * K + K = (j.1 + 1) * K := by ring
    dsimp only [idx]
    omega
  have hseg_sum : ∀ r : Fin L,
      ∑ i ∈ Finset.Ico (idx r.castSucc) (idx r.succ),
        (Real.digits (Int.fract α) p i : ℕ) = 2 := fun r ↦ by
    have hshift :
        Finset.Ico (idx r.castSucc) (idx r.succ) =
          (Finset.Ico (k r.castSucc : ℕ) (k r.succ : ℕ)).image (j.1 * K + ·) := by
      ext x
      simp only [idx, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨x - j.1 * K, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hcongr : ∀ t ∈ Finset.Ico (k r.castSucc : ℕ) (k r.succ : ℕ),
        (Real.digits (Int.fract α) p (j.1 * K + t) : ℕ) =
          (if h : t < K then
            ((Real.digits (Int.fract α) p (j.1 * K + (⟨t, h⟩ : Fin K).1) : Fin p) : ℕ)
          else 0) := by
      intro t ht
      have htK : t < K :=
        lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (Nat.lt_succ_iff.mp (k r.succ).isLt)
      split_ifs
      rfl
    rw [Finset.sum_congr rfl hcongr]
    exact hk_sum r
  have hdelta_step : ∀ (r : ℕ) (hr : r ≤ L),
      cantorDelta p α (idx ⟨r, Nat.lt_succ_of_le hr⟩) =
        cantorDelta p α (idx 0) + 2 * r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hrL : r < L := hr
      have hih := ih hrL.le
      let rf : Fin L := ⟨r, hrL⟩
      have hle_idx : idx rf.castSucc ≤ idx rf.succ :=
        (hidx_mono (show rf.castSucc < rf.succ from Fin.castSucc_lt_succ)).le
      have hd1 := cantorDelta_eq_sum_baseDigit (p := p) hα1.le hα2 (idx rf.succ)
      have hd0 := cantorDelta_eq_sum_baseDigit (p := p) hα1.le hα2 (idx rf.castSucc)
      have hsum_split :
          ∑ i ∈ Finset.range (idx rf.succ + 1), baseDigit p α i =
            ∑ i ∈ Finset.range (idx rf.castSucc + 1), baseDigit p α i +
              ∑ i ∈ Finset.Ico (idx rf.castSucc + 1) (idx rf.succ + 1), baseDigit p α i :=
        (Finset.sum_range_add_sum_Ico (baseDigit p α) (by omega)).symm
      have hico_eq :
          ∑ i ∈ Finset.Ico (idx rf.castSucc + 1) (idx rf.succ + 1), baseDigit p α i =
            ∑ i ∈ Finset.Ico (idx rf.castSucc) (idx rf.succ),
              (Real.digits (Int.fract α) p i : ℕ) := by
        have hmap :
            Finset.Ico (idx rf.castSucc + 1) (idx rf.succ + 1) =
              (Finset.Ico (idx rf.castSucc) (idx rf.succ)).image (· + 1) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image]
          constructor
          · rintro ⟨hx1, hx2⟩
            exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
            exact ⟨by omega, by omega⟩
        rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact baseDigit_succ p α i
      have hstep_two :
          cantorDelta p α (idx rf.succ) = cantorDelta p α (idx rf.castSucc) + 2 := by
        rw [hd1, hsum_split, hico_eq, hseg_sum rf, ← hd0]
      have hcast_succ : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (L + 1)) = rf.succ := rfl
      have hcast_prev : (⟨r, Nat.lt_succ_of_le hrL.le⟩ : Fin (L + 1)) = rf.castSucc := rfl
      rw [hcast_succ, hstep_two, ← hcast_prev, hih]
      ring
  refine (HasArithProgUpTo.mono_length hvdw_lt.le ?_)
  refine ⟨cantorPrefixSum p α (nFn N) - cantorDelta p α (idx (Fin.last L)), 2, by omega, ?_⟩
  intro u hu
  have huL : u ≤ L := Nat.lt_succ_iff.mp hu
  have hmem := cantorPrefixSum_sub_cantorDelta_mem (p := p) hα1.le hα2 (hidx_le ⟨L - u, by omega⟩)
  have hmem_last := cantorPrefixSum_sub_cantorDelta_mem (p := p) hα1.le hα2 (hidx_le (Fin.last L))
  have hlast_le := hmem_last.2
  have heq_u :
      cantorPrefixSum p α (nFn N) - cantorDelta p α (idx (Fin.last L)) + u * 2 =
        cantorPrefixSum p α (nFn N) - cantorDelta p α (idx ⟨L - u, by omega⟩) := by
    have hd_last := hdelta_step L le_rfl
    have hd_rev := hdelta_step (L - u) (Nat.sub_le L u)
    have hfl : (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [hfl] at hd_last
    have : cantorDelta p α (idx (Fin.last L)) =
        cantorDelta p α (idx ⟨L - u, by omega⟩) + u * 2 := by
      rw [hd_last, hd_rev]
      omega
    omega
  rw [heq_u]
  exact ⟨hmem.1, (Nat.sub_le _ _).trans hsn_le_N⟩

/-- **Almost-everywhere arithmetic progressions in `C_{p, α} + (p - 1) C_{p, α}`**: for every
integer `p > 1`, for Lebesgue-almost every `α ∈ (1, 2)` and every sequence `c : ℕ → ℝ` converging
to `(p - 1) / p`, the sumset `C_{p, α} + (p - 1) C_{p, α}` eventually contains a positive-step
arithmetic progression of length `Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log
p)⌋₊` bounded above by `N`. -/
theorem cantorSumset_arithProg_ae {p : ℕ} (hp : 1 < p) :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 2)),
      ∀ (c : ℕ → ℝ), Filter.Tendsto c Filter.atTop (nhds (((p : ℝ) - 1) / p)) →
        ∀ᶠ N : ℕ in Filter.atTop,
          HasArithProgUpTo
            (cantorSumsetSet p α + ((p - 1) * ·) '' cantorSumsetSet p α)
            (Nat.inverseVanDerWaerden (p - 1) ⌊c N * (Real.log N / Real.log p)⌋₊)
            N := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun α hα c hc ↦ ?_
    have h_univ :
        cantorSumsetSet 2 α + ((2 - 1) * ·) '' cantorSumsetSet 2 α = Set.univ := by
      simpa using sumset_binary_eq_univ hα.1 hα.2
    have hlog_le : ∀ᶠ N : ℕ in Filter.atTop,
        ⌊c N * (Real.log N / Real.log (2 : ℕ))⌋₊ ≤ N := by
      have hlog_o : (fun N : ℕ ↦ Real.log N) =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) :=
        Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
      have hlog2_pos : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
      have hc_lt1 : ∀ᶠ N : ℕ in Filter.atTop, c N < 1 :=
        hc.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [hc_lt1, hlog_o.bound hlog2_pos, Filter.eventually_ge_atTop 1] with
        N hc1 hlogb hN1
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hN_nn] at hlogb
      have hdiv_le : Real.log N / Real.log (2 : ℕ) ≤ N := (div_le_iff₀ hlog2_pos).mpr (by linarith)
      refine Nat.floor_le_of_le ?_
      by_cases hcn : c N ≤ 0
      · have hnp : c N * (Real.log N / Real.log (2 : ℕ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcn (div_nonneg hlog_nn hlog2_pos.le)
        exact hnp.trans hN_nn
      · push Not at hcn
        calc
          c N * (Real.log N / Real.log (2 : ℕ))
            ≤ 1 * (Real.log N / Real.log (2 : ℕ)) :=
              mul_le_mul_of_nonneg_right hc1.le (div_nonneg hlog_nn hlog2_pos.le)
          _ ≤ N := by linarith
    filter_upwards [hlog_le] with N hMN
    have h1 : (2 - 1 : ℕ) = 1 := rfl
    rw [h1, Nat.inverseVanDerWaerden_one_left, h_univ]
    exact ⟨0, 1, one_pos, fun u hu ↦ ⟨Set.mem_univ _, by omega⟩⟩
  · have hp3 : 3 ≤ p := by omega
    exact cantorSumset_arithProg_ae_ge_three hp3

/-- Specialization of `cantorSumset_arithProg_ae` to the constant sequence `c_N = (p - 1) / p`.
-/
theorem cantorSumset_arithProg_ae_const {p : ℕ} (hp : 1 < p) :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 2)),
      ∀ᶠ N : ℕ in Filter.atTop,
        HasArithProgUpTo
          (cantorSumsetSet p α + ((p - 1) * ·) '' cantorSumsetSet p α)
          (Nat.inverseVanDerWaerden (p - 1)
            ⌊(((p : ℝ) - 1) / p) * (Real.log N / Real.log p)⌋₊)
          N := by
  filter_upwards [cantorSumset_arithProg_ae hp] with α hα
  exact hα (fun _ ↦ ((p : ℝ) - 1) / p) tendsto_const_nhds

/-! ### 5. Concrete Non-Vacuity and Index-Shift Witnesses -/

/-- Concrete benchmark for the bounded-gap progression lemma at `m = 8, K = 2` using the gaps-`2`
sequence `i ↦ 2 * i`. -/
theorem lemma23_even_eight_witness :
    HasArithProgIn (Set.range (fun i : Fin 8 ↦ (2 * i.1 : ℤ)))
      (Nat.inverseVanDerWaerden 2 (8 / 2)) := by
  refine hasArithProgIn_range_of_bounded_step (by omega) ?_ ?_
  · intro i j hij
    change (2 * i.1 : ℤ) < (2 * j.1 : ℤ)
    exact_mod_cast (by omega : 2 * i.1 < 2 * j.1)
  · intro i hi
    simp only
    omega

/-- Witness showing that for `m = 4, K = 2` and `z = (0, 1, 2, 3)`, the `1`-based top interval
`[⌊m / K⌋ * K, (⌊m / K⌋ + 1) * K) = [4, 6)` in the `1 ≤ i ≤ ⌊m / K⌋` indexing is disjoint from
`Set.range z`, whereas `0 ≤ i < ⌊m / K⌋` meets every interval `[iK, (i + 1)K)`. -/
theorem lemma23_top_interval_empty_witness :
    (Set.range (fun i : Fin 4 ↦ (i.1 : ℤ)) ∩
        Set.Ico (((4 / 2) * 2 : ℕ) : ℤ) ((((4 / 2) + 1) * 2 : ℕ) : ℤ)) = ∅ ∧
      ∀ u : Fin (4 / 2),
        (Set.range (fun i : Fin 4 ↦ (i.1 : ℤ)) ∩
          Set.Ico ((u.1 * 2 : ℕ) : ℤ) (((u.1 + 1) * 2 : ℕ) : ℤ)).Nonempty := by
  refine ⟨?_, fun u ↦ ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Ico, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨i, rfl⟩
    omega
  · refine ⟨(u.1 * 2 : ℕ), ⟨⟨u.1 * 2, by omega⟩, rfl⟩, ?_⟩
    simp only [Set.mem_Ico]
    omega

/-- Index-shift witness for the complement formula at `p = 3`, `α = 5 / 3`, `n = 1`, `k = 1`:
`s₁ - Δ₁ = 6 - 3 = 3 = s₁ - 1 - η₁`, whereas `s₁ - 1 - ∑_{i=0}^{0} ηᵢ = 6 - 1 - 1 = 4 ≠ 3`. -/
theorem theorem21_complement_index_witness :
    cantorPrefixSum 3 (5 / 3 : ℝ) 1 - cantorDelta 3 (5 / 3 : ℝ) 1 = 3 ∧
      cantorPrefixSum 3 (5 / 3 : ℝ) 1 - 1 - baseDigit 3 (5 / 3 : ℝ) 1 = 3 ∧
      cantorPrefixSum 3 (5 / 3 : ℝ) 1 - 1 - baseDigit 3 (5 / 3 : ℝ) 0 = 4 := by
  have hx0 : cantorFloorSeq 3 (5 / 3 : ℝ) 0 = 1 :=
    cantorFloorSeq_zero 3 (by norm_num) (by norm_num)
  have hx1 : cantorFloorSeq 3 (5 / 3 : ℝ) 1 = 5 := by
    rw [cantorFloorSeq_apply]
    norm_num
  have hs1 : cantorPrefixSum 3 (5 / 3 : ℝ) 1 = 6 := by
    rw [cantorPrefixSum_succ, cantorPrefixSum_zero, hx0, hx1]
  have hd1 : cantorDelta 3 (5 / 3 : ℝ) 1 = 3 := by
    rw [cantorDelta_def, Finset.sum_range_one, hx0, hx1]
  have heta1 : baseDigit 3 (5 / 3 : ℝ) 1 = 2 := by
    have hsucc := cantorFloorSeq_succ (p := 3) (α := (5 / 3 : ℝ)) (by norm_num) (by norm_num) 0
    rw [Nat.zero_add, hx0, hx1] at hsucc
    omega
  rw [hs1, hd1, heta1, baseDigit_zero]
  norm_num

/-- Witness showing that for `p = 2, α = 3 / 2, N = 2`, the unique `n` with
`cantorPrefixSum 2 (3 / 2) n ≤ 2 < cantorPrefixSum 2 (3 / 2) (n + 1)` is `n = 0`, while
`0 < Real.log 2 / Real.log 2 = 1`. -/
theorem theorem21_prefix_log_witness :
    cantorPrefixSum 2 (3 / 2 : ℝ) 0 ≤ 2 ∧
      2 < cantorPrefixSum 2 (3 / 2 : ℝ) 1 ∧
      (0 : ℝ) < Real.log (2 : ℕ) / Real.log (2 : ℕ) := by
  have hx0 : cantorFloorSeq 2 (3 / 2 : ℝ) 0 = 1 :=
    cantorFloorSeq_zero 2 (by norm_num) (by norm_num)
  have hx1 : cantorFloorSeq 2 (3 / 2 : ℝ) 1 = 3 := by
    rw [cantorFloorSeq_apply]
    norm_num
  have hlog2_pos : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [cantorPrefixSum_zero, hx0]
    omega
  · rw [cantorPrefixSum_succ, cantorPrefixSum_zero, hx0, hx1]
    omega
  · rw [div_self hlog2_pos.ne']
    norm_num

/-- Concrete non-vacuity witness at `p = 2, α = √2 ∈ (1, 2)`: for every `N ≥ 2` and `c = 1 / 2`,
`C_{2, √2} + (2 - 1) C_{2, √2}` contains an arithmetic progression of length
`Nat.inverseVanDerWaerden 1 ⌊(1 / 2) * (Real.log N / Real.log 2)⌋₊` up to `N`. -/
theorem cantorSumset_arithProg_two_sqrt_two_witness {N : ℕ} (hN : 2 ≤ N) :
    HasArithProgUpTo
      (cantorSumsetSet 2 (Real.sqrt 2) + ((2 - 1) * ·) '' cantorSumsetSet 2 (Real.sqrt 2))
      (Nat.inverseVanDerWaerden (2 - 1)
        ⌊((1 : ℝ) / 2) * (Real.log N / Real.log 2)⌋₊)
      N := by
  have h_univ :
      cantorSumsetSet 2 (Real.sqrt 2) + ((2 - 1) * ·) '' cantorSumsetSet 2 (Real.sqrt 2) =
        Set.univ := by
    simpa using cantorSumsetSet_sqrt_two_add_self_eq_univ
  have hlog2_pos : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_le : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hdiv_le : Real.log N / Real.log (2 : ℕ) ≤ 2 * N := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log (2 : ℕ) := by
      have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (- (1 / 2 : ℝ)) := by
        linarith [Real.one_sub_le_exp_neg (1 / 2 : ℝ)]
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
      simpa using Real.log_le_log (Real.exp_pos _) hexp_le
    rw [div_le_iff₀ hlog2_pos]
    calc
      Real.log N ≤ N := hlogN_le
      _ = 2 * N * (1 / 2 : ℝ) := by ring
      _ ≤ 2 * N * Real.log (2 : ℕ) := mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
  have hM_le : ⌊((1 : ℝ) / 2) * (Real.log N / Real.log 2)⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    have : Real.log N / Real.log (2 : ℕ) = Real.log N / Real.log 2 := by norm_num
    linarith
  have h1 : (2 - 1 : ℕ) = 1 := rfl
  rw [h1, Nat.inverseVanDerWaerden_one_left, h_univ]
  exact ⟨0, 1, one_pos, fun u hu ↦ ⟨Set.mem_univ _, by omega⟩⟩

/-- Non-vacuity witness at `p = 3`: the set of parameters `α ∈ (1, 2)` satisfying the conclusion
of `cantorSumset_arithProg_ae_const` is nonempty (in fact has full measure `1`). -/
theorem cantorSumset_arithProg_three_nonempty :
    ∃ α ∈ Set.Ioo (1 : ℝ) 2,
      ∀ᶠ N : ℕ in Filter.atTop,
        HasArithProgUpTo
          (cantorSumsetSet 3 α + ((3 - 1) * ·) '' cantorSumsetSet 3 α)
          (Nat.inverseVanDerWaerden (3 - 1)
            ⌊(((3 : ℝ) - 1) / 3) * (Real.log N / Real.log 3)⌋₊)
          N := by
  have hae := cantorSumset_arithProg_ae_const (p := 3) (by norm_num)
  have hne : (MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 2)) (Set.Ioo (1 : ℝ) 2) ≠ 0 := by
    rw [MeasureTheory.Measure.restrict_apply_self, Real.volume_Ioo]
    norm_num
  have hae' : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 2)),
      α ∈ Set.Ioo (1 : ℝ) 2 ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          HasArithProgUpTo
            (cantorSumsetSet 3 α + ((3 - 1) * ·) '' cantorSumsetSet 3 α)
            (Nat.inverseVanDerWaerden (3 - 1)
              ⌊(((3 : ℝ) - 1) / 3) * (Real.log N / Real.log 3)⌋₊)
            N := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo, hae] with
      α h1 h2
    exact ⟨h1, h2⟩
  have hfreq : ∃ α, α ∈ Set.Ioo (1 : ℝ) 2 ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        HasArithProgUpTo
          (cantorSumsetSet 3 α + ((3 - 1) * ·) '' cantorSumsetSet 3 α)
          (Nat.inverseVanDerWaerden (3 - 1)
            ⌊(((3 : ℝ) - 1) / 3) * (Real.log N / Real.log 3)⌋₊)
          N := by
    by_contra hnone
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆
        {α | ¬ (α ∈ Set.Ioo (1 : ℝ) 2 ∧
          ∀ᶠ N : ℕ in Filter.atTop,
            HasArithProgUpTo
              (cantorSumsetSet 3 α + ((3 - 1) * ·) '' cantorSumsetSet 3 α)
              (Nat.inverseVanDerWaerden (3 - 1)
                ⌊(((3 : ℝ) - 1) / 3) * (Real.log N / Real.log 3)⌋₊)
              N)} := fun α hα ⟨_, hP⟩ ↦ hnone ⟨α, hα, hP⟩
    exact hne (MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.mp hae'))
  exact hfreq

end Papers.arxiv_2307_07237
