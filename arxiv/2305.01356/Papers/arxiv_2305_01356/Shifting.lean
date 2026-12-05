module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.QuadtreeProperties

import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Int.LeastGreatest

/-!
# Modular Shifting, 1D Cover, Chan's Centrality, and 2-adic Dyadic Shifts

This module formalizes the three Euclidean shifting lemmas from Section 3.2 (`sec:covering`) of
`main.tex` (`arXiv:2305.01356`), together with the coherent 2-adic
grid-shift machinery used to construct the boundary-free shifted infinite hyperbolic quadtrees
`Q_{ij}` in `Covering.lean`.

## Main definitions

* `realMod`: real remainder `x mod y = x - y * ⌊x / y⌋` (`main.tex:554`).
* `dyadicCell1D`, `IsDeltaCentral`: 1D dyadic intervals and `δ`-centrality (`main.tex:580, 608`).
* `shiftLift`, `dyadicShift`: coherent 2-adic grid offsets for odd moduli across all scales `m ∈ ℤ`.

## Main results

* `mod_dyadic_image_eq`: Lemma `lem:mod` (`main.tex:556-562`, Chan et al.).
* `oneDim_shift_cover`: Lemma `lem:1Dshift` (`main.tex:580-591`).
* `chan_central_shift`: Lemma `lem:central` (`main.tex:610-614`, Chan 1998).
* `dyadicShift_step`, `dyadicShift_multi_step`, `dyadicShift_equidistributed`,
  `dyadicShift_central`: exact nesting and all-scale equidistribution / centrality of `dyadicShift`.
-/

public section

open Set
open scoped BigOperators

noncomputable section

namespace Papers.arxiv_2305_01356

/-! ### Modular shifting, 1D cover, and Chan's centrality (`main.tex:554-614`) -/

section ShiftingLemmas

/-- Real modulo operation `x mod y = x - y * ⌊x / y⌋` (`main.tex:554`). -/
def realMod (x y : ℝ) : ℝ := x - y * (⌊x / y⌋ : ℝ)

theorem realMod_eq (x y : ℝ) : realMod x y = x - y * (⌊x / y⌋ : ℝ) := by rfl

theorem realMod_nonneg {x y : ℝ} (hy : 0 < y) : 0 ≤ realMod x y := by
  rw [realMod_eq, sub_nonneg]
  have h := Int.floor_le (x / y)
  have := mul_le_mul_of_nonneg_left h hy.le
  rwa [mul_div_cancel₀ _ hy.ne'] at this

theorem realMod_lt {x y : ℝ} (hy : 0 < y) : realMod x y < y := by
  rw [realMod_eq]
  have h := Int.lt_floor_add_one (x / y)
  have := mul_lt_mul_of_pos_left h hy
  rw [mul_div_cancel₀ _ hy.ne'] at this
  linarith

theorem realMod_add_int_mul (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    realMod (x + (k : ℝ) * y) y = realMod x y := by
  rw [realMod_eq, realMod_eq]
  have hdiv : (x + (k : ℝ) * y) / y = x / y + (k : ℝ) := by
    field_simp [hy.ne']
  rw [hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

theorem realMod_sub_int_mul (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    realMod (x - (k : ℝ) * y) y = realMod x y := by
  have h := realMod_add_int_mul x hy (-k)
  simpa [sub_eq_add_neg] using h

theorem realMod_eq_self_of_mem_Ico {x y : ℝ} (hy : 0 < y) (hx0 : 0 ≤ x) (hxy : x < y) :
    realMod x y = x := by
  rw [realMod_eq]
  have hfl : ⌊x / y⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hy.le, (div_lt_one hy).mpr hxy⟩
  simp [hfl]

/-- **Lemma `lem:mod` (`main.tex:556-562`, Chan et al.)**: For any odd integer `n > 1` and
`α = 2^{-ℓ}` (`ℓ ∈ ℕ`), `{i / n mod α | 0 ≤ i < n} = {α * (i / n) | 0 ≤ i < n}`. -/
theorem mod_dyadic_image_eq (n : ℕ) (hn1 : 1 < n) (hnodd : Odd n) (ℓ : ℕ) :
    let X : Set ℝ := (fun i : Fin n ↦ (i : ℝ) / (n : ℝ)) '' Set.univ
    let α : ℝ := (2 : ℝ) ^ (-(ℓ : ℤ))
    (fun x ↦ realMod x α) '' X = (fun x ↦ α * x) '' X := by
  intro X α
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcop : Nat.Coprime (2 ^ ℓ) n :=
    (Nat.coprime_two_left.mpr hnodd).pow_left ℓ
  have hmod_formula : ∀ i : Fin n,
      realMod ((i : ℝ) / (n : ℝ)) α = α * ((((i.val * 2 ^ ℓ) % n : ℕ) : ℝ) / (n : ℝ)) := by
    intro i
    have hdiv : ((i : ℝ) / (n : ℝ)) / α = (((i.val * 2 ^ ℓ : ℕ) : ℝ)) / (n : ℝ) := by
      simp only [α, zpow_neg, zpow_natCast, div_inv_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring
    have hfl : ⌊((i : ℝ) / (n : ℝ)) / α⌋ = ((i.val * 2 ^ ℓ / n : ℕ) : ℤ) := by
      rw [hdiv, Int.floor_eq_iff]
      have hdm := Nat.div_add_mod (i.val * 2 ^ ℓ) n
      have hrem : (i.val * 2 ^ ℓ) % n < n := Nat.mod_lt _ (by omega)
      constructor
      · rw [le_div_iff₀ hn_pos]
        exact_mod_cast Nat.div_mul_le_self (i.val * 2 ^ ℓ) n
      · rw [div_lt_iff₀ hn_pos]
        have hlt : i.val * 2 ^ ℓ < (i.val * 2 ^ ℓ / n + 1) * n := by nlinarith
        exact_mod_cast hlt
    rw [realMod_eq, hfl]
    have hdm : ((i.val * 2 ^ ℓ : ℕ) : ℝ) =
        ((i.val * 2 ^ ℓ / n : ℕ) : ℝ) * (n : ℝ) + (((i.val * 2 ^ ℓ) % n : ℕ) : ℝ) := by
      have h := Nat.div_add_mod (i.val * 2 ^ ℓ) n
      have hcast : ((n * (i.val * 2 ^ ℓ / n) + (i.val * 2 ^ ℓ) % n : ℕ) : ℝ) =
          ((i.val * 2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_mul] at hcast
      linarith
    have hα_mul : α * ((2 : ℝ) ^ ℓ) = 1 := by
      simp only [α, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    have hstep : (i : ℝ) / (n : ℝ) = α * (((i.val * 2 ^ ℓ : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc (i : ℝ) / (n : ℝ) = (α * (2 : ℝ) ^ ℓ) * ((i : ℝ) / (n : ℝ)) := by rw [hα_mul, one_mul]
        _ = α * ((i : ℝ) * (2 : ℝ) ^ ℓ / (n : ℝ)) := by ring
    rw [hstep, hdm, Int.cast_natCast]
    field_simp [hn_pos.ne']
    ring
  let f : Fin n → Fin n := fun i ↦ ⟨(i.val * 2 ^ ℓ) % n, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hmod : a.val * 2 ^ ℓ ≡ b.val * 2 ^ ℓ [MOD n] := congrArg Fin.val hab
    have hcong : a.val ≡ b.val [MOD n] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    have heq : a.val = b.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hcong
      exact hcong
    exact Fin.ext heq
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  ext y
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩
    refine ⟨((f i : ℕ) : ℝ) / (n : ℝ), ⟨f i, mem_univ _, rfl⟩, ?_⟩
    exact (hmod_formula i).symm
  · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hf_surj j
    refine ⟨(i : ℝ) / (n : ℝ), ⟨i, mem_univ _, rfl⟩, ?_⟩
    exact hmod_formula i

/-- 1D dyadic interval `[k * 2^m, (k + 1) * 2^m)` of length `2^m`. -/
def dyadicCell1D (m : ℤ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ) ^ m) (((k : ℝ) + 1) * (2 : ℝ) ^ m)

/-- **Lemma `lem:1Dshift` (`main.tex:580-591`)**: For any two distinct points `p, q ∈ [0, 1)`, there
exists a shift `σ ∈ {0, 1/3, 2/3}` and a cell `[k * 2^m, (k + 1) * 2^m) ⊆ [0, 2)` (`m ≤ 1`) of
length `2^m < 3 |p - q|` containing both `p + σ` and `q + σ`, with at least one of them in its
lower third. -/
theorem oneDim_shift_cover {p q : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hpq : p ≠ q) :
    ∃ (σ : ℝ) (m k : ℤ),
      (σ = 0 ∨ σ = 1 / 3 ∨ σ = 2 / 3) ∧
      m ≤ 1 ∧ 0 ≤ k ∧ ((k : ℝ) + 1) * (2 : ℝ) ^ m ≤ 2 ∧
      p + σ ∈ dyadicCell1D m k ∧ q + σ ∈ dyadicCell1D m k ∧
      (2 : ℝ) ^ m < 3 * |p - q| ∧
      (p + σ < (k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ m / 3 ∨
       q + σ < (k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ m / 3) := by
  set δ : ℝ := |p - q|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hpq)
  set x0 : ℝ := min p q
  set x1 : ℝ := max p q
  have hx0_ge : 0 ≤ x0 := le_min hp.1 hq.1
  have hx1_lt : x1 < 1 := max_lt hp.2 hq.2
  have hx_diff : x1 - x0 = δ := by
    dsimp only [x0, x1, δ]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  by_cases hbig : (2 / 3 : ℝ) < δ
  · refine ⟨0, 1, 0, Or.inl rfl, le_rfl, le_rfl, by norm_num, ?_, ?_, by norm_num; linarith, ?_⟩
    · simp only [dyadicCell1D, add_zero, Int.cast_zero, zero_mul, zero_add, one_mul, zpow_one,
        mem_Ico]
      exact ⟨hp.1, by linarith [hp.2]⟩
    · simp only [dyadicCell1D, add_zero, Int.cast_zero, zero_mul, zero_add, one_mul, zpow_one,
        mem_Ico]
      exact ⟨hq.1, by linarith [hq.2]⟩
    · have hx0_lt : x0 < 1 / 3 := by linarith
      rcases le_total p q with h | h
      · left; simp only [add_zero, Int.cast_zero, zero_mul, zero_add, zpow_one]
        have : p = x0 := (min_eq_left h).symm
        linarith
      · right; simp only [add_zero, Int.cast_zero, zero_mul, zero_add, zpow_one]
        have : q = x0 := (min_eq_right h).symm
        linarith
  · push Not at hbig
    have hex_fit : ∃ m : ℤ, δ ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ m := ⟨0, by simpa using hbig⟩
    have hex_bdd : ∃ m₀ : ℤ, ∀ m : ℤ, δ ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ m → m₀ ≤ m := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ + 1)
      refine ⟨-(N : ℤ), fun m hm ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hlt.le
      have h2 : (2 : ℝ) ^ (-(N : ℤ)) < δ := by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div]
        have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        have h1' : 1 / δ < (2 : ℝ) ^ N := by linarith
        have hmul := (div_lt_iff₀ hδ_pos).mp h1'
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mpr (by linarith)
      linarith
    obtain ⟨m, hm_le, hm_min⟩ := Int.exists_least_of_bdd hex_bdd hex_fit
    have hm_nonpos : m ≤ 0 := hm_min 0 (by simpa using hbig)
    have hm_gt : (2 / 3 : ℝ) * (2 : ℝ) ^ (m - 1) < δ := by
      by_contra hle; push Not at hle
      have := hm_min (m - 1) hle
      omega
    set L : ℝ := (2 : ℝ) ^ m
    have hL_pos : 0 < L := zpow_pos (by norm_num) m
    have hL_lt : L < 3 * δ := by
      have hhalf : (2 : ℝ) ^ (m - 1) = L / 2 := by rw [zpow_sub₀ two_ne_zero, zpow_one]
      linarith
    set ℓ : ℕ := (-m).toNat
    have hα_eq : (2 : ℝ) ^ (-(ℓ : ℤ)) = L := by simp only [L, ℓ]; congr 1; omega
    have hmod3 := mod_dyadic_image_eq 3 (by norm_num) (by decide) ℓ
    dsimp only at hmod3
    rw [hα_eq, Nat.cast_ofNat] at hmod3
    set r0 : ℝ := realMod x0 L
    have hr0_ge : 0 ≤ r0 := realMod_nonneg hL_pos
    have hr0_lt : r0 < L := realMod_lt hL_pos
    have htarget : ∃ t : Fin 3, realMod (r0 + L * ((t : ℝ) / 3)) L < L / 3 := by
      by_cases h1 : r0 < L / 3
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
        rwa [realMod_eq_self_of_mem_Ico hL_pos hr0_ge hr0_lt]
      · by_cases h2 : r0 < 2 * L / 3
        · refine ⟨⟨2, by decide⟩, ?_⟩
          simp only [Nat.cast_ofNat]
          have hshift : r0 + L * ((2 : ℝ) / 3) = (r0 - L / 3) + (1 : ℤ) * L := by ring
          rw [hshift, realMod_add_int_mul _ hL_pos 1,
            realMod_eq_self_of_mem_Ico hL_pos (by linarith) (by linarith)]
          linarith
        · refine ⟨⟨1, by decide⟩, ?_⟩
          simp only [Nat.cast_one]
          have hshift : r0 + L * ((1 : ℝ) / 3) = (r0 - 2 * L / 3) + (1 : ℤ) * L := by ring
          rw [hshift, realMod_add_int_mul _ hL_pos 1,
            realMod_eq_self_of_mem_Ico hL_pos (by linarith) (by linarith)]
          linarith
    obtain ⟨t, ht⟩ := htarget
    have hmem_rhs : L * ((t : ℝ) / 3) ∈
        (fun x ↦ L * x) '' ((fun i : Fin 3 ↦ (i : ℝ) / (3 : ℝ)) '' Set.univ) :=
      ⟨(t : ℝ) / 3, ⟨t, mem_univ _, rfl⟩, rfl⟩
    rw [← hmod3] at hmem_rhs
    obtain ⟨σ, ⟨s, _, rfl⟩, hσ_mod⟩ := hmem_rhs
    set σ_val : ℝ := (s : ℝ) / (3 : ℝ)
    have hσ_cases : σ_val = 0 ∨ σ_val = 1 / 3 ∨ σ_val = 2 / 3 := by
      fin_cases s <;> simp [σ_val]
    have hmod_x0σ : realMod (x0 + σ_val) L < L / 3 := by
      have h1 : x0 + σ_val =
          (r0 + L * ((t : ℝ) / 3)) + ((⌊x0 / L⌋ + ⌊σ_val / L⌋ : ℤ) : ℝ) * L := by
        have hx0_id : x0 = r0 + L * (⌊x0 / L⌋ : ℝ) := by simp only [r0, realMod_eq]; ring
        have hσ_id : σ_val = L * ((t : ℝ) / 3) + L * (⌊σ_val / L⌋ : ℝ) := by
          dsimp only at hσ_mod
          rw [← hσ_mod, realMod_eq]; ring
        push_cast; linarith
      rw [h1, realMod_add_int_mul _ hL_pos]
      exact ht
    set k : ℤ := ⌊(x0 + σ_val) / L⌋
    have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg (by positivity) hL_pos.le)
    have hrem_eq : (x0 + σ_val) - (k : ℝ) * L = realMod (x0 + σ_val) L := by
      rw [realMod_eq]; ring
    have hx0_lo : (k : ℝ) * L ≤ x0 + σ_val := by
      linarith [realMod_nonneg (x := x0 + σ_val) hL_pos]
    have hx0_hi : x0 + σ_val < (k : ℝ) * L + L / 3 := by linarith
    have hx1_hi : x1 + σ_val < ((k : ℝ) + 1) * L := by linarith
    have hk_ub : ((k : ℝ) + 1) * L ≤ 2 := by
      have hσ_le : σ_val ≤ 2 / 3 := by rcases hσ_cases with h | h | h <;> linarith
      have hkL_lt2 : (k : ℝ) * L < 2 := by linarith
      have h2div : (2 : ℝ) / L = ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        rw [← hα_eq, zpow_neg, zpow_natCast, div_inv_eq_mul, pow_succ, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
      have hk_lt : (k : ℝ) < ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        rw [← h2div, lt_div_iff₀ hL_pos]; exact hkL_lt2
      have hk_int_lt : k < (2 ^ (ℓ + 1) : ℤ) := by exact_mod_cast hk_lt
      have hk1_le : (k : ℝ) + 1 ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ (2 ^ (ℓ + 1) : ℤ))
      calc ((k : ℝ) + 1) * L ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) * L :=
            mul_le_mul_of_nonneg_right hk1_le hL_pos.le
        _ = (2 / L) * L := by rw [h2div]
        _ = 2 := div_mul_cancel₀ 2 hL_pos.ne'
    refine ⟨σ_val, m, k, hσ_cases, by omega, hk_nonneg, hk_ub, ?_, ?_, hL_lt, ?_⟩
    · simp only [dyadicCell1D, mem_Ico]
      exact ⟨by linarith [min_le_left p q], by linarith [le_max_left p q]⟩
    · simp only [dyadicCell1D, mem_Ico]
      exact ⟨by linarith [min_le_right p q], by linarith [le_max_right p q]⟩
    · rcases le_total p q with h | h
      · left; have : p = x0 := (min_eq_left h).symm; linarith
      · right; have : q = x0 := (min_eq_right h).symm; linarith

/-- A point `x ∈ ℝ^m` is `δ`-central in its axis-parallel grid cube of side length `r` if its
distance in every coordinate to both boundaries of its cell is at least `δ * r` (`main.tex:608`). -/
def IsDeltaCentral {m : ℕ} (δ r : ℝ) (x : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, δ * r ≤ realMod (x k) r ∧ realMod (x k) r ≤ (1 - δ) * r

theorem IsDeltaCentral.coord {m : ℕ} {δ r : ℝ} {x : Fin m → ℝ}
    (h : IsDeltaCentral δ r x) (k : Fin m) :
    δ * r ≤ realMod (x k) r ∧ realMod (x k) r ≤ (1 - δ) * r :=
  h k

/-- Pigeonhole helper: for any `n ≥ 1`, `r > 0`, `x ∈ ℝ`, and injection `φ : Fin n → Fin n`, at
most one `j : Fin n` lands outside `[r / (2n), (1 - 1/(2n)) * r]` after shifting by `(φ j / n) * r`
modulo `r`. -/
private lemma card_bad_shifts_le_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (x : ℝ)
    (φ : Fin n → Fin n) (hφ : Function.Injective φ) :
    (Finset.univ.filter fun j : Fin n ↦
      ¬ ((1 / (2 * (n : ℝ))) * r ≤ realMod (x + ((φ j : ℝ) / (n : ℝ)) * r) r ∧
         realMod (x + ((φ j : ℝ) / (n : ℝ)) * r) r ≤ (1 - 1 / (2 * (n : ℝ))) * r)).card ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  by_contra hne
  have hφ_ne : (φ j₁).val ≠ (φ j₂).val := fun h ↦ hne (hφ (Fin.ext h))
  set y₁ : ℝ := realMod (x + ((φ j₁ : ℝ) / (n : ℝ)) * r) r
  set y₂ : ℝ := realMod (x + ((φ j₂ : ℝ) / (n : ℝ)) * r) r
  set k₁ : ℤ := ⌊(x + ((φ j₁ : ℝ) / (n : ℝ)) * r) / r⌋
  set k₂ : ℤ := ⌊(x + ((φ j₂ : ℝ) / (n : ℝ)) * r) / r⌋
  set m : ℤ := (φ j₁ : ℤ) - (φ j₂ : ℤ) - (k₁ - k₂) * (n : ℤ)
  have hdiff : y₁ - y₂ = (m : ℝ) * (r / (n : ℝ)) := by
    have hy1 : y₁ = x + ((φ j₁ : ℝ) / (n : ℝ)) * r - r * (k₁ : ℝ) := rfl
    have hy2 : y₂ = x + ((φ j₂ : ℝ) / (n : ℝ)) * r - r * (k₂ : ℝ) := rfl
    rw [hy1, hy2]
    simp only [m]
    push_cast
    field_simp [hn_pos.ne']
    ring
  have hm_not_div : ¬ ((n : ℤ) ∣ m) := by
    intro ⟨q, hq⟩
    have heq : (φ j₁ : ℤ) - (φ j₂ : ℤ) = (q + (k₁ - k₂)) * (n : ℤ) := by
      simp only [m] at hq; linarith
    have hlt1 : (φ j₁ : ℤ) < (n : ℤ) := by exact_mod_cast (φ j₁).isLt
    have hlt2 : (φ j₂ : ℤ) < (n : ℤ) := by exact_mod_cast (φ j₂).isLt
    have hq_zero : q + (k₁ - k₂) = 0 := by
      rcases lt_trichotomy (q + (k₁ - k₂)) 0 with hneg | h0 | hpos
      · nlinarith
      · exact h0
      · nlinarith
    rw [hq_zero, zero_mul] at heq
    omega
  have hm_ne_zero : m ≠ 0 := fun h ↦ hm_not_div (h ▸ dvd_zero _)
  have hlt1 : y₁ < r / (2 * (n : ℝ)) ∨ r - r / (2 * (n : ℝ)) < y₁ := by
    rw [not_and_or, not_le, not_le] at hj₁
    rcases hj₁ with h | h
    · left; linarith [show (1 / (2 * (n : ℝ))) * r = r / (2 * (n : ℝ)) by ring]
    · right; linarith [show (1 - 1 / (2 * (n : ℝ))) * r = r - r / (2 * (n : ℝ)) by ring]
  have hlt2 : y₂ < r / (2 * (n : ℝ)) ∨ r - r / (2 * (n : ℝ)) < y₂ := by
    rw [not_and_or, not_le, not_le] at hj₂
    rcases hj₂ with h | h
    · left; linarith [show (1 / (2 * (n : ℝ))) * r = r / (2 * (n : ℝ)) by ring]
    · right; linarith [show (1 - 1 / (2 * (n : ℝ))) * r = r - r / (2 * (n : ℝ)) by ring]
  have hy1_ge : 0 ≤ y₁ := realMod_nonneg hr
  have hy1_lt : y₁ < r := realMod_lt hr
  have hy2_ge : 0 ≤ y₂ := realMod_nonneg hr
  have hy2_lt : y₂ < r := realMod_lt hr
  have hrn_pos : 0 < r / (n : ℝ) := div_pos hr hn_pos
  have hhalf : r / (2 * (n : ℝ)) = (r / (n : ℝ)) / 2 := by ring
  have hr_eq : r = (n : ℝ) * (r / (n : ℝ)) := by field_simp [hn_pos.ne']
  rcases hlt1 with h1 | h1 <;> rcases hlt2 with h2 | h2
  · have habs : |y₁ - y₂| < r / (n : ℝ) := by rw [abs_lt]; constructor <;> linarith [hhalf]
    rw [hdiff, abs_mul, abs_of_pos hrn_pos] at habs
    have hlt1' : |(m : ℝ)| < 1 := (mul_lt_iff_lt_one_left hrn_pos).mp habs
    have hm_abs : |m| < 1 := by exact_mod_cast hlt1'
    rw [abs_lt] at hm_abs; omega
  · have hlo : -r < y₁ - y₂ := by linarith
    have hhi : y₁ - y₂ < -r + r / (n : ℝ) := by linarith [hhalf]
    rw [hdiff] at hlo hhi
    have h1 : -(n : ℤ) < m := by exact_mod_cast (by nlinarith [hr_eq] : -(n : ℝ) < (m : ℝ))
    have h2 : m < -(n : ℤ) + 1 := by exact_mod_cast (by nlinarith [hr_eq] : (m : ℝ) < -(n : ℝ) + 1)
    omega
  · have hlo : r - r / (n : ℝ) < y₁ - y₂ := by linarith [hhalf]
    have hhi : y₁ - y₂ < r := by linarith
    rw [hdiff] at hlo hhi
    have h1 : (n : ℤ) - 1 < m := by exact_mod_cast (by nlinarith [hr_eq] : (n : ℝ) - 1 < (m : ℝ))
    have h2 : m < (n : ℤ) := by exact_mod_cast (by nlinarith [hr_eq] : (m : ℝ) < (n : ℝ))
    omega
  · have habs : |y₁ - y₂| < r / (n : ℝ) := by rw [abs_lt]; constructor <;> linarith [hhalf]
    rw [hdiff, abs_mul, abs_of_pos hrn_pos] at habs
    have hlt1' : |(m : ℝ)| < 1 := (mul_lt_iff_lt_one_left hrn_pos).mp habs
    have hm_abs : |m| < 1 := by exact_mod_cast hlt1'
    rw [abs_lt] at hm_abs; omega

/-- **Lemma `lem:central` (`main.tex:610-614`, Chan 1998)**: For any even dimension `D`, any
`p ∈ ℝ^D`, and any dyadic scale `r = 2^{-ℓ}` (`ℓ ∈ ℕ`), there exists `j ∈ {0, …, D}` such that
`p + (j/(D+1), …, j/(D+1))` is `(1 / (2D + 2))`-central in its side-`r` grid cube. -/
theorem chan_central_shift {D : ℕ} (hDeven : Even D) (p : Fin D → ℝ) (ℓ : ℕ) :
    let r : ℝ := (2 : ℝ) ^ (-(ℓ : ℤ))
    ∃ j : Fin (D + 1),
      IsDeltaCentral (1 / (2 * (D : ℝ) + 2)) r (fun k ↦ p k + (j : ℝ) / ((D : ℝ) + 1)) := by
  intro r
  have hr : 0 < r := zpow_pos (by norm_num) _
  set n : ℕ := D + 1
  have hn_pos : 0 < n := Nat.succ_pos D
  have hn_odd : Odd n := by obtain ⟨m, rfl⟩ := hDeven; exact ⟨m, by omega⟩
  have hcop : Nat.Coprime (2 ^ ℓ) n := (Nat.coprime_two_left.mpr hn_odd).pow_left ℓ
  let φ : Fin n → Fin n := fun j ↦ ⟨(j.val * 2 ^ ℓ) % n, Nat.mod_lt _ hn_pos⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hmod : a.val * 2 ^ ℓ ≡ b.val * 2 ^ ℓ [MOD n] := congrArg Fin.val hab
    have hcong := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hcong
    exact Fin.ext hcong
  have hmod_shift : ∀ (x : ℝ) (j : Fin n),
      realMod (x + (j : ℝ) / (n : ℝ)) r = realMod (x + ((φ j : ℝ) / (n : ℝ)) * r) r := by
    intro x j
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hdm : ((j.val * 2 ^ ℓ : ℕ) : ℝ) =
        ((j.val * 2 ^ ℓ / n : ℕ) : ℝ) * (n : ℝ) + (φ j : ℝ) := by
      have h := Nat.div_add_mod (j.val * 2 ^ ℓ) n
      have hcast : ((n * (j.val * 2 ^ ℓ / n) + (j.val * 2 ^ ℓ) % n : ℕ) : ℝ) =
          ((j.val * 2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_mul] at hcast
      change ((j.val * 2 ^ ℓ : ℕ) : ℝ) =
        ((j.val * 2 ^ ℓ / n : ℕ) : ℝ) * (n : ℝ) + (((j.val * 2 ^ ℓ) % n : ℕ) : ℝ)
      linarith
    have hr_mul : r * (2 : ℝ) ^ ℓ = 1 := by
      simp only [r, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    have heq : (j : ℝ) / (n : ℝ) =
        ((φ j : ℝ) / (n : ℝ)) * r + ((j.val * 2 ^ ℓ / n : ℕ) : ℤ) * r := by
      have h1 : (j : ℝ) / (n : ℝ) = (((j.val * 2 ^ ℓ : ℕ) : ℝ) / (n : ℝ)) * r := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc (j : ℝ) / (n : ℝ) = ((j : ℝ) / (n : ℝ)) * (r * (2 : ℝ) ^ ℓ) := by rw [hr_mul, mul_one]
          _ = ((j : ℝ) * (2 : ℝ) ^ ℓ / (n : ℝ)) * r := by ring
      rw [h1, hdm, Int.cast_natCast]
      field_simp [hn_r.ne']
      ring
    rw [heq, ← add_assoc, realMod_add_int_mul _ hr]
  let bad : Fin D → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun j : Fin n ↦
      ¬ ((1 / (2 * (n : ℝ))) * r ≤ realMod (p k + ((φ j : ℝ) / (n : ℝ)) * r) r ∧
         realMod (p k + ((φ j : ℝ) / (n : ℝ)) * r) r ≤ (1 - 1 / (2 * (n : ℝ))) * r)
  have hcard_bad : (Finset.univ.biUnion bad).card ≤ D := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ k : Fin D, (bad k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin D, 1 :=
          Finset.sum_le_sum fun k _ ↦ card_bad_shifts_le_one hn_pos hr (p k) φ hφ_inj
      _ = D := by simp
  have hlt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin, n]; omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, fun k ↦ ?_⟩
  have hnot : j ∉ bad k := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  have hn_cast : (n : ℝ) = (D : ℝ) + 1 := by simp [n]
  have h2n : 2 * (n : ℝ) = 2 * (D : ℝ) + 2 := by rw [hn_cast]; ring
  rw [← hn_cast, ← h2n, hmod_shift (p k) j]
  exact hnot

end ShiftingLemmas

/-! ### Coherent 2-adic dyadic shifts across all scales `m ∈ ℤ` -/

section DyadicShifts

/-- Recursive 2-adic lift `a < 2^k` solving `n * a ≡ r (mod 2^k)` for odd `n`. -/
def shiftLift (n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let a := shiftLift n r k
    if (n * a) % 2 ^ (k + 1) = r % 2 ^ (k + 1) then a else a + 2 ^ k

theorem shiftLift_zero_step (n r : ℕ) : shiftLift n r 0 = 0 := by rfl

theorem shiftLift_zero (n k : ℕ) : shiftLift n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftLift, ih]

theorem shiftLift_lt (n r k : ℕ) : shiftLift n r k < 2 ^ k := by
  induction k with
  | zero => simp [shiftLift]
  | succ k ih =>
    simp only [shiftLift]
    split_ifs
    · exact ih.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
    · rw [pow_succ, mul_two]; omega

theorem shiftLift_step (n r k : ℕ) :
    shiftLift n r (k + 1) = shiftLift n r k ∨
    shiftLift n r (k + 1) = shiftLift n r k + 2 ^ k := by
  simp only [shiftLift]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem shiftLift_congr {n : ℕ} (hnodd : Odd n) (r k : ℕ) :
    (n * shiftLift n r k) % 2 ^ k = r % 2 ^ k := by
  induction k with
  | zero => simp [shiftLift, Nat.mod_one]
  | succ k ih =>
    simp only [shiftLift]
    split_ifs with heq
    · exact heq
    · set a := shiftLift n r k
      have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hmod_split : ∀ x : ℕ,
          x % 2 ^ (k + 1) = x % 2 ^ k ∨ x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k := by
        intro x
        have h1 : x % 2 ^ (k + 1) % 2 ^ k = x % 2 ^ k :=
          Nat.mod_mod_of_dvd x (by rw [pow_succ]; exact dvd_mul_right _ _)
        have h2 : x % 2 ^ (k + 1) < 2 ^ k * 2 := by
          rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
        have h3 : x % 2 ^ (k + 1) / 2 ^ k = 0 ∨ x % 2 ^ (k + 1) / 2 ^ k = 1 := by
          have hlt2 : x % 2 ^ (k + 1) / 2 ^ k < 2 :=
            (Nat.div_lt_iff_lt_mul h2k_pos).mpr (by linarith)
          match hq : x % 2 ^ (k + 1) / 2 ^ k with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr rfl
          | m + 2 => rw [hq] at hlt2; omega
        have hdm := Nat.div_add_mod (x % 2 ^ (k + 1)) (2 ^ k)
        rw [h1] at hdm
        rcases h3 with h | h <;> rw [h] at hdm <;> [left; right] <;> linarith
      have hna_mod := hmod_split (n * a)
      have hr_mod := hmod_split r
      obtain ⟨t, rfl⟩ := hnodd
      have hflip : ((2 * t + 1) * (a + 2 ^ k)) % 2 ^ (k + 1) =
          (((2 * t + 1) * a) % 2 ^ (k + 1) + 2 ^ k) % 2 ^ (k + 1) := by
        have hexp : (2 * t + 1) * (a + 2 ^ k) = (2 * t + 1) * a + 2 ^ k + t * 2 ^ (k + 1) := by
          rw [hpow]; ring
        rw [hexp, Nat.add_mul_mod_self_right, Nat.add_mod ((2 * t + 1) * a),
          Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ (k + 1)),
          Nat.add_mod (((2 * t + 1) * a) % 2 ^ (k + 1)), Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ (k + 1))]
      rw [hflip]
      have hr_lt : r % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2k_pos
      rcases hna_mod with h1 | h1 <;> rcases hr_mod with h2 | h2
      · exfalso; exact heq (by rw [h1, h2, ih])
      · rw [h1, h2, ih, Nat.mod_eq_of_lt (by omega)]
      · rw [h1, h2, ih]
        have heq2 : r % 2 ^ k + 2 ^ k + 2 ^ k = r % 2 ^ k + 1 * 2 ^ (k + 1) := by rw [hpow]; ring
        rw [heq2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; exact heq (by rw [h1, h2, ih])

/-- Coherent 2-adic grid shift at scale `m ∈ ℤ` for odd modulus `n` and index `r`:
`shiftLift n r m.toNat - r / n` for `m ≥ 0`, and `-r / n` for `m < 0`. -/
def dyadicShift (n r : ℕ) (m : ℤ) : ℝ :=
  if 0 ≤ m then (shiftLift n r m.toNat : ℝ) - (r : ℝ) / (n : ℝ)
  else -((r : ℝ) / (n : ℝ))

theorem dyadicShift_zero (n : ℕ) (m : ℤ) : dyadicShift n 0 m = 0 := by
  simp [dyadicShift, shiftLift_zero]

theorem dyadicShift_of_nonneg (n r : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    dyadicShift n r m = (shiftLift n r m.toNat : ℝ) - (r : ℝ) / (n : ℝ) := by
  simp [dyadicShift, hm]

theorem dyadicShift_of_neg (n r : ℕ) {m : ℤ} (hm : m < 0) :
    dyadicShift n r m = -((r : ℝ) / (n : ℝ)) := by
  simp [dyadicShift, not_le.mpr hm]

theorem dyadicShift_step (n r : ℕ) (m : ℤ) :
    dyadicShift n r (m + 1) - dyadicShift n r m = 0 ∨
    dyadicShift n r (m + 1) - dyadicShift n r m = (2 : ℝ) ^ m := by
  by_cases hm : 0 ≤ m
  · rw [dyadicShift_of_nonneg n r (by omega), dyadicShift_of_nonneg n r hm]
    have htoNat : (m + 1).toNat = m.toNat + 1 := by omega
    rw [htoNat]
    rcases shiftLift_step n r m.toNat with h | h
    · left; rw [h]; ring
    · right; rw [h, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have hm_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ m.toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hm]
        rw [zpow_natCast]
      rw [hm_eq]; ring
  · left
    by_cases hm1 : m = -1
    · subst hm1
      rw [show (-1 : ℤ) + 1 = 0 by rfl, dyadicShift_of_nonneg n r le_rfl,
        dyadicShift_of_neg n r (by omega)]
      simp [shiftLift]
    · rw [dyadicShift_of_neg n r (by omega), dyadicShift_of_neg n r (by omega)]
      ring

/-- Multi-step nesting: for any `t : ℕ`, `dyadicShift n r (m + t) - dyadicShift n r m = c * 2^m`
for an integer `0 ≤ c < 2^t`. -/
theorem dyadicShift_multi_step (n r : ℕ) (m : ℤ) (t : ℕ) :
    ∃ c : ℕ, c < 2 ^ t ∧
      dyadicShift n r (m + (t : ℤ)) - dyadicShift n r m = (c : ℝ) * (2 : ℝ) ^ m := by
  induction t with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ t ih =>
    obtain ⟨c, hc_lt, hc_eq⟩ := ih
    rcases dyadicShift_step n r (m + (t : ℤ)) with hstep | hstep
    · refine ⟨c, hc_lt.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self t)), ?_⟩
      have h1 : m + ((t + 1 : ℕ) : ℤ) = m + (t : ℤ) + 1 := by push_cast; ring
      rw [h1]; linarith
    · refine ⟨c + 2 ^ t, by rw [pow_succ, mul_two]; omega, ?_⟩
      have h1 : m + ((t + 1 : ℕ) : ℤ) = m + (t : ℤ) + 1 := by push_cast; ring
      rw [h1]
      have hpow : (2 : ℝ) ^ (m + (t : ℤ)) = (2 : ℝ) ^ t * (2 : ℝ) ^ m := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
      push_cast
      linarith

/-- Equidistribution at every scale `m ∈ ℤ`: for odd `n > 0` and any `m ∈ ℤ`, there exists an
injective map `φ : Fin n → Fin n` such that for all `r : Fin n`,
`dyadicShift n r m = K * 2^m - ((φ r) / n) * 2^m` for an integer `K : ℤ`. -/
theorem dyadicShift_equidistributed {n : ℕ} (hn_pos : 0 < n) (hnodd : Odd n) (m : ℤ) :
    ∃ (φ : Fin n → Fin n), Function.Injective φ ∧
      ∀ r : Fin n, ∃ K : ℤ,
        dyadicShift n r.val m = (K : ℝ) * (2 : ℝ) ^ m - ((φ r : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m := by
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  by_cases hm : 0 ≤ m
  · set k : ℕ := m.toNat
    have hm_eq : m = (k : ℤ) := (Int.toNat_of_nonneg hm).symm
    let qOf : Fin n → ℤ := fun r ↦ ((n * shiftLift n r.val k : ℤ) - (r.val : ℤ)) / (2 ^ k : ℤ)
    let φ : Fin n → Fin n := fun r ↦ ⟨((-qOf r) % (n : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (-qOf r) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg (-qOf r) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
      omega⟩
    have hqOf_mul : ∀ r : Fin n,
        qOf r * (2 ^ k : ℤ) = (n : ℤ) * (shiftLift n r.val k : ℤ) - (r.val : ℤ) := by
      intro r
      have hcong := shiftLift_congr hnodd r.val k
      have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ ((n * shiftLift n r.val k : ℤ) - (r.val : ℤ)) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        have h1 : ((n * shiftLift n r.val k : ℤ) % (2 ^ k : ℕ)) = ((r.val : ℤ) % (2 ^ k : ℕ)) := by
          exact_mod_cast hcong
        rw [h1, sub_self, Int.zero_emod]
      have hcast : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
      rw [hcast] at hdvd
      exact Int.ediv_mul_cancel hdvd
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ heq
      have hmod_q : (-qOf r₁) % (n : ℤ) = (-qOf r₂) % (n : ℤ) := by
        have h1 : ((-qOf r₁) % (n : ℤ)).toNat = ((-qOf r₂) % (n : ℤ)).toNat := congrArg Fin.val heq
        have hnn1 := Int.emod_nonneg (-qOf r₁) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg (-qOf r₂) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
        omega
      have hdvd_q : (n : ℤ) ∣ (qOf r₁ - qOf r₂) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have : qOf r₁ - qOf r₂ = (-qOf r₂) - (-qOf r₁) := by ring
        rw [this, Int.sub_emod, hmod_q, sub_self, Int.zero_emod]
      have hdvd_mul : (n : ℤ) ∣ (qOf r₁ * (2 ^ k : ℤ) - qOf r₂ * (2 ^ k : ℤ)) := by
        rw [← sub_mul]; exact dvd_mul_of_dvd_left hdvd_q _
      rw [hqOf_mul r₁, hqOf_mul r₂] at hdvd_mul
      have hdvd_r : (n : ℤ) ∣ ((r₂.val : ℤ) - (r₁.val : ℤ)) := by
        have h1 : (n : ℤ) * (shiftLift n r₁.val k : ℤ) - (r₁.val : ℤ) -
            ((n : ℤ) * (shiftLift n r₂.val k : ℤ) - (r₂.val : ℤ)) =
            (n : ℤ) * ((shiftLift n r₁.val k : ℤ) - (shiftLift n r₂.val k : ℤ)) +
            ((r₂.val : ℤ) - (r₁.val : ℤ)) := by ring
        rw [h1] at hdvd_mul
        exact (Int.dvd_add_right (dvd_mul_right (n : ℤ) _)).mp hdvd_mul
      have hlt1 : (r₁.val : ℤ) < (n : ℤ) := by exact_mod_cast r₁.isLt
      have hlt2 : (r₂.val : ℤ) < (n : ℤ) := by exact_mod_cast r₂.isLt
      obtain ⟨t, ht⟩ := hdvd_r
      have : r₁.val = r₂.val := by
        rcases lt_trichotomy t 0 with hneg | rfl | hpos
        · nlinarith
        · omega
        · nlinarith
      exact Fin.ext this
    refine ⟨φ, hφ_inj, fun r ↦ ?_⟩
    set K : ℤ := -((-qOf r) / (n : ℤ))
    refine ⟨K, ?_⟩
    have hdiv_mod : -qOf r = (n : ℤ) * ((-qOf r) / (n : ℤ)) + (-qOf r) % (n : ℤ) :=
      (Int.mul_ediv_add_emod (-qOf r) (n : ℤ)).symm
    have hnn := Int.emod_nonneg (-qOf r) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
    have hφ_cast : ((φ r : ℕ) : ℤ) = (-qOf r) % (n : ℤ) := by
      simp only [φ]; exact Int.toNat_of_nonneg hnn
    have hq_eq : (qOf r : ℝ) = (K : ℝ) * (n : ℝ) - (φ r : ℝ) := by
      have h1 : qOf r = K * (n : ℤ) - ((φ r : ℕ) : ℤ) := by
        rw [hφ_cast]; simp only [K]; linarith
      exact_mod_cast h1
    rw [dyadicShift_of_nonneg n r.val hm]
    have hmul_r : (qOf r : ℝ) * (2 : ℝ) ^ m =
        (n : ℝ) * (shiftLift n r.val k : ℝ) - (r.val : ℝ) := by
      rw [hm_eq, zpow_natCast]
      exact_mod_cast hqOf_mul r
    have hdiv : (shiftLift n r.val k : ℝ) - (r.val : ℝ) / (n : ℝ) =
        ((qOf r : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m := by
      field_simp [hn_r.ne']
      linarith
    rw [hdiv, hq_eq]
    field_simp [hn_r.ne']
  · set k : ℕ := (-m).toNat
    have hm_eq : m = -(k : ℤ) := by omega
    have hcop : Nat.Coprime (2 ^ k) n := (Nat.coprime_two_left.mpr hnodd).pow_left k
    let φ : Fin n → Fin n := fun r ↦ ⟨(r.val * 2 ^ k) % n, Nat.mod_lt _ hn_pos⟩
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hmod : a.val * 2 ^ k ≡ b.val * 2 ^ k [MOD n] := congrArg Fin.val hab
      have hcong := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hcong
      exact Fin.ext hcong
    refine ⟨φ, hφ_inj, fun r ↦ ?_⟩
    refine ⟨-((r.val * 2 ^ k / n : ℕ) : ℤ), ?_⟩
    rw [dyadicShift_of_neg n r.val (not_le.mp hm), hm_eq, zpow_neg, zpow_natCast,
      Int.cast_neg, Int.cast_natCast]
    have hdm : ((r.val * 2 ^ k : ℕ) : ℝ) =
        ((r.val * 2 ^ k / n : ℕ) : ℝ) * (n : ℝ) + (φ r : ℝ) := by
      have h := Nat.div_add_mod (r.val * 2 ^ k) n
      have hcast : ((n * (r.val * 2 ^ k / n) + (r.val * 2 ^ k) % n : ℕ) : ℝ) =
          ((r.val * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_mul] at hcast
      change ((r.val * 2 ^ k : ℕ) : ℝ) =
        ((r.val * 2 ^ k / n : ℕ) : ℝ) * (n : ℝ) + (((r.val * 2 ^ k) % n : ℕ) : ℝ)
      linarith
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [hn_r.ne', h2k_ne]
    have hcast : (r.val : ℝ) * (2 : ℝ) ^ k = ((r.val * 2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith

/-- Centrality across all scales `m ∈ ℤ` using `dyadicShift (D + 1) j m`: for `2 ≤ d`,
`D = 2 * (d / 2)`, any point `u : Fin (d - 1) → ℝ`, and any scale `m : ℤ`, there exists
`j : Fin (D + 1)` such that `u - dyadicShift (D + 1) j m` is `(1 / (2D + 2))`-central at scale
`2^m`. -/
theorem dyadicShift_central {d : ℕ} (hd : 2 ≤ d) (u : Fin (d - 1) → ℝ) (m : ℤ) :
    let D : ℕ := 2 * (d / 2)
    ∃ j : Fin (D + 1),
      IsDeltaCentral (1 / (2 * (D : ℝ) + 2)) ((2 : ℝ) ^ m)
        (fun k ↦ u k - dyadicShift (D + 1) j.val m) := by
  intro D
  set n : ℕ := D + 1
  have hn_pos : 0 < n := Nat.succ_pos D
  have hn_odd : Odd n := ⟨d / 2, by simp [n, D]⟩
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := dyadicShift_equidistributed hn_pos hn_odd m
  have hmod_eq : ∀ (x : ℝ) (j : Fin n),
      realMod (x - dyadicShift n j.val m) ((2 : ℝ) ^ m) =
        realMod (x + ((φ j : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m) ((2 : ℝ) ^ m) := by
    intro x j
    obtain ⟨K, hK⟩ := hφ_eq j
    have hsub : x - dyadicShift n j.val m =
        (x + ((φ j : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m) - (K : ℝ) * (2 : ℝ) ^ m := by
      rw [hK]; ring
    rw [hsub, realMod_sub_int_mul _ h2m_pos K]
  let bad : Fin (d - 1) → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun j : Fin n ↦
      ¬ ((1 / (2 * (n : ℝ))) * (2 : ℝ) ^ m ≤
          realMod (u k + ((φ j : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m) ((2 : ℝ) ^ m) ∧
         realMod (u k + ((φ j : ℝ) / (n : ℝ)) * (2 : ℝ) ^ m) ((2 : ℝ) ^ m) ≤
          (1 - 1 / (2 * (n : ℝ))) * (2 : ℝ) ^ m)
  have hcard_bad : (Finset.univ.biUnion bad).card ≤ d - 1 := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ k : Fin (d - 1), (bad k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin (d - 1), 1 :=
          Finset.sum_le_sum fun k _ ↦ card_bad_shifts_le_one hn_pos h2m_pos (u k) φ hφ_inj
      _ = d - 1 := by simp
  have hd_le_D : d - 1 ≤ D := by simp only [D]; omega
  have hlt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin, n]; omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, fun k ↦ ?_⟩
  have hnot : j ∉ bad k := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  have h2n : 2 * (n : ℝ) = 2 * (D : ℝ) + 2 := by simp [n]; ring
  rw [← h2n, hmod_eq (u k) j]
  exact hnot

end DyadicShifts

end Papers.arxiv_2305_01356
