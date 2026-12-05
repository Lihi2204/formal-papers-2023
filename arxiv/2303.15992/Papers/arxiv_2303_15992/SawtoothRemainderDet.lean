module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Dynamics.Circle.DenjoyKoksma
public import PaperLib.Dynamics.Circle.OstrowskiBirkhoff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Deterministic Bernoulli-2 Ostrowski Decomposition for Shifted Sawtooth Sums

This module proves an explicit `O(K)` Ostrowski-digit approximation for centered Birkhoff sums of
any rationally shifted sawtooth observable `t ↦ Int.fract (t - q) - 1 / 2` (`q : ℚ`) along
remainders `N' < q_{K-1}` shifted by a leading block `b * q_{K-1} * α`:

- **Periodic second Bernoulli polynomial `perBernoulli2`**: algebraic Lipschitz, symmetry, step
  difference, and Kubert multiplication identities (`|∑_{u < a} perBernoulli2 (u / a - θ)| ≤
  1 / (6 * a)`), proved purely algebraically without integration.
- **Upper-tail Ostrowski telescoping (`ostrowskiUpperTail`)**: splits `S_{N'}(f, α, b q_{K-1} α)`
  from top to bottom across levels `0 ≤ ℓ < K - 1`, with phase error `|θ_hi| < 2 / q_{ℓ+1}`.
- **Shifted-sawtooth Ostrowski approximation (`abs_shiftedSawtooth_ostrowski_rem_sub_le`)**:
  approximates `S_{N'}(t ↦ Int.fract (t - q) - 1 / 2, α, (b * q_{K-1}) * α)` within `46 * K` by a
  sum of single-digit Bernoulli-2 terms `sawtoothOstrowskiTerm q α ℓ (ostrowskiDigit α N' ℓ)`, and
  decomposes each term into a zero-mean fluctuation `U` plus explicit drift
  `(-1)^(ℓ + 1) * (1 / 2) * perBernoulli2 (q_ℓ * q) * a_{ℓ+1}` up to `1 / 12`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Deterministic Ostrowski-remainder foundation replacing the super-`K log K` growth-reduction
    step (lines 857, 1298) across Theorem 1, Corollary 2, Theorem 3(i), Theorem 7, and
    Proposition 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2303_15992

open Dynamics Finset MeasureTheory Set
open PaperLib.Dynamics

/-! ### 1. Periodic Second Bernoulli Polynomial and Kubert Sum Identity -/

section Bernoulli2Algebra

/-- Second Bernoulli polynomial `B₂(x) = x^2 - x + 1 / 6` on `ℝ`. -/
noncomputable def bernoulli2 (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- `1`-periodic second Bernoulli polynomial `B₂(Int.fract x)`. -/
noncomputable def perBernoulli2 (x : ℝ) : ℝ := bernoulli2 (Int.fract x)

lemma bernoulli2_symm (x : ℝ) : bernoulli2 (1 - x) = bernoulli2 x := by
  dsimp only [bernoulli2]; ring

lemma abs_bernoulli2_le_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |bernoulli2 x| ≤ 1 / 6 := by
  dsimp only [bernoulli2]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]

lemma abs_perBernoulli2_le (x : ℝ) : |perBernoulli2 x| ≤ 1 / 6 :=
  abs_bernoulli2_le_of_mem_Icc (Int.fract_nonneg x) (Int.fract_lt_one x).le

lemma perBernoulli2_periodic : Function.Periodic perBernoulli2 1 := fun x ↦ by
  dsimp only [perBernoulli2]; rw [Int.fract_add_one]

lemma perBernoulli2_add_int (x : ℝ) (m : ℤ) : perBernoulli2 (x + (m : ℝ)) = perBernoulli2 x := by
  simpa using perBernoulli2_periodic.int_mul m x

lemma perBernoulli2_neg (x : ℝ) : perBernoulli2 (-x) = perBernoulli2 x := by
  dsimp only [perBernoulli2]
  by_cases h0 : Int.fract x = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = (k : ℝ) := ⟨⌊x⌋, by linarith [Int.fract_add_floor x]⟩
    have h1 : Int.fract (-(k : ℝ)) = 0 := by
      rw [← Int.cast_neg]; exact Int.fract_intCast (-k)
    rw [h0, h1]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0)
    have hlt1 : Int.fract x < 1 := Int.fract_lt_one x
    have hneg_fr : Int.fract (-x) = 1 - Int.fract x := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-⌊x⌋ - 1, ?_⟩⟩
      push_cast; linarith [Int.fract_add_floor x]
    rw [hneg_fr, bernoulli2_symm]

/-- Step-difference identity for `perBernoulli2`: for `1 ≤ a`, if `Int.fract y + 1 / a < 1` then
`(a / 2) * (perBernoulli2 (y + 1 / a) - perBernoulli2 y) = (Int.fract y - 1 / 2) + 1 / (2 * a)`,
and in all cases `|(a / 2) * (perBernoulli2 (y + 1 / a) - perBernoulli2 y)| ≤ 1 / 2`. -/
lemma perBernoulli2_step_add {a : ℕ} (ha : 1 ≤ a) (y : ℝ) :
    (Int.fract y + 1 / (a : ℝ) < 1 →
      ((a : ℝ) / 2) * (perBernoulli2 (y + 1 / (a : ℝ)) - perBernoulli2 y) =
        (Int.fract y - 1 / 2) + 1 / (2 * (a : ℝ))) ∧
    |((a : ℝ) / 2) * (perBernoulli2 (y + 1 / (a : ℝ)) - perBernoulli2 y)| ≤ 1 / 2 := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1a_le : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ ha1 haR.le
  set w : ℝ := Int.fract y
  have hw0 : 0 ≤ w := Int.fract_nonneg y
  have hw1 : w < 1 := Int.fract_lt_one y
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · have hfr : Int.fract (y + 1 / (a : ℝ)) = w + 1 / (a : ℝ) := by
      refine Int.fract_eq_iff.mpr ⟨by positivity, hlt, ⟨⌊y⌋, ?_⟩⟩
      dsimp only [w]; linarith [Int.fract_add_floor y]
    dsimp only [perBernoulli2, bernoulli2]
    rw [hfr]
    field_simp [haR.ne']
    ring
  · by_cases hlt : w + 1 / (a : ℝ) < 1
    · have hfr : Int.fract (y + 1 / (a : ℝ)) = w + 1 / (a : ℝ) := by
        refine Int.fract_eq_iff.mpr ⟨by positivity, hlt, ⟨⌊y⌋, ?_⟩⟩
        dsimp only [w]; linarith [Int.fract_add_floor y]
      have heq : ((a : ℝ) / 2) * (perBernoulli2 (y + 1 / (a : ℝ)) - perBernoulli2 y) =
          (w - 1 / 2) + 1 / (2 * (a : ℝ)) := by
        dsimp only [perBernoulli2, bernoulli2]; rw [hfr]; field_simp [haR.ne']; ring
      rw [heq, abs_le]
      have hpos_div : 0 < 1 / (2 * (a : ℝ)) := by positivity
      have h1 : 1 / (a : ℝ) < 1 - w := by linarith
      have h2 : 1 / (2 * (a : ℝ)) = (1 / 2) * (1 / (a : ℝ)) := by ring
      constructor <;> linarith
    · have hge : 1 ≤ w + 1 / (a : ℝ) := not_lt.mp hlt
      have hfr : Int.fract (y + 1 / (a : ℝ)) = w + 1 / (a : ℝ) - 1 := by
        refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊y⌋ + 1, ?_⟩⟩
        dsimp only [w]; push_cast; linarith [Int.fract_add_floor y]
      dsimp only [perBernoulli2, bernoulli2]
      rw [hfr]
      set ε : ℝ := w + 1 / (a : ℝ) - 1
      have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
      have hε_hi : ε < 1 / (a : ℝ) := by dsimp only [ε]; linarith
      have hw_eq : w = 1 - (1 / (a : ℝ) - ε) := by dsimp only [ε]; ring
      have hval : ((a : ℝ) / 2) * ((ε ^ 2 - ε + 1 / 6) - (w ^ 2 - w + 1 / 6)) =
          (1 / 2) * (1 - 1 / (a : ℝ)) * (1 - 2 * (a : ℝ) * ε) := by
        rw [hw_eq]; field_simp [haR.ne']; ring
      change |((a : ℝ) / 2) * ((ε ^ 2 - ε + 1 / 6) - (w ^ 2 - w + 1 / 6))| ≤ 1 / 2
      rw [hval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sub_nonneg.mpr h1a_le)]
      have haε_nn : 0 ≤ (a : ℝ) * ε := mul_nonneg haR.le hε0
      have haε_lt1 : (a : ℝ) * ε < 1 := by
        have := mul_lt_mul_of_pos_left hε_hi haR
        rwa [mul_one_div_cancel haR.ne'] at this
      have hfac1 : 1 - 1 / (a : ℝ) ≤ 1 := by linarith [one_div_pos.mpr haR]
      have hfac2 : |1 - 2 * (a : ℝ) * ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc 1 / 2 * (1 - 1 / (a : ℝ)) * |1 - 2 * (a : ℝ) * ε|
          ≤ 1 / 2 * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hfac1 (by norm_num)) hfac2 (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring

private lemma sum_range_cast_nat (a : ℕ) :
    2 * (∑ j ∈ Finset.range a, (j : ℝ)) = (a : ℝ) * ((a : ℝ) - 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_range_cast_sq (a : ℕ) :
    6 * (∑ j ∈ Finset.range a, (j : ℝ) ^ 2) =
      (a : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Residue permutation helper: `u ↦ ((u + k₀) % a).toNat` bijects `Finset.range a` onto itself and
rewrites `Int.fract ((u - θ * a) / a)` as `(j + Int.fract (-a * θ)) / a`. -/
private lemma kubert_fract_perm {a : ℕ} (ha : 1 ≤ a) (θ : ℝ) :
    let ε := Int.fract (-(a : ℝ) * θ)
    ∃ σ : ℕ → ℕ, Set.BijOn σ (Finset.range a) (Finset.range a) ∧
      ∀ u ∈ Finset.range a,
        Int.fract ((u : ℝ) / (a : ℝ) - θ) = ((σ u : ℝ) + ε) / (a : ℝ) := by
  intro ε
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  let k₀ : ℤ := ⌊-(a : ℝ) * θ⌋
  have hk₀_eq : -(a : ℝ) * θ = (k₀ : ℝ) + ε := (Int.floor_add_fract _).symm
  have hε0 : 0 ≤ ε := Int.fract_nonneg _
  have hε1 : ε < 1 := Int.fract_lt_one _
  let σ : ℕ → ℕ := fun u ↦ (((u : ℤ) + k₀) % (a : ℤ)).toNat
  have hσ_cast : ∀ u, (σ u : ℤ) = ((u : ℤ) + k₀) % (a : ℤ) := fun u ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ haZ.ne')
  have hσ_lt : ∀ u, σ u < a := fun u ↦ by
    have hlt := Int.emod_lt_of_pos ((u : ℤ) + k₀) haZ
    rw [← hσ_cast u] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn σ (Finset.range a) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    have hm : ((u₁ : ℤ) + k₀) % (a : ℤ) = ((u₂ : ℤ) + k₀) % (a : ℤ) := by
      rw [← hσ_cast u₁, ← hσ_cast u₂, heq]
    have hdvd : (a : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) := by
      rw [show (u₁ : ℤ) - (u₂ : ℤ) = ((u₁ : ℤ) + k₀) - ((u₂ : ℤ) + k₀) by ring,
        Int.dvd_iff_emod_eq_zero, Int.sub_emod, hm, sub_self, Int.zero_emod]
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc; omega
  have himg : (Finset.range a).image σ = Finset.range a := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (hσ_lt u)
    · rw [Finset.card_image_of_injOn hinj]
  refine ⟨σ, ⟨fun u _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hσ_lt u)), hinj, fun j hj ↦ ?_⟩,
    fun u _ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_coe.mp hj)
    exact ⟨u, Finset.mem_coe.mpr hu, rfl⟩
  · let q_div : ℤ := ((u : ℤ) + k₀) / (a : ℤ)
    have hdiv : (u : ℤ) + k₀ = (a : ℤ) * q_div + (σ u : ℤ) := by
      have h := (Int.mul_ediv_add_emod ((u : ℤ) + k₀) (a : ℤ)).symm
      rwa [← hσ_cast u] at h
    have hdivR : (u : ℝ) + (k₀ : ℝ) = (a : ℝ) * (q_div : ℝ) + (σ u : ℝ) := by exact_mod_cast hdiv
    have hlt_a : (σ u : ℝ) + ε < (a : ℝ) := by
      have : (σ u : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hσ_lt u
      linarith
    refine Int.fract_eq_iff.mpr ⟨div_nonneg (by positivity) haR.le, (div_lt_one haR).mpr hlt_a,
      ⟨q_div, ?_⟩⟩
    field_simp [haR.ne']
    linarith

/-- **Kubert distribution identity for `perBernoulli2`**: for every `1 ≤ a` and `θ : ℝ`,
`∑ u ∈ Finset.range a, perBernoulli2 (u / a - θ) = (1 / a) * perBernoulli2 (-a * θ)`, and hence its
absolute value is at most `1 / (6 * a)`. -/
theorem sum_range_perBernoulli2_eq {a : ℕ} (ha : 1 ≤ a) (θ : ℝ) :
    (∑ u ∈ Finset.range a, perBernoulli2 ((u : ℝ) / (a : ℝ) - θ)) =
      perBernoulli2 (-(a : ℝ) * θ) / (a : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨σ, hbij, hfr⟩ := kubert_fract_perm ha θ
  set ε : ℝ := Int.fract (-(a : ℝ) * θ)
  have hcongr : ∑ u ∈ Finset.range a, perBernoulli2 ((u : ℝ) / (a : ℝ) - θ) =
      ∑ u ∈ Finset.range a, bernoulli2 (((σ u : ℝ) + ε) / (a : ℝ)) :=
    Finset.sum_congr rfl fun u hu ↦ by dsimp only [perBernoulli2]; rw [hfr u hu]
  have hbij_sum : ∑ u ∈ Finset.range a, bernoulli2 (((σ u : ℝ) + ε) / (a : ℝ)) =
      ∑ j ∈ Finset.range a, bernoulli2 (((j : ℝ) + ε) / (a : ℝ)) :=
    Finset.sum_bij (fun u _ ↦ σ u) (fun u hu ↦ hbij.mapsTo hu)
      (fun u₁ hu₁ u₂ hu₂ h ↦ hbij.injOn hu₁ hu₂ h)
      (fun j hj ↦ let ⟨u, hu, hσu⟩ := hbij.surjOn hj; ⟨u, Finset.mem_coe.mpr hu, hσu⟩)
      (fun _ _ ↦ rfl)
  rw [hcongr, hbij_sum]
  have hexp : ∀ j ∈ Finset.range a,
      bernoulli2 (((j : ℝ) + ε) / (a : ℝ)) =
        (1 / (a : ℝ) ^ 2) * (j : ℝ) ^ 2 + (2 * ε / (a : ℝ) ^ 2 - 1 / (a : ℝ)) * (j : ℝ) +
          (ε ^ 2 / (a : ℝ) ^ 2 - ε / (a : ℝ) + 1 / 6) := fun j _ ↦ by
    dsimp only [bernoulli2]; field_simp [haR.ne']; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := sum_range_cast_nat a
  have h2 := sum_range_cast_sq a
  have hs1 : ∑ j ∈ Finset.range a, (j : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by linarith
  have hs2 : ∑ j ∈ Finset.range a, (j : ℝ) ^ 2 =
      (a : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / 6 := by linarith
  rw [hs1, hs2]
  dsimp only [perBernoulli2, bernoulli2, ε]
  field_simp [haR.ne']
  ring

lemma abs_sum_range_perBernoulli2_le {a : ℕ} (ha : 1 ≤ a) (θ : ℝ) :
    |∑ u ∈ Finset.range a, perBernoulli2 ((u : ℝ) / (a : ℝ) - θ)| ≤ 1 / (6 * (a : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [sum_range_perBernoulli2_eq ha θ, abs_div, abs_of_pos haR]
  exact (div_le_div_of_nonneg_right (abs_perBernoulli2_le _) haR.le).trans_eq (by ring)

/-- Sign-symmetric version of `abs_sum_range_perBernoulli2_le`: works for both `+u / a` and
`-u / a` (`s = (-1)^ℓ`). -/
lemma abs_sum_range_perBernoulli2_signed_le {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (θ : ℝ) :
    |∑ u ∈ Finset.range a, perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ)| ≤
      1 / (6 * (a : ℝ)) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [hev.neg_one_pow]; simp only [one_mul]; exact abs_sum_range_perBernoulli2_le ha θ
  · rw [hodd.neg_one_pow]
    have hcongr : ∀ u ∈ Finset.range a,
        perBernoulli2 ((-1 : ℝ) * (u : ℝ) / (a : ℝ) - θ) =
          perBernoulli2 ((u : ℝ) / (a : ℝ) - (-θ)) := fun u _ ↦ by
      rw [← perBernoulli2_neg]; congr 1; ring
    rw [Finset.sum_congr rfl hcongr]
    exact abs_sum_range_perBernoulli2_le ha (-θ)

/-- Counting points of the shifted lattice `(-1)^ℓ * u / a - θ` within circle distance `≤ 3 / a` of
`ℤ`: for `1 ≤ a`, at most `8` indices `u ∈ Finset.range a` satisfy
`Real.distInt ((-1)^ℓ * u / a - θ) ≤ 3 / a`. -/
lemma card_filter_distInt_signed_div_le {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (θ : ℝ) :
    ((Finset.range a).filter fun u : ℕ ↦
      Real.distInt ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ) ≤ 3 / (a : ℝ)).card ≤ 8 := by
  by_cases ha8 : a ≤ 8
  · exact (Finset.card_filter_le _ _).trans ((Finset.card_range a).trans_le ha8)
  · have ha_gt8 : 8 < a := not_le.mp ha8
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    let θ' : ℝ := if Even ℓ then θ else -θ
    have hdist_eq : ∀ u : ℕ, Real.distInt ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ) =
        Real.distInt ((u : ℝ) / (a : ℝ) - θ') := fun u ↦ by
      rcases Nat.even_or_odd ℓ with hev | hodd
      · simp [θ', hev, hev.neg_one_pow]
      · have hnot : ¬ Even ℓ := Nat.not_even_iff_odd.mpr hodd
        simp only [θ', hnot, ↓reduceIte, hodd.neg_one_pow]
        rw [← Real.distInt_neg]; congr 1; ring
    obtain ⟨σ, hbij, hfr⟩ := kubert_fract_perm ha θ'
    set ε : ℝ := Int.fract (-(a : ℝ) * θ')
    have hε0 : 0 ≤ ε := Int.fract_nonneg _
    have hε1 : ε < 1 := Int.fract_lt_one _
    let T : Finset ℕ := {0, 1, 2, 3, a - 4, a - 3, a - 2, a - 1}
    have hT_card : T.card ≤ 8 := by
      dsimp only [T]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      simp
    have himg_sub : ((Finset.range a).filter fun u : ℕ ↦
        Real.distInt ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ) ≤ 3 / (a : ℝ)).image σ ⊆ T := by
      rintro j hj
      obtain ⟨u, hu_f, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hu_r, hle⟩ := Finset.mem_filter.mp hu_f
      rw [hdist_eq u] at hle
      have hfr_u := hfr u hu_r
      have hσ_lt : σ u < a := Finset.mem_range.mp (hbij.mapsTo hu_r)
      let y : ℝ := (u : ℝ) / (a : ℝ) - θ'
      have hy_fr : y = (⌊y⌋ : ℝ) + ((σ u : ℝ) + ε) / (a : ℝ) := by
        rw [← hfr_u]; linarith [Int.fract_add_floor y]
      have hd_fr : Real.distInt y = Real.distInt (((σ u : ℝ) + ε) / (a : ℝ)) := by
        conv_lhs => rw [hy_fr, add_comm, Real.distInt_add_intCast]
      rw [hd_fr] at hle
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (((σ u : ℝ) + ε) / (a : ℝ))
      rw [hm] at hle
      have hw0 : 0 ≤ ((σ u : ℝ) + ε) / (a : ℝ) := div_nonneg (by positivity) haR.le
      have hw1 : ((σ u : ℝ) + ε) / (a : ℝ) < 1 := (div_lt_one haR).mpr (by
        have : (σ u : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hσ_lt
        linarith)
      have ha8R : (8 : ℝ) < (a : ℝ) := Nat.cast_lt.mpr ha_gt8
      have h3a_lt : 3 / (a : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ haR two_pos]; linarith
      obtain ⟨hl1, hl2⟩ := abs_le.mp hle
      have hm01 : m = 0 ∨ m = 1 := by
        have hm_lo : (-1 : ℝ) < (m : ℝ) := by linarith
        have hm_hi : (m : ℝ) < 2 := by linarith
        have h1 : (-1 : ℤ) < m := by exact_mod_cast hm_lo
        have h2 : m < (2 : ℤ) := by exact_mod_cast hm_hi
        omega
      rcases hm01 with rfl | rfl
      · simp only [Int.cast_zero, sub_zero] at hl2
        have h1 : (σ u : ℝ) + ε ≤ 3 := (div_le_div_iff_of_pos_right haR).mp hl2
        have h2_lt : σ u < 4 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
        dsimp only [T]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · simp only [Int.cast_one] at hl1
        have h1 : (a : ℝ) - 3 ≤ (σ u : ℝ) + ε := by
          have hmul := mul_le_mul_of_nonneg_right
            (by linarith : 1 - 3 / (a : ℝ) ≤ ((σ u : ℝ) + ε) / (a : ℝ)) haR.le
          have hs1 : (1 - 3 / (a : ℝ)) * (a : ℝ) = (a : ℝ) - 3 := by field_simp [haR.ne']
          have hs2 : ((σ u : ℝ) + ε) / (a : ℝ) * (a : ℝ) = (σ u : ℝ) + ε :=
            div_mul_cancel₀ _ haR.ne'
          linarith
        have h2_lt : a - 4 < σ u + 1 := by
          apply Nat.cast_lt (α := ℝ).mp
          rw [Nat.cast_sub (by omega : 4 ≤ a), Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          linarith
        dsimp only [T]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hinj_sub : Set.InjOn σ (((Finset.range a).filter fun u : ℕ ↦
        Real.distInt ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ) ≤ 3 / (a : ℝ)) : Set ℕ) :=
      hbij.injOn.mono (by intro u hu; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1)
    rw [← Finset.card_image_of_injOn hinj_sub]
    exact (Finset.card_le_card himg_sub).trans hT_card

private lemma abs_sum_fract_div_sub_perBernoulli2_le {a u : ℕ} (ha : 1 ≤ a) (hu : u ≤ a)
    (θ : ℝ) :
    |(∑ b' ∈ Finset.range u, (Int.fract ((b' : ℝ) / (a : ℝ) - θ) - 1 / 2)) -
      ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) - θ) - perBernoulli2 θ)| ≤ 2 := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [← perBernoulli2_neg θ]
  have htel : ∑ b' ∈ Finset.range u,
        ((a : ℝ) / 2) * (perBernoulli2 (((b' + 1 : ℕ) : ℝ) / (a : ℝ) - θ) -
          perBernoulli2 ((b' : ℝ) / (a : ℝ) - θ)) =
      ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) - θ) - perBernoulli2 (-θ)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub
      (fun k : ℕ ↦ perBernoulli2 ((k : ℝ) / (a : ℝ) - θ)) u]
    simp [zero_sub]
  rw [← htel, ← Finset.sum_sub_distrib]
  let wrap : Finset ℕ := (Finset.range u).filter fun b' ↦
    1 ≤ Int.fract ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ)
  have hwrap_card : wrap.card ≤ 1 := by
    obtain ⟨σ, hbij, hfr⟩ := kubert_fract_perm ha θ
    set ε := Int.fract (-(a : ℝ) * θ)
    have hε1 : ε < 1 := Int.fract_lt_one _
    have himg : wrap.image σ ⊆ {a - 1} := by
      rintro j hj
      obtain ⟨b', hb'w, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hb'u, hge⟩ := Finset.mem_filter.mp hb'w
      have hb'a : b' ∈ Finset.range a :=
        Finset.mem_range.mpr ((Finset.mem_range.mp hb'u).trans_le hu)
      rw [hfr b' hb'a] at hge
      have hσ_lt : σ b' < a := Finset.mem_range.mp (hbij.mapsTo hb'a)
      have h1 : (a : ℝ) ≤ (σ b' : ℝ) + ε + 1 := by
        rw [← add_div] at hge
        have := (le_div_iff₀ haR).mp hge
        linarith
      have h2_lt : a - 1 < σ b' + 1 := by
        apply Nat.cast_lt (α := ℝ).mp
        rw [Nat.cast_sub ha, Nat.cast_add, Nat.cast_one]
        linarith
      exact Finset.mem_singleton.mpr (by omega)
    have hinj_w : Set.InjOn σ (wrap : Set ℕ) := hbij.injOn.mono fun b' hb' ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr
        ((Finset.mem_range.mp (Finset.mem_filter.mp hb').1).trans_le hu))
    rw [← Finset.card_image_of_injOn hinj_w]
    exact (Finset.card_le_card himg).trans (by simp)
  let D : ℕ → ℝ := fun b' ↦
    (Int.fract ((b' : ℝ) / (a : ℝ) - θ) - 1 / 2) -
      ((a : ℝ) / 2) * (perBernoulli2 (((b' + 1 : ℕ) : ℝ) / (a : ℝ) - θ) -
        perBernoulli2 ((b' : ℝ) / (a : ℝ) - θ))
  change |∑ b' ∈ Finset.range u, D b'| ≤ 2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range u)
    (fun b' : ℕ ↦ 1 ≤ Int.fract ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ)) D]
  have hs1 : |∑ b' ∈ wrap, D b'| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b' _ ↦ ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hwrap_card))
    dsimp only [D]
    have harg : ((b' + 1 : ℕ) : ℝ) / (a : ℝ) - θ =
        ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ) := by push_cast; ring
    rw [harg]
    have hstep := (perBernoulli2_step_add ha ((b' : ℝ) / (a : ℝ) - θ)).2
    have hfr_abs : |Int.fract ((b' : ℝ) / (a : ℝ) - θ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [Int.fract_nonneg ((b' : ℝ) / (a : ℝ) - θ)],
        by linarith [Int.fract_lt_one ((b' : ℝ) / (a : ℝ) - θ)]⟩
    exact (abs_sub _ _).trans (by linarith)
  let nwrap : Finset ℕ := (Finset.range u).filter
    (fun b' : ℕ ↦ ¬ (1 ≤ Int.fract ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ)))
  have hs2 : |∑ b' ∈ nwrap, D b'| ≤ 1 / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1 / (2 * (a : ℝ))) fun b' hb' ↦ ?_).trans ?_)
    · have hlt : Int.fract ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ) < 1 :=
        not_le.mp (Finset.mem_filter.mp hb').2
      dsimp only [D]
      have harg : ((b' + 1 : ℕ) : ℝ) / (a : ℝ) - θ =
          ((b' : ℝ) / (a : ℝ) - θ) + 1 / (a : ℝ) := by push_cast; ring
      rw [harg, (perBernoulli2_step_add ha ((b' : ℝ) / (a : ℝ) - θ)).1 hlt]
      rw [show (Int.fract ((b' : ℝ) / (a : ℝ) - θ) - 1 / 2) -
          ((Int.fract ((b' : ℝ) / (a : ℝ) - θ) - 1 / 2) + 1 / (2 * (a : ℝ))) =
          -(1 / (2 * (a : ℝ))) by ring, abs_neg, abs_of_pos (by positivity)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc_le : (nwrap.card : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range u).trans_le hu)
      calc (nwrap.card : ℝ) * (1 / (2 * (a : ℝ)))
          ≤ (a : ℝ) * (1 / (2 * (a : ℝ))) := mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = 1 / 2 := by field_simp [haR.ne']
  exact (abs_add_le _ _).trans (by linarith)

/-- Telescoping comparison between the shifted-lattice sawtooth sum over `b' ∈ Finset.range u`
(`u ≤ a`) and `perBernoulli2`: differs by at most `3`. -/
lemma abs_sum_fract_signed_sub_perBernoulli2_le {a u : ℕ} (ha : 1 ≤ a) (hu : u ≤ a) (ℓ : ℕ)
    (θ : ℝ) :
    |(∑ b' ∈ Finset.range u,
        (Int.fract ((-1 : ℝ) ^ ℓ * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2)) -
      (-1 : ℝ) ^ ℓ * ((a : ℝ) / 2) *
        (perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ) - perBernoulli2 θ)| ≤ 3 := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [hev.neg_one_pow]; simp only [one_mul]
    exact (abs_sum_fract_div_sub_perBernoulli2_le ha hu θ).trans (by norm_num)
  · rw [hodd.neg_one_pow]
    let z : ℕ → ℝ := fun b' ↦ (b' : ℝ) / (a : ℝ) + θ
    have hzero_card : ((Finset.range u).filter fun b' ↦ Int.fract (z b') = 0).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
      obtain ⟨hb₁u, hz₁⟩ := Finset.mem_filter.mp hb₁
      obtain ⟨hb₂u, hz₂⟩ := Finset.mem_filter.mp hb₂
      have hb₁a : b₁ < a := (Finset.mem_range.mp hb₁u).trans_le hu
      have hb₂a : b₂ < a := (Finset.mem_range.mp hb₂u).trans_le hu
      have hi₁ : z b₁ = (⌊z b₁⌋ : ℝ) := by linarith [Int.fract_add_floor (z b₁)]
      have hi₂ : z b₂ = (⌊z b₂⌋ : ℝ) := by linarith [Int.fract_add_floor (z b₂)]
      have hdiff : ((b₁ : ℝ) - (b₂ : ℝ)) / (a : ℝ) = ((⌊z b₁⌋ - ⌊z b₂⌋ : ℤ) : ℝ) := by
        rw [sub_div, Int.cast_sub]
        have hz_sub : z b₁ - z b₂ = (b₁ : ℝ) / (a : ℝ) - (b₂ : ℝ) / (a : ℝ) := by
          dsimp only [z]; ring
        linarith
      set m : ℤ := ⌊z b₁⌋ - ⌊z b₂⌋
      have hmR : |(m : ℝ)| < 1 := by
        rw [← hdiff, abs_div, abs_of_pos haR, div_lt_one haR, abs_lt]
        have h1 : (b₁ : ℝ) < (a : ℝ) := by exact_mod_cast hb₁a
        have h2 : (b₂ : ℝ) < (a : ℝ) := by exact_mod_cast hb₂a
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b₁, Nat.cast_nonneg (α := ℝ) b₂]
      have hm0 : m = 0 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hmR
        have hi1 : (-1 : ℤ) < m := by exact_mod_cast h1
        have hi2 : m < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hm0, Int.cast_zero, div_eq_zero_iff] at hdiff
      rcases hdiff with hsub | ha0
      · exact_mod_cast sub_eq_zero.mp hsub
      · exact absurd ha0 haR.ne'
    have hpt_sum : |∑ b' ∈ Finset.range u,
          ((Int.fract ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2) +
            (Int.fract (z b') - 1 / 2))| ≤ 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range u) (fun b' ↦ Int.fract (z b') = 0)]
      have h0_sum : |∑ b' ∈ (Finset.range u).filter (fun b' ↦ Int.fract (z b') = 0),
          ((Int.fract ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2) +
            (Int.fract (z b') - 1 / 2))| ≤ 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b' hb' ↦ ?_).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hzero_card))
        have hz0 : Int.fract (z b') = 0 := (Finset.mem_filter.mp hb').2
        rw [hz0]
        have hfr1 := Int.fract_nonneg ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ)
        have hfr2 := Int.fract_lt_one ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ)
        rw [abs_le]; constructor <;> linarith
      have hn0_sum : ∑ b' ∈ (Finset.range u).filter (fun b' ↦ ¬ Int.fract (z b') = 0),
          ((Int.fract ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2) +
            (Int.fract (z b') - 1 / 2)) = 0 := by
        refine Finset.sum_eq_zero fun b' hb' ↦ ?_
        have hne0 : Int.fract (z b') ≠ 0 := (Finset.mem_filter.mp hb').2
        have hpos : 0 < Int.fract (z b') := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne0)
        have hlt1 : Int.fract (z b') < 1 := Int.fract_lt_one _
        have hneg_z : (-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ = -z b' := by dsimp only [z]; ring
        have hfr_neg : Int.fract (-z b') = 1 - Int.fract (z b') := by
          refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-⌊z b'⌋ - 1, ?_⟩⟩
          push_cast; linarith [Int.fract_add_floor (z b')]
        rw [hneg_z, hfr_neg]; ring
      rw [hn0_sum, add_zero]; exact h0_sum
    have hev0 : |(∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2)) -
        ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) - perBernoulli2 (-θ))| ≤ 2 := by
      have hz_eq : ∀ b' : ℕ, z b' = (b' : ℝ) / (a : ℝ) - (-θ) := fun b' ↦ by
        dsimp only [z]; ring
      simp_rw [hz_eq]
      simpa only [sub_neg_eq_add] using abs_sum_fract_div_sub_perBernoulli2_le ha hu (-θ)
    have hpb_neg : perBernoulli2 ((-1 : ℝ) * (u : ℝ) / (a : ℝ) - θ) =
        perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) := by
      rw [← perBernoulli2_neg]; congr 1; ring
    rw [perBernoulli2_neg θ] at hev0
    rw [hpb_neg]
    rw [Finset.sum_add_distrib] at hpt_sum
    have htri := abs_sub_le
      (∑ b' ∈ Finset.range u, (Int.fract ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2))
      (-(∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2)))
      ((-1 : ℝ) * ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) - perBernoulli2 θ))
    have h1 : |(∑ b' ∈ Finset.range u, (Int.fract ((-1 : ℝ) * (b' : ℝ) / (a : ℝ) - θ) - 1 / 2)) -
        -(∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2))| ≤ 1 := by
      rwa [sub_neg_eq_add]
    have h2 : |-(∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2)) -
        (-1 : ℝ) * ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) - perBernoulli2 θ)| ≤
        2 := by
      rw [show -(∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2)) -
          (-1 : ℝ) * ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) - perBernoulli2 θ) =
          -((∑ b' ∈ Finset.range u, (Int.fract (z b') - 1 / 2)) -
            ((a : ℝ) / 2) * (perBernoulli2 ((u : ℝ) / (a : ℝ) + θ) - perBernoulli2 θ)) by ring,
        abs_neg]
      exact hev0
    linarith

end Bernoulli2Algebra

/-! ### 2. Shifted Sawtooth Observable, Variation, and Upper-Tail Phase Drop -/

section ShiftedSawtoothOstrowski

/-- Rationally (or real-) shifted centered sawtooth observable `t ↦ Int.fract (t - c) - 1 / 2`. -/
noncomputable def shiftedSawtooth (c : ℝ) (t : ℝ) : ℝ := Int.fract (t - c) - 1 / 2

lemma shiftedSawtooth_apply (c t : ℝ) : shiftedSawtooth c t = Int.fract (t - c) - 1 / 2 := rfl

lemma shiftedSawtooth_periodic (c : ℝ) : Function.Periodic (shiftedSawtooth c) 1 := fun t ↦ by
  dsimp only [shiftedSawtooth]
  rw [show t + 1 - c = (t - c) + 1 by ring, Int.fract_add_one]

lemma integrableOn_shiftedSawtooth_Ico (c : ℝ) :
    IntegrableOn (shiftedSawtooth c) (Set.Ico (0 : ℝ) 1) := by
  have h0_lin : IntervalIntegrable (fun t : ℝ ↦ t - 1 / 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have h0 : IntervalIntegrable (fun t : ℝ ↦ Int.fract t - 1 / 2) volume (0 : ℝ) ((0 : ℝ) + 1) := by
    rw [zero_add]
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at h0_lin ⊢
    exact h0_lin.congr_fun (fun t ht ↦ by simp [Int.fract_eq_self.mpr ht]) measurableSet_Ico
  have hper0 : Function.Periodic (fun t : ℝ ↦ Int.fract t - 1 / 2) 1 := fun t ↦ by
    simp [Int.fract_add_one]
  have hall := hper0.intervalIntegrable one_ne_zero h0 (0 - c) (1 - c)
  rw [← intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  have hcomp := hall.comp_sub_right c
  rwa [sub_add_cancel, sub_add_cancel] at hcomp

lemma setIntegral_shiftedSawtooth_Ico_zero (c : ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, shiftedSawtooth c t = 0 := by
  have hper0 : Function.Periodic (fun t : ℝ ↦ Int.fract t - 1 / 2) 1 := fun t ↦ by
    simp [Int.fract_add_one]
  have htr := periodicBirkhoffSum_translate hper0 (-c) 0 0 1
  have hfun : (fun x : ℝ ↦ Int.fract (x + -c) - 1 / 2) = shiftedSawtooth c := by
    ext t; dsimp only [shiftedSawtooth]; rw [← sub_eq_add_neg]
  rw [hfun, periodicBirkhoffSum_one, periodicBirkhoffSum_one, zero_add, zero_add] at htr
  have hval0 : shiftedSawtooth c 0 = Int.fract (0 + -c) - 1 / 2 := by
    dsimp only [shiftedSawtooth]; rw [← sub_eq_add_neg]
  rw [hval0] at htr
  have h0_int : ∫ x in Set.Ico (0 : ℝ) 1, (Int.fract x - 1 / 2) = 0 := by
    have hs := periodicBirkhoffSum_sawtooth_zero 0 1
    rw [periodicBirkhoffSum_one, zero_add, fractCenteredBirkhoffSum_def] at hs
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at hs
    linarith
  linarith

lemma periodicBirkhoffSum_shiftedSawtooth_eq (c α phase : ℝ) (N : ℕ) :
    periodicBirkhoffSum (shiftedSawtooth c) α phase N =
      ∑ n ∈ Finset.Icc 1 N, (Int.fract ((n : ℝ) * α + phase - c) - 1 / 2) := by
  rw [periodicBirkhoffSum_def, setIntegral_shiftedSawtooth_Ico_zero, mul_zero, sub_zero]
  rfl

/-- Denjoy–Koksma single-convergent bound for `shiftedSawtooth c`: at any convergent denominator
`q_k(α)` (`Irrational α`) and any phase, `|S_{q_k(α)}(shiftedSawtooth c, α, phase)| ≤ 2`. -/
lemma abs_periodicBirkhoffSum_shiftedSawtooth_convDen_le {α : ℝ} (hα : Irrational α)
    (c phase : ℝ) (k : ℕ) :
    |periodicBirkhoffSum (shiftedSawtooth c) α phase (convDen α k)| ≤ 2 := by
  have hper : Function.Periodic (fun x : ℝ ↦ Int.fract x - 1 / 2) 1 := fun x ↦ by
    simp [Int.fract_add_one]
  have heq : periodicBirkhoffSum (shiftedSawtooth c) α phase (convDen α k) =
      periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α (phase - c) (convDen α k) := by
    have htr := periodicBirkhoffSum_translate hper (-c) α phase (convDen α k)
    have hfun : (fun x : ℝ ↦ Int.fract (x + -c) - 1 / 2) = shiftedSawtooth c := by
      ext t; dsimp only [shiftedSawtooth]; rw [← sub_eq_add_neg]
    rwa [hfun, ← sub_eq_add_neg] at htr
  rw [heq]
  have hvar : eVariationOn (fun x : ℝ ↦ Int.fract x - 1 / 2) (Set.Ico (0 : ℝ) 1) = 1 :=
    eVariationOn_sawtooth_Ico
  have hbv : BoundedVariationOn (fun x : ℝ ↦ Int.fract x - 1 / 2) (Set.Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, hvar]; exact ENNReal.one_ne_top
  have hdk := abs_periodicBirkhoffSum_convDen_le_two_mul_Ico hper hbv hα k (phase - c)
  rwa [hvar, ENNReal.toReal_one, mul_one] at hdk

/-- Upper-tail Ostrowski prefix `b * q_{K-1} + ∑_{j = m}^{K - 2} b_j(N') * q_j`. -/
noncomputable def ostrowskiUpperTail (α : ℝ) (K b N' m : ℕ) : ℕ :=
  b * convDen α (K - 1) + ∑ j ∈ Finset.Ico m (K - 1), ostrowskiDigit α N' j * convDen α j

lemma ostrowskiUpperTail_def (α : ℝ) (K b N' m : ℕ) :
    ostrowskiUpperTail α K b N' m =
      b * convDen α (K - 1) + ∑ j ∈ Finset.Ico m (K - 1), ostrowskiDigit α N' j * convDen α j := rfl

lemma ostrowskiUpperTail_top (α : ℝ) (K b N' : ℕ) :
    ostrowskiUpperTail α K b N' (K - 1) = b * convDen α (K - 1) := by
  simp [ostrowskiUpperTail]

lemma ostrowskiUpperTail_step (α : ℝ) {K : ℕ} (b N' : ℕ) {ℓ : ℕ} (hℓ : ℓ < K - 1) :
    ostrowskiUpperTail α K b N' ℓ =
      ostrowskiUpperTail α K b N' (ℓ + 1) + ostrowskiDigit α N' ℓ * convDen α ℓ := by
  dsimp only [ostrowskiUpperTail]
  have hset : Finset.Ico ℓ (K - 1) = insert ℓ (Finset.Ico (ℓ + 1) (K - 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  omega

lemma ostrowskiUpperTail_zero {α : ℝ} (hα : Irrational α) {K : ℕ} (_hK : 1 ≤ K) (b : ℕ) {N' : ℕ}
    (hN' : N' < convDen α (K - 1)) :
    ostrowskiUpperTail α K b N' 0 = b * convDen α (K - 1) + N' := by
  dsimp only [ostrowskiUpperTail]
  have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  rw [Nat.Ico_zero_eq_range, sum_ostrowskiDigit_mul_convDen_eq hKL hN']

/-- Top-down Ostrowski telescoping of `periodicBirkhoffSum f α (b * q_{K-1} * α) N'` for any
function `f`. -/
theorem periodicBirkhoffSum_eq_sum_ostrowskiUpperTail {α : ℝ} (hα : Irrational α) (f : ℝ → ℝ)
    {K : ℕ} (_hK : 1 ≤ K) (b : ℕ) {N' : ℕ} (hN' : N' < convDen α (K - 1)) :
    periodicBirkhoffSum f α (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N' =
      ∑ ℓ ∈ Finset.range (K - 1),
        periodicBirkhoffSum f α (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
          (ostrowskiDigit α N' ℓ * convDen α ℓ) := by
  have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hrec : ∀ m ≤ K - 1,
      periodicBirkhoffSum f α (((ostrowskiUpperTail α K b N' m : ℕ) : ℝ) * α)
          (∑ j ∈ Finset.range m, ostrowskiDigit α N' j * convDen α j) =
        ∑ ℓ ∈ Finset.range m,
          periodicBirkhoffSum f α (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
            (ostrowskiDigit α N' ℓ * convDen α ℓ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K - 1 := hm
      rw [Finset.sum_range_succ, add_comm _ (ostrowskiDigit α N' m * convDen α m),
        periodicBirkhoffSum_add, Finset.sum_range_succ]
      have hphase : ((ostrowskiUpperTail α K b N' (m + 1) : ℕ) : ℝ) * α +
          ((ostrowskiDigit α N' m * convDen α m : ℕ) : ℝ) * α =
          ((ostrowskiUpperTail α K b N' m : ℕ) : ℝ) * α := by
        rw [ostrowskiUpperTail_step α b N' hm_lt]; push_cast; ring
      rw [hphase, ih hm_lt.le, add_comm]
  have htop := hrec (K - 1) le_rfl
  rwa [ostrowskiUpperTail_top, sum_ostrowskiDigit_mul_convDen_eq hKL hN'] at htop

/-- Upper-tail convergent-error bound: for `Irrational α`, `1 ≤ K`, `b ≤ cfPartQuotNat α K`,
`N' < convDen α (K - 1)`, and `ℓ < K - 1`, `(ostrowskiUpperTail α K b N' (ℓ + 1) : ℝ) * α` lies
within `< 2 / convDen α (ℓ + 1)` of an integer. -/
lemma exists_int_abs_ostrowskiUpperTail_mul_sub_lt {α : ℝ} (hα : Irrational α) {K : ℕ}
    (hK : 1 ≤ K) {b : ℕ} (hb : b ≤ cfPartQuotNat α K) {N' : ℕ} (hN' : N' < convDen α (K - 1))
    {ℓ : ℕ} (hℓ : ℓ < K - 1) :
    ∃ p_hi : ℤ,
      |((ostrowskiUpperTail α K b N' (ℓ + 1) : ℝ)) * α - (p_hi : ℝ)| <
        2 / (convDen α (ℓ + 1) : ℝ) := by
  have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN'
  let p_hi : ℤ := (b : ℤ) * convNum α (K - 1) +
    ∑ j ∈ Finset.Ico (ℓ + 1) (K - 1), (ostrowskiDigit α N' j : ℤ) * convNum α j
  refine ⟨p_hi, ?_⟩
  have hdiff : ((ostrowskiUpperTail α K b N' (ℓ + 1) : ℝ)) * α - (p_hi : ℝ) =
      (b : ℝ) * ((convDen α (K - 1) : ℝ) * α - (convNum α (K - 1) : ℝ)) +
        ∑ j ∈ Finset.Ico (ℓ + 1) (K - 1),
          (ostrowskiDigit α N' j : ℝ) * ((convDen α j : ℝ) * α - (convNum α j : ℝ)) := by
    dsimp only [ostrowskiUpperTail, p_hi]
    push_cast
    rw [add_mul, Finset.sum_mul, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have htri1 : |(b : ℝ) * ((convDen α (K - 1) : ℝ) * α - (convNum α (K - 1) : ℝ)) +
        ∑ j ∈ Finset.Ico (ℓ + 1) (K - 1),
          (ostrowskiDigit α N' j : ℝ) * ((convDen α j : ℝ) * α - (convNum α j : ℝ))| ≤
      (cfPartQuotNat α K : ℝ) * cfApproxDist α (K - 1) +
        ∑ j ∈ Finset.Ico (ℓ + 1) (K - 1),
          (cfPartQuotNat α (j + 1) : ℝ) * cfApproxDist α j := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b), ← cfApproxDist_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (cfApproxDist_nonneg α _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← cfApproxDist_def]
      have hj_lt : j < K - 1 := (Finset.mem_Ico.mp hj).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.1 j hj_lt)
        (cfApproxDist_nonneg α j)
  let G : ℕ → ℝ := fun m ↦ cfApproxDist α m + cfApproxDist α (m + 1)
  have hG_step : ∀ m : ℕ,
      (cfPartQuotNat α (m + 2) : ℝ) * cfApproxDist α (m + 1) = G m - G (m + 1) := fun m ↦ by
    dsimp only [G]
    linarith [cfApproxDist_add_two_add_mul_eq hα m]
  have hsum_Ico : (cfPartQuotNat α K : ℝ) * cfApproxDist α (K - 1) +
        ∑ j ∈ Finset.Ico (ℓ + 1) (K - 1), (cfPartQuotNat α (j + 1) : ℝ) * cfApproxDist α j =
      ∑ m ∈ Finset.range (K - 1 - ℓ), (G (ℓ + m) - G (ℓ + m + 1)) := by
    have hK_pos : 1 ≤ K - 1 - ℓ := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hK_pos
    rw [ht, Finset.sum_range_succ, add_comm (∑ m ∈ Finset.range t, _)]
    congr 1
    · have hK1 : ℓ + t + 1 = K - 1 := by omega
      have hK2 : ℓ + t + 2 = K := by omega
      rw [← hK1, ← hK2, hG_step (ℓ + t)]
    · refine Finset.sum_bij (fun j _ ↦ j - (ℓ + 1))
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun m hm ↦ ⟨ℓ + 1 + m,
          Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      set m : ℕ := j - (ℓ + 1)
      have hj1 : j + 1 = (ℓ + m) + 2 := by omega
      have hj0 : j = (ℓ + m) + 1 := by omega
      rw [hj1, hj0, hG_step (ℓ + m), show ℓ + m + 1 = ℓ + (m + 1) by omega]
  have htel : ∑ m ∈ Finset.range (K - 1 - ℓ), (G (ℓ + m) - G (ℓ + m + 1)) =
      G ℓ - G (K - 1) := by
    have h := Finset.sum_range_sub' (fun m ↦ G (ℓ + m)) (K - 1 - ℓ)
    rwa [Nat.add_zero, show ℓ + (K - 1 - ℓ) = K - 1 by omega] at h
  have hG_pos : 0 < G (K - 1) := add_pos (cfApproxDist_pos hα _) (cfApproxDist_pos hα _)
  have hD1 : cfApproxDist α ℓ < 1 / (convDen α (ℓ + 1) : ℝ) :=
    cfApproxDist_lt_one_div_convDen hα ℓ
  have hD2 : cfApproxDist α (ℓ + 1) < 1 / (convDen α (ℓ + 1) : ℝ) :=
    (cfApproxDist_succ_lt hα ℓ).trans hD1
  have h12 : 1 / (convDen α (ℓ + 1) : ℝ) + 1 / (convDen α (ℓ + 1) : ℝ) =
      2 / (convDen α (ℓ + 1) : ℝ) := by ring
  have hG_lt : G ℓ < 2 / (convDen α (ℓ + 1) : ℝ) := by dsimp only [G]; linarith
  linarith

/-- Pigeonhole counting along `< q_{ℓ+1}` irrational orbit steps: for any `c : ℝ` and `M < q_{ℓ+1}`,
at most `9` indices `n ∈ Finset.Icc 1 M` satisfy `Real.distInt (n * α - c) ≤ 2 / q_{ℓ+1}`. -/
private lemma card_Icc_distInt_orbit_le_nine {α : ℝ} (hα : Irrational α) (c : ℝ) (ℓ : ℕ) {M : ℕ}
    (hM : M < convDen α (ℓ + 1)) :
    ((Finset.Icc 1 M).filter fun n : ℕ ↦
      Real.distInt ((n : ℝ) * α - c) ≤ 2 / (convDen α (ℓ + 1) : ℝ)).card ≤ 9 := by
  classical
  let q1 : ℝ := (convDen α (ℓ + 1) : ℝ)
  have hq1_pos : 0 < q1 := Nat.cast_pos.mpr (one_le_convDen hα (ℓ + 1))
  have hq_le_q1 : (convDen α ℓ : ℝ) ≤ q1 := by
    have hlt : (ℓ : ℕ∞) < cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact WithTop.coe_lt_top ℓ
    exact Nat.cast_le.mpr (convDen_le_succ_of_lt_cfLength hlt)
  let S : Finset ℕ := (Finset.Icc 1 M).filter fun n : ℕ ↦
    Real.distInt ((n : ℝ) * α - c) ≤ 2 / q1
  let m_near : ℕ → ℤ := fun n ↦ Classical.choose (Real.exists_int_distInt_eq ((n : ℝ) * α - c))
  have hm_spec : ∀ n : ℕ,
      Real.distInt ((n : ℝ) * α - c) = |((n : ℝ) * α - c) - (m_near n : ℝ)| := fun n ↦
    Classical.choose_spec (Real.exists_int_distInt_eq ((n : ℝ) * α - c))
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) * α - c) - (m_near n : ℝ)
  let bucket : ℕ → ℕ := fun n ↦ Nat.floor ((δ n + 2 / q1) * (2 * q1))
  have hmaps : ∀ n ∈ S, bucket n ∈ Finset.range 9 := fun n hn ↦ by
    have hle : |δ n| ≤ 2 / q1 := by rw [← hm_spec n]; exact (Finset.mem_filter.mp hn).2
    obtain ⟨hl, hu⟩ := abs_le.mp hle
    have h24 : 2 / q1 + 2 / q1 = 4 / q1 := by ring
    have hprod_le : (δ n + 2 / q1) * (2 * q1) ≤ 8 := by
      calc (δ n + 2 / q1) * (2 * q1)
          ≤ (4 / q1) * (2 * q1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 8 := by field_simp [hq1_pos.ne']; ring
    rw [Finset.mem_range]
    exact (Nat.floor_lt (mul_nonneg (by linarith) (by positivity))).mpr (by linarith)
  have hinj : Set.InjOn bucket (S : Set ℕ) := fun n₁ hn₁ n₂ hn₂ hbeq ↦ by
    by_contra hne
    have hsep : ∀ a b : ℕ, a ∈ S → b ∈ S → a < b → 1 < |(δ b - δ a) * (2 * q1)| := by
      intro a b _ hb hab
      have hbM : b ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hdiff_pos : 1 ≤ b - a := by omega
      have hdiff_lt : b - a < convDen α (ℓ + 1) := by omega
      have hd_lb := cfApproxDist_le_distInt_of_lt hα ℓ hdiff_pos hdiff_lt
      have hd_gt := one_div_convDen_add_lt_cfApproxDist hα ℓ
      have h2q1 : 1 / (2 * q1) ≤ 1 / (q1 + (convDen α ℓ : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hdist_le : Real.distInt (((b - a : ℕ) : ℝ) * α) ≤ |δ b - δ a| := by
        have heq : δ b - δ a = (((b - a : ℕ) : ℝ) * α) - ((m_near b - m_near a : ℤ) : ℝ) := by
          dsimp only [δ]; rw [Nat.cast_sub hab.le]; push_cast; ring
        rw [heq]
        exact Real.distInt_le_abs_sub_int _ _
      have hgt : 1 / (2 * q1) < |δ b - δ a| := by linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * q1)]
      have := mul_lt_mul_of_pos_right hgt (by positivity : 0 < 2 * q1)
      rwa [one_div_mul_cancel (by positivity)] at this
    have hgt1 : 1 < |((δ n₂ + 2 / q1) * (2 * q1)) - ((δ n₁ + 2 / q1) * (2 * q1))| := by
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · simpa only [show ((δ n₂ + 2 / q1) * (2 * q1)) - ((δ n₁ + 2 / q1) * (2 * q1)) =
            (δ n₂ - δ n₁) * (2 * q1) by ring] using hsep n₁ n₂ hn₁ hn₂ hlt
      · exact absurd rfl hne
      · have h := hsep n₂ n₁ hn₂ hn₁ hgt
        rwa [show ((δ n₂ + 2 / q1) * (2 * q1)) - ((δ n₁ + 2 / q1) * (2 * q1)) =
            -((δ n₁ - δ n₂) * (2 * q1)) by ring, abs_neg]
    have hnn₁ : 0 ≤ (δ n₁ + 2 / q1) * (2 * q1) := by
      have hle : |δ n₁| ≤ 2 / q1 := by
        rw [← hm_spec n₁]; exact (Finset.mem_filter.mp hn₁).2
      exact mul_nonneg (by linarith [(abs_le.mp hle).1]) (by positivity)
    have hnn₂ : 0 ≤ (δ n₂ + 2 / q1) * (2 * q1) := by
      have hle : |δ n₂| ≤ 2 / q1 := by
        rw [← hm_spec n₂]; exact (Finset.mem_filter.mp hn₂).2
      exact mul_nonneg (by linarith [(abs_le.mp hle).1]) (by positivity)
    have hf1 := Nat.floor_le hnn₁
    have hf1' := Nat.lt_floor_add_one ((δ n₁ + 2 / q1) * (2 * q1))
    have hf2 := Nat.floor_le hnn₂
    have hf2' := Nat.lt_floor_add_one ((δ n₂ + 2 / q1) * (2 * q1))
    have hfl_eq : (bucket n₁ : ℝ) = (bucket n₂ : ℝ) := by exact_mod_cast hbeq
    dsimp only [bucket] at hfl_eq
    have hlt1 : |((δ n₂ + 2 / q1) * (2 * q1)) - ((δ n₁ + 2 / q1) * (2 * q1))| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  calc S.card
      = (S.image bucket).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 9).card := Finset.card_le_card fun b hb ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb; exact hmaps n hn
    _ = 9 := Finset.card_range 9

/-- Phase-drop bound on a single Ostrowski block `u * q_ℓ` (`u ≤ a_{ℓ+1}`): if `phase` is within
`< 2 / q_{ℓ+1}` of an integer `p_hi : ℤ`, then `S_{u * q_ℓ}(shiftedSawtooth c, α, phase)` differs
from `S_{u * q_ℓ}(shiftedSawtooth c, α, 0)` by at most `15`. -/
lemma abs_periodicBirkhoffSum_shiftedSawtooth_phase_sub_zero_le {α : ℝ} (hα : Irrational α)
    (c phase : ℝ) (ℓ : ℕ) {u : ℕ} (hu : u ≤ cfPartQuotNat α (ℓ + 1)) {p_hi : ℤ}
    (hphase : |phase - (p_hi : ℝ)| < 2 / (convDen α (ℓ + 1) : ℝ)) :
    |periodicBirkhoffSum (shiftedSawtooth c) α phase (u * convDen α ℓ) -
      periodicBirkhoffSum (shiftedSawtooth c) α 0 (u * convDen α ℓ)| ≤ 15 := by
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu_ne
  set θ_hi : ℝ := phase - (p_hi : ℝ)
  have hper_ph : periodicBirkhoffSum (shiftedSawtooth c) α phase (u * convDen α ℓ) =
      periodicBirkhoffSum (shiftedSawtooth c) α θ_hi (u * convDen α ℓ) := by
    have h := periodicBirkhoffSum_add_int_phase (shiftedSawtooth_periodic c) α θ_hi p_hi
      (u * convDen α ℓ)
    rwa [show θ_hi + (p_hi : ℝ) = phase by dsimp only [θ_hi]; ring] at h
  rw [hper_ph]
  let M : ℕ := (u - 1) * convDen α ℓ
  have hu_split : u * convDen α ℓ = M + convDen α ℓ := by
    dsimp only [M]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hu_pos]
  rw [hu_split, periodicBirkhoffSum_add, periodicBirkhoffSum_add]
  have hlast_θ := abs_periodicBirkhoffSum_shiftedSawtooth_convDen_le hα c (θ_hi + (M : ℝ) * α) ℓ
  have hlast_0 := abs_periodicBirkhoffSum_shiftedSawtooth_convDen_le hα c (0 + (M : ℝ) * α) ℓ
  have hM_lt : M < convDen α (ℓ + 1) := by
    dsimp only [M]
    rw [convDen_succ_eq]
    have hq_pos : 1 ≤ convDen α ℓ := one_le_convDen hα ℓ
    have hlt_mul : (u - 1) * convDen α ℓ < cfPartQuotNat α (ℓ + 1) * convDen α ℓ :=
      Nat.mul_lt_mul_of_pos_right (by omega) hq_pos
    omega
  let q1 : ℝ := (convDen α (ℓ + 1) : ℝ)
  have hq1_pos : 0 < q1 := Nat.cast_pos.mpr (one_le_convDen hα (ℓ + 1))
  have hM_le_q1 : (M : ℝ) ≤ q1 := Nat.cast_le.mpr hM_lt.le
  have hpref : |periodicBirkhoffSum (shiftedSawtooth c) α θ_hi M -
      periodicBirkhoffSum (shiftedSawtooth c) α 0 M| ≤ 11 := by
    rw [periodicBirkhoffSum_shiftedSawtooth_eq, periodicBirkhoffSum_shiftedSawtooth_eq,
      ← Finset.sum_sub_distrib]
    let S_bad : Finset ℕ := (Finset.Icc 1 M).filter fun n : ℕ ↦
      Real.distInt ((n : ℝ) * α - c) ≤ 2 / q1
    have hcard_bad : S_bad.card ≤ 9 := card_Icc_distInt_orbit_le_nine hα c ℓ hM_lt
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M)
      (fun n : ℕ ↦ Real.distInt ((n : ℝ) * α - c) ≤ 2 / q1)]
    have hbad_sum : |∑ n ∈ S_bad,
        ((Int.fract ((n : ℝ) * α + θ_hi - c) - 1 / 2) -
          (Int.fract ((n : ℝ) * α + 0 - c) - 1 / 2))| ≤ 9 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard_bad))
      have h1 := Int.fract_nonneg ((n : ℝ) * α + θ_hi - c)
      have h2 := Int.fract_lt_one ((n : ℝ) * α + θ_hi - c)
      have h3 := Int.fract_nonneg ((n : ℝ) * α + 0 - c)
      have h4 := Int.fract_lt_one ((n : ℝ) * α + 0 - c)
      rw [abs_le]; constructor <;> linarith
    let S_good : Finset ℕ := (Finset.Icc 1 M).filter
      (fun n : ℕ ↦ ¬ (Real.distInt ((n : ℝ) * α - c) ≤ 2 / q1))
    have hgood_sum : |∑ n ∈ S_good,
        ((Int.fract ((n : ℝ) * α + θ_hi - c) - 1 / 2) -
          (Int.fract ((n : ℝ) * α + 0 - c) - 1 / 2))| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 / q1) fun n hn ↦ ?_).trans ?_)
      · have hgt : 2 / q1 < Real.distInt ((n : ℝ) * α - c) :=
          not_le.mp (Finset.mem_filter.mp hn).2
        set z : ℝ := (n : ℝ) * α - c
        have hd_lo : Real.distInt z ≤ Int.fract z := by
          have := Real.distInt_le_abs_sub_int z ⌊z⌋
          rwa [ ← Int.fract, abs_of_nonneg (Int.fract_nonneg z)] at this
        have hd_hi : Real.distInt z ≤ 1 - Int.fract z := by
          have := Real.distInt_le_abs_sub_int z (⌊z⌋ + 1)
          have heq : z - ((⌊z⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract z) := by
            push_cast; linarith [Int.fract_add_floor z]
          rwa [heq, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one z])] at this
        have hθ_lt : |θ_hi| < 2 / q1 := hphase
        obtain ⟨hθ1, hθ2⟩ := abs_lt.mp hθ_lt
        have hfr_shift : Int.fract (z + θ_hi) = Int.fract z + θ_hi := by
          refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊z⌋, ?_⟩⟩
          linarith [Int.fract_add_floor z]
        rw [show (n : ℝ) * α + θ_hi - c = z + θ_hi by dsimp only [z]; ring,
          show (n : ℝ) * α + 0 - c = z by dsimp only [z]; ring, hfr_shift]
        rw [show (Int.fract z + θ_hi - 1 / 2) - (Int.fract z - 1 / 2) = θ_hi by ring]
        exact hθ_lt.le
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hc_le : (S_good.card : ℝ) ≤ (M : ℝ) := by
          have h1 : S_good.card ≤ M :=
            (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          exact_mod_cast h1
        calc (S_good.card : ℝ) * (2 / q1)
            ≤ (M : ℝ) * (2 / q1) := mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ ≤ q1 * (2 / q1) := mul_le_mul_of_nonneg_right hM_le_q1 (by positivity)
          _ = 2 := by field_simp [hq1_pos.ne']
    exact (abs_add_le _ _).trans (by linarith)
  have hsplit : (periodicBirkhoffSum (shiftedSawtooth c) α θ_hi M +
        periodicBirkhoffSum (shiftedSawtooth c) α (θ_hi + (M : ℝ) * α) (convDen α ℓ)) -
      (periodicBirkhoffSum (shiftedSawtooth c) α 0 M +
        periodicBirkhoffSum (shiftedSawtooth c) α (0 + (M : ℝ) * α) (convDen α ℓ)) =
      (periodicBirkhoffSum (shiftedSawtooth c) α θ_hi M -
        periodicBirkhoffSum (shiftedSawtooth c) α 0 M) +
      (periodicBirkhoffSum (shiftedSawtooth c) α (θ_hi + (M : ℝ) * α) (convDen α ℓ) -
        periodicBirkhoffSum (shiftedSawtooth c) α (0 + (M : ℝ) * α) (convDen α ℓ)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [abs_sub (periodicBirkhoffSum (shiftedSawtooth c) α
    (θ_hi + (M : ℝ) * α) (convDen α ℓ)) (periodicBirkhoffSum (shiftedSawtooth c) α
    (0 + (M : ℝ) * α) (convDen α ℓ))])

/-- Sharp approximation `|(q_ℓ : ℝ) * cfApproxDist α ℓ - 1 / a_{ℓ+1}| ≤ 2 / a_{ℓ+1}^2` for
`Irrational α`. -/
private lemma abs_convDen_mul_cfApproxDist_sub_inv_le {α : ℝ} (hα : Irrational α) (ℓ : ℕ) :
    |(convDen α ℓ : ℝ) * cfApproxDist α ℓ - 1 / (cfPartQuotNat α (ℓ + 1) : ℝ)| ≤
      2 / (cfPartQuotNat α (ℓ + 1) : ℝ) ^ 2 := by
  let q : ℝ := (convDen α ℓ : ℝ)
  let q1 : ℝ := (convDen α (ℓ + 1) : ℝ)
  let a : ℝ := (cfPartQuotNat α (ℓ + 1) : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (one_le_convDen hα ℓ)
  have hq1_pos : 0 < q1 := Nat.cast_pos.mpr (one_le_convDen hα (ℓ + 1))
  have ha_pos : 0 < a := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hpred_le : (convDenPred α ℓ : ℝ) ≤ q := by
    cases ℓ with
    | zero => simp [q]
    | succ m =>
      rw [convDenPred_succ]
      have hlt : (m : ℕ∞) < cfLength α := by
        rw [cfLength_eq_top_iff.mpr hα]; exact WithTop.coe_lt_top m
      exact Nat.cast_le.mpr (convDen_le_succ_of_lt_cfLength hlt)
  have hq1_eq : q1 = a * q + (convDenPred α ℓ : ℝ) := by
    dsimp only [q1, a, q]; rw [convDen_succ_eq]; push_cast; rfl
  have hq1_ge : a * q ≤ q1 := by
    rw [hq1_eq]; linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α ℓ)]
  have hq1_le : q1 + q ≤ (a + 2) * q := by rw [hq1_eq]; linarith
  have hub : q * cfApproxDist α ℓ < 1 / a := by
    have h1 := mul_lt_mul_of_pos_left (cfApproxDist_lt_one_div_convDen hα ℓ) hq_pos
    have h2 : q * (1 / q1) ≤ 1 / a := by
      rw [mul_one_div, div_le_div_iff₀ hq1_pos ha_pos, one_mul, mul_comm q a]; exact hq1_ge
    exact h1.trans_le h2
  have hlb : 1 / (a + 2) < q * cfApproxDist α ℓ := by
    have h1 := mul_lt_mul_of_pos_left (one_div_convDen_add_lt_cfApproxDist hα ℓ) hq_pos
    have h2 : 1 / (a + 2) ≤ q * (1 / (q1 + q)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        mul_comm q (a + 2)]
      exact hq1_le
    exact h2.trans_lt h1
  have hdiff_le : 1 / a - 1 / (a + 2) ≤ 2 / a ^ 2 := by
    rw [div_sub_div _ _ ha_pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- Explicit Bernoulli-2 Ostrowski block model for `S_{u * q_ℓ}(shiftedSawtooth c, α, 0)`. -/
noncomputable def sawtoothOstrowskiTerm (c α : ℝ) (ℓ u : ℕ) : ℝ :=
  (-1 : ℝ) ^ ℓ * ((cfPartQuotNat α (ℓ + 1) : ℝ) / 2) *
    (perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
        (convDen α ℓ : ℝ) * c) -
      perBernoulli2 ((convDen α ℓ : ℝ) * c))

/-- Phase-`0` Ostrowski block approximation: for `Irrational α`, `c : ℝ`, `ℓ : ℕ`, and
`u ≤ cfPartQuotNat α (ℓ + 1)`, `periodicBirkhoffSum (shiftedSawtooth c) α 0 (u * convDen α ℓ)` is
within `31` of `sawtoothOstrowskiTerm c α ℓ u`. -/
theorem abs_periodicBirkhoffSum_shiftedSawtooth_zero_sub_term_le {α : ℝ} (hα : Irrational α)
    (c : ℝ) (ℓ : ℕ) {u : ℕ} (hu : u ≤ cfPartQuotNat α (ℓ + 1)) :
    |periodicBirkhoffSum (shiftedSawtooth c) α 0 (u * convDen α ℓ) -
      sawtoothOstrowskiTerm c α ℓ u| ≤ 31 := by
  set a : ℕ := cfPartQuotNat α (ℓ + 1)
  set q : ℕ := convDen α ℓ
  have ha1 : 1 ≤ a := one_le_cfPartQuotNat_succ hα ℓ
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hq1 : 1 ≤ q := one_le_convDen hα ℓ
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
  -- Decompose `u * q` into `u` sub-blocks of length `q`
  have hsub_blocks : periodicBirkhoffSum (shiftedSawtooth c) α 0 (u * q) =
      ∑ b' ∈ Finset.range u,
        periodicBirkhoffSum (shiftedSawtooth c) α (((b' * q : ℕ) : ℝ) * α) q := by
    induction u with
    | zero => simp
    | succ w ih =>
      rw [Nat.succ_mul, periodicBirkhoffSum_add, zero_add, Finset.sum_range_succ,
        ih ((Nat.le_succ w).trans hu)]
  -- Residue bijection `r ↦ ((r * p_ℓ) % q).toNat` from `Finset.Icc 1 q` onto `Finset.range q`
  set p : ℤ := convNum α ℓ
  let τ : ℕ → ℕ := fun r ↦ (((r : ℤ) * p) % (q : ℤ)).toNat
  have hτ_cast : ∀ r : ℕ, (τ r : ℤ) = ((r : ℤ) * p) % (q : ℤ) := fun r ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hτ_lt : ∀ r : ℕ, τ r < q := fun r ↦ by
    have hlt := Int.emod_lt_of_pos ((r : ℤ) * p) hqZ
    rw [← hτ_cast r] at hlt; exact_mod_cast hlt
  have hτ_inj : Set.InjOn τ (Finset.Icc 1 q) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    have hm : ((r₁ : ℤ) * p) % (q : ℤ) = ((r₂ : ℤ) * p) % (q : ℤ) := by
      rw [← hτ_cast r₁, ← hτ_cast r₂, heq]
    have hdvd_p : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * p := by
      rw [sub_mul, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hm, sub_self, Int.zero_emod]
    have hdet := convNumPred_mul_convDen_sub hα ℓ
    have hbez : (-1 : ℤ) ^ ℓ * (convNumPred α ℓ * (q : ℤ) - (convDenPred α ℓ : ℤ) * p) = 1 := by
      rw [hdet, ← mul_pow]; simp
    have hlin : (r₁ : ℤ) - (r₂ : ℤ) =
        ((-1 : ℤ) ^ ℓ * convNumPred α ℓ * ((r₁ : ℤ) - (r₂ : ℤ))) * (q : ℤ) -
          ((-1 : ℤ) ^ ℓ * (convDenPred α ℓ : ℤ)) * (((r₁ : ℤ) - (r₂ : ℤ)) * p) := by
      calc (r₁ : ℤ) - (r₂ : ℤ)
          = ((r₁ : ℤ) - (r₂ : ℤ)) *
              ((-1 : ℤ) ^ ℓ * (convNumPred α ℓ * (q : ℤ) - (convDenPred α ℓ : ℤ) * p)) := by
              rw [hbez, mul_one]
        _ = _ := by ring
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := by
      rw [hlin]
      exact dvd_sub (dvd_mul_left (q : ℤ) _) (dvd_mul_of_dvd_right hdvd_p _)
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  have hτ_img : (Finset.Icc 1 q).image τ = Finset.range q := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (hτ_lt r)
    · rw [Finset.card_image_of_injOn hτ_inj, Nat.card_Icc, Finset.card_range]; omega
  -- Compare each `b'` sub-block with `Int.fract ((-1)^ℓ * b' / a - θ_c) - 1/2`
  set θ_c : ℝ := Int.fract ((q : ℝ) * c)
  let x₀ : ℕ → ℝ := fun b' ↦ (-1 : ℝ) ^ ℓ * (b' : ℝ) / (a : ℝ) - θ_c
  let S_blk : ℕ → ℝ := fun b' ↦
    periodicBirkhoffSum (shiftedSawtooth c) α (((b' * q : ℕ) : ℝ) * α) q
  -- Good `b'` bound: `≤ 3 / a` when `Real.distInt (x₀ b') > 3 / a`
  have hgood_blk : ∀ b' < u, ¬ (Real.distInt (x₀ b') ≤ 3 / (a : ℝ)) →
      |S_blk b' - (Int.fract (x₀ b') - 1 / 2)| ≤ 3 / (a : ℝ) := by
    intro b' hb'u hnot
    have hgt3 : 3 / (a : ℝ) < Real.distInt (x₀ b') := not_le.mp hnot
    have hb'_le_a : (b' : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb'u.le.trans hu
    set D : ℝ := cfApproxDist α ℓ
    have hD_pos : 0 < D := cfApproxDist_pos hα ℓ
    have hqα : (q : ℝ) * α = (p : ℝ) + (-1 : ℝ) ^ ℓ * D := by
      have h := cfApproxDist_eq_neg_one_pow_mul hα ℓ
      have hsq : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
      calc (q : ℝ) * α
          = ((q : ℝ) * α - (p : ℝ)) * ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ) + (p : ℝ) := by
            rw [hsq]; ring
        _ = (p : ℝ) + (-1 : ℝ) ^ ℓ * D := by dsimp only [D, q, p]; rw [h]; ring
    set x₁ : ℝ := (-1 : ℝ) ^ ℓ * (b' : ℝ) * ((q : ℝ) * D) - θ_c
    have hx_diff : |x₁ - x₀ b'| ≤ 2 / (a : ℝ) := by
      have h1 : x₁ - x₀ b' = (-1 : ℝ) ^ ℓ * (b' : ℝ) * ((q : ℝ) * D - 1 / (a : ℝ)) := by
        dsimp only [x₁, x₀]; ring
      rw [h1, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg b')]
      calc (b' : ℝ) * |(q : ℝ) * D - 1 / (a : ℝ)|
          ≤ (a : ℝ) * (2 / (a : ℝ) ^ 2) := mul_le_mul hb'_le_a
              (abs_convDen_mul_cfApproxDist_sub_inv_le hα ℓ) (abs_nonneg _) haR.le
        _ = 2 / (a : ℝ) := by field_simp [haR.ne']
    have hd_lo0 : Real.distInt (x₀ b') ≤ Int.fract (x₀ b') := by
      have := Real.distInt_le_abs_sub_int (x₀ b') ⌊x₀ b'⌋
      rwa [← Int.fract, abs_of_nonneg (Int.fract_nonneg _)] at this
    have hd_hi0 : Real.distInt (x₀ b') ≤ 1 - Int.fract (x₀ b') := by
      have := Real.distInt_le_abs_sub_int (x₀ b') (⌊x₀ b'⌋ + 1)
      have heq : x₀ b' - ((⌊x₀ b'⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract (x₀ b')) := by
        push_cast; linarith [Int.fract_add_floor (x₀ b')]
      rwa [heq, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one (x₀ b')])] at this
    obtain ⟨hxd1, hxd2⟩ := abs_le.mp hx_diff
    have h23a : 2 / (a : ℝ) < 3 / (a : ℝ) := div_lt_div_of_pos_right (by norm_num) haR
    have h123a : 1 / (a : ℝ) + 2 / (a : ℝ) = 3 / (a : ℝ) := by ring
    have hfr_x₁ : Int.fract x₁ = Int.fract (x₀ b') + (x₁ - x₀ b') := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊x₀ b'⌋, ?_⟩⟩
      linarith [Int.fract_add_floor (x₀ b')]
    have hε_lo : 1 / (a : ℝ) < Int.fract x₁ := by linarith
    have hε_hi : Int.fract x₁ < 1 - 1 / (a : ℝ) := by linarith
    -- Evaluate `S_blk b'` via `kubert_fract_perm` at `β = c - (-1)^ℓ * b' * D`
    let β : ℝ := c - (-1 : ℝ) ^ ℓ * (b' : ℝ) * D
    have hfr_qβ : Int.fract (-(q : ℝ) * β) = Int.fract x₁ := by
      have heq : -(q : ℝ) * β = x₁ - (⌊(q : ℝ) * c⌋ : ℝ) := by
        dsimp only [β, x₁, θ_c]; linarith [Int.fract_add_floor ((q : ℝ) * c)]
      rw [heq, Int.fract_sub_intCast]
    obtain ⟨σ, hσ_bij, hσ_fr⟩ := kubert_fract_perm hq1 β
    set ε : ℝ := Int.fract (-(q : ℝ) * β)
    have hε_eq : ε = Int.fract x₁ := hfr_qβ
    -- Pointwise fractional-part evaluation for `r ∈ Finset.Icc 1 q`
    have hD_lt_aq : D < 1 / ((a : ℝ) * (q : ℝ)) := by
      have hlt := cfApproxDist_lt_one_div_convDen hα ℓ
      have hle : (a : ℝ) * (q : ℝ) ≤ (convDen α (ℓ + 1) : ℝ) := by
        dsimp only [a, q]; rw [convDen_succ_eq]; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α ℓ)]
      exact hlt.trans_le (one_div_le_one_div_of_le (by positivity) hle)
    have hr_pt : ∀ r ∈ Finset.Icc 1 q,
        Int.fract ((r : ℝ) * α + ((b' * q : ℕ) : ℝ) * α - c) =
          ((σ (τ r) : ℝ) + ε) / (q : ℝ) + (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ) := by
      intro r hr
      obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr
      have hα_div : α = (p : ℝ) / (q : ℝ) + (-1 : ℝ) ^ ℓ * D / (q : ℝ) := by
        field_simp [hqR.ne']; linarith [hqα]
      let q_div : ℤ := ((r : ℤ) * p) / (q : ℤ)
      have hdivZ : (r : ℤ) * p = (q : ℤ) * q_div + (τ r : ℤ) := by
        have h := (Int.mul_ediv_add_emod ((r : ℤ) * p) (q : ℤ)).symm
        rwa [← hτ_cast r] at h
      have hdivR : (r : ℝ) * (p : ℝ) / (q : ℝ) = (q_div : ℝ) + (τ r : ℝ) / (q : ℝ) := by
        have hR : (r : ℝ) * (p : ℝ) = (q : ℝ) * (q_div : ℝ) + (τ r : ℝ) := by exact_mod_cast hdivZ
        field_simp [hqR.ne']; linarith
      have harg_eq : (r : ℝ) * α + ((b' * q : ℕ) : ℝ) * α - c =
          (((τ r : ℝ) / (q : ℝ) - β) + (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ)) +
            ((q_div + (b' : ℤ) * p : ℤ) : ℝ) := by
        calc (r : ℝ) * α + ((b' * q : ℕ) : ℝ) * α - c
            = (r : ℝ) * ((p : ℝ) / (q : ℝ) + (-1 : ℝ) ^ ℓ * D / (q : ℝ)) +
                (b' : ℝ) * ((q : ℝ) * α) - c := by
                rw [← hα_div]; push_cast; ring
          _ = (r : ℝ) * (p : ℝ) / (q : ℝ) + (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ) +
                (b' : ℝ) * ((p : ℝ) + (-1 : ℝ) ^ ℓ * D) - c := by
                rw [hqα]; ring
          _ = _ := by rw [hdivR]; dsimp only [β]; push_cast; ring
      have hτ_mem : τ r ∈ Finset.range q := Finset.mem_range.mpr (hτ_lt r)
      have hfr_base := hσ_fr (τ r) hτ_mem
      have hσ_lt : σ (τ r) < q := Finset.mem_range.mp (hσ_bij.mapsTo hτ_mem)
      set δ_r : ℝ := (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ)
      have hδ_abs : |δ_r| < 1 / ((a : ℝ) * (q : ℝ)) := by
        dsimp only [δ_r]
        rw [abs_div, abs_mul, abs_mul, abs_neg_one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hD_pos, abs_of_pos hqR]
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
        calc (r : ℝ) * D / (q : ℝ)
            ≤ (q : ℝ) * D / (q : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hD_pos.le) hqR.le
          _ = D := mul_div_cancel_left₀ D hqR.ne'
          _ < 1 / ((a : ℝ) * (q : ℝ)) := hD_lt_aq
      obtain ⟨hδ1, hδ2⟩ := abs_lt.mp hδ_abs
      have hlo_pt : 0 ≤ ((σ (τ r) : ℝ) + ε) / (q : ℝ) + δ_r := by
        have h1 : 1 / ((a : ℝ) * (q : ℝ)) < ((σ (τ r) : ℝ) + ε) / (q : ℝ) := by
          rw [show 1 / ((a : ℝ) * (q : ℝ)) = (1 / (a : ℝ)) / (q : ℝ) by rw [div_div],
            div_lt_div_iff_of_pos_right hqR]
          linarith [Nat.cast_nonneg (α := ℝ) (σ (τ r)), hε_eq, hε_lo]
        linarith
      have hhi_pt : ((σ (τ r) : ℝ) + ε) / (q : ℝ) + δ_r < 1 := by
        have hσ_le : (σ (τ r) : ℝ) ≤ (q : ℝ) - 1 := by
          have : (σ (τ r) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hσ_lt
          linarith
        have h1 : ((σ (τ r) : ℝ) + ε) / (q : ℝ) < 1 - 1 / ((a : ℝ) * (q : ℝ)) := by
          have hlt_num : (σ (τ r) : ℝ) + ε < (q : ℝ) - 1 / (a : ℝ) := by
            linarith [hε_eq, hε_hi]
          calc ((σ (τ r) : ℝ) + ε) / (q : ℝ)
              < ((q : ℝ) - 1 / (a : ℝ)) / (q : ℝ) :=
                div_lt_div_of_pos_right hlt_num hqR
            _ = 1 - 1 / ((a : ℝ) * (q : ℝ)) := by field_simp [hqR.ne', haR.ne']
        linarith
      rw [harg_eq]
      refine Int.fract_eq_iff.mpr ⟨hlo_pt, hhi_pt,
        ⟨⌊(τ r : ℝ) / (q : ℝ) - β⌋ + (q_div + (b' : ℤ) * p), ?_⟩⟩
      push_cast
      have hfl := Int.fract_add_floor ((τ r : ℝ) / (q : ℝ) - β)
      rw [hfr_base] at hfl
      dsimp only [δ_r]; linarith
    -- Sum `hr_pt` over `r ∈ Finset.Icc 1 q`
    have hsum_main : ∑ r ∈ Finset.Icc 1 q, (((σ (τ r) : ℝ) + ε) / (q : ℝ) - 1 / 2) =
        ε - 1 / 2 := by
      have hcomp_bij : Set.BijOn (σ ∘ τ) (Finset.Icc 1 q) (Finset.range q) := by
        refine ⟨fun r _ ↦ hσ_bij.mapsTo (Finset.mem_coe.mpr (Finset.mem_range.mpr (hτ_lt r))),
          fun r₁ hr₁ r₂ hr₂ heq ↦ hτ_inj hr₁ hr₂ (hσ_bij.injOn
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hτ_lt r₁)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hτ_lt r₂))) heq),
          fun k hk ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := hσ_bij.surjOn hk
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hτ_img ▸ Finset.mem_coe.mp hj)
        exact ⟨r, Finset.mem_coe.mpr hr, rfl⟩
      have hbij_q : ∑ r ∈ Finset.Icc 1 q, (((σ (τ r) : ℝ) + ε) / (q : ℝ) - 1 / 2) =
          ∑ k ∈ Finset.range q, (((k : ℝ) + ε) / (q : ℝ) - 1 / 2) :=
        Finset.sum_bij (fun r _ ↦ σ (τ r)) (fun r hr ↦ hcomp_bij.mapsTo hr)
          (fun r₁ hr₁ r₂ hr₂ h ↦ hcomp_bij.injOn hr₁ hr₂ h)
          (fun k hk ↦ let ⟨r, hr, hkr⟩ := hcomp_bij.surjOn hk; ⟨r, Finset.mem_coe.mpr hr, hkr⟩)
          (fun _ _ ↦ rfl)
      rw [hbij_q]
      have hexp : ∀ k ∈ Finset.range q,
          ((k : ℝ) + ε) / (q : ℝ) - 1 / 2 =
            (1 / (q : ℝ)) * (k : ℝ) + (ε / (q : ℝ) - 1 / 2) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs1 : ∑ k ∈ Finset.range q, (k : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
        linarith [sum_range_cast_nat q]
      rw [hs1]; field_simp [hqR.ne']; ring
    have hS_eq : S_blk b' - (ε - 1 / 2) =
        ∑ r ∈ Finset.Icc 1 q, (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ) := by
      dsimp only [S_blk]
      rw [periodicBirkhoffSum_shiftedSawtooth_eq,
        Finset.sum_congr rfl fun r hr ↦ by rw [hr_pt r hr],
        show ∑ r ∈ Finset.Icc 1 q,
            (((σ (τ r) : ℝ) + ε) / (q : ℝ) + (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ) - 1 / 2) =
          (∑ r ∈ Finset.Icc 1 q, (((σ (τ r) : ℝ) + ε) / (q : ℝ) - 1 / 2)) +
            ∑ r ∈ Finset.Icc 1 q, (r : ℝ) * (-1 : ℝ) ^ ℓ * D / (q : ℝ) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hsum_main]
      ring
    have hδ_sum : |S_blk b' - (ε - 1 / 2)| ≤ 1 / (a : ℝ) := by
      rw [hS_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 1 / ((a : ℝ) * (q : ℝ))) fun r hr ↦ ?_).trans ?_)
      · have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        rw [abs_div, abs_mul, abs_mul, abs_neg_one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hD_pos, abs_of_pos hqR]
        calc (r : ℝ) * D / (q : ℝ)
            ≤ (q : ℝ) * D / (q : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrq hD_pos.le) hqR.le
          _ = D := mul_div_cancel_left₀ D hqR.ne'
          _ ≤ 1 / ((a : ℝ) * (q : ℝ)) := hD_lt_aq.le
      · rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]
        field_simp [hqR.ne', haR.ne']; exact le_rfl
    have hε_x₀ : |(ε - 1 / 2) - (Int.fract (x₀ b') - 1 / 2)| ≤ 2 / (a : ℝ) := by
      rw [hε_eq, hfr_x₁, show (Int.fract (x₀ b') + (x₁ - x₀ b') - 1 / 2) -
          (Int.fract (x₀ b') - 1 / 2) = x₁ - x₀ b' by ring]
      exact hx_diff
    have htri := abs_sub_le (S_blk b') (ε - 1 / 2) (Int.fract (x₀ b') - 1 / 2)
    linarith [
      show 1 / (a : ℝ) + 2 / (a : ℝ) = 3 / (a : ℝ) by ring]
  -- Sum over `b' ∈ Finset.range u` splitting into bad (`≤ 8`) and good (`≤ u ≤ a`)
  have hsum_blk : |(∑ b' ∈ Finset.range u, S_blk b') -
      ∑ b' ∈ Finset.range u, (Int.fract (x₀ b') - 1 / 2)| ≤ 23 := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range u)
        (fun b' : ℕ ↦ Real.distInt (x₀ b') ≤ 3 / (a : ℝ))]
    let bad_b : Finset ℕ := (Finset.range u).filter
      (fun b' : ℕ ↦ Real.distInt (x₀ b') ≤ 3 / (a : ℝ))
    let good_b : Finset ℕ := (Finset.range u).filter
      (fun b' : ℕ ↦ ¬ (Real.distInt (x₀ b') ≤ 3 / (a : ℝ)))
    have hcard_bad : bad_b.card ≤ 8 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hu))).trans
        (card_filter_distInt_signed_div_le ha1 ℓ θ_c)
    have hbad : |∑ b' ∈ bad_b, (S_blk b' - (Int.fract (x₀ b') - 1 / 2))| ≤ 20 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (5 / 2 : ℝ)) fun b' _ ↦ ?_).trans ?_)
      · have h1 : |S_blk b'| ≤ 2 :=
          abs_periodicBirkhoffSum_shiftedSawtooth_convDen_le hα c (((b' * q : ℕ) : ℝ) * α) ℓ
        have h2 : |Int.fract (x₀ b') - 1 / 2| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [Int.fract_nonneg (x₀ b')],
            by linarith [Int.fract_lt_one (x₀ b')]⟩
        exact (abs_sub _ _).trans (by linarith)
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcR : (bad_b.card : ℝ) ≤ 8 := by exact_mod_cast hcard_bad
        linarith
    have hgood : |∑ b' ∈ good_b, (S_blk b' - (Int.fract (x₀ b') - 1 / 2))| ≤ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 3 / (a : ℝ)) fun b' hb' ↦ ?_).trans ?_)
      · obtain ⟨hb'u, hnot⟩ := Finset.mem_filter.mp hb'
        exact hgood_blk b' (Finset.mem_range.mp hb'u) hnot
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcR : (good_b.card : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range u).trans_le hu)
        calc (good_b.card : ℝ) * (3 / (a : ℝ))
            ≤ (a : ℝ) * (3 / (a : ℝ)) := mul_le_mul_of_nonneg_right hcR (by positivity)
          _ = 3 := by field_simp [haR.ne']
    exact (abs_add_le _ _).trans (by linarith)
  -- Connect `∑ (Int.fract (x₀ b') - 1/2)` to `sawtoothOstrowskiTerm c α ℓ u`
  have hterm_eq : (-1 : ℝ) ^ ℓ * ((a : ℝ) / 2) *
      (perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (a : ℝ) - θ_c) - perBernoulli2 θ_c) =
      sawtoothOstrowskiTerm c α ℓ u := by
    dsimp only [sawtoothOstrowskiTerm, a, q, θ_c]
    have hp1 : perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
        Int.fract ((convDen α ℓ : ℝ) * c)) =
        perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
          (convDen α ℓ : ℝ) * c) := by
      rw [show (-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
          Int.fract ((convDen α ℓ : ℝ) * c) =
        ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) - (convDen α ℓ : ℝ) * c) +
          (⌊(convDen α ℓ : ℝ) * c⌋ : ℝ) by linarith [Int.fract_add_floor ((convDen α ℓ : ℝ) * c)],
        perBernoulli2_add_int]
    have hp2 : perBernoulli2 (Int.fract ((convDen α ℓ : ℝ) * c)) =
        perBernoulli2 ((convDen α ℓ : ℝ) * c) := by
      have h := perBernoulli2_add_int ((convDen α ℓ : ℝ) * c) (-⌊(convDen α ℓ : ℝ) * c⌋)
      rwa [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract] at h
    rw [hp1, hp2]
  have hbern := abs_sum_fract_signed_sub_perBernoulli2_le ha1 hu ℓ θ_c
  rw [hterm_eq] at hbern
  rw [hsub_blocks]
  have htri := abs_sub_le (∑ b' ∈ Finset.range u, S_blk b')
    (∑ b' ∈ Finset.range u, (Int.fract (x₀ b') - 1 / 2))
    (sawtoothOstrowskiTerm c α ℓ u)
  dsimp only [S_blk, x₀] at htri hsum_blk
  linarith

/-- Mean of `sawtoothOstrowskiTerm c α ℓ` over `Finset.range (cfPartQuotNat α (ℓ + 1))`. -/
noncomputable def sawtoothOstrowskiMean (c α : ℝ) (ℓ : ℕ) : ℝ :=
  (∑ w ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), sawtoothOstrowskiTerm c α ℓ w) /
    (cfPartQuotNat α (ℓ + 1) : ℝ)

/-- Zero-mean Ostrowski-digit fluctuation `sawtoothOstrowskiTerm - sawtoothOstrowskiMean`. -/
noncomputable def sawtoothOstrowskiZeroMean (c α : ℝ) (ℓ u : ℕ) : ℝ :=
  sawtoothOstrowskiTerm c α ℓ u - sawtoothOstrowskiMean c α ℓ

lemma sawtoothOstrowskiZeroMean_def (c α : ℝ) (ℓ u : ℕ) :
    sawtoothOstrowskiZeroMean c α ℓ u =
      sawtoothOstrowskiTerm c α ℓ u - sawtoothOstrowskiMean c α ℓ := rfl

lemma sum_range_sawtoothOstrowskiZeroMean_eq_zero {α : ℝ} (hα : Irrational α) (c : ℝ) (ℓ : ℕ) :
    ∑ u ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), sawtoothOstrowskiZeroMean c α ℓ u = 0 := by
  have haR : (0 : ℝ) < (cfPartQuotNat α (ℓ + 1) : ℝ) :=
    Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  dsimp only [sawtoothOstrowskiZeroMean, sawtoothOstrowskiMean]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ haR.ne', sub_self]

lemma abs_sawtoothOstrowskiTerm_le (c α : ℝ) (ℓ u : ℕ) :
    |sawtoothOstrowskiTerm c α ℓ u| ≤ (1 / 6) * (cfPartQuotNat α (ℓ + 1) : ℝ) := by
  dsimp only [sawtoothOstrowskiTerm]
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (cfPartQuotNat α (ℓ + 1) : ℝ) / 2)]
  have h1 := abs_perBernoulli2_le ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
    (convDen α ℓ : ℝ) * c)
  have h2 := abs_perBernoulli2_le ((convDen α ℓ : ℝ) * c)
  have hsub : |perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
      (convDen α ℓ : ℝ) * c) - perBernoulli2 ((convDen α ℓ : ℝ) * c)| ≤ 1 / 3 :=
    (abs_sub _ _).trans (by linarith)
  calc ((cfPartQuotNat α (ℓ + 1) : ℝ) / 2) *
        |perBernoulli2 ((-1 : ℝ) ^ ℓ * (u : ℝ) / (cfPartQuotNat α (ℓ + 1) : ℝ) -
          (convDen α ℓ : ℝ) * c) - perBernoulli2 ((convDen α ℓ : ℝ) * c)|
      ≤ ((cfPartQuotNat α (ℓ + 1) : ℝ) / 2) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (1 / 6) * (cfPartQuotNat α (ℓ + 1) : ℝ) := by ring

lemma abs_sawtoothOstrowskiZeroMean_le {α : ℝ} (hα : Irrational α) (c : ℝ) (ℓ u : ℕ) :
    |sawtoothOstrowskiZeroMean c α ℓ u| ≤ (1 / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ) := by
  have haR : (0 : ℝ) < (cfPartQuotNat α (ℓ + 1) : ℝ) :=
    Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hmean : |sawtoothOstrowskiMean c α ℓ| ≤ (1 / 6) * (cfPartQuotNat α (ℓ + 1) : ℝ) := by
    dsimp only [sawtoothOstrowskiMean]
    rw [abs_div, abs_of_pos haR, div_le_iff₀ haR]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦
      abs_sawtoothOstrowskiTerm_le c α ℓ w).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
  exact (abs_sub _ _).trans (by linarith [abs_sawtoothOstrowskiTerm_le c α ℓ u])

/-- Explicit Kubert evaluation of `sawtoothOstrowskiMean`: differs from
`(-1)^(ℓ + 1) * (1 / 2) * perBernoulli2 (q_ℓ * c) * a_{ℓ+1}` by at most `1 / 12`. -/
lemma abs_sawtoothOstrowskiMean_sub_le {α : ℝ} (hα : Irrational α) (c : ℝ) (ℓ : ℕ) :
    |sawtoothOstrowskiMean c α ℓ -
      (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * c) *
        (cfPartQuotNat α (ℓ + 1) : ℝ)| ≤ 1 / 12 := by
  set a : ℕ := cfPartQuotNat α (ℓ + 1)
  have ha1 : 1 ≤ a := one_le_cfPartQuotNat_succ hα ℓ
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hexp : sawtoothOstrowskiMean c α ℓ -
      (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * c) * (a : ℝ) =
      (-1 : ℝ) ^ ℓ * (1 / 2) *
        ∑ w ∈ Finset.range a,
          perBernoulli2 ((-1 : ℝ) ^ ℓ * (w : ℝ) / (a : ℝ) - (convDen α ℓ : ℝ) * c) := by
    dsimp only [sawtoothOstrowskiMean, sawtoothOstrowskiTerm]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, pow_succ]
    set S_pb := ∑ w ∈ Finset.range a,
      perBernoulli2 ((-1 : ℝ) ^ ℓ * (w : ℝ) / (a : ℝ) - (convDen α ℓ : ℝ) * c)
    set P_pb := perBernoulli2 ((convDen α ℓ : ℝ) * c)
    change ((-1 : ℝ) ^ ℓ * ((a : ℝ) / 2) * S_pb -
          (a : ℝ) * ((-1 : ℝ) ^ ℓ * ((a : ℝ) / 2) * P_pb)) / (a : ℝ) -
        ((-1 : ℝ) ^ ℓ * -1) * (1 / 2) * P_pb * (a : ℝ) =
      (-1 : ℝ) ^ ℓ * (1 / 2) * S_pb
    field_simp [haR.ne']; ring
  rw [hexp, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hk := abs_sum_range_perBernoulli2_signed_le ha1 ℓ ((convDen α ℓ : ℝ) * c)
  have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have h1a : 1 / (6 * (a : ℝ)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- **Full deterministic Ostrowski remainder decomposition for `shiftedSawtooth c`**: for
`Irrational α`, `1 ≤ K`, `b ≤ cfPartQuotNat α K`, and `N' < convDen α (K - 1)`,
`periodicBirkhoffSum (shiftedSawtooth c) α ((b * q_{K-1}) * α) N'` differs from the sum of the
zero-mean Ostrowski fluctuations `sawtoothOstrowskiZeroMean` plus the `N'`-independent Bernoulli-2
drift by at most `47 * K`. -/
theorem abs_shiftedSawtooth_ostrowski_rem_sub_le {α : ℝ} (hα : Irrational α) (c : ℝ) {K : ℕ}
    (hK : 1 ≤ K) {b : ℕ} (hb : b ≤ cfPartQuotNat α K) {N' : ℕ} (hN' : N' < convDen α (K - 1)) :
    |periodicBirkhoffSum (shiftedSawtooth c) α (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N' -
      ((∑ ℓ ∈ Finset.range (K - 1), sawtoothOstrowskiZeroMean c α ℓ (ostrowskiDigit α N' ℓ)) +
        ∑ ℓ ∈ Finset.range (K - 1),
          (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * c) *
            (cfPartQuotNat α (ℓ + 1) : ℝ))| ≤ 47 * (K : ℝ) := by
  have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN'
  rw [periodicBirkhoffSum_eq_sum_ostrowskiUpperTail hα (shiftedSawtooth c) hK b hN',
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (47 : ℝ)) fun ℓ hℓ ↦ ?_).trans ?_)
  · have hℓ_lt : ℓ < K - 1 := Finset.mem_range.mp hℓ
    have hu_le : ostrowskiDigit α N' ℓ ≤ cfPartQuotNat α (ℓ + 1) := hadm.2.1 ℓ hℓ_lt
    obtain ⟨p_hi, hp_hi⟩ := exists_int_abs_ostrowskiUpperTail_mul_sub_lt hα hK hb hN' hℓ_lt
    set ph : ℝ := ((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α
    set len : ℕ := ostrowskiDigit α N' ℓ * convDen α ℓ
    have h1 := abs_periodicBirkhoffSum_shiftedSawtooth_phase_sub_zero_le hα c ph ℓ hu_le hp_hi
    have h2 := abs_periodicBirkhoffSum_shiftedSawtooth_zero_sub_term_le hα c ℓ hu_le
    have h3 := abs_sawtoothOstrowskiMean_sub_le hα c ℓ
    have hsplit : periodicBirkhoffSum (shiftedSawtooth c) α ph len -
        (sawtoothOstrowskiZeroMean c α ℓ (ostrowskiDigit α N' ℓ) +
          (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * c) *
            (cfPartQuotNat α (ℓ + 1) : ℝ)) =
      (periodicBirkhoffSum (shiftedSawtooth c) α ph len -
        periodicBirkhoffSum (shiftedSawtooth c) α 0 len) +
      (periodicBirkhoffSum (shiftedSawtooth c) α 0 len -
        sawtoothOstrowskiTerm c α ℓ (ostrowskiDigit α N' ℓ)) +
      (sawtoothOstrowskiMean c α ℓ -
        (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * c) *
          (cfPartQuotNat α (ℓ + 1) : ℝ)) := by
      dsimp only [sawtoothOstrowskiZeroMean]; ring
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    linarith

end ShiftedSawtoothOstrowski

end Papers.arxiv_2303_15992
