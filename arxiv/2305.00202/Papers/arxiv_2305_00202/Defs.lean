module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Discrete Circle Modular Remainders, Nonvanishing, and Trigonometric Sums

Foundational definitions and elementary identities for modular remainders, trigonometric
denominator nonvanishing, and twisted/untwisted and double-argument cosecant and secant sums
on the discrete circle $\mathbb{Z}/m\mathbb{Z}$.

## Main declarations

* **Modular remainders**: `remMod`, `remMod_def`, `coe_remMod`, `remMod_lt`, `remMod_natCast`,
  `remMod_of_lt`, `remMod_eq_zero_iff`, `remMod_add_mul`, `sub_remMod_eq_mul_ediv`,
  `cexp_two_pi_I_mul_div_remMod`, `cexp_two_pi_I_mul_sub_remMod_div`.
* **Trigonometric denominator nonvanishing**: `sin_div_pos_of_mem_Ioo`,
  `sin_div_ne_zero_of_mem_Ioo`, `sin_add_div_ne_zero`, `cos_add_div_ne_zero`,
  `cos_div_ne_zero_of_two_mul_ne`, `cos_two_mul_add_div_ne_zero`, `sin_two_mul_add_div_ne_zero`,
  `cos_two_mul_div_ne_zero`, `sin_two_mul_div_ne_zero`, `one_sub_cos_two_pi_mul_ne_zero`,
  `one_sub_cos_two_pi_mul_ne_zero_complex`.
* **Trigonometric sums and symmetries**: `twistDelta`, `twistDelta_def`, `twistDelta_intCast`,
  `twistDelta_zero`, `twistDelta_of_not_int`, `cosecSumBasic`, `cosecSumBasic_def`, `cosecSumAlt`,
  `cosecSumAlt_def`, `twistedCosecSum`, `twistedCosecSum_def`, `untwistedCosecSum`,
  `untwistedCosecSum_def`, `twistedSecSum`, `twistedSecSum_def`, `untwistedSecSum`,
  `untwistedSecSum_def`, `doubleArgSecSum`, `doubleArgSecSum_def`, `untwistedDoubleArgSecSum`,
  `untwistedDoubleArgSecSum_def`, `doubleArgCosecSum`, `doubleArgCosecSum_def`,
  `untwistedDoubleArgCosecSum`, `untwistedDoubleArgCosecSum_def`, `twistedCosecSum_remMod`,
  `untwistedCosecSum_remMod`, `twistedSecSum_remMod`, `untwistedSecSum_remMod`,
  `doubleArgSecSum_remMod`, `untwistedDoubleArgSecSum_remMod`, `doubleArgCosecSum_remMod`,
  `untwistedDoubleArgCosecSum_remMod`, `twistedCosecSum_zero_exp`, `mul_untwistedCosecSum_zero`,
  `mul_untwistedCosecSum_half`, `twistedSecSum_eq_twistedCosecSum`, `untwistedSecSum_of_odd`,
  `untwistedSecSum_of_even_eq_neg_one_pow_mul`, `doubleArgCosecSum_eq_doubleArgSecSum`,
  `untwistedDoubleArgSecSum_of_odd_add`, `untwistedDoubleArgSecSum_of_even_even`.

## Source correspondence

Corresponds to `main.tex` Sections 1 and 5: equations
`(102)`–`(193)` and trigonometric sum reductions.

## Source notes

* For even $m$, `untwistedSecSum_of_even_eq_neg_one_pow_mul` supplies the factor $(-1)^r$.
* When $4 \mid m$, `untwistedDoubleArgSecSum` excludes both $j = m / 4$ and $j = 3m / 4$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

/-! ### Section 1: Modular Remainder `remMod` -/

section ModularRemainder

/-- The canonical Euclidean remainder of `r : ℤ` modulo `m : ℕ`, in `{0, ..., m - 1}` for
`1 ≤ m`. -/
def remMod (m : ℕ) (r : ℤ) : ℕ :=
  (r.emod m).toNat

/-- Definitional unfolding of `Papers.arxiv_2305_00202.remMod`. -/
theorem remMod_def (m : ℕ) (r : ℤ) : remMod m r = (r.emod m).toNat := rfl

/-- For `1 ≤ m`, casting `remMod m r` to `ℤ` recovers `r.emod m`. -/
theorem coe_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) : (remMod m r : ℤ) = r.emod m := by
  rw [remMod_def]
  exact Int.toNat_of_nonneg (Int.emod_nonneg r (Int.natCast_ne_zero.mpr (by omega)))

/-- For `1 ≤ m`, `remMod m r < m`. -/
theorem remMod_lt {m : ℕ} (hm : 1 ≤ m) (r : ℤ) : remMod m r < m := by
  rw [← Int.ofNat_lt, coe_remMod hm r]
  exact Int.emod_lt_of_pos r (Int.natCast_pos.mpr hm)

/-- On nonnegative integers, `remMod m (r : ℤ)` equals `r % m` for `1 ≤ m`. -/
theorem remMod_natCast {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : remMod m r = r % m := by
  rw [← Int.ofNat_inj, coe_remMod hm r, Int.natCast_emod]; rfl

/-- If `r < m`, then `remMod m (r : ℤ) = r`. -/
theorem remMod_of_lt {m r : ℕ} (hr : r < m) : remMod m r = r := by
  rw [remMod_natCast (by omega) r, Nat.mod_eq_of_lt hr]

/-- For `1 ≤ m`, `remMod m r = 0` if and only if `(m : ℤ) ∣ r`. -/
theorem remMod_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (r : ℤ) : remMod m r = 0 ↔ (m : ℤ) ∣ r := by
  rw [← Int.ofNat_inj, coe_remMod hm r]
  exact Int.dvd_iff_emod_eq_zero.symm

/-- Adding a multiple of `m` leaves `remMod m` invariant when `1 ≤ m`. -/
theorem remMod_add_mul {m : ℕ} (hm : 1 ≤ m) (r k : ℤ) : remMod m (r + k * m) = remMod m r := by
  rw [← Int.ofNat_inj, coe_remMod hm, coe_remMod hm]
  change (r + k * m) % m = r % m
  rw [Int.add_mul_emod_self_right]

/-- For `1 ≤ m`, `r - (remMod m r : ℤ) = (r.ediv m) * m`. -/
theorem sub_remMod_eq_mul_ediv {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    r - (remMod m r : ℤ) = (r.ediv m) * m := by
  rw [coe_remMod hm r]
  change r - r % m = (r / m) * m
  have h := Int.mul_ediv_add_emod r m
  linarith

/-- Replacing `r` by `remMod m r` leaves `exp (2π i j r / m)` invariant when `1 ≤ m`. -/
theorem cexp_two_pi_I_mul_div_remMod {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (r : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (remMod m r : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (r : ℂ) = (remMod m r : ℂ) + (r.ediv m : ℂ) * (m : ℂ) := by
    have h := congrArg (Int.cast : ℤ → ℂ) (sub_remMod_eq_mul_ediv hm r)
    push_cast at h; linear_combination h
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (remMod m r : ℂ) / (m : ℂ) +
          (((j : ℤ) * r.ediv m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hsub]; push_cast; field_simp [hm0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For `1 ≤ m`, `exp (-2π i β (remMod m r - r) / m) = exp (2π i β (r.ediv m))`. -/
theorem cexp_two_pi_I_mul_sub_remMod_div {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (r : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * ((remMod m r : ℂ) - (r : ℂ)) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((r.ediv m : ℤ) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (remMod m r : ℂ) - (r : ℂ) = -((r.ediv m : ℂ) * (m : ℂ)) := by
    have h := congrArg (Int.cast : ℤ → ℂ) (sub_remMod_eq_mul_ediv hm r)
    push_cast at h; linear_combination -h
  congr 1; rw [hsub]; field_simp [hm0]

end ModularRemainder

noncomputable section

/-! ### Section 2: Trigonometric Denominator Nonvanishing & Sign Lemmas -/

section TrigNonvanishing

private lemma sin_mul_pi_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : ∀ k : ℤ, (k : ℝ) * m ≠ x) : Real.sin (x * Real.pi / m) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨k, hk⟩; apply hx k
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0] at hk; exact hk

private lemma cos_mul_pi_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : ∀ k : ℤ, (2 * (k : ℝ) + 1) * m ≠ 2 * x) : Real.cos (x * Real.pi / m) ≠ 0 := by
  rw [← Real.sin_add_pi_div_two]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : x * Real.pi / m + Real.pi / 2 = (2 * x + m) * Real.pi / (2 * m) := by field_simp [hm0]
  rw [harg, ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨k, hk⟩; apply hx (k - 1)
  have h2m0 : 2 * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hm0
  field_simp [h2m0] at hk; push_cast; linarith

/-- Positivity of `sin (j * π / m)` for `0 < j < m`. -/
theorem sin_div_pos_of_mem_Ioo {m j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    0 < Real.sin ((j : ℝ) * Real.pi / m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, show (j : ℝ) < m from Nat.cast_lt.mpr hjm]

/-- Nonvanishing of `sin (j * π / m)` for `0 < j < m`. -/
theorem sin_div_ne_zero_of_mem_Ioo {m j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    Real.sin ((j : ℝ) * Real.pi / m) ≠ 0 :=
  (sin_div_pos_of_mem_Ioo hj0 hjm).ne'

/-- Nonvanishing of `sin ((j + β) * π / m)` when `1 ≤ m` and `β ∉ ℤ`. -/
theorem sin_add_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β)
    (j : ℕ) : Real.sin (((j : ℝ) + β) * Real.pi / m) ≠ 0 := by
  refine sin_mul_pi_div_ne_zero hm fun k hk ↦ hβ (k * m - j) ?_
  push_cast; linarith

/-- Nonvanishing of `cos ((j + α) * π / m)` when `1 ≤ m` and `α - m / 2 ∉ ℤ`. -/
theorem cos_add_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα : ∀ k : ℤ, (k : ℝ) ≠ α - (m : ℝ) / 2) (j : ℕ) :
    Real.cos (((j : ℝ) + α) * Real.pi / m) ≠ 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift :
      ((j : ℝ) + α) * Real.pi / m = ((j : ℝ) + (α - (m : ℝ) / 2)) * Real.pi / m + Real.pi / 2 := by
    field_simp [hm0]; ring
  rw [hshift, Real.cos_add_pi_div_two, neg_ne_zero]
  exact sin_add_div_ne_zero hm hα j

/-- Nonvanishing of `cos (j * π / m)` when `j < m` and `2 * j ≠ m`. -/
theorem cos_div_ne_zero_of_two_mul_ne {m j : ℕ} (hj : j < m) (h2j : 2 * j ≠ m) :
    Real.cos ((j : ℝ) * Real.pi / m) ≠ 0 := by
  refine cos_mul_pi_div_ne_zero (by omega) fun k hk ↦ ?_
  have hk_int : (2 * k + 1) * (m : ℤ) = 2 * (j : ℤ) := by exact_mod_cast hk
  have hm_pos : (0 : ℤ) < m := by omega
  have h1 : (0 : ℤ) ≤ (2 * k + 1) * m := by omega
  have h2 : (2 * k + 1) * (m : ℤ) < 2 * m := by omega
  have hk0 : 0 ≤ 2 * k + 1 := by nlinarith
  have hk1 : 2 * k + 1 < 2 := by nlinarith
  have hk_eq : 2 * k + 1 = 1 := by omega
  rw [hk_eq, one_mul] at hk_int; omega

/-- Nonvanishing of `cos (2 * (j + α) * π / m)` under the paper's mod-4 conditions on `α`. -/
theorem cos_two_mul_add_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α)
    (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) (j : ℕ) :
    Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) ≠ 0 := by
  rw [show 2 * ((j : ℝ) + α) * Real.pi / m = (2 * ((j : ℝ) + α)) * Real.pi / m by ring]
  refine cos_mul_pi_div_ne_zero hm fun k hk ↦ ?_
  have hmod : 4 ∣ m ∨ m % 4 = 2 ∨ ¬ Even m := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ho
    · rcases Nat.even_or_odd q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · left; exact ⟨p, by omega⟩
      · right; left; omega
    · right; right; exact Nat.not_even_iff_odd.mpr ho
  rcases hmod with ⟨q, rfl⟩ | hm2 | ho
  · refine h0 ⟨q, rfl⟩ ((2 * k + 1) * q - j) ?_; push_cast at hk ⊢; linarith
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
    refine h2 hm2 ((2 * k + 1) * q + k - j) ?_; push_cast at hk ⊢; linarith
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := Nat.not_even_iff_odd.mp ho
    refine hodd ho ((2 * k + 1) * q + k - 2 * j) ?_; push_cast at hk ⊢; linarith

/-- Nonvanishing of `sin (2 * (j + β) * π / m)` when `1 ≤ m`, `2β ∉ ℤ` (for odd `m`), and
`β ∉ ℤ` (for even `m`). -/
theorem sin_two_mul_add_div_ne_zero {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β)
    (heven : Even m → ∀ k : ℤ, (k : ℝ) ≠ β) (j : ℕ) :
    Real.sin (2 * ((j : ℝ) + β) * Real.pi / m) ≠ 0 := by
  rw [show 2 * ((j : ℝ) + β) * Real.pi / m = (2 * ((j : ℝ) + β)) * Real.pi / m by ring]
  refine sin_mul_pi_div_ne_zero hm fun k hk ↦ ?_
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ho
  · refine heven (Even.add_self q) (k * q - j) ?_; push_cast at hk ⊢; linarith
  · refine hodd (Nat.not_even_iff_odd.mpr ho) (k * m - 2 * j) ?_; push_cast at hk ⊢; linarith

/-- Nonvanishing of `cos (2 * j * π / m)` for `j < m` with `4 * j ≠ m` and `4 * j ≠ 3 * m`. -/
theorem cos_two_mul_div_ne_zero {m j : ℕ} (hj : j < m) (h41 : 4 * j ≠ m) (h43 : 4 * j ≠ 3 * m) :
    Real.cos (2 * (j : ℝ) * Real.pi / m) ≠ 0 := by
  rw [show 2 * (j : ℝ) * Real.pi / m = (2 * (j : ℝ)) * Real.pi / m by ring]
  refine cos_mul_pi_div_ne_zero (by omega) fun k hk ↦ ?_
  have hk_int : (2 * k + 1) * (m : ℤ) = 4 * (j : ℤ) := by
    exact_mod_cast show (2 * (k : ℝ) + 1) * m = 4 * j by linarith
  have hm_pos : (0 : ℤ) < m := by omega
  have h1 : (0 : ℤ) ≤ (2 * k + 1) * m := by omega
  have h2 : (2 * k + 1) * (m : ℤ) < 4 * m := by omega
  have hk0 : 0 ≤ 2 * k + 1 := by nlinarith
  have hk4 : 2 * k + 1 < 4 := by nlinarith
  rcases (by omega : 2 * k + 1 = 1 ∨ 2 * k + 1 = 3) with h | h <;> rw [h] at hk_int <;> omega

/-- Nonvanishing of `sin (2 * j * π / m)` for `0 < j < m` with `2 * j ≠ m`. -/
theorem sin_two_mul_div_ne_zero {m j : ℕ} (hj0 : 0 < j) (hjm : j < m) (h2 : 2 * j ≠ m) :
    Real.sin (2 * (j : ℝ) * Real.pi / m) ≠ 0 := by
  rw [show 2 * (j : ℝ) * Real.pi / m = (2 * (j : ℝ)) * Real.pi / m by ring]
  refine sin_mul_pi_div_ne_zero (by omega) fun k hk ↦ ?_
  have hk_int : k * (m : ℤ) = 2 * (j : ℤ) := by exact_mod_cast hk
  have hm_pos : (0 : ℤ) < m := by omega
  have h1 : (0 : ℤ) < k * m := by omega
  have h2' : k * (m : ℤ) < 2 * m := by omega
  have hk0 : 0 < k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk1 : k = 1 := by omega
  rw [hk1, one_mul] at hk_int; omega

/-- For `β ∉ ℤ`, `1 - cos (2π β) ≠ 0`. -/
theorem one_sub_cos_two_pi_mul_ne_zero {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    (1 : ℝ) - Real.cos (2 * Real.pi * β) ≠ 0 := by
  rw [sub_ne_zero, ne_comm, ne_eq, Real.cos_eq_one_iff]
  rintro ⟨k, hk⟩
  exact hβ k (mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith))

/-- Complex cast version of `one_sub_cos_two_pi_mul_ne_zero`. -/
theorem one_sub_cos_two_pi_mul_ne_zero_complex {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    (1 : ℂ) - Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0 := by
  have h := Complex.ofReal_ne_zero.mpr (one_sub_cos_two_pi_mul_ne_zero hβ)
  push_cast at h; exact h

end TrigNonvanishing

/-! ### Section 3: Trigonometric Sums & Symmetries -/

section TrigSums

/-- Indicator `δ(β)` equal to `1` when `β ∈ ℤ` and `0` otherwise. -/
def twistDelta (β : ℝ) : ℕ := by
  classical exact if ∃ k : ℤ, (k : ℝ) = β then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistDelta`. -/
theorem twistDelta_def (β : ℝ) :
    twistDelta β = by classical exact if ∃ k : ℤ, (k : ℝ) = β then 1 else 0 := rfl

@[simp]
theorem twistDelta_intCast (k : ℤ) : twistDelta (k : ℝ) = 1 := by
  classical simp [twistDelta_def]

@[simp]
theorem twistDelta_zero : twistDelta 0 = 1 := by
  simpa using twistDelta_intCast 0

/-- When `β ∉ ℤ`, `twistDelta β = 0`. -/
theorem twistDelta_of_not_int {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) : twistDelta β = 0 := by
  classical rw [twistDelta_def]; simp [hβ]

/-- Basic shifted cosecant sum `C_m(β, n)`. -/
def cosecSumBasic (m : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (twistDelta β) m, (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ ^ n

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cosecSumBasic`. -/
theorem cosecSumBasic_def (m : ℕ) (β : ℝ) (n : ℕ) :
    cosecSumBasic m β n =
      ∑ j ∈ Finset.Ico (twistDelta β) m, (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ ^ n := rfl

/-- Alternating shifted cosecant sum `C_m^{alt}(β, n)`. -/
def cosecSumAlt (m : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (twistDelta β) m,
    (-1 : ℝ) ^ j * (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ ^ n

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cosecSumAlt`. -/
theorem cosecSumAlt_def (m : ℕ) (β : ℝ) (n : ℕ) :
    cosecSumAlt m β n =
      ∑ j ∈ Finset.Ico (twistDelta β) m,
        (-1 : ℝ) ^ j * (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ ^ n := rfl

/-- Average twisted cosecant sum `C_{m,r}(β, n)` of even power `2n`. -/
def twistedCosecSum (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistedCosecSum`. -/
theorem twistedCosecSum_def (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) :
    twistedCosecSum m r β n =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average unshifted twisted cosecant sum `C_{m,r}(n)` of even power `2n`. -/
def untwistedCosecSum (m : ℕ) (r : ℤ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
    (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.untwistedCosecSum`. -/
theorem untwistedCosecSum_def (m : ℕ) (r : ℤ) (n : ℕ) :
    untwistedCosecSum m r n =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
        (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average twisted secant sum `S_{m,r}(α, n)` of even power `2n`. -/
def twistedSecSum (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    (((Real.cos (((j : ℝ) + α) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistedSecSum`. -/
theorem twistedSecSum_def (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) :
    twistedSecSum m r α n =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        (((Real.cos (((j : ℝ) + α) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average unshifted twisted secant sum `S_{m,r}(n)` of even power `2n`. -/
def untwistedSecSum (m : ℕ) (r : ℤ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ (Finset.range m).filter (fun j ↦ 2 * j ≠ m),
    (((Real.cos ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.untwistedSecSum`. -/
theorem untwistedSecSum_def (m : ℕ) (r : ℤ) (n : ℕ) :
    untwistedSecSum m r n =
      (m : ℂ)⁻¹ * ∑ j ∈ (Finset.range m).filter (fun j ↦ 2 * j ≠ m),
        (((Real.cos ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average shifted double-argument secant sum `\tilde{S}_{m,r}(α, n)` of power `n`. -/
def doubleArgSecSum (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    (((Real.cos (2 * ((j : ℝ) + α) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleArgSecSum`. -/
theorem doubleArgSecSum_def (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) :
    doubleArgSecSum m r α n =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        (((Real.cos (2 * ((j : ℝ) + α) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average unshifted double-argument secant sum excluding `4j = m` and `4j = 3m`. -/
def untwistedDoubleArgSecSum (m : ℕ) (r : ℤ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ (Finset.range m).filter (fun j ↦ 4 * j ≠ m ∧ 4 * j ≠ 3 * m),
    (((Real.cos (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.untwistedDoubleArgSecSum`. -/
theorem untwistedDoubleArgSecSum_def (m : ℕ) (r : ℤ) (n : ℕ) :
    untwistedDoubleArgSecSum m r n =
      (m : ℂ)⁻¹ * ∑ j ∈ (Finset.range m).filter (fun j ↦ 4 * j ≠ m ∧ 4 * j ≠ 3 * m),
        (((Real.cos (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average shifted double-argument cosecant sum `\tilde{C}_{m,r}(β, n)` of power `n`. -/
def doubleArgCosecSum (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    (((Real.sin (2 * ((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleArgCosecSum`. -/
theorem doubleArgCosecSum_def (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) :
    doubleArgCosecSum m r β n =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        (((Real.sin (2 * ((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

/-- Average unshifted double-argument cosecant sum `\tilde{C}_{m,r}(n)` of power `n`. -/
def untwistedDoubleArgCosecSum (m : ℕ) (r : ℤ) (n : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
    (((Real.sin (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.untwistedDoubleArgCosecSum`. -/
theorem untwistedDoubleArgCosecSum_def (m : ℕ) (r : ℤ) (n : ℕ) :
    untwistedDoubleArgCosecSum m r n =
      (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
        (((Real.sin (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := rfl

private lemma sum_mul_cexp_remMod {m : ℕ} (hm : 1 ≤ m) (s : Finset ℕ) (f : ℕ → ℂ) (r : ℤ) :
    (m : ℂ)⁻¹ * ∑ j ∈ s, f j * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
      (m : ℂ)⁻¹ * ∑ j ∈ s,
        f j * Complex.exp (2 * Real.pi * Complex.I * (remMod m r : ℤ) * (j : ℂ) / (m : ℂ)) := by
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp := cexp_two_pi_I_mul_div_remMod hm j r
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ) := by ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((remMod m r : ℤ) : ℂ) * (j : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (remMod m r : ℂ) / (m : ℂ) := by push_cast; ring
  rw [h1, h2, hexp]

/-- Modular invariance of `twistedCosecSum` in `r` when `1 ≤ m`. -/
theorem twistedCosecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) (n : ℕ) :
    twistedCosecSum m r β n = twistedCosecSum m (remMod m r : ℤ) β n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `untwistedCosecSum` in `r` when `1 ≤ m`. -/
theorem untwistedCosecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (n : ℕ) :
    untwistedCosecSum m r n = untwistedCosecSum m (remMod m r : ℤ) n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `twistedSecSum` in `r` when `1 ≤ m`. -/
theorem twistedSecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) (n : ℕ) :
    twistedSecSum m r α n = twistedSecSum m (remMod m r : ℤ) α n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `untwistedSecSum` in `r` when `1 ≤ m`. -/
theorem untwistedSecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (n : ℕ) :
    untwistedSecSum m r n = untwistedSecSum m (remMod m r : ℤ) n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `doubleArgSecSum` in `r` when `1 ≤ m`. -/
theorem doubleArgSecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) (n : ℕ) :
    doubleArgSecSum m r α n = doubleArgSecSum m (remMod m r : ℤ) α n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `untwistedDoubleArgSecSum` in `r` when `1 ≤ m`. -/
theorem untwistedDoubleArgSecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (n : ℕ) :
    untwistedDoubleArgSecSum m r n = untwistedDoubleArgSecSum m (remMod m r : ℤ) n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `doubleArgCosecSum` in `r` when `1 ≤ m`. -/
theorem doubleArgCosecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) (n : ℕ) :
    doubleArgCosecSum m r β n = doubleArgCosecSum m (remMod m r : ℤ) β n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Modular invariance of `untwistedDoubleArgCosecSum` in `r` when `1 ≤ m`. -/
theorem untwistedDoubleArgCosecSum_remMod {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (n : ℕ) :
    untwistedDoubleArgCosecSum m r n = untwistedDoubleArgCosecSum m (remMod m r : ℤ) n :=
  sum_mul_cexp_remMod hm _ _ r

/-- Orthogonality of characters on `ZMod m`: `twistedCosecSum m r β 0 = 1` if `(m : ℤ) ∣ r` and
`0` otherwise, for `1 ≤ m`. -/
theorem twistedCosecSum_zero_exp {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) :
    twistedCosecSum m r β 0 = if (m : ℤ) ∣ r then 1 else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
  have hterm : ∀ j : ℕ,
      (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * 0) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
        ζ ^ j := fun j ↦ by
    simp only [mul_zero, pow_zero, one_mul, ζ, ← Complex.exp_nat_mul]; congr 1; ring
  rw [twistedCosecSum_def]; simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m * k : ℤ) : ℂ) / (m : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hm0]
      rw [show ζ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m * k : ℤ) : ℂ) / (m : ℂ)) from
        rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ, hm0]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1; apply hdvd; refine ⟨k, ?_⟩
      have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (m : ℂ)) := by
        field_simp [hm0] at hk; linear_combination 2 * (Real.pi : ℂ) * Complex.I * hk
      have hC : (r : ℂ) = ((m * k : ℤ) : ℂ) := by
        push_cast; exact (mul_left_cancel₀ hpiI hmul).trans (mul_comm _ _)
      exact_mod_cast hC
    have hζ_pow : ζ ^ m = 1 := by
      have harg : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
      rw [show ζ ^ m = Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)))
        from (Complex.exp_nat_mul _ m).symm, harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsum : (∑ j ∈ Finset.range m, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    rw [(mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hζ_ne), mul_zero]

/-- Relation between `untwistedCosecSum` at `r = 0` and `cosecSumBasic` at `β = 0`. -/
theorem mul_untwistedCosecSum_zero (m n : ℕ) :
    (m : ℂ) * untwistedCosecSum m 0 n = (cosecSumBasic m 0 (2 * n) : ℂ) := by
  by_cases hm : m = 0
  · subst hm; simp [untwistedCosecSum_def, cosecSumBasic_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [untwistedCosecSum_def, cosecSumBasic_def, twistDelta_zero, ← mul_assoc,
    mul_inv_cancel₀ hm0, one_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Relation between `untwistedCosecSum` at `r = m / 2` and `cosecSumAlt` at `β = 0` for even
`m`. -/
theorem mul_untwistedCosecSum_half {m : ℕ} (hm : Even m) (n : ℕ) :
    (m : ℂ) * untwistedCosecSum m (m / 2 : ℤ) n = (cosecSumAlt m 0 (2 * n) : ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [untwistedCosecSum_def, cosecSumAlt_def]
  obtain ⟨k, hk⟩ := hm
  have hm_eq : m = 2 * k := by omega
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hhalf : (m : ℤ) / 2 = (k : ℤ) := by omega
  rw [untwistedCosecSum_def, cosecSumAlt_def, twistDelta_zero, ← mul_assoc,
    mul_inv_cancel₀ hm0, one_mul, hhalf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (j : ℂ) / (m : ℂ) =
        (j : ℂ) * (Real.pi * Complex.I) := by
    rw [Int.cast_natCast, show (m : ℂ) = 2 * (k : ℂ) by exact_mod_cast hm_eq]; field_simp [hkC]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    add_zero, mul_comm]

/-- Shift identity relating `twistedSecSum m r α n` and `twistedCosecSum m r (α - m / 2) n` for
`1 ≤ m`. -/
theorem twistedSecSum_eq_twistedCosecSum {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) (n : ℕ) :
    twistedSecSum m r α n = twistedCosecSum m r (α - (m : ℝ) / 2) n := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twistedSecSum_def, twistedCosecSum_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg :
      ((j : ℝ) + α) * Real.pi / m = ((j : ℝ) + (α - (m : ℝ) / 2)) * Real.pi / m + Real.pi / 2 := by
    field_simp [hm0]; ring
  rw [harg, Real.cos_add_pi_div_two, inv_neg, Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul]

/-- For odd `m`, `untwistedSecSum m r n` coincides with `twistedSecSum m r 0 n`. -/
theorem untwistedSecSum_of_odd {m : ℕ} (hm : ¬ Even m) (r : ℤ) (n : ℕ) :
    untwistedSecSum m r n = twistedSecSum m r 0 n := by
  rw [untwistedSecSum_def, twistedSecSum_def]
  have hfilt : (Finset.range m).filter (fun j ↦ 2 * j ≠ m) = Finset.range m := by
    rw [Finset.filter_eq_self]
    intro j _ h2j; exact hm ⟨j, by omega⟩
  rw [hfilt]; simp

private lemma cexp_int_mul_pi_mul_I (r : ℤ) :
    Complex.exp ((r : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ r := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg (r : ℤ) : (-1 : ℂ) ^ (-r) = (-1 : ℂ) ^ r := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma cexp_half_shift {k : ℕ} (hk : 0 < k) (r : ℤ) (j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
        ((if j < k then j + k else j - k : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ)) =
      (-1 : ℂ) ^ r *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  split_ifs with hjk
  · have harg :
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((j + k : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ) +
            (r : ℂ) * (Real.pi * Complex.I) := by
      push_cast; field_simp [hkC]
    rw [harg, Complex.exp_add, cexp_int_mul_pi_mul_I, mul_comm]
  · have hkj : k ≤ j := by omega
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((j - k : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ) +
            ((-r : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      rw [Nat.cast_sub hkj]; push_cast; field_simp [hkC]; ring
    rw [harg, Complex.exp_add, cexp_int_mul_pi_mul_I, neg_one_zpow_neg, mul_comm]

/-- For even `m`, `untwistedSecSum m r n = (-1)^r * untwistedCosecSum m r n` (repairing the
missing `(-1)^r` factor in the source). -/
theorem untwistedSecSum_of_even_eq_neg_one_pow_mul {m : ℕ} (hm : Even m) (r : ℤ) (n : ℕ) :
    untwistedSecSum m r n = (-1 : ℂ) ^ r * untwistedCosecSum m r n := by
  obtain ⟨k, hk⟩ := hm
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hm0 : m = 0 := by omega
    subst hm0; simp [untwistedSecSum_def, untwistedCosecSum_def]
  have hm_eq : m = 2 * k := by omega
  subst hm_eq
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [untwistedSecSum_def, untwistedCosecSum_def, mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ if j < k then j + k else j - k) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_Ico]
    split_ifs <;> omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    split_ifs at h <;> omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    refine ⟨if i < k then i + k else i - k, ?_, by split_ifs <;> omega⟩
    rw [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
  · intro j _
    have hcos_sq :
        (((Real.cos ((j : ℝ) * Real.pi / ((2 * k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ (2 * n) =
          (((Real.sin (((if j < k then j + k else j - k : ℕ) : ℝ) *
              Real.pi / ((2 * k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ (2 * n) := by
      split_ifs with hjk
      · have harg : ((j + k : ℕ) : ℝ) * Real.pi / (2 * k : ℕ) =
            (j : ℝ) * Real.pi / (2 * k : ℕ) + Real.pi / 2 := by push_cast; field_simp [hkR]
        rw [harg, Real.sin_add_pi_div_two]
      · have hkj : k ≤ j := by omega
        have harg : ((j - k : ℕ) : ℝ) * Real.pi / (2 * k : ℕ) =
            (j : ℝ) * Real.pi / (2 * k : ℕ) - Real.pi / 2 := by
          rw [Nat.cast_sub hkj]; push_cast; field_simp [hkR]
        simp only [harg, Real.sin_sub_pi_div_two, inv_neg, Complex.ofReal_neg, pow_mul, neg_sq]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← zpow_add₀ (by norm_num), show r + r = 2 * r by ring, zpow_mul]; norm_num
    rw [hcos_sq, cexp_half_shift hk_pos r j]
    calc
      _ = (((Real.sin (((if j < k then j + k else j - k : ℕ) : ℝ) *
            Real.pi / ((2 * k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          (((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ))) := by
          rw [hsq, one_mul]
      _ = _ := by ring

/-- Shift identity relating `doubleArgCosecSum m r β n` and
`doubleArgSecSum m r (β - m / 4) n` for `1 ≤ m`. -/
theorem doubleArgCosecSum_eq_doubleArgSecSum {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) (n : ℕ) :
    doubleArgCosecSum m r β n = doubleArgSecSum m r (β - (m : ℝ) / 4) n := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [doubleArgCosecSum_def, doubleArgSecSum_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : 2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m =
      2 * ((j : ℝ) + β) * Real.pi / m - Real.pi / 2 := by field_simp [hm0]; ring
  rw [harg, Real.cos_sub_pi_div_two]

/-- For even `m`, `untwistedDoubleArgSecSum m r n = 0` whenever `n + r` is odd. -/
theorem untwistedDoubleArgSecSum_of_odd_add {m : ℕ} (hm : Even m) (r : ℤ) (n : ℕ)
    (hodd : Odd ((n : ℤ) + r)) : untwistedDoubleArgSecSum m r n = 0 := by
  obtain ⟨k, hk⟩ := hm
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hm0 : m = 0 := by omega
    subst hm0; simp [untwistedDoubleArgSecSum_def]
  have hm_eq : m = 2 * k := by omega
  subst hm_eq
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let S : Finset ℕ := (Finset.range (2 * k)).filter (fun j ↦ 4 * j ≠ 2 * k ∧ 4 * j ≠ 3 * (2 * k))
  let f : ℕ → ℂ := fun j ↦
    (((Real.cos (2 * (j : ℝ) * Real.pi / (2 * k : ℕ)))⁻¹ : ℝ) : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ))
  have hsym : ∑ j ∈ S, f j = ∑ j ∈ S, (-f j) := by
    refine Finset.sum_bij (fun j _ ↦ if j < k then j + k else j - k) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj ⊢; split_ifs <;> omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      split_ifs at h <;> omega
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨if i < k then i + k else i - k, ?_, by split_ifs <;> omega⟩
      rw [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
    · intro j _
      have hcosR :
          Real.cos (2 * ((if j < k then j + k else j - k : ℕ) : ℝ) * Real.pi / (2 * k : ℕ)) =
            -Real.cos (2 * (j : ℝ) * Real.pi / (2 * k : ℕ)) := by
        split_ifs with hjk
        · have harg : 2 * ((j + k : ℕ) : ℝ) * Real.pi / (2 * k : ℕ) =
              2 * (j : ℝ) * Real.pi / (2 * k : ℕ) + Real.pi := by push_cast; field_simp [hkR]
          rw [harg, Real.cos_add_pi]
        · have hkj : k ≤ j := by omega
          have harg : 2 * ((j - k : ℕ) : ℝ) * Real.pi / (2 * k : ℕ) =
              2 * (j : ℝ) * Real.pi / (2 * k : ℕ) - Real.pi := by
            rw [Nat.cast_sub hkj]; push_cast; field_simp [hkR]
          rw [harg, Real.cos_sub_pi]
      have hpow_neg : (-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ r = -1 := by
        rw [← zpow_add₀ (by norm_num)]; exact hodd.neg_one_zpow
      change f j = -f (if j < k then j + k else j - k)
      dsimp only [f]
      rw [hcosR, inv_neg, Complex.ofReal_neg, neg_pow, cexp_half_shift hk_pos r j]
      have hpow_z : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n : ℤ) := (zpow_natCast (-1 : ℂ) n).symm
      calc
        _ = -(((-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ r) *
              ((((Real.cos (2 * (j : ℝ) * Real.pi / ((2 * k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ n *
                Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) /
                  ((2 * k : ℕ) : ℂ)))) := by rw [hpow_neg]; ring
        _ = _ := by rw [hpow_z]; ring
  rw [Finset.sum_neg_distrib] at hsym
  have hsum0 : ∑ j ∈ S, f j = 0 :=
    (mul_eq_zero.mp (show (2 : ℂ) * ∑ j ∈ S, f j = 0 by linear_combination hsym)).resolve_left
      two_ne_zero
  rw [untwistedDoubleArgSecSum_def]
  change ((2 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ S, f j = 0
  rw [hsum0, mul_zero]

/-- For even `m`, `r`, and `n`,
`untwistedDoubleArgSecSum m r n = untwistedSecSum (m / 2) (r / 2) (n / 2)`. -/
theorem untwistedDoubleArgSecSum_of_even_even {m : ℕ} (hm : Even m) (r : ℤ) (n : ℕ)
    (hr : Even r) (hn : Even n) :
    untwistedDoubleArgSecSum m r n = untwistedSecSum (m / 2) (r / 2) (n / 2) := by
  obtain ⟨k, hk⟩ := hm; obtain ⟨r', rfl⟩ := hr; obtain ⟨n', hn'⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hm0 : m = 0 := by omega
    subst hm0; simp [untwistedDoubleArgSecSum_def, untwistedSecSum_def]
  have hm_eq : m = 2 * k := by omega
  subst hm_eq
  have hmd : (2 * k) / 2 = k := by omega
  have hrd : (r' + r') / 2 = r' := by omega
  have hnd : n / 2 = n' := by omega
  have hn_eq : n = 2 * n' := by omega
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [untwistedDoubleArgSecSum_def, untwistedSecSum_def, hmd, hrd, hnd,
    Finset.sum_filter, show 2 * k = k + k by omega, Finset.sum_range_add]
  have hsplit : ∀ f_arg : ℕ → ℕ, (∀ x < k, (4 * f_arg x ≠ k + k ∧ 4 * f_arg x ≠ 3 * (k + k)) ↔
      2 * x ≠ k) →
      (∀ x < k, 2 * x ≠ k →
        (((Real.cos (2 * (f_arg x : ℝ) * Real.pi / (k + k : ℕ)))⁻¹ : ℝ) : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * ((r' + r' : ℤ) : ℂ) * (f_arg x : ℂ) /
            ((k + k : ℕ) : ℂ)) =
        (((Real.cos ((x : ℝ) * Real.pi / k))⁻¹ : ℝ) : ℂ) ^ (2 * n') *
          Complex.exp (2 * Real.pi * Complex.I * (r' : ℂ) * (x : ℂ) / (k : ℂ))) →
      ∑ x ∈ Finset.range k,
        (if 4 * f_arg x ≠ k + k ∧ 4 * f_arg x ≠ 3 * (k + k) then
          (((Real.cos (2 * (f_arg x : ℝ) * Real.pi / ((k + k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ n *
            Complex.exp (2 * Real.pi * Complex.I * ((r' + r' : ℤ) : ℂ) *
              (f_arg x : ℂ) / ((k + k : ℕ) : ℂ))
        else 0) =
      ∑ x ∈ Finset.range k,
        (if 2 * x ≠ k then
          (((Real.cos ((x : ℝ) * Real.pi / k))⁻¹ : ℝ) : ℂ) ^ (2 * n') *
            Complex.exp (2 * Real.pi * Complex.I * (r' : ℂ) * (x : ℂ) / (k : ℂ))
        else 0) := by
    intro f_arg hiff hterm
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    simp only [hiff x hx]
    split_ifs with h2x
    · exact hterm x hx h2x
    · rfl
  have h1 := hsplit (fun x ↦ x) (fun x _ ↦ by omega) fun x _ _ ↦ by
    rw [hn_eq]
    have hargR : 2 * (x : ℝ) * Real.pi / (k + k : ℕ) = (x : ℝ) * Real.pi / k := by
      push_cast; field_simp [hkR]; ring
    have hargC :
        2 * (Real.pi : ℂ) * Complex.I * ((r' + r' : ℤ) : ℂ) * (x : ℂ) / ((k + k : ℕ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (r' : ℂ) * (x : ℂ) / (k : ℂ) := by
      push_cast; field_simp [hkC]
    rw [hargR, hargC]
  have h2 := hsplit (fun x ↦ k + x) (fun x _ ↦ by omega) fun x _ _ ↦ by
    rw [hn_eq]
    have hargR : 2 * ((k + x : ℕ) : ℝ) * Real.pi / (k + k : ℕ) =
        (x : ℝ) * Real.pi / k + Real.pi := by push_cast; field_simp [hkR]; ring
    have hargC :
        2 * (Real.pi : ℂ) * Complex.I * ((r' + r' : ℤ) : ℂ) * ((k + x : ℕ) : ℂ) /
            ((k + k : ℕ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (r' : ℂ) * (x : ℂ) / (k : ℂ) +
            (r' : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hkC]; ring
    rw [hargR, Real.cos_add_pi, inv_neg, Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul,
      hargC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, ← Finset.sum_filter, show ((k + k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring]
  set S0 : ℂ := ∑ j ∈ (Finset.range k).filter (fun j ↦ 2 * j ≠ k),
    (((Real.cos ((j : ℝ) * Real.pi / k))⁻¹ : ℝ) : ℂ) ^ (2 * n') *
      Complex.exp (2 * Real.pi * Complex.I * (r' : ℂ) * (j : ℂ) / (k : ℂ))
  field_simp [hkC]; ring

end TrigSums

end

end Papers.arxiv_2305_00202
