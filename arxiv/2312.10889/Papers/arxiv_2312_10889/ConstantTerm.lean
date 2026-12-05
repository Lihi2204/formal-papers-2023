module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "Generating functions for the
   quotients of numerical semigroups", arXiv:2312.10889, https://arxiv.org/abs/2312.10889, DOI:
   https://doi.org/10.1017/S0004972724000054. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10889.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MacMahon's Partition Analysis and Constant Term Extraction in `ℚ((λ))((x))`

This module formalizes the first half of Section 2.1 of Feihu Liu, *Generating functions for the
quotients of numerical semigroups* (`arXiv:2312.10889`, lines 205–264), developing Xin's constant
term framework in the double formal Laurent series field `K = ℚ((λ))((x))`:

- The double Laurent series field `DoubleLaurentSeries = LaurentSeries (LaurentSeries ℚ)`, the
  monomial basis `monomialKL k ℓ = x^k λ^ℓ`, and the canonical embedding
  `embedX : LaurentSeries ℚ →+* DoubleLaurentSeries`.
- Definition 2.1 (`constTermLambda`, ): the constant term operator
  `CT_λ : ℚ((λ))((x)) → ℚ((x))` extracting the `λ^0`-coefficient of each `x^m`-coefficient.
- Small (`IsSmallMonomial k ℓ`) and large (`IsLargeMonomial k ℓ`) monomials in `K` and the two
  series expansions of `(1 - x^k λ^ℓ)⁻¹` in `K`.
- Equation (2) (`rgf_eq_constTermLambda`, ): expressing `RGF_p(x)` as the constant
  term `CT_λ ((1 - x λ^(-p))⁻¹ ∏_i (1 - λ^{a_i})⁻¹)`.

## Main declarations

- `Papers.arxiv_2312_10889.DoubleLaurentSeries`: the field `ℚ((λ))((x))`.
- `Papers.arxiv_2312_10889.constTermLambda`: constant term operator `CT_λ`.
- `Papers.arxiv_2312_10889.IsSmallMonomial` and `Papers.arxiv_2312_10889.IsLargeMonomial`:
  order classification of monomials `x^k λ^ℓ ≠ 1` in `K`.
- `Papers.arxiv_2312_10889.inv_one_sub_monomialKL_of_small` and
  `Papers.arxiv_2312_10889.inv_one_sub_monomialKL_of_large`: Laurent series expansions of
  `(1 - x^k λ^ℓ)⁻¹` in `K`.
- `Papers.arxiv_2312_10889.rgf_eq_constTermLambda`: constant-term representation of `RGF_p(x)`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2312.10889`):
- Section 2.1 (`lines 212–233`): `DoubleLaurentSeries`, `constTermLambda`,
  `IsSmallMonomial`, `IsLargeMonomial`, `inv_one_sub_monomialKL_of_small`,
  `inv_one_sub_monomialKL_of_large`.
- Section 2.1 (`Equation (2)`, `lines 245–254`): `rgf_eq_constTermLambda`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10889

open scoped PowerSeries LaurentSeries

/-! ### The Double Laurent Series Field `K = ℚ((λ))((x))` and `CT_λ` -/

/-- The double iterated formal Laurent series field `K = ℚ((λ))((x))`. -/
abbrev DoubleLaurentSeries := LaurentSeries (LaurentSeries ℚ)

/-- Underlying `HahnSeries` map sending `f : ℚ((x))` to `∑ m, (f.coeff m) x^m` in `ℚ((λ))((x))`. -/
noncomputable def embedXFun (f : LaurentSeries ℚ) : DoubleLaurentSeries where
  coeff m := HahnSeries.C (f.coeff m)
  isPWO_support' := f.isPWO_support.mono fun m hm ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hm ⊢
    intro h0
    apply hm
    simp [h0]

/-- Canonical embedding `ℚ((x)) →+* ℚ((λ))((x))` placing each `x^m`-coefficient at `λ^0`. -/
noncomputable def embedX : LaurentSeries ℚ →+* DoubleLaurentSeries where
  toFun := embedXFun
  map_one' := by
    ext m
    by_cases hm : m = 0 <;> simp [embedXFun, hm, HahnSeries.coeff_one]
  map_mul' f g := by
    classical
    refine HahnSeries.ext (funext fun m ↦ ?_)
    change HahnSeries.C ((f * g).coeff m) = (embedXFun f * embedXFun g).coeff m
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    have hsupp :
        Finset.antidiagonal f.isPWO_support g.isPWO_support m =
          Finset.antidiagonal (embedXFun f).isPWO_support (embedXFun g).isPWO_support m := by
      ext ij
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, embedXFun,
        HahnSeries.C_apply]
      refine and_congr ?_ (and_congr ?_ Iff.rfl)
      · constructor
        · intro hf h0
          exact hf (by simpa using congrArg (fun s : LaurentSeries ℚ ↦ s.coeff 0) h0)
        · intro hC hf
          exact hC (by simp [hf])
      · constructor
        · intro hg h0
          exact hg (by simpa using congrArg (fun s : LaurentSeries ℚ ↦ s.coeff 0) h0)
        · intro hC hg
          exact hC (by simp [hg])
    rw [hsupp, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ map_mul HahnSeries.C _ _
  map_zero' := by
    ext m; simp only [embedXFun, HahnSeries.coeff_zero, map_zero]
  map_add' f g := by
    ext m
    simp only [embedXFun, HahnSeries.coeff_add, map_add]

@[simp]
theorem coeff_embedX (f : LaurentSeries ℚ) (m : ℤ) :
    (embedX f).coeff m = HahnSeries.C (f.coeff m) :=
  rfl

theorem embedX_injective : Function.Injective embedX := by
  intro f g hfg
  ext m
  have hm := congrArg (fun s : DoubleLaurentSeries ↦ (s.coeff m).coeff 0) hfg
  simp only [coeff_embedX, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hm
  exact hm

/-- The monomial `x^k λ^ℓ` in `ℚ((λ))((x))`. -/
noncomputable def monomialKL (k ℓ : ℤ) : DoubleLaurentSeries :=
  HahnSeries.single k (HahnSeries.single ℓ 1)

/-- Definitional unfolding of `monomialKL`. -/
theorem monomialKL_def (k ℓ : ℤ) :
    monomialKL k ℓ = HahnSeries.single k (HahnSeries.single ℓ 1) :=
  rfl

theorem monomialKL_zero_zero : monomialKL 0 0 = 1 := rfl

@[simp]
theorem monomialKL_zero_left (ℓ : ℤ) :
    monomialKL 0 ℓ = HahnSeries.C (HahnSeries.single ℓ 1) :=
  rfl

@[simp]
theorem monomialKL_zero_right (k : ℤ) :
    monomialKL k 0 = embedX (HahnSeries.single k 1) := by
  ext m ℓ
  by_cases hm : m = k
  · subst hm
    by_cases hℓ : ℓ = 0
    · subst hℓ
      simp [monomialKL, HahnSeries.C]
    · simp [monomialKL, HahnSeries.C, hℓ]
  · simp [monomialKL, HahnSeries.C, hm]

theorem monomialKL_mul (k₁ ℓ₁ k₂ ℓ₂ : ℤ) :
    monomialKL k₁ ℓ₁ * monomialKL k₂ ℓ₂ = monomialKL (k₁ + k₂) (ℓ₁ + ℓ₂) := by
  simp only [monomialKL, HahnSeries.single_mul_single, one_mul]

theorem monomialKL_pow (k ℓ : ℤ) (n : ℕ) :
    monomialKL k ℓ ^ n = monomialKL ((n : ℤ) * k) ((n : ℤ) * ℓ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, monomialKL_mul]
    push_cast
    ring_nf

theorem monomialKL_mul_inv (k ℓ : ℤ) :
    monomialKL k ℓ * monomialKL (-k) (-ℓ) = 1 := by
  rw [monomialKL_mul]
  simp

theorem monomialKL_ne_zero (k ℓ : ℤ) : monomialKL k ℓ ≠ 0 :=
  HahnSeries.single_ne_zero (HahnSeries.single_ne_zero one_ne_zero)

theorem inv_monomialKL (k ℓ : ℤ) : (monomialKL k ℓ)⁻¹ = monomialKL (-k) (-ℓ) :=
  inv_eq_of_mul_eq_one_right (monomialKL_mul_inv k ℓ)

/-- Definition 2.1: the constant term operator
`CT_λ : ℚ((λ))((x)) → ℚ((x))` extracting the `λ^0`-coefficient of each `x^m`-coefficient. -/
noncomputable def constTermLambda (f : DoubleLaurentSeries) : LaurentSeries ℚ where
  coeff m := (f.coeff m).coeff 0
  isPWO_support' := f.isPWO_support.mono fun m hm ↦ by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hm ⊢
    intro h0
    simp [h0] at hm

@[simp]
theorem coeff_constTermLambda (f : DoubleLaurentSeries) (m : ℤ) :
    (constTermLambda f).coeff m = (f.coeff m).coeff 0 :=
  rfl

@[simp]
theorem constTermLambda_zero : constTermLambda 0 = 0 := by
  ext m; simp

@[simp]
theorem constTermLambda_add (f g : DoubleLaurentSeries) :
    constTermLambda (f + g) = constTermLambda f + constTermLambda g := by
  ext m; simp

@[simp]
theorem constTermLambda_neg (f : DoubleLaurentSeries) :
    constTermLambda (-f) = -constTermLambda f := by
  ext m; simp

@[simp]
theorem constTermLambda_sub (f g : DoubleLaurentSeries) :
    constTermLambda (f - g) = constTermLambda f - constTermLambda g := by
  ext m; simp

@[simp]
theorem constTermLambda_smul (q : ℚ) (f : DoubleLaurentSeries) :
    constTermLambda (q • f) = q • constTermLambda f := by
  ext m; simp

@[simp]
theorem constTermLambda_embedX (g : LaurentSeries ℚ) :
    constTermLambda (embedX g) = g := by
  ext m
  rw [coeff_constTermLambda, coeff_embedX, HahnSeries.C_apply, HahnSeries.coeff_single_same]

@[simp]
theorem constTermLambda_monomialKL (k ℓ : ℤ) :
    constTermLambda (monomialKL k ℓ) = if ℓ = 0 then HahnSeries.single k 1 else 0 := by
  ext m
  simp only [coeff_constTermLambda, monomialKL]
  by_cases hm : m = k
  · subst hm
    rw [HahnSeries.coeff_single_same]
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp
    · simp [hℓ, Ne.symm hℓ]
  · by_cases hℓ : ℓ = 0
    · subst hℓ; simp [hm]
    · simp [hm, hℓ]

/-- `CT_λ` is `ℚ((x))`-linear: `CT_λ (embedX g * f) = g * CT_λ f`. -/
theorem constTermLambda_embedX_mul (g : LaurentSeries ℚ) (f : DoubleLaurentSeries) :
    constTermLambda (embedX g * f) = g * constTermLambda f := by
  classical
  ext m
  rw [coeff_constTermLambda, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  have hmap :
      ((∑ ij ∈ Finset.antidiagonal (embedX g).isPWO_support f.isPWO_support m,
          (embedX g).coeff ij.1 * f.coeff ij.2).coeff 0) =
        ∑ ij ∈ Finset.antidiagonal (embedX g).isPWO_support f.isPWO_support m,
          g.coeff ij.1 * (constTermLambda f).coeff ij.2 := by
    rw [← HahnSeries.coeff.addMonoidHom_apply, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [HahnSeries.coeff.addMonoidHom_apply, coeff_embedX, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero, coeff_constTermLambda]
  rw [hmap]
  symm
  refine Finset.sum_subset (fun ij hij ↦ ?_) (fun ij hij hnot ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hij ⊢
    refine ⟨?_, ?_, hij.2.2⟩
    · simp only [HahnSeries.mem_support, coeff_embedX, HahnSeries.C_apply] at hij ⊢
      intro h0
      apply hij.1
      have hc := congrArg (fun s : LaurentSeries ℚ ↦ s.coeff 0) h0
      simpa using hc
    · simp only [HahnSeries.mem_support, coeff_constTermLambda] at hij ⊢
      intro h0
      apply hij.2.1
      simp [h0]
  · rw [Finset.mem_antidiagonal] at hij hnot
    by_cases hg : g.coeff ij.1 = 0
    · simp [hg]
    · by_cases hf : (constTermLambda f).coeff ij.2 = 0
      · rw [hf, mul_zero]
      · exfalso
        exact hnot ⟨hg, hf, hij.2.2⟩

/-! ### Small and Large Monomials in `ℚ((λ))((x))` -/

/-- A monomial `M = x^k λ^ℓ ≠ 1` in `ℚ((λ))((x))` is *small* (`M < 1`) if `k > 0`, or
`k = 0` and `ℓ > 0`. -/
def IsSmallMonomial (k ℓ : ℤ) : Prop :=
  0 < k ∨ (k = 0 ∧ 0 < ℓ)

instance instDecidableIsSmallMonomial (k ℓ : ℤ) : Decidable (IsSmallMonomial k ℓ) :=
  inferInstanceAs (Decidable (0 < k ∨ (k = 0 ∧ 0 < ℓ)))

/-- A monomial `M = x^k λ^ℓ ≠ 1` in `ℚ((λ))((x))` is *large* (`M > 1`) if `k < 0`, or
`k = 0` and `ℓ < 0`. -/
def IsLargeMonomial (k ℓ : ℤ) : Prop :=
  k < 0 ∨ (k = 0 ∧ ℓ < 0)

instance instDecidableIsLargeMonomial (k ℓ : ℤ) : Decidable (IsLargeMonomial k ℓ) :=
  inferInstanceAs (Decidable (k < 0 ∨ (k = 0 ∧ ℓ < 0)))

theorem isSmallMonomial_iff_isLargeMonomial_neg (k ℓ : ℤ) :
    IsSmallMonomial k ℓ ↔ IsLargeMonomial (-k) (-ℓ) := by
  simp only [IsSmallMonomial, IsLargeMonomial]
  omega

theorem isSmallMonomial_or_isLargeMonomial_of_ne_zero {k ℓ : ℤ} (h : (k, ℓ) ≠ (0, 0)) :
    IsSmallMonomial k ℓ ∨ IsLargeMonomial k ℓ := by
  simp only [IsSmallMonomial, IsLargeMonomial]
  have : k ≠ 0 ∨ ℓ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (Prod.ext hcon.1 hcon.2)
  omega

theorem not_isSmallMonomial_and_isLargeMonomial (k ℓ : ℤ) :
    ¬ (IsSmallMonomial k ℓ ∧ IsLargeMonomial k ℓ) := by
  simp only [IsSmallMonomial, IsLargeMonomial]
  omega

/-- Explicit geometric series `∑_{n ≥ 0} (x^k λ^ℓ)^n` in `ℚ((λ))((x))` for a small monomial
`x^k λ^ℓ` (`0 < k`, or `k = 0` and `0 < ℓ`). -/
noncomputable def geomSeriesSmall (k ℓ : ℤ) : DoubleLaurentSeries :=
  HahnSeries.ofSuppBddBelow
    (fun m : ℤ ↦
      if hk : 0 < k then
        if 0 ≤ m ∧ k ∣ m then HahnSeries.single ((m / k) * ℓ) 1 else 0
      else if hk0 : k = 0 ∧ 0 < ℓ then
        if m = 0 then
          HahnSeries.ofSuppBddBelow
            (fun j : ℤ ↦ if 0 ≤ j ∧ ℓ ∣ j then (1 : ℚ) else 0)
            ⟨0, fun j hj ↦ by
              simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
              exact hj.1.1⟩
        else 0
      else 0)
    ⟨0, fun m hm ↦ by
      simp only [Function.mem_support, ne_eq] at hm
      split_ifs at hm with hk1 hmk hk0 hm0
      · exact hmk.1
      · exact absurd rfl hm
      · omega
      · exact absurd rfl hm
      · exact absurd rfl hm⟩

/-- Coefficient of `x^m` in `geomSeriesSmall k ℓ` when `0 < k`. -/
theorem coeff_geomSeriesSmall_of_pos {k ℓ : ℤ} (hk : 0 < k) (m : ℤ) :
    (geomSeriesSmall k ℓ).coeff m =
      if 0 ≤ m ∧ k ∣ m then HahnSeries.single ((m / k) * ℓ) 1 else 0 := by
  simp only [geomSeriesSmall, HahnSeries.ofSuppBddBelow_coeff, hk, ↓reduceDIte]

/-- Coefficient of `x^m λ^j` in `geomSeriesSmall 0 ℓ` when `0 < ℓ`. -/
theorem coeff_geomSeriesSmall_of_zero {ℓ : ℤ} (hℓ : 0 < ℓ) (m j : ℤ) :
    ((geomSeriesSmall 0 ℓ).coeff m).coeff j =
      if m = 0 ∧ 0 ≤ j ∧ ℓ ∣ j then 1 else 0 := by
  simp only [geomSeriesSmall, HahnSeries.ofSuppBddBelow_coeff, lt_irrefl, ↓reduceDIte, hℓ, true_and]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, true_and]
    exact HahnSeries.ofSuppBddBelow_coeff _ _ j
  · simp [hm]

/-- Series expansion of `(1 - x^k λ^ℓ)⁻¹` in `ℚ((λ))((x))` when `M = x^k λ^ℓ` is small:
`(1 - M)⁻¹ = geomSeriesSmall k ℓ = ∑_{n ≥ 0} M^n`. -/
theorem inv_one_sub_monomialKL_of_small {k ℓ : ℤ} (h : IsSmallMonomial k ℓ) :
    (1 - monomialKL k ℓ)⁻¹ = geomSeriesSmall k ℓ := by
  apply inv_eq_of_mul_eq_one_right
  ext m j
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_one]
  by_cases hk : 0 < k
  · rw [monomialKL, HahnSeries.coeff_single_mul, coeff_geomSeriesSmall_of_pos hk,
      coeff_geomSeriesSmall_of_pos hk]
    by_cases hm0 : m = 0
    · subst hm0
      have hnk0 : ¬ k ≤ 0 := by omega
      simp [hnk0]
    · simp only [hm0, ↓reduceIte, HahnSeries.coeff_zero]
      by_cases hmk : 0 ≤ m ∧ k ∣ m
      · have hq1 : ∀ q : ℤ, m = k * q → 1 ≤ q := by
          intro q hq
          by_contra hq0
          push Not at hq0
          have : k * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
        have hkm : k ≤ m := by
          obtain ⟨q, hq⟩ := hmk.2
          have := hq1 q hq
          nlinarith
        have hmk' : 0 ≤ m - k ∧ k ∣ m - k :=
          ⟨by omega, dvd_sub hmk.2 (dvd_refl k)⟩
        have hdiv : ℓ + ((m - k) / k) * ℓ = (m / k) * ℓ := by
          obtain ⟨q, hq⟩ := hmk.2
          have hd1 : m / k = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
          have hd2 : (m - k) / k = q - 1 := by
            have : m - k = k * (q - 1) := by linarith
            rw [this, Int.mul_ediv_cancel_left _ (by omega)]
          rw [hd1, hd2]
          ring
        simp only [hmk, hmk', and_self, ↓reduceIte, HahnSeries.single_mul_single, one_mul, hdiv,
          sub_self, HahnSeries.coeff_zero]
      · have hmk' : ¬ (0 ≤ m - k ∧ k ∣ m - k) := by
          rintro ⟨_, ⟨q, hq⟩⟩
          apply hmk
          exact ⟨by omega, ⟨q + 1, by linarith⟩⟩
        by_cases h1 : 0 ≤ m ∧ k ∣ m
        · exact absurd h1 hmk
        · have hnk : ¬ (k ≤ m ∧ k ∣ m) := fun h ↦ hmk ⟨by omega, h.2⟩
          simp [h1, hnk]
  · have hk0 : k = 0 ∧ 0 < ℓ := by
      rcases h with hk' | h'
      · exact absurd hk' hk
      · exact h'
    obtain ⟨rfl, hℓ⟩ := hk0
    rw [monomialKL, HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_sub,
      HahnSeries.coeff_single_mul, coeff_geomSeriesSmall_of_zero hℓ,
      coeff_geomSeriesSmall_of_zero hℓ]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, HahnSeries.coeff_one, true_and]
      by_cases hj0 : j = 0
      · subst hj0
        simp [hℓ]
      · simp only [hj0, ↓reduceIte]
        by_cases hjℓ : 0 ≤ j ∧ ℓ ∣ j
        · have hjℓ' : 0 ≤ j - ℓ ∧ ℓ ∣ j - ℓ := by
            obtain ⟨q, hq⟩ := hjℓ.2
            have hq1 : 1 ≤ q := by
              by_contra hq0
              push Not at hq0
              have : ℓ * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
              omega
            exact ⟨by nlinarith, dvd_sub hjℓ.2 (dvd_refl ℓ)⟩
          simp only [hjℓ, hjℓ', and_self, ↓reduceIte]
          ring
        · have hjℓ' : ¬ (0 ≤ j - ℓ ∧ ℓ ∣ j - ℓ) := by
            rintro ⟨_, ⟨q, hq⟩⟩
            apply hjℓ
            exact ⟨by omega, ⟨q + 1, by linarith⟩⟩
          simp only [hjℓ, hjℓ', ↓reduceIte]
          ring
    · simp [hm0]

/-- Dual series expansion of `(1 - x^k λ^ℓ)⁻¹` in `ℚ((λ))((x))` when `M = x^k λ^ℓ` is large:
`(1 - M)⁻¹ = -M⁻¹ (1 - M⁻¹)⁻¹ = -x^(-k) λ^(-ℓ) * geomSeriesSmall (-k) (-ℓ)`. -/
theorem inv_one_sub_monomialKL_of_large {k ℓ : ℤ} (h : IsLargeMonomial k ℓ) :
    (1 - monomialKL k ℓ)⁻¹ =
      -monomialKL (-k) (-ℓ) * geomSeriesSmall (-k) (-ℓ) := by
  have hfactor :
      1 - monomialKL k ℓ = -monomialKL k ℓ * (1 - monomialKL (-k) (-ℓ)) := by
    calc
      1 - monomialKL k ℓ = 1 - monomialKL k ℓ * monomialKL (-k) (-ℓ) +
          monomialKL k ℓ * monomialKL (-k) (-ℓ) - monomialKL k ℓ := by ring
      _ = -monomialKL k ℓ + monomialKL k ℓ * monomialKL (-k) (-ℓ) := by
            rw [monomialKL_mul_inv]; ring
      _ = -monomialKL k ℓ * (1 - monomialKL (-k) (-ℓ)) := by ring
  have hsmall : IsSmallMonomial (-k) (-ℓ) := by
    rw [isSmallMonomial_iff_isLargeMonomial_neg, neg_neg, neg_neg]
    exact h
  rw [hfactor, mul_inv, inv_one_sub_monomialKL_of_small hsmall, inv_neg, inv_monomialKL, neg_mul]

/-! ### Constant-Term Representation of `RGF_p(x)` (Equation 2) -/

/-- Equation (2): for `p : ℕ` and positive generators `a : Fin k → ℕ`,
`RGF_p(x) = CT_λ ((1 - x λ^(-p))⁻¹ * ∏ i, (1 - λ^{a i})⁻¹)` in `ℚ((x))`. -/
theorem rgf_eq_constTermLambda {p k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) :
    HahnSeries.ofPowerSeries ℤ ℚ (rgf p a) =
      constTermLambda
        ((1 - monomialKL 1 (-(p : ℤ)))⁻¹ *
          ∏ i : Fin k, (1 - monomialKL 0 (a i : ℤ))⁻¹) := by
  have hprod_lam :
      (∏ i : Fin k, (1 - monomialKL 0 (a i : ℤ))⁻¹) =
        HahnSeries.C (HahnSeries.ofPowerSeries ℤ ℚ (rgf 1 a)) := by
    have hprod_mul :
        (∏ i : Fin k, (1 - monomialKL 0 (a i : ℤ))) *
          HahnSeries.C (HahnSeries.ofPowerSeries ℤ ℚ (rgf 1 a)) = 1 := by
      have h1 :
          (∏ i : Fin k, (1 - monomialKL 0 (a i : ℤ))) =
            HahnSeries.C
              (HahnSeries.ofPowerSeries ℤ ℚ
                (∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a i))) := by
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsp : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ a i =
            HahnSeries.single (a i : ℤ) 1 := by
          rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
        rw [map_sub, map_sub, map_one, map_one, map_pow, ← map_pow, map_pow,
          HahnSeries.ofPowerSeries_X, monomialKL_zero_left, hsp]
      rw [h1, ← map_mul, ← map_mul, prod_one_sub_X_pow_mul_rgf_one ha, map_one, map_one]
    have hprod_eq :
        (∏ i : Fin k, (1 - monomialKL 0 (a i : ℤ)))⁻¹ =
          HahnSeries.C (HahnSeries.ofPowerSeries ℤ ℚ (rgf 1 a)) :=
      inv_eq_of_mul_eq_one_right hprod_mul
    rw [← Finset.prod_inv_distrib] at hprod_eq
    exact hprod_eq
  let geomP : DoubleLaurentSeries :=
    HahnSeries.ofSuppBddBelow
      (fun m : ℤ ↦ if 0 ≤ m then HahnSeries.single (m * -(p : ℤ)) (1 : ℚ) else 0)
      ⟨0, fun m hm ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
        exact hm.1⟩
  have hgeomP_coeff (m : ℤ) :
      geomP.coeff m = if 0 ≤ m then HahnSeries.single (m * -(p : ℤ)) (1 : ℚ) else 0 :=
    HahnSeries.ofSuppBddBelow_coeff _ _ _
  have hgeom_x : (1 - monomialKL 1 (-(p : ℤ)))⁻¹ = geomP := by
    apply inv_eq_of_mul_eq_one_right
    ext m j
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_one, monomialKL,
      HahnSeries.coeff_single_mul]
    by_cases hm0 : m = 0
    · subst hm0
      simp [hgeomP_coeff]
    · simp only [hm0, ↓reduceIte, HahnSeries.coeff_zero]
      by_cases hm_pos : 0 < m
      · have hm0' : 0 ≤ m := by omega
        have hm1 : 0 ≤ m - 1 := by omega
        have hexp : -(p : ℤ) + (m - 1) * -(p : ℤ) = m * -(p : ℤ) := by ring
        simp only [hgeomP_coeff, hm0', hm1, ↓reduceIte, HahnSeries.single_mul_single, one_mul,
          hexp, sub_self, HahnSeries.coeff_zero]
      · have hnm : ¬ 0 ≤ m := by omega
        have h1m : ¬ 1 ≤ m := by omega
        simp [hgeomP_coeff, hnm, h1m]
  rw [hprod_lam, hgeom_x]
  classical
  ext m
  rw [coeff_constTermLambda, HahnSeries.coeff_mul]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_rgf]
    rw [← HahnSeries.coeff.addMonoidHom_apply, map_sum]
    by_cases hn_mem :
        ((n : ℤ), (0 : ℤ)) ∈
          Finset.antidiagonal geomP.isPWO_support
            (HahnSeries.C (HahnSeries.ofPowerSeries ℤ ℚ (rgf 1 a))).isPWO_support (n : ℤ)
    · rw [Finset.sum_eq_single ((n : ℤ), (0 : ℤ))]
      · have hexp : (0 : ℤ) - (n : ℤ) * -(p : ℤ) = ((p * n : ℕ) : ℤ) := by
          push_cast; ring
        simp only [HahnSeries.coeff.addMonoidHom_apply, hgeomP_coeff, Int.natCast_nonneg,
          ↓reduceIte, HahnSeries.coeff_single_mul, hexp, one_mul, HahnSeries.C_apply,
          HahnSeries.coeff_single_same, HahnSeries.ofPowerSeries_apply_coeff, coeff_rgf]
      · intro uv huv huv0
        rw [Finset.mem_antidiagonal] at huv
        have hv0 : uv.2 ≠ 0 := fun h ↦ huv0 (Prod.ext (by omega) h)
        simp [HahnSeries.C, hv0]
      · intro hnot
        exact absurd hn_mem hnot
    · rw [Finset.mem_antidiagonal] at hn_mem
      have hzero : PowerSeries.coeff (p * n) (rgf 1 a) = 0 := by
        by_contra hne
        apply hn_mem
        refine ⟨?_, ?_, add_zero _⟩
        · simp only [HahnSeries.mem_support, hgeomP_coeff, Int.natCast_nonneg, ↓reduceIte]
          exact HahnSeries.single_ne_zero one_ne_zero
        · simp only [HahnSeries.mem_support, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          intro h0
          have hc := congrArg (fun s : LaurentSeries ℚ ↦ s.coeff ((p * n : ℕ) : ℤ)) h0
          rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at hc
          exact hne hc
      rw [coeff_rgf, one_mul] at hzero
      have hden0 : denumerant a (p * n) = 0 := Nat.cast_eq_zero.mp hzero
      rw [hden0, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro uv huv
      rw [Finset.mem_antidiagonal] at huv
      by_cases hv0 : uv.2 = 0
      · have hu_eq : uv.1 = (n : ℤ) := by omega
        exfalso
        exact hn_mem ⟨hu_eq ▸ huv.1, hv0 ▸ huv.2.1, add_zero _⟩
      · simp [HahnSeries.C, hv0]
  | negSucc n =>
    have hneg_coeff : (HahnSeries.ofPowerSeries ℤ ℚ (rgf p a)).coeff (Int.negSucc n) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨m, _, hm⟩
      simp at hm
    rw [hneg_coeff, ← HahnSeries.coeff.addMonoidHom_apply, map_sum]
    symm
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv0 : uv.2 = 0
    · have hu_neg : ¬ 0 ≤ uv.1 := by omega
      simp [hgeomP_coeff, hv0, hu_neg]
    · simp [HahnSeries.C, hv0]

end Papers.arxiv_2312_10889
