module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Real `1`-Periodic Trigonometric Polynomials and the Dyadic Cosine Polynomial

This module formalizes the real `1`-periodic trigonometric polynomial predicate `IsRealTrigPoly`
and the explicit Section 4 dyadic cosine polynomial `dyadicCosinePoly` for Christoph Aistleitner,
Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law of the iterated logarithm
for lacunary systems* (`arXiv:2310.20257`, `LiL_Lacunary.tex`).

## Main declarations

* `Papers.arxiv_2310_20257.IsRealTrigPoly`: predicate that `f : ℝ → ℝ` has a finite harmonic
  expansion `f x = a₀ + ∑ j ∈ Finset.Icc 1 D, (a j * cos(2π j x) + b j * sin(2π j x))`, with
  `Papers.arxiv_2310_20257.isRealTrigPoly_def`, `Papers.arxiv_2310_20257.isRealTrigPoly_iff`,
  and
  `Papers.arxiv_2310_20257.isRealTrigPoly_iff_exists_range`.
* `Papers.arxiv_2310_20257.isRealTrigPoly_iff_mem_span_fourier`,
  `Papers.arxiv_2310_20257.isRealTrigPoly_iff_re_mem_span_fourier`: canonical equivalence with
  the
  `ℂ`-linear span of `AddCircle (1 : ℝ)` Fourier characters `fourier n`.
* Closure, periodicity, regularity, integrability, mean-zero characterization, and witnesses:
  `Papers.arxiv_2310_20257.IsRealTrigPoly.const`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.zero`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.cos_nat_mul`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.sin_nat_mul`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.cos_int_mul`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.sin_int_mul`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.add`, `Papers.arxiv_2310_20257.IsRealTrigPoly.neg`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.sub`, `Papers.arxiv_2310_20257.IsRealTrigPoly.smul`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.sum`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.periodic`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.continuous`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.exists_abs_le`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.exists_lipschitzWith`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.integrableOn_Icc`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.memLp_two_Icc`,
  `Papers.arxiv_2310_20257.IsRealTrigPoly.memLp_two_unitInterval`,
  `Papers.arxiv_2310_20257.intervalIntegral_trigPoly_eq_const`,
  `Papers.arxiv_2310_20257.integral_Icc_trigPoly_eq_const`,
  `Papers.arxiv_2310_20257.integral_Icc_trigPoly_eq_zero_iff`,
  `Papers.arxiv_2310_20257.intervalIntegral_trigPoly_eq_zero_iff`,
  `Papers.arxiv_2310_20257.isRealTrigPoly_and_integral_Icc_eq_zero_iff`,
  `Papers.arxiv_2310_20257.isRealTrigPoly_cos_two_pi`,
  `Papers.arxiv_2310_20257.integral_Icc_cos_two_pi`,
  `Papers.arxiv_2310_20257.eLpNorm_two_cos_two_pi_toReal`,
  `Papers.arxiv_2310_20257.not_isRealTrigPoly_id`.
* `Papers.arxiv_2310_20257.dyadicCosinePoly`: explicit Section 4 polynomial
  `f(x) = ∑_{j=0}^{d-1} cos(2π 2^j x)`, its zero-mean identities, exact `L²(0, 1)` norm `√d / √2`
  (`Papers.arxiv_2310_20257.integral_Icc_sq_dyadicCosinePoly`,
  `Papers.arxiv_2310_20257.eLpNorm_two_dyadicCosinePoly_toReal`,
  `Papers.arxiv_2310_20257.eLpNorm_two_unitInterval_dyadicCosinePoly_toReal`), and explicit
  Lipschitz bound `2π 2^d` (`Papers.arxiv_2310_20257.abs_dyadicCosinePoly_sub_le`,
  `Papers.arxiv_2310_20257.lipschitzWith_dyadicCosinePoly`).

## Source correspondence

* `LiL_Lacunary.tex`:
  - Section 1 (`\label{f_equ}`, `\label{th1}`): `Papers.arxiv_2310_20257.IsRealTrigPoly`,
    `Papers.arxiv_2310_20257.integral_Icc_trigPoly_eq_zero_iff`,
    `Papers.arxiv_2310_20257.isRealTrigPoly_and_integral_Icc_eq_zero_iff`.
  - Section 4 (`\label{sec_LIL}`, `\label{2-norm}`): `Papers.arxiv_2310_20257.dyadicCosinePoly`,
    `Papers.arxiv_2310_20257.integral_Icc_dyadicCosinePoly`,
    `Papers.arxiv_2310_20257.integral_Icc_sq_dyadicCosinePoly`,
    `Papers.arxiv_2310_20257.eLpNorm_two_dyadicCosinePoly_toReal`,
    `Papers.arxiv_2310_20257.abs_dyadicCosinePoly_sub_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2310_20257

/-! ### 1. Real `1`-Periodic Trigonometric Polynomials -/

/-- A real-valued function `f : ℝ → ℝ` is a real `1`-periodic trigonometric polynomial if there
exist a degree bound `D : ℕ`, a constant term `a₀ : ℝ`, and real cosine and sine coefficients
`a b : ℕ → ℝ` such that
`f x = a₀ + ∑ j ∈ Finset.Icc 1 D, (a j * cos(2π j x) + b j * sin(2π j x))` for every `x : ℝ`. -/
def IsRealTrigPoly (f : ℝ → ℝ) : Prop :=
  ∃ (D : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ), ∀ x : ℝ,
    f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x))

/-- Definitional equality for `IsRealTrigPoly`. -/
theorem isRealTrigPoly_def (f : ℝ → ℝ) :
    IsRealTrigPoly f =
      ∃ (D : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ), ∀ x : ℝ,
        f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
          (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
           b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
  rfl

/-- Unfolding equivalence for `IsRealTrigPoly`. -/
theorem isRealTrigPoly_iff {f : ℝ → ℝ} :
    IsRealTrigPoly f ↔
      ∃ (D : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ), ∀ x : ℝ,
        f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
          (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
           b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
  rfl

/-- Pointwise congruence preserves `IsRealTrigPoly`. -/
theorem IsRealTrigPoly.congr {f g : ℝ → ℝ} (hf : IsRealTrigPoly f) (hfg : ∀ x, f x = g x) :
    IsRealTrigPoly g := by
  obtain ⟨D, a₀, a, b, h⟩ := hf
  exact ⟨D, a₀, a, b, fun x ↦ (hfg x).symm.trans (h x)⟩

private lemma sum_Icc_one_eq_sum_range_succ (D : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 D, g j = ∑ j ∈ Finset.range D, g (j + 1) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_range_succ, ih]

/-- Equivalent `Finset.range (D + 1)` characterization of `IsRealTrigPoly`, absorbing the constant
mode into index `j = 0`. -/
theorem isRealTrigPoly_iff_exists_range {f : ℝ → ℝ} :
    IsRealTrigPoly f ↔
      ∃ (D : ℕ) (a b : ℕ → ℝ), ∀ x : ℝ,
        f x = ∑ j ∈ Finset.range (D + 1),
          (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
           b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
  constructor
  · rintro ⟨D, a₀, a, b, hf⟩
    refine ⟨D, fun j ↦ if j = 0 then a₀ else a j, b, fun x ↦ ?_⟩
    rw [hf x, sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ']
    simp [add_comm]
  · rintro ⟨D, a, b, hf⟩
    refine ⟨D, a 0, a, b, fun x ↦ ?_⟩
    rw [hf x, Finset.sum_range_succ', sum_Icc_one_eq_sum_range_succ]
    simp [add_comm]

/-! ### 2. Algebraic Closure Rules for `IsRealTrigPoly` -/

/-- Every constant real function is a real `1`-periodic trigonometric polynomial. -/
@[simp]
theorem IsRealTrigPoly.const (c : ℝ) : IsRealTrigPoly (fun _ : ℝ ↦ c) :=
  ⟨0, c, 0, 0, fun _ ↦ by simp⟩

/-- The identically zero function `0 : ℝ → ℝ` is a real `1`-periodic trigonometric polynomial. -/
@[simp]
theorem IsRealTrigPoly.zero : IsRealTrigPoly (0 : ℝ → ℝ) :=
  IsRealTrigPoly.const 0

/-- For every natural frequency `m : ℕ`, `x ↦ cos(2π m x)` is a real trigonometric polynomial. -/
theorem IsRealTrigPoly.cos_nat_mul (m : ℕ) :
    IsRealTrigPoly (fun x : ℝ ↦ Real.cos (2 * Real.pi * (m : ℝ) * x)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · refine ⟨m, 0, fun j ↦ if j = m then 1 else 0, 0, fun x ↦ ?_⟩
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm, le_rfl⟩
    rw [zero_add, Finset.sum_eq_single m (fun _ _ hjm ↦ by simp [hjm]) (fun h ↦ absurd hm_mem h)]
    simp

/-- For every natural frequency `m : ℕ`, `x ↦ sin(2π m x)` is a real trigonometric polynomial. -/
theorem IsRealTrigPoly.sin_nat_mul (m : ℕ) :
    IsRealTrigPoly (fun x : ℝ ↦ Real.sin (2 * Real.pi * (m : ℝ) * x)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · refine ⟨m, 0, 0, fun j ↦ if j = m then 1 else 0, fun x ↦ ?_⟩
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm, le_rfl⟩
    rw [zero_add, Finset.sum_eq_single m (fun _ _ hjm ↦ by simp [hjm]) (fun h ↦ absurd hm_mem h)]
    simp

private lemma sum_Icc_trig_extend {D D' : ℕ} (hD : D ≤ D') (a b : ℕ → ℝ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 D',
        ((if j ≤ D then a j else 0) * Real.cos (2 * Real.pi * (j : ℝ) * x) +
         (if j ≤ D then b j else 0) * Real.sin (2 * Real.pi * (j : ℝ) * x)) =
      ∑ j ∈ Finset.Icc 1 D,
        (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
         b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hD)]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Icc.mp hj).2]
  · intro j hjD' hjD
    have hnot : ¬ j ≤ D := fun hle ↦ hjD (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjD').1, hle⟩)
    simp [hnot]

/-- Real trigonometric polynomials are closed under pointwise addition. -/
theorem IsRealTrigPoly.add {f g : ℝ → ℝ} (hf : IsRealTrigPoly f) (hg : IsRealTrigPoly g) :
    IsRealTrigPoly (f + g) := by
  obtain ⟨D₁, a₀₁, a₁, b₁, hf₁⟩ := hf
  obtain ⟨D₂, a₀₂, a₂, b₂, hg₂⟩ := hg
  refine ⟨max D₁ D₂, a₀₁ + a₀₂,
    fun j ↦ (if j ≤ D₁ then a₁ j else 0) + (if j ≤ D₂ then a₂ j else 0),
    fun j ↦ (if j ≤ D₁ then b₁ j else 0) + (if j ≤ D₂ then b₂ j else 0), fun x ↦ ?_⟩
  rw [Pi.add_apply, hf₁ x, hg₂ x, ← sum_Icc_trig_extend (le_max_left D₁ D₂) a₁ b₁,
    ← sum_Icc_trig_extend (le_max_right D₁ D₂) a₂ b₂, add_add_add_comm, ← Finset.sum_add_distrib]
  exact congrArg (a₀₁ + a₀₂ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Real trigonometric polynomials are closed under real scalar multiplication `c • f`. -/
theorem IsRealTrigPoly.smul (c : ℝ) {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    IsRealTrigPoly (c • f) := by
  obtain ⟨D, a₀, a, b, h⟩ := hf
  refine ⟨D, c * a₀, fun j ↦ c * a j, fun j ↦ c * b j, fun x ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, h x, mul_add, Finset.mul_sum]
  exact congrArg (c * a₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Pointwise left multiplication `x ↦ c * f x` preserves `IsRealTrigPoly`. -/
theorem IsRealTrigPoly.const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    IsRealTrigPoly (fun x ↦ c * f x) :=
  hf.smul c

/-- Real trigonometric polynomials are closed under negation. -/
theorem IsRealTrigPoly.neg {f : ℝ → ℝ} (hf : IsRealTrigPoly f) : IsRealTrigPoly (-f) := by
  simpa using hf.smul (-1 : ℝ)

@[simp]
theorem isRealTrigPoly_neg_iff {f : ℝ → ℝ} : IsRealTrigPoly (-f) ↔ IsRealTrigPoly f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsRealTrigPoly.neg⟩

/-- Real trigonometric polynomials are closed under subtraction. -/
theorem IsRealTrigPoly.sub {f g : ℝ → ℝ} (hf : IsRealTrigPoly f) (hg : IsRealTrigPoly g) :
    IsRealTrigPoly (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Real trigonometric polynomials are closed under arbitrary finite sums in `ℝ → ℝ`. -/
theorem IsRealTrigPoly.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IsRealTrigPoly (g i)) : IsRealTrigPoly (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite sum form of `IsRealTrigPoly.sum`. -/
theorem IsRealTrigPoly.finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IsRealTrigPoly (g i)) : IsRealTrigPoly (fun x ↦ ∑ i ∈ s, g i x) :=
  (IsRealTrigPoly.sum s hg).congr fun x ↦ Finset.sum_apply x s g

/-- For every integer frequency `n : ℤ`, `x ↦ cos(2π n x)` is a real trigonometric polynomial. -/
theorem IsRealTrigPoly.cos_int_mul (n : ℤ) :
    IsRealTrigPoly (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x)) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact_mod_cast IsRealTrigPoly.cos_nat_mul n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    refine (IsRealTrigPoly.cos_nat_mul m).congr fun x ↦ ?_
    rw [← Real.cos_neg]; congr 1; push_cast; ring

/-- For every integer frequency `n : ℤ`, `x ↦ sin(2π n x)` is a real trigonometric polynomial. -/
theorem IsRealTrigPoly.sin_int_mul (n : ℤ) :
    IsRealTrigPoly (fun x : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact_mod_cast IsRealTrigPoly.sin_nat_mul n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    refine (IsRealTrigPoly.sin_nat_mul m).neg.congr fun x ↦ ?_
    rw [Pi.neg_apply, ← Real.sin_neg]; congr 1; push_cast; ring

/-- Dilation `x ↦ f (n * x)` by any natural integer `n : ℕ` preserves `IsRealTrigPoly`. -/
theorem IsRealTrigPoly.comp_nat_mul {f : ℝ → ℝ} (hf : IsRealTrigPoly f) (n : ℕ) :
    IsRealTrigPoly (fun x : ℝ ↦ f ((n : ℝ) * x)) := by
  obtain ⟨D, a₀, a, b, h⟩ := hf
  refine ((IsRealTrigPoly.const a₀).add
    (IsRealTrigPoly.finset_sum (Finset.Icc 1 D) fun j _ ↦
      ((IsRealTrigPoly.cos_nat_mul (j * n)).const_mul (a j)).add
      ((IsRealTrigPoly.sin_nat_mul (j * n)).const_mul (b j)))).congr fun x ↦ ?_
  rw [Pi.add_apply, h ((n : ℝ) * x)]
  refine congrArg (a₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
  dsimp only [Pi.add_apply]; push_cast; ring_nf

/-! ### 3. Canonical `AddCircle (1 : ℝ)` Fourier-Character Span Equivalence -/

private lemma fourier_unit_coe_apply (n : ℤ) (x : ℝ) :
    fourier (T := (1 : ℝ)) n (x : AddCircle (1 : ℝ)) =
      (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ) +
        (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ) * Complex.I := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [fourier_coe_apply, hexp, Complex.exp_mul_I]
  simp

private lemma isRealTrigPoly_re_im_of_mem_span_fourier {g : C(AddCircle (1 : ℝ), ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    IsRealTrigPoly (fun x : ℝ ↦ (g (x : AddCircle (1 : ℝ))).re) ∧
      IsRealTrigPoly (fun x : ℝ ↦ (g (x : AddCircle (1 : ℝ))).im) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, rfl⟩
    refine ⟨(IsRealTrigPoly.cos_int_mul n).congr fun x ↦ ?_,
      (IsRealTrigPoly.sin_int_mul n).congr fun x ↦ ?_⟩
    · simp only [fourier_unit_coe_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    · simp only [fourier_unit_coe_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  · exact ⟨IsRealTrigPoly.zero, IsRealTrigPoly.zero⟩
  · rintro _ _ _ _ ⟨hre₁, him₁⟩ ⟨hre₂, him₂⟩
    exact ⟨(hre₁.add hre₂).congr fun _ ↦ rfl, (him₁.add him₂).congr fun _ ↦ rfl⟩
  · rintro c _ _ ⟨hre, him⟩
    refine ⟨((hre.const_mul c.re).sub (him.const_mul c.im)).congr fun _ ↦ by simp [Complex.mul_re],
      ((him.const_mul c.re).add (hre.const_mul c.im)).congr fun _ ↦ by
        simp [Complex.mul_im, mul_comm (c.im)]⟩

private lemma exists_mem_span_fourier_eq_ofReal {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    ∃ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = (f x : ℂ) := by
  obtain ⟨D, a₀, a, b, hfx⟩ := hf
  let S := Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))
  have hmem : ∀ n : ℤ, fourier (T := (1 : ℝ)) n ∈ S := fun n ↦ Submodule.subset_span ⟨n, rfl⟩
  let cMode : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun j ↦
    (1 / 2 : ℂ) • fourier (T := (1 : ℝ)) (j : ℤ) +
      (1 / 2 : ℂ) • fourier (T := (1 : ℝ)) (-(j : ℤ))
  let sMode : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun j ↦
    (-Complex.I / 2 : ℂ) • fourier (T := (1 : ℝ)) (j : ℤ) +
      (Complex.I / 2 : ℂ) • fourier (T := (1 : ℝ)) (-(j : ℤ))
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    (a₀ : ℂ) • fourier (T := (1 : ℝ)) 0 +
      ∑ j ∈ Finset.Icc 1 D, ((a j : ℂ) • cMode j + (b j : ℂ) • sMode j)
  have hg_mem : g ∈ S := S.add_mem (S.smul_mem _ (hmem 0)) (S.sum_mem fun j _ ↦
    S.add_mem (S.smul_mem _ (S.add_mem (S.smul_mem _ (hmem j)) (S.smul_mem _ (hmem (-j)))))
      (S.smul_mem _ (S.add_mem (S.smul_mem _ (hmem j)) (S.smul_mem _ (hmem (-j))))))
  refine ⟨g, hg_mem, fun x ↦ ?_⟩
  have hcos (j : ℕ) : Real.cos (2 * Real.pi * -(j : ℝ) * x) =
      Real.cos (2 * Real.pi * (j : ℝ) * x) := by rw [← Real.cos_neg]; congr 1; ring
  have hsin (j : ℕ) : Real.sin (2 * Real.pi * -(j : ℝ) * x) =
      -Real.sin (2 * Real.pi * (j : ℝ) * x) := by rw [← Real.sin_neg]; congr 1; ring
  have hc_eval (j : ℕ) :
      cMode j (x : AddCircle (1 : ℝ)) = (Real.cos (2 * Real.pi * (j : ℝ) * x) : ℂ) := by
    simp only [cMode, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_unit_coe_apply, Int.cast_neg, Int.cast_natCast, hcos, hsin, Complex.ofReal_neg]
    ring
  have hs_eval (j : ℕ) :
      sMode j (x : AddCircle (1 : ℝ)) = (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ) := by
    simp only [sMode, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_unit_coe_apply, Int.cast_neg, Int.cast_natCast, hcos, hsin, Complex.ofReal_neg]
    linear_combination (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ) * (-Complex.I_sq)
  simp only [g, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, smul_eq_mul, fourier_zero, mul_one, hc_eval, hs_eval, hfx x]
  push_cast
  rfl

/-- Canonical `AddCircle (1 : ℝ)` bridge: `f : ℝ → ℝ` is a real `1`-periodic trigonometric
polynomial if and only if its complexification lifts to a continuous function in the `ℂ`-linear
span of the Fourier monomials `fourier n : C(AddCircle (1 : ℝ), ℂ)`. -/
theorem isRealTrigPoly_iff_mem_span_fourier {f : ℝ → ℝ} :
    IsRealTrigPoly f ↔
      ∃ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
        ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = (f x : ℂ) :=
  ⟨exists_mem_span_fourier_eq_ofReal, fun ⟨_, hg, hgf⟩ ↦
    (isRealTrigPoly_re_im_of_mem_span_fourier hg).1.congr fun x ↦ by rw [hgf x, Complex.ofReal_re]⟩

/-- Real-part `AddCircle (1 : ℝ)` Fourier span characterization: `f : ℝ → ℝ` is a real
`1`-periodic trigonometric polynomial if and only if `f x = (g (x : AddCircle (1 : ℝ))).re` for
some `g` in the `ℂ`-linear span of `fourier n`. -/
theorem isRealTrigPoly_iff_re_mem_span_fourier {f : ℝ → ℝ} :
    IsRealTrigPoly f ↔
      ∃ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
        ∀ x : ℝ, f x = (g (x : AddCircle (1 : ℝ))).re :=
  ⟨fun hf ↦ let ⟨g, hg, hgf⟩ := exists_mem_span_fourier_eq_ofReal hf
    ⟨g, hg, fun x ↦ by rw [hgf x, Complex.ofReal_re]⟩,
   fun ⟨_, hg, hgf⟩ ↦ (isRealTrigPoly_re_im_of_mem_span_fourier hg).1.congr fun x ↦ (hgf x).symm⟩

/-! ### 4. Periodicity, Continuity, Lipschitz Regularity, and `L²` Membership -/

/-- Every real trigonometric polynomial of period `1` satisfies `Function.Periodic f 1`. -/
theorem IsRealTrigPoly.periodic {f : ℝ → ℝ} (hf : IsRealTrigPoly f) : Function.Periodic f 1 := by
  obtain ⟨g, _, hgf⟩ := isRealTrigPoly_iff_re_mem_span_fourier.mp hf
  exact fun x ↦ by rw [hgf (x + 1), hgf x, AddCircle.coe_add_period]

/-- Integer shifts leave a real `1`-periodic trigonometric polynomial unchanged. -/
theorem IsRealTrigPoly.add_intCast {f : ℝ → ℝ} (hf : IsRealTrigPoly f) (x : ℝ) (z : ℤ) :
    f (x + (z : ℝ)) = f x := by
  simpa using hf.periodic.int_mul z x

/-- Natural-number shifts leave a real `1`-periodic trigonometric polynomial unchanged. -/
theorem IsRealTrigPoly.add_natCast {f : ℝ → ℝ} (hf : IsRealTrigPoly f) (x : ℝ) (n : ℕ) :
    f (x + (n : ℝ)) = f x := by
  simpa using hf.periodic.nat_mul n x

/-- A real `1`-periodic trigonometric polynomial depends only on the fractional part `Int.fract`.
-/
theorem IsRealTrigPoly.fract {f : ℝ → ℝ} (hf : IsRealTrigPoly f) (x : ℝ) :
    f (Int.fract x) = f x := by
  conv_rhs => rw [← Int.fract_add_floor x, hf.add_intCast (Int.fract x) ⌊x⌋]

/-- If `m ∣ n` with `m ≠ 0`, then `x ↦ f (n * x)` has period `1 / m`. -/
theorem IsRealTrigPoly.periodic_comp_nat_mul_of_dvd {f : ℝ → ℝ} (hf : IsRealTrigPoly f)
    {m n : ℕ} (hm : m ≠ 0) (hdvd : m ∣ n) :
    Function.Periodic (fun x : ℝ ↦ f ((n : ℝ) * x)) (1 / (m : ℝ)) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  intro x
  have hshift : ((m * q : ℕ) : ℝ) * (x + 1 / (m : ℝ)) = ((m * q : ℕ) : ℝ) * x + (q : ℝ) := by
    push_cast; field_simp
  dsimp only; rw [hshift]; exact hf.add_natCast _ q

/-- Every real trigonometric polynomial is continuous on `ℝ`. -/
theorem IsRealTrigPoly.continuous {f : ℝ → ℝ} (hf : IsRealTrigPoly f) : Continuous f := by
  obtain ⟨D, a₀, a, b, hfx⟩ := hf
  rw [funext hfx]; fun_prop

/-- Every real trigonometric polynomial is globally bounded on `ℝ`. -/
theorem IsRealTrigPoly.exists_abs_le {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B := by
  obtain ⟨D, a₀, a, b, hfx⟩ := hf
  refine ⟨|a₀| + ∑ j ∈ Finset.Icc 1 D, (|a j| + |b j|), by positivity, fun x ↦ ?_⟩
  rw [hfx x]
  refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_)) _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

/-- Every real trigonometric polynomial is globally Lipschitz on `ℝ`. -/
theorem IsRealTrigPoly.exists_lipschitzWith {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨D, a₀, a, b, hfx⟩ := hf
  let K : ℝ := ∑ j ∈ Finset.Icc 1 D, (|a j| + |b j|) * (2 * Real.pi * (j : ℝ))
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨Real.toNNReal K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal K hK, Real.dist_eq, Real.dist_eq, hfx x, hfx y, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have harg : |2 * Real.pi * (j : ℝ) * x - 2 * Real.pi * (j : ℝ) * y| =
      (2 * Real.pi * (j : ℝ)) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [show (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
        b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) -
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * y) +
        b j * Real.sin (2 * Real.pi * (j : ℝ) * y)) =
      a j * (Real.cos (2 * Real.pi * (j : ℝ) * x) - Real.cos (2 * Real.pi * (j : ℝ) * y)) +
      b j * (Real.sin (2 * Real.pi * (j : ℝ) * x) - Real.sin (2 * Real.pi * (j : ℝ) * y)) by ring]
  calc
    |a j * (Real.cos (2 * Real.pi * (j : ℝ) * x) - Real.cos (2 * Real.pi * (j : ℝ) * y)) +
        b j * (Real.sin (2 * Real.pi * (j : ℝ) * x) - Real.sin (2 * Real.pi * (j : ℝ) * y))|
        ≤ |a j| * |Real.cos (2 * Real.pi * (j : ℝ) * x) - Real.cos (2 * Real.pi * (j : ℝ) * y)| +
            |b j| *
              |Real.sin (2 * Real.pi * (j : ℝ) * x) - Real.sin (2 * Real.pi * (j : ℝ) * y)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ |a j| * ((2 * Real.pi * (j : ℝ)) * |x - y|) +
          |b j| * ((2 * Real.pi * (j : ℝ)) * |x - y|) := by
        gcongr
        · exact (Real.abs_cos_sub_cos_le _ _).trans_eq harg
        · exact (Real.abs_sin_sub_sin_le _ _).trans_eq harg
    _ = (|a j| + |b j|) * (2 * Real.pi * (j : ℝ)) * |x - y| := by ring

/-- Every real trigonometric polynomial is integrable on `Set.Icc (0 : ℝ) 1`. -/
theorem IsRealTrigPoly.integrableOn_Icc {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
  hf.continuous.integrableOn_Icc

/-- Every real trigonometric polynomial is interval-integrable on every interval `[a, b]`. -/
theorem IsRealTrigPoly.intervalIntegrable {f : ℝ → ℝ} (hf : IsRealTrigPoly f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.continuous.intervalIntegrable a b

/-- Every real trigonometric polynomial is interval-integrable on `[0, 1]`. -/
theorem IsRealTrigPoly.intervalIntegrable_zero_one {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable 0 1

/-- Every real trigonometric polynomial belongs to `L²(0, 1)` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsRealTrigPoly.memLp_two_Icc {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨B, _, hB⟩ := hf.exists_abs_le
  exact MemLp.of_bound hf.continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

/-- Every real trigonometric polynomial restricts to an `L²` function on `unitInterval`. -/
theorem IsRealTrigPoly.memLp_two_unitInterval {f : ℝ → ℝ} (hf : IsRealTrigPoly f) :
    MemLp (fun x : unitInterval ↦ f (x : ℝ)) 2 volume := by
  obtain ⟨B, _, hB⟩ := hf.exists_abs_le
  exact MemLp.of_bound (hf.continuous.comp continuous_subtype_val).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB (x : ℝ))

/-! ### 5. Trigonometric Mode Integrals, Mean-Zero Characterization, and Witnesses -/

private lemma integral_Icc_zero_one_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Single-mode cosine integral on `[0, 1]`, derived from `TauCeti.integral_cos_int_mul`. -/
private lemma intervalIntegral_cos_two_pi_int_mul (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x) = if n = 0 then 1 else 0 := by
  have hcomp := intervalIntegral.integral_comp_mul_right
    (f := fun θ : ℝ ↦ Real.cos (((2 * n : ℤ) : ℝ) * θ)) Real.pi_ne_zero (a := 0) (b := 1)
  have hfn : (fun x : ℝ ↦ Real.cos (((2 * n : ℤ) : ℝ) * (x * Real.pi))) =
      fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x) := by ext x; congr 1; push_cast; ring
  rw [← hfn, hcomp, zero_mul, one_mul, TauCeti.integral_cos_int_mul (2 * n)]
  split_ifs with h2n hn
  · simp [Real.pi_ne_zero]
  · omega
  · omega
  · simp

private lemma intervalIntegral_sin_two_pi_int_mul (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (n : ℝ) * x) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hc : 2 * Real.pi * (n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hcos : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_int_mul_two_pi n
    have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := (0 : ℝ))
      (b := (1 : ℝ)) hc
    rw [integral_sin, mul_zero, mul_one, hcos, Real.cos_zero, sub_self, smul_zero] at hcomp
    exact hcomp

private lemma eLpNorm_two_toReal_eq_sqrt_of_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) {v : ℝ} (hv : ∫ x, (g x) ^ 2 ∂μ = v) :
    (eLpNorm g 2 μ).toReal = Real.sqrt v := by
  have hsq : ((eLpNorm g 2 μ).toReal) ^ 2 = v := by
    rw [← Lp.norm_toLp g hg, hg.norm_toLp_sq, ← hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The interval integral over `[0, 1]` of a real trigonometric polynomial equals its constant
mode `a₀`. -/
theorem intervalIntegral_trigPoly_eq_const {f : ℝ → ℝ} {D : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x))) :
    ∫ x in (0 : ℝ)..1, f x = a₀ := by
  rw [funext hf, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsum : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : (j : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hc := intervalIntegral_cos_two_pi_int_mul (j : ℤ)
    have hs := intervalIntegral_sin_two_pi_int_mul (j : ℤ)
    simp only [Int.cast_natCast, hj0, ↓reduceIte] at hc hs
    rw [hc, hs, mul_zero, mul_zero, add_zero]
  simp [hsum]

/-- The integral over `Set.Icc (0 : ℝ) 1` of a real trigonometric polynomial equals its constant
mode `a₀`. -/
theorem integral_Icc_trigPoly_eq_const {f : ℝ → ℝ} {D : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x))) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x = a₀ := by
  rw [integral_Icc_zero_one_eq_intervalIntegral, intervalIntegral_trigPoly_eq_const hf]

/-- A real trigonometric polynomial in harmonic form has zero mean on `Set.Icc (0 : ℝ) 1` if and
only if its constant coefficient `a₀` vanishes. -/
theorem integral_Icc_trigPoly_eq_zero_iff {f : ℝ → ℝ} {D : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x))) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x = 0 ↔ a₀ = 0 := by
  rw [integral_Icc_trigPoly_eq_const hf]

/-- Interval-integral version of `integral_Icc_trigPoly_eq_zero_iff`. -/
theorem intervalIntegral_trigPoly_eq_zero_iff {f : ℝ → ℝ} {D : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x = a₀ + ∑ j ∈ Finset.Icc 1 D,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
       b j * Real.sin (2 * Real.pi * (j : ℝ) * x))) :
    ∫ x in (0 : ℝ)..1, f x = 0 ↔ a₀ = 0 := by
  rw [intervalIntegral_trigPoly_eq_const hf]

/-- A function `f : ℝ → ℝ` is a mean-zero real `1`-periodic trigonometric polynomial on `[0, 1]`
if and only if it admits a purely harmonic expansion without constant term. -/
theorem isRealTrigPoly_and_integral_Icc_eq_zero_iff {f : ℝ → ℝ} :
    (IsRealTrigPoly f ∧ ∫ x in Set.Icc (0 : ℝ) 1, f x = 0) ↔
      ∃ (D : ℕ) (a b : ℕ → ℝ), ∀ x : ℝ,
        f x = ∑ j ∈ Finset.Icc 1 D,
          (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
           b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
  constructor
  · rintro ⟨⟨D, a₀, a, b, hf⟩, hmean⟩
    have ha₀ : a₀ = 0 := (integral_Icc_trigPoly_eq_zero_iff hf).mp hmean
    exact ⟨D, a, b, fun x ↦ by simpa [ha₀] using hf x⟩
  · rintro ⟨D, a, b, hf⟩
    have hf₀ : ∀ x : ℝ, f x = 0 + ∑ j ∈ Finset.Icc 1 D,
        (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
         b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) := fun x ↦ by simpa using hf x
    exact ⟨⟨D, 0, a, b, hf₀⟩, integral_Icc_trigPoly_eq_const hf₀⟩

/-- Positive witness: `x ↦ cos(2π x)` is a real `1`-periodic trigonometric polynomial. -/
theorem isRealTrigPoly_cos_two_pi :
    IsRealTrigPoly (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) := by
  simpa using IsRealTrigPoly.cos_nat_mul 1

/-- The fundamental cosine mode `x ↦ cos(2π x)` has mean `0` on `Set.Icc (0 : ℝ) 1`. -/
theorem integral_Icc_cos_two_pi :
    ∫ x in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * x) = 0 := by
  rw [integral_Icc_zero_one_eq_intervalIntegral]
  simpa only [Int.cast_one, mul_one, one_ne_zero, ↓reduceIte] using
    intervalIntegral_cos_two_pi_int_mul 1

/-- Negative witness: the identity map `x ↦ x` on `ℝ` is not a real `1`-periodic trigonometric
polynomial because it fails `1`-periodicity. -/
theorem not_isRealTrigPoly_id : ¬ IsRealTrigPoly (fun x : ℝ ↦ x) := fun hf ↦ by
  have hper : (0 : ℝ) + 1 = 0 := hf.periodic 0
  linarith

/-! ### 6. Explicit Dyadic Cosine Polynomial `dyadicCosinePoly` and `L²(0, 1)` Norm -/

/-- The explicit dyadic cosine trigonometric polynomial
`dyadicCosinePoly d x = ∑_{j=0}^{d-1} cos(2π 2^j x)`. -/
noncomputable def dyadicCosinePoly (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x)

/-- Definitional unfolding of `dyadicCosinePoly`. -/
theorem dyadicCosinePoly_def (d : ℕ) (x : ℝ) :
    dyadicCosinePoly d x = ∑ j ∈ Finset.range d, Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) := by
  rfl

@[simp, grind =]
theorem dyadicCosinePoly_zero (x : ℝ) : dyadicCosinePoly 0 x = 0 := by
  simp [dyadicCosinePoly]

/-- At degree parameter `d = 1`, `dyadicCosinePoly 1 x = cos(2π x)`. -/
theorem dyadicCosinePoly_one (x : ℝ) :
    dyadicCosinePoly 1 x = Real.cos (2 * Real.pi * x) := by
  simp [dyadicCosinePoly]

/-- Step recurrence `dyadicCosinePoly (d + 1) x = dyadicCosinePoly d x + cos(2π 2^d x)`. -/
theorem dyadicCosinePoly_succ (d : ℕ) (x : ℝ) :
    dyadicCosinePoly (d + 1) x =
      dyadicCosinePoly d x + Real.cos (2 * Real.pi * (2 ^ d : ℝ) * x) := by
  simp [dyadicCosinePoly, Finset.sum_range_succ]

@[simp, grind =]
theorem dyadicCosinePoly_neg (d : ℕ) (x : ℝ) :
    dyadicCosinePoly d (-x) = dyadicCosinePoly d x := by
  simp only [dyadicCosinePoly, mul_neg, Real.cos_neg]

/-- For every `d : ℕ`, `dyadicCosinePoly d` is a real `1`-periodic trigonometric polynomial. -/
theorem isRealTrigPoly_dyadicCosinePoly (d : ℕ) : IsRealTrigPoly (dyadicCosinePoly d) :=
  (IsRealTrigPoly.finset_sum (Finset.range d) fun j _ ↦
    IsRealTrigPoly.cos_nat_mul (2 ^ j)).congr fun _ ↦ by simp [dyadicCosinePoly]

/-- For every `d : ℕ`, `dyadicCosinePoly d` is `1`-periodic. -/
theorem periodic_dyadicCosinePoly (d : ℕ) : Function.Periodic (dyadicCosinePoly d) 1 :=
  (isRealTrigPoly_dyadicCosinePoly d).periodic

/-- Integer shifts leave `dyadicCosinePoly d` invariant. -/
theorem dyadicCosinePoly_add_intCast (d : ℕ) (x : ℝ) (z : ℤ) :
    dyadicCosinePoly d (x + (z : ℝ)) = dyadicCosinePoly d x :=
  (isRealTrigPoly_dyadicCosinePoly d).add_intCast x z

/-- Natural-number shifts leave `dyadicCosinePoly d` invariant. -/
theorem dyadicCosinePoly_add_natCast (d : ℕ) (x : ℝ) (n : ℕ) :
    dyadicCosinePoly d (x + (n : ℝ)) = dyadicCosinePoly d x :=
  (isRealTrigPoly_dyadicCosinePoly d).add_natCast x n

/-- If `m ∣ n` with `m ≠ 0`, then `x ↦ dyadicCosinePoly d (n * x)` is `(1 / m)`-periodic. -/
theorem periodic_dyadicCosinePoly_comp_nat_mul_of_dvd (d : ℕ) {m n : ℕ}
    (hm : m ≠ 0) (hdvd : m ∣ n) :
    Function.Periodic (fun x : ℝ ↦ dyadicCosinePoly d ((n : ℝ) * x)) (1 / (m : ℝ)) :=
  (isRealTrigPoly_dyadicCosinePoly d).periodic_comp_nat_mul_of_dvd hm hdvd

/-- For every `d : ℕ`, `dyadicCosinePoly d` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dyadicCosinePoly (d : ℕ) : Continuous (dyadicCosinePoly d) :=
  (isRealTrigPoly_dyadicCosinePoly d).continuous

/-- Uniform pointwise bound `|dyadicCosinePoly d x| ≤ d` for all `d : ℕ` and `x : ℝ`. -/
theorem abs_dyadicCosinePoly_le (d : ℕ) (x : ℝ) : |dyadicCosinePoly d x| ≤ (d : ℝ) := by
  rw [dyadicCosinePoly_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans_eq (by simp))

/-- For every `d : ℕ`, `dyadicCosinePoly d` has zero interval integral over `[0, 1]`. -/
theorem intervalIntegral_dyadicCosinePoly (d : ℕ) :
    ∫ x in (0 : ℝ)..1, dyadicCosinePoly d x = 0 := by
  simp only [dyadicCosinePoly_def]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h := intervalIntegral_cos_two_pi_int_mul ((2 : ℤ) ^ j)
  have hne : ((2 : ℤ) ^ j) ≠ 0 := by positivity
  simpa only [hne, ↓reduceIte, Int.cast_pow, Int.cast_ofNat] using h

/-- For every `d : ℕ`, `dyadicCosinePoly d` has zero mean on `Set.Icc (0 : ℝ) 1`. -/
theorem integral_Icc_dyadicCosinePoly (d : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, dyadicCosinePoly d x = 0 := by
  rw [integral_Icc_zero_one_eq_intervalIntegral, intervalIntegral_dyadicCosinePoly]

/-- For every `d : ℕ`, `dyadicCosinePoly d` has zero integral on `unitInterval`. -/
theorem integral_unitInterval_dyadicCosinePoly (d : ℕ) :
    ∫ x : unitInterval, dyadicCosinePoly d (x : ℝ) = 0 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval, intervalIntegral_dyadicCosinePoly]

/-- For every `d : ℕ`, `dyadicCosinePoly d` is integrable on `Set.Icc (0 : ℝ) 1`. -/
theorem integrableOn_Icc_dyadicCosinePoly (d : ℕ) :
    IntegrableOn (dyadicCosinePoly d) (Set.Icc (0 : ℝ) 1) volume :=
  (isRealTrigPoly_dyadicCosinePoly d).integrableOn_Icc

/-- For every `d : ℕ`, `dyadicCosinePoly d` belongs to `L²` on `Set.Icc (0 : ℝ) 1`. -/
theorem memLp_two_dyadicCosinePoly (d : ℕ) :
    MemLp (dyadicCosinePoly d) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (isRealTrigPoly_dyadicCosinePoly d).memLp_two_Icc

/-- For every `d : ℕ`, `dyadicCosinePoly d` restricts to an `L²` function on `unitInterval`. -/
theorem memLp_two_unitInterval_dyadicCosinePoly (d : ℕ) :
    MemLp (fun x : unitInterval ↦ dyadicCosinePoly d (x : ℝ)) 2 volume :=
  (isRealTrigPoly_dyadicCosinePoly d).memLp_two_unitInterval

private lemma intervalIntegral_cos_dyadic_mul_cos_dyadic (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) *
          Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) = if j = k then 1 / 2 else 0 := by
  have hprod :
      (fun x : ℝ ↦ Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) *
          Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) =
        fun x : ℝ ↦ (1 / 2 : ℝ) *
          (Real.cos (2 * Real.pi * ((((2 : ℤ) ^ j - (2 : ℤ) ^ k : ℤ)) : ℝ) * x) +
           Real.cos (2 * Real.pi * ((((2 : ℤ) ^ j + (2 : ℤ) ^ k : ℤ)) : ℝ) * x)) := by
    ext x
    have hc (α β : ℝ) : Real.cos α * Real.cos β = (Real.cos (α - β) + Real.cos (α + β)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [hc]; push_cast; ring_nf
  have hadd_ne : (2 : ℤ) ^ j + (2 : ℤ) ^ k ≠ 0 := by positivity
  have hsub_iff : ((2 : ℤ) ^ j - (2 : ℤ) ^ k = 0) ↔ j = k :=
    ⟨fun h ↦ Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast sub_eq_zero.mp h),
     fun h ↦ by subst h; simp⟩
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral_cos_two_pi_int_mul, intervalIntegral_cos_two_pi_int_mul]
  simp only [hadd_ne, ↓reduceIte, add_zero, hsub_iff]
  split_ifs <;> ring

/-- Interval-integral form of `‖dyadicCosinePoly d‖₂² = d / 2` on `[0, 1]`. -/
theorem intervalIntegral_sq_dyadicCosinePoly (d : ℕ) :
    ∫ x in (0 : ℝ)..1, (dyadicCosinePoly d x) ^ 2 = (d : ℝ) / 2 := by
  have hexpand : (fun x : ℝ ↦ (dyadicCosinePoly d x) ^ 2) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range d,
        Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) * Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) := by
    ext x; rw [dyadicCosinePoly_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hexpand, intervalIntegral.integral_finsetSum fun j _ ↦
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hrow (j : ℕ) (hj : j ∈ Finset.range d) :
      ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range d,
          Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) *
            Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) = 1 / 2 := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp_rw [intervalIntegral_cos_dyadic_mul_cos_dyadic]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (fun h ↦ absurd hj h)]
    simp
  rw [Finset.sum_congr rfl hrow]
  simp [div_eq_mul_inv]

/-- Exact squared `L²` integral `∫_{[0,1]} (dyadicCosinePoly d x)² dx = d / 2` by orthogonality of
distinct dyadic cosine harmonics. -/
theorem integral_Icc_sq_dyadicCosinePoly (d : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (dyadicCosinePoly d x) ^ 2 = (d : ℝ) / 2 := by
  rw [integral_Icc_zero_one_eq_intervalIntegral, intervalIntegral_sq_dyadicCosinePoly]

/-- Exact squared `L²` integral on `unitInterval`:
`∫ x : unitInterval, (dyadicCosinePoly d x)² = d / 2`. -/
theorem integral_unitInterval_sq_dyadicCosinePoly (d : ℕ) :
    ∫ x : unitInterval, (dyadicCosinePoly d (x : ℝ)) ^ 2 = (d : ℝ) / 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun t : ℝ ↦ (dyadicCosinePoly d t) ^ 2),
    intervalIntegral_sq_dyadicCosinePoly]

/-- Exact `L²(0, 1)` norm `(eLpNorm (dyadicCosinePoly d) 2 (volume.restrict (Icc 0 1))).toReal =
√d / √2`. -/
theorem eLpNorm_two_dyadicCosinePoly_toReal (d : ℕ) :
    (eLpNorm (dyadicCosinePoly d) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal =
      Real.sqrt (d : ℝ) / Real.sqrt 2 := by
  rw [eLpNorm_two_toReal_eq_sqrt_of_integral_sq (memLp_two_dyadicCosinePoly d)
      (integral_Icc_sq_dyadicCosinePoly d), Real.sqrt_div (Nat.cast_nonneg d) 2]

/-- Exact `L²(unitInterval)` norm of `dyadicCosinePoly d`: `√d / √2`. -/
theorem eLpNorm_two_unitInterval_dyadicCosinePoly_toReal (d : ℕ) :
    (eLpNorm (fun x : unitInterval ↦ dyadicCosinePoly d (x : ℝ)) 2 volume).toReal =
      Real.sqrt (d : ℝ) / Real.sqrt 2 := by
  rw [eLpNorm_two_toReal_eq_sqrt_of_integral_sq (memLp_two_unitInterval_dyadicCosinePoly d)
      (integral_unitInterval_sq_dyadicCosinePoly d), Real.sqrt_div (Nat.cast_nonneg d) 2]

/-- Strict positivity of the `L²(0, 1)` norm of `dyadicCosinePoly d` for `1 ≤ d`. -/
theorem eLpNorm_two_dyadicCosinePoly_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (eLpNorm (dyadicCosinePoly d) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [eLpNorm_two_dyadicCosinePoly_toReal]; positivity

/-- Strict positivity of the `L²(unitInterval)` norm of `dyadicCosinePoly d` for `1 ≤ d`. -/
theorem eLpNorm_two_unitInterval_dyadicCosinePoly_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (eLpNorm (fun x : unitInterval ↦ dyadicCosinePoly d (x : ℝ)) 2 volume).toReal := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [eLpNorm_two_unitInterval_dyadicCosinePoly_toReal]; positivity

/-- Exact `L²(0, 1)` norm `1 / √2` of the positive witness `x ↦ cos(2π x)`. -/
theorem eLpNorm_two_cos_two_pi_toReal :
    (eLpNorm (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal = 1 / Real.sqrt 2 := by
  have heq : (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) = dyadicCosinePoly 1 :=
    funext fun x ↦ (dyadicCosinePoly_one x).symm
  rw [heq, eLpNorm_two_dyadicCosinePoly_toReal]; simp

/-! ### 7. Explicit Lipschitz / Mean-Value Inequality for `dyadicCosinePoly` -/

private lemma sum_range_two_pow_le (d : ℕ) :
    ∑ j ∈ Finset.range d, (2 ^ j : ℝ) ≤ (2 ^ d : ℝ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]

/-- Explicit mean-value / Lipschitz inequality
`|dyadicCosinePoly d x - dyadicCosinePoly d y| ≤ 2π 2^d |x - y|` for all `d : ℕ` and `x, y : ℝ`. -/
theorem abs_dyadicCosinePoly_sub_le (d : ℕ) (x y : ℝ) :
    |dyadicCosinePoly d x - dyadicCosinePoly d y| ≤ 2 * Real.pi * (2 ^ d : ℝ) * |x - y| := by
  rw [dyadicCosinePoly_def, dyadicCosinePoly_def, ← Finset.sum_sub_distrib]
  have hterm (j : ℕ) :
      |Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) - Real.cos (2 * Real.pi * (2 ^ j : ℝ) * y)| ≤
        2 * Real.pi * (2 ^ j : ℝ) * |x - y| :=
    (Real.abs_cos_sub_cos_le _ _).trans_eq
      (by rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)])
  calc
    |∑ j ∈ Finset.range d,
        (Real.cos (2 * Real.pi * (2 ^ j : ℝ) * x) - Real.cos (2 * Real.pi * (2 ^ j : ℝ) * y))|
        ≤ ∑ j ∈ Finset.range d, 2 * Real.pi * (2 ^ j : ℝ) * |x - y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = 2 * Real.pi * (∑ j ∈ Finset.range d, (2 ^ j : ℝ)) * |x - y| := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2 * Real.pi * (2 ^ d : ℝ) * |x - y| := by gcongr; exact sum_range_two_pow_le d

/-- Bundled `LipschitzWith` bound for `dyadicCosinePoly d` with Lipschitz constant `2π 2^d`. -/
theorem lipschitzWith_dyadicCosinePoly (d : ℕ) :
    LipschitzWith (Real.toNNReal (2 * Real.pi * (2 ^ d : ℝ))) (dyadicCosinePoly d) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    exact abs_dyadicCosinePoly_sub_le d x y

/-- Dilated Lipschitz estimate `|dyadicCosinePoly d (n x) - dyadicCosinePoly d (n y)| ≤
2π 2^d n |x - y|`, used directly to bound conditional expectation discretization errors on dyadic
cells. -/
theorem abs_dyadicCosinePoly_nat_mul_sub_le (d n : ℕ) (x y : ℝ) :
    |dyadicCosinePoly d ((n : ℝ) * x) - dyadicCosinePoly d ((n : ℝ) * y)| ≤
      2 * Real.pi * (2 ^ d : ℝ) * (n : ℝ) * |x - y| :=
  (abs_dyadicCosinePoly_sub_le d ((n : ℝ) * x) ((n : ℝ) * y)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring)

end Papers.arxiv_2310_20257
