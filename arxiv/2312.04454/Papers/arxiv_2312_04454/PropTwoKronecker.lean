module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.BlockDecomp
public import Papers.arxiv_2312_04454.PropTwoParseval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantitative Kronecker & Maximal-Relation Subsequence Helpers for Proposition 2

Fejér-kernel Kronecker simultaneous approximation (`kronecker_approx`) and maximal-rank `ℚ`-linear
relation subsequence extraction (`maximal_relation_subseq`) supporting Proposition 2 (`prop2`) of
Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms.

## Main declarations

- `kronecker_approx`: quantitative multidimensional Kronecker approximation on `[0, 2π]` via
  products of Fejér kernels.
- `maximal_relation_subseq`: extraction of an infinite subsequence maximizing the `ℚ`-relation space
  rank, yielding an integer basis representation with no bounded nonzero relations eventually.
- `exists_infinite_subset_finset_card_le`: pigeonhole cardinality stabilization for `ℕ → Finset ℕ`.
- `prop2_deriv_sum_nonpos`: second-derivative sign criterion for `|a + s₁| ≤ |a - s₂|` at `2πr / D`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma fejerSum_normSq_eval (M : ℕ) (u : ℝ) :
    (M : ℝ) * ((1 / (M : ℝ)) *
      ‖∑ k ∈ Finset.range M, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2) =
      ((M : ℝ) + ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if k = j then (0 : ℝ) else Real.cos (((k : ℤ) - (j : ℤ) : ℤ) * u)) := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [← mul_assoc, mul_one_div_cancel hMr, one_mul]
    have hre : (((‖∑ k ∈ Finset.range M,
        Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
        (∑ k ∈ Finset.range M, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)) *
          starRingEnd ℂ (∑ j ∈ Finset.range M,
            Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsum : ((∑ k ∈ Finset.range M,
        Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)) *
          starRingEnd ℂ (∑ j ∈ Finset.range M,
            Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I))).re =
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          Real.cos (((k : ℤ) - (j : ℤ) : ℤ) * u) := by
      rw [map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : starRingEnd ℂ (Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)) =
          Complex.exp (-(j : ℂ) * (u : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj, ← Complex.exp_add, show (k : ℂ) * (u : ℂ) * Complex.I +
        -(j : ℂ) * (u : ℂ) * Complex.I =
        (((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hlhs : ‖∑ k ∈ Finset.range M, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 =
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          Real.cos (((k : ℤ) - (j : ℤ) : ℤ) * u) := by
      calc ‖∑ k ∈ Finset.range M, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2
          = (((‖∑ k ∈ Finset.range M,
              Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)).re :=
            (Complex.ofReal_re _).symm
        _ = _ := by rw [hre, hsum]
    rw [hlhs]
    have hsplit : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          Real.cos (((k : ℤ) - (j : ℤ) : ℤ) * u) =
        (∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          if k = j then (1 : ℝ) else 0) +
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          if k = j then (0 : ℝ) else Real.cos (((k : ℤ) - (j : ℤ) : ℤ) * u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hkj
      · subst hkj; simp
      · simp
    rw [hsplit]; congr 1
    have hdiag : ∀ k ∈ Finset.range M,
        (∑ j ∈ Finset.range M, if k = j then (1 : ℝ) else 0) = 1 := fun k hk ↦ by
      rw [Finset.sum_eq_single k (fun _ _ h ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.symm)
        fun h ↦ absurd hk h]
      simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma fejer_normSq_tail_le {M : ℕ} (hM : 1 ≤ M) {u δ : ℝ} (hδ0 : 0 < δ)
    (_hδpi : δ ≤ Real.pi) (hdist : ∀ n : ℤ, δ ≤ |u - (n : ℝ) * (2 * Real.pi)|) :
    (1 / (M : ℝ)) *
      ‖∑ k ∈ Finset.range M, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.pi ^ 2 / ((M : ℝ) * δ ^ 2) := by
  let z : ℂ := Complex.exp ((u : ℂ) * Complex.I)
  have hpow : ∀ k : ℕ, Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I) = z ^ k := fun k ↦ by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hgeom : (∑ k ∈ Finset.range M, z ^ k) * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have hznorm : ‖z ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]; norm_num
  have hdiff_norm : ‖z - 1‖ = 2 * |Real.sin (u / 2)| := by
    have hre : (z - 1).re = Real.cos u - 1 := by
      rw [Complex.sub_re, Complex.one_re]; simp [z]
    have him : (z - 1).im = Real.sin u := by
      rw [Complex.sub_im, Complex.one_im, sub_zero]; simp [z]
    have hns : ‖z - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have hc2 := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at hc2
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      have hs : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
        simpa [show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
      rw [hc, hs]
      nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [← Real.sqrt_sq (norm_nonneg _), hns, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num)]
  let m : ℤ := ⌊(u + Real.pi) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm_lo : (m : ℝ) * (2 * Real.pi) ≤ u + Real.pi := by
    rw [← le_div_iff₀ h2pi]; exact Int.floor_le _
  have hm_hi : u + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := by
    rw [← div_lt_iff₀ h2pi]; exact Int.lt_floor_add_one _
  let v : ℝ := u - (m : ℝ) * (2 * Real.pi)
  have hv_mem : v ∈ Set.Ico (-Real.pi) Real.pi := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hsin_eq : |Real.sin (u / 2)| = Real.sin (|v| / 2) := by
    have hu : u / 2 = v / 2 + (m : ℝ) * Real.pi := by dsimp [v]; ring
    rw [hu, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hvabs : |v| ≤ Real.pi := abs_le.mpr ⟨hv_mem.1, hv_mem.2.le⟩
    have hnn : 0 ≤ Real.sin (|v| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at hnn ⊢
      rw [abs_of_nonneg hnn]
    · have hv_eq : |v| / 2 = -(v / 2) := by rw [abs_of_neg hv0]; ring
      rw [show Real.sin (v / 2) = -Real.sin (|v| / 2) by
        rw [hv_eq, Real.sin_neg, neg_neg], abs_neg, abs_of_nonneg hnn]
  have hv_ge : δ ≤ |v| := hdist m
  have hv_le : |v| ≤ Real.pi := abs_le.mpr ⟨hv_mem.1, hv_mem.2.le⟩
  have hjordan : 2 / Real.pi * (|v| / 2) ≤ Real.sin (|v| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hsin_ge : δ / Real.pi ≤ |Real.sin (u / 2)| := by
    rw [hsin_eq]
    have h1 : 2 / Real.pi * (δ / 2) ≤ 2 / Real.pi * (|v| / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 / Real.pi * (δ / 2) = δ / Real.pi := by field_simp [Real.pi_ne_zero]
    linarith
  have hdiff_ge : 2 * δ / Real.pi ≤ ‖z - 1‖ := by
    rw [hdiff_norm]
    calc 2 * δ / Real.pi = 2 * (δ / Real.pi) := by ring
      _ ≤ 2 * |Real.sin (u / 2)| := mul_le_mul_of_nonneg_left hsin_ge (by norm_num)
  have hsum_le : ‖∑ k ∈ Finset.range M, z ^ k‖ ≤ Real.pi / δ := by
    have hmul := congrArg norm hgeom
    rw [norm_mul] at hmul
    have h1 : ‖∑ k ∈ Finset.range M, z ^ k‖ * (2 * δ / Real.pi) ≤ 2 := by
      calc ‖∑ k ∈ Finset.range M, z ^ k‖ * (2 * δ / Real.pi)
          ≤ ‖∑ k ∈ Finset.range M, z ^ k‖ * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_left hdiff_ge (norm_nonneg _)
        _ = ‖z ^ M - 1‖ := hmul
        _ ≤ 2 := hznorm
    have hpos : 0 < 2 * δ / Real.pi := by positivity
    calc ‖∑ k ∈ Finset.range M, z ^ k‖ ≤ 2 / (2 * δ / Real.pi) := (le_div_iff₀ hpos).mpr h1
      _ = Real.pi / δ := by field_simp [hδ0.ne', Real.pi_ne_zero]
  have hsq_le : ‖∑ k ∈ Finset.range M, z ^ k‖ ^ 2 ≤ (Real.pi / δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (1 / (M : ℝ)) * ‖∑ k ∈ Finset.range M, z ^ k‖ ^ 2
      ≤ (1 / (M : ℝ)) * (Real.pi / δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = Real.pi ^ 2 / ((M : ℝ) * δ ^ 2) := by ring

private lemma trig_prod_zero_two_pi_integral {d M : ℕ} (hM : 1 ≤ M) (g : Fin d → ℤ)
    (hg_inj : ∀ c : Fin d → ℤ, (∀ k, (c k).natAbs < M) →
      (∑ k, c k * g k = 0) → ∀ k, c k = 0)
    (θ : Fin d → ℝ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (∏ k : Fin d, ((1 / (M : ℝ)) *
        ‖∑ j ∈ Finset.range M,
          Complex.exp ((j : ℂ) * (((g k : ℝ) * τ - θ k : ℝ) : ℂ) * Complex.I)‖ ^ 2)) =
      2 * Real.pi := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  let Kfn : ℝ → ℝ := fun u ↦ (1 / (M : ℝ)) *
    ‖∑ j ∈ Finset.range M, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2
  have hK_re : ∀ u : ℝ, Kfn u =
      (∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
        (((1 / (M : ℝ) : ℝ) : ℂ) * Complex.exp
          (((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * u : ℝ) * Complex.I))).re := fun u ↦ by
    have hs := fejerSum_normSq_eval M u
    have hex : (M : ℝ) * Kfn u = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
        Real.cos (((j : ℤ) - (r : ℤ) : ℤ) * u) := by
      rw [hs]
      have hsplit : ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
            Real.cos (((j : ℤ) - (r : ℤ) : ℤ) * u) =
          (∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
            if j = r then (1 : ℝ) else 0) +
          ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
            if j = r then (0 : ℝ) else Real.cos (((j : ℤ) - (r : ℤ) : ℤ) * u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hjr
        · subst hjr; simp
        · simp
      rw [hsplit]; congr 1
      have hdiag : ∀ j ∈ Finset.range M,
          (∑ r ∈ Finset.range M, if j = r then (1 : ℝ) else 0) = 1 := fun j hj ↦ by
        rw [Finset.sum_eq_single j (fun _ _ h ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.symm)
          fun h ↦ absurd hj h]
        simp
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hK : Kfn u = (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
        Real.cos (((j : ℤ) - (r : ℤ) : ℤ) * u) := by
      calc Kfn u = (1 / (M : ℝ)) * ((M : ℝ) * Kfn u) := by
            rw [← mul_assoc, one_div_mul_cancel hMne, one_mul]
        _ = _ := by rw [hex]
    rw [hK, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hK_poly : ∀ u : ℝ, (Kfn u : ℂ) = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        Complex.exp (((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * u : ℝ) * Complex.I) := fun u ↦ by
    apply Complex.ext
    · rw [Complex.ofReal_re, hK_re u]
    · rw [Complex.ofReal_im]
      symm
      rw [Complex.im_sum]
      have hconj : ∑ j ∈ Finset.range M, (∑ r ∈ Finset.range M,
            ((1 / (M : ℝ) : ℝ) : ℂ) *
              Complex.exp (((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * u : ℝ) * Complex.I)).im =
          -∑ j ∈ Finset.range M, (∑ r ∈ Finset.range M,
            ((1 / (M : ℝ) : ℝ) : ℂ) *
              Complex.exp (((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * u : ℝ) * Complex.I)).im := by
        simp_rw [Complex.im_sum]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
          show (((r : ℤ) - (j : ℤ) : ℤ) : ℝ) * u = -((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * u) by
            push_cast; ring, Real.sin_neg]
        ring
      linarith
  let S : Finset (Fin d → ℕ × ℕ) := Fintype.piFinset fun _ ↦ Finset.range M ×ˢ Finset.range M
  have hprod : ∀ τ : ℝ, ((∏ k : Fin d, Kfn ((g k : ℝ) * τ - θ k) : ℝ) : ℂ) =
      ∑ p ∈ S, ((1 / (M : ℝ) ^ d : ℝ) : ℂ) *
        Complex.exp ((-(∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * θ k : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp ((((∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * g k : ℤ) : ℝ) *
          τ : ℝ) * Complex.I) := fun τ ↦ by
    rw [Complex.ofReal_prod]
    simp_rw [hK_poly]
    have hpair : ∀ (k : Fin d), ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
          ((1 / (M : ℝ) : ℝ) : ℂ) *
            Complex.exp (((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) *
              ((g k : ℝ) * τ - θ k) : ℝ) * Complex.I) =
        ∑ jr ∈ Finset.range M ×ˢ Finset.range M,
          ((1 / (M : ℝ) : ℝ) : ℂ) *
            Complex.exp (((((jr.1 : ℤ) - (jr.2 : ℤ) : ℤ) : ℝ) *
              ((g k : ℝ) * τ - θ k) : ℝ) * Complex.I) := fun k ↦ by
      rw [← Finset.sum_product']
    simp_rw [hpair, Finset.prod_univ_sum]
    dsimp only [S]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, one_div_pow, mul_assoc]
    congr 1
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, neg_mul, Finset.sum_mul, mul_assoc]
    ring
  have hC : ((∫ τ in (0 : ℝ)..(2 * Real.pi),
        ∏ k : Fin d, Kfn ((g k : ℝ) * τ - θ k) : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hprod]
    have hcont_term : ∀ p ∈ S, IntervalIntegrable (fun τ : ℝ ↦ ((1 / (M : ℝ) ^ d : ℝ) : ℂ) *
        Complex.exp ((-(∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * θ k : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp ((((∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * g k : ℤ) : ℝ) *
          τ : ℝ) * Complex.I)) MeasureTheory.volume 0 (2 * Real.pi) := fun p _ ↦ by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const
    rw [intervalIntegral.integral_finsetSum hcont_term]
    have hdiag_S : ∀ p ∈ S,
        (∫ τ in (0 : ℝ)..(2 * Real.pi), ((1 / (M : ℝ) ^ d : ℝ) : ℂ) *
          Complex.exp ((-(∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * θ k : ℝ) : ℂ) *
            Complex.I) *
          Complex.exp ((((∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * g k : ℤ) : ℝ) *
            τ : ℝ) * Complex.I)) =
        if p ∈ S ∧ ∀ k, (p k).1 = (p k).2 then
          ((1 / (M : ℝ) ^ d : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0 := fun p hp ↦ by
      rw [intervalIntegral.integral_const_mul]
      set n : ℤ := ∑ k : Fin d, (((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ) * g k
      have hn_iff : n = 0 ↔ ∀ k, (p k).1 = (p k).2 := by
        constructor
        · intro hn0 k
          have hc : ∀ k, ((((p k).1 : ℤ) - ((p k).2 : ℤ) : ℤ)).natAbs < M := fun k ↦ by
            have hmk := Finset.mem_product.mp (Fintype.mem_piFinset.mp hp k)
            simp only [Finset.mem_range] at hmk; omega
          have hcz := hg_inj (fun k ↦ ((p k).1 : ℤ) - ((p k).2 : ℤ)) hc hn0 k
          omega
        · intro hall
          exact Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
      by_cases hpeq : ∀ k, (p k).1 = (p k).2
      · have hn0 : n = 0 := hn_iff.mpr hpeq
        simp [hp, hpeq, hn0]
      · simp only [hp, hpeq, and_false, ↓reduceIte]
        have hn0 : n ≠ 0 := fun h ↦ hpeq (hn_iff.mp h)
        have hnc : (n : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr hn0) Complex.I_ne_zero
        have hint0 : ∫ τ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (((n : ℝ) * τ : ℝ) * Complex.I) = 0 := by
          have hd : ∀ τ : ℝ, HasDerivAt
              (fun t : ℝ ↦ Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) /
                ((n : ℂ) * Complex.I))
              (Complex.exp (((n : ℝ) * τ : ℝ) * Complex.I)) τ := fun τ ↦ by
            have hl : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) * t : ℝ)) (n : ℝ) τ := by
              simpa using (hasDerivAt_id τ).const_mul (n : ℝ)
            have hlc : HasDerivAt (fun t : ℝ ↦ (((n : ℝ) * t : ℝ) : ℂ) * Complex.I)
                ((n : ℂ) * Complex.I) τ := by
              simpa using (hl.ofReal_comp).mul_const Complex.I
            simpa [mul_div_cancel_right₀ _ hnc] using
              ((Complex.hasDerivAt_exp _).comp τ hlc).div_const ((n : ℂ) * Complex.I)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ hd t) (by
              refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
              refine Complex.continuous_exp.comp ?_
              exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
                continuous_const)
          rw [hftc]
          have h2pi : Complex.exp (((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
            rw [show ((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I =
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
            exact Complex.exp_int_mul_two_pi_mul_I n
          rw [h2pi, show (((n : ℝ) * 0 : ℝ) : ℂ) * Complex.I = 0 by simp,
            Complex.exp_zero, sub_self]
        rw [hint0, mul_zero]
    rw [Finset.sum_congr rfl hdiag_S]
    let diag : Finset (Fin d → ℕ × ℕ) :=
      Fintype.piFinset fun _ ↦ (Finset.range M).image fun j ↦ (j, j)
    have hdiag_sub : diag ⊆ S := by
      intro p hp; rw [Fintype.mem_piFinset] at hp ⊢; intro k
      rcases Finset.mem_image.mp (hp k) with ⟨j, hj, hjk⟩
      rw [← hjk]; exact Finset.mem_product.mpr ⟨hj, hj⟩
    have hdiag_eq : ∀ p ∈ S, (p ∈ S ∧ ∀ k, (p k).1 = (p k).2) ↔ p ∈ diag := fun p hp ↦ by
      constructor
      · rintro ⟨_, hk⟩
        rw [Fintype.mem_piFinset]; intro k
        have hmk := Finset.mem_product.mp (Fintype.mem_piFinset.mp hp k)
        exact Finset.mem_image.mpr ⟨(p k).1, hmk.1, Prod.ext rfl (hk k)⟩
      · intro h
        refine ⟨hp, fun k ↦ ?_⟩
        rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp h k) with ⟨j, _, hj⟩
        rw [← hj]
    have hsum_diag : ∑ p ∈ S, (if p ∈ S ∧ ∀ k, (p k).1 = (p k).2 then
          ((1 / (M : ℝ) ^ d : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0) =
        ∑ _p ∈ diag, ((1 / (M : ℝ) ^ d : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
      rw [← Finset.sum_subset hdiag_sub]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hif := (hdiag_eq p (hdiag_sub hp)).mpr hp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hif h)]
      · intro p hp hnot
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hdiag_eq p hp).mp h) hnot
    rw [hsum_diag, Finset.sum_const, nsmul_eq_mul]
    have hcard_diag : diag.card = M ^ d := by
      dsimp only [diag]
      rw [Fintype.card_piFinset]
      have hcard_im : ((Finset.range M).image fun j ↦ (j, j)).card = M :=
        (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).trans
          (Finset.card_range M)
      simp [hcard_im]
    rw [hcard_diag]
    push_cast
    have hMpow : (M : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hMpow]
  have hre := congrArg Complex.re hC
  simpa [Kfn, one_div] using hre

private lemma double_root_second_deriv_le {h h₁ h₂ : ℝ → ℝ}
    (hh1 : ∀ t, HasDerivAt h (h₁ t) t) (hh2 : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hc2 : Continuous h₂) {γ : ℝ} (hle : ∀ t, h t ≤ 0) (h0 : h γ = 0) :
    h₁ γ = 0 ∧ h₂ γ ≤ 0 := by
  have hl1 : h₁ γ = 0 := by
    have hright : ∀ᶠ t in nhdsWithin γ (Set.Ioi γ), (h t - h γ) / (t - γ) ≤ 0 := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      rw [h0, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hle t) (sub_pos.mpr ht).le
    have hleft : ∀ᶠ t in nhdsWithin γ (Set.Iio γ), 0 ≤ (h t - h γ) / (t - γ) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      rw [h0, sub_zero]
      exact div_nonneg_of_nonpos (hle t) (sub_neg.mpr ht).le
    have hd_r := (hh1 γ).hasDerivWithinAt (s := Set.Ioi γ)
    have hd_l := (hh1 γ).hasDerivWithinAt (s := Set.Iio γ)
    have hle0 : h₁ γ ≤ 0 := le_of_tendsto (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hd_r)
      (by simpa [slope_def_field] using hright)
    have hge0 : 0 ≤ h₁ γ := ge_of_tendsto (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hd_l)
      (by simpa [slope_def_field] using hleft)
    linarith
  refine ⟨hl1, ?_⟩
  by_contra! hpos
  have hnear : ∀ᶠ t in nhds γ, 0 < h₂ t :=
    hc2.continuousAt.tendsto (lt_mem_nhds hpos)
  rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ, hδ, hδ_pos⟩
  have hmvt1 : ∀ t ∈ Set.Ioo γ (γ + δ), 0 < h₁ t := fun t ht ↦ by
    have hlt : γ < t := ht.1
    rcases exists_hasDerivAt_eq_slope h₁ h₂ hlt (fun x _ ↦ (hh2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hh2 x) with ⟨ξ, hξ, hs⟩
    have hξd : dist ξ γ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2, ht.2]
    have h2ξ := hδ_pos hξd
    rw [hl1, sub_zero, eq_div_iff (sub_pos.mpr hlt).ne'] at hs
    nlinarith [sub_pos.mpr hlt]
  let t₁ := γ + δ / 2
  have ht₁ : γ < t₁ := by dsimp [t₁]; linarith
  rcases exists_hasDerivAt_eq_slope h h₁ ht₁ (fun x _ ↦ (hh1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hh1 x) with ⟨η, hη, hs1⟩
  have h1η := hmvt1 η ⟨hη.1, hη.2.trans (by dsimp [t₁]; linarith)⟩
  rw [h0, sub_zero, eq_div_iff (sub_pos.mpr ht₁).ne'] at hs1
  have hgt0 : 0 < h t₁ := by nlinarith [sub_pos.mpr ht₁]
  linarith [hle t₁]

public section

/-- Quantitative Kronecker approximation on `[0, 2π]`: whenever nonzero integer combinations of
`g : Fin d → ℤ` with coefficients `< M` never vanish and `d π² / δ² < M`, every phase vector
`θ : Fin d → ℝ` is approximated modulo `2π` within `δ` at some `τ : ℝ`. -/
theorem kronecker_approx {d M : ℕ} {g : Fin d → ℤ} {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi)
    (hM_large : (d : ℝ) * Real.pi ^ 2 / δ ^ 2 < (M : ℝ))
    (hg_inj : ∀ c : Fin d → ℤ, (∀ k, (c k).natAbs < M) →
      (∑ k, c k * g k = 0) → ∀ k, c k = 0)
    (θ : Fin d → ℝ) :
    ∃ τ : ℝ, ∀ k : Fin d, ∃ m : ℤ,
      |((g k : ℝ) * τ - θ k) - (m : ℝ) * (2 * Real.pi)| < δ := by
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, fun k ↦ Fin.elim0 k⟩
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hM1 : 1 ≤ M := by
    have hgt : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_large
    by_contra! hle
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hgt
    exact lt_irrefl 0 hgt
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let Kfn : ℝ → ℝ := fun u ↦ (1 / (M : ℝ)) *
    ‖∑ j ∈ Finset.range M, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2
  have hKnn : ∀ u, 0 ≤ Kfn u := fun u ↦ by dsimp [Kfn]; positivity
  have hKcont : Continuous Kfn := by
    dsimp only [Kfn]
    refine continuous_const.mul ((continuous_finsetSum _ fun j _ ↦ ?_).norm.pow 2)
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  let tail : ℝ := Real.pi ^ 2 / ((M : ℝ) * δ ^ 2)
  have htail_lt : (d : ℝ) * tail < 1 := by
    dsimp only [tail]
    rw [show (d : ℝ) * (Real.pi ^ 2 / ((M : ℝ) * δ ^ 2)) =
      ((d : ℝ) * Real.pi ^ 2 / δ ^ 2) / (M : ℝ) by ring, div_lt_one hMpos]
    exact hM_large
  let Φ : ℝ → ℝ := fun τ ↦ ∏ k : Fin d, Kfn ((g k : ℝ) * τ - θ k)
  let G : ℝ → ℝ := fun τ ↦ ∑ k : Fin d, tail * ∏ i ∈ Finset.univ.erase k, Kfn ((g i : ℝ) * τ - θ i)
  have hΦ_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), Φ τ = 2 * Real.pi :=
    trig_prod_zero_two_pi_integral hM1 g hg_inj θ
  have hG_term : ∀ k : Fin d,
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        (∏ i ∈ Finset.univ.erase k, Kfn ((g i : ℝ) * τ - θ i)) = 2 * Real.pi := fun k ↦ by
    let e : Fin (d - 1) ≃ {i : Fin d // i ≠ k} :=
      { toFun := fun j ↦ ⟨⟨if j.val < k.val then j.val else j.val + 1, by
          have hk := k.isLt; have hj := j.isLt; split_ifs <;> omega⟩, by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega⟩
        invFun := fun i ↦ ⟨if i.1.val < k.val then i.1.val else i.1.val - 1, by
          have := i.2; have hi : i.1.val ≠ k.val := fun h ↦ this (Fin.ext h)
          have hi_lt := i.1.isLt; split_ifs <;> omega⟩
        left_inv := fun j ↦ by
          ext; dsimp
          split_ifs with h1 h2
          · rfl
          · exfalso; omega
          · omega
        right_inv := fun i ↦ by
          ext; dsimp
          have hi : i.1.val ≠ k.val := fun h ↦ i.2 (Fin.ext h)
          by_cases h1 : i.1.val < k.val
          · simp [h1]
          · have hgt : k.val < i.1.val := by omega
            have h2 : ¬ i.1.val - 1 < k.val := by omega
            simp only [h1, ↓reduceIte, h2]
            omega }
    let g' : Fin (d - 1) → ℤ := fun j ↦ g (e j).1
    let θ' : Fin (d - 1) → ℝ := fun j ↦ θ (e j).1
    have hg'_inj : ∀ c : Fin (d - 1) → ℤ, (∀ j, (c j).natAbs < M) →
        (∑ j, c j * g' j = 0) → ∀ j, c j = 0 := by
      intro c hc hsum j
      let cFull : Fin d → ℤ := fun i ↦ if hi : i = k then 0 else c (e.symm ⟨i, hi⟩)
      have hcF : ∀ i, (cFull i).natAbs < M := fun i ↦ by
        dsimp only [cFull]; split_ifs
        · simpa using (by omega : 0 < M)
        · exact hc _
      have hsumF : ∑ i : Fin d, cFull i * g i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hk0 : cFull k * g k = 0 := by simp [cFull]
        rw [hk0, zero_add]
        have hbij : ∑ i ∈ Finset.univ.erase k, cFull i * g i = ∑ j : Fin (d - 1), c j * g' j := by
          refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ heq ↦ by
              have := congrArg (fun x ↦ (e x).1) heq
              simpa using this)
            (fun j _ ↦ ⟨(e j).1, Finset.mem_erase.mpr ⟨(e j).2, Finset.mem_univ _⟩, by simp⟩)
            (fun i hi ↦ by
              have hne := (Finset.mem_erase.mp hi).1
              simp only [cFull, hne, ↓reduceDIte, g', e.apply_symm_apply])
        rw [hbij, hsum]
      have hcf0 := hg_inj cFull hcF hsumF (e j).1
      simpa [cFull, (e j).2] using hcf0
    have hprod_eq : ∀ τ : ℝ,
        (∏ i ∈ Finset.univ.erase k, Kfn ((g i : ℝ) * τ - θ i)) =
          ∏ j : Fin (d - 1), Kfn ((g' j : ℝ) * τ - θ' j) := fun τ ↦ by
      refine Finset.prod_bij (fun i hi ↦ e.symm ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq ↦ by
          have := congrArg (fun x ↦ (e x).1) heq
          simpa using this)
        (fun j _ ↦ ⟨(e j).1, Finset.mem_erase.mpr ⟨(e j).2, Finset.mem_univ _⟩, by simp⟩)
        (fun i hi ↦ by
          have hne := (Finset.mem_erase.mp hi).1
          simp only [g', θ', e.apply_symm_apply])
    simp_rw [hprod_eq]
    exact trig_prod_zero_two_pi_integral hM1 g' hg'_inj θ'
  have hG_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), G τ = ((d : ℝ) * tail) * (2 * Real.pi) := by
    have hcontG : ∀ k : Fin d, IntervalIntegrable
        (fun τ : ℝ ↦ tail * ∏ i ∈ Finset.univ.erase k, Kfn ((g i : ℝ) * τ - θ i))
        MeasureTheory.volume 0 (2 * Real.pi) := fun k ↦ by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
      exact hKcont.comp ((continuous_const.mul continuous_id).sub continuous_const)
    dsimp only [G]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hcontG k]
    simp_rw [intervalIntegral.integral_const_mul, hG_term]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcontΦ : IntervalIntegrable Φ MeasureTheory.volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    exact continuous_finsetProd _ fun k _ ↦
      hKcont.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hcontG_tot : IntervalIntegrable G MeasureTheory.volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦
        hKcont.comp ((continuous_const.mul continuous_id).sub continuous_const))
  by_contra! hno
  have hle_pt : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Φ τ ≤ G τ := fun τ _ ↦ by
    obtain ⟨k₀, hk₀⟩ := hno τ
    have hK_tail : Kfn ((g k₀ : ℝ) * τ - θ k₀) ≤ tail :=
      fejer_normSq_tail_le hM1 hδ0 hδpi hk₀
    have hterm_le : Φ τ ≤ tail * ∏ i ∈ Finset.univ.erase k₀, Kfn ((g i : ℝ) * τ - θ i) := by
      have hfac : Φ τ = Kfn ((g k₀ : ℝ) * τ - θ k₀) *
          ∏ i ∈ Finset.univ.erase k₀, Kfn ((g i : ℝ) * τ - θ i) := by
        dsimp only [Φ]
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Kfn ((g i : ℝ) * τ - θ i))
          (Finset.mem_univ k₀)]
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hK_tail
        (Finset.prod_nonneg fun _ _ ↦ hKnn _)
    have hG_term_nn : ∀ k : Fin d,
        0 ≤ tail * ∏ i ∈ Finset.univ.erase k, Kfn ((g i : ℝ) * τ - θ i) := fun k ↦
      mul_nonneg (by dsimp [tail]; positivity) (Finset.prod_nonneg fun _ _ ↦ hKnn _)
    exact hterm_le.trans (Finset.single_le_sum (fun k _ ↦ hG_term_nn k) (Finset.mem_univ k₀))
  have hint_le := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hcontΦ hcontG_tot hle_pt
  rw [hΦ_int, hG_int] at hint_le
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- Extraction of an infinite subsequence `Sstar ⊆ S` maximizing the rank of `ℚ`-linear
relations satisfied by `v N : Fin (r + 1) → ℤ`, providing an integer basis representation with
scaling denominator `Q₀ ≥ 1` and eventual absence of bounded nonzero relations. -/
theorem maximal_relation_subseq {r : ℕ} {S : Set ℕ} (hS : S.Infinite)
    (v : ℕ → Fin (r + 1) → ℤ) (hv0 : ∀ N ∈ S, v N 0 = 1) :
    ∃ (Sstar : Set ℕ) (d : ℕ) (idx : Fin d ↪ Fin (r + 1)) (Q₀ : ℕ)
      (A : Fin (r + 1) → Fin d → ℤ),
      Sstar ⊆ S ∧ Sstar.Infinite ∧ 1 ≤ d ∧ 1 ≤ Q₀ ∧
      (∀ N ∈ Sstar, ∀ i : Fin (r + 1),
        (Q₀ : ℤ) * v N i = ∑ k : Fin d, A i k * v N (idx k)) ∧
      (∀ M : ℕ, ∀ᶠ N in Filter.atTop ⊓ Filter.principal Sstar,
        ∀ c : Fin d → ℤ, (∀ k, (c k).natAbs < M) →
          (∑ k : Fin d, c k * v N (idx k) = 0) → ∀ k, c k = 0) := by
  classical
  let rel : Set ℕ → Submodule ℚ (Fin (r + 1) → ℚ) := fun U ↦
    { carrier := {c | ∀ N ∈ U, ∑ i, c i * (v N i : ℚ) = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha hb N hN ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [ha N hN, hb N hN, add_zero]
      smul_mem' := fun a _ hx N hN ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [hx N hN, mul_zero] }
  let dims : Set ℕ := {m | ∃ U ⊆ S, U.Infinite ∧ Module.finrank ℚ (rel U) = m}
  have hdims_bdd : BddAbove dims := ⟨r + 1, by
    rintro m ⟨U, _, _, rfl⟩
    exact (Submodule.finrank_le (rel U)).trans (by simp)⟩
  have hdims_ne : dims.Nonempty := ⟨Module.finrank ℚ (rel S), S, Set.Subset.rfl, hS, rfl⟩
  let mMax := sSup dims
  have hmMax_mem : mMax ∈ dims := Nat.sSup_mem hdims_ne hdims_bdd
  rcases hmMax_mem with ⟨Sstar, hSstar_sub, hSstar_inf, hSstar_rank⟩
  have hrel_max : ∀ U ⊆ Sstar, U.Infinite → rel U = rel Sstar := fun U hU hU_inf ↦ by
    have hle : rel Sstar ≤ rel U := fun c hc N hN ↦ hc N (hU hN)
    have hrank_le : Module.finrank ℚ (rel U) ≤ mMax :=
      le_csSup hdims_bdd ⟨U, hU.trans hSstar_sub, hU_inf, rfl⟩
    have hrank_eq : Module.finrank ℚ (rel Sstar) = Module.finrank ℚ (rel U) :=
      le_antisymm (Submodule.finrank_mono hle) (hSstar_rank.symm ▸ hrank_le)
    exact (Submodule.eq_of_le_of_finrank_eq hle hrank_eq).symm
  let T : (Fin (r + 1) → ℚ) →ₗ[ℚ] (Sstar → ℚ) :=
    { toFun := fun c N ↦ ∑ i, c i * (v N.1 i : ℚ)
      map_add' := fun x y ↦ funext fun N ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ funext fun N ↦ by simp [mul_assoc, ← Finset.mul_sum] }
  have hkerT : LinearMap.ker T = rel Sstar := by
    ext c
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Subtype.forall]
    rfl
  let col : Fin (r + 1) → (Sstar → ℚ) := fun i ↦ T (Pi.single i 1)
  have hcol_val : ∀ i (N : Sstar), col i N = (v N.1 i : ℚ) := fun i N ↦ by
    dsimp only [col, T]
    exact (Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      fun h ↦ absurd (Finset.mem_univ i) h).trans (by simp)
  have hcol_ne0 : col 0 ≠ 0 := by
    intro h0
    rcases hSstar_inf.nonempty with ⟨N, hN⟩
    have h1 := congrFun h0 ⟨N, hN⟩
    rw [hcol_val, hv0 N (hSstar_sub hN)] at h1
    norm_num at h1
  let indPred : Finset (Fin (r + 1)) → Prop := fun J ↦ LinearIndependent ℚ (fun k : J ↦ col k.1)
  let indSets : Finset (Finset (Fin (r + 1))) := Finset.univ.filter indPred
  have h0_ind : ({(0 : Fin (r + 1))} : Finset (Fin (r + 1))) ∈ indSets := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, linearIndependent_unique_iff.mpr ?_⟩
    simpa using hcol_ne0
  have hind_ne : indSets.Nonempty := ⟨{(0 : Fin (r + 1))}, h0_ind⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := indSets.exists_max_image Finset.card hind_ne
  have hJ_ind : LinearIndependent ℚ (fun k : J ↦ col k.1) := (Finset.mem_filter.mp hJ_mem).2
  have hJ_ne : J.Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hcard := hJ_max {(0 : Fin (r + 1))} h0_ind
    rw [hmt, Finset.card_empty, Finset.card_singleton] at hcard; omega
  let d := J.card
  have hd1 : 1 ≤ d := Finset.card_pos.mpr hJ_ne
  let idx : Fin d ↪ Fin (r + 1) := (J.orderEmbOfFin rfl).toEmbedding
  have hidx_ind : LinearIndependent ℚ (fun k : Fin d ↦ col (idx k)) := by
    let e : Fin d ≃ J :=
      { toFun := fun k ↦ ⟨idx k, J.orderEmbOfFin_mem rfl k⟩
        invFun := fun i ↦ (J.orderIsoOfFin rfl).symm i
        left_inv := fun k ↦ (J.orderIsoOfFin rfl).left_inv k
        right_inv := fun i ↦ (J.orderIsoOfFin rfl).right_inv i }
    have hfun : (fun k : Fin d ↦ col (idx k)) = (fun j : J ↦ col j.1) ∘ e := rfl
    rw [hfun]
    exact hJ_ind.comp e e.injective
  have hJ_span : ∀ i : Fin (r + 1),
      col i ∈ Submodule.span ℚ (Set.range fun k : Fin d ↦ col (idx k)) := by
    intro i
    by_cases hi : i ∈ J
    · have hk : i ∈ Set.range idx := by
        change i ∈ Set.range (J.orderEmbOfFin rfl)
        rw [Finset.range_orderEmbOfFin]; exact hi
      rcases hk with ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · have hdep : ¬ LinearIndependent ℚ (fun k : ↥(insert i J) ↦ col k.1) := by
        intro hind
        have hmem : insert i J ∈ indSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
        have hle := hJ_max _ hmem
        rw [Finset.card_insert_of_notMem hi] at hle; omega
      have hsub_span : col i ∈ Submodule.span ℚ (Set.range fun k : J ↦ col k.1) := by
        by_contra hnotin
        apply hdep
        rw [Fintype.linearIndependent_iff]
        intro g hsg
        let fi : ↥(insert i J) := ⟨i, Finset.mem_insert_self i J⟩
        let emb : J → ↥(insert i J) := fun j ↦ ⟨j.1, Finset.mem_insert_of_mem j.2⟩
        have hemb_inj : Function.Injective emb := by
          intro j₁ j₂ h
          exact Subtype.ext (congrArg (fun x : ↥(insert i J) ↦ x.1) h)
        have hsum_split : ∑ x : ↥(insert i J), g x • col x.1 =
            g fi • col i + ∑ j : J, g (emb j) • col j.1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun x : ↥(insert i J) ↦ g x • col x.1)
            (Finset.mem_univ fi)]
          congr 1
          refine (Finset.sum_bij (fun j _ ↦ emb j)
            (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ hi (by
              have hv : j.1 = i := congrArg Subtype.val h; exact hv ▸ j.2), Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ hemb_inj h)
            (fun x hx ↦ by
              rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
              have hxJ : x.1 ∈ J := (Finset.mem_insert.mp x.2).resolve_left fun h ↦
                hne (Subtype.ext h)
              exact ⟨⟨x.1, hxJ⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hsum_split] at hsg
        have hgi0 : g fi = 0 := by
          by_contra hgi_nz
          apply hnotin
          have hinv' : -col i + ∑ j : J, (-(g fi)⁻¹ * g (emb j)) • col j.1 = 0 := by
            calc -col i + ∑ j : J, (-(g fi)⁻¹ * g (emb j)) • col j.1
                = -col i + ∑ j : J, (-(g fi)⁻¹) • (g (emb j) • col j.1) := by
                  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
              _ = (-(g fi)⁻¹) • (g fi • col i + ∑ j : J, g (emb j) • col j.1) := by
                  rw [smul_add, smul_smul,
                    show -(g fi)⁻¹ * g fi = (-1 : ℚ) by field_simp [hgi_nz], neg_one_smul,
                    Finset.smul_sum]
              _ = (-(g fi)⁻¹) • (0 : Sstar → ℚ) := congrArg _ hsg
              _ = 0 := smul_zero _
          have heq : col i = ∑ j : J, (-(g fi)⁻¹ * g (emb j)) • col j.1 := by
            apply eq_of_sub_eq_zero
            calc col i - ∑ j : J, (-(g fi)⁻¹ * g (emb j)) • col j.1
                = -(-col i + ∑ j : J, (-(g fi)⁻¹ * g (emb j)) • col j.1) := by abel
              _ = -0 := congrArg Neg.neg hinv'
              _ = 0 := neg_zero
          rw [heq]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        rw [hgi0, zero_smul, zero_add] at hsg
        have hgJ0 := (Fintype.linearIndependent_iff.mp hJ_ind) (fun j ↦ g (emb j)) hsg
        intro k
        rcases Finset.mem_insert.mp k.2 with hki | hkJ
        · have hkfi : k = fi := Subtype.ext hki
          exact hkfi ▸ hgi0
        · exact hgJ0 ⟨k.1, hkJ⟩
      have hrng : (Set.range fun k : J ↦ col k.1) = Set.range fun k : Fin d ↦ col (idx k) := by
        ext x; simp only [Set.mem_range, Subtype.exists]; constructor
        · rintro ⟨a, ha, rfl⟩
          have : a ∈ Set.range (J.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact ha
          rcases this with ⟨k, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨idx k, J.orderEmbOfFin_mem rfl k, rfl⟩
      rwa [hrng] at hsub_span
  have hrep : ∀ i : Fin (r + 1),
      ∃ q : Fin d → ℚ, col i = ∑ k : Fin d, q k • col (idx k) := fun i ↦ by
    rcases (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hJ_span i) with ⟨q, hq⟩
    exact ⟨q, hq.symm⟩
  choose qCoeff hqCoeff using hrep
  let Q₀ : ℕ := ∏ i : Fin (r + 1), ∏ k : Fin d, (qCoeff i k).den
  have hQ₀_pos : 1 ≤ Q₀ := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ (qCoeff _ _).den_pos
  have hQ₀_mul_int : ∀ i k, ∃ a : ℤ, (Q₀ : ℚ) * qCoeff i k = (a : ℚ) := fun i k ↦ by
    let P : ℕ := (Finset.univ.erase i).prod (fun i' ↦ ∏ k' : Fin d, (qCoeff i' k').den) *
      (Finset.univ.erase k).prod (fun k' ↦ (qCoeff i k').den)
    have hQ₀_eq : Q₀ = P * (qCoeff i k).den := by
      dsimp only [Q₀, P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      ring
    refine ⟨(P : ℤ) * (qCoeff i k).num, ?_⟩
    rw [hQ₀_eq]; push_cast
    rw [mul_assoc, mul_comm ((qCoeff i k).den : ℚ) (qCoeff i k), Rat.mul_den_eq_num]
  choose A hA using fun (p : Fin (r + 1) × Fin d) ↦ hQ₀_mul_int p.1 p.2
  have hrel_eq : ∀ N ∈ Sstar, ∀ i : Fin (r + 1),
      (Q₀ : ℤ) * v N i = ∑ k : Fin d, A (i, k) * v N (idx k) := fun N hN i ↦ by
    have hcol_eval := congrFun (congrArg (fun f ↦ (Q₀ : ℚ) • f) (hqCoeff i)) ⟨N, hN⟩
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hcol_val] at hcol_eval
    have hrat : (((Q₀ : ℤ) * v N i : ℤ) : ℚ) =
        ((∑ k : Fin d, A (i, k) * v N (idx k) : ℤ) : ℚ) := by
      calc (((Q₀ : ℤ) * v N i : ℤ) : ℚ)
          = (Q₀ : ℚ) * (v N i : ℚ) := by push_cast; ring
        _ = (Q₀ : ℚ) * ∑ k : Fin d, qCoeff i k * (v N (idx k) : ℚ) := hcol_eval
        _ = ∑ k : Fin d, ((Q₀ : ℚ) * qCoeff i k) * (v N (idx k) : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin d, ((A (i, k) : ℚ) * (v N (idx k) : ℚ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hA (i, k)]
        _ = ((∑ k : Fin d, A (i, k) * v N (idx k) : ℤ) : ℚ) := by push_cast; rfl
    exact Int.cast_inj.mp hrat
  refine ⟨Sstar, d, idx, Q₀, fun i k ↦ A (i, k), hSstar_sub, hSstar_inf, hd1, hQ₀_pos, hrel_eq, ?_⟩
  intro M
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hno_c : ∀ c ∈ box, c ≠ 0 →
      (Sstar ∩ {N | ∑ k : Fin d, c k * v N (idx k) = 0}).Finite := fun c _ hc0 ↦ by
    by_contra hinf
    let U := Sstar ∩ {N | ∑ k : Fin d, c k * v N (idx k) = 0}
    have hU_sub : U ⊆ Sstar := Set.inter_subset_left
    have hrel_U : rel U = rel Sstar := hrel_max U hU_sub hinf
    let cFull : Fin (r + 1) → ℚ := fun i ↦ if hi : i ∈ Set.range idx then
      (c (Classical.choose hi) : ℚ) else 0
    have hcFull_eval : ∀ N : ℕ,
        ∑ i : Fin (r + 1), cFull i * (v N i : ℚ) =
          ∑ k : Fin d, (c k : ℚ) * (v N (idx k) : ℚ) := fun N ↦ by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image idx) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx.injective h)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : idx k ∈ Set.range idx := ⟨k, rfl⟩
        have hch : Classical.choose hk = k := idx.injective (Classical.choose_spec hk)
        simp only [cFull, hk, ↓reduceDIte, hch]
      · intro i _ hnot
        have hnr : i ∉ Set.range idx := fun h ↦ by
          rcases h with ⟨k, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        simp only [cFull, hnr, ↓reduceDIte, zero_mul]
    have hcFull_U : cFull ∈ rel U := fun N hN ↦ by
      rw [hcFull_eval N]
      exact_mod_cast (hN.2 : ∑ k : Fin d, c k * v N (idx k) = 0)
    rw [hrel_U, ← hkerT, LinearMap.mem_ker] at hcFull_U
    have hlin0 : ∑ k : Fin d, (c k : ℚ) • col (idx k) = 0 := by
      ext ⟨N, hN⟩
      have hN0 := congrFun hcFull_U ⟨N, hN⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hN0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol_val, Pi.zero_apply]
      rw [← hcFull_eval N, hN0]
    have hcoeff0 := (linearIndependent_iff'.mp hidx_ind) Finset.univ (fun k ↦ (c k : ℚ)) hlin0
    apply hc0; ext k; exact Int.cast_inj.mp (hcoeff0 k (Finset.mem_univ k))
  let bad : Set ℕ := ⋃ c ∈ box.filter (fun c ↦ c ≠ 0),
    (Sstar ∩ {N | ∑ k : Fin d, c k * v N (idx k) = 0})
  have hbad_fin : bad.Finite :=
    (Finset.finite_toSet _).biUnion fun c hc ↦ hno_c c (Finset.mem_filter.mp hc).1
      (Finset.mem_filter.mp hc).2
  let N₀ : ℕ := if hbad : bad.Nonempty then hbad_fin.toFinset.max'
    (by simpa [Set.Finite.toFinset] using hbad) + 1 else 0
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N₀, fun N hNge hNS c hc hsum0 k ↦ ?_⟩
  by_contra hck0
  have hc0 : c ≠ 0 := fun h ↦ hck0 (by simp [h])
  have hcbox : c ∈ box := Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_Ioo.mpr (by have := hc j; omega)
  have hNbad : N ∈ bad := Set.mem_biUnion (Finset.mem_filter.mpr ⟨hcbox, hc0⟩) ⟨hNS, hsum0⟩
  have hNlt : N < N₀ := by
    have hne : bad.Nonempty := ⟨N, hNbad⟩
    dsimp only [N₀]; rw [dite_eq_left hne]
    have hle := Finset.le_max' hbad_fin.toFinset N (hbad_fin.mem_toFinset.mpr hNbad)
    omega
  omega

/-- Extract an infinite subset on which `f : ℕ → Finset ℕ` has constant cardinality `k ≤ C` and
canonical ordered enumerations `e N : Fin k → ℕ`. -/
theorem exists_infinite_subset_finset_card_le {S : Set ℕ} (hS : S.Infinite) {C : ℕ}
    {f : ℕ → Finset ℕ} (hf : ∀ N ∈ S, (f N).card ≤ C) :
    ∃ (S' : Set ℕ) (k : ℕ) (e : ℕ → Fin k → ℕ),
      S' ⊆ S ∧ S'.Infinite ∧ k ≤ C ∧
      (∀ N ∈ S', (Finset.univ.image (e N)) = f N ∧ Function.Injective (e N)) := by
  classical
  rcases exists_infinite_subset_const (F := Finset.range (C + 1)) hS
    (fun N hN ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hf N hN))) with
    ⟨k, hk_mem, S', hS'_sub, hS'_inf, hk_eq⟩
  let e : ℕ → Fin k → ℕ := fun N i ↦
    if hN : N ∈ S' then ((f N).orderEmbOfFin (hk_eq N hN)) i else 0
  refine ⟨S', k, e, hS'_sub, hS'_inf, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem),
    fun N hN ↦ ⟨?_, ?_⟩⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, e, hN, ↓reduceDIte]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem (f N) (hk_eq N hN) i
    · intro hx
      have hmem : x ∈ Set.range ((f N).orderEmbOfFin (hk_eq N hN)) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hmem with ⟨i, hi⟩; exact ⟨i, hi⟩
  · intro i₁ i₂ heq
    simp only [e, hN, ↓reduceDIte] at heq
    exact ((f N).orderEmbOfFin (hk_eq N hN)).injective heq

/-- Second-derivative test at `γ_r = 2πr / D`: if `|a(t) + s₁(t)| ≤ |a(t) - s₂(t)|` for all
`t : ℝ`, then `∑_{r < D} a(γ_r) (s₁''(γ_r) + s₂''(γ_r)) ≤ 0`. -/
theorem prop2_deriv_sum_nonpos {D : ℕ} (hD : 0 < D) (ε : ℕ → ℤ)
    (Λ₁ Λ₂ : Finset ℕ) (p₁ p₂ : ℕ → ℕ)
    (hle : ∀ t : ℝ,
      |prop2BaseSine D ε t + prop2ShiftSine D ε Λ₁ p₁ t| ≤
        |prop2BaseSine D ε t - prop2ShiftSine D ε Λ₂ p₂ t|) :
    ∑ r ∈ Finset.range D,
      prop2BaseSine D ε (2 * Real.pi * r / D) *
        (deriv (deriv (fun t ↦ prop2ShiftSine D ε Λ₁ p₁ t)) (2 * Real.pi * r / D) +
         deriv (deriv (fun t ↦ prop2ShiftSine D ε Λ₂ p₂ t)) (2 * Real.pi * r / D)) ≤ 0 := by
  let a : ℝ → ℝ := prop2BaseSine D ε
  let s₁ : ℝ → ℝ := prop2ShiftSine D ε Λ₁ p₁
  let s₂ : ℝ → ℝ := prop2ShiftSine D ε Λ₂ p₂
  let h : ℝ → ℝ := fun t ↦ (a t + s₁ t) ^ 2 - (a t - s₂ t) ^ 2
  have ha_d : ∃ a₁ a₂ : ℝ → ℝ,
      (∀ t, HasDerivAt a (a₁ t) t) ∧ (∀ t, HasDerivAt a₁ (a₂ t) t) ∧ Continuous a₂ := by
    let a₁ : ℝ → ℝ := fun t ↦ 2 * ∑ m ∈ Finset.Icc 1 (D / 2),
      (ε m : ℝ) * (m : ℝ) * Real.cos ((m : ℝ) * t)
    let a₂ : ℝ → ℝ := fun t ↦ 2 * ∑ m ∈ Finset.Icc 1 (D / 2),
      -((ε m : ℝ) * (m : ℝ) ^ 2 * Real.sin ((m : ℝ) * t))
    refine ⟨a₁, a₂, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · have ha_fn : a = fun t ↦ 2 * ∑ m ∈ Finset.Icc 1 (D / 2),
          (ε m : ℝ) * Real.sin ((m : ℝ) * t) := funext (prop2BaseSine_apply D ε)
      rw [ha_fn]
      refine (HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul (2 : ℝ)
      have hl : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      exact (((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t hl).const_mul (ε m : ℝ)).congr_deriv
        (by ring)
    · refine (HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul (2 : ℝ)
      have hl : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      have hc := ((Real.hasDerivAt_cos ((m : ℝ) * t)).comp t hl).const_mul ((ε m : ℝ) * (m : ℝ))
      exact hc.congr_deriv (by ring)
    · dsimp only [a₂]
      refine continuous_const.mul (continuous_finsetSum _ fun m _ ↦ ?_)
      exact (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg
  rcases ha_d with ⟨a₁, a₂, ha1, ha2, hc_a2⟩
  let shiftDeriv : Finset ℕ → (ℕ → ℕ) → ℝ → ℝ := fun Λ pS t ↦
    ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
      ((m : ℝ) * Real.cos ((m : ℝ) * t) -
        (((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) *
          Real.cos ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * t))
  let shiftDeriv2 : Finset ℕ → (ℕ → ℕ) → ℝ → ℝ := fun Λ pS t ↦
    ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
      (-((m : ℝ) ^ 2 * Real.sin ((m : ℝ) * t)) +
        (((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) ^ 2 *
          Real.sin ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * t))
  have hs_d : ∀ (Λ : Finset ℕ) (pS : ℕ → ℕ),
      (∀ t, HasDerivAt (prop2ShiftSine D ε Λ pS) (shiftDeriv Λ pS t) t) ∧
      (∀ t, HasDerivAt (shiftDeriv Λ pS) (shiftDeriv2 Λ pS t) t) := fun Λ pS ↦ by
    constructor <;> intro t
    · have hs_fn : prop2ShiftSine D ε Λ pS = fun t ↦ ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
          (Real.sin ((m : ℝ) * t) - Real.sin ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * t)) :=
        funext fun t ↦ by simp [prop2ShiftSine_apply]
      rw [hs_fn]
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hl1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      have hl2 : HasDerivAt (fun x : ℝ ↦ (((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * x)
          ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ))
      have h1 := (Real.hasDerivAt_sin ((m : ℝ) * t)).comp t hl1
      have h2 := (Real.hasDerivAt_sin ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * t)).comp t hl2
      exact ((h1.sub h2).const_mul ((-2 * ε (m % D) : ℤ) : ℝ)).congr_deriv (by ring)
    · refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hl1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      have hl2 : HasDerivAt (fun x : ℝ ↦ (((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * x)
          ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ))
      have h1 := ((Real.hasDerivAt_cos ((m : ℝ) * t)).comp t hl1).const_mul (m : ℝ)
      have h2 := ((Real.hasDerivAt_cos ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * t)).comp t
        hl2).const_mul ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ))
      exact ((h1.sub h2).const_mul ((-2 * ε (m % D) : ℤ) : ℝ)).congr_deriv (by ring)
  rcases hs_d Λ₁ p₁ with ⟨hs₁1, hs₁2⟩
  rcases hs_d Λ₂ p₂ with ⟨hs₂1, hs₂2⟩
  let f : ℝ → ℝ := fun t ↦ a t + s₁ t
  let g : ℝ → ℝ := fun t ↦ a t - s₂ t
  let f₁ : ℝ → ℝ := fun t ↦ a₁ t + shiftDeriv Λ₁ p₁ t
  let f₂ : ℝ → ℝ := fun t ↦ a₂ t + shiftDeriv2 Λ₁ p₁ t
  let g₁ : ℝ → ℝ := fun t ↦ a₁ t - shiftDeriv Λ₂ p₂ t
  let g₂ : ℝ → ℝ := fun t ↦ a₂ t - shiftDeriv2 Λ₂ p₂ t
  let h₁ : ℝ → ℝ := fun t ↦ 2 * f t * f₁ t - 2 * g t * g₁ t
  let h₂ : ℝ → ℝ := fun t ↦
    2 * f₁ t ^ 2 + 2 * f t * f₂ t - (2 * g₁ t ^ 2 + 2 * g t * g₂ t)
  have hh1 : ∀ t, HasDerivAt h (h₁ t) t := fun t ↦ by
    have hf : HasDerivAt f (f₁ t) t := (ha1 t).add (hs₁1 t)
    have hg : HasDerivAt g (g₁ t) t := (ha1 t).sub (hs₂1 t)
    have hpow := (hf.pow 2).sub (hg.pow 2)
    refine hpow.congr_deriv ?_
    change 2 * f t ^ 1 * f₁ t - 2 * g t ^ 1 * g₁ t = h₁ t
    dsimp only [h₁]; ring
  have hh2 : ∀ t, HasDerivAt h₁ (h₂ t) t := fun t ↦ by
    have hf : HasDerivAt f (f₁ t) t := (ha1 t).add (hs₁1 t)
    have hf' : HasDerivAt f₁ (f₂ t) t := (ha2 t).add (hs₁2 t)
    have hg : HasDerivAt g (g₁ t) t := (ha1 t).sub (hs₂1 t)
    have hg' : HasDerivAt g₁ (g₂ t) t := (ha2 t).sub (hs₂2 t)
    have hd_f : HasDerivAt (fun x ↦ 2 * f x * f₁ x) (2 * f₁ t ^ 2 + 2 * f t * f₂ t) t := by
      have hm := (hf.const_mul (2 : ℝ)).mul hf'
      refine hm.congr_deriv ?_
      change 2 * f₁ t * f₁ t + 2 * f t * f₂ t = 2 * f₁ t ^ 2 + 2 * f t * f₂ t
      ring
    have hd_g : HasDerivAt (fun x ↦ 2 * g x * g₁ x) (2 * g₁ t ^ 2 + 2 * g t * g₂ t) t := by
      have hm := (hg.const_mul (2 : ℝ)).mul hg'
      refine hm.congr_deriv ?_
      change 2 * g₁ t * g₁ t + 2 * g t * g₂ t = 2 * g₁ t ^ 2 + 2 * g t * g₂ t
      ring
    exact hd_f.sub hd_g
  have hle_h : ∀ t, h t ≤ 0 := fun t ↦ by
    have hs := sq_le_sq.mpr (hle t)
    dsimp only [h]; linarith
  have hs_zero_gamma : ∀ (Λ : Finset ℕ) (pS : ℕ → ℕ) (r : ℕ),
      prop2ShiftSine D ε Λ pS (2 * Real.pi * r / D) = 0 := fun Λ pS r ↦ by
    rw [prop2ShiftSine_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hD_ne : (D : ℝ) ≠ 0 := by positivity
    have hsin_eq : Real.sin ((((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) *
        (2 * Real.pi * (r : ℝ) / (D : ℝ))) =
        Real.sin ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) := by
      have hang : (((m : ℤ) - (pS m : ℤ) * D : ℤ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) =
          (m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) +
            ((-(pS m : ℤ) * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hD_ne]; ring
      rw [hang, Real.sin_add_int_mul_two_pi]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul] at hsin_eq ⊢
    rw [hsin_eq, sub_self, mul_zero]
  have hderiv_eq : ∀ Λ pS t, deriv (deriv (fun x ↦ prop2ShiftSine D ε Λ pS x)) t =
      shiftDeriv2 Λ pS t := fun Λ pS t ↦ by
    have h1 : deriv (prop2ShiftSine D ε Λ pS) = shiftDeriv Λ pS :=
      funext fun x ↦ (hs_d Λ pS).1 x |>.deriv
    rw [h1]
    exact ((hs_d Λ pS).2 t).deriv
  have hc_h2 : Continuous h₂ := by
    have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
      ((ha1 t).add (hs₁1 t)).continuousAt
    have hcg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦
      ((ha1 t).sub (hs₂1 t)).continuousAt
    have hcf1 : Continuous f₁ := continuous_iff_continuousAt.mpr fun t ↦
      ((ha2 t).add (hs₁2 t)).continuousAt
    have hcg1 : Continuous g₁ := continuous_iff_continuousAt.mpr fun t ↦
      ((ha2 t).sub (hs₂2 t)).continuousAt
    have hc_s2 : ∀ (Λ : Finset ℕ) (pS : ℕ → ℕ), Continuous (shiftDeriv2 Λ pS) := fun Λ pS ↦ by
      dsimp only [shiftDeriv2]
      refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hcf2 : Continuous f₂ := hc_a2.add (hc_s2 Λ₁ p₁)
    have hcg2 : Continuous g₂ := hc_a2.sub (hc_s2 Λ₂ p₂)
    exact ((continuous_const.mul (hcf1.pow 2)).add ((continuous_const.mul hcf).mul hcf2)).sub
      ((continuous_const.mul (hcg1.pow 2)).add ((continuous_const.mul hcg).mul hcg2))
  have hterm_nonpos : ∀ r ∈ Finset.range D,
      prop2BaseSine D ε (2 * Real.pi * r / D) *
        (deriv (deriv (fun t ↦ prop2ShiftSine D ε Λ₁ p₁ t)) (2 * Real.pi * r / D) +
         deriv (deriv (fun t ↦ prop2ShiftSine D ε Λ₂ p₂ t)) (2 * Real.pi * r / D)) ≤ 0 := by
    intro r _
    set γ : ℝ := 2 * Real.pi * r / D
    have hs10 : s₁ γ = 0 := hs_zero_gamma Λ₁ p₁ r
    have hs20 : s₂ γ = 0 := hs_zero_gamma Λ₂ p₂ r
    have hfγ : f γ = a γ := by simp [f, hs10]
    have hgγ : g γ = a γ := by simp [g, hs20]
    have hh0 : h γ = 0 := by simp [h, hs10, hs20]
    rcases double_root_second_deriv_le hh1 hh2 hc_h2 hle_h hh0 with ⟨hd1, hd2⟩
    rw [hderiv_eq Λ₁ p₁ γ, hderiv_eq Λ₂ p₂ γ]
    by_cases ha0 : a γ = 0
    · change a γ * (shiftDeriv2 Λ₁ p₁ γ + shiftDeriv2 Λ₂ p₂ γ) ≤ 0
      rw [ha0, zero_mul]
    · have hfg_eq : f₁ γ = g₁ γ := by
        have hd1' : 2 * a γ * (f₁ γ - g₁ γ) = 0 := by
          dsimp only [h₁] at hd1; rw [hfγ, hgγ] at hd1; linarith
        have hnz : 2 * a γ ≠ 0 := mul_ne_zero two_ne_zero ha0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hd1').resolve_left hnz)
      have hd2' : 2 * a γ * (f₂ γ - g₂ γ) ≤ 0 := by
        dsimp only [h₂] at hd2; rw [hfγ, hgγ, hfg_eq] at hd2; linarith
      have hdiff_fg : f₂ γ - g₂ γ = shiftDeriv2 Λ₁ p₁ γ + shiftDeriv2 Λ₂ p₂ γ := by
        dsimp only [f₂, g₂]; ring
      rw [hdiff_fg] at hd2'
      linarith
  exact Finset.sum_nonpos hterm_nonpos

end

end Papers.arxiv_2312_04454
