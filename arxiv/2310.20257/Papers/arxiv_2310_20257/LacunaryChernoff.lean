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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Riesz-Product MGF and Sharp Chernoff Tail Bounds for Lacunary Cosine Sums

This module develops the block Riesz-product moment generating function and sharp two-sided
Chernoff tail bounds for Hadamard lacunary cosine sums `∑ k, cos(2π a_k x)` with arbitrary gap
ratio `q > 1`, supporting Section 4 of Christoph Aistleitner, Lorenz Frühwirth, and Joscha
Prochno, *Diophantine conditions in the law of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`).

## Main declarations

* `Papers.arxiv_2310_20257.IsSupportedCosPoly`,
  `Papers.arxiv_2310_20257.isSupportedCosPoly_def`,
  `Papers.arxiv_2310_20257.isSupportedCosPoly_iff`,
  `Papers.arxiv_2310_20257.integral_prod_separated_cosPoly_eq`: frequency-supported cosine
  polynomials and exact Riesz-product constant-mode identity
  `∫_0^1 ∏_{r < M} g_r(x) dx = ∏_{r < M} c_r` under additive frequency separation
  `∑_{s < r} U_s < L_r`.
* `Papers.arxiv_2310_20257.exp_le_exp_cube_mul_quad`,
  `Papers.arxiv_2310_20257.isSupportedCosPoly_quad_lacunary_block`,
  `Papers.arxiv_2310_20257.intervalIntegral_exp_lacunaryCosBlocks_le`: cubic-error quadratic
  exponential upper bound for `|u| ≤ 1 / 2` and block Riesz-product MGF estimate for `G`-separated
  Hadamard lacunary cosine blocks.
* `Papers.arxiv_2310_20257.exists_lacunaryCosSum_chernoff`,
  `Papers.arxiv_2310_20257.exists_lacunaryCosSum_chernoff_Icc_div`: sharp two-sided `(1 - η)`
  Gaussian-exponent Chernoff tail bound `≤ 4 * exp(-(1 - η) λ² / n)` for any contiguous block
  `Finset.Ioc M (M + n)` of a `q`-lacunary integer sequence (`q > 1`, `0 < η < 1 / 2`), on `[0, 1]`
  and on arbitrary equipartition cells `[b / D, (b + 1) / D]` when `D ∣ a_k`.
* `Papers.arxiv_2310_20257.exists_pow_gt_of_one_lt`,
  `Papers.arxiv_2310_20257.volume_real_Icc_cell_eq_div_of_periodic`,
  `Papers.arxiv_2310_20257.shiftedDivSeq`,
  `Papers.arxiv_2310_20257.shiftedDivSeq_lacunary_props`: shared exponential-growth, periodic
  cell
  rescaling, and shifted divisor-quotient sequence helpers used by the dyadic-tree maximal
  inequality in `Papers.arxiv_2310_20257.DyadicMaximal`.

## Source correspondence

* `LiL_Lacunary.tex`:
  - Section 1 (`\label{had}`, `\label{erd-gal}`) and Section 4 (`\label{erd-gal-2}`):
    `Papers.arxiv_2310_20257.IsSupportedCosPoly`,
    `Papers.arxiv_2310_20257.integral_prod_separated_cosPoly_eq`,
    `Papers.arxiv_2310_20257.exp_le_exp_cube_mul_quad`,
    `Papers.arxiv_2310_20257.intervalIntegral_exp_lacunaryCosBlocks_le`,
    `Papers.arxiv_2310_20257.exists_lacunaryCosSum_chernoff`,
    `Papers.arxiv_2310_20257.exists_lacunaryCosSum_chernoff_Icc_div`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_20257

/-! ### 1. Frequency-Separated Block Riesz Product Identity -/

/-- A function `g : ℝ → ℝ` is a cosine polynomial with constant term `c` and nonzero natural
frequencies supported in `[L, U]` if there exist a finite support `S : Finset ℕ` and coefficients
`α : ℕ → ℝ` such that every `ν ∈ S` satisfies `L ≤ ν ∧ ν ≤ U` and
`g x = c + ∑ ν ∈ S, α ν * cos(2π ν x)` for all `x : ℝ`. -/
def IsSupportedCosPoly (g : ℝ → ℝ) (c : ℝ) (L U : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (α : ℕ → ℝ),
    (∀ ν ∈ S, L ≤ ν ∧ ν ≤ U) ∧
    ∀ x : ℝ, g x = c + ∑ ν ∈ S, α ν * Real.cos (2 * Real.pi * (ν : ℝ) * x)

/-- Definitional equality for `IsSupportedCosPoly`. -/
theorem isSupportedCosPoly_def (g : ℝ → ℝ) (c : ℝ) (L U : ℕ) :
    IsSupportedCosPoly g c L U =
      ∃ (S : Finset ℕ) (α : ℕ → ℝ),
        (∀ ν ∈ S, L ≤ ν ∧ ν ≤ U) ∧
        ∀ x : ℝ, g x = c + ∑ ν ∈ S, α ν * Real.cos (2 * Real.pi * (ν : ℝ) * x) := by
  rfl

/-- Unfolding equivalence for `IsSupportedCosPoly`. -/
@[simp, grind =]
theorem isSupportedCosPoly_iff {g : ℝ → ℝ} {c : ℝ} {L U : ℕ} :
    IsSupportedCosPoly g c L U ↔
      ∃ (S : Finset ℕ) (α : ℕ → ℝ),
        (∀ ν ∈ S, L ≤ ν ∧ ν ≤ U) ∧
        ∀ x : ℝ, g x = c + ∑ ν ∈ S, α ν * Real.cos (2 * Real.pi * (ν : ℝ) * x) := by
  rfl

private lemma cos_two_pi_mul_cos_two_pi_of_le {μ ν : ℕ} (hμν : μ ≤ ν) (x : ℝ) :
    Real.cos (2 * Real.pi * (μ : ℝ) * x) * Real.cos (2 * Real.pi * (ν : ℝ) * x) =
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((ν + μ : ℕ) : ℝ) * x) +
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((ν - μ : ℕ) : ℝ) * x) := by
  have h1 : 2 * Real.pi * ((ν + μ : ℕ) : ℝ) * x =
      (2 * Real.pi * (ν : ℝ) * x) + (2 * Real.pi * (μ : ℝ) * x) := by
    rw [Nat.cast_add]; ring
  have h2 : 2 * Real.pi * ((ν - μ : ℕ) : ℝ) * x =
      (2 * Real.pi * (ν : ℝ) * x) - (2 * Real.pi * (μ : ℝ) * x) := by
    rw [Nat.cast_sub hμν]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

private lemma intervalIntegral_cos_two_pi_nat_mul_pos {ν : ℕ} (hν : 1 ≤ ν) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (ν : ℝ) * x) = 0 := by
  have hcomp := intervalIntegral.integral_comp_mul_right
    (f := fun θ : ℝ ↦ Real.cos (((2 * (ν : ℤ) : ℤ) : ℝ) * θ)) Real.pi_ne_zero (a := 0) (b := 1)
  have hfn : (fun x : ℝ ↦ Real.cos (((2 * (ν : ℤ) : ℤ) : ℝ) * (x * Real.pi))) =
      fun x : ℝ ↦ Real.cos (2 * Real.pi * (ν : ℝ) * x) := by
    ext x; congr 1; push_cast; ring
  have hne : (2 * (ν : ℤ) : ℤ) ≠ 0 := by omega
  rw [← hfn, hcomp, zero_mul, one_mul, TauCeti.integral_cos_int_mul (2 * (ν : ℤ)),
    ite_eq_right hne, smul_zero]

/-- Constant functions belong to `IsSupportedCosPoly` with empty harmonic support. -/
theorem IsSupportedCosPoly.const (c : ℝ) (L U : ℕ) :
    IsSupportedCosPoly (fun _ : ℝ ↦ c) c L U :=
  ⟨∅, 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ ↦ by simp⟩

/-- Pointwise congruence preserves `IsSupportedCosPoly`. -/
theorem IsSupportedCosPoly.congr {f g : ℝ → ℝ} {c : ℝ} {L U : ℕ}
    (hf : IsSupportedCosPoly f c L U) (hfg : ∀ x, f x = g x) :
    IsSupportedCosPoly g c L U := by
  obtain ⟨S, α, hS, hf_eq⟩ := hf
  exact ⟨S, α, hS, fun x ↦ (hfg x).symm.trans (hf_eq x)⟩

/-- Monotonicity of frequency bounds for `IsSupportedCosPoly`. -/
theorem IsSupportedCosPoly.mono {g : ℝ → ℝ} {c : ℝ} {L U L' U' : ℕ}
    (hg : IsSupportedCosPoly g c L U) (hL : L' ≤ L) (hU : U ≤ U') :
    IsSupportedCosPoly g c L' U' := by
  obtain ⟨S, α, hS, hg_eq⟩ := hg
  exact ⟨S, α, fun ν hν ↦ ⟨hL.trans (hS ν hν).1, (hS ν hν).2.trans hU⟩, hg_eq⟩

/-- Addition of two `IsSupportedCosPoly` functions adds their constant modes and takes the minimum
and maximum of their frequency bounds. -/
theorem IsSupportedCosPoly.add {f g : ℝ → ℝ} {cf cg : ℝ} {Lf Uf Lg Ug : ℕ}
    (hf : IsSupportedCosPoly f cf Lf Uf) (hg : IsSupportedCosPoly g cg Lg Ug) :
    IsSupportedCosPoly (fun x ↦ f x + g x) (cf + cg) (min Lf Lg) (max Uf Ug) := by
  classical
  obtain ⟨Sf, αf, hSf, hf_eq⟩ := hf
  obtain ⟨Sg, αg, hSg, hg_eq⟩ := hg
  refine ⟨Sf ∪ Sg,
    fun ν ↦ (if ν ∈ Sf then αf ν else 0) + (if ν ∈ Sg then αg ν else 0), ?_, fun x ↦ ?_⟩
  · intro ν hν
    rcases Finset.mem_union.mp hν with h1 | h2
    · exact ⟨(min_le_left _ _).trans (hSf ν h1).1, (hSf ν h1).2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hSg ν h2).1, (hSg ν h2).2.trans (le_max_right _ _)⟩
  · have h1 : ∑ ν ∈ Sf ∪ Sg, (if ν ∈ Sf then αf ν else 0) * Real.cos (2 * Real.pi * (ν : ℝ) * x) =
        ∑ ν ∈ Sf, αf ν * Real.cos (2 * Real.pi * (ν : ℝ) * x) := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
      · intro ν _ hnot; simp [hnot]
    have h2 : ∑ ν ∈ Sf ∪ Sg, (if ν ∈ Sg then αg ν else 0) * Real.cos (2 * Real.pi * (ν : ℝ) * x) =
        ∑ ν ∈ Sg, αg ν * Real.cos (2 * Real.pi * (ν : ℝ) * x) := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
      · intro ν _ hnot; simp [hnot]
    have hdistrib : ∑ ν ∈ Sf ∪ Sg,
        ((if ν ∈ Sf then αf ν else 0) + (if ν ∈ Sg then αg ν else 0)) *
          Real.cos (2 * Real.pi * (ν : ℝ) * x) =
        (∑ ν ∈ Sf ∪ Sg, (if ν ∈ Sf then αf ν else 0) * Real.cos (2 * Real.pi * (ν : ℝ) * x)) +
        (∑ ν ∈ Sf ∪ Sg, (if ν ∈ Sg then αg ν else 0) * Real.cos (2 * Real.pi * (ν : ℝ) * x)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
    dsimp only
    rw [hf_eq x, hg_eq x, hdistrib, h1, h2]
    ring

/-- Scalar multiplication of an `IsSupportedCosPoly` function scales its constant mode. -/
theorem IsSupportedCosPoly.const_mul (a : ℝ) {g : ℝ → ℝ} {c : ℝ} {L U : ℕ}
    (hg : IsSupportedCosPoly g c L U) :
    IsSupportedCosPoly (fun x ↦ a * g x) (a * c) L U := by
  obtain ⟨S, α, hS, hg_eq⟩ := hg
  refine ⟨S, fun ν ↦ a * α ν, hS, fun x ↦ ?_⟩
  dsimp only
  rw [hg_eq x, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite sums of `IsSupportedCosPoly` functions sharing the same frequency window `[L, U]` stay
supported in `[L, U]` with summed constant mode. -/
theorem IsSupportedCosPoly.finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {c : ι → ℝ} {L U : ℕ} (hg : ∀ i ∈ s, IsSupportedCosPoly (g i) (c i) L U) :
    IsSupportedCosPoly (fun x ↦ ∑ i ∈ s, g i x) (∑ i ∈ s, c i) L U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSupportedCosPoly.const 0 L U
  | insert a s ha ih =>
    have hadd := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [min_self, max_self, ← Finset.sum_insert ha] at hadd
    exact hadd.congr fun x ↦ (Finset.sum_insert (f := fun i ↦ g i x) ha).symm

/-- Single cosine mode `x ↦ cos(2π ν x)` belongs to `IsSupportedCosPoly` on `[L, U]` whenever
`L ≤ ν ≤ U`. -/
theorem IsSupportedCosPoly.cos_single {ν L U : ℕ} (hL : L ≤ ν) (hU : ν ≤ U) :
    IsSupportedCosPoly (fun x ↦ Real.cos (2 * Real.pi * (ν : ℝ) * x)) 0 L U := by
  refine ⟨{ν}, fun _ ↦ 1, fun μ hμ ↦ ?_, fun x ↦ by simp⟩
  rw [Finset.mem_singleton.mp hμ]
  exact ⟨hL, hU⟩

/-- Product of two `IsSupportedCosPoly` functions when `U₁ < L₂`: zero new constant terms are
created, so the constant mode is `c₁ * c₂` and all nonzero modes lie in `[1, U₁ + U₂]`. -/
theorem IsSupportedCosPoly.mul_of_lt {f g : ℝ → ℝ} {c₁ c₂ : ℝ} {L₁ U₁ L₂ U₂ : ℕ}
    (hf : IsSupportedCosPoly f c₁ L₁ U₁) (hg : IsSupportedCosPoly g c₂ L₂ U₂)
    (hL₁ : 1 ≤ L₁) (hsep : U₁ < L₂) :
    IsSupportedCosPoly (fun x ↦ f x * g x) (c₁ * c₂) 1 (U₁ + U₂) := by
  obtain ⟨S₁, α₁, hS₁, hf_eq⟩ := hf
  obtain ⟨S₂, α₂, hS₂, hg_eq⟩ := hg
  have hterm1 : IsSupportedCosPoly
      (fun x ↦ c₁ * c₂ + c₁ * ∑ ν ∈ S₂, α₂ ν * Real.cos (2 * Real.pi * (ν : ℝ) * x))
      (c₁ * c₂) 1 (U₁ + U₂) := by
    have hg0 : IsSupportedCosPoly
        (fun x ↦ ∑ ν ∈ S₂, α₂ ν * Real.cos (2 * Real.pi * (ν : ℝ) * x)) 0 L₂ U₂ :=
      ⟨S₂, α₂, hS₂, fun _ ↦ by simp⟩
    have hadd := (IsSupportedCosPoly.const (c₁ * c₂) 1 (U₁ + U₂)).add
      ((hg0.const_mul c₁).mono (by omega : 1 ≤ L₂) (Nat.le_add_left U₂ U₁))
    rw [min_self, max_self, mul_zero, add_zero] at hadd
    exact hadd
  have hterm2 : IsSupportedCosPoly
      (fun x ↦ c₂ * ∑ μ ∈ S₁, α₁ μ * Real.cos (2 * Real.pi * (μ : ℝ) * x)) 0 1 (U₁ + U₂) := by
    have hf0 : IsSupportedCosPoly
        (fun x ↦ ∑ μ ∈ S₁, α₁ μ * Real.cos (2 * Real.pi * (μ : ℝ) * x)) 0 L₁ U₁ :=
      ⟨S₁, α₁, hS₁, fun _ ↦ by simp⟩
    simpa [mul_zero] using (hf0.const_mul c₂).mono hL₁ (Nat.le_add_right U₁ U₂)
  have hcross : IsSupportedCosPoly
      (fun x ↦ ∑ p ∈ S₁ ×ˢ S₂, (α₁ p.1 * α₂ p.2) *
        (Real.cos (2 * Real.pi * (p.1 : ℝ) * x) * Real.cos (2 * Real.pi * (p.2 : ℝ) * x)))
      0 1 (U₁ + U₂) := by
    have hp : ∀ p ∈ S₁ ×ˢ S₂, IsSupportedCosPoly
        (fun x ↦ (α₁ p.1 * α₂ p.2) *
          (Real.cos (2 * Real.pi * (p.1 : ℝ) * x) * Real.cos (2 * Real.pi * (p.2 : ℝ) * x)))
        0 1 (U₁ + U₂) := by
      rintro ⟨μ, ν⟩ hp_mem
      rw [Finset.mem_product] at hp_mem
      have hμ := hS₁ μ hp_mem.1; have hν := hS₂ ν hp_mem.2
      have hlt : μ < ν := lt_of_le_of_lt hμ.2 (lt_of_lt_of_le hsep hν.1)
      have hc1 : IsSupportedCosPoly
          (fun x ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((ν + μ : ℕ) : ℝ) * x)) 0 1 (U₁ + U₂) := by
        simpa using (IsSupportedCosPoly.cos_single (ν := ν + μ) (L := 1) (U := U₁ + U₂)
          (by omega) (by omega)).const_mul (1 / 2)
      have hc2 : IsSupportedCosPoly
          (fun x ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((ν - μ : ℕ) : ℝ) * x)) 0 1 (U₁ + U₂) := by
        simpa using (IsSupportedCosPoly.cos_single (ν := ν - μ) (L := 1) (U := U₁ + U₂)
          (by omega) (by omega)).const_mul (1 / 2)
      have hsum := hc1.add hc2
      rw [min_self, max_self, add_zero] at hsum
      have hscaled := hsum.const_mul (α₁ μ * α₂ ν)
      rw [mul_zero] at hscaled
      exact hscaled.congr fun x ↦ by rw [← cos_two_pi_mul_cos_two_pi_of_le hlt.le x]
    simpa using IsSupportedCosPoly.finset_sum (S₁ ×ˢ S₂) hp
  have h12 := hterm1.add hterm2
  rw [min_self, max_self, add_zero] at h12
  have h123 := h12.add hcross
  rw [min_self, max_self, add_zero] at h123
  refine h123.congr fun x ↦ ?_
  rw [hf_eq x, hg_eq x, Finset.sum_product]
  have hprod_sum :
      (∑ μ ∈ S₁, α₁ μ * Real.cos (2 * Real.pi * (μ : ℝ) * x)) *
      (∑ ν ∈ S₂, α₂ ν * Real.cos (2 * Real.pi * (ν : ℝ) * x)) =
      ∑ μ ∈ S₁, ∑ ν ∈ S₂, (α₁ μ * α₂ ν) *
        (Real.cos (2 * Real.pi * (μ : ℝ) * x) * Real.cos (2 * Real.pi * (ν : ℝ) * x)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  linarith [hprod_sum]

/-- If `g` belongs to `IsSupportedCosPoly g c L U` with `1 ≤ L`, then `∫_0^1 g(x) dx = c`. -/
theorem IsSupportedCosPoly.intervalIntegral_eq {g : ℝ → ℝ} {c : ℝ} {L U : ℕ}
    (hg : IsSupportedCosPoly g c L U) (hL : 1 ≤ L) :
    ∫ x in (0 : ℝ)..1, g x = c := by
  obtain ⟨S, α, hS, hg_eq⟩ := hg
  rw [funext hg_eq, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsum : ∫ x in (0 : ℝ)..1,
      ∑ ν ∈ S, α ν * Real.cos (2 * Real.pi * (ν : ℝ) * x) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun ν _ ↦
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_cos_two_pi_nat_mul_pos (hL.trans (hS ν hν).1), mul_zero]
  simp [hsum]

/-- Iterated Riesz product closure under additive frequency separation `∑_{s < r} U_s < L_r`. -/
theorem isSupportedCosPoly_prod_range {M : ℕ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {L U : ℕ → ℕ}
    (hg : ∀ r < M, IsSupportedCosPoly (g r) (c r) (L r) (U r))
    (hL : ∀ r < M, 1 ≤ L r)
    (hsep : ∀ r < M, ∑ s ∈ Finset.range r, U s < L r) :
    IsSupportedCosPoly (fun x ↦ ∏ r ∈ Finset.range M, g r x)
      (∏ r ∈ Finset.range M, c r) 1 (∑ r ∈ Finset.range M, U r) := by
  induction M with
  | zero => simpa using IsSupportedCosPoly.const 1 1 0
  | succ m ih =>
    have hprev := ih (fun r hr ↦ hg r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hL r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hsep r (Nat.lt_succ_of_lt hr))
    have hmul := hprev.mul_of_lt (hg m (Nat.lt_succ_self m)) le_rfl (hsep m (Nat.lt_succ_self m))
    rw [← Finset.prod_range_succ, ← Finset.sum_range_succ] at hmul
    exact hmul.congr fun x ↦ (Finset.prod_range_succ (fun r ↦ g r x) m).symm

/-- **Frequency-Separated Block Riesz Product Identity**: if `g r` (`r < M`) are cosine polynomials
with constant modes `c r` and nonzero frequencies in `[L r, U r]` satisfying `1 ≤ L r` and
`∑ s ∈ Finset.range r, U s < L r`, then `∫_0^1 ∏_{r < M} g r x dx = ∏_{r < M} c r`. -/
theorem integral_prod_separated_cosPoly_eq {M : ℕ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {L U : ℕ → ℕ}
    (hg : ∀ r < M, IsSupportedCosPoly (g r) (c r) (L r) (U r))
    (hL : ∀ r < M, 1 ≤ L r)
    (hsep : ∀ r < M, ∑ s ∈ Finset.range r, U s < L r) :
    ∫ x in (0 : ℝ)..1, (∏ r ∈ Finset.range M, g r x) = ∏ r ∈ Finset.range M, c r :=
  (isSupportedCosPoly_prod_range hg hL hsep).intervalIntegral_eq le_rfl

/-! ### 2. Block Riesz Product MGF for Hadamard Lacunary Cosine Sums -/

/-- **Cubic-error quadratic exponential bound**: for every real `u` with `|u| ≤ 1 / 2`,
`exp u ≤ exp (|u| ^ 3) * (1 + u + u ^ 2 / 2)`. -/
theorem exp_le_exp_cube_mul_quad {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp u ≤ Real.exp (|u| ^ 3) * (1 + u + u ^ 2 / 2) := by
  have hb := Real.exp_bound (hu.trans (by norm_num)) (n := 3) (by decide)
  have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  have hrhs : |u| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) =
      (2 / 9 : ℝ) * |u| ^ 3 := by
    norm_num [Nat.factorial]; ring
  rw [hsum, hrhs] at hb
  have hexp_le : Real.exp u ≤ 1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * |u| ^ 3 := by
    linarith [(abs_sub_le_iff.mp hb).1]
  have hquad_ge : (1 / 2 : ℝ) ≤ 1 + u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u + 1)]
  have hcube_nn : 0 ≤ |u| ^ 3 := by positivity
  have hstep1 : 1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * |u| ^ 3 ≤
      (1 + |u| ^ 3) * (1 + u + u ^ 2 / 2) := by nlinarith
  have hstep2 : (1 + |u| ^ 3) * (1 + u + u ^ 2 / 2) ≤
      Real.exp (|u| ^ 3) * (1 + u + u ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|u| ^ 3)]) (by linarith)
  exact hexp_le.trans (hstep1.trans hstep2)

private lemma pow_add_mul_le_of_lacunary_nat {a : ℕ → ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) :
    q ^ d * (a j : ℝ) ≤ (a (j + d) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      q ^ (d + 1) * (a j : ℝ) = q * (q ^ d * (a j : ℝ)) := by rw [pow_succ']; ring
      _ ≤ q * (a (j + d) : ℝ) := mul_le_mul_of_nonneg_left ih hq0
      _ ≤ (a (j + d + 1) : ℝ) := hstep (j + d) (Nat.le_add_right_of_le hj)

private lemma strictMonoOn_Ici_one_of_lacunary_nat {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    StrictMonoOn a (Set.Ici 1) := by
  intro j hj k _ hjk
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, k = j + d :=
    ⟨k - j, Nat.sub_pos_of_lt hjk, (Nat.add_sub_of_le hjk.le).symm⟩
  have hlt : (a j : ℝ) < (a (j + d) : ℝ) := by
    calc
      (a j : ℝ) = 1 * (a j : ℝ) := (one_mul _).symm
      _ < q ^ d * (a j : ℝ) :=
        mul_lt_mul_of_pos_right (one_lt_pow₀ hq hd.ne') (Nat.cast_pos.mpr (hpos j hj))
      _ ≤ (a (j + d) : ℝ) := pow_add_mul_le_of_lacunary_nat hq0.le hstep hj d
  exact_mod_cast hlt

private lemma cos_pair_offDiag_supported {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hsmono : StrictMonoOn a (Set.Ici 1))
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {bLo bHi k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkl : k < l)
    (hl_lo : a bLo ≤ a l) (hl_hi : a l ≤ a bHi) :
    IsSupportedCosPoly
      (fun x ↦ Real.cos (2 * Real.pi * (a k : ℝ) * x) * Real.cos (2 * Real.pi * (a l : ℝ) * x))
      0 (max 1 ⌈(1 - 1 / q) * (a bLo : ℝ)⌉₊) (2 * a bHi) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1m : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  let L₀ : ℕ := max 1 ⌈(1 - 1 / q) * (a bLo : ℝ)⌉₊
  let U₀ : ℕ := 2 * a bHi
  have hak_lt_al : a k < a l := hsmono hk1 hl1 hkl
  have hal_ge : q * (a k : ℝ) ≤ (a l : ℝ) :=
    (hstep k hk1).trans (Nat.cast_le.mpr
      (hsmono.monotoneOn (Set.mem_Ici.mpr (by omega)) hl1 (Nat.succ_le_of_lt hkl)))
  have hdiff_real : (1 - 1 / q) * (a bLo : ℝ) ≤ ((a l - a k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hak_lt_al.le]
    have hak_div : (a k : ℝ) ≤ (a l : ℝ) / q := (le_div_iff₀ hq0).mpr (by linarith)
    have h1 : (1 - 1 / q) * (a bLo : ℝ) ≤ (1 - 1 / q) * (a l : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl_lo) h1m.le
    linarith [show (1 - 1 / q) * (a l : ℝ) = (a l : ℝ) - (a l : ℝ) / q by ring]
  have hL_diff : L₀ ≤ a l - a k := max_le (by omega) (Nat.ceil_le.mpr hdiff_real)
  have hL_sum : L₀ ≤ a l + a k := by
    refine max_le (by omega) (Nat.ceil_le.mpr ?_)
    have h1m_le : 1 - 1 / q ≤ 1 := by
      have : 0 ≤ 1 / q := by positivity
      linarith
    calc
      (1 - 1 / q) * (a bLo : ℝ) ≤ 1 * (a bLo : ℝ) :=
        mul_le_mul_of_nonneg_right h1m_le (Nat.cast_nonneg _)
      _ ≤ (a l + a k : ℕ) := by
        push_cast; linarith [(Nat.cast_le.mpr hl_lo : (a bLo : ℝ) ≤ a l),
          (Nat.cast_nonneg (a k) : (0 : ℝ) ≤ a k)]
  have hc1 := (IsSupportedCosPoly.cos_single hL_sum
    (by dsimp [U₀]; omega : a l + a k ≤ U₀)).const_mul (1 / 2)
  have hc2 := (IsSupportedCosPoly.cos_single hL_diff
    (by dsimp [U₀]; omega : a l - a k ≤ U₀)).const_mul (1 / 2)
  have hadd := hc1.add hc2
  rw [min_self, max_self, mul_zero, add_zero] at hadd
  exact hadd.congr fun x ↦ (cos_two_pi_mul_cos_two_pi_of_le hak_lt_al.le x).symm

/-- Quadratic cosine-polynomial representation of a single Hadamard lacunary block: if `a` is
`q`-lacunary on `Set.Ici 1` (`1 < q`), `1 ≤ bLo ≤ bHi`, and `B ⊆ Finset.Icc bLo bHi`, then
`1 + t U(x) + (t² / 2) U(x)²` belongs to `IsSupportedCosPoly` with constant mode
`1 + (t² / 4) |B|` and nonzero frequencies in `[max 1 ⌈(1 - 1 / q) a_{bLo}⌉₊, 2 a_{bHi}]`. -/
theorem isSupportedCosPoly_quad_lacunary_block {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {bLo bHi : ℕ} (hbLo : 1 ≤ bLo) (hb : bLo ≤ bHi)
    {B : Finset ℕ} (hB : B ⊆ Finset.Icc bLo bHi) (t : ℝ) :
    IsSupportedCosPoly
      (fun x ↦ 1 + t * (∑ k ∈ B, Real.cos (2 * Real.pi * (a k : ℝ) * x)) +
        (t ^ 2 / 2) * (∑ k ∈ B, Real.cos (2 * Real.pi * (a k : ℝ) * x)) ^ 2)
      (1 + (t ^ 2 / 4) * (B.card : ℝ))
      (max 1 ⌈(1 - 1 / q) * (a bLo : ℝ)⌉₊) (2 * a bHi) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsmono := strictMonoOn_Ici_one_of_lacunary_nat hq hpos hstep
  have hmono : MonotoneOn a (Set.Ici 1) := hsmono.monotoneOn
  let L₀ : ℕ := max 1 ⌈(1 - 1 / q) * (a bLo : ℝ)⌉₊
  let U₀ : ℕ := 2 * a bHi
  have h1m_le : 1 - 1 / q ≤ 1 := by
    have : 0 ≤ 1 / q := by positivity
    linarith
  have hak_bounds : ∀ k ∈ B, a bLo ≤ a k ∧ a k ≤ a bHi ∧ 1 ≤ k := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp (hB hk)
    have hk1 : 1 ≤ k := hbLo.trans hk_mem.1
    exact ⟨hmono hbLo hk1 hk_mem.1, hmono hk1 (hbLo.trans hb) hk_mem.2, hk1⟩
  have hL₀_le_ak : ∀ k ∈ B, L₀ ≤ a k := by
    intro k hk
    obtain ⟨hlo, _, hk1⟩ := hak_bounds k hk
    refine max_le (hpos k hk1) (Nat.ceil_le.mpr ?_)
    calc
      (1 - 1 / q) * (a bLo : ℝ) ≤ 1 * (a bLo : ℝ) :=
        mul_le_mul_of_nonneg_right h1m_le (Nat.cast_nonneg _)
      _ ≤ (a k : ℝ) := by rw [one_mul]; exact Nat.cast_le.mpr hlo
  have hlin : IsSupportedCosPoly
      (fun x ↦ t * ∑ k ∈ B, Real.cos (2 * Real.pi * (a k : ℝ) * x)) 0 L₀ U₀ := by
    have hsum := IsSupportedCosPoly.finset_sum B (c := fun _ ↦ 0) (L := L₀) (U := U₀)
      fun k hk ↦ IsSupportedCosPoly.cos_single (hL₀_le_ak k hk)
        (by have := (hak_bounds k hk).2.1; dsimp [U₀]; omega)
    rw [Finset.sum_const_zero] at hsum
    simpa [mul_zero] using hsum.const_mul t
  have hpair : ∀ p ∈ B ×ˢ B, IsSupportedCosPoly
      (fun x ↦ Real.cos (2 * Real.pi * (a p.1 : ℝ) * x) *
        Real.cos (2 * Real.pi * (a p.2 : ℝ) * x))
      (if p.1 = p.2 then (1 / 2 : ℝ) else 0) L₀ U₀ := by
    rintro ⟨k, l⟩ hp
    rw [Finset.mem_product] at hp; dsimp only
    obtain ⟨hk_lo, hk_hi, hk1⟩ := hak_bounds k hp.1
    obtain ⟨hl_lo, hl_hi, hl1⟩ := hak_bounds l hp.2
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [ite_eq_right hkl.ne]
      exact cos_pair_offDiag_supported hq hsmono hstep hk1 hl1 hkl hl_lo hl_hi
    · simp only [↓reduceIte]
      have hc1 := (IsSupportedCosPoly.cos_single
        (le_trans (hL₀_le_ak k hp.1) (Nat.le_add_right _ _))
        (by dsimp [U₀]; omega : a k + a k ≤ U₀)).const_mul (1 / 2)
      have hadd := (IsSupportedCosPoly.const (1 / 2 : ℝ) L₀ U₀).add hc1
      rw [min_self, max_self, mul_zero, add_zero] at hadd
      refine hadd.congr fun x ↦ ?_
      rw [cos_two_pi_mul_cos_two_pi_of_le le_rfl x, Nat.sub_self, Nat.cast_zero, mul_zero,
        zero_mul, Real.cos_zero, mul_one, add_comm]
    · rw [ite_eq_right hlk.ne']
      exact (cos_pair_offDiag_supported hq hsmono hstep hl1 hk1 hlk hk_lo hk_hi).congr
        fun x ↦ mul_comm _ _
  have hquad_sum := IsSupportedCosPoly.finset_sum (B ×ˢ B) hpair
  have hdiag_sum : (∑ p ∈ B ×ˢ B, if p.1 = p.2 then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (B.card : ℝ) := by
    rw [Finset.sum_product]
    have hinner : ∀ k ∈ B, (∑ l ∈ B, if k = l then (1 / 2 : ℝ) else 0) = 1 / 2 := fun k hk ↦ by
      rw [Finset.sum_ite_eq B k (fun _ ↦ (1 / 2 : ℝ)), ite_eq_left hk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hdiag_sum] at hquad_sum
  have h1_lin := (IsSupportedCosPoly.const 1 L₀ U₀).add hlin
  rw [min_self, max_self, add_zero] at h1_lin
  have htotal := h1_lin.add (hquad_sum.const_mul (t ^ 2 / 2))
  rw [min_self, max_self,
    show 1 + t ^ 2 / 2 * (1 / 2 * (B.card : ℝ)) = 1 + t ^ 2 / 4 * (B.card : ℝ) by ring] at htotal
  refine htotal.congr fun x ↦ ?_
  congr 2
  rw [sq, Finset.sum_mul, Finset.sum_product]
  exact Finset.sum_congr rfl fun k _ ↦
    (Finset.mul_sum B (fun y ↦ Real.cos (2 * Real.pi * (a y : ℝ) * x))
      (Real.cos (2 * Real.pi * (a k : ℝ) * x))).symm

private lemma dist_block_endpoints_of_gap {G M : ℕ} {bLo bHi : ℕ → ℕ}
    (hb : ∀ r < M, bLo r ≤ bHi r)
    (hgap : ∀ r, r + 1 < M → bHi r + G + 1 ≤ bLo (r + 1)) :
    ∀ {s r : ℕ}, s < r → r < M → bHi s + (G + 1) + (r - 1 - s) ≤ bLo r := by
  intro s r hsr hrM
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hsr)
  have hd' : r = s + 1 + d := by omega
  subst hd'
  induction d with
  | zero =>
    simp only [Nat.add_zero] at hrM ⊢
    have h0 := hgap s hrM; omega
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hlo_le_hi := hb (s + 1 + d) (by omega)
    have hnext := hgap (s + 1 + d) (by omega)
    have heq_idx : bLo (s + 1 + (d + 1)) = bLo (s + 1 + d + 1) := congrArg bLo (by omega)
    omega

private lemma sum_two_mul_hi_lt_ceil_of_gap {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {G M : ℕ} (hG : 2 * q ^ 2 / (q - 1) ^ 2 < q ^ (G + 1))
    {bLo bHi : ℕ → ℕ} (hbLo : ∀ r < M, 1 ≤ bLo r) (hb : ∀ r < M, bLo r ≤ bHi r)
    (hgap : ∀ r, r + 1 < M → bHi r + G + 1 ≤ bLo (r + 1)) :
    ∀ r < M, ∑ s ∈ Finset.range r, 2 * a (bHi s) < max 1 ⌈(1 - 1 / q) * (a (bLo r) : ℝ)⌉₊ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  intro r hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hstep_back : ∀ s < r, (a (bHi s) : ℝ) ≤
        (1 / q) ^ (r - 1 - s) * ((a (bLo r) : ℝ) / q ^ (G + 1)) := by
      intro s hs
      have hdist := dist_block_endpoints_of_gap hb hgap hs hr
      have hpow := pow_add_mul_le_of_lacunary_nat hq0.le hstep
        ((hbLo s (lt_trans hs hr)).trans (hb s (lt_trans hs hr))) (bLo r - bHi s)
      rw [Nat.add_sub_of_le (by omega : bHi s ≤ bLo r)] at hpow
      have hpow_ge : q ^ ((G + 1) + (r - 1 - s)) ≤ q ^ (bLo r - bHi s) :=
        pow_le_pow_right₀ hq.le (by omega)
      have hmul : (q ^ (r - 1 - s) * q ^ (G + 1)) * (a (bHi s) : ℝ) ≤ (a (bLo r) : ℝ) := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)) hpow
        rwa [pow_add, mul_comm (q ^ (G + 1))] at h1
      have hqG_pos : 0 < q ^ (G + 1) := pow_pos hq0 _
      have hqd_pos : 0 < q ^ (r - 1 - s) := pow_pos hq0 _
      have hrhs_eq : (1 / q) ^ (r - 1 - s) * ((a (bLo r) : ℝ) / q ^ (G + 1)) =
          (a (bLo r) : ℝ) / (q ^ (r - 1 - s) * q ^ (G + 1)) := by
        rw [one_div_pow]; field_simp
      rw [hrhs_eq, le_div_iff₀ (mul_pos hqd_pos hqG_pos)]
      linarith
    have hgeom : ∑ s ∈ Finset.range r, (1 / q) ^ (r - 1 - s) ≤ q / (q - 1) := by
      have hbij : ∑ s ∈ Finset.range r, (1 / q) ^ (r - 1 - s) =
          ∑ j ∈ Finset.range r, (1 / q) ^ j := by
        refine Finset.sum_bij (fun s _ ↦ r - 1 - s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs; rw [Finset.mem_range] at hs ⊢; omega
        · intro s₁ hs₁ s₂ hs₂ _; rw [Finset.mem_range] at hs₁ hs₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨r - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hbij]
      have hlt1 : 1 / q < 1 := (div_lt_one hq0).mpr hq
      have hsum_eq := geom_sum_eq hlt1.ne r
      have hid : ((1 / q) ^ r - 1) / (1 / q - 1) = (1 - (1 / q) ^ r) * (q / (q - 1)) := by
        have hq1_ne : q - 1 ≠ 0 := hq1.ne'
        have hsub_ne : (1 : ℝ) / q - 1 ≠ 0 := by linarith
        have hprod_neg : (q / (q - 1)) * (1 / q - 1) = -1 := by field_simp; ring
        rw [div_eq_iff hsub_ne]
        calc
          (1 / q) ^ r - 1 = (1 - (1 / q) ^ r) * (-1) := by ring
          _ = (1 - (1 / q) ^ r) * ((q / (q - 1)) * (1 / q - 1)) := by rw [hprod_neg]
          _ = (1 - (1 / q) ^ r) * (q / (q - 1)) * (1 / q - 1) := by ring
      have hpow_nonneg : 0 ≤ (1 / q) ^ r := by positivity
      have hqp_pos : 0 ≤ q / (q - 1) := by positivity
      rw [hsum_eq, hid]
      nlinarith
    have hsum_le : ((∑ s ∈ Finset.range r, 2 * a (bHi s) : ℕ) : ℝ) ≤
        (2 * q / (q - 1)) * ((a (bLo r) : ℝ) / q ^ (G + 1)) := by
      push_cast
      calc
        ∑ s ∈ Finset.range r, 2 * (a (bHi s) : ℝ)
          = 2 * ∑ s ∈ Finset.range r, (a (bHi s) : ℝ) := by rw [Finset.mul_sum]
        _ ≤ 2 * ∑ s ∈ Finset.range r,
              (1 / q) ^ (r - 1 - s) * ((a (bLo r) : ℝ) / q ^ (G + 1)) := by
            gcongr with s hs; exact hstep_back s (Finset.mem_range.mp hs)
        _ = 2 * ((∑ s ∈ Finset.range r, (1 / q) ^ (r - 1 - s)) *
              ((a (bLo r) : ℝ) / q ^ (G + 1))) := by rw [← Finset.sum_mul]
        _ ≤ 2 * ((q / (q - 1)) * ((a (bLo r) : ℝ) / q ^ (G + 1))) := by gcongr
        _ = (2 * q / (q - 1)) * ((a (bLo r) : ℝ) / q ^ (G + 1)) := by ring
    have hstrict : (2 * q / (q - 1)) * ((a (bLo r) : ℝ) / q ^ (G + 1)) <
        (1 - 1 / q) * (a (bLo r) : ℝ) := by
      have ha_pos : (0 : ℝ) < (a (bLo r) : ℝ) := Nat.cast_pos.mpr (hpos (bLo r) (hbLo r hr))
      have hqG_pos : 0 < q ^ (G + 1) := pow_pos hq0 _
      have hG_cleared : 2 * q ^ 2 < q ^ (G + 1) * (q - 1) ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hq1)).mp hG
      have hcoef : (2 * q / (q - 1)) / q ^ (G + 1) < 1 - 1 / q := by
        have h1m_eq : 1 - 1 / q = (q - 1) / q := by field_simp
        rw [h1m_eq, div_div, div_lt_div_iff₀ (mul_pos hq1 hqG_pos) hq0]
        nlinarith
      calc
        (2 * q / (q - 1)) * ((a (bLo r) : ℝ) / q ^ (G + 1))
          = ((2 * q / (q - 1)) / q ^ (G + 1)) * (a (bLo r) : ℝ) := by ring
        _ < (1 - 1 / q) * (a (bLo r) : ℝ) := mul_lt_mul_of_pos_right hcoef ha_pos
    have hlt_ceil : ∑ s ∈ Finset.range r, 2 * a (bHi s) < ⌈(1 - 1 / q) * (a (bLo r) : ℝ)⌉₊ := by
      exact_mod_cast lt_of_le_of_lt hsum_le (lt_of_lt_of_le hstrict (Nat.le_ceil _))
    exact lt_of_lt_of_le hlt_ceil (le_max_right _ _)

private lemma prod_nonneg_le_of_pointwise {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hfg_a := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfg_a
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hf_a.trans hfg_a)

/-- **Block Riesz-Product MGF Bound**: if `B r ⊆ Finset.Icc (bLo r) (bHi r)` (`r < M`) are
`G`-separated blocks of cardinality at most `L_max` with `2 q² / (q - 1)² < q^{G + 1}`, then for
every `t : ℝ` satisfying `|t| * L_max ≤ 1 / 2`, the interval integral of
`exp(t ∑_{r < M} ∑_{k ∈ B r} cos(2π a_k x))` on `[0, 1]` is bounded by
`exp((∑_{r < M} |B r|) (t² / 4 + L_max² |t|³))`. -/
theorem intervalIntegral_exp_lacunaryCosBlocks_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {G M L_max : ℕ} (hG : 2 * q ^ 2 / (q - 1) ^ 2 < q ^ (G + 1))
    {bLo bHi : ℕ → ℕ} (hbLo : ∀ r < M, 1 ≤ bLo r) (hb : ∀ r < M, bLo r ≤ bHi r)
    (hgap : ∀ r, r + 1 < M → bHi r + G + 1 ≤ bLo (r + 1))
    {B : ℕ → Finset ℕ} (hB : ∀ r < M, B r ⊆ Finset.Icc (bLo r) (bHi r))
    (hcard : ∀ r < M, (B r).card ≤ L_max)
    {t : ℝ} (ht : |t| * (L_max : ℝ) ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1,
        Real.exp (t * ∑ r ∈ Finset.range M, ∑ k ∈ B r, Real.cos (2 * Real.pi * (a k : ℝ) * x)) ≤
      Real.exp ((∑ r ∈ Finset.range M, ((B r).card : ℝ)) *
        (t ^ 2 / 4 + (L_max : ℝ) ^ 2 * |t| ^ 3)) := by
  let U_blk : ℕ → ℝ → ℝ := fun r x ↦ ∑ k ∈ B r, Real.cos (2 * Real.pi * (a k : ℝ) * x)
  let Q_blk : ℕ → ℝ → ℝ := fun r x ↦ 1 + t * U_blk r x + (t ^ 2 / 2) * (U_blk r x) ^ 2
  have habs_U : ∀ r < M, ∀ x : ℝ, |t * U_blk r x| ≤ |t| * ((B r).card : ℝ) := by
    intro r _ x
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    calc
      |∑ k ∈ B r, Real.cos (2 * Real.pi * (a k : ℝ) * x)|
        ≤ ∑ k ∈ B r, |Real.cos (2 * Real.pi * (a k : ℝ) * x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ B r, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
      _ = ((B r).card : ℝ) := by simp
  have habs_le_half : ∀ r < M, ∀ x : ℝ, |t * U_blk r x| ≤ 1 / 2 := fun r hr x ↦
    (habs_U r hr x).trans
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard r hr)) (abs_nonneg t)).trans ht)
  have hptwise : ∀ x : ℝ,
      Real.exp (t * ∑ r ∈ Finset.range M, U_blk r x) ≤
        (∏ r ∈ Finset.range M, Real.exp (|t| ^ 3 * ((B r).card : ℝ) ^ 3)) *
        (∏ r ∈ Finset.range M, Q_blk r x) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine prod_nonneg_le_of_pointwise (Finset.range M)
      (fun _ _ ↦ (Real.exp_pos _).le) fun r hr ↦ ?_
    have hrM := Finset.mem_range.mp hr
    have hexp := exp_le_exp_cube_mul_quad (habs_le_half r hrM x)
    have hQ_nonneg : 0 ≤ Q_blk r x := by
      have heq : Q_blk r x = (t * U_blk r x + 1) ^ 2 / 2 + 1 / 2 := by dsimp [Q_blk]; ring
      nlinarith [sq_nonneg (t * U_blk r x + 1)]
    have hcube : |t * U_blk r x| ^ 3 ≤ |t| ^ 3 * ((B r).card : ℝ) ^ 3 := by
      simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (habs_U r hrM x) 3
    rw [show 1 + t * U_blk r x + (t * U_blk r x) ^ 2 / 2 = Q_blk r x by dsimp [Q_blk]; ring] at hexp
    exact hexp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcube) hQ_nonneg)
  have hint_le : ∫ x in (0 : ℝ)..1, Real.exp (t * ∑ r ∈ Finset.range M, U_blk r x) ≤
      ∫ x in (0 : ℝ)..1,
        (∏ r ∈ Finset.range M, Real.exp (|t| ^ 3 * ((B r).card : ℝ) ^ 3)) *
        (∏ r ∈ Finset.range M, Q_blk r x) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun x _ ↦ hptwise x
  have hriesz : ∫ x in (0 : ℝ)..1, (∏ r ∈ Finset.range M, Q_blk r x) =
      ∏ r ∈ Finset.range M, (1 + (t ^ 2 / 4) * ((B r).card : ℝ)) :=
    integral_prod_separated_cosPoly_eq
      (L := fun r ↦ max 1 ⌈(1 - 1 / q) * (a (bLo r) : ℝ)⌉₊)
      (U := fun r ↦ 2 * a (bHi r))
      (fun r hr ↦ isSupportedCosPoly_quad_lacunary_block hq hpos hstep
        (hbLo r hr) (hb r hr) (hB r hr) t)
      (fun _ _ ↦ le_max_left _ _)
      (sum_two_mul_hi_lt_ceil_of_gap hq hpos hstep hG hbLo hb hgap)
  rw [intervalIntegral.integral_const_mul, hriesz] at hint_le
  have hprod_c : ∏ r ∈ Finset.range M, (1 + (t ^ 2 / 4) * ((B r).card : ℝ)) ≤
      Real.exp (∑ r ∈ Finset.range M, (t ^ 2 / 4) * ((B r).card : ℝ)) := by
    rw [Real.exp_sum]
    refine prod_nonneg_le_of_pointwise (Finset.range M) (fun _ _ ↦ by positivity) fun r _ ↦ ?_
    linarith [Real.add_one_le_exp ((t ^ 2 / 4) * ((B r).card : ℝ))]
  have hprod_cube : ∏ r ∈ Finset.range M, Real.exp (|t| ^ 3 * ((B r).card : ℝ) ^ 3) ≤
      Real.exp (∑ r ∈ Finset.range M, ((B r).card : ℝ) * ((L_max : ℝ) ^ 2 * |t| ^ 3)) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun r hr ↦ ?_)
    have hsq : ((B r).card : ℝ) ^ 2 ≤ (L_max : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hcard r (Finset.mem_range.mp hr))) 2
    calc
      |t| ^ 3 * ((B r).card : ℝ) ^ 3 = ((B r).card : ℝ) * (((B r).card : ℝ) ^ 2 * |t| ^ 3) := by
        ring
      _ ≤ ((B r).card : ℝ) * ((L_max : ℝ) ^ 2 * |t| ^ 3) := by gcongr
  have hmul := mul_le_mul hprod_cube hprod_c
    (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at hmul
  refine hint_le.trans (hmul.trans (Real.exp_le_exp.mpr (le_of_eq ?_)))
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Sharp Two-Sided Chernoff Bound for Contiguous Lacunary Blocks -/

/-- For every `q > 1` and real bound `C`, there exists `G ≥ 1` with `C < q ^ (G + 1)`. -/
theorem exists_pow_gt_of_one_lt {q : ℝ} (hq : 1 < q) (C : ℝ) :
    ∃ G : ℕ, 1 ≤ G ∧ C < q ^ (G + 1) := by
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq)) (C + 1)
  refine ⟨max 1 N, le_max_left 1 N, ?_⟩
  linarith [hN (max 1 N + 1) (by omega)]

private lemma volume_real_Icc_abs_ge_le_of_mgf {f : ℝ → ℝ} (hf : Continuous f)
    {A B t : ℝ} (ht : 0 < t)
    (hpos : ∫ x in (0 : ℝ)..1, Real.exp (t * f x) ≤ B)
    (hneg : ∫ x in (0 : ℝ)..1, Real.exp ((-t) * f x) ≤ B) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ |f x|} ≤ 2 * Real.exp (-t * A) * B := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hone_side : ∀ g : ℝ → ℝ, Continuous g →
      (∫ x in (0 : ℝ)..1, Real.exp (t * g x) ≤ B) →
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ g x} ≤ Real.exp (-t * A) * B := by
    intro g hg hg_int
    have hsub : {x : ℝ | A ≤ g x} ⊆ {x : ℝ | Real.exp (t * A) ≤ Real.exp (t * g x)} :=
      fun _ hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos (t * g x)).le)
      (Continuous.integrableOn_Icc (by fun_prop)) (Real.exp (t * A))
    have hconv : ∫ x, Real.exp (t * g x) ∂μ = ∫ x in (0 : ℝ)..1, Real.exp (t * g x) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    rw [hconv] at hmarkov
    have hmeas_eq : μ.real {x : ℝ | A ≤ g x} =
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ g x} := by
      rw [Measure.real, Measure.real, Measure.restrict_apply' measurableSet_Icc]
      congr 2; ext x; simp [Set.mem_inter_iff, and_comm]
    have hexp_pos : 0 < Real.exp (t * A) := Real.exp_pos _
    have hbound : μ.real {x : ℝ | A ≤ g x} ≤ B / Real.exp (t * A) :=
      (le_div_iff₀' hexp_pos).mpr
        ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hexp_pos.le).trans
          (hmarkov.trans hg_int))
    rw [hmeas_eq] at hbound
    exact hbound.trans_eq (by rw [div_eq_inv_mul, ← Real.exp_neg, neg_mul])
  have hunion : {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ |f x|} ⊆
      {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ f x} ∪ {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ -f x} :=
    fun _ ⟨hxI, hxA⟩ ↦ (le_abs.mp hxA).imp (fun h ↦ ⟨hxI, h⟩) (fun h ↦ ⟨hxI, h⟩)
  have hIcc_ne_top : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hfin : volume ({x ∈ Set.Icc (0 : ℝ) 1 | A ≤ f x} ∪
      {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ -f x}) ≠ ⊤ :=
    measure_ne_top_of_subset (by rintro _ (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx) hIcc_ne_top
  have hneg' : ∫ x in (0 : ℝ)..1, Real.exp (t * (-f x)) ≤ B := by
    rwa [show (fun x ↦ Real.exp (t * (-f x))) = fun x ↦ Real.exp ((-t) * f x) by ext x; ring_nf]
  calc
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ |f x|}
      ≤ volume.real ({x ∈ Set.Icc (0 : ℝ) 1 | A ≤ f x} ∪
          {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ -f x}) := measureReal_mono hunion hfin
    _ ≤ volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ f x} +
          volume.real {x ∈ Set.Icc (0 : ℝ) 1 | A ≤ -f x} := measureReal_union_le _ _
    _ ≤ Real.exp (-t * A) * B + Real.exp (-t * A) * B :=
          add_le_add (hone_side f hf hpos) (hone_side (fun x ↦ -f x) hf.neg hneg')
    _ = 2 * Real.exp (-t * A) * B := by ring

private def bigBlockIoc (M n L G r : ℕ) : Finset ℕ :=
  Finset.Ioc M (M + n) ∩ Finset.Ioc (M + r * (L + G)) (M + r * (L + G) + L)

private def gapBlockIoc (M n L G r : ℕ) : Finset ℕ :=
  Finset.Ioc M (M + n) ∩ Finset.Ioc (M + r * (L + G) + L) (M + (r + 1) * (L + G))

private lemma periodic_block_decomp_Ioc (M n L G : ℕ) (hL : 1 ≤ L) (hG : 1 ≤ G) (g : ℕ → ℝ) :
    let K := n / (L + G) + 1
    (∑ k ∈ Finset.Ioc M (M + n), g k =
      (∑ r ∈ Finset.range K, ∑ k ∈ bigBlockIoc M n L G r, g k) +
      (∑ r ∈ Finset.range K, ∑ k ∈ gapBlockIoc M n L G r, g k)) ∧
    (∑ r ∈ Finset.range K, (bigBlockIoc M n L G r).card ≤ n) ∧
    (∑ r ∈ Finset.range K, (gapBlockIoc M n L G r).card ≤ K * G) := by
  classical
  intro K
  have hP : 0 < L + G := by omega
  let fullBlk : ℕ → Finset ℕ := fun r ↦ bigBlockIoc M n L G r ∪ gapBlockIoc M n L G r
  have hdisj_bg : ∀ r, Disjoint (bigBlockIoc M n L G r) (gapBlockIoc M n L G r) := fun r ↦
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk1).2).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk2).2).1
      omega
  have hfull_eq : ∀ r, fullBlk r =
      Finset.Ioc M (M + n) ∩ Finset.Ioc (M + r * (L + G)) (M + (r + 1) * (L + G)) := by
    intro r; ext k
    simp only [fullBlk, bigBlockIoc, gapBlockIoc, Finset.mem_union, Finset.mem_inter,
      Finset.mem_Ioc]
    have hrP : M + (r + 1) * (L + G) = M + r * (L + G) + L + G := by ring
    omega
  have hpdisj_full : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint fullBlk := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [hfull_eq] at hk1 hk2
    have i1 := Finset.mem_Ioc.mp (Finset.mem_inter.mp hk1).2
    have i2 := Finset.mem_Ioc.mp (Finset.mem_inter.mp hk2).2
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hle : (r₁ + 1) * (L + G) ≤ r₂ * (L + G) :=
        Nat.mul_le_mul_right (L + G) (Nat.succ_le_of_lt hlt)
      omega
    · exact hne rfl
    · have hle : (r₂ + 1) * (L + G) ≤ r₁ * (L + G) :=
        Nat.mul_le_mul_right (L + G) (Nat.succ_le_of_lt hgt)
      omega
  have hbiUnion : (Finset.range K).biUnion fullBlk = Finset.Ioc M (M + n) := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun ⟨r, _, hk⟩ ↦ (Finset.mem_inter.mp (hfull_eq r ▸ hk)).1, fun hk ↦ ?_⟩
    have hk_ioc := Finset.mem_Ioc.mp hk
    let m := k - (M + 1)
    let r := m / (L + G)
    have hm_lt : m < n := by dsimp [m]; omega
    refine ⟨r, Nat.lt_succ_of_le (Nat.div_le_div_right hm_lt.le), ?_⟩
    rw [hfull_eq, Finset.mem_inter]
    refine ⟨hk, Finset.mem_Ioc.mpr ?_⟩
    have hdiv : r * (L + G) + m % (L + G) = m := by
      rw [mul_comm]; exact Nat.div_add_mod m (L + G)
    have hmod : m % (L + G) < L + G := Nat.mod_lt m hP
    have hr1 : (r + 1) * (L + G) = r * (L + G) + (L + G) := by ring
    have hk_eq : k = M + 1 + m := by dsimp [m]; omega
    exact ⟨by omega, by omega⟩
  have hsum_eq : ∑ k ∈ Finset.Ioc M (M + n), g k =
      (∑ r ∈ Finset.range K, ∑ k ∈ bigBlockIoc M n L G r, g k) +
      (∑ r ∈ Finset.range K, ∑ k ∈ gapBlockIoc M n L G r, g k) := by
    rw [← hbiUnion, Finset.sum_biUnion hpdisj_full, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_union (hdisj_bg r)
  have hcard_total : (∑ r ∈ Finset.range K, (bigBlockIoc M n L G r).card) +
      (∑ r ∈ Finset.range K, (gapBlockIoc M n L G r).card) = n := by
    calc
      (∑ r ∈ Finset.range K, (bigBlockIoc M n L G r).card) +
          (∑ r ∈ Finset.range K, (gapBlockIoc M n L G r).card)
        = ∑ r ∈ Finset.range K, (fullBlk r).card := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ (Finset.card_union_of_disjoint (hdisj_bg r)).symm
      _ = ((Finset.range K).biUnion fullBlk).card := (Finset.card_biUnion hpdisj_full).symm
      _ = n := by rw [hbiUnion]; simp
  have hgap_card : ∑ r ∈ Finset.range K, (gapBlockIoc M n L G r).card ≤ K * G := by
    calc
      ∑ r ∈ Finset.range K, (gapBlockIoc M n L G r).card
        ≤ ∑ _r ∈ Finset.range K, G := Finset.sum_le_sum fun r _ ↦ by
            have hc := Finset.card_le_card (Finset.inter_subset_right :
              gapBlockIoc M n L G r ⊆ Finset.Ioc (M + r * (L + G) + L) (M + (r + 1) * (L + G)))
            have hr1 : (Finset.Ioc (M + r * (L + G) + L) (M + (r + 1) * (L + G))).card = G := by
              rw [Nat.card_Ioc]
              have : M + (r + 1) * (L + G) = M + r * (L + G) + L + G := by ring
              omega
            exact hc.trans_eq hr1
      _ = K * G := by simp
  exact ⟨hsum_eq, by omega, hgap_card⟩

private lemma tail_bound_from_periodic_blocks {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {G K L_max : ℕ} (hG_pow : 2 * q ^ 2 / (q - 1) ^ 2 < q ^ (G + 1))
    {bLo bHi : ℕ → ℕ} (hbLo : ∀ r < K, 1 ≤ bLo r) (hb : ∀ r < K, bLo r ≤ bHi r)
    (hgap : ∀ r, r + 1 < K → bHi r + G + 1 ≤ bLo (r + 1))
    {B : ℕ → Finset ℕ} (hB : ∀ r < K, B r ⊆ Finset.Icc (bLo r) (bHi r))
    (hcard : ∀ r < K, (B r).card ≤ L_max)
    {N_tot A t : ℝ} (hsum_card : (∑ r ∈ Finset.range K, ((B r).card : ℝ)) ≤ N_tot)
    (ht_pos : 0 < t) (ht_half : t * (L_max : ℝ) ≤ 1 / 2) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        A ≤ |∑ r ∈ Finset.range K, ∑ k ∈ B r, Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ≤
      2 * Real.exp (-t * A + N_tot * (t ^ 2 / 4 + (L_max : ℝ) ^ 2 * t ^ 3)) := by
  let F : ℝ → ℝ := fun x ↦
    ∑ r ∈ Finset.range K, ∑ k ∈ B r, Real.cos (2 * Real.pi * (a k : ℝ) * x)
  have hmgf_pos : ∫ x in (0 : ℝ)..1, Real.exp (t * F x) ≤
      Real.exp (N_tot * (t ^ 2 / 4 + (L_max : ℝ) ^ 2 * t ^ 3)) := by
    have h1 := intervalIntegral_exp_lacunaryCosBlocks_le hq hpos hstep hG_pow
      hbLo hb hgap hB hcard (t := t) (by rwa [abs_of_pos ht_pos])
    rw [abs_of_pos ht_pos] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_card (by positivity)))
  have hmgf_neg : ∫ x in (0 : ℝ)..1, Real.exp ((-t) * F x) ≤
      Real.exp (N_tot * (t ^ 2 / 4 + (L_max : ℝ) ^ 2 * t ^ 3)) := by
    have h1 := intervalIntegral_exp_lacunaryCosBlocks_le hq hpos hstep hG_pow
      hbLo hb hgap hB hcard (t := -t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_half)
    rw [abs_neg, abs_of_pos ht_pos, neg_sq] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_card (by positivity)))
  have hraw := volume_real_Icc_abs_ge_le_of_mgf (by fun_prop : Continuous F) (A := A) ht_pos
    hmgf_pos hmgf_neg
  rwa [mul_assoc, ← Real.exp_add] at hraw

private lemma chernoff_exp_algebra_big {η lam n_real L_real : ℝ}
    (hη0 : 0 < η) (hη : η < 1 / 2) (hn_pos : 0 < n_real)
    (htL2 : L_real ^ 2 * (2 * (1 - η / 4) * lam / n_real) ≤ η / 16) :
    -(2 * (1 - η / 4) * lam / n_real) * ((1 - η / 4) * lam) +
      n_real * ((2 * (1 - η / 4) * lam / n_real) ^ 2 / 4 +
        L_real ^ 2 * (2 * (1 - η / 4) * lam / n_real) ^ 3) ≤
      -(1 - η) * lam ^ 2 / n_real := by
  set t₁ := 2 * (1 - η / 4) * lam / n_real
  have hquad : t₁ ^ 2 / 4 + L_real ^ 2 * t₁ ^ 3 ≤ (1 / 4 + η / 16) * t₁ ^ 2 := by
    have h1 : L_real ^ 2 * t₁ ^ 3 = (L_real ^ 2 * t₁) * t₁ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_right htL2 (sq_nonneg t₁)]
  have hstep1 : -t₁ * ((1 - η / 4) * lam) + n_real * (t₁ ^ 2 / 4 + L_real ^ 2 * t₁ ^ 3) ≤
      -t₁ * ((1 - η / 4) * lam) + n_real * ((1 / 4 + η / 16) * t₁ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hquad hn_pos.le]
  have heq : -t₁ * ((1 - η / 4) * lam) + n_real * ((1 / 4 + η / 16) * t₁ ^ 2) =
      ((-1 + η / 4) * (1 - η / 4) ^ 2) * (lam ^ 2 / n_real) := by
    dsimp [t₁]; have := hn_pos.ne'; field_simp; ring
  have hcoef : (-1 + η / 4) * (1 - η / 4) ^ 2 ≤ -(1 - η) := by
    have hdiff : -(1 - η) - (-1 + η / 4) * (1 - η / 4) ^ 2 =
        η * ((1 / 4) + (3 / 16) * η - (1 / 64) * η ^ 2) := by ring
    have hpos_fac : 0 < (1 / 4) + (3 / 16) * η - (1 / 64) * η ^ 2 := by
      have : η ^ 2 < 1 / 4 := by nlinarith
      linarith
    linarith [mul_pos hη0 hpos_fac]
  have hstep2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ lam ^ 2 / n_real by positivity)
  linarith [show -(1 - η) * (lam ^ 2 / n_real) = -(1 - η) * lam ^ 2 / n_real by ring]

private lemma chernoff_exp_algebra_gap {η lam n_real G_real : ℝ}
    (hη0 : 0 < η) (hη : η < 1 / 2) (hn_pos : 0 < n_real)
    (htG2 : G_real ^ 2 * (2 * lam / (η ^ 3 * n_real)) ≤ 1 / 8) :
    -(2 * lam / (η ^ 3 * n_real)) * ((η / 4) * lam) +
      ((η ^ 4 / 4) * n_real) * ((2 * lam / (η ^ 3 * n_real)) ^ 2 / 4 +
        G_real ^ 2 * (2 * lam / (η ^ 3 * n_real)) ^ 3) ≤
      -(1 - η) * lam ^ 2 / n_real := by
  set t₂ := 2 * lam / (η ^ 3 * n_real)
  have hquad : t₂ ^ 2 / 4 + G_real ^ 2 * t₂ ^ 3 ≤ (3 / 8) * t₂ ^ 2 := by
    have h1 : G_real ^ 2 * t₂ ^ 3 = (G_real ^ 2 * t₂) * t₂ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_right htG2 (sq_nonneg t₂)]
  have hstep1 :
      -t₂ * ((η / 4) * lam) + ((η ^ 4 / 4) * n_real) * (t₂ ^ 2 / 4 + G_real ^ 2 * t₂ ^ 3) ≤
      -t₂ * ((η / 4) * lam) + ((η ^ 4 / 4) * n_real) * ((3 / 8) * t₂ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ (η ^ 4 / 4) * n_real)]
  have heq : -t₂ * ((η / 4) * lam) + ((η ^ 4 / 4) * n_real) * ((3 / 8) * t₂ ^ 2) =
      -(1 / (8 * η ^ 2)) * (lam ^ 2 / n_real) := by
    dsimp [t₂]; have := hη0.ne'; have := hn_pos.ne'; field_simp; ring
  have hcoef : -(1 / (8 * η ^ 2)) ≤ -(1 - η) := by
    have h8η_pos : 0 < 8 * η ^ 2 := by positivity
    have h2 : (1 - η) * (8 * η ^ 2) ≤ 1 := by
      have hid : 1 - (1 - η) * (8 * η ^ 2) = (1 - 2 * η) * (1 + 2 * η - 4 * η ^ 2) := by ring
      have hfac1 : 0 < 1 - 2 * η := by linarith
      have hfac2 : 0 < 1 + 2 * η - 4 * η ^ 2 := by
        have : η ^ 2 < 1 / 4 := by nlinarith
        linarith
      nlinarith
    linarith [(le_div_iff₀ h8η_pos).mpr h2]
  have hstep2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ lam ^ 2 / n_real by positivity)
  linarith [show -(1 - η) * (lam ^ 2 / n_real) = -(1 - η) * lam ^ 2 / n_real by ring]

/-- **Sharp Two-Sided Chernoff Bound for Contiguous Hadamard Lacunary Cosine Sums**: for every
gap ratio `q > 1` and precision `η ∈ (0, 1 / 2)`, there exist thresholds `N₀ ≥ 1` and `c₀ > 0`
depending only on `q` and `η` such that for ANY integer sequence `a : ℕ → ℕ` that is positive and
`q`-lacunary on `Set.Ici 1`, any offset `M : ℕ`, any block length `n ≥ N₀`, and any `λ > 0` with
`λ ≤ c₀ * n`, the Lebesgue measure of
`{x ∈ [0, 1] | λ ≤ |∑_{k ∈ Ioc M (M + n)} cos(2π a_k x)|}` is bounded by
`4 * exp(-(1 - η) λ² / n)`. -/
theorem exists_lacunaryCosSum_chernoff {q η : ℝ} (hq : 1 < q) (hη0 : 0 < η) (hη : η < 1 / 2) :
    ∃ (N₀ : ℕ) (c₀ : ℝ), 1 ≤ N₀ ∧ 0 < c₀ ∧
      ∀ (a : ℕ → ℕ), (∀ k ≥ 1, 0 < a k) → (∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) →
      ∀ (M n : ℕ), N₀ ≤ n →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ c₀ * (n : ℝ) →
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
            lam ≤ |∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ≤
          4 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by
  obtain ⟨G, hG1, hG_pow⟩ := exists_pow_gt_of_one_lt hq (2 * q ^ 2 / (q - 1) ^ 2)
  let L : ℕ := max G (⌈(8 * (G : ℝ)) / η ^ 4⌉₊ + 1)
  have hL1 : 1 ≤ L := hG1.trans (le_max_left _ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
  let P : ℕ := L + G
  have hP_pos : (0 : ℝ) < (P : ℝ) := by dsimp [P]; positivity
  have hGL_ratio : (G : ℝ) / (P : ℝ) ≤ η ^ 4 / 8 := by
    have hL_ge : (8 * (G : ℝ)) / η ^ 4 ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
    have hmul : 8 * (G : ℝ) ≤ η ^ 4 * (L : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < η ^ 4)).mp hL_ge]
    rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 8)]
    have hLP : (L : ℝ) ≤ (P : ℝ) := by dsimp [P]; push_cast; linarith
    nlinarith [show 0 ≤ η ^ 4 by positivity]
  let N₀ : ℕ := max 1 (⌈(8 * (G : ℝ)) / η ^ 4⌉₊ + 1)
  have hN₀1 : 1 ≤ N₀ := le_max_left _ _
  let c₁ : ℝ := min (1 / (4 * (L : ℝ))) (η / (32 * (L : ℝ) ^ 2))
  let c₂ : ℝ := min (η ^ 3 / (4 * (G : ℝ))) (η ^ 3 / (16 * (G : ℝ) ^ 2))
  let c₀ : ℝ := min c₁ c₂
  refine ⟨N₀, c₀, hN₀1, lt_min (by dsimp [c₁]; positivity) (by dsimp [c₂]; positivity), ?_⟩
  intro a hpos hstep M n hn lam hlam_pos hlam_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hN₀1.trans hn)
  let K : ℕ := n / P + 1
  obtain ⟨_, hcard_big, hcard_gap⟩ := periodic_block_decomp_Ioc M n L G hL1 hG1 (fun _ ↦ 0)
  let U_fn : ℝ → ℝ := fun x ↦
    ∑ r ∈ Finset.range K, ∑ k ∈ bigBlockIoc M n L G r, Real.cos (2 * Real.pi * (a k : ℝ) * x)
  let V_fn : ℝ → ℝ := fun x ↦
    ∑ r ∈ Finset.range K, ∑ k ∈ gapBlockIoc M n L G r, Real.cos (2 * Real.pi * (a k : ℝ) * x)
  have hS_eq : ∀ x : ℝ,
      ∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x) = U_fn x + V_fn x :=
    fun x ↦ (periodic_block_decomp_Ioc M n L G hL1 hG1
      (fun k ↦ Real.cos (2 * Real.pi * (a k : ℝ) * x))).1
  have hlam_div_n : lam / (n : ℝ) ≤ c₀ := (div_le_iff₀ hn_pos).mpr hlam_le
  let t₁ : ℝ := 2 * (1 - η / 4) * lam / (n : ℝ)
  have ht₁_pos : 0 < t₁ := by
    have : 0 < 1 - η / 4 := by linarith
    dsimp [t₁]; positivity
  have ht₁_le : t₁ ≤ 2 * c₁ := by
    have h2 : lam / (n : ℝ) ≤ c₁ := hlam_div_n.trans (min_le_left _ _)
    rw [show t₁ = 2 * (1 - η / 4) * (lam / (n : ℝ)) by dsimp [t₁]; ring]
    have h1m_le : 1 - η / 4 ≤ 1 := by linarith
    have hlam_nn : 0 ≤ lam / (n : ℝ) := by positivity
    nlinarith
  have ht₁_L_half : t₁ * (L : ℝ) ≤ 1 / 2 := by
    have hc₁_1 : c₁ ≤ 1 / (4 * (L : ℝ)) := min_le_left _ _
    have hmul : 2 * c₁ * (L : ℝ) ≤ 1 / 2 := by
      calc 2 * c₁ * (L : ℝ) ≤ 2 * (1 / (4 * (L : ℝ))) * (L : ℝ) := by gcongr
        _ = 1 / 2 := by field_simp; ring
    nlinarith
  have ht₁_L2 : (L : ℝ) ^ 2 * t₁ ≤ η / 16 := by
    have hc₁_2 : c₁ ≤ η / (32 * (L : ℝ) ^ 2) := min_le_right _ _
    calc (L : ℝ) ^ 2 * t₁ ≤ (L : ℝ) ^ 2 * (2 * c₁) := by gcongr
      _ ≤ (L : ℝ) ^ 2 * (2 * (η / (32 * (L : ℝ) ^ 2))) := by gcongr
      _ = η / 16 := by field_simp; ring
  have htail_U : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | (1 - η / 4) * lam ≤ |U_fn x|} ≤
      2 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by
    have hraw := tail_bound_from_periodic_blocks hq hpos hstep (K := K) (L_max := L) hG_pow
      (bLo := fun r ↦ M + r * (L + G) + 1) (bHi := fun r ↦ M + r * (L + G) + L)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      (fun r _ ↦ by
        have : (r + 1) * (L + G) = r * (L + G) + L + G := by ring
        omega)
      (B := bigBlockIoc M n L G)
      (fun _ _ _ hk ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk).2).1; omega,
          (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk).2).2⟩)
      (fun r _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans_eq (by
        rw [Nat.card_Ioc]; omega))
      (N_tot := (n : ℝ)) (A := (1 - η / 4) * lam) (t := t₁)
      (by exact_mod_cast hcard_big) ht₁_pos ht₁_L_half
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (chernoff_exp_algebra_big hη0 hη hn_pos ht₁_L2)) (by norm_num))
  have hgap_sum_le : (∑ r ∈ Finset.range K, ((gapBlockIoc M n L G r).card : ℝ)) ≤
      (η ^ 4 / 4) * (n : ℝ) := by
    have hKG_nat : (∑ r ∈ Finset.range K, ((gapBlockIoc M n L G r).card : ℝ)) ≤
        (K : ℝ) * (G : ℝ) := by exact_mod_cast hcard_gap
    have hdiv_le : ((n / P : ℕ) : ℝ) ≤ (n : ℝ) / (P : ℝ) := Nat.cast_div_le
    have hKG_le : (K : ℝ) * (G : ℝ) ≤ (n : ℝ) * ((G : ℝ) / (P : ℝ)) + (G : ℝ) := by
      rw [show (K : ℝ) = ((n / P : ℕ) : ℝ) + 1 by dsimp [K]; push_cast; ring, add_mul, one_mul]
      have h1 : ((n / P : ℕ) : ℝ) * (G : ℝ) ≤ ((n : ℝ) / (P : ℝ)) * (G : ℝ) := by gcongr
      linarith [show ((n : ℝ) / (P : ℝ)) * (G : ℝ) = (n : ℝ) * ((G : ℝ) / (P : ℝ)) by ring]
    have hGn_le : (G : ℝ) ≤ (η ^ 4 / 8) * (n : ℝ) := by
      have hn_ge : (8 * (G : ℝ)) / η ^ 4 ≤ (n : ℝ) :=
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))).trans
          (Nat.cast_le.mpr hn)
      linarith [(div_le_iff₀ (by positivity : 0 < η ^ 4)).mp hn_ge]
    have hn_ratio : (n : ℝ) * ((G : ℝ) / (P : ℝ)) ≤ (η ^ 4 / 8) * (n : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hGL_ratio hn_pos.le]
    linarith
  let t₂ : ℝ := 2 * lam / (η ^ 3 * (n : ℝ))
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
  have ht₂_le : t₂ ≤ 2 * c₂ / η ^ 3 := by
    have hlam_c₂ : lam / (n : ℝ) ≤ c₂ := hlam_div_n.trans (min_le_right _ _)
    rw [show t₂ = (2 * (lam / (n : ℝ))) / η ^ 3 by dsimp [t₂]; ring]
    gcongr
  have ht₂_G_half : t₂ * (G : ℝ) ≤ 1 / 2 := by
    have hc₂_1 : c₂ ≤ η ^ 3 / (4 * (G : ℝ)) := min_le_left _ _
    calc t₂ * (G : ℝ) ≤ (2 * c₂ / η ^ 3) * (G : ℝ) := by gcongr
      _ ≤ (2 * (η ^ 3 / (4 * (G : ℝ))) / η ^ 3) * (G : ℝ) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  have ht₂_G2 : (G : ℝ) ^ 2 * t₂ ≤ 1 / 8 := by
    have hc₂_2 : c₂ ≤ η ^ 3 / (16 * (G : ℝ) ^ 2) := min_le_right _ _
    calc (G : ℝ) ^ 2 * t₂ ≤ (G : ℝ) ^ 2 * (2 * c₂ / η ^ 3) := by gcongr
      _ ≤ (G : ℝ) ^ 2 * (2 * (η ^ 3 / (16 * (G : ℝ) ^ 2)) / η ^ 3) := by gcongr
      _ = 1 / 8 := by field_simp; ring
  have htail_V : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | (η / 4) * lam ≤ |V_fn x|} ≤
      2 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by
    have hraw := tail_bound_from_periodic_blocks hq hpos hstep (K := K) (L_max := G) hG_pow
      (bLo := fun r ↦ M + r * (L + G) + L + 1) (bHi := fun r ↦ M + (r + 1) * (L + G))
      (fun _ _ ↦ by omega)
      (fun r _ ↦ by
        have : (r + 1) * (L + G) = r * (L + G) + L + G := by ring
        omega)
      (fun r _ ↦ by
        have : (r + 1) * (L + G) = r * (L + G) + L + G := by ring
        omega)
      (B := gapBlockIoc M n L G)
      (fun _ _ _ hk ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk).2).1; omega,
          (Finset.mem_Ioc.mp (Finset.mem_inter.mp hk).2).2⟩)
      (fun r _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans_eq (by
        rw [Nat.card_Ioc]
        have : M + (r + 1) * (L + G) = M + r * (L + G) + L + G := by ring
        omega))
      (N_tot := (η ^ 4 / 4) * (n : ℝ)) (A := (η / 4) * lam) (t := t₂)
      hgap_sum_le ht₂_pos ht₂_G_half
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (chernoff_exp_algebra_gap hη0 hη hn_pos ht₂_G2)) (by norm_num))
  have hsub : {x ∈ Set.Icc (0 : ℝ) 1 |
        lam ≤ |∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ⊆
      {x ∈ Set.Icc (0 : ℝ) 1 | (1 - η / 4) * lam ≤ |U_fn x|} ∪
      {x ∈ Set.Icc (0 : ℝ) 1 | (η / 4) * lam ≤ |V_fn x|} := by
    intro x ⟨hxI, hxlam⟩
    rw [hS_eq x] at hxlam
    have htri := abs_add_le (U_fn x) (V_fn x)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hnot
    linarith [hnot.1 hxI, hnot.2 hxI]
  have hIcc_ne_top : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hfin_union : volume ({x ∈ Set.Icc (0 : ℝ) 1 | (1 - η / 4) * lam ≤ |U_fn x|} ∪
      {x ∈ Set.Icc (0 : ℝ) 1 | (η / 4) * lam ≤ |V_fn x|}) ≠ ⊤ :=
    measure_ne_top_of_subset (by rintro _ (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx) hIcc_ne_top
  calc
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        lam ≤ |∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x)|}
      ≤ volume.real ({x ∈ Set.Icc (0 : ℝ) 1 | (1 - η / 4) * lam ≤ |U_fn x|} ∪
          {x ∈ Set.Icc (0 : ℝ) 1 | (η / 4) * lam ≤ |V_fn x|}) :=
          measureReal_mono hsub hfin_union
    _ ≤ volume.real {x ∈ Set.Icc (0 : ℝ) 1 | (1 - η / 4) * lam ≤ |U_fn x|} +
          volume.real {x ∈ Set.Icc (0 : ℝ) 1 | (η / 4) * lam ≤ |V_fn x|} :=
          measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) +
          2 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := add_le_add htail_U htail_V
    _ = 4 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by ring

/-! ### 4. Equipartition-Cell Rescaling Helpers & Cell Chernoff Bound -/

/-- Rescaling a `1`-periodic measurable predicate to an equipartition cell `[b / D, (b + 1) / D]`
multiplies its Lebesgue measure on `[0, 1]` by `1 / D`. -/
theorem volume_real_Icc_cell_eq_div_of_periodic {D b : ℕ} (hD : 0 < D)
    {P : ℝ → Prop} (hmeas : MeasurableSet {x : ℝ | P x}) (hper : ∀ x : ℝ, P (x + 1) ↔ P x) :
    volume.real {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) | P ((D : ℝ) * x)} =
      (1 / (D : ℝ)) * volume.real {x ∈ Set.Icc (0 : ℝ) 1 | P x} := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hper_nat : ∀ (m : ℕ) (y : ℝ), P (y + (m : ℝ)) ↔ P y := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro y; rw [Nat.cast_succ, ← add_assoc, hper, ih]
  let T : ℝ → ℝ := fun x ↦ (D : ℝ) * x - (b : ℝ)
  have hset : {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) | P ((D : ℝ) * x)} =
      T ⁻¹' ({y ∈ Set.Icc (0 : ℝ) 1 | P y}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, T]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hPx⟩
      have h1 := (div_le_iff₀' hDR).mp hlo; have h2 := (le_div_iff₀' hDR).mp hhi
      exact ⟨⟨by linarith, by linarith⟩,
        (hper_nat b ((D : ℝ) * x - (b : ℝ))).mp (by ring_nf; exact hPx)⟩
    · rintro ⟨⟨h0, h1⟩, hPy⟩
      have hPx := (hper_nat b ((D : ℝ) * x - (b : ℝ))).mpr hPy
      rw [sub_add_cancel] at hPx
      exact ⟨⟨(div_le_iff₀' hDR).mpr (by linarith), (le_div_iff₀' hDR).mpr (by linarith)⟩, hPx⟩
  let S₀ : Set ℝ := {y ∈ Set.Icc (0 : ℝ) 1 | P y}
  have hm_shift : MeasurableSet ((· + (-(b : ℝ))) ⁻¹' S₀) :=
    (measurable_id.add measurable_const) (measurableSet_Icc.inter hmeas)
  have hvol_mul : volume (T ⁻¹' S₀) = ENNReal.ofReal (1 / (D : ℝ)) * volume S₀ := by
    rw [show T ⁻¹' S₀ = ((D : ℝ) * ·) ⁻¹' ((· + (-(b : ℝ))) ⁻¹' S₀) by
      ext x; simp [T, sub_eq_add_neg]]
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ ((· + (-(b : ℝ))) ⁻¹' S₀))
      (Real.map_volume_mul_left hDR.ne')
    rw [Measure.map_apply (measurable_const_mul (D : ℝ)) hm_shift,
      _root_.smul_apply, smul_eq_mul, measure_preimage_add_right] at hmap
    rw [hmap, abs_of_pos (inv_pos.mpr hDR), one_div]
  rw [hset, Measure.real, Measure.real, hvol_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- Shifted divisor-quotient integer sequence extending `(a (M + j) / D)_{1 ≤ j ≤ N}` by geometric
growth `(⌈q⌉₊ + 1) ^ (j - N)` beyond `N`, preserving `q`-lacunarity on `Set.Ici 1`. -/
@[expose] noncomputable def shiftedDivSeq (a : ℕ → ℕ) (q : ℝ) (M N D j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ N then a (M + j) / D
  else (a (M + N) / D) * (⌈q⌉₊ + 1) ^ (j - N)

/-- Definitional equality for `shiftedDivSeq`. -/
theorem shiftedDivSeq_def (a : ℕ → ℕ) (q : ℝ) (M N D j : ℕ) :
    shiftedDivSeq a q M N D j =
      if j = 0 then 0
      else if j ≤ N then a (M + j) / D
      else (a (M + N) / D) * (⌈q⌉₊ + 1) ^ (j - N) := rfl

/-- Evaluation of `shiftedDivSeq` on positive indices `1 ≤ j ≤ N`. -/
@[simp, grind =]
theorem shiftedDivSeq_apply_of_le (a : ℕ → ℕ) (q : ℝ) {M N D j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    shiftedDivSeq a q M N D j = a (M + j) / D := by
  unfold shiftedDivSeq
  rw [ite_eq_right (by omega), ite_eq_left hjN]

/-- Positivity, `q`-lacunarity, and rescaled partial-sum equality for `shiftedDivSeq`. -/
theorem shiftedDivSeq_lacunary_props {a : ℕ → ℕ} {q : ℝ}
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {M N D : ℕ} (hN : 1 ≤ N) (hD : 0 < D) (hdvd : ∀ k ∈ Finset.Ioc M (M + N), D ∣ a k) :
    (∀ j ≥ 1, 0 < shiftedDivSeq a q M N D j) ∧
    (∀ j ≥ 1, q * (shiftedDivSeq a q M N D j : ℝ) ≤ (shiftedDivSeq a q M N D (j + 1) : ℝ)) ∧
    (∀ {k : ℕ}, k ≤ N → ∀ x : ℝ,
      ∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x) =
        ∑ j ∈ Finset.Ioc 0 (0 + k),
          Real.cos (2 * Real.pi * (shiftedDivSeq a q M N D j : ℝ) * ((D : ℝ) * x))) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hval_pos : ∀ j ≥ 1, shiftedDivSeq a q M N D j =
      if j ≤ N then a (M + j) / D else (a (M + N) / D) * (⌈q⌉₊ + 1) ^ (j - N) := by
    intro j hj1; unfold shiftedDivSeq; rw [ite_eq_right (by omega : j ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1
    rw [hval_pos j hj1]
    have haMN_pos : 0 < a (M + N) / D :=
      Nat.div_pos (Nat.le_of_dvd (hpos (M + N) (by omega))
        (hdvd (M + N) (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))) hD
    split_ifs with hjN
    · exact Nat.div_pos (Nat.le_of_dvd (hpos (M + j) (by omega))
        (hdvd (M + j) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))) hD
    · exact Nat.mul_pos haMN_pos (pow_pos (by omega) _)
  · intro j hj1
    rw [hval_pos j hj1, hval_pos (j + 1) (by omega)]
    have hq_le : q ≤ ((⌈q⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil q]
    by_cases hjN1 : j + 1 ≤ N
    · rw [ite_eq_left (by omega : j ≤ N), ite_eq_left hjN1]
      have h1 := hdvd (M + j) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      have h2 := hdvd (M + (j + 1)) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      have hc1 : ((a (M + j) / D : ℕ) : ℝ) = (a (M + j) : ℝ) / (D : ℝ) := Nat.cast_div h1 hDR.ne'
      have hc2 : ((a (M + (j + 1)) / D : ℕ) : ℝ) = (a (M + j + 1) : ℝ) / (D : ℝ) := by
        have heq : M + (j + 1) = M + j + 1 := by omega
        rw [heq, Nat.cast_div (heq ▸ h2) hDR.ne']
      rw [hc1, hc2, ← mul_div_assoc, div_le_div_iff_of_pos_right hDR]
      exact hstep (M + j) (by omega)
    · by_cases hjN : j ≤ N
      · have hjeq : j = N := by omega
        subst hjeq
        rw [ite_eq_left le_rfl, ite_eq_right hjN1, Nat.add_sub_cancel_left, pow_one, Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
      · rw [ite_eq_right hjN, ite_eq_right hjN1, show j + 1 - N = (j - N) + 1 by omega,
          pow_succ, ← mul_assoc, Nat.cast_mul, Nat.cast_mul]
        rw [show ((a (M + N) / D : ℕ) : ℝ) * (((⌈q⌉₊ + 1) ^ (j - N) : ℕ) : ℝ) =
            ((a (M + N) / D * (⌈q⌉₊ + 1) ^ (j - N) : ℕ) : ℝ) by rw [Nat.cast_mul]]
        exact (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  · intro k hk x
    refine Finset.sum_bij (fun i _ ↦ i - M) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Ioc.mp hi; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ _; have := Finset.mem_Ioc.mp hi₁; have := Finset.mem_Ioc.mp hi₂; omega
    · intro j hj; have := Finset.mem_Ioc.mp hj
      exact ⟨M + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi_ioc := Finset.mem_Ioc.mp hi
      have hb_eq : shiftedDivSeq a q M N D (i - M) = a i / D := by
        rw [hval_pos (i - M) (by omega), ite_eq_left (by omega : i - M ≤ N),
          show M + (i - M) = i by omega]
      have hdvd_i : D ∣ a i := hdvd i (Finset.mem_Ioc.mpr ⟨hi_ioc.1, by omega⟩)
      have hmul_D : (shiftedDivSeq a q M N D (i - M) : ℝ) * (D : ℝ) = (a i : ℝ) := by
        rw [hb_eq, Nat.cast_div hdvd_i hDR.ne', div_mul_cancel₀ _ hDR.ne']
      congr 1
      rw [← hmul_D]; ring

/-- Equipartition-cell Chernoff bound: if `D > 0` divides `a k` for every
`k ∈ Finset.Ioc M (M + n)`, then on ANY cell `[b / D, (b + 1) / D]` the tail measure scales by
`1 / D` with the same `(1 - η)` Gaussian exponent. -/
theorem exists_lacunaryCosSum_chernoff_Icc_div {q η : ℝ} (hq : 1 < q) (hη0 : 0 < η)
    (hη : η < 1 / 2) :
    ∃ (N₀ : ℕ) (c₀ : ℝ), 1 ≤ N₀ ∧ 0 < c₀ ∧
      ∀ (a : ℕ → ℕ), (∀ k ≥ 1, 0 < a k) →
      (∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) →
      ∀ (M n D b : ℕ), N₀ ≤ n → 0 < D → (∀ k ∈ Finset.Ioc M (M + n), D ∣ a k) →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ c₀ * (n : ℝ) →
        volume.real {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) |
            lam ≤ |∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ≤
          (4 / (D : ℝ)) * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by
  obtain ⟨N₀, c₀, hN₀1, hc₀_pos, hchern⟩ := exists_lacunaryCosSum_chernoff hq hη0 hη
  refine ⟨N₀, c₀, hN₀1, hc₀_pos, ?_⟩
  intro a hpos hstep M n D b hn hD hdvd lam hlam_pos hlam_le
  obtain ⟨hb_pos, hb_step, hsum_eq⟩ :=
    shiftedDivSeq_lacunary_props (q := q) hpos hstep (hN₀1.trans hn) hD hdvd
  let bSeq := shiftedDivSeq a q M n D
  let P_pred : ℝ → Prop := fun y ↦
    lam ≤ |∑ j ∈ Finset.Ioc 0 (0 + n), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y)|
  have hP_meas : MeasurableSet {y : ℝ | P_pred y} :=
    isClosed_Ici.measurableSet.preimage
      (by fun_prop : Continuous (fun y : ℝ ↦
        |∑ j ∈ Finset.Ioc 0 (0 + n), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y)|)).measurable
  have hP_per : ∀ y : ℝ, P_pred (y + 1) ↔ P_pred y := fun y ↦ by
    dsimp [P_pred]
    have heq : ∑ j ∈ Finset.Ioc 0 (0 + n), Real.cos (2 * Real.pi * (bSeq j : ℝ) * (y + 1)) =
        ∑ j ∈ Finset.Ioc 0 (0 + n), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show 2 * Real.pi * (bSeq j : ℝ) * (y + 1) =
          2 * Real.pi * (bSeq j : ℝ) * y + (bSeq j : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_nat_mul_two_pi]
    rw [heq]
  have hset_congr :
      {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) |
          lam ≤ |∑ k ∈ Finset.Ioc M (M + n), Real.cos (2 * Real.pi * (a k : ℝ) * x)|} =
      {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) | P_pred ((D : ℝ) * x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, P_pred]
    exact and_congr_right fun _ ↦ by rw [hsum_eq le_rfl x]
  rw [hset_congr, volume_real_Icc_cell_eq_div_of_periodic (b := b) hD hP_meas hP_per]
  calc
    (1 / (D : ℝ)) * volume.real {x ∈ Set.Icc (0 : ℝ) 1 | P_pred x}
      ≤ (1 / (D : ℝ)) * (4 * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hchern bSeq hb_pos hb_step 0 n hn hlam_pos hlam_le)
          (by positivity)
    _ = (4 / (D : ℝ)) * Real.exp (-(1 - η) * lam ^ 2 / (n : ℝ)) := by ring

end Papers.arxiv_2310_20257
