module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_02899.SimplexBasic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Overloaded Angular Entropy and Bessel Integral Representation of Z_n

Overloaded angular entropy `s(m, ρ, θ₁, θ₂)` (guarded on the zero locus via `EReal`), exponential
conversion `erealExp`, Bessel generating function `besselGenFn`, and the repaired integral
representation of `microPartitionFn n (m * n) (ρ * n)` together with the literal `n = 2`
counterexample for `arXiv:2310.02899v2`.

## Main declarations

- Overloaded angular entropy: `angularAmplitude`, `overloadedEntropy`, `overloadedEntropyReal`,
  `erealExp`, `erealExp_mul_overloadedEntropy`.
- Bessel generating function & integral representation: `besselGenFn`,
  `microPartitionFn_eq_bessel_integral`, `microPartitionFn_eq_bessel_integral_exp`,
  `microPartitionFn_integral_literal_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `thm:microcanonical partition function integral` (`main.tex:524-535`, `1381-1419`):
  `angularAmplitude`, `overloadedEntropy`, `besselGenFn`, `microPartitionFn_eq_bessel_integral`,
  `microPartitionFn_eq_bessel_integral_exp`.

## Formalization Notes

- At `main.tex:529`, `549`, `594`, `603`, `1384`, `1388`, `1392`, and `1416`, a spurious factor
  of `n^2` appears in the denominator of `Z_n(m n, ρ n)` (from pulling out `(ρ ± m)/2` after
  rescaling `(ρ n ± m n)/2`); `microPartitionFn_eq_bessel_integral` proves the repaired identity
  and `microPartitionFn_integral_literal_counterexample` refutes the literal `main.tex:529` RHS at
  `n = 2`, `(m, ρ) = (0, 1)`.
- At `main.tex:533`, `s(m, ρ, θ₁, θ₂)` has a logarithmic singularity when
  `angularAmplitude m ρ θ₁ θ₂ = 0`; `overloadedEntropy` returns `⊥ : EReal` on that zero locus so
  `erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m ρ θ₁ θ₂)` vanishes rather than using the
  totalized default `Real.log 0 = 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2310_02899

/-! ### Overloaded Angular Entropy -/

section OverloadedEntropy

/-- Angular amplitude `√((ρ + m)/2) cos θ₁ + √((ρ - m)/2) cos θ₂` (`main.tex:533`). -/
noncomputable def angularAmplitude (m ρ θ₁ θ₂ : ℝ) : ℝ :=
  Real.sqrt ((ρ + m) / 2) * Real.cos θ₁ + Real.sqrt ((ρ - m) / 2) * Real.cos θ₂

/-- Definitional expansion of `angularAmplitude`. -/
theorem angularAmplitude_def (m ρ θ₁ θ₂ : ℝ) :
    angularAmplitude m ρ θ₁ θ₂ =
      Real.sqrt ((ρ + m) / 2) * Real.cos θ₁ + Real.sqrt ((ρ - m) / 2) * Real.cos θ₂ := by rfl

/-- Evaluation of `angularAmplitude` at `θ₁ = 0`, `θ₂ = 0`. -/
@[simp]
theorem angularAmplitude_zero_zero (m ρ : ℝ) :
    angularAmplitude m ρ 0 0 = Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2) := by
  rw [angularAmplitude_def, Real.cos_zero, mul_one, mul_one]

/-- Continuity of `angularAmplitude m ρ` in `(θ₁, θ₂)`. -/
theorem continuous_angularAmplitude (m ρ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ angularAmplitude m ρ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ angularAmplitude m ρ p.1 p.2) =
      fun p ↦ Real.sqrt ((ρ + m) / 2) * Real.cos p.1 +
        Real.sqrt ((ρ - m) / 2) * Real.cos p.2 := funext fun p ↦ angularAmplitude_def _ _ _ _
  rw [heq]
  exact (continuous_const.mul (Real.continuous_cos.comp continuous_fst)).add
    (continuous_const.mul (Real.continuous_cos.comp continuous_snd))

/-- Uniform bound on `|angularAmplitude m ρ θ₁ θ₂|`. -/
theorem abs_angularAmplitude_le (m ρ θ₁ θ₂ : ℝ) :
    |angularAmplitude m ρ θ₁ θ₂| ≤ Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2) := by
  rw [angularAmplitude_def]
  calc |Real.sqrt ((ρ + m) / 2) * Real.cos θ₁ + Real.sqrt ((ρ - m) / 2) * Real.cos θ₂|
      ≤ |Real.sqrt ((ρ + m) / 2) * Real.cos θ₁| +
          |Real.sqrt ((ρ - m) / 2) * Real.cos θ₂| := abs_add_le _ _
    _ = Real.sqrt ((ρ + m) / 2) * |Real.cos θ₁| +
          Real.sqrt ((ρ - m) / 2) * |Real.cos θ₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt ((ρ + m) / 2) * 1 + Real.sqrt ((ρ - m) / 2) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one θ₁
        · exact Real.abs_cos_le_one θ₂
    _ = Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2) := by ring

/-- Strict positivity of `angularAmplitude m ρ 0 0` for `(m, ρ) ∈ domainA`. -/
theorem angularAmplitude_pos_zero_zero {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    0 < angularAmplitude m ρ 0 0 := by
  rw [angularAmplitude_zero_zero]
  exact add_pos (Real.sqrt_pos.mpr (pos_add_div_two_of_mem_domainA h))
    (Real.sqrt_pos.mpr (pos_sub_div_two_of_mem_domainA h))

/-- Overloaded angular entropy `s(m, ρ, θ₁, θ₂) : EReal` (`main.tex:533`), guarded by `⊥` on the
zero locus `angularAmplitude m ρ θ₁ θ₂ = 0`. -/
noncomputable def overloadedEntropy (m ρ θ₁ θ₂ : ℝ) : EReal :=
  if angularAmplitude m ρ θ₁ θ₂ = 0 then ⊥
  else ((1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2) : ℝ) : EReal)

/-- Definitional expansion of `overloadedEntropy`. -/
theorem overloadedEntropy_def (m ρ θ₁ θ₂ : ℝ) :
    overloadedEntropy m ρ θ₁ θ₂ =
      if angularAmplitude m ρ θ₁ θ₂ = 0 then ⊥
      else ((1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2) : ℝ) : EReal) := by rfl

/-- Value of `overloadedEntropy` on the zero locus. -/
@[simp]
theorem overloadedEntropy_of_eq_zero {m ρ θ₁ θ₂ : ℝ} (h : angularAmplitude m ρ θ₁ θ₂ = 0) :
    overloadedEntropy m ρ θ₁ θ₂ = ⊥ := by
  simp only [overloadedEntropy_def, h, ↓reduceIte]

/-- Value of `overloadedEntropy` away from the zero locus. -/
theorem overloadedEntropy_of_ne_zero {m ρ θ₁ θ₂ : ℝ} (h : angularAmplitude m ρ θ₁ θ₂ ≠ 0) :
    overloadedEntropy m ρ θ₁ θ₂ =
      ((1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2) : ℝ) : EReal) := by
  simp only [overloadedEntropy_def, h, ↓reduceIte]

/-- Real-valued overloaded angular entropy for smooth local calculus away from the zero locus. -/
noncomputable def overloadedEntropyReal (m ρ θ₁ θ₂ : ℝ) : ℝ :=
  1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2)

/-- Definitional expansion of `overloadedEntropyReal`. -/
theorem overloadedEntropyReal_def (m ρ θ₁ θ₂ : ℝ) :
    overloadedEntropyReal m ρ θ₁ θ₂ = 1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2) := by rfl

/-- Compatibility between `overloadedEntropy` and `overloadedEntropyReal` away from zeros. -/
theorem overloadedEntropy_eq_coe_overloadedEntropyReal {m ρ θ₁ θ₂ : ℝ}
    (h : angularAmplitude m ρ θ₁ θ₂ ≠ 0) :
    overloadedEntropy m ρ θ₁ θ₂ = (overloadedEntropyReal m ρ θ₁ θ₂ : EReal) := by
  rw [overloadedEntropy_of_ne_zero h, overloadedEntropyReal_def]

/-- Extended-real exponential `EReal → ℝ` mapping `⊥ ↦ 0`, `(x : ℝ) ↦ exp x`, `⊤ ↦ 0`. -/
noncomputable def erealExp : EReal → ℝ
  | ⊥ => 0
  | (x : ℝ) => Real.exp x
  | ⊤ => 0

/-- Evaluates `erealExp` at `⊥`. -/
@[simp]
theorem erealExp_bot : erealExp ⊥ = 0 := by rfl

/-- Evaluates `erealExp` at `⊤`. -/
@[simp]
theorem erealExp_top : erealExp ⊤ = 0 := by rfl

/-- Evaluates `erealExp` at a real coercion. -/
@[simp]
theorem erealExp_coe (x : ℝ) : erealExp (x : EReal) = Real.exp x := by rfl

/-- Nonnegativity of `erealExp`. -/
theorem erealExp_nonneg (x : EReal) : 0 ≤ erealExp x := by
  cases x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => simp [(Real.exp_pos r).le]

/-- Exact exponential identity `exp (-(n - 1)) * erealExp ((n - 1) * s(m, ρ, θ₁, θ₂)) =
angularAmplitude^(2n - 2)` for `2 ≤ n` (`main.tex:529-534`). -/
theorem erealExp_mul_overloadedEntropy {n : ℕ} (hn : 2 ≤ n) (m ρ θ₁ θ₂ : ℝ) :
    Real.exp (-(n - 1 : ℝ)) *
        erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m ρ θ₁ θ₂) =
      (angularAmplitude m ρ θ₁ θ₂) ^ (2 * n - 2) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  by_cases h0 : angularAmplitude m ρ θ₁ θ₂ = 0
  · rw [h0, overloadedEntropy_of_eq_zero h0, EReal.coe_mul_bot_of_pos hn1_pos, erealExp_bot,
      mul_zero, zero_pow (by omega)]
  · rw [overloadedEntropy_of_ne_zero h0, ← EReal.coe_mul, erealExp_coe, ← Real.exp_add]
    have hpow_pos : 0 < (angularAmplitude m ρ θ₁ θ₂) ^ 2 := sq_pos_of_ne_zero h0
    have harg : -(n - 1 : ℝ) + (n - 1 : ℝ) * (1 + Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2)) =
        ((n - 1 : ℕ) : ℝ) * Real.log ((angularAmplitude m ρ θ₁ θ₂) ^ 2) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [harg, ← Real.log_pow, Real.exp_log (pow_pos hpow_pos _), ← pow_mul]
    congr 1
    omega

end OverloadedEntropy

/-! ### Bessel Generating Function and Integral Representation of Z_n -/

section BesselGeneratingFunction

/-- Generating function `G(z) = (1/4) √((ρ² - m²)/4) z² I_{-1}(√((ρ+m)/2) z) I_{-1}(√((ρ-m)/2) z)`
(`main.tex:1400`). -/
noncomputable def besselGenFn (m ρ : ℝ) (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) : ℂ) * z ^ 2 *
    Complex.besselI (-1) ((Real.sqrt ((ρ + m) / 2) : ℂ) * z) *
    Complex.besselI (-1) ((Real.sqrt ((ρ - m) / 2) : ℂ) * z)

/-- Definitional expansion of `besselGenFn`. -/
theorem besselGenFn_def (m ρ : ℝ) (z : ℂ) :
    besselGenFn m ρ z =
      (1 / 4 : ℂ) * (Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) : ℂ) * z ^ 2 *
        Complex.besselI (-1) ((Real.sqrt ((ρ + m) / 2) : ℂ) * z) *
        Complex.besselI (-1) ((Real.sqrt ((ρ - m) / 2) : ℂ) * z) := by rfl

private noncomputable def besselHalfCoeff (a : ℝ) (r : ℕ) : ℂ :=
  if Even r ∧ 2 ≤ r then
    ((a : ℂ) / 2) ^ r /
      ((((r / 2 - 1).factorial : ℕ) : ℂ) * (((r / 2).factorial : ℕ) : ℂ))
  else 0

private lemma besselHalfCoeff_of_even {a : ℝ} {j : ℕ} :
    besselHalfCoeff a (2 * j + 2) =
      ((a : ℂ) / 2) ^ (2 * j + 2) / (((j.factorial : ℕ) : ℂ) * (((j + 1).factorial : ℕ) : ℂ)) := by
  have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  have h2 : 2 ≤ 2 * j + 2 := by omega
  have hdiv : (2 * j + 2) / 2 = j + 1 := by omega
  simp only [besselHalfCoeff, hev, h2, and_self, ↓reduceIte, hdiv, Nat.add_sub_cancel]

private lemma besselHalfCoeff_eq_zero_of_notMem_range {a : ℝ} {r : ℕ}
    (hr : r ∉ Set.range (fun j : ℕ ↦ 2 * j + 2)) :
    besselHalfCoeff a r = 0 := by
  have hnot : ¬ (Even r ∧ 2 ≤ r) := by
    rintro ⟨⟨k, rfl⟩, h2⟩
    apply hr
    refine ⟨k - 1, ?_⟩
    dsimp only
    omega
  simp only [besselHalfCoeff, hnot, ↓reduceIte]

private lemma hasSum_besselHalfCoeff (a : ℝ) (z : ℂ) :
    HasSum (fun r : ℕ ↦ besselHalfCoeff a r * z ^ r)
      (((a : ℂ) * z / 2) * Complex.besselI (-1) ((a : ℂ) * z)) := by
  have hI : Complex.besselI (-1 : ℂ) ((a : ℂ) * z) = Complex.besselI (1 : ℕ) ((a : ℂ) * z) := by
    simpa using Complex.besselI_neg_int 1 ((a : ℂ) * z)
  rw [hI]
  have hsum := (Complex.hasSum_besselI_natCast 1 ((a : ℂ) * z)).mul_left ((a : ℂ) * z / 2)
  have hφ_inj : Function.Injective (fun j : ℕ ↦ 2 * j + 2) := fun j₁ j₂ h ↦ by
    dsimp only at h; omega
  refine (Function.Injective.hasSum_iff hφ_inj (fun r hr ↦ by
    rw [besselHalfCoeff_eq_zero_of_notMem_range hr, zero_mul])).mp ?_
  refine hsum.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [besselHalfCoeff_of_even, div_mul_eq_mul_div, ← mul_pow,
    show ((a : ℂ) / 2) * z = (a : ℂ) * z / 2 by ring,
    show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ']
  ring

private lemma summable_norm_besselHalfCoeff (a : ℝ) (z : ℂ) :
    Summable (fun r : ℕ ↦ ‖besselHalfCoeff a r * z ^ r‖) := by
  let w : ℝ := ‖(a : ℂ) * z‖
  have hcomplex := (Complex.hasSum_besselI_natCast 1 (w : ℂ)).mul_left ((w : ℂ) / 2)
  have hreal : HasSum (fun j : ℕ ↦ (w / 2) * ((w / 2) ^ (2 * j + 1) /
      ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))))
      (((w : ℂ) / 2 * Complex.besselI (1 : ℕ) (w : ℂ)).re) := by
    have hre := hcomplex.map Complex.reCLM Complex.reCLM.continuous
    refine hre.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hcast : ((w : ℂ) / 2) * (((w : ℂ) / 2) ^ (2 * j + 1) /
        (((j.factorial : ℕ) : ℂ) * (((j + 1).factorial : ℕ) : ℂ))) =
        (((w / 2) * ((w / 2) ^ (2 * j + 1) /
          ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hφ_inj : Function.Injective (fun j : ℕ ↦ 2 * j + 2) := fun j₁ j₂ h ↦ by
    dsimp only at h; omega
  refine (Function.Injective.summable_iff hφ_inj (fun r hr ↦ by
    rw [besselHalfCoeff_eq_zero_of_notMem_range hr, zero_mul, norm_zero])).mp ?_
  refine hreal.summable.congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [besselHalfCoeff_of_even, norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  calc w / 2 * ((w / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      = (w / 2) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ']; ring
    _ = (‖((a : ℂ) / 2) * z‖) ^ (2 * j + 2) /
          ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
        rw [show ((a : ℂ) / 2) * z = ((a : ℂ) * z) / 2 by ring, norm_div, Complex.norm_ofNat,
          show ‖(a : ℂ) * z‖ = w from rfl]
    _ = ‖(a : ℂ) / 2‖ ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) *
          ‖z‖ ^ (2 * j + 2) := by
        rw [norm_mul, mul_pow]; ring

private lemma besselGenFn_factor {m ρ : ℝ} (h : (m, ρ) ∈ domainA) (z : ℂ) :
    besselGenFn m ρ z =
      (((Real.sqrt ((ρ + m) / 2) : ℂ) * z / 2) *
          Complex.besselI (-1) ((Real.sqrt ((ρ + m) / 2) : ℂ) * z)) *
        (((Real.sqrt ((ρ - m) / 2) : ℂ) * z / 2) *
          Complex.besselI (-1) ((Real.sqrt ((ρ - m) / 2) : ℂ) * z)) := by
  have hadd : 0 ≤ (ρ + m) / 2 := (pos_add_div_two_of_mem_domainA h).le
  have hmul : Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2) =
      Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) := by
    rw [← Real.sqrt_mul hadd]
    congr 1; ring
  rw [besselGenFn_def, ← hmul, Complex.ofReal_mul]
  ring

private lemma hasSum_besselGenFn_series {m ρ : ℝ} (h : (m, ρ) ∈ domainA) (z : ℂ) :
    HasSum (fun r : ℕ ↦
      (∑ kl ∈ Finset.antidiagonal r,
        besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 *
          besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2) * z ^ r)
      (besselGenFn m ρ z) := by
  let a := Real.sqrt ((ρ + m) / 2)
  let b := Real.sqrt ((ρ - m) / 2)
  have ha := hasSum_besselHalfCoeff a z
  have hb := hasSum_besselHalfCoeff b z
  have hna := summable_norm_besselHalfCoeff a z
  have hnb := summable_norm_besselHalfCoeff b z
  have hprod := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb).symm
  have hsum_anti := summable_sum_mul_antidiagonal_of_summable_norm' hna ha.summable hnb hb.summable
  rw [ha.tsum_eq, hb.tsum_eq, ← besselGenFn_factor h z] at hprod
  have hhas : HasSum (fun r : ℕ ↦ ∑ kl ∈ Finset.antidiagonal r,
      (besselHalfCoeff a kl.1 * z ^ kl.1) * (besselHalfCoeff b kl.2 * z ^ kl.2))
      (besselGenFn m ρ z) := by
    rw [← hprod]
    exact hsum_anti.hasSum
  refine hhas.congr_fun fun r ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

private lemma summable_norm_besselGenFn_series (m ρ : ℝ) :
    Summable (fun r : ℕ ↦ ‖∑ kl ∈ Finset.antidiagonal r,
      besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 *
        besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2‖) := by
  have h1 := summable_norm_besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) 1
  have h2 := summable_norm_besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) 1
  simpa using summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2

private lemma hasFPowerSeriesOnBall_besselGenFn_series {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    HasFPowerSeriesOnBall (besselGenFn m ρ)
      (FormalMultilinearSeries.ofScalars ℂ fun r : ℕ ↦
        ∑ kl ∈ Finset.antidiagonal r,
          besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 *
            besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2) 0 1 := by
  refine ⟨?_, zero_lt_one, fun {y} _ ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_summable _ (r := 1) ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using summable_norm_besselGenFn_series m ρ
  · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact hasSum_besselGenFn_series h y

/-- Integrand of the double-angle representation of `besselGenFn m ρ z`. -/
private noncomputable def besselAngleIntegral (m ρ : ℝ) (r : ℕ) : ℝ :=
  ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
    Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ r

private lemma besselGenFn_eq_integral (m ρ : ℝ) (z : ℂ) :
    besselGenFn m ρ z =
      (1 / 4 : ℂ) * (Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) : ℂ) * z ^ 2 * (1 / (Real.pi : ℂ) ^ 2) *
        ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
            Complex.exp (z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) := by
  let a := Real.sqrt ((ρ + m) / 2)
  let b := Real.sqrt ((ρ - m) / 2)
  have hI1 := Complex.besselI_int_eq_integral (-1) ((a : ℂ) * z)
  have hI2 := Complex.besselI_int_eq_integral (-1) ((b : ℂ) * z)
  have hcos_neg : ∀ θ : ℝ, Complex.cos ((((-1 : ℤ) : ℂ) * (θ : ℂ))) = Complex.cos (θ : ℂ) :=
    fun θ ↦ by simp
  have h1 : Complex.besselI (-1) ((a : ℂ) * z) = (1 / (Real.pi : ℂ)) *
      ∫ θ₁ in (0 : ℝ)..Real.pi,
        (Real.cos θ₁ : ℂ) * Complex.exp (z * (a * Real.cos θ₁ : ℝ)) := by
    rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, hI1]
    congr 1
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [hcos_neg, ← Complex.ofReal_cos]
    push_cast; ring
  have h2 : Complex.besselI (-1) ((b : ℂ) * z) = (1 / (Real.pi : ℂ)) *
      ∫ θ₂ in (0 : ℝ)..Real.pi,
        (Real.cos θ₂ : ℂ) * Complex.exp (z * (b * Real.cos θ₂ : ℝ)) := by
    rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, hI2]
    congr 1
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    rw [hcos_neg, ← Complex.ofReal_cos]
    push_cast; ring
  rw [besselGenFn_def, h1, h2]
  have hmul_int :
      (∫ θ₁ in (0 : ℝ)..Real.pi,
          (Real.cos θ₁ : ℂ) * Complex.exp (z * (a * Real.cos θ₁ : ℝ))) *
        (∫ θ₂ in (0 : ℝ)..Real.pi,
          (Real.cos θ₂ : ℂ) * Complex.exp (z * (b * Real.cos θ₂ : ℝ))) =
      ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
        (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
          Complex.exp (z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    rw [angularAmplitude_def]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  rw [← hmul_int]
  ring

private lemma hasSum_integral_exp_angularAmplitude (m ρ : ℝ) (z : ℂ) :
    HasSum (fun r : ℕ ↦
        ((besselAngleIntegral m ρ r / (r.factorial : ℝ) : ℝ) : ℂ) * z ^ r)
      (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
        (Real.cos θ₁ * Real.cos θ₂ : ℂ) * Complex.exp (z * (angularAmplitude m ρ θ₁ θ₂ : ℂ))) := by
  let M : ℝ := Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)
  have hbound_inner : ∀ r : ℕ, ∀ θ₁ θ₂ : ℝ,
      ‖(Real.cos θ₁ * Real.cos θ₂ : ℂ) *
        ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ))‖ ≤
        (M * ‖z‖) ^ r / (r.factorial : ℝ) := fun r θ₁ θ₂ ↦ by
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcos12 : |Real.cos θ₁| * |Real.cos θ₂| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_cos_le_one θ₁) (Real.abs_cos_le_one θ₂)
        (abs_nonneg _) zero_le_one
    have hamp : |angularAmplitude m ρ θ₁ θ₂| ≤ M := abs_angularAmplitude_le m ρ θ₁ θ₂
    calc (|Real.cos θ₁| * |Real.cos θ₂|) *
          ((‖z‖ * |angularAmplitude m ρ θ₁ θ₂|) ^ r / (r.factorial : ℝ))
        ≤ 1 * ((‖z‖ * M) ^ r / (r.factorial : ℝ)) := by gcongr
      _ = (M * ‖z‖) ^ r / (r.factorial : ℝ) := by ring
  have hsumm_bound : Summable (fun r : ℕ ↦ (M * ‖z‖) ^ r / (r.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (M * ‖z‖)
  have hinner : ∀ θ₁ : ℝ,
      HasSum (fun r : ℕ ↦ ∫ θ₂ in (0 : ℝ)..Real.pi,
          (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
            ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ)))
        (∫ θ₂ in (0 : ℝ)..Real.pi, (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
          Complex.exp (z * (angularAmplitude m ρ θ₁ θ₂ : ℂ))) := fun θ₁ ↦ by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun r _ ↦ (M * ‖z‖) ^ r / (r.factorial : ℝ))
      (fun r ↦ (by
        have hcont_c : Continuous fun θ₂ : ℝ ↦ angularAmplitude m ρ θ₁ θ₂ :=
          (continuous_angularAmplitude m ρ).comp (continuous_const.prodMk continuous_id)
        exact (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp hcont_c)).pow r
            |>.div_const _))).aestronglyMeasurable))
      (fun r ↦ Filter.Eventually.of_forall fun θ₂ _ ↦ hbound_inner r θ₁ θ₂)
      (Filter.Eventually.of_forall fun _ _ ↦ hsumm_bound)
      _root_.intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ₂ _ ↦ ?_)
    have hexp := (NormedSpace.expSeries_div_hasSum_exp
      (z * (angularAmplitude m ρ θ₁ θ₂ : ℂ))).mul_left (Real.cos θ₁ * Real.cos θ₂ : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp
  have hmeas_outer : ∀ r : ℕ, AEStronglyMeasurable (fun θ₁ : ℝ ↦
      ∫ θ₂ in (0 : ℝ)..Real.pi, (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
        ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ)))
      (volume.restrict (uIoc 0 Real.pi)) := fun r ↦ by
    have hcont_all : Continuous fun p : ℝ × ℝ ↦ (Real.cos p.1 * Real.cos p.2 : ℂ) *
        ((z * (angularAmplitude m ρ p.1 p.2 : ℂ)) ^ r / (r.factorial : ℂ)) := by
      refine Continuous.mul ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)))
      · refine Continuous.div_const (Continuous.pow ?_ r) _
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_angularAmplitude m ρ))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_all 0 Real.pi).aestronglyMeasurable
  have hbound_outer : ∀ r : ℕ, ∀ᵐ θ₁ ∂volume, θ₁ ∈ uIoc 0 Real.pi →
      ‖∫ θ₂ in (0 : ℝ)..Real.pi, (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
        ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ))‖ ≤
        Real.pi * ((M * ‖z‖) ^ r / (r.factorial : ℝ)) := fun r ↦
    Filter.Eventually.of_forall fun θ₁ _ ↦ by
      calc ‖∫ θ₂ in (0 : ℝ)..Real.pi, (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
            ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ))‖
          ≤ ((M * ‖z‖) ^ r / (r.factorial : ℝ)) * |Real.pi - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun θ₂ _ ↦ hbound_inner r θ₁ θ₂
        _ = Real.pi * ((M * ‖z‖) ^ r / (r.factorial : ℝ)) := by
            rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm]
  have houter := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun r _ ↦ Real.pi * ((M * ‖z‖) ^ r / (r.factorial : ℝ)))
    hmeas_outer hbound_outer
    (Filter.Eventually.of_forall fun _ _ ↦ hsumm_bound.mul_left Real.pi)
    _root_.intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ₁ _ ↦ hinner θ₁)
  refine houter.congr_fun fun r ↦ ?_
  have hcoeff : ∀ θ₁ : ℝ,
      (∫ θ₂ in (0 : ℝ)..Real.pi, (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
        ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ))) =
      ((∫ θ₂ in (0 : ℝ)..Real.pi, Real.cos θ₁ * Real.cos θ₂ *
        ((angularAmplitude m ρ θ₁ θ₂) ^ r / (r.factorial : ℝ)) : ℝ) : ℂ) * z ^ r := by
    intro θ₁
    have heq : (fun θ₂ : ℝ ↦ (Real.cos θ₁ * Real.cos θ₂ : ℂ) *
          ((z * (angularAmplitude m ρ θ₁ θ₂ : ℂ)) ^ r / (r.factorial : ℂ))) =
        fun θ₂ ↦ ((Real.cos θ₁ * Real.cos θ₂ *
          ((angularAmplitude m ρ θ₁ θ₂) ^ r / (r.factorial : ℝ)) : ℝ) : ℂ) * z ^ r := by
      funext θ₂
      rw [mul_pow]
      push_cast
      ring
    rw [heq, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp_rw [hcoeff, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  congr 2
  rw [besselAngleIntegral]
  simp_rw [← mul_div_assoc, intervalIntegral.integral_div]

private noncomputable def besselIntCoeff (m ρ : ℝ) (r : ℕ) : ℂ :=
  if 2 ≤ r then
    ((1 / 4 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (1 / Real.pi ^ 2) *
      besselAngleIntegral m ρ (r - 2) / (((r - 2).factorial : ℕ) : ℝ) : ℝ)
  else 0

private lemma hasFPowerSeriesOnBall_besselGenFn_integral (m ρ : ℝ) :
    HasFPowerSeriesOnBall (besselGenFn m ρ)
      (FormalMultilinearSeries.ofScalars ℂ (besselIntCoeff m ρ)) 0 1 := by
  let M : ℝ := Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)
  let K : ℝ := (1 / 4 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (1 / Real.pi ^ 2) *
    (Real.pi * Real.pi)
  have hbound_int : ∀ k : ℕ, |besselAngleIntegral m ρ k| ≤ Real.pi * Real.pi * M ^ k := by
    intro k
    have hinner : ∀ θ₁ : ℝ, |∫ θ₂ in (0 : ℝ)..Real.pi,
        Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ k| ≤
        Real.pi * M ^ k := fun θ₁ ↦ by
      calc |∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ k|
          = ‖∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ k‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ M ^ k * |Real.pi - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun θ₂ _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
              have hcos12 : |Real.cos θ₁| * |Real.cos θ₂| ≤ 1 := by
                simpa using mul_le_mul (Real.abs_cos_le_one θ₁) (Real.abs_cos_le_one θ₂)
                  (abs_nonneg _) zero_le_one
              have hpow : |angularAmplitude m ρ θ₁ θ₂| ^ k ≤ M ^ k :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_angularAmplitude_le m ρ θ₁ θ₂) k
              calc |Real.cos θ₁| * |Real.cos θ₂| * |angularAmplitude m ρ θ₁ θ₂| ^ k
                  ≤ 1 * M ^ k := mul_le_mul hcos12 hpow (pow_nonneg (abs_nonneg _) _) zero_le_one
                _ = M ^ k := one_mul _
        _ = Real.pi * M ^ k := by rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm]
    calc |besselAngleIntegral m ρ k|
        = ‖∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ k‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (Real.pi * M ^ k) * |Real.pi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun θ₁ _ ↦ by
            rw [Real.norm_eq_abs]; exact hinner θ₁
      _ = Real.pi * Real.pi * M ^ k := by rw [sub_zero, abs_of_pos Real.pi_pos]; ring
  have hsumm : Summable (fun r : ℕ ↦ ‖besselIntCoeff m ρ r‖) := by
    have hshift : Summable (fun k : ℕ ↦ K * (M ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial M).mul_left K
    have hinj : Function.Injective (fun k : ℕ ↦ k + 2) := fun _ _ h ↦ by
      dsimp only at h; omega
    refine (Function.Injective.summable_iff hinj (fun r hr ↦ ?_)).mp ?_
    · have hr2 : ¬ 2 ≤ r := fun h2 ↦ hr ⟨r - 2, by dsimp only; omega⟩
      simp [besselIntCoeff, hr2]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hshift
      dsimp only [Function.comp_apply, besselIntCoeff]
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have hden : |((k.factorial : ℕ) : ℝ)| = ((k.factorial : ℕ) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, hden,
        abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi ^ 2)]
      calc (1 / 4 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (1 / Real.pi ^ 2) *
            |besselAngleIntegral m ρ k| / (k.factorial : ℝ)
          ≤ (1 / 4 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (1 / Real.pi ^ 2) *
              (Real.pi * Real.pi * M ^ k) / (k.factorial : ℝ) := by gcongr; exact hbound_int k
        _ = K * (M ^ k / (k.factorial : ℝ)) := by simp only [K]; ring
  refine ⟨?_, zero_lt_one, fun {y} _ ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_summable _ (r := 1) ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsumm
  · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [besselGenFn_eq_integral m ρ y]
    have hmul := (hasSum_integral_exp_angularAmplitude m ρ y).mul_left
      ((1 / 4 : ℂ) * (Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) : ℂ) * y ^ 2 * (1 / (Real.pi : ℂ) ^ 2))
    have hinj : Function.Injective (fun k : ℕ ↦ k + 2) := fun _ _ h ↦ by
      dsimp only at h; omega
    refine (Function.Injective.hasSum_iff hinj (fun r hr ↦ ?_)).mp ?_
    · have hr2 : ¬ 2 ≤ r := fun h2 ↦ hr ⟨r - 2, by dsimp only; omega⟩
      simp [besselIntCoeff, hr2]
    · refine hmul.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply, besselIntCoeff]
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_add]
      push_cast
      ring

/-- Exact relation between `microPartitionFn n (m * n) (ρ * n)` and `iteratedDeriv (2 * n)` of
the Bessel generating function `besselGenFn m ρ` at `0` (`main.tex:1392`, repaired without the
spurious `n^2`). -/
theorem microPartitionFn_eq_iteratedDeriv_besselGenFn {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    (microPartitionFn n (m * n) (ρ * n) : ℂ) =
      ((2 : ℂ) ^ (2 * n + 1) * (n : ℂ) ^ (n - 2) * (n.factorial : ℂ)) /
          ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) *
        (iteratedDeriv (2 * n) (besselGenFn m ρ) 0 / ((2 * n).factorial : ℂ)) := by
  have hps := hasFPowerSeriesOnBall_besselGenFn_series h
  have hps2 := hps.analyticAt.hasFPowerSeriesAt
  have heq_fms := hps2.eq_formalMultilinearSeries hps.hasFPowerSeriesAt
  have hcoeff := congrArg (fun p ↦ FormalMultilinearSeries.coeff p (2 * n)) heq_fms
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  rw [hcoeff]
  have hsum_anti :
      (∑ kl ∈ Finset.antidiagonal (2 * n),
        besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 *
          besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2) =
      ((1 / 4 : ℂ) ^ n) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (((ρ + m : ℂ) / 2) ^ k / ((((k - 1).factorial : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ))) *
        (((ρ - m : ℂ) / 2) ^ (n - k) /
          ((((n - k - 1).factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ))) := by
    let g : ℕ × ℕ → ℂ := fun kl ↦
      besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 *
        besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2
    have hfilt : ∑ kl ∈ Finset.antidiagonal (2 * n), g kl =
        ∑ kl ∈ (Finset.antidiagonal (2 * n)).filter
          (fun kl ↦ kl.1 ∈ (Finset.Icc 1 (n - 1)).image (fun k ↦ 2 * k)), g kl := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun kl hmem hnot ↦ ?_).symm
      rw [Finset.mem_antidiagonal] at hmem
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc,
        not_exists, not_and] at hnot
      dsimp only [g]
      by_cases h1 : Even kl.1 ∧ 2 ≤ kl.1
      · rcases h1.1 with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        have hk2 : ¬ (Even kl.2 ∧ 2 ≤ kl.2) := by
          rintro ⟨_, hkl2⟩
          exact hnot (Finset.mem_antidiagonal.mpr hmem) k ⟨hk1, by omega⟩ (by omega)
        have hb2 : besselHalfCoeff (Real.sqrt ((ρ - m) / 2)) kl.2 = 0 := by
          simp only [besselHalfCoeff, hk2, ↓reduceIte]
        rw [hb2, mul_zero]
      · have hb1 : besselHalfCoeff (Real.sqrt ((ρ + m) / 2)) kl.1 = 0 := by
          simp only [besselHalfCoeff, h1, ↓reduceIte]
        rw [hb1, zero_mul]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_bij (fun kl hkl ↦ kl.1 / 2) ?_ ?_ ?_ ?_
    · intro kl hkl
      have hm := (Finset.mem_filter.mp hkl).2
      rcases Finset.mem_image.mp hm with ⟨k, hk, hk_eq⟩
      rw [← hk_eq, show 2 * k / 2 = k by omega]
      exact hk
    · intro kl₁ hkl₁ kl₂ hkl₂ heq
      have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkl₁).1
      have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkl₂).1
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hkl₁).2 with ⟨k₁, _, hk1⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hkl₂).2 with ⟨k₂, _, hk2⟩
      have : k₁ = k₂ := by rw [← hk1, ← hk2] at heq; omega
      ext <;> omega
    · intro k hk
      refine ⟨(2 * k, 2 * (n - k)), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by
        have := (Finset.mem_Icc.mp hk).2; omega),
        Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩, by omega⟩
    · intro kl hkl
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hkl).2 with ⟨k, hk, hk_eq⟩
      have hk_bd := Finset.mem_Icc.mp hk
      have hanti := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkl).1
      have hkl1 : kl.1 = 2 * k := hk_eq.symm
      have hkl2 : kl.2 = 2 * (n - k) := by omega
      dsimp only [g]
      rw [hkl1, hkl2]
      have ha_ev : Even (2 * k) ∧ 2 ≤ 2 * k := ⟨⟨k, by omega⟩, by omega⟩
      have hb_ev : Even (2 * (n - k)) ∧ 2 ≤ 2 * (n - k) := ⟨⟨n - k, by omega⟩, by omega⟩
      simp only [besselHalfCoeff, ha_ev, hb_ev, and_self, ↓reduceIte,
        show 2 * k / 2 = k by omega, show 2 * (n - k) / 2 = n - k by omega]
      have ha_sq : ((Real.sqrt ((ρ + m) / 2) : ℂ) / 2) ^ (2 * k) =
          ((ρ + m : ℂ) / 2) ^ k / (4 : ℂ) ^ k := by
        rw [div_pow, pow_mul, pow_mul, ← Complex.ofReal_pow,
          Real.sq_sqrt (pos_add_div_two_of_mem_domainA h).le]
        push_cast; norm_num
      have hb_sq : ((Real.sqrt ((ρ - m) / 2) : ℂ) / 2) ^ (2 * (n - k)) =
          ((ρ - m : ℂ) / 2) ^ (n - k) / (4 : ℂ) ^ (n - k) := by
        rw [div_pow, pow_mul, pow_mul, ← Complex.ofReal_pow,
          Real.sq_sqrt (pos_sub_div_two_of_mem_domainA h).le]
        push_cast; norm_num
      have h4pow : (1 / 4 : ℂ) ^ n = ((4 : ℂ) ^ k)⁻¹ * ((4 : ℂ) ^ (n - k))⁻¹ := by
        rw [one_div, inv_pow, ← mul_inv, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [ha_sq, hb_sq, h4pow]
      ring
  rw [hsum_anti, microPartitionFn_eq_sum_of_mem_domainA hn h]
  have hrho_sub : (ρ : ℂ) - m ≠ 0 := by
    have := (pos_sub_div_two_of_mem_domainA h).ne'
    intro h0; apply this
    have : ρ - m = 0 := by exact_mod_cast h0
    linarith
  have hrho_add : (ρ : ℂ) + m ≠ 0 := by
    have := (pos_add_div_two_of_mem_domainA h).ne'
    intro h0; apply this
    have : ρ + m = 0 := by exact_mod_cast h0
    linarith
  have hdiff_ne : (ρ : ℂ) ^ 2 - (m : ℂ) ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero hrho_add hrho_sub
  have h4n : (2 : ℂ) ^ (2 * n + 1) * (1 / 4 : ℂ) ^ n = 2 := by
    rw [one_div, inv_pow, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
    have h2n_ne : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [h2n_ne]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bd := Finset.mem_Icc.mp hk
  have hkn : k ≤ n := by omega
  have hk1 : 1 ≤ k := hk_bd.1
  have hnk1 : 1 ≤ n - k := by omega
  have hchoose : ((n.choose k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) *
      (((n - k).factorial : ℕ) : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_pow : (n : ℂ) ^ (n - 2) = (n : ℂ) ^ (k - 1) * (n : ℂ) ^ (n - k - 1) := by
    rw [← pow_add, show (k - 1) + (n - k - 1) = n - 2 by omega]
  have hpk : (((ρ : ℂ) * n + m * n) / 2) ^ (k - 1) =
      (n : ℂ) ^ (k - 1) * (((ρ : ℂ) + m) / 2) ^ (k - 1) := by
    rw [← mul_pow]; congr 1; ring
  have hpnk : (((ρ : ℂ) * n - m * n) / 2) ^ (n - k - 1) =
      (n : ℂ) ^ (n - k - 1) * (((ρ : ℂ) - m) / 2) ^ (n - k - 1) := by
    rw [← mul_pow]; congr 1; ring
  have hpow_k : (((ρ : ℂ) + m) / 2) ^ k =
      (((ρ : ℂ) + m) / 2) ^ (k - 1) * (((ρ : ℂ) + m) / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hpow_nk : (((ρ : ℂ) - m) / 2) ^ (n - k) =
      (((ρ : ℂ) - m) / 2) ^ (n - k - 1) * (((ρ : ℂ) - m) / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hnk1]
  have hfac1 : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (((n - k - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac4 : (((n - k).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_rho : (((ρ : ℂ) + m) / 2) * (((ρ : ℂ) - m) / 2) =
      ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) / 4 := by ring
  calc (1 / 2 : ℂ) * (((n.choose k : ℕ) : ℂ) *
          ((((ρ : ℂ) * n + m * n) / 2) ^ (k - 1) / (((k - 1).factorial : ℕ) : ℂ)) *
          ((((ρ : ℂ) * n - m * n) / 2) ^ (n - k - 1) / (((n - k - 1).factorial : ℕ) : ℂ)))
      = (1 / 2 : ℂ) * (n.factorial : ℂ) /
          (((k.factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ)) *
          ((n : ℂ) ^ (n - 2) * ((((ρ : ℂ) + m) / 2) ^ (k - 1) / (((k - 1).factorial : ℕ) : ℂ)) *
            ((((ρ : ℂ) - m) / 2) ^ (n - k - 1) / (((n - k - 1).factorial : ℕ) : ℂ))) := by
        rw [← hchoose, hn_pow, hpk, hpnk]
        field_simp [hfac1, hfac2, hfac3, hfac4]
    _ = (2 : ℂ) * ((n : ℂ) ^ (n - 2) * (n.factorial : ℂ)) / ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) *
          (((((ρ : ℂ) + m) / 2) * (((ρ : ℂ) - m) / 2)) *
            ((((ρ : ℂ) + m) / 2) ^ (k - 1) /
              ((((k - 1).factorial : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) *
            ((((ρ : ℂ) - m) / 2) ^ (n - k - 1) /
              ((((n - k - 1).factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ))))) := by
        rw [hprod_rho]
        field_simp [hdiff_ne, hfac1, hfac2, hfac3, hfac4]
        ring
    _ = ((2 : ℂ) ^ (2 * n + 1) * (n : ℂ) ^ (n - 2) * (n.factorial : ℂ)) /
          ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) * ((1 / 4 : ℂ) ^ n *
          ((((ρ : ℂ) + m) / 2) ^ k /
            ((((k - 1).factorial : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) *
          ((((ρ : ℂ) - m) / 2) ^ (n - k) /
            ((((n - k - 1).factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ))))) := by
        rw [hpow_k, hpow_nk]
        calc (2 : ℂ) * ((n : ℂ) ^ (n - 2) * (n.factorial : ℂ)) / ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) *
              (((((ρ : ℂ) + m) / 2) * (((ρ : ℂ) - m) / 2)) *
                ((((ρ : ℂ) + m) / 2) ^ (k - 1) /
                  ((((k - 1).factorial : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) *
                ((((ρ : ℂ) - m) / 2) ^ (n - k - 1) /
                  ((((n - k - 1).factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ)))))
            = ((2 : ℂ) ^ (2 * n + 1) * (1 / 4 : ℂ) ^ n) *
                ((n : ℂ) ^ (n - 2) * (n.factorial : ℂ)) / ((ρ : ℂ) ^ 2 - (m : ℂ) ^ 2) *
                (((((ρ : ℂ) + m) / 2) * (((ρ : ℂ) - m) / 2)) *
                  ((((ρ : ℂ) + m) / 2) ^ (k - 1) /
                    ((((k - 1).factorial : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) *
                  ((((ρ : ℂ) - m) / 2) ^ (n - k - 1) /
                    ((((n - k - 1).factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ))))) := by
                rw [h4n]
          _ = _ := by ring

/-- Exact derivative `G^{(2n)}(0)` in integral form (`main.tex:1412`). -/
theorem iteratedDeriv_besselGenFn_eq_integral {n : ℕ} (hn : 2 ≤ n) (m ρ : ℝ) :
    iteratedDeriv (2 * n) (besselGenFn m ρ) 0 =
      ((1 / 2 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (((2 * n).choose 2 : ℕ) : ℝ) *
        (1 / Real.pi ^ 2) *
        ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ (2 * n - 2) : ℝ) := by
  have hps := hasFPowerSeriesOnBall_besselGenFn_integral m ρ
  have hps2 := hps.analyticAt.hasFPowerSeriesAt
  have heq_fms := hps2.eq_formalMultilinearSeries hps.hasFPowerSeriesAt
  have hcoeff := congrArg (fun p ↦ FormalMultilinearSeries.coeff p (2 * n)) heq_fms
  simp only [FormalMultilinearSeries.coeff_ofScalars, besselIntCoeff,
    show 2 ≤ 2 * n by omega, ↓reduceIte] at hcoeff
  have hfac_ne : (((2 * n).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hderiv := (div_eq_iff hfac_ne).mp hcoeff
  rw [hderiv]
  have hchoose : (((2 * n).choose 2 : ℕ) : ℝ) * (((2 * n - 2).factorial : ℕ) : ℝ) * 2 =
      ((2 * n).factorial : ℝ) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2 * n by omega)
    have hmul' : (2 * n).choose 2 * (2 * n - 2).factorial * 2 = (2 * n).factorial := by
      simpa [Nat.factorial_two, mul_assoc, mul_comm, mul_left_comm] using hmul
    exact_mod_cast hmul'
  have hsub_fac_ne : (((2 * n - 2).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq_real :
      ((1 / 4 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (1 / Real.pi ^ 2) *
          besselAngleIntegral m ρ (2 * n - 2) / (((2 * n - 2).factorial : ℕ) : ℝ)) *
          ((2 * n).factorial : ℝ) =
        (1 / 2 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (((2 * n).choose 2 : ℕ) : ℝ) *
          (1 / Real.pi ^ 2) * besselAngleIntegral m ρ (2 * n - 2) := by
    rw [← hchoose]
    field_simp [hsub_fac_ne]
    ring
  rw [← Complex.ofReal_natCast ((2 * n).factorial), ← Complex.ofReal_mul, heq_real,
    besselAngleIntegral]

/-- **Repaired Lemma `thm:microcanonical partition function integral`** (`main.tex:524-535`,
`1381-1419`, without the spurious `n^2` in the denominator of `main.tex:529`). -/
theorem microPartitionFn_eq_bessel_integral {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    microPartitionFn n (m * n) (ρ * n) =
      ((2 : ℝ) ^ (2 * n - 1) * (n : ℝ) ^ (n - 2) * (n.factorial : ℝ)) /
          (((2 * n).factorial : ℝ) * Real.sqrt (ρ ^ 2 - m ^ 2)) *
        ((2 * n).choose 2 : ℝ) * (1 / Real.pi ^ 2) *
        ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ (2 * n - 2) := by
  have hc := microPartitionFn_eq_iteratedDeriv_besselGenFn hn h
  rw [iteratedDeriv_besselGenFn_eq_integral hn m ρ] at hc
  have hreal_eq : microPartitionFn n (m * n) (ρ * n) =
      ((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ (n - 2) * (n.factorial : ℝ)) / (ρ ^ 2 - m ^ 2) *
        (((1 / 2 : ℝ) * Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) * (((2 * n).choose 2 : ℕ) : ℝ) *
          (1 / Real.pi ^ 2) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ (2 * n - 2)) /
          ((2 * n).factorial : ℝ)) := by
    apply Complex.ofReal_injective
    rw [hc]
    push_cast
    rfl
  rw [hreal_eq]
  have hrho_pos : 0 < ρ ^ 2 - m ^ 2 := by
    have h1 := pos_add_div_two_of_mem_domainA h
    have h2 := pos_sub_div_two_of_mem_domainA h
    nlinarith
  have hsqrt_ne : Real.sqrt (ρ ^ 2 - m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrho_pos).ne'
  have hsqrt4 : Real.sqrt ((ρ ^ 2 - m ^ 2) / 4) = Real.sqrt (ρ ^ 2 - m ^ 2) / 2 := by
    rw [Real.sqrt_div hrho_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 4 * (2 : ℝ) ^ (2 * n - 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]
    ring
  have hfac_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsqrt4, hpow2]
  have hsq : ρ ^ 2 - m ^ 2 = Real.sqrt (ρ ^ 2 - m ^ 2) ^ 2 := (Real.sq_sqrt hrho_pos.le).symm
  conv_lhs => rw [hsq]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [hsqrt_ne, hfac_ne]
  ring

/-- **Repaired Lemma `thm:microcanonical partition function integral`** expressed in terms of
`erealExp` and `overloadedEntropy` (`main.tex:529`). -/
theorem microPartitionFn_eq_bessel_integral_exp {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    microPartitionFn n (m * n) (ρ * n) =
      ((2 : ℝ) ^ (2 * n - 1) * (n : ℝ) ^ (n - 2) * (n.factorial : ℝ)) /
          (((2 * n).factorial : ℝ) * Real.sqrt (ρ ^ 2 - m ^ 2)) *
        ((2 * n).choose 2 : ℝ) * (Real.exp (-(n - 1 : ℝ)) / Real.pi ^ 2) *
        ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.cos θ₁ * Real.cos θ₂ *
            erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m ρ θ₁ θ₂) := by
  rw [microPartitionFn_eq_bessel_integral hn h]
  have heq :
      (∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.cos θ₁ * Real.cos θ₂ * (angularAmplitude m ρ θ₁ θ₂) ^ (2 * n - 2)) =
        Real.exp (-(n - 1 : ℝ)) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ *
              erealExp (((n - 1 : ℝ) : EReal) * overloadedEntropy m ρ θ₁ θ₂) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    rw [← erealExp_mul_overloadedEntropy hn m ρ θ₁ θ₂]
    ring
  rw [heq]
  ring

/-- Counterexample refuting the literal `main.tex:529` RHS with the spurious `n^2` in the
denominator: at `n = 2`, `(m, ρ) = (0, 1) ∈ domainA`, `microPartitionFn 2 (0 * 2) (1 * 2) = 1`,
whereas the literal `main.tex:529` RHS evaluates to `1 / 4 ≠ 1`. -/
theorem microPartitionFn_integral_literal_counterexample :
    ((0 : ℝ), (1 : ℝ)) ∈ domainA ∧
      microPartitionFn 2 (0 * 2) (1 * 2) = 1 ∧
      ((2 : ℝ) ^ (2 * 2 - 1) * (2 : ℝ) ^ (2 - 2) * ((2 : ℕ).factorial : ℝ)) /
            (((2 * 2).factorial : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) * (2 : ℝ) ^ 2) *
          ((2 * 2).choose 2 : ℝ) * (Real.exp (-((2 : ℕ) - 1 : ℝ)) / Real.pi ^ 2) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ *
              erealExp (((((2 : ℕ) - 1 : ℝ) : EReal)) * overloadedEntropy 0 1 θ₁ θ₂) =
        (1 / 4 : ℝ) ∧
      ((2 : ℝ) ^ (2 * 2 - 1) * (2 : ℝ) ^ (2 - 2) * ((2 : ℕ).factorial : ℝ)) /
            (((2 * 2).factorial : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) * (2 : ℝ) ^ 2) *
          ((2 * 2).choose 2 : ℝ) * (Real.exp (-((2 : ℕ) - 1 : ℝ)) / Real.pi ^ 2) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ *
              erealExp (((((2 : ℕ) - 1 : ℝ) : EReal)) * overloadedEntropy 0 1 θ₁ θ₂) ≠
        microPartitionFn 2 (0 * 2) (1 * 2) := by
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ domainA := by
    rw [mem_domainA_iff]
    norm_num
  have hZ : microPartitionFn 2 (0 * 2) (1 * 2) = 1 := by
    have hs := microPartitionFn_eq_sum_of_mem_domainA (n := 2) (by omega) hmem
    simp only [Nat.cast_ofNat, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hs
    rw [hs]
    norm_num
  have hgood : (1 : ℝ) =
      ((2 : ℝ) ^ (2 * 2 - 1) * (2 : ℝ) ^ (2 - 2) * ((2 : ℕ).factorial : ℝ)) /
          (((2 * 2).factorial : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) *
        ((2 * 2).choose 2 : ℝ) * (Real.exp (-((2 : ℕ) - 1 : ℝ)) / Real.pi ^ 2) *
        ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.cos θ₁ * Real.cos θ₂ *
            erealExp (((((2 : ℕ) - 1 : ℝ) : EReal)) * overloadedEntropy 0 1 θ₁ θ₂) := by
    have hrep := microPartitionFn_eq_bessel_integral_exp (n := 2) (by omega) hmem
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2] at hrep ⊢
    rw [hZ] at hrep
    exact hrep
  have hlit :
      ((2 : ℝ) ^ (2 * 2 - 1) * (2 : ℝ) ^ (2 - 2) * ((2 : ℕ).factorial : ℝ)) /
            (((2 * 2).factorial : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) * (2 : ℝ) ^ 2) *
          ((2 * 2).choose 2 : ℝ) * (Real.exp (-((2 : ℕ) - 1 : ℝ)) / Real.pi ^ 2) *
          ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.cos θ₁ * Real.cos θ₂ *
              erealExp (((((2 : ℕ) - 1 : ℝ) : EReal)) * overloadedEntropy 0 1 θ₁ θ₂) =
        (1 / 4 : ℝ) := by
    calc _ = (1 / (2 : ℝ) ^ 2) *
            (((2 : ℝ) ^ (2 * 2 - 1) * (2 : ℝ) ^ (2 - 2) * ((2 : ℕ).factorial : ℝ)) /
                (((2 * 2).factorial : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) *
              ((2 * 2).choose 2 : ℝ) * (Real.exp (-((2 : ℕ) - 1 : ℝ)) / Real.pi ^ 2) *
              ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
                Real.cos θ₁ * Real.cos θ₂ *
                  erealExp (((((2 : ℕ) - 1 : ℝ) : EReal)) * overloadedEntropy 0 1 θ₁ θ₂)) := by
            ring
      _ = (1 / (2 : ℝ) ^ 2) * 1 := by rw [← hgood]
      _ = (1 / 4 : ℝ) := by norm_num
  refine ⟨hmem, hZ, hlit, ?_⟩
  rw [hlit, hZ]
  norm_num

end BesselGeneratingFunction

end Papers.arxiv_2310_02899
