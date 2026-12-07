module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_10655.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Hypergeometric Integral Transforms, Analyticity, and Simple Poles (`arXiv:2306.10655v2`)

Formalization of the hypergeometric integral representations, analytic continuation and
simple-pole structure in $s$, Kummer/Pfaff linear fractional transformation, large negative-$s$
limit, and incomplete Beta identification from N. S. Witte, *An Infinite Product of the Incomplete
Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`, lines 182--215).

## Main declarations

- `sFactor`, `sFactorC`, `hypergeomFactorC`, `sFactorMeromorphic`, `incompleteBeta`:
  real and complex $s$-dependent hypergeometric factors, partial-fraction meromorphic extension,
  and unregularized incomplete Beta integral.
- `hasSum_sFactorC`, `hasSum_hypergeomFactorC`, `norm_hypergeomFactorC_le`,
  `one_le_re_hypergeomFactorC`, `hypergeomFactorC_ne_zero`, `norm_hypergeomFactorC_sub_le`:
  partial-fraction expansions, right-half-plane bounds, nonvanishing, and Lipschitz estimates.
- `differentiableOn_hypergeomFactorC`, `analyticOnNhd_sFactorC`,
  `sFactorMeromorphic_eq_sFactorC`, `sFactorC_one_add`,
  `tendsto_sub_mul_sFactorC_pole`, `tendsto_sub_mul_div_mul_sFactorC_pole`:
  holomorphicity on $\mathrm{Re}(u) > 0$ / $\mathrm{Re}(s) < 1 + \gamma$, meromorphic partial
  fractions away from poles, regularity at $s = 1 + \gamma$, and exact simple-pole residues at
  $s = 2 + \gamma + k$ (bare factor) and $s = 1 + \gamma + k$ (combined factor).
- `sFactor_eq_integral`, `sFactorC_eq_integral`,
  `one_sub_rpow_mul_sFactor_eq_integral`, `ordinaryHypergeometric_one_div_sub_eq_integral`,
  `sFactor_pfaff_transform`, `sFactor_le_one_sub_rpow_neg`, `tendsto_sFactor_atBot`,
  `sFactor_eq_incompleteBeta`, `incompleteBeta_eq_regularizedIncompleteBeta_mul_beta`:
  Euler and integration-by-parts representations, Kummer/Pfaff transformation (DLMF 15.8.1),
  $s \to -\infty$ limit, and incomplete Beta identification (DLMF 8.17.7).

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`,
lines 182--215):
- Analyticity and simple poles in $s$ (lines 182--185, Eq. `\eqref{MT_functional}`):
  `differentiableOn_hypergeomFactorC`, `analyticOnNhd_sFactorC`, `sFactorMeromorphic`,
  `sFactorMeromorphic_eq_sFactorC`, `sFactorC_one_add`, `tendsto_sub_mul_sFactorC_pole`,
  `tendsto_sub_mul_div_mul_sFactorC_pole`.
- Boundedness as $s \to -\infty$ (lines 186--187):
  `sFactor_le_one_sub_rpow_neg`, `tendsto_sFactor_atBot`.
- Kummer/Pfaff linear fractional transformation (DLMF 15.8.1, lines 188--193):
  `sFactor_pfaff_transform`.
- Alternative integral representation (`\label{F_integral}`, lines 194--198):
  `one_sub_rpow_mul_sFactor_eq_integral`, `ordinaryHypergeometric_one_div_sub_eq_integral`.
- Incomplete Beta identification (DLMF 8.17.7, lines 199--203):
  `incompleteBeta`, `sFactor_eq_incompleteBeta`,
  `incompleteBeta_eq_regularizedIncompleteBeta_mul_beta`.

## Formalization Notes

On lines 183--184 of `2f1_products_v-4.tex`, it is stated that the
bare hypergeometric function ${}_2\mathrm{F}_1(\gamma, 1 + \gamma - s; 2 + \gamma - s; \alpha)$
has simple poles at $s = 1 + \gamma + k$ for all $k \in \mathbb{Z}_{\ge 0}$. At $k = 0$
($s = 1 + \gamma$), the bare hypergeometric function is in fact regular and equals $1$
(`sFactorC_one_add`); the simple pole at $s = 1 + \gamma$ arises from the prefactor
$\gamma / (1 + \gamma - s)$ in the functional equation `\eqref{MT_functional}`. The bare factor
has simple poles at $s = 2 + \gamma + k$ ($k \in \mathbb{N}$, `tendsto_sub_mul_sFactorC_pole`),
while the combined product $(\gamma / (1 + \gamma - s)) \, sFactorC\,\alpha\,\gamma\,s$ has
simple poles at $s = 1 + \gamma + k$ for all $k \in \mathbb{N}$
(`tendsto_sub_mul_div_mul_sFactorC_pole`).
-/

public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory
open scoped Nat Interval

section HypergeometricTransforms

/-- The real $s$-dependent hypergeometric factor
${}_2\mathrm{F}_1(\gamma, 1 + \gamma - s; 2 + \gamma - s; \alpha)$. -/
@[expose] noncomputable def sFactor (α γ s : ℝ) : ℝ :=
  ordinaryHypergeometric γ (1 + γ - s) (2 + γ - s) α

/-- Definitional unfolding of `sFactor`. -/
theorem sFactor_def (α γ s : ℝ) :
    sFactor α γ s = ordinaryHypergeometric γ (1 + γ - s) (2 + γ - s) α := rfl

/-- At `α = 0`, `sFactor 0 γ s = 1`. -/
@[simp, grind =]
theorem sFactor_alpha_zero (γ s : ℝ) : sFactor 0 γ s = 1 := by
  rw [sFactor_def, ordinaryHypergeometric_zero]

/-- At `s = 1 + γ`, `sFactor α γ (1 + γ) = 1`. -/
@[simp, grind =]
theorem sFactor_one_add (α γ : ℝ) : sFactor α γ (1 + γ) = 1 := by
  rw [sFactor_def, show 1 + γ - (1 + γ) = (0 : ℝ) by ring,
    show 2 + γ - (1 + γ) = (1 : ℝ) by ring, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single (L := .unconditional ℕ) 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + 1) (0 : ℝ)).2 ⟨0, Nat.succ_pos m, by simp⟩
    simp [hz]

/-- Specialization `sFactor α γ (1 - ((j : ℝ) - 1) * γ) = hypergeomFactor α γ j`. -/
theorem sFactor_one_sub_nat_sub_one_mul (α γ : ℝ) (j : ℕ) :
    sFactor α γ (1 - ((j : ℝ) - 1) * γ) = hypergeomFactor α γ j := by
  rw [sFactor_def, hypergeomFactor_def]
  congr 1 <;> ring

/-- The complex $s$-dependent hypergeometric factor
${}_2\mathrm{F}_1(\gamma, 1 + \gamma - s; 2 + \gamma - s; \alpha)$. -/
@[expose] noncomputable def sFactorC (α γ : ℝ) (s : ℂ) : ℂ :=
  ordinaryHypergeometric (γ : ℂ) (1 + (γ : ℂ) - s) (2 + (γ : ℂ) - s) (α : ℂ)

/-- Definitional unfolding of `sFactorC`. -/
theorem sFactorC_def (α γ : ℝ) (s : ℂ) :
    sFactorC α γ s =
      ordinaryHypergeometric (γ : ℂ) (1 + (γ : ℂ) - s) (2 + (γ : ℂ) - s) (α : ℂ) := rfl

/-- At `s = 1 + γ`, `sFactorC α γ (1 + (γ : ℂ)) = 1`. -/
@[simp, grind =]
theorem sFactorC_one_add (α γ : ℝ) : sFactorC α γ (1 + (γ : ℂ)) = 1 := by
  rw [sFactorC_def, show 1 + (γ : ℂ) - (1 + (γ : ℂ)) = (0 : ℂ) by ring,
    show 2 + (γ : ℂ) - (1 + (γ : ℂ)) = (1 : ℂ) by ring, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single (L := .unconditional ℕ) 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : (ascPochhammer ℂ (m + 1)).eval (0 : ℂ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + 1) (0 : ℂ)).2 ⟨0, Nat.succ_pos m, by simp⟩
    simp [hz]

/-- At `α = 0`, `sFactorC 0 γ s = 1`. -/
@[simp, grind =]
theorem sFactorC_alpha_zero (γ : ℝ) (s : ℂ) : sFactorC 0 γ s = 1 := by
  rw [sFactorC_def, Complex.ofReal_zero, ordinaryHypergeometric_zero]

/-- Complex index extension of the hypergeometric factors:
$F_u(\alpha, \gamma) := {}_2\mathrm{F}_1(\gamma, u\gamma; 1 + u\gamma; \alpha)$ for
$u \in \mathbb{C}$. -/
@[expose] noncomputable def hypergeomFactorC (α γ : ℝ) (u : ℂ) : ℂ :=
  ordinaryHypergeometric (γ : ℂ) (u * (γ : ℂ)) (1 + u * (γ : ℂ)) (α : ℂ)

/-- Definitional unfolding of `hypergeomFactorC`. -/
theorem hypergeomFactorC_def (α γ : ℝ) (u : ℂ) :
    hypergeomFactorC α γ u =
      ordinaryHypergeometric (γ : ℂ) (u * (γ : ℂ)) (1 + u * (γ : ℂ)) (α : ℂ) := rfl

/-- At `u = 0`, `hypergeomFactorC α γ 0 = 1`. -/
@[simp, grind =]
theorem hypergeomFactorC_zero (α γ : ℝ) : hypergeomFactorC α γ 0 = 1 := by
  rw [hypergeomFactorC_def, zero_mul, add_zero, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single (L := .unconditional ℕ) 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : (ascPochhammer ℂ (m + 1)).eval (0 : ℂ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + 1) (0 : ℂ)).2 ⟨0, Nat.succ_pos m, by simp⟩
    simp [hz]

/-- At `α = 0`, `hypergeomFactorC 0 γ u = 1`. -/
@[simp, grind =]
theorem hypergeomFactorC_alpha_zero (γ : ℝ) (u : ℂ) : hypergeomFactorC 0 γ u = 1 := by
  rw [hypergeomFactorC_def, Complex.ofReal_zero, ordinaryHypergeometric_zero]

private lemma ascPochhammer_ofReal (r : ℝ) (n : ℕ) :
    Complex.ofReal ((ascPochhammer ℝ n).eval r) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

private lemma ordinaryHypergeometric_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      Complex.ofReal (ordinaryHypergeometric a b c x) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
  dsimp only
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (a : ℂ) *
        (ascPochhammer ℂ n).eval (b : ℂ) * ((ascPochhammer ℂ n).eval (c : ℂ))⁻¹) •
        (x : ℂ) ^ n) =
      fun n : ℕ ↦ Complex.ofReal (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
        (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c)⁻¹) • x ^ n) := by
    ext n; simp only [smul_eq_mul, ← ascPochhammer_ofReal]; push_cast; ring
  rw [heq]
  by_cases hs : Summable (fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        ((ascPochhammer ℝ n).eval c)⁻¹) • x ^ n)
  · exact (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable, Complex.ofReal_zero]
    intro hC; exact hs (Complex.summable_ofReal.mp hC)

/-- For real `s`, `sFactorC α γ (s : ℂ)` agrees with `(sFactor α γ s : ℂ)`. -/
theorem sFactorC_ofReal (α γ s : ℝ) : sFactorC α γ (s : ℂ) = (sFactor α γ s : ℂ) := by
  rw [sFactorC_def, sFactor_def, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    show (2 : ℂ) + (γ : ℂ) - (s : ℂ) = Complex.ofReal (2 + γ - s) by push_cast; rfl,
    ordinaryHypergeometric_ofReal]

/-- At a natural number `j : ℕ`, `hypergeomFactorC α γ (j : ℂ) = (hypergeomFactor α γ j : ℂ)`. -/
theorem hypergeomFactorC_natCast (α γ : ℝ) (j : ℕ) :
    hypergeomFactorC α γ (j : ℂ) = (hypergeomFactor α γ j : ℂ) := by
  rw [hypergeomFactorC_def, hypergeomFactor_def,
    show (j : ℂ) * (γ : ℂ) = Complex.ofReal ((j : ℝ) * γ) by push_cast; rfl,
    show (1 : ℂ) + Complex.ofReal ((j : ℝ) * γ) = Complex.ofReal (1 + (j : ℝ) * γ) by
      push_cast; rfl,
    ordinaryHypergeometric_ofReal]

/-- Link between `sFactorC` and `hypergeomFactorC` when `γ ≠ 0`. -/
theorem sFactorC_eq_hypergeomFactorC (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℂ) :
    sFactorC α γ s = hypergeomFactorC α γ ((1 + (γ : ℂ) - s) / (γ : ℂ)) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [sFactorC_def, hypergeomFactorC_def, div_mul_cancel₀ _ hγC,
    show 1 + (1 + (γ : ℂ) - s) = 2 + (γ : ℂ) - s by ring]

/-- Link between `hypergeomFactorC` and `sFactorC` via `s = 1 - (u - 1) * γ`. -/
theorem hypergeomFactorC_eq_sFactorC (α γ : ℝ) (u : ℂ) :
    hypergeomFactorC α γ u = sFactorC α γ (1 - (u - 1) * (γ : ℂ)) := by
  rw [hypergeomFactorC_def, sFactorC_def]; congr 2 <;> ring

private lemma ascPochhammer_eval_div_succ_C {b : ℂ} (hb : ∀ l : ℕ, b + l ≠ 0) (l : ℕ) :
    (ascPochhammer ℂ l).eval b * ((ascPochhammer ℂ l).eval (1 + b))⁻¹ = b / (b + l) := by
  have hstep : b * (ascPochhammer ℂ l).eval (1 + b) = (ascPochhammer ℂ l).eval b * (b + l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring
  have hden : (ascPochhammer ℂ l).eval (1 + b) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    exact hb (k + 1) (by push_cast; linear_combination hk)
  rw [← div_eq_mul_inv, div_eq_div_iff hden (hb l)]; linear_combination hstep.symm

private lemma ascPochhammer_eval_div_succ_C_succ {b : ℂ} (hb : ∀ k : ℕ, 1 + b + k ≠ 0) (l : ℕ) :
    (ascPochhammer ℂ l).eval b * ((ascPochhammer ℂ l).eval (1 + b))⁻¹ =
      if l = 0 then 1 else b / (b + l) := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hstep : b * (ascPochhammer ℂ (m + 1)).eval (1 + b) =
        (ascPochhammer ℂ (m + 1)).eval b * (b + (m + 1 : ℕ)) := by
      clear hb
      induction m with
      | zero => simp only [zero_add, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]; ring
      | succ m ih =>
        rw [ascPochhammer_succ_eval (m + 1), ascPochhammer_succ_eval (m + 1), ← mul_assoc, ih]
        push_cast; ring
    have hden : (ascPochhammer ℂ (m + 1)).eval (1 + b) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hb k (by linear_combination hk)
    have hbm : b + ((m + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
      hb m (by push_cast at h0 ⊢; linear_combination h0)
    rw [← div_eq_mul_inv, div_eq_div_iff hden hbm]; linear_combination hstep.symm

/-- Complex partial-fraction series (`HasSum` form) for `sFactorC α γ s` when `|α| < 1` and
`1 + γ - s` avoids `-ℕ`. -/
theorem hasSum_sFactorC {α γ : ℝ} (hα : |α| < 1) {s : ℂ}
    (hs : ∀ l : ℕ, 1 + (γ : ℂ) - s + (l : ℂ) ≠ 0) :
    HasSum (fun l : ℕ ↦ (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
        ((1 + (γ : ℂ) - s) / (1 + (γ : ℂ) - s + (l : ℂ)))) (sFactorC α γ s) := by
  have hαC : ‖(α : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hα
  have hsum := hasSum_ordinaryHypergeometric (γ : ℂ) (1 + (γ : ℂ) - s) (2 + (γ : ℂ) - s) hαC
  rw [← sFactorC_def] at hsum
  refine hsum.congr_fun fun l ↦ ?_
  rw [ordinaryHypergeometricCoefficient,
    show 2 + (γ : ℂ) - s = 1 + (1 + (γ : ℂ) - s) by ring,
    mul_assoc _ ((ascPochhammer ℂ l).eval (1 + (γ : ℂ) - s)) _,
    ascPochhammer_eval_div_succ_C hs l]
  ring

/-- Complex partial-fraction series (`HasSum` form) for `hypergeomFactorC α γ u` when `|α| < 1`
and `u * γ` avoids `-ℕ`. -/
theorem hasSum_hypergeomFactorC {α γ : ℝ} (hα : |α| < 1) {u : ℂ}
    (hu : ∀ l : ℕ, u * (γ : ℂ) + (l : ℂ) ≠ 0) :
    HasSum (fun l : ℕ ↦ (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
        (u * (γ : ℂ) / (u * (γ : ℂ) + (l : ℂ)))) (hypergeomFactorC α γ u) := by
  rw [hypergeomFactorC_eq_sFactorC]
  refine (hasSum_sFactorC hα fun l ↦ ?_).congr_fun fun l ↦ ?_
  · simpa [show 1 + (γ : ℂ) - (1 - (u - 1) * (γ : ℂ)) = u * (γ : ℂ) by ring] using hu l
  · rw [show 1 + (γ : ℂ) - (1 - (u - 1) * (γ : ℂ)) = u * (γ : ℂ) by ring]

/-- Partial-fraction meromorphic representation of `sFactorC α γ s`:
`1 + ∑' l, α ^ (l + 1) * ((γ)_{l+1} / (l + 1)!) * ((1 + γ - s) / (2 + γ - s + l))`.
It converges on the full punctured plane `ℂ \ {2 + γ + k | k : ℕ}` when `|α| < 1`. -/
@[expose] noncomputable def sFactorMeromorphic (α γ : ℝ) (s : ℂ) : ℂ :=
  1 + ∑' l : ℕ,
    (α : ℂ) ^ (l + 1) *
      ((ascPochhammer ℂ (l + 1)).eval (γ : ℂ) / ((l + 1).factorial : ℂ)) *
      ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))

/-- Definitional unfolding of `sFactorMeromorphic`. -/
theorem sFactorMeromorphic_def (α γ : ℝ) (s : ℂ) :
    sFactorMeromorphic α γ s =
      1 + ∑' l : ℕ,
        (α : ℂ) ^ (l + 1) *
          ((ascPochhammer ℂ (l + 1)).eval (γ : ℂ) / ((l + 1).factorial : ℂ)) *
          ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ))) := rfl

/-- For `|α| < 1` and every `s : ℂ` avoiding the poles `2 + γ + k` (`k : ℕ`),
`sFactorMeromorphic α γ s = sFactorC α γ s`. -/
theorem sFactorMeromorphic_eq_sFactorC {α γ : ℝ} (hα : |α| < 1) {s : ℂ}
    (hs : ∀ k : ℕ, 2 + (γ : ℂ) - s + (k : ℂ) ≠ 0) :
    sFactorMeromorphic α γ s = sFactorC α γ s := by
  have hαC : ‖(α : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hα
  have hsum := hasSum_ordinaryHypergeometric (γ : ℂ) (1 + (γ : ℂ) - s) (2 + (γ : ℂ) - s) hαC
  rw [← sFactorC_def] at hsum
  have hcongr : ∀ l : ℕ,
      (if l = 0 then (1 : ℂ) else
          (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
            ((1 + (γ : ℂ) - s) / (1 + (γ : ℂ) - s + (l : ℂ)))) =
        ordinaryHypergeometricCoefficient (γ : ℂ) (1 + (γ : ℂ) - s) (2 + (γ : ℂ) - s) l *
          (α : ℂ) ^ l := fun l ↦ by
    have hb : ∀ k : ℕ, 1 + (1 + (γ : ℂ) - s) + (k : ℂ) ≠ 0 := fun k ↦ by
      simpa [show 1 + (1 + (γ : ℂ) - s) + (k : ℂ) = 2 + (γ : ℂ) - s + (k : ℂ) by ring] using hs k
    rw [ordinaryHypergeometricCoefficient,
      show 2 + (γ : ℂ) - s = 1 + (1 + (γ : ℂ) - s) by ring,
      mul_assoc _ ((ascPochhammer ℂ l).eval (1 + (γ : ℂ) - s)) _,
      ascPochhammer_eval_div_succ_C_succ hb l]
    cases l with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
  have hsum' := hsum.congr_fun hcongr
  rw [sFactorMeromorphic_def, ← hsum'.tsum_eq, ← hsum'.summable.sum_add_tsum_nat_add 1,
    Finset.sum_range_one]
  simp only [↓reduceIte, add_right_inj]
  refine tsum_congr fun l ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  congr 2; push_cast; ring

private lemma ascPochhammer_eval_pos_of_pos {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    0 < (ascPochhammer ℝ l).eval γ := by
  induction l with
  | zero => simp
  | succ l ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_nonneg_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (l : ℕ) :
    0 ≤ (ascPochhammer ℝ l).eval γ := by
  induction l with
  | zero => simp
  | succ l ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma mul_ofReal_add_nat_ne_zero {γ : ℝ} (hγ : 0 < γ) {u : ℂ} (hu : 0 < u.re) (l : ℕ) :
    u * (γ : ℂ) + l ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, natCast_re, zero_re] at hre
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

private lemma norm_cpow_div_add_nat_le {w : ℂ} (hw : 0 < w.re) (l : ℕ) :
    ‖w / (w + l)‖ ≤ 1 := by
  have hwl : w + l ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) l]
  rw [norm_div, div_le_one (norm_pos_iff.mpr hwl), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

private lemma re_cpow_div_add_nat_pos {w : ℂ} (hw : 0 < w.re) (l : ℕ) :
    0 < (w / (w + l)).re := by
  have hwl : w + l ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) l]
  rw [Complex.div_re, ← add_div]
  have hden : 0 < Complex.normSq (w + l) := Complex.normSq_pos.mpr hwl
  have hnum : 0 < w.re * (w + l).re + w.im * (w + l).im := by
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) l, sq_nonneg w.im]
  exact div_pos hnum hden

/-- For `0 ≤ α < 1`, `0 < γ`, and `0 < u.re`, `‖hypergeomFactorC α γ u‖ ≤ (1 - α) ^ (-γ)`. -/
theorem norm_hypergeomFactorC_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {u : ℂ} (hu : 0 < u.re) :
    ‖hypergeomFactorC α γ u‖ ≤ (1 - α) ^ (-γ) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hwre : 0 < (u * (γ : ℂ)).re := by
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; exact mul_pos hu hγ
  have hC := hasSum_hypergeomFactorC hα (mul_ofReal_add_nat_ne_zero hγ hu)
  have hR := hasSum_ascPochhammer_div_factorial_mul_pow (γ := γ) hα
  rw [← hC.tsum_eq, ← hR.tsum_eq]
  refine (norm_tsum_le_tsum_norm hC.summable.norm).trans
    (hC.summable.norm.tsum_le_tsum (fun l ↦ ?_) hR.summable)
  have hfac_nn : 0 ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) :=
    div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα0,
    ← ascPochhammer_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_of_nonneg hfac_nn]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hα0 l) hfac_nn)
    (norm_cpow_div_add_nat_le hwre l)

/-- For `0 ≤ α < 1`, `0 < γ`, and `0 < u.re`, `1 ≤ (hypergeomFactorC α γ u).re`. -/
theorem one_le_re_hypergeomFactorC {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {u : ℂ} (hu : 0 < u.re) :
    1 ≤ (hypergeomFactorC α γ u).re := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hne := mul_ofReal_add_nat_ne_zero hγ hu
  have hwre : 0 < (u * (γ : ℂ)).re := by
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; exact mul_pos hu hγ
  have hC := Complex.hasSum_re (hasSum_hypergeomFactorC hα hne)
  rw [← hC.tsum_eq]
  have h0 : ((α : ℂ) ^ 0 * ((ascPochhammer ℂ 0).eval (γ : ℂ) / ((0 : ℕ).factorial : ℂ)) *
      (u * (γ : ℂ) / (u * (γ : ℂ) + (0 : ℕ)))).re = 1 := by
    have hune : u * (γ : ℂ) ≠ 0 := by simpa using hne 0
    simp [div_self hune]
  refine h0.symm.trans_le (hC.summable.le_tsum 0 fun l _ ↦ ?_)
  have hfac_nn : 0 ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) :=
    div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _)
  have hcoef : ((α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ))) =
      (((α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) : ℝ)) : ℂ) := by
    rw [← ascPochhammer_ofReal]; push_cast; ring
  rw [hcoef, Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg (pow_nonneg hα0 l) hfac_nn) (re_cpow_div_add_nat_pos hwre l).le

/-- Nonvanishing of `hypergeomFactorC α γ u` on the right half-plane `0 < u.re`. -/
theorem hypergeomFactorC_ne_zero {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {u : ℂ} (hu : 0 < u.re) :
    hypergeomFactorC α γ u ≠ 0 := fun h0 ↦ by
  have h1 := one_le_re_hypergeomFactorC hα0 hα1 hγ hu
  rw [h0, Complex.zero_re] at h1; linarith

/-- Quantitative Lipschitz difference bound for `hypergeomFactorC` on `0 < u.re, 0 < v.re`. -/
theorem norm_hypergeomFactorC_sub_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖hypergeomFactorC α γ u - hypergeomFactorC α γ v‖ ≤
      α * (1 - α) ^ (-γ - 1) * ‖u - v‖ / (u.re * v.re) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hCu := hasSum_hypergeomFactorC hα (mul_ofReal_add_nat_ne_zero hγ hu)
  have hCv := hasSum_hypergeomFactorC hα (mul_ofReal_add_nat_ne_zero hγ hv)
  have hdiff := hCu.sub hCv
  have hsum_l : HasSum (fun l : ℕ ↦ (l : ℝ) * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
      α ^ l) (α * γ * (1 - α) ^ (-γ - 1)) := by
    have h : HasSum (fun l : ℕ ↦ (l : ℝ) * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l)
        ((1 - α) ^ (-γ) * ∑ l ∈ Finset.range 2, (Nat.stirlingSecond 1 l : ℝ) *
          (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l) :=
      (hasSum_power_mul_ascPochhammer (α := α) (γ := γ) hα 1).congr_fun fun l ↦ by
        simp only [pow_one]; ring
    have hst : (1 - α) ^ (-γ) * ∑ l ∈ Finset.range 2, (Nat.stirlingSecond 1 l : ℝ) *
        (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l = α * γ * (1 - α) ^ (-γ - 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.stirlingSecond, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
        Polynomial.eval_X, Nat.cast_zero, zero_mul, pow_zero, pow_one, Nat.cast_one,
        one_mul, zero_add]
      rw [show -γ - 1 = -γ + (-1 : ℝ) by ring, Real.rpow_add h1α, Real.rpow_neg_one]; ring
    rwa [hst] at h
  have hmaj := hsum_l.mul_left (‖u - v‖ / (γ * (u.re * v.re)))
  have hmaj_val : ‖u - v‖ / (γ * (u.re * v.re)) * (α * γ * (1 - α) ^ (-γ - 1)) =
      α * (1 - α) ^ (-γ - 1) * ‖u - v‖ / (u.re * v.re) := by
    field_simp [hγ.ne']
  rw [hmaj_val] at hmaj
  rw [← hdiff.tsum_eq, ← hmaj.tsum_eq]
  refine (norm_tsum_le_tsum_norm hdiff.summable.norm).trans
    (hdiff.summable.norm.tsum_le_tsum (fun l ↦ ?_) hmaj.summable)
  have hfac_nn : 0 ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) :=
    div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _)
  have hu_ne := mul_ofReal_add_nat_ne_zero hγ hu l
  have hv_ne := mul_ofReal_add_nat_ne_zero hγ hv l
  have hpar : u * (γ : ℂ) / (u * (γ : ℂ) + l) - v * (γ : ℂ) / (v * (γ : ℂ) + l) =
      (u - v) * (γ : ℂ) * (l : ℂ) / ((u * (γ : ℂ) + l) * (v * (γ : ℂ) + l)) := by
    rw [div_sub_div _ _ hu_ne hv_ne]; ring
  have hrew : (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
        (u * (γ : ℂ) / (u * (γ : ℂ) + l)) -
      (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
        (v * (γ : ℂ) / (v * (γ : ℂ) + l)) =
      (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
        ((u - v) * (γ : ℂ) * (l : ℂ) / ((u * (γ : ℂ) + l) * (v * (γ : ℂ) + l))) := by
    rw [← mul_sub, hpar]
  rw [hrew, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα0,
    ← ascPochhammer_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg hfac_nn, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg hγ.le]
  have hre_u : u.re * γ ≤ ‖u * (γ : ℂ) + l‖ :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (by simpa [Complex.mul_re] using Complex.re_le_norm (u * (γ : ℂ) + l))
  have hre_v : v.re * γ ≤ ‖v * (γ : ℂ) + l‖ :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (by simpa [Complex.mul_re] using Complex.re_le_norm (v * (γ : ℂ) + l))
  have hq := div_le_div_of_nonneg_left (a := ‖u - v‖ * γ * (l : ℝ)) (by positivity)
    (by positivity) (mul_le_mul hre_u hre_v (by positivity) (by positivity))
  calc α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        (‖u - v‖ * γ * (l : ℝ) / (‖u * (γ : ℂ) + l‖ * ‖v * (γ : ℂ) + l‖))
      ≤ α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        (‖u - v‖ * γ * (l : ℝ) / ((u.re * γ) * (v.re * γ))) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg (pow_nonneg hα0 l) hfac_nn)
    _ = ‖u - v‖ / (γ * (u.re * v.re)) *
        ((l : ℝ) * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) := by
        field_simp [hγ.ne', hu.ne', hv.ne']

/-- Holomorphicity of `hypergeomFactorC α γ` on the open right half-plane `{u : ℂ | 0 < u.re}`
for `|α| < 1` and `0 < γ`. -/
theorem differentiableOn_hypergeomFactorC {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) :
    DifferentiableOn ℂ (hypergeomFactorC α γ) {u : ℂ | 0 < u.re} := by
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  let f : ℕ → ℂ → ℂ := fun l u ↦
    (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) *
      (u * (γ : ℂ) / (u * (γ : ℂ) + l))
  have hsum_coeff : Summable fun l : ℕ ↦
      |α| ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) :=
    (hasSum_ascPochhammer_div_factorial_mul_pow (α := |α|) (γ := γ) (by simpa using hα)).summable
  have hterm_diff : ∀ l : ℕ, DifferentiableOn ℂ (f l) {u : ℂ | 0 < u.re} := fun l ↦
    DifferentiableOn.mul (differentiableOn_const _)
      (DifferentiableOn.div (differentiableOn_id.mul_const _)
        ((differentiableOn_id.mul_const _).add (differentiableOn_const _)) fun u hu ↦
        mul_ofReal_add_nat_ne_zero hγ hu l)
  have hnorm_le : ∀ l : ℕ, ∀ u ∈ {u : ℂ | 0 < u.re},
      ‖f l u‖ ≤ |α| ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) := fun l u hu ↦ by
    have hwre : 0 < (u * (γ : ℂ)).re := by
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; exact mul_pos hu hγ
    have hfac_nn : 0 ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) :=
      div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _)
    dsimp [f]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← ascPochhammer_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg hfac_nn]
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (abs_nonneg _) _) hfac_nn)
      (norm_cpow_div_add_nat_le hwre l)
  have htend : TendstoUniformlyOn (fun N u ↦ ∑ l ∈ Finset.range N, f l u)
      (hypergeomFactorC α γ) atTop {u : ℂ | 0 < u.re} :=
    (tendstoUniformlyOn_tsum_nat hsum_coeff hnorm_le).congr_right fun u (hu_re : 0 < u.re) ↦
      (hasSum_hypergeomFactorC hα (mul_ofReal_add_nat_ne_zero hγ hu_re)).tsum_eq
  exact htend.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun l _ ↦ hterm_diff l) hopen

/-- Analyticity of `sFactorC α γ` on the open half-plane `{s : ℂ | s.re < 1 + γ}` for
`|α| < 1` and `0 < γ`. -/
theorem analyticOnNhd_sFactorC {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) :
    AnalyticOnNhd ℂ (sFactorC α γ) {s : ℂ | s.re < 1 + γ} := by
  have hopen : IsOpen {s : ℂ | s.re < 1 + γ} := isOpen_lt Complex.continuous_re continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  have hcomp : DifferentiableOn ℂ
      (fun s : ℂ ↦ hypergeomFactorC α γ ((1 + (γ : ℂ) - s) / (γ : ℂ)))
      {s : ℂ | s.re < 1 + γ} := by
    refine (differentiableOn_hypergeomFactorC hα hγ).comp
      (((differentiableOn_const _).sub differentiableOn_id).div_const _) fun s hs ↦ ?_
    simp only [Set.mem_ofPred_eq, div_ofReal_re, sub_re, add_re, one_re, ofReal_re] at hs ⊢
    exact div_pos (sub_pos.mpr hs) hγ
  exact hcomp.congr fun s _ ↦ sFactorC_eq_hypergeomFactorC α hγ.ne' s

/-- Exact simple-pole residue of `sFactorC α γ s` at `s = 2 + γ + k` (`k : ℕ`) for `|α| < 1` and
`0 < γ`:
`(s - (2 + γ + k)) * sFactorC α γ s → α^(k+1) * ((γ)_{k+1} / (k+1)!) * (k + 1)`.
The residue is nonzero whenever `α ≠ 0`. -/
theorem tendsto_sub_mul_sFactorC_pole {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (2 + (γ : ℂ) + (k : ℂ))) * sFactorC α γ s)
      (nhdsWithin (2 + (γ : ℂ) + (k : ℂ)) {2 + (γ : ℂ) + (k : ℂ)}ᶜ)
      (𝓝 ((α : ℂ) ^ (k + 1) *
        (((ascPochhammer ℝ (k + 1)).eval γ / ((k + 1).factorial : ℝ) : ℝ) : ℂ) *
        ((k : ℂ) + 1))) := by
  let s₀ : ℂ := 2 + (γ : ℂ) + (k : ℂ)
  let c : ℕ → ℂ := fun l ↦
    (α : ℂ) ^ (l + 1) * ((ascPochhammer ℂ (l + 1)).eval (γ : ℂ) / ((l + 1).factorial : ℂ))
  let g : ℕ → ℂ → ℂ := fun l s ↦
    if l = k then 0 else c l * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))
  have hball_ne : ∀ s ∈ Metric.ball s₀ (1 / 2 : ℝ), ∀ l : ℕ, l ≠ k →
      (1 / 2 : ℝ) ≤ ‖2 + (γ : ℂ) - s + (l : ℂ)‖ := fun s hs l hlk ↦ by
    have hdist : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hdiff : (1 : ℝ) ≤ ‖((l : ℂ) - (k : ℂ))‖ := by
      have : (1 : ℝ) ≤ |(l : ℝ) - (k : ℝ)| := by
        have hne : (l : ℤ) ≠ (k : ℤ) := by exact_mod_cast hlk
        have hge : (1 : ℤ) ≤ |(l : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast hge
      rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hrew : 2 + (γ : ℂ) - s + (l : ℂ) = ((l : ℂ) - (k : ℂ)) - (s - s₀) := by
      dsimp [s₀]; ring
    rw [hrew]
    linarith [norm_sub_norm_le ((l : ℂ) - (k : ℂ)) (s - s₀)]
  have hsum_c : Summable fun l : ℕ ↦ ‖c l‖ := by
    have hdom := ((hasSum_ascPochhammer_div_factorial_mul_pow (α := |α|) (γ := γ)
      (by simpa using hα)).summable).comp_injective (add_left_injective 1)
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    have hfac_nn : 0 ≤ (ascPochhammer ℝ (l + 1)).eval γ / ((l + 1).factorial : ℝ) :=
      div_nonneg (ascPochhammer_eval_pos_of_pos hγ (l + 1)).le (Nat.cast_nonneg _)
    dsimp [c, Function.comp_def]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← ascPochhammer_ofReal,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg hfac_nn]
  have hM : ∀ l : ℕ, ∀ s ∈ Metric.ball s₀ (1 / 2 : ℝ),
      ‖g l s‖ ≤ (2 * ((k : ℝ) + 2)) * ‖c l‖ := fun l s hs ↦ by
    dsimp [g]
    split_ifs with hlk
    · rw [norm_zero]; positivity
    · have hdist : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hnum_le : ‖1 + (γ : ℂ) - s‖ ≤ (k : ℝ) + 2 := by
        have hrew : 1 + (γ : ℂ) - s = -((k : ℂ) + 1) - (s - s₀) := by dsimp [s₀]; ring
        rw [hrew]
        have hk1 : ‖-((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
          rw [norm_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖-((k : ℂ) + 1) - (s - s₀)‖
            ≤ ‖-((k : ℂ) + 1)‖ + ‖s - s₀‖ := norm_sub_le _ _
          _ ≤ ((k : ℝ) + 1) + 1 / 2 := by linarith
          _ ≤ (k : ℝ) + 2 := by linarith
      have hden_ge := hball_ne s hs l hlk
      rw [norm_mul, norm_div]
      have hq : ‖1 + (γ : ℂ) - s‖ / ‖2 + (γ : ℂ) - s + (l : ℂ)‖ ≤ 2 * ((k : ℝ) + 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc ‖c l‖ * (‖1 + (γ : ℂ) - s‖ / ‖2 + (γ : ℂ) - s + (l : ℂ)‖)
          ≤ ‖c l‖ * (2 * ((k : ℝ) + 2)) := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
        _ = (2 * ((k : ℝ) + 2)) * ‖c l‖ := mul_comm _ _
  have hg_cont : ContinuousAt (fun s : ℂ ↦ ∑' l : ℕ, g l s) s₀ := by
    have htend : TendstoUniformlyOn (fun N s ↦ ∑ l ∈ Finset.range N, g l s)
        (fun s ↦ ∑' l : ℕ, g l s) atTop (Metric.ball s₀ (1 / 2 : ℝ)) :=
      tendstoUniformlyOn_tsum_nat (hsum_c.mul_left (2 * ((k : ℝ) + 2))) hM
    have hcts_on : ContinuousOn (fun s ↦ ∑' l : ℕ, g l s) (Metric.ball s₀ (1 / 2 : ℝ)) := by
      refine htend.continuousOn ((Eventually.of_forall fun N ↦ ?_).frequently)
      induction N with
      | zero => simp [continuousOn_const]
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        refine ih.add ?_
        dsimp [g]
        split_ifs with hlk
        · exact continuousOn_const
        · refine continuousOn_const.mul (ContinuousOn.div
            (continuousOn_const.sub continuousOn_id)
            ((continuousOn_const.sub continuousOn_id).add continuousOn_const) fun s hs ↦ ?_)
          exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hball_ne s hs N hlk))
    exact hcts_on.continuousAt (Metric.ball_mem_nhds s₀ (by norm_num))
  have hmain_lim : Tendsto (fun s : ℂ ↦ (s - s₀) * (1 + ∑' l : ℕ, g l s) - c k * (1 + (γ : ℂ) - s))
      (nhdsWithin s₀ {s₀}ᶜ)
      (𝓝 ((α : ℂ) ^ (k + 1) *
        (((ascPochhammer ℝ (k + 1)).eval γ / ((k + 1).factorial : ℝ) : ℝ) : ℂ) *
        ((k : ℂ) + 1))) := by
    have h1 : Tendsto (fun s : ℂ ↦ (s - s₀) * (1 + ∑' l : ℕ, g l s)) (𝓝 s₀) (𝓝 0) := by
      have hsub0 : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      have hadd : Tendsto (fun s : ℂ ↦ (1 : ℂ) + ∑' l : ℕ, g l s) (𝓝 s₀)
          (𝓝 (1 + ∑' l : ℕ, g l s₀)) :=
        tendsto_const_nhds.add hg_cont.tendsto
      simpa [sub_self, zero_mul] using hsub0.mul hadd
    have h2 : Tendsto (fun s : ℂ ↦ c k * (1 + (γ : ℂ) - s)) (𝓝 s₀)
        (𝓝 (c k * (1 + (γ : ℂ) - s₀))) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).tendsto
    have hsub := tendsto_nhdsWithin_of_tendsto_nhds (s := {s₀}ᶜ) (h1.sub h2)
    have hval : 0 - c k * (1 + (γ : ℂ) - s₀) = (α : ℂ) ^ (k + 1) *
        (((ascPochhammer ℝ (k + 1)).eval γ / ((k + 1).factorial : ℝ) : ℝ) : ℂ) *
        ((k : ℂ) + 1) := by
      dsimp [c, s₀]; rw [← ascPochhammer_ofReal]; push_cast; ring
    rwa [hval] at hsub
  refine hmain_lim.congr' ?_
  have hmem : {s₀}ᶜ ∩ Metric.ball s₀ (1 / 2 : ℝ) ∈ nhdsWithin s₀ {s₀}ᶜ :=
    inter_mem_nhdsWithin {s₀}ᶜ (Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hmem] with s hs
  obtain ⟨hs_ne, hs_ball⟩ := hs
  have hs_sub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
  have hs_poles : ∀ l : ℕ, 2 + (γ : ℂ) - s + (l : ℂ) ≠ 0 := fun l ↦ by
    by_cases hlk : l = k
    · subst hlk
      have hrew : 2 + (γ : ℂ) - s + (l : ℂ) = -(s - s₀) := by dsimp [s₀]; ring
      rw [hrew]; exact neg_ne_zero.mpr hs_sub
    · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hball_ne s hs_ball l hlk))
  rw [← sFactorMeromorphic_eq_sFactorC hα hs_poles, sFactorMeromorphic_def]
  have hsum_g : Summable fun l : ℕ ↦ g l s :=
    ((hsum_c.mul_left (2 * ((k : ℝ) + 2))).of_norm_bounded fun l ↦ hM l s hs_ball)
  have hsum_single : Summable fun l : ℕ ↦
      if l = k then c k * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (k : ℂ))) else 0 :=
    summable_of_ne_finset_zero (s := {k}) fun l hl ↦ by simp [Finset.mem_singleton.not.mp hl]
  have hsplit : (∑' l : ℕ, c l * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))) =
      (∑' l : ℕ, g l s) + c k * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (k : ℂ))) := by
    have heq : (fun l : ℕ ↦ c l * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))) =
        fun l ↦ g l s +
          if l = k then c k * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (k : ℂ))) else 0 := by
      ext l; dsimp [g]; split_ifs with hlk <;> simp [hlk]
    rw [heq, hsum_g.tsum_add hsum_single, tsum_ite_eq]
  rw [show (∑' l : ℕ, (α : ℂ) ^ (l + 1) *
        ((ascPochhammer ℂ (l + 1)).eval (γ : ℂ) / ((l + 1).factorial : ℂ)) *
        ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))) =
      (∑' l : ℕ, g l s) + c k * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (k : ℂ))) from hsplit]
  have hden_k : 2 + (γ : ℂ) - s + (k : ℂ) = -(s - s₀) := by dsimp [s₀]; ring
  rw [hden_k]
  field_simp [hs_sub]; ring

/-- Exact simple-pole residue of the combined functional-equation factor
`((γ : ℂ) / (1 + (γ : ℂ) - s)) * sFactorC α γ s` at `s = 1 + γ + k` for EVERY `k : ℕ`,
when `|α| < 1` and `0 < γ`. At `k = 0` the simple pole comes from the prefactor `γ / (1 + γ - s)`
(since `sFactorC α γ (1 + γ) = 1`), and for `k ≥ 1` it comes from `sFactorC`. -/
theorem tendsto_sub_mul_div_mul_sFactorC_pole {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) (k : ℕ) :
    Tendsto (fun s : ℂ ↦
        (s - (1 + (γ : ℂ) + (k : ℂ))) * (((γ : ℂ) / (1 + (γ : ℂ) - s)) * sFactorC α γ s))
      (nhdsWithin (1 + (γ : ℂ) + (k : ℂ)) {1 + (γ : ℂ) + (k : ℂ)}ᶜ)
      (𝓝 (-((γ : ℂ) * (α : ℂ) ^ k *
        (((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ) : ℝ) : ℂ)))) := by
  cases k with
  | zero =>
    let s₀ : ℂ := 1 + (γ : ℂ)
    have hlim_s : Tendsto (sFactorC α γ) (nhdsWithin s₀ {s₀}ᶜ) (𝓝 1) := by
      let c : ℕ → ℂ := fun l ↦
        (α : ℂ) ^ (l + 1) * ((ascPochhammer ℂ (l + 1)).eval (γ : ℂ) / ((l + 1).factorial : ℂ))
      have hball_ne : ∀ s ∈ Metric.ball s₀ (1 / 2 : ℝ), ∀ l : ℕ,
          (1 / 2 : ℝ) ≤ ‖2 + (γ : ℂ) - s + (l : ℂ)‖ := fun s hs l ↦ by
        have hdist : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hrew : 2 + (γ : ℂ) - s + (l : ℂ) = ((l : ℂ) + 1) - (s - s₀) := by dsimp [s₀]; ring
        rw [hrew]
        have hl1 : (1 : ℝ) ≤ ‖(l : ℂ) + 1‖ := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) l]
        linarith [norm_sub_norm_le ((l : ℂ) + 1) (s - s₀)]
      have hsum_c : Summable fun l : ℕ ↦ ‖c l‖ := by
        have hdom := ((hasSum_ascPochhammer_div_factorial_mul_pow (α := |α|) (γ := γ)
          (by simpa using hα)).summable).comp_injective (add_left_injective 1)
        refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
        have hfac_nn : 0 ≤ (ascPochhammer ℝ (l + 1)).eval γ / ((l + 1).factorial : ℝ) :=
          div_nonneg (ascPochhammer_eval_pos_of_pos hγ (l + 1)).le (Nat.cast_nonneg _)
        dsimp [c, Function.comp_def]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← ascPochhammer_ofReal,
          ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
          Real.norm_of_nonneg hfac_nn]
      have hcont_m : ContinuousAt (sFactorMeromorphic α γ) s₀ := by
        have hM : ∀ l : ℕ, ∀ s ∈ Metric.ball s₀ (1 / 2 : ℝ),
            ‖c l * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ)))‖ ≤ ‖c l‖ := fun l s hs ↦ by
          have hdist : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hnum : ‖1 + (γ : ℂ) - s‖ < 1 / 2 := by
            rw [show 1 + (γ : ℂ) - s = -(s - s₀) by dsimp [s₀]; ring, norm_neg]; exact hdist
          have hden := hball_ne s hs l
          rw [norm_mul, norm_div]
          exact mul_le_of_le_one_right (norm_nonneg _)
            ((div_le_one (by linarith)).mpr (by linarith))
        have htend := tendstoUniformlyOn_tsum_nat hsum_c hM
        have hcts_on : ContinuousOn (fun s ↦ 1 + ∑' l : ℕ,
            c l * ((1 + (γ : ℂ) - s) / (2 + (γ : ℂ) - s + (l : ℂ))))
            (Metric.ball s₀ (1 / 2 : ℝ)) := by
          refine continuousOn_const.add
            (htend.continuousOn ((Eventually.of_forall fun N ↦ ?_).frequently))
          induction N with
          | zero => simp [continuousOn_const]
          | succ N ih =>
            simp only [Finset.sum_range_succ]
            exact ih.add (continuousOn_const.mul
              (ContinuousOn.div (continuousOn_const.sub continuousOn_id)
                ((continuousOn_const.sub continuousOn_id).add continuousOn_const) fun s hs ↦
                norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hball_ne s hs N))))
        exact hcts_on.continuousAt (Metric.ball_mem_nhds s₀ (by norm_num))
      have hm0 : sFactorMeromorphic α γ s₀ = 1 := by
        rw [sFactorMeromorphic_eq_sFactorC hα fun l ↦ by
          dsimp [s₀]; rw [show 2 + (γ : ℂ) - (1 + (γ : ℂ)) + (l : ℂ) = ((l + 1 : ℕ) : ℂ) by
            push_cast; ring]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l),
          sFactorC_one_add]
      have hlim_m : Tendsto (sFactorMeromorphic α γ) (nhdsWithin s₀ {s₀}ᶜ) (𝓝 1) := by
        rw [← hm0]; exact tendsto_nhdsWithin_of_tendsto_nhds hcont_m.tendsto
      refine hlim_m.congr' ?_
      filter_upwards [inter_mem_nhdsWithin {s₀}ᶜ
        (Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
      exact sFactorMeromorphic_eq_sFactorC hα fun l ↦
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hball_ne s hs.2 l))
    have hmul := hlim_s.const_mul (-(γ : ℂ))
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, ascPochhammer_zero, Polynomial.eval_one,
      Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one] at hmul ⊢
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : 1 + (γ : ℂ) - s ≠ 0 := by
      intro h0; exact hs (by change s = 1 + (γ : ℂ); linear_combination -h0)
    field_simp [hne]; ring
  | succ m =>
    have hpole := tendsto_sub_mul_sFactorC_pole hα hγ m
    have hpref : Tendsto (fun s : ℂ ↦ (γ : ℂ) / (1 + (γ : ℂ) - s))
        (nhdsWithin (2 + (γ : ℂ) + (m : ℂ)) {2 + (γ : ℂ) + (m : ℂ)}ᶜ)
        (𝓝 ((γ : ℂ) / (-((m : ℂ) + 1)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hne : 1 + (γ : ℂ) - (2 + (γ : ℂ) + (m : ℂ)) ≠ 0 := by
        rw [show 1 + (γ : ℂ) - (2 + (γ : ℂ) + (m : ℂ)) = -(((m + 1 : ℕ) : ℂ)) by push_cast; ring]
        exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      have hc : Tendsto (fun s : ℂ ↦ (γ : ℂ) / (1 + (γ : ℂ) - s))
          (𝓝 (2 + (γ : ℂ) + (m : ℂ)))
          (𝓝 ((γ : ℂ) / (1 + (γ : ℂ) - (2 + (γ : ℂ) + (m : ℂ))))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) hne
      simpa [show 1 + (γ : ℂ) - (2 + (γ : ℂ) + (m : ℂ)) = -((m : ℂ) + 1) by ring] using hc
    have hprod := hpref.mul hpole
    have hval : (γ : ℂ) / (-((m : ℂ) + 1)) * ((α : ℂ) ^ (m + 1) *
        (((ascPochhammer ℝ (m + 1)).eval γ / ((m + 1).factorial : ℝ) : ℝ) : ℂ) *
        ((m : ℂ) + 1)) =
        -((γ : ℂ) * (α : ℂ) ^ (m + 1) *
          (((ascPochhammer ℝ (m + 1)).eval γ / ((m + 1).factorial : ℝ) : ℝ) : ℂ)) := by
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp [hm1]
    rw [hval] at hprod
    have heq_pt : (1 + (γ : ℂ) + ((m + 1 : ℕ) : ℂ)) = 2 + (γ : ℂ) + (m : ℂ) := by
      push_cast; ring
    rw [heq_pt]
    exact hprod.congr fun s ↦ by ring

/-- Euler integral representation of `sFactor α γ s` for `|α| < 1` and `s < 1 + γ`. -/
theorem sFactor_eq_integral {α γ s : ℝ} (hα : |α| < 1) (hs : s < 1 + γ) :
    sFactor α γ s = (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) := by
  have hpos : 0 < 1 + γ - s := sub_pos.mpr hs
  rw [sFactor_def, ordinaryHypergeometric_symm]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral γ (a := 1 + γ - s)
    (c := 2 + γ - s) hpos (by linarith) hα
  rw [show 2 + γ - s - (1 + γ - s) = 1 by ring, Real.Gamma_one, mul_one,
    show 2 + γ - s = (1 + γ - s) + 1 by ring, Real.Gamma_add_one hpos.ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hpos).ne'] at heuler
  rw [show 2 + γ - s = 1 + γ - s + 1 by ring, heuler]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show 1 + γ - s - 1 = γ - s by ring, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one]

private lemma sFactorC_term_hasSum {α γ : ℝ} (hα : |α| < 1) {s : ℂ} (hs : s.re < 1 + γ) :
    HasSum (fun l : ℕ ↦
      (α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ)) /
        (1 + (γ : ℂ) - s + l))
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((γ : ℂ) - s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) := by
  let b : ℂ := 1 + (γ : ℂ) - s
  have hb_re : 0 < b.re := by simp only [b, sub_re, add_re, one_re, ofReal_re]; linarith
  have hsum_coeff : Summable (fun l : ℕ ↦ ‖(α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) /
      (l.factorial : ℂ))‖) := by
    have hdom := (hasSum_ascPochhammer_div_factorial_mul_pow (α := |α|) (γ := |γ|)
      (by simpa using hα)).summable
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, ← ascPochhammer_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hpoch_le : |(ascPochhammer ℝ l).eval γ| ≤ (ascPochhammer ℝ l).eval |γ| := by
      clear * -; induction l with
      | zero => simp
      | succ l ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
        exact mul_le_mul ih ((abs_add_le _ _).trans (by
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]))
          (abs_nonneg _) (ascPochhammer_eval_nonneg_of_nonneg (abs_nonneg γ) l)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpoch_le (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg _) _)
  let F : ℕ → ℝ → ℂ := fun l t ↦
    ((α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ))) *
      (t : ℂ) ^ (b + l - 1)
  let w : ℝ → ℝ := fun t ↦ t ^ (b.re - 1)
  let B : ℕ → ℝ → ℝ := fun l t ↦
    ‖(α : ℂ) ^ l * ((ascPochhammer ℂ l).eval (γ : ℂ) / (l.factorial : ℂ))‖ * w t
  have hw_int : IntervalIntegrable w volume 0 1 := by
    simpa [w] using intervalIntegral.intervalIntegrable_rpow' (r := b.re - 1) (by linarith)
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hF_meas : ∀ l, AEStronglyMeasurable (F l) (volume.restrict (Ι (0 : ℝ) 1)) := fun l ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le zero_le_one]
    refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun t ht ↦ ?_)
    exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')
  have h_bound : ∀ l, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F l t‖ ≤ B l t := fun l ↦ by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    dsimp only [F, B, w]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      show (b + (l : ℂ) - 1).re = (l : ℝ) + (b.re - 1) by simp; ring, Real.rpow_add ht0,
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (pow_le_one₀ ht0.le ht1.le))
      (norm_nonneg _)
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun l ↦ F l t)
        ((t : ℂ) ^ ((γ : ℂ) - s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) := by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    have hxt : |α * t| < 1 := by
      rw [abs_mul, abs_of_pos ht0]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht1.le).trans_lt hα
    have h1xt : 0 < 1 - α * t := sub_pos.mpr (abs_lt.mp hxt).2
    have hreal := Complex.ofRealCLM.hasSum (hasSum_ascPochhammer_div_factorial_mul_pow (γ := γ) hxt)
    have hs1 := hreal.mul_left ((t : ℂ) ^ (b - 1))
    rw [Complex.ofRealCLM_apply, Complex.ofReal_cpow h1xt.le,
      show ((1 - α * t : ℝ) : ℂ) = 1 - (α : ℂ) * (t : ℂ) by push_cast; rfl,
      show ((-γ : ℝ) : ℂ) = -(γ : ℂ) by push_cast; rfl,
      show b - 1 = (γ : ℂ) - s by dsimp [b]; ring] at hs1
    refine hs1.congr_fun fun l ↦ ?_
    dsimp only [F]; rw [Complex.ofRealCLM_apply, ← ascPochhammer_ofReal]; push_cast
    rw [mul_pow, show b + (l : ℂ) - 1 = ((γ : ℂ) - s) + (l : ℂ) by dsimp [b]; ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), Complex.cpow_natCast]
    ring
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound
    (Eventually.of_forall fun t _ ↦
      (hsum_coeff.const_smul (w t)).congr fun l ↦ by dsimp [B]; exact mul_comm _ _)
    (by
      have heq : (fun t ↦ ∑' l, B l t) = fun t ↦ (∑' l, _) * w t := funext fun _ ↦ tsum_mul_right
      rw [heq]; exact hw_int.const_mul _)
    h_lim).congr_fun fun l ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (by
    simp only [add_re, sub_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) l])),
    Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow (by
      intro h0; have hre := congrArg Complex.re h0
      simp only [add_re, sub_re, natCast_re, one_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) l]), sub_zero,
    show b + (l : ℂ) - 1 + 1 = b + l by ring]
  dsimp only [b]; ring

/-- Complex Euler integral representation of `sFactorC α γ s` for `|α| < 1` and `s.re < 1 + γ`. -/
theorem sFactorC_eq_integral {α γ : ℝ} (hα : |α| < 1) {s : ℂ} (hs : s.re < 1 + γ) :
    sFactorC α γ s =
      (1 + (γ : ℂ) - s) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((γ : ℂ) - s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ)) := by
  have hb_ne : ∀ l : ℕ, 1 + (γ : ℂ) - s + l ≠ 0 := fun l h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, sub_re, one_re, ofReal_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) l]
  exact (hasSum_sFactorC hα hb_ne).unique
    (((sFactorC_term_hasSum hα hs).mul_left (1 + (γ : ℂ) - s)).congr_fun fun l ↦ by ring)

private lemma integral_rpow_mul_one_sub_rpow_ibp {α γ s : ℝ} (hs : s < 1 + γ)
    (h1αt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - α * t ≠ 0) :
    (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) =
      (1 - α) ^ (-γ) -
        α * γ * ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
  have hpos : 0 < 1 + γ - s := sub_pos.mpr hs
  let F : ℝ → ℝ := fun t ↦ t ^ (1 + γ - s) * (1 - α * t) ^ (-γ)
  let f₁ : ℝ → ℝ := fun t ↦ (1 + γ - s) * (t ^ (γ - s) * (1 - α * t) ^ (-γ))
  let f₂ : ℝ → ℝ := fun t ↦ α * γ * (t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1))
  have hcontF : ContinuousOn F (Set.Icc 0 1) :=
    (Real.continuous_rpow_const hpos.le).continuousOn.mul
      ((ContinuousOn.rpow_const (by fun_prop)) fun t ht ↦ Or.inl (h1αt t ht))
  have hderivF : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt F (f₁ t + f₂ t) (Set.Ioi t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 + γ - s)) ((1 + γ - s) * t ^ (γ - s)) t := by
      simpa [show 1 + γ - s - 1 = γ - s by ring] using
        Real.hasDerivAt_rpow_const (p := 1 + γ - s) (Or.inl ht.1.ne')
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - α * x) (-α) t := by
      simpa using ((hasDerivAt_id' t).const_mul α).const_sub 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - α * x) ^ (-γ))
        (-γ * (1 - α * t) ^ (-γ - 1) * (-α)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := 1 - α * t) (p := -γ)
          (Or.inl (h1αt t ⟨ht.1.le, ht.2.le⟩))).comp t hsub
    refine (hd1.mul hd2).hasDerivWithinAt.congr_deriv ?_; dsimp only [f₁, f₂]; ring
  have hint1 : IntervalIntegrable f₁ volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (r := γ - s) (by linarith)).mul_continuousOn
      ((ContinuousOn.rpow_const (by fun_prop)) fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact Or.inl (h1αt t ht))).const_mul _
  have hint2 : IntervalIntegrable f₂ volume 0 1 := by
    have hcont2 : ContinuousOn f₂ (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_const.mul ((Real.continuous_rpow_const hpos.le).continuousOn.mul ?_)
      exact (ContinuousOn.rpow_const (by fun_prop)) fun t ht ↦ Or.inl (h1αt t ht)
    exact hcont2.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcontF hderivF
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hF0 : F 0 = 0 := by dsimp [F]; rw [Real.zero_rpow hpos.ne', zero_mul]
  have hF1 : F 1 = (1 - α) ^ (-γ) := by dsimp [F]; rw [Real.one_rpow, one_mul, mul_one]
  rw [hF1, hF0, sub_zero] at hftc
  have h1_eq : ∫ t in (0 : ℝ)..1, f₁ t =
      (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) := by
    simp [f₁, intervalIntegral.integral_const_mul]
  have h2_eq : ∫ t in (0 : ℝ)..1, f₂ t =
      α * γ * ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
    simp [f₂, intervalIntegral.integral_const_mul]
  linarith

/-- Integration-by-parts integral representation of `(1 - α) ^ γ * sFactor α γ s` for
`|α| < 1` and `s < 1 + γ`. -/
theorem one_sub_rpow_mul_sFactor_eq_integral {α γ s : ℝ} (hα : |α| < 1) (hs : s < 1 + γ) :
    (1 - α) ^ γ * sFactor α γ s =
      1 - α * γ * (1 - α) ^ γ * ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr (abs_lt.mp hα).2
  have h1αt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - α * t ≠ 0 := fun t ht ↦ by
    have hlt : |α * t| < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt hα
    linarith [(abs_lt.mp hlt).2]
  have hibp := integral_rpow_mul_one_sub_rpow_ibp hs h1αt
  rw [← sFactor_eq_integral hα hs] at hibp
  have hrpow : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
    rw [← Real.rpow_add h1α, add_neg_cancel, Real.rpow_zero]
  rw [hibp, mul_sub, hrpow]; ring

/-- Alternative integral representation of
`${}_2\mathrm{F}_1(\gamma, 1; 2 + \gamma - s; \alpha / (\alpha - 1))` for `α < 1 / 2` and
`s < 1 + γ`. -/
theorem ordinaryHypergeometric_one_div_sub_eq_integral {α γ s : ℝ} (hα : α < 1 / 2)
    (hs : s < 1 + γ) :
    ordinaryHypergeometric γ (1 : ℝ) (2 + γ - s) (α / (α - 1)) =
      1 - α * γ * (1 - α) ^ γ * ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
  have hpos : 0 < 1 + γ - s := sub_pos.mpr hs
  have h1α : 0 < 1 - α := by linarith
  have hw : |α / (α - 1)| < 1 := by
    rw [abs_div, abs_of_neg (by linarith : α - 1 < 0), neg_sub, div_lt_one h1α, abs_lt]
    constructor <;> linarith
  rw [ordinaryHypergeometric_symm]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral γ (a := (1 : ℝ)) (c := 2 + γ - s)
    zero_lt_one (by linarith) hw
  rw [Real.Gamma_one, one_mul, show 2 + γ - s - 1 = 1 + γ - s by ring,
    show 2 + γ - s = (1 + γ - s) + 1 by ring, Real.Gamma_add_one hpos.ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hpos).ne'] at heuler
  have hsub : ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ (1 + γ - s - 1) *
        (1 - (α / (α - 1)) * t) ^ (-γ) =
      (1 - α) ^ γ * ∫ u in (0 : ℝ)..1, u ^ (γ - s) * (1 - α * u) ^ (-γ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ u ^ (γ - s) * (1 - α * u) ^ (-γ)) 1
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have harg : 1 - (α / (α - 1)) * t = (1 - α * (1 - t)) / (1 - α) := by
      field_simp [h1α.ne', (show α - 1 ≠ 0 by linarith)]; ring
    have h1at : 0 ≤ 1 - α * (1 - t) := by
      rcases le_total 0 α with hα0 | hα0 <;> nlinarith [ht.1, ht.2]
    rw [sub_self, Real.rpow_zero, one_mul, show 1 + γ - s - 1 = γ - s by ring, harg,
      Real.div_rpow h1at h1α.le, Real.rpow_neg h1α.le, div_eq_mul_inv, inv_inv]
    ring
  have h1αt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - α * t ≠ 0 := fun t ht ↦ by
    rcases le_total 0 α with hα0 | hα0
    · nlinarith [ht.1, ht.2, hα]
    · nlinarith [ht.1, ht.2]
  have hibp := integral_rpow_mul_one_sub_rpow_ibp hs h1αt
  have hrpow : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
    rw [← Real.rpow_add h1α, add_neg_cancel, Real.rpow_zero]
  rw [show 2 + γ - s = 1 + γ - s + 1 by ring, heuler, hsub]
  calc (1 + γ - s) * ((1 - α) ^ γ * ∫ u in (0 : ℝ)..1, u ^ (γ - s) * (1 - α * u) ^ (-γ))
      = (1 - α) ^ γ * ((1 + γ - s) * ∫ u in (0 : ℝ)..1, u ^ (γ - s) * (1 - α * u) ^ (-γ)) := by
        ring
    _ = (1 - α) ^ γ * ((1 - α) ^ (-γ) -
        α * γ * ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1)) := by rw [hibp]
    _ = 1 - α * γ * (1 - α) ^ γ *
        ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
      rw [mul_sub, hrpow]; ring

/-- Kummer / Pfaff linear fractional transformation for `-1 < α < 1 / 2` and `s < 1 + γ`:
`sFactor α γ s = (1 - α) ^ (-γ) * ordinaryHypergeometric γ 1 (2 + γ - s) (α / (α - 1))`. -/
theorem sFactor_pfaff_transform {α γ s : ℝ} (hα_lo : -1 < α) (hα_hi : α < 1 / 2)
    (hs : s < 1 + γ) :
    sFactor α γ s =
      (1 - α) ^ (-γ) * ordinaryHypergeometric γ (1 : ℝ) (2 + γ - s) (α / (α - 1)) := by
  have h1α : 0 < 1 - α := by linarith
  have hα : |α| < 1 := abs_lt.mpr ⟨hα_lo, by linarith⟩
  rw [ordinaryHypergeometric_one_div_sub_eq_integral hα_hi hs,
    ← one_sub_rpow_mul_sFactor_eq_integral hα hs, ← mul_assoc, ← Real.rpow_add h1α,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Uniform upper bound `sFactor α γ s ≤ (1 - α) ^ (-γ)` for `0 ≤ α < 1`, `0 ≤ γ`, and
`s < 1 + γ`. -/
theorem sFactor_le_one_sub_rpow_neg {α γ s : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 ≤ γ)
    (hs : s < 1 + γ) :
    sFactor α γ s ≤ (1 - α) ^ (-γ) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have hbd : (1 - α) ^ γ * sFactor α γ s ≤ 1 := by
    rw [one_sub_rpow_mul_sFactor_eq_integral hα hs]
    have hsub_nn : 0 ≤ α * γ * (1 - α) ^ γ *
        ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0 hγ) (Real.rpow_nonneg h1α.le _)) hint_nn
    linarith
  rw [Real.rpow_neg h1α.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos h1α _), mul_comm]
  exact hbd

/-- Limiting behaviour as `s → -∞`: for `|α| < 1`, `sFactor α γ s → (1 - α) ^ (-γ)`. -/
theorem tendsto_sFactor_atBot {α : ℝ} (hα : |α| < 1) (γ : ℝ) :
    Tendsto (sFactor α γ) atBot (𝓝 ((1 - α) ^ (-γ))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr (abs_lt.mp hα).2
  have h1abs : 0 < 1 - |α| := sub_pos.mpr hα
  let M : ℝ := max ((1 - |α|) ^ (-γ - 1)) ((1 + |α|) ^ (-γ - 1))
  have h_eq : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1))
      atBot (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have h0 : ∫ _t in Set.Ioc (0 : ℝ) 1, (0 : ℝ) = 0 := integral_zero _ _
    conv_rhs => rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s t ↦ t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1)) (l := atBot) (fun _ ↦ M)
      (Eventually.of_forall fun _ ↦ (Measurable.mul (measurable_id.pow_const _)
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _))
        |>.aestronglyMeasurable) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [eventually_le_atBot (1 + γ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_le : t ^ (1 + γ - s) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
      have h_abs : |α * t| ≤ |α| := by
        rw [abs_mul, abs_of_pos ht.1]; exact mul_le_of_le_one_right (abs_nonneg _) ht.2
      have h1at_lo : 1 - |α| ≤ 1 - α * t := by linarith [(abs_le.mp h_abs).2]
      have h1at_hi : 1 - α * t ≤ 1 + |α| := by linarith [(abs_le.mp h_abs).1]
      have h1at_pos : 0 < 1 - α * t := lt_of_lt_of_le h1abs h1at_lo
      have hpow_le : (1 - α * t) ^ (-γ - 1) ≤ M := by
        rcases le_total (-γ - 1) 0 with hexp | hexp
        · exact (Real.rpow_le_rpow_of_nonpos h1abs h1at_lo hexp).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow h1at_pos.le h1at_hi hexp).trans (le_max_right _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg h1at_pos.le _))]
      calc t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1)
          ≤ 1 * M := mul_le_mul ht_le hpow_le (Real.rpow_nonneg h1at_pos.le _) zero_le_one
        _ = M := one_mul M
    · have h_ae_lt : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
        exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      filter_upwards [h_ae_lt] with t ht
      have hlin : Tendsto (fun s : ℝ ↦ Real.log t * (1 + γ - s)) atBot atBot :=
        ((tendsto_const_nhds (x := 1 + γ)).add_atTop tendsto_neg_atBot_atTop |>.congr fun s ↦ by
          ring).const_mul_atTop_of_neg (Real.log_neg ht.1 ht.2)
      have hpow_lim : Tendsto (fun s : ℝ ↦ t ^ (1 + γ - s)) atBot (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hlin).congr fun s ↦ by
          rw [Function.comp_apply, Real.rpow_def_of_pos ht.1]
      simpa using hpow_lim.mul_const ((1 - α * t) ^ (-γ - 1))
  have hlim_mul : Tendsto (fun s : ℝ ↦ (1 - α) ^ γ * sFactor α γ s) atBot (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 - α * γ * (1 - α) ^ γ *
        ∫ t in (0 : ℝ)..1, t ^ (1 + γ - s) * (1 - α * t) ^ (-γ - 1)) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (h_eq.const_mul (α * γ * (1 - α) ^ γ))
    exact h1.congr' (by filter_upwards [eventually_lt_atBot (1 + γ)] with s hs; exact
      (one_sub_rpow_mul_sFactor_eq_integral hα hs).symm)
  have hres := hlim_mul.const_mul ((1 - α) ^ (-γ))
  rw [mul_one] at hres
  exact hres.congr fun s ↦ by
    rw [← mul_assoc, ← Real.rpow_add h1α, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Unregularized incomplete Beta integral
`B_x(a, b) := ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1)`. -/
@[expose] noncomputable def incompleteBeta (x a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1)

/-- Definitional unfolding of `incompleteBeta`. -/
theorem incompleteBeta_def (x a b : ℝ) :
    incompleteBeta x a b = ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1) := rfl

/-- Incomplete Beta identification for `0 < α < 1` and `s < 1 + γ`:
`sFactor α γ s = (1 + γ - s) * α ^ (s - γ - 1) * incompleteBeta α (1 + γ - s) (1 - γ)`. -/
theorem sFactor_eq_incompleteBeta {α γ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : s < 1 + γ) :
    sFactor α γ s =
      (1 + γ - s) * α ^ (s - γ - 1) * incompleteBeta α (1 + γ - s) (1 - γ) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  rw [sFactor_eq_integral hα hs, incompleteBeta_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ (1 + γ - s - 1) * (1 - u) ^ (1 - γ - 1)) hα0.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hcongr : ∫ t in (0 : ℝ)..1, (α * t) ^ (1 + γ - s - 1) * (1 - α * t) ^ (1 - γ - 1) =
      α ^ (γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [show 1 + γ - s - 1 = γ - s by ring, show 1 - γ - 1 = -γ by ring,
      Real.mul_rpow hα0.le ht.1.le]; ring
  have hI_eq : ∫ u in (0 : ℝ)..α, u ^ (1 + γ - s - 1) * (1 - u) ^ (1 - γ - 1) =
      α ^ (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) := by
    have hcomp' : ∫ u in (0 : ℝ)..α, u ^ (1 + γ - s - 1) * (1 - u) ^ (1 - γ - 1) =
        α * ∫ t in (0 : ℝ)..1, (α * t) ^ (1 + γ - s - 1) * (1 - α * t) ^ (1 - γ - 1) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul]
    rw [hcomp', hcongr, ← mul_assoc,
      ← Real.rpow_one_add' hα0.le (by linarith : 1 + (γ - s) ≠ 0), add_comm 1 (γ - s),
      show γ - s + 1 = 1 + γ - s by ring]
  rw [hI_eq]
  have hpow : α ^ (s - γ - 1) * α ^ (1 + γ - s) = 1 := by
    rw [← Real.rpow_add hα0, show s - γ - 1 + (1 + γ - s) = 0 by ring, Real.rpow_zero]
  calc (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ)
      = (1 + γ - s) * (α ^ (s - γ - 1) * α ^ (1 + γ - s)) *
          ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ) := by rw [hpow, mul_one]
    _ = (1 + γ - s) * α ^ (s - γ - 1) *
          (α ^ (1 + γ - s) * ∫ t in (0 : ℝ)..1, t ^ (γ - s) * (1 - α * t) ^ (-γ)) := by ring

/-- Connection between `incompleteBeta` and `TauCeti.regularizedIncompleteBeta` when `0 < a`,
`0 < b`, and `x ∈ [0, 1]`. -/
theorem incompleteBeta_eq_regularizedIncompleteBeta_mul_beta {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incompleteBeta x a b =
      TauCeti.regularizedIncompleteBeta a b x * ProbabilityTheory.beta a b := by
  rw [incompleteBeta_def, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hx,
    div_mul_cancel₀ _ (ProbabilityTheory.beta_pos ha hb).ne']

end HypergeometricTransforms

end Papers.arxiv_2306_10655
