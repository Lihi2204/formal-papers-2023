module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v1),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09828.AppendixA
public import Papers.arxiv_2307_09828.LieSeriesGenerator
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-!
# Lie-Series Realizations, Exponential Flows, and Binomial Summation

Formalization of the Lie-series realizations of the Yang-Poisson model from Section 3 of
Meljanac and Mignemi, *Realizations of the Yang-Poisson model on canonical phase space*
(`arXiv:2307.09828v1`), including the unperturbed generators, the exact Lie-flow differential
equations, the convergent exponential Lie-series expansions `exp(c₁ L_G)(xHat^(0))` and
`exp(-c₂ L_G)(pHat^(0))`, the `AppendixA` combinatorial binomial identity and convergent
double-series summation, and the universal square-root Casimir identity on `lieDomain`.

## Main declarations

- `xHatZero`, `pHatZero`, `liePhi`, `xHatLie`, `pHatLie`, `hLie`, `lieDomain`,
  `xHatLieSmooth`, `pHatLieSmooth`, `hLieSmooth`, `isYangPoissonRealization_lieSeries`:
  unperturbed generators and exact Lie-series realization family for `c₁ + c₂ = 1`.
- `canonicalBracketAt_xHatLie_one_pHatZero`, `hLie_eq_sqrt_casimir`,
  `yangPoissonCasimir_lieSeries_eq_one`: fundamental Lie-operator defining bracket
  `{O(xHat^(0)_μ), pHat^(0)_ν} = η_{μν} h(1, 0)` and universal Casimir formula on `lieDomain`.
- `hasDerivAt_xHatLie`, `hasDerivAt_pHatLie`, `iterated_lieDerivAt_xHatZero_eq_iteratedDeriv`,
  `iterated_neg_lieDerivAt_pHatZero_eq_iteratedDeriv`, `hasSum_xHatLie_expSeries`,
  `hasSum_pHatLie_expSeries`: exact Lie-flow differential equations
  `∂_{c₁} xHat(c₁) = {G, xHat(c₁)}`, `∂_{c₂} pHat(c₂) = -{G, pHat(c₂)}`, equality of `r`-th
  iterated Lie derivatives with `r`-th flow derivatives at `c = 0`, and convergent `HasSum`
  exponential Lie-series expansions.
- `lieSeriesInnerCoeff`, `lieSeriesInnerCoeff_eq_choose`, `hasSum_lieSeriesInner`,
  `hasSum_xHatLie_doubleSeries`, `hasSum_pHatLie_doubleSeries`: combinatorial identity equating the
  inner composition sum over `positiveCompositions k l` to `Ring.choose ((1 - 2 m) c / 2) k`
  via `AppendixA` and proving convergence of the double series to `xHatLie` and `pHatLie`.
- `xHatLie_zero`, `pHatLie_zero`, `xHatLie_half`, `pHatLie_half`, `hLie_half`, `xHatLie_one`,
  `hLie_one_zero`: boundary values and coincidence with `xHatFamily` at `c₁ ∈ {0, 1 / 2, 1}`.

## Source correspondence

From `main.tex` (Section 3, eqs. (21)-(23) and (28)-(36), and
Section 2 eq. (20)):
- Unperturbed generators and operator condition (eqs. (21)-(22)):
  `xHatZero`, `pHatZero`, `canonicalBracketAt_xHatLie_one_pHatZero`.
- Lie-series flows `exp(c₁ L_G)(xHat^(0)_μ)` and `exp(-c₂ L_G)(pHat^(0)_μ)` (eqs. (23), (28)-(29),
  (31)-(32)): `hasDerivAt_xHatLie`, `hasDerivAt_pHatLie`,
  `iterated_lieDerivAt_xHatZero_eq_iteratedDeriv`,
  `iterated_neg_lieDerivAt_pHatZero_eq_iteratedDeriv`, `hasSum_xHatLie_expSeries`,
  `hasSum_pHatLie_expSeries`.
- Combinatorial double-series expansion, realization, and Casimir (eqs. (20), (30), (33)-(36)):
  `lieSeriesInnerCoeff_eq_choose`, `hasSum_xHatLie_doubleSeries`, `hasSum_pHatLie_doubleSeries`,
  `isYangPoissonRealization_lieSeries`, `hLie_eq_sqrt_casimir`,
  `yangPoissonCasimir_lieSeries_eq_one`.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

namespace Papers.arxiv_2307_09828

/-! ### 1. Unperturbed Generators and Exact Lie-Flow Realization -/

section LieFlowRealization

/-- Unperturbed Snyder-type position generator `xHat^(0)_μ = √(1 - β² p²) x_μ`. -/
noncomputable def xHatZero (n : ℕ) (β : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √(1 - β ^ 2 * momSq n w) * w.1 μ

/-- Definitional unfolding of `xHatZero`. -/
@[simp, grind =] theorem xHatZero_def (n : ℕ) (β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatZero n β μ w = √(1 - β ^ 2 * momSq n w) * w.1 μ := rfl

/-- Unperturbed de Sitter-type momentum generator `pHat^(0)_μ = √(1 - α² x²) p_μ`. -/
noncomputable def pHatZero (n : ℕ) (α : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √(1 - α ^ 2 * posSq n w) * w.2 μ

/-- Definitional unfolding of `pHatZero`. -/
@[simp, grind =] theorem pHatZero_def (n : ℕ) (α : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatZero n α μ w = √(1 - α ^ 2 * posSq n w) * w.2 μ := rfl

/-- Auxiliary radial function `φ_Lie(c, z) = (1 + z²)^c - 1` produced by the Lie series. -/
noncomputable def liePhi (c z : ℝ) : ℝ := (1 + z ^ 2) ^ c - 1

/-- Definitional unfolding of `liePhi`. -/
@[simp, grind =] theorem liePhi_def (c z : ℝ) : liePhi c z = (1 + z ^ 2) ^ c - 1 := rfl

/-- Boundary value `liePhi 0 z = 0`. -/
theorem liePhi_zero (z : ℝ) : liePhi 0 z = 0 := by simp [liePhi_def]

/-- Boundary value `liePhi (1 / 2) z = symPhi z`. -/
theorem liePhi_half (z : ℝ) : liePhi (1 / 2) z = symPhi z := by
  rw [liePhi_def, symPhi_def, Real.sqrt_eq_rpow]

/-- Boundary value `liePhi 1 z = z²`. -/
theorem liePhi_one (z : ℝ) : liePhi 1 z = z ^ 2 := by
  simp [liePhi_def]

/-- Functional PDE identity `liePhi c₁ z * liePhi c₂ z + liePhi c₁ z + liePhi c₂ z = z²` whenever
`c₁ + c₂ = 1`. -/
theorem liePhi_mul_add {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (z : ℝ) :
    liePhi c₁ z * liePhi c₂ z + liePhi c₁ z + liePhi c₂ z = z ^ 2 := by
  rw [liePhi_def, liePhi_def]
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hpow : (1 + z ^ 2) ^ c₁ * (1 + z ^ 2) ^ c₂ = 1 + z ^ 2 := by
    rw [← Real.rpow_add hpos, hc, Real.rpow_one]
  linear_combination hpow

/-- Smoothness of `liePhi c` on all of `ℝ`. -/
theorem contDiff_liePhi (c : ℝ) : ContDiff ℝ ∞ (liePhi c) :=
  ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun z ↦ by positivity).sub
    contDiff_const

/-- Exact Lie-flow position generator `xHat_μ(c₁) = √((1 + z²)^{c₁} - β² p²) x_μ`. -/
noncomputable def xHatLie (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √((1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w) * w.1 μ

/-- Definitional unfolding of `xHatLie`. -/
@[simp, grind =] theorem xHatLie_def (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatLie n α β c₁ μ w = √((1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w) * w.1 μ := rfl

/-- Exact Lie-flow momentum generator `pHat_μ(c₂) = √((1 + z²)^{c₂} - α² x²) p_μ`. -/
noncomputable def pHatLie (n : ℕ) (α β c₂ : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √((1 + ypZ n α β w ^ 2) ^ c₂ - α ^ 2 * posSq n w) * w.2 μ

/-- Definitional unfolding of `pHatLie`. -/
@[simp, grind =] theorem pHatLie_def (n : ℕ) (α β c₂ : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatLie n α β c₂ μ w = √((1 + ypZ n α β w ^ 2) ^ c₂ - α ^ 2 * posSq n w) * w.2 μ := rfl

/-- Exact Lie-flow scalar generator
`h(c₁, c₂) = √(((1 + z²)^{c₁} - β² p²) ((1 + z²)^{c₂} - α² x²))`. -/
noncomputable def hLie (n : ℕ) (α β c₁ c₂ : ℝ) (w : PhaseSpace n) : ℝ :=
  √(((1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w) *
    ((1 + ypZ n α β w ^ 2) ^ c₂ - α ^ 2 * posSq n w))

/-- Definitional unfolding of `hLie`. -/
@[simp, grind =] theorem hLie_def (n : ℕ) (α β c₁ c₂ : ℝ) (w : PhaseSpace n) :
    hLie n α β c₁ c₂ w = √(((1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w) *
      ((1 + ypZ n α β w ^ 2) ^ c₂ - α ^ 2 * posSq n w)) := rfl

/-- At `c₁ = 0`, `xHatLie` equals `xHatZero`. -/
theorem xHatLie_zero (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatLie n α β 0 μ w = xHatZero n β μ w := by
  simp [xHatLie_def, xHatZero_def]

/-- At `c₂ = 0`, `pHatLie` equals `pHatZero`. -/
theorem pHatLie_zero (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatLie n α β 0 μ w = pHatZero n α μ w := by
  simp [pHatLie_def, pHatZero_def]

/-- At `c₁ = 1 / 2`, `xHatLie` coincides with `xHatSym`. -/
theorem xHatLie_half (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatLie n α β (1 / 2) μ w = xHatSym n α β μ w := by
  rw [xHatLie_def, xHatSym_def, symF_def, ← Real.sqrt_eq_rpow]

/-- At `c₂ = 1 / 2`, `pHatLie` coincides with `pHatSym`. -/
theorem pHatLie_half (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatLie n α β (1 / 2) μ w = pHatSym n α β μ w := by
  rw [pHatLie_def, pHatSym_def, symG_def, ← Real.sqrt_eq_rpow]

/-- At `(c₁, c₂) = (1 / 2, 1 / 2)`, `hLie` coincides with `hSym` whenever
`0 ≤ √(1 + z²) - β² p²`. -/
theorem hLie_half {n : ℕ} {α β : ℝ} {w : PhaseSpace n}
    (hw : 0 ≤ √(1 + ypZ n α β w ^ 2) - β ^ 2 * momSq n w) :
    hLie n α β (1 / 2) (1 / 2) w = hSym n α β w := by
  rw [hLie_def, hSym_def, symF_def, symG_def, ← Real.sqrt_eq_rpow, Real.sqrt_mul hw]

/-- At `c₁ = 1`, `xHatLie` coincides with `xHatFamily`. -/
theorem xHatLie_one (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatLie n α β 1 μ w = xHatFamily n α β 1 μ w := by
  rw [xHatLie_def, xHatFamily_def, Real.rpow_one, familyPhi_one]
  congr 2
  ring

/-- At `(c₁, c₂) = (1, 0)`, `hLie` coincides with `hFamily n α β 1`. -/
theorem hLie_one_zero (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    hLie n α β 1 0 w = hFamily n α β 1 w := by
  rw [hLie_def, hFamily_def, Real.rpow_one, Real.rpow_zero, familyPhi_one, sub_self,
    familyPhi_zero, add_zero]
  congr 1
  ring

private lemma radicand_lie_eq_one_sub_add (c₁ : ℝ) (q z : ℝ) :
    (1 + z ^ 2) ^ c₁ - q = 1 - q + liePhi c₁ z := by
  rw [liePhi_def]
  ring

/-- Open positivity domain `lieDomain n α β c₁` for the Lie-series realization with
`c₁ + c₂ = 1`. -/
noncomputable def lieDomain (n : ℕ) (α β c₁ : ℝ) : TopologicalSpace.Opens (PhaseSpace n) where
  carrier := {w : PhaseSpace n |
    0 < (1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w ∧
    0 < (1 + ypZ n α β w ^ 2) ^ (1 - c₁) - α ^ 2 * posSq n w}
  is_open' := by
    have hZ : Continuous (ypZ n α β) := (contDiff_ypZ n α β).continuous
    have hpow : ∀ c : ℝ, Continuous (fun w : PhaseSpace n ↦ (1 + ypZ n α β w ^ 2) ^ c) :=
      fun c ↦ (continuous_const.add (hZ.pow 2)).rpow_const fun w ↦
        Or.inl (by change 1 + ypZ n α β w ^ 2 ≠ 0; positivity)
    exact (isOpen_lt continuous_const
      ((hpow c₁).sub (continuous_const.mul (contDiff_momSq n).continuous))).inter
      (isOpen_lt continuous_const
        ((hpow (1 - c₁)).sub (continuous_const.mul (contDiff_posSq n).continuous)))

/-- Membership criterion for `lieDomain n α β c₁`. -/
@[simp, grind =] theorem mem_lieDomain_iff (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n) :
    w ∈ lieDomain n α β c₁ ↔
      0 < (1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w ∧
      0 < (1 + ypZ n α β w ^ 2) ^ (1 - c₁) - α ^ 2 * posSq n w := Iff.rfl

/-- The origin `(0, 0) ∈ PhaseSpace n` belongs to `lieDomain n α β c₁`. -/
theorem zero_mem_lieDomain (n : ℕ) (α β c₁ : ℝ) :
    (0 : PhaseSpace n) ∈ lieDomain n α β c₁ := by simp [mem_lieDomain_iff]

/-- Smoothness of `w ↦ √((1 + z²)^{c₁} - β² p²)` on `lieDomain n α β c₁`. -/
theorem contDiffOn_lieF_comp (n : ℕ) (α β c₁ : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ √((1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w))
      (lieDomain n α β c₁) := by
  refine (contDiffOn_sqrt_mom α β (lieDomain n α β c₁) (liePhi c₁)
    (fun w _ ↦ (contDiff_liePhi c₁).contDiffAt) (fun w hw ↦ ?_)).congr fun w _ ↦ ?_
  · rw [← radicand_lie_eq_one_sub_add]
    exact hw.1
  · rw [radicand_lie_eq_one_sub_add]

/-- Smoothness of `w ↦ √((1 + z²)^{1 - c₁} - α² x²)` on `lieDomain n α β c₁`. -/
theorem contDiffOn_lieG_comp (n : ℕ) (α β c₁ : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ √((1 + ypZ n α β w ^ 2) ^ (1 - c₁) - α ^ 2 * posSq n w))
      (lieDomain n α β c₁) := by
  refine (contDiffOn_sqrt_pos α β (lieDomain n α β c₁) (liePhi (1 - c₁))
    (fun w _ ↦ (contDiff_liePhi (1 - c₁)).contDiffAt) (fun w hw ↦ ?_)).congr fun w _ ↦ ?_
  · rw [← radicand_lie_eq_one_sub_add]
    exact hw.2
  · rw [radicand_lie_eq_one_sub_add]

/-- Smooth Lie-series position generator on `↥(lieDomain n α β c₁)`. -/
noncomputable def xHatLieSmooth (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (xHatLie n α β c₁ μ)
    (by exact (contDiffOn_lieF_comp n α β c₁).mul (contDiff_posCoord n μ).contDiffOn)

/-- Pointwise evaluation of `xHatLieSmooth`. -/
@[simp] theorem xHatLieSmooth_apply (n : ℕ) (α β c₁ : ℝ) (μ : Fin n)
    (w : ↥(lieDomain n α β c₁)) :
    xHatLieSmooth n α β c₁ μ w = xHatLie n α β c₁ μ w.1 := rfl

/-- Smooth Lie-series momentum generator on `↥(lieDomain n α β c₁)`. -/
noncomputable def pHatLieSmooth (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (pHatLie n α β (1 - c₁) μ)
    (by exact (contDiffOn_lieG_comp n α β c₁).mul (contDiff_momCoord n μ).contDiffOn)

/-- Pointwise evaluation of `pHatLieSmooth`. -/
@[simp] theorem pHatLieSmooth_apply (n : ℕ) (α β c₁ : ℝ) (μ : Fin n)
    (w : ↥(lieDomain n α β c₁)) :
    pHatLieSmooth n α β c₁ μ w = pHatLie n α β (1 - c₁) μ w.1 := rfl

/-- Smooth Lie-series scalar generator on `↥(lieDomain n α β c₁)`. -/
noncomputable def hLieSmooth (n : ℕ) (α β c₁ : ℝ) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (hLie n α β c₁ (1 - c₁))
    (by
      refine ((contDiffOn_lieF_comp n α β c₁).mul (contDiffOn_lieG_comp n α β c₁)).congr
        fun w hw ↦ ?_
      rw [hLie_def, Real.sqrt_mul hw.1.le])

/-- Pointwise evaluation of `hLieSmooth`. -/
@[simp] theorem hLieSmooth_apply (n : ℕ) (α β c₁ : ℝ) (w : ↥(lieDomain n α β c₁)) :
    hLieSmooth n α β c₁ w = hLie n α β c₁ (1 - c₁) w.1 := rfl

/-- **Lie-series Yang-Poisson realization**: for every `n : ℕ` and all `α, β, c₁ : ℝ`,
`(phaseLorentzGenSmooth, xHatLieSmooth, pHatLieSmooth, hLieSmooth)` is a smooth Yang-Poisson
realization on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β c₁); ℝ⟯`. -/
theorem isYangPoissonRealization_lieSeries (n : ℕ) (α β c₁ : ℝ) :
    IsYangPoissonRealization (canonicalPoissonBracket n (lieDomain n α β c₁)) n α β
      (phaseLorentzGenSmooth n (lieDomain n α β c₁))
      (xHatLieSmooth n α β c₁) (pHatLieSmooth n α β c₁) (hLieSmooth n α β c₁) := by
  have hpde := isYangPoissonRealization_of_pdeSolution α β (lieDomain n α β c₁)
    (liePhi c₁) (liePhi (1 - c₁))
    (fun _ _ ↦ (contDiff_liePhi c₁).contDiffAt)
    (fun _ _ ↦ (contDiff_liePhi (1 - c₁)).contDiffAt)
    (fun w hw ↦ by rw [← radicand_lie_eq_one_sub_add]; exact hw.1)
    (fun w hw ↦ by rw [← radicand_lie_eq_one_sub_add]; exact hw.2)
    (fun w _ ↦ liePhi_mul_add (add_sub_cancel c₁ 1) (ypZ n α β w))
  refine isYangPoissonRealization_congr hpde rfl
    (funext fun μ ↦ smoothOnOpensMk_congr fun w _ ↦ ?_)
    (funext fun μ ↦ smoothOnOpensMk_congr fun w _ ↦ ?_)
    (smoothOnOpensMk_congr fun w hw ↦ ?_)
  · rw [xHatAnsatz_def, xHatLie_def, radicand_lie_eq_one_sub_add]
  · rw [pHatAnsatz_def, pHatLie_def, radicand_lie_eq_one_sub_add]
  · rw [hLie_def, Real.sqrt_mul hw.1.le, radicand_lie_eq_one_sub_add, radicand_lie_eq_one_sub_add]

/-- Defining operator bracket `{O(xHat^(0)_μ), pHat^(0)_ν} = η_{μν} h(1, 0)` at `c₁ = 1`. -/
theorem canonicalBracketAt_xHatLie_one_pHatZero {n : ℕ} {α β : ℝ} (μ ν : Fin n)
    {w : PhaseSpace n} (hw : w ∈ lieDomain n α β 1) :
    canonicalBracketAt n (xHatLie n α β 1 μ) (pHatZero n α ν) w =
      minkowskiMetric n μ ν * hLie n α β 1 0 w := by
  have hreal := (isYangPoissonRealization_lieSeries n α β 1).bracket_x_p μ ν
  have heval := congrArg (fun F : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β 1); ℝ⟯ ↦
    F ⟨w, hw⟩) hreal
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hLieSmooth_apply,
    sub_self] at heval
  rw [canonicalPoissonBracket_eq_of_eqOn (lieDomain n α β 1)
    (xHatLie n α β 1 μ) (pHatZero n α ν)
    (fun _ ↦ rfl) (fun y ↦ by simp [pHatLie_def, pHatZero_def]) ⟨w, hw⟩] at heval
  exact heval

/-- **Universal square-root Casimir formula for the Lie-series realization**:
on `lieDomain n α β c₁`,
`hLie n α β c₁ (1 - c₁) w = √(1 - α² xHatLie² - β² pHatLie² - (α² β² / 2) M²)`. -/
theorem hLie_eq_sqrt_casimir (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n)
    (hw : w ∈ lieDomain n α β c₁) :
    hLie n α β c₁ (1 - c₁) w =
      √(1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatLie n α β c₁ μ w)
            (fun μ ↦ xHatLie n α β c₁ μ w) -
          β ^ 2 * minkowskiInner n (fun μ ↦ pHatLie n α β (1 - c₁) μ w)
            (fun μ ↦ pHatLie n α β (1 - c₁) μ w) -
          (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
            minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w ^ 2) := by
  rw [hLie_def]
  congr 1
  set z := ypZ n α β w
  set φ₁ := liePhi c₁ z
  set φ₂ := liePhi (1 - c₁) z
  set A := (1 + z ^ 2) ^ c₁ - β ^ 2 * momSq n w
  set B := (1 + z ^ 2) ^ (1 - c₁) - α ^ 2 * posSq n w
  have hxsq : minkowskiInner n (fun μ ↦ xHatLie n α β c₁ μ w)
      (fun μ ↦ xHatLie n α β c₁ μ w) = A * posSq n w := by
    rw [minkowskiInner_apply]
    calc (∑ μ : Fin n, minkowskiSign n μ * xHatLie n α β c₁ μ w * xHatLie n α β c₁ μ w)
        = ∑ μ : Fin n, (√A * √A) * (minkowskiSign n μ * w.1 μ * w.1 μ) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [xHatLie_def]
            ring
      _ = A * posSq n w := by rw [← Finset.mul_sum, Real.mul_self_sqrt hw.1.le, ← posSq_apply]
  have hpsq : minkowskiInner n (fun μ ↦ pHatLie n α β (1 - c₁) μ w)
      (fun μ ↦ pHatLie n α β (1 - c₁) μ w) = B * momSq n w := by
    rw [minkowskiInner_apply]
    calc (∑ μ : Fin n,
          minkowskiSign n μ * pHatLie n α β (1 - c₁) μ w * pHatLie n α β (1 - c₁) μ w)
        = ∑ μ : Fin n, (√B * √B) * (minkowskiSign n μ * w.2 μ * w.2 μ) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [pHatLie_def]
            ring
      _ = B * momSq n w := by rw [← Finset.mul_sum, Real.mul_self_sqrt hw.2.le, ← momSq_apply]
  have hrel : φ₁ * φ₂ + φ₁ + φ₂ = z ^ 2 := liePhi_mul_add (add_sub_cancel c₁ 1) z
  have hA : A = 1 - β ^ 2 * momSq n w + φ₁ := radicand_lie_eq_one_sub_add c₁ (β ^ 2 * momSq n w) z
  have hB : B = 1 - α ^ 2 * posSq n w + φ₂ :=
    radicand_lie_eq_one_sub_add (1 - c₁) (α ^ 2 * posSq n w) z
  rw [hxsq, hpsq, hA, hB, sum_minkowski_phaseLorentzGen_sq]
  have hz2 : α ^ 2 * β ^ 2 * posMomInner n w ^ 2 = z ^ 2 := by
    dsimp [z]
    ring
  linear_combination hrel - hz2

private lemma contMDiffMap_sum_apply_lie {n : ℕ} {U : TopologicalSpace.Opens (PhaseSpace n)}
    {ι : Type*} (s : Finset ι) (F : ι → C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) :
    (∑ i ∈ s, F i) w = ∑ i ∈ s, F i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The universal quadratic Casimir `yangPoissonCasimir` evaluates to the constant function `1`
on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(lieDomain n α β c₁); ℝ⟯`. -/
theorem yangPoissonCasimir_lieSeries_eq_one (n : ℕ) (α β c₁ : ℝ) : yangPoissonCasimir n α β
      (phaseLorentzGenSmooth n (lieDomain n α β c₁))
      (xHatLieSmooth n α β c₁) (pHatLieSmooth n α β c₁) (hLieSmooth n α β c₁) = 1 := by
  ext w
  simp only [yangPoissonCasimir_def, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_pow, ContMDiffMap.coe_one, Pi.add_apply, Pi.smul_apply, Pi.pow_apply,
    Pi.one_apply, smul_eq_mul, hLieSmooth_apply, contMDiffMap_sum_apply_lie]
  have hcas := hLie_eq_sqrt_casimir n α β c₁ w.1 w.2
  have hinner : 0 ≤ 1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatLie n α β c₁ μ w.1)
        (fun μ ↦ xHatLie n α β c₁ μ w.1) -
      β ^ 2 * minkowskiInner n (fun μ ↦ pHatLie n α β (1 - c₁) μ w.1)
        (fun μ ↦ pHatLie n α β (1 - c₁) μ w.1) -
      (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
        minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w.1 ^ 2 := by
    by_contra hneg
    push Not at hneg
    have h1 := hcas
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le, hLie_def] at h1
    linarith [Real.sqrt_pos.mpr (mul_pos w.2.1 w.2.2)]
  have hsq : hLie n α β c₁ (1 - c₁) w.1 ^ 2 =
      1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatLie n α β c₁ μ w.1)
            (fun μ ↦ xHatLie n α β c₁ μ w.1) -
        β ^ 2 * minkowskiInner n (fun μ ↦ pHatLie n α β (1 - c₁) μ w.1)
          (fun μ ↦ pHatLie n α β (1 - c₁) μ w.1) -
        (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
          minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w.1 ^ 2 := by
    rw [hcas, Real.sq_sqrt hinner]
  simp only [minkowskiInner_apply, xHatLieSmooth_apply, pHatLieSmooth_apply,
    phaseLorentzGenSmooth_apply, sq, mul_assoc] at hsq ⊢
  linarith

end LieFlowRealization

/-! ### 2. Lie-Flow ODEs, Iterated Lie Derivatives, and Binomial Double Series -/

section LieSeriesExpansionAndTaylor

private lemma hasFDerivAt_sqrt_exp_rad {β c₁ v₀ z₀ : ℝ}
    (hpos : 0 < (1 + z₀ ^ 2) ^ c₁ - β ^ 2 * v₀) :
    HasFDerivAt (Function.uncurry fun v z : ℝ ↦ √((1 + z ^ 2) ^ c₁ - β ^ 2 * v))
      ((1 / (2 * √((1 + z₀ ^ 2) ^ c₁ - β ^ 2 * v₀))) •
        ((-β ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (c₁ * (1 + z₀ ^ 2) ^ (c₁ - 1) * (2 * z₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (v₀, z₀) := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ c₁)
      (c₁ * (1 + z₀ ^ 2) ^ (c₁ - 1) * (2 * z₀)) z₀ := by
    have hbase : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * z₀) z₀ := by
      simpa using (hasDerivAt_pow 2 z₀).const_add 1
    exact ((Real.hasDerivAt_rpow_const (p := c₁) (Or.inl (by positivity))).comp z₀
      hbase).congr_deriv (by ring)
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2) ^ c₁ - β ^ 2 * p.1)
      ((c₁ * (1 + z₀ ^ 2) ^ (c₁ - 1) * (2 * z₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (β ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (v₀, z₀) :=
    (h1.comp_hasFDerivAt (v₀, z₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (β ^ 2))
  refine (hsub.sqrt hpos.ne').congr_fderiv ?_
  ext <;> simp

/-- Exact Lie-flow differential equation `∂_{c₁} xHat(c₁)_μ = {G, xHat(c₁)_μ}`. -/
theorem hasDerivAt_xHatLie {n : ℕ} {α β c₁ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hw : 0 < (1 + ypZ n α β w ^ 2) ^ c₁ - β ^ 2 * momSq n w) :
    HasDerivAt (fun c ↦ xHatLie n α β c μ w)
      (lieDerivAt n (lieGenerator n α β) (xHatLie n α β c₁ μ) w) c₁ := by
  set z := ypZ n α β w
  set v := momSq n w
  set R := (1 + z ^ 2) ^ c₁ - β ^ 2 * v
  have hR : 0 < R := hw
  have hsR : √R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hzpos : 0 < 1 + z ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg z)
  have hpow : HasDerivAt (fun c : ℝ ↦ (1 + z ^ 2) ^ c)
      ((1 + z ^ 2) ^ c₁ * Real.log (1 + z ^ 2)) c₁ := by
    have hexp : HasDerivAt (fun c : ℝ ↦ Real.exp (Real.log (1 + z ^ 2) * c))
        (Real.exp (Real.log (1 + z ^ 2) * c₁) * Real.log (1 + z ^ 2)) c₁ := by
      simpa using ((hasDerivAt_id c₁).const_mul (Real.log (1 + z ^ 2))).exp
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)).congr_deriv ?_
    · exact Real.rpow_def_of_pos hzpos c
    · rw [← Real.rpow_def_of_pos hzpos c₁]
  have hrad := ((hpow.sub_const (β ^ 2 * v)).sqrt hR.ne').mul_const (w.1 μ)
  have hlie := lieDerivAt_lieGenerator_xHatAnsatz α β μ (hasFDerivAt_sqrt_exp_rad hw)
  have hlie_eq : lieDerivAt n (lieGenerator n α β) (xHatLie n α β c₁ μ) w =
      (1 / 2) * Real.log (1 + z ^ 2) *
        (√R - 2 * v * (-β ^ 2 / (2 * √R))) * w.1 μ := by
    rw [show xHatLie n α β c₁ μ =
      xHatAnsatz n α β (fun v' z' : ℝ ↦ √((1 + z' ^ 2) ^ c₁ - β ^ 2 * v')) μ from rfl, hlie]
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero, z, v, R]
    ring
  rw [hlie_eq]
  refine (hrad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ rfl)).congr_deriv ?_
  dsimp only [R]
  have hsq : √((1 + z ^ 2) ^ c₁ - β ^ 2 * v) ^ 2 = (1 + z ^ 2) ^ c₁ - β ^ 2 * v :=
    Real.sq_sqrt hR.le
  field_simp [hsR]
  rw [hsq]
  ring

/-- Exact Lie-flow differential equation `∂_{c₂} pHat(c₂)_μ = -{G, pHat(c₂)_μ}`. -/
theorem hasDerivAt_pHatLie {n : ℕ} {α β c₂ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hw : 0 < (1 + ypZ n α β w ^ 2) ^ c₂ - α ^ 2 * posSq n w) :
    HasDerivAt (fun c ↦ pHatLie n α β c μ w)
      (-lieDerivAt n (lieGenerator n α β) (pHatLie n α β c₂ μ) w) c₂ := by
  set z := ypZ n α β w
  set u := posSq n w
  set R := (1 + z ^ 2) ^ c₂ - α ^ 2 * u
  have hR : 0 < R := hw
  have hsR : √R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hzpos : 0 < 1 + z ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg z)
  have hpow : HasDerivAt (fun c : ℝ ↦ (1 + z ^ 2) ^ c)
      ((1 + z ^ 2) ^ c₂ * Real.log (1 + z ^ 2)) c₂ := by
    have hexp : HasDerivAt (fun c : ℝ ↦ Real.exp (Real.log (1 + z ^ 2) * c))
        (Real.exp (Real.log (1 + z ^ 2) * c₂) * Real.log (1 + z ^ 2)) c₂ := by
      simpa using ((hasDerivAt_id c₂).const_mul (Real.log (1 + z ^ 2))).exp
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)).congr_deriv ?_
    · exact Real.rpow_def_of_pos hzpos c
    · rw [← Real.rpow_def_of_pos hzpos c₂]
  have hrad := ((hpow.sub_const (α ^ 2 * u)).sqrt hR.ne').mul_const (w.2 μ)
  have hlie := neg_lieDerivAt_lieGenerator_pHatAnsatz α β μ (hasFDerivAt_sqrt_exp_rad hw)
  have hlie_eq : -lieDerivAt n (lieGenerator n α β) (pHatLie n α β c₂ μ) w =
      (1 / 2) * Real.log (1 + z ^ 2) *
        (√R - 2 * u * (-α ^ 2 / (2 * √R))) * w.2 μ := by
    rw [show pHatLie n α β c₂ μ =
      pHatAnsatz n α β (fun u' z' : ℝ ↦ √((1 + z' ^ 2) ^ c₂ - α ^ 2 * u')) μ from rfl, hlie]
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero, z, u, R]
    ring
  rw [hlie_eq]
  refine (hrad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ rfl)).congr_deriv ?_
  dsimp only [R]
  have hsq : √((1 + z ^ 2) ^ c₂ - α ^ 2 * u) ^ 2 = (1 + z ^ 2) ^ c₂ - α ^ 2 * u :=
    Real.sq_sqrt hR.le
  field_simp [hsR]
  rw [hsq]
  ring

/-- Radial differential operator `(D f)(v) = f(v) - 2 v f'(v)` governing `L_G` on radial
profiles. -/
noncomputable def radialDiffOp (f : ℝ → ℝ) (v : ℝ) : ℝ := f v - 2 * v * deriv f v

/-- Definitional unfolding of `radialDiffOp`. -/
@[simp, grind =] theorem radialDiffOp_def (f : ℝ → ℝ) (v : ℝ) :
    radialDiffOp f v = f v - 2 * v * deriv f v := rfl

private lemma contDiffOn_radialDiffOp {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (radialDiffOp f) U := by
  have hderiv : ContDiffOn ℝ ∞ (deriv f) U := ContDiffOn.deriv_of_isOpen hf hU (by simp)
  exact hf.sub ((contDiffOn_const.mul contDiffOn_id).mul hderiv)

private lemma iterated_lieDerivAt_radialPos (n : ℕ) (α β : ℝ) (μ : Fin n) {U : Set ℝ}
    (hU : IsOpen U) :
    ∀ (r : ℕ) (f : ℝ → ℝ), ContDiffOn ℝ ∞ f U → ∀ w : PhaseSpace n, momSq n w ∈ U →
      (lieDerivAt n (lieGenerator n α β))^[r] (fun w' ↦ f (momSq n w') * w'.1 μ) w =
        ((1 / 2) * Real.log (1 + ypZ n α β w ^ 2)) ^ r *
          (radialDiffOp^[r] f (momSq n w)) * w.1 μ := by
  intro r
  induction r with
  | zero =>
    intro f _ w _
    simp
  | succ r ih =>
    intro f hf w hw
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfirst : ∀ w' : PhaseSpace n, momSq n w' ∈ U →
        lieDerivAt n (lieGenerator n α β) (fun x ↦ f (momSq n x) * x.1 μ) w' =
          ((1 / 2) * Real.log (1 + ypZ n α β w' ^ 2)) *
            radialDiffOp f (momSq n w') * w'.1 μ := by
      intro w' hw'
      have hd : HasDerivAt f (deriv f (momSq n w')) (momSq n w') :=
        ((hf.contDiffAt (hU.mem_nhds hw')).differentiableAt (by simp)).hasDerivAt
      have h2 : HasFDerivAt (Function.uncurry fun v _ : ℝ ↦ f v)
          (deriv f (momSq n w') • ContinuousLinearMap.fst ℝ ℝ ℝ) (momSq n w', ypZ n α β w') :=
        hd.comp_hasFDerivAt (momSq n w', ypZ n α β w')
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hlie := lieDerivAt_lieGenerator_xHatAnsatz α β μ h2
      rw [show xHatAnsatz n α β (fun v _ : ℝ ↦ f v) μ = fun x ↦ f (momSq n x) * x.1 μ from rfl]
        at hlie
      rw [hlie, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, radialDiffOp_def]
    have hnhds : {w' : PhaseSpace n | momSq n w' ∈ U} ∈ 𝓝 w :=
      (hU.preimage (contDiff_momSq n).continuous).mem_nhds hw
    have hev :
        (fun w' ↦ lieDerivAt n (lieGenerator n α β) (fun x ↦ f (momSq n x) * x.1 μ) w') =ᶠ[𝓝 w]
        (fun w' ↦ ((1 / 2) * Real.log (1 + ypZ n α β w' ^ 2)) *
          (radialDiffOp f (momSq n w') * w'.1 μ)) := by
      filter_upwards [hnhds] with w' hw'
      rw [hfirst w' hw']
      ring
    change (lieDerivAt n (lieGenerator n α β))^[r]
      (fun w' ↦ lieDerivAt n (lieGenerator n α β) (fun x ↦ f (momSq n x) * x.1 μ) w') w = _
    have hiter_congr : ∀ k : ℕ, ∀ g₁ g₂ : PhaseSpace n → ℝ, ∀ x : PhaseSpace n,
        g₁ =ᶠ[𝓝 x] g₂ →
        (lieDerivAt n (lieGenerator n α β))^[k] g₁ x =
          (lieDerivAt n (lieGenerator n α β))^[k] g₂ x := by
      intro k
      induction k with
      | zero =>
        intro g₁ g₂ x h
        exact h.eq_of_nhds
      | succ k ihk =>
        intro g₁ g₂ x h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        refine ihk _ _ x ?_
        filter_upwards [eventually_eventuallyEq_nhds.mpr h] with y hy
        exact canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl hy
    rw [hiter_congr r _ _ w hev]
    let cFn : PhaseSpace n → ℝ := fun w' ↦ (1 / 2) * Real.log (1 + ypZ n α β w' ^ 2)
    have hc_const : ∀ k : ℕ, ∀ {s : Set (PhaseSpace n)}, IsOpen s →
        ∀ g : PhaseSpace n → ℝ, ContDiffOn ℝ ∞ g s → ∀ x ∈ s,
        (lieDerivAt n (lieGenerator n α β))^[k] (fun y ↦ cFn y * g y) x =
          cFn x * (lieDerivAt n (lieGenerator n α β))^[k] g x := by
      intro k
      induction k with
      | zero =>
        intro s _ g _ x _
        simp
      | succ k ihk =>
        intro s hs g hg x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hc_diff : ContDiff ℝ ∞ cFn :=
          contDiff_const.mul ((contDiff_const.add ((contDiff_ypZ n α β).pow 2)).log
            fun y ↦ by positivity)
        have hiter_smooth : ∀ m : ℕ, ∀ {t : Set (PhaseSpace n)}, IsOpen t →
            ∀ h : PhaseSpace n → ℝ, ContDiffOn ℝ ∞ h t →
            ContDiffOn ℝ ∞ ((lieDerivAt n (lieGenerator n α β))^[m] h) t := by
          intro m t ht
          induction m with
          | zero => intro h hh; exact hh
          | succ m ihm =>
            intro h hh
            rw [Function.iterate_succ_apply]
            refine ihm _ ?_
            rw [show lieDerivAt n (lieGenerator n α β) h =
              fun z ↦ -cFn z *
                ∑ j : Fin n, (z.2 j * fderiv ℝ h z (0, Pi.single j 1) -
                  z.1 j * fderiv ℝ h z (Pi.single j 1, 0))
              from funext fun z ↦ by rw [lieDerivAt_lieGenerator_eq]; dsimp [cFn]; ring]
            refine hc_diff.contDiffOn.neg.mul (ContDiffOn.sum fun j _ ↦ ?_)
            have hfst : ContDiffOn ℝ ∞ (fun z : PhaseSpace n ↦ z.1 j) t :=
              (contDiff_posCoord n j).contDiffOn
            have hsnd : ContDiffOn ℝ ∞ (fun z : PhaseSpace n ↦ z.2 j) t :=
              (contDiff_momCoord n j).contDiffOn
            have hfd_on : ContDiffOn ℝ ∞ (fderiv ℝ h) t := hh.fderiv_of_isOpen ht (by simp)
            have hfd1 :
                ContDiffOn ℝ ∞ (fun z : PhaseSpace n ↦ fderiv ℝ h z (0, Pi.single j 1)) t :=
              hfd_on.clm_apply contDiffOn_const
            have hfd2 :
                ContDiffOn ℝ ∞ (fun z : PhaseSpace n ↦ fderiv ℝ h z (Pi.single j 1, 0)) t :=
              hfd_on.clm_apply contDiffOn_const
            exact (hsnd.mul hfd1).sub (hfst.mul hfd2)
        have hprod_ev : (fun y ↦ (lieDerivAt n (lieGenerator n α β))^[k]
            (fun z ↦ cFn z * g z) y) =ᶠ[𝓝 x]
            (fun y ↦ cFn y * (lieDerivAt n (lieGenerator n α β))^[k] g y) :=
          Filter.eventuallyEq_of_mem (hs.mem_nhds hx) fun y hy ↦ ihk hs g hg y hy
        rw [lieDerivAt_def,
          canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl hprod_ev,
          ← lieDerivAt_def]
        have hc_lie : ∀ y : PhaseSpace n, lieDerivAt n (lieGenerator n α β) cFn y = 0 := by
          intro y
          have hc_fd : HasFDerivAt cFn
              (((1 / 2) * (2 * ypZ n α β y / (1 + ypZ n α β y ^ 2))) •
                fderiv ℝ (ypZ n α β) y) y := by
            have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * ypZ n α β y) (ypZ n α β y) := by
              simpa using (hasDerivAt_pow 2 (ypZ n α β y)).const_add 1
            exact ((h1.log (by positivity)).const_mul (1 / 2)).comp_hasFDerivAt y
              (diff_ypZ n α β y).hasFDerivAt
          simp only [lieDerivAt_def, canonicalBracketAt_def, hc_fd.fderiv, smul_apply, smul_eq_mul]
          have hsum : (∑ j : Fin n, minkowskiSign n j *
              (fderiv ℝ (lieGenerator n α β) y (Pi.single j 1, 0) *
                ((1 / 2) * (2 * ypZ n α β y / (1 + ypZ n α β y ^ 2)) *
                  fderiv ℝ (ypZ n α β) y (0, Pi.single j 1)) -
               fderiv ℝ (lieGenerator n α β) y (0, Pi.single j 1) *
                ((1 / 2) * (2 * ypZ n α β y / (1 + ypZ n α β y ^ 2)) *
                  fderiv ℝ (ypZ n α β) y (Pi.single j 1, 0)))) =
              (1 / 2) * (2 * ypZ n α β y / (1 + ypZ n α β y ^ 2)) *
                lieDerivAt n (lieGenerator n α β) (ypZ n α β) y := by
            rw [lieDerivAt_def, canonicalBracketAt_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsum, lieDerivAt_lieGenerator_ypZ, mul_zero]
        have hkg_diff : DifferentiableAt ℝ ((lieDerivAt n (lieGenerator n α β))^[k] g) x :=
          ((hiter_smooth k hs g hg).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
        rw [lieDerivAt_def, canonicalBracketAt_antisymm]
        change -canonicalBracketAt n (cFn * (lieDerivAt n (lieGenerator n α β))^[k] g)
          (lieGenerator n α β) x = _
        have hc_diff_at : DifferentiableAt ℝ cFn x :=
          hc_diff.contDiffAt.differentiableAt (by simp)
        rw [canonicalBracketAt_leibniz_left hc_diff_at hkg_diff,
          canonicalBracketAt_antisymm n ((lieDerivAt n (lieGenerator n α β))^[k] g),
          canonicalBracketAt_antisymm n cFn]
        change -(cFn x * -lieDerivAt n (lieGenerator n α β)
            ((lieDerivAt n (lieGenerator n α β))^[k] g) x +
          -lieDerivAt n (lieGenerator n α β) cFn x *
            (lieDerivAt n (lieGenerator n α β))^[k] g x) = _
        rw [hc_lie x, neg_zero, zero_mul, add_zero, mul_neg, neg_neg]
    let U' : Set (PhaseSpace n) := momSq n ⁻¹' U
    have hU' : IsOpen U' := hU.preimage (contDiff_momSq n).continuous
    have hg_smooth : ContDiffOn ℝ ∞ (fun x ↦ radialDiffOp f (momSq n x) * x.1 μ) U' :=
      ((contDiffOn_radialDiffOp hU hf).comp (contDiff_momSq n).contDiffOn
        (fun _ hx ↦ hx)).mul (contDiff_posCoord n μ).contDiffOn
    rw [hc_const r hU' (fun x ↦ radialDiffOp f (momSq n x) * x.1 μ) hg_smooth w hw,
      ih (radialDiffOp f) (contDiffOn_radialDiffOp hU hf) w hw]
    dsimp only [cFn]
    ring

private lemma schwarz_iteratedDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∀ (r : ℕ) (F : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ F U →
      ∀ (t v : ℝ), (t, v) ∈ U →
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv r (fun s ↦ F (s, p.2)) p.1) U ∧
        deriv (fun v' ↦ iteratedDeriv r (fun s ↦ F (s, v')) t) v =
          iteratedDeriv r (fun s ↦ deriv (fun v' ↦ F (s, v')) v) t := by
  intro r
  induction r with
  | zero =>
    intro F hF t v _
    simpa using hF
  | succ r ih =>
    intro F hF t v htv
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
    have hF₁ : ContDiffOn ℝ ∞ F₁ U := by
      rw [hU.contDiffOn_iff]
      intro p hp
      exact ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (by simp)).clm_apply contDiffAt_const
    have hF₁_eq : ∀ (s u : ℝ), (s, u) ∈ U → deriv (fun s' ↦ F (s', u)) s = F₁ (s, u) := by
      intro s u hsu
      have hd := ((hF.contDiffAt (hU.mem_nhds hsu)).differentiableAt (by simp)).hasFDerivAt
      have hcomp : HasDerivAt (fun s' ↦ F (s', u)) (fderiv ℝ F (s, u) (1, 0)) s := by
        have hline : HasDerivAt (fun s' : ℝ ↦ (s', u)) (1, (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
        exact hd.comp_hasDerivAt s hline
      exact hcomp.deriv
    have hsucc_eq : ∀ p ∈ U,
        iteratedDeriv (r + 1) (fun s ↦ F (s, p.2)) p.1 =
          iteratedDeriv r (fun s ↦ F₁ (s, p.2)) p.1 := by
      rintro ⟨s, u⟩ hsu
      rw [iteratedDeriv_succ']
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (s, u) hsu
      have hev : (fun s' ↦ deriv (fun s'' ↦ F (s'', u)) s') =ᶠ[𝓝 s]
          (fun s' ↦ F₁ (s', u)) := by
        refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s' hs' ↦ hF₁_eq s' u (hball ?_)⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hs', by simpa using hδ⟩
      exact hev.iteratedDeriv_eq r
    obtain ⟨hcd_r, hderiv_r⟩ := ih F₁ hF₁ t v htv
    refine ⟨hcd_r.congr fun p hp ↦ hsucc_eq p hp, ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (t, v) htv
    have hev_v : (fun v' ↦ iteratedDeriv (r + 1) (fun s ↦ F (s, v')) t) =ᶠ[𝓝 v]
        (fun v' ↦ iteratedDeriv r (fun s ↦ F₁ (s, v')) t) := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun v' hv' ↦ hsucc_eq (t, v') (hball ?_)⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ, hv'⟩
    rw [hev_v.deriv_eq, hderiv_r, iteratedDeriv_succ']
    have hev_s : (fun s ↦ deriv (fun v' ↦ F₁ (s, v')) v) =ᶠ[𝓝 t]
        (fun s ↦ deriv (fun u ↦ deriv (fun v' ↦ F (u, v')) v) s) := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
      have hsu : (s, v) ∈ U := hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hs, by simpa using hδ⟩)
      have hsymm := (hF.contDiffAt (hU.mem_nhds hsu)).isSymmSndFDerivAt (by simp)
      have h1 : deriv (fun v' ↦ F₁ (s, v')) v = fderiv ℝ (fderiv ℝ F) (s, v) (0, 1) (1, 0) := by
        have hfd : HasFDerivAt F₁
            ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) (s, v)))
            (s, v) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt
            (x := fderiv ℝ F (s, v))).comp (s, v)
            (((hF.contDiffAt (hU.mem_nhds hsu)).fderiv_right (m := ∞) (by simp)).differentiableAt
              (by simp)).hasFDerivAt
        have hline : HasDerivAt (fun v' : ℝ ↦ (s, v')) ((0 : ℝ), 1) v :=
          (hasDerivAt_const v s).prodMk (hasDerivAt_id v)
        exact (hfd.comp_hasDerivAt v hline).deriv
      have h2 : deriv (fun u ↦ deriv (fun v' ↦ F (u, v')) v) s =
          fderiv ℝ (fderiv ℝ F) (s, v) (1, 0) (0, 1) := by
        let F₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
        have hF₂_eq : (fun u ↦ deriv (fun v' ↦ F (u, v')) v) =ᶠ[𝓝 s] (fun u ↦ F₂ (u, v)) := by
          obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hU (s, v) hsu
          refine Metric.eventually_nhds_iff.mpr ⟨δ', hδ', fun u hu ↦ ?_⟩
          have huv : (u, v) ∈ U := hball' (by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨hu, by simpa using hδ'⟩)
          have hd := ((hF.contDiffAt (hU.mem_nhds huv)).differentiableAt (by simp)).hasFDerivAt
          have hline : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), 1) v :=
            (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
          exact (hd.comp_hasDerivAt v hline).deriv
        rw [hF₂_eq.deriv_eq]
        have hfd : HasFDerivAt F₂
            ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) (s, v)))
            (s, v) :=
          ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt
            (x := fderiv ℝ F (s, v))).comp (s, v)
            (((hF.contDiffAt (hU.mem_nhds hsu)).fderiv_right (m := ∞) (by simp)).differentiableAt
              (by simp)).hasFDerivAt
        have hline : HasDerivAt (fun u : ℝ ↦ (u, v)) (1, (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
        exact (hfd.comp_hasDerivAt s hline).deriv
      dsimp only
      rw [h1, h2, hsymm.eq (0, 1) (1, 0)]
    exact hev_s.iteratedDeriv_eq r

/-- **Equality of `r`-th Lie derivative and `r`-th flow derivative at `c₁ = 0`** for `xHatZero`:
`(L_G^r xHat^(0)_μ)(w) = (d^r / dc₁^r)|_{c₁=0} xHat_μ(c₁)(w)`. -/
theorem iterated_lieDerivAt_xHatZero_eq_iteratedDeriv {n : ℕ} {α β : ℝ} (μ : Fin n) (r : ℕ)
    {w : PhaseSpace n} (hw : β ^ 2 * momSq n w < 1) :
    (lieDerivAt n (lieGenerator n α β))^[r] (xHatZero n β μ) w =
      iteratedDeriv r (fun c ↦ xHatLie n α β c μ w) 0 := by
  set L : ℝ := Real.log (1 + ypZ n α β w ^ 2)
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | β ^ 2 * p.2 < Real.exp (p.1 * L)}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_snd)
    ((continuous_fst.mul continuous_const).rexp)
  let F : ℝ × ℝ → ℝ := fun p ↦ √(Real.exp (p.1 * L) - β ^ 2 * p.2)
  have hF : ContDiffOn ℝ ∞ F U := by
    rw [hU.contDiffOn_iff]
    intro p hp
    exact ((contDiffAt_fst.mul contDiffAt_const).exp.sub
      (contDiffAt_const.mul contDiffAt_snd)).sqrt (sub_pos.mpr hp).ne'
  have hF_op : ∀ (k : ℕ) (t v : ℝ), (t, v) ∈ U →
      iteratedDeriv k (fun s ↦ F (s, v)) t =
        ((1 / 2) * L) ^ k * (radialDiffOp^[k] (fun v' ↦ F (t, v')) v) := by
    intro k
    induction k with
    | zero =>
      intro t v _
      simp
    | succ k ih =>
      intro t v htv
      rw [iteratedDeriv_succ']
      have hfirst : ∀ (s v' : ℝ), (s, v') ∈ U →
          deriv (fun s' ↦ F (s', v')) s = ((1 / 2) * L) * radialDiffOp (fun u ↦ F (s, u)) v' := by
        intro s v' hsv'
        have hpos : 0 < Real.exp (s * L) - β ^ 2 * v' := sub_pos.mpr hsv'
        have hs_deriv : HasDerivAt (fun s' ↦ F (s', v'))
            ((Real.exp (s * L) * L) / (2 * F (s, v'))) s := by
          have hexp : HasDerivAt (fun s' : ℝ ↦ Real.exp (s' * L)) (Real.exp (s * L) * L) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).mul_const L).exp
          exact (hexp.sub_const (β ^ 2 * v')).sqrt hpos.ne'
        have hv_deriv : HasDerivAt (fun u ↦ F (s, u)) ((-β ^ 2) / (2 * F (s, v'))) v' := by
          have hsub : HasDerivAt (fun u : ℝ ↦ Real.exp (s * L) - β ^ 2 * u) (-β ^ 2) v' := by
            simpa using (((hasDerivAt_id v').const_mul (β ^ 2)).const_sub (Real.exp (s * L)))
          exact (hsub.sqrt hpos.ne').congr_deriv (by ring)
        rw [hs_deriv.deriv, radialDiffOp_def, hv_deriv.deriv]
        have hsF : F (s, v') ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq : F (s, v') ^ 2 = Real.exp (s * L) - β ^ 2 * v' := Real.sq_sqrt hpos.le
        have hexp : Real.exp (s * L) = F (s, v') ^ 2 + β ^ 2 * v' := by linarith
        field_simp [hsF]
        rw [hexp]
        ring
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (t, v) htv
      have hev : (fun s ↦ deriv (fun s' ↦ F (s', v)) s) =ᶠ[𝓝 t]
          (fun s ↦ ((1 / 2) * L) * radialDiffOp (fun u ↦ F (s, u)) v) := by
        refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ hfirst s v (hball ?_)⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hs, by simpa using hδ⟩
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
      have hcomm : iteratedDeriv k (fun s ↦ radialDiffOp (fun u ↦ F (s, u)) v) t =
          radialDiffOp (fun u ↦ iteratedDeriv k (fun s ↦ F (s, u)) t) v := by
        have hf₁ : ContDiffAt ℝ ∞ (fun s ↦ F (s, v)) t :=
          ContDiffAt.comp (g := F) t (hF.contDiffAt (hU.mem_nhds htv))
            (contDiffAt_id.prodMk contDiffAt_const)
        have hF₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)) U := by
          rw [hU.contDiffOn_iff]
          intro p hp
          exact ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (by simp)).clm_apply
            contDiffAt_const
        have hev_df : (fun s ↦ 2 * v * deriv (fun u ↦ F (s, u)) v) =ᶠ[𝓝 t]
            fun s ↦ 2 * v * fderiv ℝ F (s, v) (0, 1) := by
          refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
          have hsv : (s, v) ∈ U := hball (by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨hs, by simpa using hδ⟩)
          have hd := ((hF.contDiffAt (hU.mem_nhds hsv)).differentiableAt (by simp)).hasFDerivAt
          have hline : HasDerivAt (fun u : ℝ ↦ (s, u)) ((0 : ℝ), 1) v :=
            (hasDerivAt_const v s).prodMk (hasDerivAt_id v)
          have hder : deriv (fun u ↦ F (s, u)) v = fderiv ℝ F (s, v) (0, 1) :=
            (hd.comp_hasDerivAt v hline).deriv
          dsimp only
          rw [hder]
        have hg₁ : ContDiffAt ℝ ∞ (fun s ↦ 2 * v * deriv (fun u ↦ F (s, u)) v) t :=
          (contDiffAt_const.mul (ContDiffAt.comp
            (g := fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)) t
            (hF₂.contDiffAt (hU.mem_nhds htv))
            (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq hev_df
        simp only [radialDiffOp_def]
        rw [show (fun s ↦ F (s, v) - 2 * v * deriv (fun u ↦ F (s, u)) v) =
            (fun s ↦ F (s, v)) - (fun s ↦ 2 * v * deriv (fun u ↦ F (s, u)) v) from rfl,
          iteratedDeriv_sub (hf₁.of_le (by simp)) (hg₁.of_le (by simp)),
          iteratedDeriv_const_mul_field]
        congr 2
        exact ((schwarz_iteratedDeriv hU k F hF t v htv).2).symm
      rw [hcomm]
      have hrad_ev : (fun u ↦ iteratedDeriv k (fun s ↦ F (s, u)) t) =ᶠ[𝓝 v]
          (fun u ↦ ((1 / 2) * L) ^ k * radialDiffOp^[k] (fun v' ↦ F (t, v')) u) := by
        refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun u hu ↦ ih t u (hball ?_)⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hδ, hu⟩
      have hrad_op : radialDiffOp (fun u ↦ iteratedDeriv k (fun s ↦ F (s, u)) t) v =
          ((1 / 2) * L) ^ k * radialDiffOp^[k + 1] (fun v' ↦ F (t, v')) v := by
        simp only [radialDiffOp_def, hrad_ev.eq_of_nhds, hrad_ev.deriv_eq,
          deriv_const_mul_field, Function.iterate_succ_apply']
        ring
      rw [hrad_op]
      ring
  have h0v : ((0 : ℝ), momSq n w) ∈ U := by
    change β ^ 2 * momSq n w < Real.exp (0 * L)
    simpa using hw
  have hU0 : ContDiffOn ℝ ∞ (fun v' ↦ F (0, v')) {v' : ℝ | β ^ 2 * v' < 1} := by
    intro v' hv'
    have hmem : ((0 : ℝ), v') ∈ U := by
      change β ^ 2 * v' < Real.exp (0 * L)
      simpa using hv'
    exact ((hF.contDiffAt (hU.mem_nhds hmem)).comp v'
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hlie_r := iterated_lieDerivAt_radialPos n α β μ
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const) r
    (fun v' ↦ F (0, v')) hU0 w hw
  have hx0_eq : (fun w' ↦ F (0, momSq n w') * w'.1 μ) = xHatZero n β μ := by
    ext w'
    simp [F, xHatZero_def]
  rw [hx0_eq] at hlie_r
  have hflow_eq : (fun c ↦ xHatLie n α β c μ w) = fun c ↦ F (c, momSq n w) * w.1 μ := by
    ext c
    simp only [xHatLie_def, F]
    rw [Real.rpow_def_of_pos (by positivity), mul_comm c L]
  rw [hlie_r, hflow_eq, iteratedDeriv_mul_const_field, hF_op r 0 (momSq n w) h0v]

/-- **Equality of `r`-th negative Lie derivative and `r`-th flow derivative at `c₂ = 0`** for
`pHatZero`: `((-L_G)^r pHat^(0)_μ)(w) = (d^r / dc₂^r)|_{c₂=0} pHat_μ(c₂)(w)`. -/
theorem iterated_neg_lieDerivAt_pHatZero_eq_iteratedDeriv {n : ℕ} {α β : ℝ} (μ : Fin n) (r : ℕ)
    {w : PhaseSpace n} (hw : α ^ 2 * posSq n w < 1) :
    (fun F w' ↦ -lieDerivAt n (lieGenerator n α β) F w')^[r] (pHatZero n α μ) w =
      iteratedDeriv r (fun c ↦ pHatLie n α β c μ w) 0 := by
  have hswap : ∀ k : ℕ, ∀ F : PhaseSpace n → ℝ, ∀ w' : PhaseSpace n,
      (fun G x ↦ -lieDerivAt n (lieGenerator n α β) G x)^[k] F w' =
        (lieDerivAt n (lieGenerator n β α))^[k] (fun y ↦ F (bornExchange n y))
          (bornExchange n w') := by
    intro k
    induction k with
    | zero =>
      intro F w'
      simp
    | succ k ih =>
      intro F w'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hcomm : ∀ G : PhaseSpace n → ℝ, ∀ x : PhaseSpace n,
          -lieDerivAt n (lieGenerator n α β) G x =
            lieDerivAt n (lieGenerator n β α) (fun y ↦ G (bornExchange n y))
              (bornExchange n x) := by
        intro G x
        have hgen : (fun y ↦ lieGenerator n α β (bornExchange n y)) = lieGenerator n β α := by
          ext y
          simp only [lieGenerator_def, bornExchange_def, ypZ_def, posMomInner_apply, mul_comm α β]
          congr 3
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hbr := canonicalBracketAt_bornExchange n (lieGenerator n α β) G (bornExchange n x)
        rw [hgen, bornExchange_bornExchange] at hbr
        exact hbr.symm
      have hfun : (fun y ↦ (fun G x ↦ -lieDerivAt n (lieGenerator n α β) G x)^[k] F
          (bornExchange n y)) =
          (lieDerivAt n (lieGenerator n β α))^[k] (fun y ↦ F (bornExchange n y)) :=
        funext fun y ↦ by rw [ih F (bornExchange n y), bornExchange_bornExchange]
      rw [hcomm, hfun]
  have hp0_eq : (fun y ↦ pHatZero n α μ (bornExchange n y)) = xHatZero n α μ := by
    ext y
    simp [pHatZero_def, xHatZero_def]
  have hpl_eq : (fun c ↦ pHatLie n α β c μ w) =
      fun c ↦ xHatLie n β α c μ (bornExchange n w) := by
    ext c
    simp only [pHatLie_def, xHatLie_def, momSq_bornExchange, ypZ_bornExchange]
    simp only [bornExchange_def]
  have hmom : α ^ 2 * momSq n (bornExchange n w) < 1 := by
    rw [momSq_bornExchange]
    exact hw
  rw [hswap r (pHatZero n α μ) w, hp0_eq, hpl_eq]
  exact iterated_lieDerivAt_xHatZero_eq_iteratedDeriv μ r hmom

/-- Inner combinatorial coefficient
`∑_{l=1}^k c^l ((2 m - 1)^l / l!) ∑_{k₁ + ... + k_l = k} Q_{k₁} ... Q_{k_l}`
(equal to `1` when `k = 0`). -/
noncomputable def lieSeriesInnerCoeff (c : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 then 1
  else ∑ l ∈ Finset.Icc 1 k, c ^ l * ((2 * (m : ℝ) - 1) ^ l / Nat.factorial l) *
    ∑ f ∈ positiveCompositions k l, ∏ i : Fin l, lieGenCoeff (f i)

/-- Definitional unfolding of `lieSeriesInnerCoeff`. -/
theorem lieSeriesInnerCoeff_def (c : ℝ) (m k : ℕ) :
    lieSeriesInnerCoeff c m k =
      if k = 0 then 1
      else ∑ l ∈ Finset.Icc 1 k, c ^ l * ((2 * (m : ℝ) - 1) ^ l / Nat.factorial l) *
        ∑ f ∈ positiveCompositions k l, ∏ i : Fin l, lieGenCoeff (f i) := rfl

/-- **Closed-form generalized binomial evaluation of `lieSeriesInnerCoeff`**:
`lieSeriesInnerCoeff c m k = Ring.choose ((1 - 2 m) * c / 2) k` for all `c : ℝ` and `m, k : ℕ`. -/
theorem lieSeriesInnerCoeff_eq_choose (c : ℝ) (m k : ℕ) :
    lieSeriesInnerCoeff c m k = Ring.choose ((1 - 2 * (m : ℝ)) * c / 2) k := by
  cases k with
  | zero =>
    simp [lieSeriesInnerCoeff_def]
  | succ k' =>
    set k := k' + 1
    rw [lieSeriesInnerCoeff_def, ite_eq_right (Nat.succ_ne_zero k')]
    have hprod_sum : ∀ l ∈ Finset.Icc 1 k,
        (∑ f ∈ positiveCompositions k l, ∏ i : Fin l, lieGenCoeff (f i)) =
          ((-1 : ℝ) ^ k / (2 : ℝ) ^ l) * compositionInvProdSum k l := by
      intro l _
      rw [compositionInvProdSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [mem_positiveCompositions_iff] at hf
      have hprod_eq : (∏ i : Fin l, lieGenCoeff (f i)) =
          ((-1 : ℝ) ^ (∑ i : Fin l, f i) / (2 : ℝ) ^ l) *
            (∏ i : Fin l, (f i : ℝ))⁻¹ := by
        simp_rw [lieGenCoeff_def, div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_inv_distrib, inv_pow]
        ring
      rw [hprod_eq, hf.2]
    have hterm : ∀ l ∈ Finset.Icc 1 k,
        c ^ l * ((2 * (m : ℝ) - 1) ^ l / Nat.factorial l) *
          (∑ f ∈ positiveCompositions k l, ∏ i : Fin l, lieGenCoeff (f i)) =
        ((Polynomial.derivative^[l] (binomialPoly k)).eval 0 / Nat.factorial l) *
          ((1 - 2 * (m : ℝ)) * c / 2) ^ l := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [hprod_sum l (Finset.mem_Icc.mpr hl),
        compositionInvProdSum_eq_iterated_deriv_binomialPoly hl.1 hl.2]
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - l) = (-1 : ℝ) ^ l := by
        rw [← pow_add]
        have heven : k + (k - l) = l + 2 * (k - l) := by omega
        rw [heven, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc
        c ^ l * ((2 * (m : ℝ) - 1) ^ l / Nat.factorial l) *
            (((-1 : ℝ) ^ k / (2 : ℝ) ^ l) *
              ((-1 : ℝ) ^ (k - l) * ((Polynomial.derivative^[l] (binomialPoly k)).eval 0)))
          = ((Polynomial.derivative^[l] (binomialPoly k)).eval 0 / Nat.factorial l) *
              (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - l)) *
                (c ^ l * (2 * (m : ℝ) - 1) ^ l / (2 : ℝ) ^ l)) := by ring
        _ = ((Polynomial.derivative^[l] (binomialPoly k)).eval 0 / Nat.factorial l) *
              ((1 - 2 * (m : ℝ)) * c / 2) ^ l := by
            rw [hsign]
            congr 1
            rw [← mul_pow, ← div_pow, ← mul_pow]
            congr 1
            ring
    rw [Finset.sum_congr rfl hterm, binomialPoly_eq_sum_deriv k ((1 - 2 * (m : ℝ)) * c / 2)]
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    have h0_val : (binomialPoly k).eval 0 = 0 := by
      rw [binomialPoly_eval]
      exact Ring.choose_zero_succ ℝ k'
    rw [hrange, Finset.sum_insert h0_not_mem]
    simp [h0_val]

/-- Inner series summation over `k`:
`∑_{k=0}^∞ lieSeriesInnerCoeff c m k * z^{2k} = (1 + z²)^{(1 - 2m) c / 2}` for `|z| < 1`. -/
theorem hasSum_lieSeriesInner (c : ℝ) (m : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ lieSeriesInnerCoeff c m k * z ^ (2 * k))
      ((1 + z ^ 2) ^ ((1 - 2 * (m : ℝ)) * c / 2)) := by
  have hnorm : z ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    have hsq : |z ^ 2| < 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg z]
    exact ENNReal.ofReal_lt_one.mpr hsq
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := (1 - 2 * (m : ℝ)) * c / 2)).hasSum_sub hnorm
  refine hbin.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, sub_zero, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    lieSeriesInnerCoeff_eq_choose, pow_mul]

/-- **Double-series summation for `xHatLie`**:
for `|z| < 1` and `|β² p²| < (1 + z²)^{c₁}`, the iterated series over `m` and `k` converges to
`xHatLie n α β c₁ μ w`. -/
theorem hasSum_xHatLie_doubleSeries {n : ℕ} {α β c₁ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hz : |ypZ n α β w| < 1) (hp : |β ^ 2 * momSq n w| < (1 + ypZ n α β w ^ 2) ^ c₁) :
    HasSum (fun m : ℕ ↦
      ∑' k : ℕ, Ring.choose (1 / 2 : ℝ) m * (-β ^ 2 * momSq n w) ^ m *
        lieSeriesInnerCoeff c₁ m k * ypZ n α β w ^ (2 * k) * w.1 μ)
      (xHatLie n α β c₁ μ w) := by
  set z := ypZ n α β w
  set v := β ^ 2 * momSq n w
  have hzpos : 0 < 1 + z ^ 2 := by positivity
  have hbase_pos : 0 < (1 + z ^ 2) ^ c₁ := Real.rpow_pos_of_pos hzpos c₁
  set q := -v * (1 + z ^ 2) ^ (-c₁)
  have hq_norm : q ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_mul, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hzpos (-c₁)), Real.rpow_neg hzpos.le]
    have hlt : |v| * ((1 + z ^ 2) ^ c₁)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hbase_pos]
      exact hp
    exact ENNReal.ofReal_lt_one.mpr hlt
  have houter := ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum_sub
    hq_norm).mul_right ((1 + z ^ 2) ^ (c₁ / 2) * w.1 μ)
  have hval : (1 + q) ^ (1 / 2 : ℝ) * ((1 + z ^ 2) ^ (c₁ / 2) * w.1 μ) =
      xHatLie n α β c₁ μ w := by
    have h1q : 1 + q = ((1 + z ^ 2) ^ c₁ - v) * (1 + z ^ 2) ^ (-c₁) := by
      rw [Real.rpow_neg hzpos.le]
      have hne : (1 + z ^ 2) ^ c₁ ≠ 0 := hbase_pos.ne'
      simp only [q, Real.rpow_neg hzpos.le]
      field_simp [hne]
      ring
    have hsub_nonneg : 0 ≤ (1 + z ^ 2) ^ c₁ - v := by
      linarith [le_abs_self v]
    rw [h1q, Real.mul_rpow hsub_nonneg (Real.rpow_pos_of_pos hzpos (-c₁)).le,
      ← Real.rpow_mul hzpos.le, mul_assoc (((1 + z ^ 2) ^ c₁ - v) ^ (1 / 2 : ℝ)),
      ← mul_assoc ((1 + z ^ 2) ^ (-c₁ * (1 / 2))), ← Real.rpow_add hzpos,
      show (-c₁ * (1 / 2 : ℝ) + c₁ / 2) = 0 by ring, Real.rpow_zero, one_mul,
      ← Real.sqrt_eq_rpow, xHatLie_def]
  rw [hval] at houter
  refine houter.congr_fun fun m ↦ ?_
  have hinner := ((hasSum_lieSeriesInner c₁ m hz).mul_left
    (Ring.choose (1 / 2 : ℝ) m * (-v) ^ m)).mul_right (w.1 μ)
  simp only [v, ← neg_mul, ← mul_assoc] at hinner
  rw [hinner.tsum_eq]
  simp only [binomialSeries_apply, sub_zero, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hpow_eq : (1 + z ^ 2) ^ ((1 - 2 * (m : ℝ)) * c₁ / 2) =
      ((1 + z ^ 2) ^ (-c₁)) ^ m * (1 + z ^ 2) ^ (c₁ / 2) := by
    rw [← Real.rpow_natCast ((1 + z ^ 2) ^ (-c₁)) m, ← Real.rpow_mul hzpos.le,
      ← Real.rpow_add hzpos]
    congr 1
    ring
  rw [hpow_eq]
  simp only [q, v, z]
  ring

/-- **Double-series summation for `pHatLie`**:
for `|z| < 1` and `|α² x²| < (1 + z²)^{c₂}`, the iterated series over `m` and `k` converges to
`pHatLie n α β c₂ μ w`. -/
theorem hasSum_pHatLie_doubleSeries {n : ℕ} {α β c₂ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hz : |ypZ n α β w| < 1) (hx : |α ^ 2 * posSq n w| < (1 + ypZ n α β w ^ 2) ^ c₂) :
    HasSum (fun m : ℕ ↦
      ∑' k : ℕ, Ring.choose (1 / 2 : ℝ) m * (-α ^ 2 * posSq n w) ^ m *
        lieSeriesInnerCoeff c₂ m k * ypZ n α β w ^ (2 * k) * w.2 μ)
      (pHatLie n α β c₂ μ w) := by
  have hz' : |ypZ n β α (bornExchange n w)| < 1 := by
    rw [ypZ_bornExchange]
    exact hz
  have hp' : |α ^ 2 * momSq n (bornExchange n w)| <
      (1 + ypZ n β α (bornExchange n w) ^ 2) ^ c₂ := by
    rw [momSq_bornExchange, ypZ_bornExchange]
    exact hx
  have h := hasSum_xHatLie_doubleSeries (α := β) (β := α) (c₁ := c₂) μ hz' hp'
  simp only [xHatLie_def, momSq_bornExchange, ypZ_bornExchange] at h
  simp only [bornExchange_def, ← pHatLie_def] at h
  exact h

private lemma iteratedDeriv_ofReal_re_im {u : Set ℂ} (hu : IsOpen u) :
    ∀ (k : ℕ) (φ : ℂ → ℂ), DifferentiableOn ℂ φ u →
      (∀ t : ℝ, (t : ℂ) ∈ u → (φ t).im = 0) →
      ∀ t : ℝ, (t : ℂ) ∈ u →
        (iteratedDeriv k φ t).im = 0 ∧
        (iteratedDeriv k φ t).re = iteratedDeriv k (fun s : ℝ ↦ (φ s).re) t := by
  intro k
  induction k with
  | zero =>
    intro φ _ him t ht
    simp [him t ht]
  | succ k ih =>
    intro φ hφ him t ht
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hder_diff : DifferentiableOn ℂ (deriv φ) u := hφ.deriv hu
    have hder_vals : ∀ s : ℝ, (s : ℂ) ∈ u →
        (deriv φ s).im = 0 ∧
        (deriv φ s).re = deriv (fun x : ℝ ↦ (φ x).re) s := by
      intro s hs
      have hdℂ : HasDerivAt φ (deriv φ s) (s : ℂ) :=
        (hφ.differentiableAt (hu.mem_nhds hs)).hasDerivAt
      have hdℝ : HasDerivAt (fun x : ℝ ↦ φ x) (deriv φ s) s := hdℂ.comp_ofReal
      have hre : HasDerivAt (fun x : ℝ ↦ (φ x).re) (deriv φ s).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdℝ
      have him_der : HasDerivAt (fun x : ℝ ↦ (φ x).im) (deriv φ s).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdℝ
      have huℝ : IsOpen {x : ℝ | (x : ℂ) ∈ u} := hu.preimage Complex.continuous_ofReal
      have hev0 : (fun x : ℝ ↦ (φ x).im) =ᶠ[𝓝 s] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (huℝ.mem_nhds hs) fun x hx ↦ him x hx
      have him0 : (deriv φ s).im = 0 := by
        have h1 : deriv (fun x : ℝ ↦ (φ x).im) s = (deriv φ s).im := him_der.deriv
        rw [hev0.deriv_eq, deriv_const] at h1
        exact h1.symm
      exact ⟨him0, hre.deriv.symm⟩
    have h_ih := ih (deriv φ) hder_diff (fun s hs ↦ (hder_vals s hs).1) t ht
    have huℝ : IsOpen {x : ℝ | (x : ℂ) ∈ u} := hu.preimage Complex.continuous_ofReal
    have hev_re : (fun s : ℝ ↦ (deriv φ s).re) =ᶠ[𝓝 t]
        deriv (fun x : ℝ ↦ (φ x).re) :=
      Filter.eventuallyEq_of_mem (huℝ.mem_nhds ht) fun s hs ↦ (hder_vals s hs).2
    exact ⟨h_ih.1, h_ih.2.trans (hev_re.iteratedDeriv_eq k)⟩

private lemma hasSum_taylor_sqrt_rpow_sub {c v z : ℝ} (hv : |v| < (1 + z ^ 2) ^ (-|c|)) :
    HasSum (fun r : ℕ ↦ c ^ r / (Nat.factorial r : ℝ) *
        iteratedDeriv r (fun t : ℝ ↦ √((1 + z ^ 2) ^ t - v)) 0)
      (√((1 + z ^ 2) ^ c - v)) := by
  set a : ℝ := 1 + z ^ 2
  have ha_ge : 1 ≤ a := by linarith [sq_nonneg z]
  have ha_pos : 0 < a := by positivity
  set L : ℝ := Real.log a
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ha_ge
  have hcont : ContinuousAt (fun R : ℝ ↦ a ^ (-R)) |c| :=
    continuousAt_const.rpow continuousAt_id.neg (Or.inl ha_pos.ne')
  obtain ⟨R, hR_gt, hvR⟩ : ∃ R : ℝ, |c| < R ∧ |v| < a ^ (-R) := by
    have hev : ∀ᶠ R : ℝ in 𝓝 |c|, |v| < a ^ (-R) :=
      hcont.eventually (isOpen_Ioi.mem_nhds hv)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨|c| + δ / 2, by linarith, hball ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg c) hR_gt
  let Rnn : NNReal := ⟨R, hR_pos.le⟩
  have hRnn_pos : 0 < Rnn := hR_pos
  let g : ℂ → ℂ := fun w ↦
    Complex.exp ((w / 2) * (L : ℂ)) *
      (1 - (v : ℂ) * Complex.exp (-w * (L : ℂ))) ^ (1 / 2 : ℂ)
  have hslit : ∀ w ∈ Metric.closedBall (0 : ℂ) (Rnn : ℝ),
      (1 - (v : ℂ) * Complex.exp (-w * (L : ℂ))) ∈ Complex.slitPlane := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hre_bound : (-w * (L : ℂ)).re ≤ R * L := by
      have hre : (-w * (L : ℂ)).re = -w.re * L := by simp
      have hwre : -w.re ≤ R := by
        calc -w.re ≤ |w.re| := neg_le_abs w.re
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
          _ ≤ R := hw
      rw [hre]
      exact mul_le_mul_of_nonneg_right hwre hL_nonneg
    have hnorm_prod : ‖(v : ℂ) * Complex.exp (-w * (L : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hexp_le : Real.exp ((-w * (L : ℂ)).re) ≤ Real.exp (R * L) :=
        Real.exp_le_exp.mpr hre_bound
      have hexp_eq : Real.exp (R * L) = (a ^ (-R))⁻¹ := by
        have h1 : Real.exp (-(R * L)) = a ^ (-R) := by
          rw [show -(R * L) = Real.log a * (-R) by dsimp [L]; ring,
            ← Real.rpow_def_of_pos ha_pos]
        rw [Real.exp_neg] at h1
        rw [← h1, inv_inv]
      have hle : |v| * Real.exp ((-w * (L : ℂ)).re) ≤ |v| * (a ^ (-R))⁻¹ := by
        rw [← hexp_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg v)
      have haR_pos : 0 < a ^ (-R) := Real.rpow_pos_of_pos ha_pos (-R)
      have hlt1 : |v| * (a ^ (-R))⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one haR_pos]
        exact hvR
      exact lt_of_le_of_lt hle hlt1
    rw [Complex.mem_slitPlane_iff]
    left
    have hre_sub : 1 - ‖(v : ℂ) * Complex.exp (-w * (L : ℂ))‖ ≤
        (1 - (v : ℂ) * Complex.exp (-w * (L : ℂ))).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm ((v : ℂ) * Complex.exp (-w * (L : ℂ)))]
    linarith
  have hg_diff_closed : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (Rnn : ℝ)) := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.exp ((x / 2) * (L : ℂ))) w :=
      ((differentiableAt_id.div_const 2).mul_const (L : ℂ)).cexp
    have h2 : DifferentiableAt ℂ
        (fun x : ℂ ↦ (1 - (v : ℂ) * Complex.exp (-x * (L : ℂ))) ^ (1 / 2 : ℂ)) w := by
      have hin : DifferentiableAt ℂ
          (fun x : ℂ ↦ 1 - (v : ℂ) * Complex.exp (-x * (L : ℂ))) w :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul
            ((differentiableAt_id.neg.mul_const (L : ℂ)).cexp))
      exact hin.cpow (differentiableAt_const _) (hslit w hw)
    exact (h1.mul h2).differentiableWithinAt
  have hg_diff_open : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) :=
    hg_diff_closed.mono Metric.ball_subset_closedBall
  have hg_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) R →
      g (t : ℂ) = (√(a ^ t - v) : ℂ) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at ht
    have ha_t_ge : a ^ (-R) ≤ a ^ t :=
      Real.rpow_le_rpow_of_exponent_le ha_ge (by linarith [neg_le_of_abs_le ht.le])
    have h1_sub_pos : 0 < 1 - v * Real.exp (-t * L) := by
      have hexp_eq : Real.exp (-t * L) = (a ^ t)⁻¹ := by
        rw [show -t * L = Real.log a * (-t) by dsimp [L]; ring,
          ← Real.rpow_def_of_pos ha_pos, Real.rpow_neg ha_pos.le]
      have hv_lt : |v| < a ^ t := lt_of_lt_of_le hvR ha_t_ge
      have hvt : |v * (a ^ t)⁻¹| < 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ha_pos t)),
          ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos ha_pos t)]
        exact hv_lt
      rw [hexp_eq]
      linarith [le_abs_self (v * (a ^ t)⁻¹)]
    have hsqrt_eq : Real.exp (t / 2 * L) * (1 - v * Real.exp (-t * L)) ^ (1 / 2 : ℝ) =
        √(a ^ t - v) := by
      have hexp1 : Real.exp (t / 2 * L) = (a ^ t) ^ (1 / 2 : ℝ) := by
        rw [show t / 2 * L = Real.log a * (t * (1 / 2 : ℝ)) by dsimp [L]; ring,
          ← Real.rpow_def_of_pos ha_pos, Real.rpow_mul ha_pos.le]
      have hexp2 : Real.exp (-t * L) = a ^ (-t) := by
        rw [show -t * L = Real.log a * (-t) by dsimp [L]; ring, ← Real.rpow_def_of_pos ha_pos]
      rw [hexp2] at h1_sub_pos
      rw [hexp1, hexp2, ← Real.mul_rpow (Real.rpow_pos_of_pos ha_pos t).le h1_sub_pos.le,
        mul_sub, mul_one, mul_left_comm, ← Real.rpow_add ha_pos, add_neg_cancel,
        Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow]
    dsimp only [g]
    have hcast1 : Complex.exp (((t : ℂ) / 2) * (L : ℂ)) = (Real.exp (t / 2 * L) : ℂ) := by
      rw [show ((t : ℂ) / 2) * (L : ℂ) = ((t / 2 * L : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp]
    have hcast2 : (1 - (v : ℂ) * Complex.exp (-(t : ℂ) * (L : ℂ))) =
        ((1 - v * Real.exp (-t * L) : ℝ) : ℂ) := by
      rw [show -(t : ℂ) * (L : ℂ) = ((-t * L : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
      push_cast
      rfl
    have hcast3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast1, hcast2, hcast3, ← Complex.ofReal_cpow h1_sub_pos.le, ← Complex.ofReal_mul,
      hsqrt_eq]
  have hfps := hg_diff_closed.hasFPowerSeriesOnBall hRnn_pos
  have hc_eball : (c : ℂ) ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      show (Rnn : ENNReal) = ENNReal.ofReal R from (ENNReal.ofReal_eq_coe_nnreal hR_pos.le).symm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR_gt
  have hsumℂ := hfps.hasSum_iteratedFDeriv hc_eball
  rw [zero_add] at hsumℂ
  have hc_ball : (c : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hR_gt
  have hsumℝ := Complex.reCLM.hasSum hsumℂ
  rw [hg_real c hc_ball, Complex.reCLM_apply, Complex.ofReal_re] at hsumℝ
  refine hsumℝ.congr_fun fun r ↦ ?_
  have hev_sqrt : (fun t : ℝ ↦ √(a ^ t - v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ (g (t : ℂ)).re) := by
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | (t : ℂ) ∈ Metric.ball (0 : ℂ) R} := by
      simpa [Metric.mem_ball] using hR_pos
    have hopenℝ : IsOpen {t : ℝ | (t : ℂ) ∈ Metric.ball (0 : ℂ) R} :=
      Metric.isOpen_ball.preimage Complex.continuous_ofReal
    filter_upwards [hopenℝ.mem_nhds h0_mem] with t ht
    rw [hg_real t ht, Complex.ofReal_re]
  have hg_re_0 := iteratedDeriv_ofReal_re_im Metric.isOpen_ball r g hg_diff_open
    (fun t ht ↦ by rw [hg_real t ht, Complex.ofReal_im]) 0 (by simpa using hR_pos)
  rw [Complex.ofReal_zero] at hg_re_0
  have hcast : ((iteratedFDeriv ℂ r g 0 fun _ ↦ (c : ℂ)) : ℂ) =
      (c : ℂ) ^ r * iteratedDeriv r g 0 := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsmul : ((r.factorial : ℂ)⁻¹ • ((c : ℂ) ^ r * iteratedDeriv r g 0)) =
      (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((c : ℂ) ^ r * iteratedDeriv r g 0) := by
    rw [smul_eq_mul]
    push_cast
    rfl
  have hinv_re : ((((Nat.factorial r : ℝ)⁻¹ : ℝ) : ℂ) *
      ((c : ℂ) ^ r * iteratedDeriv r g 0)).re =
      (Nat.factorial r : ℝ)⁻¹ * ((c : ℂ) ^ r * iteratedDeriv r g 0).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcpow_re : ((c : ℂ) ^ r).re = c ^ r := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hcpow_im : ((c : ℂ) ^ r).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [Complex.reCLM_apply, hcast, hsmul, hinv_re, Complex.mul_re, hcpow_re, hcpow_im,
    zero_mul, sub_zero, hg_re_0.2, ← hev_sqrt.iteratedDeriv_eq r]
  ring

/-- **Convergent exponential Lie-series expansion for `xHatLie`**:
for `|β² p²| < (1 + z²)^{-|c₁|}`, the Lie series
`∑_{r=0}^∞ (c₁^r / r!) (L_G^r xHat^(0)_μ)(w)` converges to `xHatLie n α β c₁ μ w`. -/
theorem hasSum_xHatLie_expSeries {n : ℕ} {α β c₁ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hw : |β ^ 2 * momSq n w| < (1 + ypZ n α β w ^ 2) ^ (-|c₁|)) :
    HasSum (fun r : ℕ ↦ c₁ ^ r / (Nat.factorial r : ℝ) *
      (lieDerivAt n (lieGenerator n α β))^[r] (xHatZero n β μ) w)
      (xHatLie n α β c₁ μ w) := by
  have hz_ge : 1 ≤ 1 + ypZ n α β w ^ 2 := by linarith [sq_nonneg (ypZ n α β w)]
  have hpow_le1 : (1 + ypZ n α β w ^ 2) ^ (-|c₁|) ≤ 1 := by
    calc (1 + ypZ n α β w ^ 2) ^ (-|c₁|)
        ≤ (1 + ypZ n α β w ^ 2) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz_ge (neg_nonpos.mpr (abs_nonneg c₁))
      _ = 1 := Real.rpow_zero _
  have hmom_lt : β ^ 2 * momSq n w < 1 :=
    lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hw hpow_le1)
  have hsum := (hasSum_taylor_sqrt_rpow_sub hw).mul_right (w.1 μ)
  rw [← xHatLie_def] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  rw [iterated_lieDerivAt_xHatZero_eq_iteratedDeriv μ r hmom_lt]
  have hflow_eq : (fun c ↦ xHatLie n α β c μ w) =
      fun c ↦ √((1 + ypZ n α β w ^ 2) ^ c - β ^ 2 * momSq n w) * w.1 μ := rfl
  rw [hflow_eq, iteratedDeriv_mul_const_field]
  ring

/-- **Convergent exponential Lie-series expansion for `pHatLie`**:
for `|α² x²| < (1 + z²)^{-|c₂|}`, the Lie series
`∑_{r=0}^∞ ((-c₂)^r / r!) (L_G^r pHat^(0)_μ)(w) = ∑_{r=0}^∞ (c₂^r / r!) ((-L_G)^r pHat^(0)_μ)(w)`
converges to `pHatLie n α β c₂ μ w`. -/
theorem hasSum_pHatLie_expSeries {n : ℕ} {α β c₂ : ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hw : |α ^ 2 * posSq n w| < (1 + ypZ n α β w ^ 2) ^ (-|c₂|)) :
    HasSum (fun r : ℕ ↦ c₂ ^ r / (Nat.factorial r : ℝ) *
      (fun F w' ↦ -lieDerivAt n (lieGenerator n α β) F w')^[r] (pHatZero n α μ) w)
      (pHatLie n α β c₂ μ w) := by
  have hz_ge : 1 ≤ 1 + ypZ n α β w ^ 2 := by linarith [sq_nonneg (ypZ n α β w)]
  have hpow_le1 : (1 + ypZ n α β w ^ 2) ^ (-|c₂|) ≤ 1 := by
    calc (1 + ypZ n α β w ^ 2) ^ (-|c₂|)
        ≤ (1 + ypZ n α β w ^ 2) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz_ge (neg_nonpos.mpr (abs_nonneg c₂))
      _ = 1 := Real.rpow_zero _
  have hpos_lt : α ^ 2 * posSq n w < 1 :=
    lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hw hpow_le1)
  have hsum := (hasSum_taylor_sqrt_rpow_sub hw).mul_right (w.2 μ)
  rw [← pHatLie_def] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  rw [iterated_neg_lieDerivAt_pHatZero_eq_iteratedDeriv μ r hpos_lt]
  have hflow_eq : (fun c ↦ pHatLie n α β c μ w) =
      fun c ↦ √((1 + ypZ n α β w ^ 2) ^ c - α ^ 2 * posSq n w) * w.2 μ := rfl
  rw [hflow_eq, iteratedDeriv_mul_const_field]
  ring

end LieSeriesExpansionAndTaylor

end Papers.arxiv_2307_09828
