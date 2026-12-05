/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lorenzi, Fiona R. Macfarlane, Kevin
   J. Painter, "Derivation and travelling wave analysis of phenotype-structured haptotaxis
   models of cancer invasion", arXiv:2310.19933, https://arxiv.org/abs/2310.19933, DOI:
   https://doi.org/10.1017/S0956792524000056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19933.AsymptoticWKB

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Monotone

/-!
# Travelling-Wave Reduction, Invading Front Edge, and Source-Errata Analysis

Formalizes Section 4.3 of T. Lorenzi, F. R. Macfarlane, and K. J. Painter, *Derivation and
travelling wave analysis of phenotype-structured haptotaxis models of cancer invasion*
(`arXiv:2310.19933v2`), together with Section 5.1.1 quadratic invading-front and counterexample
witnesses, under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2310_19933`)

* Coordinate, lifts, and MDE/ECM profiles: `travellingWaveCoord`,
  `deriv_travellingWaveCoord_time`, `deriv_travellingWaveCoord_space`, `twField2D`,
  `deriv_twField2D_time`, `deriv_twField2D_space`, `twField3D`, `twLeadingOrderMde`,
  `twLeadingOrderEcm`, `leadingOrderMde_twField2D`, `leadingOrderEcm_twField2D`.
* Hamilton–Jacobi equivalence and dominant-phenotype ODEs: `IsTravellingWaveHJSolution`,
  `isLeadingOrderHJSolution_twField_iff`, `tw_density_eq_rhoMax_mul_shape`,
  `tw_dominantPhenotype_ode_with_ecm`, `support_twLeadingOrderMde`,
  `deriv_twLeadingOrderEcm_eq_zero_on_support`, `tw_dominantPhenotype_ode`,
  `tw_dominantPhenotype_ode_unscaled_counterexample`.
* Rear limit, monotonicity, front edge, and quadratic witnesses:
  `tendsto_twDensity_atBot_rhoMax`, `tw_yBar_deriv_pos_and_rho_deriv_neg`,
  `tw_stationary_bulk_counterexample`, `tw_strictMono_infinite_support_counterexample`,
  `tw_unique_front_edge_and_profiles`, `exists_quadratic_invading_travelling_wave_witness`.

## Formalization Notes

In `arXiv:2310.19933v2` (Section 4.3, lines 429, 434, 450–460), `\eqref{eq:TWbaryori}` and
`\eqref{eq:TWbary}` omit the factor `α` (`tw_dominantPhenotype_ode_unscaled_counterexample`), while
`\eqref{eq:TWbaryincrhodec}` and `\eqref{eq:lotMETWred}` omit `0 < yBar` on `Supp(ρ)` and uniform
non-degeneracy ahead of the bulk (`tw_stationary_bulk_counterexample`,
`tw_strictMono_infinite_support_counterexample`).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2310_19933

/-! ### 1. Travelling-Wave Coordinate, Lifts, and Leading-Order Profiles -/

/-- Travelling-wave moving-frame coordinate `z = x - c * t` for wave speed `c`. -/
def travellingWaveCoord (c t x : ℝ) : ℝ := x - c * t

/-- Definitional unfolding of `travellingWaveCoord`. -/
theorem travellingWaveCoord_def (c : ℝ) : travellingWaveCoord c = fun t x ↦ x - c * t := by rfl

/-- Pointwise evaluation formula for `travellingWaveCoord`. -/
@[simp, grind =]
theorem travellingWaveCoord_apply (c t x : ℝ) : travellingWaveCoord c t x = x - c * t := by rfl

private theorem hasDerivAt_travellingWaveCoord_time (c t x : ℝ) :
    HasDerivAt (fun s ↦ travellingWaveCoord c s x) (-c) t :=
  ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private theorem hasDerivAt_travellingWaveCoord_space (c t x : ℝ) :
    HasDerivAt (travellingWaveCoord c t) 1 x :=
  ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).congr_deriv (by ring)

/-- Time derivative of `travellingWaveCoord`: `∂_t (x - c * t) = -c`. -/
theorem deriv_travellingWaveCoord_time (c t x : ℝ) :
    deriv (fun s ↦ travellingWaveCoord c s x) t = -c :=
  (hasDerivAt_travellingWaveCoord_time c t x).deriv

/-- Spatial derivative of `travellingWaveCoord`: `∂_x (x - c * t) = 1`. -/
theorem deriv_travellingWaveCoord_space (c t x : ℝ) : deriv (travellingWaveCoord c t) x = 1 :=
  (hasDerivAt_travellingWaveCoord_space c t x).deriv

/-- Space–time travelling-wave lift `(t, x) ↦ F(x - c * t)` of a one-variable profile `F`. -/
def twField2D (c : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ := F (travellingWaveCoord c t x)

/-- Definitional unfolding of `twField2D`. -/
theorem twField2D_def (c : ℝ) (F : ℝ → ℝ) :
    twField2D c F = fun t x ↦ F (travellingWaveCoord c t x) := by rfl

/-- Pointwise evaluation formula for `twField2D`. -/
@[simp, grind =]
theorem twField2D_apply (c : ℝ) (F : ℝ → ℝ) (t x : ℝ) :
    twField2D c F t x = F (travellingWaveCoord c t x) := by rfl

private theorem differentiableAt_twField2D_time {c : ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (travellingWaveCoord c t x)) :
    DifferentiableAt ℝ (fun s ↦ twField2D c F s x) t := by
  change DifferentiableAt ℝ (F ∘ fun s ↦ travellingWaveCoord c s x) t
  exact (hF.hasDerivAt.comp t (hasDerivAt_travellingWaveCoord_time c t x)).differentiableAt

private theorem differentiableAt_twField2D_space {c : ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (travellingWaveCoord c t x)) :
    DifferentiableAt ℝ (twField2D c F t) x := by
  change DifferentiableAt ℝ (F ∘ travellingWaveCoord c t) x
  exact (hF.hasDerivAt.comp x (hasDerivAt_travellingWaveCoord_space c t x)).differentiableAt

/-- Chain-rule time derivative of a travelling-wave lift `twField2D c F`. -/
theorem deriv_twField2D_time {c : ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (travellingWaveCoord c t x)) :
    deriv (fun s ↦ twField2D c F s x) t = -c * deriv F (travellingWaveCoord c t x) := by
  have hd : HasDerivAt (fun s ↦ twField2D c F s x)
      (deriv F (travellingWaveCoord c t x) * (-c)) t :=
    hF.hasDerivAt.comp t (hasDerivAt_travellingWaveCoord_time c t x)
  rw [hd.deriv, mul_comm]

/-- Chain-rule spatial derivative of a travelling-wave lift `twField2D c F`. -/
theorem deriv_twField2D_space {c : ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (travellingWaveCoord c t x)) :
    deriv (twField2D c F t) x = deriv F (travellingWaveCoord c t x) := by
  have hd : HasDerivAt (twField2D c F t) (deriv F (travellingWaveCoord c t x) * 1) x :=
    hF.hasDerivAt.comp x (hasDerivAt_travellingWaveCoord_space c t x)
  rw [hd.deriv, mul_one]

/-- Space–time–phenotype travelling-wave lift `(t, x, y) ↦ U(x - c * t, y)` of a profile `U`. -/
def twField3D (c : ℝ) (U : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ := U (travellingWaveCoord c t x) y

/-- Definitional unfolding of `twField3D`. -/
theorem twField3D_def (c : ℝ) (U : ℝ → ℝ → ℝ) :
    twField3D c U = fun t x y ↦ U (travellingWaveCoord c t x) y := by rfl

/-- Pointwise evaluation formula for `twField3D`. -/
@[simp, grind =]
theorem twField3D_apply (c : ℝ) (U : ℝ → ℝ → ℝ) (t x y : ℝ) :
    twField3D c U t x y = U (travellingWaveCoord c t x) y := by rfl

private theorem twField3D_eq_twField2D (c : ℝ) (U : ℝ → ℝ → ℝ) :
    twField3D c U = fun t x y ↦ twField2D c (fun w ↦ U w y) t x := rfl

/-- Leading-order MDE travelling-wave profile `M(z) = (p(yBar(z)) / κ_M) * ρ(z)`. -/
def twLeadingOrderMde (κ_M : ℝ) (p yBarP ρP : ℝ → ℝ) (z : ℝ) : ℝ := (p (yBarP z) / κ_M) * ρP z

/-- Definitional unfolding of `twLeadingOrderMde`. -/
theorem twLeadingOrderMde_def (κ_M : ℝ) (p yBarP ρP : ℝ → ℝ) :
    twLeadingOrderMde κ_M p yBarP ρP = fun z ↦ (p (yBarP z) / κ_M) * ρP z := by rfl

/-- Pointwise evaluation formula for `twLeadingOrderMde`. -/
@[simp, grind =]
theorem twLeadingOrderMde_apply (κ_M : ℝ) (p yBarP ρP : ℝ → ℝ) (z : ℝ) :
    twLeadingOrderMde κ_M p yBarP ρP z = (p (yBarP z) / κ_M) * ρP z := by rfl

/-- Leading-order ECM travelling-wave profile `E(z) = EMax * (1 - 1_{Supp(M)}(z))`. -/
def twLeadingOrderEcm (EMax : ℝ) (MP : ℝ → ℝ) (z : ℝ) : ℝ :=
  EMax * (1 - (Function.support MP).indicator 1 z)

/-- Definitional unfolding of `twLeadingOrderEcm`. -/
theorem twLeadingOrderEcm_def (EMax : ℝ) (MP : ℝ → ℝ) :
    twLeadingOrderEcm EMax MP = fun z ↦ EMax * (1 - (Function.support MP).indicator 1 z) := by rfl

/-- Pointwise evaluation formula for `twLeadingOrderEcm`. -/
@[simp, grind =]
theorem twLeadingOrderEcm_apply (EMax : ℝ) (MP : ℝ → ℝ) (z : ℝ) :
    twLeadingOrderEcm EMax MP z = EMax * (1 - (Function.support MP).indicator 1 z) := by rfl

/-- Compatibility of `leadingOrderMde` with `twField2D` and `twLeadingOrderMde`. -/
theorem leadingOrderMde_twField2D (c κ_M : ℝ) (p yBarP ρP : ℝ → ℝ) :
    leadingOrderMde κ_M p (twField2D c yBarP) (twField2D c ρP) =
      twField2D c (twLeadingOrderMde κ_M p yBarP ρP) := by
  ext t x; simp [leadingOrderMde_apply, twField2D_apply, twLeadingOrderMde_apply]

/-- Compatibility of `leadingOrderEcm` with `twField2D` and `twLeadingOrderEcm`. -/
theorem leadingOrderEcm_twField2D (c EMax : ℝ) (MP : ℝ → ℝ) :
    leadingOrderEcm EMax (twField2D c MP) = twField2D c (twLeadingOrderEcm EMax MP) := by
  ext t x; rw [leadingOrderEcm_apply, twField2D_apply, twLeadingOrderEcm_apply]
  by_cases hx : MP (x - c * t) = 0 <;> simp [Set.indicator, Function.mem_support, hx]

/-! ### 2. Travelling-Wave Hamilton–Jacobi Reduction and Dominant-Phenotype ODEs -/

/-- Travelling-wave Hamilton–Jacobi profile predicate on `Supp(ρP) × (0, Y)` for `0 < c`. -/
def IsTravellingWaveHJSolution (Y c : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρP EP : ℝ → ℝ)
    (U : ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧ 0 < c ∧ ∀ z ∈ Function.support ρP, ∀ y ∈ Set.Ioo 0 Y,
    DifferentiableAt ℝ EP z ∧ DifferentiableAt ℝ (fun w ↦ U w y) z ∧ DifferentiableAt ℝ (U z) y ∧
    -c * deriv (fun w ↦ U w y) z + μ y * deriv EP z * deriv (fun w ↦ U w y) z =
      R y (ρP z) + deriv (fun w ↦ U w y) z ^ 2 + deriv (U z) y ^ 2

/-- Definitional unfolding of `IsTravellingWaveHJSolution`. -/
theorem isTravellingWaveHJSolution_def (Y c : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρP EP : ℝ → ℝ)
    (U : ℝ → ℝ → ℝ) : IsTravellingWaveHJSolution Y c μ R ρP EP U ↔
      0 < Y ∧ 0 < c ∧ ∀ z ∈ Function.support ρP, ∀ y ∈ Set.Ioo 0 Y,
        DifferentiableAt ℝ EP z ∧ DifferentiableAt ℝ (fun w ↦ U w y) z ∧
        DifferentiableAt ℝ (U z) y ∧
        -c * deriv (fun w ↦ U w y) z + μ y * deriv EP z * deriv (fun w ↦ U w y) z =
          R y (ρP z) + deriv (fun w ↦ U w y) z ^ 2 + deriv (U z) y ^ 2 := by rfl

/-- Characterization of `IsTravellingWaveHJSolution` for simplification and grinding. -/
@[simp, grind =]
theorem isTravellingWaveHJSolution_iff (Y c : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρP EP : ℝ → ℝ)
    (U : ℝ → ℝ → ℝ) : IsTravellingWaveHJSolution Y c μ R ρP EP U ↔
      0 < Y ∧ 0 < c ∧ ∀ z ∈ Function.support ρP, ∀ y ∈ Set.Ioo 0 Y,
        DifferentiableAt ℝ EP z ∧ DifferentiableAt ℝ (fun w ↦ U w y) z ∧
        DifferentiableAt ℝ (U z) y ∧
        -c * deriv (fun w ↦ U w y) z + μ y * deriv EP z * deriv (fun w ↦ U w y) z =
          R y (ρP z) + deriv (fun w ↦ U w y) z ^ 2 + deriv (U z) y ^ 2 := by rfl

private theorem travellingWaveCoord_one_add (c z : ℝ) : travellingWaveCoord c 1 (z + c) = z := by
  rw [travellingWaveCoord_apply]; ring

private theorem mem_support_twField2D_one_add {c z : ℝ} {F : ℝ → ℝ}
    (hz : z ∈ Function.support F) : z + c ∈ Function.support (twField2D c F 1) := by
  simpa [Function.mem_support] using hz

/-- Equivalence between `IsLeadingOrderHJSolution` on travelling-wave lifts and
`IsTravellingWaveHJSolution` for `0 < c`. -/
theorem isLeadingOrderHJSolution_twField_iff {Y c : ℝ} {μ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {ρP EP : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hc : 0 < c) :
    IsLeadingOrderHJSolution Y μ R (twField2D c ρP) (twField2D c EP) (twField3D c U) ↔
      IsTravellingWaveHJSolution Y c μ R ρP EP U := by
  rw [isLeadingOrderHJSolution_iff, isTravellingWaveHJSolution_iff]
  constructor
  · rintro ⟨hY, hsol⟩; refine ⟨hY, hc, fun z hz y hy ↦ ?_⟩
    obtain ⟨_, hEx, hux, huy, hpde⟩ := hsol 1 one_pos (z + c)
      (mem_support_twField2D_one_add hz) y hy
    have hEP : DifferentiableAt ℝ EP z :=
      (hEx.comp z (differentiableAt_id.add (differentiableAt_const c))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [Function.comp_apply])
    have hUz : DifferentiableAt ℝ (fun w ↦ U w y) z :=
      (hux.comp z (differentiableAt_id.add (differentiableAt_const c))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [Function.comp_apply])
    have hEP_at : DifferentiableAt ℝ EP (travellingWaveCoord c 1 (z + c)) :=
      (travellingWaveCoord_one_add c z).symm ▸ hEP
    have hUz_at : DifferentiableAt ℝ (fun w ↦ U w y) (travellingWaveCoord c 1 (z + c)) :=
      (travellingWaveCoord_one_add c z).symm ▸ hUz
    rw [twField3D_eq_twField2D, deriv_twField2D_time (F := fun w ↦ U w y) hUz_at,
      deriv_twField2D_space hEP_at, deriv_twField2D_space (F := fun w ↦ U w y) hUz_at] at hpde
    simp only [twField2D_apply, travellingWaveCoord_one_add] at hpde
    exact ⟨hEP, hUz, by simpa [twField3D_def, travellingWaveCoord_one_add] using huy, hpde⟩
  · rintro ⟨hY, _, hsol⟩; refine ⟨hY, fun t _ x hx y hy ↦ ?_⟩
    obtain ⟨hEP, hUz, hUy, hpde⟩ := hsol (travellingWaveCoord c t x)
      (by simpa [Function.mem_support] using hx) y hy
    refine ⟨differentiableAt_twField2D_time (F := fun w ↦ U w y) hUz,
      differentiableAt_twField2D_space hEP,
      differentiableAt_twField2D_space (F := fun w ↦ U w y) hUz, hUy, ?_⟩
    rw [twField3D_eq_twField2D, deriv_twField2D_time (F := fun w ↦ U w y) hUz,
      deriv_twField2D_space hEP, deriv_twField2D_space (F := fun w ↦ U w y) hUz]
    simpa [twField2D_apply, twField3D_def] using hpde

/-- Travelling-wave density–phenotype relation `ρP(z) = ρMax * r(yBarP(z))` on `Supp(ρP)` at an
interior dominant phenotype `yBarP(z) ∈ (0, Y)`. -/
theorem tw_density_eq_rhoMax_mul_shape {Y c α ρMax : ℝ} {μ r ρP EP yBarP : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} {z : ℝ} (hα : 0 < α) (hρMax : 0 < ρMax)
    (hHJ : IsTravellingWaveHJSolution Y c μ (phenotypeGrowthRate α ρMax r) ρP EP U)
    (hz : z ∈ Function.support ρP) (hyBar : yBarP z ∈ Set.Ioo 0 Y)
    (hUz : deriv (fun w ↦ U w (yBarP z)) z = 0) (hUy : deriv (U z) (yBarP z) = 0) :
    ρP z = ρMax * r (yBarP z) := by
  have hc : 0 < c := ((isTravellingWaveHJSolution_iff _ _ _ _ _ _ _).mp hHJ).2.1
  have hUz_diff : DifferentiableAt ℝ (fun w ↦ U w (yBarP z))
      (travellingWaveCoord c 1 (z + c)) := (travellingWaveCoord_one_add c z).symm ▸
    (((isTravellingWaveHJSolution_iff _ _ _ _ _ _ _).mp hHJ).2.2 z hz (yBarP z) hyBar).2.1
  have hut : deriv (fun s ↦ twField3D c U s (z + c) (twField2D c yBarP 1 (z + c))) 1 = 0 := by
    rw [twField3D_eq_twField2D, twField2D_apply c yBarP, travellingWaveCoord_one_add,
      deriv_twField2D_time (F := fun w ↦ U w (yBarP z)) hUz_diff,
      travellingWaveCoord_one_add, hUz, mul_zero]
  have hux : deriv (fun w ↦ twField3D c U 1 w (twField2D c yBarP 1 (z + c))) (z + c) = 0 := by
    rw [twField3D_eq_twField2D, twField2D_apply c yBarP, travellingWaveCoord_one_add,
      deriv_twField2D_space (F := fun w ↦ U w (yBarP z)) hUz_diff,
      travellingWaveCoord_one_add, hUz]
  simpa [travellingWaveCoord_one_add] using density_eq_rhoMax_mul_shape_at_yBar hα hρMax
    ((isLeadingOrderHJSolution_twField_iff hc).mpr hHJ) one_pos (mem_support_twField2D_one_add hz)
    (by simpa [travellingWaveCoord_one_add] using hyBar) hut hux
    (by simpa [twField3D_def, travellingWaveCoord_one_add] using hUy)

/-- Repaired travelling-wave dominant-phenotype ODE retaining the ECM gradient and `α`:
`(c - μ(yBarP(z)) * EP'(z)) * yBarP'(z) = α * r'(yBarP(z)) / ∂^2_{yy} U(z, yBarP(z))`. -/
theorem tw_dominantPhenotype_ode_with_ecm {Y c α ρMax : ℝ} {μ r ρP EP yBarP : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} {z : ℝ}
    (hHJ : IsTravellingWaveHJSolution Y c μ (phenotypeGrowthRate α ρMax r) ρP EP U)
    (hz : z ∈ Function.support ρP) (hyBar : yBarP z ∈ Set.Ioo 0 Y)
    (hμ : DifferentiableAt ℝ μ (yBarP z)) (hr : DifferentiableAt ℝ r (yBarP z))
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (z, yBarP z))
    (hyBar_diff : DifferentiableAt ℝ yBarP z) (hU_zero : ∀ᶠ w in 𝓝 z, U w (yBarP w) = 0)
    (hUy_zero : ∀ᶠ w in 𝓝 z, deriv (U w) (yBarP w) = 0)
    (hconc : deriv (deriv (U z)) (yBarP z) < 0) :
    (c - μ (yBarP z) * deriv EP z) * deriv yBarP z =
      α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z) := by
  have hc : 0 < c := ((isTravellingWaveHJSolution_iff _ _ _ _ _ _ _).mp hHJ).2.1
  have hEP_diff : DifferentiableAt ℝ EP (travellingWaveCoord c 1 (z + c)) :=
    (travellingWaveCoord_one_add c z).symm ▸
      (((isTravellingWaveHJSolution_iff _ _ _ _ _ _ _).mp hHJ).2.2 z hz (yBarP z) hyBar).1
  have hyBar_at : DifferentiableAt ℝ yBarP (travellingWaveCoord c 1 (z + c)) :=
    (travellingWaveCoord_one_add c z).symm ▸ hyBar_diff
  have hu_ty : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ twField3D c U p.1 (z + c) p.2)
      (1, twField2D c yBarP 1 (z + c)) := by
    have hU' : ContDiffAt ℝ 2 (Function.uncurry U)
        ((fun p : ℝ × ℝ ↦ (travellingWaveCoord c p.1 (z + c), p.2))
          (1, twField2D c yBarP 1 (z + c))) := by simpa [travellingWaveCoord_one_add] using hU
    have hg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (travellingWaveCoord c p.1 (z + c), p.2)) :=
      (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    exact hU'.comp (1, twField2D c yBarP 1 (z + c)) hg.contDiffAt
  have hu_xy : ContDiffAt ℝ 2 (Function.uncurry (twField3D c U 1))
      (z + c, twField2D c yBarP 1 (z + c)) := by
    have hU' : ContDiffAt ℝ 2 (Function.uncurry U)
        ((fun p : ℝ × ℝ ↦ (travellingWaveCoord c 1 p.1, p.2))
          (z + c, twField2D c yBarP 1 (z + c))) := by simpa [travellingWaveCoord_one_add] using hU
    have hg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (travellingWaveCoord c 1 p.1, p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    exact hU'.comp (z + c, twField2D c yBarP 1 (z + c)) hg.contDiffAt
  have hU_zero' : ∀ᶠ w in 𝓝 (travellingWaveCoord c 1 (z + c)), U w (yBarP w) = 0 :=
    (travellingWaveCoord_one_add c z).symm ▸ hU_zero
  have hUy_zero' : ∀ᶠ w in 𝓝 (travellingWaveCoord c 1 (z + c)), deriv (U w) (yBarP w) = 0 :=
    (travellingWaveCoord_one_add c z).symm ▸ hUy_zero
  have htr := dominantPhenotype_transport_eq ((isLeadingOrderHJSolution_twField_iff hc).mpr hHJ)
    one_pos (mem_support_twField2D_one_add hz)
    (by simpa [travellingWaveCoord_one_add] using hyBar)
    (by simpa [travellingWaveCoord_one_add] using hμ)
    (by simpa [travellingWaveCoord_one_add] using hr) hu_ty hu_xy
    (differentiableAt_twField2D_time hyBar_at) (differentiableAt_twField2D_space hyBar_at)
    ((hasDerivAt_travellingWaveCoord_space c 1 (z + c)).continuousAt.eventually hU_zero')
    ((hasDerivAt_travellingWaveCoord_time c 1 (z + c)).continuousAt.eventually hUy_zero')
    ((hasDerivAt_travellingWaveCoord_space c 1 (z + c)).continuousAt.eventually hUy_zero')
    (by simpa [twField3D_def, travellingWaveCoord_one_add] using hconc)
  rw [deriv_twField2D_time hyBar_at, deriv_twField2D_space hEP_diff,
    deriv_twField2D_space hyBar_at] at htr
  simp only [twField2D_apply, twField3D_def, travellingWaveCoord_one_add, div_neg] at htr
  linarith

/-- Equality of supports `Supp(twLeadingOrderMde κ_M p yBarP ρP) = Supp(ρP)` under
`IsMdeSecretionRate` and `0 < κ_M`. -/
theorem support_twLeadingOrderMde {Y pMin κ_M : ℝ} {p yBarP ρP : ℝ → ℝ}
    (hp : IsMdeSecretionRate Y pMin p) (hκ : 0 < κ_M) (hyBar : ∀ z, yBarP z ∈ Set.Icc 0 Y) :
    Function.support (twLeadingOrderMde κ_M p yBarP ρP) = Function.support ρP := by
  ext z; have hpos : 0 < p (yBarP z) / κ_M := div_pos (hp.pos_of_mem_Icc (hyBar z)) hκ
  simp [Function.mem_support, twLeadingOrderMde_apply, hpos.ne']

/-- On the open support `Supp(ρP)` of a continuous density `ρP`, the leading-order ECM profile
vanishes locally and is differentiable with zero derivative. -/
theorem deriv_twLeadingOrderEcm_eq_zero_on_support {Y pMin κ_M EMax : ℝ} {p yBarP ρP : ℝ → ℝ}
    {z : ℝ} (hp : IsMdeSecretionRate Y pMin p) (hκ : 0 < κ_M)
    (hyBar : ∀ w, yBarP w ∈ Set.Icc 0 Y) (hρ_cont : Continuous ρP)
    (hz : z ∈ Function.support ρP) :
    DifferentiableAt ℝ (twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP)) z ∧
      deriv (twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP)) z = 0 := by
  have hopen : IsOpen (Function.support ρP) := isOpen_compl_singleton.preimage hρ_cont
  have hsupp := support_twLeadingOrderMde (ρP := ρP) hp hκ hyBar
  have heq : twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw' : w ∈ Function.support (twLeadingOrderMde κ_M p yBarP ρP) := hsupp ▸ hw
    simp [twLeadingOrderEcm_apply, hw']
  have hd := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
  exact ⟨hd.differentiableAt, hd.deriv⟩

/-- Simplified repaired travelling-wave dominant-phenotype ODE on `Supp(ρP)` for continuous `ρP`:
`c * yBarP'(z) = α * r'(yBarP(z)) / ∂^2_{yy} U(z, yBarP(z))`. -/
theorem tw_dominantPhenotype_ode {Y c α ρMax pMin κ_M EMax : ℝ} {μ r p ρP yBarP : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} {z : ℝ} (hp : IsMdeSecretionRate Y pMin p) (hκ : 0 < κ_M)
    (hyBar_mem : ∀ w, yBarP w ∈ Set.Icc 0 Y) (hρ_cont : Continuous ρP)
    (hHJ : IsTravellingWaveHJSolution Y c μ (phenotypeGrowthRate α ρMax r) ρP
      (twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP)) U)
    (hz : z ∈ Function.support ρP) (hyBar : yBarP z ∈ Set.Ioo 0 Y)
    (hμ : DifferentiableAt ℝ μ (yBarP z)) (hr : DifferentiableAt ℝ r (yBarP z))
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (z, yBarP z))
    (hyBar_diff : DifferentiableAt ℝ yBarP z) (hU_zero : ∀ᶠ w in 𝓝 z, U w (yBarP w) = 0)
    (hUy_zero : ∀ᶠ w in 𝓝 z, deriv (U w) (yBarP w) = 0)
    (hconc : deriv (deriv (U z)) (yBarP z) < 0) :
    c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z) := by
  have hode := tw_dominantPhenotype_ode_with_ecm hHJ hz hyBar hμ hr hU hyBar_diff hU_zero
    hUy_zero hconc
  rwa [(deriv_twLeadingOrderEcm_eq_zero_on_support (EMax := EMax) hp hκ hyBar_mem hρ_cont hz).2,
    mul_zero, sub_zero] at hode

/-! ### 3. Rear Asymptotic Boundary Condition as `z → -∞` -/

/-- Rear carrying-capacity limit `lim_{z → -∞} ρP(z) = ρMax` deduced from `yBarP(z) → 0` and
`ρP(z) = ρMax * r(yBarP(z))` under `IsPhenotypeGrowthShape`. -/
theorem tendsto_twDensity_atBot_rhoMax {Y ρMax : ℝ} {r yBarP ρP : ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hyBar_mem : ∀ᶠ z in atBot, yBarP z ∈ Set.Icc 0 Y)
    (hρ : ∀ᶠ z in atBot, ρP z = ρMax * r (yBarP z)) (hyBar_lim : Tendsto yBarP atBot (𝓝 0)) :
    Tendsto ρP atBot (𝓝 ρMax) := by
  have hr_lim : Tendsto (fun z ↦ r (yBarP z)) atBot (𝓝 1) := by
    simpa [Function.comp_def, hr.at_zero] using (hr.continuousOn 0 ⟨le_rfl, hr.pos_Y.le⟩).tendsto
      |>.comp (tendsto_nhdsWithin_iff.mpr ⟨hyBar_lim, hyBar_mem⟩)
  exact (by simpa using hr_lim.const_mul ρMax : Tendsto (fun z ↦ ρMax * r (yBarP z)) _ _).congr'
    (hρ.mono fun _ hw ↦ hw.symm)

/-! ### 4. Shape of Travelling Waves, Counterexamples, and Invading Front Edge -/

/-- Repaired monotonicity on `Supp(ρP)` at an interior dominant phenotype `yBarP(z) ∈ (0, Y)`:
`0 < yBarP'(z)` and `ρP'(z) < 0`. -/
theorem tw_yBar_deriv_pos_and_rho_deriv_neg {Y α c ρMax : ℝ} {r yBarP ρP : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} {z : ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hα : 0 < α) (hc : 0 < c) (hρMax : 0 < ρMax)
    (hyBar : yBarP z ∈ Set.Ioo 0 Y) (hyBar_diff : DifferentiableAt ℝ yBarP z)
    (hconc : deriv (deriv (U z)) (yBarP z) < 0)
    (hode : c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z))
    (hρ_eq : ρP =ᶠ[𝓝 z] fun w ↦ ρMax * r (yBarP w)) :
    0 < deriv yBarP z ∧ deriv ρP z < 0 := by
  have hr_neg : deriv r (yBarP z) < 0 := hr.deriv_neg hyBar
  have hy'_pos : 0 < deriv yBarP z := (mul_pos_iff_of_pos_left hc).mp
    (hode ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hα hr_neg) hconc)
  have hd_ρ : HasDerivAt ρP (ρMax * (deriv r (yBarP z) * deriv yBarP z)) z :=
    (((hr.differentiableAt hyBar).hasDerivAt.comp z hyBar_diff.hasDerivAt).const_mul
      ρMax).congr_of_eventuallyEq hρ_eq
  exact ⟨hy'_pos, hd_ρ.deriv.symm ▸ mul_neg_of_pos_of_neg hρMax
    (mul_neg_of_neg_of_pos hr_neg hy'_pos)⟩

private theorem eikonal_phase_derivs :
    let g : ℝ → ℝ := fun ξ ↦ 4 + (4 / 5 : ℝ) * ξ
    let Φ : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * ξ - (5 / 24 : ℝ) * (Real.sqrt (g ξ) ^ 3 - 8)
    Real.sqrt 4 = 2 ∧ Φ 0 = 0 ∧
    (∀ ξ, -5 < ξ → 0 < g ξ ∧
      HasDerivAt Φ (1 / 2 - (1 / 4 : ℝ) * Real.sqrt (g ξ)) ξ ∧
      HasDerivAt (deriv Φ) (-1 / (10 * Real.sqrt (g ξ))) ξ) := by
  intro g Φ
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, g]; rw [show (4 : ℝ) + 4 / 5 * 0 = 4 by norm_num, hsqrt4]; norm_num
  have hd_sqrt : ∀ ξ, -5 < ξ → 0 < g ξ ∧
      HasDerivAt (fun ζ ↦ Real.sqrt (g ζ)) (2 / (5 * Real.sqrt (g ξ))) ξ := fun ξ hξ ↦ by
    have hg : 0 < g ξ := by dsimp [g]; linarith
    have hs : 0 < Real.sqrt (g ξ) := Real.sqrt_pos.mpr hg
    have hdg : HasDerivAt g (4 / 5 : ℝ) ξ :=
      ((hasDerivAt_const ξ (4 : ℝ)).add ((hasDerivAt_id' ξ).const_mul (4 / 5 : ℝ))).congr_deriv
        (by ring)
    refine ⟨hg, ?_⟩
    change HasDerivAt (Real.sqrt ∘ g) _ ξ
    exact ((Real.hasDerivAt_sqrt hg.ne').comp ξ hdg).congr_deriv (by field_simp [hs.ne']; ring)
  have hd_Φ : ∀ ξ, -5 < ξ →
      HasDerivAt Φ (1 / 2 - (1 / 4 : ℝ) * Real.sqrt (g ξ)) ξ := fun ξ hξ ↦ by
    obtain ⟨hg, hds⟩ := hd_sqrt ξ hξ
    have hs : 0 < Real.sqrt (g ξ) := Real.sqrt_pos.mpr hg
    have hdcub : HasDerivAt (fun ζ ↦ Real.sqrt (g ζ) ^ 3 - 8)
        ((6 / 5 : ℝ) * Real.sqrt (g ξ)) ξ :=
      ((hds.pow 3).sub_const 8).congr_deriv (by norm_num; field_simp [hs.ne']; ring)
    exact (((hasDerivAt_id' ξ).const_mul (1 / 2 : ℝ)).sub
      (hdcub.const_mul (5 / 24 : ℝ))).congr_deriv (by ring)
  refine ⟨hsqrt4, hΦ0, fun ξ hξ ↦ ⟨(hd_sqrt ξ hξ).1, hd_Φ ξ hξ, ?_⟩⟩
  obtain ⟨hg, hds⟩ := hd_sqrt ξ hξ
  have hs : 0 < Real.sqrt (g ξ) := Real.sqrt_pos.mpr hg
  have heq : deriv Φ =ᶠ[𝓝 ξ] fun ζ ↦ 1 / 2 - (1 / 4 : ℝ) * Real.sqrt (g ζ) := by
    filter_upwards [Ioi_mem_nhds hξ] with ζ hζ using (hd_Φ ζ hζ).deriv
  exact (((hasDerivAt_const ξ (1 / 2 : ℝ)).sub
    (hds.const_mul (1 / 4 : ℝ))).congr_deriv (by field_simp [hs.ne']; ring)).congr_of_eventuallyEq
      heq

/-- Non-stationary interior travelling-wave witness (`Y = 1`, `r(y) = 1 - y`, `μ(y) = y^2`,
`p(y) = pMin + ζ * y^2`, `α = 1 / 10`, `c = 2`, `yBarP(0) = 1 / 2 ∈ (0, 1)`) solving the exact
nonlinear Hamilton–Jacobi PDE `IsTravellingWaveHJSolution` with strict concavity, satisfying all
hypotheses and conclusions of `tw_density_eq_rhoMax_mul_shape`,
`tw_dominantPhenotype_ode_with_ecm`, `tw_dominantPhenotype_ode`, and
`tw_yBar_deriv_pos_and_rho_deriv_neg` at `z = 0`, while refuting the unscaled (`α`-omitted)
right-hand sides of `\eqref{eq:TWbaryori}` and `\eqref{eq:TWbary}`. -/
theorem tw_dominantPhenotype_ode_unscaled_counterexample {ρMax κ_M EMax pMin ζ : ℝ}
    (hρMax : 0 < ρMax) (hκ : 0 < κ_M) (hEMax : 0 < EMax) (hpMin : 0 < pMin) (hζ : 0 < ζ) :
    ∃ (r μ p yBarP ρP : ℝ → ℝ) (U : ℝ → ℝ → ℝ),
      let MP : ℝ → ℝ := twLeadingOrderMde κ_M p yBarP ρP
      let EP : ℝ → ℝ := twLeadingOrderEcm EMax MP
      IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧ IsMdeSecretionRate 1 pMin p ∧
      Continuous ρP ∧ (∀ w, yBarP w ∈ Set.Icc 0 1) ∧
      IsTravellingWaveHJSolution 1 2 μ (phenotypeGrowthRate (1 / 10) ρMax r) ρP EP U ∧
      (0 : ℝ) ∈ Function.support ρP ∧ yBarP 0 ∈ Set.Ioo 0 1 ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) (U 0) ∧ IsMaxOn (U 0) (Set.Icc 0 1) (yBarP 0) ∧
      ContDiffAt ℝ 2 (Function.uncurry U) (0, yBarP 0) ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), U w (yBarP w) = 0) ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), deriv (U w) (yBarP w) = 0) ∧
      deriv (deriv (U 0)) (yBarP 0) < 0 ∧
      ρP 0 = ρMax * r (yBarP 0) ∧ 0 < deriv yBarP 0 ∧ deriv ρP 0 < 0 ∧ 0 < EP 1 ∧
      (2 - μ (yBarP 0) * deriv EP 0) * deriv yBarP 0 =
        (1 / 10 : ℝ) * deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) ∧
      2 * deriv yBarP 0 =
        (1 / 10 : ℝ) * deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) ∧
      (2 - μ (yBarP 0) * deriv EP 0) * deriv yBarP 0 ≠
        deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) ∧
      2 * deriv yBarP 0 ≠ deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) := by
  let r : ℝ → ℝ := fun y ↦ 1 - y
  let μ : ℝ → ℝ := fun y ↦ y ^ 2
  let p : ℝ → ℝ := fun y ↦ pMin + ζ * y ^ 2
  let yBarP : ℝ → ℝ := fun w ↦ max 0 (min 1 (1 / 2 + w))
  let ρP : ℝ → ℝ := fun w ↦ max 0 (ρMax * (1 / 2 - w))
  let MP : ℝ → ℝ := twLeadingOrderMde κ_M p yBarP ρP
  let EP : ℝ → ℝ := twLeadingOrderEcm EMax MP
  let g : ℝ → ℝ := fun ξ ↦ 4 + (4 / 5 : ℝ) * ξ
  let Φ : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * ξ - (5 / 24 : ℝ) * (Real.sqrt (g ξ) ^ 3 - 8)
  let U : ℝ → ℝ → ℝ := fun w y ↦ Φ (y - (1 / 2 + w))
  obtain ⟨hsqrt4, hΦ0, hΦd⟩ := eikonal_phase_derivs
  have hr_inst : IsPhenotypeGrowthShape 1 r := isPhenotypeGrowthShape_one_sub
  have hμ_inst : IsHaptotacticSensitivity 1 μ := isHaptotacticSensitivity_sq_witness
  have hp_inst : IsMdeSecretionRate 1 pMin p := isMdeSecretionRate_quad_witness hpMin hζ
  have hρ_cont : Continuous ρP :=
    continuous_const.max (continuous_const.mul (continuous_const.sub continuous_id))
  have hyBar_mem : ∀ w, yBarP w ∈ Set.Icc 0 1 := fun w ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hsupp_ρ : ∀ w, w ∈ Function.support ρP ↔ w < 1 / 2 := fun w ↦ by
    rw [Function.mem_support]; dsimp [ρP]
    constructor
    · intro hne; by_contra hge
      exact hne (max_eq_left (mul_nonpos_of_nonneg_of_nonpos hρMax.le (by linarith)))
    · intro hlt
      have hpos : 0 < ρMax * (1 / 2 - w) := mul_pos hρMax (by linarith)
      rw [max_eq_right hpos.le]; exact hpos.ne'
  have hd_Uw : ∀ w y, -5 < y - (1 / 2 + w) →
      HasDerivAt (fun v ↦ U v y) (-(1 / 2 - (1 / 4 : ℝ) * Real.sqrt (g (y - (1 / 2 + w))))) w :=
    fun w y hxy ↦ by
      have haff : HasDerivAt (fun v ↦ y - (1 / 2 + v)) (-1) w :=
        ((hasDerivAt_const w y).sub
          ((hasDerivAt_const w (1 / 2 : ℝ)).add (hasDerivAt_id' w))).congr_deriv (by ring)
      change HasDerivAt (Φ ∘ fun v ↦ y - (1 / 2 + v)) _ w
      exact ((hΦd _ hxy).2.1.comp w haff).congr_deriv (by ring)
  have hd_Uy : ∀ w y, -5 < y - (1 / 2 + w) →
      HasDerivAt (U w) (1 / 2 - (1 / 4 : ℝ) * Real.sqrt (g (y - (1 / 2 + w)))) y :=
    fun w y hxy ↦ by
      have haff : HasDerivAt (fun v ↦ v - (1 / 2 + w)) 1 y :=
        ((hasDerivAt_id' y).sub_const (1 / 2 + w)).congr_deriv (by ring)
      change HasDerivAt (Φ ∘ fun v ↦ v - (1 / 2 + w)) _ y
      exact ((hΦd _ hxy).2.1.comp y haff).congr_deriv (by ring)
  have hd_UU0 : ∀ y, -9 / 2 < y →
      HasDerivAt (deriv (U 0)) (-1 / (10 * Real.sqrt (g (y - (1 / 2 + 0))))) y := fun y hy ↦ by
    have haff : HasDerivAt (fun v ↦ v - (1 / 2 + (0 : ℝ))) 1 y :=
      ((hasDerivAt_id' y).sub_const (1 / 2 + 0)).congr_deriv (by ring)
    have heq : deriv (U 0) =ᶠ[𝓝 y] (deriv Φ ∘ fun v ↦ v - (1 / 2 + 0)) := by
      filter_upwards [Ioi_mem_nhds hy] with v hv
      have hv' : -5 < v - (1 / 2 + 0) := by linarith [Set.mem_Ioi.mp hv]
      change deriv (U 0) v = deriv Φ (v - (1 / 2 + 0))
      rw [(hd_Uy 0 v hv').deriv, (hΦd _ hv').2.1.deriv]
    exact (((hΦd _ (by linarith)).2.2.comp y haff).congr_deriv
      (by ring)).congr_of_eventuallyEq heq
  have hHJ : IsTravellingWaveHJSolution 1 2 μ (phenotypeGrowthRate (1 / 10) ρMax r) ρP EP U := by
    rw [isTravellingWaveHJSolution_iff]
    refine ⟨one_pos, two_pos, fun z hz y hy ↦ ?_⟩
    have hz_lt : z < 1 / 2 := (hsupp_ρ z).mp hz
    have hxy : -5 < y - (1 / 2 + z) := by linarith [hy.1]
    obtain ⟨hEd, hE0⟩ :=
      deriv_twLeadingOrderEcm_eq_zero_on_support (EMax := EMax) hp_inst hκ hyBar_mem hρ_cont hz
    have hUw := hd_Uw z y hxy
    have hUy := hd_Uy z y hxy
    refine ⟨hEd, hUw.differentiableAt, hUy.differentiableAt, ?_⟩
    rw [hE0, hUw.deriv, hUy.deriv]
    have hρz : ρP z = ρMax * (1 / 2 - z) :=
      max_eq_right (mul_nonneg hρMax.le (by linarith))
    have hsq : Real.sqrt (g (y - (1 / 2 + z))) ^ 2 = 4 + (4 / 5 : ℝ) * (y - (1 / 2 + z)) :=
      Real.sq_sqrt (hΦd _ hxy).1.le
    rw [phenotypeGrowthRate_apply, hρz, mul_div_cancel_left₀ _ hρMax.ne']
    dsimp [r]
    set s := Real.sqrt (g (y - (1 / 2 + z)))
    rw [show (1 / 10 : ℝ) * (1 - y - (1 / 2 - z)) +
        (-(1 / 2 - (1 / 4 : ℝ) * s)) ^ 2 + (1 / 2 - (1 / 4 : ℝ) * s) ^ 2 =
      (1 / 10 : ℝ) * (1 - y - (1 / 2 - z)) + 1 / 2 - (1 / 2 : ℝ) * s + (1 / 8 : ℝ) * s ^ 2
        by ring, hsq]
    ring
  have hz0 : (0 : ℝ) ∈ Function.support ρP := (hsupp_ρ 0).mpr (by norm_num)
  have hyBar_nhds : yBarP =ᶠ[𝓝 (0 : ℝ)] fun w ↦ 1 / 2 + w := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with w hw
    dsimp [yBarP]
    rw [min_eq_right (by linarith [hw.2]), max_eq_right (by linarith [hw.1])]
  have hyBar0 : yBarP 0 = 1 / 2 := by simpa using hyBar_nhds.self_of_nhds
  have hyBar0_Ioo : yBarP 0 ∈ Set.Ioo 0 1 := by rw [hyBar0]; constructor <;> norm_num
  have hd_yBar0 : HasDerivAt yBarP 1 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add (hasDerivAt_id' 0)).congr_deriv
      (by ring)).congr_of_eventuallyEq hyBar_nhds
  have hU0_cont : ContinuousOn (U 0) (Set.Icc 0 1) :=
    fun y hy ↦ (hd_Uy 0 y (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hconc_set : StrictConcaveOn ℝ (Set.Icc 0 1) (U 0) := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hU0_cont fun y hy ↦ ?_
    change deriv (deriv (U 0)) y < 0
    rw [(hd_UU0 y (by linarith [hy.1])).deriv]
    have hs : 0 < Real.sqrt (g (y - (1 / 2 + 0))) :=
      Real.sqrt_pos.mpr (hΦd _ (by linarith [hy.1])).1
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hmax_set : IsMaxOn (U 0) (Set.Icc 0 1) (yBarP 0) := by
    rw [hyBar0]
    have hmono : MonotoneOn (U 0) (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (hU0_cont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun v hv ↦ (hd_Uy 0 v (by rw [interior_Icc] at hv; linarith [hv.1]))
          |>.differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
      rw [interior_Icc] at hv
      rw [(hd_Uy 0 v (by linarith [hv.1])).deriv]
      have hs_le : Real.sqrt (g (v - (1 / 2 + 0))) ≤ 2 :=
        (Real.sqrt_le_sqrt (by dsimp [g]; linarith [hv.2])).trans_eq hsqrt4
      linarith
    have hanti : AntitoneOn (U 0) (Set.Icc (1 / 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
        (hU0_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun v hv ↦ (hd_Uy 0 v (by rw [interior_Icc] at hv; linarith [hv.1]))
          |>.differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
      rw [interior_Icc] at hv
      rw [(hd_Uy 0 v (by linarith [hv.1])).deriv]
      have hs_ge : 2 ≤ Real.sqrt (g (v - (1 / 2 + 0))) :=
        hsqrt4.symm.trans_le (Real.sqrt_le_sqrt (by dsimp [g]; linarith [hv.1]))
      linarith
    intro y hy
    rcases le_total y (1 / 2) with hle | hge
    · exact hmono ⟨hy.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · exact hanti ⟨le_rfl, by norm_num⟩ ⟨hge, hy.2⟩ hge
  have hU_cd : ContDiffAt ℝ 2 (Function.uncurry U) (0, yBarP 0) := by
    let ξ_fn : ℝ × ℝ → ℝ := fun q ↦ q.2 - (1 / 2 + q.1)
    let g_fn : ℝ × ℝ → ℝ := fun q ↦ 4 + (4 / 5 : ℝ) * ξ_fn q
    have hξ_cd : ContDiff ℝ 2 ξ_fn := contDiff_snd.sub (contDiff_const.add contDiff_fst)
    have hg_cd : ContDiff ℝ 2 g_fn := contDiff_const.add (contDiff_const.mul hξ_cd)
    have hg_ne : g_fn (0, yBarP 0) ≠ 0 := by dsimp [g_fn, ξ_fn]; rw [hyBar0]; norm_num
    have hsqrt_cd : ContDiffAt ℝ 2 (fun q ↦ Real.sqrt (g_fn q)) (0, yBarP 0) :=
      hg_cd.contDiffAt.sqrt hg_ne
    exact (contDiff_const.mul hξ_cd).contDiffAt.sub
      (contDiffAt_const.mul ((hsqrt_cd.pow 3).sub contDiffAt_const))
  have hU_zero : ∀ᶠ w in 𝓝 (0 : ℝ), U w (yBarP w) = 0 := by
    filter_upwards [hyBar_nhds] with w hw
    dsimp [U]; rw [hw, sub_self]; exact hΦ0
  have hUy_zero : ∀ᶠ w in 𝓝 (0 : ℝ), deriv (U w) (yBarP w) = 0 := by
    filter_upwards [hyBar_nhds] with w hw
    rw [hw, (hd_Uy w (1 / 2 + w) (by norm_num)).deriv, sub_self]
    dsimp [g]; rw [show (4 : ℝ) + 4 / 5 * 0 = 4 by norm_num, hsqrt4]; norm_num
  have hddU0 : deriv (deriv (U 0)) (yBarP 0) = -1 / 20 := by
    rw [hyBar0, (hd_UU0 (1 / 2) (by norm_num)).deriv]
    dsimp [g]; rw [show (4 : ℝ) + 4 / 5 * (1 / 2 - (1 / 2 + 0)) = 4 by ring, hsqrt4]
    norm_num
  have hconc0 : deriv (deriv (U 0)) (yBarP 0) < 0 := by rw [hddU0]; norm_num
  have hd_Uw0 : deriv (fun w ↦ U w (yBarP 0)) 0 = 0 := by
    rw [hyBar0, (hd_Uw 0 (1 / 2) (by norm_num)).deriv]
    dsimp [g]; rw [show (4 : ℝ) + 4 / 5 * (1 / 2 - (1 / 2 + 0)) = 4 by ring, hsqrt4]
    norm_num
  have hρ_rel : ρP 0 = ρMax * r (yBarP 0) :=
    tw_density_eq_rhoMax_mul_shape (by norm_num) hρMax hHJ hz0 hyBar0_Ioo hd_Uw0
      hUy_zero.self_of_nhds
  have hdr : HasDerivAt r (-1) (yBarP 0) :=
    ((hasDerivAt_const (yBarP 0) (1 : ℝ)).sub (hasDerivAt_id' (yBarP 0))).congr_deriv (by ring)
  have hdμ : DifferentiableAt ℝ μ (yBarP 0) := (hasDerivAt_pow 2 (yBarP 0)).differentiableAt
  have hode_ecm := tw_dominantPhenotype_ode_with_ecm hHJ hz0 hyBar0_Ioo hdμ hdr.differentiableAt
    hU_cd hd_yBar0.differentiableAt hU_zero hUy_zero hconc0
  have hode_simp := tw_dominantPhenotype_ode (EMax := EMax) hp_inst hκ hyBar_mem hρ_cont hHJ hz0
    hyBar0_Ioo hdμ hdr.differentiableAt hU_cd hd_yBar0.differentiableAt hU_zero hUy_zero hconc0
  have hρ_nhds : ρP =ᶠ[𝓝 (0 : ℝ)] fun w ↦ ρMax * r (yBarP w) := by
    filter_upwards [hyBar_nhds,
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with w hw hw_lt
    have hw_lt' : w < 1 / 2 := Set.mem_Iio.mp hw_lt
    dsimp [ρP, r]
    rw [hw, max_eq_right (mul_nonneg hρMax.le (by linarith))]; ring
  have hmono_0 := tw_yBar_deriv_pos_and_rho_deriv_neg hr_inst (by norm_num) two_pos hρMax
    hyBar0_Ioo hd_yBar0.differentiableAt hconc0 hode_simp hρ_nhds
  have hEP1_pos : 0 < EP 1 := by
    have h1_not_ρ : (1 : ℝ) ∉ Function.support ρP := by rw [hsupp_ρ]; norm_num
    have h1_not_M : (1 : ℝ) ∉ Function.support MP := by
      rwa [support_twLeadingOrderMde hp_inst hκ hyBar_mem]
    dsimp [EP]; rw [twLeadingOrderEcm_apply, Set.indicator_of_notMem h1_not_M, sub_zero, mul_one]
    exact hEMax
  have hE0_deriv : deriv EP 0 = 0 :=
    (deriv_twLeadingOrderEcm_eq_zero_on_support (EMax := EMax) hp_inst hκ hyBar_mem hρ_cont hz0).2
  have hunscaled_simp : 2 * deriv yBarP 0 ≠ deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) := by
    rw [hd_yBar0.deriv, hdr.deriv, hddU0]; norm_num
  have hunscaled_ecm : (2 - μ (yBarP 0) * deriv EP 0) * deriv yBarP 0 ≠
      deriv r (yBarP 0) / deriv (deriv (U 0)) (yBarP 0) := by
    rw [hE0_deriv, mul_zero, sub_zero]; exact hunscaled_simp
  exact ⟨r, μ, p, yBarP, ρP, U, hr_inst, hμ_inst, hp_inst, hρ_cont, hyBar_mem, hHJ, hz0,
    hyBar0_Ioo, hconc_set, hmax_set, hU_cd, hU_zero, hUy_zero, hconc0, hρ_rel, hmono_0.1,
    hmono_0.2, hEP1_pos, hode_ecm, hode_simp, hunscaled_ecm, hunscaled_simp⟩

private theorem deriv_one_sub_sq (y : ℝ) : deriv (fun w : ℝ ↦ 1 - w ^ 2) y = -2 * y :=
  (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).congr_deriv (by ring)).deriv

private theorem quad_concave_phase_props {a b : ℝ} (ha : 0 < a) :
    let v : ℝ → ℝ := fun y ↦ -a * (y - b) ^ 2
    (∀ y, HasDerivAt v (-2 * a * (y - b)) y) ∧ (∀ y, deriv (deriv v) y = -2 * a) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) v ∧ IsMaxOn v (Set.Icc 0 1) b ∧
    v b = 0 ∧ deriv v b = 0 ∧ deriv (deriv v) b < 0 := by
  intro v
  have hdv : ∀ y, HasDerivAt v (-2 * a * (y - b)) y := fun y ↦
    ((((hasDerivAt_id' y).sub_const b).pow 2).const_mul (-a)).congr_deriv (by ring)
  have hddv : ∀ y, deriv (deriv v) y = -2 * a := fun y ↦ by
    rw [funext fun w ↦ (hdv w).deriv]
    exact (((hasDerivAt_id' y).sub_const b).const_mul (-2 * a)).congr_deriv (by ring) |>.deriv
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) v :=
    strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn)
      fun y _ ↦ by change deriv (deriv v) y < 0; rw [hddv y]; linarith
  exact ⟨hdv, hddv, hconc, fun y _ ↦ by dsimp [v]; nlinarith [sq_nonneg (y - b)],
    by simp [v], by rw [(hdv b).deriv]; ring, by rw [hddv b]; linarith⟩

/-- Stationary epithelial bulk counterexample (`yBarP ≡ 0`, `ρP ≡ ρMax`, `U(z, y) = -(√α/2) y^2`)
on the quadratic model satisfying `IsTravellingWaveHJSolution`, strict concavity, the dominant
phenotype ODE, and rear limits, yet violating `0 < yBarP'`, `ρP' < 0`, and finite front edge. -/
theorem tw_stationary_bulk_counterexample {α c ρMax κ_M EMax pMin ζ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hρMax : 0 < ρMax) (hκ : 0 < κ_M) (hEMax : 0 < EMax)
    (hpMin : 0 < pMin) (hζ : 0 < ζ) :
    let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2; let μ : ℝ → ℝ := fun y ↦ y ^ 2
    let p : ℝ → ℝ := fun y ↦ pMin + ζ * y ^ 2; let yBarP : ℝ → ℝ := fun _ ↦ 0
    let ρP : ℝ → ℝ := fun _ ↦ ρMax; let MP : ℝ → ℝ := twLeadingOrderMde κ_M p yBarP ρP
    let EP : ℝ → ℝ := twLeadingOrderEcm EMax MP
    let U : ℝ → ℝ → ℝ := fun _ y ↦ -(Real.sqrt α / 2) * y ^ 2
    IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧ IsMdeSecretionRate 1 pMin p ∧
    IsTravellingWaveHJSolution 1 c μ (phenotypeGrowthRate α ρMax r) ρP EP U ∧
    (∀ z, StrictConcaveOn ℝ (Set.Icc 0 1) (U z) ∧ IsMaxOn (U z) (Set.Icc 0 1) (yBarP z) ∧
      U z (yBarP z) = 0 ∧ deriv (U z) (yBarP z) = 0 ∧
      deriv (deriv (U z)) (yBarP z) = -Real.sqrt α ∧ deriv (deriv (U z)) (yBarP z) < 0) ∧
    (∀ z, ρP z = ρMax * r (yBarP z) ∧ EP z = 0 ∧ EP z < EMax ∧
      c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z)) ∧
    Tendsto yBarP atBot (𝓝 0) ∧ Tendsto ρP atBot (𝓝 ρMax) ∧ deriv yBarP 0 = 0 ∧
    deriv ρP 0 = 0 ∧ Function.support ρP = Set.univ ∧ ¬ ∃ ℓ : ℝ, yBarP ℓ = 1 := by
  intro r μ p yBarP ρP MP EP U; have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hU_eq : ∀ z, U z = fun y ↦ -(Real.sqrt α / 2) * (y - 0) ^ 2 := fun _ ↦ by ext y; simp [U]
  obtain ⟨hdv, hddv, hconc, hmax, hv0, hdv0, hddv_neg⟩ :=
    quad_concave_phase_props (a := Real.sqrt α / 2) (b := 0) (by positivity)
  have hp_inst : IsMdeSecretionRate 1 pMin p := isMdeSecretionRate_quad_witness hpMin hζ
  have hsupp_ρ : Function.support ρP = Set.univ := by ext z; simp [ρP, hρMax.ne']
  have hsupp_M : Function.support MP = Set.univ :=
    (support_twLeadingOrderMde hp_inst hκ fun _ ↦ ⟨le_rfl, zero_le_one⟩).trans hsupp_ρ
  have hEP_zero : EP = fun _ ↦ 0 := by ext z; simp [EP, twLeadingOrderEcm_apply, hsupp_M]
  refine ⟨isPhenotypeGrowthShape_one_sub_sq_witness, isHaptotacticSensitivity_sq_witness,
    hp_inst, ?_, fun z ↦ ?_, fun z ↦ ?_, tendsto_const_nhds, tendsto_const_nhds,
    deriv_const 0 0, deriv_const 0 ρMax, hsupp_ρ, by simp [yBarP]⟩
  · rw [isTravellingWaveHJSolution_iff]; refine ⟨one_pos, hc, fun z _ y _ ↦ ?_⟩
    have hEP_d : HasDerivAt EP 0 z := hEP_zero ▸ hasDerivAt_const z 0
    have hUz_d : HasDerivAt (fun w ↦ U w y) 0 z := hasDerivAt_const z (U 0 y)
    have hUy_d : HasDerivAt (U z) (-Real.sqrt α * y) y := hU_eq z ▸ (hdv y).congr_deriv (by ring)
    refine ⟨hEP_d.differentiableAt, hUz_d.differentiableAt, hUy_d.differentiableAt, ?_⟩
    rw [hEP_d.deriv, hUz_d.deriv, hUy_d.deriv]
    simp only [ρP, r, phenotypeGrowthRate_apply, div_self hρMax.ne']
    rw [show (-Real.sqrt α * y) ^ 2 = Real.sqrt α ^ 2 * y ^ 2 by ring, Real.sq_sqrt hα.le]; ring
  · rw [hU_eq z]; exact ⟨hconc, hmax, hv0, hdv0, by rw [hddv 0]; ring, hddv_neg⟩
  · have hEPz : EP z = 0 := congr_fun hEP_zero z
    have hr0 : deriv r (yBarP z) = 0 := by dsimp [r, yBarP]; rw [deriv_one_sub_sq 0]; ring
    exact ⟨by simp [ρP, r, yBarP], hEPz, hEPz ▸ hEMax, by simp [yBarP, hr0]⟩

/-- Logistic infinite-support counterexample (`yBarP(z) = exp(z) / (1 + exp(z))`) on the quadratic
model satisfying `0 < yBarP < 1`, strict concavity, the dominant-phenotype ODE, rear limits,
`0 < yBarP'`, and `ρP' < 0` everywhere, yet `Supp(ρP) = ℝ` with no finite front edge `ℓ`. -/
theorem tw_strictMono_infinite_support_counterexample {α c ρMax κ_M EMax pMin ζ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hρMax : 0 < ρMax) (hκ : 0 < κ_M) (hEMax : 0 < EMax)
    (hpMin : 0 < pMin) (hζ : 0 < ζ) :
    let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2; let μ : ℝ → ℝ := fun y ↦ y ^ 2
    let p : ℝ → ℝ := fun y ↦ pMin + ζ * y ^ 2
    let yBarP : ℝ → ℝ := fun z ↦ Real.exp z / (1 + Real.exp z)
    let ρP : ℝ → ℝ := fun z ↦ ρMax * r (yBarP z)
    let MP : ℝ → ℝ := twLeadingOrderMde κ_M p yBarP ρP
    let EP : ℝ → ℝ := twLeadingOrderEcm EMax MP
    let U : ℝ → ℝ → ℝ := fun z y ↦ -(α / c) * (1 + Real.exp z) * (y - yBarP z) ^ 2
    IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧ IsMdeSecretionRate 1 pMin p ∧
    (∀ z, yBarP z ∈ Set.Ioo 0 1) ∧ Tendsto yBarP atBot (𝓝 0) ∧ Tendsto ρP atBot (𝓝 ρMax) ∧
    (∀ z, StrictConcaveOn ℝ (Set.Icc 0 1) (U z) ∧ IsMaxOn (U z) (Set.Icc 0 1) (yBarP z) ∧
      deriv (deriv (U z)) (yBarP z) < 0 ∧
      c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z) ∧
      0 < deriv yBarP z ∧ deriv ρP z < 0 ∧ EP z = 0 ∧ EP z < EMax) ∧
    Function.support ρP = Set.univ ∧ Function.support MP = Set.univ ∧
    (¬ ∃ ℓ : ℝ, yBarP ℓ = 1) ∧ ¬ ∃ ℓ : ℝ, Function.support ρP = Set.Iio ℓ := by
  intro r μ p yBarP ρP MP EP U
  have hr_shape : IsPhenotypeGrowthShape 1 r := isPhenotypeGrowthShape_one_sub_sq_witness
  have hp_inst : IsMdeSecretionRate 1 pMin p := isMdeSecretionRate_quad_witness hpMin hζ
  have hy_Ioo : ∀ z, yBarP z ∈ Set.Ioo 0 1 := fun z ↦
    ⟨div_pos (Real.exp_pos z) (by linarith [Real.exp_pos z]),
      (div_lt_one (by linarith [Real.exp_pos z])).mpr (by linarith)⟩
  have hy_deriv : ∀ z, HasDerivAt yBarP (Real.exp z / (1 + Real.exp z) ^ 2) z := fun z ↦ by
    have hden : (1 : ℝ) + Real.exp z ≠ 0 := by positivity
    exact ((Real.hasDerivAt_exp z).fun_div ((hasDerivAt_const z (1 : ℝ)).fun_add
      (Real.hasDerivAt_exp z)) hden).congr_deriv (by field_simp [hden]; ring)
  have hy_bot : Tendsto yBarP atBot (𝓝 0) := by
    simpa [yBarP, Pi.div_def] using Real.tendsto_exp_atBot.div
      (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hρ_bot : Tendsto ρP atBot (𝓝 ρMax) := tendsto_twDensity_atBot_rhoMax hr_shape
    (Filter.Eventually.of_forall fun z ↦ ⟨(hy_Ioo z).1.le, (hy_Ioo z).2.le⟩)
    (Filter.Eventually.of_forall fun _ ↦ rfl) hy_bot
  have hsupp : Function.support ρP = Set.univ := by
    ext z; exact iff_of_true (Function.mem_support.mpr (mul_pos hρMax
      (hr_shape.pos_of_mem_Ico ⟨(hy_Ioo z).1.le, (hy_Ioo z).2⟩)).ne') trivial
  have hsupp_M : Function.support MP = Set.univ := by
    rw [support_twLeadingOrderMde hp_inst hκ (fun z ↦ ⟨(hy_Ioo z).1.le, (hy_Ioo z).2.le⟩), hsupp]
  have hEP_zero : ∀ z, EP z = 0 := fun z ↦ by simp [EP, twLeadingOrderEcm_apply, hsupp_M]
  refine ⟨hr_shape, isHaptotacticSensitivity_sq_witness, hp_inst, hy_Ioo, hy_bot, hρ_bot,
    fun z ↦ ?_, hsupp, hsupp_M, fun ⟨ℓ, hℓ⟩ ↦ by linarith [(hy_Ioo ℓ).2], fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  · have hUz_eq : U z = fun y ↦ -((α / c) * (1 + Real.exp z)) * (y - yBarP z) ^ 2 := by
      ext y; dsimp [U]; ring
    obtain ⟨_, hddv, hconc, hmax, _, _, hddv_neg⟩ :=
      quad_concave_phase_props (a := (α / c) * (1 + Real.exp z)) (b := yBarP z) (by positivity)
    have hconcU : deriv (deriv (U z)) (yBarP z) < 0 := hUz_eq ▸ hddv_neg
    have hode : c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z) := by
      rw [(hy_deriv z).deriv, hUz_eq, hddv (yBarP z), deriv_one_sub_sq (yBarP z)]
      have hden : (1 : ℝ) + Real.exp z ≠ 0 := by positivity
      dsimp [yBarP]; field_simp [hc.ne', hα.ne', hden]
    have hmono := tw_yBar_deriv_pos_and_rho_deriv_neg hr_shape hα hc hρMax (hy_Ioo z)
      (hy_deriv z).differentiableAt hconcU hode (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ⟨hUz_eq ▸ hconc, hUz_eq ▸ hmax, hconcU, hode, hmono.1, hmono.2,
      hEP_zero z, (hEP_zero z) ▸ hEMax⟩
  · exact lt_irrefl ℓ ((Set.ext_iff.mp (hsupp.symm.trans hℓ) ℓ).mp trivial)

/-- Repaired uniqueness of the invading front edge `ℓ ∈ ℝ` (`yBarP(ℓ) = Y` and `yBarP < Y` on
`(-∞, ℓ)`), `Supp(ρP) = (-∞, ℓ)`, monotonicity of `yBarP` and `ρP`, and reduced MDE/ECM profile
formulas under uniform non-degeneracy ahead of some `z₀ ∈ Supp(ρP)`. -/
theorem tw_unique_front_edge_and_profiles {Y pMin α c ρMax κ_M : ℝ} (EMax : ℝ)
    {r p yBarP ρP : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hp : IsMdeSecretionRate Y pMin p)
    (hα : 0 < α) (hc : 0 < c) (hρMax : 0 < ρMax) (hκ : 0 < κ_M)
    (hyBar_cont : Continuous yBarP) (hyBar_mem : ∀ z, yBarP z ∈ Set.Icc 0 Y)
    (hρ : ∀ z, ρP z = ρMax * r (yBarP z)) (hyBar_bot : Tendsto yBarP atBot (𝓝 0))
    (hode : ∀ z ∈ Function.support ρP, 0 < yBarP z ∧ DifferentiableAt ℝ yBarP z ∧
      deriv (deriv (U z)) (yBarP z) < 0 ∧
      c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z))
    (hnondeg : ∃ z₀ ∈ Function.support ρP, ∃ δ > 0, ∃ K > 0, ∀ z ∈ Function.support ρP, z₀ ≤ z →
      deriv r (yBarP z) ≤ -δ ∧ -K ≤ deriv (deriv (U z)) (yBarP z)) :
    (∃! ℓ : ℝ, yBarP ℓ = Y ∧ ∀ z < ℓ, yBarP z < Y) ∧
    ∃ ℓ : ℝ, yBarP ℓ = Y ∧ (∀ z < ℓ, yBarP z < Y) ∧ (∀ z ≥ ℓ, yBarP z = Y) ∧
      Function.support ρP = Set.Iio ℓ ∧ StrictMonoOn yBarP (Set.Iio ℓ) ∧
      StrictAntiOn ρP (Set.Iio ℓ) ∧
      (∀ z, twLeadingOrderMde κ_M p yBarP ρP z =
        ρMax * (p (yBarP z) * r (yBarP z) / κ_M) * (Set.Iio ℓ).indicator 1 z) ∧
      (∀ z, twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP) z =
        EMax * (1 - (Set.Iio ℓ).indicator 1 z)) := by
  have hsupp_iff : ∀ z, z ∈ Function.support ρP ↔ yBarP z < Y := fun z ↦ by
    rw [Function.mem_support, hρ z, mul_ne_zero_iff, and_iff_right hρMax.ne',
      ne_eq, (hr.eq_end_iff (hyBar_mem z)).not]
    exact ⟨lt_of_le_of_ne (hyBar_mem z).2, ne_of_lt⟩
  have hy'_pos : ∀ z ∈ Function.support ρP, 0 < deriv yBarP z := fun z hz ↦ by
    obtain ⟨hy0, hdiff, hconc, heq⟩ := hode z hz
    exact (tw_yBar_deriv_pos_and_rho_deriv_neg hr hα hc hρMax ⟨hy0, (hsupp_iff z).mp hz⟩
      hdiff hconc heq (Filter.Eventually.of_forall hρ)).1
  let S : Set ℝ := {z : ℝ | yBarP z = Y}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hyBar_cont
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp
    (hyBar_bot.eventually (Iio_mem_nhds (half_pos hr.pos_Y)))
  have hS_bdd : BddBelow S := ⟨B, fun z hz ↦ le_of_not_gt fun hlt ↦ by
    have h1 := hB z hlt.le; have h2 : yBarP z = Y := hz; linarith [hr.pos_Y]⟩
  have hS_ne : S.Nonempty := by
    by_contra hS_empty; rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hall_supp : ∀ z, z ∈ Function.support ρP := fun z ↦ (hsupp_iff z).mpr
      (lt_of_le_of_ne (hyBar_mem z).2 fun heq ↦ by
        have hzS : z ∈ S := heq; rw [hS_empty] at hzS; exact hzS)
    obtain ⟨z₀, _, δ, hδ, K, hK, hbd⟩ := hnondeg
    set m : ℝ := (α * δ) / (c * K); have hm_pos : 0 < m := by positivity
    have hderiv_ge : ∀ z, z₀ ≤ z → m ≤ deriv yBarP z := fun z hz₀ ↦ by
      obtain ⟨_, _, hconc, heq⟩ := hode z (hall_supp z)
      obtain ⟨hr_le, hU_ge⟩ := hbd z (hall_supp z) hz₀
      set D : ℝ := -deriv (deriv (U z)) (yBarP z); have hD_pos : 0 < D := neg_pos.mpr hconc
      have h_eq : deriv yBarP z = (α * (-deriv r (yBarP z))) / (c * D) := by
        rw [eq_div_iff (mul_ne_zero hc.ne' hD_pos.ne')]
        have h1 := (eq_div_iff hconc.ne).mp heq; dsimp [D]; linarith
      rw [h_eq]; exact div_le_div₀ (mul_nonneg hα.le (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hα.le)
        (mul_pos hc hD_pos) (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) hc.le)
    set z₁ : ℝ := z₀ + (Y + 1) / m
    have hz₀₁ : z₀ < z₁ := lt_add_of_pos_right z₀ (div_pos (by linarith [hr.pos_Y]) hm_pos)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope yBarP hz₀₁ hyBar_cont.continuousOn
      fun z _ ↦ (hode z (hall_supp z)).2.1.differentiableWithinAt
    have hprod := (le_div_iff₀ (sub_pos.mpr hz₀₁)).mp (hslope ▸ hderiv_ge ξ hξ.1.le)
    have hstep : m * (z₁ - z₀) = Y + 1 := by
      dsimp [z₁]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hm_pos.ne']
    linarith [(hyBar_mem z₀).1, (hyBar_mem z₁).2]
  set ℓ : ℝ := sInf S
  have hℓ_mem : yBarP ℓ = Y := hS_closed.csInf_mem hS_ne hS_bdd
  have hlt_ℓ : ∀ z < ℓ, yBarP z < Y := fun z hz ↦
    lt_of_le_of_ne (hyBar_mem z).2 fun heq ↦ not_le_of_gt hz (csInf_le hS_bdd heq)
  have hge_ℓ : ∀ z ≥ ℓ, yBarP z = Y := fun z₁ hz₁ ↦ by
    by_contra hne
    let T : Set ℝ := Set.Iic z₁ ∩ S; set a : ℝ := sSup T
    have hT_bdd : BddAbove T := ⟨z₁, fun _ hw ↦ hw.1⟩
    have ha_mem : a ∈ T := (isClosed_Iic.inter hS_closed).csSup_mem ⟨ℓ, hz₁, hℓ_mem⟩ hT_bdd
    have haY : yBarP a = Y := ha_mem.2
    have ha_lt : a < z₁ := lt_of_le_of_ne ha_mem.1 fun h_eq ↦ hne (h_eq ▸ haY)
    have hIoo_supp : ∀ w ∈ Set.Ioo a z₁, w ∈ Function.support ρP := fun w hw ↦
      (hsupp_iff w).mpr (lt_of_le_of_ne (hyBar_mem w).2 fun hwY ↦
        not_le_of_gt hw.1 (le_csSup hT_bdd ⟨hw.2.le, hwY⟩))
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope yBarP ha_lt hyBar_cont.continuousOn
      fun w hw ↦ (hode w (hIoo_supp w hw)).2.1.differentiableWithinAt
    have hdiff_pos := (div_pos_iff_of_pos_right (sub_pos.mpr ha_lt)).mp
      (hslope ▸ hy'_pos ξ (hIoo_supp ξ hξ))
    linarith [haY, (hyBar_mem z₁).2]
  have hsupp_eq : Function.support ρP = Set.Iio ℓ := by
    ext z; exact (hsupp_iff z).trans
      ⟨fun hy ↦ lt_of_not_ge fun hge ↦ hy.ne (hge_ℓ z hge), hlt_ℓ z⟩
  have hmono_y : StrictMonoOn yBarP (Set.Iio ℓ) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio ℓ) hyBar_cont.continuousOn fun z hz ↦ ?_
    rw [interior_Iio] at hz; exact hy'_pos z (hsupp_eq.symm ▸ hz)
  have hanti_ρ : StrictAntiOn ρP (Set.Iio ℓ) := fun z₁ hz₁ z₂ hz₂ hlt ↦ by
    rw [hρ z₁, hρ z₂]; exact mul_lt_mul_of_pos_left
      (hr.strictAntiOn (hyBar_mem z₁) (hyBar_mem z₂) (hmono_y hz₁ hz₂ hlt)) hρMax
  have hM_eq : ∀ z, twLeadingOrderMde κ_M p yBarP ρP z =
      ρMax * (p (yBarP z) * r (yBarP z) / κ_M) * (Set.Iio ℓ).indicator 1 z := fun z ↦ by
    by_cases hz : z ∈ Set.Iio ℓ
    · rw [Set.indicator_of_mem hz, Pi.one_apply, twLeadingOrderMde_apply, hρ z]; ring
    · rw [Set.indicator_of_notMem hz, mul_zero, twLeadingOrderMde_apply, hρ z,
        hge_ℓ z (le_of_not_gt hz), hr.at_end, mul_zero, mul_zero]
  have hE_eq : ∀ z, twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP) z =
      EMax * (1 - (Set.Iio ℓ).indicator 1 z) := fun z ↦ by
    rw [twLeadingOrderEcm_apply, support_twLeadingOrderMde hp hκ hyBar_mem, hsupp_eq]
  refine ⟨⟨ℓ, ⟨hℓ_mem, hlt_ℓ⟩, fun ℓ' ⟨h1, h2⟩ ↦ le_antisymm
    (by by_contra hlt; exact (h2 ℓ (lt_of_not_ge hlt)).ne hℓ_mem)
    (by by_contra hlt; exact (hlt_ℓ ℓ' (lt_of_not_ge hlt)).ne h1)⟩,
    ℓ, hℓ_mem, hlt_ℓ, hge_ℓ, hsupp_eq, hmono_y, hanti_ρ, hM_eq, hE_eq⟩

/-- Concrete invading-front travelling-wave witness on the quadratic model (`Y = 1`, `μ(y) = y^2`,
`r(y) = 1 - y^2`, `p(y) = pMin + ζ * y^2`) with prescribed front edge `ℓ ∈ ℝ`, jointly
instantiating `tw_unique_front_edge_and_profiles` and `tendsto_twDensity_atBot_rhoMax`. -/
theorem exists_quadratic_invading_travelling_wave_witness {α c ρMax κ_M EMax pMin ζ : ℝ}
    (ℓ : ℝ) (hα : 0 < α) (hc : 0 < c) (hρMax : 0 < ρMax) (hκ : 0 < κ_M) (hEMax : 0 < EMax)
    (hpMin : 0 < pMin) (hζ : 0 < ζ) :
    ∃ (r μ p yBarP ρP : ℝ → ℝ) (U : ℝ → ℝ → ℝ),
      IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧ IsMdeSecretionRate 1 pMin p ∧
      Continuous yBarP ∧ (∀ z, yBarP z ∈ Set.Icc 0 1) ∧ (∀ z, ρP z = ρMax * r (yBarP z)) ∧
      Tendsto yBarP atBot (𝓝 0) ∧ Tendsto ρP atBot (𝓝 ρMax) ∧
      (∀ z, StrictConcaveOn ℝ (Set.Icc 0 1) (U z) ∧ IsMaxOn (U z) (Set.Icc 0 1) (yBarP z)) ∧
      yBarP ℓ = 1 ∧ (∀ z < ℓ, yBarP z ∈ Set.Ioo 0 1) ∧ (∀ z ≥ ℓ, yBarP z = 1) ∧
      Function.support ρP = Set.Iio ℓ ∧ StrictMonoOn yBarP (Set.Iio ℓ) ∧
      StrictAntiOn ρP (Set.Iio ℓ) ∧
      (∀ z ∈ Function.support ρP, DifferentiableAt ℝ yBarP z ∧
        deriv (deriv (U z)) (yBarP z) = -1 ∧
        c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z)) ∧
      (∀ z, twLeadingOrderMde κ_M p yBarP ρP z =
        ρMax * (p (yBarP z) * r (yBarP z) / κ_M) * (Set.Iio ℓ).indicator 1 z) ∧
      (∀ z, twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP) z =
        EMax * (1 - (Set.Iio ℓ).indicator 1 z)) ∧
      (∀ z ≥ ℓ, 0 < twLeadingOrderEcm EMax (twLeadingOrderMde κ_M p yBarP ρP) z) := by
  let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2; let μ : ℝ → ℝ := fun y ↦ y ^ 2
  let p : ℝ → ℝ := fun y ↦ pMin + ζ * y ^ 2; set k : ℝ := 2 * α / c
  have hk : 0 < k := by positivity
  let yBarP : ℝ → ℝ := fun z ↦ if z < ℓ then Real.exp (k * (z - ℓ)) else 1
  let ρP : ℝ → ℝ := fun z ↦ ρMax * r (yBarP z)
  let U : ℝ → ℝ → ℝ := fun z y ↦ -(1 / 2 : ℝ) * (y - yBarP z) ^ 2
  have hr_shape : IsPhenotypeGrowthShape 1 r := isPhenotypeGrowthShape_one_sub_sq_witness
  have hp_inst : IsMdeSecretionRate 1 pMin p := isMdeSecretionRate_quad_witness hpMin hζ
  have hy_min : yBarP = fun z ↦ min 1 (Real.exp (k * (z - ℓ))) := by
    ext z; dsimp [yBarP]; split_ifs with hz
    · exact (min_eq_right
        (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk (sub_neg.mpr hz))).le).symm
    · exact (min_eq_left
        (Real.one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr (le_of_not_gt hz))))).symm
  have hy_cont : Continuous yBarP := hy_min ▸ continuous_const.min
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hy_Ioo : ∀ z < ℓ, yBarP z ∈ Set.Ioo 0 1 := fun z hz ↦ by
    dsimp [yBarP]; rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk (sub_neg.mpr hz))⟩
  have hy_ge : ∀ z ≥ ℓ, yBarP z = 1 := fun z hz ↦ by
    dsimp [yBarP]; exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hz hlt).elim
  have hy_mem : ∀ z, yBarP z ∈ Set.Icc 0 1 := fun z ↦
    if hz : z < ℓ then ⟨(hy_Ioo z hz).1.le, (hy_Ioo z hz).2.le⟩
    else (hy_ge z (le_of_not_gt hz)).symm ▸ ⟨zero_le_one, le_rfl⟩
  have hy_bot : Tendsto yBarP atBot (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ k * (z - ℓ)) atBot atBot :=
      Filter.Tendsto.const_mul_atBot hk (tendsto_id.atBot_add tendsto_const_nhds)
    refine (Real.tendsto_exp_atBot.comp hlin).congr'
      (Filter.Eventually.mono (Iio_mem_atBot ℓ) fun z hz ↦ ?_)
    dsimp [Function.comp_apply, yBarP]; exact (ite_eq_left_iff.mpr fun h ↦ (h hz).elim).symm
  have hρ_bot : Tendsto ρP atBot (𝓝 ρMax) := tendsto_twDensity_atBot_rhoMax hr_shape
    (Filter.Eventually.of_forall hy_mem) (Filter.Eventually.of_forall fun _ ↦ rfl) hy_bot
  have hsupp_Iio : ∀ z, z ∈ Function.support ρP ↔ z < ℓ := fun z ↦ by
    by_cases hz : z < ℓ
    · have hpos : 0 < ρP z :=
        mul_pos hρMax (hr_shape.pos_of_mem_Ico ⟨(hy_Ioo z hz).1.le, (hy_Ioo z hz).2⟩)
      simp [Function.mem_support, hpos.ne', hz]
    · simp [Function.mem_support, ρP, r, hy_ge z (le_of_not_gt hz), hz]
  have hqp := fun z ↦ quad_concave_phase_props (a := 1 / 2) (b := yBarP z) (by norm_num)
  have hode_on_supp : ∀ z ∈ Function.support ρP, 0 < yBarP z ∧ DifferentiableAt ℝ yBarP z ∧
      deriv (deriv (U z)) (yBarP z) = -1 ∧ deriv (deriv (U z)) (yBarP z) < 0 ∧
      c * deriv yBarP z = α * deriv r (yBarP z) / deriv (deriv (U z)) (yBarP z) := fun z hz ↦ by
    have hz_lt : z < ℓ := (hsupp_Iio z).mp hz
    have heq : yBarP =ᶠ[𝓝 z] fun w ↦ Real.exp (k * (w - ℓ)) :=
      Filter.Eventually.mono (Iio_mem_nhds hz_lt) fun w hw ↦ by
        dsimp [yBarP]; exact ite_eq_left_iff.mpr fun h ↦ (h hw).elim
    have hd_y : HasDerivAt yBarP (k * yBarP z) z :=
      (((((hasDerivAt_id z).sub_const ℓ).const_mul k).exp).congr_of_eventuallyEq heq).congr_deriv
        (by dsimp [yBarP]; rw [ite_eq_left_iff.mpr fun h ↦ (h hz_lt).elim]; ring)
    have hddU : deriv (deriv (U z)) (yBarP z) = -1 := by
      dsimp [U]; rw [(hqp z).2.1 (yBarP z)]; ring
    refine ⟨(hy_Ioo z hz_lt).1, hd_y.differentiableAt, hddU, by linarith, ?_⟩
    rw [hd_y.deriv, hddU, deriv_one_sub_sq (yBarP z)]; dsimp [k]; field_simp [hc.ne']
  have hnondeg : ∃ z₀ ∈ Function.support ρP, ∃ δ > 0, ∃ K > 0, ∀ z ∈ Function.support ρP, z₀ ≤ z →
      deriv r (yBarP z) ≤ -δ ∧ -K ≤ deriv (deriv (U z)) (yBarP z) := by
    refine ⟨ℓ - 1, (hsupp_Iio (ℓ - 1)).mpr (by linarith),
      2 * Real.exp (-k), by positivity, 1, one_pos, fun z hz hz₀ ↦ ?_⟩
    have hy_ge_exp : Real.exp (-k) ≤ yBarP z := by
      dsimp [yBarP]; rw [ite_eq_left_iff.mpr fun h ↦ (h ((hsupp_Iio z).mp hz)).elim]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨by rw [deriv_one_sub_sq (yBarP z)]; linarith, by rw [(hode_on_supp z hz).2.2.1]⟩
  obtain ⟨huniq, ℓ', hℓ'_Y, hlt_ℓ', _, hsupp_eq, hmono_y, hanti_ρ, hM_eq, hE_eq⟩ :=
    tw_unique_front_edge_and_profiles EMax hr_shape hp_inst hα hc hρMax hκ hy_cont hy_mem
      (fun _ ↦ rfl) hy_bot (fun z hz ↦ ⟨(hode_on_supp z hz).1, (hode_on_supp z hz).2.1,
        (hode_on_supp z hz).2.2.2.1, (hode_on_supp z hz).2.2.2.2⟩) hnondeg
  obtain rfl : ℓ' = ℓ :=
    huniq.unique ⟨hℓ'_Y, hlt_ℓ'⟩ ⟨hy_ge ℓ le_rfl, fun z hz ↦ (hy_Ioo z hz).2⟩
  refine ⟨r, μ, p, yBarP, ρP, U, hr_shape, isHaptotacticSensitivity_sq_witness, hp_inst,
    hy_cont, hy_mem, fun _ ↦ rfl, hy_bot, hρ_bot, fun z ↦ ⟨(hqp z).2.2.1, (hqp z).2.2.2.1⟩,
    hy_ge ℓ' le_rfl, hy_Ioo, hy_ge, hsupp_eq, hmono_y, hanti_ρ,
    fun z hz ↦ ⟨(hode_on_supp z hz).2.1, (hode_on_supp z hz).2.2.1, (hode_on_supp z hz).2.2.2.2⟩,
    hM_eq, hE_eq, fun z hz ↦ ?_⟩
  rw [hE_eq z, Set.indicator_of_notMem (not_lt_of_ge hz), sub_zero, mul_one]; exact hEMax

end Papers.arxiv_2310_19933
