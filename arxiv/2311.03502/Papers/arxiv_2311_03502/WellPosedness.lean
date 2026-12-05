module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Well-Posedness of the Short-Horizon Mean Field Game and Equilibrium Map

This module formalizes Section 1.1 and Section 2.1 of
Graber, Matter, Morales, and North (2023), establishing existence, uniqueness, Lipschitz
sensitivity, and Wasserstein continuity of the equilibrium map `E : 𝒫₁(ℝ^d) → 𝒫₁(ℝ^d)` for short
time horizons `0 < t ≤ t* < 1 / (λ₁(G) + L₁)`:

1. **Canonical Wasserstein carrier & cost functional**: `W1Space d` abbreviates
   `TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))`, equipped with the `1`-Wasserstein
   metric and completeness, and `finalCost G t x y m` models
   `J_t(x, y, m) = ‖x - y‖² / (2 * t) + G(y, m)`.
2. **Regularity and hypomonotonicity of the terminal coupling**:
   `HasRegularFinalCost G` encodes joint continuity, `C²` spatial regularity, `L₁`-Lipschitz
   continuity of `D_x G` in `W₁`, global bounds on `D_x G` and `D²_{xx} G`, and lower
   semidefiniteness `D²_{xx} G(x, m) + λ₁(G) I ≥ 0`.
3. **Unique best response (`\label{thm:well-posed}`, part 1)**: via strong convexity and
   coercivity of `y ↦ J_t(x, y, m)`, `bestResponse G t m x` is the unique global minimizer of
   `finalCost G t x · m`, uniquely characterized by `y + t • gradG G y m = x`,
   is `(1 - t * λ₁)⁻¹`-Lipschitz in `x`, and is `(t * L₁) / (1 - t * λ₁)`-Lipschitz in `m`.
4. **Contraction & continuity of the equilibrium map (`\label{thm:well-posed}`, parts 2–3)**:
   `mfgOperator G t m₀` (`F_{m₀}(m) = (y_t^m)_# m₀`) is a strict contraction on `W1Space d` with
   contraction factor `α(t) = (t * L₁) / (1 - t * λ₁) < 1`, yielding the unique equilibrium
   `equilibriumMap G t m₀`, its global Lipschitz continuity in `W₁`, and the iterated dynamical
   system `iteratedEquilibrium G t m₀ k`.

## Main declarations

- `Papers.arxiv_2311_03502.W1Space`, `Papers.arxiv_2311_03502.diracW1`,
  `Papers.arxiv_2311_03502.finalCost`, `Papers.arxiv_2311_03502.gradG`.
- `Papers.arxiv_2311_03502.HasRegularFinalCost`,
  `Papers.arxiv_2311_03502.HasRegularFinalCost.lipConst`,
  `Papers.arxiv_2311_03502.HasRegularFinalCost.hypomonotoneConst`,
  `Papers.arxiv_2311_03502.HasRegularFinalCost.inner_gradG_sub_ge`.
- `Papers.arxiv_2311_03502.bestResponse`, `Papers.arxiv_2311_03502.bestResponse_spec`,
  `Papers.arxiv_2311_03502.eq_bestResponse_of_critPt`,
  `Papers.arxiv_2311_03502.isMinOn_bestResponse`,
  `Papers.arxiv_2311_03502.finalCost_bestResponse_lt_of_ne`,
  `Papers.arxiv_2311_03502.lipschitzWith_bestResponse`,
  `Papers.arxiv_2311_03502.norm_bestResponse_sub_bestResponse_le`.
- `Papers.arxiv_2311_03502.contractionFactor`,
  `Papers.arxiv_2311_03502.contractionFactor_lt_one`,
  `Papers.arxiv_2311_03502.mfgOperator`,
  `Papers.arxiv_2311_03502.contractingWith_mfgOperator`,
  `Papers.arxiv_2311_03502.equilibriumMap`,
  `Papers.arxiv_2311_03502.mfgOperator_equilibriumMap`,
  `Papers.arxiv_2311_03502.eq_equilibriumMap_of_isFixedPt`,
  `Papers.arxiv_2311_03502.lipschitzWith_equilibriumMap`,
  `Papers.arxiv_2311_03502.tendsto_equilibriumMap`,
  `Papers.arxiv_2311_03502.iteratedEquilibrium`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.03502v1`):
- Section 1 (`\label{eq:dynamical system}`, lines 144–165) & Section 1.1 (`\label{Gassum}`,
  lines 213–222): `W1Space`, `finalCost`, `gradG`, `HasRegularFinalCost`, `iteratedEquilibrium`.
- Section 2.1 (`\label{thm:well-posed}`, lines 231–335):
  `bestResponse`, `bestResponse_spec`, `isMinOn_bestResponse`, `finalCost_bestResponse_lt_of_ne`,
  `norm_bestResponse_sub_bestResponse_le`, `contractingWith_mfgOperator`, `equilibriumMap`,
  `mfgOperator_equilibriumMap`, `lipschitzWith_equilibriumMap`, `tendsto_equilibriumMap`.

## Formalization Notes

In `main.tex` (line 145), the display equation for `J_t(x, y, m)`
contains a typographical slip writing `G(x, m)` instead of `G(y, m)`, whereas lines 147 and 247
(`D_y[J_t(x, y, m)] = (y - x) / t + D_y G(y, m) = 0`) confirm the intended formula
`J_t(x, y, m) = ‖x - y‖² / (2 * t) + G(y, m)` implemented in `finalCost`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2311_03502

/-! ### 1. Wasserstein Space, Cost Functional, and Coupling Regularity -/

section Definitions

/-- Canonical `1`-Wasserstein space `𝒫₁(ℝ^d)` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev W1Space (d : ℕ) :=
  TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))

/-- Dirac probability measure at `x : EuclideanSpace ℝ (Fin d)` viewed in `W1Space d`. -/
def diracW1 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : W1Space d :=
  TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba x)
    (TauCeti.hasFiniteMoment_dirac 1 x)

/-- Terminal-coupled quadratic movement cost `J_t(x, y, m) = ‖x - y‖² / (2 * t) + G(y, m)`. -/
def finalCost {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (m : W1Space d) : ℝ :=
  ‖x - y‖ ^ 2 / (2 * t) + G y m

/-- Definitional unfolding of `finalCost`. -/
theorem finalCost_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    finalCost G t x y m = ‖x - y‖ ^ 2 / (2 * t) + G y m :=
  rfl

/-- Spatial gradient `D_x G(x, m)` represented in `EuclideanSpace ℝ (Fin d)` via Riesz duality. -/
def gradG {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fun z ↦ G z m) x)

/-- Definitional unfolding of `gradG`. -/
theorem gradG_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    gradG G x m =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun z ↦ G z m) x) :=
  rfl

/-- Inner product pairing with `gradG G x m` equals the Fréchet derivative `fderiv ℝ (G · m) x`. -/
@[simp]
theorem inner_gradG {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    inner ℝ (gradG G x m) v = fderiv ℝ (fun z ↦ G z m) x v := by
  rw [gradG_def, InnerProductSpace.toDual_symm_apply]

/-- Regularity, Lipschitz, boundedness, and semiconvexity assumptions on the
terminal coupling `G : ℝ^d × 𝒫₁(ℝ^d) → ℝ`. -/
structure HasRegularFinalCost {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ) : Prop where
  /-- `G` is jointly continuous in `(x, m)`. -/
  continuous_uncurry : Continuous (Function.uncurry G)
  /-- `x ↦ G x m` is twice continuously differentiable for every `m`. -/
  contDiff_left : ∀ m : W1Space d, ContDiff ℝ 2 (fun x ↦ G x m)
  /-- `D_x G(x, m)` is `L₁`-Lipschitz with respect to `m` in the `W₁` metric. -/
  exists_lipschitz_grad :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (m m' : W1Space d),
      ‖gradG G x m - gradG G x m'‖ ≤ L₁ * dist m m'
  /-- `D_x G` is globally bounded. -/
  exists_bounded_grad :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d),
      ‖gradG G x m‖ ≤ M₁
  /-- `D²_{xx} G` is globally bounded. -/
  exists_bounded_hessian :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d),
      ‖fderiv ℝ (fun z ↦ gradG G z m) x‖ ≤ M₂
  /-- `D²_{xx} G(x, m) + λ₁ I ≥ 0` uniformly in `(x, m)` for some `λ₁ ≥ 0`. -/
  exists_hypomonotone_hessian :
    ∃ lam₁ : ℝ, 0 ≤ lam₁ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d)
      (v : EuclideanSpace ℝ (Fin d)),
      0 ≤ inner ℝ v (fderiv ℝ (fun z ↦ gradG G z m) x v) + lam₁ * ‖v‖ ^ 2

end Definitions

/-! ### 2. Constants and Integrated Hypomonotonicity from `HasRegularFinalCost` -/

section RegularityAPI

private lemma nonneg_sub_zero_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' s) :
    0 ≤ f 1 - f 0 := by
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (a := 0) (b := 1)
    (fun s _ ↦ (hf s).continuousAt.neg.continuousWithinAt)
    (fun s hs ↦ (hf s).neg.hasDerivWithinAt)
    le_rfl
    continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (-f 0)).hasDerivWithinAt)
    (fun s hs ↦ neg_nonpos.mpr (hf' s hs))
    (Set.right_mem_Icc.mpr zero_le_one)
  linarith

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Chosen Lipschitz constant `L₁ ≥ 0` of `m ↦ D_x G(x, m)` in `W₁`. -/
def HasRegularFinalCost.lipConst (hG : HasRegularFinalCost G) : ℝ :=
  Classical.choose hG.exists_lipschitz_grad

/-- Nonnegativity of `hG.lipConst`. -/
theorem HasRegularFinalCost.lipConst_nonneg (hG : HasRegularFinalCost G) :
    0 ≤ hG.lipConst :=
  (Classical.choose_spec hG.exists_lipschitz_grad).1

/-- `L₁`-Lipschitz bound for `m ↦ gradG G x m`. -/
theorem HasRegularFinalCost.norm_gradG_sub_le (hG : HasRegularFinalCost G)
    (x : EuclideanSpace ℝ (Fin d)) (m m' : W1Space d) :
    ‖gradG G x m - gradG G x m'‖ ≤ hG.lipConst * dist m m' :=
  (Classical.choose_spec hG.exists_lipschitz_grad).2 x m m'

/-- Chosen uniform bound `M₁ ≥ 0` on `‖gradG G x m‖`. -/
def HasRegularFinalCost.gradBound (hG : HasRegularFinalCost G) : ℝ :=
  Classical.choose hG.exists_bounded_grad

/-- Nonnegativity of `hG.gradBound`. -/
theorem HasRegularFinalCost.gradBound_nonneg (hG : HasRegularFinalCost G) :
    0 ≤ hG.gradBound :=
  (Classical.choose_spec hG.exists_bounded_grad).1

/-- Uniform bound `‖gradG G x m‖ ≤ hG.gradBound`. -/
theorem HasRegularFinalCost.norm_gradG_le (hG : HasRegularFinalCost G)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    ‖gradG G x m‖ ≤ hG.gradBound :=
  (Classical.choose_spec hG.exists_bounded_grad).2 x m

/-- Chosen semiconvexity constant `λ₁(G) ≥ 0` with `D²_{xx} G + λ₁(G) I ≥ 0`. -/
def HasRegularFinalCost.hypomonotoneConst (hG : HasRegularFinalCost G) : ℝ :=
  Classical.choose hG.exists_hypomonotone_hessian

/-- Nonnegativity of `hG.hypomonotoneConst`. -/
theorem HasRegularFinalCost.hypomonotoneConst_nonneg (hG : HasRegularFinalCost G) :
    0 ≤ hG.hypomonotoneConst :=
  (Classical.choose_spec hG.exists_hypomonotone_hessian).1

/-- Second-order lower bound `0 ≤ ⟪v, D(gradG G · m) x v⟫ + λ₁(G) ‖v‖²`. -/
theorem HasRegularFinalCost.inner_hess_add_nonneg (hG : HasRegularFinalCost G)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ v (fderiv ℝ (fun z ↦ gradG G z m) x v) +
      hG.hypomonotoneConst * ‖v‖ ^ 2 :=
  (Classical.choose_spec hG.exists_hypomonotone_hessian).2 x m v

/-- Spatial differentiability of `x ↦ G x m`. -/
theorem HasRegularFinalCost.hasFDerivAt_left (hG : HasRegularFinalCost G)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    HasFDerivAt (fun z ↦ G z m)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradG G x m)) x := by
  rw [gradG_def, LinearIsometryEquiv.apply_symm_apply]
  exact ((hG.contDiff_left m).differentiable (by decide)).differentiableAt.hasFDerivAt

/-- Spatial differentiability of `x ↦ gradG G x m`. -/
theorem HasRegularFinalCost.differentiable_gradG (hG : HasRegularFinalCost G)
    (m : W1Space d) : Differentiable ℝ (fun x ↦ gradG G x m) := by
  have h1 : Differentiable ℝ (fun x ↦ fderiv ℝ (fun z ↦ G z m) x) :=
    ((hG.contDiff_left m).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiable.comp h1

/-- First-order hypomonotonicity of `gradG`:
`0 ≤ ⟪gradG G x m - gradG G y m, x - y⟫ + λ₁(G) ‖x - y‖²`. -/
theorem HasRegularFinalCost.inner_gradG_sub_ge (hG : HasRegularFinalCost G)
    (x y : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    0 ≤ inner ℝ (gradG G x m - gradG G y m) (x - y) +
      hG.hypomonotoneConst * ‖x - y‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y + s • v
  let h : ℝ → ℝ := fun s ↦ inner ℝ v (gradG G (γ s) m) + hG.hypomonotoneConst * ‖v‖ ^ 2 * s
  have hγ : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add y
  have hh : ∀ s : ℝ, HasDerivAt h
      (inner ℝ v (fderiv ℝ (fun z ↦ gradG G z m) (γ s) v) +
        hG.hypomonotoneConst * ‖v‖ ^ 2) s := fun s ↦ by
    have hg : HasDerivAt (fun t ↦ gradG G (γ t) m)
        ((fderiv ℝ (fun z ↦ gradG G z m) (γ s)) v) s :=
      ((hG.differentiable_gradG m (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ s)
    have hinner : HasDerivAt (fun t ↦ inner ℝ v (gradG G (γ t) m))
        (inner ℝ v ((fderiv ℝ (fun z ↦ gradG G z m) (γ s)) v)) s :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt).comp_hasDerivAt s hg
    have hlin : HasDerivAt (fun t : ℝ ↦ hG.hypomonotoneConst * ‖v‖ ^ 2 * t)
        (hG.hypomonotoneConst * ‖v‖ ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul (hG.hypomonotoneConst * ‖v‖ ^ 2)
    exact hinner.add hlin
  have hmono := nonneg_sub_zero_of_hasDerivAt_nonneg hh fun s _ ↦
    hG.inner_hess_add_nonneg (γ s) m v
  have hγ1 : γ 1 = x := by simp [γ, v]
  have hγ0 : γ 0 = y := by simp [γ]
  have hdiff : h 1 - h 0 =
      inner ℝ (gradG G x m - gradG G y m) (x - y) + hG.hypomonotoneConst * ‖x - y‖ ^ 2 := by
    simp only [h, hγ1, hγ0, real_inner_comm v, inner_sub_left, inner_sub_right, v]
    ring
  linarith

end RegularityAPI

/-! ### 3. Short-Horizon Well-Posedness & Best Response (`\label{thm:well-posed}`, Part 1) -/

section BestResponse

private lemma nonneg_sub_zero_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' s) :
    0 ≤ f 1 - f 0 := by
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (a := 0) (b := 1)
    (fun s _ ↦ (hf s).continuousAt.neg.continuousWithinAt)
    (fun s hs ↦ (hf s).neg.hasDerivWithinAt)
    le_rfl
    continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (-f 0)).hasDerivWithinAt)
    (fun s hs ↦ neg_nonpos.mpr (hf' s hs))
    (Set.right_mem_Icc.mpr zero_le_one)
  linarith

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Time-step condition `0 < t` and `t * (λ₁(G) + L₁) < 1`, equivalent to
`0 < t ≤ t* < 1 / (λ₁(G) + L₁)`. -/
theorem time_mul_sum_lt_one_of_le_of_lt_inv (hG : HasRegularFinalCost G)
    {t tstar : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ tstar)
    (htstar : tstar < 1 / (hG.hypomonotoneConst + hG.lipConst)) :
    t * (hG.hypomonotoneConst + hG.lipConst) < 1 := by
  have hsum_nonneg : 0 ≤ hG.hypomonotoneConst + hG.lipConst :=
    add_nonneg hG.hypomonotoneConst_nonneg hG.lipConst_nonneg
  rcases hsum_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact zero_lt_one
  · have htstar_pos : 0 < tstar := ht_pos.trans_le ht_le
    have htstar_mul : tstar * (hG.hypomonotoneConst + hG.lipConst) < 1 :=
      (lt_div_iff₀ hpos).mp htstar
    exact (mul_le_mul_of_nonneg_right ht_le hsum_nonneg).trans_lt htstar_mul

/-- Under `t * (λ₁(G) + L₁) < 1`, we have `t * λ₁(G) < 1`. -/
theorem time_mul_hypomonotoneConst_lt_one (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1) :
    t * hG.hypomonotoneConst < 1 := by
  have hL : 0 ≤ t * hG.lipConst := mul_nonneg ht_pos.le hG.lipConst_nonneg
  linarith

private lemma hasFDerivAt_finalCost_snd (hG : HasRegularFinalCost G)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    HasFDerivAt (fun z ↦ finalCost G t x z m)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((1 / t) • (y - x) + gradG G y m)) y := by
  have h1 : HasFDerivAt (fun z ↦ x - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).const_sub x
  have hnorm : HasFDerivAt (fun z ↦ ‖x - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • (y - x))) y := by
    convert h1.norm_sq using 1
    ext w
    simp [real_inner_comm w, sub_eq_add_neg]
  have hquad : HasFDerivAt (fun z ↦ ‖x - z‖ ^ 2 / (2 * t))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((1 / t) • (y - x))) y := by
    by_cases ht0 : t = 0
    · subst ht0
      simpa [div_zero] using hasFDerivAt_const (0 : ℝ) y
    · have hmul : HasFDerivAt (fun z ↦ (2 * t)⁻¹ * ‖x - z‖ ^ 2)
          ((2 * t)⁻¹ •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • (y - x))) y :=
        hnorm.const_mul (2 * t)⁻¹
      have hfn : (fun z ↦ (2 * t)⁻¹ * ‖x - z‖ ^ 2) = fun z ↦ ‖x - z‖ ^ 2 / (2 * t) := by
        ext z
        rw [div_eq_inv_mul]
      rw [hfn] at hmul
      convert hmul using 1
      ext w
      simp
      field_simp [ht0]
  exact (hquad.add (hG.hasFDerivAt_left y m)).congr_fderiv
    (by ext w; simp)

private lemma finalCost_strong_convex_lower_bound (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (x y₀ y : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    finalCost G t x y₀ m + inner ℝ ((1 / t) • (y₀ - x) + gradG G y₀ m) (y - y₀) +
      ((1 / t - hG.hypomonotoneConst) / 2) * ‖y - y₀‖ ^ 2 ≤
        finalCost G t x y m := by
  let v : EuclideanSpace ℝ (Fin d) := y - y₀
  let c : ℝ := 1 / t - hG.hypomonotoneConst
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [sub_pos, lt_div_iff₀ ht_pos]
    linarith
  let g₀ : EuclideanSpace ℝ (Fin d) := (1 / t) • (y₀ - x) + gradG G y₀ m
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y₀ + s • v
  let φ : ℝ → ℝ := fun s ↦ finalCost G t x (γ s) m - finalCost G t x y₀ m -
    s * inner ℝ g₀ v - (c / 2) * ‖v‖ ^ 2 * s ^ 2
  have hγ : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add y₀
  have hφ : ∀ s : ℝ, HasDerivAt φ
      (inner ℝ ((1 / t) • (γ s - x) + gradG G (γ s) m) v -
        inner ℝ g₀ v - c * ‖v‖ ^ 2 * s) s := fun s ↦ by
    have hf := (hasFDerivAt_finalCost_snd hG t x (γ s) m).comp_hasDerivAt s (hγ s)
    have hlin : HasDerivAt (fun u : ℝ ↦ u * inner ℝ g₀ v) (1 * inner ℝ g₀ v) s :=
      (hasDerivAt_id s).mul_const _
    have hquad : HasDerivAt (fun u : ℝ ↦ (c / 2) * ‖v‖ ^ 2 * u ^ 2)
        ((c / 2) * ‖v‖ ^ 2 * ((2 : ℕ) * s ^ (2 - 1))) s :=
      (hasDerivAt_pow 2 s).const_mul ((c / 2) * ‖v‖ ^ 2)
    exact (((hf.sub_const (finalCost G t x y₀ m)).sub hlin).sub hquad).congr_deriv
      (by simp [gradG, inner_add_left, inner_sub_left, inner_smul_left]; ring)
  have hderiv_nonneg : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      0 ≤ inner ℝ ((1 / t) • (γ s - x) + gradG G (γ s) m) v -
        inner ℝ g₀ v - c * ‖v‖ ^ 2 * s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [γ, g₀]
    · have hγs_sub : γ s - y₀ = s • v := by simp [γ]
      have hsplit : inner ℝ ((1 / t) • (γ s - x) + gradG G (γ s) m) v - inner ℝ g₀ v =
          (1 / t) * inner ℝ (s • v) v + inner ℝ (gradG G (γ s) m - gradG G y₀ m) v := by
        have hvec : (1 / t) • (γ s - x) + gradG G (γ s) m - g₀ =
            (1 / t) • (s • v) + (gradG G (γ s) m - gradG G y₀ m) := by
          dsimp [g₀]
          rw [← hγs_sub]
          module
        rw [← inner_sub_left, hvec, inner_add_left, inner_smul_left]
        simp
      have hhypo := hG.inner_gradG_sub_ge (γ s) y₀ m
      rw [hγs_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le] at hhypo
      have hhypo_div : 0 ≤ inner ℝ (gradG G (γ s) m - gradG G y₀ m) v +
          hG.hypomonotoneConst * s * ‖v‖ ^ 2 := by
        have hmul : 0 ≤ s * (inner ℝ (gradG G (γ s) m - gradG G y₀ m) v +
            hG.hypomonotoneConst * s * ‖v‖ ^ 2) := by
          convert hhypo using 1
          ring
        exact nonneg_of_mul_nonneg_right hmul hs_pos
      rw [hsplit, inner_smul_left]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, c]
      nlinarith [sq_nonneg ‖v‖]
  have hφ_nonneg := nonneg_sub_zero_of_hasDerivAt_nonneg' hφ hderiv_nonneg
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = finalCost G t x y m - finalCost G t x y₀ m -
      inner ℝ g₀ v - (c / 2) * ‖v‖ ^ 2 := by
    have hγ1 : γ 1 = y := by simp [γ, v]
    simp [φ, hγ1]
  linarith

/-- Existence and uniqueness of the minimizer of `y ↦ finalCost G t x y m` when
`0 < t` and `t * λ₁(G) < 1` (`\label{thm:well-posed}`, part 1). -/
theorem existsUnique_minimizer_finalCost (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (x : EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    ∃! ystar : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun y ↦ finalCost G t x y m) Set.univ ystar := by
  let c : ℝ := 1 / t - hG.hypomonotoneConst
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [sub_pos, lt_div_iff₀ ht_pos]
    linarith
  let g₀ : EuclideanSpace ℝ (Fin d) := (1 / t) • (0 - x) + gradG G 0 m
  let R : ℝ := 2 * ‖g₀‖ / c + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ 2 * ‖g₀‖ / c := by positivity
    linarith
  have hcont : Continuous (fun y ↦ finalCost G t x y m) := by
    unfold finalCost
    have hG_cont : Continuous (fun y ↦ G y m) :=
      hG.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
    fun_prop
  obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_pos.le) hcont.continuousOn
  have hystar_global : IsMinOn (fun y ↦ finalCost G t x y m) Set.univ ystar := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hystar_min hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hlb := finalCost_strong_convex_lower_bound hG ht_pos ht_lam x 0 y m
      simp only [sub_zero] at hlb
      have hcs : -‖g₀‖ * ‖y‖ ≤ inner ℝ g₀ y := by
        have h := abs_real_inner_le_norm g₀ y
        linarith [(abs_le.mp h).1]
      have hquad_pos : 0 < ((c / 2) * ‖y‖ - ‖g₀‖) * ‖y‖ := by
        have h1 : 0 < (c / 2) * ‖y‖ - ‖g₀‖ := by
          have : 2 * ‖g₀‖ / c < ‖y‖ := by linarith
          have hmul : ‖g₀‖ * 2 < c * ‖y‖ := by
            have hlt := (div_lt_iff₀ hc_pos).mp this
            linarith
          linarith
        exact mul_pos h1 (hR_pos.trans hy)
      have h0_lt : finalCost G t x 0 m < finalCost G t x y m := by
        dsimp [c, g₀] at hlb hcs hquad_pos ⊢
        nlinarith
      exact (hystar_min (Metric.mem_closedBall.mpr (by simp [hR_pos.le]))).trans h0_lt.le
  refine ⟨ystar, hystar_global, fun y' hy' ↦ ?_⟩
  have hcrit : (1 / t) • (ystar - x) + gradG G ystar m = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [map_zero]
    ext w
    have hmin_line : IsLocalMin (fun s : ℝ ↦ finalCost G t x (ystar + s • w) m) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa using hystar_global (Set.mem_univ (ystar + s • w))
    have hd_line : HasDerivAt (fun s : ℝ ↦ finalCost G t x (ystar + s • w) m)
        (inner ℝ ((1 / t) • (ystar - x) + gradG G ystar m) w) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ ystar + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ystar
      have hcomp :=
        (hasFDerivAt_finalCost_snd hG t x (ystar + (0 : ℝ) • w) m).comp_hasDerivAt 0 hline
      have heq_fn : ((fun z ↦ finalCost G t x z m) ∘ fun s : ℝ ↦ ystar + s • w) =
          fun s : ℝ ↦ finalCost G t x (ystar + s • w) m := rfl
      rw [heq_fn, zero_smul, add_zero] at hcomp
      exact hcomp
    exact hmin_line.hasDerivAt_eq_zero hd_line
  have hlb' := finalCost_strong_convex_lower_bound hG ht_pos ht_lam x ystar y' m
  rw [hcrit, inner_zero_left, add_zero] at hlb'
  have hle : finalCost G t x y' m ≤ finalCost G t x ystar m := hy' (Set.mem_univ ystar)
  have hnorm_sq : ‖y' - ystar‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖y' - ystar‖]
  have hnorm_zero : ‖y' - ystar‖ = 0 := by
    nlinarith [norm_nonneg (y' - ystar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Unique best-response map `y_t^m(x) = argmin_y J_t(x, y, m)` (`\label{thm:well-posed}`,
part 1). -/
def bestResponse {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (fun y ↦ IsMinOn (fun z ↦ finalCost G t x z m) Set.univ y)

/-- `bestResponse G t m x` is a global minimizer of `y ↦ finalCost G t x y m`. -/
theorem isMinOn_bestResponse (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun y ↦ finalCost G t x y m) Set.univ (bestResponse G t m x) :=
  Classical.epsilon_spec (existsUnique_minimizer_finalCost hG ht_pos ht_lam x m).exists

/-- Strict global optimality of `bestResponse G t m x` over every `y ≠ bestResponse G t m x`. -/
theorem finalCost_bestResponse_lt_of_ne (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) {x y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ bestResponse G t m x) :
    finalCost G t x (bestResponse G t m x) m < finalCost G t x y m := by
  have hmin := isMinOn_bestResponse hG ht_pos ht_lam m x
  refine lt_of_le_of_ne (hmin (Set.mem_univ y)) fun heq ↦ hy ?_
  have hy_min : IsMinOn (fun z ↦ finalCost G t x z m) Set.univ y := fun z _ ↦
    heq.symm.trans_le (hmin (Set.mem_univ z))
  exact (existsUnique_minimizer_finalCost hG ht_pos ht_lam x m).unique hy_min hmin

/-- First-order Euler–Lagrange equation:
`bestResponse G t m x + t • gradG G (bestResponse G t m x) m = x`. -/
theorem bestResponse_spec (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    bestResponse G t m x + t • gradG G (bestResponse G t m x) m = x := by
  set ystar := bestResponse G t m x
  have hmin := isMinOn_bestResponse hG ht_pos ht_lam m x
  have hcrit : (1 / t) • (ystar - x) + gradG G ystar m = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [map_zero]
    ext w
    have hmin_line : IsLocalMin (fun s : ℝ ↦ finalCost G t x (ystar + s • w) m) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa using hmin (Set.mem_univ (ystar + s • w))
    have hd_line : HasDerivAt (fun s : ℝ ↦ finalCost G t x (ystar + s • w) m)
        (inner ℝ ((1 / t) • (ystar - x) + gradG G ystar m) w) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ ystar + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ystar
      have hcomp :=
        (hasFDerivAt_finalCost_snd hG t x (ystar + (0 : ℝ) • w) m).comp_hasDerivAt 0 hline
      have heq_fn : ((fun z ↦ finalCost G t x z m) ∘ fun s : ℝ ↦ ystar + s • w) =
          fun s : ℝ ↦ finalCost G t x (ystar + s • w) m := rfl
      rw [heq_fn, zero_smul, add_zero] at hcomp
      exact hcomp
    exact hmin_line.hasDerivAt_eq_zero hd_line
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ t • v) hcrit
  simp only [smul_add, smul_smul, one_div, mul_inv_cancel₀ ht_pos.ne', one_smul, smul_zero] at hmul
  rw [← sub_eq_zero]
  convert hmul using 1
  module

/-- Uniqueness of solutions to `y + t • gradG G y m = x`: any critical point coincides with
`bestResponse G t m x`. -/
theorem eq_bestResponse_of_critPt (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y + t • gradG G y m = x) :
    y = bestResponse G t m x := by
  have hcrit : (1 / t) • (y - x) + gradG G y m = 0 := by
    have hsub : y - x = -(t • gradG G y m) := by
      rw [← sub_eq_zero]
      convert congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v - x) hy using 1
      · module
      · simp
    rw [hsub, smul_neg, smul_smul, one_div, inv_mul_cancel₀ ht_pos.ne', one_smul, neg_add_cancel]
  have hlb := finalCost_strong_convex_lower_bound hG ht_pos ht_lam x y (bestResponse G t m x) m
  rw [hcrit, inner_zero_left, add_zero] at hlb
  have hmin : finalCost G t x (bestResponse G t m x) m ≤ finalCost G t x y m :=
    isMinOn_bestResponse hG ht_pos ht_lam m x (Set.mem_univ y)
  have hc_pos : 0 < 1 / t - hG.hypomonotoneConst := by
    rw [sub_pos, lt_div_iff₀ ht_pos]
    linarith
  have hnorm_sq : ‖bestResponse G t m x - y‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖bestResponse G t m x - y‖]
  have hnorm_zero : ‖bestResponse G t m x - y‖ = 0 := by
    nlinarith [norm_nonneg (bestResponse G t m x - y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Displacement bound `‖bestResponse G t m x - x‖ ≤ t * gradBound`. -/
theorem norm_bestResponse_sub_self_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bestResponse G t m x - x‖ ≤ t * hG.gradBound := by
  have hspec := bestResponse_spec hG ht_pos ht_lam m x
  have hsub : bestResponse G t m x - x = -(t • gradG G (bestResponse G t m x) m) := by
    rw [← sub_eq_zero]
    convert congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v - x) hspec using 1
    · module
    · simp
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
  exact mul_le_mul_of_nonneg_left (hG.norm_gradG_le _ m) ht_pos.le

/-- Spatial Lipschitz continuity of `bestResponse G t m` with constant `(1 - t * λ₁(G))⁻¹`. -/
theorem lipschitzWith_bestResponse (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) :
    LipschitzWith ⟨(1 - t * hG.hypomonotoneConst)⁻¹,
        inv_nonneg.mpr (sub_nonneg.mpr ht_lam.le)⟩
      (bestResponse G t m) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set y := bestResponse G t m x
  set y' := bestResponse G t m x'
  have h1 := bestResponse_spec hG ht_pos ht_lam m x
  have h2 := bestResponse_spec hG ht_pos ht_lam m x'
  have hdiff : (y - y') + t • (gradG G y m - gradG G y' m) = x - x' := by
    convert congrArg₂ (· - ·) h1 h2 using 1
    rw [smul_sub]
    module
  have hinner_eq : inner ℝ (y - y') (x - x') =
      ‖y - y'‖ ^ 2 + t * inner ℝ (gradG G y m - gradG G y' m) (y - y') := by
    rw [← hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (y - y')]
  have hhypo := hG.inner_gradG_sub_ge y y' m
  have hlow : (1 - t * hG.hypomonotoneConst) * ‖y - y'‖ ^ 2 ≤ inner ℝ (y - y') (x - x') := by
    nlinarith
  have hup : inner ℝ (y - y') (x - x') ≤ ‖y - y'‖ * ‖x - x'‖ :=
    real_inner_le_norm (y - y') (x - x')
  have hden_pos : 0 < 1 - t * hG.hypomonotoneConst := sub_pos.mpr ht_lam
  rcases eq_or_ne (y - y') 0 with hy0 | hy_ne
  · simp only [hy0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (norm_nonneg _)
  · have hnorm_pos : 0 < ‖y - y'‖ := norm_pos_iff.mpr hy_ne
    have hmul : (1 - t * hG.hypomonotoneConst) * ‖y - y'‖ ≤ ‖x - x'‖ := by
      nlinarith
    calc ‖y - y'‖
        = (1 - t * hG.hypomonotoneConst)⁻¹ * ((1 - t * hG.hypomonotoneConst) * ‖y - y'‖) := by
            field_simp [hden_pos.ne']
      _ ≤ (1 - t * hG.hypomonotoneConst)⁻¹ * ‖x - x'‖ :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden_pos.le)

/-- Contraction factor `α(t) = (t * L₁) / (1 - t * λ₁(G))` of the MFG fixed-point operator. -/
def contractionFactor (hG : HasRegularFinalCost G) (t : ℝ) : ℝ :=
  t * hG.lipConst / (1 - t * hG.hypomonotoneConst)

/-- Nonnegativity of `contractionFactor hG t` when `0 < t` and `t * λ₁(G) < 1`. -/
theorem contractionFactor_nonneg (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1) :
    0 ≤ contractionFactor hG t := by
  unfold contractionFactor
  have hnum : 0 ≤ t * hG.lipConst := mul_nonneg ht_pos.le hG.lipConst_nonneg
  have hden : 0 < 1 - t * hG.hypomonotoneConst := sub_pos.mpr ht_lam
  exact div_nonneg hnum hden.le

/-- Strict contraction bound `contractionFactor hG t < 1` when `t * (λ₁(G) + L₁) < 1`. -/
theorem contractionFactor_lt_one (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1) :
    contractionFactor hG t < 1 := by
  unfold contractionFactor
  have ht_lam : t * hG.hypomonotoneConst < 1 := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  rw [div_lt_one (sub_pos.mpr ht_lam)]
  linarith

/-- Measure sensitivity of `bestResponse G t · x`:
`‖bestResponse G t m x - bestResponse G t m' x‖ ≤ contractionFactor hG t * dist m m'`. -/
theorem norm_bestResponse_sub_bestResponse_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m m' : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bestResponse G t m x - bestResponse G t m' x‖ ≤ contractionFactor hG t * dist m m' := by
  set y := bestResponse G t m x
  set y' := bestResponse G t m' x
  have h1 := bestResponse_spec hG ht_pos ht_lam m x
  have h2 := bestResponse_spec hG ht_pos ht_lam m' x
  have hdiff : y - y' =
      -(t • ((gradG G y m - gradG G y m') + (gradG G y m' - gradG G y' m'))) := by
    have hsum :
        (y - y') + t • ((gradG G y m - gradG G y m') + (gradG G y m' - gradG G y' m')) = 0 := by
      convert congrArg₂ (· - ·) h1 h2 using 1
      · rw [smul_add, smul_sub]
        module
      · simp
    exact eq_neg_of_add_eq_zero_left hsum
  have hinner_eq : ‖y - y'‖ ^ 2 =
      -t * inner ℝ (y - y') (gradG G y m - gradG G y m') -
        t * inner ℝ (y - y') (gradG G y m' - gradG G y' m') := by
    calc ‖y - y'‖ ^ 2
        = inner ℝ (y - y') (y - y') := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (y - y')
            (-(t • ((gradG G y m - gradG G y m') + (gradG G y m' - gradG G y' m')))) :=
          congrArg (inner ℝ (y - y')) hdiff
      _ = -t * inner ℝ (y - y') (gradG G y m - gradG G y m') -
            t * inner ℝ (y - y') (gradG G y m' - gradG G y' m') := by
          rw [inner_neg_right, inner_smul_right, inner_add_right]
          ring
  have hhypo := hG.inner_gradG_sub_ge y y' m'
  rw [real_inner_comm] at hhypo
  have hcs : -inner ℝ (y - y') (gradG G y m - gradG G y m') ≤
      ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ := by
    calc -inner ℝ (y - y') (gradG G y m - gradG G y m')
        = inner ℝ (-(y - y')) (gradG G y m - gradG G y m') := (inner_neg_left _ _).symm
      _ ≤ ‖-(y - y')‖ * ‖gradG G y m - gradG G y m'‖ := real_inner_le_norm _ _
      _ = ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ := by rw [norm_neg]
  have hlow : (1 - t * hG.hypomonotoneConst) * ‖y - y'‖ ^ 2 ≤
      t * ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ := by
    have h1_bound : -(t * inner ℝ (y - y') (gradG G y m - gradG G y m')) ≤
        t * ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ := by
      have := mul_le_mul_of_nonneg_left hcs ht_pos.le
      linarith
    have h2_bound : -(t * inner ℝ (y - y') (gradG G y m' - gradG G y' m')) ≤
        t * hG.hypomonotoneConst * ‖y - y'‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hhypo ht_pos.le
      linarith
    have hsum_bound : ‖y - y'‖ ^ 2 ≤
        t * ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ +
          t * hG.hypomonotoneConst * ‖y - y'‖ ^ 2 := by
      calc ‖y - y'‖ ^ 2
          = -(t * inner ℝ (y - y') (gradG G y m - gradG G y m')) +
              -(t * inner ℝ (y - y') (gradG G y m' - gradG G y' m')) := by
            rw [hinner_eq]; ring
        _ ≤ t * ‖y - y'‖ * ‖gradG G y m - gradG G y m'‖ +
              t * hG.hypomonotoneConst * ‖y - y'‖ ^ 2 :=
            add_le_add h1_bound h2_bound
    linarith
  have hden_pos : 0 < 1 - t * hG.hypomonotoneConst := sub_pos.mpr ht_lam
  rcases eq_or_ne (y - y') 0 with hy0 | hy_ne
  · simp only [hy0, norm_zero]
    exact mul_nonneg (contractionFactor_nonneg hG ht_pos ht_lam) dist_nonneg
  · have hnorm_pos : 0 < ‖y - y'‖ := norm_pos_iff.mpr hy_ne
    have hmul : (1 - t * hG.hypomonotoneConst) * ‖y - y'‖ ≤
        t * ‖gradG G y m - gradG G y m'‖ := by
      nlinarith
    have hlip := hG.norm_gradG_sub_le y m m'
    calc ‖y - y'‖
        = (t * ‖gradG G y m - gradG G y m'‖) / (1 - t * hG.hypomonotoneConst) -
            ((t * ‖gradG G y m - gradG G y m'‖) -
              (1 - t * hG.hypomonotoneConst) * ‖y - y'‖) / (1 - t * hG.hypomonotoneConst) := by
          field_simp [hden_pos.ne']
          ring
      _ ≤ (t * ‖gradG G y m - gradG G y m'‖) / (1 - t * hG.hypomonotoneConst) := by
          have : 0 ≤ ((t * ‖gradG G y m - gradG G y m'‖) -
              (1 - t * hG.hypomonotoneConst) * ‖y - y'‖) / (1 - t * hG.hypomonotoneConst) :=
            div_nonneg (by linarith) hden_pos.le
          linarith
      _ ≤ (t * (hG.lipConst * dist m m')) / (1 - t * hG.hypomonotoneConst) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlip ht_pos.le) hden_pos.le
      _ = contractionFactor hG t * dist m m' := by
          unfold contractionFactor
          ring

end BestResponse

/-! ### 4. Contraction & Continuity of the Equilibrium Map (`\label{thm:well-posed}`, Parts 2–3) -/

section Equilibrium

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Pushforward operator `F_{m₀}(m) = (y_t^m)_# m₀` on `W1Space d`. -/
def mfgOperator {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m₀ m : W1Space d) : W1Space d := by
  classical
  exact if h : ∃ (hG : HasRegularFinalCost G), 0 < t ∧ t * hG.hypomonotoneConst < 1 then
    TauCeti.WassersteinSpace.map (bestResponse G t m)
      (fun _ ↦ measurable_edist_right)
      (lipschitzWith_bestResponse h.choose h.choose_spec.1 h.choose_spec.2 m).continuous.measurable
      (lipschitzWith_bestResponse h.choose h.choose_spec.1 h.choose_spec.2 m) m₀
  else
    m₀

/-- Underlying probability measure of `mfgOperator G t m₀ m` is the pushforward of `m₀` along
`bestResponse G t m`. -/
@[simp]
theorem coe_mfgOperator (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m₀ m : W1Space d) :
    (mfgOperator G t m₀ m : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      (m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))).map (bestResponse G t m) := by
  unfold mfgOperator
  split_ifs with h
  · exact TauCeti.WassersteinSpace.coe_map _ _ _ _ _
  · exact False.elim (h ⟨hG, ht_pos, ht_lam⟩)

/-- Distance estimate `dist (mfgOperator G t m₀ m) (mfgOperator G t m₀ m') ≤ α(t) * dist m m'`. -/
theorem dist_mfgOperator_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m₀ m m' : W1Space d) :
    dist (mfgOperator G t m₀ m) (mfgOperator G t m₀ m') ≤
      contractionFactor hG t * dist m m' := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _)
  have : IsProbabilityMeasure μ₀ :=
    (m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))).2
  let f := bestResponse G t m
  let g := bestResponse G t m'
  have hf_lip := lipschitzWith_bestResponse hG ht_pos ht_lam m
  have hg_lip := lipschitzWith_bestResponse hG ht_pos ht_lam m'
  let c : ℝ := contractionFactor hG t * dist m m'
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg (contractionFactor_nonneg hG ht_pos ht_lam) dist_nonneg
  let π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    μ₀.map (fun x ↦ (x, x))
  have hπ : TauCeti.IsCoupling π μ₀ μ₀ := by
    have h0 := TauCeti.isCoupling_graphPlan_map (T := id) (μ := μ₀) aemeasurable_id
    simpa [π, TauCeti.graphPlan_def] using h0
  have hed : TauCeti.wassersteinEDist 1 (μ₀.map f) (μ₀.map g) ≤ ENNReal.ofReal c := by
    calc TauCeti.wassersteinEDist 1 (μ₀.map f) (μ₀.map g)
        ≤ eLpNorm (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            edist (f q.1) (g q.2)) 1 π :=
          TauCeti.wassersteinEDist_map_le_eLpNorm hπ
            hf_lip.continuous.aestronglyMeasurable hg_lip.continuous.aestronglyMeasurable
      _ = eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ edist (f x) (g x)) 1 μ₀ := by
          have hm_ed : Measurable
              (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                edist (f q.1) (g q.2)) :=
            measurable_edist.comp
              ((hf_lip.continuous.measurable.comp measurable_fst).prodMk
                (hg_lip.continuous.measurable.comp measurable_snd))
          exact eLpNorm_map_measure (f := fun x ↦ (x, x))
            (g := fun q ↦ edist (f q.1) (g q.2)) hm_ed.aestronglyMeasurable
            (measurable_id.prodMk measurable_id).aemeasurable
      _ ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal c) 1 μ₀ := by
          refine eLpNorm_mono_eNorm (f := fun x ↦ edist (f x) (g x))
            (g := fun _ ↦ ENNReal.ofReal c)
            (hf_lip.continuous.edist hg_lip.continuous).aestronglyMeasurable fun x ↦ ?_
          simp only [eNorm_eq_self, edist_dist, dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal
            (norm_bestResponse_sub_bestResponse_le hG ht_pos ht_lam m m' x)
      _ = ENNReal.ofReal c := by
          rw [eLpNorm_const (c := ENNReal.ofReal c) (p := 1) (μ := μ₀) one_ne_zero
            (IsProbabilityMeasure.ne_zero μ₀)]
          simp [measure_univ]
  have hcoe1 : ((mfgOperator G t m₀ m : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = μ₀.map f := by
    rw [coe_mfgOperator hG ht_pos ht_lam, ProbabilityMeasure.toMeasure_map]
  have hcoe2 : ((mfgOperator G t m₀ m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = μ₀.map g := by
    rw [coe_mfgOperator hG ht_pos ht_lam, ProbabilityMeasure.toMeasure_map]
  rw [TauCeti.WassersteinSpace.dist_def, hcoe1, hcoe2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hc_nonneg)

/-- `mfgOperator G t m₀` is a strict contraction on `W1Space d`
(`\label{thm:well-posed}`, part 2). -/
theorem contractingWith_mfgOperator (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (m₀ : W1Space d) :
    ContractingWith
      ⟨contractionFactor hG t,
        contractionFactor_nonneg hG ht_pos (time_mul_hypomonotoneConst_lt_one hG ht_pos ht)⟩
      (mfgOperator G t m₀) := by
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun m m' ↦ dist_mfgOperator_le hG ht_pos ht_lam m₀ m m'⟩
  change contractionFactor hG t < 1
  exact contractionFactor_lt_one hG ht_pos ht

/-- Equilibrium map `E : 𝒫₁(ℝ^d) → 𝒫₁(ℝ^d)` assigning to each initial law `m₀` the unique fixed
point of `mfgOperator G t m₀` (`\label{thm:well-posed}`, part 2). -/
def equilibriumMap {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m₀ : W1Space d) : W1Space d := by
  classical
  exact if h : ∃ (hG : HasRegularFinalCost G), 0 < t ∧
      t * (hG.hypomonotoneConst + hG.lipConst) < 1 then
    have : Nonempty (W1Space d) := ⟨diracW1 0⟩
    (contractingWith_mfgOperator h.choose h.choose_spec.1 h.choose_spec.2 m₀).fixedPoint
      (mfgOperator G t m₀)
  else
    m₀

/-- `equilibriumMap G t m₀` is a fixed point of `mfgOperator G t m₀` (`\label{thm:well-posed}`,
part 2). -/
theorem mfgOperator_equilibriumMap (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (m₀ : W1Space d) :
    mfgOperator G t m₀ (equilibriumMap G t m₀) = equilibriumMap G t m₀ := by
  have : Nonempty (W1Space d) := ⟨diracW1 0⟩
  unfold equilibriumMap
  split_ifs with h
  · exact (contractingWith_mfgOperator h.choose h.choose_spec.1
      h.choose_spec.2 m₀).fixedPoint_isFixedPt
  · exact False.elim (h ⟨hG, ht_pos, ht⟩)

/-- Uniqueness of the equilibrium measure: any fixed point of `mfgOperator G t m₀` equals
`equilibriumMap G t m₀`. -/
theorem eq_equilibriumMap_of_isFixedPt (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (m₀ m : W1Space d) (hm : mfgOperator G t m₀ m = m) :
    m = equilibriumMap G t m₀ := by
  have : Nonempty (W1Space d) := ⟨diracW1 0⟩
  have hcontract := contractingWith_mfgOperator hG ht_pos ht m₀
  exact hcontract.fixedPoint_unique' hm (mfgOperator_equilibriumMap hG ht_pos ht m₀)

/-- Lipschitz dependence of `mfgOperator G t · m` on the initial measure `m₀`. -/
theorem dist_mfgOperator_left_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m₀ m₀' m : W1Space d) :
    dist (mfgOperator G t m₀ m) (mfgOperator G t m₀' m) ≤
      (1 - t * hG.hypomonotoneConst)⁻¹ * dist m₀ m₀' := by
  have h1 : mfgOperator G t m₀ m =
      TauCeti.WassersteinSpace.map (bestResponse G t m)
        (fun _ ↦ measurable_edist_right)
        (lipschitzWith_bestResponse hG ht_pos ht_lam m).continuous.measurable
        (lipschitzWith_bestResponse hG ht_pos ht_lam m) m₀ := by
    unfold mfgOperator
    exact dite_eq_left ⟨hG, ht_pos, ht_lam⟩
  have h2 : mfgOperator G t m₀' m =
      TauCeti.WassersteinSpace.map (bestResponse G t m)
        (fun _ ↦ measurable_edist_right)
        (lipschitzWith_bestResponse hG ht_pos ht_lam m).continuous.measurable
        (lipschitzWith_bestResponse hG ht_pos ht_lam m) m₀' := by
    unfold mfgOperator
    exact dite_eq_left ⟨hG, ht_pos, ht_lam⟩
  rw [h1, h2]
  exact (TauCeti.WassersteinSpace.lipschitzWith_map
    (lipschitzWith_bestResponse hG ht_pos ht_lam m).continuous.measurable
    (lipschitzWith_bestResponse hG ht_pos ht_lam m)).dist_le_mul m₀ m₀'

/-- Global Lipschitz continuity of `equilibriumMap G t : W1Space d → W1Space d` in `W₁`
(`\label{thm:well-posed}`, part 3). -/
theorem lipschitzWith_equilibriumMap (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1) :
    LipschitzWith
      ⟨(1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t),
        div_nonneg
          (inv_nonneg.mpr (sub_nonneg.mpr (time_mul_hypomonotoneConst_lt_one hG ht_pos ht).le))
          (sub_nonneg.mpr (contractionFactor_lt_one hG ht_pos ht).le)⟩
      (equilibriumMap G t) := by
  have : Nonempty (W1Space d) := ⟨diracW1 0⟩
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  refine LipschitzWith.of_dist_le_mul fun m₀ m₀' ↦ ?_
  have hc1 := contractingWith_mfgOperator hG ht_pos ht m₀
  have hc2 := contractingWith_mfgOperator hG ht_pos ht m₀'
  have he1 : equilibriumMap G t m₀ = hc1.fixedPoint (mfgOperator G t m₀) :=
    (eq_equilibriumMap_of_isFixedPt hG ht_pos ht m₀ _ hc1.fixedPoint_isFixedPt).symm
  have he2 : equilibriumMap G t m₀' = hc2.fixedPoint (mfgOperator G t m₀') :=
    (eq_equilibriumMap_of_isFixedPt hG ht_pos ht m₀' _ hc2.fixedPoint_isFixedPt).symm
  rw [he1, he2]
  calc dist (hc1.fixedPoint (mfgOperator G t m₀)) (hc2.fixedPoint (mfgOperator G t m₀'))
      ≤ ((1 - t * hG.hypomonotoneConst)⁻¹ * dist m₀ m₀') / (1 - contractionFactor hG t) :=
        hc1.fixedPoint_lipschitz_in_map hc2 fun m ↦
          dist_mfgOperator_left_le hG ht_pos ht_lam m₀ m₀' m
    _ = ((1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t)) * dist m₀ m₀' := by
        ring

/-- Sequential Wasserstein continuity of the equilibrium map `E`: if `W₁(m_{0,n}, m₀) → 0`, then
`W₁(E(m_{0,n}), E(m₀)) → 0` (`\label{thm:well-posed}`, part 3). -/
theorem tendsto_equilibriumMap (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    {mSeq : ℕ → W1Space d} {m₀ : W1Space d}
    (hm : Tendsto mSeq atTop (𝓝 m₀)) :
    Tendsto (fun n ↦ equilibriumMap G t (mSeq n)) atTop (𝓝 (equilibriumMap G t m₀)) :=
  (lipschitzWith_equilibriumMap hG ht_pos ht).continuous.continuousAt.tendsto.comp hm

/-- Iterated mean field game dynamical system `m_{k+1} = E(m_k)`. -/
def iteratedEquilibrium {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m₀ : W1Space d) (k : ℕ) : W1Space d :=
  (equilibriumMap G t)^[k] m₀

/-- Initial condition `iteratedEquilibrium G t m₀ 0 = m₀`. -/
@[simp]
theorem iteratedEquilibrium_zero {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m₀ : W1Space d) :
    iteratedEquilibrium G t m₀ 0 = m₀ :=
  rfl

/-- Recurrence
`iteratedEquilibrium G t m₀ (k + 1) = equilibriumMap G t (iteratedEquilibrium G t m₀ k)`. -/
@[simp]
theorem iteratedEquilibrium_succ {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m₀ : W1Space d) (k : ℕ) :
    iteratedEquilibrium G t m₀ (k + 1) =
      equilibriumMap G t (iteratedEquilibrium G t m₀ k) :=
  Function.iterate_succ_apply' _ _ _

end Equilibrium

end Papers.arxiv_2311_03502
