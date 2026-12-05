module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Benslimane, Nazih Abderrazzak Gadhi,
   "Comments on "Necessary optimality conditions of an optimization problem governed by a double
   phase PDE"", arXiv:2312.09142, https://arxiv.org/abs/2312.09142. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09142.PseudoDoublePhase
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Strong Differential Operators `\widetilde{\Delta}_p` vs `\Delta_p` and Dimension Comparison

This module formalizes the differential-operator analysis, Green's identity, 1D vs 2D operator
comparison, and erratum counterexample from `arXiv:2312.09142` (Section 1, lines 124--158, and
Section 2, lines 234--282):

1. **Strong operators and Green's identity**: `partialDeriv`, `pseudoPLaplacian`
   (`\widetilde{\Delta}_p`), `standardPLaplacian` (`\Delta_p`), `pseudoDoublePhaseOp`, and
   `standardDoublePhaseOp`, together with `pseudoDoublePhaseOp_green_testFunction` connecting the
   strong pseudo-double phase PDE `\eqref{bbg}` to its weak pairing `\eqref{33}`.
2. **1D coincidence (`n = 1`)**: in dimension `n = 1`,
   `\widetilde{\Delta}_p u = \Delta_p u = (|u'|^{p-2} u')' = (p - 1)|u'|^{p-2} u''`, and the weak
   pseudo-double phase and standard double-phase formulations coincide identically.
3. **2D non-coincidence (`n = 2`) and erratum counterexample**: in dimension `n = 2`,
   `\widetilde{\Delta}_p` and `\Delta_p` differ both for `p = 4` (`24 \ne 26`) and for `p = 1`
   (`0 \ne 2 / 5^{3/2}`, refuting the misprint `"p = 1"` for `"n = 1"` on line 262 of `main.tex`).

## Main declarations

- `Papers.arxiv_2312_09142.partialDeriv`,
  `Papers.arxiv_2312_09142.pseudoPLaplacian`,
  `Papers.arxiv_2312_09142.standardPLaplacian`,
  `Papers.arxiv_2312_09142.pseudoDoublePhaseOp`,
  `Papers.arxiv_2312_09142.standardDoublePhaseOp`,
  `Papers.arxiv_2312_09142.pseudoDoublePhaseOp_green_testFunction`
- `Papers.arxiv_2312_09142.norm_fderiv_eq_sqrt_sum_partialDeriv_sq`,
  `Papers.arxiv_2312_09142.pseudoPLaplacian_eq_standardPLaplacian_oneDim`,
  `Papers.arxiv_2312_09142.pseudoPLaplacian_oneDim_eq_mul_secondDeriv`,
  `Papers.arxiv_2312_09142.isWeakPseudoDoublePhaseSol_iff_isWeakStandardDoublePhaseSol_oneDim`
- `Papers.arxiv_2312_09142.pseudoPLaplacian_ne_standardPLaplacian_twoDim`,
  `Papers.arxiv_2312_09142.pseudoPLaplacian_ne_standardPLaplacian_twoDim_p_eq_one`

## Source correspondence

- `main.tex`:
  - Lines 234--248: `pseudoDoublePhaseOp_green_testFunction`.
  - Lines 249--282: `pseudoPLaplacian`, `standardPLaplacian`, `pseudoDoublePhaseOp`,
    `standardDoublePhaseOp`, `pseudoPLaplacian_eq_standardPLaplacian_oneDim`,
    `pseudoPLaplacian_oneDim_eq_mul_secondDeriv`,
    `isWeakPseudoDoublePhaseSol_iff_isWeakStandardDoublePhaseSol_oneDim`,
    `pseudoPLaplacian_ne_standardPLaplacian_twoDim`.

## Formalization Notes

- `main.tex` line 262 states that `\widetilde{\Delta}_p` and
  `\Delta_p` coincide in the case `p = 1`, whereas the displayed one-dimensional identity on
  lines 263--267 corresponds to dimension `n = 1`. In dimension `n = 2`,
  `pseudoPLaplacian_ne_standardPLaplacian_twoDim_p_eq_one` shows
  `\widetilde{\Delta}_1 u(1, 1) = 0 \ne 2 / 5^{3/2} = \Delta_1 u(1, 1)` on
  `u(x_0, x_1) = x_0^2 + x_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Strong Differential Operators `\widetilde{\Delta}_p`, `\Delta_p`, and Green's Identity -/

section StrongOperatorsAndGreen

variable {n : ℕ}

/-- Classical `i`-th partial derivative `\partial_{x_i} u(x)` on `\mathbb{R}^n`. -/
def partialDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

theorem partialDeriv_def (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  unfold partialDeriv
  rfl

/-- The pseudo-`p`-Laplacian
`\widetilde{\Delta}_p u := \sum_{i=1}^n \partial_{x_i} (|\partial_{x_i} u|^{p-2} \partial_{x_i} u)`
(`main.tex` lines 250--254). -/
def pseudoPLaplacian (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, partialDeriv (fun y ↦ signedRpow p (partialDeriv u i y)) i x

theorem pseudoPLaplacian_def (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pseudoPLaplacian p u x =
      ∑ i : Fin n, partialDeriv (fun y ↦ signedRpow p (partialDeriv u i y)) i x := by
  unfold pseudoPLaplacian
  rfl

/-- The standard isotropic `p`-Laplacian
`\Delta_p u := \mathrm{div}(|\nabla u|^{p-2} \nabla u)` (`main.tex` lines 256--259). -/
def standardPLaplacian (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, partialDeriv (fun y ↦ ‖fderiv ℝ u y‖ ^ (p - 2) * partialDeriv u i y) i x

theorem standardPLaplacian_def (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    standardPLaplacian p u x =
      ∑ i : Fin n, partialDeriv (fun y ↦ ‖fderiv ℝ u y‖ ^ (p - 2) * partialDeriv u i y) i x := by
  unfold standardPLaplacian
  rfl

/-- The pseudo-double phase differential operator (`main.tex` lines 237--240, 275--280):
`-\sum_{i=1}^n \partial_{x_i}(|\partial_{x_i} u|^{p-2}\partial_{x_i} u +`
`\mu(x)|\partial_{x_i} u|^{q-2}\partial_{x_i} u)`. -/
def pseudoDoublePhaseOp (p q : ℝ) (μ u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, partialDeriv
    (fun y ↦ signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y)) i x

theorem pseudoDoublePhaseOp_def (p q : ℝ) (μ u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pseudoDoublePhaseOp p q μ u x =
      -∑ i : Fin n, partialDeriv
        (fun y ↦ signedRpow p (partialDeriv u i y) +
          μ y * signedRpow q (partialDeriv u i y)) i x := by
  unfold pseudoDoublePhaseOp
  rfl

/-- The standard isotropic double-phase differential operator (`main.tex` lines 127--128, 270--273):
`-\mathrm{div}(|\nabla u|^{p-2}\nabla u + \mu(x)|\nabla u|^{q-2}\nabla u)`. -/
def standardDoublePhaseOp (p q : ℝ) (μ u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, partialDeriv
    (fun y ↦ ‖fderiv ℝ u y‖ ^ (p - 2) * partialDeriv u i y +
      μ y * ‖fderiv ℝ u y‖ ^ (q - 2) * partialDeriv u i y) i x

theorem standardDoublePhaseOp_def (p q : ℝ) (μ u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    standardDoublePhaseOp p q μ u x =
      -∑ i : Fin n, partialDeriv
        (fun y ↦ ‖fderiv ℝ u y‖ ^ (p - 2) * partialDeriv u i y +
          μ y * ‖fderiv ℝ u y‖ ^ (q - 2) * partialDeriv u i y) i x := by
  unfold standardDoublePhaseOp
  rfl

/-- Green's integration-by-parts identity connecting the strong pseudo-double phase PDE
`pseudoDoublePhaseOp p q μ u = f` in `\Omega` to its weak pairing against smooth compactly
supported test functions `\varphi \in \mathcal{D}(\Omega, \mathbb{R})` (`main.tex`
lines 234--248). -/
theorem pseudoDoublePhaseOp_green_testFunction
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ}
    {μ u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hflux_diff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (WithLp.toLp 2 fun i : Fin n ↦
            signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y) :
            EuclideanSpace ℝ (Fin n))) x)
    (hflux_cont : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 fun i : Fin n ↦
          signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y) :
          EuclideanSpace ℝ (Fin n)))
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hflux_deriv_loc : LocallyIntegrableOn
      (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 fun i : Fin n ↦
          signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y) :
          EuclideanSpace ℝ (Fin n)))
      Omega volume)
    (hpde : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), pseudoDoublePhaseOp p q μ u x = f x)
    (φ : 𝓓(Omega, ℝ)) :
    (∑ i : Fin n, ∫ x in Omega,
      (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
        partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) =
    ∫ x in Omega, f x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 fun i : Fin n ↦
      signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y)
  have hweak : TauCeti.HasWeakFDerivOn volume Omega A (fderiv ℝ A) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hflux_deriv_loc hflux_diff
  have hdiv := hweak.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have htr : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ A x) = -f x := by
    intro x hx
    rw [← hpde x hx, pseudoDoublePhaseOp_def, neg_neg]
    let hb : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ hb.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, A]
    have hproj : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp z) i)
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin n ↦ ℝ) i) (A x) :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    have hcomp := hproj.comp x (hflux_diff x hx).hasFDerivAt
    have hcomp_eq :
        fderiv ℝ
          (fun y ↦ signedRpow p (partialDeriv u i y) + μ y * signedRpow q (partialDeriv u i y))
          x =
        fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp z) i) ∘ A) x := rfl
    rw [partialDeriv_def, hcomp_eq, hcomp.fderiv]
    simp only [hb, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rfl
  have hlhs :
      (∑ i : Fin n, ∫ x in Omega,
        (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
          partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) =
      ∫ x in Omega, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, A x⟫_ℝ := by
    have hint_i : ∀ i : Fin n, Integrable
        (fun x ↦ (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
          partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x)
        (volume.restrict Omega) := by
      intro i
      let g_i : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
        (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
          partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x
      have hsub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆
          (Omega : Set (EuclideanSpace ℝ (Fin n))) := φ.tsupport_subset
      have hcont_i : ContinuousOn g_i (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
        have hAi : ContinuousOn
            (fun x ↦ signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x))
            (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
          have hpi : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp v) i) :=
            (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin n ↦ ℝ) i).continuous
          exact hpi.comp_continuousOn (hflux_cont.mono hsub)
        have hφi : Continuous
            (fun x ↦ partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) := by
          have hf1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
          exact (hf1.continuous_fderiv (by decide)).clm_apply continuous_const
        exact hAi.mul hφi.continuousOn
      have hcompact_int : IntegrableOn g_i
          (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
        hcont_i.integrableOn_compact φ.hasCompactSupport.isCompact
      have hclosed_supp :
          IsClosed (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
        isClosed_tsupport (f := (φ : EuclideanSpace ℝ (Fin n) → ℝ))
      refine ((hcompact_int.integrable_indicator
        hclosed_supp.measurableSet).integrableOn).congr_fun_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
      refine ae_of_all _ fun x hx ↦ ?_
      by_cases hxt : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · change (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).indicator g_i x = g_i x
        exact Set.indicator_of_mem hxt g_i
      · change (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).indicator g_i x = _
        rw [Set.indicator_of_notMem hxt g_i]
        have hzero : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[nhds x] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hxt
        simp [partialDeriv_def, hzero.fderiv_eq]
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun x ↦ ∑ i ∈ s,
          (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
            partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) (volume.restrict Omega) ∧
        (∑ i ∈ s, ∫ x in Omega,
          (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
            partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) =
        ∫ x in Omega, ∑ i ∈ s,
          (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
            partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfun : (fun x ↦ ∑ i ∈ insert a s,
            (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
              partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x) =
            fun x ↦
              ((signedRpow p (partialDeriv u a x) + μ x * signedRpow q (partialDeriv u a x)) *
                partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) a x) +
              ∑ i ∈ s,
                (signedRpow p (partialDeriv u i x) + μ x * signedRpow q (partialDeriv u i x)) *
                  partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x := by
          ext x
          rw [Finset.sum_insert ha]
        refine ⟨?_, ?_⟩
        · rw [hfun]
          exact (hint_i a).add ih.1
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (hint_i a) ih.1, hfun]
    rw [(hsum_int Finset.univ).2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp i =
        partialDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ) i x := by
      have hinner : ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, EuclideanSpace.single i 1⟫_ℝ =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1) := by
        rw [gradient]
        exact InnerProductSpace.toDual_symm_apply
      rw [EuclideanSpace.inner_single_right] at hinner
      simpa [partialDeriv_def] using hinner
    simp only [RCLike.inner_apply, conj_trivial, hgi, A]
  have hset_lhs :
      (∫ x in Omega, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, A x⟫_ℝ) =
      ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, A x⟫_ℝ := by
    have hcomm :
        (∫ x in Omega, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, A x⟫_ℝ) =
        ∫ x in Omega, ⟪A x, gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    have hcomm2 :
        (∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, A x⟫_ℝ) =
        ∫ x, ⟪A x, gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    rw [hcomm, hcomm2]
    exact TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ A φ.tsupport_subset
  have hset_rhs :
      (∫ x in Omega, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ A x)) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ A x) :=
    TauCeti.setIntegral_smul_eq_integral_smul φ
  rw [hlhs, hset_lhs, hdiv, ← hset_rhs, ← integral_neg]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  rw [htr x hx, smul_eq_mul]
  ring

end StrongOperatorsAndGreen

/-! ### 1D Coincidence (`n = 1`) vs 2D Distinction (`n = 2`) -/

section DimensionComparison

/-- Euclidean norm of `fderiv ℝ u x` equals `\sqrt{\sum_{i=1}^n (\partial_{x_i} u(x))^2}`. -/
theorem norm_fderiv_eq_sqrt_sum_partialDeriv_sq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ u x‖ = Real.sqrt (∑ i : Fin n, partialDeriv u i x ^ 2) := by
  let g : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ u x)
  have hnorm : ‖fderiv ℝ u x‖ = ‖g‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map (fderiv ℝ u x)).symm
  rw [hnorm, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hgi : g i = partialDeriv u i x := by
    have hinner : ⟪g, EuclideanSpace.single i 1⟫_ℝ = fderiv ℝ u x (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [EuclideanSpace.inner_single_right] at hinner
    simpa [partialDeriv_def] using hinner
  rw [hgi]

/-- In dimension `n = 1` (`main.tex` lines 261--267), the pseudo-`p`-Laplacian
`\widetilde{\Delta}_p` and the standard `p`-Laplacian `\Delta_p` coincide identically for every
`p \in \mathbb{R}`, every function `u`, and every point `x`. -/
theorem pseudoPLaplacian_eq_standardPLaplacian_oneDim (p : ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    pseudoPLaplacian p u x = standardPLaplacian p u x := by
  rw [pseudoPLaplacian_def, standardPLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ signedRpow p (partialDeriv u 0 y)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖fderiv ℝ u y‖ ^ (p - 2) * partialDeriv u 0 y := by
    ext y
    rw [signedRpow_def, norm_fderiv_eq_sqrt_sum_partialDeriv_sq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hfun]

/-- Explicit 1D second-derivative formula (`main.tex` lines 263--267): for a `C^2` function
`u : \mathbb{R} \to \mathbb{R}` at any point `x` where `u'(x) \ne 0`,
`\widetilde{\Delta}_p u(x) = \Delta_p u(x) = (p - 1)|u'(x)|^{p-2} u''(x)`. -/
theorem pseudoPLaplacian_oneDim_eq_mul_secondDeriv {p : ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiff ℝ 2 u)
    {x : EuclideanSpace ℝ (Fin 1)} (hux : partialDeriv u 0 x ≠ 0) :
    pseudoPLaplacian p u x =
      (p - 1) * |partialDeriv u 0 x| ^ (p - 2) * partialDeriv (partialDeriv u 0) 0 x := by
  rw [pseudoPLaplacian_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hd1 : HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t) ((p - 1) * |partialDeriv u 0 x| ^ (p - 2))
      (partialDeriv u 0 x) := by
    rcases lt_or_gt_of_ne hux with hneg | hpos
    · have hsub : HasDerivAt (fun t : ℝ ↦ -t) (-1) (partialDeriv u 0 x) := (hasDerivAt_id _).neg
      have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (p - 2))
          ((p - 2) * (-partialDeriv u 0 x) ^ ((p - 2) - 1) * (-1)) (partialDeriv u 0 x) :=
        (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl (neg_pos.mpr hneg).ne')).comp _ hsub
      have hprod := hpow.mul (hasDerivAt_id (partialDeriv u 0 x))
      have hev : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[nhds (partialDeriv u 0 x)]
          fun t : ℝ ↦ (-t) ^ (p - 2) * t := by
        filter_upwards [eventually_lt_nhds hneg] with t ht
        rw [abs_of_neg ht]
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hneg]
      have hpos_x : 0 < -partialDeriv u 0 x := neg_pos.mpr hneg
      have hsplit : (-partialDeriv u 0 x) ^ (p - 2) =
          (-partialDeriv u 0 x) ^ ((p - 2) - 1) * (-partialDeriv u 0 x) := by
        calc
          (-partialDeriv u 0 x) ^ (p - 2) = (-partialDeriv u 0 x) ^ (((p - 2) - 1) + 1) := by
            ring_nf
          _ = (-partialDeriv u 0 x) ^ ((p - 2) - 1) * (-partialDeriv u 0 x) ^ (1 : ℝ) :=
            Real.rpow_add hpos_x _ _
          _ = (-partialDeriv u 0 x) ^ ((p - 2) - 1) * (-partialDeriv u 0 x) := by
            rw [Real.rpow_one]
      dsimp only [Pi.mul_apply, id_eq]
      rw [hsplit]
      ring
    · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p - 2))
          ((p - 2) * (partialDeriv u 0 x) ^ ((p - 2) - 1)) (partialDeriv u 0 x) :=
        Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hpos.ne')
      have hprod := hpow.mul (hasDerivAt_id (partialDeriv u 0 x))
      have hev : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[nhds (partialDeriv u 0 x)]
          fun t : ℝ ↦ t ^ (p - 2) * t := by
        filter_upwards [eventually_gt_nhds hpos] with t ht
        rw [abs_of_pos ht]
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hpos]
      have hsplit : (partialDeriv u 0 x) ^ (p - 2) =
          (partialDeriv u 0 x) ^ ((p - 2) - 1) * partialDeriv u 0 x := by
        calc
          (partialDeriv u 0 x) ^ (p - 2) = (partialDeriv u 0 x) ^ (((p - 2) - 1) + 1) := by
            ring_nf
          _ = (partialDeriv u 0 x) ^ ((p - 2) - 1) * (partialDeriv u 0 x) ^ (1 : ℝ) :=
            Real.rpow_add hpos _ _
          _ = (partialDeriv u 0 x) ^ ((p - 2) - 1) * partialDeriv u 0 x := by rw [Real.rpow_one]
      dsimp only [Pi.mul_apply, id_eq]
      rw [hsplit]
      ring
  have hdu_diff : DifferentiableAt ℝ (partialDeriv u 0) x := by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    exact (hf1.differentiable (by decide) x).clm_apply (differentiableAt_const _)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ signedRpow p (partialDeriv u 0 y))
      (((p - 1) * |partialDeriv u 0 x| ^ (p - 2)) • fderiv ℝ (partialDeriv u 0) x) x := by
    convert hd1.comp_hasFDerivAt x hdu_diff.hasFDerivAt using 1
    ext y
    simp [signedRpow_def]
  rw [partialDeriv_def, hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    partialDeriv_def]
  rfl

/-- In dimension `n = 1`, the weak pseudo-double phase formulation (`\eqref{33}` / `\eqref{bbg}`)
and the weak standard double-phase formulation (`\eqref{12}`) are equivalent. -/
theorem isWeakPseudoDoublePhaseSol_iff_isWeakStandardDoublePhaseSol_oneDim
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    IsWeakPseudoDoublePhaseSol p q μ f u ↔ IsWeakStandardDoublePhaseSol p q μ f u := by
  rw [isWeakPseudoDoublePhaseSol_def, isWeakStandardDoublePhaseSol_def]
  refine forall_congr' fun φ ↦ ?_
  suffices h :
      (∑ i : Fin 1, ∫ x in Omega,
        (signedRpow p (weakPartialDeriv u i x) + μ x * signedRpow q (weakPartialDeriv u i x)) *
          weakPartialDeriv φ i x) =
      ∑ i : Fin 1, ∫ x in Omega,
        (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (p - 2) *
            weakPartialDeriv u i x +
          μ x *
            ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (q - 2) *
            weakPartialDeriv u i x) *
          weakPartialDeriv φ i x by
    rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hnorm :
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ =
        |weakPartialDeriv u 0 x| := by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, weakPartialDeriv_def]
  rw [hnorm, signedRpow_def, signedRpow_def]
  ring

private noncomputable def twoDimTestQuad (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y.ofLp 0 ^ (2 : ℕ) + y.ofLp 1

private lemma hasFDerivAt_twoDimTestQuad (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt twoDimTestQuad
      ((((2 : ℝ) * y 0) • (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0) +
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      y := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0) y :=
    (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1) y :=
    (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
      (((2 : ℝ) * y 0) • (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) y := by
    convert h0.pow 2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [PiLp.proj_apply]
  exact hsq.add h1

private lemma partialDeriv_twoDimTestQuad_zero (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv twoDimTestQuad 0 y = 2 * y 0 := by
  rw [partialDeriv_def, (hasFDerivAt_twoDimTestQuad y).fderiv]
  simp [PiLp.proj_apply]

private lemma partialDeriv_twoDimTestQuad_one (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv twoDimTestQuad 1 y = 1 := by
  rw [partialDeriv_def, (hasFDerivAt_twoDimTestQuad y).fderiv]
  simp [PiLp.proj_apply]

private lemma norm_fderiv_twoDimTestQuad (y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ twoDimTestQuad y‖ = Real.sqrt (4 * y 0 ^ 2 + 1) := by
  rw [norm_fderiv_eq_sqrt_sum_partialDeriv_sq, Fin.sum_univ_two,
    partialDeriv_twoDimTestQuad_zero, partialDeriv_twoDimTestQuad_one]
  congr 1
  ring

/-- In dimension `n = 2` (`main.tex` lines 250--267), `\widetilde{\Delta}_p` and `\Delta_p` do
NOT coincide: for `p = 4` and `u(x_0, x_1) = x_0^2 + x_1` at `x = (1, 1)`,
`\widetilde{\Delta}_4 u(1, 1) = 24 \ne 26 = \Delta_4 u(1, 1)`. -/
theorem pseudoPLaplacian_ne_standardPLaplacian_twoDim :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
    pseudoPLaplacian 4 u x = 24 ∧ standardPLaplacian 4 u x = 26 ∧
      pseudoPLaplacian 4 u x ≠ standardPLaplacian 4 u x := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
  have hx0 : x 0 = 1 := rfl
  have hpseudo : pseudoPLaplacian 4 twoDimTestQuad x = 24 := by
    rw [pseudoPLaplacian_def, Fin.sum_univ_two]
    have h0_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ signedRpow 4 (partialDeriv twoDimTestQuad 0 y)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * y 0 ^ 3 := by
      ext y
      rw [partialDeriv_twoDimTestQuad_zero, signedRpow_def]
      have h42 : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
      rw [h42, Real.rpow_natCast, sq_abs]
      ring
    have h1_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ signedRpow 4 (partialDeriv twoDimTestQuad 1 y)) =
        Function.const (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
      ext y
      rw [partialDeriv_twoDimTestQuad_one, signedRpow_def]
      norm_num
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * y 0 ^ 3)
        (((24 : ℝ) * x 0 ^ 2) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) x := by
      have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0) x :=
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      convert (hp0.pow 3).const_mul (8 : ℝ) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [PiLp.proj_apply]
      ring
    rw [h0_eq, h1_eq, partialDeriv_def, partialDeriv_def, hd0.fderiv, fderiv_const]
    simp [PiLp.proj_apply, hx0]
  have hstd : standardPLaplacian 4 twoDimTestQuad x = 26 := by
    rw [standardPLaplacian_def, Fin.sum_univ_two]
    have h0_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖fderiv ℝ twoDimTestQuad y‖ ^ ((4 : ℝ) - 2) * partialDeriv twoDimTestQuad 0 y) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * y 0 ^ 3 + 2 * y 0 := by
      ext y
      rw [norm_fderiv_twoDimTestQuad, partialDeriv_twoDimTestQuad_zero]
      have h42 : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
      rw [h42, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
      ring
    have h1_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖fderiv ℝ twoDimTestQuad y‖ ^ ((4 : ℝ) - 2) * partialDeriv twoDimTestQuad 1 y) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * y 0 ^ 2 + 1 := by
      ext y
      rw [norm_fderiv_twoDimTestQuad, partialDeriv_twoDimTestQuad_one]
      have h42 : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
      rw [h42, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
      ring
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * y 0 ^ 3 + 2 * y 0)
        (((24 : ℝ) * x 0 ^ 2 + 2) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) x := by
      convert ((hp0.pow 3).const_mul (8 : ℝ)).add (hp0.const_mul (2 : ℝ)) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [PiLp.proj_apply]
      ring
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * y 0 ^ 2 + 1)
        (((8 : ℝ) * x 0) • (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) x := by
      convert ((hp0.pow 2).const_mul (4 : ℝ)).add_const (1 : ℝ) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [PiLp.proj_apply]
      ring
    rw [h0_eq, h1_eq, partialDeriv_def, partialDeriv_def, hd0.fderiv, hd1.fderiv]
    simp [PiLp.proj_apply, hx0]
    norm_num
  have hufun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) = twoDimTestQuad := rfl
  rw [hufun]
  refine ⟨hpseudo, hstd, ?_⟩
  rw [hpseudo, hstd]
  norm_num

/-- Counterexample to the misprint `"p = 1"` on line 262 of `main.tex`: in dimension `n = 2` at
`p = 1`, `\widetilde{\Delta}_1 u(1, 1) = 0 \ne 2 / 5^{3/2} = \Delta_1 u(1, 1)` on the smooth
function `u(x_0, x_1) = x_0^2 + x_1`, confirming that the coincidence of `\widetilde{\Delta}_p`
and `\Delta_p` holds in dimension `n = 1` (`pseudoPLaplacian_eq_standardPLaplacian_oneDim`), not
for `p = 1` in general dimension. -/
theorem pseudoPLaplacian_ne_standardPLaplacian_twoDim_p_eq_one :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
    pseudoPLaplacian 1 u x = 0 ∧ standardPLaplacian 1 u x = 2 / (5 : ℝ) ^ (3 / 2 : ℝ) ∧
      pseudoPLaplacian 1 u x ≠ standardPLaplacian 1 u x := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
  have hx0 : x 0 = 1 := rfl
  have hpseudo : pseudoPLaplacian 1 twoDimTestQuad x = 0 := by
    rw [pseudoPLaplacian_def, Fin.sum_univ_two]
    have hev0 :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          signedRpow 1 (partialDeriv twoDimTestQuad 0 y)) =ᶠ[nhds x]
        Function.const (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < y 0} :=
        isOpen_lt continuous_const (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0).continuous
      filter_upwards [hopen.mem_nhds (by simp [hx0] : (0 : ℝ) < x 0)] with y hy
      simp only [Function.const_apply]
      rw [partialDeriv_twoDimTestQuad_zero, signedRpow_of_pos (by linarith)]
      norm_num
    have h1_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ signedRpow 1 (partialDeriv twoDimTestQuad 1 y)) =
        Function.const (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
      ext y
      simp only [Function.const_apply]
      rw [partialDeriv_twoDimTestQuad_one, signedRpow_of_pos zero_lt_one]
      norm_num
    rw [partialDeriv_def, partialDeriv_def, hev0.fderiv_eq, h1_eq, fderiv_const]
    simp
  have hstd : standardPLaplacian 1 twoDimTestQuad x = 2 / (5 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [standardPLaplacian_def, Fin.sum_univ_two]
    have h0_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖fderiv ℝ twoDimTestQuad y‖ ^ ((1 : ℝ) - 2) * partialDeriv twoDimTestQuad 0 y) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * y 0) * (4 * y 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
      ext y
      rw [norm_fderiv_twoDimTestQuad, partialDeriv_twoDimTestQuad_zero, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    have h1_eq :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖fderiv ℝ twoDimTestQuad y‖ ^ ((1 : ℝ) - 2) * partialDeriv twoDimTestQuad 1 y) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (4 * y 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
      ext y
      rw [norm_fderiv_twoDimTestQuad, partialDeriv_twoDimTestQuad_one, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 4 * z 0 ^ 2 + 1)
        (((8 : ℝ) * x 0) • (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) x := by
      convert ((hp0.pow 2).const_mul (4 : ℝ)).add_const (1 : ℝ) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [PiLp.proj_apply]
      ring
    have hpow_half : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (4 * z 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
        (((-(1 / 2 : ℝ)) * (4 * x 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ) - 1)) •
          (((8 : ℝ) * x 0) •
            (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0))) x := by
      have hpos5 : 4 * x 0 ^ 2 + 1 ≠ 0 := by positivity
      exact (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos5)).comp_hasFDerivAt x hquad
    have hd0 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * y 0) * (4 * y 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
        (((2 : ℝ) * (4 * x 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ)) +
          (2 * x 0) * ((-(1 / 2 : ℝ)) * (4 * x 0 ^ 2 + 1) ^ (-(1 / 2 : ℝ) - 1) * (8 * x 0))) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0)) x := by
      convert (hp0.const_mul (2 : ℝ)).mul hpow_half using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [PiLp.proj_apply]
      ring
    rw [h0_eq, h1_eq, partialDeriv_def, partialDeriv_def, hd0.fderiv, hpow_half.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, mul_one, mul_zero, smul_eq_mul, hx0]
    have h5_num : (4 * (1 : ℝ) ^ 2 + 1) = 5 := by norm_num
    have h_exp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [h5_num, h_exp]
    have h5_rel : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = 5 * (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc
        (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (5 : ℝ) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
        _ = (5 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_add (by norm_num) _ _
        _ = 5 * (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    rw [h5_rel, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  have hufun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) = twoDimTestQuad := rfl
  rw [hufun]
  refine ⟨hpseudo, hstd, ?_⟩
  rw [hpseudo, hstd]
  positivity

end DimensionComparison

end Papers.arxiv_2312_09142
