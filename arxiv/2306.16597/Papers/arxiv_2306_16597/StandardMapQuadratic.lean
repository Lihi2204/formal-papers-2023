module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Papers.arxiv_2306_16597.MultipleShootingUnfolding
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Chirikov Standard Map and Quadratic Fourier Embedding

Formalization under standard Lean axioms of Sections 4.3 (`\eqref{eq:defStdMap}`) and 4.3.2
(`\eqref{eq:stdMapFE}`, `\eqref{eq:stdMap_quadratic}`) of *Weighted Birkhoff Averages and the
Parameterization Method* (`invCirclesSubmission.tex`,
`arXiv:2306.16597v1`), building on `Papers.«arxiv-2306.16597».MultipleShootingUnfolding`:

- **Chirikov Standard Map properties (`\eqref{eq:defStdMap}`, lines 2511–2549, 2647)**: smooth
  bijection `chirikovStandardEquiv`, global area preservation
  `isAreaPreserving_chirikovStandardMap`, cylinder periodicity, and elliptic stability at $(\pi, 0)$
  for $0 < \alpha < 4$ (including $\alpha = \pi / 4$).
- **Polynomial/quadratic embedding (`\eqref{eq:stdMapFE}`, `\eqref{eq:stdMap_quadratic}`, lines
  2841–2972)**: Fourier derivative multiplier `fourierDiffSeq`, printed vs. repaired 7-component
  quadratic operators in function and Wiener $\ell^1(\mathbb{Z})$ sequence spaces, counterexamples
  for the printed 7th component (`erratum_stdMap_printed_seventh_component`) and winding
  multiples $\omega = 2\pi k$ (`erratum_stdMap_unfolding_winding_omega`), exact coupled ODE
  characterization `stdMapTrigUnfolding_iff`, and full 7-component unfolding theorems
  `stdMapQuadraticFnOp_unfolding` and `stdMapQuadraticFourierOp_unfolding`.

## Main declarations
- `Papers.«arxiv-2306.16597».chirikovStandardEquiv`,
  `Papers.«arxiv-2306.16597».isAreaPreserving_chirikovStandardMap`,
  `Papers.«arxiv-2306.16597».elliptic_fixedPt_chirikovStandardMap`.
- `Papers.«arxiv-2306.16597».fourierDiffSeq`, `Papers.«arxiv-2306.16597».stdMapFnOp`,
  `Papers.«arxiv-2306.16597».stdMapFourierOp`, `Papers.«arxiv-2306.16597».stdMapQuadraticFnOp`,
  `Papers.«arxiv-2306.16597».stdMapQuadraticFourierOp`,
  `Papers.«arxiv-2306.16597».stdMapTrigUnfolding_iff`,
  `Papers.«arxiv-2306.16597».stdMapQuadraticFnOp_unfolding`,
  `Papers.«arxiv-2306.16597».stdMapQuadraticFourierOp_unfolding`.

## Source correspondence
`invCirclesSubmission.tex` (`arXiv:2306.16597v1`): Section 4.3 (`\eqref{eq:defStdMap}`, lines
2511–2549, 2647) and Section 4.3.2 (`\label{sec:polynonmialEmbedding}`, `\eqref{eq:stdMapFE}`,
`\eqref{eq:stdMap_quadratic}`, lines 2841–2972).

## Formalization notes
Counterexamples `erratum_stdMap_printed_seventh_component`,
`erratum_stdMap_unfolding_winding_omega`, and `erratum_stdMap_unfolding_winding_omega_sin`
(documented in `README.md#formalization-notes` Item 7).
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped Topology

section StandardMap
open ContinuousLinearMap (fst snd)
/-- Explicit planar equivalence `(x, y) ↦ (x + y + α sin x, y + α sin x)` with smooth inverse. -/
noncomputable def chirikovStandardEquiv (α : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := chirikovStandardMap α; invFun w := (w.1 - w.2, w.2 - α * Real.sin (w.1 - w.2))
  left_inv z := by ext <;> simp [chirikovStandardMap_fst, chirikovStandardMap_snd]
  right_inv w := by ext <;> simp [chirikovStandardMap_fst, chirikovStandardMap_snd]
@[simp, grind =] lemma chirikovStandardEquiv_apply (α : ℝ) (z : ℝ × ℝ) :
    chirikovStandardEquiv α z = chirikovStandardMap α z := rfl
@[simp, grind =] lemma chirikovStandardEquiv_symm_apply (α : ℝ) (w : ℝ × ℝ) :
    (chirikovStandardEquiv α).symm w = (w.1 - w.2, w.2 - α * Real.sin (w.1 - w.2)) := rfl
/-- The Chirikov Standard Map is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_chirikovStandardMap (α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (chirikovStandardMap α) := by
  rw [show chirikovStandardMap α = fun z : ℝ × ℝ ↦ (z.1 + z.2 + α * Real.sin z.1,
    z.2 + α * Real.sin z.1) from funext (chirikovStandardMap_def α)]
  have hs : ContDiff ℝ n (fun z : ℝ × ℝ ↦ α * Real.sin z.1) :=
    contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)
  exact ((contDiff_fst.add contDiff_snd).add hs).prodMk (contDiff_snd.add hs)
/-- The Chirikov Standard Map is a bijection $\mathbb{R}^2 \to \mathbb{R}^2$. -/
theorem bijective_chirikovStandardMap (α : ℝ) : Bijective (chirikovStandardMap α) :=
  (chirikovStandardEquiv α).bijective
private theorem hasFDerivAt_chirikovStandardMap (α : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (chirikovStandardMap α) ((fst ℝ ℝ ℝ + snd ℝ ℝ ℝ +
      (α * Real.cos z.1) • fst ℝ ℝ ℝ).prod (snd ℝ ℝ ℝ + (α * Real.cos z.1) • fst ℝ ℝ ℝ)) z := by
  have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ α * Real.sin w.1) ((α * Real.cos z.1) • fst ℝ ℝ ℝ) z :=
    by simpa [Function.comp_def, mul_smul] using
      ((Real.hasStrictDerivAt_sin z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst).const_mul α
  rw [show chirikovStandardMap α = fun w : ℝ × ℝ ↦ (w.1 + w.2 + α * Real.sin w.1,
    w.2 + α * Real.sin w.1) from funext (chirikovStandardMap_def α)]
  exact ((hasFDerivAt_fst.add hasFDerivAt_snd).add hsin).prodMk (hasFDerivAt_snd.add hsin)
/-- Jacobian determinant of `chirikovStandardMap α` equals `1` everywhere on $\mathbb{R}^2$. -/
theorem det_fderiv_chirikovStandardMap (α : ℝ) (z : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ (chirikovStandardMap α) z).toLinearMap = 1 := by
  rw [det_fderiv_planar_eq, (hasFDerivAt_chirikovStandardMap α z).fderiv]; simp [planarDet_apply]
/-- Trace of the Jacobian of `chirikovStandardMap α` at `(x, y)` is `2 + α * cos x`. -/
theorem trace_fderiv_chirikovStandardMap (α : ℝ) (z : ℝ × ℝ) : LinearMap.trace ℝ (ℝ × ℝ)
    (fderiv ℝ (chirikovStandardMap α) z).toLinearMap = 2 + α * Real.cos z.1 := by
  rw [(hasFDerivAt_chirikovStandardMap α z).fderiv, LinearMap.trace_eq_matrix_trace ℝ
    (Module.Basis.finTwoProd ℝ), Matrix.trace_fin_two]; simp [LinearMap.toMatrix_apply]; ring
/-- The Chirikov Standard Map is globally area-preserving on $\mathbb{R}^2$. -/
theorem isAreaPreserving_chirikovStandardMap (α : ℝ) : IsAreaPreserving (chirikovStandardMap α) :=
  ⟨contDiff_chirikovStandardMap α, det_fderiv_chirikovStandardMap α⟩
/-- Cylinder periodicity of `Dynamics.chirikovStandardMap` in the angular coordinate. -/
theorem chirikovStandardMap_add_two_pi (α x y : ℝ) : chirikovStandardMap α (x + 2 * Real.pi, y) =
    ((chirikovStandardMap α (x, y)).1 + 2 * Real.pi, (chirikovStandardMap α (x, y)).2) :=
  Prod.ext ((isExactMonotoneTwistMap_chirikovStandardMap α).fst_add_two_pi x y)
    ((isExactMonotoneTwistMap_chirikovStandardMap α).snd_add_two_pi x y)
/-- $(\pi, 0)$ is a fixed point of `chirikovStandardMap α` for every $\alpha \in \mathbb{R}$. -/
theorem chirikovStandardMap_pi_zero (α : ℝ) : IsFixedPt (chirikovStandardMap α) (Real.pi, 0) := by
  simp [IsFixedPt, chirikovStandardMap_def]
/-- Elliptic stability at $(\pi, 0)$ for $0 < \alpha < 4$. -/
theorem elliptic_fixedPt_chirikovStandardMap {α : ℝ} (hα0 : 0 < α) (hα4 : α < 4) :
    IsFixedPt (chirikovStandardMap α) (Real.pi, 0) ∧
      LinearMap.det (fderiv ℝ (chirikovStandardMap α) (Real.pi, 0)).toLinearMap = 1 ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (chirikovStandardMap α) (Real.pi, 0)).toLinearMap =
        2 - α ∧ LinearMap.trace ℝ (ℝ × ℝ)
          (fderiv ℝ (chirikovStandardMap α) (Real.pi, 0)).toLinearMap ∈ Ioo (-2 : ℝ) 2 := by
  refine ⟨chirikovStandardMap_pi_zero α, det_fderiv_chirikovStandardMap α (Real.pi, 0),
    by simp [trace_fderiv_chirikovStandardMap]; ring, ?_⟩
  rw [trace_fderiv_chirikovStandardMap]; simp only [Real.cos_pi, mul_neg, mul_one, mem_Ioo]
  exact ⟨by linarith, by linarith⟩
/-- Explicit elliptic stability witness for `chirikovStandardMap (π / 4)` at $(\pi, 0)$. -/
theorem elliptic_fixedPt_chirikovStandardMap_pi_div_four : let α : ℝ := Real.pi / 4
    IsFixedPt (chirikovStandardMap α) (Real.pi, 0) ∧
      LinearMap.det (fderiv ℝ (chirikovStandardMap α) (Real.pi, 0)).toLinearMap = 1 ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (chirikovStandardMap α) (Real.pi, 0)).toLinearMap ∈
        Ioo (-2 : ℝ) 2 :=
  let h := elliptic_fixedPt_chirikovStandardMap (div_pos Real.pi_pos (by norm_num))
    (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4) |>.mpr (by linarith [Real.pi_lt_four]))
  ⟨h.1, h.2.1, h.2.2.2⟩
end StandardMap

section QuadraticEmbedding
open DiscreteConvolution AddCircle
open DiscreteConvolution.AddLpOneAlgebra (shiftMultiplier ofConv_add_apply ofConv_sub_apply
  ofConv_smul_apply ofConv_zero_apply ofConv_star_apply ofConv_mul_apply)
/-- Diagonal Fourier differentiation multiplier $D(a)_n = 2\pi i n a_n$. -/
noncomputable def fourierDiffSeq (a : ℤ → ℂ) (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * n * a n
@[simp, grind =] lemma fourierDiffSeq_apply (a : ℤ → ℂ) (n : ℤ) :
    fourierDiffSeq a n = 2 * Real.pi * Complex.I * (n : ℂ) * a n := rfl
/-- Discrete convolution $(u * v)_n = \sum_{k \in \mathbb{Z}} u_k v_{n - k}$. -/
noncomputable def fourierConvSeq (u v : ℤ → ℂ) (n : ℤ) : ℂ := ∑' k : ℤ, u k * v (n - k)
@[simp, grind =] lemma fourierConvSeq_apply (u v : ℤ → ℂ) (n : ℤ) :
    fourierConvSeq u v n = ∑' k : ℤ, u k * v (n - k) := rfl
lemma fourierConvSeq_ofConv (a b : AddLpOneAlgebra ℤ) (n : ℤ) :
    fourierConvSeq a.ofConv b.ofConv n = (a * b).ofConv n := (ofConv_mul_apply a b n).symm
/-- Wiener $\ell^1(\mathbb{Z})$ element of a $1$-periodic $C^1$ function via Katznelson. -/
noncomputable def periodicWiener {f : ℝ → ℂ} (hper : Periodic f 1) (hf : ContDiff ℝ 1 f) :
    AddLpOneAlgebra ℤ := (fourierSynthesisStarAlgEquiv 1).symm
  ⟨periodicToContinuousMap hper hf.continuous, katznelson_mem_wienerSubalgebra hper hf⟩
@[simp, grind =] lemma ofConv_periodicWiener {f : ℝ → ℂ} (hper : Periodic f 1)
    (hf : ContDiff ℝ 1 f) (n : ℤ) : (periodicWiener hper hf).ofConv n =
      fourierCoeff (periodicToContinuousMap hper hf.continuous : UnitAddCircle → ℂ) n :=
  ofConv_fourierSynthesisStarAlgEquiv_symm_apply (T := 1) _ n
/-- Fourier differentiation identity for $1$-periodic $C^1$ functions. -/
theorem fourierCoeff_periodic_deriv {f : ℝ → ℂ} (hper : Periodic f 1) (hf : ContDiff ℝ 1 f)
    (n : ℤ) : fourierCoeff (periodicToContinuousMap hper.deriv
        (hf.continuous_deriv le_rfl) : UnitAddCircle → ℂ) n = 2 * Real.pi * Complex.I * (n : ℂ) *
        fourierCoeff (periodicToContinuousMap hper hf.continuous : UnitAddCircle → ℂ) n := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (periodicToContinuousMap hper hf.continuous)
      (y : UnitAddCircle)) ((periodicToContinuousMap hper.deriv
        (hf.continuous_deriv le_rfl)) (x : UnitAddCircle)) x := by
    rw [show (fun y : ℝ ↦ (periodicToContinuousMap hper hf.continuous) (y : UnitAddCircle)) = f
      from funext (periodicToContinuousMap_coe hper hf.continuous), periodicToContinuousMap_coe]
    exact (hf.differentiable one_ne_zero x).hasDerivAt
  simpa using TauCeti.fourierCoeff_of_hasDerivAt (T := (1 : ℝ)) hd
    (periodicToContinuousMap hper.deriv (hf.continuous_deriv le_rfl)).continuous n
/-- `periodicWiener` of $f'$ equals `fourierDiffSeq` of `periodicWiener` of $f$. -/
theorem ofConv_periodicWiener_deriv {f : ℝ → ℂ} (hper : Periodic f 1) (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 (deriv f)) (n : ℤ) : (periodicWiener hper.deriv hf').ofConv n =
    fourierDiffSeq (periodicWiener hper hf).ofConv n := by
  rw [fourierDiffSeq_apply, ofConv_periodicWiener, ofConv_periodicWiener]
  exact fourierCoeff_periodic_deriv hper hf n
private lemma contDiff_one_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((one_add_one_eq_two (R := WithTop ℕ∞) ▸ hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).deriv'
private noncomputable def periodicRealWiener {f : ℝ → ℝ} (hper : Periodic f 1)
    (hf : ContDiff ℝ 1 f) : AddLpOneAlgebra ℤ := periodicWiener (f := ⇑Complex.ofRealCLM ∘ f)
  (fun θ ↦ congrArg Complex.ofReal (hper θ)) (Complex.ofRealCLM.contDiff.comp hf)
private lemma fourierSynthesis_periodicRealWiener {f : ℝ → ℝ} (hper : Periodic f 1)
    (hf : ContDiff ℝ 1 f) (θ : ℝ) : fourierSynthesis 1 (periodicRealWiener hper hf)
      (θ : UnitAddCircle) = (f θ : ℂ) := by
  dsimp only [periodicRealWiener, periodicWiener]
  rw [← coe_fourierSynthesisStarAlgEquiv_apply, (fourierSynthesisStarAlgEquiv 1).apply_symm_apply]
  exact periodicToContinuousMap_coe _ _ θ
private lemma ofConv_periodicRealWiener_deriv {f : ℝ → ℝ} (hper : Periodic f 1)
    (hf : ContDiff ℝ 2 f) (n : ℤ) : (periodicRealWiener hper.deriv (contDiff_one_deriv hf)).ofConv
      n = fourierDiffSeq (periodicRealWiener hper (hf.of_le one_le_two)).ofConv n := by
  have hfc := Complex.ofRealCLM.contDiff.comp hf
  have hperC : Periodic (⇑Complex.ofRealCLM ∘ f) 1 := fun θ ↦ congrArg Complex.ofReal (hper θ)
  refine (ofConv_periodicWiener _ _ n).trans (Eq.trans ?_ (congrArg
    (2 * Real.pi * Complex.I * (n : ℂ) * ·) (ofConv_periodicWiener hperC _ n).symm))
  rw [← fourierCoeff_periodic_deriv hperC (hfc.of_le one_le_two) n]; congr 1
  ext z; induction z using QuotientAddGroup.induction_on with | H θ =>
  refine (periodicToContinuousMap_coe _ _ θ).trans (Eq.trans ?_
    (periodicToContinuousMap_coe (f := deriv (⇑Complex.ofRealCLM ∘ f)) _ _ θ).symm)
  exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
    (hf.differentiable two_ne_zero θ).hasDerivAt).deriv).symm
private lemma ofReal_fourierSynthesis_re {a : AddLpOneAlgebra ℤ} (ha : star a = a)
    (x : UnitAddCircle) : (((fourierSynthesis 1 a x).re : ℝ) : ℂ) = fourierSynthesis 1 a x := by
  have hs := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ g x) (fourierSynthesis_star (T := 1) a)
  rw [ha] at hs; exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hs.symm).symm
private noncomputable def synRe (x : AddLpOneAlgebra ℤ) (θ : ℝ) : ℝ :=
  (fourierSynthesis 1 x (θ : UnitAddCircle)).re
private lemma tsum_ofConv_eq_synRe_zero {x : AddLpOneAlgebra ℤ} (hx : star x = x) :
    (∑' n : ℤ, x.ofConv n) = ((synRe x 0 : ℝ) : ℂ) := by
  dsimp only [synRe]; rw [← fourierSynthesis_unit_eval_zero x,
    show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl, ofReal_fourierSynthesis_re hx]
private lemma synRe_zero (θ : ℝ) : synRe 0 θ = 0 := by simp [synRe, fourierSynthesis_zero]
private lemma synRe_add (x y : AddLpOneAlgebra ℤ) (θ : ℝ) :
    synRe (x + y) θ = synRe x θ + synRe y θ := by simp [synRe, fourierSynthesis_add]
private lemma synRe_sub (x y : AddLpOneAlgebra ℤ) (θ : ℝ) : synRe (x - y) θ =
    synRe x θ - synRe y θ := by
  dsimp only [synRe]; rw [← fourierSynthesisStarAlgHom_apply, map_sub]; simp
private lemma synRe_smul_real (r : ℝ) (x : AddLpOneAlgebra ℤ) (θ : ℝ) :
    synRe ((r : ℂ) • x) θ = r * synRe x θ := by
  dsimp only [synRe]; rw [fourierSynthesis_smul]; simp [Complex.mul_re]
private lemma synRe_mul {x y : AddLpOneAlgebra ℤ} (hx : star x = x) (hy : star y = y) (θ : ℝ) :
    synRe (x * y) θ = synRe x θ * synRe y θ := by
  dsimp only [synRe]; rw [fourierSynthesis_mul, ContinuousMap.coe_mul, Pi.mul_apply]
  conv_lhs => rw [← ofReal_fourierSynthesis_re hx, ← ofReal_fourierSynthesis_re hy]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
/-- Three-component unfolded Chirikov Standard Map operator in function space. -/
noncomputable def stdMapFnOp (α ρ β : ℝ) (K₁ K₂ : ℝ → ℝ) : ℝ × (ℝ → ℝ) × (ℝ → ℝ) :=
  (K₂ 0, fun θ ↦ K₁ θ + K₂ θ + α * Real.sin (K₁ θ) - (1 + β) * K₁ (θ + ρ),
    fun θ ↦ K₂ θ + α * Real.sin (K₁ θ) - (1 + β) * K₂ (θ + ρ))
/-- Characterization of zeros of `stdMapFnOp` and equivalence with `paramUnfoldedOp`. -/
theorem stdMapFnOp_eq_zero_iff_paramUnfoldedOp {α ρ β : ℝ} {K₁ K₂ : ℝ → ℝ} :
    stdMapFnOp α ρ β K₁ K₂ = (0, 0, 0) ↔ paramUnfoldedOp (chirikovStandardMap α)
      (0, 0) (0, 1) ρ β (fun θ ↦ (K₁ θ, K₂ θ)) = (0, 0) := by
  dsimp only [stdMapFnOp]; rw [paramUnfoldedOp_eq_zero_iff, Prod.mk.injEq, Prod.mk.injEq]
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero, planarDot_apply, Prod.fst_sub, Prod.snd_sub,
    zero_sub, mul_zero, mul_one, zero_add, neg_eq_zero]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun θ ↦ Prod.ext (by simp [chirikovStandardMap_fst, h1 θ])
    (by simp [chirikovStandardMap_snd, h2 θ])⟩, fun ⟨h0, h⟩ ↦ ⟨h0,
    fun θ ↦ by simpa [chirikovStandardMap_fst] using congrArg Prod.fst (h θ),
    fun θ ↦ by simpa [chirikovStandardMap_snd] using congrArg Prod.snd (h θ)⟩⟩
/-- Fourier coefficients of $\theta \mapsto \sin(\mathrm{fourierSynthesis}\,1\,a\,\theta)$. -/
noncomputable def stdMapFourierSinSeq (a : AddLpOneAlgebra ℤ) (n : ℤ) : ℂ :=
  fourierCoeff (fun x : UnitAddCircle ↦ Complex.sin (fourierSynthesis 1 a x)) n
@[simp, grind =] lemma stdMapFourierSinSeq_apply (a : AddLpOneAlgebra ℤ) (n : ℤ) :
    stdMapFourierSinSeq a n =
      fourierCoeff (fun x : UnitAddCircle ↦ Complex.sin (fourierSynthesis 1 a x)) n := rfl
/-- Three-component unfolded Chirikov Standard Map operator in Fourier sequence space. -/
noncomputable def stdMapFourierOp (α ρ β : ℝ) (a b : AddLpOneAlgebra ℤ) :
    ℂ × (ℤ → ℂ) × (ℤ → ℂ) := (∑' n : ℤ, b.ofConv n,
  fun n ↦ a.ofConv n + b.ofConv n + (α : ℂ) * stdMapFourierSinSeq a n -
    ((1 + β : ℝ) : ℂ) * (shiftMultiplier 1 ρ a).ofConv n,
  fun n ↦ b.ofConv n + (α : ℂ) * stdMapFourierSinSeq a n -
    ((1 + β : ℝ) : ℂ) * (shiftMultiplier 1 ρ b).ofConv n)
private lemma fourier_shift_sin_vanish (α ρ β : ℝ) {a x y : AddLpOneAlgebra ℤ}
    (ha : star a = a) (hx : star x = x) (hy : star y = y) :
    (∀ n : ℤ, x.ofConv n + (α : ℂ) * stdMapFourierSinSeq a n -
        ((1 + β : ℝ) : ℂ) * (shiftMultiplier 1 ρ y).ofConv n = 0) ↔
      (∀ θ : ℝ, synRe x θ + α * Real.sin (synRe a θ) - (1 + β) * synRe y (θ + ρ) = 0) := by
  let w := x - ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ y
  let csin : C(UnitAddCircle, ℂ) := ⟨fun z ↦ Complex.sin (fourierSynthesis 1 a z),
    Complex.continuous_sin.comp (fourierSynthesis 1 a).2⟩
  let g : C(UnitAddCircle, ℂ) := fourierSynthesis 1 w + (α : ℂ) • csin
  have hint (h : C(UnitAddCircle, ℂ)) : Integrable (h : UnitAddCircle → ℂ) haarAddCircle :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc (n : ℤ) : fourierCoeff (g : UnitAddCircle → ℂ) n = x.ofConv n + (α : ℂ) *
      stdMapFourierSinSeq a n - ((1 + β : ℝ) : ℂ) * (shiftMultiplier 1 ρ y).ofConv n := by
    change fourierCoeff (⇑(fourierSynthesis 1 w) + ⇑((α : ℂ) • csin)) n = _
    rw [fourierCoeff.add (hint _) (hint _), Pi.add_apply, ContinuousMap.coe_smul,
      fourierCoeff.const_smul, fourierCoeff_fourierSynthesis]
    simp only [w, csin, stdMapFourierSinSeq, ofConv_sub_apply, ofConv_smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul]; ring
  have hev (θ : ℝ) : g (θ : UnitAddCircle) =
      ((synRe x θ + α * Real.sin (synRe a θ) - (1 + β) * synRe y (θ + ρ) : ℝ) : ℂ) := by
    change fourierSynthesis 1 w ↑θ + (α : ℂ) * Complex.sin (fourierSynthesis 1 a ↑θ) = _
    rw [show fourierSynthesis 1 w ↑θ = fourierSynthesis 1 x ↑θ - ((1 + β : ℝ) : ℂ) *
      fourierSynthesis 1 (shiftMultiplier 1 ρ y) ↑θ by dsimp only [w]; rw [
      ← fourierSynthesisStarAlgHom_apply, map_sub, map_smul]; simp,
      fourierSynthesis_unit_shiftMultiplier_eq_circleRotation, circleRotation_coe, add_comm ρ θ,
      ← ofReal_fourierSynthesis_re hx, ← ofReal_fourierSynthesis_re hy,
      ← ofReal_fourierSynthesis_re ha, ← Complex.ofReal_sin]; push_cast; dsimp [synRe]; ring
  simp_rw [← hfc]; refine ⟨fun h θ ↦ Complex.ofReal_eq_zero.mp ((hev θ).symm.trans (congrArg
    (fun q : C(UnitAddCircle, ℂ) ↦ q ↑θ) (ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero
      g h))), fun h n ↦ ?_⟩
  rw [show g = 0 from ContinuousMap.ext fun z ↦ QuotientAddGroup.induction_on z fun θ ↦ by
    simp [hev θ, h θ], ContinuousMap.coe_zero]
  change fourierCoeff (fun _ : UnitAddCircle ↦ (0 : ℂ)) n = 0
  simpa using congrFun (fourierCoeff_const (T := (1 : ℝ)) (0 : ℂ)) n
/-- Equivalence between `stdMapFourierOp α ρ β a b = 0` and `stdMapFnOp` for Hermitian `a, b`. -/
theorem stdMapFourierOp_eq_zero_iff_fnOp {α ρ β : ℝ} {a b : AddLpOneAlgebra ℤ}
    (ha : star a = a) (hb : star b = b) : stdMapFourierOp α ρ β a b = (0, 0, 0) ↔
    stdMapFnOp α ρ β (fun θ ↦ (fourierSynthesis 1 a (θ : UnitAddCircle)).re)
      (fun θ ↦ (fourierSynthesis 1 b (θ : UnitAddCircle)).re) = (0, 0, 0) := by
  change stdMapFourierOp α ρ β a b = (0, 0, 0) ↔ stdMapFnOp α ρ β (synRe a) (synRe b) = (0, 0, 0)
  simp only [stdMapFourierOp, stdMapFnOp, Prod.mk.injEq, funext_iff, Pi.zero_apply]
  refine and_congr (by rw [tsum_ofConv_eq_synRe_zero hb, Complex.ofReal_eq_zero]) (and_congr ?_ ?_)
  · have hab := fourier_shift_sin_vanish α ρ β ha
      (by rw [star_add]; exact congrArg₂ (· + ·) ha hb) ha
    simpa only [ofConv_add_apply, synRe_add] using hab
  · exact fourier_shift_sin_vanish α ρ β ha hb hb
/-- Seven-component quadratic Standard Map operator in function space with `C * deriv K₁` in the
seventh component. -/
noncomputable def stdMapPrintedQuadraticFnOp (α ρ β γ ω₀ : ℝ) (K₁ K₂ C S : ℝ → ℝ) :
    ℝ × ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) := (K₂ 0, S 0 - Real.sin (K₁ 0),
  C 0 - Real.cos (K₁ 0), fun θ ↦ K₁ θ + K₂ θ + α * S θ - (1 + β) * K₁ (θ + ρ),
  fun θ ↦ K₂ θ + α * S θ - (1 + β) * K₂ (θ + ρ),
  fun θ ↦ deriv S θ - C θ * deriv K₁ θ - γ * S θ + ω₀ * C θ,
  fun θ ↦ deriv C θ + C θ * deriv K₁ θ - γ * C θ - ω₀ * S θ)
/-- **Repaired** 7-component quadratic Standard Map operator (`S * K₁'` in component 7). -/
noncomputable def stdMapQuadraticFnOp (α ρ β γ ω₀ : ℝ) (K₁ K₂ C S : ℝ → ℝ) :
    ℝ × ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) := (K₂ 0, S 0 - Real.sin (K₁ 0),
  C 0 - Real.cos (K₁ 0), fun θ ↦ K₁ θ + K₂ θ + α * S θ - (1 + β) * K₁ (θ + ρ),
  fun θ ↦ K₂ θ + α * S θ - (1 + β) * K₂ (θ + ρ),
  fun θ ↦ deriv S θ - C θ * deriv K₁ θ - γ * S θ + ω₀ * C θ,
  fun θ ↦ deriv C θ + S θ * deriv K₁ θ - γ * C θ - ω₀ * S θ)
/-- Characterization of zeros of `stdMapQuadraticFnOp`. -/
theorem stdMapQuadraticFnOp_eq_zero_iff {α ρ β γ ω₀ : ℝ} {K₁ K₂ C S : ℝ → ℝ} :
    stdMapQuadraticFnOp α ρ β γ ω₀ K₁ K₂ C S = 0 ↔ K₂ 0 = 0 ∧ S 0 = Real.sin (K₁ 0) ∧
      C 0 = Real.cos (K₁ 0) ∧ (∀ θ : ℝ, K₁ θ + K₂ θ + α * S θ = (1 + β) * K₁ (θ + ρ)) ∧
      (∀ θ : ℝ, K₂ θ + α * S θ = (1 + β) * K₂ (θ + ρ)) ∧
      (∀ θ : ℝ, deriv S θ - C θ * deriv K₁ θ - γ * S θ + ω₀ * C θ = 0) ∧
      (∀ θ : ℝ, deriv C θ + S θ * deriv K₁ θ - γ * C θ - ω₀ * S θ = 0) := by
  simp only [stdMapQuadraticFnOp, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero]
/-- Seven-component quadratic Standard Map operator in Fourier space with `c * Da` in the seventh
component. -/
noncomputable def stdMapPrintedQuadraticFourierOp (α ρ β γ ω₀ : ℝ) (a b c s : AddLpOneAlgebra ℤ) :
    ℂ × ℂ × ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ × (ℤ → ℂ) × (ℤ → ℂ) :=
  (∑' n : ℤ, b.ofConv n, (∑' n : ℤ, s.ofConv n) - Complex.sin (∑' n : ℤ, a.ofConv n),
    (∑' n : ℤ, c.ofConv n) - Complex.cos (∑' n : ℤ, a.ofConv n),
    a + b + (α : ℂ) • s - ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ a,
    b + (α : ℂ) • s - ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ b,
    fun n ↦ fourierDiffSeq s.ofConv n - fourierConvSeq c.ofConv (fourierDiffSeq a.ofConv) n -
      (γ : ℂ) * s.ofConv n + (ω₀ : ℂ) * c.ofConv n,
    fun n ↦ fourierDiffSeq c.ofConv n + fourierConvSeq c.ofConv (fourierDiffSeq a.ofConv) n -
      (γ : ℂ) * c.ofConv n - (ω₀ : ℂ) * s.ofConv n)
/-- **Repaired** 7-component quadratic Standard Map operator in Fourier space (`s * Da` in 7). -/
noncomputable def stdMapQuadraticFourierOp (α ρ β γ ω₀ : ℝ) (a b c s : AddLpOneAlgebra ℤ) :
    ℂ × ℂ × ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ × (ℤ → ℂ) × (ℤ → ℂ) :=
  (∑' n : ℤ, b.ofConv n, (∑' n : ℤ, s.ofConv n) - Complex.sin (∑' n : ℤ, a.ofConv n),
    (∑' n : ℤ, c.ofConv n) - Complex.cos (∑' n : ℤ, a.ofConv n),
    a + b + (α : ℂ) • s - ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ a,
    b + (α : ℂ) • s - ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ b,
    fun n ↦ fourierDiffSeq s.ofConv n - fourierConvSeq c.ofConv (fourierDiffSeq a.ofConv) n -
      (γ : ℂ) * s.ofConv n + (ω₀ : ℂ) * c.ofConv n,
    fun n ↦ fourierDiffSeq c.ofConv n + fourierConvSeq s.ofConv (fourierDiffSeq a.ofConv) n -
      (γ : ℂ) * c.ofConv n - (ω₀ : ℂ) * s.ofConv n)
private noncomputable def toRealW (f : ℝ → ℝ) (hp : Periodic f 1) (hc : ContDiff ℝ 2 f) :
    AddLpOneAlgebra ℤ := periodicRealWiener hp (hc.of_le one_le_two)
private lemma deriv_ofReal {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (θ : ℝ) :
    HasDerivAt (fun t ↦ (g t : ℂ)) ((deriv g θ : ℝ) : ℂ) θ := by
  simpa [Function.comp_def] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hg.differentiable one_ne_zero θ).hasDerivAt
/-- **Exact coupled trigonometric ODE unfolding characterization**. -/
theorem stdMapTrigUnfolding_iff {K₁ S C : ℝ → ℝ} (hperK : Periodic K₁ 1) (hperS : Periodic S 1)
    (hperC : Periodic C 1) (hK : ContDiff ℝ 1 K₁) (hS : ContDiff ℝ 1 S) (hC : ContDiff ℝ 1 C)
    (γ ω₀ : ℝ) : (S 0 = Real.sin (K₁ 0) ∧ C 0 = Real.cos (K₁ 0) ∧
      (∀ θ : ℝ, deriv S θ - C θ * deriv K₁ θ - γ * S θ + ω₀ * C θ = 0) ∧
      (∀ θ : ℝ, deriv C θ + S θ * deriv K₁ θ - γ * C θ - ω₀ * S θ = 0)) ↔
    (γ = 0 ∧ (∃ k : ℤ, ω₀ = 2 * Real.pi * (k : ℝ)) ∧
      ∀ θ : ℝ, S θ = Real.sin (K₁ θ - ω₀ * θ) ∧ C θ = Real.cos (K₁ θ - ω₀ * θ)) := by
  constructor
  · rintro ⟨hS0, hC0, hS', hC'⟩
    let Z (θ : ℝ) : ℂ := (C θ : ℂ) + Complex.I * (S θ : ℂ)
    let φ (θ : ℝ) : ℂ := -(γ : ℂ) * θ - Complex.I * ((K₁ θ : ℂ) - ω₀ * θ)
    let W (θ : ℝ) : ℂ := Z θ * Complex.exp (φ θ)
    have hW_deriv (θ : ℝ) : HasDerivAt W 0 θ := by
      have hθ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := by simpa using deriv_ofReal contDiff_id θ
      have h1 : HasDerivAt (fun t : ℝ ↦ -(γ : ℂ) * (t : ℂ)) (-(γ : ℂ)) θ := by
        simpa using hθ.const_mul (-(γ : ℂ))
      have h2 : HasDerivAt (fun t : ℝ ↦ (ω₀ : ℂ) * (t : ℂ)) (ω₀ : ℂ) θ := by
        simpa using hθ.const_mul (ω₀ : ℂ)
      refine (((deriv_ofReal hC θ).add ((deriv_ofReal hS θ).const_mul Complex.I)).mul
        (h1.sub (((deriv_ofReal hK θ).sub h2).const_mul Complex.I)).cexp).congr_deriv ?_
      have hS1 : ((deriv S θ : ℝ) : ℂ) = C θ * ((deriv K₁ θ : ℝ) : ℂ) + γ * S θ - ω₀ * C θ := by
        exact_mod_cast sub_eq_zero.mp (by linarith [hS' θ])
      have hC1 : ((deriv C θ : ℝ) : ℂ) = -S θ * ((deriv K₁ θ : ℝ) : ℂ) + γ * C θ + ω₀ * S θ := by
        exact_mod_cast sub_eq_zero.mp (by linarith [hC' θ])
      simp only [Pi.add_apply, Pi.sub_apply]; rw [hS1, hC1]; linear_combination
        -(S θ : ℂ) * Complex.exp (φ θ) * (((deriv K₁ θ : ℝ) : ℂ) - ω₀) * Complex.I_sq
    have hZ_eq (θ : ℝ) : Z θ = Complex.exp ((γ : ℂ) * θ + Complex.I * ((K₁ θ : ℂ) - ω₀ * θ)) := by
      have h1 := congrArg (· * Complex.exp (-φ θ)) (is_const_of_deriv_eq_zero
        (fun t ↦ (hW_deriv t).differentiableAt) (fun t ↦ (hW_deriv t).deriv) θ 0)
      have hW0 : W 0 = 1 := by
        have h0 : (Real.cos (K₁ 0) : ℂ) + Complex.I * Real.sin (K₁ 0) =
            Complex.exp ((K₁ 0 : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
        dsimp only [W, Z, φ]; rw [hC0, hS0, h0, ← Complex.exp_add, show (K₁ 0 : ℂ) * Complex.I +
          (-(γ : ℂ) * (0 : ℝ) - Complex.I * ((K₁ 0 : ℂ) - ω₀ * (0 : ℝ))) = 0 by (simp; ring),
          Complex.exp_zero]
      rw [hW0, one_mul] at h1; dsimp only [W] at h1
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] at h1
      rw [h1]; dsimp only [φ]; congr 1; ring
    have hexp_one : Complex.exp ((γ : ℂ) - Complex.I * ω₀) = 1 := by
      have h10 : Z 1 = Z 0 := by simp only [Z, show C 1 = C 0 from by simpa using hperC 0,
        show S 1 = S 0 from by simpa using hperS 0]
      rw [hZ_eq 1, hZ_eq 0, show K₁ 1 = K₁ 0 from by simpa using hperK 0] at h10
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, sub_zero,
        zero_add] at h10
      rw [show (γ : ℂ) + Complex.I * ((K₁ 0 : ℂ) - ω₀) = ((γ : ℂ) - Complex.I * ω₀) +
        Complex.I * K₁ 0 by ring, Complex.exp_add] at h10
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h10.trans (one_mul _).symm)
    have hnorm : ‖Complex.exp ((γ : ℂ) - Complex.I * ω₀)‖ = ‖(1 : ℂ)‖ := congrArg _ hexp_one
    have hγ : γ = 0 := Real.exp_injective
      ((by simpa [Complex.norm_exp] using hnorm : Real.exp γ = 1).trans Real.exp_zero.symm)
    refine ⟨hγ, ?_, fun θ ↦ ?_⟩
    · rw [hγ, Complex.ofReal_zero, zero_sub] at hexp_one
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_one
      have hceq : (ω₀ : ℂ) = (((-n : ℤ) : ℝ) * (2 * Real.pi) : ℂ) :=
        mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination -hn)
      exact ⟨-n, Complex.ofReal_inj.mp (by rw [hceq]; push_cast; ring)⟩
    · have hZθ : Z θ = (Real.cos (K₁ θ - ω₀ * θ) : ℂ) +
          Complex.I * (Real.sin (K₁ θ - ω₀ * θ) : ℂ) := by
        have harg : Complex.I * ((K₁ θ : ℂ) - ω₀ * θ) =
            ((K₁ θ - ω₀ * θ : ℝ) : ℂ) * Complex.I := by
          rw [Complex.ofReal_sub, Complex.ofReal_mul]; ring
        rw [hZ_eq θ, hγ, Complex.ofReal_zero, zero_mul, zero_add, harg,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      dsimp only [Z] at hZθ
      exact ⟨by simpa only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] using congrArg Complex.im hZθ,
        by simpa only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero] using
          congrArg Complex.re hZθ⟩
  · rintro ⟨rfl, _, htrig⟩
    have hdθ (θ : ℝ) : HasDerivAt (fun t ↦ K₁ t - ω₀ * t) (deriv K₁ θ - ω₀) θ :=
      (hK.differentiable one_ne_zero θ).hasDerivAt.sub
        (by simpa using (hasDerivAt_id θ).const_mul ω₀)
    refine ⟨by simpa using (htrig 0).1, by simpa using (htrig 0).2, fun θ ↦ ?_, fun θ ↦ ?_⟩
    · rw [show S = Real.sin ∘ fun t ↦ K₁ t - ω₀ * t from funext fun t ↦ (htrig t).1,
        ((Real.hasDerivAt_sin _).comp θ (hdθ θ)).deriv, (htrig θ).2]; ring
    · rw [show C = Real.cos ∘ fun t ↦ K₁ t - ω₀ * t from funext fun t ↦ (htrig t).2,
        ((Real.hasDerivAt_cos _).comp θ (hdθ θ)).deriv, (htrig θ).1]; ring
private lemma fourier_quad_odes_zero {K₁ C S F₇ : ℝ → ℝ} (ω₀ : ℝ) (hperK : Periodic K₁ 1)
    (hperC : Periodic C 1) (hperS : Periodic S 1) (hperF : Periodic F₇ 1) (hK : ContDiff ℝ 2 K₁)
    (hC : ContDiff ℝ 2 C) (hS : ContDiff ℝ 2 S) (hF : ContDiff ℝ 2 F₇) (hS0 : S 0 = Real.sin (K₁ 0))
    (hC0 : C 0 = Real.cos (K₁ 0)) (hodeS : ∀ θ : ℝ, deriv S θ - C θ * deriv K₁ θ - 0 * S θ +
      ω₀ * C θ = 0) (hodeC : ∀ θ : ℝ, deriv C θ + F₇ θ * deriv K₁ θ - 0 * C θ - ω₀ * S θ = 0) :
    let a := toRealW K₁ hperK hK; let c := toRealW C hperC hC
    let s := toRealW S hperS hS; let f₇ := toRealW F₇ hperF hF
    ((∑' n : ℤ, s.ofConv n) - Complex.sin (∑' n : ℤ, a.ofConv n) = 0) ∧
      ((∑' n : ℤ, c.ofConv n) - Complex.cos (∑' n : ℤ, a.ofConv n) = 0) ∧
      (∀ n : ℤ, fourierDiffSeq s.ofConv n - fourierConvSeq c.ofConv (fourierDiffSeq a.ofConv) n -
        (0 : ℂ) * s.ofConv n + (ω₀ : ℂ) * c.ofConv n = 0) ∧
      (∀ n : ℤ, fourierDiffSeq c.ofConv n + fourierConvSeq f₇.ofConv (fourierDiffSeq a.ofConv) n -
        (0 : ℂ) * c.ofConv n - (ω₀ : ℂ) * s.ofConv n = 0) := by
  have hsum {g : ℝ → ℝ} (hp : Periodic g 1) (hg : ContDiff ℝ 2 g) :
      (∑' n : ℤ, (toRealW g hp hg).ofConv n) = (g 0 : ℂ) := by
    rw [← fourierSynthesis_unit_eval_zero, show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
      from rfl]; exact fourierSynthesis_periodicRealWiener hp (hg.of_le one_le_two) 0
  have hode {A B Q : ℝ → ℝ} (hpA : Periodic A 1) (hpB : Periodic B 1) (hpQ : Periodic Q 1)
      (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (hQ : ContDiff ℝ 2 Q) (s₁ s₃ : ℂ) (hf : ∀ θ : ℝ,
      ((deriv A θ : ℝ) : ℂ) + s₁ * (B θ * deriv K₁ θ) + s₃ * Q θ = 0) (n : ℤ) :
      fourierDiffSeq (toRealW A hpA hA).ofConv n + s₁ * fourierConvSeq (toRealW B hpB hB).ofConv
        (fourierDiffSeq (toRealW K₁ hperK hK).ofConv) n + s₃ * (toRealW Q hpQ hQ).ofConv n = 0 := by
    let da := periodicRealWiener hperK.deriv (contDiff_one_deriv hK)
    let W := periodicRealWiener hpA.deriv (contDiff_one_deriv hA) +
      s₁ • (toRealW B hpB hB * da) + s₃ • toRealW Q hpQ hQ
    have hWn := congrArg (fun x : AddLpOneAlgebra ℤ ↦ x.ofConv n) (show W = 0 by
      rw [← (fourierSynthesisStarAlgEquiv 1).symm_apply_apply W,
        show fourierSynthesisStarAlgEquiv 1 W = 0 from Subtype.ext <| ContinuousMap.ext fun z ↦ by
          induction z using QuotientAddGroup.induction_on with | H θ =>
          rw [coe_fourierSynthesisStarAlgEquiv_apply]; simp only [W, da, toRealW,
            fourierSynthesis_add, fourierSynthesis_smul, fourierSynthesis_mul,
            ContinuousMap.coe_add, ContinuousMap.coe_smul, ContinuousMap.coe_mul, Pi.add_apply,
            Pi.smul_apply, Pi.mul_apply, smul_eq_mul, fourierSynthesis_periodicRealWiener,
            ZeroMemClass.coe_zero, ContinuousMap.zero_apply]; exact hf θ, map_zero])
    simp only [W, ofConv_add_apply, ofConv_smul_apply, ofConv_zero_apply] at hWn
    rwa [ofConv_periodicRealWiener_deriv hpA hA n, ← fourierConvSeq_ofConv _ da n,
      show da.ofConv = fourierDiffSeq (toRealW K₁ hperK hK).ofConv from
        funext (ofConv_periodicRealWiener_deriv hperK hK)] at hWn
  refine ⟨by rw [hsum, hsum, ← Complex.ofReal_sin, hS0, sub_self],
    by rw [hsum, hsum, ← Complex.ofReal_cos, hC0, sub_self], fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa [sub_eq_add_neg] using hode hperS hperC hperC hS hC hC (-1) ω₀ (fun θ ↦ by
      exact_mod_cast (by linarith [hodeS θ] : deriv S θ + (-1) * (C θ * deriv K₁ θ) +
        ω₀ * C θ = 0)) n
  · simpa [sub_eq_add_neg] using hode hperC hperF hperS hC hF hS 1 (-ω₀) (fun θ ↦ by
      exact_mod_cast (by linarith [hodeC θ] : deriv C θ + 1 * (F₇ θ * deriv K₁ θ) +
        (-ω₀) * S θ = 0)) n
private lemma periodic_sin_two_pi : Periodic (fun θ ↦ Real.sin (2 * Real.pi * θ)) 1 :=
  fun θ ↦ by dsimp; rw [mul_add, mul_one, Real.sin_add_two_pi]
private lemma contDiff_sin_two_pi : ContDiff ℝ 2 (fun θ ↦ Real.sin (2 * Real.pi * θ)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
private lemma sin_one_gt_sqrt_two_div_two : Real.sqrt 2 / 2 < Real.sin 1 := by
  rw [← Real.sin_pi_div_four]; exact Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_lt_four])
/-- **Non-trigonometric periodic solution when component 7 uses `Dc + c * Da`**: component 7 with
`Dc + c * Da` admits spurious
non-trigonometric solutions $C(\theta) = \exp(-\sin(2\pi\theta))$, $S = 1 - C$. -/
theorem erratum_stdMap_printed_seventh_component :
    let K₁ : ℝ → ℝ := fun θ ↦ Real.sin (2 * Real.pi * θ)
    let C : ℝ → ℝ := fun θ ↦ Real.exp (-Real.sin (2 * Real.pi * θ))
    let S : ℝ → ℝ := fun θ ↦ 1 - Real.exp (-Real.sin (2 * Real.pi * θ))
    ∃ (hperK : Periodic K₁ 1) (hperC : Periodic C 1) (hperS : Periodic S 1)
      (hK : ContDiff ℝ 2 K₁) (hC : ContDiff ℝ 2 C) (hS : ContDiff ℝ 2 S),
      S 0 = Real.sin (K₁ 0) ∧ C 0 = Real.cos (K₁ 0) ∧
      (∀ θ : ℝ, deriv S θ - C θ * deriv K₁ θ - 0 * S θ + 0 * C θ = 0) ∧
      (∀ θ : ℝ, deriv C θ + C θ * deriv K₁ θ - 0 * C θ - 0 * S θ = 0) ∧
      (let toW := fun (f : ℝ → ℝ) (hp : Periodic f 1) (hc : ContDiff ℝ 2 f) ↦
         periodicWiener (f := ⇑Complex.ofRealCLM ∘ f) (fun θ ↦ congrArg Complex.ofReal (hp θ))
           (Complex.ofRealCLM.contDiff.comp (hc.of_le one_le_two))
       stdMapPrintedQuadraticFourierOp 0 0 0 0 0
         (toW K₁ hperK hK) 0 (toW C hperC hC) (toW S hperS hS) = 0) ∧
      S (1 / 4) ≠ Real.sin (K₁ (1 / 4)) ∧ C (1 / 4) ≠ Real.cos (K₁ (1 / 4)) := by
  intro K₁ C S
  have hperK : Periodic K₁ 1 := periodic_sin_two_pi
  have hperC : Periodic C 1 := fun θ ↦ congrArg (fun x ↦ Real.exp (-x)) (hperK θ)
  have hperS : Periodic S 1 := fun θ ↦ congrArg (fun x ↦ 1 - Real.exp (-x)) (hperK θ)
  have hK : ContDiff ℝ 2 K₁ := contDiff_sin_two_pi
  have hC : ContDiff ℝ 2 C := Real.contDiff_exp.comp contDiff_sin_two_pi.neg
  have hS : ContDiff ℝ 2 S := contDiff_const.sub hC
  have hdC (θ : ℝ) : deriv C θ = -C θ * deriv K₁ θ := by
    simpa [C, K₁, mul_comm] using (((hK.differentiable two_ne_zero θ).hasDerivAt.neg).exp).deriv
  have hdS (θ : ℝ) : deriv S θ = C θ * deriv K₁ θ := by
    change deriv (fun t ↦ 1 - C t) θ = _; rw [deriv_const_sub, hdC θ]; ring
  have hodeS (θ : ℝ) : deriv S θ - C θ * deriv K₁ θ - 0 * S θ + 0 * C θ = 0 := by rw [hdS θ]; ring
  have hodeC (θ : ℝ) : deriv C θ + C θ * deriv K₁ θ - 0 * C θ - 0 * S θ = 0 := by rw [hdC θ]; ring
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hK14 : K₁ (1 / 4) = 1 := by dsimp only [K₁]; rw [harg, Real.sin_pi_div_two]
  have hfour := fourier_quad_odes_zero 0 hperK hperC hperS hperC hK hC hS hC
    (by simp [S, K₁]) (by simp [C, K₁]) hodeS hodeC
  refine ⟨hperK, hperC, hperS, hK, hC, hS, by simp [S, K₁], by simp [C, K₁], hodeS, hodeC,
    ?_, ?_, ?_⟩
  · change stdMapPrintedQuadraticFourierOp 0 0 0 0 0
      (toRealW K₁ hperK hK) 0 (toRealW C hperC hC) (toRealW S hperS hS) = 0
    simp only [stdMapPrintedQuadraticFourierOp, Prod.mk_eq_zero, funext_iff]
    exact ⟨by simp, hfour.1, hfour.2.1, by simp, by simp, hfour.2.2.1, hfour.2.2.2⟩
  · have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr
      (by norm_num; exact Real.exp_one_lt_d9.trans (by norm_num))
    have hsq : (2 / 3 : ℝ) < Real.sqrt 2 / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.lt_sqrt (by positivity)]; norm_num
    rw [show S (1 / 4) = 1 - (Real.exp 1)⁻¹ by
      dsimp only [S]; rw [harg, Real.sin_pi_div_two, Real.exp_neg], hK14]
    exact ne_of_lt (by linarith [sin_one_gt_sqrt_two_div_two])
  · have hC_lt : (Real.exp 1)⁻¹ < 1 / 2 := (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
      (by norm_num; linarith [Real.add_one_lt_exp one_ne_zero])
    have hcos_gt : 1 / 2 < Real.cos 1 := by
      rw [← Real.cos_pi_div_three]; exact Real.strictAntiOn_cos
        ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])
    rw [show C (1 / 4) = (Real.exp 1)⁻¹ by
      dsimp only [C]; rw [harg, Real.sin_pi_div_two, Real.exp_neg], hK14]
    exact ne_of_lt (hC_lt.trans hcos_gt)
/-- **Winding-number periodic solutions $\omega_0 = 2\pi k$ ($k \ne 0$)**: omitting
$|\omega_0| < 2\pi$ admits winding
solutions $\omega_0 = 2\pi k$ ($k \ne 0$) to all 7 repaired components with
$(S, C) \ne (\sin K_1, \cos K_1)$. -/
theorem erratum_stdMap_unfolding_winding_omega {K₁ : ℝ → ℝ}
    (hperK : Periodic K₁ 1) (hK : ContDiff ℝ 2 K₁) {k : ℤ} (hk : k ≠ 0) :
    let ω₀ : ℝ := 2 * Real.pi * (k : ℝ)
    let S : ℝ → ℝ := fun θ ↦ Real.sin (K₁ θ - ω₀ * θ)
    let C : ℝ → ℝ := fun θ ↦ Real.cos (K₁ θ - ω₀ * θ)
    ∃ (hperS : Periodic S 1) (hperC : Periodic C 1) (hS : ContDiff ℝ 2 S) (hC : ContDiff ℝ 2 C),
      S 0 = Real.sin (K₁ 0) ∧ C 0 = Real.cos (K₁ 0) ∧
      (∀ θ : ℝ, deriv S θ - C θ * deriv K₁ θ - 0 * S θ + ω₀ * C θ = 0) ∧
      (∀ θ : ℝ, deriv C θ + S θ * deriv K₁ θ - 0 * C θ - ω₀ * S θ = 0) ∧
      (let toW := fun (f : ℝ → ℝ) (hp : Periodic f 1) (hc : ContDiff ℝ 2 f) ↦
         periodicWiener (f := ⇑Complex.ofRealCLM ∘ f) (fun θ ↦ congrArg Complex.ofReal (hp θ))
           (Complex.ofRealCLM.contDiff.comp (hc.of_le one_le_two))
       stdMapQuadraticFourierOp 0 0 0 0 ω₀
         (toW K₁ hperK hK) 0 (toW C hperC hC) (toW S hperS hS) = 0) ∧
      ω₀ ≠ 0 ∧ (S (1 / (4 * |(k : ℝ)|)) ≠ Real.sin (K₁ (1 / (4 * |(k : ℝ)|))) ∨
       C (1 / (4 * |(k : ℝ)|)) ≠ Real.cos (K₁ (1 / (4 * |(k : ℝ)|)))) := by
  intro ω₀ S C
  have hsh (θ : ℝ) : K₁ (θ + 1) - ω₀ * (θ + 1) = (K₁ θ - ω₀ * θ) - (k : ℝ) * (2 * Real.pi) := by
    rw [hperK θ]; dsimp only [ω₀]; ring
  have hperS : Periodic S 1 := fun θ ↦ by dsimp only [S]; rw [hsh, Real.sin_sub_int_mul_two_pi]
  have hperC : Periodic C 1 := fun θ ↦ by dsimp only [C]; rw [hsh, Real.cos_sub_int_mul_two_pi]
  have hS : ContDiff ℝ 2 S := Real.contDiff_sin.comp (hK.sub (contDiff_const.mul contDiff_id))
  have hC : ContDiff ℝ 2 C := Real.contDiff_cos.comp (hK.sub (contDiff_const.mul contDiff_id))
  obtain ⟨hS0, hC0, hodeS, hodeC⟩ := (stdMapTrigUnfolding_iff hperK hperS hperC
    (hK.of_le one_le_two) (hS.of_le one_le_two) (hC.of_le one_le_two) 0 ω₀).mpr
    ⟨rfl, ⟨k, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  have hfour := fourier_quad_odes_zero ω₀ hperK hperC hperS hperS hK hC hS hS hS0 hC0 hodeS hodeC
  refine ⟨hperS, hperC, hS, hC, hS0, hC0, hodeS, hodeC, ?_,
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk), ?_⟩
  · change stdMapQuadraticFourierOp 0 0 0 0 ω₀
      (toRealW K₁ hperK hK) 0 (toRealW C hperC hC) (toRealW S hperS hS) = 0
    simp only [stdMapQuadraticFourierOp, Prod.mk_eq_zero, funext_iff]
    exact ⟨by simp, hfour.1, hfour.2.1, by simp, by simp, hfour.2.2.1, hfour.2.2.2⟩
  · rw [← not_and_or]; rintro ⟨hSe, hCe⟩; set θ₀ : ℝ := 1 / (4 * |(k : ℝ)|)
    have hcos : Real.cos (ω₀ * θ₀) = 1 := by
      dsimp only [S, C] at hSe hCe; rw [show ω₀ * θ₀ = K₁ θ₀ - (K₁ θ₀ - ω₀ * θ₀) by ring,
        Real.cos_sub, hCe, hSe, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have habs : |ω₀ * θ₀| = Real.pi / 2 := by
      rw [show ω₀ * θ₀ = ((k : ℝ) / |(k : ℝ)|) * (Real.pi / 2) by
        dsimp only [ω₀, θ₀]; field_simp; norm_num, abs_mul, abs_div, abs_abs,
        div_self (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)), one_mul]
      exact abs_of_pos (half_pos Real.pi_pos)
    rw [← Real.cos_abs, habs, Real.cos_pi_div_two] at hcos; norm_num at hcos
/-- Explicit winding counterexample for $K_1(\theta) = \sin(2\pi\theta)$ and $k = 1$. -/
theorem erratum_stdMap_unfolding_winding_omega_sin :
    let K₁ : ℝ → ℝ := fun θ ↦ Real.sin (2 * Real.pi * θ)
    let ω₀ : ℝ := 2 * Real.pi
    let S : ℝ → ℝ := fun θ ↦ Real.sin (K₁ θ - ω₀ * θ)
    let C : ℝ → ℝ := fun θ ↦ Real.cos (K₁ θ - ω₀ * θ)
    S (1 / 4) ≠ Real.sin (K₁ (1 / 4)) ∧ C (1 / 4) ≠ Real.cos (K₁ (1 / 4)) := by
  intro K₁ ω₀ S C
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hK14 : K₁ (1 / 4) = 1 := by dsimp only [K₁]; rw [harg, Real.sin_pi_div_two]
  have hcos_lt : Real.cos 1 < Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four]; exact Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_lt_four])
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsin_pos : (0 : ℝ) < Real.sin 1 := by
    linarith [sin_one_gt_sqrt_two_div_two, Real.sqrt_pos.mpr zero_lt_two]
  rw [show S (1 / 4) = -Real.cos 1 by dsimp only [S, ω₀]; rw [hK14, harg, Real.sin_sub_pi_div_two],
    show C (1 / 4) = Real.sin 1 by dsimp only [C, ω₀]; rw [hK14, harg, Real.cos_sub_pi_div_two],
    hK14]
  exact ⟨by linarith, ne_of_gt (hcos_lt.trans sin_one_gt_sqrt_two_div_two)⟩
/-- **Full 7-component Standard Map Quadratic Unfolding ($C^2$ function space)**. -/
theorem stdMapQuadraticFnOp_unfolding {α ρ β γ ω₀ : ℝ} {K₁ K₂ C S : ℝ → ℝ}
    (hper₁ : Periodic K₁ 1) (hper₂ : Periodic K₂ 1) (hperC : Periodic C 1)
    (hperS : Periodic S 1) (hK₁ : ContDiff ℝ 2 K₁) (hK₂ : ContDiff ℝ 2 K₂)
    (hC : ContDiff ℝ 1 C) (hS : ContDiff ℝ 1 S) (hω : |ω₀| < 2 * Real.pi)
    (harea : signedLoopArea (fun θ ↦ (K₁ θ, K₂ θ)) ≠ 0) (hβ : β ≠ -2)
    (hzero : stdMapQuadraticFnOp α ρ β γ ω₀ K₁ K₂ C S = 0) :
    β = 0 ∧ γ = 0 ∧ ω₀ = 0 ∧
      (∀ θ : ℝ, S θ = Real.sin (K₁ θ)) ∧ (∀ θ : ℝ, C θ = Real.cos (K₁ θ)) ∧ K₂ 0 = 0 ∧
      (∀ θ : ℝ, chirikovStandardMap α (K₁ θ, K₂ θ) = (K₁ (θ + ρ), K₂ (θ + ρ))) ∧
      (chirikovStandardMap α) '' range (fun θ ↦ (K₁ θ, K₂ θ)) = range (fun θ ↦ (K₁ θ, K₂ θ)) ∧
      Semiconj (circleParam (fun θ ↦ (K₁ θ, K₂ θ))) (circleRotation ρ)
        (chirikovStandardMap α) := by
  obtain ⟨hK2_0, hS0, hC0, hconj1, hconj2, hodeS, hodeC⟩ := stdMapQuadraticFnOp_eq_zero_iff.mp hzero
  obtain ⟨hγ, ⟨k, hk⟩, htrig⟩ := (stdMapTrigUnfolding_iff hper₁ hperS hperC
    (hK₁.of_le one_le_two) hS hC γ ω₀).mp ⟨hS0, hC0, hodeS, hodeC⟩
  have hk0 : k = 0 := by
    rw [hk, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hω
    have := abs_lt.mp (Int.cast_lt.mp (show ((|k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by
      push_cast; nlinarith [Real.pi_pos])); omega
  have hω0 : ω₀ = 0 := by rw [hk, hk0, Int.cast_zero, mul_zero]
  have hS_eq (θ : ℝ) : S θ = Real.sin (K₁ θ) := by simpa [hω0] using (htrig θ).1
  have hC_eq (θ : ℝ) : C θ = Real.cos (K₁ θ) := by simpa [hω0] using (htrig θ).2
  have hFn : stdMapFnOp α ρ β K₁ K₂ = (0, 0, 0) := by
    simp only [stdMapFnOp, Prod.mk.injEq, funext_iff, Pi.zero_apply]
    refine ⟨hK2_0, fun θ ↦ ?_, fun θ ↦ ?_⟩ <;> simp [← hS_eq θ, hconj1 θ, hconj2 θ]
  obtain ⟨hβ0, _, hconj, hrange, hsemi⟩ := (isAreaPreserving_chirikovStandardMap α)
    |>.unfolding_eq_zero (fun θ ↦ Prod.ext (hper₁ θ) (hper₂ θ)) (hK₁.prodMk hK₂) harea hβ
      (stdMapFnOp_eq_zero_iff_paramUnfoldedOp.mp hFn)
  exact ⟨hβ0, hγ, hω0, hS_eq, hC_eq, hK2_0, hconj, hrange, hsemi⟩
private lemma norm_fourierDiffSeq (a : ℤ → ℂ) (n : ℤ) :
    ‖fourierDiffSeq a n‖ = 2 * Real.pi * (|(n : ℝ)| * ‖a n‖) := by
  simp only [fourierDiffSeq_apply, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]; ring
private lemma summable_abs_mul_of_sq {a : AddLpOneAlgebra ℤ}
    (h : Summable fun n : ℤ ↦ |(n : ℝ)| ^ 2 * ‖a.ofConv n‖) :
    Summable fun n : ℤ ↦ |(n : ℝ)| * ‖a.ofConv n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (h.add a.summable_norm_ofConv)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (mul_le_mul_of_nonneg_right (by nlinarith : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2)
      (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
private noncomputable def diffWiener {a : AddLpOneAlgebra ℤ}
    (h : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖a.ofConv n‖) : AddLpOneAlgebra ℤ :=
  AddLpOneAlgebra.toConv ⟨fourierDiffSeq a.ofConv,
    memℓp_gen <| by simpa [norm_fourierDiffSeq, mul_assoc] using h.mul_left (2 * Real.pi)⟩
private lemma ofConv_diffWiener {a : AddLpOneAlgebra ℤ} (h : Summable fun n : ℤ ↦
    |(n : ℝ)| * ‖a.ofConv n‖) (m : ℤ) : (diffWiener h).ofConv m = fourierDiffSeq a.ofConv m := by
  simp [diffWiener]
private lemma star_diffWiener {a : AddLpOneAlgebra ℤ} (ha : star a = a)
    (h : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖a.ofConv n‖) : star (diffWiener h) = diffWiener h := by
  ext n; have han : star (a.ofConv (-n)) = a.ofConv n := by rw [← ofConv_star_apply, ha]
  rw [ofConv_star_apply, ofConv_diffWiener, ofConv_diffWiener]; simp [fourierDiffSeq_apply, han]
private lemma contDiff_one_fourierSynthesis_re {a : AddLpOneAlgebra ℤ} (h1 : Summable fun n : ℤ ↦
    |(n : ℝ)| * ‖a.ofConv n‖) : ContDiff ℝ 1 (synRe a) ∧ ∀ θ : ℝ, deriv (synRe a) θ =
    synRe (diffWiener h1) θ := by
  let g (n : ℤ) (θ : ℝ) : ℂ := a.ofConv n * fourier n (θ : UnitAddCircle)
  let g' (n : ℤ) (θ : ℝ) : ℂ := (diffWiener h1).ofConv n * fourier n (θ : UnitAddCircle)
  have hre_der (θ : ℝ) : HasDerivAt (synRe a) (synRe (diffWiener h1) θ) θ := by
    refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ ?_
    have hterm : ∀ n t, HasDerivAt (g n) (g' n t) t := fun n t ↦
      ((hasDerivAt_fourier (1 : ℝ) n t).const_mul (a.ofConv n)).congr_deriv (by
        dsimp only [g']; rw [ofConv_diffWiener, fourierDiffSeq_apply]; simp; ring)
    simpa only [g, g', fourierSynthesis_apply] using hasDerivAt_tsum (y₀ := (0 : ℝ))
      (h1.mul_left (2 * Real.pi)) hterm (fun n _ ↦ by dsimp only [g']; rw [norm_mul, fourier_apply,
        Circle.norm_coe, mul_one, ofConv_diffWiener, norm_fourierDiffSeq])
      (a.summable_norm_ofConv.of_norm_bounded_eventually (Eventually.of_forall fun n ↦ by
        dsimp only [g]; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one])) θ
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hre_der θ).differentiableAt, by
    rw [show deriv (synRe a) = synRe (diffWiener h1) from funext fun θ ↦ (hre_der θ).deriv]
    exact Complex.continuous_re.comp
      ((fourierSynthesis 1 (diffWiener h1)).continuous.comp (AddCircle.continuous_mk' 1))⟩,
    fun θ ↦ (hre_der θ).deriv⟩
private lemma contDiff_two_fourierSynthesis_re {a : AddLpOneAlgebra ℤ}
    (h2 : Summable fun n : ℤ ↦ |(n : ℝ)| ^ 2 * ‖a.ofConv n‖) : ContDiff ℝ 2 (synRe a) := by
  have h1 := summable_abs_mul_of_sq h2
  obtain ⟨hcd1, hder_eq⟩ := contDiff_one_fourierSynthesis_re h1
  refine (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mpr
    ⟨hcd1.differentiable one_ne_zero, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (synRe a) = synRe (diffWiener h1) from funext hder_eq]
  exact (contDiff_one_fourierSynthesis_re (by
    rw [show (fun n : ℤ ↦ |(n : ℝ)| * ‖(diffWiener h1).ofConv n‖) = fun n : ℤ ↦
      2 * Real.pi * (|(n : ℝ)| ^ 2 * ‖a.ofConv n‖) from funext fun n ↦ by
      rw [ofConv_diffWiener, norm_fourierDiffSeq]; ring]; exact h2.mul_left _)).1
/-- **Full 7-component Standard Map Quadratic Unfolding (Wiener $\ell^1(\mathbb{Z})$ space)**. -/
theorem stdMapQuadraticFourierOp_unfolding {α ρ β γ ω₀ : ℝ} {a b c s : AddLpOneAlgebra ℤ}
    (ha_star : star a = a) (hb_star : star b = b) (hc_star : star c = c) (hs_star : star s = s)
    (ha_reg : Summable fun n : ℤ ↦ |(n : ℝ)| ^ 2 * ‖a.ofConv n‖)
    (hb_reg : Summable fun n : ℤ ↦ |(n : ℝ)| ^ 2 * ‖b.ofConv n‖)
    (hc_reg : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖c.ofConv n‖)
    (hs_reg : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖s.ofConv n‖) (hω : |ω₀| < 2 * Real.pi)
    (harea : signedLoopArea (fun θ : ℝ ↦ ((fourierSynthesis 1 a (θ : UnitAddCircle)).re,
       (fourierSynthesis 1 b (θ : UnitAddCircle)).re)) ≠ 0)
    (hβ : β ≠ -2) (hzero : stdMapQuadraticFourierOp α ρ β γ ω₀ a b c s = 0) :
    let K₁ : ℝ → ℝ := fun θ ↦ (fourierSynthesis 1 a (θ : UnitAddCircle)).re
    let K₂ : ℝ → ℝ := fun θ ↦ (fourierSynthesis 1 b (θ : UnitAddCircle)).re
    let C : ℝ → ℝ := fun θ ↦ (fourierSynthesis 1 c (θ : UnitAddCircle)).re
    let S : ℝ → ℝ := fun θ ↦ (fourierSynthesis 1 s (θ : UnitAddCircle)).re
    β = 0 ∧ γ = 0 ∧ ω₀ = 0 ∧ (∑' n : ℤ, b.ofConv n) = 0 ∧
      (∀ n : ℤ, s.ofConv n = stdMapFourierSinSeq a n) ∧ stdMapFourierOp α ρ 0 a b = (0, 0, 0) ∧
      (∀ θ : ℝ, S θ = Real.sin (K₁ θ)) ∧ (∀ θ : ℝ, C θ = Real.cos (K₁ θ)) ∧
      (∀ θ : ℝ, chirikovStandardMap α (K₁ θ, K₂ θ) = (K₁ (θ + ρ), K₂ (θ + ρ))) ∧
      (chirikovStandardMap α) '' range (fun θ ↦ (K₁ θ, K₂ θ)) = range (fun θ ↦ (K₁ θ, K₂ θ)) ∧
      Semiconj (circleParam (fun θ ↦ (K₁ θ, K₂ θ))) (circleRotation ρ)
        (chirikovStandardMap α) := by
  intro K₁ K₂ C S
  have hper_syn (x : AddLpOneAlgebra ℤ) : Periodic (synRe x) 1 := fun θ ↦ by
    dsimp only [synRe]; rw [show ((θ + 1 : ℝ) : UnitAddCircle) = (θ : UnitAddCircle) by
      rw [QuotientAddGroup.mk_add]; simp]
  have ha1 := summable_abs_mul_of_sq ha_reg
  obtain ⟨_, hdK₁⟩ := contDiff_one_fourierSynthesis_re ha1
  obtain ⟨hC_cd, hdC⟩ := contDiff_one_fourierSynthesis_re hc_reg
  obtain ⟨hS_cd, hdS⟩ := contDiff_one_fourierSynthesis_re hs_reg
  simp only [stdMapQuadraticFourierOp, Prod.mk_eq_zero, funext_iff] at hzero
  obtain ⟨hb_sum, hs_sum, hc_sum, h4, h5, h6, h7⟩ := hzero
  have hK2_0 : synRe b 0 = 0 :=
    Complex.ofReal_eq_zero.mp ((tsum_ofConv_eq_synRe_zero hb_star).symm.trans hb_sum)
  have hS0 : synRe s 0 = Real.sin (synRe a 0) := Complex.ofReal_inj.mp <| by
    rw [← tsum_ofConv_eq_synRe_zero hs_star, sub_eq_zero.mp hs_sum,
      tsum_ofConv_eq_synRe_zero ha_star, Complex.ofReal_sin]
  have hC0 : synRe c 0 = Real.cos (synRe a 0) := Complex.ofReal_inj.mp <| by
    rw [← tsum_ofConv_eq_synRe_zero hc_star, sub_eq_zero.mp hc_sum,
      tsum_ofConv_eq_synRe_zero ha_star, Complex.ofReal_cos]
  have hsh (r : ℝ) (x : AddLpOneAlgebra ℤ) (θ : ℝ) : synRe (shiftMultiplier 1 r x) θ =
      synRe x (θ + r) := by
    dsimp only [synRe]
    rw [fourierSynthesis_unit_shiftMultiplier_eq_circleRotation, circleRotation_coe, add_comm]
  have h45 {u v : AddLpOneAlgebra ℤ} (huv : u + (α : ℂ) • s -
      ((1 + β : ℝ) : ℂ) • shiftMultiplier 1 ρ v = 0) (θ : ℝ) :
      synRe u θ + α * synRe s θ - (1 + β) * synRe v (θ + ρ) = 0 := by
    simpa only [synRe_zero, synRe_sub, synRe_add, synRe_smul_real, hsh] using
      congrArg (fun x ↦ synRe x θ) huv
  have hda_star := star_diffWiener ha_star ha1
  have hda_eq : (diffWiener ha1).ofConv = fourierDiffSeq a.ofConv := funext (ofConv_diffWiener ha1)
  have h6_fn (θ : ℝ) : deriv (synRe s) θ - synRe c θ * deriv (synRe a) θ - γ * synRe s θ +
      ω₀ * synRe c θ = 0 := by
    have h6a : diffWiener hs_reg - c * diffWiener ha1 - (γ : ℂ) • s + (ω₀ : ℂ) • c = 0 := by
      ext n; simp only [ofConv_add_apply, ofConv_sub_apply, ofConv_smul_apply, ofConv_diffWiener,
        ← fourierConvSeq_ofConv, hda_eq, ofConv_zero_apply]; exact h6 n
    simpa only [synRe_zero, synRe_add, synRe_sub, synRe_smul_real, synRe_mul hc_star hda_star,
      ← hdS θ, ← hdK₁ θ] using congrArg (fun x ↦ synRe x θ) h6a
  have h7_fn (θ : ℝ) : deriv (synRe c) θ + synRe s θ * deriv (synRe a) θ - γ * synRe c θ -
      ω₀ * synRe s θ = 0 := by
    have h7a : diffWiener hc_reg + s * diffWiener ha1 - (γ : ℂ) • c - (ω₀ : ℂ) • s = 0 := by
      ext n; simp only [ofConv_sub_apply, ofConv_add_apply, ofConv_smul_apply, ofConv_diffWiener,
        ← fourierConvSeq_ofConv, hda_eq, ofConv_zero_apply]; exact h7 n
    simpa only [synRe_zero, synRe_sub, synRe_add, synRe_smul_real, synRe_mul hs_star hda_star,
      ← hdC θ, ← hdK₁ θ] using congrArg (fun x ↦ synRe x θ) h7a
  obtain ⟨hβ0, hγ0, hω0, hS_eq, hC_eq, _, hconj, hrange, hsemi⟩ :=
    stdMapQuadraticFnOp_unfolding (hper_syn a) (hper_syn b) (hper_syn c) (hper_syn s)
      (contDiff_two_fourierSynthesis_re ha_reg) (contDiff_two_fourierSynthesis_re hb_reg)
      hC_cd hS_cd hω harea hβ (stdMapQuadraticFnOp_eq_zero_iff.mpr ⟨hK2_0, hS0, hC0,
        fun θ ↦ sub_eq_zero.mp (by simpa only [synRe_add] using h45 h4 θ),
        fun θ ↦ sub_eq_zero.mp (h45 h5 θ), h6_fn, h7_fn⟩)
  refine ⟨hβ0, hγ0, hω0, hb_sum, fun n ↦ ?_, ?_, hS_eq, hC_eq, hconj, hrange, hsemi⟩
  · rw [stdMapFourierSinSeq_apply, ← fourierCoeff_fourierSynthesis (T := 1) s n]
    congr 1; ext z; induction z using QuotientAddGroup.induction_on with | H θ =>
    rw [← ofReal_fourierSynthesis_re hs_star ↑θ, ← ofReal_fourierSynthesis_re ha_star ↑θ,
      ← Complex.ofReal_sin]; exact congrArg Complex.ofReal (hS_eq θ)
  · rw [stdMapFourierOp_eq_zero_iff_fnOp ha_star hb_star]
    change stdMapFnOp α ρ 0 (synRe a) (synRe b) = (0, 0, 0)
    simp only [stdMapFnOp, Prod.mk.injEq, funext_iff, Pi.zero_apply]
    exact ⟨hK2_0, fun θ ↦ by simpa [← hS_eq θ, hβ0, synRe_add] using h45 h4 θ,
      fun θ ↦ by simpa [← hS_eq θ, hβ0] using h45 h5 θ⟩
end QuadraticEmbedding

end Papers.arxiv_2306_16597
