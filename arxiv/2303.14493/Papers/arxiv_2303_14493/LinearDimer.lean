module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14493.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Cross-Stimulated $\mathcal{PT}$-Symmetric Dimer

Linearization, global trajectory confinement, Bloch-sphere Stokes reduction, canonical Darboux
Hamiltonian structure and Liouville integrability, and reductions to Manakov and nonhermitian
linear dimers for the linear cross-stimulated dimer (Sections 2.1, 2.2, and 2.4). All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_14493.standardDimerLinearMatrix`,
  `Papers.arxiv_2303_14493.standardDimer_linearized_growth`: non-Hermitian linearization of the
  standard dimer and exponential growth for `γ > 1`.
* `Papers.arxiv_2303_14493.linearDimerLinearMatrix`,
  `Papers.arxiv_2303_14493.isHermitian_linearDimerLinearMatrix`,
  `Papers.arxiv_2303_14493.hasFDerivAt_linearDimerVF_zero`,
  `Papers.arxiv_2303_14493.linearDimer_linearized_power_const`: Hermitian linearization of the
  linear cross-stimulated dimer and linearized power conservation for all `γ : ℝ`.
* `Papers.arxiv_2303_14493.totalPower_eq_of_isIntegralCurveOn_linearDimer`,
  `Papers.arxiv_2303_14493.existsUnique_global_linearDimer`: total power conservation along
  integral curves and unique global existence on `ℝ`.
* `Papers.arxiv_2303_14493.isIntegralCurve_stokesVector_linearDimer`,
  `Papers.arxiv_2303_14493.norm_sq_eq_of_isIntegralCurve_linearSpinVF`: equivalence with the
  Bloch-sphere spin system and sphere invariance.
* `Papers.arxiv_2303_14493.hasDerivAt_linearPolarToSpin`,
  `Papers.arxiv_2303_14493.linearHamiltonian_eq_radius_sq_sub`,
  `Papers.arxiv_2303_14493.hamiltonianVectorField_linearHamiltonian`,
  `Papers.arxiv_2303_14493.isIntegralCurve_linearHamiltonian_iff`,
  `Papers.arxiv_2303_14493.poissonBracket_linearHamiltonian_theta`,
  `Papers.arxiv_2303_14493.fderiv_linearHamiltonian_theta_linearIndependent`: polar coordinates,
  canonical Hamiltonian equations, and complete integrability.
* `Papers.arxiv_2303_14493.manakovDimer_verbatim_gauge_counterexample`,
  `Papers.arxiv_2303_14493.manakovDimer_of_linearDimer`,
  `Papers.arxiv_2303_14493.linearDimer_of_manakovDimer`,
  `Papers.arxiv_2303_14493.linearNonhermitianDimer_of_linearDimer`: gauge equivalence with the
  Manakov cross-stimulated dimer and reduction to the linear nonhermitian dimer.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

* Section 2.1: `\eqref{sta}`, `\eqref{A100}`, `\eqref{Stokes-variables}`,
  `\eqref{1st3}` (L168–242).
* Section 2.2: `\eqref{polars}`, `\eqref{A41}`–`\eqref{A42}`, `\eqref{A25}` (L263–305).
* Section 2.4: `\eqref{A200}`, `\eqref{E1E2}` (L429–493).

## Formalization Notes

* Case 1 discrepancy at L448–453 (`\eqref{A200}` gauge map): the text states
  `U(t) = exp (-i (|u|^2 + |v|^2) t) u(t)` and `V(t) = exp (-i (|u|^2 + |v|^2) t) v(t)` for
  the map from `\eqref{A100}` to `\eqref{A200}`, which fails for every nonzero solution (`P > 0`,
  see `manakovDimer_verbatim_gauge_counterexample`). The sharp repair uses `+i P t` to map
  `\eqref{A100}` to `\eqref{A200}` (`manakovDimer_of_linearDimer`) and `-i P t` for the inverse
  map (`linearDimer_of_manakovDimer`).
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Matrix Metric Set TauCeti
open scoped ContDiff Topology

/-! ### Private Calculus and Coordinate Helpers -/

private lemma hasDerivAt_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun τ ↦ (f τ).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun τ ↦ (f τ).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivWithinAt_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f v s t) : HasDerivWithinAt (fun τ ↦ (f τ).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f v s t) : HasDerivWithinAt (fun τ ↦ (f τ).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ : ℝ → E} {f₂ : ℝ → F} {v₁ : E} {v₂ : F}
    {t : ℝ} (h₁ : HasDerivAt f₁ v₁ t) (h₂ : HasDerivAt f₂ v₂ t) :
    HasDerivAt (fun τ ↦ (f₁ τ, f₂ τ)) (v₁, v₂) t := by
  convert h₁.prodMk h₂ using 2

private lemma hasDerivAt_prod_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ} :
    HasDerivAt f v t ↔
      HasDerivAt (fun τ ↦ (f τ).1) v.1 t ∧ HasDerivAt (fun τ ↦ (f τ).2) v.2 t :=
  ⟨fun h ↦ ⟨hasDerivAt_fst h, hasDerivAt_snd h⟩, fun h ↦ hasDerivAt_prodMk h.1 h.2⟩

private lemma hasDerivWithinAt_normSq_comp {u : ℝ → ℂ} {u' : ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ Complex.normSq (u τ)) (2 * (star (u t) * u').re) s t := by
  have hre : HasDerivWithinAt (fun τ ↦ (u τ).re) u'.re s t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu
  have him : HasDerivWithinAt (fun τ ↦ (u τ).im) u'.im s t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hsq : HasDerivWithinAt (fun τ ↦ (u τ).re * (u τ).re + (u τ).im * (u τ).im)
      (u'.re * (u t).re + (u t).re * u'.re + (u'.im * (u t).im + (u t).im * u'.im)) s t :=
    (hre.mul hre).add (him.mul him)
  have hfun : (fun τ ↦ (u τ).re * (u τ).re + (u τ).im * (u τ).im) =
      (fun τ ↦ Complex.normSq (u τ)) := by
    ext τ; rw [Complex.normSq_apply]
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_normSq_comp {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ Complex.normSq (u τ)) (2 * (star (u t) * u').re) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_normSq_comp hu.hasDerivWithinAt)

private lemma isConstant_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f t = f t₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) hf (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using h

private lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ f τ i) (v i) t := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · intro hf i
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t hf
    exact (hasDerivAt_pi.mp hcomp) i
  · intro hi
    have hpi : HasDerivAt (fun τ ↦ e (f τ)) (e v) t := hasDerivAt_pi.mpr hi
    have hcomp : HasDerivAt (fun τ ↦ e.symm (e (f τ))) (e.symm (e v)) t :=
      e.symm.hasFDerivAt.comp_hasDerivAt t hpi
    simpa [e] using hcomp

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (f τ : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_cexp_real_mul_I (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (τ : ℂ)))
      ((c : ℂ) * Complex.I * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))) t := by
  have ht : HasDerivAt (fun τ : ℝ ↦ ((τ : ℝ) : ℂ)) (1 : ℂ) t :=
    hasDerivAt_ofReal_comp (hasDerivAt_id t)
  have hmul : HasDerivAt (fun τ : ℝ ↦ ((c : ℂ) * Complex.I) * (τ : ℂ))
      (((c : ℂ) * Complex.I) * (1 : ℂ)) t :=
    HasDerivAt.const_mul ((c : ℂ) * Complex.I) ht
  have hmul' : HasDerivAt (fun τ : ℝ ↦ (c : ℂ) * Complex.I * (τ : ℂ))
      ((c : ℂ) * Complex.I) t :=
    hmul.congr_deriv (mul_one _)
  exact hmul'.cexp.congr_deriv (mul_comm _ _)

private lemma normSq_cexp_real_mul_I (x : ℝ) :
    Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma continuous_normSq_complex : Continuous Complex.normSq := by
  have h : (Complex.normSq : ℂ → ℝ) =
      fun w ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w := by
    ext w; exact Complex.normSq_apply w
  rw [h]
  exact (Complex.reCLM.continuous.mul Complex.reCLM.continuous).add
    (Complex.imCLM.continuous.mul Complex.imCLM.continuous)

private lemma differentiableAt_normSq_complex (z : ℂ) :
    DifferentiableAt ℝ Complex.normSq z := by
  have h : (Complex.normSq : ℂ → ℝ) =
      fun w ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w := by
    ext w; exact Complex.normSq_apply w
  rw [h]
  exact (Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
    (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt)

private lemma hasFDerivAt_cubic_zero {f : ℂ × ℂ → ℝ} {g : ℂ × ℂ →L[ℝ] ℂ}
    (hf : DifferentiableAt ℝ f (0 : ℂ × ℂ)) (hf0 : f 0 = 0) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ ((f p : ℝ) : ℂ) * g p)
      (0 : (ℂ × ℂ) →L[ℝ] ℂ) (0 : ℂ × ℂ) := by
  have hfC : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ ((f p : ℝ) : ℂ)) (0 : ℂ × ℂ) :=
    Complex.ofRealCLM.differentiableAt.comp (0 : ℂ × ℂ) hf
  have hmul := hfC.hasFDerivAt.mul g.hasFDerivAt
  have hg0 : g 0 = 0 := map_zero g
  refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact ContinuousLinearMap.ext fun v ↦ by simp [hf0, hg0]

/-! ### 1. Linearization & Spontaneous vs. Unbroken $\mathcal{PT}$-Symmetry (L168–191) -/

section Linearization

/-- Linearized matrix `L(γ) = [[γ, i], [i, -γ]]` of the standard dimer `(u', v') = L(γ)(u, v)`
at the zero equilibrium `(0, 0)`. -/
noncomputable def standardDimerLinearMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(γ : ℂ), Complex.I; Complex.I, -(γ : ℂ)]

theorem standardDimerLinearMatrix_def :
    standardDimerLinearMatrix =
      fun (γ : ℝ) ↦ !![(γ : ℂ), Complex.I; Complex.I, -(γ : ℂ)] := by rfl

theorem standardDimerLinearMatrix_apply (γ : ℝ) :
    standardDimerLinearMatrix γ = !![(γ : ℂ), Complex.I; Complex.I, -(γ : ℂ)] := by rfl

/-- The `i`-rescaled standard dimer linearization `i L(γ)` is Hermitian iff `γ = 0`. -/
theorem isHermitian_I_mul_standardDimerLinearMatrix_iff (γ : ℝ) :
    (Complex.I • standardDimerLinearMatrix γ).IsHermitian ↔ γ = 0 := by
  rw [Matrix.IsHermitian.ext_iff]
  constructor
  · intro h
    have h00 := h 0 0
    simp only [Matrix.smul_apply, smul_eq_mul, standardDimerLinearMatrix_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal] at h00
    have him := congrArg Complex.im h00
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at him
    linarith
  · rintro rfl i j
    fin_cases i <;> fin_cases j <;> simp [standardDimerLinearMatrix_apply]

/-- Continuous `ℝ`-linear map `(u, v) ↦ (γ u + i v, i u - γ v)` giving the Fréchet derivative
of `standardDimerVF γ` at `(0, 0)`. -/
noncomputable def standardDimerLinearCLM (γ : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearMap.prod
    ((ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
      (ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem standardDimerLinearCLM_def :
    standardDimerLinearCLM = fun (γ : ℝ) ↦
      ContinuousLinearMap.prod
        ((ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
          (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
        ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
          (ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) :=
  by rfl

@[simp]
theorem standardDimerLinearCLM_apply (γ : ℝ) (p : ℂ × ℂ) :
    standardDimerLinearCLM γ p =
      ((γ : ℂ) * p.1 + Complex.I * p.2, Complex.I * p.1 - (γ : ℂ) * p.2) := by rfl

/-- Matrix representation of `standardDimerLinearCLM γ` by `standardDimerLinearMatrix γ`. -/
theorem standardDimerLinearCLM_eq_mulVec (γ : ℝ) (p : ℂ × ℂ) :
    ![(standardDimerLinearCLM γ p).1, (standardDimerLinearCLM γ p).2] =
      standardDimerLinearMatrix γ *ᵥ ![p.1, p.2] := by
  ext i
  fin_cases i <;>
    simp [standardDimerLinearMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Fréchet derivative of `standardDimerVF γ` at `(0, 0)` equals `standardDimerLinearCLM γ`. -/
theorem hasFDerivAt_standardDimerVF_zero (γ : ℝ) :
    HasFDerivAt (standardDimerVF γ) (standardDimerLinearCLM γ) 0 := by
  have hf1 : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ Complex.normSq p.1) 0 :=
    (differentiableAt_normSq_complex _).comp 0 (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt
  have hf2 : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ Complex.normSq p.2) 0 :=
    (differentiableAt_normSq_complex _).comp 0 (ContinuousLinearMap.snd ℝ ℂ ℂ).differentiableAt
  have hc1 := hasFDerivAt_cubic_zero (g := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ)) hf1 (by simp)
  have hc2 := hasFDerivAt_cubic_zero (g := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
    (ContinuousLinearMap.snd ℝ ℂ ℂ)) hf2 (by simp)
  have hfst : HasFDerivAt (fun p : ℂ × ℂ ↦ (standardDimerVF γ p).1)
      ((ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    have hl := ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := 0) |>.add
      (((ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := 0))
    have hsum := hl.add hc1
    have heq : (fun p : ℂ × ℂ ↦ (standardDimerVF γ p).1) =ᶠ[𝓝 0]
        (fun p : ℂ × ℂ ↦ (Complex.I * p.2 + (γ : ℂ) * p.1) +
          ((Complex.normSq p.1 : ℝ) : ℂ) * (Complex.I * p.1)) :=
      Filter.Eventually.of_forall fun p ↦ by simp [standardDimerVF_apply]; ring
    exact (hsum.congr_of_eventuallyEq heq).congr_fderiv (by simp [add_comm])
  have hsnd : HasFDerivAt (fun p : ℂ × ℂ ↦ (standardDimerVF γ p).2)
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
        (ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    have hl := ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := 0) |>.sub
      (((ContinuousLinearMap.lsmul ℝ ℂ (γ : ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := 0))
    have hsum := hl.add hc2
    have heq : (fun p : ℂ × ℂ ↦ (standardDimerVF γ p).2) =ᶠ[𝓝 0]
        (fun p : ℂ × ℂ ↦ (Complex.I * p.1 - (γ : ℂ) * p.2) +
          ((Complex.normSq p.2 : ℝ) : ℂ) * (Complex.I * p.2)) :=
      Filter.Eventually.of_forall fun p ↦ by simp [standardDimerVF_apply]; ring
    exact (hsum.congr_of_eventuallyEq heq).congr_fderiv (by simp)
  exact hfst.prodMk hsnd

/-- **Spontaneous linearized $\mathcal{PT}$-symmetry breaking**: for `γ > 1`, letting
`μ = √(γ² - 1) > 0`, the linearized standard dimer `q'(t) = standardDimerLinearMatrix γ *ᵥ q(t)`
admits an explicit nonzero solution `t ↦ exp (μ t) * (1, i (γ - μ))` whose norm grows to `∞`. -/
theorem standardDimer_linearized_growth {γ : ℝ} (hγ : 1 < γ) :
    let μ : ℝ := Real.sqrt (γ ^ 2 - 1)
    0 < μ ∧
      ∃ q : ℝ → (Fin 2 → ℂ),
        (∀ t : ℝ, q t = ![(Real.exp (μ * t) : ℂ),
          (Real.exp (μ * t) : ℂ) * (Complex.I * ((γ - μ : ℝ) : ℂ))]) ∧
        q 0 ≠ 0 ∧
        (∀ t : ℝ, HasDerivAt q (standardDimerLinearMatrix γ *ᵥ q t) t) ∧
        Tendsto (fun t ↦ ‖q t‖) atTop atTop := by
  intro μ
  have hsub_pos : 0 < γ ^ 2 - 1 := by nlinarith
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hsub_pos
  have hμ_sq : μ ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hsub_pos.le
  let q : ℝ → (Fin 2 → ℂ) := fun t ↦
    ![(Real.exp (μ * t) : ℂ), (Real.exp (μ * t) : ℂ) * (Complex.I * ((γ - μ : ℝ) : ℂ))]
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (standardDimerLinearMatrix γ *ᵥ q t) t := by
    intro t
    have hexpR : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * t)) t := by
      have hm : HasDerivAt (fun τ : ℝ ↦ μ * τ) μ t := by simpa using (hasDerivAt_id t).const_mul μ
      simpa [mul_comm] using hm.exp
    have hexpC : HasDerivAt (fun τ : ℝ ↦ (Real.exp (μ * τ) : ℂ))
        ((μ : ℂ) * (Real.exp (μ * t) : ℂ)) t := by
      simpa [Complex.ofReal_mul] using hasDerivAt_ofReal_comp hexpR
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine hexpC.congr_deriv ?_
      simp only [q, standardDimerLinearMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val']
      rw [Complex.ofReal_sub]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (((μ : ℂ) - γ) * (Real.exp (μ * t) : ℂ)) * hI
    · have h2 := hexpC.mul_const (Complex.I * ((γ - μ : ℝ) : ℂ))
      refine h2.congr_deriv ?_
      simp only [q, standardDimerLinearMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val']
      rw [Complex.ofReal_sub]
      have hsqC : ((μ : ℂ) ^ 2) = ((γ : ℂ) ^ 2 - 1) := by exact_mod_cast hμ_sq
      linear_combination -(Complex.I * (Real.exp (μ * t) : ℂ) * hsqC)
  have hq0 : q 0 ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [q] at h00
  have hgrow : Tendsto (fun t ↦ ‖q t‖) atTop atTop := by
    have hexp_top : Tendsto (fun t ↦ Real.exp (μ * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ_pos)
    refine tendsto_atTop_mono (fun t ↦ ?_) hexp_top
    have h0le : ‖q t 0‖ ≤ ‖q t‖ := norm_le_pi_norm (q t) 0
    change ‖(Real.exp (μ * t) : ℂ)‖ ≤ ‖q t‖ at h0le
    rwa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h0le
  exact ⟨hμ_pos, q, fun _ ↦ rfl, hq0, hq_deriv, hgrow⟩

/-- Hermitian linearized matrix `A = [[0, -1], [-1, 0]]` in `i ∂_t (u, v) = A (u, v)` at `(0, 0)`
for the linear cross-stimulated dimer `\eqref{A100}`. -/
noncomputable def linearDimerLinearMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -1; -1, 0]

theorem linearDimerLinearMatrix_def :
    linearDimerLinearMatrix = !![(0 : ℂ), -1; -1, 0] := by rfl

theorem linearDimerLinearMatrix_apply :
    linearDimerLinearMatrix = !![(0 : ℂ), -1; -1, 0] := by rfl

/-- The linearized matrix `linearDimerLinearMatrix` is Hermitian. -/
theorem isHermitian_linearDimerLinearMatrix : linearDimerLinearMatrix.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [linearDimerLinearMatrix_apply]

/-- Continuous `ℝ`-linear map `(u, v) ↦ (i v, i u)` giving the Fréchet derivative of
`linearDimerVF γ` at `(0, 0)`. -/
noncomputable def linearDimerLinearCLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearMap.prod
    ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem linearDimerLinearCLM_def :
    linearDimerLinearCLM = ContinuousLinearMap.prod
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) := by rfl

@[simp]
theorem linearDimerLinearCLM_apply (p : ℂ × ℂ) :
    linearDimerLinearCLM p = (Complex.I * p.2, Complex.I * p.1) := by rfl

/-- Relates `linearDimerLinearCLM` to `-i A` where `A = linearDimerLinearMatrix`. -/
theorem linearDimerLinearCLM_eq_mulVec (p : ℂ × ℂ) :
    ![(linearDimerLinearCLM p).1, (linearDimerLinearCLM p).2] =
      (-Complex.I) • (linearDimerLinearMatrix *ᵥ ![p.1, p.2]) := by
  ext i
  fin_cases i <;> simp [linearDimerLinearMatrix_apply]

/-- Fréchet derivative of `linearDimerVF γ` at `(0, 0)` equals `linearDimerLinearCLM` for all
`γ : ℝ`. -/
theorem hasFDerivAt_linearDimerVF_zero (γ : ℝ) :
    HasFDerivAt (linearDimerVF γ) linearDimerLinearCLM 0 := by
  have hf1 : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ γ * Complex.normSq p.1) 0 :=
    ((differentiableAt_normSq_complex _).comp 0
      (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt).const_mul γ
  have hf2 : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ γ * Complex.normSq p.2) 0 :=
    ((differentiableAt_normSq_complex _).comp 0
      (ContinuousLinearMap.snd ℝ ℂ ℂ).differentiableAt).const_mul γ
  have hc1 := hasFDerivAt_cubic_zero (g := ContinuousLinearMap.fst ℝ ℂ ℂ) hf2 (by simp)
  have hc2 := hasFDerivAt_cubic_zero (g := ContinuousLinearMap.snd ℝ ℂ ℂ) hf1 (by simp)
  have hfst : HasFDerivAt (fun p : ℂ × ℂ ↦ (linearDimerVF γ p).1)
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    have hsum := ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.add hc1
    have heq : (fun p : ℂ × ℂ ↦ (linearDimerVF γ p).1) =ᶠ[𝓝 0]
        (fun p : ℂ × ℂ ↦ Complex.I * p.2 + ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1) :=
      Filter.Eventually.of_forall fun p ↦ by simp [linearDimerVF_apply]
    exact (hsum.congr_of_eventuallyEq heq).congr_fderiv (by simp)
  have hsnd : HasFDerivAt (fun p : ℂ × ℂ ↦ (linearDimerVF γ p).2)
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
    have hsum := ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.sub hc2
    have heq : (fun p : ℂ × ℂ ↦ (linearDimerVF γ p).2) =ᶠ[𝓝 0]
        (fun p : ℂ × ℂ ↦ Complex.I * p.1 - ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) :=
      Filter.Eventually.of_forall fun p ↦ by simp [linearDimerVF_apply]
    exact (hsum.congr_of_eventuallyEq heq).congr_fderiv (by simp)
  exact hfst.prodMk hsnd

/-- **Unbroken linearized $\mathcal{PT}$-symmetry**: every solution of the linearized linear
cross-stimulated dimer `(u', v') = (i v, i u)` preserves total power `totalPower (p t)` for all
`γ : ℝ` and `t : ℝ`. -/
theorem linearDimer_linearized_power_const (γ : ℝ) {p : ℝ → ℂ × ℂ}
    (hp : ∀ t : ℝ, HasDerivAt p (fderiv ℝ (linearDimerVF γ) 0 (p t)) t) (t : ℝ) :
    totalPower (p t) = totalPower (p 0) := by
  have hfderiv : fderiv ℝ (linearDimerVF γ) 0 = linearDimerLinearCLM :=
    (hasFDerivAt_linearDimerVF_zero γ).fderiv
  have hd : ∀ τ ∈ (univ : Set ℝ), HasDerivWithinAt (fun s ↦ totalPower (p s)) 0 univ τ := by
    intro τ _
    have hτ := hp τ
    rw [hfderiv] at hτ
    have h1 := hasDerivWithinAt_normSq_comp ((hasDerivAt_fst hτ).hasDerivWithinAt (s := univ))
    have h2 := hasDerivWithinAt_normSq_comp ((hasDerivAt_snd hτ).hasDerivWithinAt (s := univ))
    have hsum := (h1.add h2).congr (fun s _ ↦ totalPower_apply (p s))
      (totalPower_apply (p τ))
    refine hsum.congr_deriv ?_
    simp only [linearDimerLinearCLM_apply, Complex.star_def]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  exact isConstant_of_hasDerivWithinAt_zero isPreconnected_univ hd (mem_univ 0) (mem_univ t)

end Linearization

/-! ### 2. Total Power Conservation & Global Confinement for `\eqref{A100}` (L197–205) -/

section GlobalConfinement

private lemma hasDerivWithinAt_totalPower_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    {s : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt p (linearDimerVF γ (p t)) s t) :
    HasDerivWithinAt (fun τ ↦ totalPower (p τ)) 0 s t := by
  have h1 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_fst ht)
  have h2 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_snd ht)
  have hsum := (h1.add h2).congr (fun τ _ ↦ totalPower_apply (p τ))
    (totalPower_apply (p t))
  refine hsum.congr_deriv ?_
  simp only [linearDimerVF_apply, Complex.star_def, mul_add, mul_sub]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma hasDerivWithinAt_totalPower_neg_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    {s : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt p (-linearDimerVF γ (p t)) s t) :
    HasDerivWithinAt (fun τ ↦ totalPower (p τ)) 0 s t := by
  have h1 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_fst ht)
  have h2 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_snd ht)
  have hsum := (h1.add h2).congr (fun τ _ ↦ totalPower_apply (p τ))
    (totalPower_apply (p t))
  refine hsum.congr_deriv ?_
  simp only [Prod.fst_neg, Prod.snd_neg, linearDimerVF_apply, Complex.star_def]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- **Total power conservation for `\eqref{A100}`**: along any integral curve of `linearDimerVF γ`
on a preconnected set `s`, `totalPower (p t) = totalPower (p t₀)`. -/
theorem totalPower_eq_of_isIntegralCurveOn_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ} {s : Set ℝ}
    (hs : IsPreconnected s) (hp : IsIntegralCurveOn p (fun _ ↦ linearDimerVF γ) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    totalPower (p t) = totalPower (p t₀) :=
  isConstant_of_hasDerivWithinAt_zero hs
    (fun τ hτ ↦ hasDerivWithinAt_totalPower_linearDimer (hp τ hτ)) ht₀ ht

private lemma norm_le_sqrt_totalPower (p : ℂ × ℂ) : ‖p‖ ≤ Real.sqrt (totalPower p) := by
  rw [Prod.norm_def, max_le_iff]
  have h1 : ‖p.1‖ ^ 2 ≤ totalPower p := by
    rw [totalPower_apply, ← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg p.2)
  have h2 : ‖p.2‖ ^ 2 ≤ totalPower p := by
    rw [totalPower_apply, ← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_left (Complex.normSq_nonneg p.1)
  exact ⟨Real.le_sqrt_of_sq_le h1, Real.le_sqrt_of_sq_le h2⟩

/-- **Global existence, uniqueness, and confinement for `\eqref{A100}`**: for every `γ : ℝ` and
initial state `p₀ : ℂ × ℂ`, there is a unique global integral curve `p : ℝ → ℂ × ℂ` of
`linearDimerVF γ` with `p 0 = p₀`, and it preserves `totalPower (p t) = totalPower p₀`. -/
theorem existsUnique_global_linearDimer (γ : ℝ) (p₀ : ℂ × ℂ) :
    ∃ p : ℝ → ℂ × ℂ,
      p 0 = p₀ ∧
      IsIntegralCurve p (fun _ ↦ linearDimerVF γ) ∧
      (∀ t : ℝ, totalPower (p t) = totalPower p₀) ∧
      ∀ q : ℝ → ℂ × ℂ, q 0 = p₀ → IsIntegralCurve q (fun _ ↦ linearDimerVF γ) → q = p := by
  classical
  let K : Set (ℂ × ℂ) := closedBall 0 (Real.sqrt (totalPower p₀) + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (Real.sqrt (totalPower p₀) + 1)
  have hv_c1 : ContDiffOn ℝ 1 (linearDimerVF γ) univ :=
    (contDiff_linearDimerVF γ).contDiffOn.of_le (by simp)
  have hnv_c1 : ContDiffOn ℝ 1 (fun x ↦ -linearDimerVF γ x) univ :=
    (contDiff_linearDimerVF γ).neg.contDiffOn.of_le (by simp)
  have htrap_fwd : ∀ (T : ℝ) (δ : ℝ → ℂ × ℂ), 0 < T → δ 0 = p₀ →
      (∀ t ∈ Ico 0 T, δ t ∈ (univ : Set (ℂ × ℂ)) ∧
        HasDerivWithinAt δ (linearDimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ hT hδ0 hδ t ht
    have hconst := totalPower_eq_of_isIntegralCurveOn_linearDimer isPreconnected_Ico
      (fun τ hτ ↦ (hδ τ hτ).2.mono Ico_subset_Ici_self) ⟨le_rfl, hT⟩ ht
    rw [hδ0] at hconst
    rw [mem_closedBall, dist_zero_right, ← hconst]
    exact (norm_le_sqrt_totalPower (δ t)).trans (by linarith)
  have htrap_bwd : ∀ (T : ℝ) (δ : ℝ → ℂ × ℂ), 0 < T → δ 0 = p₀ →
      (∀ t ∈ Ico 0 T, δ t ∈ (univ : Set (ℂ × ℂ)) ∧
        HasDerivWithinAt δ (-linearDimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ hT hδ0 hδ t ht
    have hconst : totalPower (δ t) = totalPower (δ 0) :=
      isConstant_of_hasDerivWithinAt_zero isPreconnected_Ico
        (fun τ hτ ↦ hasDerivWithinAt_totalPower_neg_linearDimer ((hδ τ hτ).2.mono
          Ico_subset_Ici_self)) ⟨le_rfl, hT⟩ ht
    rw [hδ0] at hconst
    rw [mem_closedBall, dist_zero_right, ← hconst]
    exact (norm_le_sqrt_totalPower (δ t)).trans (by linarith)
  obtain ⟨p_fwd, hfwd0, hfwd_sol, hfwd_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv_c1 (mem_univ p₀) hK
      (subset_univ K) htrap_fwd
  obtain ⟨p_bwd, hbwd0, hbwd_sol, hbwd_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hnv_c1 (mem_univ p₀) hK
      (subset_univ K) htrap_bwd
  let p : ℝ → ℂ × ℂ := fun t ↦ if 0 ≤ t then p_fwd t else p_bwd (-t)
  have hp0 : p 0 = p₀ := by simp [p, hfwd0]
  have hp_ic : IsIntegralCurve p (fun _ ↦ linearDimerVF γ) := by
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hrev : HasDerivAt (fun s ↦ p_bwd (-s)) (linearDimerVF γ (p_bwd (-t))) t := by
        have h1 := (hbwd_sol (-t) (neg_pos.mpr ht_neg).le).2.2.scomp t (hasDerivAt_neg t)
        exact h1.congr_deriv (by simp)
      have hev : p =ᶠ[𝓝 t] (fun s ↦ p_bwd (-s)) := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        simp [p, not_le.mpr hs]
      have hpt : p t = p_bwd (-t) := by simp [p, not_le.mpr ht_neg]
      rw [hpt]
      exact hrev.congr_of_eventuallyEq hev
    · have hright : HasDerivWithinAt p (linearDimerVF γ (p 0)) (Ici 0) 0 := by
        have hd := (hfwd_sol 0 le_rfl).2.2.hasDerivWithinAt (s := Ici 0)
        have hd' : HasDerivWithinAt p_fwd (linearDimerVF γ (p 0)) (Ici 0) 0 := by
          simpa [hp0, hfwd0] using hd
        exact hd'.congr (fun s hs ↦ by simp [p, show (0 : ℝ) ≤ s from hs]) (by simp [p])
      have hleft : HasDerivWithinAt p (linearDimerVF γ (p 0)) (Iic 0) 0 := by
        have h0_neg : HasDerivAt p_bwd (-linearDimerVF γ (p_bwd (-0))) (-0) := by
          simpa using (hbwd_sol (0 : ℝ) le_rfl).2.2
        have h1 := h0_neg.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        have hrev : HasDerivAt (fun s ↦ p_bwd (-s)) (linearDimerVF γ (p 0)) 0 := by
          have h2 : HasDerivAt (fun s ↦ p_bwd (-s)) (linearDimerVF γ (p_bwd (-0))) 0 :=
            h1.congr_deriv (by simp)
          simpa [hp0, hbwd0] using h2
        refine hrev.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
        · rcases eq_or_lt_of_le (show s ≤ 0 from hs) with rfl | hslt
          · simp [p, hfwd0, hbwd0]
          · simp [p, not_le.mpr hslt]
        · simp [p, hfwd0, hbwd0]
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hev : p =ᶠ[𝓝 t] p_fwd := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [p, hs.le]
      have hpt : p t = p_fwd t := by simp [p, ht_pos.le]
      rw [hpt]
      exact (hfwd_sol t ht_pos.le).2.2.congr_of_eventuallyEq hev
  have hp_power : ∀ t : ℝ, totalPower (p t) = totalPower p₀ := fun t ↦ by
    rw [← hp0]
    exact totalPower_eq_of_isIntegralCurveOn_linearDimer isPreconnected_univ
      (hp_ic.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
  refine ⟨p, hp0, hp_ic, hp_power, fun q hq0 hq_ic ↦ ?_⟩
  funext t
  have hfwd_q := hfwd_uniq q hq0 (fun τ hτ ↦ ⟨mem_univ _, (hq_ic τ).hasDerivWithinAt⟩)
  have hbwd_q : EqOn (fun τ ↦ q (-τ)) p_bwd (Ici 0) :=
    hbwd_uniq (fun τ ↦ q (-τ)) (by simpa using hq0) fun τ _ ↦ by
      refine ⟨mem_univ _, ?_⟩
      have h1 := (hq_ic (-τ)).scomp τ (hasDerivAt_neg τ)
      exact (h1.congr_deriv (by simp)).hasDerivWithinAt
  by_cases ht : 0 ≤ t
  · simp only [p, ht, ↓reduceIte]
    exact hfwd_q ht
  · have hnt : 0 ≤ -t := by linarith
    simp only [p, ht, ↓reduceIte]
    simpa using hbwd_q hnt

end GlobalConfinement

/-! ### 3. Stokes / Spin Equivalence `\eqref{Stokes-variables}`–`\eqref{1st3}` (L214–242) -/

section StokesSpin

/-- **Stokes / spin equivalence for `\eqref{A100}`**: if `p` solves `linearDimerVF γ` and
`R = totalPower (p 0) / 2`, then `S(τ) = stokesVector (p (τ / 2))` is an integral curve of
`linearSpinVF γ R` lying on the sphere `‖S τ‖ = R`. -/
theorem isIntegralCurve_stokesVector_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    (hp : IsIntegralCurve p (fun _ ↦ linearDimerVF γ)) :
    let R : ℝ := totalPower (p 0) / 2
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ stokesVector (p (τ / 2))
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧ ∀ τ : ℝ, ‖S τ‖ = R := by
  intro R S
  have hP : ∀ τ : ℝ, totalPower (p (τ / 2)) = totalPower (p 0) := fun τ ↦
    totalPower_eq_of_isIntegralCurveOn_linearDimer isPreconnected_univ
      (hp.isIntegralCurveOn univ) (mem_univ 0) (mem_univ (τ / 2))
  have hnorm : ∀ τ : ℝ, ‖S τ‖ = R := fun τ ↦ by
    dsimp [S, R]
    rw [norm_stokesVector, hP τ]
  refine ⟨fun τ ↦ ?_, hnorm⟩
  rw [hasDerivAt_euclideanSpace_iff]
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) τ := by
    simpa using (hasDerivAt_id τ).div_const (2 : ℝ)
  have hpτ : HasDerivAt (fun s ↦ p (s / 2)) ((1 / 2 : ℝ) • linearDimerVF γ (p (τ / 2))) τ :=
    (hp (τ / 2)).scomp τ hhalf
  have hprod : HasDerivAt (fun s ↦ star (p (s / 2)).1 * (p (s / 2)).2)
      (star ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).1) * (p (τ / 2)).2 +
        star (p (τ / 2)).1 * ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).2)) τ :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_fst hpτ)).mul
      (hasDerivAt_snd hpτ)
  have hu := hasDerivAt_normSq_comp (hasDerivAt_fst hpτ)
  have hv := hasDerivAt_normSq_comp (hasDerivAt_snd hpτ)
  have hR_eq : R = (Complex.normSq (p (τ / 2)).1 + Complex.normSq (p (τ / 2)).2) / 2 := by
    dsimp [R]; rw [← hP τ, totalPower_apply]
  intro i
  fin_cases i
  · have hre : HasDerivAt (fun s ↦ S s 0)
        ((star ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).1) * (p (τ / 2)).2 +
          star (p (τ / 2)).1 * ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).2)).re) τ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hprod).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S])
    refine hre.congr_deriv ?_
    simp only [S, stokesVector_zero, linearSpinVF_apply, linearDimerVF_apply,
      stokesVector_two, Fin.isValue, Complex.real_smul, Complex.star_def]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · have him : HasDerivAt (fun s ↦ S s 1)
        (-(star ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).1) * (p (τ / 2)).2 +
          star (p (τ / 2)).1 * ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).2)).im) τ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hprod).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S])
    refine him.congr_deriv ?_
    simp only [S, stokesVector_one, linearSpinVF_apply, linearDimerVF_apply,
      stokesVector_two, Fin.isValue, Complex.real_smul, Complex.star_def]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, sq]
    ring
  · have hZ : HasDerivAt (fun s ↦ S s 2)
        ((2 * (star (p (τ / 2)).1 *
          ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).1)).re -
          2 * (star (p (τ / 2)).2 *
          ((1 / 2 : ℝ) • (linearDimerVF γ (p (τ / 2))).2)).re) / 2) τ :=
      ((hu.sub hv).div_const 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [S])
    refine hZ.congr_deriv ?_
    rw [hR_eq]
    simp only [S, stokesVector_two, linearSpinVF_apply, linearDimerVF_apply,
      stokesVector_one, Fin.isValue, Complex.real_smul, Complex.star_def]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, sq]
    ring

/-- **Direct sphere invariance for `linearSpinVF`**: if `S` solves `linearSpinVF γ R` globally
and `‖S τ₀‖ = R`, then `‖S τ‖ = R` for all `τ : ℝ`. -/
theorem norm_sq_eq_of_isIntegralCurve_linearSpinVF {γ R : ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsIntegralCurve S (fun _ ↦ linearSpinVF γ R)) {τ₀ : ℝ} (hτ₀ : ‖S τ₀‖ = R)
    (τ : ℝ) :
    ‖S τ‖ = R := by
  let W : ℝ → ℝ := fun t ↦ ‖S t‖ ^ 2 - R ^ 2
  have hW_eq : ∀ t : ℝ, W t = S t 0 ^ 2 + S t 1 ^ 2 + S t 2 ^ 2 - R ^ 2 := fun t ↦ by
    dsimp [W]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hS_cont : Continuous S := hS.continuous
  have hf_cont : Continuous (fun t : ℝ ↦ 2 * γ * S t 2) :=
    ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp hS_cont).const_mul (2 * γ)
  let I : ℝ → ℝ := fun t ↦ ∫ s in τ₀..t, 2 * γ * S s 2
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (2 * γ * S t 2) t := fun t ↦
    (hf_cont.integral_hasStrictDerivAt τ₀ t).hasDerivAt
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (-2 * γ * S t 2 * W t) t := by
    intro t
    have hcomp := hasDerivAt_euclideanSpace_iff.mp (hS t)
    have hd0 := (hcomp 0).pow 2
    have hd1 := (hcomp 1).pow 2
    have hd2 := (hcomp 2).pow 2
    have hW_d := ((hd0.add hd1).add hd2).sub_const (R ^ 2)
    have hW_d' : HasDerivAt W
        (↑2 * S t 0 ^ (2 - 1) * (linearSpinVF γ R (S t) 0) +
          ↑2 * S t 1 ^ (2 - 1) * (linearSpinVF γ R (S t) 1) +
          ↑2 * S t 2 ^ (2 - 1) * (linearSpinVF γ R (S t) 2)) t :=
      hW_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [hW_eq s])
    refine hW_d'.congr_deriv ?_
    rw [hW_eq t]
    simp only [linearSpinVF_apply, Fin.isValue, Matrix.cons_val]
    ring
  have hprod_deriv : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun s ↦ W s * Real.exp (I s)) 0 univ t := by
    intro t _
    have hd := (hW_deriv t).mul (hI_deriv t).exp
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    ring
  have hconst := isConstant_of_hasDerivWithinAt_zero isPreconnected_univ hprod_deriv
    (mem_univ τ₀) (mem_univ τ)
  have hWτ₀ : W τ₀ = 0 := by simp [W, hτ₀]
  have hzero : W τ * Real.exp (I τ) = 0 := by
    simpa [hWτ₀] using hconst
  have hWτ : W τ = 0 := (mul_eq_zero.mp hzero).resolve_right (Real.exp_pos _).ne'
  have hsq : ‖S τ‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hWτ
  have hR_nn : 0 ≤ R := hτ₀ ▸ norm_nonneg (S τ₀)
  exact (sq_eq_sq₀ (norm_nonneg _) hR_nn).mp hsq

end StokesSpin

/-! ### 4. Polar Coordinates, Hamiltonian `\eqref{A25}` & Integrability (L263–305) -/

section PolarAndHamiltonian

/-- Along any solution `(η, θ, Z)` of `\eqref{A41}`–`\eqref{A42}` with `γ ≠ 0`, the squared
spin radius `X² + Y² + Z²` has zero derivative. -/
theorem hasDerivAt_norm_sq_linearPolarToSpin {γ : ℝ} (hγ : γ ≠ 0)
    {η θ Z : ℝ → ℝ} {τ : ℝ}
    (hη : HasDerivAt η (γ * Z τ) τ)
    (hθ : HasDerivAt θ 0 τ)
    (hZ : HasDerivAt Z (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin (θ τ)) τ) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      !₂[(linearPolarToSpin γ (η t) (θ t)).1, (linearPolarToSpin γ (η t) (θ t)).2, Z t]
    HasDerivAt (fun t ↦ S t 0 ^ 2 + S t 1 ^ 2 + S t 2 ^ 2) 0 τ := by
  intro S
  have hexp1 : HasDerivAt (fun t ↦ Real.exp (-η t)) (Real.exp (-η τ) * (-(γ * Z τ))) τ :=
    hη.neg.exp
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ τ) * 0) τ := hθ.cos
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ τ) * 0) τ := hθ.sin
  have hX : HasDerivAt (fun t ↦ S t 0)
      ((Real.exp (-η τ) * (-(γ * Z τ))) * Real.cos (θ τ) +
        Real.exp (-η τ) * (-Real.sin (θ τ) * 0)) τ := by
    have hm := hexp1.mul hcos
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [S, linearPolarToSpin_apply]
  have hY : HasDerivAt (fun t ↦ S t 1)
      ((Real.exp (-η τ) * (-(γ * Z τ))) * Real.sin (θ τ) +
        Real.exp (-η τ) * (Real.cos (θ τ) * 0)) τ := by
    have hm := (hexp1.mul hsin).const_add (-γ⁻¹)
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [S, linearPolarToSpin_apply]
  have hZ' : HasDerivAt (fun t ↦ S t 2)
      (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin (θ τ)) τ := by
    refine hZ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [S]
  have hsum := ((hX.pow 2).add (hY.pow 2)).add (hZ'.pow 2)
  refine hsum.congr_deriv ?_
  simp only [S, linearPolarToSpin_apply, Fin.isValue, Matrix.cons_val,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hexp2 : Real.exp (-2 * η τ) = Real.exp (-η τ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcs : Real.cos (θ τ) ^ 2 + Real.sin (θ τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ τ)
  have hinv : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hγ
  rw [hexp2]
  linear_combination 2 * Z τ * Real.exp (-η τ) * Real.sin (θ τ) * hinv -
    2 * γ * Z τ * Real.exp (-η τ) ^ 2 * hcs

/-- **Polar-to-spin reduction**: for `γ ≠ 0`, any solution `(η, θ, Z)` of `\eqref{A41}`–
`\eqref{A42}` maps under `linearPolarToSpin` to a solution of `linearSpinVF γ R` whenever
`X² + Y² + Z² = R²`. -/
theorem hasDerivAt_linearPolarToSpin {γ R : ℝ} (hγ : γ ≠ 0)
    {η θ Z : ℝ → ℝ} {τ : ℝ}
    (hη : HasDerivAt η (γ * Z τ) τ)
    (hθ : HasDerivAt θ 0 τ)
    (hZ : HasDerivAt Z (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin (θ τ)) τ)
    (hR : (linearPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
      (linearPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 = R ^ 2) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      !₂[(linearPolarToSpin γ (η t) (θ t)).1, (linearPolarToSpin γ (η t) (θ t)).2, Z t]
    HasDerivAt S (linearSpinVF γ R (S τ)) τ := by
  intro S
  rw [hasDerivAt_euclideanSpace_iff]
  have hexp1 : HasDerivAt (fun t ↦ Real.exp (-η t)) (Real.exp (-η τ) * (-(γ * Z τ))) τ :=
    hη.neg.exp
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ τ) * 0) τ := hθ.cos
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ τ) * 0) τ := hθ.sin
  have hexp2 : Real.exp (-2 * η τ) = Real.exp (-η τ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcs : Real.cos (θ τ) ^ 2 + Real.sin (θ τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ τ)
  intro i
  fin_cases i
  · have hX : HasDerivAt (fun t ↦ S t 0)
        ((Real.exp (-η τ) * (-(γ * Z τ))) * Real.cos (θ τ) +
          Real.exp (-η τ) * (-Real.sin (θ τ) * 0)) τ := by
      have hm := hexp1.mul hcos
      refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [S, linearPolarToSpin_apply]
    refine hX.congr_deriv ?_
    simp [S, linearSpinVF_apply, linearPolarToSpin_apply]
    ring
  · have hY : HasDerivAt (fun t ↦ S t 1)
        ((Real.exp (-η τ) * (-(γ * Z τ))) * Real.sin (θ τ) +
          Real.exp (-η τ) * (Real.cos (θ τ) * 0)) τ := by
      have hm := (hexp1.mul hsin).const_add (-γ⁻¹)
      refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [S, linearPolarToSpin_apply]
    refine hY.congr_deriv ?_
    simp [S, linearSpinVF_apply, linearPolarToSpin_apply]
    field_simp [hγ]
    ring
  · have hZ' : HasDerivAt (fun t ↦ S t 2)
        (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin (θ τ)) τ := by
      refine hZ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [S]
    refine hZ'.congr_deriv ?_
    rw [hexp2]
    dsimp only [S]
    simp only [Fin.isValue, linearSpinVF_apply, linearPolarToSpin_apply,
      Fin.reduceFinMk, Matrix.cons_val]
    simp only [linearPolarToSpin_apply] at hR
    have hR2 : R ^ 2 - Z τ ^ 2 =
        (Real.exp (-η τ) * Real.cos (θ τ)) ^ 2 +
          (-γ⁻¹ + Real.exp (-η τ) * Real.sin (θ τ)) ^ 2 := by linarith
    have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
    rw [hR2]
    linear_combination (2 * Real.exp (-η τ) * Real.sin (θ τ) - γ⁻¹) * hinv -
      γ * Real.exp (-η τ) ^ 2 * hcs

/-- Global polar-to-spin trajectory consequence: any global solution `(η, θ, Z)` of
`\eqref{A41}`–`\eqref{A42}` yields an integral curve of `linearSpinVF γ ‖S τ₀‖` of constant norm
`‖S τ‖ = ‖S τ₀‖`. -/
theorem isIntegralCurve_linearPolarToSpin {γ : ℝ} (hγ : γ ≠ 0)
    {η θ Z : ℝ → ℝ}
    (hη : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ)
    (hθ : ∀ τ : ℝ, HasDerivAt θ 0 τ)
    (hZ : ∀ τ : ℝ,
      HasDerivAt Z (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin (θ τ)) τ)
    (τ₀ : ℝ) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      !₂[(linearPolarToSpin γ (η t) (θ t)).1, (linearPolarToSpin γ (η t) (θ t)).2, Z t]
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ ‖S τ₀‖) ∧ ∀ τ : ℝ, ‖S τ‖ = ‖S τ₀‖ := by
  intro S
  have hnorm_sq : ∀ τ : ℝ, ‖S τ‖ ^ 2 = ‖S τ₀‖ ^ 2 := fun τ ↦ by
    have h1 : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun s ↦ ‖S s‖ ^ 2) 0 univ t := by
      intro t _
      have hd := hasDerivAt_norm_sq_linearPolarToSpin hγ (hη t) (hθ t) (hZ t)
      have heq : (fun s ↦ ‖S s‖ ^ 2) =ᶠ[𝓝 t]
          (fun s ↦ S s 0 ^ 2 + S s 1 ^ 2 + S s 2 ^ 2) :=
        Filter.Eventually.of_forall fun s ↦ by
          dsimp only
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      exact (hd.congr_of_eventuallyEq heq).hasDerivWithinAt
    exact isConstant_of_hasDerivWithinAt_zero isPreconnected_univ h1 (mem_univ τ₀) (mem_univ τ)
  have hnorm : ∀ τ : ℝ, ‖S τ‖ = ‖S τ₀‖ := fun τ ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sq τ)
  refine ⟨fun τ ↦ hasDerivAt_linearPolarToSpin hγ (hη τ) (hθ τ) (hZ τ) ?_, hnorm⟩
  have hsq : (linearPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
      (linearPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 = ‖S τ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [S]
  exact hsq.trans (hnorm_sq τ)

/-- Identifies `linearHamiltonian γ z` with `X² + Y² + Z² - γ⁻² = R² - γ⁻²` when
`p_η = 2 γ⁻¹ Z` (`γ ≠ 0`). -/
theorem linearHamiltonian_eq_radius_sq_sub {γ : ℝ} (hγ : γ ≠ 0) (z : Phase2) (Z : ℝ)
    (hpη : z.2 0 = 2 * γ⁻¹ * Z) :
    linearHamiltonian γ z =
      (linearPolarToSpin γ (z.1 0) (z.1 1)).1 ^ 2 +
        (linearPolarToSpin γ (z.1 0) (z.1 1)).2 ^ 2 + Z ^ 2 - γ⁻¹ ^ 2 := by
  simp only [linearHamiltonian_apply, linearPolarToSpin_apply, hpη]
  have hexp2 : Real.exp (-2 * z.1 0) = Real.exp (-z.1 0) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcs : Real.cos (z.1 1) ^ 2 + Real.sin (z.1 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (z.1 1)
  rw [hexp2]
  have hsq : Real.exp (-z.1 0) ^ 2 =
      Real.exp (-z.1 0) ^ 2 * (Real.cos (z.1 1) ^ 2 + Real.sin (z.1 1) ^ 2) := by
    rw [hcs, mul_one]
  conv_lhs => rw [hsq]
  rw [inv_eq_one_div]
  field_simp [hγ]
  ring

private noncomputable def phase2FstCLM (i : Fin 2) : Phase2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private lemma phase2FstCLM_apply (i : Fin 2) (v : Phase2) : phase2FstCLM i v = v.1 i := rfl

private noncomputable def phase2SndCLM (i : Fin 2) : Phase2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private lemma phase2SndCLM_apply (i : Fin 2) (v : Phase2) : phase2SndCLM i v = v.2 i := rfl

private theorem hasFDerivAt_linearHamiltonian (γ : ℝ) (z : Phase2) :
    HasFDerivAt (linearHamiltonian γ)
      ((-2 * Real.exp (-2 * z.1 0) + 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1)) •
          phase2FstCLM 0 +
        (-2 * γ⁻¹ * Real.exp (-z.1 0) * Real.cos (z.1 1)) • phase2FstCLM 1 +
        ((γ ^ 2 / 2) * z.2 0) • phase2SndCLM 0) z := by
  have hq0 : HasFDerivAt (fun w : Phase2 ↦ w.1 0) (phase2FstCLM 0) z :=
    (phase2FstCLM 0).hasFDerivAt
  have hq1 : HasFDerivAt (fun w : Phase2 ↦ w.1 1) (phase2FstCLM 1) z :=
    (phase2FstCLM 1).hasFDerivAt
  have hp0 : HasFDerivAt (fun w : Phase2 ↦ w.2 0) (phase2SndCLM 0) z :=
    (phase2SndCLM 0).hasFDerivAt
  have he2 : HasFDerivAt (fun w : Phase2 ↦ Real.exp (-2 * w.1 0))
      ((Real.exp (-2 * z.1 0) * (-2)) • phase2FstCLM 0) z := by
    have hm := hq0.const_mul (-2)
    simpa [smul_smul] using hm.exp
  have he1 : HasFDerivAt (fun w : Phase2 ↦ Real.exp (-w.1 0))
      ((Real.exp (-z.1 0) * (-1)) • phase2FstCLM 0) z := by
    have hm := hq0.neg
    simpa [smul_smul] using hm.exp
  have hsin : HasFDerivAt (fun w : Phase2 ↦ Real.sin (w.1 1))
      (Real.cos (z.1 1) • phase2FstCLM 1) z := hq1.sin
  have hmid : HasFDerivAt (fun w : Phase2 ↦ 2 * γ⁻¹ * Real.exp (-w.1 0) * Real.sin (w.1 1))
      (Real.sin (z.1 1) • ((2 * γ⁻¹) • ((Real.exp (-z.1 0) * (-1)) • phase2FstCLM 0)) +
        (2 * γ⁻¹ * Real.exp (-z.1 0)) • (Real.cos (z.1 1) • phase2FstCLM 1)) z := by
    have h1 := (he1.const_mul (2 * γ⁻¹)).mul hsin
    refine (h1.congr_fderiv (add_comm _ _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.mul_apply])
  have hp0_sq : HasFDerivAt (fun w : Phase2 ↦ (γ ^ 2 / 4) * (w.2 0) ^ 2)
      ((γ ^ 2 / 4) • ((2 • z.2 0 ^ (2 - 1)) • phase2SndCLM 0)) z :=
    (hp0.pow 2).const_mul (γ ^ 2 / 4)
  have htot := (he2.sub hmid).add hp0_sq
  have heq : linearHamiltonian γ =ᶠ[𝓝 z] (fun w : Phase2 ↦
      (Real.exp (-2 * w.1 0) - 2 * γ⁻¹ * Real.exp (-w.1 0) * Real.sin (w.1 1)) +
        (γ ^ 2 / 4) * (w.2 0) ^ 2) :=
    Filter.Eventually.of_forall fun w ↦ by simp [linearHamiltonian_apply]
  refine (htot.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, phase2FstCLM_apply,
    phase2SndCLM_apply]
  ring

/-- Explicit Fréchet differential formula for `linearHamiltonian γ` at `z : Phase2`. -/
theorem fderiv_linearHamiltonian_apply (γ : ℝ) (z v : Phase2) :
    fderiv ℝ (linearHamiltonian γ) z v =
      (-2 * Real.exp (-2 * z.1 0) + 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1)) * v.1 0 +
        (-2 * γ⁻¹ * Real.exp (-z.1 0) * Real.cos (z.1 1)) * v.1 1 +
        ((γ ^ 2 / 2) * z.2 0) * v.2 0 := by
  rw [(hasFDerivAt_linearHamiltonian γ z).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, phase2FstCLM_apply, phase2SndCLM_apply]

/-- Explicit formula for `TauCeti.stdSymplecticForm.hamiltonianVectorField (linearHamiltonian γ)`
on `Phase2`. -/
theorem hamiltonianVectorField_linearHamiltonian (γ : ℝ) (z : Phase2) :
    stdSymplecticForm.hamiltonianVectorField (linearHamiltonian γ) z =
      (!₂[(γ ^ 2 / 2) * z.2 0, 0],
       !₂[2 * Real.exp (-2 * z.1 0) - 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1),
         2 * γ⁻¹ * Real.exp (-z.1 0) * Real.cos (z.1 1)]) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [stdSymplecticForm_apply, fderiv_linearHamiltonian_apply]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

/-- Equivalence between Hamilton's equations for `linearHamiltonian γ` (with `p_η = 2 γ⁻¹ Z`) and
the polar ODE `\eqref{A41}`–`\eqref{A42}` together with `p_θ' = 2 γ⁻¹ X`. -/
theorem isIntegralCurve_linearHamiltonian_iff {γ : ℝ} (hγ : γ ≠ 0)
    {z : ℝ → Phase2} {Z : ℝ → ℝ} (hpη : ∀ τ : ℝ, (z τ).2 0 = 2 * γ⁻¹ * Z τ) :
    IsIntegralCurve z
        (fun _ ↦ stdSymplecticForm.hamiltonianVectorField (linearHamiltonian γ)) ↔
      (∀ τ : ℝ, HasDerivAt (fun t ↦ (z t).1 0) (γ * Z τ) τ) ∧
      (∀ τ : ℝ, HasDerivAt (fun t ↦ (z t).1 1) 0 τ) ∧
      (∀ τ : ℝ, HasDerivAt Z
        (γ * Real.exp (-2 * (z τ).1 0) - Real.exp (-(z τ).1 0) * Real.sin ((z τ).1 1)) τ) ∧
      (∀ τ : ℝ, HasDerivAt (fun t ↦ (z t).2 1)
        (2 * γ⁻¹ * (linearPolarToSpin γ ((z τ).1 0) ((z τ).1 1)).1) τ) := by
  have hpoint : ∀ τ : ℝ,
      HasDerivAt z (stdSymplecticForm.hamiltonianVectorField (linearHamiltonian γ) (z τ)) τ ↔
        HasDerivAt (fun t ↦ (z t).1 0) (γ * Z τ) τ ∧
        HasDerivAt (fun t ↦ (z t).1 1) 0 τ ∧
        HasDerivAt Z
          (γ * Real.exp (-2 * (z τ).1 0) - Real.exp (-(z τ).1 0) * Real.sin ((z τ).1 1)) τ ∧
        HasDerivAt (fun t ↦ (z t).2 1)
          (2 * γ⁻¹ * (linearPolarToSpin γ ((z τ).1 0) ((z τ).1 1)).1) τ := by
    intro τ
    rw [hamiltonianVectorField_linearHamiltonian, hasDerivAt_prod_iff,
      hasDerivAt_euclideanSpace_iff, hasDerivAt_euclideanSpace_iff,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Fin.isValue, Matrix.cons_val, hpη τ, linearPolarToSpin_apply]
    have h1 : (γ ^ 2 / 2) * (2 * γ⁻¹ * Z τ) = γ * Z τ := by field_simp [hγ]
    rw [h1, ← mul_assoc (2 * γ⁻¹)]
    have hZ_iff :
        HasDerivAt (fun t ↦ (z t).2 0)
          (2 * Real.exp (-2 * (z τ).1 0) -
            2 * γ⁻¹ * Real.exp (-(z τ).1 0) * Real.sin ((z τ).1 1)) τ ↔
        HasDerivAt Z
          (γ * Real.exp (-2 * (z τ).1 0) - Real.exp (-(z τ).1 0) * Real.sin ((z τ).1 1)) τ := by
      constructor
      · intro hd
        have hmul := hd.const_mul (γ / 2)
        have heq : Z =ᶠ[𝓝 τ] (fun t ↦ (γ / 2) * (z t).2 0) :=
          Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [hpη t]; field_simp [hγ]
        refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
        field_simp [hγ]
      · intro hd
        have hmul := hd.const_mul (2 * γ⁻¹)
        have heq : (fun t ↦ (z t).2 0) =ᶠ[𝓝 τ] (fun t ↦ 2 * γ⁻¹ * Z t) :=
          Filter.Eventually.of_forall fun t ↦ hpη t
        refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
        field_simp [hγ]
    rw [hZ_iff]
    tauto
  simp only [IsIntegralCurve, hpoint, forall_and]

/-- Integral identity `p_θ τ - p_θ 0 = (2 / γ) ∫₀^τ X(τ') dτ'` along any integral curve of
`linearHamiltonian γ`. -/
theorem linearHamiltonian_pTheta_sub_eq_integral {γ : ℝ} {z : ℝ → Phase2}
    (hz : IsIntegralCurve z
      (fun _ ↦ stdSymplecticForm.hamiltonianVectorField (linearHamiltonian γ)))
    (τ : ℝ) :
    (z τ).2 1 - (z 0).2 1 =
      (2 / γ) * ∫ τ' in (0 : ℝ)..τ, (linearPolarToSpin γ ((z τ').1 0) ((z τ').1 1)).1 := by
  have hz_cont : Continuous z := hz.continuous
  have hpθ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).2 1)
      (2 * γ⁻¹ * (linearPolarToSpin γ ((z t).1 0) ((z t).1 1)).1) t := by
    intro t
    have hcomp := hasDerivAt_euclideanSpace_iff.mp (hasDerivAt_prod_iff.mp (hz t)).2 1
    dsimp only at hcomp
    rw [hamiltonianVectorField_linearHamiltonian] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [linearPolarToSpin_apply, Fin.isValue, Matrix.cons_val]
    ring
  have hX_cont : Continuous (fun t : ℝ ↦ (linearPolarToSpin γ ((z t).1 0) ((z t).1 1)).1) := by
    have hq0 : Continuous (fun t : ℝ ↦ (z t).1 0) :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.comp
        (continuous_fst.comp hz_cont)
    have hq1 : Continuous (fun t : ℝ ↦ (z t).1 1) :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.comp
        (continuous_fst.comp hz_cont)
    simp only [linearPolarToSpin_apply]
    exact (Real.continuous_exp.comp hq0.neg).mul (Real.continuous_cos.comp hq1)
  have hint : IntervalIntegrable
      (fun t ↦ 2 * γ⁻¹ * (linearPolarToSpin γ ((z t).1 0) ((z t).1 1)).1)
      MeasureTheory.volume 0 τ :=
    (hX_cont.const_mul (2 * γ⁻¹)).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hpθ_deriv t) hint
  rw [intervalIntegral.integral_const_mul, ← div_eq_mul_inv] at hftc
  exact hftc.symm

/-- **Complete integrability (involution)**: the canonical angle `θ = z.1 1` Poisson-commutes
everywhere with `linearHamiltonian γ` under `TauCeti.stdSymplecticForm`. -/
theorem poissonBracket_linearHamiltonian_theta (γ : ℝ) (z : Phase2) :
    stdSymplecticForm.poissonBracket (linearHamiltonian γ) (fun w : Phase2 ↦ w.1 1) z = 0 := by
  have hf : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z = phase2FstCLM 1 := (phase2FstCLM 1).fderiv
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hf, hamiltonianVectorField_linearHamiltonian]
  simp [phase2FstCLM_apply]

/-- **Functional independence**: at any point `z : Phase2` with `γ ≠ 0` and either `p_η ≠ 0` or
`∂_η H ≠ 0`, the differentials `dH(z)` and `dθ(z)` are linearly independent over `ℝ`. -/
theorem fderiv_linearHamiltonian_theta_linearIndependent {γ : ℝ} (hγ : γ ≠ 0) {z : Phase2}
    (hz : z.2 0 ≠ 0 ∨
      2 * Real.exp (-2 * z.1 0) - 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1) ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (linearHamiltonian γ) z, fderiv ℝ (fun w : Phase2 ↦ w.1 1) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hθ : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z = phase2FstCLM 1 := (phase2FstCLM 1).fderiv
  have hsum : c 0 • fderiv ℝ (linearHamiltonian γ) z +
      c 1 • fderiv ℝ (fun w : Phase2 ↦ w.1 1) z = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    rcases hz with hpη | hdη
    · have hep : (c 0 • fderiv ℝ (linearHamiltonian γ) z +
          c 1 • fderiv ℝ (fun w : Phase2 ↦ w.1 1) z) (0, !₂[1, 0]) = 0 := by
        rw [hsum]; rfl
      rw [add_apply, smul_apply, smul_apply, fderiv_linearHamiltonian_apply, hθ] at hep
      simp only [phase2FstCLM_apply, PiLp.zero_apply, Fin.isValue, Matrix.cons_val,
        smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at hep
      have hcoef : (γ ^ 2 / 2) * z.2 0 ≠ 0 := mul_ne_zero (by positivity) hpη
      exact (mul_eq_zero.mp hep).resolve_right hcoef
    · have heη : (c 0 • fderiv ℝ (linearHamiltonian γ) z +
          c 1 • fderiv ℝ (fun w : Phase2 ↦ w.1 1) z) (!₂[1, 0], 0) = 0 := by
        rw [hsum]; rfl
      rw [add_apply, smul_apply, smul_apply, fderiv_linearHamiltonian_apply, hθ] at heη
      simp only [phase2FstCLM_apply, PiLp.zero_apply, Fin.isValue, Matrix.cons_val,
        smul_eq_mul, mul_zero, add_zero, mul_one] at heη
      have hcoef : -2 * Real.exp (-2 * z.1 0) +
          2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1) ≠ 0 := fun h ↦
        hdη (by linarith)
      exact (mul_eq_zero.mp heη).resolve_right hcoef
  have hc1 : c 1 = 0 := by
    have heθ : (c 0 • fderiv ℝ (linearHamiltonian γ) z +
        c 1 • fderiv ℝ (fun w : Phase2 ↦ w.1 1) z) (!₂[0, 1], 0) = 0 := by
      rw [hsum]; rfl
    rw [add_apply, smul_apply, smul_apply, hc0, zero_smul, zero_add, hθ] at heθ
    simpa [phase2FstCLM_apply] using heθ
  intro i
  fin_cases i <;> assumption

end PolarAndHamiltonian

/-! ### 5. Related Systems (Section 2.4, L429–493) -/

section RelatedSystems

private lemma hasDerivWithinAt_totalPower_manakovDimer {γ : ℝ} {q : ℝ → ℂ × ℂ}
    {s : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt q (manakovDimerVF γ (q t)) s t) :
    HasDerivWithinAt (fun τ ↦ totalPower (q τ)) 0 s t := by
  have h1 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_fst ht)
  have h2 := hasDerivWithinAt_normSq_comp (hasDerivWithinAt_snd ht)
  have hsum := (h1.add h2).congr (fun τ _ ↦ totalPower_apply (q τ))
    (totalPower_apply (q t))
  refine hsum.congr_deriv ?_
  simp only [manakovDimerVF_apply, Complex.star_def]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Total power conservation for the cross-stimulated Manakov dimer `\eqref{A200}`. -/
theorem totalPower_eq_of_isIntegralCurveOn_manakovDimer {γ : ℝ} {q : ℝ → ℂ × ℂ} {s : Set ℝ}
    (hs : IsPreconnected s) (hq : IsIntegralCurveOn q (fun _ ↦ manakovDimerVF γ) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    totalPower (q t) = totalPower (q t₀) :=
  isConstant_of_hasDerivWithinAt_zero hs
    (fun τ hτ ↦ hasDerivWithinAt_totalPower_manakovDimer (hq τ hτ)) ht₀ ht

/-- **Counterexample to the verbatim gauge sign in L448–453**: for any `γ : ℝ`, taking the global
solution `p` of `linearDimerVF γ` with `p 0 = (1, 0)` (so `P = 1`), the verbatim negatively
rotated curve `q(t) = (exp (-i P t) u(t), exp (-i P t) v(t))` is not an integral curve of
`manakovDimerVF γ` (at `t = 0`, `(q' 0).1 = -i ≠ i = (manakovDimerVF γ (q 0)).1`). -/
theorem manakovDimer_verbatim_gauge_counterexample (γ : ℝ) :
    ∃ p : ℝ → ℂ × ℂ,
      p 0 = (1, 0) ∧
      IsIntegralCurve p (fun _ ↦ linearDimerVF γ) ∧
      (∀ t : ℝ, totalPower (p t) = 1) ∧
      let P : ℝ := totalPower (p 0)
      let q : ℝ → ℂ × ℂ := fun t ↦
        (Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (p t).1,
         Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (p t).2)
      ¬ IsIntegralCurve q (fun _ ↦ manakovDimerVF γ) := by
  obtain ⟨p, hp0, hp_ic, hp_pow, -⟩ := existsUnique_global_linearDimer γ (1, 0)
  have hP1 : totalPower (p 0) = 1 := by simp [hp0, totalPower_apply]
  refine ⟨p, hp0, hp_ic, fun t ↦ (hp_pow t).trans (by simp [totalPower_apply]), ?_⟩
  intro P q hq_ic
  have hP_eq : P = 1 := hP1
  have hq0_deriv := hasDerivAt_fst (hq_ic 0)
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))))
      (-(Complex.I * (P : ℂ))) 0 := by
    have h := hasDerivAt_cexp_real_mul_I (-P) 0
    have heq : (fun t : ℝ ↦ Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ)))) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ Complex.exp (((-P : ℝ) : ℂ) * Complex.I * (t : ℂ))) :=
      Filter.Eventually.of_forall fun t ↦ congrArg Complex.exp (by push_cast; ring)
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast; ring
  have hprod : HasDerivAt (fun t ↦ (q t).1)
      (-(Complex.I * (P : ℂ)) * (p 0).1 + 1 * (linearDimerVF γ (p 0)).1) 0 := by
    have h1 := hexp_d.mul (hasDerivAt_fst (hp_ic 0))
    convert h1 using 1
    simp
  have heq := hq0_deriv.unique hprod
  have hval : (manakovDimerVF γ (q 0)).1 = Complex.I := by
    simp [q, hp0, manakovDimerVF_apply]
  have hrhs : -(Complex.I * (P : ℂ)) * (p 0).1 + 1 * (linearDimerVF γ (p 0)).1 =
      -Complex.I := by
    simp [hP_eq, hp0, linearDimerVF_apply]
  dsimp only at heq
  rw [hval, hrhs] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- **Gauge reduction `\eqref{A100}` → `\eqref{A200}` (sharp repair)**: if `p` solves
`linearDimerVF γ` with constant total power `P = totalPower (p 0)`, then
`q(t) = (exp (+i P t) (p t).1, exp (+i P t) (p t).2)` solves `manakovDimerVF γ` and satisfies
`totalPower (q t) = P`. -/
theorem manakovDimer_of_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    (hp : IsIntegralCurve p (fun _ ↦ linearDimerVF γ)) :
    let P : ℝ := totalPower (p 0)
    let q : ℝ → ℂ × ℂ := fun t ↦
      (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).1,
       Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).2)
    IsIntegralCurve q (fun _ ↦ manakovDimerVF γ) ∧ ∀ t : ℝ, totalPower (q t) = P := by
  intro P q
  have hPp : ∀ t : ℝ, totalPower (p t) = P := fun t ↦
    totalPower_eq_of_isIntegralCurveOn_linearDimer isPreconnected_univ
      (hp.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
  have hphase_norm : ∀ t : ℝ, Complex.normSq (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ))) = 1 :=
    fun t ↦ by
      have harg : Complex.I * (P : ℂ) * (t : ℂ) = ((P * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, normSq_cexp_real_mul_I]
  have hPq : ∀ t : ℝ, totalPower (q t) = P := fun t ↦ by
    dsimp [q]
    rw [totalPower_apply, Complex.normSq_mul, Complex.normSq_mul, hphase_norm t, one_mul, one_mul,
      ← totalPower_apply, hPp t]
  refine ⟨fun t ↦ ?_, hPq⟩
  have hexp_d : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (P : ℂ) * (τ : ℂ)))
      (Complex.I * (P : ℂ) * Complex.exp (Complex.I * (P : ℂ) * (t : ℂ))) t := by
    have h := hasDerivAt_cexp_real_mul_I P t
    have heq : (fun τ : ℝ ↦ Complex.exp (Complex.I * (P : ℂ) * (τ : ℂ))) =ᶠ[𝓝 t]
        (fun τ : ℝ ↦ Complex.exp ((P : ℂ) * Complex.I * (τ : ℂ))) :=
      Filter.Eventually.of_forall fun τ ↦ congrArg Complex.exp (by ring)
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [show (P : ℂ) * Complex.I * (t : ℂ) = Complex.I * (P : ℂ) * (t : ℂ) by ring]
    ring
  have h1 := hexp_d.mul (hasDerivAt_fst (hp t))
  have h2 := hexp_d.mul (hasDerivAt_snd (hp t))
  refine (hasDerivAt_prodMk h1 h2).congr_deriv ?_
  ext
  · simp only [q, manakovDimerVF_apply, linearDimerVF_apply]
    have hnorm1 : Complex.normSq (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).1) =
        Complex.normSq (p t).1 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hnorm2 : Complex.normSq (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).2) =
        Complex.normSq (p t).2 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hp_sum : Complex.normSq (p t).1 + Complex.normSq (p t).2 = P := by
      simpa [totalPower_apply] using hPp t
    rw [hnorm1, hnorm2, hp_sum]
    ring
  · simp only [q, manakovDimerVF_apply, linearDimerVF_apply]
    have hnorm1 : Complex.normSq (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).1) =
        Complex.normSq (p t).1 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hnorm2 : Complex.normSq (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).2) =
        Complex.normSq (p t).2 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hp_sum : Complex.normSq (p t).1 + Complex.normSq (p t).2 = P := by
      simpa [totalPower_apply] using hPp t
    rw [hnorm1, hnorm2, hp_sum]
    ring

/-- **Inverse gauge reduction `\eqref{A200}` → `\eqref{A100}`**: if `q` solves `manakovDimerVF γ`
with constant total power `P = totalPower (q 0)`, then
`p(t) = (exp (-i P t) (q t).1, exp (-i P t) (q t).2)` solves `linearDimerVF γ` and satisfies
`totalPower (p t) = P`. -/
theorem linearDimer_of_manakovDimer {γ : ℝ} {q : ℝ → ℂ × ℂ}
    (hq : IsIntegralCurve q (fun _ ↦ manakovDimerVF γ)) :
    let P : ℝ := totalPower (q 0)
    let p : ℝ → ℂ × ℂ := fun t ↦
      (Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (q t).1,
       Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (q t).2)
    IsIntegralCurve p (fun _ ↦ linearDimerVF γ) ∧ ∀ t : ℝ, totalPower (p t) = P := by
  intro P p
  have hPq : ∀ t : ℝ, totalPower (q t) = P := fun t ↦
    totalPower_eq_of_isIntegralCurveOn_manakovDimer isPreconnected_univ
      (hq.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
  have hphase_norm :
      ∀ t : ℝ, Complex.normSq (Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ)))) = 1 :=
    fun t ↦ by
      have harg : -(Complex.I * (P : ℂ) * (t : ℂ)) = ((-P * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, normSq_cexp_real_mul_I]
  have hPp : ∀ t : ℝ, totalPower (p t) = P := fun t ↦ by
    dsimp [p]
    rw [totalPower_apply, Complex.normSq_mul, Complex.normSq_mul, hphase_norm t, one_mul, one_mul,
      ← totalPower_apply, hPq t]
  refine ⟨fun t ↦ ?_, hPp⟩
  have hexp_d : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(Complex.I * (P : ℂ) * (τ : ℂ))))
      (-(Complex.I * (P : ℂ)) * Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ)))) t := by
    have h := hasDerivAt_cexp_real_mul_I (-P) t
    have heq : (fun τ : ℝ ↦ Complex.exp (-(Complex.I * (P : ℂ) * (τ : ℂ)))) =ᶠ[𝓝 t]
        (fun τ : ℝ ↦ Complex.exp (((-P : ℝ) : ℂ) * Complex.I * (τ : ℂ))) :=
      Filter.Eventually.of_forall fun τ ↦ congrArg Complex.exp (by push_cast; ring)
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [show ((-P : ℝ) : ℂ) * Complex.I * (t : ℂ) = -(Complex.I * (P : ℂ) * (t : ℂ)) by
      push_cast; ring]
    push_cast; ring
  have h1 := hexp_d.mul (hasDerivAt_fst (hq t))
  have h2 := hexp_d.mul (hasDerivAt_snd (hq t))
  refine (hasDerivAt_prodMk h1 h2).congr_deriv ?_
  ext
  · simp only [p, linearDimerVF_apply, manakovDimerVF_apply]
    have hnorm2 : Complex.normSq (Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (q t).2) =
        Complex.normSq (q t).2 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hnormq : Complex.normSq (q t).1 + Complex.normSq (q t).2 = P := by
      simpa [totalPower_apply] using hPq t
    rw [hnorm2, hnormq]
    ring
  · simp only [p, linearDimerVF_apply, manakovDimerVF_apply]
    have hnorm1 : Complex.normSq (Complex.exp (-(Complex.I * (P : ℂ) * (t : ℂ))) * (q t).1) =
        Complex.normSq (q t).1 := by
      rw [Complex.normSq_mul, hphase_norm t, one_mul]
    have hnormq : Complex.normSq (q t).1 + Complex.normSq (q t).2 = P := by
      simpa [totalPower_apply] using hPq t
    rw [hnorm1, hnormq]
    ring

/-- Full gauge equivalence between `linearDimerVF γ` and `manakovDimerVF γ`. -/
theorem isIntegralCurve_manakovDimer_iff_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ} :
    let P : ℝ := totalPower (p 0)
    let q : ℝ → ℂ × ℂ := fun t ↦
      (Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).1,
       Complex.exp (Complex.I * (P : ℂ) * (t : ℂ)) * (p t).2)
    IsIntegralCurve p (fun _ ↦ linearDimerVF γ) ↔
      IsIntegralCurve q (fun _ ↦ manakovDimerVF γ) := by
  intro P q
  constructor
  · intro hp
    exact (manakovDimer_of_linearDimer hp).1
  · intro hq
    have hq0 : totalPower (q 0) = P := by
      dsimp [q, P]; simp [totalPower_apply]
    have hinv := (linearDimer_of_manakovDimer hq).1
    have hp_eq : (fun t : ℝ ↦
        (Complex.exp (-(Complex.I * (totalPower (q 0) : ℂ) * (t : ℂ))) * (q t).1,
         Complex.exp (-(Complex.I * (totalPower (q 0) : ℂ) * (t : ℂ))) * (q t).2)) = p := by
      funext t
      rw [hq0]
      ext
      · simp only [q, ← mul_assoc, ← Complex.exp_add]
        simp
      · simp only [q, ← mul_assoc, ← Complex.exp_add]
        simp
    rwa [hp_eq] at hinv

/-- **Reduction to the nonhermitian linear dimer `\eqref{E1E2}`**: for any integral curve `(u, v)`
of `linearDimerVF γ` with `R = totalPower (p 0) / 2`, the rescaled amplitudes
`E₁(t) = Φ(t) u(t)`, `E₂(t) = Φ(t) v(t)` with
`Φ(t) = exp ((γ / 2) ∫₀^t (|u|² - |v|²) dt')` solve
`i E₁' + E₂ = i (γ R) E₁` and `i E₂' + E₁ = -i (γ R) E₂`. -/
theorem linearNonhermitianDimer_of_linearDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    (hp : IsIntegralCurve p (fun _ ↦ linearDimerVF γ)) :
    let R : ℝ := totalPower (p 0) / 2
    let Φ : ℝ → ℝ := fun t ↦
      Real.exp ((γ / 2) * ∫ s in (0 : ℝ)..t, Complex.normSq (p s).1 - Complex.normSq (p s).2)
    let E₁ : ℝ → ℂ := fun t ↦ (Φ t : ℂ) * (p t).1
    let E₂ : ℝ → ℂ := fun t ↦ (Φ t : ℂ) * (p t).2
    ∀ t : ℝ,
      HasDerivAt E₁ (Complex.I * E₂ t + ((γ * R : ℝ) : ℂ) * E₁ t) t ∧
      HasDerivAt E₂ (Complex.I * E₁ t - ((γ * R : ℝ) : ℂ) * E₂ t) t ∧
      Complex.I * deriv E₁ t + E₂ t = Complex.I * ((γ * R : ℝ) : ℂ) * E₁ t ∧
      Complex.I * deriv E₂ t + E₁ t = -Complex.I * ((γ * R : ℝ) : ℂ) * E₂ t := by
  intro R Φ E₁ E₂ t
  have hp_cont : Continuous p := hp.continuous
  have hdiff_cont : Continuous (fun s : ℝ ↦ Complex.normSq (p s).1 - Complex.normSq (p s).2) :=
    (continuous_normSq_complex.comp (continuous_fst.comp hp_cont)).sub
      (continuous_normSq_complex.comp (continuous_snd.comp hp_cont))
  have hI_deriv : HasDerivAt
      (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, Complex.normSq (p s).1 - Complex.normSq (p s).2)
      (Complex.normSq (p t).1 - Complex.normSq (p t).2) t :=
    (hdiff_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΦ_deriv : HasDerivAt Φ
      (Φ t * ((γ / 2) * (Complex.normSq (p t).1 - Complex.normSq (p t).2))) t :=
    (hI_deriv.const_mul (γ / 2)).exp
  have hΦC_deriv : HasDerivAt (fun τ ↦ (Φ τ : ℂ))
      (((Φ t * ((γ / 2) * (Complex.normSq (p t).1 - Complex.normSq (p t).2)) : ℝ) : ℂ)) t :=
    hasDerivAt_ofReal_comp hΦ_deriv
  have hP : Complex.normSq (p t).1 + Complex.normSq (p t).2 = 2 * R := by
    have hc := totalPower_eq_of_isIntegralCurveOn_linearDimer isPreconnected_univ
      (hp.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    dsimp [R]
    rw [← totalPower_apply, hc]
    ring
  have hE1_deriv : HasDerivAt E₁ (Complex.I * E₂ t + ((γ * R : ℝ) : ℂ) * E₁ t) t := by
    have hm := hΦC_deriv.mul (hasDerivAt_fst (hp t))
    refine hm.congr_deriv ?_
    simp only [E₁, E₂, linearDimerVF_apply]
    push_cast
    have hPR : (2 : ℂ) * (R : ℂ) =
        ((Complex.normSq (p t).1 : ℝ) : ℂ) + ((Complex.normSq (p t).2 : ℝ) : ℂ) := by
      exact_mod_cast hP.symm
    linear_combination -((Φ t : ℂ) * (γ : ℂ) * (p t).1 * hPR) / 2
  have hE2_deriv : HasDerivAt E₂ (Complex.I * E₁ t - ((γ * R : ℝ) : ℂ) * E₂ t) t := by
    have hm := hΦC_deriv.mul (hasDerivAt_snd (hp t))
    refine hm.congr_deriv ?_
    simp only [E₁, E₂, linearDimerVF_apply]
    push_cast
    have hPR : (2 : ℂ) * (R : ℂ) =
        ((Complex.normSq (p t).1 : ℝ) : ℂ) + ((Complex.normSq (p t).2 : ℝ) : ℂ) := by
      exact_mod_cast hP.symm
    linear_combination ((Φ t : ℂ) * (γ : ℂ) * (p t).2 * hPR) / 2
  refine ⟨hE1_deriv, hE2_deriv, ?_, ?_⟩
  · rw [hE1_deriv.deriv]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination E₂ t * hI
  · rw [hE2_deriv.deriv]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination E₁ t * hI

end RelatedSystems

end Papers.arxiv_2303_14493
