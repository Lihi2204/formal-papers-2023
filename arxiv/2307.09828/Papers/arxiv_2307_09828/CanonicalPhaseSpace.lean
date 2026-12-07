module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v2),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09828.YangPoissonAlgebra
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Canonical Relativistic Phase Space and Minkowski-Sign Poisson Bracket

Formalization of the canonical `2 n`-dimensional relativistic phase space `(x, p) ∈ ℝⁿ × ℝⁿ`
with Minkowski signature `(-1, 1, ..., 1)`, Lorentz invariants `x²`, `p²`, `x · p`, canonical
Lorentz generators `M_{μν} = x_μ p_ν - x_ν p_μ`, and the canonical Poisson bracket on smooth
functions over open subsets `U ⊆ PhaseSpace n`.

## Main declarations

- `PhaseSpace`, `posCoord`, `momCoord`, `posSq`, `momSq`, `posMomInner`, `ypZ`,
  `phaseLorentzGen`: canonical `2 n`-dimensional phase space, coordinate projections, Lorentz
  invariants, and Lorentz generators.
- `canonicalBracketAt`, `canonicalBracketAt_jacobi`: pointwise Minkowski-sign canonical Poisson
  bracket and proof of the Jacobi identity for `C^2` functions.
- `phaseExt`, `smoothOnOpensMk`, `canonicalPoissonBracket`,
  `isPoissonBracket_canonicalPoissonBracket`: smooth Poisson algebra structure on
  `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯`.
- `contDiff_posCoord`, `contDiff_momCoord`, `contDiff_posSq`, `contDiff_momSq`,
  `contDiff_posMomInner`, `contDiff_ypZ`, `contDiff_phaseLorentzGen`, `phaseLorentzGenSmooth`:
  smoothness of the phase-space coordinates, invariants, and Lorentz generators.

## Source correspondence

From `main.tex` (Section 2, eqs. (7) and (9)):
- Canonical brackets `{x_μ, x_ν} = {p_μ, p_ν} = 0` and `{x_μ, p_ν} = η_{μν}`:
  `canonicalBracketAt_posCoord_posCoord`, `canonicalBracketAt_momCoord_momCoord`,
  `canonicalBracketAt_posCoord_momCoord`, `isPoissonBracket_canonicalPoissonBracket`.
- Lorentz generators `M_{μν} = x_μ p_ν - x_ν p_μ` and Lorentz bracket relations:
  `phaseLorentzGen`, `phaseLorentzGenSmooth`, `canonicalBracketAt_phaseLorentzGen_posCoord`,
  `canonicalBracketAt_phaseLorentzGen_momCoord`,
  `canonicalBracketAt_phaseLorentzGen_phaseLorentzGen`.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

namespace Papers.arxiv_2307_09828

/-! ### 1. Coordinates, Invariants, and Lorentz Generators on Canonical Phase Space -/

section CoordinatesAndInvariants

/-- Canonical `2 n`-dimensional relativistic phase space `(x, p) ∈ ℝⁿ × ℝⁿ`. -/
abbrev PhaseSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Position coordinate `x_μ` on `PhaseSpace n`. -/
def posCoord (n : ℕ) (μ : Fin n) (w : PhaseSpace n) : ℝ := w.1 μ

/-- Definitional unfolding of `posCoord`. -/
@[simp, grind =] theorem posCoord_def (n : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    posCoord n μ w = w.1 μ := rfl

/-- Momentum coordinate `p_μ` on `PhaseSpace n`. -/
def momCoord (n : ℕ) (μ : Fin n) (w : PhaseSpace n) : ℝ := w.2 μ

/-- Definitional unfolding of `momCoord`. -/
@[simp, grind =] theorem momCoord_def (n : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    momCoord n μ w = w.2 μ := rfl

/-- Minkowski squared position invariant `x² = ∑ μ, η_μ x_μ²`. -/
def posSq (n : ℕ) (w : PhaseSpace n) : ℝ := minkowskiInner n w.1 w.1

/-- Definitional unfolding of `posSq`. -/
theorem posSq_def (n : ℕ) (w : PhaseSpace n) : posSq n w = minkowskiInner n w.1 w.1 := rfl

/-- Coordinate sum evaluation of `posSq`. -/
@[simp, grind =] theorem posSq_apply (n : ℕ) (w : PhaseSpace n) :
    posSq n w = ∑ μ : Fin n, minkowskiSign n μ * w.1 μ * w.1 μ := minkowskiInner_apply n w.1 w.1

/-- Minkowski squared momentum invariant `p² = ∑ μ, η_μ p_μ²`. -/
def momSq (n : ℕ) (w : PhaseSpace n) : ℝ := minkowskiInner n w.2 w.2

/-- Definitional unfolding of `momSq`. -/
theorem momSq_def (n : ℕ) (w : PhaseSpace n) : momSq n w = minkowskiInner n w.2 w.2 := rfl

/-- Coordinate sum evaluation of `momSq`. -/
@[simp, grind =] theorem momSq_apply (n : ℕ) (w : PhaseSpace n) :
    momSq n w = ∑ μ : Fin n, minkowskiSign n μ * w.2 μ * w.2 μ := minkowskiInner_apply n w.2 w.2

/-- Minkowski phase-space inner product `x · p = ∑ μ, η_μ x_μ p_μ`. -/
def posMomInner (n : ℕ) (w : PhaseSpace n) : ℝ := minkowskiInner n w.1 w.2

/-- Definitional unfolding of `posMomInner`. -/
theorem posMomInner_def (n : ℕ) (w : PhaseSpace n) :
    posMomInner n w = minkowskiInner n w.1 w.2 := rfl

/-- Coordinate sum evaluation of `posMomInner`. -/
@[simp, grind =] theorem posMomInner_apply (n : ℕ) (w : PhaseSpace n) :
    posMomInner n w = ∑ μ : Fin n, minkowskiSign n μ * w.1 μ * w.2 μ :=
  minkowskiInner_apply n w.1 w.2

/-- Dimensionless Lorentz-invariant phase-space variable `z = α β (x · p)`. -/
def ypZ (n : ℕ) (α β : ℝ) (w : PhaseSpace n) : ℝ := α * β * posMomInner n w

/-- Definitional unfolding of `ypZ`. -/
@[simp, grind =] theorem ypZ_def (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    ypZ n α β w = α * β * posMomInner n w := rfl

/-- Canonical Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` on `PhaseSpace n`. -/
def phaseLorentzGen (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) : ℝ := w.1 μ * w.2 ν - w.1 ν * w.2 μ

/-- Definitional unfolding of `phaseLorentzGen`. -/
@[simp, grind =] theorem phaseLorentzGen_def (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    phaseLorentzGen n μ ν w = w.1 μ * w.2 ν - w.1 ν * w.2 μ := rfl

/-- Antisymmetry `M_{μν} = -M_{νμ}` of the canonical Lorentz generator. -/
theorem phaseLorentzGen_skew (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    phaseLorentzGen n μ ν w = -phaseLorentzGen n ν μ w := by
  simp only [phaseLorentzGen_def]
  ring

end CoordinatesAndInvariants

/-! ### 2. Pointwise Canonical Poisson Bracket and Derivatives -/

section PointwiseBracket

/-- Pointwise Minkowski-sign canonical Poisson bracket `{F, G}(w)` on `PhaseSpace n`. -/
noncomputable def canonicalBracketAt (n : ℕ) (F G : PhaseSpace n → ℝ) (w : PhaseSpace n) : ℝ :=
  ∑ k : Fin n, minkowskiSign n k *
    (fderiv ℝ F w (Pi.single k 1, 0) * fderiv ℝ G w (0, Pi.single k 1) -
     fderiv ℝ F w (0, Pi.single k 1) * fderiv ℝ G w (Pi.single k 1, 0))

/-- Definitional unfolding of `canonicalBracketAt`. -/
theorem canonicalBracketAt_def (n : ℕ) (F G : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    canonicalBracketAt n F G w = ∑ k : Fin n, minkowskiSign n k *
      (fderiv ℝ F w (Pi.single k 1, 0) * fderiv ℝ G w (0, Pi.single k 1) -
       fderiv ℝ F w (0, Pi.single k 1) * fderiv ℝ G w (Pi.single k 1, 0)) := rfl

/-- Antisymmetry `{F, G}(w) = -{G, F}(w)` of `canonicalBracketAt`. -/
theorem canonicalBracketAt_antisymm (n : ℕ) (F G : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    canonicalBracketAt n F G w = -canonicalBracketAt n G F w := by
  simp only [canonicalBracketAt_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Alternating self-bracket `{F, F}(w) = 0`. -/
@[simp] theorem canonicalBracketAt_self (n : ℕ) (F : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    canonicalBracketAt n F F w = 0 := by
  simp only [canonicalBracketAt_def, mul_comm (fderiv ℝ F w (0, Pi.single _ 1)), sub_self,
    mul_zero, Finset.sum_const_zero]

/-- Local congruence of `canonicalBracketAt` under neighborhood equality of functions. -/
theorem canonicalBracketAt_congr_of_eventuallyEq {n : ℕ} {F₁ F₂ G₁ G₂ : PhaseSpace n → ℝ}
    {w : PhaseSpace n} (hF : F₁ =ᶠ[𝓝 w] F₂) (hG : G₁ =ᶠ[𝓝 w] G₂) :
    canonicalBracketAt n F₁ G₁ w = canonicalBracketAt n F₂ G₂ w := by
  simp only [canonicalBracketAt_def, hF.fderiv_eq, hG.fderiv_eq]

/-- Continuous linear map projecting onto position coordinate `x_μ`. -/
noncomputable def clmPosCoord (n : ℕ) (μ : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- Definitional unfolding of `clmPosCoord`. -/
theorem clmPosCoord_def (n : ℕ) (μ : Fin n) :
    clmPosCoord n μ =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) := rfl

/-- Pointwise evaluation of `clmPosCoord`. -/
@[simp, grind =] theorem clmPosCoord_apply (n : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    clmPosCoord n μ w = w.1 μ := rfl

/-- Continuous linear map projecting onto momentum coordinate `p_μ`. -/
noncomputable def clmMomCoord (n : ℕ) (μ : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- Definitional unfolding of `clmMomCoord`. -/
theorem clmMomCoord_def (n : ℕ) (μ : Fin n) :
    clmMomCoord n μ =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) := rfl

/-- Pointwise evaluation of `clmMomCoord`. -/
@[simp, grind =] theorem clmMomCoord_apply (n : ℕ) (μ : Fin n) (w : PhaseSpace n) :
    clmMomCoord n μ w = w.2 μ := rfl

private lemma fderiv_posCoord_eval (n : ℕ) (μ : Fin n) (w z : PhaseSpace n) :
    fderiv ℝ (posCoord n μ) w z = z.1 μ := by
  rw [show posCoord n μ = ⇑(clmPosCoord n μ) from rfl,
    ((clmPosCoord n μ).hasFDerivAt (x := w)).fderiv]
  rfl

private lemma fderiv_momCoord_eval (n : ℕ) (μ : Fin n) (w z : PhaseSpace n) :
    fderiv ℝ (momCoord n μ) w z = z.2 μ := by
  rw [show momCoord n μ = ⇑(clmMomCoord n μ) from rfl,
    ((clmMomCoord n μ).hasFDerivAt (x := w)).fderiv]
  rfl

private lemma sum_minkowskiSign_ite_ite {n : ℕ} (a b : Fin n) :
    (∑ k : Fin n, minkowskiSign n k *
      ((if a = k then (1 : ℝ) else 0) * (if b = k then 1 else 0))) = minkowskiMetric n a b := by
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab, Ne.symm]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Universal identity `{F, x_μ}(w) = -η_μ (∂F / ∂p_μ)(w)` for any `F : PhaseSpace n → ℝ`. -/
theorem canonicalBracketAt_posCoord_right (n : ℕ) (F : PhaseSpace n → ℝ) (μ : Fin n)
    (w : PhaseSpace n) : canonicalBracketAt n F (posCoord n μ) w =
      -minkowskiSign n μ * fderiv ℝ F w (0, Pi.single μ 1) := by
  rw [canonicalBracketAt_def, Finset.sum_eq_single μ]
  · simp [fderiv_posCoord_eval]
  · intro k _ hk
    simp [fderiv_posCoord_eval, Pi.single_eq_of_ne hk.symm]
  · intro hμ
    exact absurd (Finset.mem_univ μ) hμ

/-- Universal identity `{F, p_μ}(w) = η_μ (∂F / ∂x_μ)(w)` for any `F : PhaseSpace n → ℝ`. -/
theorem canonicalBracketAt_momCoord_right (n : ℕ) (F : PhaseSpace n → ℝ) (μ : Fin n)
    (w : PhaseSpace n) : canonicalBracketAt n F (momCoord n μ) w =
      minkowskiSign n μ * fderiv ℝ F w (Pi.single μ 1, 0) := by
  rw [canonicalBracketAt_def, Finset.sum_eq_single μ]
  · simp [fderiv_momCoord_eval]
  · intro k _ hk
    simp [fderiv_momCoord_eval, Pi.single_eq_of_ne hk.symm]
  · intro hμ
    exact absurd (Finset.mem_univ μ) hμ

/-- Canonical position-position bracket `{x_μ, x_ν} = 0`. -/
theorem canonicalBracketAt_posCoord_posCoord (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (posCoord n μ) (posCoord n ν) w = 0 := by
  rw [canonicalBracketAt_posCoord_right, fderiv_posCoord_eval]
  simp

/-- Canonical momentum-momentum bracket `{p_μ, p_ν} = 0`. -/
theorem canonicalBracketAt_momCoord_momCoord (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (momCoord n μ) (momCoord n ν) w = 0 := by
  rw [canonicalBracketAt_momCoord_right, fderiv_momCoord_eval]
  simp

/-- Canonical position-momentum bracket `{x_μ, p_ν} = η_{μν}`. -/
theorem canonicalBracketAt_posCoord_momCoord (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (posCoord n μ) (momCoord n ν) w = minkowskiMetric n μ ν := by
  rw [canonicalBracketAt_momCoord_right, fderiv_posCoord_eval]
  by_cases h : μ = ν <;> simp [h]

/-- Reversed canonical bracket `{p_μ, x_ν} = -η_{μν}`. -/
theorem canonicalBracketAt_momCoord_posCoord (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (momCoord n μ) (posCoord n ν) w = -minkowskiMetric n μ ν := by
  rw [canonicalBracketAt_antisymm, canonicalBracketAt_posCoord_momCoord, minkowskiMetric_symm]

private lemma fderiv_phaseLorentzGen_basisX (n : ℕ) (μ ν k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (phaseLorentzGen n μ ν) w (Pi.single k 1, 0) =
      (if μ = k then 1 else 0) * w.2 ν - (if ν = k then 1 else 0) * w.2 μ := by
  have h := (((clmPosCoord n μ).hasFDerivAt (x := w)).mul (clmMomCoord n ν).hasFDerivAt).sub
    ((clmPosCoord n ν).hasFDerivAt.mul (clmMomCoord n μ).hasFDerivAt)
  rw [show phaseLorentzGen n μ ν =
      ⇑(clmPosCoord n μ) * ⇑(clmMomCoord n ν) - ⇑(clmPosCoord n ν) * ⇑(clmMomCoord n μ) from rfl,
    h.fderiv]
  simp [clmPosCoord_apply, clmMomCoord_apply, Pi.single_apply]

private lemma fderiv_phaseLorentzGen_basisP (n : ℕ) (μ ν k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (phaseLorentzGen n μ ν) w (0, Pi.single k 1) =
      w.1 μ * (if ν = k then 1 else 0) - w.1 ν * (if μ = k then 1 else 0) := by
  have h := (((clmPosCoord n μ).hasFDerivAt (x := w)).mul (clmMomCoord n ν).hasFDerivAt).sub
    ((clmPosCoord n ν).hasFDerivAt.mul (clmMomCoord n μ).hasFDerivAt)
  rw [show phaseLorentzGen n μ ν =
      ⇑(clmPosCoord n μ) * ⇑(clmMomCoord n ν) - ⇑(clmPosCoord n ν) * ⇑(clmMomCoord n μ) from rfl,
    h.fderiv]
  simp [clmPosCoord_apply, clmMomCoord_apply, Pi.single_apply]

/-- Lorentz vector action `{M_{μν}, x_l} = η_{μl} x_ν - η_{νl} x_μ` on position coordinates. -/
theorem canonicalBracketAt_phaseLorentzGen_posCoord (n : ℕ) (μ ν l : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (posCoord n l) w =
      minkowskiMetric n μ l * posCoord n ν w - minkowskiMetric n ν l * posCoord n μ w := by
  rw [canonicalBracketAt_posCoord_right, fderiv_phaseLorentzGen_basisP]
  by_cases hμ : μ = l <;> by_cases hν : ν = l <;> simp [hμ, hν]

/-- Lorentz vector action `{M_{μν}, p_l} = η_{μl} p_ν - η_{νl} p_μ` on momentum coordinates. -/
theorem canonicalBracketAt_phaseLorentzGen_momCoord (n : ℕ) (μ ν l : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (momCoord n l) w =
      minkowskiMetric n μ l * momCoord n ν w - minkowskiMetric n ν l * momCoord n μ w := by
  rw [canonicalBracketAt_momCoord_right, fderiv_phaseLorentzGen_basisX]
  by_cases hμ : μ = l <;> by_cases hν : ν = l <;> simp [hμ, hν]

/-- Lorentz Lie algebra bracket `{M_{μν}, M_{ρσ}}` on canonical phase space. -/
theorem canonicalBracketAt_phaseLorentzGen_phaseLorentzGen
    (n : ℕ) (μ ν ρ σ : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (phaseLorentzGen n ρ σ) w =
      minkowskiMetric n μ ρ * phaseLorentzGen n ν σ w -
      minkowskiMetric n μ σ * phaseLorentzGen n ν ρ w -
      minkowskiMetric n ν ρ * phaseLorentzGen n μ σ w +
      minkowskiMetric n ν σ * phaseLorentzGen n μ ρ w := by
  simp only [canonicalBracketAt_def, fderiv_phaseLorentzGen_basisX, fderiv_phaseLorentzGen_basisP]
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      (((δ μ k * w.2 ν - δ ν k * w.2 μ) * (w.1 ρ * δ σ k - w.1 σ * δ ρ k)) -
       ((w.1 μ * δ ν k - w.1 ν * δ μ k) * (δ ρ k * w.2 σ - δ σ k * w.2 ρ))) =
      (minkowskiSign n k * (δ μ k * δ ρ k)) * (w.1 ν * w.2 σ - w.1 σ * w.2 ν) -
      (minkowskiSign n k * (δ μ k * δ σ k)) * (w.1 ν * w.2 ρ - w.1 ρ * w.2 ν) -
      (minkowskiSign n k * (δ ν k * δ ρ k)) * (w.1 μ * w.2 σ - w.1 σ * w.2 μ) +
      (minkowskiSign n k * (δ ν k * δ σ k)) * (w.1 μ * w.2 ρ - w.1 ρ * w.2 μ) := fun k ↦ by
    dsimp only [δ]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  dsimp only [δ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_minkowskiSign_ite_ite, phaseLorentzGen_def]

/-- Right Leibniz rule for `canonicalBracketAt` at differentiable functions. -/
theorem canonicalBracketAt_leibniz_right {n : ℕ} {F G H : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalBracketAt n F (G * H) w =
      canonicalBracketAt n F G w * H w + G w * canonicalBracketAt n F H w := by
  have hGH : fderiv ℝ (G * H) w = G w • fderiv ℝ H w + H w • fderiv ℝ G w := by
    simpa [Pi.mul_def] using fderiv_mul hG hH
  simp only [canonicalBracketAt_def, hGH, add_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Left Leibniz rule for `canonicalBracketAt` at differentiable functions. -/
theorem canonicalBracketAt_leibniz_left {n : ℕ} {F G H : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    canonicalBracketAt n (F * G) H w =
      F w * canonicalBracketAt n G H w + canonicalBracketAt n F H w * G w := by
  rw [canonicalBracketAt_antisymm n (F * G) H, canonicalBracketAt_leibniz_right hF hG,
    canonicalBracketAt_antisymm n H F, canonicalBracketAt_antisymm n H G]
  ring

private noncomputable def jacobiAssocTerm (n : ℕ) (F G H : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    ℝ :=
  ∑ μ : Fin n, ∑ k : Fin n, minkowskiSign n μ * minkowskiSign n k *
    (fderiv ℝ F w (Pi.single μ 1, 0) * fderiv ℝ G w (Pi.single k 1, 0) *
       fderiv ℝ (fderiv ℝ H) w (0, Pi.single μ 1) (0, Pi.single k 1) -
     fderiv ℝ F w (Pi.single μ 1, 0) * fderiv ℝ G w (0, Pi.single k 1) *
       fderiv ℝ (fderiv ℝ H) w (0, Pi.single μ 1) (Pi.single k 1, 0) -
     fderiv ℝ F w (0, Pi.single μ 1) * fderiv ℝ G w (Pi.single k 1, 0) *
       fderiv ℝ (fderiv ℝ H) w (Pi.single μ 1, 0) (0, Pi.single k 1) +
     fderiv ℝ F w (0, Pi.single μ 1) * fderiv ℝ G w (0, Pi.single k 1) *
       fderiv ℝ (fderiv ℝ H) w (Pi.single μ 1, 0) (Pi.single k 1, 0))

private lemma jacobiAssocTerm_symm {n : ℕ} {F G H : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hH : ContDiffAt ℝ 2 H w) : jacobiAssocTerm n F G H w = jacobiAssocTerm n G F H w := by
  have hsymm := hH.isSymmSndFDerivAt (by norm_num)
  rw [jacobiAssocTerm, jacobiAssocTerm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsymm.eq (0, Pi.single k 1) (0, Pi.single μ 1),
    hsymm.eq (0, Pi.single k 1) (Pi.single μ 1, 0),
    hsymm.eq (Pi.single k 1, 0) (0, Pi.single μ 1),
    hsymm.eq (Pi.single k 1, 0) (Pi.single μ 1, 0)]
  ring

private lemma canonicalBracketAt_iter_eq {n : ℕ} {F G H : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hG : ContDiffAt ℝ 2 G w) (hH : ContDiffAt ℝ 2 H w) :
    canonicalBracketAt n F (canonicalBracketAt n G H) w =
      jacobiAssocTerm n F G H w - jacobiAssocTerm n F H G w := by
  have hdiff : ∀ {Φ : PhaseSpace n → ℝ}, ContDiffAt ℝ 2 Φ w → ∀ u,
      HasFDerivAt (fun y ↦ fderiv ℝ Φ y u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ Φ) w)) w := by
    intro Φ hΦ u
    rcases hΦ.contDiffOn le_rfl (by simp) with ⟨s, hs, hCs⟩
    have hder : ContDiffOn ℝ 1 (fderiv ℝ Φ) (interior s) :=
      (hCs.mono interior_subset).fderiv_of_isOpen isOpen_interior (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt (x := fderiv ℝ Φ w)).comp w
      ((hder.contDiffAt (interior_mem_nhds.mpr hs)).differentiableAt one_ne_zero).hasFDerivAt
  have hsum : canonicalBracketAt n G H = ∑ k ∈ Finset.univ, fun y ↦ minkowskiSign n k *
      (fderiv ℝ G y (Pi.single k 1, 0) * fderiv ℝ H y (0, Pi.single k 1) -
       fderiv ℝ G y (0, Pi.single k 1) * fderiv ℝ H y (Pi.single k 1, 0)) := by
    ext y
    simp [canonicalBracketAt_def]
  have hGH : HasFDerivAt (canonicalBracketAt n G H) (∑ k : Fin n, minkowskiSign n k •
      ((fderiv ℝ G w (Pi.single k 1, 0) •
          ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ H) w)) +
        fderiv ℝ H w (0, Pi.single k 1) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1, 0)).comp (fderiv ℝ (fderiv ℝ G) w))) -
       (fderiv ℝ G w (0, Pi.single k 1) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1, 0)).comp (fderiv ℝ (fderiv ℝ H) w)) +
        fderiv ℝ H w (Pi.single k 1, 0) •
          ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ G) w)))))
      w := by
    rw [hsum]
    refine HasFDerivAt.sum fun k _ ↦ HasFDerivAt.const_mul ?_ (minkowskiSign n k)
    exact ((hdiff hG _).mul (hdiff hH _)).sub ((hdiff hG _).mul (hdiff hH _))
  simp only [canonicalBracketAt_def, hGH.fderiv, sum_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_sub,
    Finset.mul_sum]
  rw [jacobiAssocTerm, jacobiAssocTerm]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Jacobi identity `{F, {G, H}}(w) + {G, {H, F}}(w) + {H, {F, G}}(w) = 0` for `C^2` functions. -/
theorem canonicalBracketAt_jacobi {n : ℕ} {F G H : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hF : ContDiffAt ℝ 2 F w) (hG : ContDiffAt ℝ 2 G w) (hH : ContDiffAt ℝ 2 H w) :
    canonicalBracketAt n F (canonicalBracketAt n G H) w +
      canonicalBracketAt n G (canonicalBracketAt n H F) w +
      canonicalBracketAt n H (canonicalBracketAt n F G) w = 0 := by
  rw [canonicalBracketAt_iter_eq hG hH, canonicalBracketAt_iter_eq hH hF,
    canonicalBracketAt_iter_eq hF hG, jacobiAssocTerm_symm (F := F) (G := G) hH,
    jacobiAssocTerm_symm (F := G) (G := H) hF, jacobiAssocTerm_symm (F := H) (G := F) hG]
  ring

end PointwiseBracket

/-! ### 3. Smooth Canonical Poisson Bracket and Smooth Invariants -/

section SmoothPoissonAlgebra

/-- Canonical extension of a function on an open subset `U ⊆ PhaseSpace n` by `0` outside `U`. -/
noncomputable def phaseExt (n : ℕ) (U : TopologicalSpace.Opens (PhaseSpace n))
    (F : ↥U → ℝ) : PhaseSpace n → ℝ := Function.extend Subtype.val F 0

private lemma phaseExt_coe (n : ℕ) (U : TopologicalSpace.Opens (PhaseSpace n))
    (F : ↥U → ℝ) (w : ↥U) : phaseExt n U F w.1 = F w :=
  Subtype.val_injective.extend_apply F 0 w

private lemma phaseExt_eventuallyEq_of_eq {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n))
    {F : ↥U → ℝ} (g : PhaseSpace n → ℝ) (w : ↥U) (h : ∀ y : ↥U, F y = g y.1) :
    phaseExt n U F =ᶠ[𝓝 w.1] g :=
  Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds w.2) fun y hy ↦
    (phaseExt_coe n U F ⟨y, hy⟩).trans (h ⟨y, hy⟩)

private lemma contDiffAt_phaseExt {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n))
    (F : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) : ContDiffAt ℝ ∞ (phaseExt n U F) w.1 := by
  have hev : writtenInExtChartAt 𝓘(ℝ, PhaseSpace n) 𝓘(ℝ, ℝ) w F =ᶠ[𝓝 w.1] phaseExt n U F := by
    refine Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds w.2) fun y hy ↦ ?_
    have hsymm : (extChartAt 𝓘(ℝ, PhaseSpace n) w).symm y = (⟨y, hy⟩ : ↥U) := by
      change ((OpenPartialHomeomorph.refl (PhaseSpace n)).subtypeRestr ⟨w⟩).symm y = ⟨y, hy⟩
      rw [OpenPartialHomeomorph.subtypeRestr_def,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
      exact (U.openPartialHomeomorphSubtypeCoe ⟨w⟩).left_inv (Set.mem_univ (⟨y, hy⟩ : ↥U))
    change F ((extChartAt 𝓘(ℝ, PhaseSpace n) w).symm y) = phaseExt n U F y
    rw [hsymm, ← phaseExt_coe n U F ⟨y, hy⟩]
  have h1 := (contMDiffAt_iff.mp (F.contMDiff w)).2
  have hchart : (extChartAt 𝓘(ℝ, PhaseSpace n) w) w = w.1 := rfl
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, hchart] at h1
  exact h1.congr_of_eventuallyEq hev.symm

private lemma contDiffOn_canonicalBracketAt_phaseExt {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace n)) (F G : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) :
    ContDiffOn ℝ ∞ (canonicalBracketAt n (phaseExt n U F) (phaseExt n U G)) U := by
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ (phaseExt n U F)) U :=
    (U.isOpen.contDiffOn_iff.mpr fun y hy ↦
      contDiffAt_phaseExt U F ⟨y, hy⟩).fderiv_of_isOpen U.isOpen le_rfl
  have hG : ContDiffOn ℝ ∞ (fderiv ℝ (phaseExt n U G)) U :=
    (U.isOpen.contDiffOn_iff.mpr fun y hy ↦
      contDiffAt_phaseExt U G ⟨y, hy⟩).fderiv_of_isOpen U.isOpen le_rfl
  refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul ?_
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1, 0)).contDiff.comp_contDiffOn hF |>.mul
    ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single k 1)).contDiff.comp_contDiffOn hG)).sub
    ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single k 1)).contDiff.comp_contDiffOn hF |>.mul
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1, 0)).contDiff.comp_contDiffOn hG))

/-- Construct a bundled smooth function on `↥U` from a function on `PhaseSpace n` that is `C^∞`
on the open set `U`. -/
noncomputable def smoothOnOpensMk {n : ℕ} {U : TopologicalSpace.Opens (PhaseSpace n)}
    (f : PhaseSpace n → ℝ) (hf : ContDiffOn ℝ ∞ f U) : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯ :=
  ⟨fun w : ↥U ↦ f w.1, by
    exact contMDiffOn_univ.mp <|
      (contMDiffOn_iff_contDiffOn.mpr hf).comp contMDiff_subtype_val.contMDiffOn fun w _ ↦ w.2⟩

/-- Pointwise evaluation of `smoothOnOpensMk`. -/
@[simp] theorem smoothOnOpensMk_apply {n : ℕ} {U : TopologicalSpace.Opens (PhaseSpace n)}
    (f : PhaseSpace n → ℝ) (hf : ContDiffOn ℝ ∞ f U) (w : ↥U) :
    smoothOnOpensMk f hf w = f w.1 := rfl

/-- Congruence of `smoothOnOpensMk` for functions agreeing on `U`. -/
theorem smoothOnOpensMk_congr {n : ℕ} {U : TopologicalSpace.Opens (PhaseSpace n)}
    {f₁ f₂ : PhaseSpace n → ℝ} {hf₁ : ContDiffOn ℝ ∞ f₁ U} {hf₂ : ContDiffOn ℝ ∞ f₂ U}
    (h : ∀ w ∈ U, f₁ w = f₂ w) : smoothOnOpensMk f₁ hf₁ = smoothOnOpensMk f₂ hf₂ := by
  ext w
  exact h w.1 w.2

private lemma canonicalBracketAt_phaseExt_add_right {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace n))
    (F G₁ G₂ : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) :
    canonicalBracketAt n (phaseExt n U F) (phaseExt n U (G₁ + G₂)) w.1 =
      canonicalBracketAt n (phaseExt n U F) (phaseExt n U G₁) w.1 +
      canonicalBracketAt n (phaseExt n U F) (phaseExt n U G₂) w.1 := by
  have hev : phaseExt n U (G₁ + G₂) =ᶠ[𝓝 w.1] phaseExt n U G₁ + phaseExt n U G₂ :=
    phaseExt_eventuallyEq_of_eq U (phaseExt n U G₁ + phaseExt n U G₂) w fun y ↦ by
      simp [phaseExt_coe]
  have hd := fderiv_add ((contDiffAt_phaseExt U G₁ w).differentiableAt (by simp))
    ((contDiffAt_phaseExt U G₂ w).differentiableAt (by simp))
  simp only [canonicalBracketAt_def, hev.fderiv_eq, hd, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma canonicalBracketAt_phaseExt_smul_right {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace n))
    (c : ℝ) (F G : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) :
    canonicalBracketAt n (phaseExt n U F) (phaseExt n U (c • G)) w.1 =
      c * canonicalBracketAt n (phaseExt n U F) (phaseExt n U G) w.1 := by
  have hev : phaseExt n U (c • G) =ᶠ[𝓝 w.1] c • phaseExt n U G :=
    phaseExt_eventuallyEq_of_eq U (c • phaseExt n U G) w fun y ↦ by simp [phaseExt_coe]
  have hd := fderiv_const_smul ((contDiffAt_phaseExt U G w).differentiableAt (by simp)) c
  simp only [canonicalBracketAt_def, hev.fderiv_eq, hd, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Canonical Minkowski-sign Poisson bracket on smooth functions `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯`
over an open subset `U : TopologicalSpace.Opens (PhaseSpace n)`. -/
noncomputable def canonicalPoissonBracket (n : ℕ) (U : TopologicalSpace.Opens (PhaseSpace n)) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯ where
  toFun F :=
    { toFun := fun G ↦ smoothOnOpensMk (canonicalBracketAt n (phaseExt n U F) (phaseExt n U G))
        (by exact contDiffOn_canonicalBracketAt_phaseExt U F G)
      map_add' := fun G₁ G₂ ↦ by
        ext w
        exact canonicalBracketAt_phaseExt_add_right U F G₁ G₂ w
      map_smul' := fun c G ↦ by
        ext w
        exact canonicalBracketAt_phaseExt_smul_right U c F G w }
  map_add' F₁ F₂ := by
    ext G w
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smoothOnOpensMk_apply, ContMDiffMap.coe_add, Pi.add_apply]
    rw [canonicalBracketAt_antisymm, canonicalBracketAt_phaseExt_add_right,
      canonicalBracketAt_antisymm n _ (phaseExt n U F₁),
      canonicalBracketAt_antisymm n _ (phaseExt n U F₂)]
    ring
  map_smul' c F := by
    ext G w
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalBracketAt_antisymm, canonicalBracketAt_phaseExt_smul_right,
      canonicalBracketAt_antisymm n _ (phaseExt n U F)]
    ring

/-- Pointwise evaluation of `canonicalPoissonBracket n U F G`. -/
@[simp] theorem canonicalPoissonBracket_apply (n : ℕ) (U : TopologicalSpace.Opens (PhaseSpace n))
    (F G : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) :
    canonicalPoissonBracket n U F G w =
      canonicalBracketAt n (phaseExt n U F) (phaseExt n U G) w.1 := rfl

/-- Evaluation of `canonicalPoissonBracket n U F G` whenever `F` and `G` agree on `U` with ambient
functions `f, g : PhaseSpace n → ℝ`. -/
theorem canonicalPoissonBracket_eq_of_eqOn {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n))
    {F G : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯} (f g : PhaseSpace n → ℝ)
    (hf : ∀ w : ↥U, F w = f w.1) (hg : ∀ w : ↥U, G w = g w.1) (w : ↥U) :
    canonicalPoissonBracket n U F G w = canonicalBracketAt n f g w.1 := by
  rw [canonicalPoissonBracket_apply]
  exact canonicalBracketAt_congr_of_eventuallyEq
    (phaseExt_eventuallyEq_of_eq U f w hf) (phaseExt_eventuallyEq_of_eq U g w hg)

/-- `canonicalPoissonBracket n U` is a Poisson bracket on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯`. -/
theorem isPoissonBracket_canonicalPoissonBracket (n : ℕ)
    (U : TopologicalSpace.Opens (PhaseSpace n)) :
    (canonicalPoissonBracket n U).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun F ↦ ?_, fun F G H ↦ ?_, fun F G H ↦ ?_⟩
  · ext w
    simp
  · ext w
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      canonicalPoissonBracket_apply]
    rw [canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl
        (phaseExt_eventuallyEq_of_eq U _ w fun y ↦ canonicalPoissonBracket_apply n U G H y),
      canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl
        (phaseExt_eventuallyEq_of_eq U _ w fun y ↦ canonicalPoissonBracket_apply n U H F y),
      canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl
        (phaseExt_eventuallyEq_of_eq U _ w fun y ↦ canonicalPoissonBracket_apply n U F G y)]
    exact canonicalBracketAt_jacobi ((contDiffAt_phaseExt U F w).of_le (by simp))
      ((contDiffAt_phaseExt U G w).of_le (by simp)) ((contDiffAt_phaseExt U H w).of_le (by simp))
  · ext w
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_add, Pi.add_apply,
      canonicalPoissonBracket_apply]
    rw [canonicalBracketAt_congr_of_eventuallyEq Filter.EventuallyEq.rfl
        (phaseExt_eventuallyEq_of_eq U (phaseExt n U G * phaseExt n U H) w fun y ↦ by
          simp [phaseExt_coe]),
      canonicalBracketAt_leibniz_right
        ((contDiffAt_phaseExt U G w).differentiableAt (by simp))
        ((contDiffAt_phaseExt U H w).differentiableAt (by simp)),
      phaseExt_coe, phaseExt_coe]

/-- Smoothness of `posCoord n μ` on `PhaseSpace n`. -/
theorem contDiff_posCoord (n : ℕ) (μ : Fin n) : ContDiff ℝ ∞ (posCoord n μ) :=
  (clmPosCoord n μ).contDiff

/-- Smoothness of `momCoord n μ` on `PhaseSpace n`. -/
theorem contDiff_momCoord (n : ℕ) (μ : Fin n) : ContDiff ℝ ∞ (momCoord n μ) :=
  (clmMomCoord n μ).contDiff

/-- Smoothness of `posSq n` on `PhaseSpace n`. -/
theorem contDiff_posSq (n : ℕ) : ContDiff ℝ ∞ (posSq n) := by
  rw [show posSq n = fun w ↦ ∑ μ : Fin n, minkowskiSign n μ * posCoord n μ w * posCoord n μ w
    from funext (posSq_apply n)]
  exact ContDiff.sum fun μ _ ↦
    ((contDiff_const.mul (contDiff_posCoord n μ)).mul (contDiff_posCoord n μ))

/-- Smoothness of `momSq n` on `PhaseSpace n`. -/
theorem contDiff_momSq (n : ℕ) : ContDiff ℝ ∞ (momSq n) := by
  rw [show momSq n = fun w ↦ ∑ μ : Fin n, minkowskiSign n μ * momCoord n μ w * momCoord n μ w
    from funext (momSq_apply n)]
  exact ContDiff.sum fun μ _ ↦
    ((contDiff_const.mul (contDiff_momCoord n μ)).mul (contDiff_momCoord n μ))

/-- Smoothness of `posMomInner n` on `PhaseSpace n`. -/
theorem contDiff_posMomInner (n : ℕ) : ContDiff ℝ ∞ (posMomInner n) := by
  rw [show posMomInner n = fun w ↦ ∑ μ : Fin n, minkowskiSign n μ * posCoord n μ w * momCoord n μ w
    from funext (posMomInner_apply n)]
  exact ContDiff.sum fun μ _ ↦
    ((contDiff_const.mul (contDiff_posCoord n μ)).mul (contDiff_momCoord n μ))

/-- Smoothness of `ypZ n α β` on `PhaseSpace n`. -/
theorem contDiff_ypZ (n : ℕ) (α β : ℝ) : ContDiff ℝ ∞ (ypZ n α β) :=
  contDiff_const.mul (contDiff_posMomInner n)

/-- Smoothness of `phaseLorentzGen n μ ν` on `PhaseSpace n`. -/
theorem contDiff_phaseLorentzGen (n : ℕ) (μ ν : Fin n) : ContDiff ℝ ∞ (phaseLorentzGen n μ ν) :=
  ((contDiff_posCoord n μ).mul (contDiff_momCoord n ν)).sub
    ((contDiff_posCoord n ν).mul (contDiff_momCoord n μ))

/-- Smooth Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` on `↥U`. -/
noncomputable def phaseLorentzGenSmooth (n : ℕ) (U : TopologicalSpace.Opens (PhaseSpace n))
    (μ ν : Fin n) : C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯ :=
  smoothOnOpensMk (phaseLorentzGen n μ ν) (by exact (contDiff_phaseLorentzGen n μ ν).contDiffOn)

/-- Pointwise evaluation of `phaseLorentzGenSmooth`. -/
@[simp] theorem phaseLorentzGenSmooth_apply (n : ℕ)
    (U : TopologicalSpace.Opens (PhaseSpace n)) (μ ν : Fin n) (w : ↥U) :
    phaseLorentzGenSmooth n U μ ν w = phaseLorentzGen n μ ν w.1 := rfl

end SmoothPoissonAlgebra

end Papers.arxiv_2307_09828
