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

public import Papers.arxiv_2307_09828.CanonicalPhaseSpace

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial Ansatz and PDE Reduction for Yang-Poisson Realizations

Formalization of the radial ansatz `xHat_μ(x, p) = f(p², z) x_μ`, `pHat_μ(x, p) = g(x², z) p_μ`,
`h = f(p², z) g(x², z)` with `z = α β (x · p)` on canonical relativistic phase space, Lorentz
invariance of the radial invariants, and both the necessity derivation and sufficiency reduction
of the Yang-Poisson bracket relations to the functional PDE `φ₁(z) φ₂(z) + φ₁(z) + φ₂(z) = z²`.

## Main declarations

- `xHatAnsatz`, `pHatAnsatz`: radial position and momentum ansatz maps on `PhaseSpace n`.
- `canonicalBracketAt_phaseLorentzGen_posSq`, `canonicalBracketAt_phaseLorentzGen_momSq`,
  `canonicalBracketAt_phaseLorentzGen_ypZ`: Lorentz invariance of `x²`, `p²`, and `z`.
- `canonicalBracketAt_phaseLorentzGen_xHatAnsatz`,
  `canonicalBracketAt_phaseLorentzGen_pHatAnsatz`,
  `canonicalBracketAt_phaseLorentzGen_mulAnsatz`: Lorentz vector and scalar identities for radial
  ansatz generators.
- `canonicalBracketAt_xHatAnsatz_xHatAnsatz`, `canonicalBracketAt_pHatAnsatz_pHatAnsatz`,
  `pdeMixedRemainder`, `canonicalBracketAt_xHatAnsatz_pHatAnsatz`: exact bracket reduction formulas
  for `{xHat_μ, xHat_ν}`, `{pHat_μ, pHat_ν}`, and `{xHat_μ, pHat_ν}`.
- `contDiffOn_sqrt_mom`, `contDiffOn_sqrt_pos`, `isYangPoissonRealization_of_pdeSolution`,
  `isYangPoissonRealization_congr`: general PDE reduction theorem producing smooth Yang-Poisson
  realizations on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯`.
- `hasDerivAt_f_sq_add_of_bracket_xHatAnsatz`, `hasDerivAt_g_sq_add_of_bracket_pHatAnsatz`,
  `eq_sqrt_one_sub_sq_add_of_hasDerivAt`, `pdeMixedRemainder_sqrt_eq_zero_iff`: necessity PDE
  reductions showing how `{xHat_μ, xHat_ν} = β² M_{μν}`, `{pHat_μ, pHat_ν} = α² M_{μν}`, and
  `{xHat_μ, pHat_ν} = η_{μν} h` yield eqs. (10)-(11).

## Source correspondence

From `main.tex` (Section 2, eqs. (8)-(11)):
- Radial ansatz: `xHatAnsatz`, `pHatAnsatz`.
- PDE reduction and functional equation `φ₁ φ₂ + φ₁ + φ₂ = z²`:
  `canonicalBracketAt_xHatAnsatz_xHatAnsatz`, `canonicalBracketAt_pHatAnsatz_pHatAnsatz`,
  `canonicalBracketAt_xHatAnsatz_pHatAnsatz`, `isYangPoissonRealization_of_pdeSolution`,
  `hasDerivAt_f_sq_add_of_bracket_xHatAnsatz`, `hasDerivAt_g_sq_add_of_bracket_pHatAnsatz`,
  `eq_sqrt_one_sub_sq_add_of_hasDerivAt`, `pdeMixedRemainder_sqrt_eq_zero_iff`.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

namespace Papers.arxiv_2307_09828

/-! ### 1. Basis Derivatives and Radial Ansatz Definitions -/

section RadialAnsatz

/-- Radial position ansatz `xHat_μ(x, p) = f(p², z) x_μ` with `z = α β (x · p)`. -/
def xHatAnsatz (n : ℕ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  f (momSq n w) (ypZ n α β w) * w.1 μ

/-- Definitional unfolding of `xHatAnsatz`. -/
@[simp, grind =] theorem xHatAnsatz_def (n : ℕ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (μ : Fin n)
    (w : PhaseSpace n) : xHatAnsatz n α β f μ w = f (momSq n w) (ypZ n α β w) * w.1 μ := rfl

/-- Radial momentum ansatz `pHat_μ(x, p) = g(x², z) p_μ` with `z = α β (x · p)`. -/
def pHatAnsatz (n : ℕ) (α β : ℝ) (g : ℝ → ℝ → ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  g (posSq n w) (ypZ n α β w) * w.2 μ

/-- Definitional unfolding of `pHatAnsatz`. -/
@[simp, grind =] theorem pHatAnsatz_def (n : ℕ) (α β : ℝ) (g : ℝ → ℝ → ℝ) (μ : Fin n)
    (w : PhaseSpace n) : pHatAnsatz n α β g μ w = g (posSq n w) (ypZ n α β w) * w.2 μ := rfl

private lemma minkowskiInner_single_left {n : ℕ} (k : Fin n) (y : Fin n → ℝ) :
    minkowskiInner n (Pi.single k 1) y = minkowskiSign n k * y k := by
  rw [minkowskiInner_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma minkowskiInner_single_right {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    minkowskiInner n x (Pi.single k 1) = minkowskiSign n k * x k := by
  rw [minkowskiInner_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma diff_posCoord {n : ℕ} (μ : Fin n) (w : PhaseSpace n) :
    DifferentiableAt ℝ (posCoord n μ) w :=
  (contDiff_posCoord n μ).contDiffAt.differentiableAt (by simp)

private lemma diff_momCoord {n : ℕ} (μ : Fin n) (w : PhaseSpace n) :
    DifferentiableAt ℝ (momCoord n μ) w :=
  (contDiff_momCoord n μ).contDiffAt.differentiableAt (by simp)

/-- Differentiability of `posSq n` at every phase-space point. -/
theorem diff_posSq (n : ℕ) (w : PhaseSpace n) : DifferentiableAt ℝ (posSq n) w :=
  (contDiff_posSq n).contDiffAt.differentiableAt (by simp)

/-- Differentiability of `momSq n` at every phase-space point. -/
theorem diff_momSq (n : ℕ) (w : PhaseSpace n) : DifferentiableAt ℝ (momSq n) w :=
  (contDiff_momSq n).contDiffAt.differentiableAt (by simp)

/-- Differentiability of `ypZ n α β` at every phase-space point. -/
theorem diff_ypZ (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    DifferentiableAt ℝ (ypZ n α β) w :=
  (contDiff_ypZ n α β).contDiffAt.differentiableAt (by simp)

private lemma fderiv_minkowskiQuad_clm {n : ℕ}
    (u v : PhaseSpace n →L[ℝ] (Fin n → ℝ)) (w z : PhaseSpace n) :
    fderiv ℝ (fun w' ↦ minkowskiInner n (u w') (v w')) w z =
      minkowskiInner n (u z) (v w) + minkowskiInner n (u w) (v z) := by
  have hd : HasFDerivAt (fun w' ↦ minkowskiInner n (u w') (v w'))
      (∑ μ : Fin n, minkowskiSign n μ •
        ((u w μ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp v)) +
         (v w μ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp u))))
      w :=
    (HasFDerivAt.sum fun μ (_ : μ ∈ Finset.univ) ↦
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp u).hasFDerivAt
          (x := w)).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp v).hasFDerivAt
          (x := w))).const_mul (minkowskiSign n μ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w' ↦ by
        simp only [minkowskiInner_apply, Finset.sum_apply, Pi.mul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        ring)
  rw [hd.fderiv]
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, minkowskiInner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private lemma fderiv_posSq_eval (n : ℕ) (w z : PhaseSpace n) :
    fderiv ℝ (posSq n) w z = minkowskiInner n z.1 w.1 + minkowskiInner n w.1 z.1 :=
  fderiv_minkowskiQuad_clm (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) w z

private lemma fderiv_momSq_eval (n : ℕ) (w z : PhaseSpace n) :
    fderiv ℝ (momSq n) w z = minkowskiInner n z.2 w.2 + minkowskiInner n w.2 z.2 :=
  fderiv_minkowskiQuad_clm (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) w z

private lemma fderiv_posMomInner_eval (n : ℕ) (w z : PhaseSpace n) :
    fderiv ℝ (posMomInner n) w z = minkowskiInner n z.1 w.2 + minkowskiInner n w.1 z.2 :=
  fderiv_minkowskiQuad_clm (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) w z

/-- Position directional derivative `∂(x²) / ∂x_k = 2 η_k x_k`. -/
theorem fderiv_posSq_basisX (n : ℕ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (posSq n) w (Pi.single k 1, 0) = 2 * minkowskiSign n k * w.1 k := by
  rw [fderiv_posSq_eval, minkowskiInner_single_left, minkowskiInner_single_right]
  ring

/-- Momentum directional derivative `∂(x²) / ∂p_k = 0`. -/
theorem fderiv_posSq_basisP (n : ℕ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (posSq n) w (0, Pi.single k 1) = 0 := by
  rw [fderiv_posSq_eval]
  simp

/-- Position directional derivative `∂(p²) / ∂x_k = 0`. -/
theorem fderiv_momSq_basisX (n : ℕ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (momSq n) w (Pi.single k 1, 0) = 0 := by
  rw [fderiv_momSq_eval]
  simp

/-- Momentum directional derivative `∂(p²) / ∂p_k = 2 η_k p_k`. -/
theorem fderiv_momSq_basisP (n : ℕ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (momSq n) w (0, Pi.single k 1) = 2 * minkowskiSign n k * w.2 k := by
  rw [fderiv_momSq_eval, minkowskiInner_single_left, minkowskiInner_single_right]
  ring

/-- Position directional derivative `∂z / ∂x_k = α β η_k p_k`. -/
theorem fderiv_ypZ_basisX (n : ℕ) (α β : ℝ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (ypZ n α β) w (Pi.single k 1, 0) = α * β * minkowskiSign n k * w.2 k := by
  rw [show ypZ n α β = (α * β) • posMomInner n from rfl,
    fderiv_const_smul ((contDiff_posMomInner n).contDiffAt.differentiableAt (by simp)),
    smul_apply, smul_eq_mul, fderiv_posMomInner_eval, minkowskiInner_single_left]
  simp only [minkowskiInner_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-- Momentum directional derivative `∂z / ∂p_k = α β η_k x_k`. -/
theorem fderiv_ypZ_basisP (n : ℕ) (α β : ℝ) (k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (ypZ n α β) w (0, Pi.single k 1) = α * β * minkowskiSign n k * w.1 k := by
  rw [show ypZ n α β = (α * β) • posMomInner n from rfl,
    fderiv_const_smul ((contDiff_posMomInner n).contDiffAt.differentiableAt (by simp)),
    smul_apply, smul_eq_mul, fderiv_posMomInner_eval, minkowskiInner_single_right]
  simp only [minkowskiInner_apply, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add]
  ring

private lemma fderiv_phaseLorentzGen_basisX' (n : ℕ) (μ ν k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (phaseLorentzGen n μ ν) w (Pi.single k 1, 0) =
      (if μ = k then 1 else 0) * w.2 ν - (if ν = k then 1 else 0) * w.2 μ := by
  have h := (((clmPosCoord n μ).hasFDerivAt (x := w)).mul (clmMomCoord n ν).hasFDerivAt).sub
    ((clmPosCoord n ν).hasFDerivAt.mul (clmMomCoord n μ).hasFDerivAt)
  rw [show phaseLorentzGen n μ ν =
      ⇑(clmPosCoord n μ) * ⇑(clmMomCoord n ν) - ⇑(clmPosCoord n ν) * ⇑(clmMomCoord n μ) from rfl,
    h.fderiv]
  simp [clmPosCoord_apply, clmMomCoord_apply, Pi.single_apply]

private lemma fderiv_phaseLorentzGen_basisP' (n : ℕ) (μ ν k : Fin n) (w : PhaseSpace n) :
    fderiv ℝ (phaseLorentzGen n μ ν) w (0, Pi.single k 1) =
      w.1 μ * (if ν = k then 1 else 0) - w.1 ν * (if μ = k then 1 else 0) := by
  have h := (((clmPosCoord n μ).hasFDerivAt (x := w)).mul (clmMomCoord n ν).hasFDerivAt).sub
    ((clmPosCoord n ν).hasFDerivAt.mul (clmMomCoord n μ).hasFDerivAt)
  rw [show phaseLorentzGen n μ ν =
      ⇑(clmPosCoord n μ) * ⇑(clmMomCoord n ν) - ⇑(clmPosCoord n ν) * ⇑(clmMomCoord n μ) from rfl,
    h.fderiv]
  simp [clmPosCoord_apply, clmMomCoord_apply, Pi.single_apply]

private lemma sum_ite_eq_mul {n : ℕ} (a : Fin n) (g : Fin n → ℝ) :
    (∑ k : Fin n, (if a = k then (1 : ℝ) else 0) * g k) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Lorentz invariance `{M_{μν}, x²} = 0` of `posSq`. -/
theorem canonicalBracketAt_phaseLorentzGen_posSq (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (posSq n) w = 0 := by
  simp only [canonicalBracketAt_def, fderiv_phaseLorentzGen_basisP', fderiv_posSq_basisX,
    fderiv_posSq_basisP, mul_zero, zero_sub, mul_neg]
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, -(minkowskiSign n k * ((w.1 μ * δ ν k - w.1 ν * δ μ k) *
      (2 * minkowskiSign n k * w.1 k))) =
      δ μ k * (2 * (minkowskiSign n k * minkowskiSign n k) * w.1 ν * w.1 k) -
      δ ν k * (2 * (minkowskiSign n k * minkowskiSign n k) * w.1 μ * w.1 k) := fun k ↦ by
    dsimp only [δ]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  dsimp only [δ]
  simp only [minkowskiSign_mul_self, Finset.sum_sub_distrib, sum_ite_eq_mul]
  ring

/-- Lorentz invariance `{M_{μν}, p²} = 0` of `momSq`. -/
theorem canonicalBracketAt_phaseLorentzGen_momSq (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (momSq n) w = 0 := by
  simp only [canonicalBracketAt_def, fderiv_phaseLorentzGen_basisX', fderiv_momSq_basisX,
    fderiv_momSq_basisP, mul_zero, sub_zero]
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k * ((δ μ k * w.2 ν - δ ν k * w.2 μ) *
      (2 * minkowskiSign n k * w.2 k)) =
      δ μ k * (2 * (minkowskiSign n k * minkowskiSign n k) * w.2 ν * w.2 k) -
      δ ν k * (2 * (minkowskiSign n k * minkowskiSign n k) * w.2 μ * w.2 k) := fun k ↦ by
    dsimp only [δ]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  dsimp only [δ]
  simp only [minkowskiSign_mul_self, Finset.sum_sub_distrib, sum_ite_eq_mul]
  ring

/-- Lorentz invariance `{M_{μν}, z} = 0` of `ypZ`. -/
theorem canonicalBracketAt_phaseLorentzGen_ypZ (n : ℕ) (α β : ℝ) (μ ν : Fin n)
    (w : PhaseSpace n) : canonicalBracketAt n (phaseLorentzGen n μ ν) (ypZ n α β) w = 0 := by
  simp only [canonicalBracketAt_def, fderiv_phaseLorentzGen_basisX', fderiv_phaseLorentzGen_basisP',
    fderiv_ypZ_basisX, fderiv_ypZ_basisP]
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      ((δ μ k * w.2 ν - δ ν k * w.2 μ) * (α * β * minkowskiSign n k * w.1 k) -
       (w.1 μ * δ ν k - w.1 ν * δ μ k) * (α * β * minkowskiSign n k * w.2 k)) =
      α * β * (minkowskiSign n k * minkowskiSign n k) *
        (δ μ k * (w.2 ν * w.1 k + w.1 ν * w.2 k) -
         δ ν k * (w.2 μ * w.1 k + w.1 μ * w.2 k)) := fun k ↦ by
    dsimp only [δ]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  dsimp only [δ]
  simp only [minkowskiSign_mul_self, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_ite_eq_mul]
  ring

private lemma clm_prod_eval (df : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    df (a, b) = a * df (1, 0) + b * df (0, 1) := by
  have hab : (a, b) = a • (1, (0 : ℝ)) + b • ((0 : ℝ), 1) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma fderiv_comp_radial {n : ℕ} {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ →L[ℝ] ℝ}
    {u v : PhaseSpace n → ℝ} {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (u w, v w))
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) (z : PhaseSpace n) :
    fderiv ℝ (fun w' ↦ f (u w') (v w')) w z =
      fderiv ℝ u w z * df (1, 0) + fderiv ℝ v w z * df (0, 1) := by
  change fderiv ℝ (Function.uncurry f ∘ fun x ↦ (u x, v x)) w z = _
  rw [(hf.comp w (hu.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, clm_prod_eval]

private lemma fderiv_radial_comp_mul {n : ℕ} {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ →L[ℝ] ℝ}
    {u v : PhaseSpace n → ℝ} (L : PhaseSpace n →L[ℝ] ℝ) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (u w, v w))
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) (z : PhaseSpace n) :
    fderiv ℝ (fun w' ↦ f (u w') (v w') * L w') w z = f (u w) (v w) * L z +
        L w * (fderiv ℝ u w z * df (1, 0) + fderiv ℝ v w z * df (0, 1)) := by
  have hd : HasFDerivAt (fun w' ↦ f (u w') (v w'))
      (df.comp ((fderiv ℝ u w).prod (fderiv ℝ v w))) w := by
    change HasFDerivAt (Function.uncurry f ∘ fun x ↦ (u x, v x)) _ w
    exact hf.comp w (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  rw [show (fun w' ↦ f (u w') (v w') * L w') = (fun w' ↦ f (u w') (v w')) * ⇑L from rfl,
    (hd.mul L.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul]
  rw [clm_prod_eval]

private lemma fderiv_xHatAnsatz_eval {n : ℕ} {α β : ℝ} {f : ℝ → ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w)) (z : PhaseSpace n) :
    fderiv ℝ (xHatAnsatz n α β f μ) w z = f (momSq n w) (ypZ n α β w) * z.1 μ +
      w.1 μ * (fderiv ℝ (momSq n) w z * df (1, 0) + fderiv ℝ (ypZ n α β) w z * df (0, 1)) :=
  fderiv_radial_comp_mul (clmPosCoord n μ) hf (diff_momSq n w) (diff_ypZ n α β w) z

private lemma fderiv_pHatAnsatz_eval {n : ℕ} {α β : ℝ} {g : ℝ → ℝ → ℝ}
    {dg : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) (z : PhaseSpace n) :
    fderiv ℝ (pHatAnsatz n α β g μ) w z = g (posSq n w) (ypZ n α β w) * z.2 μ +
      w.2 μ * (fderiv ℝ (posSq n) w z * dg (1, 0) + fderiv ℝ (ypZ n α β) w z * dg (0, 1)) :=
  fderiv_radial_comp_mul (clmMomCoord n μ) hg (diff_posSq n w) (diff_ypZ n α β w) z

private lemma canonicalBracketAt_phaseLorentzGen_chain {n : ℕ} {u v : PhaseSpace n → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} (μ ν : Fin n) {w : PhaseSpace n} {f : ℝ → ℝ → ℝ}
    (hf : HasFDerivAt (Function.uncurry f) df (u w, v w))
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w)
    (hMu : canonicalBracketAt n (phaseLorentzGen n μ ν) u w = 0)
    (hMv : canonicalBracketAt n (phaseLorentzGen n μ ν) v w = 0) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (fun w' ↦ f (u w') (v w')) w = 0 := by
  simp only [canonicalBracketAt_def, fderiv_comp_radial hf hu hv] at hMu hMv ⊢
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      (fderiv ℝ (phaseLorentzGen n μ ν) w (Pi.single k 1, 0) *
         (fderiv ℝ u w (0, Pi.single k 1) * df (1, 0) +
          fderiv ℝ v w (0, Pi.single k 1) * df (0, 1)) -
       fderiv ℝ (phaseLorentzGen n μ ν) w (0, Pi.single k 1) *
         (fderiv ℝ u w (Pi.single k 1, 0) * df (1, 0) +
          fderiv ℝ v w (Pi.single k 1, 0) * df (0, 1))) =
      df (1, 0) * (minkowskiSign n k *
        (fderiv ℝ (phaseLorentzGen n μ ν) w (Pi.single k 1, 0) * fderiv ℝ u w (0, Pi.single k 1) -
         fderiv ℝ (phaseLorentzGen n μ ν) w (0, Pi.single k 1) * fderiv ℝ u w (Pi.single k 1, 0))) +
      df (0, 1) * (minkowskiSign n k *
        (fderiv ℝ (phaseLorentzGen n μ ν) w (Pi.single k 1, 0) * fderiv ℝ v w (0, Pi.single k 1) -
         fderiv ℝ (phaseLorentzGen n μ ν) w (0, Pi.single k 1) *
           fderiv ℝ v w (Pi.single k 1, 0))) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hMu, hMv, mul_zero, add_zero]

/-- Lorentz vector action `{M_{μν}, xHat_l} = η_{μl} xHat_ν - η_{νl} xHat_μ` for any
differentiable radial ansatz `xHat_l(x, p) = f(p², z) x_l`. -/
theorem canonicalBracketAt_phaseLorentzGen_xHatAnsatz {n : ℕ} {α β : ℝ} {f : ℝ → ℝ → ℝ}
    (μ ν l : Fin n) {w : PhaseSpace n}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (momSq n w, ypZ n α β w)) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (xHatAnsatz n α β f l) w =
      minkowskiMetric n μ l * xHatAnsatz n α β f ν w -
      minkowskiMetric n ν l * xHatAnsatz n α β f μ w := by
  have hcomp : DifferentiableAt ℝ (fun w' ↦ f (momSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry f ∘ fun x ↦ (momSq n x, ypZ n α β x)) w
    exact hf.comp w ((diff_momSq n w).prodMk (diff_ypZ n α β w))
  rw [show xHatAnsatz n α β f l =
      (fun w' ↦ f (momSq n w') (ypZ n α β w')) * posCoord n l from rfl,
    canonicalBracketAt_leibniz_right hcomp (diff_posCoord l w),
    canonicalBracketAt_phaseLorentzGen_chain μ ν hf.hasFDerivAt (diff_momSq n w) (diff_ypZ n α β w)
      (canonicalBracketAt_phaseLorentzGen_momSq n μ ν w)
      (canonicalBracketAt_phaseLorentzGen_ypZ n α β μ ν w),
    zero_mul, zero_add, canonicalBracketAt_phaseLorentzGen_posCoord]
  simp only [posCoord_def, xHatAnsatz_def]
  ring

/-- Lorentz vector action `{M_{μν}, pHat_l} = η_{μl} pHat_ν - η_{νl} pHat_μ` for any
differentiable radial ansatz `pHat_l(x, p) = g(x², z) p_l`. -/
theorem canonicalBracketAt_phaseLorentzGen_pHatAnsatz {n : ℕ} {α β : ℝ} {g : ℝ → ℝ → ℝ}
    (μ ν l : Fin n) {w : PhaseSpace n}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n (phaseLorentzGen n μ ν) (pHatAnsatz n α β g l) w =
      minkowskiMetric n μ l * pHatAnsatz n α β g ν w -
      minkowskiMetric n ν l * pHatAnsatz n α β g μ w := by
  have hcomp : DifferentiableAt ℝ (fun w' ↦ g (posSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry g ∘ fun x ↦ (posSq n x, ypZ n α β x)) w
    exact hg.comp w ((diff_posSq n w).prodMk (diff_ypZ n α β w))
  rw [show pHatAnsatz n α β g l =
      (fun w' ↦ g (posSq n w') (ypZ n α β w')) * momCoord n l from rfl,
    canonicalBracketAt_leibniz_right hcomp (diff_momCoord l w),
    canonicalBracketAt_phaseLorentzGen_chain μ ν hg.hasFDerivAt (diff_posSq n w) (diff_ypZ n α β w)
      (canonicalBracketAt_phaseLorentzGen_posSq n μ ν w)
      (canonicalBracketAt_phaseLorentzGen_ypZ n α β μ ν w),
    zero_mul, zero_add, canonicalBracketAt_phaseLorentzGen_momCoord]
  simp only [momCoord_def, pHatAnsatz_def]
  ring

/-- Lorentz invariance `{M_{μν}, f(p², z) g(x², z)} = 0` for any differentiable `f, g`. -/
theorem canonicalBracketAt_phaseLorentzGen_mulAnsatz {n : ℕ} {α β : ℝ} {f g : ℝ → ℝ → ℝ}
    (μ ν : Fin n) {w : PhaseSpace n}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (momSq n w, ypZ n α β w))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n (phaseLorentzGen n μ ν)
      (fun w' ↦ f (momSq n w') (ypZ n α β w') * g (posSq n w') (ypZ n α β w')) w = 0 := by
  have hF : DifferentiableAt ℝ (fun w' ↦ f (momSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry f ∘ fun x ↦ (momSq n x, ypZ n α β x)) w
    exact hf.comp w ((diff_momSq n w).prodMk (diff_ypZ n α β w))
  have hG : DifferentiableAt ℝ (fun w' ↦ g (posSq n w') (ypZ n α β w')) w := by
    change DifferentiableAt ℝ (Function.uncurry g ∘ fun x ↦ (posSq n x, ypZ n α β x)) w
    exact hg.comp w ((diff_posSq n w).prodMk (diff_ypZ n α β w))
  change canonicalBracketAt n (phaseLorentzGen n μ ν)
    ((fun w' ↦ f (momSq n w') (ypZ n α β w')) * (fun w' ↦ g (posSq n w') (ypZ n α β w'))) w = 0
  rw [canonicalBracketAt_leibniz_right hF hG,
    canonicalBracketAt_phaseLorentzGen_chain μ ν hf.hasFDerivAt (diff_momSq n w) (diff_ypZ n α β w)
      (canonicalBracketAt_phaseLorentzGen_momSq n μ ν w)
      (canonicalBracketAt_phaseLorentzGen_ypZ n α β μ ν w),
    canonicalBracketAt_phaseLorentzGen_chain μ ν hg.hasFDerivAt (diff_posSq n w) (diff_ypZ n α β w)
      (canonicalBracketAt_phaseLorentzGen_posSq n μ ν w)
      (canonicalBracketAt_phaseLorentzGen_ypZ n α β μ ν w),
    zero_mul, mul_zero, add_zero]

end RadialAnsatz

/-! ### 2. PDE Reduction Formulas and Smooth Realization Theorem -/

section PDEReduction

/-- Exact PDE reduction formula for `{xHat_μ, xHat_ν}` under the radial ansatz. -/
theorem canonicalBracketAt_xHatAnsatz_xHatAnsatz {n : ℕ} {α β : ℝ} {f : ℝ → ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} (μ ν : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w)) :
    canonicalBracketAt n (xHatAnsatz n α β f μ) (xHatAnsatz n α β f ν) w =
      (-2 * f (momSq n w) (ypZ n α β w) * df (1, 0)) * phaseLorentzGen n μ ν w := by
  simp only [canonicalBracketAt_def, fderiv_xHatAnsatz_eval _ hf, fderiv_momSq_basisX,
    fderiv_momSq_basisP, fderiv_ypZ_basisX, fderiv_ypZ_basisP, Pi.single_apply, Pi.zero_apply]
  set f₀ := f (momSq n w) (ypZ n α β w)
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      ((f₀ * δ μ k + w.1 μ * (0 * df (1, 0) + α * β * minkowskiSign n k * w.2 k * df (0, 1))) *
         (f₀ * 0 + w.1 ν * (2 * minkowskiSign n k * w.2 k * df (1, 0) +
           α * β * minkowskiSign n k * w.1 k * df (0, 1))) -
       (f₀ * 0 + w.1 μ * (2 * minkowskiSign n k * w.2 k * df (1, 0) +
         α * β * minkowskiSign n k * w.1 k * df (0, 1))) *
         (f₀ * δ ν k + w.1 ν * (0 * df (1, 0) + α * β * minkowskiSign n k * w.2 k * df (0, 1)))) =
      (minkowskiSign n k * minkowskiSign n k) *
        (δ μ k * (f₀ * w.1 ν * (2 * w.2 k * df (1, 0) + α * β * w.1 k * df (0, 1))) -
         δ ν k * (f₀ * w.1 μ * (2 * w.2 k * df (1, 0) + α * β * w.1 k * df (0, 1)))) :=
    fun k ↦ by
      dsimp only [δ]
      ring
  have hsum : ∀ a : Fin n, ∀ g : Fin n → ℝ, (∑ k : Fin n, δ a k * g k) = g a := fun a g ↦ by
    rw [Finset.sum_eq_single a]
    · simp [δ]
    · intro k _ hk
      simp [δ, Ne.symm hk]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [minkowskiSign_mul_self, one_mul, Finset.sum_sub_distrib, hsum,
    phaseLorentzGen_def]
  ring

/-- Exact PDE reduction formula for `{pHat_μ, pHat_ν}` under the radial ansatz. -/
theorem canonicalBracketAt_pHatAnsatz_pHatAnsatz {n : ℕ} {α β : ℝ} {g : ℝ → ℝ → ℝ}
    {dg : ℝ × ℝ →L[ℝ] ℝ} (μ ν : Fin n) {w : PhaseSpace n}
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n (pHatAnsatz n α β g μ) (pHatAnsatz n α β g ν) w =
      (-2 * g (posSq n w) (ypZ n α β w) * dg (1, 0)) * phaseLorentzGen n μ ν w := by
  simp only [canonicalBracketAt_def, fderiv_pHatAnsatz_eval _ hg, fderiv_posSq_basisX,
    fderiv_posSq_basisP, fderiv_ypZ_basisX, fderiv_ypZ_basisP, Pi.single_apply, Pi.zero_apply]
  set g₀ := g (posSq n w) (ypZ n α β w)
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      ((g₀ * 0 + w.2 μ * (2 * minkowskiSign n k * w.1 k * dg (1, 0) +
         α * β * minkowskiSign n k * w.2 k * dg (0, 1))) *
         (g₀ * δ ν k + w.2 ν * (0 * dg (1, 0) + α * β * minkowskiSign n k * w.1 k * dg (0, 1))) -
       (g₀ * δ μ k + w.2 μ * (0 * dg (1, 0) + α * β * minkowskiSign n k * w.1 k * dg (0, 1))) *
         (g₀ * 0 + w.2 ν * (2 * minkowskiSign n k * w.1 k * dg (1, 0) +
           α * β * minkowskiSign n k * w.2 k * dg (0, 1)))) =
      (minkowskiSign n k * minkowskiSign n k) *
        (δ ν k * (g₀ * w.2 μ * (2 * w.1 k * dg (1, 0) + α * β * w.2 k * dg (0, 1))) -
         δ μ k * (g₀ * w.2 ν * (2 * w.1 k * dg (1, 0) + α * β * w.2 k * dg (0, 1)))) :=
    fun k ↦ by
      dsimp only [δ]
      ring
  have hsum : ∀ a : Fin n, ∀ h : Fin n → ℝ, (∑ k : Fin n, δ a k * h k) = h a := fun a h ↦ by
    rw [Finset.sum_eq_single a]
    · simp [δ]
    · intro k _ hk
      simp [δ, Ne.symm hk]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [minkowskiSign_mul_self, one_mul, Finset.sum_sub_distrib, hsum,
    phaseLorentzGen_def]
  ring

/-- Consistency residual in `{xHat_μ, pHat_ν}` for a radial ansatz `(f, g)`. -/
def pdeMixedRemainder (n : ℕ) (α β : ℝ) (f g : ℝ → ℝ → ℝ)
    (df dg : ℝ × ℝ →L[ℝ] ℝ) (w : PhaseSpace n) : ℝ :=
  α * β * (f (momSq n w) (ypZ n α β w) * dg (0, 1) + df (0, 1) * g (posSq n w) (ypZ n α β w)) -
    4 * df (1, 0) * dg (1, 0) * posMomInner n w -
    2 * α * β * df (1, 0) * dg (0, 1) * momSq n w -
    2 * α * β * df (0, 1) * dg (1, 0) * posSq n w

/-- Exact PDE reduction formula for `{xHat_μ, pHat_ν}` under the radial ansatz. -/
theorem canonicalBracketAt_xHatAnsatz_pHatAnsatz {n : ℕ} {α β : ℝ} {f g : ℝ → ℝ → ℝ}
    {df dg : ℝ × ℝ →L[ℝ] ℝ} (μ ν : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w))
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n (xHatAnsatz n α β f μ) (pHatAnsatz n α β g ν) w =
      minkowskiMetric n μ ν * (f (momSq n w) (ypZ n α β w) * g (posSq n w) (ypZ n α β w)) +
        pdeMixedRemainder n α β f g df dg w * (w.1 μ * w.2 ν) := by
  simp only [canonicalBracketAt_def, fderiv_xHatAnsatz_eval _ hf, fderiv_pHatAnsatz_eval _ hg,
    fderiv_posSq_basisX, fderiv_posSq_basisP, fderiv_momSq_basisX, fderiv_momSq_basisP,
    fderiv_ypZ_basisX, fderiv_ypZ_basisP, Pi.single_apply, Pi.zero_apply]
  set f₀ := f (momSq n w) (ypZ n α β w)
  set g₀ := g (posSq n w) (ypZ n α β w)
  let δ : Fin n → Fin n → ℝ := fun a k ↦ if a = k then 1 else 0
  have hterm : ∀ k : Fin n, minkowskiSign n k *
      ((f₀ * δ μ k + w.1 μ * (0 * df (1, 0) + α * β * minkowskiSign n k * w.2 k * df (0, 1))) *
         (g₀ * δ ν k + w.2 ν * (0 * dg (1, 0) + α * β * minkowskiSign n k * w.1 k * dg (0, 1))) -
       (f₀ * 0 + w.1 μ * (2 * minkowskiSign n k * w.2 k * df (1, 0) +
         α * β * minkowskiSign n k * w.1 k * df (0, 1))) *
         (g₀ * 0 + w.2 ν * (2 * minkowskiSign n k * w.1 k * dg (1, 0) +
           α * β * minkowskiSign n k * w.2 k * dg (0, 1)))) =
      minkowskiSign n k * (δ μ k * δ ν k) * (f₀ * g₀) +
      (minkowskiSign n k * minkowskiSign n k) * (δ μ k * (α * β * f₀ * dg (0, 1) * w.1 k * w.2 ν) +
         δ ν k * (α * β * df (0, 1) * g₀ * w.2 k * w.1 μ)) -
      (minkowskiSign n k * minkowskiSign n k) *
        (4 * df (1, 0) * dg (1, 0) * (minkowskiSign n k * w.1 k * w.2 k) * (w.1 μ * w.2 ν) +
         2 * α * β * df (1, 0) * dg (0, 1) * (minkowskiSign n k * w.2 k * w.2 k) * (w.1 μ * w.2 ν) +
         2 * α * β * df (0, 1) * dg (1, 0) * (minkowskiSign n k * w.1 k * w.1 k) *
           (w.1 μ * w.2 ν)) := fun k ↦ by
    dsimp only [δ]
    ring
  have hsum1 : ∀ a : Fin n, ∀ h : Fin n → ℝ, (∑ k : Fin n, δ a k * h k) = h a := fun a h ↦ by
    rw [Finset.sum_eq_single a]
    · simp [δ]
    · intro k _ hk
      simp [δ, Ne.symm hk]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hsum2 : (∑ k : Fin n, minkowskiSign n k * (δ μ k * δ ν k)) = minkowskiMetric n μ ν := by
    rw [Finset.sum_eq_single μ]
    · by_cases h : μ = ν <;> simp [δ, h, Ne.symm]
    · intro k _ hk
      simp [δ, Ne.symm hk]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [minkowskiSign_mul_self, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum1, hsum2, ← posMomInner_apply, ← momSq_apply,
    ← posSq_apply, pdeMixedRemainder]
  ring

private lemma canonicalBracketAt_compPosSqYpZ_compMomSqYpZ {n : ℕ} {α β : ℝ}
    {f g : ℝ → ℝ → ℝ} {df dg : ℝ × ℝ →L[ℝ] ℝ} {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w))
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n (fun w' ↦ g (posSq n w') (ypZ n α β w'))
      (fun w' ↦ f (momSq n w') (ypZ n α β w')) w =
      4 * df (1, 0) * dg (1, 0) * posMomInner n w + 2 * α * β * df (1, 0) * dg (0, 1) * momSq n w +
        2 * α * β * df (0, 1) * dg (1, 0) * posSq n w := by
  simp only [canonicalBracketAt_def, fderiv_comp_radial hf (diff_momSq n w) (diff_ypZ n α β w),
    fderiv_comp_radial hg (diff_posSq n w) (diff_ypZ n α β w), fderiv_posSq_basisX,
    fderiv_posSq_basisP, fderiv_momSq_basisX, fderiv_momSq_basisP, fderiv_ypZ_basisX,
    fderiv_ypZ_basisP]
  have hterm : ∀ k : Fin n, minkowskiSign n k * (((2 * minkowskiSign n k * w.1 k) * dg (1, 0) +
        (α * β * minkowskiSign n k * w.2 k) * dg (0, 1)) *
         ((2 * minkowskiSign n k * w.2 k) * df (1, 0) +
           (α * β * minkowskiSign n k * w.1 k) * df (0, 1)) -
       (0 * dg (1, 0) + (α * β * minkowskiSign n k * w.1 k) * dg (0, 1)) *
         (0 * df (1, 0) + (α * β * minkowskiSign n k * w.2 k) * df (0, 1))) =
      (minkowskiSign n k * minkowskiSign n k) *
        (4 * df (1, 0) * dg (1, 0) * (minkowskiSign n k * w.1 k * w.2 k) +
         2 * α * β * df (1, 0) * dg (0, 1) * (minkowskiSign n k * w.2 k * w.2 k) +
         2 * α * β * df (0, 1) * dg (1, 0) * (minkowskiSign n k * w.1 k * w.1 k)) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [minkowskiSign_mul_self, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← posMomInner_apply, ← momSq_apply, ← posSq_apply]

private lemma canonicalBracketAt_mulAnsatz_xHatAnsatz {n : ℕ} {α β : ℝ} {f g : ℝ → ℝ → ℝ}
    {df dg : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w))
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n
      (fun w' ↦ f (momSq n w') (ypZ n α β w') * g (posSq n w') (ypZ n α β w'))
      (xHatAnsatz n α β f μ) w =
      (-2 * f (momSq n w) (ypZ n α β w) * df (1, 0)) * pHatAnsatz n α β g μ w -
        f (momSq n w) (ypZ n α β w) * pdeMixedRemainder n α β f g df dg w * w.1 μ := by
  let F₀ : PhaseSpace n → ℝ := fun w' ↦ f (momSq n w') (ypZ n α β w')
  let G₀ : PhaseSpace n → ℝ := fun w' ↦ g (posSq n w') (ypZ n α β w')
  have hF₀ : DifferentiableAt ℝ F₀ w := by
    change DifferentiableAt ℝ (Function.uncurry f ∘ fun x ↦ (momSq n x, ypZ n α β x)) w
    exact hf.differentiableAt.comp w ((diff_momSq n w).prodMk (diff_ypZ n α β w))
  have hG₀ : DifferentiableAt ℝ G₀ w := by
    change DifferentiableAt ℝ (Function.uncurry g ∘ fun x ↦ (posSq n x, ypZ n α β x)) w
    exact hg.differentiableAt.comp w ((diff_posSq n w).prodMk (diff_ypZ n α β w))
  change canonicalBracketAt n (F₀ * G₀) (F₀ * posCoord n μ) w = _
  rw [canonicalBracketAt_leibniz_left hF₀ hG₀,
    canonicalBracketAt_leibniz_right hF₀ (diff_posCoord μ w),
    canonicalBracketAt_leibniz_right hF₀ (diff_posCoord μ w),
    canonicalBracketAt_self, zero_mul, zero_add, canonicalBracketAt_posCoord_right,
    canonicalBracketAt_posCoord_right, fderiv_comp_radial hg (diff_posSq n w) (diff_ypZ n α β w),
    fderiv_comp_radial hf (diff_momSq n w) (diff_ypZ n α β w), fderiv_posSq_basisP,
    fderiv_momSq_basisP, fderiv_ypZ_basisP, canonicalBracketAt_compPosSqYpZ_compMomSqYpZ hf hg]
  have hs : minkowskiSign n μ * minkowskiSign n μ = 1 := minkowskiSign_mul_self n μ
  simp only [posCoord_def, pHatAnsatz_def, pdeMixedRemainder]
  linear_combination
    (-2 * f (momSq n w) (ypZ n α β w) * df (1, 0) * g (posSq n w) (ypZ n α β w) * w.2 μ -
      α * β * f (momSq n w) (ypZ n α β w) ^ 2 * dg (0, 1) * w.1 μ -
      α * β * f (momSq n w) (ypZ n α β w) * df (0, 1) * g (posSq n w) (ypZ n α β w) * w.1 μ) * hs

private lemma canonicalBracketAt_mulAnsatz_pHatAnsatz {n : ℕ} {α β : ℝ} {f g : ℝ → ℝ → ℝ}
    {df dg : ℝ × ℝ →L[ℝ] ℝ} (μ : Fin n) {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w))
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w)) :
    canonicalBracketAt n
      (fun w' ↦ f (momSq n w') (ypZ n α β w') * g (posSq n w') (ypZ n α β w'))
      (pHatAnsatz n α β g μ) w =
      (2 * g (posSq n w) (ypZ n α β w) * dg (1, 0)) * xHatAnsatz n α β f μ w +
        g (posSq n w) (ypZ n α β w) * pdeMixedRemainder n α β f g df dg w * w.2 μ := by
  let F₀ : PhaseSpace n → ℝ := fun w' ↦ f (momSq n w') (ypZ n α β w')
  let G₀ : PhaseSpace n → ℝ := fun w' ↦ g (posSq n w') (ypZ n α β w')
  have hF₀ : DifferentiableAt ℝ F₀ w := by
    change DifferentiableAt ℝ (Function.uncurry f ∘ fun x ↦ (momSq n x, ypZ n α β x)) w
    exact hf.differentiableAt.comp w ((diff_momSq n w).prodMk (diff_ypZ n α β w))
  have hG₀ : DifferentiableAt ℝ G₀ w := by
    change DifferentiableAt ℝ (Function.uncurry g ∘ fun x ↦ (posSq n x, ypZ n α β x)) w
    exact hg.differentiableAt.comp w ((diff_posSq n w).prodMk (diff_ypZ n α β w))
  change canonicalBracketAt n (F₀ * G₀) (G₀ * momCoord n μ) w = _
  rw [canonicalBracketAt_leibniz_left hF₀ hG₀,
    canonicalBracketAt_leibniz_right hG₀ (diff_momCoord μ w),
    canonicalBracketAt_leibniz_right hG₀ (diff_momCoord μ w),
    canonicalBracketAt_self, zero_mul, zero_add, canonicalBracketAt_antisymm n F₀ G₀,
    canonicalBracketAt_momCoord_right, canonicalBracketAt_momCoord_right,
    fderiv_comp_radial hg (diff_posSq n w) (diff_ypZ n α β w),
    fderiv_comp_radial hf (diff_momSq n w) (diff_ypZ n α β w), fderiv_posSq_basisX,
    fderiv_momSq_basisX, fderiv_ypZ_basisX, canonicalBracketAt_compPosSqYpZ_compMomSqYpZ hf hg]
  have hs : minkowskiSign n μ * minkowskiSign n μ = 1 := minkowskiSign_mul_self n μ
  simp only [momCoord_def, xHatAnsatz_def, pdeMixedRemainder]
  linear_combination
    (2 * g (posSq n w) (ypZ n α β w) * dg (1, 0) * f (momSq n w) (ypZ n α β w) * w.1 μ +
      α * β * f (momSq n w) (ypZ n α β w) * dg (0, 1) * g (posSq n w) (ypZ n α β w) * w.2 μ +
      α * β * df (0, 1) * g (posSq n w) (ypZ n α β w) ^ 2 * w.2 μ) * hs

private lemma ypZ_image_mem_nhds_of_snd_ne {n : ℕ} {α β : ℝ} (hab : α * β ≠ 0)
    (U : TopologicalSpace.Opens (PhaseSpace n)) {w : PhaseSpace n} {r : ℝ}
    (hball : Metric.ball w r ⊆ (U : Set (PhaseSpace n)))
    {x₀ p₀ : Fin n → ℝ} (hx₀ : (x₀, p₀) ∈ Metric.ball w r) (i : Fin n) (hpi : p₀ i ≠ 0) :
    (ypZ n α β) '' (U : Set (PhaseSpace n)) ∈ 𝓝 (ypZ n α β (x₀, p₀)) := by
  rcases Metric.isOpen_iff.mp Metric.isOpen_ball (x₀, p₀) hx₀ with ⟨r₀, hr₀, hball₀⟩
  refine Metric.mem_nhds_iff.mpr ⟨r₀ * |α * β * p₀ i|, by positivity, fun z' hz' ↦ ?_⟩
  set t := (z' - ypZ n α β (x₀, p₀)) / (α * β * minkowskiSign n i * p₀ i)
  have habs : |minkowskiSign n i| = 1 := by
    rw [minkowskiSign_def]
    split_ifs <;> norm_num
  have ht_lt : |t| < r₀ := by
    have hden : |α * β * minkowskiSign n i * p₀ i| = |α * β * p₀ i| := by
      rw [show α * β * minkowskiSign n i * p₀ i = minkowskiSign n i * (α * β * p₀ i) by ring,
        abs_mul, habs, one_mul]
    rw [Metric.mem_ball, Real.dist_eq] at hz'
    rw [abs_div, hden]
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hz')
  refine ⟨(x₀ + Pi.single i t, p₀), hball (hball₀ ?_), ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hr₀).2 fun j ↦ ?_, by simpa using hr₀⟩
    by_cases hji : j = i
    · subst hji
      simpa [Real.dist_eq] using ht_lt
    · simpa [Real.dist_eq, Pi.single_eq_of_ne hji] using hr₀
  · have hinner : posMomInner n (x₀ + Pi.single i t, p₀) =
        posMomInner n (x₀, p₀) + t * minkowskiSign n i * p₀ i := by
      simp only [posMomInner_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        ring
      · intro j _ hj
        simp only [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hden : α * β * minkowskiSign n i * p₀ i ≠ 0 :=
      mul_ne_zero (mul_ne_zero hab (minkowskiSign_ne_zero n i)) hpi
    rw [ypZ_def, hinner]
    calc α * β * (posMomInner n (x₀, p₀) + t * minkowskiSign n i * p₀ i)
        = ypZ n α β (x₀, p₀) + t * (α * β * minkowskiSign n i * p₀ i) := by
          simp only [ypZ_def]
          ring
      _ = z' := by
          simp only [t]
          rw [div_mul_cancel₀ _ hden]
          ring

private lemma ypZ_image_mem_nhds {n : ℕ} (hn : n ≠ 0) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (U : TopologicalSpace.Opens (PhaseSpace n)) {w : PhaseSpace n} (hw : w ∈ U) :
    (ypZ n α β) '' (U : Set (PhaseSpace n)) ∈ 𝓝 (ypZ n α β w) := by
  rcases Metric.isOpen_iff.mp U.isOpen w hw with ⟨r, hr, hball⟩
  have hab : α * β ≠ 0 := mul_ne_zero hα hβ
  by_cases hp : ∃ i : Fin n, w.2 i ≠ 0
  · rcases hp with ⟨i, hpi⟩
    exact ypZ_image_mem_nhds_of_snd_ne hab U hball (Metric.mem_ball_self hr) i hpi
  · push Not at hp
    by_cases hx : ∃ i : Fin n, w.1 i ≠ 0
    · rcases hx with ⟨i, hxi⟩
      let U' : TopologicalSpace.Opens (PhaseSpace n) :=
        ⟨Prod.swap ⁻¹' U, U.isOpen.preimage continuous_swap⟩
      have hball' : Metric.ball (w.2, w.1) r ⊆ (U' : Set (PhaseSpace n)) := fun y hy ↦
        hball (by simpa [Metric.mem_ball, Prod.dist_eq, max_comm] using hy)
      have hz_swap : ∀ y : PhaseSpace n, ypZ n α β (Prod.swap y) = ypZ n α β y := fun y ↦ by
        simp only [ypZ_def, posMomInner_apply, Prod.fst_swap, Prod.snd_swap]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hsub : (ypZ n α β) '' (U' : Set (PhaseSpace n)) ⊆
          (ypZ n α β) '' (U : Set (PhaseSpace n)) := by
        rintro z' ⟨y, hy, rfl⟩
        exact ⟨Prod.swap y, hy, hz_swap y⟩
      have hnhds := ypZ_image_mem_nhds_of_snd_ne hab U' hball' (Metric.mem_ball_self hr) i hxi
      rw [show ypZ n α β (w.2, w.1) = ypZ n α β w from by simpa using (hz_swap (w.2, w.1)).symm]
        at hnhds
      exact Filter.mem_of_superset hnhds hsub
    · push Not at hx
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let p₀ : Fin n → ℝ := Pi.single i₀ (r / 2)
      have hmem : (w.1, p₀) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hr, (dist_pi_lt_iff hr).2 fun j ↦ ?_⟩
        rw [hp j, dist_zero_right, Real.norm_eq_abs]
        by_cases hj : j = i₀
        · subst hj
          simp [p₀, abs_of_pos (half_pos hr)]
          linarith
        · simp [p₀, Pi.single_eq_of_ne hj, hr]
      have hz_eq : ypZ n α β (w.1, p₀) = ypZ n α β w := by
        simp [ypZ_def, posMomInner_apply, hx, hp]
      rw [← hz_eq]
      exact ypZ_image_mem_nhds_of_snd_ne hab U hball hmem i₀ (by simp [p₀, hr.ne'])

private lemma hasFDerivAt_sqrt_radial {c : ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {u₀ z₀ : ℝ}
    (hφ : HasDerivAt φ φ' z₀) (hpos : 0 < 1 - c ^ 2 * u₀ + φ z₀) :
    HasFDerivAt (Function.uncurry fun u z ↦ √(1 - c ^ 2 * u + φ z))
      ((1 / (2 * √(1 - c ^ 2 * u₀ + φ z₀))) •
        ((-c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ' • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u₀, z₀) := by
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := (-c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - c ^ 2 * p.1) L₁ (u₀, z₀) := by
    have h := (hasFDerivAt_const (1 : ℝ) (u₀, z₀)).add (L₁.hasFDerivAt (x := (u₀, z₀)))
    rw [zero_add] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      change 1 - c ^ 2 * p.1 = 1 + (-c ^ 2) * p.1
      ring)
  exact (h1.add (hφ.comp_hasFDerivAt (u₀, z₀)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))).sqrt hpos.ne'

private lemma sqrt_radial_df_fst {c u₀ φz φ' : ℝ} (hpos : 0 < 1 - c ^ 2 * u₀ + φz) :
    -2 * √(1 - c ^ 2 * u₀ + φz) * ((1 / (2 * √(1 - c ^ 2 * u₀ + φz))) •
      ((-c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      c ^ 2 := by
  have hs : √(1 - c ^ 2 * u₀ + φz) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change -2 * √(1 - c ^ 2 * u₀ + φz) *
    ((1 / (2 * √(1 - c ^ 2 * u₀ + φz))) * ((-c ^ 2) * 1 + φ' * 0)) = c ^ 2
  field_simp [hs]
  ring

private lemma sqrt_radial_dg_fst {c u₀ φz φ' : ℝ} (hpos : 0 < 1 - c ^ 2 * u₀ + φz) :
    2 * √(1 - c ^ 2 * u₀ + φz) * ((1 / (2 * √(1 - c ^ 2 * u₀ + φz))) •
      ((-c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      -c ^ 2 := by
  linear_combination -sqrt_radial_df_fst hpos

private lemma pdeMixedRemainder_sqrt_eq_zero {n : ℕ} (hn : n ≠ 0) {α β : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (U : TopologicalSpace.Opens (PhaseSpace n))
    (hφ₁ : ∀ w ∈ U, DifferentiableAt ℝ φ₁ (ypZ n α β w))
    (hφ₂ : ∀ w ∈ U, DifferentiableAt ℝ φ₂ (ypZ n α β w))
    (hpos₁ : ∀ w ∈ U, 0 < 1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w))
    (hpos₂ : ∀ w ∈ U, 0 < 1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w))
    (hrel : ∀ w ∈ U,
      φ₁ (ypZ n α β w) * φ₂ (ypZ n α β w) + φ₁ (ypZ n α β w) + φ₂ (ypZ n α β w) = ypZ n α β w ^ 2)
    {w : PhaseSpace n} (hw : w ∈ U) :
    let f : ℝ → ℝ → ℝ := fun v z ↦ √(1 - β ^ 2 * v + φ₁ z)
    let g : ℝ → ℝ → ℝ := fun u z ↦ √(1 - α ^ 2 * u + φ₂ z)
    let df := (1 / (2 * √(1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w)))) •
      ((-β ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv φ₁ (ypZ n α β w) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let dg := (1 / (2 * √(1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w)))) •
      ((-α ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv φ₂ (ypZ n α β w) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    pdeMixedRemainder n α β f g df dg w = 0 := by
  intro f g df dg
  set z := ypZ n α β w
  set A := 1 - β ^ 2 * momSq n w + φ₁ z
  set B := 1 - α ^ 2 * posSq n w + φ₂ z
  have hA : 0 < A := hpos₁ w hw
  have hB : 0 < B := hpos₂ w hw
  set sA := √A
  set sB := √B
  have hsA : sA ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsB : sB ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have hf1 : df (1, 0) = -β ^ 2 / (2 * sA) := by
    change (1 / (2 * sA)) * ((-β ^ 2) * 1 + deriv φ₁ z * 0) = -β ^ 2 / (2 * sA)
    ring
  have hf2 : df (0, 1) = deriv φ₁ z / (2 * sA) := by
    change (1 / (2 * sA)) * ((-β ^ 2) * 0 + deriv φ₁ z * 1) = deriv φ₁ z / (2 * sA)
    ring
  have hg1 : dg (1, 0) = -α ^ 2 / (2 * sB) := by
    change (1 / (2 * sB)) * ((-α ^ 2) * 1 + deriv φ₂ z * 0) = -α ^ 2 / (2 * sB)
    ring
  have hg2 : dg (0, 1) = deriv φ₂ z / (2 * sB) := by
    change (1 / (2 * sB)) * ((-α ^ 2) * 0 + deriv φ₂ z * 1) = deriv φ₂ z / (2 * sB)
    ring
  rw [pdeMixedRemainder, show f (momSq n w) z = sA from rfl,
    show g (posSq n w) z = sB from rfl, hf1, hf2, hg1, hg2]
  by_cases hab : α * β = 0
  · field_simp [hsA, hsB]
    rcases mul_eq_zero.mp hab with rfl | rfl <;> simp
  · have hev : (fun z' ↦ φ₁ z' * φ₂ z' + φ₁ z' + φ₂ z') =ᶠ[𝓝 z] fun z' ↦ z' ^ 2 := by
      refine Filter.eventuallyEq_of_mem
        (ypZ_image_mem_nhds hn (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab) U hw) ?_
      rintro z' ⟨w', hw', rfl⟩
      exact hrel w' hw'
    have h1 := (hφ₁ w hw).hasDerivAt
    have h2 := (hφ₂ w hw).hasDerivAt
    have hrhs : HasDerivAt (fun z' : ℝ ↦ z' ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hderiv_rel : (deriv φ₁ z * φ₂ z + φ₁ z * deriv φ₂ z) + deriv φ₁ z + deriv φ₂ z = 2 * z :=
      (((h1.mul h2).add h1).add h2).congr_of_eventuallyEq hev.symm |>.unique hrhs
    have hsqA : sA ^ 2 = A := Real.sq_sqrt hA.le
    have hsqB : sB ^ 2 = B := Real.sq_sqrt hB.le
    have hA' : A + β ^ 2 * momSq n w = 1 + φ₁ z := by
      simp only [A]
      ring
    have hB' : B + α ^ 2 * posSq n w = 1 + φ₂ z := by
      simp only [B]
      ring
    have hz' : α * β * posMomInner n w = z := rfl
    field_simp [hsA, hsB]
    linear_combination
      2 * α * β * deriv φ₂ z * hsqA + 2 * α * β * deriv φ₁ z * hsqB +
      2 * α * β * deriv φ₂ z * hA' + 2 * α * β * deriv φ₁ z * hB' -
      4 * α * β * hz' + 2 * α * β * hderiv_rel

/-- Smoothness of `w ↦ √(1 - β² p² + φ₁ z)` on an open domain `U`. -/
theorem contDiffOn_sqrt_mom {n : ℕ} (α β : ℝ)
    (U : TopologicalSpace.Opens (PhaseSpace n)) (φ₁ : ℝ → ℝ)
    (hφ₁ : ∀ w ∈ U, ContDiffAt ℝ ∞ φ₁ (ypZ n α β w))
    (hpos₁ : ∀ w ∈ U, 0 < 1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w)) :
    ContDiffOn ℝ ∞ (fun w ↦ √(1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w))) U := by
  rw [U.isOpen.contDiffOn_iff]
  intro w hw
  exact ((contDiffAt_const.sub (contDiffAt_const.mul (contDiff_momSq n).contDiffAt)).add
    ((hφ₁ w hw).comp w (contDiff_ypZ n α β).contDiffAt)).sqrt (hpos₁ w hw).ne'

/-- Smoothness of `w ↦ √(1 - α² x² + φ₂ z)` on an open domain `U`. -/
theorem contDiffOn_sqrt_pos {n : ℕ} (α β : ℝ)
    (U : TopologicalSpace.Opens (PhaseSpace n)) (φ₂ : ℝ → ℝ)
    (hφ₂ : ∀ w ∈ U, ContDiffAt ℝ ∞ φ₂ (ypZ n α β w))
    (hpos₂ : ∀ w ∈ U, 0 < 1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w)) :
    ContDiffOn ℝ ∞ (fun w ↦ √(1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w))) U := by
  rw [U.isOpen.contDiffOn_iff]
  intro w hw
  exact ((contDiffAt_const.sub (contDiffAt_const.mul (contDiff_posSq n).contDiffAt)).add
    ((hφ₂ w hw).comp w (contDiff_ypZ n α β).contDiffAt)).sqrt (hpos₂ w hw).ne'

/-- **General PDE reduction theorem on open phase-space domains**: if `φ₁, φ₂ : ℝ → ℝ` are smooth
on `(ypZ n α β) '' U`, satisfy the positivity conditions `1 - β² p² + φ₁(z) > 0` and
`1 - α² x² + φ₂(z) > 0` on `U`, and solve `φ₁(z) φ₂(z) + φ₁(z) + φ₂(z) = z²` on `U`, then the
radial ansatz yields a smooth Yang-Poisson realization on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯`. -/
theorem isYangPoissonRealization_of_pdeSolution {n : ℕ} (α β : ℝ)
    (U : TopologicalSpace.Opens (PhaseSpace n)) (φ₁ φ₂ : ℝ → ℝ)
    (hφ₁ : ∀ w ∈ U, ContDiffAt ℝ ∞ φ₁ (ypZ n α β w))
    (hφ₂ : ∀ w ∈ U, ContDiffAt ℝ ∞ φ₂ (ypZ n α β w))
    (hpos₁ : ∀ w ∈ U, 0 < 1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w))
    (hpos₂ : ∀ w ∈ U, 0 < 1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w))
    (hrel : ∀ w ∈ U,
      φ₁ (ypZ n α β w) * φ₂ (ypZ n α β w) + φ₁ (ypZ n α β w) + φ₂ (ypZ n α β w) =
        ypZ n α β w ^ 2) :
    let f : ℝ → ℝ → ℝ := fun v z ↦ √(1 - β ^ 2 * v + φ₁ z)
    let g : ℝ → ℝ → ℝ := fun u z ↦ √(1 - α ^ 2 * u + φ₂ z)
    let hFn : PhaseSpace n → ℝ := fun w ↦ f (momSq n w) (ypZ n α β w) * g (posSq n w) (ypZ n α β w)
    have hfOn : ∀ μ : Fin n, ContDiffOn ℝ ∞ (xHatAnsatz n α β f μ) U :=
      fun μ ↦ (contDiffOn_sqrt_mom α β U φ₁ hφ₁ hpos₁).mul (contDiff_posCoord n μ).contDiffOn
    have hgOn : ∀ μ : Fin n, ContDiffOn ℝ ∞ (pHatAnsatz n α β g μ) U :=
      fun μ ↦ (contDiffOn_sqrt_pos α β U φ₂ hφ₂ hpos₂).mul (contDiff_momCoord n μ).contDiffOn
    have hhOn : ContDiffOn ℝ ∞ hFn U :=
      (contDiffOn_sqrt_mom α β U φ₁ hφ₁ hpos₁).mul (contDiffOn_sqrt_pos α β U φ₂ hφ₂ hpos₂)
    IsYangPoissonRealization (canonicalPoissonBracket n U) n α β
      (phaseLorentzGenSmooth n U)
      (fun μ ↦ smoothOnOpensMk (xHatAnsatz n α β f μ) (hfOn μ))
      (fun μ ↦ smoothOnOpensMk (pHatAnsatz n α β g μ) (hgOn μ))
      (smoothOnOpensMk hFn hhOn) := by
  intro f g hFn hfOn hgOn hhOn
  have hd₁ : ∀ w ∈ U, DifferentiableAt ℝ φ₁ (ypZ n α β w) :=
    fun w hw ↦ (hφ₁ w hw).differentiableAt (by simp)
  have hd₂ : ∀ w ∈ U, DifferentiableAt ℝ φ₂ (ypZ n α β w) :=
    fun w hw ↦ (hφ₂ w hw).differentiableAt (by simp)
  have hradF : ∀ w : ↥U, HasFDerivAt (Function.uncurry f) _ (momSq n w.1, ypZ n α β w.1) :=
    fun w ↦ hasFDerivAt_sqrt_radial (hd₁ w.1 w.2).hasDerivAt (hpos₁ w.1 w.2)
  have hradG : ∀ w : ↥U, HasFDerivAt (Function.uncurry g) _ (posSq n w.1, ypZ n α β w.1) :=
    fun w ↦ hasFDerivAt_sqrt_radial (hd₂ w.1 w.2).hasDerivAt (hpos₂ w.1 w.2)
  have hrfl : ∀ (φ : PhaseSpace n → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) (w : ↥U),
      smoothOnOpensMk φ hφ w = φ w.1 := fun _ _ _ ↦ rfl
  refine ⟨isPoissonBracket_canonicalPoissonBracket n U,
    fun μ ν ↦ ?_, fun μ ν ρ σ ↦ ?_, fun μ ν l ↦ ?_, fun μ ν l ↦ ?_,
    fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_, fun μ ν ↦ ?_⟩
  · ext w
    simp
  · ext w
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, phaseLorentzGenSmooth_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U (phaseLorentzGen n μ ν) (phaseLorentzGen n ρ σ)
      (phaseLorentzGenSmooth_apply n U μ ν) (phaseLorentzGenSmooth_apply n U ρ σ) w]
    exact canonicalBracketAt_phaseLorentzGen_phaseLorentzGen n μ ν ρ σ w.1
  · ext w
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U (phaseLorentzGen n μ ν) _
      (phaseLorentzGenSmooth_apply n U μ ν) (hrfl _ _) w]
    exact canonicalBracketAt_phaseLorentzGen_xHatAnsatz μ ν l (hradF w).differentiableAt
  · ext w
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U (phaseLorentzGen n μ ν) _
      (phaseLorentzGenSmooth_apply n U μ ν) (hrfl _ _) w]
    exact canonicalBracketAt_phaseLorentzGen_pHatAnsatz μ ν l (hradG w).differentiableAt
  · ext w
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      phaseLorentzGenSmooth_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U _ _ (hrfl _ _) (hrfl _ _) w,
      canonicalBracketAt_xHatAnsatz_xHatAnsatz μ ν (hradF w)]
    exact congrArg (· * phaseLorentzGen n μ ν w.1) (sqrt_radial_df_fst (hpos₁ w.1 w.2))
  · ext w
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      phaseLorentzGenSmooth_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U _ _ (hrfl _ _) (hrfl _ _) w,
      canonicalBracketAt_pHatAnsatz_pHatAnsatz μ ν (hradG w)]
    exact congrArg (· * phaseLorentzGen n μ ν w.1) (sqrt_radial_df_fst (hpos₂ w.1 w.2))
  · ext w
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U _ _ (hrfl _ _) (hrfl _ _) w,
      canonicalBracketAt_xHatAnsatz_pHatAnsatz μ ν (hradF w) (hradG w),
      pdeMixedRemainder_sqrt_eq_zero (Fin.pos μ).ne' U hd₁ hd₂ hpos₁ hpos₂ hrel w.2,
      zero_mul, add_zero]
  · ext w
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U _ _ (hrfl _ _) (hrfl _ _) w,
      canonicalBracketAt_mulAnsatz_xHatAnsatz μ (hradF w) (hradG w),
      pdeMixedRemainder_sqrt_eq_zero (Fin.pos μ).ne' U hd₁ hd₂ hpos₁ hpos₂ hrel w.2,
      mul_zero, zero_mul, sub_zero]
    exact congrArg (· * pHatAnsatz n α β g μ w.1) (sqrt_radial_df_fst (hpos₁ w.1 w.2))
  · ext w
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smoothOnOpensMk_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U _ _ (hrfl _ _) (hrfl _ _) w,
      canonicalBracketAt_mulAnsatz_pHatAnsatz μ (hradF w) (hradG w),
      pdeMixedRemainder_sqrt_eq_zero (Fin.pos μ).ne' U hd₁ hd₂ hpos₁ hpos₂ hrel w.2,
      mul_zero, zero_mul, add_zero]
    exact congrArg (· * xHatAnsatz n α β f μ w.1) (sqrt_radial_dg_fst (hpos₂ w.1 w.2))
  · ext w
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
    rw [canonicalPoissonBracket_eq_of_eqOn U (phaseLorentzGen n μ ν) _
      (phaseLorentzGenSmooth_apply n U μ ν) (hrfl _ _) w]
    exact canonicalBracketAt_phaseLorentzGen_mulAnsatz μ ν
      (hradF w).differentiableAt (hradG w).differentiableAt

/-- Congruence lemma transporting `IsYangPoissonRealization` across equal generator tuples. -/
theorem isYangPoissonRealization_congr
    {A : Type*} [CommRing A] [Algebra ℝ A] {B : A →ₗ[ℝ] A →ₗ[ℝ] A}
    {n : ℕ} {α β : ℝ} {M₁ M₂ : Fin n → Fin n → A} {X₁ X₂ P₁ P₂ : Fin n → A} {H₁ H₂ : A}
    (h : IsYangPoissonRealization B n α β M₁ X₁ P₁ H₁)
    (hM : M₁ = M₂) (hX : X₁ = X₂) (hP : P₁ = P₂) (hH : H₁ = H₂) :
    IsYangPoissonRealization B n α β M₂ X₂ P₂ H₂ := by
  subst hM hX hP hH
  exact h

/-- Quadratic Minkowski Lorentz invariant identity
`∑ μ ν, η_μ η_ν M_{μν}² = 2 (x² p² - (x · p)²)`. -/
theorem sum_minkowski_phaseLorentzGen_sq (n : ℕ) (w : PhaseSpace n) :
    (∑ μ : Fin n, ∑ ν : Fin n,
      minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w ^ 2) =
      2 * (posSq n w * momSq n w - posMomInner n w ^ 2) := by
  have hterm : ∀ μ ν : Fin n, minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w ^ 2 =
        (minkowskiSign n μ * w.1 μ * w.1 μ) * (minkowskiSign n ν * w.2 ν * w.2 ν) -
          2 * ((minkowskiSign n μ * w.1 μ * w.2 μ) * (minkowskiSign n ν * w.1 ν * w.2 ν)) +
          (minkowskiSign n μ * w.2 μ * w.2 μ) * (minkowskiSign n ν * w.1 ν * w.1 ν) := by
    intro μ ν
    simp only [phaseLorentzGen_def]
    ring
  rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ hterm μ ν]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← posSq_apply, ← momSq_apply, ← posMomInner_apply]
  ring

private lemma eq_const_of_hasDerivAt_zero_uIcc {F : ℝ → ℝ} {v : ℝ}
    (hd : ∀ s ∈ Set.uIcc 0 v, HasDerivAt F 0 s) : F v = F 0 := by
  rcases lt_trichotomy 0 v with hv | rfl | hv
  · have hcont : ContinuousOn F (Set.Icc 0 v) := fun s hs ↦
      (hd s (Set.Icc_subset_uIcc hs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 v, HasDerivAt F ((fun _ ↦ (0 : ℝ)) s) s := fun s hs ↦
      hd s (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hs))
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hv hcont hderiv
    have hsub := (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hv.ne')
    linarith
  · rfl
  · have hcont : ContinuousOn F (Set.Icc v 0) := fun s hs ↦
      (hd s (Set.Icc_subset_uIcc' hs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo v 0, HasDerivAt F ((fun _ ↦ (0 : ℝ)) s) s := fun s hs ↦
      hd s (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hs))
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hv hcont hderiv
    have hsub := (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hv.ne')
    linarith

/-- **PDE derivation for `f`**: if the radial position ansatz satisfies
`{xHat_μ, xHat_ν}(w) = β² M_{μν}(w)` with `M_{μν}(w) ≠ 0`, then `∂_v (f(v, z)² + β² v) = 0`. -/
theorem hasDerivAt_f_sq_add_of_bracket_xHatAnsatz {n : ℕ} {α β : ℝ} {f : ℝ → ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} {μ ν : Fin n} {w : PhaseSpace n}
    (hf : HasFDerivAt (Function.uncurry f) df (momSq n w, ypZ n α β w))
    (hM : phaseLorentzGen n μ ν w ≠ 0)
    (hbr : canonicalBracketAt n (xHatAnsatz n α β f μ) (xHatAnsatz n α β f ν) w =
      β ^ 2 * phaseLorentzGen n μ ν w) :
    HasDerivAt (fun v ↦ f v (ypZ n α β w) ^ 2 + β ^ 2 * v) 0 (momSq n w) := by
  rw [canonicalBracketAt_xHatAnsatz_xHatAnsatz μ ν hf] at hbr
  have hcoef := mul_right_cancel₀ hM hbr
  have hf_v : HasDerivAt (fun v ↦ f v (ypZ n α β w)) (df (1, 0)) (momSq n w) := by
    have hline : HasDerivAt (fun v : ℝ ↦ (v, ypZ n α β w)) (1, (0 : ℝ)) (momSq n w) :=
      (hasDerivAt_id (momSq n w)).prodMk (hasDerivAt_const _ _)
    exact hf.comp_hasDerivAt (momSq n w) hline
  have hF : HasDerivAt (fun v ↦ f v (ypZ n α β w) ^ 2 + β ^ 2 * v)
      (2 * f (momSq n w) (ypZ n α β w) * df (1, 0) + β ^ 2) (momSq n w) := by
    have hsq := hf_v.pow 2
    have hlin := (hasDerivAt_id (momSq n w)).const_mul (β ^ 2)
    refine (hsq.add hlin).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  refine hF.congr_deriv ?_
  linarith

/-- **PDE derivation for `g`**: if the radial momentum ansatz satisfies
`{pHat_μ, pHat_ν}(w) = α² M_{μν}(w)` with `M_{μν}(w) ≠ 0`, then `∂_u (g(u, z)² + α² u) = 0`. -/
theorem hasDerivAt_g_sq_add_of_bracket_pHatAnsatz {n : ℕ} {α β : ℝ} {g : ℝ → ℝ → ℝ}
    {dg : ℝ × ℝ →L[ℝ] ℝ} {μ ν : Fin n} {w : PhaseSpace n}
    (hg : HasFDerivAt (Function.uncurry g) dg (posSq n w, ypZ n α β w))
    (hM : phaseLorentzGen n μ ν w ≠ 0)
    (hbr : canonicalBracketAt n (pHatAnsatz n α β g μ) (pHatAnsatz n α β g ν) w =
      α ^ 2 * phaseLorentzGen n μ ν w) :
    HasDerivAt (fun u ↦ g u (ypZ n α β w) ^ 2 + α ^ 2 * u) 0 (posSq n w) := by
  rw [canonicalBracketAt_pHatAnsatz_pHatAnsatz μ ν hg] at hbr
  have hcoef := mul_right_cancel₀ hM hbr
  have hg_u : HasDerivAt (fun u ↦ g u (ypZ n α β w)) (dg (1, 0)) (posSq n w) := by
    have hline : HasDerivAt (fun u : ℝ ↦ (u, ypZ n α β w)) (1, (0 : ℝ)) (posSq n w) :=
      (hasDerivAt_id (posSq n w)).prodMk (hasDerivAt_const _ _)
    exact hg.comp_hasDerivAt (posSq n w) hline
  have hF : HasDerivAt (fun u ↦ g u (ypZ n α β w) ^ 2 + α ^ 2 * u)
      (2 * g (posSq n w) (ypZ n α β w) * dg (1, 0) + α ^ 2) (posSq n w) := by
    have hsq := hg_u.pow 2
    have hlin := (hasDerivAt_id (posSq n w)).const_mul (α ^ 2)
    refine (hsq.add hlin).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  refine hF.congr_deriv ?_
  linarith

/-- Integrating `∂_v (r(v)² + c² v) = 0` on `uIcc 0 v` yields `r(v) = √(1 - c² v + (r(0)² - 1))`
whenever `0 ≤ r(v)`. -/
theorem eq_sqrt_one_sub_sq_add_of_hasDerivAt {r : ℝ → ℝ} {c v : ℝ} (hrv : 0 ≤ r v)
    (hd : ∀ s ∈ Set.uIcc 0 v, HasDerivAt (fun t ↦ r t ^ 2 + c ^ 2 * t) 0 s) :
    r v = √(1 - c ^ 2 * v + (r 0 ^ 2 - 1)) := by
  have hconst := eq_const_of_hasDerivAt_zero_uIcc hd
  have hsq : r v ^ 2 = 1 - c ^ 2 * v + (r 0 ^ 2 - 1) := by linarith
  rw [← hsq, Real.sqrt_sq hrv]

/-- **Differential characterization of `pdeMixedRemainder = 0`**: for radial factors
`f = √(1 - β² v + φ₁(z))` and `g = √(1 - α² u + φ₂(z))` with `α * β ≠ 0`, vanishing of the
mixed bracket remainder at `w` is equivalent to `d/dz (φ₁ φ₂ + φ₁ + φ₂ - z²)|_{z(w)} = 0`, and
integrating from `φ₁(0) φ₂(0) + φ₁(0) + φ₂(0) = 0` recovers `φ₁(z) φ₂(z) + φ₁(z) + φ₂(z) = z²`.
-/
theorem pdeMixedRemainder_sqrt_eq_zero_iff {n : ℕ} {α β : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {φ₁' φ₂' : ℝ} {w : PhaseSpace n} (hab : α * β ≠ 0)
    (hpos₁ : 0 < 1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w))
    (hpos₂ : 0 < 1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w)) :
    let f : ℝ → ℝ → ℝ := fun v z ↦ √(1 - β ^ 2 * v + φ₁ z)
    let g : ℝ → ℝ → ℝ := fun u z ↦ √(1 - α ^ 2 * u + φ₂ z)
    let df := (1 / (2 * √(1 - β ^ 2 * momSq n w + φ₁ (ypZ n α β w)))) •
      ((-β ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ₁' • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let dg := (1 / (2 * √(1 - α ^ 2 * posSq n w + φ₂ (ypZ n α β w)))) •
      ((-α ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ₂' • ContinuousLinearMap.snd ℝ ℝ ℝ)
    pdeMixedRemainder n α β f g df dg w = 0 ↔
      (1 + φ₁ (ypZ n α β w)) * φ₂' + (1 + φ₂ (ypZ n α β w)) * φ₁' - 2 * ypZ n α β w = 0 := by
  intro f g df dg
  set z := ypZ n α β w
  set A := 1 - β ^ 2 * momSq n w + φ₁ z
  set B := 1 - α ^ 2 * posSq n w + φ₂ z
  set sA := √A
  set sB := √B
  have hsA : 0 < sA := Real.sqrt_pos.mpr hpos₁
  have hsB : 0 < sB := Real.sqrt_pos.mpr hpos₂
  have hf1 : df (1, 0) = -β ^ 2 / (2 * sA) := by
    change (1 / (2 * sA)) * ((-β ^ 2) * 1 + φ₁' * 0) = -β ^ 2 / (2 * sA)
    ring
  have hf2 : df (0, 1) = φ₁' / (2 * sA) := by
    change (1 / (2 * sA)) * ((-β ^ 2) * 0 + φ₁' * 1) = φ₁' / (2 * sA)
    ring
  have hg1 : dg (1, 0) = -α ^ 2 / (2 * sB) := by
    change (1 / (2 * sB)) * ((-α ^ 2) * 1 + φ₂' * 0) = -α ^ 2 / (2 * sB)
    ring
  have hg2 : dg (0, 1) = φ₂' / (2 * sB) := by
    change (1 / (2 * sB)) * ((-α ^ 2) * 0 + φ₂' * 1) = φ₂' / (2 * sB)
    ring
  have hsqA : sA ^ 2 = A := Real.sq_sqrt hpos₁.le
  have hsqB : sB ^ 2 = B := Real.sq_sqrt hpos₂.le
  have hid : 2 * sA * sB * pdeMixedRemainder n α β f g df dg w =
      α * β * ((1 + φ₁ z) * φ₂' + (1 + φ₂ z) * φ₁' - 2 * z) := by
    rw [pdeMixedRemainder, show f (momSq n w) z = sA from rfl,
      show g (posSq n w) z = sB from rfl, hf1, hf2, hg1, hg2]
    field_simp [hsA.ne', hsB.ne']
    rw [hsqA, hsqB]
    dsimp [A, B, z]
    ring
  have hden : 2 * sA * sB ≠ 0 := (mul_pos (mul_pos two_pos hsA) hsB).ne'
  constructor
  · intro h
    rw [h, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hab
  · intro h
    rw [h, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hden

end PDEReduction

end Papers.arxiv_2307_09828
