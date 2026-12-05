module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. N. Vabishchevich, "Operator-difference
   schemes on non-uniform grids for second-order evolutionary equations", arXiv:2303.00421 (v1),
   https://arxiv.org/abs/2303.00421v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_00421.EnergyNorms
public import Papers.arxiv_2303_00421.UniformThreeLevel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# First-Order Evolutionary System Reformulation and Continuous Energy Estimates

Reformulation of the second-order Cauchy problem
`C u'' + B u' + A u = f`, `u(0) = u₀`, `u'(0) = u'₀` on a real Hilbert space `H` as a coupled
first-order evolutionary system via the auxiliary state `v = C u' + B u`, its vector-operator
form on `WithLp 2 (H × H)`, block positivity and inverse identities, and continuous energy a priori
estimates (including the undamped / semidefinite case `0 ≤ ⟪B z, z⟫_ℝ`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_00421.IsFirstOrderSystemSol`: solution predicate for the coupled first-order
  system `C u' + B u - v = 0`, `A⁻¹ v' + u = A⁻¹ f`.
- `Papers.arxiv_2303_00421.firstOrderSystem_of_secondOrder`,
  `Papers.arxiv_2303_00421.secondOrder_iff_firstOrderSystem`: equivalence between the second-order
  Cauchy problem and the coupled first-order system for strictly positive `C` and `A`.
- `Papers.arxiv_2303_00421.secondOrder_auxMultiplier_energy_deriv`: direct energy-rate identity
  from testing `C u'' + B u' + A u = f` against the auxiliary multiplier `A⁻¹ (C u' + B u)`.
- `Papers.arxiv_2303_00421.blockDiagOp`, `Papers.arxiv_2303_00421.blockStateOp`,
  `Papers.arxiv_2303_00421.blockForcing`: block operators `diag(C, A⁻¹)` and `[[B, -I], [I, 0]]`
  and forcing vector `(0, A⁻¹ f)` on `WithLp 2 (H × H)`.
- `Papers.arxiv_2303_00421.IsBlockEvolutionSol`,
  `Papers.arxiv_2303_00421.firstOrderSystem_iff_blockEvolution`: abstract first-order evolution
  equation on `WithLp 2 (H × H)` and equivalence with `IsFirstOrderSystemSol`.
- `Papers.arxiv_2303_00421.isSelfAdjoint_blockDiagOp`,
  `Papers.arxiv_2303_00421.isStrictlyPositive_blockDiagOp`,
  `Papers.arxiv_2303_00421.ringInverse_blockDiagOp`,
  `Papers.arxiv_2303_00421.inner_blockStateOp_self`,
  `Papers.arxiv_2303_00421.inner_blockStateOp_self_nonneg`: block positivity, inverse, and
  skew-symmetric quadratic-form nonnegativity.
- `Papers.arxiv_2303_00421.blockDiagOp_deformedNorm_sq`,
  `Papers.arxiv_2303_00421.ringInverse_blockDiagOp_deformedNorm_sq`: block energy norm identities.
- `Papers.arxiv_2303_00421.blockEvolution_apriori_estimate`,
  `Papers.arxiv_2303_00421.firstOrderSystem_apriori_estimate`,
  `Papers.arxiv_2303_00421.secondOrder_firstOrderEnergy_estimate`: continuous energy a priori
  estimates on `[0, t]`.

## Source correspondence

- `nonunifrm.tex` (`arXiv:2303.00421v1`, Section 3, `\label{sec:3}`:
  Eq. `\eqref{3.1}`--`\eqref{3.8}`, Remarks 2 and 3).

## Formalization Notes

None in Section 3.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_00421

section FirstOrderSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate on `[0, ∞)` for the coupled first-order evolutionary system
`C u' + B u - v = 0`, `A⁻¹ v' + u = A⁻¹ f` with initial conditions `u(0) = u₀`, `v(0) = v₀`. -/
def IsFirstOrderSystemSol (C B A : H →L[ℝ] H) (f u v u' v' : ℝ → H) (u0 v0 : H) : Prop :=
  u 0 = u0 ∧ v 0 = v0 ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (v' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), C (u' t) + B (u t) - v t = 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), Ring.inverse A (v' t) + u t = Ring.inverse A (f t))

/-- Definitional unfolding of `IsFirstOrderSystemSol`. -/
theorem isFirstOrderSystemSol_def (C B A : H →L[ℝ] H) (f u v u' v' : ℝ → H) (u0 v0 : H) :
    IsFirstOrderSystemSol C B A f u v u' v' u0 v0 ↔
      u 0 = u0 ∧ v 0 = v0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (v' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), C (u' t) + B (u t) - v t = 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Ring.inverse A (v' t) + u t = Ring.inverse A (f t)) :=
  Iff.rfl

/-- Characterization of `IsFirstOrderSystemSol`. -/
@[simp, grind =]
theorem isFirstOrderSystemSol_iff (C B A : H →L[ℝ] H) (f u v u' v' : ℝ → H) (u0 v0 : H) :
    IsFirstOrderSystemSol C B A f u v u' v' u0 v0 ↔
      u 0 = u0 ∧ v 0 = v0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (v' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), C (u' t) + B (u t) - v t = 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Ring.inverse A (v' t) + u t = Ring.inverse A (f t)) :=
  Iff.rfl

/-- Forward implication from a solution of the second-order Cauchy problem
`C u'' + B u' + A u = f` with `u(0) = u₀`, `u'(0) = u'₀` to the coupled first-order system
with `v = C u' + B u` and initial value `v₀ = C u'₀ + B u₀`, for strictly positive `A`. -/
theorem firstOrderSystem_of_secondOrder {C B A : H →L[ℝ] H}
    (hA : IsStrictlyPositive A)
    {f u u' u'' : ℝ → H} {u0 u'0 : H}
    (hsol : IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0) :
    IsFirstOrderSystemSol C B A f u (fun t ↦ C (u' t) + B (u t)) u'
      (fun t ↦ C (u'' t) + B (u' t)) u0 (C u'0 + B u0) := by
  rcases (isSecondOrderEvolutionSol_iff C B A f u u' u'' u0 u'0).mp hsol with
    ⟨hu0, hu'0, hdu, hdu', heq⟩
  rw [isFirstOrderSystemSol_iff]
  refine ⟨hu0, by rw [hu0, hu'0], hdu, fun t ht ↦ ?_, fun _ _ ↦ sub_self _, fun t ht ↦ ?_⟩
  · exact (C.hasFDerivAt.comp_hasDerivWithinAt t (hdu' t ht)).add
      (B.hasFDerivAt.comp_hasDerivWithinAt t (hdu t ht))
  · calc Ring.inverse A (C (u'' t) + B (u' t)) + u t
        = Ring.inverse A (C (u'' t) + B (u' t)) + Ring.inverse A (A (u t)) := by
            rw [ringInverse_apply_self hA]
      _ = Ring.inverse A (C (u'' t) + B (u' t) + A (u t)) := (map_add _ _ _).symm
      _ = Ring.inverse A (f t) := by rw [heq t ht]

/-- Equivalence between the second-order Cauchy problem `C u'' + B u' + A u = f` with
`u(0) = u₀`, `u'(0) = u'₀` and the coupled first-order system with `v = C u' + B u` and
initial value `v₀ = C u'₀ + B u₀`, for strictly positive operators `C` and `A`. -/
theorem secondOrder_iff_firstOrderSystem {C B A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A)
    (f u u' u'' : ℝ → H) (u0 u'0 : H) :
    IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0 ↔
      IsFirstOrderSystemSol C B A f u (fun t ↦ C (u' t) + B (u t)) u'
        (fun t ↦ C (u'' t) + B (u' t)) u0 (C u'0 + B u0) := by
  refine ⟨firstOrderSystem_of_secondOrder hA, ?_⟩
  rw [isFirstOrderSystemSol_iff, isSecondOrderEvolutionSol_iff]
  rintro ⟨hu0, hv0, hdu, hdv, _, heq⟩
  refine ⟨hu0, ?_, hdu, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hCeq : C (u' 0) = C u'0 := add_right_cancel (by simpa only [hu0] using hv0)
    calc u' 0 = Ring.inverse C (C (u' 0)) := (ringInverse_apply_self hC (u' 0)).symm
      _ = Ring.inverse C (C u'0) := by rw [hCeq]
      _ = u'0 := ringInverse_apply_self hC u'0
  · have hB : HasDerivWithinAt (fun s ↦ B (u s)) (B (u' t)) (Set.Ici 0) t :=
      B.hasFDerivAt.comp_hasDerivWithinAt t (hdu t ht)
    have hCderiv : HasDerivWithinAt (fun s ↦ C (u' s)) (C (u'' t)) (Set.Ici 0) t := by
      rw [← add_sub_cancel_right (C (u'' t)) (B (u' t))]
      exact HasDerivWithinAt.congr (f₁ := fun s ↦ C (u' s)) ((hdv t ht).sub hB)
        (fun s _ ↦ (add_sub_cancel_right (C (u' s)) (B (u s))).symm)
        (add_sub_cancel_right (C (u' t)) (B (u t))).symm
    have hinv := (Ring.inverse C).hasFDerivAt.comp_hasDerivWithinAt t hCderiv
    simpa only [Function.comp_def, ringInverse_apply_self hC] using hinv
  · have hAeq : Ring.inverse A (C (u'' t) + B (u' t) + A (u t)) = Ring.inverse A (f t) := by
      rw [map_add, ringInverse_apply_self hA]
      exact heq t ht
    calc C (u'' t) + B (u' t) + A (u t)
        = A (Ring.inverse A (C (u'' t) + B (u' t) + A (u t))) :=
            (apply_ringInverse_self hA _).symm
      _ = A (Ring.inverse A (f t)) := by rw [hAeq]
      _ = f t := apply_ringInverse_self hA (f t)

/-- Direct energy-rate identity obtained by taking the inner product of `C u'' + B u' + A u = f`
with the auxiliary multiplier `A⁻¹ (C u' + B u)`. -/
theorem secondOrder_auxMultiplier_energy_deriv [CompleteSpace H]
    {C B A : H →L[ℝ] H}
    (hC_sa : IsSelfAdjoint C) (hC_pos : 0 ≤ C)
    (hA : IsStrictlyPositive A)
    {f u u' u'' : ℝ → H} {u0 u'0 : H}
    (hsol : IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) *
        (C.deformedNorm (u s) ^ 2 + (Ring.inverse A).deformedNorm (C (u' s) + B (u s)) ^ 2))
      (⟪f t, Ring.inverse A (C (u' t) + B (u t))⟫_ℝ - ⟪B (u t), u t⟫_ℝ)
      (Set.Ici 0) t := by
  rcases (isSecondOrderEvolutionSol_iff C B A f u u' u'' u0 u'0).mp hsol with
    ⟨_, _, hdu, hdu', heq⟩
  have hdv : HasDerivWithinAt (fun s ↦ C (u' s) + B (u s))
      (C (u'' t) + B (u' t)) (Set.Ici 0) t :=
    (C.hasFDerivAt.comp_hasDerivWithinAt t (hdu' t ht)).add
      (B.hasFDerivAt.comp_hasDerivWithinAt t (hdu t ht))
  have hdC : HasDerivWithinAt (fun s ↦ C.deformedNorm (u s) ^ 2)
      (2 * ⟪C (u t), u' t⟫_ℝ) (Set.Ici 0) t :=
    hasDerivWithinAt_deformedNorm_sq hC_sa hC_pos (hdu t ht)
  have hdAinv : HasDerivWithinAt
      (fun s ↦ (Ring.inverse A).deformedNorm (C (u' s) + B (u s)) ^ 2)
      (2 * ⟪Ring.inverse A (C (u' t) + B (u t)), C (u'' t) + B (u' t)⟫_ℝ) (Set.Ici 0) t :=
    hasDerivWithinAt_deformedNorm_sq
      (u := fun s ↦ C (u' s) + B (u s)) (u' := fun s ↦ C (u'' s) + B (u' s))
      hA.ringInverse.nonneg.isSelfAdjoint hA.ringInverse.nonneg hdv
  have hdsum := (hdC.add hdAinv).const_mul (1 / 2 : ℝ)
  set w : H := Ring.inverse A (C (u' t) + B (u t))
  have hCu'' : C (u'' t) + B (u' t) = f t - A (u t) := eq_sub_of_add_eq (heq t ht)
  have hwA : ⟪w, A (u t)⟫_ℝ = ⟪C (u t), u' t⟫_ℝ + ⟪B (u t), u t⟫_ℝ := by
    calc ⟪w, A (u t)⟫_ℝ
        = ⟪A (u t), w⟫_ℝ := real_inner_comm _ _
      _ = ⟪u t, A w⟫_ℝ := inner_selfAdjoint_comm hA.nonneg.isSelfAdjoint (u t) w
      _ = ⟪u t, C (u' t) + B (u t)⟫_ℝ := by
          dsimp only [w]
          rw [apply_ringInverse_self hA]
      _ = ⟪u t, C (u' t)⟫_ℝ + ⟪u t, B (u t)⟫_ℝ := inner_add_right _ _ _
      _ = ⟪C (u t), u' t⟫_ℝ + ⟪B (u t), u t⟫_ℝ := by
          rw [← inner_selfAdjoint_comm hC_sa (u t) (u' t), real_inner_comm (u t) (B (u t))]
  have hval : (1 / 2 : ℝ) * (2 * ⟪C (u t), u' t⟫_ℝ + 2 * ⟪w, C (u'' t) + B (u' t)⟫_ℝ) =
      ⟪f t, w⟫_ℝ - ⟪B (u t), u t⟫_ℝ := by
    rw [hCu'', inner_sub_right, real_inner_comm w (f t), hwA]
    ring
  rwa [hval] at hdsum

end FirstOrderSystem

section BlockOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Block diagonal mass operator `diag(C, A⁻¹)` on `WithLp 2 (H × H)`. -/
noncomputable def blockDiagOp (C A : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp C 0 0 (Ring.inverse A)

/-- Definitional unfolding of `blockDiagOp`. -/
theorem blockDiagOp_def (C A : H →L[ℝ] H) :
    blockDiagOp C A = ContinuousLinearMap.blockOp C 0 0 (Ring.inverse A) :=
  rfl

/-- Pointwise action of `blockDiagOp`. -/
@[simp, grind =]
theorem blockDiagOp_apply (C A : H →L[ℝ] H) (x : WithLp 2 (H × H)) :
    blockDiagOp C A x = WithLp.toLp 2 (C x.fst, Ring.inverse A x.snd) := by
  rw [blockDiagOp_def, ContinuousLinearMap.blockOp_apply]
  simp

/-- Skew-coupled block state operator `[[B, -I], [I, 0]]` on `WithLp 2 (H × H)`. -/
noncomputable def blockStateOp (B : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp B (-1) 1 0

/-- Definitional unfolding of `blockStateOp`. -/
theorem blockStateOp_def (B : H →L[ℝ] H) :
    blockStateOp B = ContinuousLinearMap.blockOp B (-1) 1 0 :=
  rfl

/-- Pointwise action of `blockStateOp`. -/
@[simp, grind =]
theorem blockStateOp_apply (B : H →L[ℝ] H) (x : WithLp 2 (H × H)) :
    blockStateOp B x = WithLp.toLp 2 (B x.fst - x.snd, x.fst) := by
  rw [blockStateOp_def, ContinuousLinearMap.blockOp_apply]
  simp [sub_eq_add_neg]

/-- Block forcing vector `(0, A⁻¹ f)` in `WithLp 2 (H × H)`. -/
noncomputable def blockForcing (A : H →L[ℝ] H) (f : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (0, Ring.inverse A f)

/-- Definitional unfolding of `blockForcing`. -/
theorem blockForcing_def (A : H →L[ℝ] H) (f : H) :
    blockForcing A f = WithLp.toLp 2 (0, Ring.inverse A f) :=
  rfl

/-- Evaluation formula for `blockForcing`. -/
@[simp, grind =]
theorem blockForcing_apply (A : H →L[ℝ] H) (f : H) :
    blockForcing A f = WithLp.toLp 2 (0, Ring.inverse A f) :=
  rfl

/-- Solution predicate on `[0, ∞)` for the abstract first-order evolution equation
`Bop u' + Aop u = bf` in `WithLp 2 (H × H)` with initial value `u(0) = bu₀`. -/
def IsBlockEvolutionSol
    (Bop Aop : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (bf bu bu' : ℝ → WithLp 2 (H × H)) (bu0 : WithLp 2 (H × H)) : Prop :=
  bu 0 = bu0 ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt bu (bu' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), Bop (bu' t) + Aop (bu t) = bf t)

/-- Definitional unfolding of `IsBlockEvolutionSol`. -/
theorem isBlockEvolutionSol_def
    (Bop Aop : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (bf bu bu' : ℝ → WithLp 2 (H × H)) (bu0 : WithLp 2 (H × H)) :
    IsBlockEvolutionSol Bop Aop bf bu bu' bu0 ↔
      bu 0 = bu0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt bu (bu' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Bop (bu' t) + Aop (bu t) = bf t) :=
  Iff.rfl

/-- Characterization of `IsBlockEvolutionSol`. -/
@[simp, grind =]
theorem isBlockEvolutionSol_iff
    (Bop Aop : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (bf bu bu' : ℝ → WithLp 2 (H × H)) (bu0 : WithLp 2 (H × H)) :
    IsBlockEvolutionSol Bop Aop bf bu bu' bu0 ↔
      bu 0 = bu0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt bu (bu' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Bop (bu' t) + Aop (bu t) = bf t) :=
  Iff.rfl

/-- Equivalence between the componentwise first-order system and the block evolution equation
`blockDiagOp C A u' + blockStateOp B u = blockForcing A f` on `WithLp 2 (H × H)`. -/
theorem firstOrderSystem_iff_blockEvolution (C B A : H →L[ℝ] H) (f u v u' v' : ℝ → H)
    (u0 v0 : H) :
    IsFirstOrderSystemSol C B A f u v u' v' u0 v0 ↔
      IsBlockEvolutionSol (blockDiagOp C A) (blockStateOp B) (fun t ↦ blockForcing A (f t))
        (fun t ↦ WithLp.toLp 2 (u t, v t)) (fun t ↦ WithLp.toLp 2 (u' t, v' t))
        (WithLp.toLp 2 (u0, v0)) := by
  rw [isFirstOrderSystemSol_iff, isBlockEvolutionSol_iff]
  let pairEquiv := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  have hsum (s : ℝ) : blockDiagOp C A (WithLp.toLp 2 (u' s, v' s)) +
      blockStateOp B (WithLp.toLp 2 (u s, v s)) =
      WithLp.toLp 2 (C (u' s) + B (u s) - v s, Ring.inverse A (v' s) + u s) := by
    rw [blockDiagOp_apply, blockStateOp_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [add_sub_assoc]
    · simp
  constructor
  · rintro ⟨hu0, hv0, hdu, hdv, heq1, heq2⟩
    refine ⟨WithLp.ofLp_injective 2 (Prod.ext hu0 hv0), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact pairEquiv.hasFDerivAt.comp_hasDerivWithinAt t ((hdu t ht).prodMk (hdv t ht))
    · rw [hsum t, blockForcing_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext (heq1 t ht) (heq2 t ht))
  · rintro ⟨hbu0, hdbu, hbeq⟩
    have h0 : (u 0, v 0) = (u0, v0) := congrArg WithLp.ofLp hbu0
    refine ⟨(Prod.ext_iff.mp h0).1, (Prod.ext_iff.mp h0).2, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hdbu t ht)
    · exact (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hdbu t ht)
    · have hbeq_t := hbeq t ht
      rw [hsum t, blockForcing_apply] at hbeq_t
      exact (Prod.ext_iff.mp (congrArg WithLp.ofLp hbeq_t)).1
    · have hbeq_t := hbeq t ht
      rw [hsum t, blockForcing_apply] at hbeq_t
      exact (Prod.ext_iff.mp (congrArg WithLp.ofLp hbeq_t)).2

end BlockOperators

section BlockPositivityAndNorms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic form of the skew-coupled state operator:
`⟪x, blockStateOp B x⟫_ℝ = ⟪x.fst, B x.fst⟫_ℝ`. -/
theorem inner_blockStateOp_self (B : H →L[ℝ] H) (x : WithLp 2 (H × H)) :
    ⟪x, blockStateOp B x⟫_ℝ = ⟪x.fst, B x.fst⟫_ℝ := by
  rw [blockStateOp_def, ContinuousLinearMap.inner_blockOp_apply]
  simp only [neg_apply, one_apply_eq_self, zero_apply, inner_neg_right, inner_zero_right, add_zero]
  rw [real_inner_comm x.snd x.fst]
  ring

/-- Nonnegativity of the quadratic form `⟪x, blockStateOp B x⟫_ℝ` whenever `B` is positive
semidefinite (`∀ z, 0 ≤ ⟪B z, z⟫_ℝ`), including the undamped case `B = 0`. -/
theorem inner_blockStateOp_self_nonneg {B : H →L[ℝ] H} (hB : ∀ z : H, 0 ≤ ⟪B z, z⟫_ℝ)
    (x : WithLp 2 (H × H)) : 0 ≤ ⟪x, blockStateOp B x⟫_ℝ := by
  rw [inner_blockStateOp_self, real_inner_comm]
  exact hB x.fst

/-- Explicit inverse `(diag(C, A⁻¹))⁻¹ = diag(C⁻¹, A)` for strictly positive `C` and `A`. -/
theorem ringInverse_blockDiagOp {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) :
    Ring.inverse (blockDiagOp C A) = ContinuousLinearMap.blockOp (Ring.inverse C) 0 0 A := by
  rw [blockDiagOp_def]
  have hmul : ContinuousLinearMap.blockOp C (0 : H →L[ℝ] H) 0 (Ring.inverse A) *
      ContinuousLinearMap.blockOp (Ring.inverse C) (0 : H →L[ℝ] H) 0 A = 1 := by
    rw [ContinuousLinearMap.blockOp_mul_blockOp]
    simp only [← ContinuousLinearMap.mul_def, mul_zero, zero_mul, add_zero, zero_add,
      Ring.mul_inverse_cancel C hC.isUnit, Ring.inverse_mul_cancel A hA.isUnit,
      ContinuousLinearMap.blockOp_one]
  have hinv : ContinuousLinearMap.blockOp (Ring.inverse C) (0 : H →L[ℝ] H) 0 A *
      ContinuousLinearMap.blockOp C (0 : H →L[ℝ] H) 0 (Ring.inverse A) = 1 := by
    rw [ContinuousLinearMap.blockOp_mul_blockOp]
    simp only [← ContinuousLinearMap.mul_def, mul_zero, zero_mul, add_zero, zero_add,
      Ring.inverse_mul_cancel C hC.isUnit, Ring.mul_inverse_cancel A hA.isUnit,
      ContinuousLinearMap.blockOp_one]
  exact Ring.inverse_unit
    ⟨ContinuousLinearMap.blockOp C 0 0 (Ring.inverse A),
      ContinuousLinearMap.blockOp (Ring.inverse C) 0 0 A, hmul, hinv⟩

variable [CompleteSpace H]

private lemma isSelfAdjoint_ringInverse {D : H →L[ℝ] H} (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (Ring.inverse D) := by
  by_cases hu : IsUnit D
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    have hmul : (u : H →L[ℝ] H) * star (↑u⁻¹ : H →L[ℝ] H) = 1 := by
      calc (u : H →L[ℝ] H) * star (↑u⁻¹ : H →L[ℝ] H)
          = star (u : H →L[ℝ] H) * star (↑u⁻¹ : H →L[ℝ] H) := by rw [hD.star_eq]
        _ = star ((↑u⁻¹ : H →L[ℝ] H) * (u : H →L[ℝ] H)) := (star_mul _ _).symm
        _ = 1 := by rw [u.inv_mul, star_one]
    exact (left_inv_eq_right_inv u.inv_mul hmul).symm
  · rw [Ring.inverse_non_unit D hu, IsSelfAdjoint, star_zero]

/-- `blockDiagOp C A` is self-adjoint whenever `C` and `A` are self-adjoint. -/
theorem isSelfAdjoint_blockDiagOp {C A : H →L[ℝ] H}
    (hC : IsSelfAdjoint C) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (blockDiagOp C A) := by
  rw [blockDiagOp_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨hC, isSelfAdjoint_ringInverse hA, (map_zero ContinuousLinearMap.adjoint).symm⟩

/-- `blockDiagOp C A` is strictly positive whenever `C` and `A` are strictly positive. -/
theorem isStrictlyPositive_blockDiagOp {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) :
    IsStrictlyPositive (blockDiagOp C A) := by
  rw [blockDiagOp_def]
  have hadj : (0 : H →L[ℝ] H).adjoint = 0 := map_zero _
  have hblk : ContinuousLinearMap.blockOp C (0 : H →L[ℝ] H) 0 (Ring.inverse A) =
      ContinuousLinearMap.blockOp C 0 (0 : H →L[ℝ] H).adjoint (Ring.inverse A) := by
    rw [hadj]
  rw [hblk, ContinuousLinearMap.isStrictlyPositive_blockOp_iff_11]
  refine ⟨hC, ?_⟩
  have hschur : ContinuousLinearMap.opSchurComplement11 (Ring.inverse C) (0 : H →L[ℝ] H)
      (0 : H →L[ℝ] H).adjoint (Ring.inverse A) = Ring.inverse A := by
    ext x
    simp
  rw [hschur]
  exact hA.ringInverse

private lemma blockOp_diag_nonneg {D₁ D₂ : H →L[ℝ] H} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) :
    0 ≤ ContinuousLinearMap.blockOp D₁ (0 : H →L[ℝ] H) 0 D₂ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
    ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp h₁).isSelfAdjoint,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp h₂).isSelfAdjoint,
      (map_zero ContinuousLinearMap.adjoint).symm⟩, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
    ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero]
  have h1x : 0 ≤ ⟪x.fst, D₁ x.fst⟫_ℝ := by
    simpa only [RCLike.re_to_real] using ContinuousLinearMap.re_deformedInner_self_nonneg h₁ x.fst
  have h2x : 0 ≤ ⟪x.snd, D₂ x.snd⟫_ℝ := by
    simpa only [RCLike.re_to_real] using ContinuousLinearMap.re_deformedInner_self_nonneg h₂ x.snd
  exact add_nonneg h1x h2x

private lemma blockOp_diag_deformedNorm_sq {D₁ D₂ : H →L[ℝ] H} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂)
    (x : WithLp 2 (H × H)) :
    (ContinuousLinearMap.blockOp D₁ (0 : H →L[ℝ] H) 0 D₂).deformedNorm x ^ 2 =
      D₁.deformedNorm x.fst ^ 2 + D₂.deformedNorm x.snd ^ 2 := by
  rw [deformedNorm_sq_eq_inner (blockOp_diag_nonneg h₁ h₂) x,
    deformedNorm_sq_eq_inner h₁ x.fst, deformedNorm_sq_eq_inner h₂ x.snd]
  have hcomm : ⟪(ContinuousLinearMap.blockOp D₁ (0 : H →L[ℝ] H) 0 D₂) x, x⟫_ℝ =
      ⟪x, (ContinuousLinearMap.blockOp D₁ (0 : H →L[ℝ] H) 0 D₂) x⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero]
  rw [real_inner_comm x.fst, real_inner_comm x.snd]

/-- Squared `blockDiagOp C A`-energy norm decomposition on `WithLp 2 (H × H)`. -/
theorem blockDiagOp_deformedNorm_sq {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) (x : WithLp 2 (H × H)) :
    (blockDiagOp C A).deformedNorm x ^ 2 =
      C.deformedNorm x.fst ^ 2 + (Ring.inverse A).deformedNorm x.snd ^ 2 := by
  rw [blockDiagOp_def]
  exact blockOp_diag_deformedNorm_sq hC.nonneg hA.ringInverse.nonneg x

/-- `blockDiagOp C A`-energy norm formula on `WithLp 2 (H × H)`. -/
theorem blockDiagOp_deformedNorm {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) (x : WithLp 2 (H × H)) :
    (blockDiagOp C A).deformedNorm x =
      Real.sqrt (C.deformedNorm x.fst ^ 2 + (Ring.inverse A).deformedNorm x.snd ^ 2) := by
  rw [← blockDiagOp_deformedNorm_sq hC hA x,
    Real.sqrt_sq (ContinuousLinearMap.deformedNorm_nonneg _ _)]

/-- Squared inverse-block energy norm of the forcing vector `(0, A⁻¹ f)`. -/
theorem ringInverse_blockDiagOp_deformedNorm_sq {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) (f : H) :
    (Ring.inverse (blockDiagOp C A)).deformedNorm (blockForcing A f) ^ 2 =
      (Ring.inverse A).deformedNorm f ^ 2 := by
  rw [ringInverse_blockDiagOp hC hA,
    blockOp_diag_deformedNorm_sq hC.ringInverse.nonneg hA.nonneg (blockForcing A f)]
  simp only [blockForcing_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    ContinuousLinearMap.deformedNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [deformedNorm_sq_eq_inner hA.nonneg (Ring.inverse A f), apply_ringInverse_self hA f,
    real_inner_comm, ← deformedNorm_sq_eq_inner hA.ringInverse.nonneg f]

/-- Inverse-block energy norm of the forcing vector `(0, A⁻¹ f)`. -/
theorem ringInverse_blockDiagOp_deformedNorm {C A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A) (f : H) :
    (Ring.inverse (blockDiagOp C A)).deformedNorm (blockForcing A f) =
      (Ring.inverse A).deformedNorm f :=
  (sq_eq_sq₀ (ContinuousLinearMap.deformedNorm_nonneg _ _)
    (ContinuousLinearMap.deformedNorm_nonneg _ _)).mp
    (ringInverse_blockDiagOp_deformedNorm_sq hC hA f)

end BlockPositivityAndNorms

section ContinuousAPrioriEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma continuous_deformedNorm
    (D : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) :
    Continuous fun z ↦ D.deformedNorm z := by
  have hfun : (fun z ↦ D.deformedNorm z) = fun z ↦ Real.sqrt ⟪z, D z⟫_ℝ := by
    ext z
    rw [ContinuousLinearMap.deformedNorm_def, ContinuousLinearMap.deformedInner_apply,
      RCLike.re_to_real]
  rw [hfun]
  exact (continuous_id.inner D.continuous).sqrt

/-- Continuous energy a priori estimate for the abstract first-order evolution equation
`Bop u' + Aop u = bf` on `[0, t]` when `Bop` is strictly positive and `Aop` is nonnegative
in quadratic form (`0 ≤ ⟪Aop z, z⟫_ℝ`). -/
theorem blockEvolution_apriori_estimate
    {Bop Aop : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hBop : IsStrictlyPositive Bop)
    (hAop : ∀ z : WithLp 2 (H × H), 0 ≤ ⟪Aop z, z⟫_ℝ)
    {bf bu bu' : ℝ → WithLp 2 (H × H)} {bu0 : WithLp 2 (H × H)}
    (hsol : IsBlockEvolutionSol Bop Aop bf bu bu' bu0)
    (hbf : ContinuousOn bf (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Bop.deformedNorm (bu t) ≤
      Bop.deformedNorm bu0 + ∫ s in (0 : ℝ)..t, (Ring.inverse Bop).deformedNorm (bf s) := by
  rcases (isBlockEvolutionSol_iff Bop Aop bf bu bu' bu0).mp hsol with ⟨hbu0, hderiv, heq⟩
  have hbu_cont : ContinuousOn bu (Set.Ici 0) :=
    fun r hr ↦ (hderiv r hr).continuousWithinAt
  have hbu' : ContinuousOn bu' (Set.Ici 0) := by
    have hcont_rhs : ContinuousOn (fun r ↦ Ring.inverse Bop (bf r - Aop (bu r))) (Set.Ici 0) :=
      (Ring.inverse Bop).continuous.comp_continuousOn
        (hbf.sub (Aop.continuous.comp_continuousOn hbu_cont))
    refine hcont_rhs.congr fun r hr ↦ ?_
    have hBeq : Bop (bu' r) = bf r - Aop (bu r) := eq_sub_of_add_eq (heq r hr)
    calc bu' r = Ring.inverse Bop (Bop (bu' r)) := (ringInverse_apply_self hBop (bu' r)).symm
      _ = Ring.inverse Bop (bf r - Aop (bu r)) := by rw [hBeq]
  set φ : ℝ → ℝ := fun r ↦ (Ring.inverse Bop).deformedNorm (bf r)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    (continuous_deformedNorm (Ring.inverse Bop)).comp_continuousOn hbf
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    exact hφ_cont.mono Set.Icc_subset_Ici_self
  set I : ℝ := ∫ s in (0 : ℝ)..t, φ s
  have hbound : ∀ ε : ℝ, 0 < ε →
      Bop.deformedNorm (bu t) ≤ Real.sqrt (Bop.deformedNorm bu0 ^ 2 + ε ^ 2) + I := by
    intro ε hε
    have hε_ne : ε ≠ 0 := hε.ne'
    set g : ℝ → ℝ := fun r ↦ Real.sqrt (Bop.deformedNorm (bu r) ^ 2 + ε ^ 2)
    set g' : ℝ → ℝ := fun r ↦ ⟪Bop (bu r), bu' r⟫_ℝ / g r
    have hg_cont_ici : ContinuousOn g (Set.Ici 0) :=
      (((continuous_deformedNorm Bop).comp_continuousOn hbu_cont).pow 2).add
        continuousOn_const |>.sqrt
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      hg_cont_ici.mono Set.Icc_subset_Ici_self
    have hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) t, HasDerivWithinAt g (g' r) (Set.Ioi r) r := by
      intro r hr
      have hsub : Set.Ioi r ⊆ Set.Ici (0 : ℝ) :=
        Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hr.1.le)
      have hbu_r : HasDerivWithinAt bu (bu' r) (Set.Ioi r) r :=
        (hderiv r hr.1.le).mono hsub
      exact hasDerivWithinAt_sqrt_deformedNorm_sq_add_sq
        hBop.nonneg.isSelfAdjoint hBop.nonneg hε_ne hbu_r
    have hg'_cont : ContinuousOn g' (Set.Ici 0) := by
      refine ContinuousOn.div
        ((Bop.continuous.comp_continuousOn hbu_cont).inner hbu') hg_cont_ici fun r _ ↦ ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht]
      exact hg'_cont.mono Set.Icc_subset_Ici_self
    have hle : ∀ r ∈ Set.Icc (0 : ℝ) t, g' r ≤ φ r := by
      intro r hr
      have hr_mem : r ∈ Set.Ici (0 : ℝ) := hr.1
      have hgr_pos : 0 < g r := Real.sqrt_pos.mpr (by positivity)
      have hnorm_le : Bop.deformedNorm (bu r) ≤ g r := by
        calc Bop.deformedNorm (bu r)
            = Real.sqrt (Bop.deformedNorm (bu r) ^ 2) :=
                (Real.sqrt_sq (ContinuousLinearMap.deformedNorm_nonneg Bop (bu r))).symm
          _ ≤ Real.sqrt (Bop.deformedNorm (bu r) ^ 2 + ε ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
      have hBop_bu' : Bop (bu' r) = bf r - Aop (bu r) := eq_sub_of_add_eq (heq r hr_mem)
      have hinner_le : ⟪Bop (bu r), bu' r⟫_ℝ ≤ φ r * g r := by
        calc ⟪Bop (bu r), bu' r⟫_ℝ
            = ⟪bu r, Bop (bu' r)⟫_ℝ :=
                inner_selfAdjoint_comm hBop.nonneg.isSelfAdjoint (bu r) (bu' r)
          _ = ⟪bu r, bf r - Aop (bu r)⟫_ℝ := by rw [hBop_bu']
          _ = ⟪bf r, bu r⟫_ℝ - ⟪Aop (bu r), bu r⟫_ℝ := by
              rw [inner_sub_right, real_inner_comm (bu r) (bf r),
                real_inner_comm (bu r) (Aop (bu r))]
          _ ≤ ⟪bf r, bu r⟫_ℝ := sub_le_self _ (hAop (bu r))
          _ ≤ φ r * Bop.deformedNorm (bu r) :=
              inner_le_ringInverse_deformedNorm_mul hBop (bf r) (bu r)
          _ ≤ φ r * g r :=
              mul_le_mul_of_nonneg_left hnorm_le (ContinuousLinearMap.deformedNorm_nonneg _ _)
      exact (div_le_iff₀ hgr_pos).mpr hinner_le
    have hftc : ∫ r in (0 : ℝ)..t, g' r = g t - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv hg'_int
    have hmono : ∫ r in (0 : ℝ)..t, g' r ≤ I :=
      intervalIntegral.integral_mono_on ht hg'_int hφ_int hle
    have hgt_le : Bop.deformedNorm (bu t) ≤ g t := by
      calc Bop.deformedNorm (bu t)
          = Real.sqrt (Bop.deformedNorm (bu t) ^ 2) :=
              (Real.sqrt_sq (ContinuousLinearMap.deformedNorm_nonneg Bop (bu t))).symm
        _ ≤ Real.sqrt (Bop.deformedNorm (bu t) ^ 2 + ε ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hg0 : g 0 = Real.sqrt (Bop.deformedNorm bu0 ^ 2 + ε ^ 2) := by
      simp only [g, hbu0]
    linarith
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (Bop.deformedNorm (bu t) - (Bop.deformedNorm bu0 + I)) / 2
  have hδ_def : δ = (Bop.deformedNorm (bu t) - (Bop.deformedNorm bu0 + I)) / 2 := rfl
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  have hsqrt_le : Real.sqrt (Bop.deformedNorm bu0 ^ 2 + δ ^ 2) ≤ Bop.deformedNorm bu0 + δ := by
    rw [Real.sqrt_le_iff]
    exact ⟨add_nonneg (ContinuousLinearMap.deformedNorm_nonneg Bop bu0) hδ.le,
      by nlinarith [ContinuousLinearMap.deformedNorm_nonneg Bop bu0]⟩
  linarith [hbound δ hδ, hδ_def, hsqrt_le]

omit [CompleteSpace H] in
/-- Automatic continuity on `[0, ∞)` of the derivatives `u'` and `v'` for a solution of the
first-order evolutionary system when `C` and `A` are strictly positive and `f` is continuous on
`[0, ∞)`. -/
theorem continuousOn_deriv_of_firstOrderSystemSol
    {C B A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C) (hA : IsStrictlyPositive A)
    {f u v u' v' : ℝ → H} {u0 v0 : H}
    (hsol : IsFirstOrderSystemSol C B A f u v u' v' u0 v0)
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn u' (Set.Ici 0) ∧ ContinuousOn v' (Set.Ici 0) := by
  rcases (isFirstOrderSystemSol_iff C B A f u v u' v' u0 v0).mp hsol with
    ⟨_, _, hdu, hdv, heq1, heq2⟩
  have hu_cont : ContinuousOn u (Set.Ici 0) := fun s hs ↦ (hdu s hs).continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Ici 0) := fun s hs ↦ (hdv s hs).continuousWithinAt
  have hu'_eq : Set.EqOn u' (fun s ↦ Ring.inverse C (v s - B (u s))) (Set.Ici 0) := by
    intro s hs
    have hCeq : C (u' s) = v s - B (u s) := eq_sub_of_add_eq (sub_eq_zero.mp (heq1 s hs))
    calc u' s
        = Ring.inverse C (C (u' s)) := (ringInverse_apply_self hC (u' s)).symm
      _ = Ring.inverse C (v s - B (u s)) := by rw [hCeq]
  have hv'_eq : Set.EqOn v' (fun s ↦ f s - A (u s)) (Set.Ici 0) := by
    intro s hs
    have hAeq : Ring.inverse A (v' s) = Ring.inverse A (f s) - u s :=
      eq_sub_of_add_eq (heq2 s hs)
    calc v' s
        = A (Ring.inverse A (v' s)) := (apply_ringInverse_self hA (v' s)).symm
      _ = A (Ring.inverse A (f s) - u s) := by rw [hAeq]
      _ = A (Ring.inverse A (f s)) - A (u s) := map_sub A _ _
      _ = f s - A (u s) := by rw [apply_ringInverse_self hA]
  refine ⟨?_, ?_⟩
  · exact ((Ring.inverse C).continuous.comp_continuousOn
      (hv_cont.sub (B.continuous.comp_continuousOn hu_cont))).congr hu'_eq
  · exact (hf.sub (A.continuous.comp_continuousOn hu_cont)).congr hv'_eq

/-- Continuous energy a priori estimate for the coupled first-order evolutionary system on
`[0, t]`, holding for any positive semidefinite operator `B` (`∀ z, 0 ≤ ⟪B z, z⟫_ℝ`, including
the undamped case `B = 0`). -/
theorem firstOrderSystem_apriori_estimate
    {C B A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C)
    (hB : ∀ z : H, 0 ≤ ⟪B z, z⟫_ℝ)
    (hA : IsStrictlyPositive A)
    {f u v u' v' : ℝ → H} {u0 v0 : H}
    (hsol : IsFirstOrderSystemSol C B A f u v u' v' u0 v0)
    (hf : ContinuousOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (C.deformedNorm (u t) ^ 2 + (Ring.inverse A).deformedNorm (v t) ^ 2) ≤
      Real.sqrt (C.deformedNorm u0 ^ 2 + (Ring.inverse A).deformedNorm v0 ^ 2) +
        ∫ s in (0 : ℝ)..t, (Ring.inverse A).deformedNorm (f s) := by
  have hBop : IsStrictlyPositive (blockDiagOp C A) := isStrictlyPositive_blockDiagOp hC hA
  have hAop : ∀ z : WithLp 2 (H × H), 0 ≤ ⟪blockStateOp B z, z⟫_ℝ := by
    intro z
    rw [real_inner_comm]
    exact inner_blockStateOp_self_nonneg hB z
  have hbsol := (firstOrderSystem_iff_blockEvolution C B A f u v u' v' u0 v0).mp hsol
  have hbf : ContinuousOn (fun s ↦ blockForcing A (f s)) (Set.Ici 0) :=
    (WithLp.prod_continuous_toLp 2 H H).comp_continuousOn
      (continuousOn_const.prodMk ((Ring.inverse A).continuous.comp_continuousOn hf))
  have hest := blockEvolution_apriori_estimate hBop hAop hbsol hbf ht
  rw [blockDiagOp_deformedNorm hC hA, blockDiagOp_deformedNorm hC hA] at hest
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hest
  have hint : (∫ s in (0 : ℝ)..t,
      (Ring.inverse (blockDiagOp C A)).deformedNorm (blockForcing A (f s))) =
      ∫ s in (0 : ℝ)..t, (Ring.inverse A).deformedNorm (f s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact ringInverse_blockDiagOp_deformedNorm hC hA (f s)
  rwa [hint] at hest

/-- Continuous first-order energy a priori estimate for the second-order Cauchy problem
`C u'' + B u' + A u = f` with `u(0) = u₀`, `u'(0) = u'₀` on `[0, t]`, holding for any positive
semidefinite operator `B` (`∀ z, 0 ≤ ⟪B z, z⟫_ℝ`, including `B = 0`). -/
theorem secondOrder_firstOrderEnergy_estimate
    {C B A : H →L[ℝ] H}
    (hC : IsStrictlyPositive C)
    (hB : ∀ z : H, 0 ≤ ⟪B z, z⟫_ℝ)
    (hA : IsStrictlyPositive A)
    {f u u' u'' : ℝ → H} {u0 u'0 : H}
    (hsol : IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0)
    (hf : ContinuousOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (C.deformedNorm (u t) ^ 2 +
        (Ring.inverse A).deformedNorm (C (u' t) + B (u t)) ^ 2) ≤
      Real.sqrt (C.deformedNorm u0 ^ 2 +
          (Ring.inverse A).deformedNorm (C u'0 + B u0) ^ 2) +
        ∫ s in (0 : ℝ)..t, (Ring.inverse A).deformedNorm (f s) :=
  firstOrderSystem_apriori_estimate hC hB hA
    (firstOrderSystem_of_secondOrder hA hsol) hf ht

end ContinuousAPrioriEstimates

end Papers.arxiv_2303_00421
