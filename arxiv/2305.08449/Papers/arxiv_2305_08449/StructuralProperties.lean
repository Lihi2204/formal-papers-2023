module

public import Papers.arxiv_2305_08449.CommutingFlows
public import Papers.arxiv_2305_08449.GeneralizedDeformation
public import Papers.arxiv_2305_08449.LaxIntegrability

import Mathlib.Tactic.Ring

/-!
# Generalized Integrable Properties and Structural Discussion

This module formalizes:
1. **Generalized Lax integrability and commuting hierarchies (`arXiv:2305.08449v1`, Section 4,
   line 352)**: *"These two results grant a straightforward generalization of all the results of
   Section 2 and Section 3, establishing the validity of the generalized deformation algorithm."*
   We lift Propositions 2 and 4 to `(x, t)`-jet differential operators and non-evolutionary PDEs
   `F : ω → MvPolynomial (κ × ℕ × ℕ) R`, and generalize Proposition 5, Lemma 6, and Proposition 7
   to arbitrary spatial-jet conserved densities `ρ : MvPolynomial (κ × ℕ) R` (as required for the
   KdV conserved density `ρ = (1/2) u_x^2 - u^3`).
2. **Structural discussion (`arXiv:2305.08449v1`, Section 5, lines 417–420)**:
   * Dimensional reduction to the undeformed `(1+1)`-dimensional equation when auxiliary derivatives
     vanish (`deformedTimeDeriv_eq_deformJetPoly_iff_of_aux_eq_zero`,
     `deformBijetPoly_eq_base_of_aux_eq_zero`, `genDeformedEquation_eq_iff_of_aux_eq_zero`).
   * Loss of formal skew-adjointness of `L̂` and `L̂_gen` (`formalAdjointFirstOrder`,
     `isFormalSkewAdjoint_deformedSpatialDeriv_iff`,
     `isFormalSkewAdjoint_genDeformedSpatialDeriv_iff`,
     `exists_not_isFormalSkewAdjoint_deformedSpatialDeriv`).

(Conservation-failure obstructions `\label{eq:consfail}` and formal `$L^2$` integration by parts
on `[0, 1]^2` reside in `Papers.arxiv_2305_08449.ConservationFailure`.)

## Source correspondence

* Generalized Section 2 & Section 3 (Section 4, line 352):
  `genDeformedLax_compatibility_of_order_le_one`,
  `genDeformedLax_compatibility_of_order_le_one_multi`,
  `oreMapDeriv_deformBijetDiffOp_eq`, `genJetLaxResidual`, `deformBijetDiffOp_genJetLaxResidual_eq`,
  `genDeformedLaxEquation_of_undeformedLaxEquation`, `genDeformedLaxEquation_iff`,
  `genDeformedLaxEquation_of_order_le_one_multi`,
  `genDeformedLaxEquation_iff_of_order_le_one_multi`,
  `genDeformedLaxEquation_iff_of_order_le_one`, `exists_genDeformed_higherOrder_lax_failure`,
  `jetTotalDerivT_flux_sub_eq_zero_of_jetDensity`, `gen_deformedTimeDeriv_flow_sub_eq_zero`,
  `gen_lie_deformedTimeDeriv_apply_eq_zero`, `gen_lie_timeDeriv_apply_eq_zero_of_constantCoeff`,
  `gen_lie_timeDeriv_apply_eq_zero`,
  `gen_lie_timeDeriv_apply_eq_zero_of_order_le_one_of_constantCoeff`,
  `gen_lie_timeDeriv_apply_eq_zero_of_order_le_one`,
  `exists_genDeformed_higherOrder_flow_chain_failure`.
* Dimensional reduction (Section 5, lines 417–418):
  `deformedTimeDeriv_eq_deformJetPoly_iff_of_aux_eq_zero`,
  `deformBijetPoly_eq_base_of_aux_eq_zero`, `genDeformedEquation_eq_iff_of_aux_eq_zero`.
* Loss of skew-adjointness (Section 5, lines 419–420):
  `formalAdjointFirstOrder`, `deformedSpatialDeriv_add_formalAdjoint`,
  `isFormalSkewAdjoint_deformedSpatialDeriv_iff`, `genDeformedSpatialDeriv_add_formalAdjoint`,
  `isFormalSkewAdjoint_genDeformedSpatialDeriv_iff`,
  `exists_not_isFormalSkewAdjoint_deformedSpatialDeriv`.

## Formalization notes

* As noted in `Papers.arxiv_2305_08449.GeneralizedDeformation`, the unrestricted Section 4
  claim `[L̂, T̂] = 0` and its chain rule `T̂ f̄ = (∂_t f)̄` fail in general for higher-order
  conservation laws; consequently both the coefficientwise Lax chain rule `T̂(M̄) = (∂_t M)̄`
  (`exists_genDeformed_higherOrder_lax_failure`) and the deformed-flow chain rule
  `T̂ Ḡ = (∂_t G)̄` (`exists_genDeformed_higherOrder_flow_chain_failure`) admit higher-order
  counterexamples, while the positive generalized Lax and commuting-flow theorems hold
  non-circularly for order-`≤ 1` spatial conserved densities with Jacobian regularity (or
  whenever `[L̂, T̂] = 0`).
* None in Section 5 (dimensional reduction / skew-adjointness).
-/

public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation PseudoDifferential

private theorem pderiv_lie_eq_zero_fin3 (i j : Fin 3) :
    ⁅(pderiv (R := ℚ) i : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
      pderiv (R := ℚ) j⁆ = 0 := by
  apply Derivation.ext
  intro p
  rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) i j p, sub_self, zero_apply]

section GeneralizedLax

variable {R A κ ι ω : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Generalized Lax compatibility for first-order densities (Section 4 & Proposition 2)**: for
a `(2+1)`-dimensional generalized deformation with order-`≤ 1` density `ρ₀(u, u_x)` satisfying the
implicit-function regularity condition and `[L, T]` compatibility hypotheses of
`lie_genDeformedOperators_eq_zero_of_order_le_one`, any linear system `M ψ = 0`, `T ψ = N ψ` implies
the Lax compatibility equation `(T(M) - [N, M]) ψ = 0`. -/
theorem genDeformedLax_compatibility_of_order_le_one [DecidableEq κ]
    (dt dx dy : Derivation R A A)
    (ρ₀ : MvPolynomial (κ × ℕ) R) (J : MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u L T)
    (hT : T = genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxy : ⁅dx, dy⁆ = 0)
    (hty : ⁅dt, dy⁆ = 0)
    (hρ₀ : ρ₀ ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : IsBijetConservationLaw (embedBijetZero ρ₀) J)
    (hreg :
      IsRegular
        (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)))
    {M N : DiffOp L} {ψ : A}
    (hM : evalDiffOp L M ψ = 0)
    (hpsi : T ψ = evalDiffOp L N ψ) :
    evalDiffOp L (oreMapDeriv T M - ⁅N, M⁆) ψ = 0 :=
  evalDiffOp_laxResidual_eq_zero_of_linearSystem
    (lie_genDeformedOperators_eq_zero_of_order_le_one dt dx dy ρ₀ J u L T
      hL hT hxt hxy hty hρ₀ hcons hreg)
    hM hpsi

/-- **Generalized Lax compatibility in arbitrary `(D+1)` dimensions modulo `F = 0`** (Section 4
& Proposition 2): for `[Fintype ι] [DecidableEq ι]` under on-shell order-`≤ 1` conservation laws
and determinant regularity, any linear system `M ψ = 0`, `T ψ = N ψ` satisfies
`(T(M) - [N, M]) ψ = 0`. -/
theorem genDeformedLax_compatibility_of_order_le_one_multi
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ : ι → MvPolynomial (κ × ℕ) R) (J : ι → MvPolynomial (κ × ℕ × ℕ) R)
    (F : ω → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : ∀ α, IsBijetConservationLawMod F (embedBijetZero (ρ₀ α)) (J α))
    (hsol : ∀ w : ω, deformBijetPoly L T u (F w) = 0)
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    {M N : DiffOp L} {ψ : A}
    (hM : evalDiffOp L M ψ = 0)
    (hpsi : T ψ = evalDiffOp L N ψ) :
    evalDiffOp L (oreMapDeriv T M - ⁅N, M⁆) ψ = 0 :=
  evalDiffOp_laxResidual_eq_zero_of_linearSystem
    (lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dt dx daux ρ₀ J F u L T
      hL hT hxt hxaux htaux haux hρ₀ hcons hsol hreg)
    hM hpsi

/-- **Generalized coefficientwise chain rule for `(x, t)`-jet differential operators**: if
`⁅L, T⁆ = 0`, then `T(deformBijetDiffOp L T u M) = deformBijetDiffOp L T u (∂_t M)`. -/
theorem oreMapDeriv_deformBijetDiffOp_eq
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    (M : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
      deformBijetDiffOp L T u (oreMapDeriv bijetTotalDerivT M) := by
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  rw [coeff_oreMapDeriv, coeff_deformBijetDiffOp, coeff_deformBijetDiffOp, coeff_oreMapDeriv,
    apply_deformBijetPoly_right hLT]

private theorem deformBijetDiffOp_lie (L T : Derivation R A A) (u : κ → A)
    (N M : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) :
    deformBijetDiffOp L T u ⁅N, M⁆ =
      ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- The universal `(x, t)`-jet Lax residual `∂_t M - [N, M]` for differential operators `M, N`
with general `(x, t)`-jet coefficients (covering non-evolutionary PDEs in Section 4). -/
@[expose] noncomputable def genJetLaxResidual
    (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) :
    DiffOp (bijetTotalDerivX (R := R) (κ := κ)) :=
  oreMapDeriv bijetTotalDerivT M - ⁅N, M⁆

theorem genJetLaxResidual_def (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) :
    genJetLaxResidual M N = oreMapDeriv bijetTotalDerivT M - ⁅N, M⁆ :=
  rfl

/-- Deformation of the generalized Lax residual: if `⁅L, T⁆ = 0`, then
`T(M̄) - [N̄, M̄] = (∂_t M - [N, M])̄`. -/
theorem deformBijetDiffOp_genJetLaxResidual_eq
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) :
    oreMapDeriv T (deformBijetDiffOp L T u M) -
        ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ =
      deformBijetDiffOp L T u (genJetLaxResidual M N) := by
  rw [genJetLaxResidual_def, map_sub, oreMapDeriv_deformBijetDiffOp_eq hLT, deformBijetDiffOp_lie]

/-- **Forward persistence of Lax representations in the generalized algorithm (Section 4)**: if
`⁅L, T⁆ = 0` and `(M, N)` satisfies `∂_t M = [N, M]`, then `T(M̄) = [N̄, M̄]`. -/
theorem genDeformedLaxEquation_of_undeformedLaxEquation
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    {M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))}
    (hLax : oreMapDeriv bijetTotalDerivT M = ⁅N, M⁆) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
      ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ := by
  rw [oreMapDeriv_deformBijetDiffOp_eq hLT, hLax, deformBijetDiffOp_lie]

/-- **Generalized Lax equivalence for non-evolutionary PDEs (Section 4 & Proposition 4)**: if
`⁅L, T⁆ = 0` and the `∂_x`-differential ideal generated by the coefficients of `∂_t M - [N, M]`
coincides with that generated by `F : ω → MvPolynomial (κ × ℕ × ℕ) R`, then `T(M̄) = [N̄, M̄]` holds
if and only if `u` solves the deformed system `F̄_w = 0` for all `w : ω`. -/
theorem genDeformedLaxEquation_iff
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    {F : ω → MvPolynomial (κ × ℕ × ℕ) R}
    {M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))}
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX (Set.range F)) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
        ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ ↔
      ∀ w : ω, deformBijetPoly L T u (F w) = 0 := by
  let I : Ideal (MvPolynomial (κ × ℕ × ℕ) R) :=
    RingHom.ker (deformBijetPoly L T u : MvPolynomial (κ × ℕ × ℕ) R →+* A)
  have hI : I.IsDifferential bijetTotalDerivX :=
    Ideal.isDifferential_ker fun f ↦ (apply_deformBijetPoly_left L T u f).symm
  have hres :
      oreMapDeriv T (deformBijetDiffOp L T u M) =
          ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ ↔
        ∀ k : ℕ, deformBijetPoly L T u ((genJetLaxResidual M N).coeff k) = 0 := by
    rw [← sub_eq_zero, deformBijetDiffOp_genJetLaxResidual_eq hLT u M N]
    constructor
    · intro h0 k
      simpa [coeff_deformBijetDiffOp] using congrArg (fun P : DiffOp L ↦ P.coeff k) h0
    · intro hk
      refine TauCeti.OreExtension.ext fun k ↦ ?_
      simpa [coeff_deformBijetDiffOp] using hk k
  have h1 :
      (∀ k : ℕ, deformBijetPoly L T u ((genJetLaxResidual M N).coeff k) = 0) ↔
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) ≤ I := by
    rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
    rfl
  have h2 :
      (∀ w : ω, deformBijetPoly L T u (F w) = 0) ↔
        Ideal.differentialSpan bijetTotalDerivX (Set.range F) ≤ I := by
    rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
    rfl
  rw [hres, h1, h2, hLaxEquiv]

private theorem deformBijetPoly_bijetTotalDerivT_embedOrderZero
    (L T : Derivation R A A) (u : κ → A) (g : MvPolynomial κ R) :
    deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero (embedOrderZero g))) =
      T (deformBijetPoly L T u (embedBijetZero (embedOrderZero g))) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [embedBijetZero_def]
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, embedOrderZero_X, embedBijetZero_X, Derivation.leibniz,
      bijetTotalDerivT_X, smul_eq_mul, map_add, hp, deformBijetPoly_X,
      Nat.zero_add, Function.iterate_zero_apply, Function.iterate_one]

private theorem deformBijetDiffOp_genJetLaxResidual_eq_of_orderZero
    (L T : Derivation R A A) (u : κ → A)
    {M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ))}
    (hM0 : ∀ k : ℕ,
      M.coeff k ∈ (embedBijetZero.comp (embedOrderZero (R := R) (κ := κ))).range) :
    oreMapDeriv T (deformBijetDiffOp L T u M) -
        ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ =
      deformBijetDiffOp L T u (genJetLaxResidual M N) := by
  rw [genJetLaxResidual_def, map_sub, deformBijetDiffOp_lie]
  congr 1
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  obtain ⟨g, hg⟩ := hM0 k
  rw [coeff_oreMapDeriv, coeff_deformBijetDiffOp, coeff_deformBijetDiffOp, coeff_oreMapDeriv]
  change T (deformBijetPoly L T u (M.coeff k)) =
    deformBijetPoly L T u (bijetTotalDerivT (M.coeff k))
  rw [← hg]
  exact (deformBijetPoly_bijetTotalDerivT_embedOrderZero L T u g).symm

/-- **Forward generalized Lax equivalence in arbitrary `(D+1)` dimensions for order-`≤ 1`
densities (Section 4 & Proposition 4)**: without assuming `[L, T] = 0` upfront, if `L` and `T`
solve the generalized deformed fixed-point equations with order-`≤ 1` spatial conserved densities
`ρ₀ α` modulo `F = 0`, implicit-function Jacobian determinant regularity holds, `u` solves
`F̄_w = 0`, and the `∂_x`-differential ideal of `genJetLaxResidual M N` equals that of `F`, then
`T(M̄) = [N̄, M̄]`. -/
theorem genDeformedLaxEquation_of_order_le_one_multi
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ : ι → MvPolynomial (κ × ℕ) R) (J : ι → MvPolynomial (κ × ℕ × ℕ) R)
    (F : ω → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ)))
    (hL : L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : ∀ α, IsBijetConservationLawMod F (embedBijetZero (ρ₀ α)) (J α))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX (Set.range F))
    (hsol : ∀ w : ω, deformBijetPoly L T u (F w) = 0) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
      ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ :=
  (genDeformedLaxEquation_iff
    (lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dt dx daux ρ₀ J F u L T
      hL hT hxt hxaux htaux haux hρ₀ hcons hsol hreg)
    u hLaxEquiv).mpr hsol

/-- **Generalized Lax equivalence in arbitrary `(D+1)` dimensions for order-`≤ 1` densities and
order-zero `M` (Section 4 & Proposition 4)**: without assuming `[L, T] = 0` or `F̄_w = 0` upfront,
when every coefficient of `M` depends only on the field variables `u^i`
(`M.coeff k ∈ (embedBijetZero.comp embedOrderZero).range`), `L` and `T` solve the generalized
deformed fixed-point equations with order-`≤ 1` spatial conserved densities `ρ₀ α` modulo `F = 0`,
implicit-function regularity holds, and `genJetLaxResidual M N` generates the same
`∂_x`-differential ideal as `F`, the deformed Lax equation `T(M̄) = [N̄, M̄]` holds if and only if
`F̄_w = 0` for all `w : ω`. -/
theorem genDeformedLaxEquation_iff_of_order_le_one_multi
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ : ι → MvPolynomial (κ × ℕ) R) (J : ι → MvPolynomial (κ × ℕ × ℕ) R)
    (F : ω → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ)))
    (hL : L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : ∀ α, IsBijetConservationLawMod F (embedBijetZero (ρ₀ α)) (J α))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    (hM0 : ∀ k : ℕ,
      M.coeff k ∈ (embedBijetZero.comp (embedOrderZero (R := R) (κ := κ))).range)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX (Set.range F)) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
        ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ ↔
      ∀ w : ω, deformBijetPoly L T u (F w) = 0 := by
  constructor
  · intro hLax
    let I : Ideal (MvPolynomial (κ × ℕ × ℕ) R) :=
      RingHom.ker (deformBijetPoly L T u : MvPolynomial (κ × ℕ × ℕ) R →+* A)
    have hI : I.IsDifferential bijetTotalDerivX :=
      Ideal.isDifferential_ker fun f ↦ (apply_deformBijetPoly_left L T u f).symm
    have hres : ∀ k : ℕ, deformBijetPoly L T u ((genJetLaxResidual M N).coeff k) = 0 := by
      have h0 : deformBijetDiffOp L T u (genJetLaxResidual M N) = 0 := by
        rw [← deformBijetDiffOp_genJetLaxResidual_eq_of_orderZero L T u hM0, sub_eq_zero]
        exact hLax
      intro k
      simpa [coeff_deformBijetDiffOp] using congrArg (fun P : DiffOp L ↦ P.coeff k) h0
    have hle1 :
        Ideal.differentialSpan bijetTotalDerivX
            (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) ≤ I := by
      rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
      exact hres
    rw [hLaxEquiv, Ideal.differentialSpan_le_iff hI, Set.range_subset_iff] at hle1
    exact hle1
  · intro hsol
    exact genDeformedLaxEquation_of_order_le_one_multi dt dx daux ρ₀ J F u L T M N
      hL hT hxt hxaux htaux haux hρ₀ hcons hreg hLaxEquiv hsol

/-- **Generalized Lax equivalence in `(2+1)` dimensions for order-`≤ 1` densities and order-zero
`M` (Section 4 & Proposition 4)**: specialization of
`genDeformedLaxEquation_iff_of_order_le_one_multi` to `ι = Unit` with a single auxiliary
derivation `dy`. -/
theorem genDeformedLaxEquation_iff_of_order_le_one [DecidableEq κ]
    (dt dx dy : Derivation R A A)
    (ρ₀ : MvPolynomial (κ × ℕ) R) (J : MvPolynomial (κ × ℕ × ℕ) R)
    (F : ω → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (M N : DiffOp (bijetTotalDerivX (R := R) (κ := κ)))
    (hL : L = genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u L T)
    (hT : T = genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxy : ⁅dx, dy⁆ = 0)
    (hty : ⁅dt, dy⁆ = 0)
    (hρ₀ : ρ₀ ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : IsBijetConservationLawMod F (embedBijetZero ρ₀) J)
    (hreg :
      IsRegular
        (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)))
    (hM0 : ∀ k : ℕ,
      M.coeff k ∈ (embedBijetZero.comp (embedOrderZero (R := R) (κ := κ))).range)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (genJetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX (Set.range F)) :
    oreMapDeriv T (deformBijetDiffOp L T u M) =
        ⁅deformBijetDiffOp L T u N, deformBijetDiffOp L T u M⁆ ↔
      ∀ w : ω, deformBijetPoly L T u (F w) = 0 := by
  have hyy : ∀ α β : Unit, ⁅(fun _ : Unit ↦ dy) α, (fun _ : Unit ↦ dy) β⁆ = 0 := by
    intro _ _
    ext a
    rw [Derivation.commutator_apply, sub_self, zero_apply]
  refine genDeformedLaxEquation_iff_of_order_le_one_multi dt dx (fun _ : Unit ↦ dy)
    (fun _ ↦ ρ₀) (fun _ ↦ J) F u L T M N hL hT hxt (fun _ ↦ hxy) (fun _ ↦ hty) hyy
    (fun _ ↦ hρ₀) (fun _ ↦ hcons) ?_ hM0 hLaxEquiv
  rwa [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]

/-- **Failure of the Section 4 coefficientwise Lax chain rule for higher-order densities**: on
`A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, the order-two conservation law
`ρ () = u_{xt}`, `J () = u_{tt}` (`∂_t ρ = ∂_x J`) and field `u () = y` admit fixed-point
deformed operators `L = ∂_x + x ∂_y = ∂_x + ρ̄ ∂_y` and `T = ∂_t + y ∂_y = ∂_t + J̄ ∂_y` for
which `T(M̄) = (∂_t M)̄` fails at `M = C (u_x)`. -/
theorem exists_genDeformed_higherOrder_lax_failure :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (M : DiffOp (bijetTotalDerivX (R := ℚ) (κ := Unit))),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ i α, daux α (u i) ≠ 0) ∧
      (∀ α, IsBijetConservationLaw (ρ α) (J α)) ∧
      L = genDeformedSpatialDeriv dx daux ρ u L T ∧
      T = genDeformedTimeDeriv dt daux J u L T ∧
      oreMapDeriv T (deformBijetDiffOp L T u M) ≠
        deformBijetDiffOp L T u (oreMapDeriv bijetTotalDerivT M) := by
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := fun _ ↦ dy
  let ρ : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 1, 1)
  let J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 0, 2)
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ X 2
  let L : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    dx + (X 1 : MvPolynomial (Fin 3) ℚ) • dy
  let T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    dt + (X 2 : MvPolynomial (Fin 3) ℚ) • dy
  let M : DiffOp (bijetTotalDerivX (R := ℚ) (κ := Unit)) :=
    TauCeti.OreExtension.C (X ((), 1, 0))
  have hLX2 : L (X 2) = X 1 := by
    simp [L, dx, dy, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hTX2 : T (X 2) = X 2 := by
    simp [T, dt, dy, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hTX1 : T (X 1) = 0 := by
    simp [T, dt, dy, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  have hL : L = genDeformedSpatialDeriv dx daux ρ u L T := by
    rw [genDeformedSpatialDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [ρ, deformBijetPoly_X, Function.iterate_one, u, hTX2, hLX2, daux]
    rfl
  have hT : T = genDeformedTimeDeriv dt daux J u L T := by
    rw [genDeformedTimeDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [J, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_succ_apply',
      u, hTX2, daux]
    rfl
  refine ⟨dt, dx, daux, ρ, J, u, L, T, M,
    pderiv_lie_eq_zero_fin3 1 0, fun _ ↦ pderiv_lie_eq_zero_fin3 1 2,
    fun _ ↦ pderiv_lie_eq_zero_fin3 0 2, fun _ _ ↦ pderiv_lie_eq_zero_fin3 2 2,
    fun _ _ ↦ by simp [daux, dy, u], fun _ ↦ by simp [ρ, J],
    hL, hT, ?_⟩
  intro heq
  have h0 := congrArg (fun P : DiffOp L ↦ P.coeff 0) heq
  rw [coeff_oreMapDeriv, coeff_deformBijetDiffOp, coeff_deformBijetDiffOp,
    coeff_oreMapDeriv] at h0
  simp only [M, TauCeti.OreExtension.coeff_C, ↓reduceIte, bijetTotalDerivT_X,
    deformBijetPoly_X, Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one,
    u, hLX2, hTX2, hTX1] at h0
  have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
  simp at hev

end GeneralizedLax

section GeneralizedCommutingFlows

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If `Fn` and `Fm` are commuting `(1+1)`-dimensional evolutionary flows and `ρ` is an arbitrary
spatial-jet conserved density (`∂_{t_n} ρ = ∂_x J_n`, `∂_{t_m} ρ = ∂_x J_m`), then
`∂_x (∂_{t_n} J_m - ∂_{t_m} J_n) = 0`. -/
theorem jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero_of_jetDensity
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : jetTotalDerivT Fn ρ = jetTotalDerivX Jn)
    (hJm : jetTotalDerivT Fm ρ = jetTotalDerivX Jm) :
    jetTotalDerivX (jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn) = 0 := by
  have hlie : ⁅jetTotalDerivT Fn, jetTotalDerivT Fm⁆ = 0 :=
    (lie_jetTotalDerivT_eq_zero_iff Fn Fm).mpr hcomm
  have hXn := Derivation.congr_fun (lie_jetTotalDerivX_jetTotalDerivT Fn) Jm
  have hXm := Derivation.congr_fun (lie_jetTotalDerivX_jetTotalDerivT Fm) Jn
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at hXn hXm
  rw [map_sub, hXn, hXm, ← hJm, ← hJn, ← Derivation.commutator_apply, hlie, zero_apply]

/-- **Generalized Lemma 6 for spatial-jet conserved densities (equal constant terms)**: under
`[NoZeroSMulDivisors ℕ R]`, `∂_{t_n} J_m - ∂_{t_m} J_n = 0` for any common spatial-jet conserved
density `ρ : MvPolynomial (κ × ℕ) R` when `∂_{t_n} J_m` and `∂_{t_m} J_n` have equal constant
terms. -/
theorem jetTotalDerivT_flux_sub_eq_zero_of_jetDensity [NoZeroSMulDivisors ℕ R]
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : jetTotalDerivT Fn ρ = jetTotalDerivX Jn)
    (hJm : jetTotalDerivT Fm ρ = jetTotalDerivX Jm)
    (hconst : constantCoeff (jetTotalDerivT Fn Jm) = constantCoeff (jetTotalDerivT Fm Jn)) :
    jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn = 0 := by
  have hC := (jetTotalDerivX_eq_zero_iff _).mp
    (jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero_of_jetDensity hcomm hJn hJm)
  rw [hC, map_sub, hconst, sub_self, map_zero]

/-- **Generalized Lemma 6 for spatial-jet densities (zero constant flow terms)**: under
`[NoZeroSMulDivisors ℕ R]`, if `constantCoeff (Fn i) = 0` and `constantCoeff (Fm i) = 0`, then
`∂_{t_n} J_m - ∂_{t_m} J_n = 0` for any shared spatial-jet conserved density
`ρ : MvPolynomial (κ × ℕ) R`. -/
theorem jetTotalDerivT_flux_sub_eq_zero_of_jetDensity_of_constantCoeff [NoZeroSMulDivisors ℕ R]
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : jetTotalDerivT Fn ρ = jetTotalDerivX Jn)
    (hJm : jetTotalDerivT Fm ρ = jetTotalDerivX Jm)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0) :
    jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn = 0 := by
  refine jetTotalDerivT_flux_sub_eq_zero_of_jetDensity hcomm hJn hJm ?_
  rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
    constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0]

/-- **Generalized Proposition 5**: for any commuting derivation pairs `⁅L, Tn⁆ = 0` and
`⁅L, Tm⁆ = 0` solving deformed commuting flows `Tn (u i) = deformJetPoly L u (Fn i)` and
`Tm (u i) = deformJetPoly L u (Fm i)`, we have `Tn F̄^i_m - Tm F̄^i_n = 0`. -/
theorem gen_deformedTimeDeriv_flow_sub_eq_zero
    {L Tn Tm : Derivation R A A}
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hLTn : ⁅L, Tn⁆ = 0) (hLTm : ⁅L, Tm⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hun : ∀ i, Tn (u i) = deformJetPoly L u (Fn i))
    (hum : ∀ i, Tm (u i) = deformJetPoly L u (Fm i))
    (i : κ) :
    Tn (deformJetPoly L u (Fm i)) - Tm (deformJetPoly L u (Fn i)) = 0 := by
  rw [apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTn hun (Fm i),
    apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTm hum (Fn i),
    (areCommutingJetFlows_iff Fn Fm).mp hcomm i, sub_self]

/-- **Generalized Proposition 5 (operator commutator form)**: under the hypotheses of
`gen_deformedTimeDeriv_flow_sub_eq_zero`, `[Tn, Tm] u^i = 0`. -/
theorem gen_lie_deformedTimeDeriv_apply_eq_zero
    {L Tn Tm : Derivation R A A}
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hLTn : ⁅L, Tn⁆ = 0) (hLTm : ⁅L, Tm⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hun : ∀ i, Tn (u i) = deformJetPoly L u (Fn i))
    (hum : ∀ i, Tm (u i) = deformJetPoly L u (Fm i))
    (i : κ) :
    ⁅Tn, Tm⁆ (u i) = 0 := by
  rw [Derivation.commutator_apply, hum i, hun i]
  exact gen_deformedTimeDeriv_flow_sub_eq_zero hLTn hLTm hcomm hun hum i

/-- **Generalized Proposition 7 (Section 4 & Section 3, equal-constant-term form)**: given a
spatial derivation `L`, commuting deformed time derivations `Tm = ∂_{t_m} + ∑_α J̄_{mα} ∂_{x^α}`
and `Tn = ∂_{t_n} + ∑_α J̄_{nα} ∂_{x^α}` satisfying `[L, Tm] = 0` and `[L, Tn] = 0`, and a shared
spatial-jet conserved density family `ρ : ι → MvPolynomial (κ × ℕ) R`, the deformed time flows
commute on every field component: `[∂_{t_m}, ∂_{t_n}] u^i = 0`. -/
theorem gen_lie_timeDeriv_apply_eq_zero_of_constantCoeff [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn L : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (htm_aux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htn_aux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hLTm : ⁅L, dtm + ∑ α, deformJetPoly L u (Jm α) • daux α⁆ = 0)
    (hLTn : ⁅L, dtn + ∑ α, deformJetPoly L u (Jn α) • daux α⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, jetTotalDerivT Fm (ρ α) = jetTotalDerivX (Jm α))
    (hJn : ∀ α, jetTotalDerivT Fn (ρ α) = jetTotalDerivX (Jn α))
    (hconst : ∀ α, constantCoeff (jetTotalDerivT Fn (Jm α)) =
      constantCoeff (jetTotalDerivT Fm (Jn α)))
    (hum : ∀ i, (dtm + ∑ α, deformJetPoly L u (Jm α) • daux α) (u i) =
      deformJetPoly L u (Fm i))
    (hun : ∀ i, (dtn + ∑ α, deformJetPoly L u (Jn α) • daux α) (u i) =
      deformJetPoly L u (Fn i))
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 := by
  set Tm : Derivation R A A := dtm + ∑ α, deformJetPoly L u (Jm α) • daux α
  set Tn : Derivation R A A := dtn + ∑ α, deformJetPoly L u (Jn α) • daux α
  have hexp := lie_add_sum_smul_timeDeriv_apply dtm dtn daux
    (fun α ↦ deformJetPoly L u (Jm α)) (fun α ↦ deformJetPoly L u (Jn α))
    htm_aux htn_aux haux (u i)
  have hT : ⁅Tm, Tn⁆ (u i) = 0 :=
    gen_lie_deformedTimeDeriv_apply_eq_zero hLTm hLTn (areCommutingJetFlows_symm hcomm) hum hun i
  have hsum :
      ∑ α : ι,
        (Tm (deformJetPoly L u (Jn α)) - Tn (deformJetPoly L u (Jm α))) * daux α (u i) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTm hum (Jn α),
      apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTn hun (Jm α), ← map_sub,
      jetTotalDerivT_flux_sub_eq_zero_of_jetDensity (areCommutingJetFlows_symm hcomm)
        (hJm α) (hJn α) (hconst α).symm,
      map_zero, zero_mul]
  change ⁅Tm, Tn⁆ (u i) =
    ⁅dtm, dtn⁆ (u i) +
      ∑ α : ι, (Tm (deformJetPoly L u (Jn α)) - Tn (deformJetPoly L u (Jm α))) * daux α (u i)
    at hexp
  rw [hT, hsum, add_zero] at hexp
  exact hexp.symm

/-- **Generalized Proposition 7 (zero constant flow terms)**: under `[NoZeroSMulDivisors ℕ R]`
and `constantCoeff (Fm i) = 0`, `constantCoeff (Fn i) = 0`, the deformed evolutionary time
derivations commute on every field component: `[∂_{t_m}, ∂_{t_n}] u^i = 0`. -/
theorem gen_lie_timeDeriv_apply_eq_zero [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn L : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (htm_aux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htn_aux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hLTm : ⁅L, dtm + ∑ α, deformJetPoly L u (Jm α) • daux α⁆ = 0)
    (hLTn : ⁅L, dtn + ∑ α, deformJetPoly L u (Jn α) • daux α⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, jetTotalDerivT Fm (ρ α) = jetTotalDerivX (Jm α))
    (hJn : ∀ α, jetTotalDerivT Fn (ρ α) = jetTotalDerivX (Jn α))
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hum : ∀ i, (dtm + ∑ α, deformJetPoly L u (Jm α) • daux α) (u i) =
      deformJetPoly L u (Fm i))
    (hun : ∀ i, (dtn + ∑ α, deformJetPoly L u (Jn α) • daux α) (u i) =
      deformJetPoly L u (Fn i))
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 :=
  gen_lie_timeDeriv_apply_eq_zero_of_constantCoeff dtm dtn L daux ρ Jm Jn Fm Fn u
    htm_aux htn_aux haux hLTm hLTn hcomm hJm hJn
    (fun α ↦ by
      rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
        constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0])
    hum hun i

private theorem bijetTotalDerivT_embedBijetZero_sub_mem_differentialSpan
    (F : κ → MvPolynomial (κ × ℕ) R) (g : MvPolynomial (κ × ℕ) R) :
    bijetTotalDerivT (embedBijetZero g) - embedBijetZero (jetTotalDerivT F g) ∈
      Ideal.differentialSpan (bijetTotalDerivX (R := R) (κ := κ))
        (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i)) := by
  let I := Ideal.differentialSpan (bijetTotalDerivX (R := R) (κ := κ))
    (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))
  have hiter_sub (m : ℕ) (a b : MvPolynomial (κ × ℕ × ℕ) R) :
      (bijetTotalDerivX (R := R) (κ := κ))^[m] (a - b) =
        (bijetTotalDerivX (R := R) (κ := κ))^[m] a -
          (bijetTotalDerivX (R := R) (κ := κ))^[m] b := by
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, map_sub]
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp only [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap, map_zero, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    have heq :
        bijetTotalDerivT (embedBijetZero (p + q)) - embedBijetZero (jetTotalDerivT F (p + q)) =
          (bijetTotalDerivT (embedBijetZero p) - embedBijetZero (jetTotalDerivT F p)) +
            (bijetTotalDerivT (embedBijetZero q) - embedBijetZero (jetTotalDerivT F q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact I.add_mem hp hq
  | mul_X p im hp =>
    rcases im with ⟨i, m⟩
    have hX :
        bijetTotalDerivT (embedBijetZero (X (i, m))) -
            embedBijetZero (jetTotalDerivT F (X (i, m))) ∈ I := by
      rw [embedBijetZero_X, bijetTotalDerivT_X, jetTotalDerivT_X]
      have hcomm :
          embedBijetZero ((jetTotalDerivX (R := R) (κ := κ))^[m] (F i)) =
            (bijetTotalDerivX (R := R) (κ := κ))^[m] (embedBijetZero (F i)) := by
        induction m with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ← bijetTotalDerivX_embedBijetZero, ih]
      have hXm :
          (X (i, m, 0 + 1) : MvPolynomial (κ × ℕ × ℕ) R) =
            (bijetTotalDerivX (R := R) (κ := κ))^[m] (X (i, 0, 1)) := by
        simp
      rw [hcomm, hXm, ← hiter_sub]
      exact Ideal.iterate_mem_differentialSpan bijetTotalDerivX (by exact ⟨i, rfl⟩) m
    have hmul :
        bijetTotalDerivT (embedBijetZero (p * X (i, m))) -
            embedBijetZero (jetTotalDerivT F (p * X (i, m))) =
          (bijetTotalDerivT (embedBijetZero p) - embedBijetZero (jetTotalDerivT F p)) *
              embedBijetZero (X (i, m)) +
            embedBijetZero p *
              (bijetTotalDerivT (embedBijetZero (X (i, m))) -
                embedBijetZero (jetTotalDerivT F (X (i, m)))) := by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      ring
    rw [hmul]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hX)

/-- **Non-circular generalized Proposition 7 for order-`≤ 1` spatial conserved densities
(equal-constant-term form)**: without assuming `[L, T_m] = 0` or `[L, T_n] = 0` upfront, if
`L = dx + ∑_α ρ̄_α ∂_{x^α}` with `ρ₀ α ∈ supported R {im | im.2 ≤ 1}`, implicit-function Jacobian
determinant regularity holds, and `(Fm, Jm)`, `(Fn, Jn)` are commuting flows conserving `ρ₀` with
`constantCoeff (∂_{t_n} J_{mα}) = constantCoeff (∂_{t_m} J_{nα})` whose deformed equations
`T_m u^i = F̄^i_m` and `T_n u^i = F̄^i_n` hold, then `[∂_{t_m}, ∂_{t_n}] u^i = 0`. -/
theorem gen_lie_timeDeriv_apply_eq_zero_of_order_le_one_of_constantCoeff
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx L : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htm_aux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htn_aux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hL : L = dx + ∑ α, deformJetPoly L u (ρ₀ α) • daux α)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, jetTotalDerivT Fm (ρ₀ α) = jetTotalDerivX (Jm α))
    (hJn : ∀ α, jetTotalDerivT Fn (ρ₀ α) = jetTotalDerivX (Jn α))
    (hconst : ∀ α, constantCoeff (jetTotalDerivT Fn (Jm α)) =
      constantCoeff (jetTotalDerivT Fm (Jn α)))
    (hum : ∀ i, (dtm + ∑ α, deformJetPoly L u (Jm α) • daux α) (u i) =
      deformJetPoly L u (Fm i))
    (hun : ∀ i, (dtn + ∑ α, deformJetPoly L u (Jn α) • daux α) (u i) =
      deformJetPoly L u (Fn i))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 := by
  let Tm : Derivation R A A := dtm + ∑ α, deformJetPoly L u (Jm α) • daux α
  let Tn : Derivation R A A := dtn + ∑ α, deformJetPoly L u (Jn α) • daux α
  have hLm :
      L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L Tm := by
    rw [genDeformedSpatialDeriv_def]
    simp only [deformBijetPoly_embedBijetZero]
    exact hL
  have hLn :
      L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L Tn := by
    rw [genDeformedSpatialDeriv_def]
    simp only [deformBijetPoly_embedBijetZero]
    exact hL
  have hTm : Tm = genDeformedTimeDeriv dtm daux (fun α ↦ embedBijetZero (Jm α)) u L Tm := by
    rw [genDeformedTimeDeriv_def]
    simp only [deformBijetPoly_embedBijetZero]
    rfl
  have hTn : Tn = genDeformedTimeDeriv dtn daux (fun α ↦ embedBijetZero (Jn α)) u L Tn := by
    rw [genDeformedTimeDeriv_def]
    simp only [deformBijetPoly_embedBijetZero]
    rfl
  have hconsm (α : ι) :
      IsBijetConservationLawMod (fun j : κ ↦ X (j, 0, 1) - embedBijetZero (Fm j))
        (embedBijetZero (ρ₀ α)) (embedBijetZero (Jm α)) := by
    rw [isBijetConservationLawMod_iff, bijetTotalDerivX_embedBijetZero, ← hJm α]
    exact bijetTotalDerivT_embedBijetZero_sub_mem_differentialSpan Fm (ρ₀ α)
  have hconsn (α : ι) :
      IsBijetConservationLawMod (fun j : κ ↦ X (j, 0, 1) - embedBijetZero (Fn j))
        (embedBijetZero (ρ₀ α)) (embedBijetZero (Jn α)) := by
    rw [isBijetConservationLawMod_iff, bijetTotalDerivX_embedBijetZero, ← hJn α]
    exact bijetTotalDerivT_embedBijetZero_sub_mem_differentialSpan Fn (ρ₀ α)
  have hsolm (j : κ) :
      deformBijetPoly L Tm u (X (j, 0, 1) - embedBijetZero (Fm j)) = 0 := by
    rw [map_sub, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one,
      deformBijetPoly_embedBijetZero, hum j, sub_self]
  have hsoln (j : κ) :
      deformBijetPoly L Tn u (X (j, 0, 1) - embedBijetZero (Fn j)) = 0 := by
    rw [map_sub, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one,
      deformBijetPoly_embedBijetZero, hun j, sub_self]
  have hLTm : ⁅L, Tm⁆ = 0 :=
    lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dtm dx daux ρ₀
      (fun α ↦ embedBijetZero (Jm α)) (fun j : κ ↦ X (j, 0, 1) - embedBijetZero (Fm j)) u L Tm
      hLm hTm hxtm hxaux htm_aux haux hρ₀ hconsm hsolm
      hreg
  have hLTn : ⁅L, Tn⁆ = 0 :=
    lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dtn dx daux ρ₀
      (fun α ↦ embedBijetZero (Jn α)) (fun j : κ ↦ X (j, 0, 1) - embedBijetZero (Fn j)) u L Tn
      hLn hTn hxtn hxaux htn_aux haux hρ₀ hconsn hsoln
      hreg
  exact gen_lie_timeDeriv_apply_eq_zero_of_constantCoeff dtm dtn L daux ρ₀ Jm Jn Fm Fn u
    htm_aux htn_aux haux hLTm hLTn hcomm hJm hJn hconst hum hun i

/-- **Non-circular generalized Proposition 7 for order-`≤ 1` spatial conserved densities**:
without assuming `[L, T_m] = 0` or `[L, T_n] = 0` upfront, if `L = dx + ∑_α ρ̄_α ∂_{x^α}` with
`ρ₀ α ∈ supported R {im | im.2 ≤ 1}`, implicit-function Jacobian determinant regularity holds,
and `(Fm, Jm)`, `(Fn, Jn)` are commuting zero-constant-term flows conserving `ρ₀` whose
deformed equations `T_m u^i = F̄^i_m` and `T_n u^i = F̄^i_n` hold, then
`[∂_{t_m}, ∂_{t_n}] u^i = 0`. -/
theorem gen_lie_timeDeriv_apply_eq_zero_of_order_le_one
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx L : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htm_aux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htn_aux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hL : L = dx + ∑ α, deformJetPoly L u (ρ₀ α) • daux α)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, jetTotalDerivT Fm (ρ₀ α) = jetTotalDerivX (Jm α))
    (hJn : ∀ α, jetTotalDerivT Fn (ρ₀ α) = jetTotalDerivX (Jn α))
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hum : ∀ i, (dtm + ∑ α, deformJetPoly L u (Jm α) • daux α) (u i) =
      deformJetPoly L u (Fm i))
    (hun : ∀ i, (dtn + ∑ α, deformJetPoly L u (Jn α) • daux α) (u i) =
      deformJetPoly L u (Fn i))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 :=
  gen_lie_timeDeriv_apply_eq_zero_of_order_le_one_of_constantCoeff
    dtm dtn dx L daux ρ₀ Jm Jn Fm Fn u hxtm hxtn hxaux htm_aux htn_aux haux hL hρ₀
    hcomm hJm hJn
    (fun α ↦ by
      rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
        constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0])
    hum hun hreg i

/-- **Failure of the Section 4 deformed-flow chain rule for higher-order densities**: on
`A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, the order-two conservation law
`ρ () = u_{xx}`, `J () = 1 + u_{xt}` (`∂_t ρ = ∂_x J`) and field `u () = y - t` admit
fixed-point deformed operators `L = ∂_x + y ∂_y = ∂_x + ρ̄ ∂_y` and `T = ∂_t + ∂_y = ∂_t + J̄ ∂_y`
satisfying `T (u i) = deformJetPoly L u (F i)` with `F _ = 0`, yet
`T (deformJetPoly L u G) ≠ deformJetPoly L u (jetTotalDerivT F G)` for `G = u_x`. -/
theorem exists_genDeformed_higherOrder_flow_chain_failure :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (F : Unit → MvPolynomial (Unit × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (G : MvPolynomial (Unit × ℕ) ℚ),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ i α, daux α (u i) ≠ 0) ∧
      (∀ α, IsBijetConservationLaw (ρ α) (J α)) ∧
      L = genDeformedSpatialDeriv dx daux ρ u L T ∧
      T = genDeformedTimeDeriv dt daux J u L T ∧
      (∀ i, T (u i) = deformJetPoly L u (F i)) ∧
      T (deformJetPoly L u G) ≠ deformJetPoly L u (jetTotalDerivT F G) := by
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := fun _ ↦ dy
  let ρ : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 2, 0)
  let J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ 1 + X ((), 1, 1)
  let F : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ 0
  let u₀ : MvPolynomial (Fin 3) ℚ := X 2 - X 0
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ u₀
  let L : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    dx + (X 2 : MvPolynomial (Fin 3) ℚ) • dy
  let T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := dt + dy
  let G : MvPolynomial (Unit × ℕ) ℚ := X ((), 1)
  have hLu₀ : L u₀ = X 2 := by
    simp [L, dx, dy, u₀, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
  have hLX2 : L (X 2) = X 2 := by
    simp [L, dx, dy, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hTu₀ : T u₀ = 0 := by
    simp [T, dt, dy, u₀, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
  have hTX2 : T (X 2) = 1 := by
    simp [T, dt, dy, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hL : L = genDeformedSpatialDeriv dx daux ρ u L T := by
    rw [genDeformedSpatialDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [ρ, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_succ_apply',
      u, hLu₀, hLX2, daux]
    rfl
  have hT : T = genDeformedTimeDeriv dt daux J u L T := by
    rw [genDeformedTimeDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [J, map_add, map_one, deformBijetPoly_X, Function.iterate_one, u, hTu₀,
      map_zero, add_zero, one_smul, daux]
    rfl
  refine ⟨dt, dx, daux, ρ, J, F, u, L, T, G,
    pderiv_lie_eq_zero_fin3 1 0, fun _ ↦ pderiv_lie_eq_zero_fin3 1 2,
    fun _ ↦ pderiv_lie_eq_zero_fin3 0 2, fun _ _ ↦ pderiv_lie_eq_zero_fin3 2 2,
    ?_, fun _ ↦ by simp [ρ, J], hL, hT, ?_, ?_⟩
  · intro _ _
    simp [daux, dy, u, u₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
  · intro i
    cases i
    simp [u, hTu₀, F]
  · simp only [G, deformJetPoly_X, Function.iterate_one, u, hLu₀, hTX2, jetTotalDerivT_X,
      F, map_zero, ne_eq, one_ne_zero, not_false_eq_true]

end GeneralizedCommutingFlows

section DiscussionProperties

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Dimensional reduction to the `(1+1)`-dimensional system (Section 5)**: if `dx` commutes with
every auxiliary derivation `daux α` and the fields `u i` are independent of the auxiliary spatial
variables (`daux α (u i) = 0`), then the deformed `(D+1)`-dimensional system `T̂ u^i = F̄^i` is
equivalent to the original `(1+1)`-dimensional system `∂_t u^i = F^i(u, ∂_x u, …)`. -/
theorem deformedTimeDeriv_eq_deformJetPoly_iff_of_aux_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (haux_u : ∀ α i, daux α (u i) = 0)
    (i : κ) :
    deformedTimeDeriv dt dx daux ρ J u (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i) ↔
      dt (u i) = deformJetPoly dx u (F i) := by
  rw [deformedTimeDeriv_apply,
    deformJetPoly_deformedSpatialDeriv_eq_of_aux_eq_zero dx daux ρ u hxaux haux_u (F i)]
  have hzero :
      ∑ α : ι, deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α) * daux α (u i) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [haux_u α i, mul_zero]
  rw [hzero, add_zero]

/-- **Generalized dimensional reduction for `(x, t)`-jet polynomials (Section 5)**: if `dx, dt`
commute with `daux α`, `L = genDeformedSpatialDeriv dx daux ρ u L T`,
`T = genDeformedTimeDeriv dt daux J u L T`, and `daux α (u i) = 0` for all `α, i`, then
`deformBijetPoly L T u f` reduces to the undeformed `(1+1)`-dimensional evaluation
`deformBijetPoly dx dt u f`. -/
theorem deformBijetPoly_eq_base_of_aux_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux ρ u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux_u : ∀ α i, daux α (u i) = 0)
    (f : MvPolynomial (κ × ℕ × ℕ) R) :
    deformBijetPoly L T u f = deformBijetPoly dx dt u f := by
  have hTp (i : κ) (p : ℕ) :
      T^[p] (u i) = dt^[p] (u i) ∧ ∀ α, daux α (dt^[p] (u i)) = 0 := by
    induction p with
    | zero => exact ⟨rfl, fun α ↦ haux_u α i⟩
    | succ p ih =>
      rcases ih with ⟨ihT, ihaux⟩
      refine ⟨?_, fun α ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihT, hT,
          genDeformedTimeDeriv_apply]
        have hsum : ∑ α : ι, deformBijetPoly L T u (J α) * daux α (dt^[p] (u i)) = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [ihaux α, mul_zero]
        rw [hsum, add_zero]
      · rw [Function.iterate_succ_apply']
        have hcomm : daux α (dt (dt^[p] (u i))) = dt (daux α (dt^[p] (u i))) :=
          (sub_eq_zero.mp (Derivation.congr_fun (htaux α) (dt^[p] (u i)))).symm
        rw [hcomm, ihaux α, map_zero]
  have hLmp (i : κ) (m p : ℕ) :
      L^[m] (T^[p] (u i)) = dx^[m] (dt^[p] (u i)) ∧ ∀ α, daux α (dx^[m] (dt^[p] (u i))) = 0 := by
    induction m with
    | zero => exact hTp i p
    | succ m ih =>
      rcases ih with ⟨ihL, ihaux⟩
      refine ⟨?_, fun α ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihL, hL,
          genDeformedSpatialDeriv_apply]
        have hsum : ∑ α : ι, deformBijetPoly L T u (ρ α) * daux α (dx^[m] (dt^[p] (u i))) = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [ihaux α, mul_zero]
        rw [hsum, add_zero]
      · rw [Function.iterate_succ_apply']
        have hcomm :
            daux α (dx (dx^[m] (dt^[p] (u i)))) = dx (daux α (dx^[m] (dt^[p] (u i)))) :=
          (sub_eq_zero.mp (Derivation.congr_fun (hxaux α) (dx^[m] (dt^[p] (u i))))).symm
        rw [hcomm, ihaux α, map_zero]
  have hfun :
      (fun imp : κ × ℕ × ℕ ↦ L^[imp.2.1] (T^[imp.2.2] (u imp.1))) =
        (fun imp : κ × ℕ × ℕ ↦ dx^[imp.2.1] (dt^[imp.2.2] (u imp.1))) := by
    funext ⟨i, m, p⟩
    exact (hLmp i m p).1
  rw [deformBijetPoly_def, deformBijetPoly_def, hfun]

/-- **Dimensional reduction of generalized deformed equations (Section 5)**: when fields `u` do
not depend on the auxiliary spatial variables (`daux α (u i) = 0`), a generalized deformed PDE
`F̄ = 0` reduces to the undeformed `(1+1)`-dimensional equation `F(u, ∂_t u, ∂_x u, …) = 0`. -/
theorem genDeformedEquation_eq_iff_of_aux_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux ρ u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux_u : ∀ α i, daux α (u i) = 0)
    (F : MvPolynomial (κ × ℕ × ℕ) R) :
    deformBijetPoly L T u F = 0 ↔ deformBijetPoly dx dt u F = 0 := by
  rw [deformBijetPoly_eq_base_of_aux_eq_zero dt dx daux ρ J u L T hL hT hxaux htaux haux_u F]

/-- Formal `$L^2$` adjoint of a first-order differential operator `D₀ + ∑_α a_α D_α` on `A`
with respect to formal integration by parts (`D₀^* = -D₀`, `D_α^* = -D_α`, and
`(a_α D_α)^* f = -D_α(a_α * f)`). -/
@[expose] noncomputable def formalAdjointFirstOrder [Fintype ι]
    (D₀ : Derivation R A A) (D : ι → Derivation R A A) (a : ι → A) : A →ₗ[R] A :=
  -D₀.toLinearMap - ∑ α : ι, (D α).toLinearMap ∘ₗ LinearMap.mulLeft R (a α)

theorem formalAdjointFirstOrder_def [Fintype ι]
    (D₀ : Derivation R A A) (D : ι → Derivation R A A) (a : ι → A) :
    formalAdjointFirstOrder D₀ D a =
      -D₀.toLinearMap - ∑ α : ι, (D α).toLinearMap ∘ₗ LinearMap.mulLeft R (a α) :=
  rfl

@[simp]
theorem formalAdjointFirstOrder_apply [Fintype ι]
    (D₀ : Derivation R A A) (D : ι → Derivation R A A) (a : ι → A) (f : A) :
    formalAdjointFirstOrder D₀ D a f = -D₀ f - ∑ α : ι, D α (a α * f) := by
  simp [formalAdjointFirstOrder_def]

private theorem add_formalAdjointFirstOrder_eq [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A) (a : ι → A) (f : A) :
    (dx + ∑ α : ι, a α • daux α) f + formalAdjointFirstOrder dx daux a f =
      -(∑ α : ι, daux α (a α)) * f := by
  simp only [add_apply, sum_apply, smul_apply, formalAdjointFirstOrder_apply,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib, ← sub_sub, ← add_sub_assoc, ← add_sub_assoc, add_right_comm,
    add_neg_cancel, zero_add, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

private theorem isFormalSkewAdjoint_firstOrder_iff [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A) (a : ι → A) :
    formalAdjointFirstOrder dx daux a = -(dx + ∑ α : ι, a α • daux α).toLinearMap ↔
      ∑ α : ι, daux α (a α) = 0 := by
  constructor
  · intro hskew
    have h1 := LinearMap.congr_fun hskew 1
    have hsum := add_formalAdjointFirstOrder_eq dx daux a 1
    rw [h1, LinearMap.neg_apply, coeFn_coe, add_neg_cancel, mul_one] at hsum
    exact neg_eq_zero.mp hsum.symm
  · intro hdiv
    ext f
    have hsum := add_formalAdjointFirstOrder_eq dx daux a f
    rw [hdiv, neg_zero, zero_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum

/-- **Symmetric part of the deformed spatial operator `L̂`**: adding `L̂` and its formal adjoint
`L̂^*` produces multiplication by `-∑_α ∂_{x^α}(ρ_α(u))`. -/
theorem deformedSpatialDeriv_add_formalAdjoint [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (u : κ → A) (f : A) :
    deformedSpatialDeriv dx daux ρ u f +
        formalAdjointFirstOrder dx daux (fun α ↦ aeval u (ρ α)) f =
      -(∑ α : ι, daux α (aeval u (ρ α))) * f :=
  add_formalAdjointFirstOrder_eq dx daux (fun α ↦ aeval u (ρ α)) f

/-- **Failure of skew-adjointness of `L̂` (Section 5)**: the deformed spatial operator `L̂` is
formally skew-adjoint (`L̂^* = -L̂`) if and only if the auxiliary divergence
`∑_α ∂_{x^α}(ρ_α(u))` vanishes identically. -/
theorem isFormalSkewAdjoint_deformedSpatialDeriv_iff [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (u : κ → A) :
    formalAdjointFirstOrder dx daux (fun α ↦ aeval u (ρ α)) =
        -(deformedSpatialDeriv dx daux ρ u).toLinearMap ↔
      ∑ α : ι, daux α (aeval u (ρ α)) = 0 :=
  isFormalSkewAdjoint_firstOrder_iff dx daux (fun α ↦ aeval u (ρ α))

/-- **Symmetric part of the generalized deformed spatial operator `L̂` (Section 5)**: adding
`genDeformedSpatialDeriv dx daux ρ u L T` and its formal adjoint gives multiplication by
`-∑_α ∂_{x^α}(ρ̄_α)`. -/
theorem genDeformedSpatialDeriv_add_formalAdjoint [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) (f : A) :
    genDeformedSpatialDeriv dx daux ρ u L T f +
        formalAdjointFirstOrder dx daux (fun α ↦ deformBijetPoly L T u (ρ α)) f =
      -(∑ α : ι, daux α (deformBijetPoly L T u (ρ α))) * f :=
  add_formalAdjointFirstOrder_eq dx daux (fun α ↦ deformBijetPoly L T u (ρ α)) f

/-- **Failure of skew-adjointness of the generalized operator `L̂` (Section 5)**:
`genDeformedSpatialDeriv dx daux ρ u L T` is formally skew-adjoint if and only if
`∑_α ∂_{x^α}(ρ̄_α) = 0`. -/
theorem isFormalSkewAdjoint_genDeformedSpatialDeriv_iff [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) :
    formalAdjointFirstOrder dx daux (fun α ↦ deformBijetPoly L T u (ρ α)) =
        -(genDeformedSpatialDeriv dx daux ρ u L T).toLinearMap ↔
      ∑ α : ι, daux α (deformBijetPoly L T u (ρ α)) = 0 :=
  isFormalSkewAdjoint_firstOrder_iff dx daux (fun α ↦ deformBijetPoly L T u (ρ α))

/-- **Concrete witness for failure of skew-adjointness in the scalar `(2+1)` case (Section 5)**:
on `ℚ[x, y]`, with `ρ(u) = u` and `u(x, y) = y`, the deformed operator `L̂ = ∂_x + y ∂_y` is not
formally skew-adjoint (`L̂^* ≠ -L̂`). -/
theorem exists_not_isFormalSkewAdjoint_deformedSpatialDeriv :
    ∃ (dx dy : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (ρ : Unit → MvPolynomial Unit ℚ) (u : Unit → MvPolynomial (Fin 2) ℚ),
      ⁅dx, dy⁆ = 0 ∧
      formalAdjointFirstOrder dx (fun _ ↦ dy) (fun α ↦ aeval u (ρ α)) ≠
        -(deformedSpatialDeriv dx (fun _ ↦ dy) ρ u).toLinearMap := by
  let dx : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := pderiv 0
  let dy : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := pderiv 1
  refine ⟨dx, dy, fun _ ↦ X (), fun _ ↦ X 1, ?_, ?_⟩
  · apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) 0 1 p, sub_self]
    rfl
  · rw [ne_eq, isFormalSkewAdjoint_deformedSpatialDeriv_iff]
    simp [dy]

end DiscussionProperties

end Papers.arxiv_2305_08449
