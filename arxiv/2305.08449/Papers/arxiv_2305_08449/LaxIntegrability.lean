module

public import PaperLib.Algebra.OreExtension.PseudoDiffCalculus
public import PaperLib.RingTheory.Derivation.Ideal
public import Papers.arxiv_2305_08449.CommutingFlows
public import Papers.arxiv_2305_08449.DeformationAlgorithm
public import Papers.arxiv_2305_08449.GeneralizedDeformation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Lax Integrability of Multidimensional Deformed PDEs

This module formalizes the Lax integrability theory for multidimensional deformed evolutionary
partial differential equations, following Section 1 (Main Theorem) and Section 2 (Propositions 2
and 4) of Matteo Casati and Danda Zhang, *"Multidimensional Integrable Deformations of Integrable
PDEs"* (`arXiv:2305.08449v1`).

Formal differential operators $M = \sum_k a_k L^k$ over a commutative $R$-algebra $A$ equipped
with a spatial derivation $L : \mathrm{Derivation}\, R\, A\, A$ are modeled on the canonical
differential Ore extension `TauCeti.OreExtension (AlgHom.id R A) L.toSigmaDerivation`
(`DiffOp L`), with coefficientwise derivations handled via `PseudoDifferential.oreMapDeriv` and
differential-ideal equivalence between $M_t = [N, M]$ and $u^i_t = F^i$ expressed via
`Ideal.differentialSpan bijetTotalDerivX`.

## Main declarations

* `DiffOp`: canonical Ore extension `TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`.
* `evalDiffOp`: $R$-algebra homomorphism evaluating `M : DiffOp L` in `Module.End R A`.
* `apply_evalDiffOp_of_lie_eq_zero` and `laxCompatibility_operator_eq`: operator Leibniz rule and
  Lax commutator identity for commuting derivations `⁅L, T⁆ = 0`.
* `evalDiffOp_laxResidual_eq_zero_of_linearSystem` and
  `deformedLax_compatibility_of_deformedSystem`: Proposition 2 (Lax compatibility condition for
  `\label{eq:defolinsyst}`).
* `deformDiffOp`: $R$-algebra lift $M \mapsto \bar{M}$ replacing $\partial_x^n$ by $L^n$.
* `deformedLaxResidual_eq_deformDiffOp` and `deformedLaxEquation_of_undeformedLaxEquation`:
  persistence of Lax representations under deformation (Main Theorem and Proposition 4, forward).
* `embedBijetDiffOp`, `deformBijetDiffOp`, and `jetLaxResidual`: universal $(x, t)$-jet Lax
  residual $\partial_t M - [N, M]$ over `MvPolynomial (κ × ℕ × ℕ) R`.
* `deformedLaxEquation_iff_of_lie_eq_zero` and `deformedLaxEquation_iff_deformedSystem`:
  Proposition 4 (equivalence of $\hat{T}(\bar{M}) = [\bar{N}, \bar{M}]$ and
  $\hat{T} u^i = \bar{F}^i$ via differential-ideal equivalence `[∂_t M - [N, M]] = [u_t - F]`).

## Source correspondence

* Main Theorem (line 163): `deformedLaxEquation_of_undeformedLaxEquation`,
  `deformedLaxEquation_iff_deformedSystem`.
* Undeformed linear system Eq. (10) and Lax equation Eq. (11) (lines 193–200):
  `DiffOp`, `evalDiffOp`, `oreMapDeriv_jetTotalDerivT_eq_lie_of_differentialSpan`.
* Deformed linear system `\label{eq:defolinsyst}` / Eq. (12) and Proposition 2
  `\label{eq:defolax}` / Eq. (13) (lines 202–226):
  `apply_evalDiffOp_of_lie_eq_zero`, `laxCompatibility_operator_eq`,
  `evalDiffOp_laxResidual_eq_zero_of_linearSystem`,
  `deformedLax_compatibility_of_deformedSystem`.
* Proposition 4 (lines 260–268):
  `deformDiffOp`, `oreMapDeriv_deformDiffOp_eq`, `deformedLaxResidual_eq_deformDiffOp`,
  `deformedLaxEquation_of_undeformedLaxEquation`, `jetLaxResidual`,
  `deformedLaxEquation_iff_of_lie_eq_zero`, `deformedLaxEquation_iff_deformedSystem`,
  `deformedLaxEquation_deformedOperators_iff`,
  `deformedLaxEquation_deformedOperators_iff_of_lie_eq_zero`,
  `deformedLaxEquation_of_deformedSystem`.

## Formalization notes

* In the statement of the Main Theorem (line 163), $\{u^i(t, x; x^1, \dots, x^{D-1})\}_{i=1}^N$ is
  referred to as a solution of the undeformed equation `\eqref{eq:11}`, inheriting the wording of
  Proposition 1 (`\label{thm:commTL}`, line 170); as shown in Proposition 4 (lines 260–268), the
  deformed Lax equation $\hat{T}(\bar{M}) = [\bar{N}, \bar{M}]$ is in fact equivalent to the
  deformed $(D+1)$-dimensional equation `\eqref{eq:def11}` ($\hat{T} u^i = \bar{F}^i$).
-/

public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation PseudoDifferential TauCeti.OreExtension

section DifferentialOperators

/-! ### Canonical differential operators and their evaluation -/

/-- Formal polynomial differential operators `∑_k a_k D^k` over a commutative `R`-algebra `A`
with derivation `D : Derivation R A A`, realized as the canonical Ore extension
`TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`. -/
abbrev DiffOp {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Type _ :=
  TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

private lemma evalDiffOp_ore_relation (L : Derivation R A A) (a : A) :
    L.toLinearMap * Algebra.lmul R A a =
      Algebra.lmul R A (AlgHom.id R A a) * L.toLinearMap +
        Algebra.lmul R A (L.toSigmaDerivation a) := by
  ext x
  change L (a * x) = a * L x + L.toSigmaDerivation a * x
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.toSigmaDerivation_apply]
  ring

/-- Evaluates a formal differential operator `M : DiffOp L` along `L : Derivation R A A` as an
`R`-algebra homomorphism `DiffOp L →ₐ[R] Module.End R A`, sending `C a` to left multiplication
by `a` and `X` to `L.toLinearMap`. -/
noncomputable def evalDiffOp (L : Derivation R A A) : DiffOp L →ₐ[R] Module.End R A :=
  TauCeti.OreExtension.liftAlgHom (Algebra.lmul R A) L.toLinearMap
    (evalDiffOp_ore_relation L)

@[simp]
theorem evalDiffOp_C (L : Derivation R A A) (a ψ : A) :
    evalDiffOp L (TauCeti.OreExtension.C a) ψ = a * ψ := by
  change (TauCeti.OreExtension.liftAlgHom (Algebra.lmul R A) L.toLinearMap
    (evalDiffOp_ore_relation L) (TauCeti.OreExtension.C a)) ψ = a * ψ
  rw [liftAlgHom_C]
  rfl

@[simp]
theorem evalDiffOp_X (L : Derivation R A A) (ψ : A) :
    evalDiffOp L TauCeti.OreExtension.X ψ = L ψ := by
  change (TauCeti.OreExtension.liftAlgHom (Algebra.lmul R A) L.toLinearMap
    (evalDiffOp_ore_relation L) TauCeti.OreExtension.X) ψ = L ψ
  rw [liftAlgHom_X]
  rfl

@[simp]
theorem evalDiffOp_monomial (L : Derivation R A A) (k : ℕ) (a ψ : A) :
    evalDiffOp L (TauCeti.OreExtension.monomial k a) ψ = a * L^[k] ψ := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Module.End.mul_eq_comp, LinearMap.comp_apply, evalDiffOp_C]
  congr 1
  change (evalDiffOp L TauCeti.OreExtension.X ^ k) ψ = L^[k] ψ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, evalDiffOp_X, ih,
      Function.iterate_succ_apply']

theorem evalDiffOp_apply (L : Derivation R A A) (M : DiffOp L) (ψ : A) :
    evalDiffOp L M ψ = ∑ k ∈ M.toFinsupp.support, M.coeff k * L^[k] ψ := by
  conv_lhs => rw [← sum_monomial_eq M]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalDiffOp_monomial]

theorem evalDiffOp_mul (L : Derivation R A A) (N M : DiffOp L) :
    evalDiffOp L (N * M) = evalDiffOp L N ∘ₗ evalDiffOp L M :=
  map_mul (evalDiffOp L) N M

@[simp]
theorem evalDiffOp_lie (L : Derivation R A A) (N M : DiffOp L) :
    evalDiffOp L ⁅N, M⁆ = ⁅evalDiffOp L N, evalDiffOp L M⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-! ### Compatibility condition for linear Lax systems (Proposition 2) -/

/-- If `L, T : Derivation R A A` commute (`⁅L, T⁆ = 0`), then `T` acts on an evaluated formal
differential operator `evalDiffOp L M ψ` by the operator Leibniz rule
`T (evalDiffOp L M ψ) = evalDiffOp L (oreMapDeriv T M) ψ + evalDiffOp L M (T ψ)`. -/
theorem apply_evalDiffOp_of_lie_eq_zero {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0)
    (M : DiffOp L) (ψ : A) :
    T (evalDiffOp L M ψ) =
      evalDiffOp L (oreMapDeriv T M) ψ + evalDiffOp L M (T ψ) := by
  induction M using TauCeti.OreExtension.induction_on_mul generalizing ψ with
  | C a =>
    simp only [evalDiffOp_C, oreMapDeriv_C, Derivation.leibniz, smul_eq_mul]
    ring
  | X =>
    have hcomm : T (L ψ) = L (T ψ) :=
      (sub_eq_zero.mp (Derivation.congr_fun hLT ψ)).symm
    simp [hcomm]
  | add P Q hP hQ =>
    simp only [map_add, LinearMap.add_apply, hP ψ, hQ ψ]
    abel
  | mul P Q hP hQ =>
    simp only [oreMapDeriv_mul hLT, map_add, evalDiffOp_mul, LinearMap.add_apply,
      LinearMap.comp_apply, hP (evalDiffOp L Q ψ), hQ ψ, map_add (evalDiffOp L P)]
    abel

/-- **Operator identity for Lax compatibility**: for commuting derivations `L, T : Derivation R A A`
(`⁅L, T⁆ = 0`) and formal differential operators `M, N : DiffOp L`,
`((T - N) ∘ M - M ∘ (T - N)) ψ = (T(M) - [N, M]) ψ`. -/
theorem laxCompatibility_operator_eq {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0)
    (M N : DiffOp L) (ψ : A) :
    (T.toLinearMap - evalDiffOp L N) (evalDiffOp L M ψ) -
        evalDiffOp L M ((T.toLinearMap - evalDiffOp L N) ψ) =
      evalDiffOp L (oreMapDeriv T M - ⁅N, M⁆) ψ := by
  have hT := apply_evalDiffOp_of_lie_eq_zero hLT M ψ
  have hcomm :
      evalDiffOp L ⁅N, M⁆ ψ =
        evalDiffOp L N (evalDiffOp L M ψ) - evalDiffOp L M (evalDiffOp L N ψ) := by
    rw [evalDiffOp_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [LinearMap.sub_apply, LinearMap.sub_apply, coeFn_coe, map_sub,
    map_sub (evalDiffOp L), LinearMap.sub_apply, hT, hcomm]
  abel

/-- **Compatibility condition for linear Lax systems (Proposition 2)**: if `L, T : Derivation R A A`
commute (`⁅L, T⁆ = 0`) and `ψ : A` satisfies the linear system `M ψ = 0` and `T ψ = N ψ`, then
`ψ` satisfies the Lax compatibility equation `(T(M) - [N, M]) ψ = 0`. -/
theorem evalDiffOp_laxResidual_eq_zero_of_linearSystem {L T : Derivation R A A}
    (hLT : ⁅L, T⁆ = 0) {M N : DiffOp L} {ψ : A}
    (hM : evalDiffOp L M ψ = 0) (hT : T ψ = evalDiffOp L N ψ) :
    evalDiffOp L (oreMapDeriv T M - ⁅N, M⁆) ψ = 0 := by
  rw [← laxCompatibility_operator_eq hLT M N ψ, hM, map_zero, LinearMap.sub_apply,
    coeFn_coe, hT, sub_self, map_zero, sub_zero]

/-- **Compatibility condition for the deformed linear Lax system (Proposition 2)**: if `dx`, `dt`,
and `daux α` pairwise commute, `(ρ α, J α)` are conservation laws for `u^i_t = F^i`, `u : κ → A`
satisfies the deformed system `T̂ u^i = F̄^i`, and `ψ : A` solves the deformed linear system
`M̄ ψ = 0` and `T̂ ψ = N̄ ψ`, then `(T̂(M̄) - [N̄, M̄]) ψ = 0`. -/
theorem deformedLax_compatibility_of_deformedSystem [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α))
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    {M N : DiffOp (deformedSpatialDeriv dx daux ρ u)} {ψ : A}
    (hM : evalDiffOp (deformedSpatialDeriv dx daux ρ u) M ψ = 0)
    (hT : deformedTimeDeriv dt dx daux ρ J u ψ =
      evalDiffOp (deformedSpatialDeriv dx daux ρ u) N ψ) :
    evalDiffOp (deformedSpatialDeriv dx daux ρ u)
      (oreMapDeriv (deformedTimeDeriv dt dx daux ρ J u) M - ⁅N, M⁆) ψ = 0 :=
  evalDiffOp_laxResidual_eq_zero_of_linearSystem
    (lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero dt dx daux ρ J F u
      hxt hxaux htaux haux hcons hu)
    hM hT

/-! ### Deformation of differential operators and forward persistence -/

private theorem deformJetPoly_intertwine (L : Derivation R A A) (u : κ → A)
    (f : MvPolynomial (κ × ℕ) R) :
    deformJetPoly L u (jetTotalDerivX f) = L (deformJetPoly L u f) :=
  (apply_deformJetPoly L u f).symm

/-- Deforms a formal differential operator `M : DiffOp (jetTotalDerivX (R := R) (κ := κ))` with
differential polynomial coefficients into `M̄ : DiffOp L` as an `R`-algebra homomorphism replacing
each coefficient by `deformJetPoly L u` and `∂_x` by `L` (`M|_{∂_x^n → L^n}`). -/
noncomputable def deformDiffOp (L : Derivation R A A) (u : κ → A) :
    DiffOp (jetTotalDerivX (R := R) (κ := κ)) →ₐ[R] DiffOp L :=
  TauCeti.OreExtension.mapAlgHom (deformJetPoly L u) (fun _ ↦ rfl)
    (deformJetPoly_intertwine L u)

@[simp]
theorem coeff_deformDiffOp (L : Derivation R A A) (u : κ → A)
    (M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) (k : ℕ) :
    (deformDiffOp L u M).coeff k = deformJetPoly L u (M.coeff k) :=
  TauCeti.OreExtension.coeff_mapAlgHom (deformJetPoly L u) (fun _ ↦ rfl)
    (deformJetPoly_intertwine L u) M k

@[simp]
theorem deformDiffOp_C (L : Derivation R A A) (u : κ → A) (f : MvPolynomial (κ × ℕ) R) :
    deformDiffOp L u (TauCeti.OreExtension.C f) = TauCeti.OreExtension.C (deformJetPoly L u f) :=
  TauCeti.OreExtension.mapAlgHom_C _ _ _ f

@[simp]
theorem deformDiffOp_X (L : Derivation R A A) (u : κ → A) :
    deformDiffOp L u TauCeti.OreExtension.X = TauCeti.OreExtension.X :=
  TauCeti.OreExtension.mapAlgHom_X _ _ _

@[simp]
theorem deformDiffOp_monomial (L : Derivation R A A) (u : κ → A) (k : ℕ)
    (f : MvPolynomial (κ × ℕ) R) :
    deformDiffOp L u (TauCeti.OreExtension.monomial k f) =
      TauCeti.OreExtension.monomial k (deformJetPoly L u f) :=
  TauCeti.OreExtension.mapAlgHom_monomial _ _ _ k f

theorem deformDiffOp_mul (L : Derivation R A A) (u : κ → A)
    (N M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    deformDiffOp L u (N * M) = deformDiffOp L u N * deformDiffOp L u M :=
  map_mul (deformDiffOp L u) N M

theorem deformDiffOp_lie (L : Derivation R A A) (u : κ → A)
    (N M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    deformDiffOp L u ⁅N, M⁆ = ⁅deformDiffOp L u N, deformDiffOp L u M⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- **Coefficientwise deformed evolutionary chain rule for differential operators**: if
`L, T : Derivation R A A` commute (`⁅L, T⁆ = 0`) and `u : κ → A` satisfies
`T (u i) = deformJetPoly L u (F i)` for all `i : κ`, then `T(M̄) = (∂_t M)̄`. -/
theorem oreMapDeriv_deformDiffOp_eq
    {L T : Derivation R A A} {F : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hLT : ⁅L, T⁆ = 0)
    (hu : ∀ i, T (u i) = deformJetPoly L u (F i))
    (M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    oreMapDeriv T (deformDiffOp L u M) =
      deformDiffOp L u (oreMapDeriv (jetTotalDerivT F) M) := by
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  simp [apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLT hu]

/-- **Deformation of the Lax residual**: if `⁅L, T⁆ = 0` and
`∀ i, T (u i) = deformJetPoly L u (F i)`, then
`T(M̄) - [N̄, M̄] = (∂_t M - [N, M])̄`. -/
theorem deformedLaxResidual_eq_deformDiffOp
    {L T : Derivation R A A} {F : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hLT : ⁅L, T⁆ = 0)
    (hu : ∀ i, T (u i) = deformJetPoly L u (F i))
    (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    oreMapDeriv T (deformDiffOp L u M) - ⁅deformDiffOp L u N, deformDiffOp L u M⁆ =
      deformDiffOp L u (oreMapDeriv (jetTotalDerivT F) M - ⁅N, M⁆) := by
  rw [map_sub, oreMapDeriv_deformDiffOp_eq hLT hu M, deformDiffOp_lie]

/-- **Persistence of Lax representations under deformation (Main Theorem & Proposition 4, forward
direction)**: if `(M, N)` satisfies `∂_t M = [N, M]` along `u^i_t = F^i`, then for any commuting
`L, T : Derivation R A A` (`⁅L, T⁆ = 0`) and any solution `u : κ → A` of `T u^i = F̄^i`,
`T(M̄) = [N̄, M̄]`. -/
theorem deformedLaxEquation_of_undeformedLaxEquation
    {L T : Derivation R A A} {F : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hLT : ⁅L, T⁆ = 0)
    (hu : ∀ i, T (u i) = deformJetPoly L u (F i))
    (hLax : oreMapDeriv (jetTotalDerivT F) M = ⁅N, M⁆) :
    oreMapDeriv T (deformDiffOp L u M) =
      ⁅deformDiffOp L u N, deformDiffOp L u M⁆ := by
  rw [oreMapDeriv_deformDiffOp_eq hLT hu M, hLax, deformDiffOp_lie]

/-! ### `(x, t)`-jet Lax residual and differential-ideal equivalence (Proposition 4) -/

/-- Lifts a spatial differential operator `M : DiffOp (jetTotalDerivX (R := R) (κ := κ))` into the
`(x, t)`-jet Ore extension `DiffOp (bijetTotalDerivX (R := R) (κ := κ))` via `embedBijetZero`. -/
@[expose] noncomputable def embedBijetDiffOp :
    DiffOp (jetTotalDerivX (R := R) (κ := κ)) →ₐ[R]
      DiffOp (bijetTotalDerivX (R := R) (κ := κ)) :=
  TauCeti.OreExtension.mapAlgHom embedBijetZero (fun _ ↦ rfl)
    (fun f ↦ (bijetTotalDerivX_embedBijetZero f).symm)

@[simp]
theorem coeff_embedBijetDiffOp (M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) (k : ℕ) :
    (embedBijetDiffOp M).coeff k = embedBijetZero (M.coeff k) :=
  TauCeti.OreExtension.coeff_mapAlgHom embedBijetZero (fun _ ↦ rfl)
    (fun f ↦ (bijetTotalDerivX_embedBijetZero f).symm) M k

@[simp]
theorem embedBijetDiffOp_C (f : MvPolynomial (κ × ℕ) R) :
    embedBijetDiffOp (TauCeti.OreExtension.C f) = TauCeti.OreExtension.C (embedBijetZero f) :=
  TauCeti.OreExtension.mapAlgHom_C _ _ _ f

@[simp]
theorem embedBijetDiffOp_X :
    embedBijetDiffOp (TauCeti.OreExtension.X : DiffOp (jetTotalDerivX (R := R) (κ := κ))) =
      TauCeti.OreExtension.X :=
  TauCeti.OreExtension.mapAlgHom_X _ _ _

@[simp]
theorem embedBijetDiffOp_monomial (k : ℕ) (f : MvPolynomial (κ × ℕ) R) :
    embedBijetDiffOp (TauCeti.OreExtension.monomial k f) =
      TauCeti.OreExtension.monomial k (embedBijetZero f) :=
  TauCeti.OreExtension.mapAlgHom_monomial _ _ _ k f

private theorem deformBijetPoly_intertwine (L T : Derivation R A A) (u : κ → A)
    (f : MvPolynomial (κ × ℕ × ℕ) R) :
    deformBijetPoly L T u (bijetTotalDerivX f) = L (deformBijetPoly L T u f) :=
  (apply_deformBijetPoly_left L T u f).symm

/-- Evaluates a formal `(x, t)`-jet differential operator
`P : DiffOp (bijetTotalDerivX (R := R) (κ := κ))` into `DiffOp L` via `deformBijetPoly L T u`. -/
noncomputable def deformBijetDiffOp (L T : Derivation R A A) (u : κ → A) :
    DiffOp (bijetTotalDerivX (R := R) (κ := κ)) →ₐ[R] DiffOp L :=
  TauCeti.OreExtension.mapAlgHom (deformBijetPoly L T u) (fun _ ↦ rfl)
    (deformBijetPoly_intertwine L T u)

@[simp]
theorem coeff_deformBijetDiffOp (L T : Derivation R A A) (u : κ → A)
    (P : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) (k : ℕ) :
    (deformBijetDiffOp L T u P).coeff k = deformBijetPoly L T u (P.coeff k) :=
  TauCeti.OreExtension.coeff_mapAlgHom (deformBijetPoly L T u) (fun _ ↦ rfl)
    (deformBijetPoly_intertwine L T u) P k

@[simp]
theorem deformBijetDiffOp_embedBijetDiffOp (L T : Derivation R A A) (u : κ → A)
    (M : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    deformBijetDiffOp L T u (embedBijetDiffOp M) = deformDiffOp L u M := by
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  simp

/-- The universal `(x, t)`-jet Lax residual `∂_t M - [N, M]` in
`DiffOp (bijetTotalDerivX (R := R) (κ := κ))`. -/
@[expose] noncomputable def jetLaxResidual (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    DiffOp (bijetTotalDerivX (R := R) (κ := κ)) :=
  oreMapDeriv bijetTotalDerivT (embedBijetDiffOp M) -
    ⁅embedBijetDiffOp N, embedBijetDiffOp M⁆

theorem jetLaxResidual_def (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    jetLaxResidual M N =
      oreMapDeriv bijetTotalDerivT (embedBijetDiffOp M) -
        ⁅embedBijetDiffOp N, embedBijetDiffOp M⁆ :=
  rfl

private noncomputable def evalBijetJet (F : κ → MvPolynomial (κ × ℕ) R) :
    MvPolynomial (κ × ℕ × ℕ) R →ₐ[R] MvPolynomial (κ × ℕ) R :=
  aeval fun imp : κ × ℕ × ℕ ↦ (jetTotalDerivT F)^[imp.2.2] (X (imp.1, imp.2.1))

private lemma evalBijetJet_X (F : κ → MvPolynomial (κ × ℕ) R) (i : κ) (m p : ℕ) :
    evalBijetJet F (X (i, m, p)) = (jetTotalDerivT F)^[p] (X (i, m)) :=
  aeval_X _ (i, m, p)

private lemma evalBijetJet_embedBijetZero (F : κ → MvPolynomial (κ × ℕ) R)
    (g : MvPolynomial (κ × ℕ) R) :
    evalBijetJet F (embedBijetZero g) = g := by
  rw [embedBijetZero_def, evalBijetJet, aeval_rename]
  have hcomp :
      (fun imp : κ × ℕ × ℕ ↦ (jetTotalDerivT F)^[imp.2.2] (MvPolynomial.X (imp.1, imp.2.1))) ∘
        (fun im : κ × ℕ ↦ (im.1, im.2, (0 : ℕ))) = MvPolynomial.X := by
    funext ⟨i, m⟩
    simp
  rw [hcomp, aeval_X_left]
  rfl

private theorem evalBijetJet_bijetTotalDerivX (F : κ → MvPolynomial (κ × ℕ) R)
    (f : MvPolynomial (κ × ℕ × ℕ) R) :
    evalBijetJet F (bijetTotalDerivX f) = jetTotalDerivX (evalBijetJet F f) := by
  refine (map_aeval_eq_aeval_derivation jetTotalDerivX _ bijetTotalDerivX ?_ f).symm
  rintro ⟨i, m, p⟩
  dsimp only
  rw [bijetTotalDerivX_X, aeval_X]
  have hX : (jetTotalDerivX (R := R) (κ := κ)) (X (i, m)) = X (i, m + 1) :=
    jetTotalDerivX_X i m
  have hcomm : Function.Commute (jetTotalDerivT F) (jetTotalDerivX (R := R) (κ := κ)) := by
    intro g
    exact (sub_eq_zero.mp (Derivation.congr_fun (lie_jetTotalDerivX_jetTotalDerivT F) g)).symm
  rw [← hX, (hcomm.iterate_left p) (X (i, m))]

private noncomputable def evalBijetDiffOp (F : κ → MvPolynomial (κ × ℕ) R) :
    DiffOp (bijetTotalDerivX (R := R) (κ := κ)) →ₐ[R]
      DiffOp (jetTotalDerivX (R := R) (κ := κ)) :=
  TauCeti.OreExtension.mapAlgHom
    (σ' := AlgHom.id R (MvPolynomial (κ × ℕ) R))
    (δ' := (jetTotalDerivX (R := R) (κ := κ)).toSigmaDerivation)
    (evalBijetJet F) (fun _ ↦ rfl) (evalBijetJet_bijetTotalDerivX F)

private lemma coeff_evalBijetDiffOp (F : κ → MvPolynomial (κ × ℕ) R)
    (P : DiffOp (bijetTotalDerivX (R := R) (κ := κ))) (k : ℕ) :
    (evalBijetDiffOp F P).coeff k = evalBijetJet F (P.coeff k) := by
  rw [evalBijetDiffOp]
  exact TauCeti.OreExtension.coeff_mapAlgHom
    (σ := AlgHom.id R (MvPolynomial (κ × ℕ × ℕ) R))
    (δ := (bijetTotalDerivX (R := R) (κ := κ)).toSigmaDerivation)
    (σ' := AlgHom.id R (MvPolynomial (κ × ℕ) R))
    (δ' := (jetTotalDerivX (R := R) (κ := κ)).toSigmaDerivation)
    (evalBijetJet F) (fun _ ↦ rfl) (evalBijetJet_bijetTotalDerivX F) P k

private lemma evalBijetDiffOp_embedBijetDiffOp (F : κ → MvPolynomial (κ × ℕ) R)
    (P : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    evalBijetDiffOp F (embedBijetDiffOp P) = P := by
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  rw [coeff_evalBijetDiffOp, coeff_embedBijetDiffOp, evalBijetJet_embedBijetZero]

/-- Sanity check: if the `∂_x`-differential ideal generated by the coefficients of
`jetLaxResidual M N` is contained in that generated by `u^i_t - F^i`, then `(M, N)` satisfies
the `(1+1)`-dimensional Lax equation `∂_t M = [N, M]`. -/
theorem oreMapDeriv_jetTotalDerivT_eq_lie_of_differentialSpan
    {F : κ → MvPolynomial (κ × ℕ) R}
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hle :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) ≤
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    oreMapDeriv (jetTotalDerivT F) M = ⁅N, M⁆ := by
  have hdiffKer : (RingHom.ker (evalBijetJet F : MvPolynomial (κ × ℕ × ℕ) R →+*
      MvPolynomial (κ × ℕ) R)).IsDifferential bijetTotalDerivX :=
    Ideal.isDifferential_ker fun f ↦ evalBijetJet_bijetTotalDerivX F f
  have hsub :
      (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i)) ⊆
        (RingHom.ker (evalBijetJet F : MvPolynomial (κ × ℕ × ℕ) R →+*
          MvPolynomial (κ × ℕ) R) : Set (MvPolynomial (κ × ℕ × ℕ) R)) := by
    rintro _ ⟨i, rfl⟩
    change evalBijetJet F (X (i, 0, 1) - embedBijetZero (F i)) = 0
    rw [map_sub, evalBijetJet_embedBijetZero, evalBijetJet_X, Function.iterate_one,
      jetTotalDerivT_X, Function.iterate_zero_apply, sub_self]
  have hker_le :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) ≤
        RingHom.ker (evalBijetJet F : MvPolynomial (κ × ℕ × ℕ) R →+* MvPolynomial (κ × ℕ) R) :=
    hle.trans ((Ideal.differentialSpan_le_iff hdiffKer).mpr hsub)
  have hev_T : ∀ g : MvPolynomial (κ × ℕ) R,
      evalBijetJet F (bijetTotalDerivT (embedBijetZero g)) = jetTotalDerivT F g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
        Derivation.map_algebraMap]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p ip hp =>
      rcases ip with ⟨i, m⟩
      simp only [map_mul, embedBijetZero_X, Derivation.leibniz, bijetTotalDerivT_X, smul_eq_mul,
        map_add, hp, evalBijetJet_embedBijetZero, evalBijetJet_X, Nat.zero_add,
        Function.iterate_one, Function.iterate_zero_apply, jetTotalDerivT_X]
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  have hk0 : evalBijetJet F ((jetLaxResidual M N).coeff k) = 0 :=
    hker_le (Ideal.mem_differentialSpan_of_mem bijetTotalDerivX ⟨k, rfl⟩)
  have hev_res :
      evalBijetDiffOp F (jetLaxResidual M N) = oreMapDeriv (jetTotalDerivT F) M - ⁅N, M⁆ := by
    rw [jetLaxResidual_def, map_sub, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
      evalBijetDiffOp_embedBijetDiffOp F N, evalBijetDiffOp_embedBijetDiffOp F M]
    congr 1
    refine TauCeti.OreExtension.ext fun j ↦ ?_
    rw [coeff_evalBijetDiffOp, coeff_oreMapDeriv, coeff_embedBijetDiffOp,
      hev_T, coeff_oreMapDeriv]
  have hcoeff := congrArg (fun P : DiffOp (jetTotalDerivX (R := R) (κ := κ)) ↦ P.coeff k) hev_res
  have hlhs : (evalBijetDiffOp F (jetLaxResidual M N)).coeff k = 0 := by
    rw [coeff_evalBijetDiffOp]
    exact hk0
  rw [hlhs, TauCeti.OreExtension.coeff_sub] at hcoeff
  exact sub_eq_zero.mp hcoeff.symm

/-- When `⁅L, T⁆ = 0`, evaluating `jetLaxResidual M N` via `deformBijetDiffOp L T u` yields the
exact deformed Lax residual `T(M̄) - [N̄, M̄]` for differential operators `M, N` of arbitrary
order. -/
theorem deformBijetDiffOp_jetLaxResidual_eq_of_lie_eq_zero
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))) :
    deformBijetDiffOp L T u (jetLaxResidual M N) =
      oreMapDeriv T (deformDiffOp L u M) - ⁅deformDiffOp L u N, deformDiffOp L u M⁆ := by
  rw [jetLaxResidual_def, map_sub, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
    deformBijetDiffOp_embedBijetDiffOp, deformBijetDiffOp_embedBijetDiffOp]
  congr 1
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  rw [coeff_deformBijetDiffOp, coeff_oreMapDeriv, coeff_embedBijetDiffOp,
    ← apply_deformBijetPoly_right hLT, deformBijetPoly_embedBijetZero,
    coeff_oreMapDeriv, coeff_deformDiffOp]

private theorem deformBijetPoly_bijetTotalDerivT_embedOrderZero
    (L T : Derivation R A A) (u : κ → A) (g : MvPolynomial κ R) :
    deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero (embedOrderZero g))) =
      T (aeval u g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [embedBijetZero_def]
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, embedOrderZero_X, embedBijetZero_X, Derivation.leibniz,
      bijetTotalDerivT_X, smul_eq_mul, map_add, hp, deformBijetPoly_X,
      Nat.zero_add, Function.iterate_zero_apply, Function.iterate_one,
      deformBijetPoly_embedBijetZero, deformJetPoly_embedOrderZero, aeval_X]

/-- When all coefficients of `M` are order-zero differential polynomials (depending only on `u^i`),
`deformBijetDiffOp L T u (jetLaxResidual M N) = T(M̄) - [N̄, M̄]` holds unconditionally without
assuming `[L, T] = 0`. -/
theorem deformBijetDiffOp_jetLaxResidual_eq_of_orderZero
    (L T : Derivation R A A) (u : κ → A)
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hM0 : ∀ k : ℕ, M.coeff k ∈ (embedOrderZero (R := R) (κ := κ)).range) :
    deformBijetDiffOp L T u (jetLaxResidual M N) =
      oreMapDeriv T (deformDiffOp L u M) - ⁅deformDiffOp L u N, deformDiffOp L u M⁆ := by
  rw [jetLaxResidual_def, map_sub, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
    deformBijetDiffOp_embedBijetDiffOp, deformBijetDiffOp_embedBijetDiffOp]
  congr 1
  refine TauCeti.OreExtension.ext fun k ↦ ?_
  obtain ⟨g, hg⟩ := hM0 k
  rw [coeff_deformBijetDiffOp, coeff_oreMapDeriv, coeff_embedBijetDiffOp,
    coeff_oreMapDeriv, coeff_deformDiffOp]
  change deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero (M.coeff k))) =
    T (deformJetPoly L u (M.coeff k))
  rw [← hg]
  change deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero (embedOrderZero g))) =
    T (deformJetPoly L u (embedOrderZero g))
  rw [deformBijetPoly_bijetTotalDerivT_embedOrderZero, deformJetPoly_embedOrderZero]

private theorem eval_jetLaxResidual_zero_iff_deformedSystem
    (L T : Derivation R A A) (u : κ → A)
    {F : κ → MvPolynomial (κ × ℕ) R}
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    (∀ k : ℕ, deformBijetPoly L T u ((jetLaxResidual M N).coeff k) = 0) ↔
      (∀ i : κ, T (u i) = deformJetPoly L u (F i)) := by
  let I : Ideal (MvPolynomial (κ × ℕ × ℕ) R) :=
    RingHom.ker (deformBijetPoly L T u : MvPolynomial (κ × ℕ × ℕ) R →+* A)
  have hI : I.IsDifferential bijetTotalDerivX :=
    Ideal.isDifferential_ker fun f ↦ (apply_deformBijetPoly_left L T u f).symm
  have h1 :
      (∀ k : ℕ, deformBijetPoly L T u ((jetLaxResidual M N).coeff k) = 0) ↔
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) ≤ I := by
    rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
    rfl
  have h2 :
      (∀ i : κ, T (u i) = deformJetPoly L u (F i)) ↔
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i)) ≤ I := by
    rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
    refine forall_congr' fun i ↦ ?_
    change T (u i) = deformJetPoly L u (F i) ↔
      deformBijetPoly L T u (X (i, 0, 1) - embedBijetZero (F i)) = 0
    rw [map_sub, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one,
      deformBijetPoly_embedBijetZero, sub_eq_zero]
  rw [h1, h2, hLaxEquiv]

/-- **Equivalence between the deformed Lax representation and the deformed system (Proposition 4,
general commuting derivations)**: if `⁅L, T⁆ = 0` and the `(x, t)`-jet Lax residual `∂_t M - [N, M]`
generates the same `∂_x`-differential ideal as `u^i_t - F^i`, then `T(M̄) = [N̄, M̄]` holds if and
only if `T u^i = F̄^i` for all `i : κ`. -/
theorem deformedLaxEquation_iff_of_lie_eq_zero
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    {F : κ → MvPolynomial (κ × ℕ) R}
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    oreMapDeriv T (deformDiffOp L u M) = ⁅deformDiffOp L u N, deformDiffOp L u M⁆ ↔
      ∀ i : κ, T (u i) = deformJetPoly L u (F i) := by
  have hres :
      oreMapDeriv T (deformDiffOp L u M) = ⁅deformDiffOp L u N, deformDiffOp L u M⁆ ↔
        ∀ k : ℕ, deformBijetPoly L T u ((jetLaxResidual M N).coeff k) = 0 := by
    rw [← sub_eq_zero, ← deformBijetDiffOp_jetLaxResidual_eq_of_lie_eq_zero hLT u M N]
    constructor
    · intro h0 k
      simpa [coeff_deformBijetDiffOp] using
        congrArg (fun P : DiffOp L ↦ P.coeff k) h0
    · intro hk
      refine TauCeti.OreExtension.ext fun k ↦ ?_
      simpa [coeff_deformBijetDiffOp] using hk k
  exact hres.trans (eval_jetLaxResidual_zero_iff_deformedSystem L T u hLaxEquiv)

/-- **Equivalence between the deformed Lax representation and the deformed system (Main Theorem
& Proposition 4, unconditional order-zero `M`)**: when `(M, N)` has order-zero spatial
coefficients in `M` (as in KdV `∂_x^2 + u - λ`) and its `(x, t)`-jet Lax residual generates the
same `∂_x`-differential ideal as `u^i_t - F^i`, the deformed Lax equation `T̂(M̄) = [N̄, M̄]` is
equivalent to `T̂ u^i = F̄^i` unconditionally without assuming `[L̂, T̂] = 0` upfront. -/
theorem deformedLaxEquation_iff_deformedSystem
    (L T : Derivation R A A) (u : κ → A)
    {F : κ → MvPolynomial (κ × ℕ) R}
    {M N : DiffOp (jetTotalDerivX (R := R) (κ := κ))}
    (hM0 : ∀ k : ℕ, M.coeff k ∈ (embedOrderZero (R := R) (κ := κ)).range)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    oreMapDeriv T (deformDiffOp L u M) = ⁅deformDiffOp L u N, deformDiffOp L u M⁆ ↔
      ∀ i : κ, T (u i) = deformJetPoly L u (F i) := by
  have hres :
      oreMapDeriv T (deformDiffOp L u M) = ⁅deformDiffOp L u N, deformDiffOp L u M⁆ ↔
        ∀ k : ℕ, deformBijetPoly L T u ((jetLaxResidual M N).coeff k) = 0 := by
    rw [← sub_eq_zero, ← deformBijetDiffOp_jetLaxResidual_eq_of_orderZero L T u hM0]
    constructor
    · intro h0 k
      simpa [coeff_deformBijetDiffOp] using
        congrArg (fun P : DiffOp L ↦ P.coeff k) h0
    · intro hk
      refine TauCeti.OreExtension.ext fun k ↦ ?_
      simpa [coeff_deformBijetDiffOp] using hk k
  exact hres.trans (eval_jetLaxResidual_zero_iff_deformedSystem L T u hLaxEquiv)

/-- **Instantiation of Proposition 4 on the deformed operators `(L̂, T̂)` (order-zero `M`)**:
whenever `M` has order-zero spatial coefficients (`∀ k, M.coeff k ∈ embedOrderZero.range`),
`T̂(M̄) = [N̄, M̄]` is equivalent to `T̂ u^i = F̄^i` unconditionally without assuming
`[L̂, T̂] = 0`. -/
theorem deformedLaxEquation_deformedOperators_iff [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ)))
    (hM0 : ∀ k : ℕ, M.coeff k ∈ (embedOrderZero (R := R) (κ := κ)).range)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    oreMapDeriv (deformedTimeDeriv dt dx daux ρ J u)
        (deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M) =
      ⁅deformDiffOp (deformedSpatialDeriv dx daux ρ u) u N,
        deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M⁆ ↔
      ∀ i : κ,
        deformedTimeDeriv dt dx daux ρ J u (u i) =
          deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i) :=
  deformedLaxEquation_iff_deformedSystem
    (deformedSpatialDeriv dx daux ρ u) (deformedTimeDeriv dt dx daux ρ J u)
    u hM0 hLaxEquiv

/-- **Instantiation of Proposition 4 on `(L̂, T̂)` (arbitrary `M`, given `[L̂, T̂] = 0`)**: when
`⁅L̂, T̂⁆ = 0`, `T̂(M̄) = [N̄, M̄]` is equivalent to `T̂ u^i = F̄^i` for arbitrary differential
operators `M, N`. -/
theorem deformedLaxEquation_deformedOperators_iff_of_lie_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ)))
    (hLT : ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ = 0)
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i))) :
    oreMapDeriv (deformedTimeDeriv dt dx daux ρ J u)
        (deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M) =
      ⁅deformDiffOp (deformedSpatialDeriv dx daux ρ u) u N,
        deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M⁆ ↔
      ∀ i : κ,
        deformedTimeDeriv dt dx daux ρ J u (u i) =
          deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i) :=
  deformedLaxEquation_iff_of_lie_eq_zero hLT u hLaxEquiv

/-- **Forward Proposition 4 from the deformed system for arbitrary `(M, N)`**: if `dx, dt, daux`
pairwise commute, `(ρ α, J α)` are conservation laws for `F`, and `u` solves the deformed system
`T̂ u^i = F̄^i`, then Proposition 1 gives `[L̂, T̂] = 0` and hence `T̂(M̄) = [N̄, M̄]` holds for
arbitrary differential operators `(M, N)` whose `(x, t)`-jet Lax residual generates the same
`∂_x`-differential ideal as `u^i_t - F^i`. -/
theorem deformedLaxEquation_of_deformedSystem [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (M N : DiffOp (jetTotalDerivX (R := R) (κ := κ)))
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α))
    (hLaxEquiv :
      Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun k : ℕ ↦ (jetLaxResidual M N).coeff k) =
        Ideal.differentialSpan bijetTotalDerivX
          (Set.range fun i : κ ↦ X (i, 0, 1) - embedBijetZero (F i)))
    (hu : ∀ i : κ,
      deformedTimeDeriv dt dx daux ρ J u (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i)) :
    oreMapDeriv (deformedTimeDeriv dt dx daux ρ J u)
        (deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M) =
      ⁅deformDiffOp (deformedSpatialDeriv dx daux ρ u) u N,
        deformDiffOp (deformedSpatialDeriv dx daux ρ u) u M⁆ :=
  (deformedLaxEquation_deformedOperators_iff_of_lie_eq_zero dt dx daux ρ J F u M N
    (lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero dt dx daux ρ J F u
      hxt hxaux htaux haux hcons hu)
    hLaxEquiv).mpr hu

end DifferentialOperators

end Papers.arxiv_2305_08449
