module

public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2305_08449.DeformationAlgorithm

import Mathlib.Tactic.Ring

/-!
# Generalized Deformation Algorithm

This module formalizes Section 4 (*"Generalized deformation algorithm"*, lines 312–352) of
Matteo Casati and Danda Zhang, *"Multidimensional Integrable Deformations of Integrable PDEs"*
(`arXiv:2305.08449v1`).

## Main declarations

* `bijetTotalDerivX` and `bijetTotalDerivT`: formal total spatial and time derivatives $\partial_x$
  and $\partial_t$ on the $(x, t)$-jet polynomial ring `MvPolynomial (κ × ℕ × ℕ) R`, with
  $[\partial_x, \partial_t] = 0$ (`lie_bijetTotalDerivX_bijetTotalDerivT`).
* `IsBijetConservationLaw` and `IsBijetConservationLawMod`: off-shell
  $\partial_t \rho_\alpha = \partial_x J_\alpha$ and on-shell
  $\partial_t \rho_\alpha - \partial_x J_\alpha \in \langle F \rangle_{\partial_x}$ conservation
  laws for densities and currents depending on arbitrary $(x, t)$-derivatives.
* `embedBijetZero` and `deformBijetPoly`: canonical injection from spatial jets to $(x, t)$-jets
  and deformed differential polynomial evaluation
  $\bar{f} = f(u, \hat{T}u, \hat{L}u, \dots, \hat{L}^n \hat{T}^p u)$.
* `genDeformedSpatialDeriv` and `genDeformedTimeDeriv`: generalized deformed operators
  $\hat{L} = \partial_x + \sum_\alpha \bar{\rho}_\alpha \partial_{x^\alpha}$ and
  $\hat{T} = \partial_t + \sum_\alpha \bar{J}_\alpha \partial_{x^\alpha}$.
* `apply_deformBijetPoly_left` and `apply_deformBijetPoly_right`: deformed chain rules
  $\hat{L}\bar{f} = \overline{\partial_x f}$ and $\hat{T}\bar{f} = \overline{\partial_t f}$.
* `lie_genDeformedSpatialDeriv_genDeformedTimeDeriv_eq_sum`,
  `genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero`,
  `genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero_mod`,
  `lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod`,
  `lie_genDeformedOperators_eq_zero_of_order_le_one_multi`, and
  `lie_genDeformedOperators_eq_zero_of_order_le_one`: commutator formula
  $[\hat{L}, \hat{T}] =
    \sum_\alpha (\hat{L}\bar{J}_\alpha - \hat{T}\bar{\rho}_\alpha)\partial_{x^\alpha}$ and
    non-circular commutativity $[\hat{L}, \hat{T}] = 0$ in arbitrary
  $(D+1)$ dimensions under implicit-function determinant regularity.
* `exists_genDeformedOperators_order_le_one_comm` and
  `exists_genDeformedOperators_order_le_one_multi_mod_comm`: explicit non-vacuity witnesses with
  genuine $u_x$-dependent densities for both the single-law off-shell case and the two-auxiliary
  on-shell modulo-$F$ case (`IsBijetConservationLawMod`).
* `exists_not_apply_deformBijetPoly_right`,
  `exists_genDeformedOperators_higherOrder_lie_ne_zero`, and
  `exists_genDeformedOperators_order_le_one_not_regular_lie_ne_zero`: explicit counterexamples
  showing that $\hat{T}\bar{f} = \overline{\partial_t f}$ fails when $[\hat{L}, \hat{T}] \neq 0$
  and that the unrestricted Section 4 claim $[\hat{L}, \hat{T}] = 0$ fails both for higher-order
  $(x, t)$-jet densities and for order-$\le 1$ densities lacking Jacobian regularity.

## Source correspondence

* Non-evolutionary equations and conservation laws `\label{eq:gconsq}` (lines 313–322):
  `bijetTotalDerivX`, `bijetTotalDerivT`, `lie_bijetTotalDerivX_bijetTotalDerivT`,
  `IsBijetConservationLaw`, `IsBijetConservationLawMod`.
* Generalized deformed operators $\hat{L}, \hat{T}$ and deformed equation (lines 323–331):
  `embedBijetZero`, `deformBijetPoly`, `genDeformedSpatialDeriv`, `genDeformedTimeDeriv`.
* Generalized commutativity $[\hat{L}, \hat{T}] = 0$ and `\label{eq:gcommTL}` (lines 332–352):
  `apply_deformBijetPoly_left`, `apply_deformBijetPoly_right`,
  `lie_genDeformedSpatialDeriv_genDeformedTimeDeriv_eq_sum`,
  `genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero`,
  `genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero_mod`,
  `lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod`,
  `lie_genDeformedOperators_eq_zero_of_order_le_one_multi`,
  `lie_genDeformedOperators_eq_zero_of_order_le_one`,
  `exists_genDeformedOperators_order_le_one_comm`,
  `exists_genDeformedOperators_order_le_one_multi_mod_comm`,
  `exists_not_apply_deformBijetPoly_right`,
  `exists_genDeformedOperators_higherOrder_lie_ne_zero`,
  `exists_genDeformedOperators_order_le_one_not_regular_lie_ne_zero`.

## Formalization notes

* The unrestricted Section 4 derivation in lines 333–352 assumes $\hat{T}\bar{f} =
  \overline{\partial_t f}$ (lines 343–351) without already knowing $[\hat{L}, \hat{T}] = 0$, and
  then concludes $[\hat{L}, \hat{T}] = 0$ for arbitrary $(x, t)$-jet densities $\rho_\alpha$.
  In general, $\hat{T}\bar{f} = \overline{\partial_t f}$ fails when $[\hat{L}, \hat{T}] \neq 0$
  (`exists_not_apply_deformBijetPoly_right`), and $[\hat{L}, \hat{T}] = 0$ fails both for
  higher-order $(x, t)$-jet densities (`exists_genDeformedOperators_higherOrder_lie_ne_zero`) and
  for order-$\le 1$ densities when implicit-function Jacobian determinant regularity fails
  (`exists_genDeformedOperators_order_le_one_not_regular_lie_ne_zero`).
* Non-circular compatibility theorems are established under $[\hat{L}, \hat{T}] = 0$ (both
  off-shell and on-shell modulo $F = 0$) and unconditionally in arbitrary $(D+1)$ dimensions
  (`[Fintype ι]`) for order-$\le 1$ spatial densities $\rho_\alpha(u, u_x)$ with regular
  implicit-function Jacobian determinant.
-/

@[expose] public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation

section BijetPolynomials

variable {R κ : Type*} [CommRing R]

/-- The formal total spatial derivative `∂_x` on the `(x, t)`-jet polynomial ring
`MvPolynomial (κ × ℕ × ℕ) R`, sending each jet coordinate `X (i, m, p)` (representing
`u^i_{xm, tp} = ∂_x^m ∂_t^p u^i`) to `X (i, m + 1, p)`. -/
noncomputable def bijetTotalDerivX :
    Derivation R (MvPolynomial (κ × ℕ × ℕ) R) (MvPolynomial (κ × ℕ × ℕ) R) :=
  MvPolynomial.mkDerivation R (fun imp : κ × ℕ × ℕ ↦ X (imp.1, imp.2.1 + 1, imp.2.2))

theorem bijetTotalDerivX_def :
    bijetTotalDerivX (R := R) (κ := κ) =
      MvPolynomial.mkDerivation R (fun imp : κ × ℕ × ℕ ↦ X (imp.1, imp.2.1 + 1, imp.2.2)) :=
  rfl

@[simp]
theorem bijetTotalDerivX_X (i : κ) (m p : ℕ) :
    bijetTotalDerivX (X (i, m, p) : MvPolynomial (κ × ℕ × ℕ) R) = X (i, m + 1, p) := by
  simp [bijetTotalDerivX_def]

@[simp]
theorem iterate_bijetTotalDerivX_X (k : ℕ) (i : κ) (m p : ℕ) :
    (bijetTotalDerivX (R := R) (κ := κ))^[k] (X (i, m, p)) = X (i, m + k, p) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, bijetTotalDerivX_X, ih, Nat.add_right_comm, Nat.add_assoc]

/-- The formal total time derivative `∂_t` on the `(x, t)`-jet polynomial ring
`MvPolynomial (κ × ℕ × ℕ) R`, sending each jet coordinate `X (i, m, p)` (representing
`u^i_{xm, tp} = ∂_x^m ∂_t^p u^i`) to `X (i, m, p + 1)`. -/
noncomputable def bijetTotalDerivT :
    Derivation R (MvPolynomial (κ × ℕ × ℕ) R) (MvPolynomial (κ × ℕ × ℕ) R) :=
  MvPolynomial.mkDerivation R (fun imp : κ × ℕ × ℕ ↦ X (imp.1, imp.2.1, imp.2.2 + 1))

theorem bijetTotalDerivT_def :
    bijetTotalDerivT (R := R) (κ := κ) =
      MvPolynomial.mkDerivation R (fun imp : κ × ℕ × ℕ ↦ X (imp.1, imp.2.1, imp.2.2 + 1)) :=
  rfl

@[simp]
theorem bijetTotalDerivT_X (i : κ) (m p : ℕ) :
    bijetTotalDerivT (X (i, m, p) : MvPolynomial (κ × ℕ × ℕ) R) = X (i, m, p + 1) := by
  simp [bijetTotalDerivT_def]

@[simp]
theorem iterate_bijetTotalDerivT_X (k : ℕ) (i : κ) (m p : ℕ) :
    (bijetTotalDerivT (R := R) (κ := κ))^[k] (X (i, m, p)) = X (i, m, p + k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, bijetTotalDerivT_X, ih, Nat.add_right_comm, Nat.add_assoc]

/-- The formal total derivatives `∂_x` and `∂_t` on `MvPolynomial (κ × ℕ × ℕ) R` commute:
`[∂_x, ∂_t] = 0`. -/
theorem lie_bijetTotalDerivX_bijetTotalDerivT :
    ⁅bijetTotalDerivX (R := R) (κ := κ), bijetTotalDerivT (R := R) (κ := κ)⁆ = 0 := by
  refine derivation_ext fun ⟨i, m, p⟩ ↦ ?_
  rw [Derivation.commutator_apply, bijetTotalDerivX_X, bijetTotalDerivT_X, bijetTotalDerivT_X,
    bijetTotalDerivX_X, sub_self, zero_apply]

/-- A pair `(ρ, J)` in `MvPolynomial (κ × ℕ × ℕ) R` is a conservation law in the generalized
deformation framework if `∂_t ρ = ∂_x J`. -/
def IsBijetConservationLaw (ρ J : MvPolynomial (κ × ℕ × ℕ) R) : Prop :=
  bijetTotalDerivT ρ = bijetTotalDerivX J

theorem isBijetConservationLaw_def (ρ J : MvPolynomial (κ × ℕ × ℕ) R) :
    IsBijetConservationLaw ρ J = (bijetTotalDerivT ρ = bijetTotalDerivX J) :=
  rfl

@[simp, grind =]
theorem isBijetConservationLaw_iff (ρ J : MvPolynomial (κ × ℕ × ℕ) R) :
    IsBijetConservationLaw ρ J ↔ bijetTotalDerivT ρ = bijetTotalDerivX J :=
  Iff.rfl

/-- An on-shell `(x, t)`-jet conservation law `(ρ, J)` modulo a differential equation system
`F : ω → MvPolynomial (κ × ℕ × ℕ) R`: `∂_t ρ - ∂_x J` lies in the `∂_x`-differential ideal
generated by `Set.range F` (covering non-evolutionary PDEs in Section 4, line 313). -/
def IsBijetConservationLawMod {ω : Type*} (F : ω → MvPolynomial (κ × ℕ × ℕ) R)
    (ρ J : MvPolynomial (κ × ℕ × ℕ) R) : Prop :=
  bijetTotalDerivT ρ - bijetTotalDerivX J ∈ Ideal.differentialSpan bijetTotalDerivX (Set.range F)

theorem isBijetConservationLawMod_def {ω : Type*} (F : ω → MvPolynomial (κ × ℕ × ℕ) R)
    (ρ J : MvPolynomial (κ × ℕ × ℕ) R) :
    IsBijetConservationLawMod F ρ J =
      (bijetTotalDerivT ρ - bijetTotalDerivX J ∈
        Ideal.differentialSpan bijetTotalDerivX (Set.range F)) :=
  rfl

@[simp, grind =]
theorem isBijetConservationLawMod_iff {ω : Type*} (F : ω → MvPolynomial (κ × ℕ × ℕ) R)
    (ρ J : MvPolynomial (κ × ℕ × ℕ) R) :
    IsBijetConservationLawMod F ρ J ↔
      bijetTotalDerivT ρ - bijetTotalDerivX J ∈
        Ideal.differentialSpan bijetTotalDerivX (Set.range F) :=
  Iff.rfl

theorem IsBijetConservationLaw.to_mod {ω : Type*} (F : ω → MvPolynomial (κ × ℕ × ℕ) R)
    {ρ J : MvPolynomial (κ × ℕ × ℕ) R} (hcons : IsBijetConservationLaw ρ J) :
    IsBijetConservationLawMod F ρ J := by
  rw [isBijetConservationLawMod_iff, (isBijetConservationLaw_iff ρ J).mp hcons, sub_self]
  exact Ideal.zero_mem _

/-- Embeds a purely spatial jet polynomial `f : MvPolynomial (κ × ℕ) R` into the `(x, t)`-jet
polynomial ring `MvPolynomial (κ × ℕ × ℕ) R` at time derivative order `0` via
`X (i, m) ↦ X (i, m, 0)`. -/
noncomputable def embedBijetZero : MvPolynomial (κ × ℕ) R →ₐ[R] MvPolynomial (κ × ℕ × ℕ) R :=
  MvPolynomial.rename (fun im : κ × ℕ ↦ (im.1, im.2, (0 : ℕ)))

theorem embedBijetZero_def :
    embedBijetZero (R := R) (κ := κ) =
      MvPolynomial.rename (fun im : κ × ℕ ↦ (im.1, im.2, (0 : ℕ))) :=
  rfl

@[simp]
theorem embedBijetZero_X (i : κ) (m : ℕ) :
    embedBijetZero (X (i, m) : MvPolynomial (κ × ℕ) R) = X (i, m, 0) :=
  rename_X _ (i, m)

@[simp]
theorem bijetTotalDerivX_embedBijetZero (f : MvPolynomial (κ × ℕ) R) :
    bijetTotalDerivX (embedBijetZero f) = embedBijetZero (jetTotalDerivX f) := by
  induction f using induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p im hp =>
    rcases im with ⟨i, m⟩
    simp [Derivation.leibniz, hp]

end BijetPolynomials

section GeneralizedDeformedOperators

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Generalized deformed evaluation of an `(x, t)`-jet differential polynomial
`f : MvPolynomial (κ × ℕ × ℕ) R` along derivations `L, T : Derivation R A A` and field tuple
`u : κ → A`, substituting `L^[m] (T^[p] (u i))` for each jet coordinate `X (i, m, p)`
(representing `f̄ = f(u, T̂ u, L̂ u, …, L̂^n T̂^p u)`). -/
noncomputable def deformBijetPoly (L T : Derivation R A A) (u : κ → A) :
    MvPolynomial (κ × ℕ × ℕ) R →ₐ[R] A :=
  aeval (fun imp : κ × ℕ × ℕ ↦ L^[imp.2.1] (T^[imp.2.2] (u imp.1)))

theorem deformBijetPoly_def (L T : Derivation R A A) (u : κ → A) :
    deformBijetPoly L T u =
      aeval (fun imp : κ × ℕ × ℕ ↦ L^[imp.2.1] (T^[imp.2.2] (u imp.1))) :=
  rfl

@[simp]
theorem deformBijetPoly_X (L T : Derivation R A A) (u : κ → A) (i : κ) (m p : ℕ) :
    deformBijetPoly L T u (X (i, m, p)) = L^[m] (T^[p] (u i)) :=
  aeval_X _ (i, m, p)

@[simp]
theorem deformBijetPoly_embedBijetZero (L T : Derivation R A A) (u : κ → A)
    (f : MvPolynomial (κ × ℕ) R) :
    deformBijetPoly L T u (embedBijetZero f) = deformJetPoly L u f := by
  simp [deformBijetPoly_def, deformJetPoly_def, differentialAeval_def, embedBijetZero_def,
    aeval_rename, Function.comp_def]

/-- Generalized deformed spatial derivation `L̂ = ∂_x + ∑_α ρ̄_α ∂_{x^α}` where
`ρ̄_α = deformBijetPoly L T u (ρ α)`. -/
noncomputable def genDeformedSpatialDeriv [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) : Derivation R A A :=
  dx + ∑ α : ι, (deformBijetPoly L T u (ρ α)) • daux α

theorem genDeformedSpatialDeriv_def [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) :
    genDeformedSpatialDeriv dx daux ρ u L T =
      dx + ∑ α : ι, (deformBijetPoly L T u (ρ α)) • daux α :=
  rfl

@[simp]
theorem genDeformedSpatialDeriv_apply [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) (a : A) :
    genDeformedSpatialDeriv dx daux ρ u L T a =
      dx a + ∑ α : ι, deformBijetPoly L T u (ρ α) * daux α a := by
  simp [genDeformedSpatialDeriv_def]

/-- Generalized deformed time derivation `T̂ = ∂_t + ∑_α J̄_α ∂_{x^α}` where
`J̄_α = deformBijetPoly L T u (J α)`. -/
noncomputable def genDeformedTimeDeriv [Fintype ι] (dt : Derivation R A A)
    (daux : ι → Derivation R A A) (J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) : Derivation R A A :=
  dt + ∑ α : ι, (deformBijetPoly L T u (J α)) • daux α

theorem genDeformedTimeDeriv_def [Fintype ι] (dt : Derivation R A A)
    (daux : ι → Derivation R A A) (J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) :
    genDeformedTimeDeriv dt daux J u L T =
      dt + ∑ α : ι, (deformBijetPoly L T u (J α)) • daux α :=
  rfl

@[simp]
theorem genDeformedTimeDeriv_apply [Fintype ι] (dt : Derivation R A A)
    (daux : ι → Derivation R A A) (J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A) (a : A) :
    genDeformedTimeDeriv dt daux J u L T a =
      dt a + ∑ α : ι, deformBijetPoly L T u (J α) * daux α a := by
  simp [genDeformedTimeDeriv_def]

/-- **Spatial deformed chain rule**: for any derivations `L, T : Derivation R A A` and
`f : MvPolynomial (κ × ℕ × ℕ) R`, `L f̄ = (∂_x f)̄` holds unconditionally. -/
theorem apply_deformBijetPoly_left (L T : Derivation R A A) (u : κ → A)
    (f : MvPolynomial (κ × ℕ × ℕ) R) :
    L (deformBijetPoly L T u f) = deformBijetPoly L T u (bijetTotalDerivX f) := by
  refine map_aeval_eq_aeval_derivation L _ bijetTotalDerivX (fun ⟨i, m, p⟩ ↦ ?_) f
  rw [bijetTotalDerivX_X, ← deformBijetPoly_def, deformBijetPoly_X, Function.iterate_succ_apply']

/-- **Time deformed chain rule**: if `L, T : Derivation R A A` commute (`⁅L, T⁆ = 0`), then
`T f̄ = (∂_t f)̄` for every `(x, t)`-jet differential polynomial `f`. -/
theorem apply_deformBijetPoly_right {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0)
    (u : κ → A) (f : MvPolynomial (κ × ℕ × ℕ) R) :
    T (deformBijetPoly L T u f) = deformBijetPoly L T u (bijetTotalDerivT f) := by
  refine map_aeval_eq_aeval_derivation T _ bijetTotalDerivT (fun ⟨i, m, p⟩ ↦ ?_) f
  rw [bijetTotalDerivT_X, ← deformBijetPoly_def, deformBijetPoly_X,
    commute_iterate_of_lie_eq_zero hLT m (T^[p] (u i)), Function.iterate_succ_apply']

/-- **Commutator expansion for generalized deformed operators**: if `dx`, `dt`, and `daux α`
pairwise commute and `(L, T)` solves the coupled fixed-point equations
`L = genDeformedSpatialDeriv dx daux ρ u L T` and `T = genDeformedTimeDeriv dt daux J u L T`, then
`[L, T] = ∑_α (L J̄_α - T ρ̄_α) ∂_{x^α}`. -/
theorem lie_genDeformedSpatialDeriv_genDeformedTimeDeriv_eq_sum [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux ρ u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0) :
    ⁅L, T⁆ =
      ∑ α : ι,
        (L (deformBijetPoly L T u (J α)) - T (deformBijetPoly L T u (ρ α))) • daux α := by
  have h1 :
      ⁅L, T⁆ =
        ⁅dx + ∑ α : ι, deformBijetPoly L T u (ρ α) • daux α,
          dt + ∑ α : ι, deformBijetPoly L T u (J α) • daux α⁆ := by
    conv_lhs =>
      arg 1; rw [hL, genDeformedSpatialDeriv_def]
    conv_lhs =>
      arg 2; rw [hT, genDeformedTimeDeriv_def]
  rw [h1, lie_add_sum_smul_eq_sum dx dt daux
    (fun α ↦ deformBijetPoly L T u (ρ α))
    (fun α ↦ deformBijetPoly L T u (J α))
    hxt hxaux htaux haux, ← genDeformedSpatialDeriv_def, ← genDeformedTimeDeriv_def, ← hL, ← hT]

/-- **Compatibility identity under generalized conservation laws**: if `⁅L, T⁆ = 0` and
`(ρ α, J α)` is an `(x, t)`-jet conservation law (`∂_t ρ_α = ∂_x J_α`), then
`L J̄_α - T ρ̄_α = 0`. -/
theorem genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    {ρ J : MvPolynomial (κ × ℕ × ℕ) R} (hcons : IsBijetConservationLaw ρ J) :
    L (deformBijetPoly L T u J) - T (deformBijetPoly L T u ρ) = 0 := by
  rw [apply_deformBijetPoly_left, apply_deformBijetPoly_right hLT,
    (isBijetConservationLaw_iff ρ J).mp hcons, sub_self]

/-- Any element of the `∂_x`-differential ideal generated by `Set.range F` evaluates to `0` under
`deformBijetPoly L T u` whenever `∀ w, deformBijetPoly L T u (F w) = 0` (without assuming
`⁅L, T⁆ = 0`). -/
theorem deformBijetPoly_eq_zero_of_mem_differentialSpan {ω : Type*}
    (L T : Derivation R A A) (u : κ → A) {F : ω → MvPolynomial (κ × ℕ × ℕ) R}
    (hsol : ∀ w : ω, deformBijetPoly L T u (F w) = 0)
    {g : MvPolynomial (κ × ℕ × ℕ) R}
    (hg : g ∈ Ideal.differentialSpan bijetTotalDerivX (Set.range F)) :
    deformBijetPoly L T u g = 0 := by
  let I : Ideal (MvPolynomial (κ × ℕ × ℕ) R) :=
    RingHom.ker (deformBijetPoly L T u : MvPolynomial (κ × ℕ × ℕ) R →+* A)
  have hI : I.IsDifferential bijetTotalDerivX :=
    Ideal.isDifferential_ker fun f ↦ (apply_deformBijetPoly_left L T u f).symm
  have hle : Ideal.differentialSpan bijetTotalDerivX (Set.range F) ≤ I := by
    rw [Ideal.differentialSpan_le_iff hI, Set.range_subset_iff]
    exact hsol
  exact hle hg

/-- **On-shell compatibility identity under generalized conservation laws modulo `F = 0`**: if
`⁅L, T⁆ = 0`, `∀ w, F̄_w = 0`, and `∂_t ρ - ∂_x J ∈ ⟨F⟩_{∂_x}`, then `L J̄ - T ρ̄ = 0`. -/
theorem genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero_mod {ω : Type*}
    {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0) (u : κ → A)
    {F : ω → MvPolynomial (κ × ℕ × ℕ) R}
    (hsol : ∀ w : ω, deformBijetPoly L T u (F w) = 0)
    {ρ J : MvPolynomial (κ × ℕ × ℕ) R} (hcons : IsBijetConservationLawMod F ρ J) :
    L (deformBijetPoly L T u J) - T (deformBijetPoly L T u ρ) = 0 := by
  have hsub := deformBijetPoly_eq_zero_of_mem_differentialSpan L T u hsol hcons
  rw [map_sub, sub_eq_zero] at hsub
  rw [apply_deformBijetPoly_left, apply_deformBijetPoly_right hLT, hsub, sub_self]

private theorem apply_deformJetPoly_firstOrder_defect_of_mem_supported
    (L T : Derivation R A A) (u : κ → A)
    (S : Finset κ) (g : MvPolynomial (κ × ℕ) R)
    (hg : g ∈ supported R ((S ×ˢ ({0, 1} : Finset ℕ) : Finset (κ × ℕ)) : Set (κ × ℕ))) :
    T (deformJetPoly L u g) =
      deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero g)) -
        ∑ i ∈ S, deformJetPoly L u (pderiv (i, 1) g) * ⁅L, T⁆ (u i) := by
  classical
  induction hg using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨⟨i, m⟩, hm, rfl⟩
    simp only [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Set.mem_prod,
      Finset.mem_coe] at hm
    rcases hm with ⟨hiS, rfl | rfl⟩
    · rw [deformJetPoly_X_zero, embedBijetZero_X, bijetTotalDerivT_X,
        deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one]
      have hzero :
          ∑ j ∈ S, deformJetPoly L u (pderiv (j, 1) (X (i, 0))) * ⁅L, T⁆ (u j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (i, 0) ≠ (j, 1) := by simp
        rw [pderiv_X_of_ne hne, map_zero, zero_mul]
      rw [hzero, sub_zero]
    · rw [deformJetPoly_X, Function.iterate_one]
      have hcomm : T (L (u i)) = L (T (u i)) - ⁅L, T⁆ (u i) := by
        rw [Derivation.commutator_apply]
        ring
      have hTu : T (u i) = deformBijetPoly L T u (X (i, 0, 1)) := by
        simp only [deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one]
      rw [hcomm, hTu, apply_deformBijetPoly_left, bijetTotalDerivX_X, embedBijetZero_X,
        bijetTotalDerivT_X, deformBijetPoly_X, Function.iterate_one,
        Function.iterate_one, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hne : (i, 1) ≠ (j, 1) := fun h ↦ hj (Prod.mk.inj h).1.symm
        rw [pderiv_X_of_ne hne, map_zero, zero_mul]
      · intro hiS'
        exact (hiS' hiS).elim
  | algebraMap r =>
    simp
  | add p q _ _ hp hq =>
    rw [map_add (deformJetPoly L u), map_add T, hp, hq, map_add, map_add, map_add,
      sub_add_sub_comm, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [map_add, map_add, add_mul]
  | mul p q _ _ hp hq =>
    rw [map_mul (deformJetPoly L u), Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq,
      map_mul (embedBijetZero (R := R) (κ := κ)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add (deformBijetPoly L T u), map_mul (deformBijetPoly L T u),
      map_mul (deformBijetPoly L T u),
      deformBijetPoly_embedBijetZero, deformBijetPoly_embedBijetZero,
      mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_add_sub_comm,
      ← Finset.sum_add_distrib]
    refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [pderiv_mul, map_add (deformJetPoly L u), map_mul (deformJetPoly L u),
      map_mul (deformJetPoly L u)]
    ring

private theorem apply_deformJetPoly_firstOrder_defect [DecidableEq κ]
    (L T : Derivation R A A) (u : κ → A)
    (g : MvPolynomial (κ × ℕ) R)
    (hg : g ∈ supported R {im : κ × ℕ | im.2 ≤ 1}) :
    T (deformJetPoly L u g) =
      deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero g)) -
        ∑ i ∈ g.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) g) * ⁅L, T⁆ (u i) := by
  refine apply_deformJetPoly_firstOrder_defect_of_mem_supported L T u
    (g.vars.image Prod.fst) g ?_
  have hsub :
      (g.vars : Set (κ × ℕ)) ⊆
        ((g.vars.image Prod.fst ×ˢ ({0, 1} : Finset ℕ) : Finset (κ × ℕ)) : Set (κ × ℕ)) := by
    intro im him
    have him' := (mem_supported.mp hg) him
    simp only [Set.mem_ofPred_eq] at him'
    simp only [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Set.mem_prod,
      Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨im, him, rfl⟩, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp him' with h0 | h1
    · simp [h0]
    · simp [h1]
  exact supported_mono hsub g.mem_supported_vars

/-- **Non-circular commutativity of generalized deformed operators for first-order densities
in arbitrary `(D+1)` dimensions modulo `F = 0`**: when `[Fintype ι] [DecidableEq ι]`, each
spatial conserved density `ρ₀ α` depends only on `(u^i, u^i_x)`,
`∂_t (embedBijetZero (ρ₀ α)) - ∂_x (J α)` lies in `Ideal.differentialSpan bijetTotalDerivX
(Set.range F)`, `u` solves `F̄_w = 0`, and the implicit-function Jacobian
determinant `(1 - (∑_i (∂ρ₀_β / ∂u^i_x)̄ ∂_{x^α} u^i)_{β, α}).det` is regular (`IsRegular`), we
have `[L, T] = 0`. -/
theorem lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] {ω : Type*}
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
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det) :
    ⁅L, T⁆ = 0 := by
  have hcomm :=
    lie_genDeformedSpatialDeriv_genDeformedTimeDeriv_eq_sum dt dx daux
      (fun α ↦ embedBijetZero (ρ₀ α)) J u L T hL hT hxt hxaux htaux haux
  let c : ι → A := fun α ↦
    L (deformBijetPoly L T u (J α)) - T (deformBijetPoly L T u (embedBijetZero (ρ₀ α)))
  have hc_eq : ⁅L, T⁆ = ∑ α : ι, c α • daux α := hcomm
  have hc_eval (i : κ) : ⁅L, T⁆ (u i) = ∑ α : ι, c α * daux α (u i) := by
    rw [hc_eq]
    simp [sum_apply, smul_apply, smul_eq_mul]
  let M : Matrix ι ι A := Matrix.of fun β α : ι ↦
    ∑ i ∈ (ρ₀ β).vars.image Prod.fst, deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i)
  have hMc (β : ι) : c β = ∑ α : ι, M β α * c α := by
    have hTρ := apply_deformJetPoly_firstOrder_defect L T u (ρ₀ β) (hρ₀ β)
    simp only [hc_eval] at hTρ
    have hsub := deformBijetPoly_eq_zero_of_mem_differentialSpan L T u hsol (hcons β)
    rw [map_sub, sub_eq_zero] at hsub
    have hL_eq :
        L (deformBijetPoly L T u (J β)) =
          deformBijetPoly L T u (bijetTotalDerivT (embedBijetZero (ρ₀ β))) := by
      rw [apply_deformBijetPoly_left, hsub]
    calc c β = L (deformBijetPoly L T u (J β)) -
          T (deformBijetPoly L T u (embedBijetZero (ρ₀ β))) := rfl
      _ = ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * ∑ α : ι, c α * daux α (u i) := by
          rw [deformBijetPoly_embedBijetZero, hTρ, hL_eq, sub_sub_cancel]
      _ = ∑ i ∈ (ρ₀ β).vars.image Prod.fst, ∑ α : ι,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i) * c α := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring
      _ = ∑ α : ι, M β α * c α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [M, Finset.sum_mul]
  have hmulVec : Matrix.mulVec (1 - M) c = 0 := by
    ext β
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.zero_apply]
    have hsum1 :
        ∑ α : ι, ((if β = α then (1 : A) else 0) - M β α) * c α =
          c β - ∑ α : ι, M β α * c α := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hMc β, sub_self]
  have hdet_mul : ∀ α : ι, (1 - M).det * c α = 0 := by
    have hadj : Matrix.mulVec (1 - M).adjugate (Matrix.mulVec (1 - M) c) = 0 := by
      rw [hmulVec, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at hadj
    intro α
    have hα := congrFun hadj α
    simpa [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hα
  have hc0 : ∀ α : ι, c α = 0 := fun α ↦ hreg.left (hdet_mul α |>.trans (mul_zero _).symm)
  rw [hc_eq]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [hc0 α, zero_smul]

/-- **Non-circular commutativity of generalized deformed operators for first-order densities
in arbitrary `(D+1)` dimensions (off-shell conservation laws)**: when each conserved density
`ρ₀ α` depends only on `(u^i, u^i_x)` and satisfies `∂_t (embedBijetZero (ρ₀ α)) = ∂_x (J α)`
in `MvPolynomial (κ × ℕ × ℕ) R`, regularity of the implicit-function Jacobian determinant implies
`[L, T] = 0`. -/
theorem lie_genDeformedOperators_eq_zero_of_order_le_one_multi
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ : ι → MvPolynomial (κ × ℕ) R) (J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : ∀ α, IsBijetConservationLaw (embedBijetZero (ρ₀ α)) (J α))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det) :
    ⁅L, T⁆ = 0 :=
  lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dt dx daux ρ₀ J Empty.elim u L T
    hL hT hxt hxaux htaux haux hρ₀ (fun α ↦ (hcons α).to_mod Empty.elim)
    (fun w ↦ w.elim) hreg

/-- **Non-circular commutativity of generalized deformed operators for first-order densities**:
in a `(2+1)`-dimensional deformation (`ι = Unit`, auxiliary derivation `dy`) where the conserved
density `ρ₀ : MvPolynomial (κ × ℕ) R` depends only on `(u^i, u^i_x)`
(`ρ₀ ∈ supported R {im | im.2 ≤ 1}`) and satisfies `∂_t (embedBijetZero ρ₀) = ∂_x J` in
`MvPolynomial (κ × ℕ × ℕ) R`, if `(L, T)` satisfies `L = ∂_x + ρ̄₀ ∂_y`, `T = ∂_t + J̄ ∂_y`,
and the implicit-function Jacobian factor `1 - ∑_i (∂ρ₀ / ∂u^i_x)̄ * ∂_y u^i` is regular
(`IsRegular`), then `[L, T] = 0`. -/
theorem lie_genDeformedOperators_eq_zero_of_order_le_one [DecidableEq κ]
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
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i))) :
    ⁅L, T⁆ = 0 := by
  have hyy : ∀ α β : Unit, ⁅(fun _ : Unit ↦ dy) α, (fun _ : Unit ↦ dy) β⁆ = 0 := by
    intro _ _
    ext a
    rw [Derivation.commutator_apply, sub_self, zero_apply]
  refine lie_genDeformedOperators_eq_zero_of_order_le_one_multi dt dx (fun _ : Unit ↦ dy)
    (fun _ ↦ ρ₀) (fun _ ↦ J) u L T hL hT hxt (fun _ ↦ hxy) (fun _ ↦ hty) hyy
    (fun _ ↦ hρ₀) (fun _ ↦ hcons) ?_
  rwa [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]

/-- **Non-vacuity witness for `lie_genDeformedOperators_eq_zero_of_order_le_one`**: on
`A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, the strictly order-one density
`ρ₀ = u_x` (`∂ρ₀ / ∂u_x = 1 ≠ 0`, `ρ̄₀ = 2 x ≠ 0`) with flux `J = u_t` (`∂_t u_x = ∂_x u_t`), field
`u(t, x, y) = (1/2) x^2 + (1/2) y + t`, and fixed-point operators `L = ∂_x + 2 x ∂_y` and
`T = ∂_t + 2 ∂_y` satisfies every hypothesis jointly with `∂_y u = 1/2 ≠ 0` and `[L, T] = 0`. -/
theorem exists_genDeformedOperators_order_le_one_comm :
    ∃ (dt dx dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ₀ : MvPolynomial (Unit × ℕ) ℚ) (J : MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
      ⁅dx, dt⁆ = 0 ∧ ⁅dx, dy⁆ = 0 ∧ ⁅dt, dy⁆ = 0 ∧
      (∀ i, dt (u i) ≠ 0 ∧ dx (u i) ≠ 0 ∧ dy (u i) ≠ 0) ∧
      L = genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u L T ∧
      T = genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u L T ∧
      ρ₀ ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} ∧
      IsBijetConservationLaw (embedBijetZero ρ₀) J ∧
      IsRegular
        (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)) ∧
      ⁅L, T⁆ = 0 ∧
      pderiv ((), 1) ρ₀ ≠ 0 ∧
      deformBijetPoly L T u (embedBijetZero ρ₀) ≠ 0 := by
  have hpcomm (i j : Fin 3) :
      ⁅(pderiv (R := ℚ) i :
          Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
        pderiv (R := ℚ) j⁆ = 0 := by
    apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) i j p, sub_self]
    rfl
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let ρ₀ : MvPolynomial (Unit × ℕ) ℚ := X ((), 1)
  let J : MvPolynomial (Unit × ℕ × ℕ) ℚ := X ((), 0, 1)
  let u₀ : MvPolynomial (Fin 3) ℚ := C (1 / 2 : ℚ) * X 1 ^ 2 + C (1 / 2 : ℚ) * X 2 + X 0
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ u₀
  let L : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    dx + (2 * (X 1 : MvPolynomial (Fin 3) ℚ)) • dy
  let T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    dt + (2 : MvPolynomial (Fin 3) ℚ) • dy
  have hdt_u : dt u₀ = 1 := by
    simp [dt, u₀, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hdx_u : dx u₀ = X 1 := by
    simp only [dx, u₀, map_add, Derivation.leibniz, sq, pderiv_C,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), smul_eq_mul, mul_zero, add_zero, mul_one]
    have h2 : (X 1 + X 1 : MvPolynomial (Fin 3) ℚ) = C (2 : ℚ) * X 1 := by
      rw [map_ofNat]
      ring
    rw [h2, ← mul_assoc, ← map_mul]
    norm_num
  have hdy_u : dy u₀ = C (1 / 2 : ℚ) := by
    simp [dy, u₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  have hLu : L u₀ = 2 * X 1 := by
    dsimp only [L]
    rw [add_apply, smul_apply, smul_eq_mul, hdx_u, hdy_u,
      show (C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) = C 2⁻¹ by norm_num]
    have h2 : (2 * (X 1 : MvPolynomial (Fin 3) ℚ)) * C (2⁻¹ : ℚ) =
        X 1 * (C (2 : ℚ) * C (2⁻¹ : ℚ)) := by
      rw [map_ofNat]
      ring
    rw [h2, ← map_mul]
    norm_num
    ring
  have hTu0 : T u₀ = 2 := by
    dsimp only [T]
    rw [add_apply, smul_apply, smul_eq_mul, hdt_u, hdy_u]
    have h2 : (2 : MvPolynomial (Fin 3) ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    rw [h2]
    ring
  have hL :
      L = genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u L T := by
    rw [genDeformedSpatialDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, deformBijetPoly_embedBijetZero]
    simp only [ρ₀, deformJetPoly_X, Function.iterate_one, u, hLu]
    rfl
  have hT : T = genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u L T := by
    rw [genDeformedTimeDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [J, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one, u, hTu0]
    rfl
  have hρ₀ : ρ₀ ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} := by
    rw [show ρ₀ = X ((), 1) from rfl]
    exact Algebra.subset_adjoin (by simp)
  have hcons : IsBijetConservationLaw (embedBijetZero ρ₀) J := by
    simp [IsBijetConservationLaw, ρ₀, J]
  have hreg :
      IsRegular
        (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)) := by
    have hvars : ρ₀.vars.image Prod.fst = {()} := by
      simp [ρ₀]
    rw [hvars, Finset.sum_singleton]
    simp only [ρ₀, pderiv_X_self, map_one, one_mul, u, hdy_u]
    have hval : (1 - C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) = C (1 / 2 : ℚ) := by
      rw [← map_one C, ← map_sub]
      norm_num
    rw [hval]
    have hu_unit : IsUnit (C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) :=
      RingHom.isUnit_map C (IsUnit.mk0 (1 / 2 : ℚ) (by norm_num))
    exact hu_unit.isRegular
  refine ⟨dt, dx, dy, ρ₀, J, u, L, T, hpcomm 1 0, hpcomm 1 2, hpcomm 0 2, ?_, hL, hT, hρ₀,
    hcons, hreg,
    lie_genDeformedOperators_eq_zero_of_order_le_one dt dx dy ρ₀ J u L T hL hT
      (hpcomm 1 0) (hpcomm 1 2) (hpcomm 0 2) hρ₀ hcons hreg,
    ?_, ?_⟩
  · intro i
    cases i
    refine ⟨?_, ?_, ?_⟩
    · simp [u, hdt_u]
    · rw [show u () = u₀ from rfl, hdx_u]
      intro h0
      have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
      simp at hev
    · rw [show u () = u₀ from rfl, hdy_u]
      intro h0
      have hev := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
      simp at hev
  · simp [ρ₀]
  · rw [deformBijetPoly_embedBijetZero]
    simp only [ρ₀, deformJetPoly_X, Function.iterate_one, u, hLu]
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
    simp at hev

private theorem pderiv_lie_eq_zero {n : ℕ} (i j : Fin n) :
    ⁅(pderiv (R := ℚ) i : Derivation ℚ (MvPolynomial (Fin n) ℚ) (MvPolynomial (Fin n) ℚ)),
      pderiv (R := ℚ) j⁆ = 0 := by
  apply Derivation.ext
  intro p
  rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) i j p, sub_self, zero_apply]

/-- **Multi-law on-shell non-vacuity witness for
`lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod`**: on `A = MvPolynomial (Fin 4) ℚ`
with coordinates `(t, x, y₀, y₁)` (`ι = Fin 2`) and the heat equation `F () = u_t - u_{xx}`,
the order-one densities `ρ₀ 0 = u + u_x` and `ρ₀ 1 = u_x` with currents `J 0 = u_x + u_{xx}` and
`J 1 = u_{xx}` are strictly on-shell (`IsBijetConservationLawMod F`, not off-shell) conservation
laws. The field `u = t + (1/2) x^2 + (1/4) y₀ + (1/4) y₁` solves `F̄ = 0` for the fixed-point
operators `L = ∂_x + (u + L u) ∂_{y₀} + (L u) ∂_{y₁}` and
`T = ∂_t + (L u + L^2 u) ∂_{y₀} + (L^2 u) ∂_{y₁}`, with regular `2 × 2` Jacobian determinant
`det(1 - M) = 1/2` and `[L, T] = 0`. -/
theorem exists_genDeformedOperators_order_le_one_multi_mod_comm :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ))
      (daux : Fin 2 → Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ))
      (ρ₀ : Fin 2 → MvPolynomial (Unit × ℕ) ℚ)
      (J : Fin 2 → MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (F : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 4) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ)),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ i, dt (u i) ≠ 0 ∧ dx (u i) ≠ 0 ∧ ∀ α, daux α (u i) ≠ 0) ∧
      L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T ∧
      T = genDeformedTimeDeriv dt daux J u L T ∧
      (∀ α, ρ₀ α ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1}) ∧
      (∀ α, pderiv ((), 1) (ρ₀ α) ≠ 0) ∧
      F () ≠ 0 ∧
      (∀ w : Unit, deformBijetPoly L T u (F w) = 0) ∧
      (∀ α, IsBijetConservationLawMod F (embedBijetZero (ρ₀ α)) (J α)) ∧
      (∀ α, ¬ IsBijetConservationLaw (embedBijetZero (ρ₀ α)) (J α)) ∧
      IsRegular
        (1 - Matrix.of (fun β α : Fin 2 ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det ∧
      ⁅L, T⁆ = 0 := by
  let dt : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 1
  let dy0 : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 2
  let dy1 : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 3
  let daux : Fin 2 → Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) :=
    fun α ↦ if α = 0 then dy0 else dy1
  let ρ₀ : Fin 2 → MvPolynomial (Unit × ℕ) ℚ :=
    fun α ↦ if α = 0 then X ((), 0) + X ((), 1) else X ((), 1)
  let J : Fin 2 → MvPolynomial (Unit × ℕ × ℕ) ℚ :=
    fun α ↦ if α = 0 then X ((), 1, 0) + X ((), 2, 0) else X ((), 2, 0)
  let F : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 0, 1) - X ((), 2, 0)
  let u₀ : MvPolynomial (Fin 4) ℚ :=
    X 0 + C (1 / 2 : ℚ) * X 1 ^ 2 + C (1 / 4 : ℚ) * X 2 + C (1 / 4 : ℚ) * X 3
  let u : Unit → MvPolynomial (Fin 4) ℚ := fun _ ↦ u₀
  let Lu₀ : MvPolynomial (Fin 4) ℚ := 2 * X 1 + C (1 / 2 : ℚ) * u₀
  let L₂u₀ : MvPolynomial (Fin 4) ℚ := 2 + X 1 + C (1 / 4 : ℚ) * u₀
  let L : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) :=
    dx + (u₀ + Lu₀) • dy0 + Lu₀ • dy1
  let T : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) :=
    dt + (Lu₀ + L₂u₀) • dy0 + L₂u₀ • dy1
  have hdt_u : dt u₀ = 1 := by
    simp [dt, u₀, pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  have hdx_u : dx u₀ = X 1 := by
    simp only [dx, u₀, map_add, Derivation.leibniz, sq, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1),
      smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    have h2 : (X 1 + X 1 : MvPolynomial (Fin 4) ℚ) = C (2 : ℚ) * X 1 := by
      rw [map_ofNat]
      ring
    rw [h2, ← mul_assoc, ← map_mul]
    norm_num
  have hdy0_u : dy0 u₀ = C (1 / 4 : ℚ) := by
    simp [dy0, u₀, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  have hdy1_u : dy1 u₀ = C (1 / 4 : ℚ) := by
    simp [dy1, u₀, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 3),
      pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  have hc_add : (C (1 / 4 : ℚ) : MvPolynomial (Fin 4) ℚ) + C (1 / 4 : ℚ) = C (1 / 2 : ℚ) := by
    rw [← map_add]
    norm_num
  have hc_two_half : (2 : MvPolynomial (Fin 4) ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have hc_half_sq : (C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by
    rw [← map_mul]
    norm_num
  have hc_four_quarter : (4 : MvPolynomial (Fin 4) ℚ) * C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hLu : L u₀ = Lu₀ := by
    dsimp only [L]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hdx_u, hdy0_u, hdy1_u]
    calc X 1 + (u₀ + Lu₀) * C (1 / 4 : ℚ) + Lu₀ * C (1 / 4 : ℚ)
        = X 1 + u₀ * C (1 / 4 : ℚ) + Lu₀ * (C (1 / 4 : ℚ) + C (1 / 4 : ℚ)) := by ring
      _ = X 1 + u₀ * C (1 / 4 : ℚ) + (2 * X 1 + C (1 / 2 : ℚ) * u₀) * C (1 / 2 : ℚ) := by
          rw [hc_add]
      _ = X 1 + u₀ * C (1 / 4 : ℚ) + X 1 * (2 * C (1 / 2 : ℚ)) +
            (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * u₀ := by ring
      _ = X 1 + u₀ * C (1 / 4 : ℚ) + X 1 + C (1 / 4 : ℚ) * u₀ := by
          rw [hc_two_half, mul_one, hc_half_sq]
      _ = 2 * X 1 + (C (1 / 4 : ℚ) + C (1 / 4 : ℚ)) * u₀ := by ring
      _ = Lu₀ := by rw [hc_add]
  have hLX1 : L (X 1) = 1 := by
    simp [L, dx, dy0, dy1, pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3)]
  have hL2u : L Lu₀ = L₂u₀ := by
    have hL2 : L (2 : MvPolynomial (Fin 4) ℚ) = 0 := by
      rw [← map_ofNat C 2]
      simp [L]
    have hLC : L (C (1 / 2 : ℚ)) = 0 := by simp [L]
    dsimp only [Lu₀]
    rw [map_add, Derivation.leibniz, hL2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hLX1,
      Derivation.leibniz, hLC, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hLu]
    calc 2 * 1 + C (1 / 2 : ℚ) * (2 * X 1 + C (1 / 2 : ℚ) * u₀)
        = 2 + X 1 * (2 * C (1 / 2 : ℚ)) + (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * u₀ := by ring
      _ = L₂u₀ := by rw [hc_two_half, mul_one, hc_half_sq]
  have hTu0 : T u₀ = L₂u₀ := by
    dsimp only [T]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hdt_u, hdy0_u, hdy1_u]
    have hsum : Lu₀ + 2 * L₂u₀ = 4 + 4 * X 1 + u₀ := by
      dsimp only [Lu₀, L₂u₀]
      calc 2 * X 1 + C (1 / 2 : ℚ) * u₀ + 2 * (2 + X 1 + C (1 / 4 : ℚ) * u₀)
          = 4 + 4 * X 1 + (C (1 / 2 : ℚ) + 2 * C (1 / 4 : ℚ)) * u₀ := by ring
        _ = 4 + 4 * X 1 + u₀ := by
            rw [show (2 : MvPolynomial (Fin 4) ℚ) * C (1 / 4 : ℚ) = C (1 / 2 : ℚ) by
              rw [← map_ofNat C 2, ← map_mul]; norm_num,
              show (C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) + C (1 / 2 : ℚ) = 1 by
              rw [← map_add]; norm_num, one_mul]
    calc 1 + (Lu₀ + L₂u₀) * C (1 / 4 : ℚ) + L₂u₀ * C (1 / 4 : ℚ)
        = 1 + (Lu₀ + 2 * L₂u₀) * C (1 / 4 : ℚ) := by ring
      _ = 1 + (4 * C (1 / 4 : ℚ)) + X 1 * (4 * C (1 / 4 : ℚ)) + C (1 / 4 : ℚ) * u₀ := by
          rw [hsum]; ring
      _ = L₂u₀ := by rw [hc_four_quarter, mul_one]; dsimp only [L₂u₀]; ring
  have hL :
      L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T := by
    rw [genDeformedSpatialDeriv_def, Fin.sum_univ_two]
    simp only [daux, ρ₀, Fin.isValue, ↓reduceIte, one_ne_zero, deformBijetPoly_embedBijetZero,
      map_add, deformJetPoly_X, Function.iterate_zero_apply, Function.iterate_one, u, hLu]
    rw [← add_assoc]
  have hT : T = genDeformedTimeDeriv dt daux J u L T := by
    rw [genDeformedTimeDeriv_def, Fin.sum_univ_two]
    simp only [daux, J, Fin.isValue, ↓reduceIte, one_ne_zero, map_add, deformBijetPoly_X,
      Function.iterate_zero_apply, Function.iterate_succ_apply', u, hLu, hL2u]
    rw [← add_assoc]
  have hρ₀ : ∀ α, ρ₀ α ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [ρ₀, Fin.isValue, ↓reduceIte]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
    · simp only [ρ₀, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact Algebra.subset_adjoin (by simp)
  have hpderiv_rho : ∀ α, pderiv ((), 1) (ρ₀ α) = 1 := by
    rw [Fin.forall_fin_two]
    simp [ρ₀]
  have hpderiv_ne : ∀ α, pderiv ((), 1) (ρ₀ α) ≠ 0 := fun α ↦ by
    rw [hpderiv_rho α]
    exact one_ne_zero
  have hF_ne : F () ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval fun imp : Unit × ℕ × ℕ ↦
      if imp = ((), 0, 1) then (1 : ℚ) else 0) h0
    simp [F] at hev
  have hsol : ∀ w : Unit, deformBijetPoly L T u (F w) = 0 := by
    intro _
    simp only [F, map_sub, deformBijetPoly_X, Function.iterate_zero_apply, u,
      Function.iterate_succ_apply', hTu0, hLu, hL2u, sub_self]
  have hcons : ∀ α, IsBijetConservationLawMod F (embedBijetZero (ρ₀ α)) (J α) := by
    have hF0 : F () ∈ Ideal.differentialSpan bijetTotalDerivX (Set.range F) :=
      Ideal.mem_differentialSpan_of_mem bijetTotalDerivX (Set.mem_range_self ())
    have hF1 : bijetTotalDerivX (F ()) ∈ Ideal.differentialSpan bijetTotalDerivX (Set.range F) := by
      simpa using Ideal.iterate_mem_differentialSpan bijetTotalDerivX (Set.mem_range_self ()) 1
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [isBijetConservationLawMod_iff]
      have heq :
          bijetTotalDerivT (embedBijetZero (ρ₀ 0)) - bijetTotalDerivX (J 0) =
            F () + bijetTotalDerivX (F ()) := by
        simp only [ρ₀, J, F, Fin.isValue, ↓reduceIte, map_add, map_sub, embedBijetZero_X,
          bijetTotalDerivT_X, bijetTotalDerivX_X]
        ring
      rw [heq]
      exact Ideal.add_mem _ hF0 hF1
    · rw [isBijetConservationLawMod_iff]
      have heq :
          bijetTotalDerivT (embedBijetZero (ρ₀ 1)) - bijetTotalDerivX (J 1) =
            bijetTotalDerivX (F ()) := by
        simp only [ρ₀, J, F, Fin.isValue, one_ne_zero, ↓reduceIte, map_sub, embedBijetZero_X,
          bijetTotalDerivT_X, bijetTotalDerivX_X]
      rw [heq]
      exact hF1
  have hnot_cons : ∀ α, ¬ IsBijetConservationLaw (embedBijetZero (ρ₀ α)) (J α) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [isBijetConservationLaw_iff] at h0
      have hev := congrArg (MvPolynomial.eval fun imp : Unit × ℕ × ℕ ↦
        if imp = ((), 0, 1) then (1 : ℚ) else 0) h0
      simp [ρ₀, J] at hev
    · rw [isBijetConservationLaw_iff] at h0
      have hev := congrArg (MvPolynomial.eval fun imp : Unit × ℕ × ℕ ↦
        if imp = ((), 1, 1) then (1 : ℚ) else 0) h0
      simp [ρ₀, J] at hev
  have hvars_eq : ∀ β : Fin 2, (ρ₀ β).vars.image Prod.fst = {()} := by
    intro β
    ext i
    rw [Finset.mem_image, Finset.mem_singleton]
    refine ⟨fun _ ↦ Subsingleton.elim i (), fun _ ↦ ⟨((), 1), ?_, Subsingleton.elim () i⟩⟩
    by_contra hnot
    exact hpderiv_ne β (MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot)
  have hreg :
      IsRegular
        (1 - Matrix.of (fun β α : Fin 2 ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det := by
    have hentry (β α : Fin 2) :
        ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i) =
          C (1 / 4 : ℚ) := by
      rw [hvars_eq β, Finset.sum_singleton, hpderiv_rho β, map_one, one_mul]
      fin_cases α <;> simp [daux, u, hdy0_u, hdy1_u]
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, hentry, Fin.isValue, ↓reduceIte]
    norm_num
    have hdet :
        ((1 - C (1 / 4 : ℚ) : MvPolynomial (Fin 4) ℚ) * (1 - C (1 / 4 : ℚ)) -
          C (1 / 4 : ℚ) * C (1 / 4 : ℚ)) = C (1 / 2 : ℚ) := by
      rw [← map_one C, ← map_sub, ← map_mul, ← map_mul, ← map_sub]
      norm_num
    rw [hdet]
    exact (RingHom.isUnit_map C (IsUnit.mk0 (1 / 2 : ℚ) (by norm_num))).isRegular
  have hxaux : ∀ α, ⁅dx, daux α⁆ = 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨pderiv_lie_eq_zero 1 2, pderiv_lie_eq_zero 1 3⟩
  have htaux : ∀ α, ⁅dt, daux α⁆ = 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨pderiv_lie_eq_zero 0 2, pderiv_lie_eq_zero 0 3⟩
  have haux : ∀ α β, ⁅daux α, daux β⁆ = 0 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨pderiv_lie_eq_zero 2 2, pderiv_lie_eq_zero 2 3⟩
    · exact ⟨pderiv_lie_eq_zero 3 2, pderiv_lie_eq_zero 3 3⟩
  refine ⟨dt, dx, daux, ρ₀, J, F, u, L, T, pderiv_lie_eq_zero 1 0, hxaux, htaux, haux, ?_, hL,
    hT, hρ₀, hpderiv_ne, hF_ne, hsol, hcons, hnot_cons, hreg,
    lie_genDeformedOperators_eq_zero_of_order_le_one_multi_mod dt dx daux ρ₀ J F u L T
      hL hT (pderiv_lie_eq_zero 1 0) hxaux htaux haux hρ₀ hcons hsol hreg⟩
  intro i
  cases i
  refine ⟨?_, ?_, ?_⟩
  · simp [u, hdt_u]
  · rw [show u () = u₀ from rfl, hdx_u]
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
    simp at hev
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · intro h0
      simp only [daux, Fin.isValue, ↓reduceIte, u, hdy0_u] at h0
      have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) h0
      norm_num at hev
    · intro h0
      simp only [daux, Fin.isValue, one_ne_zero, ↓reduceIte, u, hdy1_u] at h0
      have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) h0
      norm_num at hev

private noncomputable def noncommSpatialDeriv :
    Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
  pderiv 1 + (X 1 : MvPolynomial (Fin 3) ℚ) • pderiv 2

private noncomputable def noncommTimeDeriv :
    Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
  pderiv 0 + (X 2 : MvPolynomial (Fin 3) ℚ) • pderiv 2

private theorem noncommSpatialDeriv_X2 : noncommSpatialDeriv (X 2) = X 1 := by
  simp [noncommSpatialDeriv, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]

private theorem noncommTimeDeriv_X2 : noncommTimeDeriv (X 2) = X 2 := by
  simp [noncommTimeDeriv, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]

private theorem noncommTimeDeriv_X1 : noncommTimeDeriv (X 1) = 0 := by
  simp [noncommTimeDeriv, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]

private theorem noncomm_X1_ne : (X 1 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
  simp at hev

private theorem lie_noncommSpatialDeriv_noncommTimeDeriv_ne_zero :
    ⁅noncommSpatialDeriv, noncommTimeDeriv⁆ ≠ 0 := by
  intro hcomm
  have hc := Derivation.congr_fun hcomm (X 2)
  rw [Derivation.commutator_apply, noncommTimeDeriv_X2, noncommSpatialDeriv_X2,
    noncommTimeDeriv_X1, sub_zero, zero_apply] at hc
  exact noncomm_X1_ne hc

/-- **Failure of the deformed time chain rule without `[L, T] = 0`**: on
`A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, taking `L = ∂_x + x ∂_y`,
`T = ∂_t + y ∂_y`, `u () = y`, and `f = u_x = X ((), 1, 0)` yields `[L, T] ≠ 0` and
`T (deformBijetPoly L T u f) = 0 ≠ x = deformBijetPoly L T u (bijetTotalDerivT f)`. -/
theorem exists_not_apply_deformBijetPoly_right :
    ∃ (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (f : MvPolynomial (Unit × ℕ × ℕ) ℚ),
      ⁅L, T⁆ ≠ 0 ∧
      T (deformBijetPoly L T u f) ≠ deformBijetPoly L T u (bijetTotalDerivT f) := by
  refine ⟨noncommSpatialDeriv, noncommTimeDeriv, fun _ ↦ X 2, X ((), 1, 0),
    lie_noncommSpatialDeriv_noncommTimeDeriv_ne_zero, ?_⟩
  simp only [bijetTotalDerivT_X, deformBijetPoly_X, Function.iterate_zero_apply,
    Nat.zero_add, Function.iterate_one, noncommTimeDeriv_X2, noncommSpatialDeriv_X2,
    noncommTimeDeriv_X1]
  exact noncomm_X1_ne.symm

/-- **Failure of unrestricted Section 4 commutativity for higher-order `(x, t)`-jet densities**:
on `A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, the order-two conservation law
`ρ () = u_{xt}`, `J () = u_{tt}` (`∂_t ρ = u_{xtt} = ∂_x J`) and field `u () = y` admit the
fixed-point deformed operators `L = ∂_x + x ∂_y = ∂_x + ρ̄ ∂_y` and
`T = ∂_t + y ∂_y = ∂_t + J̄ ∂_y`, yet `[L, T] ≠ 0` (`[L, T](y) = x ≠ 0`). -/
theorem exists_genDeformedOperators_higherOrder_lie_ne_zero :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ i α, daux α (u i) ≠ 0) ∧
      (∀ α, IsBijetConservationLaw (ρ α) (J α)) ∧
      L = genDeformedSpatialDeriv dx daux ρ u L T ∧
      T = genDeformedTimeDeriv dt daux J u L T ∧
      ⁅L, T⁆ ≠ 0 := by
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := fun _ ↦ dy
  let ρ : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 1, 1)
  let J : Unit → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun _ ↦ X ((), 0, 2)
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ X 2
  have hL :
      noncommSpatialDeriv =
        genDeformedSpatialDeriv dx daux ρ u noncommSpatialDeriv noncommTimeDeriv := by
    rw [genDeformedSpatialDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [ρ, deformBijetPoly_X, Function.iterate_one, u, noncommTimeDeriv_X2,
      noncommSpatialDeriv_X2, daux]
    rfl
  have hT :
      noncommTimeDeriv =
        genDeformedTimeDeriv dt daux J u noncommSpatialDeriv noncommTimeDeriv := by
    rw [genDeformedTimeDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [J, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_succ_apply',
      u, noncommTimeDeriv_X2, daux]
    rfl
  refine ⟨dt, dx, daux, ρ, J, u, noncommSpatialDeriv, noncommTimeDeriv,
    pderiv_lie_eq_zero 1 0, fun _ ↦ pderiv_lie_eq_zero 1 2,
    fun _ ↦ pderiv_lie_eq_zero 0 2, fun _ _ ↦ pderiv_lie_eq_zero 2 2, ?_,
    fun _ ↦ by simp [IsBijetConservationLaw, ρ, J], hL, hT,
    lie_noncommSpatialDeriv_noncommTimeDeriv_ne_zero⟩
  intro _ _
  simp [daux, dy, u]

/-- **Failure of order-`≤ 1` Section 4 commutativity without determinant regularity**: on
`A = MvPolynomial (Fin 3) ℚ` with coordinates `(t, x, y)`, the order-one conservation law
`ρ₀ = u_x`, `J = u_t` (`∂_t u_x = ∂_x u_t`) and field `u () = y` give Jacobian determinant
`1 - (∂ρ₀ / ∂u_x)̄ ∂_y u = 1 - 1 = 0`. Every `L = ∂_x + a ∂_y` and `T = ∂_t + b ∂_y` solves
the degenerate fixed-point equations; taking `L = ∂_x + x ∂_y` and `T = ∂_t + y ∂_y` yields
`[L, T] ≠ 0` (`[L, T](y) = x ≠ 0`). -/
theorem exists_genDeformedOperators_order_le_one_not_regular_lie_ne_zero :
    ∃ (dt dx dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ₀ : MvPolynomial (Unit × ℕ) ℚ) (J : MvPolynomial (Unit × ℕ × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ)
      (L T : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
      ⁅dx, dt⁆ = 0 ∧ ⁅dx, dy⁆ = 0 ∧ ⁅dt, dy⁆ = 0 ∧
      (∀ i, dy (u i) ≠ 0) ∧
      L = genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u L T ∧
      T = genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u L T ∧
      ρ₀ ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} ∧
      pderiv ((), 1) ρ₀ ≠ 0 ∧
      IsBijetConservationLaw (embedBijetZero ρ₀) J ∧
      (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
        deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)) = 0 ∧
      ¬ IsRegular
        (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
          deformJetPoly L u (pderiv (i, 1) ρ₀) * dy (u i)) ∧
      ⁅L, T⁆ ≠ 0 := by
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let ρ₀ : MvPolynomial (Unit × ℕ) ℚ := X ((), 1)
  let J : MvPolynomial (Unit × ℕ × ℕ) ℚ := X ((), 0, 1)
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ X 2
  have hL :
      noncommSpatialDeriv =
        genDeformedSpatialDeriv dx (fun _ : Unit ↦ dy) (fun _ ↦ embedBijetZero ρ₀) u
          noncommSpatialDeriv noncommTimeDeriv := by
    rw [genDeformedSpatialDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, deformBijetPoly_embedBijetZero]
    simp only [ρ₀, deformJetPoly_X, Function.iterate_one, u, noncommSpatialDeriv_X2]
    rfl
  have hT :
      noncommTimeDeriv =
        genDeformedTimeDeriv dt (fun _ : Unit ↦ dy) (fun _ ↦ J) u
          noncommSpatialDeriv noncommTimeDeriv := by
    rw [genDeformedTimeDeriv_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    simp only [J, deformBijetPoly_X, Function.iterate_zero_apply, Function.iterate_one, u,
      noncommTimeDeriv_X2]
    rfl
  have hρ₀ : ρ₀ ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} := by
    rw [show ρ₀ = X ((), 1) from rfl]
    exact Algebra.subset_adjoin (by simp)
  have hzero :
      (1 - ∑ i ∈ ρ₀.vars.image Prod.fst,
        deformJetPoly noncommSpatialDeriv u (pderiv (i, 1) ρ₀) * dy (u i)) = 0 := by
    have hvars : ρ₀.vars.image Prod.fst = {()} := by
      simp [ρ₀]
    rw [hvars, Finset.sum_singleton]
    simp [ρ₀, u, dy]
  refine ⟨dt, dx, dy, ρ₀, J, u, noncommSpatialDeriv, noncommTimeDeriv,
    pderiv_lie_eq_zero 1 0, pderiv_lie_eq_zero 1 2, pderiv_lie_eq_zero 0 2,
    ?_, hL, hT, hρ₀, by simp [ρ₀], by simp [IsBijetConservationLaw, ρ₀, J], hzero, ?_,
    lie_noncommSpatialDeriv_noncommTimeDeriv_ne_zero⟩
  · intro _
    simp [dy, u]
  · rw [hzero]
    exact not_isRegular_zero

end GeneralizedDeformedOperators

end Papers.arxiv_2305_08449
