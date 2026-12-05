module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: YR. Bai, S. Migorski, VT. Nguyen, JW. Peng,
   "Existence of solution to a new class of coupled variational-hemivariational inequalities",
   arXiv:2309.04597 (v1), https://arxiv.org/abs/2309.04597. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Problem Formulation, Special Cases, and Data Hypotheses for Coupled VHI Systems

This module formalizes, under standard Lean axioms, the functional-analytic problem formulation,
the seven special-case reductions in Section 1, and the data regularity hypotheses in Section 3 of
Y. R. Bai, S. Migórski, V. T. Nguyen, and J. W. Peng, *Existence of solution to a new class of
coupled variational-hemivariational inequalities* (`arXiv:2309.04597v1`).

## Main declarations

* **Coupled variational-hemivariational inequality system (`Problem 1.1`)**:
  `IsFirstInequalitySol`, `IsSecondInequalitySol`, `isSecondInequalitySol_eq_isFirstInequalitySol`,
  `firstSolMap`, `secondSolMap`, `coupledFixedPointMap`, `IsCoupledVHISol`, `coupledVHISolSet`,
  and the fixed-point equivalence `mem_coupledVHISolSet_iff_mem_coupledFixedPointMap`.
* **Special cases `(i)`–`(vii)` and exact reductions to `coupledVHISolSet`**:
  `unparamCoupledVHISolSet` (`coupledVHISolSet_const_first_eq_unparamCoupledVHISolSet`),
  `coupledHemivariationalSolSet` (`coupledVHISolSet_zero_potentials_eq`),
  `coupledVariationalSolSet` (`coupledVHISolSet_zero_nonsmooth_eq`),
  `constrainedVHIEquationSolSet` (`coupledVHISolSet_theta_H_zero_univ_eq`),
  `coupledNonlinearEqSolSet` (`coupledVHISolSet_all_zero_univ_eq`),
  `paramControlVHISolSet` (`coupledVHISolSet_paramControl_eq`), and
  `ellipticVHISolSet` (`coupledVHISolSet_elliptic_eq`).
* **Section 3 data hypotheses and reduction/bridge lemmas**:
  `IsClosedConvexNonempty`, `IsProperConvexLSCOn` (with epigraph closedness, Jensen inequality,
  and zero/constant reductions), `IsParamClarkeRegular` and `IsUnparamClarkeRegular` (with joint
  parameter-direction upper limit bridge `limsup_clarkeDirDeriv_param_dir_le`, unparameterized
  reduction `isParamClarkeRegular_of_isUnparamClarkeRegular`, and zero/nonsmooth `abs` reductions),
  `IsCoercivityRate` (with bounded-sequence, diagonal, fixed-parameter, and coupled square-root
  rate lemmas), and the continuous-operator hemicontinuity bridge
  `limsup_nhdsGT_dual_segment_le_of_continuous`.

## Source correspondence

* `main.tex`, Section 1, Problem 1.1 and special cases `(i)`–`(vii)`, lines 92–198; fixed-point
  map `\eqref{eqn8}`, lines 676–685.
* `main.tex`, Section 3 hypotheses `H(0)`, `H(1)`, `H(2)`, `H(2')`,
  `H(ψ)`, `H(θ)`, `H(J)`, `H(H)`, `H(J')`, `H(H')`, and coercivity rate conditions in `H(A)(v)` /
  `H(B)(v)`, lines 355–507 and 855–990.

## Formalization Notes

None (minor typographical variable-letter slips in `H(H)(iii)`, `H(A)(i)`, and `H(A)(v)` Bullet 3
of `arXiv:2309.04597v1` are standard dummy-variable slips with unambiguous mathematical meaning).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise

namespace Papers.arxiv_2309_04597

/-! ### Coupled variational-hemivariational inequality system and fixed-point map -/

section FirstInequality

variable {V E X Z₁ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]

/-- Solution predicate for the first variational-hemivariational inequality at fixed parameter
`w : E`: `u ∈ C` and for every `v ∈ C`,
`h (v - u) ≤ A w u (v - u) + J⁰(δ₁ w, γ₁ u; γ₁ (v - u)) + ψ v - ψ u` in `EReal`. -/
def IsFirstInequalitySol (C : Set V) (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V)
    (w : E) (u : V) : Prop :=
  u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
    ((A w u (v - u) +
      TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + ψ v - ψ u

/-- Definitional formula for `IsFirstInequalitySol`. -/
theorem isFirstInequalitySol_def (C : Set V) (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) (w : E) (u : V) :
    IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u =
      (u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
        ((A w u (v - u) +
          TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) +
          ψ v - ψ u) := rfl

/-- Pointwise characterization of `IsFirstInequalitySol`. -/
@[simp, grind =]
theorem isFirstInequalitySol_iff {C : Set V} {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V} {w : E} {u : V} :
    IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u ↔
      u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
        ((A w u (v - u) +
          TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) +
          ψ v - ψ u := Iff.rfl

/-- Any solution of the first inequality belongs to its effective domain whenever `ψ` avoids `⊥`
and `C` meets `{v | ψ v < ⊤}`. -/
theorem IsFirstInequalitySol.psi_lt_top {C : Set V} {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V} {w : E} {u : V}
    (hsol : IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u)
    (hbot : ∀ v : V, ψ v ≠ ⊥) (hdom : ({v : V | ψ v < ⊤} ∩ C).Nonempty) :
    ψ u < ⊤ := by
  rcases hdom with ⟨u₀, hu₀_top, hu₀_C⟩
  by_contra hnot
  have htop : ψ u = ⊤ := top_unique (not_lt.1 hnot)
  have hineq := hsol.2 u₀ hu₀_C
  lift ψ u₀ to ℝ using ⟨hu₀_top.ne, hbot u₀⟩ with r₀
  rw [htop, ← EReal.coe_add] at hineq
  simp [sub_eq_add_neg] at hineq

/-- Real-valued form of `IsFirstInequalitySol` when tested against a point `v ∈ C` with
`ψ v < ⊤` under `∀ y, ψ y ≠ ⊥`. -/
theorem IsFirstInequalitySol.real_ineq_of_lt_top {C : Set V} {A : E → V → StrongDual ℝ V}
    {J : Z₁ → X → ℝ} {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    {w : E} {u v : V} (hsol : IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u)
    (hbot : ∀ y : V, ψ y ≠ ⊥) (hvC : v ∈ C) (hv_top : ψ v < ⊤) :
    h (v - u) ≤ A w u (v - u) +
      TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (γ₁ (v - u)) +
      (ψ v).toReal - (ψ u).toReal := by
  have hu_top : ψ u < ⊤ := hsol.psi_lt_top hbot ⟨v, hv_top, hvC⟩
  have hineq := hsol.2 v hvC
  lift ψ v to ℝ using ⟨hv_top.ne, hbot v⟩ with rv
  lift ψ u to ℝ using ⟨hu_top.ne, hbot u⟩ with ru
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hineq
  simpa using hineq

/-- Solution set mapping `𝒫(w)` of the first decoupled inequality for `w : E`. -/
def firstSolMap (C : Set V) (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) (w : E) : Set V :=
  {u : V | IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u}

/-- Definitional formula for `firstSolMap`. -/
theorem firstSolMap_def (C : Set V) (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) (w : E) :
    firstSolMap C A J γ₁ δ₁ ψ h w = {u : V | IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u} := rfl

/-- Membership characterization for `firstSolMap`. -/
@[simp, grind =]
theorem mem_firstSolMap_iff {C : Set V} {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V} {w : E} {u : V} :
    u ∈ firstSolMap C A J γ₁ δ₁ ψ h w ↔ IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u := Iff.rfl

/-- Every value of `firstSolMap` is contained in the constraint set `C`. -/
theorem firstSolMap_subset (C : Set V) (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) (w : E) :
    firstSolMap C A J γ₁ δ₁ ψ h w ⊆ C :=
  fun _ hu ↦ hu.1

end FirstInequality

section SecondInequality

variable {V E Y Z₂ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- Solution predicate for the second variational-hemivariational inequality at fixed parameter
`u : V`: `w ∈ D` and for every `z ∈ D`,
`l (z - w) ≤ B u w (z - w) + H⁰(δ₂ u, γ₂ w; γ₂ (z - w)) + θ z - θ w` in `EReal`. -/
def IsSecondInequalitySol (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E)
    (u : V) (w : E) : Prop :=
  w ∈ D ∧ ∀ z ∈ D, (l (z - w) : EReal) ≤
    ((B u w (z - w) +
      TauCeti.clarkeDirDeriv (H (δ₂ u)) (γ₂ w) (γ₂ (z - w)) : ℝ) : EReal) + θ z - θ w

/-- Definitional formula for `IsSecondInequalitySol`. -/
theorem isSecondInequalitySol_def (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) (u : V) (w : E) :
    IsSecondInequalitySol D B H γ₂ δ₂ θ l u w =
      (w ∈ D ∧ ∀ z ∈ D, (l (z - w) : EReal) ≤
        ((B u w (z - w) +
          TauCeti.clarkeDirDeriv (H (δ₂ u)) (γ₂ w) (γ₂ (z - w)) : ℝ) : EReal) +
          θ z - θ w) := rfl

/-- Pointwise characterization of `IsSecondInequalitySol`. -/
@[simp, grind =]
theorem isSecondInequalitySol_iff {D : Set E} {B : V → E → StrongDual ℝ E} {H : Z₂ → Y → ℝ}
    {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E} {u : V} {w : E} :
    IsSecondInequalitySol D B H γ₂ δ₂ θ l u w ↔
      w ∈ D ∧ ∀ z ∈ D, (l (z - w) : EReal) ≤
        ((B u w (z - w) +
          TauCeti.clarkeDirDeriv (H (δ₂ u)) (γ₂ w) (γ₂ (z - w)) : ℝ) : EReal) +
          θ z - θ w := Iff.rfl

/-- Exact structural symmetry between the second and first decoupled inequalities under swapping
`(V, E, X, Z₁, C, A, J, γ₁, δ₁, ψ, h)` with `(E, V, Y, Z₂, D, B, H, γ₂, δ₂, θ, l)`. -/
theorem isSecondInequalitySol_eq_isFirstInequalitySol
    (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) (u : V) (w : E) :
    IsSecondInequalitySol D B H γ₂ δ₂ θ l u w =
      IsFirstInequalitySol D B H γ₂ δ₂ θ l u w := rfl

/-- Logical equivalence form of `isSecondInequalitySol_eq_isFirstInequalitySol`. -/
theorem isSecondInequalitySol_iff_isFirstInequalitySol
    {D : Set E} {B : V → E → StrongDual ℝ E} {H : Z₂ → Y → ℝ}
    {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E} {u : V} {w : E} :
    IsSecondInequalitySol D B H γ₂ δ₂ θ l u w ↔
      IsFirstInequalitySol D B H γ₂ δ₂ θ l u w := Iff.rfl

/-- Any solution of the second inequality belongs to `{z | θ z < ⊤}` whenever `θ` avoids `⊥`
and `D` meets `{z | θ z < ⊤}`. -/
theorem IsSecondInequalitySol.theta_lt_top {D : Set E} {B : V → E → StrongDual ℝ E}
    {H : Z₂ → Y → ℝ} {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E}
    {u : V} {w : E} (hsol : IsSecondInequalitySol D B H γ₂ δ₂ θ l u w)
    (hbot : ∀ z : E, θ z ≠ ⊥) (hdom : ({z : E | θ z < ⊤} ∩ D).Nonempty) :
    θ w < ⊤ :=
  IsFirstInequalitySol.psi_lt_top hsol hbot hdom

/-- Real-valued form of `IsSecondInequalitySol` when tested against `z ∈ D` with `θ z < ⊤`
under `∀ y, θ y ≠ ⊥`. -/
theorem IsSecondInequalitySol.real_ineq_of_lt_top {D : Set E} {B : V → E → StrongDual ℝ E}
    {H : Z₂ → Y → ℝ} {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E}
    {u : V} {w z : E} (hsol : IsSecondInequalitySol D B H γ₂ δ₂ θ l u w)
    (hbot : ∀ y : E, θ y ≠ ⊥) (hzD : z ∈ D) (hz_top : θ z < ⊤) :
    l (z - w) ≤ B u w (z - w) +
      TauCeti.clarkeDirDeriv (H (δ₂ u)) (γ₂ w) (γ₂ (z - w)) +
      (θ z).toReal - (θ w).toReal :=
  IsFirstInequalitySol.real_ineq_of_lt_top hsol hbot hzD hz_top

/-- Solution set mapping `𝒬(u)` of the second decoupled inequality for `u : V`. -/
def secondSolMap (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) (u : V) : Set E :=
  {w : E | IsSecondInequalitySol D B H γ₂ δ₂ θ l u w}

/-- Definitional formula for `secondSolMap`. -/
theorem secondSolMap_def (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) (u : V) :
    secondSolMap D B H γ₂ δ₂ θ l u = {w : E | IsSecondInequalitySol D B H γ₂ δ₂ θ l u w} := rfl

/-- Membership characterization for `secondSolMap`. -/
@[simp, grind =]
theorem mem_secondSolMap_iff {D : Set E} {B : V → E → StrongDual ℝ E} {H : Z₂ → Y → ℝ}
    {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E} {u : V} {w : E} :
    w ∈ secondSolMap D B H γ₂ δ₂ θ l u ↔ IsSecondInequalitySol D B H γ₂ δ₂ θ l u w := Iff.rfl

/-- Every value of `secondSolMap` is contained in the constraint set `D`. -/
theorem secondSolMap_subset (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) (u : V) :
    secondSolMap D B H γ₂ δ₂ θ l u ⊆ D :=
  fun _ hw ↦ hw.1

/-- Symmetry identity identifying `secondSolMap` with `firstSolMap` on swapped spaces. -/
theorem secondSolMap_eq_firstSolMap (D : Set E) (B : V → E → StrongDual ℝ E) (H : Z₂ → Y → ℝ)
    (γ₂ : E →L[ℝ] Y) (δ₂ : V →L[ℝ] Z₂) (θ : E → EReal) (l : StrongDual ℝ E) :
    secondSolMap D B H γ₂ δ₂ θ l = firstSolMap D B H γ₂ δ₂ θ l := rfl

end SecondInequality

section CoupledMaps

variable {V E X Y Z₁ Z₂ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- The coupled multivalued fixed-point operator `Γ(u, w) := 𝒫(w) ×ˢ 𝒬(u)` on `V × E`. -/
def coupledFixedPointMap (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E)
    (p : V × E) : Set (V × E) :=
  firstSolMap C A J γ₁ δ₁ ψ h p.2 ×ˢ secondSolMap D B H γ₂ δ₂ θ l p.1

/-- Definitional formula for `coupledFixedPointMap`. -/
theorem coupledFixedPointMap_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) (p : V × E) :
    coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p =
      firstSolMap C A J γ₁ δ₁ ψ h p.2 ×ˢ secondSolMap D B H γ₂ δ₂ θ l p.1 := rfl

/-- Membership characterization for `coupledFixedPointMap`. -/
@[simp, grind =]
theorem mem_coupledFixedPointMap_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p q : V × E} :
    q ∈ coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ↔
      IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 q.1 ∧
        IsSecondInequalitySol D B H γ₂ δ₂ θ l p.1 q.2 := Iff.rfl

/-- Every value of `coupledFixedPointMap` lies inside `C ×ˢ D`. -/
theorem coupledFixedPointMap_subset_prod (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) (p : V × E) :
    coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ⊆ C ×ˢ D :=
  prod_mono (firstSolMap_subset C A J γ₁ δ₁ ψ h p.2)
    (secondSolMap_subset D B H γ₂ δ₂ θ l p.1)

/-- Joint solution predicate for a pair `(u, w) : V × E` solving the coupled system of two
variational-hemivariational inequalities. -/
def IsCoupledVHISol (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E)
    (u : V) (w : E) : Prop :=
  IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u ∧ IsSecondInequalitySol D B H γ₂ δ₂ θ l u w

/-- Definitional formula for `IsCoupledVHISol`. -/
theorem isCoupledVHISol_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) (u : V) (w : E) :
    IsCoupledVHISol C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l u w =
      (IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u ∧
        IsSecondInequalitySol D B H γ₂ δ₂ θ l u w) := rfl

/-- Pointwise characterization of `IsCoupledVHISol`. -/
@[simp, grind =]
theorem isCoupledVHISol_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {u : V} {w : E} :
    IsCoupledVHISol C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l u w ↔
      IsFirstInequalitySol C A J γ₁ δ₁ ψ h w u ∧
        IsSecondInequalitySol D B H γ₂ δ₂ θ l u w := Iff.rfl

/-- Symmetry of `IsCoupledVHISol` under swapping the two component problems. -/
theorem isCoupledVHISol_swap_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {u : V} {w : E} :
    IsCoupledVHISol C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l u w ↔
      IsCoupledVHISol D C B A H J γ₂ γ₁ δ₂ δ₁ θ ψ l h w u :=
  and_comm

/-- The solution set `𝕊(h, l)` of the coupled variational-hemivariational inequality system in
`V × E`. -/
def coupledVHISolSet (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧
    IsSecondInequalitySol D B H γ₂ δ₂ θ l p.1 p.2}

/-- Definitional formula for `coupledVHISolSet`. -/
theorem coupledVHISolSet_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l =
      {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧
        IsSecondInequalitySol D B H γ₂ δ₂ θ l p.1 p.2} := rfl

/-- Membership characterization for `coupledVHISolSet`. -/
@[simp, grind =]
theorem mem_coupledVHISolSet_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l ↔
      IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧
        IsSecondInequalitySol D B H γ₂ δ₂ θ l p.1 p.2 := Iff.rfl

/-- Inclusion of the coupled solution set inside the product constraint `C ×ˢ D`. -/
theorem coupledVHISolSet_subset_prod (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l ⊆ C ×ˢ D :=
  fun _ hp ↦ ⟨hp.1.1, hp.2.1⟩

/-- Swap symmetry of membership in `coupledVHISolSet`. -/
theorem mem_coupledVHISolSet_swap_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l ↔
      p.swap ∈ coupledVHISolSet D C B A H J γ₂ γ₁ δ₂ δ₁ θ ψ l h :=
  and_comm

/-- Fixed-point characterization of `coupledVHISolSet`: `p : V × E` solves the coupled VHI system
if and only if `p ∈ C ×ˢ D` and `p` is a fixed point of `coupledFixedPointMap`. -/
theorem mem_coupledVHISolSet_iff_mem_coupledFixedPointMap {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l ↔
      p ∈ C ×ˢ D ∧ p ∈ coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p := by
  simp only [mem_coupledVHISolSet_iff, mem_prod, mem_coupledFixedPointMap_iff]
  exact ⟨fun hp ↦ ⟨⟨hp.1.1, hp.2.1⟩, hp⟩, fun hp ↦ hp.2⟩

/-- Unconstrained fixed-point equivalence: since `coupledFixedPointMap` already takes values in
`C ×ˢ D`, `p ∈ coupledVHISolSet` holds if and only if `p ∈ coupledFixedPointMap ... p`. -/
theorem mem_coupledVHISolSet_iff_fixedPoint {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l ↔
      p ∈ coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p := Iff.rfl

end CoupledMaps

/-! ### Seven special cases of Section 1 and exact equivalence theorems -/

section SpecialCases

private lemma forall_dual_sub_le_iff_eq {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    (f g : StrongDual ℝ M) (m₀ : M) :
    (∀ m : M, g (m - m₀) ≤ f (m - m₀)) ↔ f = g := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ le_antisymm ?_ ?_, fun h m ↦ by rw [h]⟩
  · have hneg := h (-v + m₀)
    rw [add_sub_cancel_right, g.map_neg, f.map_neg] at hneg
    linarith
  · simpa [add_sub_cancel_right] using h (v + m₀)

variable {V E X Y Z₁ Z₂ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- Solution set for the coupled variational-hemivariational system with unparameterized
nonsmooth functionals `J' : X → ℝ` and `H' : Y → ℝ`. -/
def unparamCoupledVHISolSet (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J' : X → ℝ) (H' : Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (ψ : V → EReal) (θ : E → EReal)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E |
    (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤
      ((A p.2 p.1 (v - p.1) +
        TauCeti.clarkeDirDeriv J' (γ₁ p.1) (γ₁ (v - p.1)) : ℝ) : EReal) + ψ v - ψ p.1) ∧
    (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤
      ((B p.1 p.2 (z - p.2) +
        TauCeti.clarkeDirDeriv H' (γ₂ p.2) (γ₂ (z - p.2)) : ℝ) : EReal) + θ z - θ p.2)}

/-- Definitional formula for `unparamCoupledVHISolSet`. -/
theorem unparamCoupledVHISolSet_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J' : X → ℝ) (H' : Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (ψ : V → EReal) (θ : E → EReal)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    unparamCoupledVHISolSet C D A B J' H' γ₁ γ₂ ψ θ h l =
      {p : V × E |
        (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤
          ((A p.2 p.1 (v - p.1) +
            TauCeti.clarkeDirDeriv J' (γ₁ p.1) (γ₁ (v - p.1)) : ℝ) : EReal) + ψ v - ψ p.1) ∧
        (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤
          ((B p.1 p.2 (z - p.2) +
            TauCeti.clarkeDirDeriv H' (γ₂ p.2) (γ₂ (z - p.2)) : ℝ) : EReal) + θ z - θ p.2)} := rfl

/-- Membership characterization for `unparamCoupledVHISolSet`. -/
@[simp, grind =]
theorem mem_unparamCoupledVHISolSet_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J' : X → ℝ} {H' : Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {ψ : V → EReal} {θ : E → EReal}
    {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ unparamCoupledVHISolSet C D A B J' H' γ₁ γ₂ ψ θ h l ↔
      (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤
        ((A p.2 p.1 (v - p.1) +
          TauCeti.clarkeDirDeriv J' (γ₁ p.1) (γ₁ (v - p.1)) : ℝ) : EReal) + ψ v - ψ p.1) ∧
      (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤
        ((B p.1 p.2 (z - p.2) +
          TauCeti.clarkeDirDeriv H' (γ₂ p.2) (γ₂ (z - p.2)) : ℝ) : EReal) + θ z - θ p.2) :=
  Iff.rfl

/-- Reduction when `J` and `H` are independent of their first arguments: `coupledVHISolSet`
coincides with `unparamCoupledVHISolSet` for arbitrary coupling maps `δ₁`, `δ₂`. -/
theorem coupledVHISolSet_const_first_eq_unparamCoupledVHISolSet (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J' : X → ℝ) (H' : Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C D A B (fun _ u ↦ J' u) (fun _ w ↦ H' w) γ₁ γ₂ δ₁ δ₂ ψ θ h l =
      unparamCoupledVHISolSet C D A B J' H' γ₁ γ₂ ψ θ h l := rfl

/-- Solution set for the real-valued system of two coupled hemivariational inequalities without
convex potentials. -/
def coupledHemivariationalSolSet (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E |
    (p.1 ∈ C ∧ ∀ v ∈ C, h (v - p.1) ≤
      A p.2 p.1 (v - p.1) + TauCeti.clarkeDirDeriv (J (δ₁ p.2)) (γ₁ p.1) (γ₁ (v - p.1))) ∧
    (p.2 ∈ D ∧ ∀ z ∈ D, l (z - p.2) ≤
      B p.1 p.2 (z - p.2) + TauCeti.clarkeDirDeriv (H (δ₂ p.1)) (γ₂ p.2) (γ₂ (z - p.2)))}

/-- Definitional formula for `coupledHemivariationalSolSet`. -/
theorem coupledHemivariationalSolSet_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledHemivariationalSolSet C D A B J H γ₁ γ₂ δ₁ δ₂ h l =
      {p : V × E |
        (p.1 ∈ C ∧ ∀ v ∈ C, h (v - p.1) ≤
          A p.2 p.1 (v - p.1) + TauCeti.clarkeDirDeriv (J (δ₁ p.2)) (γ₁ p.1) (γ₁ (v - p.1))) ∧
        (p.2 ∈ D ∧ ∀ z ∈ D, l (z - p.2) ≤
          B p.1 p.2 (z - p.2) + TauCeti.clarkeDirDeriv (H (δ₂ p.1)) (γ₂ p.2) (γ₂ (z - p.2)))} :=
  rfl

/-- Membership characterization for `coupledHemivariationalSolSet`. -/
@[simp, grind =]
theorem mem_coupledHemivariationalSolSet_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E} {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledHemivariationalSolSet C D A B J H γ₁ γ₂ δ₁ δ₂ h l ↔
      (p.1 ∈ C ∧ ∀ v ∈ C, h (v - p.1) ≤
        A p.2 p.1 (v - p.1) + TauCeti.clarkeDirDeriv (J (δ₁ p.2)) (γ₁ p.1) (γ₁ (v - p.1))) ∧
      (p.2 ∈ D ∧ ∀ z ∈ D, l (z - p.2) ≤
        B p.1 p.2 (z - p.2) + TauCeti.clarkeDirDeriv (H (δ₂ p.1)) (γ₂ p.2) (γ₂ (z - p.2))) :=
  Iff.rfl

/-- Reduction when `ψ = 0` and `θ = 0`: `coupledVHISolSet` coincides with the real-valued coupled
hemivariational inequality solution set `coupledHemivariationalSolSet`. -/
theorem coupledVHISolSet_zero_potentials_eq (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E) (J : Z₁ → X → ℝ) (H : Z₂ → Y → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ 0 0 h l =
      coupledHemivariationalSolSet C D A B J H γ₁ γ₂ δ₁ δ₂ h l := by
  ext p
  simp only [mem_coupledVHISolSet_iff, mem_coupledHemivariationalSolSet_iff,
    isFirstInequalitySol_iff, isSecondInequalitySol_iff, Pi.zero_apply, add_zero, sub_zero,
    EReal.coe_le_coe_iff]

/-- Solution set for the system of two coupled variational inequalities without nonsmooth Clarke
terms. -/
def coupledVariationalSolSet (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E |
    (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤ (A p.2 p.1 (v - p.1) : EReal) + ψ v - ψ p.1) ∧
    (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤ (B p.1 p.2 (z - p.2) : EReal) + θ z - θ p.2)}

/-- Definitional formula for `coupledVariationalSolSet`. -/
theorem coupledVariationalSolSet_def (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVariationalSolSet C D A B ψ θ h l =
      {p : V × E |
        (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤
          (A p.2 p.1 (v - p.1) : EReal) + ψ v - ψ p.1) ∧
        (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤
          (B p.1 p.2 (z - p.2) : EReal) + θ z - θ p.2)} := rfl

/-- Membership characterization for `coupledVariationalSolSet`. -/
@[simp, grind =]
theorem mem_coupledVariationalSolSet_iff {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledVariationalSolSet C D A B ψ θ h l ↔
      (p.1 ∈ C ∧ ∀ v ∈ C, (h (v - p.1) : EReal) ≤
        (A p.2 p.1 (v - p.1) : EReal) + ψ v - ψ p.1) ∧
      (p.2 ∈ D ∧ ∀ z ∈ D, (l (z - p.2) : EReal) ≤
        (B p.1 p.2 (z - p.2) : EReal) + θ z - θ p.2) := Iff.rfl

/-- Reduction when `J = 0` and `H = 0`: `coupledVHISolSet` coincides with the pure coupled
variational inequality solution set `coupledVariationalSolSet`. -/
theorem coupledVHISolSet_zero_nonsmooth_eq (C : Set V) (D : Set E)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (θ : E → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C D A B (0 : Z₁ → X → ℝ) (0 : Z₂ → Y → ℝ) γ₁ γ₂ δ₁ δ₂ ψ θ h l =
      coupledVariationalSolSet C D A B ψ θ h l := by
  ext p
  simp [TauCeti.clarkeDirDeriv_zero_left]

/-- Solution set for a variational-hemivariational inequality subjected to a nonlinear operator
equation constraint `B u w = l`. -/
def constrainedVHIEquationSolSet (C : Set V)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ B p.1 p.2 = l}

/-- Definitional formula for `constrainedVHIEquationSolSet`. -/
theorem constrainedVHIEquationSolSet_def (C : Set V)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    constrainedVHIEquationSolSet C A B J γ₁ δ₁ ψ h l =
      {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ B p.1 p.2 = l} := rfl

/-- Membership characterization for `constrainedVHIEquationSolSet`. -/
@[simp, grind =]
theorem mem_constrainedVHIEquationSolSet_iff {C : Set V}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁}
    {ψ : V → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ constrainedVHIEquationSolSet C A B J γ₁ δ₁ ψ h l ↔
      IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ B p.1 p.2 = l := Iff.rfl

/-- Reduction when `θ = 0`, `H = 0`, and `D = Set.univ`: `coupledVHISolSet` coincides with
`constrainedVHIEquationSolSet`. -/
theorem coupledVHISolSet_theta_H_zero_univ_eq (C : Set V)
    (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C Set.univ A B J (0 : Z₂ → Y → ℝ) γ₁ γ₂ δ₁ δ₂ ψ 0 h l =
      constrainedVHIEquationSolSet C A B J γ₁ δ₁ ψ h l := by
  ext p
  simp only [mem_coupledVHISolSet_iff, mem_constrainedVHIEquationSolSet_iff,
    isSecondInequalitySol_iff, mem_univ, true_and, forall_const, Pi.zero_apply,
    TauCeti.clarkeDirDeriv_zero_left, add_zero, sub_zero, EReal.coe_le_coe_iff]
  rw [forall_dual_sub_le_iff_eq (B p.1 p.2) l p.2]

/-- Solution set for the coupled nonlinear system of dual equations `A w u = h` and `B u w = l`. -/
def coupledNonlinearEqSolSet (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E | A p.2 p.1 = h ∧ B p.1 p.2 = l}

/-- Definitional formula for `coupledNonlinearEqSolSet`. -/
theorem coupledNonlinearEqSolSet_def (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledNonlinearEqSolSet A B h l = {p : V × E | A p.2 p.1 = h ∧ B p.1 p.2 = l} := rfl

/-- Membership characterization for `coupledNonlinearEqSolSet`. -/
@[simp, grind =]
theorem mem_coupledNonlinearEqSolSet_iff {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ coupledNonlinearEqSolSet A B h l ↔ A p.2 p.1 = h ∧ B p.1 p.2 = l := Iff.rfl

/-- Reduction when `ψ = 0`, `θ = 0`, `J = 0`, `H = 0`, `C = Set.univ`, and `D = Set.univ`:
`coupledVHISolSet` coincides with the coupled nonlinear equation solution set
`coupledNonlinearEqSolSet`. -/
theorem coupledVHISolSet_all_zero_univ_eq (A : E → V → StrongDual ℝ V) (B : V → E → StrongDual ℝ E)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet Set.univ Set.univ A B
        (0 : Z₁ → X → ℝ) (0 : Z₂ → Y → ℝ) γ₁ γ₂ δ₁ δ₂ 0 0 h l =
      coupledNonlinearEqSolSet A B h l := by
  ext p
  simp only [mem_coupledVHISolSet_iff, mem_coupledNonlinearEqSolSet_iff,
    isFirstInequalitySol_iff, isSecondInequalitySol_iff, mem_univ, true_and, forall_const,
    Pi.zero_apply, TauCeti.clarkeDirDeriv_zero_left, add_zero, sub_zero, EReal.coe_le_coe_iff]
  rw [forall_dual_sub_le_iff_eq (A p.2 p.1) h p.1, forall_dual_sub_le_iff_eq (B p.1 p.2) l p.2]

/-- Solution set for the parameter control system driven by a variational-hemivariational
inequality with admissible parameter set `{w : E | B₀ w = l}`. -/
def paramControlVHISolSet (C : Set V) (A : E → V → StrongDual ℝ V) (B₀ : E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) : Set (V × E) :=
  {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ p.2 ∈ {w : E | B₀ w = l}}

/-- Definitional formula for `paramControlVHISolSet`. -/
theorem paramControlVHISolSet_def (C : Set V)
    (A : E → V → StrongDual ℝ V) (B₀ : E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    paramControlVHISolSet C A B₀ J γ₁ δ₁ ψ h l =
      {p : V × E | IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ p.2 ∈ {w : E | B₀ w = l}} := rfl

/-- Membership characterization for `paramControlVHISolSet`. -/
@[simp, grind =]
theorem mem_paramControlVHISolSet_iff {C : Set V}
    {A : E → V → StrongDual ℝ V} {B₀ : E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁}
    {ψ : V → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E} {p : V × E} :
    p ∈ paramControlVHISolSet C A B₀ J γ₁ δ₁ ψ h l ↔
      IsFirstInequalitySol C A J γ₁ δ₁ ψ h p.2 p.1 ∧ p.2 ∈ {w : E | B₀ w = l} := Iff.rfl

/-- Reduction when `θ = 0`, `H = 0`, `D = Set.univ`, and `B = fun _ w ↦ B₀ w`: `coupledVHISolSet`
coincides with `paramControlVHISolSet`. -/
theorem coupledVHISolSet_paramControl_eq (C : Set V)
    (A : E → V → StrongDual ℝ V) (B₀ : E → StrongDual ℝ E)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (h : StrongDual ℝ V) (l : StrongDual ℝ E) :
    coupledVHISolSet C Set.univ A (fun _ w ↦ B₀ w) J (0 : Z₂ → Y → ℝ) γ₁ γ₂ δ₁ δ₂ ψ 0 h l =
      paramControlVHISolSet C A B₀ J γ₁ δ₁ ψ h l := by
  rw [coupledVHISolSet_theta_H_zero_univ_eq]
  rfl

/-- Solution set for the decoupled elliptic variational-hemivariational inequality in `V`. -/
def ellipticVHISolSet (C : Set V) (A₀ : V → StrongDual ℝ V) (J₀ : X → ℝ)
    (γ₁ : V →L[ℝ] X) (ψ : V → EReal) (h : StrongDual ℝ V) : Set V :=
  {u : V | u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
    ((A₀ u (v - u) + TauCeti.clarkeDirDeriv J₀ (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + ψ v - ψ u}

/-- Definitional formula for `ellipticVHISolSet`. -/
theorem ellipticVHISolSet_def (C : Set V) (A₀ : V → StrongDual ℝ V) (J₀ : X → ℝ)
    (γ₁ : V →L[ℝ] X) (ψ : V → EReal) (h : StrongDual ℝ V) :
    ellipticVHISolSet C A₀ J₀ γ₁ ψ h =
      {u : V | u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
        ((A₀ u (v - u) + TauCeti.clarkeDirDeriv J₀ (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) +
          ψ v - ψ u} := rfl

/-- Membership characterization for `ellipticVHISolSet`. -/
@[simp, grind =]
theorem mem_ellipticVHISolSet_iff {C : Set V} {A₀ : V → StrongDual ℝ V} {J₀ : X → ℝ}
    {γ₁ : V →L[ℝ] X} {ψ : V → EReal} {h : StrongDual ℝ V} {u : V} :
    u ∈ ellipticVHISolSet C A₀ J₀ γ₁ ψ h ↔
      u ∈ C ∧ ∀ v ∈ C, (h (v - u) : EReal) ≤
        ((A₀ u (v - u) + TauCeti.clarkeDirDeriv J₀ (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) +
          ψ v - ψ u := Iff.rfl

/-- Reduction when `A = fun _ u ↦ A₀ u`, `J = fun _ x ↦ J₀ x`, `B = 0`, `θ = 0`, `H = 0`, and
`l = 0`: `coupledVHISolSet` factors as `ellipticVHISolSet C A₀ J₀ γ₁ ψ h ×ˢ D`. -/
theorem coupledVHISolSet_elliptic_eq (C : Set V) (D : Set E)
    (A₀ : V → StrongDual ℝ V) (J₀ : X → ℝ)
    (γ₁ : V →L[ℝ] X) (γ₂ : E →L[ℝ] Y) (δ₁ : E →L[ℝ] Z₁) (δ₂ : V →L[ℝ] Z₂)
    (ψ : V → EReal) (h : StrongDual ℝ V) :
    coupledVHISolSet C D (fun _ u ↦ A₀ u) 0 (fun _ x ↦ J₀ x) (0 : Z₂ → Y → ℝ)
        γ₁ γ₂ δ₁ δ₂ ψ 0 h 0 =
      ellipticVHISolSet C A₀ J₀ γ₁ ψ h ×ˢ D := by
  ext p
  simp [TauCeti.clarkeDirDeriv_zero_left]

end SpecialCases

/-! ### Section 3 constraint and extended-real potential hypotheses -/

section ConstraintAndPotentialHypotheses

/-- Constraint hypothesis asserting that `C` is nonempty, closed, and convex over `ℝ`. -/
def IsClosedConvexNonempty {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (C : Set V) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C

/-- Definitional formula for `IsClosedConvexNonempty`. -/
theorem isClosedConvexNonempty_def {V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [Module ℝ V] (C : Set V) :
    IsClosedConvexNonempty C = (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C) := rfl

/-- Characterization of `IsClosedConvexNonempty`. -/
@[simp, grind =]
theorem isClosedConvexNonempty_iff {V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [Module ℝ V] {C : Set V} :
    IsClosedConvexNonempty C ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := Iff.rfl

/-- Product closure of `IsClosedConvexNonempty`. -/
theorem IsClosedConvexNonempty.prod {V E : Type*}
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set V} {D : Set E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D) :
    IsClosedConvexNonempty (C ×ˢ D) :=
  ⟨hC.1.prod hD.1, hC.2.1.prod hD.2.1, hC.2.2.prod hD.2.2⟩

/-- The whole space `Set.univ` satisfies `IsClosedConvexNonempty`. -/
theorem isClosedConvexNonempty_univ (V : Type*) [TopologicalSpace V] [AddCommMonoid V]
    [Module ℝ V] : IsClosedConvexNonempty (Set.univ : Set V) :=
  ⟨univ_nonempty, isClosed_univ, convex_univ⟩

/-- Proper convex lower-semicontinuous potential hypothesis on `ψ : V → EReal` relative to a
constraint set `C : Set V`: `ψ` avoids `⊥`, has convex epigraph in `V × ℝ`, is lower
semicontinuous, and `{u : V | ψ u < ⊤} ∩ C` is nonempty. -/
def IsProperConvexLSCOn {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (C : Set V) (ψ : V → EReal) : Prop :=
  (∀ u : V, ψ u ≠ ⊥) ∧
    Convex ℝ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous ψ ∧
    ({u : V | ψ u < ⊤} ∩ C).Nonempty

/-- Definitional formula for `IsProperConvexLSCOn`. -/
theorem isProperConvexLSCOn_def {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (C : Set V) (ψ : V → EReal) :
    IsProperConvexLSCOn C ψ =
      ((∀ u : V, ψ u ≠ ⊥) ∧
        Convex ℝ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous ψ ∧
        ({u : V | ψ u < ⊤} ∩ C).Nonempty) := rfl

/-- Characterization of `IsProperConvexLSCOn`. -/
@[simp, grind =]
theorem isProperConvexLSCOn_iff {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    {C : Set V} {ψ : V → EReal} :
    IsProperConvexLSCOn C ψ ↔
      (∀ u : V, ψ u ≠ ⊥) ∧
        Convex ℝ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous ψ ∧
        ({u : V | ψ u < ⊤} ∩ C).Nonempty := Iff.rfl

/-- Epigraph closedness in `V × ℝ` for any lower-semicontinuous `ψ : V → EReal`. -/
theorem IsProperConvexLSCOn.isClosed_epigraph {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {C : Set V} {ψ : V → EReal}
    (hψ : IsProperConvexLSCOn C ψ) :
    IsClosed {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨v, r⟩ hmem
  have hlt : (r : EReal) < ψ v := not_le.1 hmem
  obtain ⟨q, hrq, hqv⟩ : ∃ q : ℝ, r < q ∧ (q : EReal) < ψ v := by
    rcases eq_or_ne (ψ v) ⊤ with htop | hntop
    · exact ⟨r + 1, by linarith, htop ▸ EReal.coe_lt_top (r + 1)⟩
    · lift ψ v to ℝ using ⟨hntop, hψ.1 v⟩ with s
      rw [EReal.coe_lt_coe_iff] at hlt
      exact ⟨(r + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hψ.2.2.1 v q hqv) (Iio_mem_nhds hrq)] with p ⟨hp1, hp2⟩
  exact not_le.2 ((EReal.coe_lt_coe_iff.2 hp2).trans hp1)

/-- Equivalence between convexity of the real epigraph `{p : V × ℝ | ψ p.1 ≤ p.2}` and the
two-point Jensen inequality in `EReal` when `ψ` never takes the value `⊥`. -/
theorem convex_epigraph_iff_forall_combo_le {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {ψ : V → EReal} (hbot : ∀ u : V, ψ u ≠ ⊥) :
    Convex ℝ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} ↔
      ∀ u v : V, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ψ (a • u + b • v) ≤ (a : EReal) * ψ u + (b : EReal) * ψ v := by
  refine ⟨fun hconv u v a b ha hb hab ↦ ?_, fun hjensen p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simp
    rcases eq_or_ne (ψ u) ⊤ with hu_top | hu_ntop
    · rw [hu_top, EReal.coe_mul_top_of_pos ha_pos]
      rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_ntop
      · simp [hv_top, EReal.coe_mul_top_of_pos hb_pos]
      · lift ψ v to ℝ using ⟨hv_ntop, hbot v⟩ with rv
        rw [← EReal.coe_mul]; exact le_top
    rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_ntop
    · lift ψ u to ℝ using ⟨hu_ntop, hbot u⟩ with ru
      rw [hv_top, EReal.coe_mul_top_of_pos hb_pos, ← EReal.coe_mul]; exact le_top
    lift ψ u to ℝ using ⟨hu_ntop, hbot u⟩ with ru hru
    lift ψ v to ℝ using ⟨hv_ntop, hbot v⟩ with rv hrv
    have hu_mem : (u, ru) ∈ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by simp [← hru]
    have hv_mem : (v, rv) ∈ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by simp [← hrv]
    have hmem := hconv hu_mem hv_mem ha hb hab
    simpa [← hru, ← hrv, ← EReal.coe_mul, ← EReal.coe_add, smul_eq_mul] using hmem
  · calc ψ (a • p₁.1 + b • p₂.1)
        ≤ (a : EReal) * ψ p₁.1 + (b : EReal) * ψ p₂.1 := hjensen p₁.1 p₂.1 a b ha hb hab
      _ ≤ (a : EReal) * (p₁.2 : EReal) + (b : EReal) * (p₂.2 : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ (EReal.coe_nonneg.2 ha))
            (mul_le_mul_of_nonneg_left hp₂ (EReal.coe_nonneg.2 hb))
      _ = ((a • p₁.2 + b • p₂.2 : ℝ) : EReal) := by
          simp [smul_eq_mul, EReal.coe_add, EReal.coe_mul]

/-- Two-point Jensen inequality for `ψ : V → EReal` under `IsProperConvexLSCOn`. -/
theorem IsProperConvexLSCOn.apply_combo_le {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {C : Set V} {ψ : V → EReal}
    (hψ : IsProperConvexLSCOn C ψ) (u v : V) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ψ (a • u + b • v) ≤ (a : EReal) * ψ u + (b : EReal) * ψ v :=
  (convex_epigraph_iff_forall_combo_le hψ.1).1 hψ.2.1 u v a b ha hb hab

/-- Convexity of `{u : V | ψ u < ⊤}` under `IsProperConvexLSCOn`. -/
theorem IsProperConvexLSCOn.convex_dom {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {C : Set V} {ψ : V → EReal}
    (hψ : IsProperConvexLSCOn C ψ) :
    Convex ℝ {u : V | ψ u < ⊤} := by
  intro u hu v hv a b ha hb hab
  have hle := hψ.apply_combo_le u v ha hb hab
  lift ψ u to ℝ using ⟨hu.ne, hψ.1 u⟩ with ru
  lift ψ v to ℝ using ⟨hv.ne, hψ.1 v⟩ with rv
  exact hle.trans_lt
    (by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_lt_top _)

/-- Any constant real potential `fun _ ↦ (c : EReal)` satisfies `IsProperConvexLSCOn C` whenever
`C` is nonempty. -/
theorem isProperConvexLSCOn_const {V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [Module ℝ V] {C : Set V} (hC : C.Nonempty) (c : ℝ) :
    IsProperConvexLSCOn C (fun _ : V ↦ (c : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot c, ?_, lowerSemicontinuous_const, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    change c ≤ a * p₁.2 + b * p₂.2
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ ≤ a * p₁.2 + b * p₂.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
  · rcases hC with ⟨u₀, hu₀⟩
    exact ⟨u₀, EReal.coe_lt_top c, hu₀⟩

/-- Reduction for zero potentials: `0 : V → EReal` satisfies `IsProperConvexLSCOn C` whenever `C`
is nonempty. -/
theorem isProperConvexLSCOn_zero {V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [Module ℝ V] {C : Set V} (hC : C.Nonempty) :
    IsProperConvexLSCOn C (0 : V → EReal) :=
  isProperConvexLSCOn_const hC 0

end ConstraintAndPotentialHypotheses

/-! ### Parametric and unparameterized Clarke regularity and upper-limit bridges -/

section ClarkeRegularity

/-- Parametric Clarke regularity hypothesis on `J : Z₁ → X → ℝ`:
1. for each `w : Z₁`, `J w` is locally Lipschitz on `X`;
2. there exists `cJ ≥ 0` bounding `‖ξ‖ ≤ cJ * (1 + ‖u‖ + ‖w‖)` for all `ξ ∈ ∂_C (J w)(u)`;
3. for all `u, v : X` and `wSeq → w` in `Z₁`,
   `limsup_{n → ∞} (J (wSeq n))⁰(u; v) ≤ (J w)⁰(u; v)`. -/
def IsParamClarkeRegular {Z₁ X : Type*} [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (J : Z₁ → X → ℝ) : Prop :=
  (∀ w : Z₁, LocallyLipschitz (J w)) ∧
    (∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ w : Z₁, ∀ u : X,
      ∀ ξ ∈ TauCeti.clarkeSubdiff (J w) u, ‖ξ‖ ≤ cJ * (1 + ‖u‖ + ‖w‖)) ∧
    (∀ u v : X, ∀ w : Z₁, ∀ wSeq : ℕ → Z₁,
      Filter.Tendsto wSeq Filter.atTop (𝓝 w) →
        Filter.limsup
          (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u v : EReal)) Filter.atTop ≤
          (TauCeti.clarkeDirDeriv (J w) u v : EReal))

/-- Definitional formula for `IsParamClarkeRegular`. -/
theorem isParamClarkeRegular_def {Z₁ X : Type*} [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (J : Z₁ → X → ℝ) :
    IsParamClarkeRegular J =
      ((∀ w : Z₁, LocallyLipschitz (J w)) ∧
        (∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ w : Z₁, ∀ u : X,
          ∀ ξ ∈ TauCeti.clarkeSubdiff (J w) u, ‖ξ‖ ≤ cJ * (1 + ‖u‖ + ‖w‖)) ∧
        (∀ u v : X, ∀ w : Z₁, ∀ wSeq : ℕ → Z₁,
          Filter.Tendsto wSeq Filter.atTop (𝓝 w) →
            Filter.limsup
              (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u v : EReal)) Filter.atTop ≤
              (TauCeti.clarkeDirDeriv (J w) u v : EReal))) := rfl

/-- Characterization of `IsParamClarkeRegular`. -/
@[simp, grind =]
theorem isParamClarkeRegular_iff {Z₁ X : Type*} [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {J : Z₁ → X → ℝ} :
    IsParamClarkeRegular J ↔
      (∀ w : Z₁, LocallyLipschitz (J w)) ∧
        (∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ w : Z₁, ∀ u : X,
          ∀ ξ ∈ TauCeti.clarkeSubdiff (J w) u, ‖ξ‖ ≤ cJ * (1 + ‖u‖ + ‖w‖)) ∧
        (∀ u v : X, ∀ w : Z₁, ∀ wSeq : ℕ → Z₁,
          Filter.Tendsto wSeq Filter.atTop (𝓝 w) →
            Filter.limsup
              (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u v : EReal)) Filter.atTop ≤
              (TauCeti.clarkeDirDeriv (J w) u v : EReal)) := Iff.rfl

private lemma clarkeDirDeriv_le_of_subdiff_norm_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {u : X} {M : ℝ} (hbd : ∀ ξ ∈ TauCeti.clarkeSubdiff Φ u, ‖ξ‖ ≤ M) (v : X) :
    TauCeti.clarkeDirDeriv Φ u v ≤ M * ‖v‖ := by
  have hlip : LocallyLipschitzOn Set.univ Φ := locallyLipschitzOn_univ.2 hΦ
  obtain ⟨ξ, hξ, hξv⟩ := TauCeti.exists_mem_clarkeSubdiff_apply_eq isOpen_univ hlip (mem_univ u) v
  calc TauCeti.clarkeDirDeriv Φ u v = ξ v := hξv.symm
    _ ≤ ‖ξ v‖ := le_abs_self (ξ v)
    _ ≤ ‖ξ‖ * ‖v‖ := ξ.le_opNorm v
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hbd ξ hξ) (norm_nonneg v)

/-- Quantitative growth bound on `|J⁰(w, u; v)|` and directional Lipschitz difference
`|J⁰(w, u; v₁) - J⁰(w, u; v₂)|` from `IsParamClarkeRegular`. -/
theorem IsParamClarkeRegular.exists_clarkeDirDeriv_sub_bound {Z₁ X : Type*}
    [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {J : Z₁ → X → ℝ}
    (hJ : IsParamClarkeRegular J) :
    ∃ cJ : ℝ, 0 ≤ cJ ∧
      (∀ w : Z₁, ∀ u v : X,
        |TauCeti.clarkeDirDeriv (J w) u v| ≤ cJ * (1 + ‖u‖ + ‖w‖) * ‖v‖) ∧
      (∀ w : Z₁, ∀ u v₁ v₂ : X,
        |TauCeti.clarkeDirDeriv (J w) u v₁ - TauCeti.clarkeDirDeriv (J w) u v₂| ≤
          cJ * (1 + ‖u‖ + ‖w‖) * ‖v₁ - v₂‖) := by
  obtain ⟨cJ, hcJ, hsub⟩ := hJ.2.1
  have habs : ∀ w : Z₁, ∀ u v : X,
      |TauCeti.clarkeDirDeriv (J w) u v| ≤ cJ * (1 + ‖u‖ + ‖w‖) * ‖v‖ := fun w u v ↦ by
    have hlip : LocallyLipschitzOn Set.univ (J w) := locallyLipschitzOn_univ.2 (hJ.1 w)
    have hpos := clarkeDirDeriv_le_of_subdiff_norm_le (hJ.1 w) (hsub w u) v
    have hneg := clarkeDirDeriv_le_of_subdiff_norm_le (hJ.1 w) (hsub w u) (-v)
    rw [norm_neg] at hneg
    have h0 := TauCeti.clarkeDirDeriv_add_le isOpen_univ hlip (mem_univ u) v (-v)
    rw [add_neg_cancel, TauCeti.clarkeDirDeriv_zero_right] at h0
    exact abs_le.2 ⟨by linarith, hpos⟩
  refine ⟨cJ, hcJ, habs, fun w u v₁ v₂ ↦ ?_⟩
  have hlip : LocallyLipschitzOn Set.univ (J w) := locallyLipschitzOn_univ.2 (hJ.1 w)
  have hone : ∀ a b : X,
      TauCeti.clarkeDirDeriv (J w) u a - TauCeti.clarkeDirDeriv (J w) u b ≤
        cJ * (1 + ‖u‖ + ‖w‖) * ‖a - b‖ := fun a b ↦ by
    have hadd := TauCeti.clarkeDirDeriv_add_le isOpen_univ hlip (mem_univ u) (a - b) b
    rw [sub_add_cancel] at hadd
    linarith [(le_abs_self _).trans (habs w u (a - b))]
  exact abs_sub_le_iff.2 ⟨hone v₁ v₂, norm_sub_rev v₁ v₂ ▸ hone v₂ v₁⟩

/-- **Joint parameter-direction upper limit bridge**: if `J` satisfies `IsParamClarkeRegular`,
`wSeq → w` in `Z₁`, and `vSeq → v` in `X`, then
`limsup_{n → ∞} (J (wSeq n))⁰(u; vSeq n) ≤ (J w)⁰(u; v)` in `EReal`. -/
theorem limsup_clarkeDirDeriv_param_dir_le {Z₁ X : Type*}
    [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {J : Z₁ → X → ℝ}
    (hJ : IsParamClarkeRegular J) (u : X) {w : Z₁} {v : X}
    {wSeq : ℕ → Z₁} {vSeq : ℕ → X}
    (hw : Filter.Tendsto wSeq Filter.atTop (𝓝 w))
    (hv : Filter.Tendsto vSeq Filter.atTop (𝓝 v)) :
    Filter.limsup
        (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u (vSeq n) : EReal)) Filter.atTop ≤
      (TauCeti.clarkeDirDeriv (J w) u v : EReal) := by
  obtain ⟨cJ, _, _, hdiff⟩ := hJ.exists_clarkeDirDeriv_sub_bound
  set L : ℝ := TauCeti.clarkeDirDeriv (J w) u v
  set S : EReal := Filter.limsup
    (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u (vSeq n) : EReal)) Filter.atTop
  have herr_tendsto : Filter.Tendsto
      (fun n ↦ cJ * (1 + ‖u‖ + ‖wSeq n‖) * ‖vSeq n - v‖) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n ↦ cJ * (1 + ‖u‖ + ‖wSeq n‖)) Filter.atTop
        (𝓝 (cJ * (1 + ‖u‖ + ‖w‖))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hw.norm)
    have h2 : Filter.Tendsto (fun n ↦ ‖vSeq n - v‖) Filter.atTop (𝓝 0) := by
      simpa using (hv.sub (tendsto_const_nhds (x := v))).norm
    simpa using h1.mul h2
  have hle_eps : ∀ ε : ℝ, 0 < ε → S ≤ ((L + ε : ℝ) : EReal) := fun ε hε ↦ by
    have hlim_fixed : Filter.limsup
        (fun n ↦ (TauCeti.clarkeDirDeriv (J (wSeq n)) u v : EReal)) Filter.atTop <
        ((L + ε / 2 : ℝ) : EReal) :=
      (hJ.2.2 u v w wSeq hw).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    have hev1 := Filter.eventually_lt_of_limsup_lt hlim_fixed
    have hev2 := herr_tendsto.eventually (gt_mem_nhds (half_pos hε))
    dsimp only [S]
    rw [Filter.limsup_eq]
    refine sInf_le ?_
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [EReal.coe_lt_coe_iff] at hn1
    rw [EReal.coe_le_coe_iff]
    have hstep := (le_abs_self _).trans (hdiff (wSeq n) u (vSeq n) v)
    linarith
  rcases eq_or_ne S ⊥ with hbot | hnbot
  · simp [hbot]
  have hntop : S ≠ ⊤ := fun htop ↦ by
    have h1 := hle_eps 1 zero_lt_one
    rw [htop] at h1
    exact (EReal.coe_lt_top (L + 1)).not_ge h1
  lift S to ℝ using ⟨hntop, hnbot⟩ with s
  rw [EReal.coe_le_coe_iff]
  exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hle_eps ε hε)

/-- Unparameterized Clarke regularity hypothesis on `J₀ : X → ℝ`: `J₀` is locally Lipschitz and
its Clarke subdifferential satisfies linear growth `‖ξ‖ ≤ cJ * (1 + ‖u‖)`. -/
def IsUnparamClarkeRegular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J₀ : X → ℝ) : Prop :=
  LocallyLipschitz J₀ ∧
    ∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ u : X, ∀ ξ ∈ TauCeti.clarkeSubdiff J₀ u, ‖ξ‖ ≤ cJ * (1 + ‖u‖)

/-- Definitional formula for `IsUnparamClarkeRegular`. -/
theorem isUnparamClarkeRegular_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J₀ : X → ℝ) :
    IsUnparamClarkeRegular J₀ =
      (LocallyLipschitz J₀ ∧
        ∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ u : X, ∀ ξ ∈ TauCeti.clarkeSubdiff J₀ u, ‖ξ‖ ≤ cJ * (1 + ‖u‖)) :=
  rfl

/-- Characterization of `IsUnparamClarkeRegular`. -/
@[simp, grind =]
theorem isUnparamClarkeRegular_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J₀ : X → ℝ} :
    IsUnparamClarkeRegular J₀ ↔
      LocallyLipschitz J₀ ∧
        ∃ cJ : ℝ, 0 ≤ cJ ∧ ∀ u : X, ∀ ξ ∈ TauCeti.clarkeSubdiff J₀ u, ‖ξ‖ ≤ cJ * (1 + ‖u‖) :=
  Iff.rfl

/-- Reduction from unparameterized to parametric Clarke regularity when `J` is independent of its
first variable. -/
theorem isParamClarkeRegular_of_isUnparamClarkeRegular {Z₁ X : Type*}
    [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {J₀ : X → ℝ}
    (hJ₀ : IsUnparamClarkeRegular J₀) :
    IsParamClarkeRegular (fun (_ : Z₁) u ↦ J₀ u) := by
  rcases hJ₀ with ⟨hlip, ⟨cJ, hcJ, hbd⟩⟩
  refine ⟨fun _ ↦ hlip, ⟨cJ, hcJ, fun w u ξ hξ ↦ ?_⟩, fun u v _ _ _ ↦ ?_⟩
  · calc ‖ξ‖ ≤ cJ * (1 + ‖u‖) := hbd u ξ hξ
      _ ≤ cJ * (1 + ‖u‖ + ‖w‖) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hcJ
  · exact le_of_eq tendsto_const_nhds.limsup_eq

/-- The Clarke subdifferential of the zero functional `(0 : X → ℝ)` is `{0}` at every point. -/
theorem clarkeSubdiff_zero_eq_singleton {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (u : X) :
    TauCeti.clarkeSubdiff (0 : X → ℝ) u = {(0 : StrongDual ℝ X)} := by
  ext ξ
  simp only [TauCeti.mem_clarkeSubdiff_iff, TauCeti.clarkeDirDeriv_zero_left, mem_singleton_iff,
    ContinuousLinearMap.ext_iff, zero_apply]
  refine ⟨fun h v ↦ le_antisymm (h v) ?_, fun h v ↦ by simp [h v]⟩
  have hneg := h (-v)
  rw [ξ.map_neg] at hneg
  linarith

/-- The Clarke subdifferential of any constant functional is `{0}` at every point. -/
theorem clarkeSubdiff_const_eq_singleton {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (c : ℝ) (u : X) :
    TauCeti.clarkeSubdiff (fun _ : X ↦ c) u = {(0 : StrongDual ℝ X)} := by
  ext ξ
  simp only [TauCeti.mem_clarkeSubdiff_iff, TauCeti.clarkeDirDeriv_const, mem_singleton_iff,
    ContinuousLinearMap.ext_iff, zero_apply]
  refine ⟨fun h v ↦ le_antisymm (h v) ?_, fun h v ↦ by simp [h v]⟩
  have hneg := h (-v)
  rw [ξ.map_neg] at hneg
  linarith

/-- Singleton collapse of `{f + γ₁* ξ | ξ ∈ ∂_C 0(x)}` to `{f}` when `J = 0`. -/
theorem precomp_clarkeSubdiff_zero {V X : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : StrongDual ℝ V) (γ₁ : V →L[ℝ] X) (x : X) :
    {vStar : StrongDual ℝ V | ∃ ξ ∈ TauCeti.clarkeSubdiff (0 : X → ℝ) x,
      vStar = f + ξ.comp γ₁} = {f} := by
  ext vStar
  simp [clarkeSubdiff_zero_eq_singleton]

/-- Zero functional satisfies `IsUnparamClarkeRegular`. -/
theorem isUnparamClarkeRegular_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsUnparamClarkeRegular (0 : X → ℝ) := by
  refine ⟨(LipschitzWith.const 0).locallyLipschitz, 0, le_rfl, fun u ξ hξ ↦ ?_⟩
  rw [clarkeSubdiff_zero_eq_singleton, mem_singleton_iff] at hξ
  simp [hξ]

/-- Zero functional satisfies `IsParamClarkeRegular`. -/
theorem isParamClarkeRegular_zero (Z₁ X : Type*) [NormedAddCommGroup Z₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsParamClarkeRegular (0 : Z₁ → X → ℝ) :=
  isParamClarkeRegular_of_isUnparamClarkeRegular (isUnparamClarkeRegular_zero X)

/-- Nonsmooth benchmark: `abs : ℝ → ℝ` satisfies `IsUnparamClarkeRegular`. -/
theorem isUnparamClarkeRegular_abs : IsUnparamClarkeRegular (abs : ℝ → ℝ) := by
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b
  refine ⟨hlip.locallyLipschitz, 1, zero_le_one, fun u ξ hξ ↦ ?_⟩
  have hnorm : ‖ξ‖ ≤ (1 : ℝ≥0) :=
    TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith univ_mem hlip.lipschitzOnWith hξ
  change ‖ξ‖ ≤ 1 at hnorm
  linarith [norm_nonneg u]

/-- Nonsmooth parametric benchmark: `fun _ : Z₁ ↦ abs` satisfies `IsParamClarkeRegular`. -/
theorem isParamClarkeRegular_const_abs (Z₁ : Type*) [NormedAddCommGroup Z₁] :
    IsParamClarkeRegular (fun (_ : Z₁) (x : ℝ) ↦ |x|) :=
  isParamClarkeRegular_of_isUnparamClarkeRegular isUnparamClarkeRegular_abs

end ClarkeRegularity

/-! ### Coupled coercivity rate functions and hemicontinuity filter bridges -/

section CoercivityAndHemicontinuity

/-- Coupled coercivity rate predicate on `r : ℝ → ℝ → ℝ`:
1. for every nonempty bounded subset `O ⊆ [0, ∞)`, `r t s → +∞` as `t → +∞` uniformly in `s ∈ O`;
2. for all `c₁, c₂ ≥ 0`, `r t (c₁ * t + c₂) → +∞` as `t → +∞`;
3. for all nonnegative sequences `sSeq, tSeq → +∞` with `tSeq n / sSeq n → 0`,
   `r (sSeq n) (tSeq n) → +∞`. -/
def IsCoercivityRate (r : ℝ → ℝ → ℝ) : Prop :=
  (∀ O : Set ℝ, O ⊆ Set.Ici 0 → O.Nonempty → Bornology.IsBounded O →
    ∀ M : ℝ, ∀ᶠ t in Filter.atTop, ∀ s ∈ O, M ≤ r t s) ∧
  (∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ →
    Filter.Tendsto (fun t : ℝ ↦ r t (c₁ * t + c₂)) Filter.atTop Filter.atTop) ∧
  (∀ sSeq tSeq : ℕ → ℝ, (∀ n, 0 ≤ sSeq n) → (∀ n, 0 ≤ tSeq n) →
    Filter.Tendsto sSeq Filter.atTop Filter.atTop →
    Filter.Tendsto tSeq Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n ↦ tSeq n / sSeq n) Filter.atTop (𝓝 0) →
    Filter.Tendsto (fun n ↦ r (sSeq n) (tSeq n)) Filter.atTop Filter.atTop)

/-- Definitional formula for `IsCoercivityRate`. -/
theorem isCoercivityRate_def (r : ℝ → ℝ → ℝ) :
    IsCoercivityRate r =
      ((∀ O : Set ℝ, O ⊆ Set.Ici 0 → O.Nonempty → Bornology.IsBounded O →
        ∀ M : ℝ, ∀ᶠ t in Filter.atTop, ∀ s ∈ O, M ≤ r t s) ∧
      (∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ →
        Filter.Tendsto (fun t : ℝ ↦ r t (c₁ * t + c₂)) Filter.atTop Filter.atTop) ∧
      (∀ sSeq tSeq : ℕ → ℝ, (∀ n, 0 ≤ sSeq n) → (∀ n, 0 ≤ tSeq n) →
        Filter.Tendsto sSeq Filter.atTop Filter.atTop →
        Filter.Tendsto tSeq Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n ↦ tSeq n / sSeq n) Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun n ↦ r (sSeq n) (tSeq n)) Filter.atTop Filter.atTop)) := rfl

/-- Characterization of `IsCoercivityRate`. -/
@[simp, grind =]
theorem isCoercivityRate_iff {r : ℝ → ℝ → ℝ} :
    IsCoercivityRate r ↔
      (∀ O : Set ℝ, O ⊆ Set.Ici 0 → O.Nonempty → Bornology.IsBounded O →
        ∀ M : ℝ, ∀ᶠ t in Filter.atTop, ∀ s ∈ O, M ≤ r t s) ∧
      (∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ →
        Filter.Tendsto (fun t : ℝ ↦ r t (c₁ * t + c₂)) Filter.atTop Filter.atTop) ∧
      (∀ sSeq tSeq : ℕ → ℝ, (∀ n, 0 ≤ sSeq n) → (∀ n, 0 ≤ tSeq n) →
        Filter.Tendsto sSeq Filter.atTop Filter.atTop →
        Filter.Tendsto tSeq Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n ↦ tSeq n / sSeq n) Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun n ↦ r (sSeq n) (tSeq n)) Filter.atTop Filter.atTop) := Iff.rfl

/-- Fixed second-argument divergence `r t s → +∞` as `t → +∞` for any `s ≥ 0`. -/
theorem IsCoercivityRate.tendsto_atTop_fixed {r : ℝ → ℝ → ℝ} (hr : IsCoercivityRate r)
    {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun t : ℝ ↦ r t s) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [hr.1 {s} (singleton_subset_iff.2 hs) (singleton_nonempty s)
    Bornology.isBounded_singleton M] with t ht
  exact ht s rfl

/-- Diagonal divergence `r t t → +∞` as `t → +∞` from `IsCoercivityRate`. -/
theorem IsCoercivityRate.tendsto_atTop_diag {r : ℝ → ℝ → ℝ} (hr : IsCoercivityRate r) :
    Filter.Tendsto (fun t : ℝ ↦ r t t) Filter.atTop Filter.atTop := by
  simpa using hr.2.1 1 0 zero_le_one le_rfl

/-- Divergence `r (tSeq n) (sSeq n) → +∞` whenever `tSeq n → +∞` and `sSeq` is a bounded
nonnegative sequence. -/
theorem IsCoercivityRate.tendsto_atTop_of_bdd_seq {r : ℝ → ℝ → ℝ} (hr : IsCoercivityRate r)
    {tSeq sSeq : ℕ → ℝ} (hs_nonneg : ∀ n, 0 ≤ sSeq n)
    (hs_bdd : Bornology.IsBounded (Set.range sSeq))
    (ht : Filter.Tendsto tSeq Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ r (tSeq n) (sSeq n)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hO_sub : Set.range sSeq ⊆ Set.Ici 0 := by rintro _ ⟨n, rfl⟩; exact hs_nonneg n
  have hev := hr.1 (Set.range sSeq) hO_sub (range_nonempty sSeq) hs_bdd M
  filter_upwards [ht.eventually hev] with n hn
  exact hn (sSeq n) ⟨n, rfl⟩

/-- Any affine coercivity rate `fun t _ ↦ α * t - β` with `α > 0` satisfies `IsCoercivityRate`. -/
theorem isCoercivityRate_linear_sub {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsCoercivityRate (fun t _ ↦ α * t - β) := by
  have hbase : Filter.Tendsto (fun t : ℝ ↦ α * t - β) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
      tendsto_const_nhds
  refine ⟨fun O _ _ _ M ↦ ?_, fun _ _ _ _ ↦ hbase, fun sSeq _ _ _ hs _ _ ↦ hbase.comp hs⟩
  filter_upwards [Filter.tendsto_atTop.1 hbase M] with t ht _ _
  exact ht

/-- Genuinely coupled two-variable coercivity rate `fun t s ↦ α * t - γ * √s - β` (`α > 0`,
`γ ≥ 0`) satisfying `IsCoercivityRate`. -/
theorem isCoercivityRate_linear_sub_sqrt {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (β : ℝ) :
    IsCoercivityRate (fun t s ↦ α * t - γ * Real.sqrt s - β) := by
  have hsqrt_dom : ∀ C : ℝ, 0 ≤ C →
      Filter.Tendsto (fun t : ℝ ↦ α * t - C * Real.sqrt t - β) Filter.atTop Filter.atTop :=
    fun C hC ↦ by
      rw [Filter.tendsto_atTop]
      intro M
      let T : ℝ := max 1 (((2 * C) / α) ^ 2 + 2 * (|M| + |β|) / α + 1)
      filter_upwards [Filter.eventually_ge_atTop T] with t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht_pos
      have ht_rhs : ((2 * C) / α) ^ 2 + 2 * (|M| + |β|) / α + 1 ≤ t :=
        le_trans (le_max_right _ _) ht
      have hsq : (2 * C / α) ^ 2 ≤ t := by
        linarith [div_nonneg (by positivity : 0 ≤ 2 * (|M| + |β|)) hα.le]
      have hC_le : 2 * C / α ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (div_nonneg (by positivity) hα.le)]
        exact Real.sqrt_le_sqrt hsq
      have hhalf : C * Real.sqrt t ≤ (α / 2) * t := by
        have hmul := mul_le_mul_of_nonneg_right hC_le (mul_nonneg (half_pos hα).le hrt_pos.le)
        have h1 : (2 * C / α) * (α / 2 * Real.sqrt t) = C * Real.sqrt t := by
          field_simp [hα.ne']
        have h2 : Real.sqrt t * (α / 2 * Real.sqrt t) = (α / 2) * t := by
          calc Real.sqrt t * (α / 2 * Real.sqrt t)
              = (α / 2) * (Real.sqrt t * Real.sqrt t) := by ring
            _ = (α / 2) * t := by rw [Real.mul_self_sqrt ht_pos.le]
        linarith
      have hM : |M| + |β| ≤ (α / 2) * t := by
        have hdiv : 2 * (|M| + |β|) / α ≤ t := by linarith [sq_nonneg (2 * C / α)]
        have hmul := mul_le_mul_of_nonneg_right hdiv (half_pos hα).le
        have h1 : (2 * (|M| + |β|) / α) * (α / 2) = |M| + |β| := by field_simp [hα.ne']
        linarith
      have hsum : (α / 2) * t + (α / 2) * t = α * t := by ring
      linarith [le_abs_self M, le_abs_self β]
  refine ⟨?_, ?_, ?_⟩
  · intro O _ _ hO M
    obtain ⟨R, hR⟩ := hO.subset_closedBall (0 : ℝ)
    let B : ℝ := max R 0
    have hlin := Filter.tendsto_atTop.1
      (Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
        (tendsto_const_nhds (x := -(γ * Real.sqrt B) - β))) M
    filter_upwards [hlin] with t ht s hsO
    have hsB : s ≤ B := by
      have hsR : |s| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hsO
      exact (le_abs_self s).trans (hsR.trans (le_max_left R 0))
    have hsqrt_le : γ * Real.sqrt s ≤ γ * Real.sqrt B :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsB) hγ
    change M ≤ α * t + (-(γ * Real.sqrt B) - β) at ht
    linarith
  · intro c₁ c₂ hc₁ hc₂
    let C : ℝ := γ * Real.sqrt (c₁ + c₂)
    have hC : 0 ≤ C := mul_nonneg hγ (Real.sqrt_nonneg _)
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      Filter.tendsto_atTop.1 (hsqrt_dom C hC) M] with t ht1 htM
    have hle : c₁ * t + c₂ ≤ (c₁ + c₂) * t := by nlinarith
    have hsqrt : γ * Real.sqrt (c₁ * t + c₂) ≤ C * Real.sqrt t := by
      calc γ * Real.sqrt (c₁ * t + c₂)
          ≤ γ * Real.sqrt ((c₁ + c₂) * t) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hγ
        _ = C * Real.sqrt t := by
            dsimp [C]; rw [Real.sqrt_mul (add_nonneg hc₁ hc₂), mul_assoc]
    linarith
  · intro sSeq tSeq _ _ hs _ hratio
    rw [Filter.tendsto_atTop]
    intro M
    have hev_ratio : ∀ᶠ n in Filter.atTop, tSeq n / sSeq n < 1 :=
      hratio.eventually (gt_mem_nhds zero_lt_one)
    have hev_spos : ∀ᶠ n in Filter.atTop, 1 ≤ sSeq n :=
      hs.eventually (Filter.eventually_ge_atTop 1)
    have hev_dom := hs.eventually (Filter.tendsto_atTop.1 (hsqrt_dom γ hγ) M)
    filter_upwards [hev_ratio, hev_spos, hev_dom] with n hrat hs1 hdom
    have hs_pos : 0 < sSeq n := lt_of_lt_of_le zero_lt_one hs1
    have ht_lt_s : tSeq n ≤ sSeq n := le_of_lt ((div_lt_one hs_pos).1 hrat)
    have hsqrt : γ * Real.sqrt (tSeq n) ≤ γ * Real.sqrt (sSeq n) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_lt_s) hγ
    change M ≤ α * sSeq n - γ * Real.sqrt (sSeq n) - β at hdom
    linarith

/-- Any continuous operator `u ↦ A w u` satisfies the directional upper-limit hemicontinuity
inequality along `𝓝[>] (0 : ℝ)`. -/
theorem limsup_nhdsGT_dual_segment_le_of_continuous {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E → V → StrongDual ℝ V) (w : E) (hcont : Continuous (A w)) (u v : V) :
    Filter.limsup
        (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤
      (A w u (v - u) : EReal) := by
  have hseg : Continuous (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.comp ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (v - u)).continuous.comp hcont).comp
      ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const))
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (A w u (v - u) : EReal)) := by
    have h0 := hseg.tendsto 0
    simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact le_of_eq htend.limsup_eq

end CoercivityAndHemicontinuity

/-! ### Non-degenerate nonsmooth coupled benchmark instantiation -/

section BenchmarkInstantiation

/-- Joint non-vacuity and nontriviality witness on `V = E = X = Y = Z₁ = Z₂ = ℝ`:
with `C = D = [0, ∞)`, `ψ u = u`, `θ w = w`, genuinely nonsmooth functionals
`J _ x = |x|` and `H _ y = |y|` (whose Clarke subdifferentials at `0` are the nontrivial interval
`[-1, 1]`), and operators `A w u = u • id`, `B u w = w • id`, all constraint, potential,
parametric Clarke regularity, and coupled coercivity-rate hypotheses hold simultaneously and
`(0, 0)` belongs to `coupledVHISolSet`. -/
theorem coupledVHISolSet_nonsmooth_benchmark_nonempty :
    let C : Set ℝ := Set.Ici 0
    let D : Set ℝ := Set.Ici 0
    let A : ℝ → ℝ → StrongDual ℝ ℝ := fun _ u ↦ u • ContinuousLinearMap.id ℝ ℝ
    let B : ℝ → ℝ → StrongDual ℝ ℝ := fun _ w ↦ w • ContinuousLinearMap.id ℝ ℝ
    let J : ℝ → ℝ → ℝ := fun _ x ↦ |x|
    let H : ℝ → ℝ → ℝ := fun _ y ↦ |y|
    let γ₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let γ₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let δ₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let δ₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → EReal := fun u ↦ (u : EReal)
    let θ : ℝ → EReal := fun w ↦ (w : EReal)
    IsClosedConvexNonempty C ∧
      IsClosedConvexNonempty D ∧
      IsProperConvexLSCOn C ψ ∧
      IsProperConvexLSCOn D θ ∧
      IsParamClarkeRegular J ∧
      IsParamClarkeRegular H ∧
      (TauCeti.clarkeSubdiff (J 0) 0).Nontrivial ∧
      IsCoercivityRate (fun t s ↦ 1 * t - 1 * Real.sqrt s - 1) ∧
      ((0 : ℝ), (0 : ℝ)) ∈
        coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ 0 0 := by
  dsimp only
  have hC : IsClosedConvexNonempty (Set.Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0⟩
  have hψ : IsProperConvexLSCOn (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ (u : EReal)) := by
    refine ⟨fun u ↦ EReal.coe_ne_bot u, ?_, continuous_coe_real_ereal.lowerSemicontinuous,
      ⟨0, EReal.coe_lt_top 0, le_rfl⟩⟩
    rw [convex_epigraph_iff_forall_combo_le (fun u ↦ EReal.coe_ne_bot u)]
    intro u v a b _ _ _
    simp [smul_eq_mul, EReal.coe_add, EReal.coe_mul]
  refine ⟨hC, hC, hψ, hψ, isParamClarkeRegular_const_abs ℝ, isParamClarkeRegular_const_abs ℝ,
    TauCeti.nontrivial_clarkeSubdiff_abs_zero,
    isCoercivityRate_linear_sub_sqrt zero_lt_one zero_le_one 1, ?_⟩
  have hsol : IsFirstInequalitySol (Set.Ici (0 : ℝ))
      (fun _ u : ℝ ↦ u • ContinuousLinearMap.id ℝ ℝ) (fun _ x : ℝ ↦ |x|)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (fun u : ℝ ↦ (u : EReal)) 0 0 0 := by
    refine ⟨le_rfl, fun v (hv : 0 ≤ v) ↦ ?_⟩
    simp only [sub_zero, zero_apply, zero_smul, ContinuousLinearMap.id_apply, zero_add,
      TauCeti.clarkeDirDeriv_abs_zero, EReal.coe_zero]
    rw [← EReal.coe_add]
    exact EReal.coe_nonneg.2 (by linarith [abs_nonneg v])
  exact ⟨hsol, hsol⟩

end BenchmarkInstantiation

end Papers.arxiv_2309_04597
