module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.RootDecompositions
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
import TauCeti.LinearAlgebra.RootSystem.Classification
import TauCeti.LinearAlgebra.RootSystem.Finite.PositiveCombinations
import TauCeti.LinearAlgebra.RootSystem.RankTwo
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Length
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.LongSum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.ShortLong
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.ShortPair
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.SimplyConnectedModule.RootSubgroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Right-Normed Iterated Commutators and Positive-Root Expansion

This module formalizes right-normed iterated commutators $[B, \,_w A]$ with commutator convention
$[a, b] = a^{-1} b^{-1} a b$, sign-adjusted Chevalley root subgroups $x_\alpha(u)$ in the points
`D.points R` of any Chevalley datum `D : ChevalleyDatum t ht` (representing an arbitrary Chevalley
group $G_\pi(\Phi, R)$, including the simply connected group `(t.scChevalleyDatum ht).points R`
`= t.chevalleyGroup ht R`) over an arbitrary commutative ring $R$ for any valid reduced
indecomposable crystallographic Dynkin type `t` and any Chevalley-system sign choice $\eta$, the
all-type single-pair Chevalley commutator decomposition, and the positive-root iterated commutator
formula in terms of the path sums $K_{r,s}^\Delta$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_03439.iteratedCommutator`: right-normed $w$-fold commutator $[B, \,_w A]$
  with $[B, \,_0 A] = B$ and $[B, \,_{w+1} A] = [[B, \,_w A], A]$.
* `Papers.arxiv_2312_03439.datumSignedRootSubgroup` and `signedRootSubgroup`: sign-adjusted root
  elements $x_\alpha(u)$ in `D.points R` (and specialized to `(t.scChevalleyDatum ht).points R`)
  together with additive-to-multiplicative homomorphism laws (and injectivity in the simply
  connected case) over arbitrary commutative rings.
* `Papers.arxiv_2312_03439.rootsOfHeightList`, `datumHigherHeightRootSubgroup`, and
  `higherHeightRootSubgroup`: canonical duplicate-free root lists by height, the subgroup generated
  by root elements of height $> m$, and its explicit word characterization.
* `Papers.arxiv_2312_03439.iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add` and
  `iteratedCommutator_one_datumSignedRootSubgroup_eq_one_of_add_notMem` (and `signedRootSubgroup`
  specializations): single-pair Chevalley commutator identities across all valid Dynkin types.
* `Papers.arxiv_2312_03439.iteratedCommutator_pos_eq_mul_higherHeight`: positive-root iterated
  commutator formula for any Chevalley datum `D` expressing $[B, \,_w A]$ modulo
  `datumHigherHeightRootSubgroup D R (m + w)` via $K_{r,s_j}^\Delta$.

## Source correspondence

* §3.3 (lines 6104–6121 of `arXiv:2312.03439v1`): definition of $[B, \,_w A]$ and Theorem 6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_03439

open Multiplicative
open TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra
open scoped commutatorElement

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase
local notation "scChev" => DynkinType.scChevalleyDatum

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] Algebra.toModule

/-! ### 1. Right-Normed Iterated Commutators, Signed Root Subgroups, and Higher-Height Subgroup -/

private def kpCommLocal {G : Type*} [Group G] (a b : G) : G := a⁻¹ * b⁻¹ * a * b

private theorem kpCommLocal_eq_commutatorElement_inv {G : Type*} [Group G] (a b : G) :
    kpCommLocal a b = ⁅a⁻¹, b⁻¹⁆ := by simp [kpCommLocal, commutatorElement_def]

@[simp] private theorem kpCommLocal_one_left {G : Type*} [Group G] (b : G) :
    kpCommLocal (1 : G) b = 1 := by simp [kpCommLocal]

@[simp] private theorem kpCommLocal_one_right {G : Type*} [Group G] (a : G) :
    kpCommLocal a (1 : G) = 1 := by simp [kpCommLocal]

private theorem kpCommLocal_eq_one_of_commute {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    kpCommLocal a b = 1 := by
  rw [kpCommLocal, mul_assoc (a⁻¹ * b⁻¹) a b, h.eq]; group

private theorem conj_right_eq_mul_kpCommLocal {G : Type*} [Group G] (g h : G) :
    h⁻¹ * g * h = g * kpCommLocal g h := by simp [kpCommLocal, mul_assoc]

private theorem mul_eq_swap_mul_kpCommLocal {G : Type*} [Group G] (a b : G) :
    a * b = b * a * kpCommLocal a b := by simp [kpCommLocal, mul_assoc]

private theorem kpCommLocal_mul_left {G : Type*} [Group G] (x y z : G) :
    kpCommLocal (x * y) z = y⁻¹ * kpCommLocal x z * y * kpCommLocal y z := by
  simp [kpCommLocal, mul_assoc]

private theorem kpCommLocal_mul_right {G : Type*} [Group G] (x y z : G) :
    kpCommLocal x (y * z) =
      kpCommLocal x z * kpCommLocal x y * kpCommLocal (kpCommLocal x y) z := by
  dsimp only [kpCommLocal]; group

private theorem kpCommLocal_mul_right_conj {G : Type*} [Group G] (x y z : G) :
    kpCommLocal x (y * z) = kpCommLocal x z * (z⁻¹ * kpCommLocal x y * z) := by
  dsimp only [kpCommLocal]; group

private theorem kpCommLocal_inv_left {G : Type*} [Group G] (x y : G) :
    kpCommLocal x⁻¹ y = x * (kpCommLocal x y)⁻¹ * x⁻¹ := by dsimp only [kpCommLocal]; group

private theorem kpCommLocal_inv_right {G : Type*} [Group G] (x y : G) :
    kpCommLocal x y⁻¹ = y * (kpCommLocal x y)⁻¹ * y⁻¹ := by dsimp only [kpCommLocal]; group

/-- The right-normed $w$-fold commutator $[B, \,_w A]$ in a group `G` using the commutator
convention $[a, b] = a^{-1} b^{-1} a b$: $[B, \,_0 A] = B$ and
$[B, \,_{w+1} A] = [[B, \,_w A], A]$. -/
def iteratedCommutator {G : Type*} [Group G] (B A : G) : ℕ → G
  | 0 => B
  | w + 1 => (iteratedCommutator B A w)⁻¹ * A⁻¹ * iteratedCommutator B A w * A

/-- At $w = 0$, `iteratedCommutator B A 0` equals `B`. -/
@[simp, grind =] theorem iteratedCommutator_zero {G : Type*} [Group G] (B A : G) :
    iteratedCommutator B A 0 = B := by rfl

/-- Step recurrence $[B, \,_{w+1} A] = [B, \,_w A]^{-1} A^{-1} [B, \,_w A] A$. -/
@[simp, grind =] theorem iteratedCommutator_succ {G : Type*} [Group G] (B A : G) (w : ℕ) :
    iteratedCommutator B A (w + 1) =
      (iteratedCommutator B A w)⁻¹ * A⁻¹ * iteratedCommutator B A w * A := by rfl

/-- Single commutator special case $[B, \,_1 A] = B^{-1} A^{-1} B A$. -/
theorem iteratedCommutator_one {G : Type*} [Group G] (B A : G) :
    iteratedCommutator B A 1 = B⁻¹ * A⁻¹ * B * A := by rfl

private theorem iteratedCommutator_one_eq_kpCommLocal {G : Type*} [Group G] (B A : G) :
    iteratedCommutator B A 1 = kpCommLocal B A := by rfl

private theorem iteratedCommutator_succ_eq_kpCommLocal {G : Type*} [Group G] (B A : G) (w : ℕ) :
    iteratedCommutator B A (w + 1) = kpCommLocal (iteratedCommutator B A w) A := by rfl

/-- Iterated commutators starting at the identity element equal `1` for every `w`. -/
@[simp, grind =] theorem iteratedCommutator_one_left {G : Type*} [Group G] (A : G) (w : ℕ) :
    iteratedCommutator (1 : G) A w = 1 := by
  induction w with | zero => rfl | succ w ih => simp [ih]

private theorem units_int_cast_mul_self {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Sign-adjusted Chevalley root element $x_\alpha(u)$ in the points `D.points R` of an arbitrary
Chevalley datum `D : ChevalleyDatum t ht` associated with a Chevalley-system sign choice `η`. -/
noncomputable def datumSignedRootSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (u : R) : D.points R :=
  D.rootSubgroupPoints α R (ofAdd (((η.sign α : ℤ) : R) * u))

/-- Unfolding identity for `datumSignedRootSubgroup`. -/
theorem datumSignedRootSubgroup_def {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (u : R) :
    datumSignedRootSubgroup D η α u =
      D.rootSubgroupPoints α R (ofAdd (((η.sign α : ℤ) : R) * u)) := by rfl

/-- `datumSignedRootSubgroup` maps `0` to `1`. -/
@[simp, grind =] theorem datumSignedRootSubgroup_zero {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] :
    datumSignedRootSubgroup D η α (0 : R) = 1 := by simp [datumSignedRootSubgroup]

/-- `datumSignedRootSubgroup` converts addition in `R` into multiplication in `D.points R`. -/
@[simp, grind =] theorem datumSignedRootSubgroup_add {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (u v : R) :
    datumSignedRootSubgroup D η α (u + v) =
      datumSignedRootSubgroup D η α u * datumSignedRootSubgroup D η α v := by
  rw [datumSignedRootSubgroup, datumSignedRootSubgroup, datumSignedRootSubgroup, mul_add,
    ofAdd_add, map_mul]

/-- `datumSignedRootSubgroup` converts negation in `R` into inversion in `D.points R`. -/
@[simp, grind =] theorem datumSignedRootSubgroup_neg {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (u : R) :
    datumSignedRootSubgroup D η α (-u) = (datumSignedRootSubgroup D η α u)⁻¹ := by
  rw [datumSignedRootSubgroup, datumSignedRootSubgroup, mul_neg, ofAdd_neg, map_inv]

/-- `datumSignedRootSubgroup` converts subtraction in `R` into right division in `D.points R`. -/
theorem datumSignedRootSubgroup_sub {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (u v : R) :
    datumSignedRootSubgroup D η α (u - v) =
      datumSignedRootSubgroup D η α u * (datumSignedRootSubgroup D η α v)⁻¹ := by
  rw [sub_eq_add_neg, datumSignedRootSubgroup_add, datumSignedRootSubgroup_neg]

/-- At the trivial sign choice `1`, `datumSignedRootSubgroup` agrees with `D.rootSubgroupPoints`. -/
@[simp, grind =] theorem datumSignedRootSubgroup_one_choice {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u : R) :
    datumSignedRootSubgroup D (1 : ChevalleySignChoice t ht) α u =
      D.rootSubgroupPoints α R (ofAdd u) := by simp [datumSignedRootSubgroup]

/-- Every raw root element `D.rootSubgroupPoints α R (ofAdd c)` is a `datumSignedRootSubgroup`
element with sign-rescaled parameter. -/
theorem rootSubgroupPoints_eq_datumSignedRootSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] (c : R) :
    D.rootSubgroupPoints α R (ofAdd c) =
      datumSignedRootSubgroup D η α (((η.sign α : ℤ) : R) * c) := by
  rw [datumSignedRootSubgroup, ← mul_assoc, units_int_cast_mul_self, one_mul]

/-- `datumSignedRootSubgroup` maps a list sum of parameters to the corresponding list product. -/
theorem datumSignedRootSubgroup_list_sum {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) (α : Fin t.numRoots)
    {R : Type*} [CommRing R] {ι : Type*} (l : List ι) (f : ι → R) :
    datumSignedRootSubgroup D η α ((l.map f).sum) =
      (l.map fun x ↦ datumSignedRootSubgroup D η α (f x)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Sign-adjusted Chevalley root element $x_\alpha(u)$ in the simply connected Chevalley group
`(t.scChevalleyDatum ht).points R` (`= t.chevalleyGroup ht R`) associated with a Chevalley-system
sign choice `η : ChevalleySignChoice t ht`. -/
noncomputable def signedRootSubgroup {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u : R) :
    (scChev t ht).points R :=
  datumSignedRootSubgroup (scChev t ht) η α u

/-- Unfolding identity for `signedRootSubgroup`. -/
theorem signedRootSubgroup_def {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u : R) :
    signedRootSubgroup η α u =
      (scChev t ht).rootSubgroupPoints α R (ofAdd (((η.sign α : ℤ) : R) * u)) := by
  rw [signedRootSubgroup, datumSignedRootSubgroup_def]

/-- `signedRootSubgroup` maps `0` to `1`. -/
@[simp, grind =] theorem signedRootSubgroup_zero {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] :
    signedRootSubgroup η α (0 : R) = 1 := datumSignedRootSubgroup_zero _ η α

/-- `signedRootSubgroup` converts addition in `R` into multiplication in
`(scChev t ht).points R`. -/
@[simp, grind =] theorem signedRootSubgroup_add {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u v : R) :
    signedRootSubgroup η α (u + v) = signedRootSubgroup η α u * signedRootSubgroup η α v :=
  datumSignedRootSubgroup_add _ η α u v

/-- `signedRootSubgroup` converts negation in `R` into inversion in `(scChev t ht).points R`. -/
@[simp, grind =] theorem signedRootSubgroup_neg {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u : R) :
    signedRootSubgroup η α (-u) = (signedRootSubgroup η α u)⁻¹ :=
  datumSignedRootSubgroup_neg _ η α u

/-- `signedRootSubgroup` converts subtraction in `R` into right division in
`(scChev t ht).points R`. -/
theorem signedRootSubgroup_sub {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (u v : R) :
    signedRootSubgroup η α (u - v) = signedRootSubgroup η α u * (signedRootSubgroup η α v)⁻¹ :=
  datumSignedRootSubgroup_sub _ η α u v

/-- At the trivial sign choice `1`, `signedRootSubgroup` agrees with `rootSubgroupPoints`. -/
@[simp, grind =] theorem signedRootSubgroup_one_choice {t : DynkinType} {ht : t.Valid}
    (α : Fin t.numRoots) {R : Type*} [CommRing R] (u : R) :
    signedRootSubgroup (1 : ChevalleySignChoice t ht) α u =
      (scChev t ht).rootSubgroupPoints α R (ofAdd u) :=
  datumSignedRootSubgroup_one_choice _ α u

/-- Every raw root element `rootSubgroupPoints α R (ofAdd c)` is a `signedRootSubgroup` element
with sign-rescaled parameter. -/
theorem rootSubgroupPoints_eq_signedRootSubgroup {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] (c : R) :
    (scChev t ht).rootSubgroupPoints α R (ofAdd c) =
      signedRootSubgroup η α (((η.sign α : ℤ) : R) * c) :=
  rootSubgroupPoints_eq_datumSignedRootSubgroup _ η α c

/-- `signedRootSubgroup` maps a list sum of parameters to the corresponding list product. -/
theorem signedRootSubgroup_list_sum {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R]
    {ι : Type*} (l : List ι) (f : ι → R) :
    signedRootSubgroup η α ((l.map f).sum) =
      (l.map fun x ↦ signedRootSubgroup η α (f x)).prod :=
  datumSignedRootSubgroup_list_sum _ η α l f

private theorem rootSubgroupPoints_scChevalleyDatum_injective {t : DynkinType} {ht : t.Valid}
    (γ : Fin t.numRoots) (R : Type*) [CommRing R] :
    Function.Injective ((scChev t ht).rootSubgroupPoints γ R) := by
  refine (t.rationalBase ht).induction_simple_reflect γ
    (p := fun δ ↦ Function.Injective ((scChev t ht).rootSubgroupPoints δ R))
    (fun α hα ↦ ?_) (fun α j ih hj ↦ ?_)
  · rw [t.support_rationalBase ht, mem_support_simplyConnectedBase] at hα
    let i : Fin t.rank := ⟨α.1, hα⟩
    have hα_eq : α = t.simpleIndex ht i := Fin.ext (t.simpleIndex_val ht i).symm
    rw [hα_eq]; intro u₁ u₂ h
    have hmat := congr_arg Subtype.val h
    rw [(scChev t ht).coe_rootSubgroupPoints, (scChev t ht).coe_rootSubgroupPoints,
      chevalleyRootSubgroup_simpleIndex] at hmat
    exact t.kostantRootSubgroupParam_scLattice_injective ht R (.inl i)
      ((Units.map_injective
        (LinearMap.toMatrixAlgEquiv ((scChev t ht).basis.baseChange R)).toMulEquiv.injective) hmat)
  · rw [t.support_rationalBase ht, mem_support_simplyConnectedBase] at hj
    let i : Fin t.rank := ⟨j.1, hj⟩
    have hj_eq : j = t.simpleIndex ht i := Fin.ext (t.simpleIndex_val ht i).symm
    rw [t.reflectionPerm_rationalRootSystem ht, hj_eq]
    intro u₁ u₂ h
    let a₁ : R := toAdd u₁
    let a₂ : R := toAdd u₂
    let ε : R := ((t.chevalleyWeylSign ht (t.simpleIndex ht i) α : ℤ) : R)
    have hε : ε * ε = 1 := units_int_cast_mul_self _
    let n := (scChev t ht).weylElement (t.simpleIndex ht i) R 1
    have hε_a (a : R) :
        ((t.chevalleyWeylSign ht (t.simpleIndex ht i) α : ℤ) : R) * (ε * a) = a := by
      dsimp only [ε]; rw [← mul_assoc, units_int_cast_mul_self, one_mul]
    have hc₁ := (scChev t ht).weylElement_conj_rootSubgroupPoints i α R (ε * a₁)
    have hc₂ := (scChev t ht).weylElement_conj_rootSubgroupPoints i α R (ε * a₂)
    rw [hε_a a₁] at hc₁; rw [hε_a a₂] at hc₂
    have hconj : n * (scChev t ht).rootSubgroupPoints α R (ofAdd (ε * a₁)) * n⁻¹ =
        n * (scChev t ht).rootSubgroupPoints α R (ofAdd (ε * a₂)) * n⁻¹ := by
      rw [hc₁, hc₂]; simpa only [a₁, a₂, ofAdd_toAdd] using h
    have hinner : (scChev t ht).rootSubgroupPoints α R (ofAdd (ε * a₁)) =
        (scChev t ht).rootSubgroupPoints α R (ofAdd (ε * a₂)) := by
      have h1 := congr_arg (fun g ↦ n⁻¹ * g * n) hconj
      group at h1; exact h1
    have hea : ε * a₁ = ε * a₂ := ofAdd.injective (ih hinner)
    exact toAdd.injective (by linear_combination ε * hea - (a₁ - a₂) * hε)

/-- Over every commutative ring `R`, the parameter map `signedRootSubgroup η α` is injective for
every root `α`. -/
theorem signedRootSubgroup_injective {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) (R : Type*) [CommRing R] :
    Function.Injective (signedRootSubgroup η α (R := R)) := by
  intro u₁ u₂ h
  have hraw := ofAdd.injective (rootSubgroupPoints_scChevalleyDatum_injective α R h)
  have hs : ((η.sign α : ℤ) : R) * ((η.sign α : ℤ) : R) = 1 := units_int_cast_mul_self (η.sign α)
  linear_combination ((η.sign α : ℤ) : R) * hraw - (u₁ - u₂) * hs

/-- A signed root element `signedRootSubgroup η α u` equals `1` if and only if `u = 0`. -/
@[simp, grind =] theorem signedRootSubgroup_eq_one_iff {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R] {u : R} :
    signedRootSubgroup η α u = 1 ↔ u = 0 := by
  rw [← signedRootSubgroup_zero η α]; exact (signedRootSubgroup_injective η α R).eq_iff

/-- Canonical duplicate-free list of all root indices of `t.simplyConnectedRootDatum ht` having
root height equal to `m`. -/
noncomputable def rootsOfHeightList (t : DynkinType) (ht : t.Valid) (m : ℤ) :
    List (Fin t.numRoots) :=
  (List.finRange t.numRoots).filter fun r ↦ decide ((scBase t ht).height r = m)

/-- Unfolding identity for `rootsOfHeightList`. -/
theorem rootsOfHeightList_def (t : DynkinType) (ht : t.Valid) (m : ℤ) :
    rootsOfHeightList t ht m =
      (List.finRange t.numRoots).filter fun r ↦ decide ((scBase t ht).height r = m) := by rfl

/-- `rootsOfHeightList t ht m` has no duplicate root indices. -/
theorem nodup_rootsOfHeightList (t : DynkinType) (ht : t.Valid) (m : ℤ) :
    (rootsOfHeightList t ht m).Nodup :=
  (List.nodup_finRange t.numRoots).filter _

/-- Membership in `rootsOfHeightList t ht m` holds if and only if `(scBase t ht).height r = m`. -/
@[simp, grind =] theorem mem_rootsOfHeightList_iff {t : DynkinType} {ht : t.Valid} {m : ℤ}
    {r : Fin t.numRoots} :
    r ∈ rootsOfHeightList t ht m ↔ (scBase t ht).height r = m := by simp [rootsOfHeightList]

/-- Subgroup of `D.points R` generated by root elements corresponding to roots of height strictly
greater than `m`, for an arbitrary Chevalley datum `D : ChevalleyDatum t ht`. -/
noncomputable def datumHigherHeightRootSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] (m : ℤ) : Subgroup (D.points R) :=
  Subgroup.closure
    {g | ∃ r : Fin t.numRoots, m < (scBase t ht).height r ∧
      ∃ c : R, D.rootSubgroupPoints r R (ofAdd c) = g}

/-- Unfolding identity for `datumHigherHeightRootSubgroup`. -/
theorem datumHigherHeightRootSubgroup_def {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] (m : ℤ) :
    datumHigherHeightRootSubgroup D R m =
      Subgroup.closure
        {g | ∃ r : Fin t.numRoots, m < (scBase t ht).height r ∧
          ∃ c : R, D.rootSubgroupPoints r R (ofAdd c) = g} := by rfl

/-- `datumHigherHeightRootSubgroup D R` is antitone in the height threshold `m`. -/
theorem datumHigherHeightRootSubgroup_antitone {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    datumHigherHeightRootSubgroup D R m₂ ≤ datumHigherHeightRootSubgroup D R m₁ :=
  Subgroup.closure_mono fun _ ⟨r, hr, c, hc⟩ ↦ ⟨r, lt_of_le_of_lt h hr, c, hc⟩

/-- Any `datumSignedRootSubgroup` element of height strictly greater than `m` belongs to
`datumHigherHeightRootSubgroup D R m`. -/
theorem datumSignedRootSubgroup_mem_datumHigherHeightRootSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R]
    {m : ℤ} {r : Fin t.numRoots} (hr : m < (scBase t ht).height r) (c : R) :
    datumSignedRootSubgroup D η r c ∈ datumHigherHeightRootSubgroup D R m :=
  Subgroup.subset_closure ⟨r, hr, ((η.sign r : ℤ) : R) * c, rfl⟩

private theorem list_prod_datumSignedRootSubgroup_reverse_neg {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R]
    (fs : List (Fin t.numRoots × R)) :
    ((fs.reverse.map fun p ↦ (p.1, -p.2)).map
        fun p ↦ datumSignedRootSubgroup D η p.1 p.2).prod =
      (fs.map fun p ↦ datumSignedRootSubgroup D η p.1 p.2).prod⁻¹ := by
  induction fs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, datumSignedRootSubgroup_neg, ih]

/-- Explicit word characterization of `datumHigherHeightRootSubgroup`: an element belongs to
`datumHigherHeightRootSubgroup D R m` iff it is a finite product of `datumSignedRootSubgroup`
elements with `m < height r`. -/
theorem mem_datumHigherHeightRootSubgroup_iff_exists_list_prod {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R] {m : ℤ}
    {g : D.points R} :
    g ∈ datumHigherHeightRootSubgroup D R m ↔
      ∃ fs : List (Fin t.numRoots × R),
        (∀ p ∈ fs, m < (scBase t ht).height p.1) ∧
        (fs.map fun p ↦ datumSignedRootSubgroup D η p.1 p.2).prod = g := by
  constructor
  · intro hg
    refine Subgroup.closure_induction ?_ ⟨[], by simp, rfl⟩ ?_ ?_ hg
    · rintro _ ⟨r, hr, c, rfl⟩
      exact ⟨[(r, ((η.sign r : ℤ) : R) * c)], by simp [hr],
        by simp [← rootSubgroupPoints_eq_datumSignedRootSubgroup]⟩
    · rintro _ _ _ _ ⟨fs₁, h₁, rfl⟩ ⟨fs₂, h₂, rfl⟩
      exact ⟨fs₁ ++ fs₂, fun p hp ↦ (List.mem_append.mp hp).elim (h₁ p) (h₂ p), by simp⟩
    · rintro _ _ ⟨fs, hfs, rfl⟩
      exact ⟨fs.reverse.map fun p ↦ (p.1, -p.2), fun p hp ↦
        let ⟨q, hq, h⟩ := List.mem_map.mp hp; h ▸ hfs q (List.mem_reverse.mp hq),
        list_prod_datumSignedRootSubgroup_reverse_neg D η fs⟩
  · rintro ⟨fs, hfs, rfl⟩
    exact Subgroup.list_prod_mem _ fun _ hz ↦ let ⟨p, hp, h⟩ := List.mem_map.mp hz
      h ▸ datumSignedRootSubgroup_mem_datumHigherHeightRootSubgroup D η (hfs p hp) p.2

/-- Subgroup of `(t.scChevalleyDatum ht).points R` generated by root elements corresponding to
roots of height strictly greater than `m`. -/
noncomputable def higherHeightRootSubgroup (t : DynkinType) (ht : t.Valid) (R : Type*)
    [CommRing R] (m : ℤ) : Subgroup ((scChev t ht).points R) :=
  datumHigherHeightRootSubgroup (scChev t ht) R m

/-- Unfolding identity for `higherHeightRootSubgroup`. -/
theorem higherHeightRootSubgroup_def (t : DynkinType) (ht : t.Valid) (R : Type*)
    [CommRing R] (m : ℤ) :
    higherHeightRootSubgroup t ht R m =
      Subgroup.closure
        {g | ∃ r : Fin t.numRoots, m < (scBase t ht).height r ∧
          ∃ c : R, (scChev t ht).rootSubgroupPoints r R (ofAdd c) = g} := by
  rw [higherHeightRootSubgroup, datumHigherHeightRootSubgroup_def]

/-- `higherHeightRootSubgroup t ht R` is antitone in the height threshold `m`. -/
theorem higherHeightRootSubgroup_antitone {t : DynkinType} {ht : t.Valid} (R : Type*)
    [CommRing R] {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    higherHeightRootSubgroup t ht R m₂ ≤ higherHeightRootSubgroup t ht R m₁ :=
  datumHigherHeightRootSubgroup_antitone _ R h

/-- Any signed root element of height strictly greater than `m` belongs to
`higherHeightRootSubgroup t ht R m`. -/
theorem signedRootSubgroup_mem_higherHeightRootSubgroup {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R] {m : ℤ} {r : Fin t.numRoots}
    (hr : m < (scBase t ht).height r) (c : R) :
    signedRootSubgroup η r c ∈ higherHeightRootSubgroup t ht R m :=
  datumSignedRootSubgroup_mem_datumHigherHeightRootSubgroup _ η hr c

/-- Explicit word characterization of `higherHeightRootSubgroup`: an element belongs to
`higherHeightRootSubgroup t ht R m` if and only if it is a finite product of signed root elements
`signedRootSubgroup η r c` with `m < height r`. -/
theorem mem_higherHeightRootSubgroup_iff_exists_list_prod {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R] {m : ℤ}
    {g : (scChev t ht).points R} :
    g ∈ higherHeightRootSubgroup t ht R m ↔
      ∃ fs : List (Fin t.numRoots × R),
        (∀ p ∈ fs, m < (scBase t ht).height p.1) ∧
        (fs.map fun p ↦ signedRootSubgroup η p.1 p.2).prod = g :=
  mem_datumHigherHeightRootSubgroup_iff_exists_list_prod _ η

/-! ### 2. All-Type Single-Pair Chevalley Commutator Decomposition -/

private theorem height_add_of_root_eq_add_local {t : DynkinType} {ht : t.Valid}
    {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    (scBase t ht).height γ = (scBase t ht).height α + (scBase t ht).height β := by
  have hrat : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
    ext k; simp [root_rationalRootSystem, hγ]
  have hmap := congr_arg (heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)) hrat
  rw [map_add, heightLinearMap_root, heightLinearMap_root, heightLinearMap_root,
    height_rationalBase, height_rationalBase, height_rationalBase] at hmap
  exact_mod_cast hmap

private theorem height_nsmul_add_nsmul_of_root_eq {t : DynkinType} {ht : t.Valid}
    {α β δ : Fin t.numRoots} {m n : ℕ}
    (hδ : (scDatum t ht).root δ = m • (scDatum t ht).root α + n • (scDatum t ht).root β) :
    (scBase t ht).height δ =
      (m : ℤ) * (scBase t ht).height α + (n : ℤ) * (scBase t ht).height β := by
  have hrat : (t.rationalRootSystem ht).root δ =
      (m : ℚ) • (t.rationalRootSystem ht).root α + (n : ℚ) • (t.rationalRootSystem ht).root β := by
    ext k; have hk := congr_fun hδ k
    simp only [t.root_rationalRootSystem ht, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      smul_eq_mul] at hk ⊢
    exact_mod_cast hk
  have hmap := congr_arg (heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)) hrat
  rw [map_add, map_smul, map_smul, heightLinearMap_root, heightLinearMap_root,
    heightLinearMap_root, height_rationalBase, height_rationalBase, height_rationalBase] at hmap
  simp only [smul_eq_mul] at hmap
  exact_mod_cast hmap

private theorem isNotG2_rationalRootSystem_of_ne_local {t : DynkinType} {ht : t.Valid}
    (hne : t ≠ .G2) : (t.rationalRootSystem ht).IsNotG2 := by
  have hnotG2 : ¬ (t.rationalRootSystem ht).IsG2 := fun hG2 ↦
    hne ((t.hasCartanType_rationalRootSystem ht).eq_of_valid
      ((TauCeti.hasCartanType_G2_iff_isG2 (b := t.rationalBase ht)).mpr hG2) ht (by simp))
  rwa [← RootPairing.not_isG2_iff_isNotG2]

private theorem root_mem_range_rational_iff_local {t : DynkinType} {ht : t.Valid}
    (v : Fin t.rank → ℤ) :
    (fun k ↦ (v k : ℚ)) ∈ Set.range (t.rationalRootSystem ht).root ↔
      v ∈ Set.range (scDatum t ht).root := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, funext fun k ↦ ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ, funext fun k ↦ ?_⟩⟩
  · have hk := congr_fun hγ k; rw [t.root_rationalRootSystem ht] at hk; exact Int.cast_injective hk
  · rw [t.root_rationalRootSystem ht, ← hγ]

private theorem g2_root_commutator_cases_local {htG : DynkinType.G2.Valid}
    (α β γ : Fin DynkinType.G2.numRoots)
    (hγ : (scDatum .G2 htG).root γ = (scDatum .G2 htG).root α + (scDatum .G2 htG).root β) :
    g2Length γ = 3 ∨
    (g2Length α = 1 ∧ g2Length β = 1 ∧ g2Length γ = 1 ∧
      ∃ l m : Fin DynkinType.G2.numRoots,
        (scDatum .G2 htG).root l = (scDatum .G2 htG).root α + (scDatum .G2 htG).root γ ∧
        (scDatum .G2 htG).root m = (scDatum .G2 htG).root γ + (scDatum .G2 htG).root β) ∨
    (∃ δ ε ζ : Fin DynkinType.G2.numRoots,
      (scDatum .G2 htG).root δ = (scDatum .G2 htG).root α + (scDatum .G2 htG).root γ ∧
      (scDatum .G2 htG).root ε = (scDatum .G2 htG).root α + (scDatum .G2 htG).root δ ∧
      (scDatum .G2 htG).root ζ = (scDatum .G2 htG).root δ + (scDatum .G2 htG).root γ) ∨
    (∃ δ ε ζ : Fin DynkinType.G2.numRoots,
      (scDatum .G2 htG).root δ = (scDatum .G2 htG).root β + (scDatum .G2 htG).root γ ∧
      (scDatum .G2 htG).root ε = (scDatum .G2 htG).root β + (scDatum .G2 htG).root δ ∧
      (scDatum .G2 htG).root ζ = (scDatum .G2 htG).root δ + (scDatum .G2 htG).root γ) := by
  have hcheck : ∀ a b c : Fin 12, g2Root c = g2Root a + g2Root b →
      g2Length c = 3 ∨
      (g2Length a = 1 ∧ g2Length b = 1 ∧ g2Length c = 1 ∧
        (∃ l : Fin 12, g2Root l = g2Root a + g2Root c) ∧
        (∃ m : Fin 12, g2Root m = g2Root c + g2Root b)) ∨
      (∃ d : Fin 12, g2Root d = g2Root a + g2Root c ∧
        (∃ e : Fin 12, g2Root e = g2Root a + g2Root d) ∧
        (∃ z : Fin 12, g2Root z = g2Root d + g2Root c)) ∨
      (∃ d : Fin 12, g2Root d = g2Root b + g2Root c ∧
        (∃ e : Fin 12, g2Root e = g2Root b + g2Root d) ∧
        (∃ z : Fin 12, g2Root z = g2Root d + g2Root c)) := by
    simp only [g2Root_apply, g2Length_apply]; decide +kernel
  rcases hcheck α β γ ((g2_root_add_iff α β γ).mp hγ) with h | ⟨h1, h2, h3, ⟨l, hl⟩, ⟨m, hm⟩⟩ |
      ⟨d, hd, ⟨e, he⟩, ⟨z, hz⟩⟩ | ⟨d, hd, ⟨e, he⟩, ⟨z, hz⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h2, h3, l, m, (g2_root_add_iff α γ l).mpr hl,
      (g2_root_add_iff γ β m).mpr hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨d, e, z, (g2_root_add_iff α γ d).mpr hd,
      (g2_root_add_iff α d e).mpr he, (g2_root_add_iff d γ z).mpr hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d, e, z, (g2_root_add_iff β γ d).mpr hd,
      (g2_root_add_iff β d e).mpr he, (g2_root_add_iff d γ z).mpr hz⟩))

private theorem rootSubgroupPoints_ofAdd_congr {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (r : Fin t.numRoots) {R : Type*} [CommRing R] {x y : R}
    (h : x = y) :
    D.rootSubgroupPoints r R (ofAdd x) = D.rootSubgroupPoints r R (ofAdd y) :=
  congr_arg _ (congr_arg ofAdd h)

private theorem commutatorElement_rootSubgroupPoints_eq_mul_higherTerms
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β)
    {R : Type*} [CommRing R] (u v : R) :
    ∃ terms : List (Fin t.numRoots × ℕ × ℕ × ℤ),
      (∀ item ∈ terms,
        1 ≤ item.2.1 ∧ 1 ≤ item.2.2.1 ∧ 3 ≤ item.2.1 + item.2.2.1 ∧
        (scDatum t ht).root item.1 =
          item.2.1 • (scDatum t ht).root α + item.2.2.1 • (scDatum t ht).root β) ∧
      ⁅D.rootSubgroupPoints α R (ofAdd u), D.rootSubgroupPoints β R (ofAdd v)⁆ =
        D.rootSubgroupPoints γ R (ofAdd ((t.structureConstant ht α β : R) * (u * v))) *
          (terms.map fun item ↦
            D.rootSubgroupPoints item.1 R
              (ofAdd ((item.2.2.2 : R) * (u ^ item.2.1 * v ^ item.2.2.1)))).prod := by
  have : (scDatum t ht).IsReduced := t.isReduced_simplyConnectedRootDatum ht
  have hlin_int : LinearIndependent ℤ ![(scDatum t ht).root α, (scDatum t ht).root β] :=
    (scDatum t ht).linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
  obtain ⟨hne, hnotneg⟩ := (RootPairing.IsReduced.linearIndependent_iff (scDatum t ht)).mp hlin_int
  have hzero : (scDatum t ht).root α + (scDatum t ht).root β ≠ 0 :=
    fun hz ↦ hnotneg (eq_neg_of_add_eq_zero_left hz)
  by_cases htG : t = .G2
  · subst htG
    rcases g2_root_commutator_cases_local α β γ hγ with hlong |
        ⟨hα1, hβ1, hγ1, l, m, hl, hm⟩ | ⟨δ, ε, ζ, hδ, hε, hζ⟩ | ⟨δ, ε, ζ, hδ, hε, hζ⟩
    · refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      simp only [List.map_nil, List.prod_nil, mul_one]
      apply (D.points R).subtype_injective
      simp only [map_commutatorElement, Subgroup.coe_subtype,
        ChevalleyDatum.coe_rootSubgroupPoints]
      rw [← map_commutatorElement, commutatorElement_chevalleyRootSubgroup_G2_of_long_sum
        D.representation D.lattice D.representation_mem_lattice
        D.isNilpotent_representation_rootGenerator hlong hγ (CommAlgCat.of ℤ R) u v]
    · let c1 : ℤ := DynkinType.G2.structureConstant ht α β / 2
      let c2 : ℤ := c1 * (DynkinType.G2.structureConstant ht α γ / 3)
      let c3 : ℤ := c1 * (DynkinType.G2.structureConstant ht γ β / 3)
      have hc1 : 2 * c1 = DynkinType.G2.structureConstant ht α β := by
        rcases structureConstant_G2_eq_two_or_eq_neg_two hα1 hβ1 hγ1 hγ with h | h <;> simp [c1, h]
      refine ⟨[(l, 2, 1, 3 * c2), (m, 1, 2, -(3 * c3))], fun item hmem ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · dsimp only; exact ⟨by omega, by omega, by omega, by rw [hl, hγ]; module⟩
        · rw [List.mem_singleton.mp hmem]
          dsimp only; exact ⟨by omega, by omega, by omega, by rw [hm, hγ]; module⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one,
          ← mul_assoc]
        have hraw : ⁅D.rootSubgroupPoints α R (ofAdd u), D.rootSubgroupPoints β R (ofAdd v)⁆ =
            D.rootSubgroupPoints γ R (ofAdd ((c1 : R) * (2 * u * v))) *
            D.rootSubgroupPoints l R (ofAdd ((c2 : R) * (3 * u ^ 2 * v))) *
            D.rootSubgroupPoints m R (ofAdd (-(c3 : R) * (3 * u * v ^ 2))) := by
          apply (D.points R).subtype_injective
          simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype,
            ChevalleyDatum.coe_rootSubgroupPoints]
          rw [← map_commutatorElement, ← map_mul, ← map_mul]
          exact congr_arg _ (commutatorElement_chevalleyRootSubgroup_of_g2_short_pair
            D.representation D.lattice D.representation_mem_lattice
            D.isNilpotent_representation_rootGenerator hα1 hβ1 hγ1 hγ hl hm (CommAlgCat.of ℤ R) u v)
        rw [hraw]
        exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
          (rootSubgroupPoints_ofAdd_congr D γ (by rw [← hc1]; push_cast; ring))
          (rootSubgroupPoints_ofAdd_congr D l (by push_cast; ring)))
          (rootSubgroupPoints_ofAdd_congr D m (by push_cast; ring))
    · let c1 : ℤ := DynkinType.G2.structureConstant ht α β
      let c2 : ℤ := c1 * (DynkinType.G2.structureConstant ht α γ / 2)
      let c3 : ℤ := c2 * (DynkinType.G2.structureConstant ht α δ / 3)
      let c4 : ℤ := c2 * c1 * (DynkinType.G2.structureConstant ht δ γ / 3)
      refine ⟨[(δ, 2, 1, c2), (ε, 3, 1, c3), (ζ, 3, 2, 2 * c4)], fun item hmem ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · dsimp only; exact ⟨by omega, by omega, by omega, by rw [hδ, hγ]; module⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · dsimp only; exact ⟨by omega, by omega, by omega, by rw [hε, hδ, hγ]; module⟩
          · rw [List.mem_singleton.mp hmem]
            dsimp only; exact ⟨by omega, by omega, by omega, by rw [hζ, hδ, hγ]; module⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one,
          ← mul_assoc]
        have hraw : ⁅D.rootSubgroupPoints α R (ofAdd u), D.rootSubgroupPoints β R (ofAdd v)⁆ =
            D.rootSubgroupPoints γ R (ofAdd ((c1 : R) * (u * v))) *
            D.rootSubgroupPoints δ R (ofAdd ((c2 : R) * (u ^ 2 * v))) *
            D.rootSubgroupPoints ε R (ofAdd ((c3 : R) * (u ^ 3 * v))) *
            D.rootSubgroupPoints ζ R (ofAdd (((2 * c4 : ℤ) : R) * (u ^ 3 * v ^ 2))) := by
          apply (D.points R).subtype_injective
          simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype,
            ChevalleyDatum.coe_rootSubgroupPoints]
          rw [← map_commutatorElement, ← map_mul, ← map_mul, ← map_mul]
          exact congr_arg _ (commutatorElement_chevalleyRootSubgroup_of_g2_short_long
            D.representation D.lattice D.representation_mem_lattice
            D.isNilpotent_representation_rootGenerator hγ hδ hε hζ (CommAlgCat.of ℤ R) u v)
        rw [hraw]
        exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
          (rootSubgroupPoints_ofAdd_congr D γ (by ring))
          (rootSubgroupPoints_ofAdd_congr D δ (by ring)))
          (rootSubgroupPoints_ofAdd_congr D ε (by ring)))
          (rootSubgroupPoints_ofAdd_congr D ζ (by push_cast; ring))
    · have hγsym : (DynkinType.G2.simplyConnectedRootDatum ht).root γ =
          (DynkinType.G2.simplyConnectedRootDatum ht).root β +
            (DynkinType.G2.simplyConnectedRootDatum ht).root α := hγ.trans (add_comm _ _)
      let c1 : ℤ := DynkinType.G2.structureConstant ht β α
      let c2 : ℤ := c1 * (DynkinType.G2.structureConstant ht β γ / 2)
      let c3 : ℤ := c2 * (DynkinType.G2.structureConstant ht β δ / 3)
      let c4 : ℤ := c2 * c1 * (DynkinType.G2.structureConstant ht δ γ / 3)
      refine ⟨[(δ, 1, 2, -c2), (ε, 1, 3, -c3), (ζ, 2, 3, c4)], fun item hmem ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · dsimp only; exact ⟨by omega, by omega, by omega, by rw [hδ, hγ]; module⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · dsimp only; exact ⟨by omega, by omega, by omega, by rw [hε, hδ, hγ]; module⟩
          · rw [List.mem_singleton.mp hmem]
            dsimp only; exact ⟨by omega, by omega, by omega, by rw [hζ, hδ, hγ]; module⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one,
          ← mul_assoc]
        have hraw : ⁅D.rootSubgroupPoints α R (ofAdd u), D.rootSubgroupPoints β R (ofAdd v)⁆ =
            D.rootSubgroupPoints γ R (ofAdd ((-c1 : R) * (v * u))) *
            D.rootSubgroupPoints δ R (ofAdd ((-c2 : R) * (v ^ 2 * u))) *
            D.rootSubgroupPoints ε R (ofAdd ((-c3 : R) * (v ^ 3 * u))) *
            D.rootSubgroupPoints ζ R (ofAdd ((c4 : R) * (v ^ 3 * u ^ 2))) := by
          apply (D.points R).subtype_injective
          simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype,
            ChevalleyDatum.coe_rootSubgroupPoints]
          rw [← map_commutatorElement, ← map_mul, ← map_mul, ← map_mul]
          exact congr_arg _ (commutatorElement_chevalleyRootSubgroup_of_g2_long_short
            D.representation D.lattice D.representation_mem_lattice
            D.isNilpotent_representation_rootGenerator hγsym hδ hε hζ (CommAlgCat.of ℤ R) v u)
        rw [hraw]
        have hskew : -c1 = DynkinType.G2.structureConstant ht α β := by
          simp [c1, DynkinType.G2.structureConstant_skew (ht := ht) β α]
        exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
          (rootSubgroupPoints_ofAdd_congr D γ (by rw [← hskew]; push_cast; ring))
          (rootSubgroupPoints_ofAdd_congr D δ (by push_cast; ring)))
          (rootSubgroupPoints_ofAdd_congr D ε (by push_cast; ring)))
          (rootSubgroupPoints_ofAdd_congr D ζ (by ring))
  · have : (t.rationalRootSystem ht).IsNotG2 := isNotG2_rationalRootSystem_of_ne_local htG
    have hlin : LinearIndependent ℚ ![(t.rationalRootSystem ht).root α,
        (t.rationalRootSystem ht).root β] := by
      rw [RootPairing.IsReduced.linearIndependent_iff (t.rationalRootSystem ht)]
      refine ⟨hne, fun heq ↦ hzero ?_⟩
      ext k; have hk := congr_fun heq k
      simp only [Pi.neg_apply, t.root_rationalRootSystem ht] at hk
      have hzk : ((scDatum t ht).root α k : ℚ) + ((scDatum t ht).root β k : ℚ) = 0 := by linarith
      exact_mod_cast hzk
    have hnot_comb {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
        (hexcl : ¬ ((m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 2))) :
        m • (scDatum t ht).root α + n • (scDatum t ht).root β ∉
          Set.range (scDatum t ht).root := by
      intro hmem; rw [← root_mem_range_rational_iff_local (t := t) (ht := ht)] at hmem
      exact hexcl ((t.rationalRootSystem ht).coefficients_of_pos_nsmul_add_pos_nsmul_mem hlin hm hn
        (by convert hmem using 1; ext k; simp [t.root_rationalRootSystem ht]))
    have hno3a : 3 • (scDatum t ht).root α + (scDatum t ht).root β ∉
        Set.range (scDatum t ht).root := by
      simpa only [one_smul] using hnot_comb (m := 3) (n := 1) (by omega) (by omega) (by omega)
    have hno3b : (scDatum t ht).root α + 3 • (scDatum t ht).root β ∉
        Set.range (scDatum t ht).root := by
      simpa only [one_smul] using hnot_comb (m := 1) (n := 3) (by omega) (by omega) (by omega)
    have hno23 := hnot_comb (m := 2) (n := 3) (by omega) (by omega) (by omega)
    have hnotboth : ¬ (2 • (scDatum t ht).root α + (scDatum t ht).root β ∈
          Set.range (scDatum t ht).root ∧
        (scDatum t ht).root α + 2 • (scDatum t ht).root β ∈
          Set.range (scDatum t ht).root) := by
      rintro ⟨h1, h2⟩
      rw [← root_mem_range_rational_iff_local (t := t) (ht := ht)] at h1 h2
      exact (t.rationalRootSystem ht).not_double_root_add_and_root_add_double_mem hlin
        ⟨by convert h1 using 1; ext k; simp [t.root_rationalRootSystem ht],
         by convert h2 using 1; ext k; simp [t.root_rationalRootSystem ht]⟩
    by_cases h2a : 2 • (scDatum t ht).root α + (scDatum t ht).root β ∈ Set.range (scDatum t ht).root
    · obtain ⟨δ, hδ⟩ := h2a
      refine ⟨[(δ, 2, 1, t.structureConstant ht α β * t.structureConstant ht α γ / 2)],
        fun item hmem ↦ by
          rw [List.mem_singleton.mp hmem]; dsimp only
          exact ⟨by omega, by omega, by omega, by simpa using hδ⟩, ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      exact D.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add hγ hδ hno3a
        (fun h ↦ hnotboth ⟨⟨δ, hδ⟩, h⟩) R u v
    · by_cases h2b : (scDatum t ht).root α + 2 • (scDatum t ht).root β ∈
          Set.range (scDatum t ht).root
      · obtain ⟨δ, hδ⟩ := h2b
        refine ⟨[(δ, 1, 2, -(t.structureConstant ht β α * t.structureConstant ht β γ / 2))],
          fun item hmem ↦ by
            rw [List.mem_singleton.mp hmem]; dsimp only
            exact ⟨by omega, by omega, by omega, by simpa using hδ⟩, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
        rw [← commutatorElement_inv, D.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add
          (hγ.trans (add_comm _ _)) (hδ.trans (add_comm _ _)) (by simpa [add_comm] using hno3b)
          (by simpa [add_comm] using h2a) R v u, mul_inv_rev, ← MonoidHom.map_inv,
          ← MonoidHom.map_inv, ← ofAdd_neg, ← ofAdd_neg]
        have hδγ_notmem : (scDatum t ht).root δ + (scDatum t ht).root γ ∉
            Set.range (scDatum t ht).root := by
          rwa [show (scDatum t ht).root δ + (scDatum t ht).root γ =
            2 • (scDatum t ht).root α + 3 • (scDatum t ht).root β by rw [hδ, hγ]; module]
        have hδγ_ne0 : (scDatum t ht).root δ + (scDatum t ht).root γ ≠ 0 := by
          intro hz
          have heq : (2 : ℤ) • (scDatum t ht).root α + (3 : ℤ) • (scDatum t ht).root β = 0 := by
            rw [hδ, hγ] at hz; linear_combination hz
          have := (LinearIndependent.pair_iff.mp hlin_int) 2 3 heq
          omega
        rw [(D.commute_rootSubgroup hδγ_notmem hδγ_ne0 R _ _).eq]
        exact congr_arg₂ (· * ·)
          (rootSubgroupPoints_ofAdd_congr D γ
            (by rw [t.structureConstant_skew (ht := ht) β α]; push_cast; ring))
          (rootSubgroupPoints_ofAdd_congr D δ (by push_cast; ring))
      · refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
        simp only [List.map_nil, List.prod_nil, mul_one]
        exact D.commutatorElement_rootSubgroup_of_root_eq_add hγ h2a h2b R u v

/-- All-type single-pair Chevalley commutator decomposition for `datumSignedRootSubgroup` in an
arbitrary Chevalley datum `D`: whenever `root γ = root α + root β`, $[x_\alpha(u), \,_1 x_\beta(v)]$
equals $x_\gamma(N_{\alpha,\beta}^\eta u v)$ times higher Chevalley factors at $m\alpha + n\beta$
($m, n \ge 1$, $m + n \ge 3$). -/
theorem iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht)
    {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β)
    {R : Type*} [CommRing R] (u v : R) :
    ∃ terms : List (Fin t.numRoots × ℕ × ℕ × ℤ),
      (∀ item ∈ terms,
        1 ≤ item.2.1 ∧ 1 ≤ item.2.2.1 ∧ 3 ≤ item.2.1 + item.2.2.1 ∧
        (scDatum t ht).root item.1 =
          item.2.1 • (scDatum t ht).root α + item.2.2.1 • (scDatum t ht).root β) ∧
      iteratedCommutator (datumSignedRootSubgroup D η α u)
          (datumSignedRootSubgroup D η β v) 1 =
        datumSignedRootSubgroup D η γ ((signedStructureConstant η α β : R) * (u * v)) *
          (terms.map fun item ↦
            D.rootSubgroupPoints item.1 R
              (ofAdd ((item.2.2.2 : R) *
                (((-((η.sign α : ℤ) : R) * u) ^ item.2.1) *
                  ((-((η.sign β : ℤ) : R) * v) ^ item.2.2.1))))).prod := by
  let u' : R := -((η.sign α : ℤ) : R) * u
  let v' : R := -((η.sign β : ℤ) : R) * v
  obtain ⟨terms, hprops, hterms⟩ :=
    commutatorElement_rootSubgroupPoints_eq_mul_higherTerms D hγ u' v'
  refine ⟨terms, hprops, ?_⟩
  rw [iteratedCommutator_one_eq_kpCommLocal, kpCommLocal_eq_commutatorElement_inv]
  have hinv_α : (datumSignedRootSubgroup D η α u)⁻¹ = D.rootSubgroupPoints α R (ofAdd u') := by
    rw [← datumSignedRootSubgroup_neg, datumSignedRootSubgroup]
    exact rootSubgroupPoints_ofAdd_congr D α (by dsimp only [u']; ring)
  have hinv_β : (datumSignedRootSubgroup D η β v)⁻¹ = D.rootSubgroupPoints β R (ofAdd v') := by
    rw [← datumSignedRootSubgroup_neg, datumSignedRootSubgroup]
    exact rootSubgroupPoints_ofAdd_congr D β (by dsimp only [v']; ring)
  rw [hinv_α, hinv_β, hterms]
  congr 1
  rw [datumSignedRootSubgroup, signedStructureConstant_of_root_eq_add η hγ]
  refine rootSubgroupPoints_ofAdd_congr D γ ?_
  have hsγ : ((η.sign γ : ℤ) : R) * ((η.sign γ : ℤ) : R) = 1 := units_int_cast_mul_self (η.sign γ)
  dsimp only [u', v']; push_cast
  linear_combination -(t.structureConstant ht α β : R) * ((η.sign α : ℤ) : R) *
    ((η.sign β : ℤ) : R) * u * v * hsγ

/-- Simply connected specialization of
`iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add`. -/
theorem iteratedCommutator_one_signedRootSubgroup_of_root_eq_add
    {t : DynkinType} {ht : t.Valid} (η : ChevalleySignChoice t ht) {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β)
    {R : Type*} [CommRing R] (u v : R) :
    ∃ terms : List (Fin t.numRoots × ℕ × ℕ × ℤ),
      (∀ item ∈ terms,
        1 ≤ item.2.1 ∧ 1 ≤ item.2.2.1 ∧ 3 ≤ item.2.1 + item.2.2.1 ∧
        (scDatum t ht).root item.1 =
          item.2.1 • (scDatum t ht).root α + item.2.2.1 • (scDatum t ht).root β) ∧
      iteratedCommutator (signedRootSubgroup η α u) (signedRootSubgroup η β v) 1 =
        signedRootSubgroup η γ ((signedStructureConstant η α β : R) * (u * v)) *
          (terms.map fun item ↦
            (scChev t ht).rootSubgroupPoints item.1 R
              (ofAdd ((item.2.2.2 : R) *
                (((-((η.sign α : ℤ) : R) * u) ^ item.2.1) *
                  ((-((η.sign β : ℤ) : R) * v) ^ item.2.2.1))))).prod :=
  iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add (scChev t ht) η hγ u v

/-- When `root α + root β` is neither a root nor zero, `datumSignedRootSubgroup D η α u` and
`datumSignedRootSubgroup D η β v` commute (`iteratedCommutator ... 1 = 1`). -/
theorem iteratedCommutator_one_datumSignedRootSubgroup_eq_one_of_add_notMem
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht)
    {α β : Fin t.numRoots}
    (hnotmem : (scDatum t ht).root α + (scDatum t ht).root β ∉ Set.range (scDatum t ht).root)
    (hne0 : (scDatum t ht).root α + (scDatum t ht).root β ≠ 0)
    {R : Type*} [CommRing R] (u v : R) :
    iteratedCommutator (datumSignedRootSubgroup D η α u)
      (datumSignedRootSubgroup D η β v) 1 = 1 :=
  kpCommLocal_eq_one_of_commute (D.commute_rootSubgroup hnotmem hne0 R _ _)

/-- Simply connected specialization of
`iteratedCommutator_one_datumSignedRootSubgroup_eq_one_of_add_notMem`. -/
theorem iteratedCommutator_one_signedRootSubgroup_eq_one_of_add_notMem
    {t : DynkinType} {ht : t.Valid} (η : ChevalleySignChoice t ht) {α β : Fin t.numRoots}
    (hnotmem : (scDatum t ht).root α + (scDatum t ht).root β ∉ Set.range (scDatum t ht).root)
    (hne0 : (scDatum t ht).root α + (scDatum t ht).root β ≠ 0)
    {R : Type*} [CommRing R] (u v : R) :
    iteratedCommutator (signedRootSubgroup η α u) (signedRootSubgroup η β v) 1 = 1 :=
  iteratedCommutator_one_datumSignedRootSubgroup_eq_one_of_add_notMem (scChev t ht) η
    hnotmem hne0 u v

/-! ### 3. Subgroup Congruence Calculus and Positive-Root Expansion (Theorem 6) -/

private def ModSubgroup {G : Type*} [Group G] (N : Subgroup G) (x y : G) : Prop :=
  ∃ n ∈ N, x = y * n

private theorem ModSubgroup.refl {G : Type*} [Group G] {N : Subgroup G} (x : G) :
    ModSubgroup N x x := ⟨1, N.one_mem, (mul_one x).symm⟩

private theorem ModSubgroup.trans {G : Type*} [Group G] {N : Subgroup G} {x y z : G}
    (h₁ : ModSubgroup N x y) (h₂ : ModSubgroup N y z) : ModSubgroup N x z :=
  let ⟨n₁, hn₁, h1⟩ := h₁; let ⟨n₂, hn₂, h2⟩ := h₂
  ⟨n₂ * n₁, N.mul_mem hn₂ hn₁, by rw [h1, h2, mul_assoc]⟩

private theorem ModSubgroup.mul_right_mem {G : Type*} [Group G] {N : Subgroup G}
    (x : G) {n : G} (hn : n ∈ N) : ModSubgroup N (x * n) x := ⟨n, hn, rfl⟩

private theorem ModSubgroup.mul {G : Type*} [Group G] {H N : Subgroup G}
    (hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N) {x₁ y₁ x₂ y₂ : G} (hy₂ : y₂ ∈ H)
    (h₁ : ModSubgroup N x₁ y₁) (h₂ : ModSubgroup N x₂ y₂) : ModSubgroup N (x₁ * x₂) (y₁ * y₂) :=
  let ⟨n₁, hn₁, h1⟩ := h₁; let ⟨n₂, hn₂, h2⟩ := h₂
  ⟨(y₂⁻¹ * n₁ * y₂) * n₂, N.mul_mem (hnorm y₂ hy₂ n₁ hn₁) hn₂, by rw [h1, h2]; group⟩

private theorem ModSubgroup.comm {G : Type*} [Group G] {H N : Subgroup G}
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, kpCommLocal a b ∈ N) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    ModSubgroup N (a * b) (b * a) :=
  ⟨kpCommLocal a b, hcomm a ha b hb, mul_eq_swap_mul_kpCommLocal a b⟩

private theorem ModSubgroup.list_prod_congr {G : Type*} [Group G] {H N : Subgroup G}
    (hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N) {α : Type*} (l : List α) {f g : α → G}
    (hgH : ∀ a ∈ l, g a ∈ H) (hfg : ∀ a ∈ l, ModSubgroup N (f a) (g a)) :
    ModSubgroup N (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact ModSubgroup.refl 1
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ModSubgroup.mul hnorm (H.list_prod_mem fun _ hz ↦ let ⟨b, hb, h⟩ := List.mem_map.mp hz
        h ▸ hgH b (List.mem_cons_of_mem a hb)) (hfg a List.mem_cons_self)
      (ih (fun b hb ↦ hgH b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)))

private theorem ModSubgroup.mul_zip_prod {G : Type*} [Group G] {H N : Subgroup G}
    (hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N) (hcomm : ∀ a ∈ H, ∀ b ∈ H, kpCommLocal a b ∈ N)
    {α : Type*} (l : List α) {f g : α → G}
    (hfH : ∀ a ∈ l, f a ∈ H) (hgH : ∀ a ∈ l, g a ∈ H) :
    ModSubgroup N ((l.map f).prod * (l.map g).prod) (l.map fun a ↦ f a * g a).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one]; exact ModSubgroup.refl 1
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf_as : (as.map f).prod ∈ H := H.list_prod_mem fun _ hz ↦
      let ⟨b, hb, h⟩ := List.mem_map.mp hz; h ▸ hfH b (List.mem_cons_of_mem a hb)
    have hg_as : (as.map g).prod ∈ H := H.list_prod_mem fun _ hz ↦
      let ⟨b, hb, h⟩ := List.mem_map.mp hz; h ▸ hgH b (List.mem_cons_of_mem a hb)
    have hfg_as : (as.map fun b ↦ f b * g b).prod ∈ H := H.list_prod_mem fun _ hz ↦
      let ⟨b, hb, h⟩ := List.mem_map.mp hz
      h ▸ H.mul_mem (hfH b (List.mem_cons_of_mem a hb)) (hgH b (List.mem_cons_of_mem a hb))
    have hstep1 : ModSubgroup N (f a * (as.map f).prod * (g a * (as.map g).prod))
        ((f a * g a) * ((as.map f).prod * (as.map g).prod)) := by
      rw [show f a * (as.map f).prod * (g a * (as.map g).prod) =
          f a * ((as.map f).prod * g a) * (as.map g).prod by group,
        show (f a * g a) * ((as.map f).prod * (as.map g).prod) =
          f a * (g a * (as.map f).prod) * (as.map g).prod by group]
      exact ModSubgroup.mul hnorm hg_as (ModSubgroup.mul hnorm
        (H.mul_mem (hgH a List.mem_cons_self) hf_as) (ModSubgroup.refl (f a))
        (ModSubgroup.comm hcomm hf_as (hgH a List.mem_cons_self))) (ModSubgroup.refl _)
    exact hstep1.trans (ModSubgroup.mul hnorm hfg_as (ModSubgroup.refl (f a * g a))
      (ih (fun b hb ↦ hfH b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hgH b (List.mem_cons_of_mem a hb))))

private theorem ModSubgroup.list_prod_comm {G : Type*} [Group G] {H N : Subgroup G}
    (hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N) (hcomm : ∀ a ∈ H, ∀ b ∈ H, kpCommLocal a b ∈ N)
    {α β : Type*} (la : List α) (lb : List β) {f : α → β → G}
    (hfH : ∀ a ∈ la, ∀ b ∈ lb, f a b ∈ H) :
    ModSubgroup N (la.map fun a ↦ (lb.map fun b ↦ f a b).prod).prod
      (lb.map fun b ↦ (la.map fun a ↦ f a b).prod).prod := by
  induction la with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.prod_eq_one fun _ hx ↦
      let ⟨_, _, h⟩ := List.mem_map.mp hx; h.symm]
    exact ModSubgroup.refl 1
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    have hrest : ∀ b ∈ lb, (as.map fun a' ↦ f a' b).prod ∈ H := fun b hb ↦
      H.list_prod_mem fun _ hw ↦ let ⟨a', ha', h⟩ := List.mem_map.mp hw
        h ▸ hfH a' (List.mem_cons_of_mem a ha') b hb
    refine (ModSubgroup.mul hnorm (H.list_prod_mem fun _ hz ↦
        let ⟨b, hb, h⟩ := List.mem_map.mp hz; h ▸ hrest b hb)
      (ModSubgroup.refl _) (ih fun a' ha' b hb ↦ hfH a' (List.mem_cons_of_mem a ha') b hb)).trans
      (ModSubgroup.mul_zip_prod hnorm hcomm lb (fun b hb ↦ hfH a List.mem_cons_self b hb) hrest)

private theorem list_map_prod_eq_single {M α : Type*} [Monoid M] {l : List α} (hl : l.Nodup)
    {x₀ : α} (hx₀ : x₀ ∈ l) (f : α → M) (hf : ∀ x ∈ l, x ≠ x₀ → f x = 1) :
    (l.map f).prod = f x₀ := by
  induction l with
  | nil => cases hx₀
  | cons a₀ as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hl; simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hx₀_as
    · rw [List.prod_eq_one fun _ hy ↦ let ⟨b, hb, h⟩ := List.mem_map.mp hy
        h ▸ hf b (List.mem_cons_of_mem x₀ hb) (fun h' ↦ ha (h' ▸ hb)), mul_one]
    · rw [hf a₀ List.mem_cons_self (fun h ↦ ha (h ▸ hx₀_as)), one_mul]
      exact ih has hx₀_as (fun b hb hne ↦ hf b (List.mem_cons_of_mem a₀ hb) hne)

private theorem list_map_sum_eq_single {M α : Type*} [AddCommMonoid M] {l : List α} (hl : l.Nodup)
    {x₀ : α} (hx₀ : x₀ ∈ l) (f : α → M) (hf : ∀ x ∈ l, x ≠ x₀ → f x = 0) :
    (l.map f).sum = f x₀ := by
  induction l with
  | nil => cases hx₀
  | cons a₀ as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hl; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hx₀_as
    · rw [List.sum_eq_zero fun _ hy ↦ let ⟨b, hb, h⟩ := List.mem_map.mp hy
        h ▸ hf b (List.mem_cons_of_mem x₀ hb) (fun h' ↦ ha (h' ▸ hb)), add_zero]
    · rw [hf a₀ List.mem_cons_self (fun h ↦ ha (h ▸ hx₀_as)), zero_add]
      exact ih has hx₀_as (fun b hb hne ↦ hf b (List.mem_cons_of_mem a₀ hb) hne)

private theorem list_sum_map_comm {M α β : Type*} [AddCommMonoid M] (la : List α) (lb : List β)
    (f : α → β → M) :
    (la.map fun a ↦ (lb.map fun b ↦ f a b).sum).sum =
      (lb.map fun b ↦ (la.map fun a ↦ f a b).sum).sum := by
  induction la with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]; clear ih
    induction lb with
    | nil => simp | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons, ← ihb]; exact add_add_add_comm _ _ _ _

private noncomputable def atLeastHeightSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] (k : ℤ) : Subgroup (D.points R) :=
  datumHigherHeightRootSubgroup D R (k - 1)

private theorem atLeastHeightSubgroup_succ_eq {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] (k : ℤ) :
    atLeastHeightSubgroup D R (k + 1) = datumHigherHeightRootSubgroup D R k := by
  simp [atLeastHeightSubgroup]

private theorem atLeastHeightSubgroup_antitone {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (R : Type*) [CommRing R] {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    atLeastHeightSubgroup D R k₂ ≤ atLeastHeightSubgroup D R k₁ :=
  datumHigherHeightRootSubgroup_antitone D R (by omega)

private theorem rootSubgroupPoints_mem_atLeastHeightSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) {R : Type*} [CommRing R] {k : ℤ} {r : Fin t.numRoots}
    (hr : k ≤ (scBase t ht).height r) (c : R) :
    D.rootSubgroupPoints r R (ofAdd c) ∈ atLeastHeightSubgroup D R k :=
  Subgroup.subset_closure ⟨r, by omega, c, rfl⟩

private theorem datumSignedRootSubgroup_mem_atLeastHeightSubgroup {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R] {k : ℤ}
    {r : Fin t.numRoots} (hr : k ≤ (scBase t ht).height r) (c : R) :
    datumSignedRootSubgroup D η r c ∈ atLeastHeightSubgroup D R k :=
  rootSubgroupPoints_mem_atLeastHeightSubgroup D hr _

private theorem kpCommLocal_rootSubgroupPoints_mem_atLeastHeightSubgroup
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {R : Type*} [CommRing R]
    {α β : Fin t.numRoots} (hα : 1 ≤ (scBase t ht).height α) (hβ : 1 ≤ (scBase t ht).height β)
    (u v : R) :
    kpCommLocal (D.rootSubgroupPoints α R (ofAdd u)) (D.rootSubgroupPoints β R (ofAdd v)) ∈
      atLeastHeightSubgroup D R ((scBase t ht).height α + (scBase t ht).height β) := by
  by_cases hab : α = β
  · subst hab; rw [kpCommLocal_eq_one_of_commute (show Commute _ _ by
      change _ * _ = _ * _; rw [← MonoidHom.map_mul, ← MonoidHom.map_mul, ← ofAdd_add,
        ← ofAdd_add, add_comm])]; exact Subgroup.one_mem _
  · by_cases hsum : (scDatum t ht).root α + (scDatum t ht).root β ∈ Set.range (scDatum t ht).root
    · obtain ⟨γ, hγ⟩ := hsum
      rw [← datumSignedRootSubgroup_one_choice D, ← datumSignedRootSubgroup_one_choice D]
      obtain ⟨terms, hprops, hterms⟩ :=
        iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add
          D (1 : ChevalleySignChoice t ht) hγ u v
      rw [iteratedCommutator_one_eq_kpCommLocal] at hterms; rw [hterms]
      have hγ_ht := height_add_of_root_eq_add_local hγ
      refine Subgroup.mul_mem _ (datumSignedRootSubgroup_mem_atLeastHeightSubgroup D 1 (by omega) _)
        (Subgroup.list_prod_mem _ fun z hz ↦ ?_)
      obtain ⟨item, hmem, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hm, hn, _, hroot⟩ := hprops item hmem
      have hδ_ht := height_nsmul_add_nsmul_of_root_eq hroot
      exact rootSubgroupPoints_mem_atLeastHeightSubgroup D (by nlinarith) _
    · have hne0 : (scDatum t ht).root α + (scDatum t ht).root β ≠ 0 := by
        intro hz
        have hneg := eq_neg_of_add_eq_zero_left hz
        have hrefl : (scDatum t ht).root ((scDatum t ht).reflectionPerm β β) =
            -(scDatum t ht).root β := by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        have hαht : (scBase t ht).height α = -(scBase t ht).height β := by
          rw [(scDatum t ht).root.injective (hneg.trans hrefl.symm),
            height_reflectionPerm_self_eq_neg]
        omega
      rw [kpCommLocal_eq_one_of_commute (D.commute_rootSubgroup hsum hne0 R u v)]
      exact Subgroup.one_mem _

private theorem subgroup_list_prod_mem_map {G α : Type*} [Group G] {H : Subgroup G}
    {l : List α} {f : α → G} (hf : ∀ a ∈ l, f a ∈ H) : (l.map f).prod ∈ H :=
  H.list_prod_mem fun _ hz ↦ let ⟨a, ha, h⟩ := List.mem_map.mp hz; h ▸ hf a ha

private theorem conj_mem_atLeastHeightSubgroup_of_mem_one
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {R : Type*} [CommRing R]
    {k : ℤ} (hk : 1 ≤ k) {h n : D.points R}
    (hh : h ∈ atLeastHeightSubgroup D R 1) (hn : n ∈ atLeastHeightSubgroup D R k) :
    h⁻¹ * n * h ∈ atLeastHeightSubgroup D R k ∧ h * n * h⁻¹ ∈ atLeastHeightSubgroup D R k := by
  have hgen {β : Fin t.numRoots} (hβ : 1 ≤ (scBase t ht).height β) (v : R) :
      ∀ z ∈ atLeastHeightSubgroup D R k,
        (D.rootSubgroupPoints β R (ofAdd v))⁻¹ * z * D.rootSubgroupPoints β R (ofAdd v) ∈
          atLeastHeightSubgroup D R k := by
    let g := D.rootSubgroupPoints β R (ofAdd v)
    intro z hz; refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hz
    · rintro _ ⟨α, hα_lt, u, rfl⟩; rw [conj_right_eq_mul_kpCommLocal]
      exact Subgroup.mul_mem _ (rootSubgroupPoints_mem_atLeastHeightSubgroup D (by omega) u)
        (atLeastHeightSubgroup_antitone D R (by omega)
          (kpCommLocal_rootSubgroupPoints_mem_atLeastHeightSubgroup D (by omega) hβ u v))
    · intro x y _ _ ihx ihy
      rw [show g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) by group]
      exact Subgroup.mul_mem _ ihx ihy
    · intro x _ ihx
      rw [show g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ by group]; exact Subgroup.inv_mem _ ihx
  refine (Subgroup.closure_induction (p := fun h' _ ↦ ∀ z ∈ atLeastHeightSubgroup D R k,
      h'⁻¹ * z * h' ∈ atLeastHeightSubgroup D R k ∧ h' * z * h'⁻¹ ∈ atLeastHeightSubgroup D R k)
    ?_ (fun z hz ↦ by simp [hz]) ?_ ?_ hh) n hn
  · rintro _ ⟨β, hβ_lt, v, rfl⟩ z hz; refine ⟨hgen (by omega) v z hz, ?_⟩
    have hinv : (D.rootSubgroupPoints β R (ofAdd (-v)))⁻¹ = D.rootSubgroupPoints β R (ofAdd v) := by
      rw [← MonoidHom.map_inv, ← ofAdd_neg, neg_neg]
    rw [← hinv, inv_inv]; exact hgen (by omega) (-v) z hz
  · intro x y _ _ ihx ihy z hz
    exact ⟨by rw [show (x * y)⁻¹ * z * (x * y) = y⁻¹ * (x⁻¹ * z * x) * y by group]
              exact (ihy _ (ihx z hz).1).1,
      by rw [show (x * y) * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹ by group]
         exact (ihx _ (ihy z hz).2).2⟩
  · intro x _ ihx z hz; simpa only [inv_inv] using And.symm (ihx z hz)

private theorem kpCommLocal_mem_atLeastHeightSubgroup_add
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {R : Type*} [CommRing R]
    {k₁ k₂ : ℤ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {x y : D.points R}
    (hx : x ∈ atLeastHeightSubgroup D R k₁) (hy : y ∈ atLeastHeightSubgroup D R k₂) :
    kpCommLocal x y ∈ atLeastHeightSubgroup D R (k₁ + k₂) := by
  have hnr {h z : D.points R} (hh : h ∈ atLeastHeightSubgroup D R 1)
      (hz : z ∈ atLeastHeightSubgroup D R (k₁ + k₂)) :=
    (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega) hh hz).1
  have hnl {h z : D.points R} (hh : h ∈ atLeastHeightSubgroup D R 1)
      (hz : z ∈ atLeastHeightSubgroup D R (k₁ + k₂)) :=
    (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega) hh hz).2
  refine Subgroup.closure_induction
    (p := fun x' _ ↦ ∀ y' ∈ atLeastHeightSubgroup D R k₂,
      kpCommLocal x' y' ∈ atLeastHeightSubgroup D R (k₁ + k₂)) ?_ ?_ ?_ ?_ hx y hy
  · rintro _ ⟨α, hα_lt, u, rfl⟩ y' hy'
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨β, hβ_lt, v, rfl⟩
      exact atLeastHeightSubgroup_antitone D R (by omega)
        (kpCommLocal_rootSubgroupPoints_mem_atLeastHeightSubgroup D (by omega) (by omega) u v)
    · rw [kpCommLocal_one_right]; exact Subgroup.one_mem _
    · intro y₁ y₂ _ hy₂ ih₁ ih₂; rw [kpCommLocal_mul_right_conj]
      exact Subgroup.mul_mem _ ih₂ (hnr (atLeastHeightSubgroup_antitone D R hk₂ hy₂) ih₁)
    · intro y₁ hy₁ ih₁; rw [kpCommLocal_inv_right]
      exact hnl (atLeastHeightSubgroup_antitone D R hk₂ hy₁) (Subgroup.inv_mem _ ih₁)
  · intro _ _; rw [kpCommLocal_one_left]; exact Subgroup.one_mem _
  · intro x₁ x₂ _ hx₂ ih₁ ih₂ y' hy'; rw [kpCommLocal_mul_left]
    exact Subgroup.mul_mem _
      (hnr (atLeastHeightSubgroup_antitone D R hk₁ hx₂) (ih₁ y' hy')) (ih₂ y' hy')
  · intro x₁ hx₁ ih₁ y' hy'; rw [kpCommLocal_inv_left]
    exact hnl (atLeastHeightSubgroup_antitone D R hk₁ hx₁) (Subgroup.inv_mem _ (ih₁ y' hy'))

private theorem kpCommLocal_list_prod_left_mod_atLeast
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {R : Type*} [CommRing R]
    {k : ℤ} (hk : 1 ≤ k) {α : Type*} (l : List α) (f : α → D.points R)
    (hf : ∀ a ∈ l, f a ∈ atLeastHeightSubgroup D R k)
    {A : D.points R} (hA : A ∈ atLeastHeightSubgroup D R 1) :
    ModSubgroup (atLeastHeightSubgroup D R (k + 2))
      (kpCommLocal (l.map f).prod A) (l.map fun a ↦ kpCommLocal (f a) A).prod := by
  have hnorm : ∀ h ∈ atLeastHeightSubgroup D R (k + 1),
      ∀ n ∈ atLeastHeightSubgroup D R (k + 2),
        h⁻¹ * n * h ∈ atLeastHeightSubgroup D R (k + 2) := fun _ hh _ hn ↦
    (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega)
      (atLeastHeightSubgroup_antitone D R (by omega) hh) hn).1
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, kpCommLocal_one_left]; exact ModSubgroup.refl 1
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]; rw [kpCommLocal_mul_left]
    have hrest_k := subgroup_list_prod_mem_map fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    have hcomm_a := kpCommLocal_mem_atLeastHeightSubgroup_add D hk (by omega)
      (hf a List.mem_cons_self) hA
    have hconj_mod : ModSubgroup (atLeastHeightSubgroup D R (k + 2))
        ((as.map f).prod⁻¹ * kpCommLocal (f a) A * (as.map f).prod) (kpCommLocal (f a) A) := by
      rw [conj_right_eq_mul_kpCommLocal]
      exact ModSubgroup.mul_right_mem _ (atLeastHeightSubgroup_antitone D R (by omega)
        (kpCommLocal_mem_atLeastHeightSubgroup_add D (by omega) hk hcomm_a hrest_k))
    exact ModSubgroup.mul hnorm (subgroup_list_prod_mem_map fun b hb ↦
        kpCommLocal_mem_atLeastHeightSubgroup_add D hk (by omega) (hf b (List.mem_cons_of_mem a hb))
          hA)
      hconj_mod (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private theorem kpCommLocal_list_prod_right_mod_atLeast
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {R : Type*} [CommRing R]
    {k : ℤ} (hk : 1 ≤ k) {x : D.points R} (hx : x ∈ atLeastHeightSubgroup D R k)
    {β : Type*} (l : List β) (g : β → D.points R)
    (hg : ∀ b ∈ l, g b ∈ atLeastHeightSubgroup D R 1) :
    ModSubgroup (atLeastHeightSubgroup D R (k + 2))
      (kpCommLocal x (l.map g).prod) (l.map fun b ↦ kpCommLocal x (g b)).prod := by
  have hnorm : ∀ h ∈ atLeastHeightSubgroup D R (k + 1),
      ∀ n ∈ atLeastHeightSubgroup D R (k + 2),
        h⁻¹ * n * h ∈ atLeastHeightSubgroup D R (k + 2) := fun _ hh _ hn ↦
    (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega)
      (atLeastHeightSubgroup_antitone D R (by omega) hh) hn).1
  have hcomm : ∀ a ∈ atLeastHeightSubgroup D R (k + 1),
      ∀ b ∈ atLeastHeightSubgroup D R (k + 1),
        kpCommLocal a b ∈ atLeastHeightSubgroup D R (k + 2) := fun _ ha _ hb ↦
    atLeastHeightSubgroup_antitone D R (by omega)
      (kpCommLocal_mem_atLeastHeightSubgroup_add D (by omega) (by omega) ha hb)
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, kpCommLocal_one_right]; exact ModSubgroup.refl 1
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons]; rw [kpCommLocal_mul_right]
    have hrest_1 := subgroup_list_prod_mem_map fun b' hb' ↦ hg b' (List.mem_cons_of_mem b hb')
    have hxb :=
      kpCommLocal_mem_atLeastHeightSubgroup_add D hk (by omega) hx (hg b List.mem_cons_self)
    have hxbs := kpCommLocal_mem_atLeastHeightSubgroup_add D hk (by omega) hx hrest_1
    have hdouble : kpCommLocal (kpCommLocal x (g b)) (bs.map g).prod ∈
        atLeastHeightSubgroup D R (k + 2) := atLeastHeightSubgroup_antitone D R (by omega)
      (kpCommLocal_mem_atLeastHeightSubgroup_add D (by omega) (by omega) hxb hrest_1)
    exact ((ModSubgroup.mul_right_mem _ hdouble).trans (ModSubgroup.comm hcomm hxbs hxb)).trans
      (ModSubgroup.mul hnorm (subgroup_list_prod_mem_map fun b' hb' ↦
          kpCommLocal_mem_atLeastHeightSubgroup_add D hk (by omega) hx
            (hg b' (List.mem_cons_of_mem b hb')))
        (ModSubgroup.refl _) (ih fun b' hb' ↦ hg b' (List.mem_cons_of_mem b hb')))

/-- **Positive-root iterated commutator formula**: for any commutative ring `R`, valid Dynkin type
`t`, arbitrary Chevalley datum `D : ChevalleyDatum t ht` (representing a Chevalley group
$G_\pi(\Phi, R)$ via `D.points R`), Chevalley-system sign choice `η`, injective family
`s : Fin l → Fin t.numRoots` of positive roots of height `m`, injective enumeration
`r : Fin k → Fin t.numRoots` of a subset `Δ = Finset.univ.image r` of the simple roots,
parameters `params : Fin l → R`, natural number `w`, and duplicate-free list `outList` enumerating
the roots of height `m + w`, the $w$-fold iterated commutator $[B, \,_w A]$ of
$B = x_{s_1}(t_1)\cdots x_{s_l}(t_l)$ with $A = x_{r_1}(1)\cdots x_{r_k}(1)$ factors as
$\prod_{r' \in \text{outList}} x_{r'}\!\left(\sum_{j=1}^l t_j K_{r', s_j}^\Delta\right) \cdot
\mathrm{rem}$ with `rem ∈ datumHigherHeightRootSubgroup D R (m + w)`. -/
theorem iteratedCommutator_pos_eq_mul_higherHeight {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (η : ChevalleySignChoice t ht) {R : Type*} [CommRing R]
    {k l : ℕ} {r : Fin k → Fin t.numRoots} (hr_inj : Function.Injective r)
    (hr_simple : ∀ i, r i ∈ (scBase t ht).support)
    {s : Fin l → Fin t.numRoots} (hs_inj : Function.Injective s)
    (hs_pos : ∀ j, s j ∈ posRoots (scDatum t ht) (scBase t ht))
    {m : ℤ} (hs_ht : ∀ j, (scBase t ht).height (s j) = m)
    (params : Fin l → R) (w : ℕ)
    (outList : List (Fin t.numRoots)) (hout_nodup : outList.Nodup)
    (hout_mem : ∀ r', r' ∈ outList ↔ (scBase t ht).height r' = m + (w : ℤ)) :
    let Δ : Finset (Fin t.numRoots) := Finset.univ.image r
    let A := ((List.finRange k).map fun i ↦ datumSignedRootSubgroup D η (r i) (1 : R)).prod
    let B := ((List.finRange l).map fun j ↦ datumSignedRootSubgroup D η (s j) (params j)).prod
    ∃ rem ∈ datumHigherHeightRootSubgroup D R (m + (w : ℤ)),
      iteratedCommutator B A w =
        (outList.map fun r' ↦
          datumSignedRootSubgroup D η r'
            (∑ j : Fin l, params j * (numberK t ht η Δ r' (s j) : R))).prod * rem := by
  dsimp only
  let Δ : Finset (Fin t.numRoots) := Finset.univ.image r
  have hΔ : Δ ⊆ (scBase t ht).support := fun q hq ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hq; hi ▸ hr_simple i
  let A := ((List.finRange k).map fun i ↦ datumSignedRootSubgroup D η (r i) (1 : R)).prod
  let B := ((List.finRange l).map fun j ↦ datumSignedRootSubgroup D η (s j) (params j)).prod
  by_cases hl : l = 0
  · subst hl
    have hOut : (outList.map fun r' ↦ datumSignedRootSubgroup D η r'
        (∑ j : Fin 0, params j * (numberK t ht η Δ r' (s j) : R))).prod = 1 :=
      List.prod_eq_one fun _ hz ↦ let ⟨_, _, h⟩ := List.mem_map.mp hz; h ▸ by simp
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    change iteratedCommutator B A w = _ * 1
    have hB : B = 1 := by simp [B]
    rw [hB, iteratedCommutator_one_left, hOut, mul_one]
  · have hm : 1 ≤ m := by
      let j₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
      have hge := one_le_height_of_mem_posRoots (scDatum t ht) (scBase t ht) (hs_pos j₀)
      have hj₀ := hs_ht j₀; omega
    have hA_mem : A ∈ atLeastHeightSubgroup D R 1 := subgroup_list_prod_mem_map fun i _ ↦ by
      have := (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hr_simple i)
      exact datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η (by omega) 1
    induction w generalizing outList with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at hout_mem ⊢
      rw [← atLeastHeightSubgroup_succ_eq]
      let H := atLeastHeightSubgroup D R m; let N := atLeastHeightSubgroup D R (m + 1)
      have hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N := fun _ hh _ hn ↦
        (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega)
          (atLeastHeightSubgroup_antitone D R hm hh) hn).1
      have hcomm : ∀ a ∈ H, ∀ b ∈ H, kpCommLocal a b ∈ N := fun _ ha _ hb ↦
        atLeastHeightSubgroup_antitone D R (by omega)
          (kpCommLocal_mem_atLeastHeightSubgroup_add D hm hm ha hb)
      let c₀ : Fin t.numRoots → R := fun r' ↦
        ∑ j : Fin l, params j * (numberK t ht η Δ r' (s j) : R)
      have hc₀_s (j : Fin l) : c₀ (s j) = params j := by
        refine (Finset.sum_eq_single j (fun j' _ hne ↦ ?_) (by simp)).trans (by simp)
        simp [numberK_eq_zero_of_empty η (rootDecompositions_eq_empty_of_height_le_of_ne Δ
          (by have := hs_ht j; have := hs_ht j'; omega) (fun heq ↦ hne (hs_inj heq).symm))]
      let g : Fin l → Fin t.numRoots → D.points R := fun j r' ↦
        if r' = s j then datumSignedRootSubgroup D η r' (c₀ r') else 1
      have hB_eq : B = ((List.finRange l).map fun j ↦ (outList.map fun r' ↦ g j r').prod).prod :=
        congr_arg List.prod (List.map_congr_left fun j _ ↦ ((list_map_prod_eq_single hout_nodup
          ((hout_mem (s j)).mpr (hs_ht j)) (fun r' ↦ g j r') fun r' _ hne ↦ by simp [g, hne]).trans
          (by simp [g, hc₀_s j])).symm)
      have hswap : ModSubgroup N B
          (outList.map fun r' ↦ ((List.finRange l).map fun j ↦ g j r').prod).prod := by
        rw [hB_eq]; refine ModSubgroup.list_prod_comm hnorm hcomm _ _ fun _ _ r' hr' ↦ ?_
        dsimp only [g]; split_ifs
        · exact datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η
            (by have := (hout_mem r').mp hr'; omega) _
        · exact Subgroup.one_mem _
      have hsum_eq : (outList.map fun r' ↦ ((List.finRange l).map fun j ↦ g j r').prod).prod =
          (outList.map fun r' ↦ datumSignedRootSubgroup D η r' (c₀ r')).prod :=
        congr_arg List.prod (List.map_congr_left fun r' hr' ↦ by
          by_cases hex : ∃ j₀, r' = s j₀
          · obtain ⟨j₀, hr'_eq⟩ := hex
            refine (list_map_prod_eq_single (List.nodup_finRange l) (List.mem_finRange j₀)
              (fun j ↦ g j r') fun j _ hne ↦ ?_).trans (by simp [g, hr'_eq])
            simp [g, show r' ≠ s j from fun h ↦ hne (hs_inj (h.symm.trans hr'_eq))]
          · have hex' : ∀ j, r' ≠ s j := fun j h ↦ hex ⟨j, h⟩
            have h1 : ((List.finRange l).map fun j ↦ g j r').prod = 1 := List.prod_eq_one
              fun _ hz ↦ let ⟨j, _, h⟩ := List.mem_map.mp hz; h ▸ by simp [g, hex' j]
            have hc0 : c₀ r' = 0 := Finset.sum_eq_zero fun j _ ↦ by
              simp [numberK_eq_zero_of_empty η (rootDecompositions_eq_empty_of_height_le_of_ne Δ
                (by have := (hout_mem r').mp hr'; have := hs_ht j; omega) (hex' j))]
            rw [h1, hc0, datumSignedRootSubgroup_zero])
      change ∃ rem ∈ N, iteratedCommutator B A 0 = _ * rem
      rw [iteratedCommutator_zero]; rw [hsum_eq] at hswap; exact hswap
    | succ w ih =>
      let kw : ℤ := m + (w : ℤ)
      have hkw : 1 ≤ kw := by omega
      have hcast : m + ((w + 1 : ℕ) : ℤ) = kw + 1 := by push_cast; omega
      let H := atLeastHeightSubgroup D R (kw + 1); let N := atLeastHeightSubgroup D R (kw + 2)
      rw [hcast] at hout_mem ⊢
      rw [show datumHigherHeightRootSubgroup D R (kw + 1) = N by
        rw [← atLeastHeightSubgroup_succ_eq]; congr 1; omega]
      let inList := rootsOfHeightList t ht kw
      obtain ⟨rem_w, hrem_w_mem, hIH⟩ :=
        ih inList (nodup_rootsOfHeightList t ht kw) (fun _ ↦ mem_rootsOfHeightList_iff)
      rw [← atLeastHeightSubgroup_succ_eq] at hrem_w_mem
      let c : Fin t.numRoots → R := fun u ↦ ∑ j : Fin l, params j * (numberK t ht η Δ u (s j) : R)
      let Lw := (inList.map fun u ↦ datumSignedRootSubgroup D η u (c u)).prod
      have hLw_mem : Lw ∈ atLeastHeightSubgroup D R kw := subgroup_list_prod_mem_map fun u hu ↦
        datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η
          (by have := mem_rootsOfHeightList_iff.mp hu; omega) _
      have hnorm : ∀ h ∈ H, ∀ n ∈ N, h⁻¹ * n * h ∈ N := fun _ hh _ hn ↦
        (conj_mem_atLeastHeightSubgroup_of_mem_one D (by omega)
          (atLeastHeightSubgroup_antitone D R (by omega) hh) hn).1
      have hcomm : ∀ a ∈ H, ∀ b ∈ H, kpCommLocal a b ∈ N := fun _ ha _ hb ↦
        atLeastHeightSubgroup_antitone D R (by omega)
          (kpCommLocal_mem_atLeastHeightSubgroup_add D (by omega) (by omega) ha hb)
      have hIH' : iteratedCommutator B A w = Lw * rem_w := hIH
      rw [iteratedCommutator_succ_eq_kpCommLocal]
      change ModSubgroup N (kpCommLocal (iteratedCommutator B A w) A) _; rw [hIH']
      have hremA : kpCommLocal rem_w A ∈ N :=
        atLeastHeightSubgroup_antitone D R (k₁ := kw + 2) (k₂ := (kw + 1) + 1) (by omega)
          (kpCommLocal_mem_atLeastHeightSubgroup_add D (k₁ := kw + 1) (k₂ := 1)
            (by omega) (by omega) hrem_w_mem hA_mem)
      have hLwA : kpCommLocal Lw A ∈ H :=
        kpCommLocal_mem_atLeastHeightSubgroup_add D (k₁ := kw) (k₂ := 1) hkw (by omega)
          hLw_mem hA_mem
      have hstep1 : ModSubgroup N (kpCommLocal (Lw * rem_w) A) (kpCommLocal Lw A) := by
        rw [kpCommLocal_mul_left, conj_right_eq_mul_kpCommLocal, mul_assoc]
        exact ModSubgroup.mul_right_mem _ (N.mul_mem
          (atLeastHeightSubgroup_antitone D R (by omega)
            (kpCommLocal_mem_atLeastHeightSubgroup_add D (by omega) (by omega) hLwA hrem_w_mem))
          hremA)
      have hstep2 : ModSubgroup N (kpCommLocal Lw A)
          (inList.map fun u ↦ kpCommLocal (datumSignedRootSubgroup D η u (c u)) A).prod :=
        kpCommLocal_list_prod_left_mod_atLeast D hkw inList
          (fun u ↦ datumSignedRootSubgroup D η u (c u))
          (fun u hu ↦ datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η
            (by have := mem_rootsOfHeightList_iff.mp hu; omega) _) hA_mem
      have hstep3 : ModSubgroup N
          (inList.map fun u ↦ kpCommLocal (datumSignedRootSubgroup D η u (c u)) A).prod
          (inList.map fun u ↦ ((List.finRange k).map fun i ↦
            kpCommLocal (datumSignedRootSubgroup D η u (c u))
              (datumSignedRootSubgroup D η (r i) (1 : R))).prod).prod := by
        refine ModSubgroup.list_prod_congr hnorm inList
          (fun u hu ↦ subgroup_list_prod_mem_map fun i _ ↦ ?_) (fun u hu ↦ ?_)
        · have := mem_rootsOfHeightList_iff.mp hu
          have := (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hr_simple i)
          exact kpCommLocal_mem_atLeastHeightSubgroup_add D hkw (by omega)
            (datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η (by omega) _)
            (datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η (by omega) _)
        · have := mem_rootsOfHeightList_iff.mp hu
          exact kpCommLocal_list_prod_right_mod_atLeast D hkw
            (datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η (by omega) _)
            (List.finRange k) (fun i ↦ datumSignedRootSubgroup D η (r i) (1 : R)) fun i _ ↦
              have := (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hr_simple i)
              datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η (by omega) _
      let pairCoeff : Fin t.numRoots → Fin k → Fin t.numRoots → R := fun u i r' ↦
        if rootAdd? t ht u (r i) = some r' then c u * (signedStructureConstant η u (r i) : R)
        else 0
      have hout_mem_H {r' : Fin t.numRoots} (hr' : r' ∈ outList) (x : R) :
          datumSignedRootSubgroup D η r' x ∈ H :=
        datumSignedRootSubgroup_mem_atLeastHeightSubgroup D η
          (by have := (hout_mem r').mp hr'; omega) x
      have hsingle (u : Fin t.numRoots) (hu : u ∈ inList) (i : Fin k) :
          ModSubgroup N (kpCommLocal (datumSignedRootSubgroup D η u (c u))
            (datumSignedRootSubgroup D η (r i) (1 : R)))
            (outList.map fun r' ↦ datumSignedRootSubgroup D η r' (pairCoeff u i r')).prod := by
        have hu_ht : (scBase t ht).height u = kw := mem_rootsOfHeightList_iff.mp hu
        have hri_ht := (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hr_simple i)
        cases hadd : rootAdd? t ht u (r i) with
        | none =>
          have hne0 : (scDatum t ht).root u + (scDatum t ht).root (r i) ≠ 0 := by
            intro hz
            have hneg := eq_neg_of_add_eq_zero_left hz
            have hrefl : (scDatum t ht).root ((scDatum t ht).reflectionPerm (r i) (r i)) =
                -(scDatum t ht).root (r i) := by
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            have hueq := (scDatum t ht).root.injective (hneg.trans hrefl.symm)
            have : (scBase t ht).height u = -(scBase t ht).height (r i) := by
              rw [hueq, height_reflectionPerm_self_eq_neg]
            omega
          rw [← iteratedCommutator_one_eq_kpCommLocal,
            iteratedCommutator_one_datumSignedRootSubgroup_eq_one_of_add_notMem D η
              (rootAdd?_eq_none_iff.mp hadd) hne0,
            List.prod_eq_one fun _ hz ↦ by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
              dsimp only [pairCoeff]; rw [hadd]; simp]
          exact ModSubgroup.refl 1
        | some γ =>
          have hγ := rootAdd?_eq_some_iff.mp hadd
          have hγ_ht : (scBase t ht).height γ = kw + 1 := by
            rw [height_add_of_root_eq_add_local hγ, hu_ht, hri_ht]
          obtain ⟨terms, hprops, hterms⟩ :=
            iteratedCommutator_one_datumSignedRootSubgroup_of_root_eq_add D η hγ (c u) 1
          rw [iteratedCommutator_one_eq_kpCommLocal] at hterms
          have hprod_eq : (outList.map fun r' ↦
              datumSignedRootSubgroup D η r' (pairCoeff u i r')).prod =
              datumSignedRootSubgroup D η γ
                ((signedStructureConstant η u (r i) : R) * (c u * 1)) :=
            (list_map_prod_eq_single hout_nodup ((hout_mem γ).mpr hγ_ht) _ fun r' _ hne ↦ by
              dsimp only [pairCoeff]; rw [hadd]; simp [hne.symm]).trans (by
                dsimp only [pairCoeff]; rw [hadd]; simp; congr 1; ring)
          rw [hterms, hprod_eq]
          refine ModSubgroup.mul_right_mem _ (subgroup_list_prod_mem_map fun item hmem ↦ ?_)
          obtain ⟨hm_it, hn_it, _, hroot⟩ := hprops item hmem
          have hδ_ht := height_nsmul_add_nsmul_of_root_eq hroot; rw [hu_ht, hri_ht] at hδ_ht
          exact rootSubgroupPoints_mem_atLeastHeightSubgroup D (by nlinarith) _
      have hstep4 : ModSubgroup N
          (inList.map fun u ↦ ((List.finRange k).map fun i ↦
            kpCommLocal (datumSignedRootSubgroup D η u (c u))
              (datumSignedRootSubgroup D η (r i) (1 : R))).prod).prod
          (inList.map fun u ↦ ((List.finRange k).map fun i ↦
            (outList.map fun r' ↦
              datumSignedRootSubgroup D η r' (pairCoeff u i r')).prod).prod).prod :=
        ModSubgroup.list_prod_congr hnorm inList
          (fun _ _ ↦ subgroup_list_prod_mem_map fun _ _ ↦
            subgroup_list_prod_mem_map fun _ hr' ↦ hout_mem_H hr' _)
          (fun u hu ↦ ModSubgroup.list_prod_congr hnorm (List.finRange k)
            (fun _ _ ↦ subgroup_list_prod_mem_map fun _ hr' ↦ hout_mem_H hr' _)
            (fun i _ ↦ hsingle u hu i))
      have hswap_inner (u : Fin t.numRoots) :
          ModSubgroup N ((List.finRange k).map fun i ↦
              (outList.map fun r' ↦ datumSignedRootSubgroup D η r' (pairCoeff u i r')).prod).prod
            (outList.map fun r' ↦ datumSignedRootSubgroup D η r'
              (((List.finRange k).map fun i ↦ pairCoeff u i r').sum)).prod := by
        refine (ModSubgroup.list_prod_comm hnorm hcomm (List.finRange k) outList
          fun _ _ _ hr' ↦ hout_mem_H hr' _).trans ?_
        rw [← congr_arg List.prod (List.map_congr_left (l := outList) fun r' _ ↦
          (datumSignedRootSubgroup_list_sum D η r' (List.finRange k) _).symm)]
        exact ModSubgroup.refl _
      have hstep5 : ModSubgroup N
          (inList.map fun u ↦ ((List.finRange k).map fun i ↦
            (outList.map fun r' ↦
              datumSignedRootSubgroup D η r' (pairCoeff u i r')).prod).prod).prod
          (outList.map fun r' ↦ datumSignedRootSubgroup D η r'
            ((inList.map fun u ↦
              ((List.finRange k).map fun i ↦ pairCoeff u i r').sum).sum)).prod := by
        refine (ModSubgroup.list_prod_congr hnorm inList (fun _ _ ↦ subgroup_list_prod_mem_map
          fun _ hr' ↦ hout_mem_H hr' _) (fun u _ ↦ hswap_inner u)).trans ?_
        refine (ModSubgroup.list_prod_comm hnorm hcomm inList outList
          fun _ _ _ hr' ↦ hout_mem_H hr' _).trans ?_
        rw [← congr_arg List.prod (List.map_congr_left (l := outList) fun r' _ ↦
          (datumSignedRootSubgroup_list_sum D η r' inList _).symm)]
        exact ModSubgroup.refl _
      have hparam_eq (r' : Fin t.numRoots) (hr' : r' ∈ outList) :
          (inList.map fun u ↦ ((List.finRange k).map fun i ↦ pairCoeff u i r').sum).sum =
            ∑ j : Fin l, params j * (numberK t ht η Δ r' (s j) : R) := by
        have hr'_ht : (scBase t ht).height r' = kw + 1 := (hout_mem r').mp hr'
        rw [list_sum_map_comm inList (List.finRange k) (fun u i ↦ pairCoeff u i r'),
          ← Fin.sum_univ_def]
        have hinner (i : Fin k) :
            (inList.map fun u ↦ pairCoeff u i r').sum =
              match rootAdd? t ht r' ((scDatum t ht).reflectionPerm (r i) (r i)) with
              | some u₀ => c u₀ * (signedStructureConstant η u₀ (r i) : R)
              | none => 0 := by
          have hri_ht := (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hr_simple i)
          cases hsub : rootAdd? t ht r' ((scDatum t ht).reflectionPerm (r i) (r i)) with
          | none =>
            refine List.sum_eq_zero fun _ hz ↦ let ⟨u, _, h⟩ := List.mem_map.mp hz; h ▸ by
              dsimp only [pairCoeff]; split_ifs with hadd
              · cases (rootAdd?_sub_eq_some_iff.mpr
                  ((rootAdd?_eq_some_iff.mp hadd).trans (add_comm _ _))).symm.trans hsub
              · rfl
          | some u₀ =>
            have hroot_u₀ := (rootAdd?_sub_eq_some_iff.mp hsub).trans (add_comm _ _)
            have hu₀_ht : (scBase t ht).height u₀ = kw := by
              have := height_add_of_root_eq_add_local hroot_u₀; omega
            refine (list_map_sum_eq_single (nodup_rootsOfHeightList t ht kw)
              (mem_rootsOfHeightList_iff.mpr hu₀_ht) (fun u ↦ pairCoeff u i r') fun u _ hne ↦ by
                dsimp only [pairCoeff]; split_ifs with hadd
                · exact absurd ((scDatum t ht).root.injective (add_right_cancel
                    ((rootAdd?_eq_some_iff.mp hadd).symm.trans hroot_u₀))) hne
                · rfl).trans (by simp [pairCoeff, hroot_u₀])
        simp_rw [hinner]
        let stepFn : Fin t.numRoots → R := fun q ↦
          match rootAdd? t ht r' ((scDatum t ht).reflectionPerm q q) with
          | some u₀ => c u₀ * (signedStructureConstant η u₀ q : R)
          | none => 0
        change ∑ i ∈ Finset.univ, stepFn (r i) = _
        rw [← Finset.sum_image (f := stepFn) (fun i _ i' _ hi ↦ hr_inj hi)]
        change ∑ q ∈ Δ, stepFn q = _
        have hstep_expand (q : Fin t.numRoots) :
            stepFn q = ∑ j : Fin l, params j *
              ((match rootAdd? t ht r' ((scDatum t ht).reflectionPerm q q) with
                | some u₀ => numberK t ht η Δ u₀ (s j) * signedStructureConstant η u₀ q
                | none => 0 : ℤ) : R) := by
          dsimp only [stepFn, c]
          cases rootAdd? t ht r' ((scDatum t ht).reflectionPerm q q) with
          | none => simp
          | some u₀ =>
            dsimp only; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        simp_rw [hstep_expand]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
        have hne_r's : r' ≠ s j := fun heq ↦ by have hsj := hs_ht j; rw [heq] at hr'_ht; omega
        rw [numberK_eq_sum_last_step η hΔ hne_r's, Int.cast_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          cases rootAdd? t ht r' ((scDatum t ht).reflectionPerm q q) <;> rfl
      rw [← congr_arg List.prod (List.map_congr_left fun r' hr' ↦
        congr_arg (datumSignedRootSubgroup D η r') (hparam_eq r' hr'))]
      exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans hstep5

end Papers.arxiv_2312_03439
