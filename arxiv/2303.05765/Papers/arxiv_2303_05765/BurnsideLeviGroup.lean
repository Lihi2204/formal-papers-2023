module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Abelian Duality Helpers and the Exponent-3 Burnside–Levi Cover Group

This module develops two foundational group-theoretic components under standard Lean axioms for
the study of subgroup theorems of Bogomolov-type invariants in `arXiv:2303.05765`:

1. **Finite abelian quotient-to-subgroup embedding and Sylow power helpers**: Using character
   duality over `AlgebraicClosure ℚ`, every surjective homomorphism out of a finite commutative
   group `A` has domain-embedded image (`exists_subgroup_mulEquiv_of_surjective`). We also isolate
   the `n`-th power subgroup `powSubgroup A n`, the subgroup `coprimeOrderSubgroup A n` of elements
   whose order is coprime to `n`, the inclusion `coprimeOrderSubgroup A n ≤ powSubgroup A n`,
   uniqueness of Sylow subgroups in commutative groups, and Sylow projections on finite direct
   products of coprime order.
2. **Explicit class-3 exponent-3 Burnside–Levi cover group (`WitnessCoverGroup`)**: We construct a
   concrete 17-coordinate group of order $3^{17}$ and exponent $3$ over `ZMod 3` on five generators
   `witnessGen 0, …, witnessGen 4` using the Burnside–Levi cubic 2-cocycle. Both Mathlib's
   commutator `⁅⁅a, b⁆, d⁆` and the paper-convention commutator `pcomm (pcomm a b) d` evaluate in
   the third lower central subgroup `witnessGamma3Subgroup` to $3 \times 3$ determinants `det3` of
   abelianized coordinate vectors `xVec`. From this determinant representation we establish the
   2-Engel identity, nilpotency class $3$ (`γ₄ = ⊥`), the vanishing of six generator commutator
   triples, the exact identification of `(⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 2` as
   `witnessGamma3Subgroup` of order $81$, and a central subgroup `witnessKernel` of order $3$ with
   non-abelian quotient such that the Sylvester–Plücker relation forces every single 3-fold
   commutator lying in `witnessKernel` to be trivial.

## Main declarations

* `Papers.«arxiv-2303.05765».exists_subgroup_mulEquiv_of_surjective`: any quotient of a finite
  commutative group embeds up to multiplicative isomorphism as a subgroup.
* `Papers.«arxiv-2303.05765».powSubgroup`, `Papers.«arxiv-2303.05765».coprimeOrderSubgroup`,
  `Papers.«arxiv-2303.05765».coprimeOrderSubgroup_le_powSubgroup`: coprime-order elements in a
  commutative group are `n`-th powers.
* `Papers.«arxiv-2303.05765».sylow_prod_mulEquiv_left_of_coprime_card`: Sylow `p`-subgroups of
  `H₁ × H₂` are isomorphic to `H₁` when `H₁` is a `p`-group and `p` is coprime to `|H₂|`.
* `Papers.«arxiv-2303.05765».WitnessCoverGroup`: the 17-coordinate class-3 exponent-3
  Burnside–Levi group of order $3^{17}$.
* `Papers.«arxiv-2303.05765».witnessGamma3Subgroup`,
  `Papers.«arxiv-2303.05765».witnessGamma3Subgroup_eq_lowerCentralSeries_two`: identification of
  the third lower central subgroup of `WitnessCoverGroup` (order $81$).
* `Papers.«arxiv-2303.05765».witnessKernel`,
  `Papers.«arxiv-2303.05765».pcomm_triple_mem_witnessKernel_eq_one`,
  `Papers.«arxiv-2303.05765».comm_triple_mem_witnessKernel_eq_one`: central subgroup of order $3$
  avoiding all nontrivial single 3-fold commutators via the Sylvester–Plücker relation.

## Source correspondence

Supports the finite abelian duality reductions, Sylow direct-factor reductions, and intended-domain
class-3 $3$-group constructions for `arXiv:2303.05765`.
-/

public section

namespace Papers.arxiv_2303_05765

open scoped commutatorElement

/-! ### Part 1: Finite Abelian Quotient-to-Subgroup Embedding and Sylow Helpers -/

/-- Every homomorphic image of a finite commutative group `A` is multiplicatively isomorphic to a
subgroup of `A`. -/
theorem exists_subgroup_mulEquiv_of_surjective {A Q : Type*} [CommGroup A] [Finite A] [Group Q]
    (φ : A →* Q) (hφ : Function.Surjective φ) :
    ∃ K : Subgroup A, Nonempty (Q ≃* K) := by
  let eQ : Q ≃* A ⧸ φ.ker := (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm
  have : Finite (A ⧸ φ.ker) := Finite.of_surjective _ (QuotientGroup.mk'_surjective φ.ker)
  let e1 : (A ⧸ φ.ker) ≃* ((A ⧸ φ.ker) →* (AlgebraicClosure ℚ)ˣ) :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (A ⧸ φ.ker) (AlgebraicClosure ℚ)).some.symm
  let L : Subgroup (A →* (AlgebraicClosure ℚ)ˣ) :=
    (MonoidHom.domRestrictHom φ.ker (AlgebraicClosure ℚ)ˣ).ker
  let e2 : ((A ⧸ φ.ker) →* (AlgebraicClosure ℚ)ˣ) ≃* L :=
    (MonoidHom.domRestrictHomKerEquiv (AlgebraicClosure ℚ)ˣ φ.ker).symm
  let eA : (A →* (AlgebraicClosure ℚ)ˣ) ≃* A :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A (AlgebraicClosure ℚ)).some
  refine ⟨L.map eA.toMonoidHom, ⟨?_⟩⟩
  exact eQ.trans (e1.trans (e2.trans (L.equivMapOfInjective eA.toMonoidHom eA.injective)))

/-- The subgroup of `n`-th powers `{b ^ n | b : A}` in a commutative group `A`. -/
@[expose]
def powSubgroup (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A :=
  (powMonoidHom n : A →* A).range

/-- Unfolding lemma for `powSubgroup`. -/
theorem powSubgroup_def (A : Type*) [CommGroup A] (n : ℕ) :
    powSubgroup A n = (powMonoidHom n : A →* A).range := by
  rfl

/-- An element belongs to `powSubgroup A n` if and only if it is an `n`-th power in `A`. -/
@[simp, grind =]
theorem mem_powSubgroup_iff {A : Type*} [CommGroup A] {n : ℕ} {a : A} :
    a ∈ powSubgroup A n ↔ ∃ b : A, b ^ n = a := by
  rfl

/-- The subgroup of elements in a commutative group `A` whose order is coprime to `n`. -/
@[expose]
def coprimeOrderSubgroup (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A where
  carrier := {a : A | (orderOf a).Coprime n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    exact Nat.Coprime.coprime_dvd_left (Commute.all a b).orderOf_mul_dvd_mul_orderOf
      (ha.mul_left hb)
  inv_mem' {a} ha := by simpa [orderOf_inv] using ha

/-- Unfolding lemma for the carrier of `coprimeOrderSubgroup`. -/
theorem coprimeOrderSubgroup_def (A : Type*) [CommGroup A] (n : ℕ) :
    (coprimeOrderSubgroup A n : Set A) = {a : A | (orderOf a).Coprime n} := by
  rfl

/-- An element belongs to `coprimeOrderSubgroup A n` iff its order is coprime to `n`. -/
@[simp, grind =]
theorem mem_coprimeOrderSubgroup_iff {A : Type*} [CommGroup A] {n : ℕ} {a : A} :
    a ∈ coprimeOrderSubgroup A n ↔ (orderOf a).Coprime n := by
  rfl

/-- Every element of `A` whose order is coprime to `n` is an `n`-th power in `A`. -/
theorem coprimeOrderSubgroup_le_powSubgroup {A : Type*} [CommGroup A] (n : ℕ) :
    coprimeOrderSubgroup A n ≤ powSubgroup A n := by
  intro a ha
  rw [mem_coprimeOrderSubgroup_iff] at ha
  rw [mem_powSubgroup_iff]
  refine ⟨a ^ (orderOf a).gcdB n, ?_⟩
  have key := congr_arg (a ^ ·) ((orderOf a).gcd_eq_gcd_ab n)
  rw [ha.gcd_eq_one, Nat.cast_one, zpow_one, zpow_add, zpow_mul, zpow_natCast,
    pow_orderOf_eq_one, one_zpow, one_mul, mul_comm (n : ℤ), zpow_mul, zpow_natCast] at key
  exact key.symm

/-- Every Sylow `p`-subgroup of a commutative group is unique, since all subgroups are normal. -/
theorem subsingleton_sylow_of_commGroup {A : Type*} [CommGroup A] (p : ℕ) :
    Subsingleton (Sylow p A) :=
  ⟨fun P Q => Sylow.ext (le_antisymm (P.isPGroup.le_sylow_of_normal Q)
    (Q.isPGroup.le_sylow_of_normal P))⟩

/-- If `p` is coprime to `n`, then any Sylow `p`-subgroup of a commutative group `A` is contained
in `coprimeOrderSubgroup A n`. -/
theorem sylow_le_coprimeOrderSubgroup {A : Type*} [CommGroup A] {p n : ℕ} (P : Sylow p A)
    (hpn : Nat.Coprime p n) :
    (P : Subgroup A) ≤ coprimeOrderSubgroup A n := by
  intro a ha
  rw [mem_coprimeOrderSubgroup_iff]
  obtain ⟨k, hk⟩ := P.isPGroup ⟨a, ha⟩
  have hapow : a ^ p ^ k = 1 := congr_arg Subtype.val hk
  exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hapow) (hpn.pow_left k)

/-- If `p` is coprime to `n`, then any Sylow `p`-subgroup of a commutative group `A` is contained
in the `n`-th power subgroup `powSubgroup A n`. -/
theorem sylow_le_powSubgroup {A : Type*} [CommGroup A] {p n : ℕ} (P : Sylow p A)
    (hpn : Nat.Coprime p n) :
    (P : Subgroup A) ≤ powSubgroup A n :=
  (sylow_le_coprimeOrderSubgroup P hpn).trans (coprimeOrderSubgroup_le_powSubgroup n)

/-- If `H₁` is a finite `p`-group and `H₂` is a finite group whose cardinality is coprime to `p`,
then every Sylow `p`-subgroup of `H₁ × H₂` is multiplicatively isomorphic to `H₁`. -/
theorem sylow_prod_mulEquiv_left_of_coprime_card {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {p : ℕ} [Fact p.Prime] (h₁ : IsPGroup p H₁)
    (h₂ : Nat.Coprime p (Nat.card H₂)) (P : Sylow p (H₁ × H₂)) :
    Nonempty (P ≃* H₁) := by
  let S : Subgroup (H₁ × H₂) := (⊤ : Subgroup H₁).prod (⊥ : Subgroup H₂)
  let eS : S ≃* H₁ :=
    { toFun := fun x => x.1.1
      invFun := fun h => ⟨(h, 1), ⟨Subgroup.mem_top h, Subgroup.mem_bot.mpr rfl⟩⟩
      left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ => by
        have hx₂ : x₂ = 1 := Subgroup.mem_bot.mp hx.2
        subst hx₂
        rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hS_pgroup : IsPGroup p S := by
    rintro ⟨⟨x₁, x₂⟩, hx⟩
    obtain ⟨k, hk⟩ := h₁ x₁
    refine ⟨k, ?_⟩
    have hx₂ : x₂ = 1 := Subgroup.mem_bot.mp hx.2
    ext <;> simp [hk, hx₂]
  have hS_index : S.index = Nat.card H₂ := by
    have hmul : S.index * Nat.card S = Nat.card H₂ * Nat.card H₁ := by
      rw [Subgroup.index_mul_card, Nat.card_prod, mul_comm]
    rw [Nat.card_congr eS.toEquiv] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hnot_dvd : ¬ p ∣ S.index := by
    rw [hS_index]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h₂
  let Q : Sylow p (H₁ × H₂) := hS_pgroup.toSylow hnot_dvd
  have : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (Sylow p (H₁ × H₂)) := P.finite_of_finiteIndex
  exact ⟨(P.equiv Q).trans eS⟩

/-- If `H₁` is a finite `p`-group and `H₂` is a finite `q`-group for distinct primes `p ≠ q`,
then every Sylow `p`-subgroup of `H₁ × H₂` is multiplicatively isomorphic to `H₁`. -/
theorem sylow_prod_mulEquiv_left_of_isPGroup_ne {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (h₁ : IsPGroup p H₁) (h₂ : IsPGroup q H₂) (P : Sylow p (H₁ × H₂)) :
    Nonempty (P ≃* H₁) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h₂
  have hpq : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hne
  have hcop : Nat.Coprime p (Nat.card H₂) := hk ▸ hpq.pow_right k
  exact sylow_prod_mulEquiv_left_of_coprime_card h₁ hcop P

/-- Symmetric variant of `sylow_prod_mulEquiv_left_of_coprime_card` when the right factor is a
finite `p`-group and the left factor has order coprime to `p`. -/
theorem sylow_prod_mulEquiv_right_of_coprime_card {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {p : ℕ} [Fact p.Prime] (h₁ : Nat.Coprime p (Nat.card H₁))
    (h₂ : IsPGroup p H₂) (P : Sylow p (H₁ × H₂)) :
    Nonempty (P ≃* H₂) := by
  let eProd : H₁ × H₂ ≃* H₂ × H₁ := MulEquiv.prodComm
  have hsurj : Function.Surjective eProd.toMonoidHom := eProd.surjective
  let P' : Sylow p (H₂ × H₁) := P.mapSurjective hsurj
  obtain ⟨eP'⟩ := sylow_prod_mulEquiv_left_of_coprime_card h₂ h₁ P'
  have eMap : P ≃* P' := P.equivMapOfInjective eProd.toMonoidHom eProd.injective
  exact ⟨eMap.trans eP'⟩

/-! ### Part 2: Explicit Class-3 Exponent-3 Burnside–Levi Cover Group `WitnessCoverGroup` -/

/-- The 17-coordinate class-3 exponent-3 Burnside–Levi group over `ZMod 3` on five generators,
tracking five abelianized coordinates `x0..x4`, eight weight-2 coordinates `y_{ij}`, and four
weight-3 coordinates `c014, c124, c134, c234`. -/
@[ext]
structure WitnessCoverGroup where
  /-- Generator-0 coordinate in `ZMod 3`. -/
  x0 : ZMod 3
  /-- Generator-1 coordinate in `ZMod 3`. -/
  x1 : ZMod 3
  /-- Generator-2 coordinate in `ZMod 3`. -/
  x2 : ZMod 3
  /-- Generator-3 coordinate in `ZMod 3`. -/
  x3 : ZMod 3
  /-- Generator-4 coordinate in `ZMod 3`. -/
  x4 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(0, 1)`. -/
  y01 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(0, 4)`. -/
  y04 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(1, 2)`. -/
  y12 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(1, 3)`. -/
  y13 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(1, 4)`. -/
  y14 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(2, 3)`. -/
  y23 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(2, 4)`. -/
  y24 : ZMod 3
  /-- Weight-2 coordinate for generator pair `(3, 4)`. -/
  y34 : ZMod 3
  /-- Weight-3 Burnside–Levi coordinate for generator triple `(0, 1, 4)`. -/
  c014 : ZMod 3
  /-- Weight-3 Burnside–Levi coordinate for generator triple `(1, 2, 4)`. -/
  c124 : ZMod 3
  /-- Weight-3 Burnside–Levi coordinate for generator triple `(1, 3, 4)`. -/
  c134 : ZMod 3
  /-- Weight-3 Burnside–Levi coordinate for generator triple `(2, 3, 4)`. -/
  c234 : ZMod 3
  deriving DecidableEq

private lemma three_eq_zero : (3 : ZMod 3) = 0 := rfl

private lemma cStep_assoc (ac bc dc ay12 by12 by13 dy13 by23 dy23
    ax1 bx1 ax2 bx2 bx3 dx3 : ZMod 3) :
    (ac + bc + ay12 * bx3 + ax2 * by13 - ax1 * by23 + ax1 * ax2 * bx3) + dc +
      (ay12 + by12 + ax1 * bx2) * dx3 + (ax2 + bx2) * dy13 - (ax1 + bx1) * dy23 +
      (ax1 + bx1) * (ax2 + bx2) * dx3 =
    ac + (bc + dc + by12 * dx3 + bx2 * dy13 - bx1 * dy23 + bx1 * bx2 * dx3) +
      ay12 * (bx3 + dx3) + ax2 * (by13 + dy13 + bx1 * dx3) -
      ax1 * (by23 + dy23 + bx2 * dx3) + ax1 * ax2 * (bx3 + dx3) := by
  linear_combination ax1 * bx2 * dx3 * three_eq_zero

private lemma xStep_cube_zero (x : ZMod 3) : (x + x) + x = 0 := by
  linear_combination x * three_eq_zero

private lemma yStep_cube_zero (ay ax1 ax2 : ZMod 3) :
    (ay + ay + ax1 * ax2) + ay + (ax1 + ax1) * ax2 = 0 := by
  linear_combination (ay + ax1 * ax2) * three_eq_zero

private lemma cStep_cube_zero (ac ay12 ay13 ay23 ax1 ax2 ax3 : ZMod 3) :
    (ac + ac + ay12 * ax3 + ax2 * ay13 - ax1 * ay23 + ax1 * ax2 * ax3) + ac +
      (ay12 + ay12 + ax1 * ax2) * ax3 + (ax2 + ax2) * ay13 - (ax1 + ax1) * ay23 +
      (ax1 + ax1) * (ax2 + ax2) * ax3 = 0 := by
  linear_combination
    (ac + ay12 * ax3 + ax2 * ay13 - ax1 * ay23 + 2 * ax1 * ax2 * ax3) * three_eq_zero

/-- Identity element of `WitnessCoverGroup`, with all 17 coordinates equal to `0`. -/
instance instOneWitnessCoverGroup : One WitnessCoverGroup where
  one := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Multiplication on `WitnessCoverGroup` defined via the Burnside–Levi polynomial law. -/
instance instMulWitnessCoverGroup : Mul WitnessCoverGroup where
  mul a b :=
    { x0 := a.x0 + b.x0
      x1 := a.x1 + b.x1
      x2 := a.x2 + b.x2
      x3 := a.x3 + b.x3
      x4 := a.x4 + b.x4
      y01 := a.y01 + b.y01 + a.x0 * b.x1
      y04 := a.y04 + b.y04 + a.x0 * b.x4
      y12 := a.y12 + b.y12 + a.x1 * b.x2
      y13 := a.y13 + b.y13 + a.x1 * b.x3
      y14 := a.y14 + b.y14 + a.x1 * b.x4
      y23 := a.y23 + b.y23 + a.x2 * b.x3
      y24 := a.y24 + b.y24 + a.x2 * b.x4
      y34 := a.y34 + b.y34 + a.x3 * b.x4
      c014 := a.c014 + b.c014 + a.y01 * b.x4 + a.x1 * b.y04 - a.x0 * b.y14 + a.x0 * a.x1 * b.x4
      c124 := a.c124 + b.c124 + a.y12 * b.x4 + a.x2 * b.y14 - a.x1 * b.y24 + a.x1 * a.x2 * b.x4
      c134 := a.c134 + b.c134 + a.y13 * b.x4 + a.x3 * b.y14 - a.x1 * b.y34 + a.x1 * a.x3 * b.x4
      c234 := a.c234 + b.c234 + a.y23 * b.x4 + a.x3 * b.y24 - a.x2 * b.y34 + a.x2 * a.x3 * b.x4 }

/-- Group inverse `a⁻¹ := a * a` on `WitnessCoverGroup`, reflecting exponent `3`. -/
instance instInvWitnessCoverGroup : Inv WitnessCoverGroup where
  inv a := a * a

private lemma inv_eq_mul_self (a : WitnessCoverGroup) : a⁻¹ = a * a := rfl

@[simp] private lemma one_x0 : (1 : WitnessCoverGroup).x0 = 0 := rfl
@[simp] private lemma one_x1 : (1 : WitnessCoverGroup).x1 = 0 := rfl
@[simp] private lemma one_x2 : (1 : WitnessCoverGroup).x2 = 0 := rfl
@[simp] private lemma one_x3 : (1 : WitnessCoverGroup).x3 = 0 := rfl
@[simp] private lemma one_x4 : (1 : WitnessCoverGroup).x4 = 0 := rfl
@[simp] private lemma one_y01 : (1 : WitnessCoverGroup).y01 = 0 := rfl
@[simp] private lemma one_y04 : (1 : WitnessCoverGroup).y04 = 0 := rfl
@[simp] private lemma one_y12 : (1 : WitnessCoverGroup).y12 = 0 := rfl
@[simp] private lemma one_y13 : (1 : WitnessCoverGroup).y13 = 0 := rfl
@[simp] private lemma one_y14 : (1 : WitnessCoverGroup).y14 = 0 := rfl
@[simp] private lemma one_y23 : (1 : WitnessCoverGroup).y23 = 0 := rfl
@[simp] private lemma one_y24 : (1 : WitnessCoverGroup).y24 = 0 := rfl
@[simp] private lemma one_y34 : (1 : WitnessCoverGroup).y34 = 0 := rfl
@[simp] private lemma one_c014 : (1 : WitnessCoverGroup).c014 = 0 := rfl
@[simp] private lemma one_c124 : (1 : WitnessCoverGroup).c124 = 0 := rfl
@[simp] private lemma one_c134 : (1 : WitnessCoverGroup).c134 = 0 := rfl
@[simp] private lemma one_c234 : (1 : WitnessCoverGroup).c234 = 0 := rfl

@[simp] private lemma mul_x0 (a b : WitnessCoverGroup) : (a * b).x0 = a.x0 + b.x0 := rfl
@[simp] private lemma mul_x1 (a b : WitnessCoverGroup) : (a * b).x1 = a.x1 + b.x1 := rfl
@[simp] private lemma mul_x2 (a b : WitnessCoverGroup) : (a * b).x2 = a.x2 + b.x2 := rfl
@[simp] private lemma mul_x3 (a b : WitnessCoverGroup) : (a * b).x3 = a.x3 + b.x3 := rfl
@[simp] private lemma mul_x4 (a b : WitnessCoverGroup) : (a * b).x4 = a.x4 + b.x4 := rfl
@[simp] private lemma mul_y01 (a b : WitnessCoverGroup) :
    (a * b).y01 = a.y01 + b.y01 + a.x0 * b.x1 := rfl
@[simp] private lemma mul_y04 (a b : WitnessCoverGroup) :
    (a * b).y04 = a.y04 + b.y04 + a.x0 * b.x4 := rfl
@[simp] private lemma mul_y12 (a b : WitnessCoverGroup) :
    (a * b).y12 = a.y12 + b.y12 + a.x1 * b.x2 := rfl
@[simp] private lemma mul_y13 (a b : WitnessCoverGroup) :
    (a * b).y13 = a.y13 + b.y13 + a.x1 * b.x3 := rfl
@[simp] private lemma mul_y14 (a b : WitnessCoverGroup) :
    (a * b).y14 = a.y14 + b.y14 + a.x1 * b.x4 := rfl
@[simp] private lemma mul_y23 (a b : WitnessCoverGroup) :
    (a * b).y23 = a.y23 + b.y23 + a.x2 * b.x3 := rfl
@[simp] private lemma mul_y24 (a b : WitnessCoverGroup) :
    (a * b).y24 = a.y24 + b.y24 + a.x2 * b.x4 := rfl
@[simp] private lemma mul_y34 (a b : WitnessCoverGroup) :
    (a * b).y34 = a.y34 + b.y34 + a.x3 * b.x4 := rfl
@[simp] private lemma mul_c014 (a b : WitnessCoverGroup) :
    (a * b).c014 = a.c014 + b.c014 + a.y01 * b.x4 + a.x1 * b.y04 - a.x0 * b.y14 +
      a.x0 * a.x1 * b.x4 := rfl
@[simp] private lemma mul_c124 (a b : WitnessCoverGroup) :
    (a * b).c124 = a.c124 + b.c124 + a.y12 * b.x4 + a.x2 * b.y14 - a.x1 * b.y24 +
      a.x1 * a.x2 * b.x4 := rfl
@[simp] private lemma mul_c134 (a b : WitnessCoverGroup) :
    (a * b).c134 = a.c134 + b.c134 + a.y13 * b.x4 + a.x3 * b.y14 - a.x1 * b.y34 +
      a.x1 * a.x3 * b.x4 := rfl
@[simp] private lemma mul_c234 (a b : WitnessCoverGroup) :
    (a * b).c234 = a.c234 + b.c234 + a.y23 * b.x4 + a.x3 * b.y24 - a.x2 * b.y34 +
      a.x2 * a.x3 * b.x4 := rfl

/-- Explicit formula for multiplication in `WitnessCoverGroup` on all 17 coordinates. -/
theorem mul_def (a b : WitnessCoverGroup) :
    a * b =
      { x0 := a.x0 + b.x0
        x1 := a.x1 + b.x1
        x2 := a.x2 + b.x2
        x3 := a.x3 + b.x3
        x4 := a.x4 + b.x4
        y01 := a.y01 + b.y01 + a.x0 * b.x1
        y04 := a.y04 + b.y04 + a.x0 * b.x4
        y12 := a.y12 + b.y12 + a.x1 * b.x2
        y13 := a.y13 + b.y13 + a.x1 * b.x3
        y14 := a.y14 + b.y14 + a.x1 * b.x4
        y23 := a.y23 + b.y23 + a.x2 * b.x3
        y24 := a.y24 + b.y24 + a.x2 * b.x4
        y34 := a.y34 + b.y34 + a.x3 * b.x4
        c014 := a.c014 + b.c014 + a.y01 * b.x4 + a.x1 * b.y04 - a.x0 * b.y14 +
          a.x0 * a.x1 * b.x4
        c124 := a.c124 + b.c124 + a.y12 * b.x4 + a.x2 * b.y14 - a.x1 * b.y24 +
          a.x1 * a.x2 * b.x4
        c134 := a.c134 + b.c134 + a.y13 * b.x4 + a.x3 * b.y14 - a.x1 * b.y34 +
          a.x1 * a.x3 * b.x4
        c234 := a.c234 + b.c234 + a.y23 * b.x4 + a.x3 * b.y24 - a.x2 * b.y34 +
          a.x2 * a.x3 * b.x4 } := by
  rfl

/-- Every element `a` of `WitnessCoverGroup` satisfies `(a * a) * a = 1`. -/
theorem mul_self_mul_self_eq_one (a : WitnessCoverGroup) : a * a * a = 1 := by
  ext
  · exact xStep_cube_zero a.x0
  · exact xStep_cube_zero a.x1
  · exact xStep_cube_zero a.x2
  · exact xStep_cube_zero a.x3
  · exact xStep_cube_zero a.x4
  · exact yStep_cube_zero a.y01 a.x0 a.x1
  · exact yStep_cube_zero a.y04 a.x0 a.x4
  · exact yStep_cube_zero a.y12 a.x1 a.x2
  · exact yStep_cube_zero a.y13 a.x1 a.x3
  · exact yStep_cube_zero a.y14 a.x1 a.x4
  · exact yStep_cube_zero a.y23 a.x2 a.x3
  · exact yStep_cube_zero a.y24 a.x2 a.x4
  · exact yStep_cube_zero a.y34 a.x3 a.x4
  · exact cStep_cube_zero a.c014 a.y01 a.y04 a.y14 a.x0 a.x1 a.x4
  · exact cStep_cube_zero a.c124 a.y12 a.y14 a.y24 a.x1 a.x2 a.x4
  · exact cStep_cube_zero a.c134 a.y13 a.y14 a.y34 a.x1 a.x3 a.x4
  · exact cStep_cube_zero a.c234 a.y23 a.y24 a.y34 a.x2 a.x3 a.x4

/-- Group instance on `WitnessCoverGroup`. -/
instance instGroupWitnessCoverGroup : Group WitnessCoverGroup where
  mul_assoc a b d := by
    ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp [add_assoc]
    · simp [add_assoc]
    · simp [add_assoc]
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · exact cStep_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact cStep_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact cStep_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact cStep_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := mul_self_mul_self_eq_one a

/-- Every element of `WitnessCoverGroup` has order dividing `3`. -/
@[simp, grind =]
theorem pow_three_eq_one (a : WitnessCoverGroup) : a ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  exact mul_self_mul_self_eq_one a

/-- Explicit coordinate bijection between `WitnessCoverGroup` and `Fin 17 → ZMod 3`. -/
def witnessCoverEquivFin17 : WitnessCoverGroup ≃ (Fin 17 → ZMod 3) where
  toFun g :=
    ![g.x0, g.x1, g.x2, g.x3, g.x4,
      g.y01, g.y04, g.y12, g.y13, g.y14, g.y23, g.y24, g.y34,
      g.c014, g.c124, g.c134, g.c234]
  invFun f :=
    ⟨f 0, f 1, f 2, f 3, f 4,
     f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12,
     f 13, f 14, f 15, f 16⟩
  left_inv g := by cases g; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- `Fintype` instance on `WitnessCoverGroup` via `Fin 17 → ZMod 3`. -/
instance instFintypeWitnessCoverGroup : Fintype WitnessCoverGroup :=
  Fintype.ofEquiv (Fin 17 → ZMod 3) witnessCoverEquivFin17.symm

/-- `Finite` instance on `WitnessCoverGroup`. -/
instance instFiniteWitnessCoverGroup : Finite WitnessCoverGroup :=
  Finite.of_fintype WitnessCoverGroup

/-- `WitnessCoverGroup` has cardinality `3 ^ 17`. -/
@[grind =]
theorem card_witnessCoverGroup : Nat.card WitnessCoverGroup = 3 ^ 17 := by
  rw [Nat.card_congr witnessCoverEquivFin17]
  simp

/-- `WitnessCoverGroup` is a `3`-group. -/
theorem isPGroup_witnessCoverGroup : IsPGroup 3 WitnessCoverGroup :=
  fun _ => ⟨1, by simp⟩

/-- The five canonical generators of `WitnessCoverGroup`, having `1` in coordinate `x_m` and `0`
in all remaining 16 coordinates. -/
@[expose]
def witnessGen (m : Fin 5) : WitnessCoverGroup :=
  ⟨if m = 0 then 1 else 0, if m = 1 then 1 else 0, if m = 2 then 1 else 0,
   if m = 3 then 1 else 0, if m = 4 then 1 else 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The abelianized generator-coordinate vector `(g.x0, g.x1, g.x2, g.x3, g.x4)` of an element of
`WitnessCoverGroup`. -/
@[expose]
def xVec (g : WitnessCoverGroup) : Fin 5 → ZMod 3 :=
  ![g.x0, g.x1, g.x2, g.x3, g.x4]

/-- Unfolding lemma for `xVec`. -/
theorem xVec_def (g : WitnessCoverGroup) :
    xVec g = ![g.x0, g.x1, g.x2, g.x3, g.x4] := by
  rfl

/-- Evaluating `xVec` on `witnessGen m` yields the Kronecker delta at `m`. -/
@[simp, grind =]
theorem xVec_witnessGen (m n : Fin 5) :
    xVec (witnessGen m) n = if m = n then 1 else 0 := by
  fin_cases m <;> fin_cases n <;> rfl

/-- The $3 \times 3$ minor of three vectors `a, b, d : Fin 5 → ZMod 3` on columns `i, j, k`. -/
@[expose]
def det3 (a b d : Fin 5 → ZMod 3) (i j k : Fin 5) : ZMod 3 :=
  a i * (b j * d k - b k * d j) - a j * (b i * d k - b k * d i) + a k * (b i * d j - b j * d i)

/-- Unfolding lemma for `det3`. -/
theorem det3_def (a b d : Fin 5 → ZMod 3) (i j k : Fin 5) :
    det3 a b d i j k =
      a i * (b j * d k - b k * d j) - a j * (b i * d k - b k * d i) +
        a k * (b i * d j - b j * d i) := by
  rfl

/-- Paper-convention commutator `pcomm u v = u⁻¹ * v⁻¹ * u * v`. -/
@[expose]
def pcomm {G : Type*} [Group G] (u v : G) : G :=
  u⁻¹ * v⁻¹ * u * v

/-- Unfolding lemma for `pcomm`. -/
theorem pcomm_def {G : Type*} [Group G] (u v : G) :
    pcomm u v = u⁻¹ * v⁻¹ * u * v := by
  rfl

/-- Group homomorphisms preserve `pcomm`. -/
@[simp, grind =]
theorem map_pcomm {G H : Type*} [Group G] [Group H] (f : G →* H) (u v : G) :
    f (pcomm u v) = pcomm (f u) (f v) := by
  simp [pcomm]

/-- Central embedding of four `c`-coordinates into `WitnessCoverGroup` with zero `x` and `y`
coordinates. -/
@[expose]
def mkCentral (c014 c124 c134 c234 : ZMod 3) : WitnessCoverGroup :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, c014, c124, c134, c234⟩

@[simp] private lemma mkCentral_zero : mkCentral 0 0 0 0 = 1 := rfl

private lemma mkCentral_mul (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 3) :
    mkCentral a0 a1 a2 a3 * mkCentral b0 b1 b2 b3 =
      mkCentral (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  ext <;> simp [mkCentral]

private lemma mkCentral_comm (c0 c1 c2 c3 : ZMod 3) (g : WitnessCoverGroup) :
    mkCentral c0 c1 c2 c3 * g = g * mkCentral c0 c1 c2 c3 := by
  ext <;> simp [mkCentral, add_comm]

/-- Every element constructed by `mkCentral` lies in the center of `WitnessCoverGroup`. -/
theorem mkCentral_mem_center (c0 c1 c2 c3 : ZMod 3) :
    mkCentral c0 c1 c2 c3 ∈ Subgroup.center WitnessCoverGroup := by
  rw [Subgroup.mem_center_iff]
  exact fun g => (mkCentral_comm c0 c1 c2 c3 g).symm

/-! #### Commutator coordinate calculations -/

private lemma inv_x_eq_neg (x : ZMod 3) : x + x = -x := by
  linear_combination x * three_eq_zero

private lemma inv_y_eq (ay ax1 ax2 : ZMod 3) :
    ay + ay + ax1 * ax2 = -ay + ax1 * ax2 := by
  linear_combination ay * three_eq_zero

@[simp] private lemma inv_x0 (a : WitnessCoverGroup) : (a⁻¹).x0 = -a.x0 := inv_x_eq_neg a.x0
@[simp] private lemma inv_x1 (a : WitnessCoverGroup) : (a⁻¹).x1 = -a.x1 := inv_x_eq_neg a.x1
@[simp] private lemma inv_x2 (a : WitnessCoverGroup) : (a⁻¹).x2 = -a.x2 := inv_x_eq_neg a.x2
@[simp] private lemma inv_x3 (a : WitnessCoverGroup) : (a⁻¹).x3 = -a.x3 := inv_x_eq_neg a.x3
@[simp] private lemma inv_x4 (a : WitnessCoverGroup) : (a⁻¹).x4 = -a.x4 := inv_x_eq_neg a.x4
@[simp] private lemma inv_y01 (a : WitnessCoverGroup) :
    (a⁻¹).y01 = -a.y01 + a.x0 * a.x1 := inv_y_eq a.y01 a.x0 a.x1
@[simp] private lemma inv_y04 (a : WitnessCoverGroup) :
    (a⁻¹).y04 = -a.y04 + a.x0 * a.x4 := inv_y_eq a.y04 a.x0 a.x4
@[simp] private lemma inv_y12 (a : WitnessCoverGroup) :
    (a⁻¹).y12 = -a.y12 + a.x1 * a.x2 := inv_y_eq a.y12 a.x1 a.x2
@[simp] private lemma inv_y13 (a : WitnessCoverGroup) :
    (a⁻¹).y13 = -a.y13 + a.x1 * a.x3 := inv_y_eq a.y13 a.x1 a.x3
@[simp] private lemma inv_y14 (a : WitnessCoverGroup) :
    (a⁻¹).y14 = -a.y14 + a.x1 * a.x4 := inv_y_eq a.y14 a.x1 a.x4
@[simp] private lemma inv_y23 (a : WitnessCoverGroup) :
    (a⁻¹).y23 = -a.y23 + a.x2 * a.x3 := inv_y_eq a.y23 a.x2 a.x3
@[simp] private lemma inv_y24 (a : WitnessCoverGroup) :
    (a⁻¹).y24 = -a.y24 + a.x2 * a.x4 := inv_y_eq a.y24 a.x2 a.x4
@[simp] private lemma inv_y34 (a : WitnessCoverGroup) :
    (a⁻¹).y34 = -a.y34 + a.x3 * a.x4 := inv_y_eq a.y34 a.x3 a.x4

private lemma pcomm_xy (a b : WitnessCoverGroup) :
    (pcomm a b).x0 = 0 ∧ (pcomm a b).x1 = 0 ∧ (pcomm a b).x2 = 0 ∧
    (pcomm a b).x3 = 0 ∧ (pcomm a b).x4 = 0 ∧
    (pcomm a b).y01 = a.x0 * b.x1 - b.x0 * a.x1 ∧
    (pcomm a b).y04 = a.x0 * b.x4 - b.x0 * a.x4 ∧
    (pcomm a b).y12 = a.x1 * b.x2 - b.x1 * a.x2 ∧
    (pcomm a b).y13 = a.x1 * b.x3 - b.x1 * a.x3 ∧
    (pcomm a b).y14 = a.x1 * b.x4 - b.x1 * a.x4 ∧
    (pcomm a b).y23 = a.x2 * b.x3 - b.x2 * a.x3 ∧
    (pcomm a b).y24 = a.x2 * b.x4 - b.x2 * a.x4 ∧
    (pcomm a b).y34 = a.x3 * b.x4 - b.x3 * a.x4 := by
  simp only [pcomm, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4,
    mul_y01, mul_y04, mul_y12, mul_y13, mul_y14, mul_y23, mul_y24, mul_y34,
    inv_x0, inv_x1, inv_x2, inv_x3, inv_x4,
    inv_y01, inv_y04, inv_y12, inv_y13, inv_y14, inv_y23, inv_y24, inv_y34]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma comm_xy (a b : WitnessCoverGroup) :
    ⁅a, b⁆.x0 = 0 ∧ ⁅a, b⁆.x1 = 0 ∧ ⁅a, b⁆.x2 = 0 ∧
    ⁅a, b⁆.x3 = 0 ∧ ⁅a, b⁆.x4 = 0 ∧
    ⁅a, b⁆.y01 = a.x0 * b.x1 - b.x0 * a.x1 ∧
    ⁅a, b⁆.y04 = a.x0 * b.x4 - b.x0 * a.x4 ∧
    ⁅a, b⁆.y12 = a.x1 * b.x2 - b.x1 * a.x2 ∧
    ⁅a, b⁆.y13 = a.x1 * b.x3 - b.x1 * a.x3 ∧
    ⁅a, b⁆.y14 = a.x1 * b.x4 - b.x1 * a.x4 ∧
    ⁅a, b⁆.y23 = a.x2 * b.x3 - b.x2 * a.x3 ∧
    ⁅a, b⁆.y24 = a.x2 * b.x4 - b.x2 * a.x4 ∧
    ⁅a, b⁆.y34 = a.x3 * b.x4 - b.x3 * a.x4 := by
  simp only [commutatorElement_def, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4,
    mul_y01, mul_y04, mul_y12, mul_y13, mul_y14, mul_y23, mul_y24, mul_y34,
    inv_x0, inv_x1, inv_x2, inv_x3, inv_x4,
    inv_y01, inv_y04, inv_y12, inv_y13, inv_y14, inv_y23, inv_y24, inv_y34]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma mul_eq_mul_mkCentral_of_x_eq_zero (w d : WitnessCoverGroup)
    (hx0 : w.x0 = 0) (hx1 : w.x1 = 0) (hx2 : w.x2 = 0) (hx3 : w.x3 = 0) (hx4 : w.x4 = 0) :
    w * d = d * w *
      mkCentral
        (w.y01 * d.x4 - d.x1 * w.y04 + d.x0 * w.y14)
        (w.y12 * d.x4 - d.x2 * w.y14 + d.x1 * w.y24)
        (w.y13 * d.x4 - d.x3 * w.y14 + d.x1 * w.y34)
        (w.y23 * d.x4 - d.x3 * w.y24 + d.x2 * w.y34) := by
  ext <;> simp [mkCentral, hx0, hx1, hx2, hx3, hx4] <;> ring

private lemma pcomm_of_x_eq_zero (w d : WitnessCoverGroup)
    (hx0 : w.x0 = 0) (hx1 : w.x1 = 0) (hx2 : w.x2 = 0) (hx3 : w.x3 = 0) (hx4 : w.x4 = 0) :
    pcomm w d =
      mkCentral
        (w.y01 * d.x4 - d.x1 * w.y04 + d.x0 * w.y14)
        (w.y12 * d.x4 - d.x2 * w.y14 + d.x1 * w.y24)
        (w.y13 * d.x4 - d.x3 * w.y14 + d.x1 * w.y34)
        (w.y23 * d.x4 - d.x3 * w.y24 + d.x2 * w.y34) := by
  have hwd := mul_eq_mul_mkCentral_of_x_eq_zero w d hx0 hx1 hx2 hx3 hx4
  calc
    pcomm w d = (d * w)⁻¹ * (w * d) := by simp [pcomm, mul_assoc]
    _ = (d * w)⁻¹ * ((d * w) * _) := by rw [hwd]
    _ = _ := inv_mul_cancel_left (d * w) _

private lemma comm_of_x_eq_zero (w d : WitnessCoverGroup)
    (hx0 : w.x0 = 0) (hx1 : w.x1 = 0) (hx2 : w.x2 = 0) (hx3 : w.x3 = 0) (hx4 : w.x4 = 0) :
    ⁅w, d⁆ =
      mkCentral
        (w.y01 * d.x4 - d.x1 * w.y04 + d.x0 * w.y14)
        (w.y12 * d.x4 - d.x2 * w.y14 + d.x1 * w.y24)
        (w.y13 * d.x4 - d.x3 * w.y14 + d.x1 * w.y34)
        (w.y23 * d.x4 - d.x3 * w.y24 + d.x2 * w.y34) := by
  have hwd := mul_eq_mul_mkCentral_of_x_eq_zero w d hx0 hx1 hx2 hx3 hx4
  let z := mkCentral
    (w.y01 * d.x4 - d.x1 * w.y04 + d.x0 * w.y14)
    (w.y12 * d.x4 - d.x2 * w.y14 + d.x1 * w.y24)
    (w.y13 * d.x4 - d.x3 * w.y14 + d.x1 * w.y34)
    (w.y23 * d.x4 - d.x3 * w.y24 + d.x2 * w.y34)
  have hz : d * w * z = z * (d * w) := (mkCentral_comm _ _ _ _ (d * w)).symm
  calc
    ⁅w, d⁆ = (w * d) * (d * w)⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = (d * w * z) * (d * w)⁻¹ := by rw [hwd]
    _ = (z * (d * w)) * (d * w)⁻¹ := by rw [hz]
    _ = z := mul_inv_cancel_right z (d * w)

/-- Exact evaluation of the 3-fold paper commutator `pcomm (pcomm a b) d` in `WitnessCoverGroup`
as central $3 \times 3$ determinants of `xVec a`, `xVec b`, and `xVec d`. -/
theorem pcomm_triple_eq_mkCentral (a b d : WitnessCoverGroup) :
    pcomm (pcomm a b) d =
      mkCentral
        (det3 (xVec a) (xVec b) (xVec d) 0 1 4)
        (det3 (xVec a) (xVec b) (xVec d) 1 2 4)
        (det3 (xVec a) (xVec b) (xVec d) 1 3 4)
        (det3 (xVec a) (xVec b) (xVec d) 2 3 4) := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34⟩ := pcomm_xy a b
  rw [pcomm_of_x_eq_zero (pcomm a b) d hx0 hx1 hx2 hx3 hx4,
    hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34]
  congr 1 <;> simp [det3, xVec] <;> ring

/-- Exact evaluation of the 3-fold commutator `⁅⁅a, b⁆, d⁆` in `WitnessCoverGroup` as central
$3 \times 3$ determinants of `xVec a`, `xVec b`, and `xVec d`. -/
theorem comm_triple_eq_mkCentral (a b d : WitnessCoverGroup) :
    ⁅⁅a, b⁆, d⁆ =
      mkCentral
        (det3 (xVec a) (xVec b) (xVec d) 0 1 4)
        (det3 (xVec a) (xVec b) (xVec d) 1 2 4)
        (det3 (xVec a) (xVec b) (xVec d) 1 3 4)
        (det3 (xVec a) (xVec b) (xVec d) 2 3 4) := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34⟩ := comm_xy a b
  rw [comm_of_x_eq_zero ⁅a, b⁆ d hx0 hx1 hx2 hx3 hx4,
    hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34]
  congr 1 <;> simp [det3, xVec] <;> ring

/-- In `WitnessCoverGroup`, both commutator conventions agree identically on all 3-fold
commutators: `⁅⁅a, b⁆, d⁆ = pcomm (pcomm a b) d`. -/
theorem comm_triple_eq_pcomm_triple (a b d : WitnessCoverGroup) :
    ⁅⁅a, b⁆, d⁆ = pcomm (pcomm a b) d := by
  rw [comm_triple_eq_mkCentral, pcomm_triple_eq_mkCentral]

/-- Coordinate `x0` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_x0 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).x0 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `x1` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_x1 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).x1 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `x2` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_x2 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).x2 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `x3` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_x3 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).x3 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `x4` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_x4 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).x4 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y01` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y01 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y01 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y04` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y04 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y04 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y12` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y12 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y12 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y13` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y13 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y13 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y14` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y14 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y14 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y23` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y23 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y23 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y24` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y24 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y24 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `y34` of `pcomm (pcomm a b) d` vanishes. -/
@[simp, grind =] theorem pcomm_triple_y34 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).y34 = 0 := by rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `c014` of `pcomm (pcomm a b) d` equals `det3 (xVec a) (xVec b) (xVec d) 0 1 4`. -/
@[simp, grind =] theorem pcomm_triple_c014 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).c014 = det3 (xVec a) (xVec b) (xVec d) 0 1 4 := by
  rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `c124` of `pcomm (pcomm a b) d` equals `det3 (xVec a) (xVec b) (xVec d) 1 2 4`. -/
@[simp, grind =] theorem pcomm_triple_c124 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).c124 = det3 (xVec a) (xVec b) (xVec d) 1 2 4 := by
  rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `c134` of `pcomm (pcomm a b) d` equals `det3 (xVec a) (xVec b) (xVec d) 1 3 4`. -/
@[simp, grind =] theorem pcomm_triple_c134 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).c134 = det3 (xVec a) (xVec b) (xVec d) 1 3 4 := by
  rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate `c234` of `pcomm (pcomm a b) d` equals `det3 (xVec a) (xVec b) (xVec d) 2 3 4`. -/
@[simp, grind =] theorem pcomm_triple_c234 (a b d : WitnessCoverGroup) :
    (pcomm (pcomm a b) d).c234 = det3 (xVec a) (xVec b) (xVec d) 2 3 4 := by
  rw [pcomm_triple_eq_mkCentral]; rfl

/-- Coordinate formulas for `⁅⁅a, b⁆, d⁆` on all 17 coordinates of `WitnessCoverGroup`. -/
theorem comm_triple_coords (a b d : WitnessCoverGroup) :
    ⁅⁅a, b⁆, d⁆.x0 = 0 ∧ ⁅⁅a, b⁆, d⁆.x1 = 0 ∧ ⁅⁅a, b⁆, d⁆.x2 = 0 ∧
    ⁅⁅a, b⁆, d⁆.x3 = 0 ∧ ⁅⁅a, b⁆, d⁆.x4 = 0 ∧
    ⁅⁅a, b⁆, d⁆.y01 = 0 ∧ ⁅⁅a, b⁆, d⁆.y04 = 0 ∧ ⁅⁅a, b⁆, d⁆.y12 = 0 ∧
    ⁅⁅a, b⁆, d⁆.y13 = 0 ∧ ⁅⁅a, b⁆, d⁆.y14 = 0 ∧ ⁅⁅a, b⁆, d⁆.y23 = 0 ∧
    ⁅⁅a, b⁆, d⁆.y24 = 0 ∧ ⁅⁅a, b⁆, d⁆.y34 = 0 ∧
    ⁅⁅a, b⁆, d⁆.c014 = det3 (xVec a) (xVec b) (xVec d) 0 1 4 ∧
    ⁅⁅a, b⁆, d⁆.c124 = det3 (xVec a) (xVec b) (xVec d) 1 2 4 ∧
    ⁅⁅a, b⁆, d⁆.c134 = det3 (xVec a) (xVec b) (xVec d) 1 3 4 ∧
    ⁅⁅a, b⁆, d⁆.c234 = det3 (xVec a) (xVec b) (xVec d) 2 3 4 := by
  rw [comm_triple_eq_mkCentral]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! #### 1. The 2-Engel law -/

private lemma det3_self_right (A B : Fin 5 → ZMod 3) (i j k : Fin 5) :
    det3 A B B i j k = 0 := by
  unfold det3; ring

private lemma det3_self_left (A B : Fin 5 → ZMod 3) (i j k : Fin 5) :
    det3 A B A i j k = 0 := by
  unfold det3; ring

/-- `WitnessCoverGroup` satisfies the 2-Engel identity `pcomm (pcomm a b) b = 1`. -/
@[simp, grind =]
theorem pcomm_pcomm_self_right (a b : WitnessCoverGroup) :
    pcomm (pcomm a b) b = 1 := by
  rw [pcomm_triple_eq_mkCentral]
  simp [det3_self_right]

/-- `WitnessCoverGroup` satisfies the 2-Engel identity `⁅⁅a, b⁆, b⁆ = 1`. -/
@[simp, grind =]
theorem comm_comm_self_right (a b : WitnessCoverGroup) :
    ⁅⁅a, b⁆, b⁆ = 1 := by
  rw [comm_triple_eq_pcomm_triple, pcomm_pcomm_self_right]

/-- `WitnessCoverGroup` satisfies `pcomm (pcomm a b) a = 1`. -/
@[simp, grind =]
theorem pcomm_pcomm_self_left (a b : WitnessCoverGroup) :
    pcomm (pcomm a b) a = 1 := by
  rw [pcomm_triple_eq_mkCentral]
  simp [det3_self_left]

/-- `WitnessCoverGroup` satisfies `⁅⁅a, b⁆, a⁆ = 1`. -/
@[simp, grind =]
theorem comm_comm_self_left (a b : WitnessCoverGroup) :
    ⁅⁅a, b⁆, a⁆ = 1 := by
  rw [comm_triple_eq_pcomm_triple, pcomm_pcomm_self_left]

/-! #### 2 & 4. Identification of `γ₃` (`witnessGamma3Subgroup`) and Class 3 (`γ₄ = ⊥`) -/

/-- The weight-3 central subgroup `γ₃` of `WitnessCoverGroup`, consisting of elements whose `x`
and `y` coordinates all vanish. -/
def witnessGamma3Subgroup : Subgroup WitnessCoverGroup where
  carrier := {g |
    g.x0 = 0 ∧ g.x1 = 0 ∧ g.x2 = 0 ∧ g.x3 = 0 ∧ g.x4 = 0 ∧
    g.y01 = 0 ∧ g.y04 = 0 ∧ g.y12 = 0 ∧ g.y13 = 0 ∧
    g.y14 = 0 ∧ g.y23 = 0 ∧ g.y24 = 0 ∧ g.y34 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all
  inv_mem' {a} ha := by
    rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all

/-- Characterization of membership in `witnessGamma3Subgroup`. -/
@[simp, grind =]
theorem mem_witnessGamma3Subgroup_iff {g : WitnessCoverGroup} :
    g ∈ witnessGamma3Subgroup ↔
      g.x0 = 0 ∧ g.x1 = 0 ∧ g.x2 = 0 ∧ g.x3 = 0 ∧ g.x4 = 0 ∧
      g.y01 = 0 ∧ g.y04 = 0 ∧ g.y12 = 0 ∧ g.y13 = 0 ∧
      g.y14 = 0 ∧ g.y23 = 0 ∧ g.y24 = 0 ∧ g.y34 = 0 :=
  Iff.rfl

private lemma eq_mkCentral_of_mem_witnessGamma3Subgroup {g : WitnessCoverGroup}
    (hg : g ∈ witnessGamma3Subgroup) :
    g = mkCentral g.c014 g.c124 g.c134 g.c234 := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  ext <;> simp_all [mkCentral]

/-- `witnessGamma3Subgroup` is contained in the center of `WitnessCoverGroup`. -/
theorem witnessGamma3Subgroup_le_center :
    witnessGamma3Subgroup ≤ Subgroup.center WitnessCoverGroup := by
  intro g hg
  rw [eq_mkCentral_of_mem_witnessGamma3Subgroup hg]
  exact mkCentral_mem_center g.c014 g.c124 g.c134 g.c234

/-- Every 4-fold paper commutator in `WitnessCoverGroup` equals `1`. -/
@[simp, grind =]
theorem pcomm_quadruple_eq_one (a b d e : WitnessCoverGroup) :
    pcomm (pcomm (pcomm a b) d) e = 1 := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, _⟩ := pcomm_xy a b
  rw [pcomm_triple_eq_mkCentral (pcomm a b) d e, xVec_def (pcomm a b), hx0, hx1, hx2, hx3, hx4]
  simp [det3]

/-- Every 4-fold commutator `⁅⁅⁅a, b⁆, d⁆, e⁆` in `WitnessCoverGroup` equals `1`. -/
@[simp, grind =]
theorem comm_quadruple_eq_one (a b d e : WitnessCoverGroup) :
    ⁅⁅⁅a, b⁆, d⁆, e⁆ = 1 := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, _⟩ := comm_xy a b
  rw [comm_triple_eq_mkCentral ⁅a, b⁆ d e, xVec_def ⁅a, b⁆, hx0, hx1, hx2, hx3, hx4]
  simp [det3]

private def witnessGamma2Subgroup : Subgroup WitnessCoverGroup where
  carrier := {g | g.x0 = 0 ∧ g.x1 = 0 ∧ g.x2 = 0 ∧ g.x3 = 0 ∧ g.x4 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨_, _, _, _, _⟩
    rcases hb with ⟨_, _, _, _, _⟩
    simp_all
  inv_mem' {a} ha := by
    rcases ha with ⟨_, _, _, _, _⟩
    simp_all

private lemma lowerCentralSeries_one_le_witnessGamma2Subgroup :
    (⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 1 ≤ witnessGamma2Subgroup := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
  intro a _ b _
  obtain ⟨hx0, hx1, hx2, hx3, hx4, _⟩ := comm_xy a b
  exact ⟨hx0, hx1, hx2, hx3, hx4⟩

private lemma mkCentral_pow_nat (a0 a1 a2 a3 : ZMod 3) :
    ∀ n : ℕ, (mkCentral a0 a1 a2 a3) ^ n = mkCentral (n * a0) (n * a1) (n * a2) (n * a3)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mkCentral_pow_nat a0 a1 a2 a3 n, mkCentral_mul]
    congr 1 <;> push_cast <;> ring

private lemma mkCentral_pow_val (a0 a1 a2 a3 c : ZMod 3) :
    (mkCentral a0 a1 a2 a3) ^ c.val = mkCentral (c * a0) (c * a1) (c * a2) (c * a3) := by
  simpa using mkCentral_pow_nat a0 a1 a2 a3 c.val

private lemma comm_witnessGen_unit :
    ⁅⁅witnessGen 0, witnessGen 1⁆, witnessGen 4⁆ = mkCentral 1 0 0 0 ∧
    ⁅⁅witnessGen 1, witnessGen 2⁆, witnessGen 4⁆ = mkCentral 0 1 0 0 ∧
    ⁅⁅witnessGen 1, witnessGen 3⁆, witnessGen 4⁆ = mkCentral 0 0 1 0 ∧
    ⁅⁅witnessGen 2, witnessGen 3⁆, witnessGen 4⁆ = mkCentral 0 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [comm_triple_eq_mkCentral]; rfl)

/-- Exact identification of the third lower central subgroup `γ₃(WitnessCoverGroup)`:
`witnessGamma3Subgroup = (⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 2`. -/
theorem witnessGamma3Subgroup_eq_lowerCentralSeries_two :
    witnessGamma3Subgroup = (⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 2 := by
  refine le_antisymm ?_ ?_
  · intro g hg
    let L := (⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 2
    have hmem (i j k : Fin 5) : ⁅⁅witnessGen i, witnessGen j⁆, witnessGen k⁆ ∈ L :=
      Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.mem_top _)
    obtain ⟨hu014, hu124, hu134, hu234⟩ := comm_witnessGen_unit
    have h014 : mkCentral g.c014 0 0 0 ∈ L := by
      have hp := L.pow_mem (hmem 0 1 4) g.c014.val
      rwa [hu014, mkCentral_pow_val, mul_one, mul_zero] at hp
    have h124 : mkCentral 0 g.c124 0 0 ∈ L := by
      have hp := L.pow_mem (hmem 1 2 4) g.c124.val
      rwa [hu124, mkCentral_pow_val, mul_one, mul_zero] at hp
    have h134 : mkCentral 0 0 g.c134 0 ∈ L := by
      have hp := L.pow_mem (hmem 1 3 4) g.c134.val
      rwa [hu134, mkCentral_pow_val, mul_one, mul_zero] at hp
    have h234 : mkCentral 0 0 0 g.c234 ∈ L := by
      have hp := L.pow_mem (hmem 2 3 4) g.c234.val
      rwa [hu234, mkCentral_pow_val, mul_one, mul_zero] at hp
    have hprod := L.mul_mem (L.mul_mem (L.mul_mem h014 h124) h134) h234
    rw [mkCentral_mul, mkCentral_mul, mkCentral_mul] at hprod
    have hgeq :
        mkCentral (g.c014 + 0 + 0 + 0) (0 + g.c124 + 0 + 0)
          (0 + 0 + g.c134 + 0) (0 + 0 + 0 + g.c234) = g := by
      simp [← eq_mkCentral_of_mem_witnessGamma3Subgroup hg]
    rwa [hgeq] at hprod
  · rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono
      lowerCentralSeries_one_le_witnessGamma2Subgroup le_rfl).trans ?_
    rw [Subgroup.commutator_le]
    rintro w ⟨hx0, hx1, hx2, hx3, hx4⟩ d _
    rw [comm_of_x_eq_zero w d hx0 hx1 hx2 hx3 hx4]
    simp [mkCentral]

/-- `WitnessCoverGroup` has nilpotency class at most `3`: its fourth lower central subgroup
`(⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 3` is trivial (`⊥`). -/
@[grind =]
theorem lowerCentralSeries_three_witnessCoverGroup :
    (⊤ : Subgroup WitnessCoverGroup).lowerCentralSeries 3 = ⊥ := by
  apply Subgroup.lowerCentralSeries_succ_eq_bot (n := 2)
  rw [← witnessGamma3Subgroup_eq_lowerCentralSeries_two]
  exact witnessGamma3Subgroup_le_center

/-- Multiplicative isomorphism between `witnessGamma3Subgroup` and
`Multiplicative (Fin 4 → ZMod 3)`. -/
def witnessGamma3Equiv : witnessGamma3Subgroup ≃* Multiplicative (Fin 4 → ZMod 3) where
  toFun g := Multiplicative.ofAdd ![g.1.c014, g.1.c124, g.1.c134, g.1.c234]
  invFun v :=
    ⟨mkCentral (Multiplicative.toAdd v 0) (Multiplicative.toAdd v 1)
      (Multiplicative.toAdd v 2) (Multiplicative.toAdd v 3), by simp [mkCentral]⟩
  left_inv g := by
    ext1
    exact (eq_mkCentral_of_mem_witnessGamma3Subgroup g.2).symm
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_mul' a b := by
    have ha := eq_mkCentral_of_mem_witnessGamma3Subgroup a.2
    have hb := eq_mkCentral_of_mem_witnessGamma3Subgroup b.2
    have hab : (a * b).1 = mkCentral (a.1.c014 + b.1.c014) (a.1.c124 + b.1.c124)
        (a.1.c134 + b.1.c134) (a.1.c234 + b.1.c234) := by
      change a.1 * b.1 = _
      conv_lhs => rw [ha, hb]
      exact mkCentral_mul _ _ _ _ _ _ _ _
    ext i
    fin_cases i <;> simp [hab, mkCentral]

/-- `witnessGamma3Subgroup` has cardinality `81` (`= 3 ^ 4`). -/
@[grind =]
theorem card_witnessGamma3Subgroup : Nat.card witnessGamma3Subgroup = 81 := by
  rw [Nat.card_congr witnessGamma3Equiv.toEquiv]
  simp

/-! #### 3. The six killed generator commutator triples -/

/-- Explicit vanishing of the six killed generator triples under `pcomm` and `⁅·, ·⁆`. -/
theorem killed_witnessGen_triples :
    pcomm (pcomm (witnessGen 0) (witnessGen 1)) (witnessGen 2) = 1 ∧
    pcomm (pcomm (witnessGen 0) (witnessGen 1)) (witnessGen 3) = 1 ∧
    pcomm (pcomm (witnessGen 0) (witnessGen 2)) (witnessGen 3) = 1 ∧
    pcomm (pcomm (witnessGen 0) (witnessGen 2)) (witnessGen 4) = 1 ∧
    pcomm (pcomm (witnessGen 0) (witnessGen 3)) (witnessGen 4) = 1 ∧
    pcomm (pcomm (witnessGen 1) (witnessGen 2)) (witnessGen 3) = 1 ∧
    ⁅⁅witnessGen 0, witnessGen 1⁆, witnessGen 2⁆ = 1 ∧
    ⁅⁅witnessGen 0, witnessGen 1⁆, witnessGen 3⁆ = 1 ∧
    ⁅⁅witnessGen 0, witnessGen 2⁆, witnessGen 3⁆ = 1 ∧
    ⁅⁅witnessGen 0, witnessGen 2⁆, witnessGen 4⁆ = 1 ∧
    ⁅⁅witnessGen 0, witnessGen 3⁆, witnessGen 4⁆ = 1 ∧
    ⁅⁅witnessGen 1, witnessGen 2⁆, witnessGen 3⁆ = 1 := by
  simp only [comm_triple_eq_pcomm_triple, pcomm_triple_eq_mkCentral, det3, xVec_witnessGen]
  decide

/-- For each of the six triples `(i, j, k)` in
`{(0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3)}`, the 3-fold paper commutator
`pcomm (pcomm (witnessGen i) (witnessGen j)) (witnessGen k)` equals `1`. -/
theorem pcomm_witnessGen_eq_one_of_killed {i j k : Fin 5}
    (h : (i, j, k) ∈ ({(0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3)} :
      Set (Fin 5 × Fin 5 × Fin 5))) :
    pcomm (pcomm (witnessGen i) (witnessGen j)) (witnessGen k) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := killed_witnessGen_triples
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [h1, h2, h3, h4, h5, h6]

/-- For each of the six triples `(i, j, k)` in
`{(0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3)}`, the 3-fold commutator
`⁅⁅witnessGen i, witnessGen j⁆, witnessGen k⁆` equals `1`. -/
theorem comm_witnessGen_eq_one_of_killed {i j k : Fin 5}
    (h : (i, j, k) ∈ ({(0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3)} :
      Set (Fin 5 × Fin 5 × Fin 5))) :
    ⁅⁅witnessGen i, witnessGen j⁆, witnessGen k⁆ = 1 := by
  rw [comm_triple_eq_pcomm_triple]
  exact pcomm_witnessGen_eq_one_of_killed h

/-! #### 5. Central kernel subgroup `witnessKernel` and Sylvester–Plücker avoidance -/

/-- The central subgroup `witnessKernel` of order `3` inside `witnessGamma3Subgroup`, defined by
`x = 0`, `y = 0`, `c124 = 0`, `c134 = 0`, and `c014 = c234`. -/
def witnessKernel : Subgroup WitnessCoverGroup where
  carrier := {g |
    g.x0 = 0 ∧ g.x1 = 0 ∧ g.x2 = 0 ∧ g.x3 = 0 ∧ g.x4 = 0 ∧
    g.y01 = 0 ∧ g.y04 = 0 ∧ g.y12 = 0 ∧ g.y13 = 0 ∧
    g.y14 = 0 ∧ g.y23 = 0 ∧ g.y24 = 0 ∧ g.y34 = 0 ∧
    g.c124 = 0 ∧ g.c134 = 0 ∧ g.c014 = g.c234}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp_all
  inv_mem' {a} ha := by
    rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [inv_eq_mul_self]
    simp_all

/-- Characterization of membership in `witnessKernel`. -/
@[simp, grind =]
theorem mem_witnessKernel_iff {g : WitnessCoverGroup} :
    g ∈ witnessKernel ↔
      g.x0 = 0 ∧ g.x1 = 0 ∧ g.x2 = 0 ∧ g.x3 = 0 ∧ g.x4 = 0 ∧
      g.y01 = 0 ∧ g.y04 = 0 ∧ g.y12 = 0 ∧ g.y13 = 0 ∧
      g.y14 = 0 ∧ g.y23 = 0 ∧ g.y24 = 0 ∧ g.y34 = 0 ∧
      g.c124 = 0 ∧ g.c134 = 0 ∧ g.c014 = g.c234 :=
  Iff.rfl

/-- `witnessKernel` is contained in `witnessGamma3Subgroup`. -/
theorem witnessKernel_le_witnessGamma3Subgroup :
    witnessKernel ≤ witnessGamma3Subgroup := by
  intro g hg
  rcases hg with ⟨hx0, hx1, hx2, hx3, hx4, hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34, _⟩
  exact ⟨hx0, hx1, hx2, hx3, hx4, hy01, hy04, hy12, hy13, hy14, hy23, hy24, hy34⟩

/-- `witnessKernel` is contained in the center of `WitnessCoverGroup`. -/
theorem witnessKernel_le_center :
    witnessKernel ≤ Subgroup.center WitnessCoverGroup :=
  witnessKernel_le_witnessGamma3Subgroup.trans witnessGamma3Subgroup_le_center

/-- `witnessKernel` is a normal subgroup of `WitnessCoverGroup`. -/
instance instNormalWitnessKernel : witnessKernel.Normal :=
  Subgroup.normal_of_le_center witnessKernel_le_center

private lemma eq_mkCentral_of_mem_witnessKernel {g : WitnessCoverGroup} (hg : g ∈ witnessKernel) :
    g = mkCentral g.c014 0 0 g.c014 := by
  have hg3 := eq_mkCentral_of_mem_witnessGamma3Subgroup (witnessKernel_le_witnessGamma3Subgroup hg)
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc124, hc134, hc014⟩
  rw [hc124, hc134, ← hc014] at hg3
  exact hg3

/-- Multiplicative isomorphism between `witnessKernel` and `Multiplicative (ZMod 3)`. -/
def witnessKernelEquivZMod3 : witnessKernel ≃* Multiplicative (ZMod 3) where
  toFun k := Multiplicative.ofAdd k.1.c014
  invFun t :=
    ⟨mkCentral (Multiplicative.toAdd t) 0 0 (Multiplicative.toAdd t), by simp [mkCentral]⟩
  left_inv k := by
    ext1
    exact (eq_mkCentral_of_mem_witnessKernel k.2).symm
  right_inv _ := rfl
  map_mul' a b := by
    have ha := eq_mkCentral_of_mem_witnessKernel a.2
    have hb := eq_mkCentral_of_mem_witnessKernel b.2
    have hab : (a * b).1 = mkCentral (a.1.c014 + b.1.c014) 0 0 (a.1.c014 + b.1.c014) := by
      change a.1 * b.1 = _
      conv_lhs => rw [ha, hb]
      simpa using mkCentral_mul a.1.c014 0 0 a.1.c014 b.1.c014 0 0 b.1.c014
    simp [hab, mkCentral]

/-- `witnessKernel` has cardinality `3`. -/
@[grind =]
theorem card_witnessKernel : Nat.card witnessKernel = 3 := by
  rw [Nat.card_congr witnessKernelEquivZMod3.toEquiv]
  simp

/-- `witnessKernel` is nontrivial. -/
instance instNontrivialWitnessKernel : Nontrivial witnessKernel :=
  ⟨⟨1, ⟨mkCentral 1 0 0 1, by simp [mkCentral]⟩, fun h => by
    have hc : (1 : WitnessCoverGroup).c014 = (mkCentral 1 0 0 1).c014 :=
      congr_arg (fun x : witnessKernel => x.1.c014) h
    exact zero_ne_one hc⟩⟩

/-- The quotient `WitnessCoverGroup ⧸ witnessKernel` is non-abelian, since `witnessGen 0` and
`witnessGen 1` do not commute modulo `witnessKernel`. -/
theorem not_isMulCommutative_quotient_witnessKernel :
    ¬ IsMulCommutative (WitnessCoverGroup ⧸ witnessKernel) := by
  intro hcomm
  have hle : _root_.commutator WitnessCoverGroup ≤ witnessKernel := by
    simpa only [QuotientGroup.ker_mk'] using
      Group.Abelianization.commutator_le_ker (QuotientGroup.mk' witnessKernel)
  have hmem : ⁅witnessGen 0, witnessGen 1⁆ ∈ witnessKernel :=
    hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hy01_zero : ⁅witnessGen 0, witnessGen 1⁆.y01 = 0 := hmem.2.2.2.2.2.1
  have hy01_one : ⁅witnessGen 0, witnessGen 1⁆.y01 = 1 := by
    simpa [witnessGen] using (comm_xy (witnessGen 0) (witnessGen 1)).2.2.2.2.2.1
  exact one_ne_zero (hy01_one.symm.trans hy01_zero)

/-- The Sylvester–Plücker polynomial relation for $3 \times 3$ minors sharing column `4`. -/
theorem det3_sylvester_plucker (A B D : Fin 5 → ZMod 3) :
    det3 A B D 0 1 4 * det3 A B D 2 3 4 -
      det3 A B D 0 2 4 * det3 A B D 1 3 4 +
      det3 A B D 0 3 4 * det3 A B D 1 2 4 = 0 := by
  unfold det3
  ring

private lemma zmod3_eq_zero_of_mul_self_eq_zero {t : ZMod 3} (h : t * t = 0) : t = 0 := by
  fin_cases t
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **Sylvester–Plücker kernel avoidance** (paper commutator convention): any single 3-fold
commutator `pcomm (pcomm a b) d` belonging to `witnessKernel` is trivial (`= 1`). -/
theorem pcomm_triple_mem_witnessKernel_eq_one (a b d : WitnessCoverGroup)
    (h : pcomm (pcomm a b) d ∈ witnessKernel) :
    pcomm (pcomm a b) d = 1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc124, hc134, hc014⟩
  rw [pcomm_triple_c124] at hc124
  rw [pcomm_triple_c134] at hc134
  rw [pcomm_triple_c014, pcomm_triple_c234] at hc014
  have hsp := det3_sylvester_plucker (xVec a) (xVec b) (xVec d)
  rw [← hc014, hc134, hc124, mul_zero, mul_zero, sub_zero, add_zero] at hsp
  have h014 : det3 (xVec a) (xVec b) (xVec d) 0 1 4 = 0 :=
    zmod3_eq_zero_of_mul_self_eq_zero hsp
  have h234 : det3 (xVec a) (xVec b) (xVec d) 2 3 4 = 0 := hc014.symm.trans h014
  rw [pcomm_triple_eq_mkCentral, h014, hc124, hc134, h234, mkCentral_zero]

/-- **Sylvester–Plücker kernel avoidance** (standard commutator convention): any single 3-fold
commutator `⁅⁅a, b⁆, d⁆` belonging to `witnessKernel` is trivial (`= 1`). -/
theorem comm_triple_mem_witnessKernel_eq_one (a b d : WitnessCoverGroup)
    (h : ⁅⁅a, b⁆, d⁆ ∈ witnessKernel) :
    ⁅⁅a, b⁆, d⁆ = 1 := by
  rw [comm_triple_eq_pcomm_triple] at h ⊢
  exact pcomm_triple_mem_witnessKernel_eq_one a b d h

end Papers.arxiv_2303_05765
