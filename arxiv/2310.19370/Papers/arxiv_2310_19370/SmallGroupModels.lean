module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2310_19370.Defs

/-!
# Semidirect-Product Group Models for Orders 20, 24, and 30

This module defines the canonical semidirect-product group carriers and presentation isomorphisms
for the four finite non-abelian groups defined by explicit presentations in the classification of
connected integral cubic generalized Cayley graphs (`arXiv:2310.19370v1`, Section 4):

1. `Frobenius20` ($F_{5,4} = \langle a, b \mid a^5 = b^4 = 1, b^{-1} a b = a^2 \rangle$), realized
   as `SplitMetacyclicGroup 5 4 3 _`.
2. `MetacyclicU24` ($U_{24} = \langle a, b \mid a^8 = b^3 = 1, a^{-1} b a = b^{-1} \rangle$),
   realized as `SplitMetacyclicGroup 3 8 (-1) _`.
3. `SemidirectV24` ($V_{24} = \langle a, b \mid a^6 = b^4 = 1, b a = a^{-1} b^{-1},
   b^{-1} a = a^{-1} b \rangle$), realized as
   `Multiplicative (ZMod 3) ⋊[v24Action] DihedralGroup 4`.
4. `MetacyclicU30` ($U_{30} = \langle a, b \mid a^{10} = b^3 = 1, a^{-1} b a = b^{-1} \rangle$),
   realized as `SplitMetacyclicGroup 3 10 (-1) _`.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* `Frobenius20`, `frobenius20GenA`, `frobenius20GenB`, `frobenius20_relations`,
  `natCard_frobenius20`, `not_isMulCommutative_frobenius20`.
* `MetacyclicU24`, `u24GenA`, `u24GenB`, `metacyclicU24_relations`, `natCard_metacyclicU24`,
  `not_isMulCommutative_metacyclicU24`.
* `v24Action`, `SemidirectV24`, `v24GenA`, `v24GenB`, `semidirectV24_relations`,
  `natCard_semidirectV24`, `not_isMulCommutative_semidirectV24`.
* `MetacyclicU30`, `u30GenA`, `u30GenB`, `metacyclicU30_relations`, `natCard_metacyclicU30`,
  `not_isMulCommutative_metacyclicU30`.
* `splitMetacyclicMulEquiv`, `semidirectV24MulEquiv`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4, proof of the non-abelian classification theorem (Cases 5–7):

* Case 5 ($|G| = 20$, $F_{5,4}$): `Frobenius20`, `frobenius20_relations`.
* Case 6 ($|G| = 24$, $U_{24}$ and $V_{24}$): `MetacyclicU24`, `metacyclicU24_relations`,
  `SemidirectV24`, `semidirectV24_relations`.
* Case 7 ($|G| = 30$, $U_{30}$): `MetacyclicU30`, `metacyclicU30_relations`.
-/

public section

namespace Papers.arxiv_2310_19370

/-! ### 1. Finite and Decidable Instances on `SemidirectProduct` -/

section SemidirectFintype

/-- Canonical `Equiv` between `N ⋊[φ] G` and `N × G`. -/
def semidirectProdEquiv {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} :
    (N ⋊[φ] G) ≃ N × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `N ⋊[φ] G` via `semidirectProdEquiv`. -/
local instance instFintypeSemidirectProduct {N G : Type*} [Group N] [Group G] [Fintype N]
    [Fintype G] {φ : G →* MulAut N} : Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G) semidirectProdEquiv.symm

/-- Decidable equality on `N ⋊[φ] G` via componentwise equality on `left` and `right`. -/
local instance instDecidableEqSemidirectProduct {N G : Type*} [Group N] [Group G] [DecidableEq N]
    [DecidableEq G] {φ : G →* MulAut N} : DecidableEq (N ⋊[φ] G) :=
  fun x y ↦ decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

end SemidirectFintype

/-! ### 2. Frobenius Group $F_{5,4}$ of Order 20 -/

section Frobenius20

/-- Unit `3 ∈ (ZMod 5)ˣ` of multiplicative order `4` (`3⁻¹ = 2` in `ZMod 5`). -/
@[expose] def frobenius20Unit : (ZMod 5)ˣ :=
  ⟨3, 2, by decide, by decide⟩

/-- Definitional formula for `frobenius20Unit`. -/
theorem frobenius20Unit_def : frobenius20Unit = ⟨3, 2, by decide, by decide⟩ := rfl

/-- The Frobenius group $F_{5,4} = \langle a, b \mid a^5 = b^4 = 1, b^{-1} a b = a^2 \rangle$ of
order `20`, realized as `SplitMetacyclicGroup 5 4 frobenius20Unit _`. -/
abbrev Frobenius20 : Type :=
  SplitMetacyclicGroup 5 4 frobenius20Unit (by decide)

/-- Scoped `Fintype` instance on `Frobenius20` via `semidirectProdEquiv`. -/
scoped instance instFintypeFrobenius20 : Fintype Frobenius20 :=
  Fintype.ofEquiv (Multiplicative (ZMod 5) × Multiplicative (ZMod 4)) semidirectProdEquiv.symm

/-- Scoped `DecidableEq` instance on `Frobenius20` via `SemidirectProduct.ext_iff`. -/
scoped instance instDecidableEqFrobenius20 : DecidableEq Frobenius20 :=
  fun x y ↦ decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

/-- Normal generator `a` of order `5` in `Frobenius20`. -/
def frobenius20GenA : Frobenius20 :=
  SplitMetacyclicGroup.a 5 4 frobenius20Unit (by decide)

/-- Acting generator `b` of order `4` in `Frobenius20`. -/
def frobenius20GenB : Frobenius20 :=
  SplitMetacyclicGroup.s 5 4 frobenius20Unit (by decide)

/-- Presentation relations for `Frobenius20`: `a ^ 5 = 1`, `b ^ 4 = 1`, and
`b⁻¹ * a * b = a ^ 2`. -/
theorem frobenius20_relations :
    frobenius20GenA ^ 5 = 1 ∧ frobenius20GenB ^ 4 = 1 ∧
      frobenius20GenB⁻¹ * frobenius20GenA * frobenius20GenB = frobenius20GenA ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 5)) : Frobenius20) ^ 5 = 1
    rw [← map_pow]
    have h5 : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 5 = 1 := by decide
    rw [h5, map_one]
  · change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) : Frobenius20) ^ 4 = 1
    rw [← map_pow]
    have h4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by decide
    rw [h4, map_one]
  · have hconj := SplitMetacyclicGroup.conj_s_inl 5 4 frobenius20Unit (by decide) 2
    have h32 : (frobenius20Unit : ZMod 5) * 2 = 1 := by decide
    rw [h32] at hconj
    have ha2 : frobenius20GenA ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 5)) := by
      rw [sq, frobenius20GenA, SplitMetacyclicGroup.a_def, ← map_mul, ← ofAdd_add]
      rfl
    rw [ha2]
    change (SplitMetacyclicGroup.s 5 4 frobenius20Unit _)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 5)) *
        SplitMetacyclicGroup.s 5 4 frobenius20Unit _ = _
    rw [← hconj]
    group

/-- `Frobenius20` has cardinality `20`. -/
theorem natCard_frobenius20 : Nat.card Frobenius20 = 20 :=
  SplitMetacyclicGroup.nat_card 5 4 frobenius20Unit (by decide)

/-- `Frobenius20` is non-abelian. -/
theorem not_isMulCommutative_frobenius20 : ¬ IsMulCommutative Frobenius20 := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  decide

end Frobenius20

/-! ### 3. Metacyclic Groups $U_{24}$ (Order 24) and $U_{30}$ (Order 30) -/

section MetacyclicU24AndU30

/-- The metacyclic group $U_{24} = \langle a, b \mid a^8 = b^3 = 1, a^{-1} b a = b^{-1} \rangle$
of order `24`, realized as `SplitMetacyclicGroup 3 8 (-1) _`. -/
abbrev MetacyclicU24 : Type :=
  SplitMetacyclicGroup 3 8 (-1) (by decide)

/-- Scoped `Fintype` instance on `MetacyclicU24` via `semidirectProdEquiv`. -/
scoped instance instFintypeMetacyclicU24 : Fintype MetacyclicU24 :=
  Fintype.ofEquiv (Multiplicative (ZMod 3) × Multiplicative (ZMod 8)) semidirectProdEquiv.symm

/-- Scoped `DecidableEq` instance on `MetacyclicU24` via `SemidirectProduct.ext_iff`. -/
scoped instance instDecidableEqMetacyclicU24 : DecidableEq MetacyclicU24 :=
  fun x y ↦ decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

/-- Acting generator `a` of order `8` in `MetacyclicU24`. -/
def u24GenA : MetacyclicU24 :=
  SplitMetacyclicGroup.s 3 8 (-1) (by decide)

/-- Normal generator `b` of order `3` in `MetacyclicU24`. -/
def u24GenB : MetacyclicU24 :=
  SplitMetacyclicGroup.a 3 8 (-1) (by decide)

/-- Presentation relations for `MetacyclicU24`: `a ^ 8 = 1`, `b ^ 3 = 1`, and
`a⁻¹ * b * a = b⁻¹`. -/
theorem metacyclicU24_relations :
    u24GenA ^ 8 = 1 ∧ u24GenB ^ 3 = 1 ∧ u24GenA⁻¹ * u24GenB * u24GenA = u24GenB⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 8)) : MetacyclicU24) ^ 8 = 1
    rw [← map_pow]
    have h8 : (Multiplicative.ofAdd (1 : ZMod 8)) ^ 8 = 1 := by decide
    rw [h8, map_one]
  · change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) : MetacyclicU24) ^ 3 = 1
    rw [← map_pow]
    have h3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
    rw [h3, map_one]
  · have hconj := SplitMetacyclicGroup.conj_s_inl 3 8 (-1) (by decide) 2
    have hneg : ((-1 : (ZMod 3)ˣ) : ZMod 3) * 2 = 1 := by decide
    rw [hneg] at hconj
    have hb_inv : u24GenB⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 3)) := by
      rw [u24GenB, SplitMetacyclicGroup.a_def, ← map_inv]
      rfl
    rw [hb_inv]
    change (SplitMetacyclicGroup.s 3 8 (-1) _)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) *
        SplitMetacyclicGroup.s 3 8 (-1) _ = _
    rw [← hconj]
    group

/-- `MetacyclicU24` has cardinality `24`. -/
theorem natCard_metacyclicU24 : Nat.card MetacyclicU24 = 24 :=
  SplitMetacyclicGroup.nat_card 3 8 (-1) (by decide)

/-- `MetacyclicU24` is non-abelian. -/
theorem not_isMulCommutative_metacyclicU24 : ¬ IsMulCommutative MetacyclicU24 := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  decide

/-- The metacyclic group $U_{30} = \langle a, b \mid a^{10} = b^3 = 1,
a^{-1} b a = b^{-1} \rangle$ of order `30`, realized as `SplitMetacyclicGroup 3 10 (-1) _`. -/
abbrev MetacyclicU30 : Type :=
  SplitMetacyclicGroup 3 10 (-1) (by decide)

/-- Scoped `Fintype` instance on `MetacyclicU30` via `semidirectProdEquiv`. -/
scoped instance instFintypeMetacyclicU30 : Fintype MetacyclicU30 :=
  Fintype.ofEquiv (Multiplicative (ZMod 3) × Multiplicative (ZMod 10)) semidirectProdEquiv.symm

/-- Scoped `DecidableEq` instance on `MetacyclicU30` via `SemidirectProduct.ext_iff`. -/
scoped instance instDecidableEqMetacyclicU30 : DecidableEq MetacyclicU30 :=
  fun x y ↦ decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

/-- Acting generator `a` of order `10` in `MetacyclicU30`. -/
def u30GenA : MetacyclicU30 :=
  SplitMetacyclicGroup.s 3 10 (-1) (by decide)

/-- Normal generator `b` of order `3` in `MetacyclicU30`. -/
def u30GenB : MetacyclicU30 :=
  SplitMetacyclicGroup.a 3 10 (-1) (by decide)

/-- Presentation relations for `MetacyclicU30`: `a ^ 10 = 1`, `b ^ 3 = 1`, and
`a⁻¹ * b * a = b⁻¹`. -/
theorem metacyclicU30_relations :
    u30GenA ^ 10 = 1 ∧ u30GenB ^ 3 = 1 ∧ u30GenA⁻¹ * u30GenB * u30GenA = u30GenB⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 10)) : MetacyclicU30) ^ 10 = 1
    rw [← map_pow]
    have h10 : (Multiplicative.ofAdd (1 : ZMod 10)) ^ 10 = 1 := by decide
    rw [h10, map_one]
  · change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) : MetacyclicU30) ^ 3 = 1
    rw [← map_pow]
    have h3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
    rw [h3, map_one]
  · have hconj := SplitMetacyclicGroup.conj_s_inl 3 10 (-1) (by decide) 2
    have hneg : ((-1 : (ZMod 3)ˣ) : ZMod 3) * 2 = 1 := by decide
    rw [hneg] at hconj
    have hb_inv : u30GenB⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 3)) := by
      rw [u30GenB, SplitMetacyclicGroup.a_def, ← map_inv]
      rfl
    rw [hb_inv]
    change (SplitMetacyclicGroup.s 3 10 (-1) _)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) *
        SplitMetacyclicGroup.s 3 10 (-1) _ = _
    rw [← hconj]
    group

/-- `MetacyclicU30` has cardinality `30`. -/
theorem natCard_metacyclicU30 : Nat.card MetacyclicU30 = 30 :=
  SplitMetacyclicGroup.nat_card 3 10 (-1) (by decide)

/-- `MetacyclicU30` is non-abelian. -/
theorem not_isMulCommutative_metacyclicU30 : ¬ IsMulCommutative MetacyclicU30 := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  decide

end MetacyclicU24AndU30

/-! ### 4. Semidirect Product Group $V_{24}$ of Order 24 -/

section SemidirectV24

private def d8IndexEven : DihedralGroup 4 → Bool
  | .r i => i.val % 2 == 0
  | .sr i => i.val % 2 == 0

/-- Action of `DihedralGroup 4` on `Multiplicative (ZMod 3)` where `.r 1` acts by inversion and
`.sr 0` acts trivially. -/
def v24Action : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)) where
  toFun g := if d8IndexEven g = true then 1 else invAut (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      ext z <;> fin_cases z <;> rfl

@[simp]
theorem v24Action_r_one : v24Action (.r 1) = invAut (Multiplicative (ZMod 3)) := by rfl

@[simp]
theorem v24Action_sr_zero : v24Action (.sr 0) = 1 := by rfl

private lemma v24Action_apply (d : DihedralGroup 4) (x : Multiplicative (ZMod 3)) :
    v24Action d x = if d8IndexEven d = true then x else x⁻¹ := by
  change (if d8IndexEven d = true then (1 : MulAut (Multiplicative (ZMod 3)))
    else invAut (Multiplicative (ZMod 3))) x = _
  split_ifs <;> rfl

/-- The group $V_{24} = \langle a, b \mid a^6 = b^4 = 1, b a = a^{-1} b^{-1},
b^{-1} a = a^{-1} b \rangle$ of order `24`, realized as
`Multiplicative (ZMod 3) ⋊[v24Action] DihedralGroup 4`. -/
abbrev SemidirectV24 : Type :=
  Multiplicative (ZMod 3) ⋊[v24Action] DihedralGroup 4

/-- Scoped `Fintype` instance on `SemidirectV24` via `semidirectProdEquiv`. -/
scoped instance instFintypeSemidirectV24 : Fintype SemidirectV24 :=
  Fintype.ofEquiv (Multiplicative (ZMod 3) × DihedralGroup 4) semidirectProdEquiv.symm

/-- Scoped `DecidableEq` instance on `SemidirectV24` via `SemidirectProduct.ext_iff`. -/
scoped instance instDecidableEqSemidirectV24 : DecidableEq SemidirectV24 :=
  fun x y ↦ decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

/-- Generator `a` of order `6` in `SemidirectV24`. -/
def v24GenA : SemidirectV24 :=
  ⟨Multiplicative.ofAdd 1, DihedralGroup.sr 0⟩

/-- Generator `b` of order `4` in `SemidirectV24`. -/
def v24GenB : SemidirectV24 :=
  ⟨1, DihedralGroup.r 1⟩

/-- Presentation relations for `SemidirectV24`: `a ^ 6 = 1`, `b ^ 4 = 1`,
`b * a = a⁻¹ * b⁻¹`, and `b⁻¹ * a = a⁻¹ * b`. -/
theorem semidirectV24_relations :
    v24GenA ^ 6 = 1 ∧ v24GenB ^ 4 = 1 ∧
      v24GenB * v24GenA = v24GenA⁻¹ * v24GenB⁻¹ ∧
      v24GenB⁻¹ * v24GenA = v24GenA⁻¹ * v24GenB := by
  decide

/-- `SemidirectV24` has cardinality `24`. -/
theorem natCard_semidirectV24 : Nat.card SemidirectV24 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr semidirectProdEquiv, Fintype.card_prod]
  have h1 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  have h2 : Fintype.card (DihedralGroup 4) = 8 := by
    rw [← Nat.card_eq_fintype_card, DihedralGroup.nat_card]
  rw [h1, h2]

/-- `SemidirectV24` is non-abelian. -/
theorem not_isMulCommutative_semidirectV24 : ¬ IsMulCommutative SemidirectV24 := by
  intro hcomm
  have h := hcomm.is_comm.comm v24GenA v24GenB
  exact (by decide : v24GenA * v24GenB ≠ v24GenB * v24GenA) h

end SemidirectV24

/-! ### 5. Presentation Isomorphism Lifts into `SplitMetacyclicGroup` and `SemidirectV24` -/

section PresentationEquivs

private lemma cyclic_lift_hom {G : Type*} [Group G] (m : ℕ) {x : G} (hx : x ^ m = 1) :
    ∃ φ : Multiplicative (ZMod m) →* G, ∀ k : ℤ, φ (Multiplicative.ofAdd (k : ZMod m)) = x ^ k := by
  let f : Additive G := Additive.ofMul x
  have hf : (m : ℤ) • f = 0 := by
    change Additive.ofMul (x ^ (m : ℤ)) = 0
    rw [zpow_natCast, hx]; rfl
  let ψ : ZMod m →+ Additive G := ZMod.lift m ⟨zmultiplesHom (Additive G) f, hf⟩
  refine ⟨ψ.toMultiplicativeLeft, fun k ↦ ?_⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe m ⟨zmultiplesHom (Additive G) f, hf⟩ k)
  simpa only [ψ, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
    zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, f] using h

/-- Isomorphism `SplitMetacyclicGroup m d u hu ≃* G` constructed from elements `a, s : G`
satisfying `orderOf a = m`, `s ^ d = 1`, `s * a * s⁻¹ = a ^ (u : ZMod m).val`, `s`-powers
intersecting `⟨a⟩` trivially (`∀ j : Fin d, s ^ (j : ℕ) ∈ Subgroup.zpowers a → (j : ℕ) = 0`),
and `Nat.card G = m * d`. -/
noncomputable def splitMetacyclicMulEquiv {G : Type*} [Group G] [Finite G]
    (m d : ℕ) [NeZero m] [NeZero d] (u : (ZMod m)ˣ) (hu : u ^ d = 1)
    {a s : G} (ha_ord : orderOf a = m) (hs_pow : s ^ d = 1)
    (hconj : s * a * s⁻¹ = a ^ (u : ZMod m).val)
    (hdisj : ∀ j : Fin d, s ^ (j : ℕ) ∈ Subgroup.zpowers a → (j : ℕ) = 0)
    (hcard : Nat.card G = m * d) :
    SplitMetacyclicGroup m d u hu ≃* G := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have ha_pow : a ^ m = 1 := ha_ord ▸ pow_orderOf_eq_one a
  let φN := Classical.choose (cyclic_lift_hom m ha_pow)
  have hφN : ∀ k : ℤ, φN (Multiplicative.ofAdd (k : ZMod m)) = a ^ k :=
    Classical.choose_spec (cyclic_lift_hom m ha_pow)
  let φH := Classical.choose (cyclic_lift_hom d hs_pow)
  have hφH : ∀ k : ℤ, φH (Multiplicative.ofAdd (k : ZMod d)) = s ^ k :=
    Classical.choose_spec (cyclic_lift_hom d hs_pow)
  have hconj_pow : ∀ r : ℕ, s ^ r * a * (s ^ r)⁻¹ = a ^ (((u ^ r : (ZMod m)ˣ) : ZMod m).val) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
      by_cases hm1 : m = 1
      · subst hm1; rw [pow_one] at ha_pow; simp [ha_pow]
      · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
    | succ r ih =>
      have step : s ^ (r + 1) * a * (s ^ (r + 1))⁻¹ =
          (s * a * s⁻¹) ^ (((u ^ r : (ZMod m)ˣ) : ZMod m).val) := by
        calc s ^ (r + 1) * a * (s ^ (r + 1))⁻¹
            = s * (s ^ r * a * (s ^ r)⁻¹) * s⁻¹ := by rw [pow_succ']; group
          _ = s * a ^ (((u ^ r : (ZMod m)ˣ) : ZMod m).val) * s⁻¹ := by rw [ih]
          _ = (s * a * s⁻¹) ^ (((u ^ r : (ZMod m)ˣ) : ZMod m).val) :=
              map_pow (MulAut.conj s) a _
      rw [step, hconj, ← pow_mul, ← pow_mod_orderOf, ha_ord]
      have hmod :
          (u : ZMod m).val * ((u ^ r : (ZMod m)ˣ) : ZMod m).val % m =
            ((u ^ (r + 1) : (ZMod m)ˣ) : ZMod m).val := by
        rw [pow_succ', Units.val_mul, ZMod.val_mul]
      rw [hmod]
  have hact : ∀ y : Multiplicative (ZMod d),
      φN.comp (SplitMetacyclicGroup.action m d u hu y).toMonoidHom =
        (MulAut.conj (φH y)).toMonoidHom.comp φN := by
    intro y
    refine MonoidHom.ext fun x ↦ ?_
    change φN (SplitMetacyclicGroup.action m d u hu y x) = φH y * φN x * (φH y)⁻¹
    set j : ℕ := (Multiplicative.toAdd y).val
    set i : ℕ := (Multiplicative.toAdd x).val
    have hy : y = Multiplicative.ofAdd ((j : ℤ) : ZMod d) := by
      simp [j, ofAdd_toAdd]
    have hx : x = Multiplicative.ofAdd ((i : ℤ) : ZMod m) := by
      simp [i, ofAdd_toAdd]
    rw [hy, hx, SplitMetacyclicGroup.action_ofAdd_intCast, hφH, hφN]
    set k : ℕ := ((u ^ j : (ZMod m)ˣ) : ZMod m).val * i
    have hcast :
        (((u ^ (j : ℤ) : (ZMod m)ˣ) : ZMod m) * ((i : ℤ) : ZMod m)) = ((k : ℤ) : ZMod m) := by
      simp [k, zpow_natCast]
    rw [hcast, hφN, zpow_natCast, zpow_natCast, zpow_natCast]
    calc a ^ k
        = (a ^ ((u ^ j : (ZMod m)ˣ) : ZMod m).val) ^ i := pow_mul a _ i
      _ = (s ^ j * a * (s ^ j)⁻¹) ^ i := by rw [← hconj_pow j]
      _ = s ^ j * a ^ i * (s ^ j)⁻¹ := (map_pow (MulAut.conj (s ^ j)) a i).symm
  let ψ : SplitMetacyclicGroup m d u hu →* G := SemidirectProduct.lift φN φH hact
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    set i : ℕ := (Multiplicative.toAdd g.left).val
    set j : ℕ := (Multiplicative.toAdd g.right).val
    have hgi : g.left = Multiplicative.ofAdd ((i : ℤ) : ZMod m) := by
      simp [i, ofAdd_toAdd]
    have hgj : g.right = Multiplicative.ofAdd ((j : ℤ) : ZMod d) := by
      simp [j, ofAdd_toAdd]
    have hmul : a ^ i * s ^ j = 1 := by
      have hdef : ψ g = φN g.left * φH g.right := by
        conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
        rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
      rw [hdef, hgi, hgj, hφN, hφH, zpow_natCast, zpow_natCast] at hg
      exact hg
    have hsj_mem : s ^ j ∈ Subgroup.zpowers a := by
      refine ⟨-(i : ℤ), ?_⟩
      change a ^ (-(i : ℤ)) = s ^ j
      rw [zpow_neg, zpow_natCast]
      calc (a ^ i)⁻¹ = (a ^ i)⁻¹ * (a ^ i * s ^ j) := by rw [hmul, mul_one]
        _ = s ^ j := by group
    have hj_lt : j < d := (Multiplicative.toAdd g.right).val_lt
    have hj0 : j = 0 := hdisj ⟨j, hj_lt⟩ hsj_mem
    rw [hj0, pow_zero, mul_one] at hmul
    have hi_lt : i < m := (Multiplicative.toAdd g.left).val_lt
    have hi0 : i = 0 := by
      have hdvd : m ∣ i := ha_ord ▸ orderOf_dvd_of_pow_eq_one hmul
      exact Nat.eq_zero_of_dvd_of_lt hdvd hi_lt
    apply SemidirectProduct.ext
    · rw [hgi, hi0]; simp
    · rw [hgj, hj0]; simp
  have hcard_dom : Nat.card (SplitMetacyclicGroup m d u hu) = Nat.card G :=
    (SplitMetacyclicGroup.nat_card m d u hu).trans hcard.symm
  have hbij : Function.Bijective ψ := by
    have : Fintype (SplitMetacyclicGroup m d u hu) :=
      Fintype.ofEquiv (Multiplicative (ZMod m) × Multiplicative (ZMod d)) semidirectProdEquiv.symm
    have : Fintype G := Fintype.ofFinite G
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by
      simpa only [Nat.card_eq_fintype_card] using hcard_dom⟩
  exact MulEquiv.ofBijective ψ hbij

/-- Isomorphism `SemidirectV24 ≃* G` from elements `b, r, s : G` satisfying `orderOf b = 3`,
`orderOf r = 4`, `s * s = 1`, `s ≠ 1`, `s * r * s⁻¹ = r⁻¹`, `r * b * r⁻¹ = b⁻¹`,
`s * b * s⁻¹ = b`, and `Nat.card G = 24`. -/
noncomputable def semidirectV24MulEquiv {G : Type*} [Group G] [Finite G]
    {b r s : G} (hb_ord : orderOf b = 3) (hr_ord : orderOf r = 4) (hs_sq : s * s = 1)
    (hs1 : s ≠ 1) (hsr : s * r * s⁻¹ = r⁻¹) (hrb : r * b * r⁻¹ = b⁻¹) (hsb : s * b * s⁻¹ = b)
    (hcard : Nat.card G = 24) :
    SemidirectV24 ≃* G := by
  have hb_pow : b ^ 3 = 1 := hb_ord ▸ pow_orderOf_eq_one b
  let φN := Classical.choose (cyclic_lift_hom 3 hb_pow)
  have hφN : ∀ k : ℤ, φN (Multiplicative.ofAdd (k : ZMod 3)) = b ^ k :=
    Classical.choose_spec (cyclic_lift_hom 3 hb_pow)
  have ht_sq : (s * r) * (s * r) = 1 := by
    calc (s * r) * (s * r) = s * (r * s) * r := by group
      _ = s * (s * (s⁻¹ * r * s)) * r := by group
      _ = (s * s) * (s * r * s⁻¹) * r := by rw [inv_eq_of_mul_eq_one_right hs_sq]; group
      _ = 1 * r⁻¹ * r := by rw [hs_sq, hsr]
      _ = 1 := by group
  have ht1 : s * r ≠ 1 := fun h1 ↦ by
    have hr_eq : r = s := by
      calc r = 1 * r := (one_mul r).symm
        _ = (s * s) * r := by rw [hs_sq]
        _ = s * (s * r) := mul_assoc s s r
        _ = s := by rw [h1, mul_one]
    have hr2 : r ^ 2 = 1 := by rw [hr_eq, sq, hs_sq]
    have hdvd := hr_ord ▸ orderOf_dvd_of_pow_eq_one hr2
    omega
  have hst_ord : orderOf (s * (s * r)) = 4 := by
    have heq : s * (s * r) = r := by rw [← mul_assoc, hs_sq, one_mul]
    rwa [heq]
  let φD : DihedralGroup 4 →* G :=
    TauCeti.dihedralHom hs_sq ht_sq (hst_ord ▸ pow_orderOf_eq_one _)
  have hφD_inj : Function.Injective φD :=
    TauCeti.dihedralHom_injective hs_sq ht_sq hs1 ht1 hst_ord
  have hφD_r1 : φD (.r 1) = r := by
    rw [TauCeti.dihedralHom_r]
    have heq : s * (s * r) = r := by rw [← mul_assoc, hs_sq, one_mul]
    have hcast1 : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := by decide
    rw [heq, hcast1, zpow_one]
  have hφD_sr0 : φD (.sr 0) = s := by
    rw [TauCeti.dihedralHom_sr]
    simp
  have hact_b : ∀ d : DihedralGroup 4,
      φD d * b * (φD d)⁻¹ = if d8IndexEven d = true then b else b⁻¹ := by
    have hconj_r2 : (r * r) * b * (r * r)⁻¹ = b := by
      calc (r * r) * b * (r * r)⁻¹ = r * (r * b * r⁻¹) * r⁻¹ := by group
        _ = r * b⁻¹ * r⁻¹ := by rw [hrb]
        _ = (r * b * r⁻¹)⁻¹ := by group
        _ = b := by rw [hrb, inv_inv]
    have hconj_r3 : (r * r * r) * b * (r * r * r)⁻¹ = b⁻¹ := by
      calc (r * r * r) * b * (r * r * r)⁻¹ = r * ((r * r) * b * (r * r)⁻¹) * r⁻¹ := by group
        _ = r * b * r⁻¹ := by rw [hconj_r2]
        _ = b⁻¹ := hrb
    rintro (i | i) <;> fin_cases i
    · change φD 1 * b * (φD 1)⁻¹ = b; simp
    · change φD (.r 1) * b * (φD (.r 1))⁻¹ = b⁻¹
      rw [hφD_r1]; exact hrb
    · change φD (.r 2) * b * (φD (.r 2))⁻¹ = b
      have hd : (.r 2 : DihedralGroup 4) = .r 1 * .r 1 := by decide
      rw [hd, map_mul, hφD_r1]; exact hconj_r2
    · change φD (.r 3) * b * (φD (.r 3))⁻¹ = b⁻¹
      have hd : (.r 3 : DihedralGroup 4) = .r 1 * .r 1 * .r 1 := by decide
      rw [hd, map_mul, map_mul, hφD_r1]; exact hconj_r3
    · change φD (.sr 0) * b * (φD (.sr 0))⁻¹ = b
      rw [hφD_sr0]; exact hsb
    · change φD (.sr 1) * b * (φD (.sr 1))⁻¹ = b⁻¹
      have hd : (.sr 1 : DihedralGroup 4) = .sr 0 * .r 1 := by decide
      rw [hd, map_mul, hφD_sr0, hφD_r1]
      change (s * r) * b * (s * r)⁻¹ = b⁻¹
      calc (s * r) * b * (s * r)⁻¹ = s * (r * b * r⁻¹) * s⁻¹ := by group
        _ = s * b⁻¹ * s⁻¹ := by rw [hrb]
        _ = (s * b * s⁻¹)⁻¹ := by group
        _ = b⁻¹ := by rw [hsb]
    · change φD (.sr 2) * b * (φD (.sr 2))⁻¹ = b
      have hd : (.sr 2 : DihedralGroup 4) = .sr 0 * (.r 1 * .r 1) := by decide
      rw [hd, map_mul, map_mul, hφD_sr0, hφD_r1]
      change (s * (r * r)) * b * (s * (r * r))⁻¹ = b
      calc (s * (r * r)) * b * (s * (r * r))⁻¹ = s * ((r * r) * b * (r * r)⁻¹) * s⁻¹ := by group
        _ = s * b * s⁻¹ := by rw [hconj_r2]
        _ = b := hsb
    · change φD (.sr 3) * b * (φD (.sr 3))⁻¹ = b⁻¹
      have hd : (.sr 3 : DihedralGroup 4) = .sr 0 * (.r 1 * .r 1 * .r 1) := by decide
      rw [hd, map_mul, map_mul, map_mul, hφD_sr0, hφD_r1]
      change (s * (r * r * r)) * b * (s * (r * r * r))⁻¹ = b⁻¹
      calc (s * (r * r * r)) * b * (s * (r * r * r))⁻¹
          = s * ((r * r * r) * b * (r * r * r)⁻¹) * s⁻¹ := by group
        _ = s * b⁻¹ * s⁻¹ := by rw [hconj_r3]
        _ = (s * b * s⁻¹)⁻¹ := by group
        _ = b⁻¹ := by rw [hsb]
  have hφN_one : φN (Multiplicative.ofAdd (1 : ZMod 3)) = b := by
    simpa using hφN 1
  have hact : ∀ d : DihedralGroup 4,
      φN.comp (v24Action d).toMonoidHom = (MulAut.conj (φD d)).toMonoidHom.comp φN := by
    intro d
    refine MonoidHom.ext fun x ↦ ?_
    change φN (v24Action d x) = φD d * φN x * (φD d)⁻¹
    rw [v24Action_apply]
    have hx_cases : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨
        x = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
      fin_cases x <;> decide
    rcases hx_cases with rfl | rfl | rfl
    · cases hp : d8IndexEven d <;> simp
    · have h1 := hact_b d
      cases hp : d8IndexEven d
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [map_inv, hφN_one, h1]
      · simp only [hp, ↓reduceIte] at h1 ⊢
        rw [hφN_one, h1]
    · have h1 := hact_b d
      cases hp : d8IndexEven d
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [inv_inv, map_inv, hφN_one]
        calc b = (φD d * b * (φD d)⁻¹)⁻¹ := by rw [h1, inv_inv]
          _ = φD d * b⁻¹ * (φD d)⁻¹ := by group
      · simp only [hp, ↓reduceIte] at h1 ⊢
        rw [map_inv, hφN_one]
        calc b⁻¹ = (φD d * b * (φD d)⁻¹)⁻¹ := by rw [h1]
          _ = φD d * b⁻¹ * (φD d)⁻¹ := by group
  let ψ : SemidirectV24 →* G := SemidirectProduct.lift φN φD hact
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hdef : ψ g = φN g.left * φD g.right := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    rw [hdef] at hg
    have hd_pow8 : (φD g.right) ^ 8 = 1 := by
      rw [← map_pow]
      have h8 : ∀ z : DihedralGroup 4, z ^ 8 = 1 := by decide
      rw [h8 g.right, map_one]
    have hl_pow3 : (φN g.left) ^ 3 = 1 := by
      rw [← map_pow]
      have h3 : ∀ z : Multiplicative (ZMod 3), z ^ 3 = 1 := by decide
      rw [h3 g.left, map_one]
    have heq' : φD g.right = (φN g.left)⁻¹ := by
      calc φD g.right = (φN g.left)⁻¹ * (φN g.left * φD g.right) := by group
        _ = (φN g.left)⁻¹ := by rw [hg, mul_one]
    have hd_ord1 : φD g.right = 1 := by
      have hd3 : (φD g.right) ^ 3 = 1 := by
        rw [heq', inv_pow, hl_pow3, inv_one]
      have hd_one : (φD g.right) ^ 1 = 1 := by
        calc (φD g.right) ^ 1 = (φD g.right) ^ 9 * ((φD g.right) ^ 8)⁻¹ := by group
          _ = ((φD g.right) ^ 3) ^ 3 * 1⁻¹ := by rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hd_pow8]
          _ = 1 := by rw [hd3]; simp
      simpa using hd_one
    have hright1 : g.right = 1 := hφD_inj (hd_ord1.trans (map_one φD).symm)
    rw [hd_ord1, mul_one] at hg
    have hleft1 : g.left = 1 := by
      set i : ℕ := (Multiplicative.toAdd g.left).val
      have hgi : g.left = Multiplicative.ofAdd ((i : ℤ) : ZMod 3) := by
        simp [i, ofAdd_toAdd]
      rw [hgi, hφN, zpow_natCast] at hg
      have hdvd : 3 ∣ i := hb_ord ▸ orderOf_dvd_of_pow_eq_one hg
      have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd g.left).val_lt
      rw [hgi, hi0]; rfl
    exact SemidirectProduct.ext hleft1 hright1
  have hbij : Function.Bijective ψ := by
    have : Fintype G := Fintype.ofFinite G
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_semidirectV24, hcard]⟩
  exact MulEquiv.ofBijective ψ hbij

end PresentationEquivs

end Papers.arxiv_2310_19370
