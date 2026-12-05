module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carrier API, Reversion Involution, and Elementary Remarks on `𝒫_{fin,0}(ℕ)`

This module establishes the finite-set and interval API on the canonical carrier
`ReducedFinAddPowerMonoid ℕ`, defines the reversion involution `reversion : X ↦ max X - X`,
and formalizes Section 1 (`sect_1.tex:24–51`) and Section 2 Remarks `rem:autos(1)–(3)`
(`sect_2.tex:12–44`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`):

1. **Finset and interval API (`toFinset`, `ofFinset`, `natMax`, `natIcc`, `natTwoInterval`)**:
   explicit conversions between `ReducedFinAddPowerMonoid ℕ` and `Finset ℕ`, maximum-element
   identities, intervals `⟦0, b⟧ = b • {0, 1}`, `2`-intervals `{0} ∪ ⟦a, b⟧`, and the
   distinguished witnesses `zeroOneThree = {0, 1, 3}` and `zeroTwoThree = {0, 2, 3}`.
2. **Reversion involution (`reversion`)**: order-`2` additive automorphism `X ↦ max X - X` of
   `ReducedFinAddPowerMonoid ℕ` swapping `{0, 1, 3}` and `{0, 2, 3}`.
3. **Section 1 & Remarks `rem:autos(1)–(3)`**:
   - `addEquiv_nat_eq_refl` and `reversion_notMem_range_addAutHom`: `AddAut ℕ` is trivial, so
     `reversion` is a non-inner automorphism outside the range of `addAutHom`.
   - `mulHom_map_one_of_unique_idempotent`, `addHom_map_zero_of_unique_idempotent`,
     `eq_zero_of_isAddIdempotentElem_nat`, and `toAddMonoidHomOfNatPower`: any semigroup
     homomorphism into `ReducedFinAddPowerMonoid ℕ` maps `0` to `0`.
   - `fixedPointsSubmonoid` and `fixedPointsAddSubmonoid`: fixed points of an endomorphism form a
     submonoid.

## Main declarations

* `Papers.«arxiv-2312.04439».toFinset`, `Papers.«arxiv-2312.04439».ofFinset`,
  `Papers.«arxiv-2312.04439».natMax`, `Papers.«arxiv-2312.04439».natIcc`,
  `Papers.«arxiv-2312.04439».natTwoInterval`, `Papers.«arxiv-2312.04439».zeroOneThree`,
  `Papers.«arxiv-2312.04439».zeroTwoThree`
* `Papers.«arxiv-2312.04439».reversion`
* `Papers.«arxiv-2312.04439».addEquiv_nat_eq_refl`,
  `Papers.«arxiv-2312.04439».reversion_notMem_range_addAutHom`,
  `Papers.«arxiv-2312.04439».eq_zero_of_isAddIdempotentElem_nat`,
  `Papers.«arxiv-2312.04439».toAddMonoidHomOfNatPower`,
  `Papers.«arxiv-2312.04439».fixedPointsSubmonoid`,
  `Papers.«arxiv-2312.04439».fixedPointsAddSubmonoid`

## Source correspondence (`arXiv:2312.04439`)

* `sect_1.tex:24–38`: `addEquiv_nat_eq_refl`, `reversion_notMem_range_addAutHom`.
* `sect_2.tex:12–20` (`\label{rem:autos(1)}`): `mulHom_map_one_of_unique_idempotent`,
  `addHom_map_zero_of_unique_idempotent`, `eq_zero_of_isAddIdempotentElem_nat`,
  `addHom_map_zero_natPower`, `toAddMonoidHomOfNatPower`.
* `sect_2.tex:25–38` (`\label{rem:autos(2)}`): `addEquiv_nat_eq_refl`, `reversion`,
  `reversion_zeroOneThree`, `reversion_ne_refl`, `reversion_trans_reversion`.
* `sect_2.tex:43–44` (`\label{rem:autos(3)}`): `fixedPointsSubmonoid`,
  `mem_fixedPointsSubmonoid`, `fixedPointsAddSubmonoid`, `mem_fixedPointsAddSubmonoid`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Finset bridge, maximum element, intervals, and canonical witnesses on `𝒫_{fin,0}(ℕ)` -/

section NatCarrierAPI

/-- Underlying `Finset ℕ` of an element `X : ReducedFinAddPowerMonoid ℕ`. -/
noncomputable def toFinset (X : ReducedFinAddPowerMonoid ℕ) : Finset ℕ :=
  X.coe_finite.toFinset

/-- Definitional unfolding of `toFinset`. -/
lemma toFinset_def (X : ReducedFinAddPowerMonoid ℕ) :
    toFinset X = X.coe_finite.toFinset := rfl

@[simp, grind =]
lemma mem_toFinset {X : ReducedFinAddPowerMonoid ℕ} {x : ℕ} : x ∈ toFinset X ↔ x ∈ X :=
  Set.Finite.mem_toFinset X.coe_finite

@[simp, grind =]
lemma coe_toFinset (X : ReducedFinAddPowerMonoid ℕ) : (toFinset X : Set ℕ) = X :=
  X.coe_finite.coe_toFinset

lemma zero_mem_toFinset (X : ReducedFinAddPowerMonoid ℕ) : 0 ∈ toFinset X :=
  mem_toFinset.mpr X.zero_mem

lemma toFinset_nonempty (X : ReducedFinAddPowerMonoid ℕ) : (toFinset X).Nonempty :=
  ⟨0, zero_mem_toFinset X⟩

lemma toFinset_injective : Function.Injective toFinset := by
  intro X Y h
  ext x
  rw [← mem_toFinset, ← mem_toFinset, h]

@[simp, grind =]
lemma toFinset_inj {X Y : ReducedFinAddPowerMonoid ℕ} : toFinset X = toFinset Y ↔ X = Y :=
  toFinset_injective.eq_iff

@[simp, grind =]
lemma toFinset_zero : toFinset (0 : ReducedFinAddPowerMonoid ℕ) = {0} := by
  ext x
  simp

@[simp, grind =]
lemma toFinset_pair (a : ℕ) : toFinset (pair a) = {0, a} := by
  ext x
  simp

@[simp, grind =]
lemma toFinset_add (X Y : ReducedFinAddPowerMonoid ℕ) :
    toFinset (X + Y) = toFinset X + toFinset Y := by
  ext z
  simp [Finset.mem_add]

@[simp, grind =]
lemma toFinset_nsmul (k : ℕ) (X : ReducedFinAddPowerMonoid ℕ) :
    toFinset (k • X) = k • toFinset X := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, toFinset_zero]; rfl
  | succ k ih => rw [succ_nsmul, succ_nsmul, toFinset_add, ih]

/-- Constructs an element of `ReducedFinAddPowerMonoid ℕ` from a `Finset ℕ` containing `0`. -/
def ofFinset (S : Finset ℕ) (h0 : 0 ∈ S) : ReducedFinAddPowerMonoid ℕ :=
  ⟨S, S.finite_toSet, h0⟩

/-- Definitional unfolding of `ofFinset`. -/
lemma ofFinset_def (S : Finset ℕ) (h0 : 0 ∈ S) :
    ofFinset S h0 = ⟨(S : Set ℕ), S.finite_toSet, h0⟩ := rfl

@[simp, grind =]
lemma coe_ofFinset (S : Finset ℕ) (h0 : 0 ∈ S) : (ofFinset S h0 : Set ℕ) = S := rfl

@[simp, grind =]
lemma mem_ofFinset {S : Finset ℕ} {h0 : 0 ∈ S} {x : ℕ} : x ∈ ofFinset S h0 ↔ x ∈ S := Iff.rfl

@[simp, grind =]
lemma toFinset_ofFinset (S : Finset ℕ) (h0 : 0 ∈ S) : toFinset (ofFinset S h0) = S := by
  ext x
  simp

/-- Maximum element of `X : ReducedFinAddPowerMonoid ℕ`. -/
noncomputable def natMax (X : ReducedFinAddPowerMonoid ℕ) : ℕ :=
  (toFinset X).max' (toFinset_nonempty X)

/-- Definitional unfolding of `natMax`. -/
lemma natMax_def (X : ReducedFinAddPowerMonoid ℕ) :
    natMax X = (toFinset X).max' (toFinset_nonempty X) := rfl

lemma natMax_mem (X : ReducedFinAddPowerMonoid ℕ) : natMax X ∈ X :=
  mem_toFinset.mp ((toFinset X).max'_mem (toFinset_nonempty X))

lemma le_natMax {X : ReducedFinAddPowerMonoid ℕ} {x : ℕ} (hx : x ∈ X) : x ≤ natMax X :=
  (toFinset X).le_max' x (mem_toFinset.mpr hx)

lemma natMax_le_iff {X : ReducedFinAddPowerMonoid ℕ} {m : ℕ} :
    natMax X ≤ m ↔ ∀ x ∈ X, x ≤ m :=
  ⟨fun h _ hx ↦ (le_natMax hx).trans h, fun h ↦ h (natMax X) (natMax_mem X)⟩

lemma natMax_mono {X Y : ReducedFinAddPowerMonoid ℕ} (h : X ≤ Y) : natMax X ≤ natMax Y :=
  le_natMax (h (natMax_mem X))

@[simp, grind =]
lemma natMax_zero : natMax (0 : ReducedFinAddPowerMonoid ℕ) = 0 := by
  apply Nat.le_zero.mp
  exact natMax_le_iff.mpr fun _ hx ↦ by simp only [mem_zero_iff] at hx; omega

@[simp, grind =]
lemma natMax_eq_zero_iff {X : ReducedFinAddPowerMonoid ℕ} : natMax X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      have hle := le_natMax hx
      rw [h] at hle
      simp only [mem_zero_iff]
      omega
    · intro hx
      rw [mem_zero_iff.mp hx]
      exact X.zero_mem
  · rintro rfl
    exact natMax_zero

lemma natMax_pos_iff {X : ReducedFinAddPowerMonoid ℕ} : 0 < natMax X ↔ X ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, natMax_eq_zero_iff]

@[simp, grind =]
lemma natMax_pair (a : ℕ) : natMax (pair a) = a := by
  apply le_antisymm
  · exact natMax_le_iff.mpr fun x hx ↦ by rcases mem_pair_iff.mp hx with rfl | rfl <;> omega
  · exact le_natMax (mem_pair_iff.mpr (Or.inr rfl))

@[simp, grind =]
lemma natMax_ofFinset (S : Finset ℕ) (h0 : 0 ∈ S) :
    natMax (ofFinset S h0) = S.max' ⟨0, h0⟩ := by
  apply le_antisymm
  · exact natMax_le_iff.mpr fun x hx ↦ S.le_max' x (mem_ofFinset.mp hx)
  · exact le_natMax (mem_ofFinset.mpr (S.max'_mem ⟨0, h0⟩))

@[simp, grind =]
lemma natMax_add (X Y : ReducedFinAddPowerMonoid ℕ) :
    natMax (X + Y) = natMax X + natMax Y := by
  apply le_antisymm
  · refine natMax_le_iff.mpr fun z hz ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact Nat.add_le_add (le_natMax hx) (le_natMax hy)
  · exact le_natMax (mem_add.mpr ⟨natMax X, natMax_mem X, natMax Y, natMax_mem Y, rfl⟩)

@[simp, grind =]
lemma natMax_nsmul (k : ℕ) (X : ReducedFinAddPowerMonoid ℕ) :
    natMax (k • X) = k * natMax X := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, natMax_add, ih, Nat.add_one_mul]

/-- The discrete interval `⟦0, b⟧` in `ReducedFinAddPowerMonoid ℕ`. -/
def natIcc (b : ℕ) : ReducedFinAddPowerMonoid ℕ :=
  ofFinset (Finset.Icc 0 b) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le b⟩)

/-- Definitional unfolding of `natIcc`. -/
lemma natIcc_def (b : ℕ) :
    natIcc b = ofFinset (Finset.Icc 0 b) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le b⟩) := rfl

@[simp, grind =]
lemma mem_natIcc {b x : ℕ} : x ∈ natIcc b ↔ x ≤ b := by
  simp [natIcc]

@[simp, grind =]
lemma toFinset_natIcc (b : ℕ) : toFinset (natIcc b) = Finset.Icc 0 b := by
  simp [natIcc]

@[simp, grind =]
lemma natMax_natIcc (b : ℕ) : natMax (natIcc b) = b := by
  apply le_antisymm
  · exact natMax_le_iff.mpr fun x hx ↦ mem_natIcc.mp hx
  · exact le_natMax (mem_natIcc.mpr le_rfl)

@[simp, grind =]
lemma natIcc_zero : natIcc 0 = 0 := by
  ext x
  simp

@[simp, grind =]
lemma natIcc_one : natIcc 1 = pair 1 := by
  ext x
  simp only [mem_natIcc, mem_pair_iff]
  omega

lemma le_natIcc_natMax (X : ReducedFinAddPowerMonoid ℕ) : X ≤ natIcc (natMax X) :=
  fun _ hx ↦ mem_natIcc.mpr (le_natMax hx)

lemma nsmul_pair_one (k : ℕ) : k • (pair 1 : ReducedFinAddPowerMonoid ℕ) = natIcc k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext x
    simp only [mem_add, mem_natIcc, mem_pair_iff]
    constructor
    · rintro ⟨u, hu, v, rfl | rfl, rfl⟩ <;> omega
    · intro hx
      by_cases hxk : x ≤ k
      · exact ⟨x, hxk, 0, Or.inl rfl, add_zero x⟩
      · exact ⟨k, le_rfl, 1, Or.inr rfl, by omega⟩

lemma natIcc_add_natIcc (a b : ℕ) : natIcc a + natIcc b = natIcc (a + b) := by
  rw [← nsmul_pair_one a, ← nsmul_pair_one b, ← add_nsmul, nsmul_pair_one]

lemma pair_add_natIcc_self (k : ℕ) : pair k + natIcc k = natIcc (2 * k) := by
  ext x
  simp only [mem_add, mem_pair_iff, mem_natIcc]
  constructor
  · rintro ⟨u, rfl | rfl, v, hv, rfl⟩ <;> omega
  · intro hx
    by_cases hxk : x ≤ k
    · exact ⟨0, Or.inl rfl, x, hxk, zero_add x⟩
    · exact ⟨k, Or.inr rfl, x - k, by omega, by omega⟩

/-- The `2`-interval `{0} ∪ ⟦a, b⟧` in `ReducedFinAddPowerMonoid ℕ`. -/
def natTwoInterval (a b : ℕ) : ReducedFinAddPowerMonoid ℕ :=
  ofFinset (insert 0 (Finset.Icc a b)) (Finset.mem_insert_self 0 _)

/-- Definitional unfolding of `natTwoInterval`. -/
lemma natTwoInterval_def (a b : ℕ) :
    natTwoInterval a b =
      ofFinset (insert 0 (Finset.Icc a b)) (Finset.mem_insert_self 0 _) := rfl

@[simp, grind =]
lemma mem_natTwoInterval {a b x : ℕ} : x ∈ natTwoInterval a b ↔ x = 0 ∨ a ≤ x ∧ x ≤ b := by
  simp [natTwoInterval]

/-- The distinguished subset `{0, 1, 3}` in `ReducedFinAddPowerMonoid ℕ`. -/
def zeroOneThree : ReducedFinAddPowerMonoid ℕ :=
  ofFinset {0, 1, 3} (by simp)

/-- The distinguished subset `{0, 2, 3}` in `ReducedFinAddPowerMonoid ℕ`. -/
def zeroTwoThree : ReducedFinAddPowerMonoid ℕ :=
  ofFinset {0, 2, 3} (by simp)

@[simp, grind =]
lemma mem_zeroOneThree {x : ℕ} : x ∈ zeroOneThree ↔ x = 0 ∨ x = 1 ∨ x = 3 := by
  simp [zeroOneThree]

@[simp, grind =]
lemma mem_zeroTwoThree {x : ℕ} : x ∈ zeroTwoThree ↔ x = 0 ∨ x = 2 ∨ x = 3 := by
  simp [zeroTwoThree]

lemma zeroOneThree_ne_zeroTwoThree : zeroOneThree ≠ zeroTwoThree := by
  intro h
  have : (1 : ℕ) ∈ zeroTwoThree := h ▸ mem_zeroOneThree.mpr (Or.inr (Or.inl rfl))
  simp at this

end NatCarrierAPI

/-! ### 2. Reversion involution and Section 1–2 remarks (`rem:autos(1)–(3)`) -/

section ReversionAndRemarks

/-- **Reversion involution** `X ↦ max X - X` on `ReducedFinAddPowerMonoid ℕ`, an automorphism of
order `2` (`sect_2.tex`, Remark `rem:autos(2)`). -/
noncomputable def reversion : AddAut (ReducedFinAddPowerMonoid ℕ) where
  toFun X := ofFinset ((toFinset X).image (natMax X - ·))
    (Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), Nat.sub_self _⟩)
  invFun X := ofFinset ((toFinset X).image (natMax X - ·))
    (Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), Nat.sub_self _⟩)
  left_inv X := by
    set R := ofFinset ((toFinset X).image (natMax X - ·))
      (Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), Nat.sub_self _⟩)
    have hmaxR : natMax R = natMax X := by
      apply le_antisymm
      · refine natMax_le_iff.mpr fun y hy ↦ ?_
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (mem_ofFinset.mp hy)
        exact Nat.sub_le (natMax X) x
      · exact le_natMax
          (mem_ofFinset.mpr (Finset.mem_image.mpr ⟨0, zero_mem_toFinset X, Nat.sub_zero _⟩))
    dsimp only [R] at hmaxR
    ext z
    simp only [mem_ofFinset, Finset.mem_image, mem_toFinset, hmaxR]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      have hx_le := le_natMax hx
      rwa [show natMax X - (natMax X - x) = x by omega]
    · intro hz
      have hz_le := le_natMax hz
      exact ⟨natMax X - z, ⟨z, hz, rfl⟩, by omega⟩
  right_inv X := by
    set R := ofFinset ((toFinset X).image (natMax X - ·))
      (Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), Nat.sub_self _⟩)
    have hmaxR : natMax R = natMax X := by
      apply le_antisymm
      · refine natMax_le_iff.mpr fun y hy ↦ ?_
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (mem_ofFinset.mp hy)
        exact Nat.sub_le (natMax X) x
      · exact le_natMax
          (mem_ofFinset.mpr (Finset.mem_image.mpr ⟨0, zero_mem_toFinset X, Nat.sub_zero _⟩))
    dsimp only [R] at hmaxR
    ext z
    simp only [mem_ofFinset, Finset.mem_image, mem_toFinset, hmaxR]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      have hx_le := le_natMax hx
      rwa [show natMax X - (natMax X - x) = x by omega]
    · intro hz
      have hz_le := le_natMax hz
      exact ⟨natMax X - z, ⟨z, hz, rfl⟩, by omega⟩
  map_add' X Y := by
    ext z
    simp only [mem_ofFinset, Finset.mem_image, mem_toFinset, mem_add, natMax_add]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hx_le := le_natMax hx
      have hy_le := le_natMax hy
      refine ⟨natMax X - x, ⟨x, hx, rfl⟩, natMax Y - y, ⟨y, hy, rfl⟩, ?_⟩
      omega
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hx_le := le_natMax hx
      have hy_le := le_natMax hy
      refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
      omega

/-- Definitional unfolding of `reversion`. -/
lemma reversion_def (X : ReducedFinAddPowerMonoid ℕ) :
    reversion X = ofFinset ((toFinset X).image (natMax X - ·))
      (Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), Nat.sub_self _⟩) := rfl

@[simp, grind =]
lemma mem_reversion {X : ReducedFinAddPowerMonoid ℕ} {y : ℕ} :
    y ∈ reversion X ↔ ∃ x ∈ X, natMax X - x = y := by
  rw [reversion_def]
  simp

@[simp, grind =]
lemma natMax_reversion (X : ReducedFinAddPowerMonoid ℕ) : natMax (reversion X) = natMax X := by
  apply le_antisymm
  · refine natMax_le_iff.mpr fun y hy ↦ ?_
    obtain ⟨x, -, rfl⟩ := mem_reversion.mp hy
    exact Nat.sub_le (natMax X) x
  · exact le_natMax (mem_reversion.mpr ⟨0, X.zero_mem, Nat.sub_zero (natMax X)⟩)

@[simp, grind =]
lemma reversion_reversion (X : ReducedFinAddPowerMonoid ℕ) : reversion (reversion X) = X :=
  reversion.left_inv X

@[simp, grind =]
lemma reversion_symm : reversion.symm = reversion := rfl

@[simp, grind =]
lemma reversion_pair (a : ℕ) : reversion (pair a) = pair a := by
  ext x
  simp only [mem_reversion, mem_pair_iff, natMax_pair]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> [right; left] <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inr rfl, Nat.sub_self a⟩
    · exact ⟨0, Or.inl rfl, Nat.sub_zero x⟩

@[simp, grind =]
lemma reversion_natIcc (b : ℕ) : reversion (natIcc b) = natIcc b := by
  ext x
  simp only [mem_reversion, mem_natIcc, natMax_natIcc]
  exact ⟨by rintro ⟨y, hy, rfl⟩; omega, fun hx ↦ ⟨b - x, by omega, by omega⟩⟩

@[simp, grind =]
lemma reversion_zeroOneThree : reversion zeroOneThree = zeroTwoThree := by
  have hmax : natMax zeroOneThree = 3 := by
    apply le_antisymm
    · exact natMax_le_iff.mpr fun x hx ↦ by simp only [mem_zeroOneThree] at hx; omega
    · exact le_natMax (mem_zeroOneThree.mpr (Or.inr (Or.inr rfl)))
  ext x
  simp only [mem_reversion, mem_zeroOneThree, mem_zeroTwoThree, hmax]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨0, Or.inl rfl, rfl⟩

@[simp, grind =]
lemma reversion_zeroTwoThree : reversion zeroTwoThree = zeroOneThree := by
  rw [← reversion_zeroOneThree, reversion_reversion]

lemma reversion_ne_refl :
    reversion ≠ AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := by
  intro h
  have h1 : reversion zeroOneThree = zeroOneThree := DFunLike.congr_fun h zeroOneThree
  rw [reversion_zeroOneThree] at h1
  exact zeroOneThree_ne_zeroTwoThree h1.symm

lemma reversion_trans_reversion :
    reversion.trans reversion = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := by
  ext X x
  change x ∈ reversion (reversion X) ↔ x ∈ X
  rw [reversion_reversion]

/-- Remark `rem:autos(2)` / Section 1: the only additive automorphism of `(ℕ, +)` is the
identity (`sect_2.tex:27`). -/
theorem addEquiv_nat_eq_refl (φ : AddAut ℕ) : φ = AddEquiv.refl ℕ := by
  have h1_mul : ∀ n : ℕ, φ n = n * φ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [map_add, ih]
      ring
  obtain ⟨m, hm⟩ := φ.surjective 1
  have hm_mul : m * φ 1 = 1 := (h1_mul m).symm.trans hm
  have hφ1 : φ 1 = 1 := Nat.eq_one_of_mul_eq_one_left hm_mul
  ext n
  simpa [hφ1] using h1_mul n

/-- Section 1: `reversion` is not an inner automorphism of `𝒫_{fin,0}(ℕ)` (`sect_1.tex:38–44`). -/
theorem reversion_notMem_range_addAutHom :
    reversion ∉ Set.range (ReducedFinAddPowerMonoid.addAutHom (M := ℕ)) := by
  rintro ⟨φ, hφ⟩
  rw [addEquiv_nat_eq_refl φ] at hφ
  have h0 : ReducedFinAddPowerMonoid.addAutHom (AddEquiv.refl ℕ) =
      AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) :=
    ReducedFinAddPowerMonoid.congr_refl
  exact reversion_ne_refl (hφ.symm.trans h0)

/-- Remark `rem:autos(1)` (multiplicative form): if `1` is the unique idempotent of `K`, every
semigroup homomorphism `H →ₙ* K` sends `1` to `1` (`sect_2.tex:12–19`). -/
theorem mulHom_map_one_of_unique_idempotent {H K : Type*} [MulOneClass H] [MulOneClass K]
    (huniq : ∀ e : K, IsIdempotentElem e → e = 1) (f : H →ₙ* K) : f 1 = 1 :=
  huniq (f 1) (by rw [IsIdempotentElem, ← map_mul, mul_one])

/-- Remark `rem:autos(1)` (additive form): if `0` is the unique additive idempotent of `K`, every
additive semigroup homomorphism `H →ₙ+ K` sends `0` to `0` (`sect_2.tex:12–19`). -/
theorem addHom_map_zero_of_unique_idempotent {H K : Type*} [AddZeroClass H] [AddZeroClass K]
    (huniq : ∀ e : K, IsAddIdempotentElem e → e = 0) (f : H →ₙ+ K) : f 0 = 0 :=
  huniq (f 0) (by rw [isAddIdempotentElem_iff, ← map_add, add_zero])

/-- Remark `rem:autos(1)`: `{0}` is the unique additive idempotent of `𝒫_{fin,0}(ℕ)`
(`sect_2.tex:19–20`). -/
theorem eq_zero_of_isAddIdempotentElem_nat {X : ReducedFinAddPowerMonoid ℕ}
    (hX : IsAddIdempotentElem X) : X = 0 := by
  have hmax : natMax (X + X) = natMax X := congrArg natMax hX.eq
  rw [natMax_add] at hmax
  exact natMax_eq_zero_iff.mp (by omega)

/-- Remark `rem:autos(1)`: every additive semigroup homomorphism into `𝒫_{fin,0}(ℕ)` maps `0` to
`0` (`sect_2.tex:18–20`). -/
theorem addHom_map_zero_natPower {H : Type*} [AddZeroClass H]
    (f : H →ₙ+ ReducedFinAddPowerMonoid ℕ) : f 0 = 0 :=
  addHom_map_zero_of_unique_idempotent (fun _ ↦ eq_zero_of_isAddIdempotentElem_nat) f

/-- Promotes any `H →ₙ+ ReducedFinAddPowerMonoid ℕ` to a monoid homomorphism `H →+ ...`. -/
def toAddMonoidHomOfNatPower {H : Type*} [AddZeroClass H]
    (f : H →ₙ+ ReducedFinAddPowerMonoid ℕ) : H →+ ReducedFinAddPowerMonoid ℕ where
  toFun := f
  map_zero' := addHom_map_zero_natPower f
  map_add' := map_add f

/-- Remark `rem:autos(3)` (multiplicative form): fixed points of a monoid endomorphism form a
submonoid (`sect_2.tex:43–44`). -/
def fixedPointsSubmonoid {H : Type*} [MulOneClass H] (f : H →* H) : Submonoid H where
  carrier := {x : H | f x = x}
  one_mem' := map_one f
  mul_mem' {x y} hx hy := by
    change f (x * y) = x * y
    rw [map_mul, hx, hy]

@[simp, grind =]
theorem mem_fixedPointsSubmonoid {H : Type*} [MulOneClass H] (f : H →* H) {x : H} :
    x ∈ fixedPointsSubmonoid f ↔ f x = x := Iff.rfl

/-- Remark `rem:autos(3)` (additive form): fixed points of an additive monoid endomorphism form
an additive submonoid (`sect_2.tex:43–44`). -/
def fixedPointsAddSubmonoid {H : Type*} [AddZeroClass H] (f : H →+ H) : AddSubmonoid H where
  carrier := {x : H | f x = x}
  zero_mem' := map_zero f
  add_mem' {x y} hx hy := by
    change f (x + y) = x + y
    rw [map_add, hx, hy]

@[simp, grind =]
theorem mem_fixedPointsAddSubmonoid {H : Type*} [AddZeroClass H] (f : H →+ H) {x : H} :
    x ∈ fixedPointsAddSubmonoid f ↔ f x = x := Iff.rfl

end ReversionAndRemarks

end Papers.arxiv_2312_04439
