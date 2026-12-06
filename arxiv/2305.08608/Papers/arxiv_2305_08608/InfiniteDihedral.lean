module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over infinite dihedral group", arXiv:2305.08608, https://arxiv.org/abs/2305.08608, DOI:
   https://doi.org/10.1080/00927872.2024.2302085. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The Infinite Dihedral Group

This module develops the normal-form, subgroup, automorphism, centralizer, and indecomposability
API for the infinite dihedral group
$\mathcal{D}_\infty = \langle z, s \mid s^2 = 1,\, s^{-1} z s = z^{-1} \rangle$, modeled directly
on `DihedralGroup 0` (`ZMod 0 = ℤ`).

## Main declarations

* `Papers.arxiv_2305_08608.rotGen`, `Papers.arxiv_2305_08608.reflGen`,
  `Papers.arxiv_2305_08608.rotSubgroup`: canonical rotation generator `z = r 1`, reflection
  generator `s = sr 0`, and cyclic rotation subgroup `⟨z⟩ = TauCeti.dihedralRotations 0`.
* `Papers.arxiv_2305_08608.flipAut`, `Papers.arxiv_2305_08608.shiftAut`: the involutive flip
  automorphisms `r k ↦ r (-k)`, `sr k ↦ sr (-i - k)` (sending `z^j ↦ z^{-j}` and
  `z^j s ↦ z^{i - j} s`) and the shift automorphisms `r k ↦ r k`, `sr k ↦ sr (k - m)` (fixing
  `z^j` and sending `z^j s ↦ z^{j + m} s`), together with orbit characterizations for
  `Subgroup.zpowers (flipAut i)` and the automorphism order obstruction
  `Papers.arxiv_2305_08608.mulAut_rotGen_zpow_ne_refl`.
* `Papers.arxiv_2305_08608.eq_bot_of_normal_of_finite`: `DihedralGroup 0` has no nontrivial
  finite normal subgroups.
* `Papers.arxiv_2305_08608.centralizer_refl`: the centralizer of `z^i s` equals
  `⟨z^i s⟩ = {1, z^i s}`.
* `Papers.arxiv_2305_08608.eq_bot_or_eq_bot_of_isInternalDirectProduct`,
  `Papers.arxiv_2305_08608.eq_bot_or_eq_bot_of_sup_eq_top_of_commute`,
  `Papers.arxiv_2305_08608.not_lt_top_of_isInternalDirectProduct`,
  `Papers.arxiv_2305_08608.not_lt_top_of_sup_eq_top_of_commute`: direct indecomposability of
  `DihedralGroup 0`.

## Source correspondence

* `main.tex` (`arXiv:2305.08608`):
  - Section 1 (`Introduction`, lines 244–250): presentation
    $\mathcal{D}_\infty = \langle z, s \mid s^2 = 1,\, s^{-1} z s = z^{-1} \rangle$ and rotation
    subgroup $\langle z \rangle$.
  - Section 2 (`Preliminary`) and Section 3 (`Proof of the main Results`, lines 442–505,
    508–716, 775): normal form `z^i s^j`, conjugation identities, automorphisms `flipAut` and
    `shiftAut`, the automorphism obstruction preventing `η(z^k) = z^j s`, triviality of finite
    normal subgroups, centralizers of reflections, and direct indecomposability of
    `DihedralGroup 0`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2305_08608

open DihedralGroup

/-! ### 1. Canonical Generators and Normal Forms -/

section Generators

/-- Canonical rotation generator `z = r 1` of `DihedralGroup 0`. -/
def rotGen : DihedralGroup 0 := DihedralGroup.r 1
theorem rotGen_def : rotGen = DihedralGroup.r 1 := (rfl)

/-- Canonical reflection generator `s = sr 0` of `DihedralGroup 0`. -/
def reflGen : DihedralGroup 0 := DihedralGroup.sr 0
theorem reflGen_def : reflGen = DihedralGroup.sr 0 := (rfl)

/-- The cyclic rotation subgroup `⟨z⟩` of `DihedralGroup 0`. -/
def rotSubgroup : Subgroup (DihedralGroup 0) := Subgroup.zpowers rotGen
theorem rotSubgroup_def : rotSubgroup = Subgroup.zpowers rotGen := (rfl)

@[simp] theorem reflGen_mul_self : reflGen * reflGen = 1 := by rw [reflGen_def, sr_mul_self]
@[simp] theorem reflGen_sq : reflGen ^ 2 = 1 := by rw [sq, reflGen_mul_self]
@[simp] theorem reflGen_inv : reflGen⁻¹ = reflGen := by rw [reflGen_def, inv_sr]

/-- The reflection `reflGen` is nontrivial. -/
theorem reflGen_ne_one : reflGen ≠ 1 := by rw [reflGen_def]; exact TauCeti.dihedralSr_ne_one 0

/-- The reflection `reflGen` has order `2`. -/
theorem orderOf_reflGen : orderOf reflGen = 2 := by rw [reflGen_def, orderOf_sr]

/-- The rotation generator `rotGen` has infinite order (`orderOf rotGen = 0`). -/
theorem orderOf_rotGen : orderOf rotGen = 0 := by rw [rotGen_def, orderOf_r_one]

/-- The rotation generator `rotGen` is nontrivial. -/
theorem rotGen_ne_one : rotGen ≠ 1 := by
  rw [rotGen_def, one_def]; exact fun h ↦ one_ne_zero (r.inj h)

/-- The rotation generator `rotGen` is not equal to its own inverse. -/
theorem rotGen_ne_inv : rotGen ≠ rotGen⁻¹ := by
  rw [rotGen_def, inv_r]; intro h; have h1 : (1 : ℤ) = -1 := r.inj h; omega

/-- Every integer power `rotGen ^ i` equals `DihedralGroup.r i`. -/
theorem rotGen_zpow_eq_r (i : ℤ) : rotGen ^ i = DihedralGroup.r i := by rw [rotGen_def, r_one_zpow]

/-- The integer-power map `i ↦ rotGen ^ i` is injective. -/
theorem rotGen_zpow_injective : Function.Injective (fun i : ℤ ↦ rotGen ^ i) := by
  intro i j h; dsimp only at h; rw [rotGen_zpow_eq_r, rotGen_zpow_eq_r] at h; exact r.inj h

@[simp] theorem rotGen_zpow_eq_rotGen_zpow_iff {i j : ℤ} : rotGen ^ i = rotGen ^ j ↔ i = j :=
  rotGen_zpow_injective.eq_iff

/-- Every nonzero integer power of `rotGen` has infinite order. -/
theorem not_isOfFinOrder_rotGen_zpow {i : ℤ} (hi : i ≠ 0) : ¬ IsOfFinOrder (rotGen ^ i) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  rw [← zpow_natCast, ← zpow_mul, ← zpow_zero rotGen, rotGen_zpow_eq_rotGen_zpow_iff] at hpow
  rcases mul_eq_zero.mp hpow with h0 | h0
  · exact hi h0
  · exact hn.ne' (Int.natCast_eq_zero.mp h0)

/-- Normal form `rotGen ^ i * reflGen = sr (-i)`. -/
theorem rotGen_zpow_mul_reflGen (i : ℤ) : rotGen ^ i * reflGen = DihedralGroup.sr (-i) := by
  rw [rotGen_zpow_eq_r, reflGen_def, r_mul_sr, zero_sub]

/-- Defining dihedral relation `reflGen⁻¹ * rotGen * reflGen = rotGen⁻¹`. -/
theorem reflGen_inv_mul_rotGen_mul_reflGen : reflGen⁻¹ * rotGen * reflGen = rotGen⁻¹ := by
  rw [reflGen_inv, reflGen_def, rotGen_def, sr_mul_r, sr_mul_sr, inv_r]; congr 1

/-- Commutation relation `reflGen * rotGen ^ i = rotGen ^ (-i) * reflGen`. -/
theorem reflGen_mul_rotGen_zpow (i : ℤ) : reflGen * rotGen ^ i = rotGen ^ (-i) * reflGen := by
  rw [rotGen_zpow_mul_reflGen, reflGen_def, rotGen_zpow_eq_r, sr_mul_r, zero_add]; simp

/-- Multiplication of a rotation power on the left with `rotGen ^ j * reflGen`. -/
theorem rotGen_zpow_mul_refl_mul (i j : ℤ) :
    rotGen ^ i * (rotGen ^ j * reflGen) = rotGen ^ (i + j) * reflGen := by
  rw [← mul_assoc, ← zpow_add]

/-- Multiplication of a reflection `rotGen ^ i * reflGen` with a rotation power on the right. -/
theorem refl_mul_rotGen_zpow (i j : ℤ) :
    (rotGen ^ i * reflGen) * rotGen ^ j = rotGen ^ (i - j) * reflGen := by
  rw [mul_assoc, reflGen_mul_rotGen_zpow, ← mul_assoc, ← zpow_add, sub_eq_add_neg]

/-- Product of two reflections `(rotGen ^ i * reflGen) * (rotGen ^ j * reflGen)`. -/
theorem refl_mul_refl (i j : ℤ) :
    (rotGen ^ i * reflGen) * (rotGen ^ j * reflGen) = rotGen ^ (i - j) := by
  rw [mul_assoc, ← mul_assoc reflGen (rotGen ^ j) reflGen, reflGen_mul_rotGen_zpow,
    mul_assoc, reflGen_mul_self, mul_one, ← zpow_add, sub_eq_add_neg]

/-- Every reflection `rotGen ^ i * reflGen` is its own inverse. -/
theorem refl_inv (i : ℤ) : (rotGen ^ i * reflGen)⁻¹ = rotGen ^ i * reflGen := by
  rw [rotGen_zpow_mul_reflGen, inv_sr]
@[simp] theorem refl_sq (i : ℤ) : (rotGen ^ i * reflGen) ^ 2 = 1 := by
  rw [sq, refl_mul_refl, sub_self, zpow_zero]

/-- Every reflection `rotGen ^ i * reflGen` has order `2`. -/
theorem orderOf_refl (i : ℤ) : orderOf (rotGen ^ i * reflGen) = 2 := by
  rw [rotGen_zpow_mul_reflGen, orderOf_sr]

/-- Any odd natural power of a reflection `rotGen ^ i * reflGen` equals itself. -/
theorem refl_pow_odd {p : ℕ} (hp : Odd p) (i : ℤ) :
    (rotGen ^ i * reflGen) ^ p = rotGen ^ i * reflGen := by
  obtain ⟨m, rfl⟩ := hp; rw [pow_add, pow_mul, refl_sq, one_pow, one_mul, pow_one]

/-- Any odd integer power of a reflection `rotGen ^ i * reflGen` equals itself. -/
theorem refl_zpow_odd {k : ℤ} (hk : Odd k) (i : ℤ) :
    (rotGen ^ i * reflGen) ^ k = rotGen ^ i * reflGen := by
  obtain ⟨m, rfl⟩ := hk
  rw [zpow_add, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, refl_sq,
    one_zpow, one_mul, zpow_one]

/-- Conjugation by any reflection inverts every power of `rotGen`. -/
theorem refl_conj_rotGen_zpow (i k : ℤ) :
    (rotGen ^ i * reflGen) * rotGen ^ k * (rotGen ^ i * reflGen)⁻¹ = rotGen ^ (-k) := by
  rw [refl_inv, refl_mul_rotGen_zpow, refl_mul_refl]; ring_nf

end Generators

/-! ### 2. Rotation Subgroup and Normal-Form Exhaustion -/

section RotationSubgroup

@[simp] theorem rotGen_zpow_mem_rotSubgroup (i : ℤ) : rotGen ^ i ∈ rotSubgroup :=
  Subgroup.zpow_mem_zpowers rotGen i

@[simp] theorem rotGen_mem_rotSubgroup : rotGen ∈ rotSubgroup := Subgroup.mem_zpowers rotGen

theorem mem_rotSubgroup_iff {g : DihedralGroup 0} : g ∈ rotSubgroup ↔ ∃ i : ℤ, g = rotGen ^ i := by
  simp only [rotSubgroup_def, Subgroup.mem_zpowers_iff, eq_comm]

/-- No power of `rotGen` equals a reflection `rotGen ^ j * reflGen`. -/
theorem rotGen_zpow_ne_refl (i j : ℤ) : rotGen ^ i ≠ rotGen ^ j * reflGen := by
  rw [rotGen_zpow_eq_r, rotGen_zpow_mul_reflGen]; intro h; cases h

@[simp] theorem refl_notMem_rotSubgroup (i : ℤ) : rotGen ^ i * reflGen ∉ rotSubgroup := by
  rw [mem_rotSubgroup_iff]; rintro ⟨j, hj⟩; exact rotGen_zpow_ne_refl j i hj.symm
@[simp] theorem reflGen_notMem_rotSubgroup : reflGen ∉ rotSubgroup := by
  simpa using refl_notMem_rotSubgroup 0

/-- Every element of `DihedralGroup 0` has normal form `rotGen ^ i` or `rotGen ^ i * reflGen`. -/
theorem eq_rotGen_zpow_or_refl (g : DihedralGroup 0) :
    (∃ i : ℤ, g = rotGen ^ i) ∨ (∃ i : ℤ, g = rotGen ^ i * reflGen) := by
  rcases g with i | i
  · exact Or.inl ⟨ZMod.cast i, by rw [rotGen_zpow_eq_r, ZMod.intCast_zmod_cast]⟩
  · exact Or.inr ⟨ZMod.cast (-i),
      by rw [rotGen_zpow_mul_reflGen, ZMod.intCast_zmod_cast, neg_neg]⟩

theorem notMem_rotSubgroup_iff {g : DihedralGroup 0} :
    g ∉ rotSubgroup ↔ ∃ i : ℤ, g = rotGen ^ i * reflGen := by
  refine ⟨fun hg ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ refl_notMem_rotSubgroup i⟩
  rcases eq_rotGen_zpow_or_refl g with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact absurd (rotGen_zpow_mem_rotSubgroup i) hg
  · exact ⟨i, rfl⟩

/-- Two reflections `rotGen ^ i * reflGen` and `rotGen ^ j * reflGen` are equal iff `i = j`. -/
theorem refl_inj {i j : ℤ} :
    rotGen ^ i * reflGen = rotGen ^ j * reflGen ↔ i = j :=
  ⟨fun h ↦ rotGen_zpow_injective (mul_right_cancel h), fun h ↦ h ▸ rfl⟩

/-- `rotSubgroup` coincides with `TauCeti.dihedralRotations 0`. -/
theorem rotSubgroup_eq_dihedralRotations : rotSubgroup = TauCeti.dihedralRotations 0 := by
  ext g; rw [mem_rotSubgroup_iff, TauCeti.mem_dihedralRotations_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ rotGen_zpow_eq_r i⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i : ℤ), hi.trans (rotGen_zpow_eq_r (i : ℤ)).symm⟩⟩

/-- The rotation subgroup `rotSubgroup` is normal in `DihedralGroup 0`. -/
instance instNormalRotSubgroup : rotSubgroup.Normal := by
  rw [rotSubgroup_eq_dihedralRotations]; exact TauCeti.dihedralRotations_normal 0

/-- The rotation subgroup `rotSubgroup` has index `2` in `DihedralGroup 0`. -/
theorem index_rotSubgroup : rotSubgroup.index = 2 := by
  rw [rotSubgroup_eq_dihedralRotations]; exact TauCeti.index_dihedralRotations 0

/-- The rotation subgroup `rotSubgroup` is infinite. -/
theorem infinite_rotSubgroup : Infinite rotSubgroup :=
  Infinite.of_injective (fun i : ℤ ↦ ⟨rotGen ^ i, rotGen_zpow_mem_rotSubgroup i⟩) fun _ _ h ↦
    rotGen_zpow_injective (congrArg Subtype.val h)

/-- The rotation subgroup `rotSubgroup` is cyclic. -/
theorem isCyclic_rotSubgroup : IsCyclic rotSubgroup := by
  rw [rotSubgroup_eq_dihedralRotations]; exact TauCeti.isCyclic_dihedralRotations 0

/-- `rotSubgroup` and `Subgroup.zpowers reflGen` are complementary in `DihedralGroup 0`. -/
theorem isComplement'_rotSubgroup_zpowers_reflGen :
    rotSubgroup.IsComplement' (Subgroup.zpowers reflGen) := by
  rw [rotSubgroup_eq_dihedralRotations, reflGen_def]
  exact TauCeti.isComplement'_dihedralRotations_zpowers_sr 0

/-- `rotGen` and `reflGen` generate `DihedralGroup 0`. -/
theorem closure_rotGen_reflGen :
    Subgroup.closure ({rotGen, reflGen} : Set (DihedralGroup 0)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  let S := Subgroup.closure ({rotGen, reflGen} : Set (DihedralGroup 0))
  have hrot : rotGen ∈ S := Subgroup.subset_closure (by simp)
  have hrefl : reflGen ∈ S := Subgroup.subset_closure (by simp)
  rcases eq_rotGen_zpow_or_refl g with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Subgroup.zpow_mem S hrot i
  · exact Subgroup.mul_mem S (Subgroup.zpow_mem S hrot i) hrefl

/-- `rotGen ^ (2 : ℤ)` and any odd power `rotGen ^ l` generate `rotSubgroup`. -/
theorem closure_rotGen_sq_and_odd {l : ℤ} (hl : Odd l) :
    Subgroup.closure ({rotGen ^ (2 : ℤ), rotGen ^ l} : Set (DihedralGroup 0)) = rotSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro _ (rfl | rfl) <;> exact rotGen_zpow_mem_rotSubgroup _
  · rw [rotSubgroup_def, Subgroup.zpowers_le]; obtain ⟨m, rfl⟩ := hl
    let S := Subgroup.closure ({rotGen ^ (2 : ℤ), rotGen ^ (2 * m + 1)} : Set (DihedralGroup 0))
    have h2 : rotGen ^ (2 : ℤ) ∈ S := Subgroup.subset_closure (by simp)
    have hl_mem : rotGen ^ (2 * m + 1) ∈ S := Subgroup.subset_closure (by simp)
    have hprod : rotGen ^ (2 * m + 1) * (rotGen ^ (2 : ℤ)) ^ (-m) ∈ S :=
      Subgroup.mul_mem S hl_mem (Subgroup.zpow_mem S h2 (-m))
    have hgen : rotGen ^ (2 * m + 1) * (rotGen ^ (2 : ℤ)) ^ (-m) = rotGen := by
      rw [← zpow_mul, ← zpow_add]; ring_nf; rw [zpow_one]
    rwa [hgen] at hprod

end RotationSubgroup

/-! ### 3. Flip and Shift Automorphisms of `DihedralGroup 0` -/

section Automorphisms

private def flipFun (i : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | r k => r (-k)
  | sr k => sr (-i - k)
private lemma flipFun_flipFun (i : ZMod 0) (g : DihedralGroup 0) : flipFun i (flipFun i g) = g := by
  rcases g with k | k <;> simp [flipFun]
private lemma flipFun_mul (i : ZMod 0) (x y : DihedralGroup 0) :
    flipFun i (x * y) = flipFun i x * flipFun i y := by
  rcases x with a | a <;> rcases y with b | b <;> simp [flipFun] <;> ring

/-- Involutive automorphism of `DihedralGroup 0` sending `r k ↦ r (-k)` and `sr k ↦ sr (-i - k)`.
In generator form, it maps `rotGen ^ j ↦ rotGen ^ (-j)` and
`rotGen ^ j * reflGen ↦ rotGen ^ (i - j) * reflGen`. -/
def flipAut (i : ℤ) : MulAut (DihedralGroup 0) where
  toFun := flipFun (Int.cast i)
  invFun := flipFun (Int.cast i)
  left_inv := flipFun_flipFun (Int.cast i)
  right_inv := flipFun_flipFun (Int.cast i)
  map_mul' := flipFun_mul (Int.cast i)
theorem flipAut_def (i : ℤ) (g : DihedralGroup 0) :
    flipAut i g = match g with | r k => r (-k) | sr k => sr (-(Int.cast i : ZMod 0) - k) := by
  rcases g with k | k <;> rfl

@[simp] theorem flipAut_rotGen_zpow (i j : ℤ) : flipAut i (rotGen ^ j) = rotGen ^ (-j) := by
  rw [rotGen_zpow_eq_r, flipAut_def, rotGen_zpow_eq_r]; simp
@[simp] theorem flipAut_rotGen (i : ℤ) : flipAut i rotGen = rotGen⁻¹ := by
  simpa using flipAut_rotGen_zpow i 1
@[simp] theorem flipAut_refl (i j : ℤ) :
    flipAut i (rotGen ^ j * reflGen) = rotGen ^ (i - j) * reflGen := by
  rw [rotGen_zpow_mul_reflGen, flipAut_def, rotGen_zpow_mul_reflGen]
  dsimp only; congr 1; push_cast; ring
@[simp] theorem flipAut_reflGen (i : ℤ) : flipAut i reflGen = rotGen ^ i * reflGen := by
  simpa using flipAut_refl i 0
@[simp] theorem flipAut_apply_flipAut (i : ℤ) (g : DihedralGroup 0) :
    flipAut i (flipAut i g) = g := flipFun_flipFun (Int.cast i) g
@[simp] theorem flipAut_mul_self (i : ℤ) : flipAut i * flipAut i = 1 :=
  MulEquiv.ext (flipAut_apply_flipAut i)
@[simp] theorem flipAut_symm (i : ℤ) : (flipAut i).symm = flipAut i := by ext x; rfl

/-- The cyclic subgroup `Subgroup.zpowers (flipAut i)` of `MulAut (DihedralGroup 0)` is finite. -/
theorem finite_zpowers_flipAut (i : ℤ) : Finite (Subgroup.zpowers (flipAut i)) := by
  have hsq : flipAut i ^ 2 = 1 := by rw [sq, flipAut_mul_self]
  have hsub : (Subgroup.zpowers (flipAut i) : Set (MulAut (DihedralGroup 0))) ⊆ {1, flipAut i} :=
    fun _ hη ↦ (Subgroup.mem_zpowers_iff_of_sq_eq_one hsq).mp hη
  exact (Set.Finite.subset (Set.toFinite {1, flipAut i}) hsub).to_subtype

/-- Orbit of `rotGen ^ j` under `Subgroup.zpowers (flipAut i)`. -/
theorem orbit_zpowers_flipAut_rotGen_zpow (i j : ℤ) :
    { η (rotGen ^ j) | η ∈ Subgroup.zpowers (flipAut i) } = {rotGen ^ j, rotGen ^ (-j)} := by
  have hsq : flipAut i ^ 2 = 1 := by rw [sq, flipAut_mul_self]
  ext g
  simp only [Set.mem_ofPred_eq, Subgroup.mem_zpowers_iff_of_sq_eq_one hsq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨η, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (flipAut_rotGen_zpow i j)],
    by rintro (rfl | rfl); exacts [⟨1, Or.inl rfl, rfl⟩, ⟨flipAut i, Or.inr rfl,
      flipAut_rotGen_zpow i j⟩]⟩

/-- Orbit of `rotGen ^ j * reflGen` under `Subgroup.zpowers (flipAut i)`. -/
theorem orbit_zpowers_flipAut_refl (i j : ℤ) :
    { η (rotGen ^ j * reflGen) | η ∈ Subgroup.zpowers (flipAut i) } =
      {rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} := by
  have hsq : flipAut i ^ 2 = 1 := by rw [sq, flipAut_mul_self]
  ext g
  simp only [Set.mem_ofPred_eq, Subgroup.mem_zpowers_iff_of_sq_eq_one hsq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨η, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (flipAut_refl i j)],
    by rintro (rfl | rfl); exacts [⟨1, Or.inl rfl, rfl⟩, ⟨flipAut i, Or.inr rfl,
      flipAut_refl i j⟩]⟩

private def shiftFun (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | r k => r k
  | sr k => sr (k - m)
private lemma shiftFun_add (m n : ZMod 0) (g : DihedralGroup 0) :
    shiftFun (m + n) g = shiftFun m (shiftFun n g) := by
  rcases g with k | k
  · rfl
  · simp [shiftFun]; ring
private lemma shiftFun_zero (g : DihedralGroup 0) : shiftFun 0 g = g := by
  rcases g with k | k <;> simp [shiftFun]
private lemma shiftFun_mul (m : ZMod 0) (x y : DihedralGroup 0) :
    shiftFun m (x * y) = shiftFun m x * shiftFun m y := by
  rcases x with a | a <;> rcases y with b | b <;> simp [shiftFun] <;> ring

/-- Shift automorphism of `DihedralGroup 0` sending `r k ↦ r k` and `sr k ↦ sr (k - m)`. In
generator form, it fixes `rotGen ^ j` and sends `rotGen ^ j * reflGen ↦ rotGen ^ (j + m) * reflGen`.
-/
def shiftAut (m : ℤ) : MulAut (DihedralGroup 0) where
  toFun := shiftFun (Int.cast m)
  invFun := shiftFun (Int.cast (-m))
  left_inv g := by
    rw [← shiftFun_add, ← Int.cast_add, neg_add_cancel, Int.cast_zero, shiftFun_zero]
  right_inv g := by
    rw [← shiftFun_add, ← Int.cast_add, add_neg_cancel, Int.cast_zero, shiftFun_zero]
  map_mul' := shiftFun_mul (Int.cast m)
theorem shiftAut_def (m : ℤ) (g : DihedralGroup 0) :
    shiftAut m g = match g with | r k => r k | sr k => sr (k - (Int.cast m : ZMod 0)) := by
  rcases g with k | k <;> rfl

@[simp] theorem shiftAut_rotGen_zpow (m j : ℤ) : shiftAut m (rotGen ^ j) = rotGen ^ j := by
  rw [rotGen_zpow_eq_r, shiftAut_def]
@[simp] theorem shiftAut_rotGen (m : ℤ) : shiftAut m rotGen = rotGen := by
  simpa using shiftAut_rotGen_zpow m 1
@[simp] theorem shiftAut_refl (m j : ℤ) :
    shiftAut m (rotGen ^ j * reflGen) = rotGen ^ (j + m) * reflGen := by
  rw [rotGen_zpow_mul_reflGen, shiftAut_def, rotGen_zpow_mul_reflGen]
  dsimp only; congr 1; push_cast; ring
@[simp] theorem shiftAut_reflGen (m : ℤ) : shiftAut m reflGen = rotGen ^ m * reflGen := by
  simpa using shiftAut_refl m 0

/-- Composition law `shiftAut (m + n) = shiftAut m * shiftAut n`. -/
theorem shiftAut_add (m n : ℤ) : shiftAut (m + n) = shiftAut m * shiftAut n := by
  ext g
  change shiftFun (Int.cast (m + n)) g = shiftFun (Int.cast m) (shiftFun (Int.cast n) g)
  rw [Int.cast_add, shiftFun_add]

@[simp] theorem shiftAut_zero : shiftAut 0 = 1 := by
  ext g; change shiftFun (Int.cast 0) g = g; rw [Int.cast_zero, shiftFun_zero]

/-- The inverse of `shiftAut m` is `shiftAut (-m)`. -/
theorem shiftAut_symm (m : ℤ) : (shiftAut m).symm = shiftAut (-m) := MulEquiv.ext fun _ ↦ rfl

/-- No automorphism of `DihedralGroup 0` can map a nonzero power `rotGen ^ k` (infinite order) to
a reflection `rotGen ^ j * reflGen` (order `2`). -/
theorem mulAut_rotGen_zpow_ne_refl {k : ℤ} (hk : k ≠ 0) (j : ℤ) (η : MulAut (DihedralGroup 0)) :
    η (rotGen ^ k) ≠ rotGen ^ j * reflGen := by
  intro h
  have hsq : η ((rotGen ^ k) ^ (2 : ℕ)) = 1 := by rw [map_pow, h, refl_sq]
  have hpow : (rotGen ^ k) ^ (2 : ℕ) = 1 := η.injective (hsq.trans (map_one η).symm)
  rw [← zpow_natCast, ← zpow_mul, ← zpow_zero rotGen, rotGen_zpow_eq_rotGen_zpow_iff] at hpow
  omega

end Automorphisms

/-! ### 4. Finite Normal Subgroups, Reflection Centralizers, and Direct Indecomposability -/

section Structure

private lemma isOfFinOrder_of_mem_finite {K : Subgroup (DihedralGroup 0)} [Finite K]
    {x : DihedralGroup 0} (hx : x ∈ K) : IsOfFinOrder x := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hx⟩ : K))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩

/-- `DihedralGroup 0` has no nontrivial finite normal subgroups. -/
theorem eq_bot_of_normal_of_finite (K : Subgroup (DihedralGroup 0)) [K.Normal] [Finite K] :
    K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  rcases eq_rotGen_zpow_or_refl x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_cases hi : i = 0
    · subst hi; exact zpow_zero rotGen
    · exact absurd (isOfFinOrder_of_mem_finite hx) (not_isOfFinOrder_rotGen_zpow hi)
  · exfalso
    have hconj : rotGen * (rotGen ^ i * reflGen) * rotGen⁻¹ ∈ K :=
      ‹K.Normal›.conj_mem _ hx rotGen
    have hprod : (rotGen * (rotGen ^ i * reflGen) * rotGen⁻¹) * (rotGen ^ i * reflGen) ∈ K :=
      K.mul_mem hconj hx
    have hcalc : (rotGen * (rotGen ^ i * reflGen) * rotGen⁻¹) * (rotGen ^ i * reflGen) =
        rotGen ^ (2 : ℤ) := by
      have h1 : rotGen * (rotGen ^ i * reflGen) * rotGen⁻¹ = rotGen ^ (i + 2) * reflGen := by
        rw [show rotGen * (rotGen ^ i * reflGen) * rotGen⁻¹ =
            rotGen ^ (1 : ℤ) * (rotGen ^ i * reflGen) * rotGen ^ (-1 : ℤ) by
          rw [zpow_one, zpow_neg_one], rotGen_zpow_mul_refl_mul, refl_mul_rotGen_zpow]
        ring_nf
      rw [h1, refl_mul_refl]; ring_nf
    rw [hcalc] at hprod
    exact not_isOfFinOrder_rotGen_zpow (by decide) (isOfFinOrder_of_mem_finite hprod)

/-- The centralizer of `rotGen ^ i * reflGen` is `Subgroup.zpowers (rotGen ^ i * reflGen)`. -/
theorem centralizer_refl (i : ℤ) :
    Subgroup.centralizer ({rotGen ^ i * reflGen} : Set (DihedralGroup 0)) =
      Subgroup.zpowers (rotGen ^ i * reflGen) := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hcomm : rotGen ^ i * reflGen * g = g * (rotGen ^ i * reflGen) := hg _ rfl
    rcases eq_rotGen_zpow_or_refl g with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [refl_mul_rotGen_zpow, rotGen_zpow_mul_refl_mul, refl_inj] at hcomm
      have hk : k = 0 := by omega
      subst hk; rw [zpow_zero]; exact one_mem _
    · rw [refl_mul_refl, refl_mul_refl, rotGen_zpow_eq_rotGen_zpow_iff] at hcomm
      have hk : k = i := by omega
      subst hk; exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]

private lemma not_all_le_rotSubgroup_of_sup_eq_top {H K : Subgroup (DihedralGroup 0)}
    (hSup : H ⊔ K = ⊤) : ¬ (H ≤ rotSubgroup ∧ K ≤ rotSubgroup) := by
  rintro ⟨hH, hK⟩
  have hle : H ⊔ K ≤ rotSubgroup := sup_le hH hK
  rw [hSup, top_le_iff] at hle
  exact reflGen_notMem_rotSubgroup (hle ▸ Subgroup.mem_top reflGen)

private lemma le_zpowers_refl_of_commute {H K : Subgroup (DihedralGroup 0)}
    (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hNot : ¬ H ≤ rotSubgroup) :
    ∃ i : ℤ, rotGen ^ i * reflGen ∈ H ∧ K ≤ Subgroup.zpowers (rotGen ^ i * reflGen) := by
  obtain ⟨h, hhH, hhNot⟩ := IsConcreteLE.not_le_iff_exists.mp hNot
  obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp hhNot
  refine ⟨i, hhH, ?_⟩
  rw [← centralizer_refl i]
  intro k hk x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact hComm _ hhH k hk

private lemma eq_bot_of_not_le_rotSubgroup_of_sup_eq_top_of_commute
    {H K : Subgroup (DihedralGroup 0)} (hSup : H ⊔ K = ⊤)
    (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hNot : ¬ H ≤ rotSubgroup) : K = ⊥ := by
  obtain ⟨i, _, hKle⟩ := le_zpowers_refl_of_commute hComm hNot
  have hKfin : Finite K := by
    have hsub : (K : Set (DihedralGroup 0)) ⊆ {1, rotGen ^ i * reflGen} := fun _ hk ↦
      (Subgroup.mem_zpowers_iff_of_orderOf_eq_two (orderOf_refl i)).mp (hKle hk)
    exact (Set.Finite.subset (Set.toFinite {1, rotGen ^ i * reflGen}) hsub).to_subtype
  have hHnorm : H ≤ Subgroup.normalizer (K : Set (DihedralGroup 0)) :=
    le_trans (fun x hx y hy ↦ (hComm x hx y hy).eq.symm)
      (Subgroup.centralizer_le_normalizer (K : Set (DihedralGroup 0)))
  have hnormTop : Subgroup.normalizer (K : Set (DihedralGroup 0)) = ⊤ :=
    eq_top_iff.mpr (hSup ▸ sup_le hHnorm Subgroup.le_normalizer)
  have hKnorm : K.Normal := ⟨fun k hk g ↦
    (Subgroup.mem_normalizer_iff.mp (hnormTop ▸ Subgroup.mem_top g) k).mp hk⟩
  exact eq_bot_of_normal_of_finite K

/-- `DihedralGroup 0` admits no nontrivial internal direct product decomposition (using
`H ⊔ K = ⊤` and elementwise commutation). -/
theorem eq_bot_or_eq_bot_of_sup_eq_top_of_commute {H K : Subgroup (DihedralGroup 0)}
    (hSup : H ⊔ K = ⊤) (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : H = ⊥ ∨ K = ⊥ := by
  by_cases hH : H ≤ rotSubgroup
  · by_cases hK : K ≤ rotSubgroup
    · exact absurd ⟨hH, hK⟩ (not_all_le_rotSubgroup_of_sup_eq_top hSup)
    · refine Or.inl (eq_bot_of_not_le_rotSubgroup_of_sup_eq_top_of_commute
        (by rwa [sup_comm]) (fun k hk h hh ↦ (hComm h hh k hk).symm) hK)
  · exact Or.inr (eq_bot_of_not_le_rotSubgroup_of_sup_eq_top_of_commute hSup hComm hH)

private lemma eq_bot_of_not_le_rotSubgroup_of_inf_eq_bot_of_commute
    {H K : Subgroup (DihedralGroup 0)} (hInf : H ⊓ K = ⊥)
    (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hNot : ¬ H ≤ rotSubgroup) : K = ⊥ := by
  obtain ⟨i, hhH, hKle⟩ := le_zpowers_refl_of_commute hComm hNot
  rw [Subgroup.eq_bot_iff_forall]; intro k hkK
  rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two (orderOf_refl i)).mp (hKle hkK) with
    rfl | rfl
  · rfl
  · exfalso
    have hbot : rotGen ^ i * reflGen ∈ (⊥ : Subgroup (DihedralGroup 0)) := hInf ▸ ⟨hhH, hkK⟩
    exact refl_notMem_rotSubgroup i (Subgroup.mem_bot.mp hbot ▸ one_mem rotSubgroup)

/-- `DihedralGroup 0` is directly indecomposable: any internal direct product decomposition
`H ⊓ K = ⊥`, `(H : Set _) * (K : Set _) = Set.univ`, `∀ h ∈ H, ∀ k ∈ K, Commute h k`
forces `H = ⊥ ∨ K = ⊥`. -/
theorem eq_bot_or_eq_bot_of_isInternalDirectProduct {H K : Subgroup (DihedralGroup 0)}
    (hInf : H ⊓ K = ⊥)
    (hMul : (H : Set (DihedralGroup 0)) * (K : Set (DihedralGroup 0)) = Set.univ)
    (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : H = ⊥ ∨ K = ⊥ := by
  have hSup : H ⊔ K = ⊤ :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hInf) hMul).sup_eq_top
  by_cases hH : H ≤ rotSubgroup
  · by_cases hK : K ≤ rotSubgroup
    · exact absurd ⟨hH, hK⟩ (not_all_le_rotSubgroup_of_sup_eq_top hSup)
    · refine Or.inl (eq_bot_of_not_le_rotSubgroup_of_inf_eq_bot_of_commute
        (inf_comm H K ▸ hInf) (fun k hk h hh ↦ (hComm h hh k hk).symm) hK)
  · exact Or.inr (eq_bot_of_not_le_rotSubgroup_of_inf_eq_bot_of_commute hInf hComm hH)

/-- No internal direct product decomposition of `DihedralGroup 0` can have both factors proper. -/
theorem not_lt_top_of_isInternalDirectProduct {H K : Subgroup (DihedralGroup 0)}
    (hInf : H ⊓ K = ⊥)
    (hMul : (H : Set (DihedralGroup 0)) * (K : Set (DihedralGroup 0)) = Set.univ)
    (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : ¬ (H < ⊤ ∧ K < ⊤) := by
  rintro ⟨hH, hK⟩
  have hSup : H ⊔ K = ⊤ :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hInf) hMul).sup_eq_top
  rcases eq_bot_or_eq_bot_of_isInternalDirectProduct hInf hMul hComm with rfl | rfl
  · exact hK.ne (bot_sup_eq K ▸ hSup)
  · exact hH.ne (sup_bot_eq H ▸ hSup)

/-- No pair of commuting subgroups generating `DihedralGroup 0` can have both factors proper. -/
theorem not_lt_top_of_sup_eq_top_of_commute {H K : Subgroup (DihedralGroup 0)}
    (hSup : H ⊔ K = ⊤) (hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : ¬ (H < ⊤ ∧ K < ⊤) := by
  rintro ⟨hH, hK⟩
  rcases eq_bot_or_eq_bot_of_sup_eq_top_of_commute hSup hComm with rfl | rfl
  · exact hK.ne (bot_sup_eq K ▸ hSup)
  · exact hH.ne (sup_bot_eq H ▸ hSup)

end Structure

end Papers.arxiv_2305_08608

end
