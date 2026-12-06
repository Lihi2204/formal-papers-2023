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

public import PaperLib.Algebra.SchurRing.Defs
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2305_08608.InfiniteDihedral

import PaperLib.Algebra.SchurRing.Abelian
import PaperLib.Algebra.SchurRing.Stabilizer
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Criteria for the Rotation Subgroup to be an `A`-Subgroup

This module formalizes Proposition 1.1 of Chen--He--Wu (`arXiv:2305.08608`), giving sufficient
conditions for the infinite cyclic rotation subgroup `⟨z⟩ = rotSubgroup` of the infinite dihedral
group `DihedralGroup 0` to be an `A`-subgroup of a Schur ring `A : Algebra.SchurRing F
(DihedralGroup 0)` over a characteristic-zero field `F`.

## Main declarations

* `Papers.arxiv_2305_08608.prop_1_1_i`: if the basic set `A.basicSet rotGen` containing `rotGen`
  is contained in `rotSubgroup`, then `rotSubgroup` is an `A`-subgroup.
* `Papers.arxiv_2305_08608.prop_1_1_ii`: if `A.basicSet rotGen` contains at least one
  reflection `rotGen ^ i * reflGen`, then it contains at least two distinct reflections.
* `Papers.arxiv_2305_08608.oddSquareSet`: the set of elements with odd coefficient in
  `(simpleQuantity ℤ C) ^ 2`.
* `Papers.arxiv_2305_08608.prop_1_1_iii_basicSetOf`: if the reflection-exponent difference in
  `C := A.basicSet rotGen` has an odd maximum and minimum distinct-pair gap `> 2`, then
  `rotSubgroup` is an `A`-subgroup (via `oddSquareSet C`).
* `Papers.arxiv_2305_08608.false_of_prop_1_1_iii_basicSetOf_hyps`: shows that the hypotheses of
  `prop_1_1_iii_basicSetOf` are uninhabited in characteristic zero.
* `Papers.arxiv_2305_08608.false_of_odd_global_max_refl_diff`: shows that no Schur ring over
  `DihedralGroup 0` in characteristic zero admits an odd global maximum reflection-exponent
  difference `l`.
* `Papers.arxiv_2305_08608.global_min_refl_diff_without_ne_eq_zero`: shows that without `i ≠ j`,
  the global minimum of `|i - j|` over same-basic-set reflections is always `0`.
* `Papers.arxiv_2305_08608.prop_1_1_iii`: global criterion over all basic sets `D ∈ A.basicSets`
  matching Proposition 1.1(iii) (`l`, `t` with `i ≠ j`, `Odd l`, `2 < t`).

## Source correspondence

* `main.tex` (`arXiv:2305.08608v1`):
  - Section 1 (`Introduction`), Proposition 1.1 (lines 254–272).
  - Section 3 (`Proof of the main Results`), Proof of Proposition 1.1 (lines 436–504).

## Formalization Notes

In `main.tex:260-272`, Proposition 1.1(iii) defines `l` and `t` globally over `D ∈ A.basicSets`
without writing `i ≠ j` in `t` (without `i ≠ j`, `t = 0` always, as proved in
`global_min_refl_diff_without_ne_eq_zero`), while `main.tex:470-504` argues locally on
`C := A.basicSet rotGen`. Both the global hypotheses (`prop_1_1_iii`) and the `C`-local
hypotheses (`prop_1_1_iii_basicSetOf`) are uninhabited in characteristic zero (proved in
`false_of_odd_global_max_refl_diff` and `false_of_prop_1_1_iii_basicSetOf_hyps`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2305_08608

open DihedralGroup Algebra.SchurRing

section Helpers

private lemma isASet_not_dvd_int_coeff {F G : Type*} [Field F] [CharZero F] [Group G]
    (A : Algebra.SchurRing F G) {β : MonoidAlgebra ℤ G}
    (hβ : MonoidAlgebra.mapRingHom G (Int.castRingHom F) β ∈ A) (m : ℤ) :
    A.IsASet {g : G | ¬ (m ∣ β.coeff g)} := by
  have hset : {g : G | ¬ (m ∣ β.coeff g)} =
      ⋃ k : {k : ℤ // k ≠ 0 ∧ ¬ (m ∣ k)},
        {g : G | (MonoidAlgebra.mapRingHom G (Int.castRingHom F) β).coeff g =
          ((k.1 : ℤ) : F)} := by
    ext g
    have hcoeff : ∀ k : ℤ,
        (MonoidAlgebra.mapRingHom G (Int.castRingHom F) β).coeff g = ((k : ℤ) : F) ↔
          β.coeff g = k := fun k ↦ by
      rw [MonoidAlgebra.coeff_mapRingHom, eq_intCast, Int.cast_inj]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, hcoeff]
    constructor
    · intro hndvd
      have hne : β.coeff g ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero m)
      exact ⟨β.coeff g, ⟨hne, hndvd⟩, rfl⟩
    · rintro ⟨k, ⟨_, hndvd⟩, hEq⟩
      exact hEq ▸ hndvd
  rw [hset]
  exact A.isASet_iUnion fun k ↦ A.isASet_coeff_eq hβ (Int.cast_ne_zero.mpr k.2.1)

private lemma mapRingHom_intCast_simpleQuantity {F G : Type*} [Ring F] [Monoid G]
    (D : Finset G) :
    MonoidAlgebra.mapRingHom G (Int.castRingHom F) (simpleQuantity ℤ D) = simpleQuantity F D := by
  simp only [simpleQuantity_def, map_sum, MonoidAlgebra.mapRingHom_single, eq_intCast,
    Int.cast_one]

private lemma dual_eq_self_of_refl_mem {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {D : Finset (DihedralGroup 0)} (hD : D ∈ A.basicSets) {i : ℤ}
    (hmem : rotGen ^ i * reflGen ∈ D) : dual D = D := by
  have hdual_mem : dual D ∈ A.basicSets := A.dual_mem_basicSets D hD
  have hr_dual : rotGen ^ i * reflGen ∈ dual D := by
    rw [mem_dual, refl_inv]
    exact hmem
  exact (A.basicSet_eq_of_mem hdual_mem hr_dual).symm.trans (A.basicSet_eq_of_mem hD hmem)

private lemma mul_refl_eq_refl_mul_inv {b : DihedralGroup 0}
    (hb : b ∈ rotSubgroup) (i : ℤ) :
    b * (rotGen ^ i * reflGen) = (rotGen ^ i * reflGen) * b⁻¹ := by
  rcases mem_rotSubgroup_iff.mp hb with ⟨k, rfl⟩
  rw [← zpow_neg, rotGen_zpow_mul_refl_mul, refl_mul_rotGen_zpow]
  congr 2; ring

private lemma commute_simpleQuantity_single_refl {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    (hBdual : dual B = B) (i : ℤ) :
    Commute (simpleQuantity ℤ B) (MonoidAlgebra.single (rotGen ^ i * reflGen) (1 : ℤ)) := by
  unfold Commute SemiconjBy
  rw [simpleQuantity_def, Finset.sum_mul, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  calc ∑ b ∈ B, MonoidAlgebra.single (b * (rotGen ^ i * reflGen)) (1 : ℤ)
      = ∑ b ∈ B, MonoidAlgebra.single ((rotGen ^ i * reflGen) * b⁻¹) (1 : ℤ) :=
        Finset.sum_congr rfl fun b hb ↦ by rw [mul_refl_eq_refl_mul_inv (hBsub hb) i]
    _ = ∑ b ∈ dual B, MonoidAlgebra.single ((rotGen ^ i * reflGen) * b) (1 : ℤ) := by
        rw [dual_def, Finset.sum_map]; rfl
    _ = ∑ b ∈ B, MonoidAlgebra.single ((rotGen ^ i * reflGen) * b) (1 : ℤ) := by rw [hBdual]

private lemma commute_simpleQuantity_rot_refl {B R : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    (hBdual : dual B = B) (hRsub : ∀ r ∈ R, r ∉ rotSubgroup) :
    Commute (simpleQuantity ℤ B) (simpleQuantity ℤ R) := by
  rw [simpleQuantity_def]
  refine Commute.sum_right _ _ _ fun r hr ↦ ?_
  obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub r hr)
  exact commute_simpleQuantity_single_refl hBsub hBdual i

private lemma injOn_pow_of_subset_rotSubgroup {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    {n : ℕ} (hn : n ≠ 0) :
    Set.InjOn (fun x : DihedralGroup 0 ↦ x ^ n) (B : Set (DihedralGroup 0)) := by
  intro x hx y hy hxy
  rcases mem_rotSubgroup_iff.mp (hBsub hx) with ⟨a, rfl⟩
  rcases mem_rotSubgroup_iff.mp (hBsub hy) with ⟨b, rfl⟩
  dsimp only at hxy
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    rotGen_zpow_eq_rotGen_zpow_iff] at hxy
  rw [mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn) hxy]

private lemma notMem_image_pow_of_subset_rotSubgroup {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    (n : ℕ) (i : ℤ) :
    rotGen ^ i * reflGen ∉ B.image (fun x : DihedralGroup 0 ↦ x ^ n) := by
  classical
  rw [Finset.mem_image]
  rintro ⟨b, hb, hEq⟩
  rcases mem_rotSubgroup_iff.mp (hBsub hb) with ⟨m, rfl⟩
  rw [← zpow_natCast, ← zpow_mul] at hEq
  exact rotGen_zpow_ne_refl (m * n) i hEq

private lemma commute_exists_add_pow_prime_eq {G : Type*} [Monoid G] {p : ℕ} (hp : p.Prime)
    {x y : MonoidAlgebra ℤ G} (hxy : Commute x y) :
    ∃ δ : MonoidAlgebra ℤ G, (x + y) ^ p = x ^ p + y ^ p + (p : ℤ) • δ := by
  obtain ⟨r, hr⟩ := hxy.exists_add_pow_prime_eq hp
  refine ⟨x * y * r, ?_⟩
  rw [hr, natCast_zsmul, nsmul_eq_mul]
  simp only [mul_assoc]

private lemma exists_simpleQuantity_pow_eq_image_add_zsmul {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    {p : ℕ} (hp : p.Prime) :
    ∃ δ : MonoidAlgebra ℤ (DihedralGroup 0),
      (simpleQuantity ℤ B) ^ p =
        simpleQuantity ℤ (by classical exact B.image (fun x ↦ x ^ p)) + (p : ℤ) • δ := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp [hp.ne_zero]⟩
  | insert a s has ih =>
    have hs_sub : (s : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)) :=
      fun x hx ↦ hBsub (Finset.mem_insert_of_mem hx)
    obtain ⟨δ₂, hδ₂⟩ := ih hs_sub
    have hcomm : Commute (MonoidAlgebra.single a (1 : ℤ)) (simpleQuantity ℤ s) := by
      rw [simpleQuantity_def]
      refine Commute.sum_right _ _ _ fun b hb ↦ ?_
      rcases mem_rotSubgroup_iff.mp (hBsub (Finset.mem_insert_self a s)) with ⟨k, rfl⟩
      rcases mem_rotSubgroup_iff.mp (hs_sub hb) with ⟨m, rfl⟩
      rw [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        ← zpow_add, ← zpow_add, add_comm]
    obtain ⟨δ₁, hδ₁⟩ := commute_exists_add_pow_prime_eq hp hcomm
    have hs_ins : simpleQuantity ℤ (insert a s) =
        MonoidAlgebra.single a (1 : ℤ) + simpleQuantity ℤ s := by
      rw [simpleQuantity_def, simpleQuantity_def, Finset.sum_insert has]
    have hinj : Set.InjOn (fun x : DihedralGroup 0 ↦ x ^ p) ((insert a s : Finset _) : Set _) :=
      injOn_pow_of_subset_rotSubgroup hBsub hp.ne_zero
    have hap_not : a ^ p ∉ s.image (fun x : DihedralGroup 0 ↦ x ^ p) := by
      rw [Finset.mem_image]
      rintro ⟨b, hb, hEq⟩
      exact has ((hinj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) hEq.symm) ▸ hb)
    have himg : simpleQuantity ℤ ((insert a s).image (fun x ↦ x ^ p)) =
        MonoidAlgebra.single (a ^ p) (1 : ℤ) +
          simpleQuantity ℤ (s.image (fun x ↦ x ^ p)) := by
      rw [Finset.image_insert, simpleQuantity_def, simpleQuantity_def, Finset.sum_insert hap_not]
    refine ⟨δ₁ + δ₂, ?_⟩
    rw [hs_ins, hδ₁, MonoidAlgebra.single_pow, one_pow, hδ₂, himg, smul_add]
    abel

private lemma odd_coeff_simpleQuantity_sq_of_mem_image {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    {g : DihedralGroup 0} (hg : g ∈ by classical exact B.image (fun x ↦ x ^ 2)) :
    ¬ ((2 : ℤ) ∣ ((simpleQuantity ℤ B) ^ 2).coeff g) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_simpleQuantity_pow_eq_image_add_zsmul hBsub Nat.prime_two
  have hcoeff : ((simpleQuantity ℤ B) ^ 2).coeff g = 1 + (2 : ℤ) * δ.coeff g := by
    rw [hδ, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat, coeff_simpleQuantity_of_mem hg]
  rw [hcoeff]
  omega

private lemma even_coeff_simpleQuantity_sq_of_odd_zpow {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0))) {l : ℤ}
    (hl : Odd l) :
    (2 : ℤ) ∣ ((simpleQuantity ℤ B) ^ 2).coeff (rotGen ^ l) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_simpleQuantity_pow_eq_image_add_zsmul hBsub Nat.prime_two
  have hnot : rotGen ^ l ∉ B.image (fun x : DihedralGroup 0 ↦ x ^ 2) := by
    rw [Finset.mem_image]
    rintro ⟨b, hb, hEq⟩
    rcases mem_rotSubgroup_iff.mp (hBsub hb) with ⟨m, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, rotGen_zpow_eq_rotGen_zpow_iff] at hEq
    rcases hl with ⟨k, rfl⟩; omega
  rw [hδ, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat,
    coeff_simpleQuantity_of_notMem hnot, zero_add]
  exact ⟨δ.coeff (rotGen ^ l), rfl⟩

private lemma coeff_simpleQuantity_sq_refl_eq_zero_of_notMem_rotSubgroup
    {R : Finset (DihedralGroup 0)} (hRsub : ∀ r ∈ R, r ∉ rotSubgroup)
    {g : DihedralGroup 0} (hg : g ∉ rotSubgroup) :
    ((simpleQuantity ℤ R) ^ 2).coeff g = 0 := by
  classical
  rw [sq, simpleQuantity_mul_coeff, Finset.filter_eq_empty_iff.mpr ?_, Finset.card_empty,
    Nat.cast_zero]
  rintro ⟨r₁, r₂⟩ hr hmul
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hr
  obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub r₁ hr₁)
  obtain ⟨j, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub r₂ hr₂)
  rw [refl_mul_refl] at hmul
  exact hg (hmul ▸ rotGen_zpow_mem_rotSubgroup (i - j))

private lemma coeff_simpleQuantity_sq_rot_eq_zero_of_notMem_rotSubgroup
    {B : Finset (DihedralGroup 0)}
    (hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)))
    {g : DihedralGroup 0} (hg : g ∉ rotSubgroup) :
    ((simpleQuantity ℤ B) ^ 2).coeff g = 0 := by
  classical
  rw [sq, simpleQuantity_mul_coeff, Finset.filter_eq_empty_iff.mpr ?_, Finset.card_empty,
    Nat.cast_zero]
  rintro ⟨b₁, b₂⟩ hb hmul
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
  exact hg (hmul ▸ rotSubgroup.mul_mem (hBsub hb₁) (hBsub hb₂))

private lemma coeff_simpleQuantity_refl_sq_eq_one_of_bounds {R : Finset (DihedralGroup 0)}
    (hRsub : ∀ r ∈ R, r ∉ rotSubgroup) {m_min m_max : ℤ}
    (hmin_mem : rotGen ^ m_min * reflGen ∈ R) (hmax_mem : rotGen ^ m_max * reflGen ∈ R)
    (hle : ∀ k : ℤ, rotGen ^ k * reflGen ∈ R → m_min ≤ k ∧ k ≤ m_max) :
    ((simpleQuantity ℤ R) ^ 2).coeff (rotGen ^ (m_max - m_min)) = 1 := by
  classical
  rw [sq, simpleQuantity_mul_coeff]
  have hsing : (R ×ˢ R).filter (fun p ↦ p.1 * p.2 = rotGen ^ (m_max - m_min)) =
      {(rotGen ^ m_max * reflGen, rotGen ^ m_min * reflGen)} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmax_mem, hmin_mem⟩, refl_mul_refl m_max m_min⟩, ?_⟩
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub x hx)
    obtain ⟨j, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub y hy)
    rw [refl_mul_refl, rotGen_zpow_eq_rotGen_zpow_iff] at hxy
    have hi := (hle i hx).2
    have hj := (hle j hy).1
    have hi_eq : i = m_max := by omega
    have hj_eq : j = m_min := by omega
    subst hi_eq hj_eq
    rfl
  rw [hsing, Finset.card_singleton, Nat.cast_one]

private lemma coeff_simpleQuantity_refl_sq_eq_zero_of_gap_gt_two {R : Finset (DihedralGroup 0)}
    (hRsub : ∀ r ∈ R, r ∉ rotSubgroup)
    (hgap : ∀ i j : ℤ, i ≠ j → rotGen ^ i * reflGen ∈ R → rotGen ^ j * reflGen ∈ R →
      2 < |i - j|) :
    ((simpleQuantity ℤ R) ^ 2).coeff (rotGen ^ (2 : ℤ)) = 0 := by
  classical
  rw [sq, simpleQuantity_mul_coeff]
  have hempty : (R ×ˢ R).filter (fun p ↦ p.1 * p.2 = rotGen ^ (2 : ℤ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy_mem hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy_mem
    obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub x hx)
    obtain ⟨j, rfl⟩ := notMem_rotSubgroup_iff.mp (hRsub y hy)
    rw [refl_mul_refl, rotGen_zpow_eq_rotGen_zpow_iff] at hxy
    have hne : i ≠ j := by omega
    have hlt := hgap i j hne hx hy
    rw [show i - j = 2 from hxy, abs_of_pos (by omega)] at hlt
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]

end Helpers

/-! ### 1. Proposition 1.1 (i) and (ii) -/

section PartsOneAndTwo

/-- If the basic set `A.basicSet rotGen` containing `rotGen` lies in `rotSubgroup`, then
`rotSubgroup` is an `A`-subgroup. -/
theorem prop_1_1_i {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hC : (A.basicSet rotGen : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0))) :
    A.IsASubgroup rotSubgroup := by
  have hCset : A.IsASet (A.basicSet rotGen : Set (DihedralGroup 0)) :=
    A.isASet_basicSet rotGen
  have hcl_sub : Subgroup.closure (A.basicSet rotGen : Set (DihedralGroup 0)) = rotSubgroup := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; exact hC
    · rw [rotSubgroup_def, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (A.mem_basicSet_self rotGen)
  exact hcl_sub ▸ A.isASubgroup_closure_of_isASet hCset

/-- If `A.basicSet rotGen` contains at least one reflection `rotGen ^ i * reflGen`, then it
contains at least two distinct reflections `rotGen ^ i * reflGen` and `rotGen ^ j * reflGen`
(`i ≠ j`). -/
theorem prop_1_1_ii {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hrefl : ∃ i : ℤ, rotGen ^ i * reflGen ∈ A.basicSet rotGen) :
    ∃ i j : ℤ, i ≠ j ∧ rotGen ^ i * reflGen ∈ A.basicSet rotGen ∧
      rotGen ^ j * reflGen ∈ A.basicSet rotGen := by
  classical
  by_contra hnot
  obtain ⟨i, hrC⟩ := hrefl
  let C : Finset (DihedralGroup 0) := A.basicSet rotGen
  let r : DihedralGroup 0 := rotGen ^ i * reflGen
  have hCmem : C ∈ A.basicSets := A.basicSet_mem rotGen
  have hCdual : dual C = C := dual_eq_self_of_refl_mem A hCmem hrC
  let B : Finset (DihedralGroup 0) := C.erase r
  have hr_not_B : r ∉ B := Finset.notMem_erase r C
  have hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)) := by
    intro g hg
    rw [Finset.mem_coe, Finset.mem_erase] at hg
    by_contra hg_not
    obtain ⟨j, rfl⟩ := notMem_rotSubgroup_iff.mp hg_not
    have hj_ne : i ≠ j := fun hij ↦ hg.1 (hij ▸ rfl)
    exact hnot ⟨i, j, hj_ne, hrC, hg.2⟩
  have hBdual : dual B = B := by
    ext g; simp only [B, mem_dual, Finset.mem_erase]
    have hinv_mem : g⁻¹ ∈ C ↔ g ∈ C := by rw [← mem_dual, hCdual]
    have hinv_ne : g⁻¹ ≠ r ↔ g ≠ r :=
      ⟨fun h heq ↦ h (by rw [heq]; exact refl_inv i),
        fun h heq ↦ h (by rw [← inv_inv g, heq]; exact refl_inv i)⟩
    exact and_congr hinv_ne hinv_mem
  have hcomm := commute_simpleQuantity_single_refl hBsub hBdual i
  have hC_eq_ins : insert r B = C := Finset.insert_erase hrC
  have hC_sq : simpleQuantity ℤ C = simpleQuantity ℤ B + MonoidAlgebra.single r (1 : ℤ) := by
    rw [← hC_eq_ins, simpleQuantity_def, simpleQuantity_def, Finset.sum_insert hr_not_B, add_comm]
  have hrot_pow_mem : ∀ p : ℕ, p.Prime → Odd p → rotGen ^ (p : ℤ) ∈ C := by
    intro p hp hp_odd
    obtain ⟨δ₁, hδ₁⟩ := commute_exists_add_pow_prime_eq hp hcomm
    obtain ⟨δ₂, hδ₂⟩ := exists_simpleQuantity_pow_eq_image_add_zsmul hBsub hp
    have hr_not_powB := notMem_image_pow_of_subset_rotSubgroup hBsub p i
    have hpowC_eq : C.image (fun x : DihedralGroup 0 ↦ x ^ p) =
        insert r (B.image (fun x : DihedralGroup 0 ↦ x ^ p)) := by
      rw [← hC_eq_ins, Finset.image_insert, refl_pow_odd hp_odd i]
    have hpowC_sq : simpleQuantity ℤ (C.image (fun x : DihedralGroup 0 ↦ x ^ p)) =
        simpleQuantity ℤ (B.image (fun x : DihedralGroup 0 ↦ x ^ p)) +
          MonoidAlgebra.single r (1 : ℤ) := by
      rw [hpowC_eq, simpleQuantity_def, simpleQuantity_def, Finset.sum_insert hr_not_powB,
        add_comm]
    have hpow_eq : (simpleQuantity ℤ C) ^ p =
        simpleQuantity ℤ (C.image (fun x : DihedralGroup 0 ↦ x ^ p)) + (p : ℤ) • (δ₁ + δ₂) := by
      rw [hC_sq, hδ₁, hδ₂, MonoidAlgebra.single_pow, one_pow, refl_pow_odd hp_odd i, hpowC_sq,
        smul_add]; abel
    have hmemA : MonoidAlgebra.mapRingHom (DihedralGroup 0) (Int.castRingHom F)
        ((simpleQuantity ℤ C) ^ p) ∈ A := by
      rw [map_pow, mapRingHom_intCast_simpleQuantity, ← A.mem_toSubalgebra]
      exact A.toSubalgebra.pow_mem
        ((A.mem_toSubalgebra).mpr (A.simpleQuantity_mem_of_mem_basicSets hCmem)) p
    have hS_aset := isASet_not_dvd_int_coeff A hmemA (p : ℤ)
    have hp_not_dvd_one : ¬ ((p : ℤ) ∣ 1) := fun hdvd ↦ by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | _
      · exact hp.ne_one (Int.ofNat.inj h1)
      · omega
    have hS_eq : {g : DihedralGroup 0 | ¬ ((p : ℤ) ∣ ((simpleQuantity ℤ C) ^ p).coeff g)} =
        (C.image (fun x : DihedralGroup 0 ↦ x ^ p) : Set (DihedralGroup 0)) := by
      ext g; rw [Set.mem_ofPred_eq, Finset.mem_coe]
      have hcoeff : ((simpleQuantity ℤ C) ^ p).coeff g =
          (simpleQuantity ℤ (C.image (fun x : DihedralGroup 0 ↦ x ^ p))).coeff g +
            (p : ℤ) * (δ₁ + δ₂).coeff g := by
        rw [hpow_eq, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, smul_eq_mul]
      have hdvd_iff : (p : ℤ) ∣ ((simpleQuantity ℤ C) ^ p).coeff g ↔
          (p : ℤ) ∣ (simpleQuantity ℤ (C.image (fun x : DihedralGroup 0 ↦ x ^ p))).coeff g := by
        rw [hcoeff]
        exact ⟨fun h ↦ by simpa using dvd_sub h (dvd_mul_right (p : ℤ) ((δ₁ + δ₂).coeff g)),
          fun h ↦ dvd_add h (dvd_mul_right (p : ℤ) _)⟩
      rw [hdvd_iff]
      by_cases hg : g ∈ C.image (fun x : DihedralGroup 0 ↦ x ^ p)
      · rw [coeff_simpleQuantity_of_mem hg]; exact ⟨fun _ ↦ hg, fun _ ↦ hp_not_dvd_one⟩
      · rw [coeff_simpleQuantity_of_notMem hg]
        exact ⟨fun h ↦ absurd (dvd_zero (p : ℤ)) h, fun h ↦ absurd h hg⟩
    have hr_mem_powC : r ∈ C.image (fun x : DihedralGroup 0 ↦ x ^ p) := by
      rw [hpowC_eq]; exact Finset.mem_insert_self r _
    have hC_sub_pow : C ⊆ C.image (fun x : DihedralGroup 0 ↦ x ^ p) := by
      have hsub := (hS_eq ▸ hS_aset) r hr_mem_powC
      rwa [A.basicSet_eq_of_mem hCmem hrC, Finset.coe_subset] at hsub
    rw [Finset.eq_of_subset_of_card_le hC_sub_pow Finset.card_image_le, Finset.mem_image]
    exact ⟨rotGen, A.mem_basicSet_self rotGen, zpow_natCast rotGen p⟩
  have hfin_primes : ({p : ℕ | p.Prime ∧ Odd p} : Set ℕ).Finite := by
    refine (C.finite_toSet.preimage (f := fun p : ℕ ↦ rotGen ^ (p : ℤ)) ?_).subset
      fun p hp ↦ hrot_pow_mem p hp.1 hp.2
    intro p₁ _ p₂ _ hEq; exact Nat.cast_injective (rotGen_zpow_injective hEq)
  obtain ⟨N, hN⟩ := hfin_primes.bddAbove
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (N + 1) 3)
  have hp_odd : Odd p := hp.eq_two_or_odd.elim (fun h ↦ by omega) Nat.odd_iff.mpr
  have hp_le : p ≤ N := hN ⟨hp, hp_odd⟩
  omega

end PartsOneAndTwo

/-! ### 2. Odd-Square Set and Proposition 1.1 (iii) -/

section PartThree

/-- The subset of `DihedralGroup 0` where `(simpleQuantity ℤ C) ^ 2` has odd coefficient. -/
@[expose] def oddSquareSet (C : Finset (DihedralGroup 0)) : Set (DihedralGroup 0) :=
  {g : DihedralGroup 0 | ¬ ((2 : ℤ) ∣ ((simpleQuantity ℤ C) ^ 2).coeff g)}

/-- Defining equation for `oddSquareSet`. -/
theorem oddSquareSet_def (C : Finset (DihedralGroup 0)) :
    oddSquareSet C = {g : DihedralGroup 0 | ¬ ((2 : ℤ) ∣ ((simpleQuantity ℤ C) ^ 2).coeff g)} :=
  rfl

/-- Membership characterization for `oddSquareSet`. -/
@[simp]
theorem mem_oddSquareSet {C : Finset (DihedralGroup 0)} {g : DihedralGroup 0} :
    g ∈ oddSquareSet C ↔ ¬ ((2 : ℤ) ∣ ((simpleQuantity ℤ C) ^ 2).coeff g) := Iff.rfl

private lemma isASet_oddSquareSet {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {D : Finset (DihedralGroup 0)} (hD : D ∈ A.basicSets) :
    A.IsASet (oddSquareSet D) := by
  have hmem : MonoidAlgebra.mapRingHom (DihedralGroup 0) (Int.castRingHom F)
      ((simpleQuantity ℤ D) ^ 2) ∈ A := by
    rw [map_pow, mapRingHom_intCast_simpleQuantity, ← A.mem_toSubalgebra]
    exact A.toSubalgebra.pow_mem
      ((A.mem_toSubalgebra).mpr (A.simpleQuantity_mem_of_mem_basicSets hD)) 2
  exact isASet_not_dvd_int_coeff A hmem 2

private lemma oddSquareSet_decompose {D : Finset (DihedralGroup 0)} (hDdual : dual D = D) :
    ∃ B R : Finset (DihedralGroup 0),
      (∀ x, x ∈ B ↔ x ∈ D ∧ x ∈ rotSubgroup) ∧
      (∀ x, x ∈ R ↔ x ∈ D ∧ x ∉ rotSubgroup) ∧
      (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)) ∧
      (∀ r ∈ R, r ∉ rotSubgroup) ∧
      (simpleQuantity ℤ D) ^ 2 = (simpleQuantity ℤ B) ^ 2 + (simpleQuantity ℤ R) ^ 2 +
        (2 : ℤ) • (simpleQuantity ℤ B * simpleQuantity ℤ R) := by
  classical
  let B : Finset (DihedralGroup 0) := D.filter (· ∈ rotSubgroup)
  let R : Finset (DihedralGroup 0) := D.filter (· ∉ rotSubgroup)
  have hBmem : ∀ x, x ∈ B ↔ x ∈ D ∧ x ∈ rotSubgroup := fun x ↦ Finset.mem_filter
  have hRmem : ∀ x, x ∈ R ↔ x ∈ D ∧ x ∉ rotSubgroup := fun x ↦ Finset.mem_filter
  have hBsub : (B : Set (DihedralGroup 0)) ⊆ (rotSubgroup : Set (DihedralGroup 0)) :=
    fun x hx ↦ ((hBmem x).mp hx).2
  have hRsub : ∀ r ∈ R, r ∉ rotSubgroup := fun r hr ↦ ((hRmem r).mp hr).2
  have hBdual : dual B = B := by
    ext g; simp only [mem_dual, hBmem, inv_mem_iff]; rw [← mem_dual, hDdual]
  have hcomm := commute_simpleQuantity_rot_refl hBsub hBdual hRsub
  have hdisj : Disjoint B R := Finset.disjoint_left.mpr fun x hxB hxR ↦ hRsub x hxR (hBsub hxB)
  have hunion : B ∪ R = D := by ext x; simp only [Finset.mem_union, hBmem, hRmem]; tauto
  refine ⟨B, R, hBmem, hRmem, hBsub, hRsub, ?_⟩
  rw [← hunion, simpleQuantity_union_of_disjoint hdisj, sq, add_mul, mul_add, mul_add, hcomm.eq,
    ← sq, ← sq, two_zsmul]
  abel

private lemma oddSquareSet_subset_rotSubgroup {D : Finset (DihedralGroup 0)} (hDdual : dual D = D) :
    oddSquareSet D ⊆ (rotSubgroup : Set (DihedralGroup 0)) := by
  obtain ⟨B, R, _, _, hBsub, hRsub, hsq⟩ := oddSquareSet_decompose hDdual
  intro g hg
  by_contra hg_not
  rw [mem_oddSquareSet, hsq, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, coeff_simpleQuantity_sq_rot_eq_zero_of_notMem_rotSubgroup hBsub hg_not,
    coeff_simpleQuantity_sq_refl_eq_zero_of_notMem_rotSubgroup hRsub hg_not,
    zero_add, zero_add] at hg
  exact hg (dvd_mul_right (2 : ℤ) _)

private lemma rotGen_zpow_mem_oddSquareSet_of_bounds {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {D : Finset (DihedralGroup 0)} (hD : D ∈ A.basicSets) {m_min m_max : ℤ}
    (hmin_mem : rotGen ^ m_min * reflGen ∈ D) (hmax_mem : rotGen ^ m_max * reflGen ∈ D)
    (hle : ∀ k : ℤ, rotGen ^ k * reflGen ∈ D → m_min ≤ k ∧ k ≤ m_max)
    (hodd : Odd (m_max - m_min)) :
    rotGen ^ (m_max - m_min) ∈ oddSquareSet D := by
  have hDdual : dual D = D := dual_eq_self_of_refl_mem A hD hmax_mem
  obtain ⟨B, R, _, hRmem, hBsub, hRsub, hsq⟩ := oddSquareSet_decompose hDdual
  have hR_min : rotGen ^ m_min * reflGen ∈ R :=
    (hRmem _).mpr ⟨hmin_mem, refl_notMem_rotSubgroup m_min⟩
  have hR_max : rotGen ^ m_max * reflGen ∈ R :=
    (hRmem _).mpr ⟨hmax_mem, refl_notMem_rotSubgroup m_max⟩
  have hR_hle : ∀ k : ℤ, rotGen ^ k * reflGen ∈ R → m_min ≤ k ∧ k ≤ m_max :=
    fun k hk ↦ hle k ((hRmem _).mp hk).1
  have hBeven : (2 : ℤ) ∣ ((simpleQuantity ℤ B) ^ 2).coeff (rotGen ^ (m_max - m_min)) :=
    even_coeff_simpleQuantity_sq_of_odd_zpow hBsub hodd
  have hRone : ((simpleQuantity ℤ R) ^ 2).coeff (rotGen ^ (m_max - m_min)) = 1 :=
    coeff_simpleQuantity_refl_sq_eq_one_of_bounds hRsub hR_min hR_max hR_hle
  rw [mem_oddSquareSet, hsq, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, hRone]
  rcases hBeven with ⟨q, hq⟩
  rw [hq]
  omega

private lemma rotGen_sq_mem_oddSquareSet_of_gap_gt_two
    {D : Finset (DihedralGroup 0)} (hDdual : dual D = D) (hrot : rotGen ∈ D)
    (hgap : ∀ i j : ℤ, i ≠ j → rotGen ^ i * reflGen ∈ D → rotGen ^ j * reflGen ∈ D →
      2 < |i - j|) :
    rotGen ^ (2 : ℤ) ∈ oddSquareSet D := by
  classical
  obtain ⟨B, R, hBmem, hRmem, hBsub, hRsub, hsq⟩ := oddSquareSet_decompose hDdual
  have hrot_B : rotGen ∈ B := (hBmem _).mpr ⟨hrot, rotGen_mem_rotSubgroup⟩
  have hrot_pow2 : rotGen ^ (2 : ℤ) ∈ B.image (fun x : DihedralGroup 0 ↦ x ^ 2) :=
    Finset.mem_image.mpr ⟨rotGen, hrot_B, by simp⟩
  have hBodd : ¬ ((2 : ℤ) ∣ ((simpleQuantity ℤ B) ^ 2).coeff (rotGen ^ (2 : ℤ))) :=
    odd_coeff_simpleQuantity_sq_of_mem_image hBsub hrot_pow2
  have hRgap : ∀ i j : ℤ, i ≠ j → rotGen ^ i * reflGen ∈ R → rotGen ^ j * reflGen ∈ R →
      2 < |i - j| :=
    fun i j hij hi hj ↦ hgap i j hij ((hRmem _).mp hi).1 ((hRmem _).mp hj).1
  have hRzero : ((simpleQuantity ℤ R) ^ 2).coeff (rotGen ^ (2 : ℤ)) = 0 :=
    coeff_simpleQuantity_refl_sq_eq_zero_of_gap_gt_two hRsub hRgap
  rw [mem_oddSquareSet, hsq, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, hRzero, add_zero]
  intro hdvd
  have hsub := dvd_sub hdvd (dvd_mul_right (2 : ℤ)
    ((simpleQuantity ℤ B * simpleQuantity ℤ R).coeff (rotGen ^ (2 : ℤ))))
  exact hBodd (by simpa using hsub)

/-- For `C := A.basicSet rotGen`, if the maximum reflection-exponent difference `l_C` in `C` is
odd and the minimum distinct reflection-exponent gap `t_C` in `C` is `> 2`, then `rotSubgroup` is
an `A`-subgroup. -/
theorem prop_1_1_iii_basicSetOf {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {l_C t_C : ℤ}
    (hl_C : IsGreatest {d : ℤ | ∃ i j : ℤ, rotGen ^ i * reflGen ∈ A.basicSet rotGen ∧
      rotGen ^ j * reflGen ∈ A.basicSet rotGen ∧ d = i - j} l_C)
    (hl_odd : Odd l_C)
    (ht_C : IsLeast {d : ℤ | ∃ i j : ℤ, i ≠ j ∧ rotGen ^ i * reflGen ∈ A.basicSet rotGen ∧
      rotGen ^ j * reflGen ∈ A.basicSet rotGen ∧ d = |i - j|} t_C)
    (ht_gt : 2 < t_C) :
    A.IsASubgroup rotSubgroup := by
  let C : Finset (DihedralGroup 0) := A.basicSet rotGen
  have hCmem : C ∈ A.basicSets := A.basicSet_mem rotGen
  obtain ⟨i₀, j₀, hi₀, hj₀, hl_eq⟩ := hl_C.1
  have hle : ∀ k : ℤ, rotGen ^ k * reflGen ∈ C → j₀ ≤ k ∧ k ≤ i₀ := fun k hk ↦ by
    have h1 : k - j₀ ≤ l_C := hl_C.2 ⟨k, j₀, hk, hj₀, rfl⟩
    have h2 : i₀ - k ≤ l_C := hl_C.2 ⟨i₀, k, hi₀, hk, rfl⟩
    omega
  have hl_in : rotGen ^ l_C ∈ oddSquareSet C := by
    rw [hl_eq]
    exact rotGen_zpow_mem_oddSquareSet_of_bounds A hCmem hj₀ hi₀ hle (hl_eq ▸ hl_odd)
  have h2_in : rotGen ^ (2 : ℤ) ∈ oddSquareSet C := by
    refine rotGen_sq_mem_oddSquareSet_of_gap_gt_two
      (dual_eq_self_of_refl_mem A hCmem hi₀) (A.mem_basicSet_self rotGen) fun i j hij hi hj ↦ ?_
    have ht_le : t_C ≤ |i - j| := ht_C.2 ⟨i, j, hij, hi, hj, rfl⟩
    omega
  have hsub : oddSquareSet C ⊆ (rotSubgroup : Set (DihedralGroup 0)) :=
    oddSquareSet_subset_rotSubgroup (dual_eq_self_of_refl_mem A hCmem hi₀)
  have hcl_eq : Subgroup.closure (oddSquareSet C) = rotSubgroup := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; exact hsub
    · rw [← closure_rotGen_sq_and_odd hl_odd, Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact Subgroup.subset_closure h2_in
      · exact Subgroup.subset_closure hl_in
  exact hcl_eq ▸ A.isASubgroup_closure_of_isASet (isASet_oddSquareSet A hCmem)

/-- In characteristic zero, the `C`-local hypotheses of `prop_1_1_iii_basicSetOf` are uninhabited:
they imply `A.IsASubgroup rotSubgroup`, forcing `A.basicSet rotGen ⊆ rotSubgroup`, which
contradicts the reflection membership witnessed by `hl_C.1`. -/
theorem false_of_prop_1_1_iii_basicSetOf_hyps {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {l_C t_C : ℤ}
    (hl_C : IsGreatest {d : ℤ | ∃ i j : ℤ, rotGen ^ i * reflGen ∈ A.basicSet rotGen ∧
      rotGen ^ j * reflGen ∈ A.basicSet rotGen ∧ d = i - j} l_C)
    (hl_odd : Odd l_C)
    (ht_C : IsLeast {d : ℤ | ∃ i j : ℤ, i ≠ j ∧ rotGen ^ i * reflGen ∈ A.basicSet rotGen ∧
      rotGen ^ j * reflGen ∈ A.basicSet rotGen ∧ d = |i - j|} t_C)
    (ht_gt : 2 < t_C) :
    False := by
  have hZ : A.IsASubgroup rotSubgroup := prop_1_1_iii_basicSetOf A hl_C hl_odd ht_C ht_gt
  obtain ⟨i₀, _, hi₀, _, _⟩ := hl_C.1
  exact refl_notMem_rotSubgroup i₀ (hZ rotGen rotGen_mem_rotSubgroup hi₀)

private lemma exists_nat_gen_of_subgroup_rotSubgroup {H : Subgroup (DihedralGroup 0)}
    (hH_le : H ≤ rotSubgroup) {l : ℤ} (hl_pos : 0 < l) (hl_mem : rotGen ^ l ∈ H) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∣ l ∧ H = Subgroup.zpowers (rotGen ^ (d : ℤ)) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ rotGen ^ (n : ℤ) ∈ H :=
    ⟨l.natAbs, Int.natAbs_pos.mpr hl_pos.ne', by rwa [Int.natAbs_of_nonneg hl_pos.le]⟩
  let d : ℕ := Nat.find hex
  obtain ⟨hd_pos, hd_mem⟩ := Nat.find_spec hex
  have hd_dvd : ∀ k : ℤ, rotGen ^ k ∈ H → (d : ℤ) ∣ k := by
    intro k hk
    let r : ℤ := k % (d : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd_pos.ne')
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hd_pos)
    have hr_mem : rotGen ^ r ∈ H := by
      have hr_eq : rotGen ^ r = rotGen ^ k * (rotGen ^ (d : ℤ)) ^ (-(k / (d : ℤ))) := by
        rw [← zpow_mul, ← zpow_add]; congr 1; dsimp only [r]; rw [Int.emod_def]; ring
      exact hr_eq ▸ H.mul_mem hk (H.zpow_mem hd_mem _)
    have hr0 : r.natAbs = 0 := by
      by_contra hr_ne
      exact Nat.find_min hex (by omega) ⟨Nat.pos_of_ne_zero hr_ne,
        by rwa [Int.natAbs_of_nonneg hr_nonneg]⟩
    exact Int.dvd_of_emod_eq_zero (Int.natAbs_eq_zero.mp hr0)
  refine ⟨d, hd_pos, hd_dvd l hl_mem, le_antisymm ?_ (Subgroup.zpowers_le.mpr hd_mem)⟩
  intro x hx
  rcases mem_rotSubgroup_iff.mp (hH_le hx) with ⟨k, rfl⟩
  obtain ⟨q, rfl⟩ := hd_dvd k hx
  refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
  rw [← zpow_mul, mul_comm]

/-- No Schur ring `A` over `DihedralGroup 0` in characteristic zero can admit an odd global
maximum reflection-exponent difference `l` over all basic sets `D ∈ A.basicSets`. -/
theorem false_of_odd_global_max_refl_diff {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {l : ℤ}
    (hl : IsGreatest {d : ℤ | ∃ D ∈ A.basicSets, ∃ i j : ℤ,
      rotGen ^ i * reflGen ∈ D ∧ rotGen ^ j * reflGen ∈ D ∧ d = i - j} l)
    (hl_odd : Odd l) :
    False := by
  classical
  obtain ⟨D₀, hD₀, i₀, j₀, hi₀, hj₀, hl_eq⟩ := hl.1
  have hl_nonneg : 0 ≤ l := hl.2 ⟨D₀, hD₀, j₀, j₀, hj₀, hj₀, (sub_self j₀).symm⟩
  have hl_ne : l ≠ 0 := by rintro rfl; exact absurd hl_odd (by decide)
  have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg hl_ne.symm
  have hle₀ : ∀ k : ℤ, rotGen ^ k * reflGen ∈ D₀ → j₀ ≤ k ∧ k ≤ i₀ := fun k hk ↦ by
    have h1 : k - j₀ ≤ l := hl.2 ⟨D₀, hD₀, k, j₀, hk, hj₀, rfl⟩
    have h2 : i₀ - k ≤ l := hl.2 ⟨D₀, hD₀, i₀, k, hi₀, hk, rfl⟩
    omega
  have hl_oddSet : rotGen ^ l ∈ oddSquareSet D₀ := by
    rw [hl_eq]
    exact rotGen_zpow_mem_oddSquareSet_of_bounds A hD₀ hj₀ hi₀ hle₀ (hl_eq ▸ hl_odd)
  have hodd_sub : oddSquareSet D₀ ⊆ (rotSubgroup : Set (DihedralGroup 0)) :=
    oddSquareSet_subset_rotSubgroup (dual_eq_self_of_refl_mem A hD₀ hi₀)
  let H : Subgroup (DihedralGroup 0) := Subgroup.closure (oddSquareSet D₀)
  have hH_le : H ≤ rotSubgroup := by rw [Subgroup.closure_le]; exact hodd_sub
  have hH_aset : A.IsASubgroup H := A.isASubgroup_closure_of_isASet (isASet_oddSquareSet A hD₀)
  obtain ⟨d, hd_pos, hd_dvd, hH_eq⟩ :=
    exists_nat_gen_of_subgroup_rotSubgroup hH_le hl_pos (Subgroup.subset_closure hl_oddSet)
  have hd_mem_H : rotGen ^ (d : ℤ) ∈ H := hH_eq ▸ Subgroup.mem_zpowers (rotGen ^ (d : ℤ))
  let z : H := ⟨rotGen ^ (d : ℤ), hd_mem_H⟩
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow' : (rotGen ^ (d : ℤ)) ^ n = 1 := by
      calc (rotGen ^ (d : ℤ)) ^ n = H.subtype (z ^ n) := (H.subtype.map_pow z n).symm
        _ = H.subtype 1 := congrArg Subtype.val hpow
        _ = 1 := rfl
    exact not_isOfFinOrder_rotGen_zpow (Int.natCast_ne_zero.mpr hd_pos.ne')
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow'⟩)
  have hz_top : Subgroup.zpowers z = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ Subgroup.zpowers (rotGen ^ (d : ℤ)) := hH_eq ▸ hx
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp hx'
    exact Subgroup.mem_zpowers_iff.mpr ⟨q, Subtype.ext hq⟩
  rcases (A.restrict hH_aset).schurRing_infiniteCyclic_dichotomy hz_top hz_inf with hsing | hpair
  · have hz_sing : ({z} : Finset H) ∈ (A.restrict hH_aset).basicSets := by
      have h1 := hsing 1
      rw [zpow_one] at h1
      exact h1 ▸ (A.restrict hH_aset).basicSet_mem z
    rw [A.mem_restrict_basicSets hH_aset] at hz_sing
    have hzd_mem : ({rotGen ^ (d : ℤ)} : Finset (DihedralGroup 0)) ∈ A.basicSets := by
      simpa [z] using hz_sing
    obtain ⟨m, hm⟩ := hd_dvd
    have hzl_mem : ({rotGen ^ l} : Finset (DihedralGroup 0)) ∈ A.basicSets := by
      have hpow := A.singleton_zpow_mem_basicSets hzd_mem m
      rwa [← zpow_mul, ← hm] at hpow
    have hsmul_mem : D₀.map (Equiv.mulLeft (rotGen ^ l)).toEmbedding ∈ A.basicSets :=
      A.mul_left_mem_basicSets_of_singleton hzl_mem hD₀
    have hi₀_smul : rotGen ^ i₀ * reflGen ∈ D₀.map (Equiv.mulLeft (rotGen ^ l)).toEmbedding := by
      refine Finset.mem_map.mpr ⟨rotGen ^ j₀ * reflGen, hj₀, ?_⟩
      change rotGen ^ l * (rotGen ^ j₀ * reflGen) = rotGen ^ i₀ * reflGen
      rw [rotGen_zpow_mul_refl_mul, hl_eq]
      congr 2; ring
    have hD₀_eq : D₀.map (Equiv.mulLeft (rotGen ^ l)).toEmbedding = D₀ :=
      (A.basicSet_eq_of_mem hsmul_mem hi₀_smul).symm.trans (A.basicSet_eq_of_mem hD₀ hi₀)
    have hstab : rotGen ^ l ∈ finsetLeftStabilizer D₀ := by
      rw [mem_finsetLeftStabilizer]; intro x hx
      rw [← hD₀_eq]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hfin_stab : Finite (finsetLeftStabilizer D₀) :=
      finite_finsetLeftStabilizer (A.nonempty_of_mem D₀ hD₀)
    have hinj : Function.Injective (fun n : ℕ ↦
        (⟨(rotGen ^ l) ^ n, (finsetLeftStabilizer D₀).pow_mem hstab n⟩ :
          finsetLeftStabilizer D₀)) := by
      intro n₁ n₂ hEq
      have hv := congrArg Subtype.val hEq
      dsimp only at hv
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        rotGen_zpow_eq_rotGen_zpow_iff] at hv
      exact Nat.cast_injective (mul_left_cancel₀ hl_ne hv)
    exact (Infinite.of_injective _ hinj).not_finite hfin_stab
  · have hpair_mem : ({z, z⁻¹} : Finset H) ∈ (A.restrict hH_aset).basicSets := by
      have h1 := hpair 1
      rw [zpow_one, zpow_neg_one] at h1
      exact h1 ▸ (A.restrict hH_aset).basicSet_mem z
    rw [A.mem_restrict_basicSets hH_aset] at hpair_mem
    let K : Finset (DihedralGroup 0) := {rotGen ^ (d : ℤ), rotGen ^ (-(d : ℤ))}
    have hK_mem : K ∈ A.basicSets := by
      convert hpair_mem using 1
      ext g
      simp only [K, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk]
      exact ⟨by rintro (rfl | rfl); exacts [⟨z, Or.inl rfl, rfl⟩,
          ⟨z⁻¹, Or.inr rfl, by simp [z, zpow_neg]⟩],
        by rintro ⟨x, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (by simp [z, zpow_neg])]⟩
    have hstep : ∀ (D : Finset (DihedralGroup 0)) (a b : ℤ),
        D ∈ A.basicSets → rotGen ^ a * reflGen ∈ D → rotGen ^ b * reflGen ∈ D → a - b = l →
        ∃ E ∈ A.basicSets,
          rotGen ^ (a + (d : ℤ)) * reflGen ∈ E ∧ rotGen ^ (b + (d : ℤ)) * reflGen ∈ E := by
      intro D a b hD ha hb hab
      let E : Finset (DihedralGroup 0) := A.basicSet (rotGen ^ (a + (d : ℤ)) * reflGen)
      have hE : E ∈ A.basicSets := A.basicSet_mem _
      have ha_E : rotGen ^ (a + (d : ℤ)) * reflGen ∈ E := A.mem_basicSet_self _
      have hKE : A.IsASet ((K * E : Finset (DihedralGroup 0)) : Set (DihedralGroup 0)) :=
        A.isASet_mul_finset (A.isASet_of_mem_basicSets hK_mem) (A.isASet_of_mem_basicSets hE)
      have ha_KE : rotGen ^ a * reflGen ∈ K * E := by
        refine Finset.mem_mul.mpr ⟨rotGen ^ (-(d : ℤ)),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          rotGen ^ (a + (d : ℤ)) * reflGen, ha_E, ?_⟩
        rw [rotGen_zpow_mul_refl_mul]; congr 2; ring
      have hD_sub_KE : D ⊆ K * E := by
        have hsub := hKE (rotGen ^ a * reflGen) ha_KE
        rwa [A.basicSet_eq_of_mem hD ha, Finset.coe_subset] at hsub
      obtain ⟨k, hkK, e, heE, hke⟩ := Finset.mem_mul.mp (hD_sub_KE hb)
      rcases Finset.mem_insert.mp hkK with rfl | hkd
      · exfalso
        have he_eq : e = rotGen ^ (b - (d : ℤ)) * reflGen := by
          have h1 := congrArg (rotGen ^ (-(d : ℤ)) * ·) hke
          rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
            rotGen_zpow_mul_refl_mul] at h1
          simpa [sub_eq_add_neg, add_comm] using h1
        rw [he_eq] at heE
        have hle_max : (a + (d : ℤ)) - (b - (d : ℤ)) ≤ l :=
          hl.2 ⟨E, hE, a + d, b - d, ha_E, heE, rfl⟩
        omega
      · rw [Finset.mem_singleton] at hkd; subst hkd
        have he_eq : e = rotGen ^ (b + (d : ℤ)) * reflGen := by
          have h1 := congrArg (rotGen ^ (d : ℤ) * ·) hke
          rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul,
            rotGen_zpow_mul_refl_mul] at h1
          simpa [add_comm] using h1
        exact ⟨E, hE, ha_E, he_eq ▸ heE⟩
    have hchain : ∀ n : ℕ, ∃ D ∈ A.basicSets,
        rotGen ^ (i₀ + (n : ℤ) * (d : ℤ)) * reflGen ∈ D ∧
        rotGen ^ (j₀ + (n : ℤ) * (d : ℤ)) * reflGen ∈ D := by
      intro n
      induction n with
      | zero => exact ⟨D₀, hD₀, by simpa using hi₀, by simpa using hj₀⟩
      | succ n ih =>
        obtain ⟨D, hD, ha, hb⟩ := ih
        obtain ⟨E, hE, ha', hb'⟩ := hstep D (i₀ + n * d) (j₀ + n * d) hD ha hb (by omega)
        refine ⟨E, hE, ?_, ?_⟩
        · convert ha' using 3; push_cast; ring
        · convert hb' using 3; push_cast; ring
    obtain ⟨m, hm⟩ := hd_dvd
    have hm_nonneg : 0 ≤ m := by
      by_contra hneg
      have hmul : (d : ℤ) * m < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    obtain ⟨D_m, hD_m, hi_m, hj_m⟩ := hchain m.natAbs
    have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
    have hj_m' : rotGen ^ i₀ * reflGen ∈ D_m := by
      have hidx : j₀ + (m.natAbs : ℤ) * (d : ℤ) = i₀ := by
        rw [hm_abs, mul_comm, ← hm, hl_eq]; ring
      rwa [hidx] at hj_m
    have hDm_eq : D_m = D₀ :=
      (A.basicSet_eq_of_mem hD_m hj_m').symm.trans (A.basicSet_eq_of_mem hD₀ hi₀)
    have hi_m' : rotGen ^ (i₀ + l) * reflGen ∈ D₀ := by
      have hidx : i₀ + (m.natAbs : ℤ) * (d : ℤ) = i₀ + l := by rw [hm_abs, mul_comm, ← hm]
      rw [hidx] at hi_m
      exact hDm_eq ▸ hi_m
    have hle_contra : (i₀ + l) - j₀ ≤ l := hl.2 ⟨D₀, hD₀, i₀ + l, j₀, hi_m', hj₀, rfl⟩
    omega

/-- Without the implicit `i ≠ j` condition, the global minimum `{|i - j| : z^i s, z^j s ∈ D}`
in `main.tex:269` is always `0` (so `2 < t` cannot hold for any Schur ring `A`). -/
theorem global_min_refl_diff_without_ne_eq_zero {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) :
    IsLeast {d : ℤ | ∃ D ∈ A.basicSets, ∃ i j : ℤ,
      rotGen ^ i * reflGen ∈ D ∧ rotGen ^ j * reflGen ∈ D ∧ d = |i - j|} 0 := by
  refine ⟨⟨A.basicSet reflGen, A.basicSet_mem reflGen, 0, 0,
    by simpa using A.mem_basicSet_self reflGen,
    by simpa using A.mem_basicSet_self reflGen, by simp⟩, ?_⟩
  rintro d ⟨_, _, i, j, _, _, rfl⟩
  exact abs_nonneg _

/-- **Proposition 1.1(iii)** (`main.tex:260-272`): for the global maximum `l` and minimum
distinct-pair gap `t` of reflection-exponent differences over all basic sets `D ∈ A.basicSets`,
if `Odd l` and `2 < t`, then `rotSubgroup` is an `A`-subgroup.
(By `false_of_odd_global_max_refl_diff`, the hypothesis `Odd l` is already impossible in
characteristic zero.) -/
theorem prop_1_1_iii {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    {l t : ℤ}
    (hl : IsGreatest {d : ℤ | ∃ D ∈ A.basicSets, ∃ i j : ℤ,
      rotGen ^ i * reflGen ∈ D ∧ rotGen ^ j * reflGen ∈ D ∧ d = i - j} l)
    (hl_odd : Odd l)
    (_ht : IsLeast {d : ℤ | ∃ D ∈ A.basicSets, ∃ i j : ℤ, i ≠ j ∧
      rotGen ^ i * reflGen ∈ D ∧ rotGen ^ j * reflGen ∈ D ∧ d = |i - j|} t)
    (_ht_gt : 2 < t) :
    A.IsASubgroup rotSubgroup :=
  False.elim (false_of_odd_global_max_refl_diff A hl hl_odd)

end PartThree

end Papers.arxiv_2305_08608

end
