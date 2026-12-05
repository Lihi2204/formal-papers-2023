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

public import PaperLib.Algebra.SchurRing.BasicExt
public import Papers.arxiv_2305_08608.InfiniteDihedral

/-!
# Classification of Schur Rings over `D_∞`: Subcase 2.3

This module proves that when a Schur ring `A : Algebra.SchurRing F (DihedralGroup 0)` over
characteristic zero admits `rotSubgroup` as an `A`-subgroup whose restriction is the symmetric
Schur ring, the basic set `A.basicSet reflGen` has cardinality at most `2`.

## Main declarations

* `Papers.arxiv_2305_08608.basicSet_reflGen_subset_reflections`: every element of
  `A.basicSet reflGen` has the form `rotGen ^ k * reflGen`.
* `Papers.arxiv_2305_08608.structConst_invPair_refl_eq_one`: Claim 2 of Subcase 2.3, showing
  `A.structConst {rotGen ^ i, rotGen ^ (-i)} (A.basicSet reflGen) (A.basicSet reflGen) = 1` for
  `i ≠ 0` with `rotGen ^ i * reflGen ∈ A.basicSet reflGen`.
* `Papers.arxiv_2305_08608.ne_two_mul_of_mem_basicSet_reflGen`: Claim 3 of Subcase 2.3,
  excluding `j = 2 * i` and `i = 2 * j` for distinct nonzero exponents `i, j` in
  `A.basicSet reflGen`.
* `Papers.arxiv_2305_08608.card_basicSet_reflGen_le_two`: main bound
  `(A.basicSet reflGen).card ≤ 2`.

## Source correspondence

* `main.tex` (`arXiv:2305.08608`, lines 605–703): Subcase 2.3
  (`|D| ≥ 3`) of the proof of Theorem `\label{1451b}`, including Claim 2 and Claim 3.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2305_08608

open Algebra.SchurRing DihedralGroup

section SubcaseThree

variable {F : Type*} [Field F]

/-- Every element of `A.basicSet reflGen` is a reflection `rotGen ^ k * reflGen` whenever
`rotSubgroup` is an `A`-subgroup. -/
theorem basicSet_reflGen_subset_reflections (A : Algebra.SchurRing F (DihedralGroup 0))
    (hZ : A.IsASubgroup rotSubgroup) :
    ∀ g ∈ A.basicSet reflGen, ∃ k : ℤ, g = rotGen ^ k * reflGen := by
  intro g hg
  rw [← notMem_rotSubgroup_iff]
  intro hgZ
  exact reflGen_notMem_rotSubgroup (hZ g hgZ (A.mem_basicSet_comm.mp hg))

variable [CharZero F]

private lemma false_of_structConst_eq_one_of_two_pairs (A : Algebra.SchurRing F (DihedralGroup 0))
    {C D : Finset (DihedralGroup 0)} (hC : C ∈ A.basicSets) (hD : D ∈ A.basicSets)
    (h1 : A.structConst C D D = 1) {g x₁ x₂ y₁ y₂ : DihedralGroup 0} (hg : g ∈ D)
    (hx₁ : x₁ ∈ C) (hy₁ : y₁ ∈ D) (hm₁ : x₁ * y₁ = g)
    (hx₂ : x₂ ∈ C) (hy₂ : y₂ ∈ D) (hm₂ : x₂ * y₂ = g) (hne : x₁ ≠ x₂) : False := by
  have hlt : 1 < ((C ×ˢ D).filter fun p ↦ p.1 * p.2 = g).card :=
    Finset.one_lt_card.mpr
      ⟨(x₁, y₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hy₁⟩, hm₁⟩,
       (x₂, y₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₂, hy₂⟩, hm₂⟩,
       fun h ↦ hne (congrArg Prod.fst h)⟩
  have hcast := A.structConst_eq_card hC hD hD hg
  rw [h1] at hcast
  have hcard : ((C ×ˢ D).filter fun p ↦ p.1 * p.2 = g).card = 1 := Nat.cast_eq_one.mp hcast.symm
  omega

/-- **Claim 2** of Subcase 2.3: for any nonzero `i : ℤ` with `rotGen ^ i * reflGen ∈ D`, the
structure constant `A.structConst {rotGen ^ i, rotGen ^ (-i)} D D` equals `1`. -/
theorem structConst_invPair_refl_eq_one (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hDi : rotGen ^ i * reflGen ∈ A.basicSet reflGen) :
    A.structConst ({rotGen ^ i, rotGen ^ (-i)} : Finset (DihedralGroup 0))
      (A.basicSet reflGen) (A.basicSet reflGen) = 1 := by
  let D := A.basicSet reflGen
  let C : Finset (DihedralGroup 0) := {rotGen ^ i, rotGen ^ (-i)}
  have hC : C ∈ A.basicSets := hSym i
  have hD : D ∈ A.basicSets := A.basicSet_mem reflGen
  let g₀ : DihedralGroup 0 := rotGen ^ i * reflGen
  let lam : ℕ := ((C ×ˢ D).filter fun p ↦ p.1 * p.2 = g₀).card
  have hlam_cast : A.structConst C D D = (lam : F) :=
    A.structConst_eq_card hC hD hD hDi
  have hlam_pos : 1 ≤ lam :=
    Finset.card_pos.mpr ⟨(rotGen ^ i, reflGen), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, A.mem_basicSet_self reflGen⟩, rfl⟩⟩
  by_contra hne
  have hlam_ne_one : lam ≠ 1 := fun h1 ↦ hne (by rw [hlam_cast, h1, Nat.cast_one])
  have hlam_ge_two : 2 ≤ lam := by omega
  have hstep : ∀ g ∈ D, rotGen ^ i * g ∈ D := by
    intro g hg
    by_contra hnot
    have hcard_g : ((C ×ˢ D).filter fun p ↦ p.1 * p.2 = g).card = lam := by
      have hc := A.structConst_eq_card hC hD hD hg
      rw [hlam_cast] at hc
      exact Nat.cast_inj.mp hc.symm
    have hsub : ((C ×ˢ D).filter fun p ↦ p.1 * p.2 = g).card ≤ 1 := by
      rw [Finset.card_le_one]
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hx_eq : ∀ {x y : DihedralGroup 0}, x ∈ C → y ∈ D → x * y = g → x = rotGen ^ i := by
        intro x y hx hy hm
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rfl
        · rw [Finset.mem_singleton] at hx'
          subst hx'
          exfalso
          have hy' : y = rotGen ^ i * g := by
            rw [← hm, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
          exact hnot (hy' ▸ hy)
      have hx₁_eq : x₁ = rotGen ^ i := hx_eq hp₁.1.1 hp₁.1.2 hp₁.2
      have hx₂_eq : x₂ = rotGen ^ i := hx_eq hp₂.1.1 hp₂.1.2 hp₂.2
      have hy_eq : y₁ = y₂ := mul_left_cancel (by
        calc rotGen ^ i * y₁ = x₁ * y₁ := by rw [hx₁_eq]
          _ = g := hp₁.2
          _ = x₂ * y₂ := hp₂.2.symm
          _ = rotGen ^ i * y₂ := by rw [hx₂_eq])
      exact Prod.ext (hx₁_eq.trans hx₂_eq.symm) hy_eq
    omega
  have hall : ∀ n : ℕ, rotGen ^ ((n : ℤ) * i) * reflGen ∈ D := by
    intro n
    induction n with
    | zero => simpa using A.mem_basicSet_self reflGen
    | succ n ih =>
      have hmul := hstep _ ih
      rw [← mul_assoc, ← zpow_add] at hmul
      rwa [show ((n + 1 : ℕ) : ℤ) * i = i + (n : ℤ) * i by push_cast; ring]
  have hinj : Function.Injective (fun n : ℕ ↦ rotGen ^ ((n : ℤ) * i) * reflGen) := by
    intro m n hEq
    rw [refl_inj, mul_eq_mul_right_iff] at hEq
    rcases hEq with hmn | hi0
    · exact Int.ofNat.inj hmn
    · exact absurd hi0 hi
  have hsub_fin : (Set.range (fun n : ℕ ↦ rotGen ^ ((n : ℤ) * i) * reflGen)).Finite :=
    D.finite_toSet.subset (Set.range_subset_iff.mpr hall)
  exact (Set.infinite_range_of_injective hinj) hsub_fin

/-- **Claim 3** of Subcase 2.3: if `i, j ≠ 0` and `rotGen ^ i * reflGen`,
`rotGen ^ j * reflGen ∈ A.basicSet reflGen`, then `j ≠ 2 * i` and `i ≠ 2 * j`. -/
theorem ne_two_mul_of_mem_basicSet_reflGen (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0)
    (hDi : rotGen ^ i * reflGen ∈ A.basicSet reflGen)
    (hDj : rotGen ^ j * reflGen ∈ A.basicSet reflGen) :
    j ≠ 2 * i ∧ i ≠ 2 * j := by
  have hhalf : ∀ {a b : ℤ}, a ≠ 0 → rotGen ^ a * reflGen ∈ A.basicSet reflGen →
      rotGen ^ b * reflGen ∈ A.basicSet reflGen → b ≠ 2 * a := by
    intro a b ha hDa hDb hba
    have h1 := structConst_invPair_refl_eq_one A hSym ha hDa
    have hne : rotGen ^ a ≠ rotGen ^ (-a) := by
      rw [ne_eq, rotGen_zpow_eq_rotGen_zpow_iff]; omega
    exact false_of_structConst_eq_one_of_two_pairs A (hSym a) (A.basicSet_mem reflGen) h1 hDa
      (Finset.mem_insert_self _ _) (A.mem_basicSet_self reflGen) rfl
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hDb
      (by rw [hba, ← mul_assoc, ← zpow_add]; congr 1; ring_nf) hne
  exact ⟨hhalf hi hDi hDj, hhalf hj hDj hDi⟩

private lemma neg_refl_notMem_of_mem (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {k : ℤ} (hk : k ≠ 0) (hDk : rotGen ^ k * reflGen ∈ A.basicSet reflGen) :
    rotGen ^ (-k) * reflGen ∉ A.basicSet reflGen := by
  intro hDneg
  have h1 := structConst_invPair_refl_eq_one A hSym hk hDk
  have hne : rotGen ^ k ≠ rotGen ^ (-k) := by
    rw [ne_eq, rotGen_zpow_eq_rotGen_zpow_iff]; omega
  exact false_of_structConst_eq_one_of_two_pairs A (hSym k) (A.basicSet_mem reflGen) h1
    (A.mem_basicSet_self reflGen) (Finset.mem_insert_self _ _) hDneg
    (by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul])
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hDk
    (by rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]) hne

private lemma mem_sub_or_add_of_mem_basicSet_reflGen (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {k m : ℤ} (hDk : rotGen ^ k * reflGen ∈ A.basicSet reflGen)
    (hDm : rotGen ^ m * reflGen ∈ A.basicSet reflGen) :
    rotGen ^ (m - k) * reflGen ∈ A.basicSet reflGen ∨
      rotGen ^ (m + k) * reflGen ∈ A.basicSet reflGen := by
  let D := A.basicSet reflGen
  let K : Finset (DihedralGroup 0) := {rotGen ^ k, rotGen ^ (-k)}
  have hK : K ∈ A.basicSets := hSym k
  have hD : D ∈ A.basicSets := A.basicSet_mem reflGen
  have hKD_set : A.IsASet ((K * D : Finset (DihedralGroup 0)) : Set (DihedralGroup 0)) :=
    A.isASet_mul_finset (A.isASet_of_mem_basicSets hK) (A.isASet_of_mem_basicSets hD)
  have hrefl_KD : reflGen ∈ K * D := by
    refine Finset.mem_mul.mpr
      ⟨rotGen ^ (-k), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        rotGen ^ k * reflGen, hDk, ?_⟩
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have hmem_KD : rotGen ^ m * reflGen ∈ K * D :=
    (hKD_set reflGen hrefl_KD) hDm
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp hmem_KD
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · left
    have hy' : y = rotGen ^ (m - k) * reflGen := by
      calc y = rotGen ^ (-k) * (rotGen ^ k * y) := by
            rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        _ = rotGen ^ (-k) * (rotGen ^ m * reflGen) := by rw [hxy]
        _ = rotGen ^ (m - k) * reflGen := by rw [rotGen_zpow_mul_refl_mul, sub_eq_neg_add]
    exact hy' ▸ hy
  · rw [Finset.mem_singleton] at hx'
    subst hx'
    right
    have hy' : y = rotGen ^ (m + k) * reflGen := by
      calc y = rotGen ^ k * (rotGen ^ (-k) * y) := by
            rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        _ = rotGen ^ k * (rotGen ^ m * reflGen) := by rw [hxy]
        _ = rotGen ^ (m + k) * reflGen := by rw [rotGen_zpow_mul_refl_mul, add_comm]
    exact hy' ▸ hy

/-- **Subcase 2.3**: under symmetric restriction to `rotSubgroup`, `A.basicSet reflGen` has
cardinality at most `2`. -/
theorem card_basicSet_reflGen_le_two (A : Algebra.SchurRing F (DihedralGroup 0))
    (hZ : A.IsASubgroup rotSubgroup)
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets) :
    (A.basicSet reflGen).card ≤ 2 := by
  let D := A.basicSet reflGen
  by_contra hlt
  have h3 : 3 ≤ D.card := by change 3 ≤ (A.basicSet reflGen).card; omega
  have hdiff_card : (D.erase reflGen).card = D.card - 1 :=
    Finset.card_erase_of_mem (A.mem_basicSet_self reflGen)
  have h1_lt : 1 < (D.erase reflGen).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1_lt
  rw [Finset.mem_erase] at hx hy
  obtain ⟨i, rfl⟩ := basicSet_reflGen_subset_reflections A hZ x hx.2
  obtain ⟨j, rfl⟩ := basicSet_reflGen_subset_reflections A hZ y hy.2
  have hi : i ≠ 0 := fun h0 ↦ hx.1 (by simp [h0])
  have hj : j ≠ 0 := fun h0 ↦ hy.1 (by simp [h0])
  have hij : i ≠ j := fun h0 ↦ hxy (by subst h0; rfl)
  have hDi : rotGen ^ i * reflGen ∈ D := hx.2
  have hDj : rotGen ^ j * reflGen ∈ D := hy.2
  have hneg_j : rotGen ^ (-j) * reflGen ∉ D := neg_refl_notMem_of_mem A hSym hj hDj
  have hji_or := mem_sub_or_add_of_mem_basicSet_reflGen A hSym hDi hDj
  have hij_or := mem_sub_or_add_of_mem_basicSet_reflGen A hSym hDj hDi
  have hsum_not : rotGen ^ (i + j) * reflGen ∉ D := by
    intro hsum
    have h2ij_not : rotGen ^ (2 * i + j) * reflGen ∉ D := by
      intro h2ij
      have h1 := structConst_invPair_refl_eq_one A hSym hi hDi
      have hne : rotGen ^ i ≠ rotGen ^ (-i) := by
        rw [ne_eq, rotGen_zpow_eq_rotGen_zpow_iff]; omega
      exact false_of_structConst_eq_one_of_two_pairs A (hSym i) (A.basicSet_mem reflGen) h1 hsum
        (Finset.mem_insert_self _ _) hDj (by rw [rotGen_zpow_mul_refl_mul])
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h2ij
        (by rw [rotGen_zpow_mul_refl_mul]; congr 2; ring) hne
    rcases mem_sub_or_add_of_mem_basicSet_reflGen A hSym hsum hDi with hnegj' | h2ij'
    · rw [show i - (i + j) = -j by ring] at hnegj'
      exact hneg_j hnegj'
    · rw [show i + (i + j) = 2 * i + j by ring] at h2ij'
      exact h2ij_not h2ij'
  have hji_mem : rotGen ^ (j - i) * reflGen ∈ D := by
    rcases hji_or with h1 | h2
    · exact h1
    · rw [add_comm] at h2; exact absurd h2 hsum_not
  have hij_mem : rotGen ^ (i - j) * reflGen ∈ D := by
    rcases hij_or with h1 | h2
    · exact h1
    · exact absurd h2 hsum_not
  have hsub_ne : i - j ≠ 0 := sub_ne_zero.mpr hij
  have hcontra := neg_refl_notMem_of_mem A hSym hsub_ne hij_mem
  rw [neg_sub] at hcontra
  exact hcontra hji_mem

end SubcaseThree

end Papers.arxiv_2305_08608

end
