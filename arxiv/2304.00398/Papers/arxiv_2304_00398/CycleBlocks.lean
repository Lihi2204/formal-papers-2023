module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2304_00398.MonomialMatrices

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Cycle-Orbit Block Decomposition of Monomial Matrices

Formalizes the disjoint-cycle block decomposition of permutation and monomial matrices in
Section 4 of E. M. Mouloua, M. Najmeddine, M. I. Garcia-Planas, and H. Ouazzou, "Monomial
codes under linear algebra point of view" (`arXiv:2304.00398v1`):

1. Canonical orbit representatives and sizes (`orbitMin`, `CycleOrbit`, `orbitOf`, `orbitFinset`,
   `orbitRep`, `orbitLen`) and the cycle-block bijection `orbitEquiv σ`.
2. Block-diagonalization `reindex_permMat_mul_diagonal_eq_blockDiagonal'` into simple monomial
   orbit blocks, commuting disjoint-support factors `orbitBlockFactor`, and noncommutative product
   factorization `prod_orbitBlockFactor_eq`.
3. Multiplicativity of characteristic polynomials `charpoly_permMat_mul_diagonal` and
   `signedMatrixCharpoly_permMat_mul_diagonal`.

## Main declarations

* `Papers.arxiv_2304_00398.CycleOrbit`, `Papers.arxiv_2304_00398.orbitOf`,
  `Papers.arxiv_2304_00398.orbitFinset`, `Papers.arxiv_2304_00398.orbitRep`,
  `Papers.arxiv_2304_00398.orbitLen`, `Papers.arxiv_2304_00398.orbitEquiv`,
  `Papers.arxiv_2304_00398.orbitWeights`.
* `Papers.arxiv_2304_00398.reindex_permMat_mul_diagonal_eq_blockDiagonal'`,
  `Papers.arxiv_2304_00398.orbitBlockFactor`,
  `Papers.arxiv_2304_00398.orbitBlockFactor_commute`,
  `Papers.arxiv_2304_00398.orbitBlockFactor_disjoint_support`,
  `Papers.arxiv_2304_00398.prod_orbitBlockFactor_eq`.
* `Papers.arxiv_2304_00398.charpoly_permMat_mul_diagonal_eq_prod_block`,
  `Papers.arxiv_2304_00398.charpoly_permMat_mul_diagonal`,
  `Papers.arxiv_2304_00398.signedMatrixCharpoly_permMat_mul_diagonal`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`), Section 4:
  * Cycle-factor and charpoly propositions (L573-587): `orbitEquiv`,
    `reindex_permMat_mul_diagonal_eq_blockDiagonal'`, `prod_orbitBlockFactor_eq`,
    `charpoly_permMat_mul_diagonal`, `signedMatrixCharpoly_permMat_mul_diagonal`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Cycle-orbit block decomposition of permutation and monomial matrices -/

section CycleBlocks

/-- Canonical minimal representative of the `σ`-orbit containing `x : Fin n`. -/
def orbitMin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (Finset.univ.filter fun y ↦ σ.SameCycle x y).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Equiv.Perm.SameCycle.rfl⟩⟩

/-- `σ.SameCycle x (orbitMin σ x)` holds for every `x : Fin n`. -/
theorem sameCycle_orbitMin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    σ.SameCycle x (orbitMin σ x) := by
  have hmem : orbitMin σ x ∈ Finset.univ.filter fun y ↦ σ.SameCycle x y :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Two elements have the same canonical orbit representative iff `σ.SameCycle x y`. -/
theorem orbitMin_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    orbitMin σ x = orbitMin σ y ↔ σ.SameCycle x y := by
  constructor
  · intro heq
    have hx := sameCycle_orbitMin σ x
    have hy := sameCycle_orbitMin σ y
    rw [heq] at hx
    exact hx.trans hy.symm
  · intro hxy
    have hset : (Finset.univ.filter fun z ↦ σ.SameCycle x z) =
        Finset.univ.filter fun z ↦ σ.SameCycle y z := by
      ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ ↦ ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩
    dsimp only [orbitMin]
    congr 1

/-- `orbitMin` is idempotent. -/
@[simp]
theorem orbitMin_idem {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitMin σ (orbitMin σ x) = orbitMin σ x :=
  (orbitMin_eq_iff σ (orbitMin σ x) x).mpr (sameCycle_orbitMin σ x).symm

/-- Canonical type of `σ`-orbits on `Fin n`, realized as fixed points of `orbitMin σ`. -/
abbrev CycleOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  { x : Fin n // orbitMin σ x = x }

/-- Canonical projection from `Fin n` to `CycleOrbit σ`. -/
def orbitOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : CycleOrbit σ :=
  ⟨orbitMin σ x, orbitMin_idem σ x⟩

/-- `orbitOf σ x = orbitOf σ y ↔ σ.SameCycle x y`. -/
theorem orbitOf_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    orbitOf σ x = orbitOf σ y ↔ σ.SameCycle x y := by
  rw [Subtype.ext_iff]
  exact orbitMin_eq_iff σ x y

/-- Applying `σ` or `σ⁻¹` preserves `orbitOf σ`. -/
@[simp]
theorem orbitOf_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitOf σ (σ x) = orbitOf σ x :=
  (orbitOf_eq_iff σ (σ x) x).mpr (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)

/-- Applying `σ⁻¹` preserves `orbitOf σ`. -/
theorem orbitOf_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitOf σ (σ⁻¹ x) = orbitOf σ x :=
  (orbitOf_eq_iff σ (σ⁻¹ x) x).mpr
    (Equiv.Perm.sameCycle_symm_apply_left.mpr Equiv.Perm.SameCycle.rfl)

/-- The finset of elements of `Fin n` belonging to orbit `o : CycleOrbit σ`. -/
def orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ orbitOf σ x = o

/-- Membership characterization for `orbitFinset σ o`. -/
@[simp, grind =]
theorem mem_orbitFinset_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) (x : Fin n) :
    x ∈ orbitFinset σ o ↔ orbitOf σ x = o := by
  simp [orbitFinset]

/-- Canonical representative of an orbit `o : CycleOrbit σ`. -/
def orbitRep {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) : Fin n :=
  o.1

/-- `orbitOf σ (orbitRep σ o) = o`. -/
@[simp]
theorem orbitOf_orbitRep {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    orbitOf σ (orbitRep σ o) = o :=
  Subtype.ext o.2

/-- `orbitRep σ o` belongs to `orbitFinset σ o`. -/
theorem orbitRep_mem_orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    orbitRep σ o ∈ orbitFinset σ o :=
  (mem_orbitFinset_iff σ o _).mpr (orbitOf_orbitRep σ o)

/-- Every orbit finset is nonempty. -/
theorem orbitFinset_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    (orbitFinset σ o).Nonempty :=
  ⟨orbitRep σ o, orbitRep_mem_orbitFinset σ o⟩

/-- Two points lie in the same orbit finset iff `σ.SameCycle (orbitRep σ o) x`. -/
theorem mem_orbitFinset_iff_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    (x : Fin n) :
    x ∈ orbitFinset σ o ↔ σ.SameCycle (orbitRep σ o) x := by
  conv_lhs =>
    rw [mem_orbitFinset_iff, ← orbitOf_orbitRep σ o, orbitOf_eq_iff, Equiv.Perm.sameCycle_comm]

/-- Length (cardinality) of the orbit `o : CycleOrbit σ`. -/
def orbitLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) : ℕ :=
  (orbitFinset σ o).card

/-- Defining equation for `orbitLen`. -/
theorem orbitLen_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    orbitLen σ o = (orbitFinset σ o).card := by rfl

/-- Every orbit has strictly positive length. -/
theorem orbitLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) : 0 < orbitLen σ o :=
  Finset.card_pos.mpr (orbitFinset_nonempty σ o)

/-- Every orbit length is nonzero. -/
instance instNeZeroOrbitLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    NeZero (orbitLen σ o) :=
  ⟨(orbitLen_pos σ o).ne'⟩

private lemma orbitFinset_eq_singleton_of_fixed {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (hfix : σ (orbitRep σ o) = orbitRep σ o) :
    orbitFinset σ o = {orbitRep σ o} := by
  ext x
  rw [mem_orbitFinset_iff_sameCycle, Finset.mem_singleton]
  exact ⟨fun hs ↦ (hs.eq_of_left hfix).symm, fun h ↦ h ▸ Equiv.Perm.SameCycle.rfl⟩

private lemma orderOf_cycleOf_eq_orbitLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    (hne : σ (orbitRep σ o) ≠ orbitRep σ o) :
    orderOf (σ.cycleOf (orbitRep σ o)) = orbitLen σ o := by
  have hc_cyc : (σ.cycleOf (orbitRep σ o)).IsCycle := Equiv.Perm.isCycle_cycleOf σ hne
  rw [hc_cyc.orderOf, orbitLen]
  congr 1
  ext y
  rw [Equiv.Perm.mem_support_cycleOf_iff' hne, mem_orbitFinset_iff_sameCycle]

/-- `(σ ^ k) (orbitRep σ o)` stays in `orbitFinset σ o`. -/
theorem pow_orbitRep_mem_orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) (k : ℕ) :
    (σ ^ k) (orbitRep σ o) ∈ orbitFinset σ o := by
  rw [mem_orbitFinset_iff_sameCycle, Equiv.Perm.sameCycle_comm]
  exact (Equiv.Perm.sameCycle_pow_left).mpr Equiv.Perm.SameCycle.rfl

/-- Applying `σ ^ (orbitLen σ o)` returns `orbitRep σ o` to itself. -/
theorem pow_orbitLen_orbitRep {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    (σ ^ orbitLen σ o) (orbitRep σ o) = orbitRep σ o := by
  by_cases hfix : σ (orbitRep σ o) = orbitRep σ o
  · have hlen : orbitLen σ o = 1 := by
      rw [orbitLen, orbitFinset_eq_singleton_of_fixed σ o hfix, Finset.card_singleton]
    rw [hlen, pow_one, hfix]
  · rw [← Equiv.Perm.cycleOf_pow_apply_self, ← orderOf_cycleOf_eq_orbitLen σ o hfix,
      pow_orderOf_eq_one, Equiv.Perm.one_apply]

private lemma orbitEquivFun_injOn_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    (hne : σ (orbitRep σ o) ≠ orbitRep σ o) {k₁ k₂ : Fin (orbitLen σ o)} (hle : k₁.1 ≤ k₂.1)
    (h : (σ ^ (k₁ : ℕ)) (orbitRep σ o) = (σ ^ (k₂ : ℕ)) (orbitRep σ o)) :
    k₁ = k₂ := by
  have hord := orderOf_cycleOf_eq_orbitLen σ o hne
  have hc_cyc : (σ.cycleOf (orbitRep σ o)).IsCycle := Equiv.Perm.isCycle_cycleOf σ hne
  have heq_c : ((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ)) (orbitRep σ o) =
      ((σ.cycleOf (orbitRep σ o)) ^ (k₂ : ℕ)) (orbitRep σ o) := by
    simpa only [Equiv.Perm.cycleOf_pow_apply_self] using h
  have hdiff : ((σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ))) (orbitRep σ o) =
      orbitRep σ o := by
    have hmul : (σ.cycleOf (orbitRep σ o)) ^ (k₂ : ℕ) =
        (σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ)) *
          (σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hpow_c :
        (((σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ)))
          (((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ)) (orbitRep σ o))) =
            ((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ)) (orbitRep σ o) := by
      rw [← Equiv.Perm.mul_apply, ← hmul, heq_c]
    have hcomm :
        ((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ))
            (((σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ))) (orbitRep σ o)) =
          ((σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ)))
            (((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ)) (orbitRep σ o)) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
    rw [← hcomm] at hpow_c
    exact ((σ.cycleOf (orbitRep σ o)) ^ (k₁ : ℕ)).injective hpow_c
  have hc_ne : (σ.cycleOf (orbitRep σ o)) (orbitRep σ o) ≠ orbitRep σ o := by
    rwa [Equiv.Perm.cycleOf_apply_self]
  have hpow1 : (σ.cycleOf (orbitRep σ o)) ^ ((k₂ : ℕ) - (k₁ : ℕ)) = 1 :=
    (hc_cyc.pow_eq_one_iff' hc_ne).mpr hdiff
  have hdvd : orderOf (σ.cycleOf (orbitRep σ o)) ∣ (k₂ : ℕ) - (k₁ : ℕ) :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow1
  rw [hord] at hdvd
  have hk_lt : (k₂ : ℕ) - (k₁ : ℕ) < orbitLen σ o := lt_of_le_of_lt (Nat.sub_le _ _) k₂.2
  have hzero : (k₂ : ℕ) - (k₁ : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hk_lt
  exact Fin.ext (by omega)

private lemma orbitEquivFun_injOn {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    {k₁ k₂ : Fin (orbitLen σ o)}
    (h : (σ ^ (k₁ : ℕ)) (orbitRep σ o) = (σ ^ (k₂ : ℕ)) (orbitRep σ o)) :
    k₁ = k₂ := by
  by_cases hfix : σ (orbitRep σ o) = orbitRep σ o
  · have hlen : orbitLen σ o = 1 := by
      rw [orbitLen, orbitFinset_eq_singleton_of_fixed σ o hfix, Finset.card_singleton]
    exact Fin.ext (by omega)
  · rcases le_total (k₁ : ℕ) (k₂ : ℕ) with hle | hle
    · exact orbitEquivFun_injOn_le σ o hfix hle h
    · exact (orbitEquivFun_injOn_le σ o hfix hle h.symm).symm

/-- Equivalence between `Σ o : CycleOrbit σ, Fin (orbitLen σ o)` and `Fin n` sending
`⟨o, k⟩` to `(σ ^ k.1) (orbitRep σ o)`. -/
noncomputable def orbitEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Σ o : CycleOrbit σ, Fin (orbitLen σ o)) ≃ Fin n :=
  Equiv.ofBijective (fun p ↦ (σ ^ (p.2 : ℕ)) (orbitRep σ p.1))
    ⟨by
      rintro ⟨o₁, k₁⟩ ⟨o₂, k₂⟩ h
      have hm₁ : (σ ^ (k₁ : ℕ)) (orbitRep σ o₁) ∈ orbitFinset σ o₁ :=
        pow_orbitRep_mem_orbitFinset σ o₁ k₁.1
      have hm₂ : (σ ^ (k₂ : ℕ)) (orbitRep σ o₂) ∈ orbitFinset σ o₂ :=
        pow_orbitRep_mem_orbitFinset σ o₂ k₂.1
      have ho : o₁ = o₂ := by
        dsimp only at h
        rw [← (mem_orbitFinset_iff σ o₁ _).mp hm₁, h, (mem_orbitFinset_iff σ o₂ _).mp hm₂]
      subst ho
      exact congrArg (Sigma.mk o₁) (orbitEquivFun_injOn σ o₁ h),
    by
      intro x
      let o : CycleOrbit σ := orbitOf σ x
      have hx : x ∈ orbitFinset σ o := (mem_orbitFinset_iff σ o x).mpr rfl
      by_cases hfix : σ (orbitRep σ o) = orbitRep σ o
      · have hxs : x = orbitRep σ o := by
          rw [orbitFinset_eq_singleton_of_fixed σ o hfix, Finset.mem_singleton] at hx
          exact hx
        exact ⟨⟨o, ⟨0, orbitLen_pos σ o⟩⟩, by simp [hxs]⟩
      · have hx_same : σ.SameCycle (orbitRep σ o) x :=
          (mem_orbitFinset_iff_sameCycle σ o x).mp hx
        have hmem_supp : orbitRep σ o ∈ σ.support := Equiv.Perm.mem_support.mpr hfix
        obtain ⟨i, hi, heq⟩ := hx_same.exists_pow_eq_of_mem_support hmem_supp
        have hi_len : i < orbitLen σ o := by
          have hc : (σ.cycleOf (orbitRep σ o)).IsCycle := Equiv.Perm.isCycle_cycleOf σ hfix
          rw [← orderOf_cycleOf_eq_orbitLen σ o hfix, hc.orderOf]
          exact hi
        exact ⟨⟨o, ⟨i, hi_len⟩⟩, heq⟩⟩

/-- Evaluation of `orbitEquiv σ`. -/
@[simp]
theorem orbitEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    (k : Fin (orbitLen σ o)) :
    orbitEquiv σ ⟨o, k⟩ = (σ ^ (k : ℕ)) (orbitRep σ o) := by
  rfl

/-- Orbit component of `(orbitEquiv σ).symm x`. -/
theorem orbitEquiv_symm_fst_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ((orbitEquiv σ).symm x).1 = orbitOf σ x := by
  have hx := pow_orbitRep_mem_orbitFinset σ ((orbitEquiv σ).symm x).1 ((orbitEquiv σ).symm x).2.1
  rw [mem_orbitFinset_iff] at hx
  rw [← hx]
  congr 1
  exact (orbitEquiv σ).apply_symm_apply x

/-- `σ` acts on each orbit block as `TauCeti.cyclicShiftPerm (orbitLen σ o)`. -/
theorem apply_orbitEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ)
    (k : Fin (orbitLen σ o)) :
    σ (orbitEquiv σ ⟨o, k⟩) = orbitEquiv σ ⟨o, TauCeti.cyclicShiftPerm (orbitLen σ o) k⟩ := by
  rw [orbitEquiv_apply, orbitEquiv_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [TauCeti.cyclicShiftPerm_apply_val]
  by_cases hk : (k : ℕ) + 1 < orbitLen σ o
  · rw [Nat.mod_eq_of_lt hk]
  · have hk_eq : (k : ℕ) + 1 = orbitLen σ o := by have := k.2; omega
    rw [hk_eq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, pow_orbitLen_orbitRep]

/-- Column weights restricted to orbit `o : CycleOrbit σ`. -/
noncomputable def orbitWeights {R : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → R)
    (o : CycleOrbit σ) : Fin (orbitLen σ o) → R :=
  fun k ↦ b (orbitEquiv σ ⟨o, k⟩)

/-- Defining equation for `orbitWeights`. -/
theorem orbitWeights_def {R : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → R)
    (o : CycleOrbit σ) (k : Fin (orbitLen σ o)) :
    orbitWeights σ b o k = b (orbitEquiv σ ⟨o, k⟩) := by
  rfl

/-- Product of weights on orbit `o` equals the product over `orbitFinset σ o`. -/
theorem prod_orbitWeights {R : Type*} [CommMonoid R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) :
    ∏ k : Fin (orbitLen σ o), orbitWeights σ b o k = ∏ x ∈ orbitFinset σ o, b x := by
  refine Finset.prod_nbij (fun k ↦ orbitEquiv σ ⟨o, k⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _
    exact pow_orbitRep_mem_orbitFinset σ o k.1
  · intro k₁ _ k₂ _ h
    exact (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective h)).2 |> eq_of_heq
  · intro x hx
    have ho : ((orbitEquiv σ).symm x).1 = o :=
      (orbitEquiv_symm_fst_eq σ x).trans ((mem_orbitFinset_iff σ o x).mp hx)
    rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
    have hq : q = o := by rw [← ho, p]
    subst hq
    refine ⟨k, Finset.mem_univ _, ?_⟩
    change orbitEquiv σ ⟨q, k⟩ = x
    rw [← p, Equiv.apply_symm_apply]

/-- Reindexing any monomial-form matrix `permMat R σ * diagonal b` by `(orbitEquiv σ).symm` produces
a block-diagonal matrix of simple monomial blocks. -/
theorem reindex_permMat_mul_diagonal_eq_blockDiagonal' {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) :
    Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm (permMat R σ * Matrix.diagonal b) =
      Matrix.blockDiagonal' fun o : CycleOrbit σ ↦
        simpleMonomialMatrix (orbitWeights σ b o) := by
  ext ⟨o₁, k₁⟩ ⟨o₂, k₂⟩
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.mul_diagonal,
    permMat_apply, apply_orbitEquiv, Matrix.blockDiagonal'_apply]
  by_cases ho : o₁ = o₂
  · subst ho
    simp only [↓reduceDIte, cast_eq, simpleMonomialMatrix_apply, orbitWeights_def]
    have hiff : orbitEquiv σ ⟨o₁, k₁⟩ =
        orbitEquiv σ ⟨o₁, TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂⟩ ↔
          k₁ = TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂ := by
      constructor
      · intro heq
        exact (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).2 |> eq_of_heq
      · intro hk
        rw [hk]
    by_cases hk : k₁ = TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂
    · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, one_mul]
    · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, zero_mul]
  · simp only [dite_eq_right ho]
    have hne : orbitEquiv σ ⟨o₁, k₁⟩ ≠
        orbitEquiv σ ⟨o₂, TauCeti.cyclicShiftPerm (orbitLen σ o₂) k₂⟩ := fun heq ↦
      ho (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).1
    rw [ite_eq_right hne, zero_mul]

/-- The single-orbit simple monomial factor matrix for orbit `o`, acting as `permMat R σ * diag b`
on orbit `o` and as `1` outside orbit `o`. -/
def orbitBlockFactor {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → R)
    (o : CycleOrbit σ) : Matrix (Fin n) (Fin n) R :=
  permMat R (σ.cycleOf (orbitRep σ o)) *
    Matrix.diagonal fun i ↦ if orbitOf σ i = o then b i else 1

/-- Defining equation for `orbitBlockFactor`. -/
theorem orbitBlockFactor_def {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) :
    orbitBlockFactor σ b o =
      permMat R (Equiv.Perm.cycleOf σ (orbitRep σ o)) *
        Matrix.diagonal (fun i ↦ if orbitOf σ i = o then b i else 1) := by
  rfl

/-- Every `orbitBlockFactor σ b o` over a field `F` with `∀ i, b i ≠ 0` is a monomial matrix. -/
theorem isMonomialMatrix_orbitBlockFactor {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → F) (hb : ∀ i, b i ≠ 0) (o : CycleOrbit σ) :
    IsMonomialMatrix (orbitBlockFactor σ b o) := by
  rw [isMonomialMatrix_iff_exists_permMat_mul_diagonal]
  refine ⟨fun i ↦ if orbitOf σ i = o then Units.mk0 (b i) (hb i) else 1,
    Equiv.Perm.cycleOf σ (orbitRep σ o), ?_⟩
  rw [orbitBlockFactor_def]
  congr 1
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma reindex_orbitBlockFactor_eq {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) (o : CycleOrbit σ) :
    Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm (orbitBlockFactor σ b o) =
      Matrix.blockDiagonal'
        (Pi.mulSingle o (simpleMonomialMatrix (orbitWeights σ b o))) := by
  ext ⟨o₁, k₁⟩ ⟨o₂, k₂⟩
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, orbitBlockFactor_def,
    Matrix.mul_diagonal, permMat_apply, Matrix.blockDiagonal'_apply]
  have heq_o₂ : orbitOf σ (orbitEquiv σ ⟨o₂, k₂⟩) = o₂ :=
    (mem_orbitFinset_iff σ o₂ _).mp (pow_orbitRep_mem_orbitFinset σ o₂ k₂.1)
  by_cases ho : o₁ = o₂
  · subst ho
    simp only [↓reduceDIte, cast_eq, heq_o₂]
    by_cases ho_eq : o₁ = o
    · subst ho_eq
      have hsame : σ.SameCycle (orbitRep σ o₁) (orbitEquiv σ ⟨o₁, k₂⟩) :=
        (mem_orbitFinset_iff_sameCycle σ o₁ _).mp (pow_orbitRep_mem_orbitFinset σ o₁ k₂.1)
      rw [ite_eq_left rfl, hsame.cycleOf_apply, apply_orbitEquiv, Pi.mulSingle_eq_same,
        simpleMonomialMatrix_apply, orbitWeights_def]
      have hiff : orbitEquiv σ ⟨o₁, k₁⟩ =
          orbitEquiv σ ⟨o₁, TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂⟩ ↔
            k₁ = TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂ := by
        constructor
        · intro heq
          exact (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).2 |> eq_of_heq
        · intro hk
          rw [hk]
      by_cases hk : k₁ = TauCeti.cyclicShiftPerm (orbitLen σ o₁) k₂
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, one_mul]
      · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, zero_mul]
    · have hnsame : ¬σ.SameCycle (orbitRep σ o) (orbitEquiv σ ⟨o₁, k₂⟩) := by
        rw [← mem_orbitFinset_iff_sameCycle, mem_orbitFinset_iff, heq_o₂]
        exact ho_eq
      rw [ite_eq_right ho_eq, Equiv.Perm.cycleOf_apply_of_not_sameCycle hnsame,
        Pi.mulSingle_eq_of_ne ho_eq, Matrix.one_apply]
      have hiff : orbitEquiv σ ⟨o₁, k₁⟩ = orbitEquiv σ ⟨o₁, k₂⟩ ↔ k₁ = k₂ := by
        constructor
        · intro heq
          exact (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).2 |> eq_of_heq
        · intro hk
          rw [hk]
      by_cases hk : k₁ = k₂
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, one_mul]
      · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, zero_mul]
  · simp only [dite_eq_right ho]
    have hx_ne : orbitEquiv σ ⟨o₁, k₁⟩ ≠
        Equiv.Perm.cycleOf σ (orbitRep σ o) (orbitEquiv σ ⟨o₂, k₂⟩) := by
      by_cases ho₂ : o₂ = o
      · subst ho₂
        have hsame : σ.SameCycle (orbitRep σ o₂) (orbitEquiv σ ⟨o₂, k₂⟩) :=
          (mem_orbitFinset_iff_sameCycle σ o₂ _).mp (pow_orbitRep_mem_orbitFinset σ o₂ k₂.1)
        rw [hsame.cycleOf_apply, apply_orbitEquiv]
        intro heq
        exact ho (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).1
      · have hnsame : ¬σ.SameCycle (orbitRep σ o) (orbitEquiv σ ⟨o₂, k₂⟩) := by
          rw [← mem_orbitFinset_iff_sameCycle, mem_orbitFinset_iff, heq_o₂]
          exact ho₂
        rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hnsame]
        intro heq
        exact ho (Sigma.mk.inj_iff.mp ((orbitEquiv σ).injective heq)).1
    rw [ite_eq_right hx_ne, zero_mul]

/-- Distinct orbit-block factors commute. -/
theorem orbitBlockFactor_commute {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o₁ o₂ : CycleOrbit σ) :
    Commute (orbitBlockFactor σ b o₁) (orbitBlockFactor σ b o₂) := by
  have hinj : Function.Injective (Matrix.reindexAlgEquiv R R (orbitEquiv σ).symm :
      Matrix (Fin n) (Fin n) R → Matrix _ _ R) :=
    (Matrix.reindexAlgEquiv R R (orbitEquiv σ).symm).injective
  apply hinj
  simp only [map_mul, Matrix.coe_reindexAlgEquiv, reindex_orbitBlockFactor_eq,
    ← Matrix.blockDiagonal'_mul]
  congr 1
  funext o
  by_cases h12 : o₁ = o₂
  · subst h12; rfl
  · by_cases h1 : o = o₁
    · subst h1
      simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h12, Matrix.mul_one, Matrix.one_mul]
    · by_cases h2 : o = o₂
      · subst h2
        simp only [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_same, Matrix.one_mul, Matrix.mul_one]
      · simp only [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

/-- Orbit-block factors act on disjoint coordinate sets: for distinct orbits `o₁ ≠ o₂`, every
basis vector `Pi.single i 1` is fixed by at least one of the two factors. -/
theorem orbitBlockFactor_disjoint_support {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) {o₁ o₂ : CycleOrbit σ} (h12 : o₁ ≠ o₂)
    (i : Fin n) :
    orbitBlockFactor σ b o₁ *ᵥ Pi.single i (1 : R) = Pi.single i (1 : R) ∨
      orbitBlockFactor σ b o₂ *ᵥ Pi.single i (1 : R) = Pi.single i (1 : R) := by
  have helper : ∀ o : CycleOrbit σ, orbitOf σ i ≠ o →
      orbitBlockFactor σ b o *ᵥ Pi.single i (1 : R) = Pi.single i (1 : R) := by
    intro o hne
    ext j
    rw [orbitBlockFactor_def, ← Matrix.mulVec_mulVec, permMat_mulVec]
    dsimp only
    rw [Matrix.mulVec_diagonal, Equiv.Perm.cycleOf_inv]
    by_cases hjo : orbitOf σ j = o
    · have hsame_j : σ.SameCycle (orbitRep σ o) j :=
        (mem_orbitFinset_iff_sameCycle σ o j).mp ((mem_orbitFinset_iff σ o j).mpr hjo)
      have hsame_inv : σ⁻¹.SameCycle (orbitRep σ o) j := Equiv.Perm.sameCycle_inv.mpr hsame_j
      have hsame_val : (σ⁻¹.cycleOf (orbitRep σ o)) j = σ⁻¹ j := hsame_inv.cycleOf_apply
      have hne_ij : σ⁻¹ j ≠ i := by
        intro heq
        apply hne
        rw [← heq, orbitOf_symm_apply, hjo]
      rw [hsame_val, Pi.single_apply, Pi.single_apply, ite_eq_right hne_ij, mul_zero,
        ite_eq_right (fun (h : j = i) ↦ hne (h ▸ hjo))]
    · have hnsame_j : ¬σ⁻¹.SameCycle (orbitRep σ o) j := by
        rw [Equiv.Perm.sameCycle_inv, ← mem_orbitFinset_iff_sameCycle, mem_orbitFinset_iff]
        exact hjo
      rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hnsame_j, ite_eq_right hjo, one_mul]
  by_cases h1 : orbitOf σ i = o₁
  · exact Or.inr (helper o₂ (h1 ▸ h12))
  · exact Or.inl (helper o₁ h1)

/-- Product of all `orbitBlockFactor σ b o` equals `permMat R σ * Matrix.diagonal b`. -/
theorem prod_orbitBlockFactor_eq {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) :
    Finset.univ.noncommProd (fun o : CycleOrbit σ ↦ orbitBlockFactor σ b o)
        (fun o₁ _ o₂ _ _ ↦ orbitBlockFactor_commute σ b o₁ o₂) =
      permMat R σ * Matrix.diagonal b := by
  let reidx := Matrix.reindexAlgEquiv R R (orbitEquiv σ).symm
  have hinj : Function.Injective (reidx : Matrix (Fin n) (Fin n) R → Matrix _ _ R) :=
    reidx.injective
  apply hinj
  let g : CycleOrbit σ → ∀ o : CycleOrbit σ, Matrix (Fin (orbitLen σ o)) (Fin (orbitLen σ o)) R :=
    fun o ↦ Pi.mulSingle o (simpleMonomialMatrix (orbitWeights σ b o))
  let bhom := Matrix.blockDiagonal'RingHom (fun o : CycleOrbit σ ↦ Fin (orbitLen σ o)) R
  have hg_comm :
      ((Finset.univ : Finset (CycleOrbit σ)) : Set (CycleOrbit σ)).Pairwise
        (Function.onFun Commute g) := by
    intro o₁ _ o₂ _ h12
    funext o
    by_cases h1 : o = o₁
    · subst h1
      simp only [Pi.mul_apply, g, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h12,
        Matrix.mul_one, Matrix.one_mul]
    · by_cases h2 : o = o₂
      · subst h2
        simp only [Pi.mul_apply, g, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_same,
          Matrix.one_mul, Matrix.mul_one]
      · simp only [Pi.mul_apply, g, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]
  have hmap1 :
      reidx (Finset.univ.noncommProd (fun o : CycleOrbit σ ↦ orbitBlockFactor σ b o)
          (fun o₁ _ o₂ _ _ ↦ orbitBlockFactor_commute σ b o₁ o₂)) =
        Finset.univ.noncommProd (fun o ↦ reidx (orbitBlockFactor σ b o))
          (fun o₁ _ o₂ _ _ ↦ (orbitBlockFactor_commute σ b o₁ o₂).map reidx) :=
    Finset.map_noncommProd Finset.univ (fun o ↦ orbitBlockFactor σ b o) _ reidx
  have hcongr :
      Finset.univ.noncommProd (fun o ↦ reidx (orbitBlockFactor σ b o))
          (fun o₁ _ o₂ _ _ ↦ (orbitBlockFactor_commute σ b o₁ o₂).map reidx) =
        Finset.univ.noncommProd (fun o ↦ Matrix.blockDiagonal' (g o))
          (fun o₁ _ o₂ _ h12 ↦ (hg_comm (Finset.mem_univ o₁) (Finset.mem_univ o₂) h12).map
            bhom) := by
    refine Finset.noncommProd_congr rfl (fun o _ ↦ ?_) _
    dsimp only [reidx]
    rw [Matrix.coe_reindexAlgEquiv, reindex_orbitBlockFactor_eq]
  have hmap2 :
      Matrix.blockDiagonal' (Finset.univ.noncommProd g hg_comm) =
        Finset.univ.noncommProd (fun o ↦ Matrix.blockDiagonal' (g o))
          (fun o₁ _ o₂ _ h12 ↦ (hg_comm (Finset.mem_univ o₁) (Finset.mem_univ o₂) h12).map
            bhom) :=
    Finset.map_noncommProd Finset.univ g hg_comm bhom
  refine hmap1.trans (hcongr.trans (hmap2.symm.trans ?_))
  have hreidx_rhs :
      reidx (permMat R σ * Matrix.diagonal b) =
        Matrix.blockDiagonal' fun o : CycleOrbit σ ↦
          simpleMonomialMatrix (orbitWeights σ b o) := by
    dsimp only [reidx]
    rw [Matrix.coe_reindexAlgEquiv, reindex_permMat_mul_diagonal_eq_blockDiagonal']
  rw [hreidx_rhs]
  congr 1
  funext o
  have herase : Finset.univ.noncommProd g hg_comm =
      g o * (Finset.univ.erase o).noncommProd g
        (fun x _ y _ hxy ↦ hg_comm (Finset.mem_coe.mpr (Finset.mem_univ x))
          (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy) :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ o) g hg_comm).symm
  have hoff :
      ((Finset.univ.erase o).noncommProd g
        (fun x _ y _ hxy ↦ hg_comm (Finset.mem_coe.mpr (Finset.mem_univ x))
          (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy)) o = 1 := by
    refine Finset.noncommProd_induction _ g _ (fun h ↦ h o = 1)
      (fun x y hx hy ↦ ?_) rfl fun o' ho' ↦ ?_
    · rw [Pi.mul_apply, hx, hy, Matrix.mul_one]
    · dsimp only [g]
      exact Pi.mulSingle_eq_of_ne
        (M := fun q ↦ Matrix (Fin (orbitLen σ q)) (Fin (orbitLen σ q)) R)
        (Finset.ne_of_mem_erase ho').symm _
  rw [herase, Pi.mul_apply, hoff, Matrix.mul_one]
  dsimp only [g]
  rw [Pi.mulSingle_eq_same]

/-- Characteristic polynomial of any monomial matrix `permMat R σ * diagonal b` equals the product
of the characteristic polynomials of its simple monomial orbit blocks. -/
theorem charpoly_permMat_mul_diagonal_eq_prod_block {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) :
    (permMat R σ * Matrix.diagonal b).charpoly =
      ∏ o : CycleOrbit σ, (simpleMonomialMatrix (orbitWeights σ b o)).charpoly := by
  rw [← Matrix.charpoly_reindex (orbitEquiv σ).symm,
    reindex_permMat_mul_diagonal_eq_blockDiagonal', Matrix.charpoly_blockDiagonal']

/-- Explicit characteristic polynomial of any nonsingular monomial matrix over a field `F`:
`(permMat F σ * diagonal b).charpoly = ∏ o, (X ^ orbitLen σ o - C (∏ x ∈ orbitFinset σ o, b x))`.
-/
theorem charpoly_permMat_mul_diagonal {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → F) (hb : ∀ i, b i ≠ 0) :
    (permMat F σ * Matrix.diagonal b).charpoly =
      ∏ o : CycleOrbit σ,
        ((X : F[X]) ^ orbitLen σ o - C (∏ x ∈ orbitFinset σ o, b x)) := by
  rw [charpoly_permMat_mul_diagonal_eq_prod_block]
  refine Finset.prod_congr rfl fun o _ ↦ ?_
  rw [charpoly_simpleMonomialMatrix (orbitWeights σ b o) (fun k ↦ hb _), prod_orbitWeights]

/-- Signed characteristic polynomial of a monomial matrix over a commutative ring `R`. -/
theorem signedMatrixCharpoly_permMat_mul_diagonal {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) :
    signedMatrixCharpoly (permMat R σ * Matrix.diagonal b) =
      ∏ o : CycleOrbit σ,
        signedMatrixCharpoly (simpleMonomialMatrix (orbitWeights σ b o)) := by
  have hsum : ∑ o : CycleOrbit σ, orbitLen σ o = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (orbitEquiv σ)
  have hpow : (-1 : R[X]) ^ n = ∏ o : CycleOrbit σ, (-1 : R[X]) ^ orbitLen σ o := by
    symm
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [signedMatrixCharpoly_eq_neg_one_pow_mul_charpoly,
    charpoly_permMat_mul_diagonal_eq_prod_block, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun o _ ↦ ?_
  exact (signedMatrixCharpoly_eq_neg_one_pow_mul_charpoly _).symm

end CycleBlocks

end Papers.arxiv_2304_00398
