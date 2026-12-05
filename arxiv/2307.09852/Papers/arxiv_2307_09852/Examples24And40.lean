module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2307_09852.DefsAndTwoBlocks

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete HPDFs of Orders 24 and 40, Pell Difference Sets, and Open Questions

Formalization of Subsections 6.1 and 6.3 and Section 8 of Anamari Nakić, *A few more Hadamard
Partitioned Difference Families* (`arXiv:2307.09852v1`) under standard Lean axioms.

## Main declarations

- **Order 24 HPDFs (Subsection 6.1)**: $C_3 \rtimes C_8$ (`Semidirect24`,
  `neg_one_zmod3_pow_eight`, `semidirectA`, `semidirectB`, `semidirect_mul_inv_rule`,
  `isMulHPDF_semidirect24`), $SL(2, 3)$ (`sl23Equiv`, `isMulHPDF_sl23`),
  $\mathbb{Z}_3 \times D_8$ (`dihedral4X`, `dihedral4Y`, `zmod3DihedralEquiv`,
  `isMulHPDF_zmod3_dihedral4`), `Finpartition` forms, and pairwise non-isomorphisms
  (`splitMetacyclic24_not_mulEquiv_sl23`, `splitMetacyclic24_not_mulEquiv_zmod3_dihedral4`,
  `sl23_not_mulEquiv_zmod3_dihedral4`).
- **Cyclic order 40 HPDF (Subsection 6.3)**: `singerForty`, `isDifferenceSet_singerForty`,
  `rdsForty`, `isRelativeDifferenceSet_rdsForty`, `{13}` counterexamples
  (`not_isHPDF_zmod40_thirteen_*`), and repaired `isHPDF_zmod40_thirtyFive`.
- **Pell difference sets and open questions (Section 8)**: `IsMulPellDifferenceSet`,
  `IsPellDifferenceSet`, `exists_isMulHPDF`/`exists_isHPDF`, Pell-equation squareness over `ℤ`
  and `ℕ` (`pell_int_repaired`, `pell_nat_square_sub`, `pell_int_counterexample`),
  `isPellDifferenceSet_zmod4`, `first_five_nontrivial_pell_triples`, `ExistsNonTrivialPellDS`,
  `ExistsGeomProgressionPDF`, `geomProg_mul_sub_one_eq_sum`, `geomProg_mul_sub_one_eq_div`,
  `geomProg_printed_numerator_lt`, `geomProg_hadamard_iff`, and realizations for `(1, n)`, `(3, 1)`,
  `(3, 2)`.

## Source correspondence

- `main.tex`: Subsections 6.1 (`\label{24}`,
  `\label{semidirectrule}`, `main.tex:475-529`), 6.3 (`\label{40}`, `main.tex:618-664`), and
  Section 8 (`\label{Pell}`, `main.tex:715-795`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

section FinEquivCounting

private lemma mulDiffCount_map_fin {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (op : Fin n → Fin n → Fin n) (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹)
    (A B : Finset (Fin n)) (k : Fin n) :
    Finset.mulDiffCount (A.map e.toEmbedding) (B.map e.toEmbedding) (e k) =
      #((A ×ˢ B).filter fun p ↦ op p.1 p.2 = k) := by
  rw [Finset.mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp
    rcases mem_map.mp hp.1.1 with ⟨i, hi, rfl⟩; rcases mem_map.mp hp.1.2 with ⟨j, hj, rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using hi, by simpa using hj⟩, ?_⟩
    change op (e.symm (e i)) (e.symm (e j)) = k
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact e.injective (by rw [hop]; exact hp.2)
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; injection h with h1 h2
    exact Prod.ext (e.symm.injective h1) (e.symm.injective h2)
  · rintro ⟨i, j⟩ hp; rw [mem_filter, mem_product] at hp
    exact ⟨(e i, e j), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩, by dsimp only; rw [← hop, hp.2]⟩,
      by simp⟩

private lemma forall_ne_one_iff_fin {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G)
    {i₀ : Fin n} (hi₀ : e i₀ = 1) {P : G → Prop} :
    (∀ g : G, g ≠ 1 → P g) ↔ ∀ k : Fin n, k ≠ i₀ → P (e k) :=
  ⟨fun h k hk ↦ h (e k) fun h1 ↦ hk (e.injective (h1.trans hi₀.symm)), fun h g hg ↦ by
    simpa only [Equiv.apply_symm_apply] using h (e.symm g) fun hs ↦
      hg (by rw [← e.apply_symm_apply g, hs, hi₀])⟩

private lemma mulDiffCount_singleton_self {G : Type*} [Group G] [DecidableEq G]
    (a g : G) (hg : g ≠ 1) : Finset.mulDiffCount ({a} : Finset G) {a} g = 0 := by
  rw [Finset.mulDiffCount_singleton, mul_inv_cancel, ite_eq_right]; exact fun h ↦ absurd h.symm hg

private lemma addDiffCount_singleton_self {G : Type*} [AddGroup G] [DecidableEq G]
    (a g : G) (hg : g ≠ 0) : Finset.addDiffCount ({a} : Finset G) {a} g = 0 := by
  rw [Finset.addDiffCount_singleton, add_neg_cancel, ite_eq_right]; exact fun h ↦ absurd h.symm hg

private lemma sdiff_map_equiv {α G : Type*} [Fintype α] [Fintype G] [DecidableEq α] [DecidableEq G]
    (e : α ≃ G) (S : Finset α) :
    Finset.univ \ S.map e.toEmbedding = (Finset.univ \ S).map e.toEmbedding := by
  ext x; simp only [mem_sdiff, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hx ↦ ⟨e.symm x, fun h ↦ hx ⟨e.symm x, h, e.apply_symm_apply x⟩, e.apply_symm_apply x⟩,
    fun ⟨_, ha, hax⟩ ⟨_, hb, hbx⟩ ↦ ha (e.injective (hbx.trans hax.symm) ▸ hb)⟩

private lemma biUnion_map_equiv {ι α G : Type*} [Fintype ι] [DecidableEq α] [DecidableEq G]
    (e : α ≃ G) (idx : ι → Finset α) :
    Finset.univ.biUnion (fun i ↦ (idx i).map e.toEmbedding) =
      (Finset.univ.biUnion idx).map e.toEmbedding := by
  ext x; simp only [mem_biUnion, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, a, ha, h⟩ ↦ ⟨a, ⟨i, ha⟩, h⟩, fun ⟨a, ⟨i, ha⟩, h⟩ ↦ ⟨i, a, ha, h⟩⟩

private lemma isMulHPDF_snoc_of_fin24 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcardG : Fintype.card G = 24) (e : Fin 24 ≃ G) (op : Fin 24 → Fin 24 → Fin 24)
    (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹) (hi₀ : e 0 = 1)
    (idx : Fin 5 → Finset (Fin 24)) (B₀ : Fin 5 → Finset G)
    (hB₀ : ∀ i, B₀ i = (idx i).map e.toEmbedding) (U_idx : Finset (Fin 24))
    (hU : Finset.univ.biUnion idx = U_idx) (hk0 : ∀ i, #(idx i) = (![1, 1, 1, 2, 2] : Fin 5 → ℕ) i)
    (hne0 : ∀ i, (idx i).Nonempty) (hdisj0 : Pairwise fun i j ↦ Disjoint (idx i) (idx j))
    (hdec : ∀ m : Fin 24, m ≠ 0 →
      (∑ i : Fin 5, #((idx i ×ˢ idx i).filter fun p ↦ op p.1 p.2 = m)) +
        #((U_idx ×ˢ U_idx).filter fun p ↦ op p.1 p.2 = m) = 2) :
    IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 (Fin.snoc B₀ (Finset.univ \ Finset.univ.biUnion B₀)) := by
  rw [show ![1, 1, 1, 2, 2, 17] = Fin.snoc (![1, 1, 1, 2, 2] : Fin 5 → ℕ)
      (2 * 12 - ∑ i : Fin 5, ![1, 1, 1, 2, 2] i) from by ext i; fin_cases i <;> decide,
    isMulHPDF_snoc_sdiff_iff hcardG (fun i ↦ by rw [hB₀, card_map, hk0 i])
      (fun i ↦ by rw [hB₀]; exact (hne0 i).map)
      (fun i j hij ↦ by dsimp only; rw [hB₀, hB₀, Finset.disjoint_map]; exact hdisj0 hij)
      (by decide) (by decide), forall_ne_one_iff_fin e hi₀,
    show Finset.univ.biUnion B₀ = U_idx.map e.toEmbedding from by
      rw [show Finset.univ.biUnion B₀ = Finset.univ.biUnion (fun i ↦ (idx i).map e.toEmbedding)
        from congrArg Finset.univ.biUnion (funext hB₀), biUnion_map_equiv, hU]]
  intro m hm; simp_rw [hB₀, mulDiffCount_map_fin e op hop]; exact hdec m hm

end FinEquivCounting

section Order24Examples

/-! ### 1. Group 1: $C_3 \rtimes C_8$ (`SplitMetacyclicGroup 3 8 (-1)`) -/

/-- Canonical `Fintype` instance on `SplitMetacyclicGroup m d u hu` for positive `m, d`. -/
scoped instance instFintypeSplitMetacyclicGroup (m d : ℕ) [NeZero m] [NeZero d]
    (u : (ZMod m)ˣ) (hu : u ^ d = 1) : Fintype (SplitMetacyclicGroup m d u hu) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The unit `-1` in `(ZMod 3)ˣ` satisfies `(-1)^8 = 1`. -/
lemma neg_one_zmod3_pow_eight : ((-1 : (ZMod 3)ˣ) ^ 8) = 1 := by decide

/-- Order-24 split metacyclic group $C_3 \rtimes C_8$. -/
abbrev Semidirect24 : Type := SplitMetacyclicGroup 3 8 (-1) neg_one_zmod3_pow_eight

/-- Order-8 generator `a` of $C_3 \rtimes C_8$, realized as `SplitMetacyclicGroup.s`. -/
def semidirectA : Semidirect24 := SplitMetacyclicGroup.s 3 8 (-1) neg_one_zmod3_pow_eight

/-- Definitional unfolding of `semidirectA`. -/
lemma semidirectA_def : semidirectA = SplitMetacyclicGroup.s 3 8 (-1) neg_one_zmod3_pow_eight := rfl

/-- Order-3 generator `b` of $C_3 \rtimes C_8$, realized as `SplitMetacyclicGroup.a`. -/
def semidirectB : Semidirect24 := SplitMetacyclicGroup.a 3 8 (-1) neg_one_zmod3_pow_eight

/-- Definitional unfolding of `semidirectB`. -/
lemma semidirectB_def : semidirectB = SplitMetacyclicGroup.a 3 8 (-1) neg_one_zmod3_pow_eight := rfl

private lemma semidirectA_zpow (k : ℤ) :
    semidirectA ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod 8)) := by
  rw [semidirectA_def, SplitMetacyclicGroup.s_def, ← map_zpow]
  congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

private lemma semidirectB_zpow (k : ℤ) :
    semidirectB ^ k = SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod 3)) := by
  rw [semidirectB_def, SplitMetacyclicGroup.a_def, ← map_zpow]
  congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

/-- The generator `semidirectA` satisfies `a ^ 8 = 1`. -/
theorem semidirectA_pow_eight : semidirectA ^ 8 = 1 := by
  simpa using (by rw [semidirectA_zpow, show ((8 : ℤ) : ZMod 8) = 0 by decide, ofAdd_zero,
    map_one] : semidirectA ^ (8 : ℤ) = 1)

/-- The generator `semidirectA` does not satisfy `a ^ 4 = 1`. -/
theorem semidirectA_pow_four_ne_one : semidirectA ^ 4 ≠ 1 := fun h ↦ by
  have hz : semidirectA ^ (4 : ℤ) = 1 := by simpa using h
  rw [semidirectA_zpow] at hz
  exact absurd (by simpa [← ofAdd_zero] using SemidirectProduct.inr_injective hz) (by decide)

/-- The generator `semidirectB` satisfies `b ^ 3 = 1`. -/
theorem semidirectB_pow_three : semidirectB ^ 3 = 1 := by
  simpa using (by rw [semidirectB_zpow, show ((3 : ℤ) : ZMod 3) = 0 by decide, ofAdd_zero,
    map_one] : semidirectB ^ (3 : ℤ) = 1)

/-- The generator `semidirectA` has order `8`. -/
theorem orderOf_semidirectA : orderOf semidirectA = 8 := by
  refine (orderOf_eq_iff (by decide)).mpr ⟨semidirectA_pow_eight, fun m hm hpos hpow ↦ ?_⟩
  have hz : semidirectA ^ (m : ℤ) = 1 := by simpa using hpow
  rw [semidirectA_zpow] at hz
  have h0 : (m : ZMod 8) = 0 := by simpa [← ofAdd_zero] using SemidirectProduct.inr_injective hz
  rw [ZMod.natCast_eq_zero_iff] at h0; exact absurd (Nat.le_of_dvd hpos h0) (not_le_of_gt hm)

/-- The generator `semidirectB` has order `3`. -/
theorem orderOf_semidirectB : orderOf semidirectB = 3 := by
  refine (orderOf_eq_iff (by decide)).mpr ⟨semidirectB_pow_three, fun m hm hpos hpow ↦ ?_⟩
  have hz : semidirectB ^ (m : ℤ) = 1 := by simpa using hpow
  rw [semidirectB_zpow] at hz
  have h0 : (m : ZMod 3) = 0 := by simpa [← ofAdd_zero] using SemidirectProduct.inl_injective hz
  rw [ZMod.natCast_eq_zero_iff] at h0; exact absurd (Nat.le_of_dvd hpos h0) (not_le_of_gt hm)

/-- Defining semidirect relation `a * b⁻¹ = b * a` in `C_3 ⋊ C_8`. -/
theorem semidirectA_mul_inv_semidirectB :
    semidirectA * semidirectB⁻¹ = semidirectB * semidirectA := by
  have hconj := SplitMetacyclicGroup.conj_s_inl 3 8 (-1) neg_one_zmod3_pow_eight (1 : ZMod 3)
  rw [← semidirectA_def, show SemidirectProduct.inl
      (φ := SplitMetacyclicGroup.action 3 8 (-1) neg_one_zmod3_pow_eight)
      (Multiplicative.ofAdd (1 : ZMod 3)) = semidirectB from rfl,
    show ((-1 : (ZMod 3)ˣ) : ZMod 3) * 1 = -1 by decide, show SemidirectProduct.inl
      (φ := SplitMetacyclicGroup.action 3 8 (-1) neg_one_zmod3_pow_eight)
      (Multiplicative.ofAdd (-1 : ZMod 3)) = semidirectB⁻¹ from by
        rw [semidirectB_def, SplitMetacyclicGroup.a_def, ← map_inv, ← ofAdd_neg]] at hconj
  have h1 : semidirectA * semidirectB = semidirectB⁻¹ * semidirectA := by
    calc semidirectA * semidirectB = (semidirectA * semidirectB * semidirectA⁻¹) * semidirectA := by
          group
      _ = semidirectB⁻¹ * semidirectA := by rw [hconj]
  calc semidirectA * semidirectB⁻¹
      = semidirectB * (semidirectB⁻¹ * semidirectA) * semidirectB⁻¹ := by group
    _ = semidirectB * (semidirectA * semidirectB) * semidirectB⁻¹ := by rw [← h1]
    _ = semidirectB * semidirectA := by group

private lemma neg_one_unit_zpow_eq {R : Type*} [Ring R] (k : ℤ) :
    (((-1 : Rˣ) ^ k : Rˣ) : R) = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp only [even_two, Even.mul_right, ↓reduceIte, ← two_mul, zpow_mul,
      show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp, one_zpow, Units.val_one]
  · simp only [Int.not_even_two_mul_add_one, ↓reduceIte, zpow_add, zpow_mul,
      show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp, one_zpow, one_mul, zpow_one,
      Units.val_neg, Units.val_one]

private lemma semidirect_conj_a_zpow_b_zpow (k m : ℤ) :
    semidirectA ^ k * semidirectB ^ m * semidirectA ^ (-k) =
      semidirectB ^ ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * m) := by
  rw [semidirectA_zpow, semidirectA_zpow, semidirectB_zpow, semidirectB_zpow]
  have hneg : SemidirectProduct.inr
      (φ := SplitMetacyclicGroup.action 3 8 (-1) neg_one_zmod3_pow_eight)
      (Multiplicative.ofAdd ((-k : ℤ) : ZMod 8)) =
      SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod 8))⁻¹ := by
    rw [← ofAdd_neg, Int.cast_neg]
  rw [hneg, ← SemidirectProduct.inl_aut, SplitMetacyclicGroup.action_ofAdd_intCast]
  congr 2; apply Multiplicative.toAdd.injective
  simp only [Int.cast_mul, neg_one_unit_zpow_eq]; split_ifs <;> simp

/-- Ratio formula in $C_3 \rtimes C_8$ for integer exponents:
`(a ^ i₁ * b ^ j₁) * (a ^ i₂ * b ^ j₂)⁻¹ = a ^ (i₁ - i₂) * b ^ (((-1 : ℤˣ) ^ i₂ : ℤ) * (j₁ - j₂))`.
-/
theorem semidirect_mul_inv_rule (i₁ i₂ j₁ j₂ : ℤ) :
    (semidirectA ^ i₁ * semidirectB ^ j₁) * (semidirectA ^ i₂ * semidirectB ^ j₂)⁻¹ =
      semidirectA ^ (i₁ - i₂) *
        semidirectB ^ ((((-1 : ℤˣ) ^ i₂ : ℤˣ) : ℤ) * (j₁ - j₂)) := by
  calc (semidirectA ^ i₁ * semidirectB ^ j₁) * (semidirectA ^ i₂ * semidirectB ^ j₂)⁻¹
      = (semidirectA ^ i₁ * semidirectA ^ (-i₂)) *
          (semidirectA ^ i₂ * (semidirectB ^ j₁ * (semidirectB ^ j₂)⁻¹) * semidirectA ^ (-i₂)) := by
          rw [mul_inv_rev, zpow_neg]; group
    _ = _ := by rw [← zpow_add, ← sub_eq_add_neg, ← zpow_sub, semidirect_conj_a_zpow_b_zpow]

/-- Ratio formula in $C_3 \rtimes C_8$ for natural-number exponents. -/
theorem semidirect_mul_inv_rule_nat (i₁ i₂ j₁ j₂ : ℕ) :
    (semidirectA ^ i₁ * semidirectB ^ j₁) * (semidirectA ^ i₂ * semidirectB ^ j₂)⁻¹ =
      semidirectA ^ ((i₁ : ℤ) - i₂) * semidirectB ^ ((-1 : ℤ) ^ i₂ * ((j₁ : ℤ) - j₂)) := by
  have h := semidirect_mul_inv_rule i₁ i₂ j₁ j₂
  rwa [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
    show ((((-1 : ℤˣ) ^ (i₂ : ℤ) : ℤˣ) : ℤ)) = (-1 : ℤ) ^ i₂ by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]] at h

private lemma semidirect_coords_pow (i : ZMod 8) (j : ZMod 3) :
    (semidirectA ^ i.val * semidirectB ^ j.val).left =
      Multiplicative.ofAdd ((if i.val % 2 = 0 then (1 : ZMod 3) else -1) * j) ∧
    (semidirectA ^ i.val * semidirectB ^ j.val).right = Multiplicative.ofAdd i := by
  have ha : semidirectA ^ i.val =
      SemidirectProduct.inr (Multiplicative.ofAdd ((i.val : ℤ) : ZMod 8)) := by
    simpa [← zpow_natCast] using semidirectA_zpow (i.val : ℤ)
  have hb : semidirectB ^ j.val = SemidirectProduct.inl (Multiplicative.ofAdd j) := by
    simpa [← zpow_natCast, ZMod.natCast_zmod_val] using semidirectB_zpow j.val
  rw [ha, hb]; refine ⟨?_, by simp⟩
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, one_mul]
  rw [SplitMetacyclicGroup.action_ofAdd_intCast, neg_one_unit_zpow_eq]
  have hev : Even (i.val : ℤ) ↔ i.val % 2 = 0 := by rw [Int.even_iff]; omega
  simp only [hev]

/-- Forward bijection map `Fin 24 → Semidirect24`, sending `3 * i + j ↦ a ^ i * b ^ j`. -/
def semidirectOfFin24 (k : Fin 24) : Semidirect24 :=
  semidirectA ^ (k.val / 3) * semidirectB ^ (k.val % 3)

/-- Inverse bijection map `Semidirect24 → Fin 24`. -/
def semidirectToFin24 (g : Semidirect24) : Fin 24 :=
  let i : ZMod 8 := Multiplicative.toAdd g.right
  let c : ZMod 3 := Multiplicative.toAdd g.left
  let j : ZMod 3 := if i.val % 2 = 0 then c else -c
  ⟨3 * i.val + j.val, by have := i.val_lt; have := j.val_lt; omega⟩

/-- Explicit bijection `Fin 24 ≃ SplitMetacyclicGroup 3 8 (-1) _`. -/
def semidirectEquivFin24 : Fin 24 ≃ Semidirect24 where
  toFun := semidirectOfFin24
  invFun := semidirectToFin24
  left_inv k := by
    have hi : ((k.val / 3 : ℕ) : ZMod 8).val = k.val / 3 := ZMod.val_cast_of_lt (by omega)
    have hj : ((k.val % 3 : ℕ) : ZMod 3).val = k.val % 3 :=
      ZMod.val_cast_of_lt (Nat.mod_lt _ (by decide))
    have hc := semidirect_coords_pow ((k.val / 3 : ℕ) : ZMod 8) ((k.val % 3 : ℕ) : ZMod 3)
    rw [hi, hj] at hc; apply Fin.ext; dsimp only [semidirectToFin24, semidirectOfFin24]
    simp only [hc.1, hc.2, toAdd_ofAdd, hi]
    rw [show (if (k.val / 3) % 2 = 0 then (if (k.val / 3) % 2 = 0 then (1 : ZMod 3) else -1) *
        ((k.val % 3 : ℕ) : ZMod 3) else -((if (k.val / 3) % 2 = 0 then (1 : ZMod 3) else -1) *
        ((k.val % 3 : ℕ) : ZMod 3))) = ((k.val % 3 : ℕ) : ZMod 3) by split_ifs <;> ring, hj]
    omega
  right_inv g := by
    let i : ZMod 8 := Multiplicative.toAdd g.right; let c : ZMod 3 := Multiplicative.toAdd g.left
    let j0 : ZMod 3 := if i.val % 2 = 0 then c else -c
    have hc := semidirect_coords_pow i j0
    have hd : (3 * i.val + j0.val) / 3 = i.val := by have := j0.val_lt; omega
    have hm : (3 * i.val + j0.val) % 3 = j0.val := by have := j0.val_lt; omega
    apply SemidirectProduct.ext <;> apply Multiplicative.toAdd.injective
    · change Multiplicative.toAdd (semidirectA ^ ((3 * i.val + j0.val) / 3) *
        semidirectB ^ ((3 * i.val + j0.val) % 3)).left = c
      rw [hd, hm, hc.1, toAdd_ofAdd]; dsimp only [j0]; split_ifs <;> ring
    · change Multiplicative.toAdd (semidirectA ^ ((3 * i.val + j0.val) / 3) *
        semidirectB ^ ((3 * i.val + j0.val) % 3)).right = i
      rw [hd, hm, hc.2, toAdd_ofAdd]

/-- Cardinality of `SplitMetacyclicGroup 3 8 (-1) _` is `24`. -/
theorem fintypeCard_semidirect24 : Fintype.card Semidirect24 = 24 := by
  simpa using (Fintype.card_congr semidirectEquivFin24).symm

private def semidirectDiffFin24 (x y : Fin 24) : Fin 24 :=
  ⟨3 * ((8 + x.val / 3 - y.val / 3) % 8) +
      if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3, by
    have h1 : (8 + x.val / 3 - y.val / 3) % 8 < 8 := Nat.mod_lt _ (by decide)
    have h2 : (if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3) < 3 := by split_ifs <;> exact Nat.mod_lt _ (by decide)
    omega⟩

private lemma zmod_add_sub_mod_eq {m : ℕ} {a b : ℕ} (hb : b ≤ m + a) :
    (((m + a - b) % m : ℕ) : ZMod m) = ((a : ℤ) - b : ZMod m) := by
  rw [← Int.cast_natCast ((m + a - b) % m), ← Int.cast_natCast b,
    ← Int.cast_sub (a : ℤ) (b : ℤ), ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  have hdm : ((m + a - b : ℕ) : ℤ) = m * ((m + a - b) / m : ℕ) + ((m + a - b) % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod (m + a - b) m).symm
  rw [Nat.cast_sub hb, Nat.cast_add] at hdm
  exact ⟨((m + a - b) / m : ℕ) - 1, by linear_combination hdm⟩

private lemma semidirectEquivFin24_diff (x y : Fin 24) :
    semidirectEquivFin24 (semidirectDiffFin24 x y) =
      semidirectEquivFin24 x * (semidirectEquivFin24 y)⁻¹ := by
  dsimp only [semidirectEquivFin24, Equiv.coe_fn_mk, semidirectOfFin24, semidirectDiffFin24]
  rw [semidirect_mul_inv_rule_nat]
  have hr : (if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3) < 3 := by split_ifs <;> exact Nat.mod_lt _ (by decide)
  rw [show (3 * ((8 + x.val / 3 - y.val / 3) % 8) +
      if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3) / 3 = (8 + x.val / 3 - y.val / 3) % 8 by omega,
    show (3 * ((8 + x.val / 3 - y.val / 3) % 8) +
      if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3) % 3 =
      if (y.val / 3) % 2 = 0 then (3 + x.val % 3 - y.val % 3) % 3
      else (3 + y.val % 3 - x.val % 3) % 3 by omega,
    ← zpow_natCast semidirectA, ← zpow_natCast semidirectB,
    semidirectA_zpow, semidirectA_zpow, semidirectB_zpow, semidirectB_zpow]
  congr 1
  · congr 2; simp only [Int.cast_natCast, Int.cast_sub]
    exact zmod_add_sub_mod_eq (by omega : y.val / 3 ≤ 8 + x.val / 3)
  · congr 2; simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul]
    rcases Nat.mod_two_eq_zero_or_one (y.val / 3) with h0 | h1
    · obtain ⟨r, hr2⟩ : ∃ r : ℕ, y.val / 3 = 2 * r := ⟨y.val / 3 / 2, by omega⟩
      simp only [h0, ↓reduceIte,
        show (-1 : ℤ) ^ (y.val / 3) = 1 by rw [hr2, pow_mul]; norm_num, Int.cast_one, one_mul]
      exact zmod_add_sub_mod_eq (by omega : y.val % 3 ≤ 3 + x.val % 3)
    · obtain ⟨r, hr2⟩ : ∃ r : ℕ, y.val / 3 = 2 * r + 1 := ⟨y.val / 3 / 2, by omega⟩
      simp only [h1, one_ne_zero, ↓reduceIte,
        show (-1 : ℤ) ^ (y.val / 3) = -1 by rw [hr2, pow_add, pow_mul]; norm_num,
        Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub]
      exact zmod_add_sub_mod_eq (by omega : x.val % 3 ≤ 3 + y.val % 3)

/-- Block $B_1$ (size 17) of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock1 : Finset Semidirect24 :=
  let a := semidirectA; let b := semidirectB
  {1, a, a ^ 2, a ^ 3, a ^ 4, a ^ 6, a ^ 7, b, a * b, a ^ 3 * b, a ^ 4 * b, a ^ 5 * b,
    a ^ 6 * b, b ^ 2, a * b ^ 2, a ^ 2 * b ^ 2, a ^ 4 * b ^ 2}
/-- Block $B_2 = \{a^3 b^2\}$ of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock2 : Finset Semidirect24 := {semidirectA ^ 3 * semidirectB ^ 2}
/-- Block $B_3 = \{a^5 b^2\}$ of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock3 : Finset Semidirect24 := {semidirectA ^ 5 * semidirectB ^ 2}
/-- Block $B_4 = \{a^7 b^2\}$ of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock4 : Finset Semidirect24 := {semidirectA ^ 7 * semidirectB ^ 2}
/-- Block $B_5 = \{a^5, a^2 b\}$ of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock5 : Finset Semidirect24 := {semidirectA ^ 5, semidirectA ^ 2 * semidirectB}
/-- Block $B_6 = \{a^7 b, a^6 b^2\}$ of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
def semidirectBlock6 : Finset Semidirect24 :=
  {semidirectA ^ 7 * semidirectB, semidirectA ^ 6 * semidirectB ^ 2}
/-- The five small blocks `[B₂, B₃, B₄, B₅, B₆]` in $C_3 \rtimes C_8$. -/
def semidirectSmallBlocks : Fin 5 → Finset Semidirect24 :=
  ![semidirectBlock2, semidirectBlock3, semidirectBlock4, semidirectBlock5, semidirectBlock6]
/-- The 6-block family `[B₁, B₂, B₃, B₄, B₅, B₆]` in $C_3 \rtimes C_8$. -/
def semidirectBlocks : Fin 6 → Finset Semidirect24 :=
  ![semidirectBlock1, semidirectBlock2, semidirectBlock3, semidirectBlock4, semidirectBlock5,
    semidirectBlock6]

private def semidirectSmallIdx : Fin 5 → Finset (Fin 24) :=
  ![{11}, {17}, {23}, {15, 7}, {22, 20}]

private lemma semidirectSmallBlocks_eq_map (i : Fin 5) :
    semidirectSmallBlocks i = (semidirectSmallIdx i).map semidirectEquivFin24.toEmbedding := by
  fin_cases i <;>
    simp [semidirectSmallBlocks, semidirectSmallIdx, semidirectBlock2, semidirectBlock3,
      semidirectBlock4, semidirectBlock5, semidirectBlock6, semidirectEquivFin24,
      semidirectOfFin24]

private lemma semidirectBlock1_eq_sdiff :
    semidirectBlock1 = Finset.univ \ Finset.univ.biUnion semidirectSmallBlocks := by
  have hunion : Finset.univ.biUnion semidirectSmallBlocks =
      ({7, 11, 15, 17, 20, 22, 23} : Finset (Fin 24)).map semidirectEquivFin24.toEmbedding := by
    rw [show Finset.univ.biUnion semidirectSmallBlocks =
      Finset.univ.biUnion (fun i ↦ (semidirectSmallIdx i).map semidirectEquivFin24.toEmbedding)
      from congrArg Finset.univ.biUnion (funext semidirectSmallBlocks_eq_map), biUnion_map_equiv]
    congr 1; decide
  have hb1 : semidirectBlock1 =
      ({0, 3, 6, 9, 12, 18, 21, 1, 4, 10, 13, 16, 19, 2, 5, 8, 14} : Finset (Fin 24)).map
        semidirectEquivFin24.toEmbedding := by
    simp only [semidirectBlock1, map_insert, map_singleton, Equiv.coe_toEmbedding,
      semidirectEquivFin24, Equiv.coe_fn_mk, semidirectOfFin24]
    norm_num
  rw [hunion, sdiff_map_equiv, hb1]; congr 1; decide

/-- The ordered partition `[B₂, B₃, B₄, B₅, B₆, B₁]` of $C_3 \rtimes C_8$ is a
`(24, [1, 1, 1, 2, 2, 17], 12)`-HPDF. -/
theorem isMulHPDF_semidirect24_ordered :
    IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 (Fin.snoc semidirectSmallBlocks semidirectBlock1) := by
  rw [semidirectBlock1_eq_sdiff]
  exact isMulHPDF_snoc_of_fin24 fintypeCard_semidirect24 semidirectEquivFin24
    semidirectDiffFin24 semidirectEquivFin24_diff
    (by simp [semidirectEquivFin24, semidirectOfFin24]) semidirectSmallIdx semidirectSmallBlocks
    semidirectSmallBlocks_eq_map {7, 11, 15, 17, 20, 22, 23} (by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    (by decide)

/-- The 6-block partition `[B₁, B₂, B₃, B₄, B₅, B₆]` of $C_3 \rtimes C_8$ is a
`(24, [17, 1, 1, 1, 2, 2], 12)`-HPDF. -/
theorem isMulHPDF_semidirect24 : IsMulHPDF ![17, 1, 1, 1, 2, 2] 12 semidirectBlocks := by
  let σ : Fin 6 ≃ Fin 6 :=
    { toFun := fun i ↦ if i = 0 then 5 else ⟨i.val - 1, by omega⟩
      invFun := fun i ↦ if h : i = 5 then 0 else ⟨i.val + 1, by
        have := i.isLt; have hv : i.val ≠ 5 := fun h' ↦ h (Fin.ext h'); omega⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hperm := (isMulHPDF_comp_equiv_iff σ).mpr isMulHPDF_semidirect24_ordered
  rw [show ![1, 1, 1, 2, 2, 17] ∘ σ = ![17, 1, 1, 1, 2, 2] by ext i; fin_cases i <;> decide,
    show Fin.snoc semidirectSmallBlocks semidirectBlock1 ∘ σ = semidirectBlocks by
      ext i x; fin_cases i <;> simp [σ, semidirectBlocks, semidirectSmallBlocks]] at hperm
  exact hperm

/-- `Finpartition` form of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $C_3 \rtimes C_8$. -/
theorem isMulHPDFOfSizes_semidirect24 :
    IsMulHPDFOfSizes {1, 1, 1, 2, 2, 17} 12 isMulHPDF_semidirect24.1.toFinpartition := by
  have h := isMulHPDF_semidirect24.isMulHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![17, 1, 1, 1, 2, 2] : Multiset ℕ) = {1, 1, 1, 2, 2, 17} by decide] at h

/-! ### 2. Group 2: $SL(2, 3)$ -/

/-- Explicit `2 × 2` matrix over `ZMod 3` built via `Matrix.of`. -/
def mat22 (a b c d : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Element of $SL(2, 3)$ specified by its four entries `(a, b, c, d)` with `a*d - b*c = 1`. -/
def sl23Elem (a b c d : ZMod 3) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨mat22 a b c d, by rw [Matrix.det_fin_two]; exact h⟩

/-- Canonical listing of the 24 matrix entry quadruples `(a, b, c, d)` in $SL(2, 3)$. -/
def sl23Tuple (i : Fin 24) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  if i.val < 6 then let a : ZMod 3 := if i.val < 3 then 1 else 2; (a, (i.val % 3 : ℕ), 0, a)
  else if i.val < 15 then let k := i.val - 6; (↑(k / 3), ↑(k / 3) * ↑(k % 3) - 1, 1, ↑(k % 3))
  else let k := i.val - 15; (↑(k / 3), 1 - ↑(k / 3) * ↑(k % 3), 2, ↑(k % 3))

/-- Every quadruple in `sl23Tuple` has determinant `1`. -/
lemma sl23Tuple_det (i : Fin 24) :
    let t := sl23Tuple i; t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 :=
  (by decide : ∀ j : Fin 24,
    (sl23Tuple j).1 * (sl23Tuple j).2.2.2 - (sl23Tuple j).2.1 * (sl23Tuple j).2.2.1 = 1) i

/-- Inverse index map `(a, b, c, d) ↦ Fin 24` for $SL(2, 3)$. -/
def sl23Idx (a b c d : ZMod 3) : Fin 24 :=
  if c = 0 then if a = 1 then ⟨b.val, by have := b.val_lt; omega⟩
    else ⟨3 + b.val, by have := b.val_lt; omega⟩
  else if c = 1 then ⟨6 + 3 * a.val + d.val, by have := a.val_lt; have := d.val_lt; omega⟩
  else ⟨15 + 3 * a.val + d.val, by have := a.val_lt; have := d.val_lt; omega⟩

private lemma sl23Idx_sl23Tuple : ∀ i : Fin 24,
    let t := sl23Tuple i; sl23Idx t.1 t.2.1 t.2.2.1 t.2.2.2 = i := by decide

private lemma sl23Tuple_sl23Idx : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    sl23Tuple (sl23Idx a b c d) = (a, b, c, d) := by decide

/-- Explicit equivalence `Fin 24 ≃ Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
def sl23Equiv : Fin 24 ≃ Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) where
  toFun i := let t := sl23Tuple i; sl23Elem t.1 t.2.1 t.2.2.1 t.2.2.2 (sl23Tuple_det i)
  invFun A := sl23Idx (A 0 0) (A 0 1) (A 1 0) (A 1 1)
  left_inv i := by dsimp only [sl23Elem, mat22]; exact sl23Idx_sl23Tuple i
  right_inv A := by
    have ht := sl23Tuple_sl23Idx (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (by rw [← Matrix.det_fin_two A.1]; exact A.2)
    ext i j
    change mat22 (sl23Tuple _).1 (sl23Tuple _).2.1 (sl23Tuple _).2.2.1 (sl23Tuple _).2.2.2 i j =
      A i j
    rw [ht]; fin_cases i <;> fin_cases j <;> rfl

/-- Cardinality of $SL(2, 3)$ is `24`. -/
theorem fintypeCard_sl23 : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  simpa using (Fintype.card_congr sl23Equiv).symm

private def sl23DiffFin24 (i j : Fin 24) : Fin 24 :=
  let t1 := sl23Tuple i; let t2 := sl23Tuple j
  sl23Idx (t1.1 * t2.2.2.2 - t1.2.1 * t2.2.2.1) (t1.2.1 * t2.1 - t1.1 * t2.2.1)
    (t1.2.2.1 * t2.2.2.2 - t1.2.2.2 * t2.2.2.1) (t1.2.2.2 * t2.1 - t1.2.2.1 * t2.2.1)

private lemma sl23Equiv_diff (i j : Fin 24) :
    sl23Equiv (sl23DiffFin24 i j) = sl23Equiv i * (sl23Equiv j)⁻¹ := by
  have hinv_eq : ∀ p q : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
      (p * q⁻¹) 0 0 = p 0 0 * q 1 1 - p 0 1 * q 1 0 ∧
      (p * q⁻¹) 0 1 = p 0 1 * q 0 0 - p 0 0 * q 0 1 ∧
      (p * q⁻¹) 1 0 = p 1 0 * q 1 1 - p 1 1 * q 1 0 ∧
      (p * q⁻¹) 1 1 = p 1 1 * q 0 0 - p 1 0 * q 0 1 := fun p q ↦ by
    have h2 := Matrix.adjugate_fin_two q.1
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change (p.1 * Matrix.adjugate q.1) _ _ = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, h2]; simp [Matrix.of_apply]; ring
  have hidx := hinv_eq (sl23Equiv i) (sl23Equiv j)
  have hsymm : sl23DiffFin24 i j = sl23Equiv.symm (sl23Equiv i * (sl23Equiv j)⁻¹) := by
    change sl23DiffFin24 i j = sl23Idx ((sl23Equiv i * (sl23Equiv j)⁻¹) 0 0)
      ((sl23Equiv i * (sl23Equiv j)⁻¹) 0 1) ((sl23Equiv i * (sl23Equiv j)⁻¹) 1 0)
      ((sl23Equiv i * (sl23Equiv j)⁻¹) 1 1)
    rw [hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2]; rfl
  rw [hsymm, sl23Equiv.apply_symm_apply]

/-- Block $B_1$ of size `1` in $SL(2, 3)$. -/
def sl23Block1 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  {sl23Elem 2 1 0 2 (by decide)}
/-- Block $B_2$ of size `1` in $SL(2, 3)$. -/
def sl23Block2 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  {sl23Elem 1 2 0 1 (by decide)}
/-- Block $B_3$ of size `1` in $SL(2, 3)$. -/
def sl23Block3 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  {sl23Elem 0 2 1 2 (by decide)}
/-- Block $B_4$ of size `2` in $SL(2, 3)$. -/
def sl23Block4 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  {sl23Elem 0 2 1 0 (by decide), sl23Elem 1 1 1 2 (by decide)}
/-- Block $B_5$ of size `2` in $SL(2, 3)$. -/
def sl23Block5 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  {sl23Elem 2 1 2 0 (by decide), sl23Elem 2 2 0 2 (by decide)}
/-- The five small blocks `[B₁, B₂, B₃, B₄, B₅]` in $SL(2, 3)$. -/
def sl23SmallBlocks : Fin 5 → Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  ![sl23Block1, sl23Block2, sl23Block3, sl23Block4, sl23Block5]
/-- Complement block $B_6 = G \setminus (B_1 \cup B_2 \cup B_3 \cup B_4 \cup B_5)$ in $SL(2, 3)$. -/
def sl23Block6 : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  Finset.univ \ Finset.univ.biUnion sl23SmallBlocks
/-- The 6-block partition `[B₁, B₂, B₃, B₄, B₅, B₆]` of $SL(2, 3)$. -/
def sl23Blocks : Fin 6 → Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  Fin.snoc sl23SmallBlocks sl23Block6

private def sl23SmallIdx : Fin 5 → Finset (Fin 24) := ![{4}, {2}, {8}, {6, 11}, {21, 5}]

private lemma sl23Equiv_eq_elem (i : Fin 24) (a b c d : ZMod 3) (h : a * d - b * c = 1)
    (ht : sl23Tuple i = (a, b, c, d)) : sl23Equiv i = sl23Elem a b c d h := by
  apply Subtype.ext; ext r c'
  change mat22 (sl23Tuple i).1 (sl23Tuple i).2.1 (sl23Tuple i).2.2.1 (sl23Tuple i).2.2.2 r c' =
    mat22 a b c d r c'
  rw [ht]

private lemma sl23SmallBlocks_eq_map (i : Fin 5) :
    sl23SmallBlocks i = (sl23SmallIdx i).map sl23Equiv.toEmbedding := by
  have he (j : Fin 24) (a b c d : ZMod 3) (h : a * d - b * c = 1 := by decide)
      (ht : sl23Tuple j = (a, b, c, d) := by decide) := sl23Equiv_eq_elem j a b c d h ht
  fin_cases i <;>
    simp [sl23SmallBlocks, sl23SmallIdx, sl23Block1, sl23Block2, sl23Block3, sl23Block4,
      sl23Block5, he 4 2 1 0 2, he 2 1 2 0 1, he 8 0 2 1 2, he 6 0 2 1 0, he 11 1 1 1 2,
      he 21 2 1 2 0, he 5 2 2 0 2]

/-- The 6-block partition `sl23Blocks` of $SL(2, 3)$ is a `(24, [1, 1, 1, 2, 2, 17], 12)`-HPDF. -/
theorem isMulHPDF_sl23 : IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 sl23Blocks := by
  change IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 (Fin.snoc sl23SmallBlocks
    (Finset.univ \ Finset.univ.biUnion sl23SmallBlocks))
  have h1 : sl23Equiv 0 = 1 := by apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> decide
  exact isMulHPDF_snoc_of_fin24 fintypeCard_sl23 sl23Equiv sl23DiffFin24 sl23Equiv_diff h1
    sl23SmallIdx sl23SmallBlocks sl23SmallBlocks_eq_map {2, 4, 5, 6, 8, 11, 21} (by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    (by decide)

/-- `Finpartition` form of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $SL(2, 3)$. -/
theorem isMulHPDFOfSizes_sl23 :
    IsMulHPDFOfSizes {1, 1, 1, 2, 2, 17} 12 isMulHPDF_sl23.1.toFinpartition := by
  have h := isMulHPDF_sl23.isMulHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![1, 1, 1, 2, 2, 17] : Multiset ℕ) = {1, 1, 1, 2, 2, 17} by decide] at h

/-! ### 3. Group 3: $\mathbb{Z}_3 \times D_8$ (`Multiplicative (ZMod 3) × DihedralGroup 4`) -/

/-- Order-4 rotation generator `x = r 1` of `DihedralGroup 4`. -/
def dihedral4X : DihedralGroup 4 := DihedralGroup.r (1 : ZMod 4)

/-- Definitional unfolding of `dihedral4X`. -/
lemma dihedral4X_def : dihedral4X = DihedralGroup.r (1 : ZMod 4) := rfl

/-- Order-2 reflection generator `y = sr 0` of `DihedralGroup 4`. -/
def dihedral4Y : DihedralGroup 4 := DihedralGroup.sr (0 : ZMod 4)

/-- Definitional unfolding of `dihedral4Y`. -/
lemma dihedral4Y_def : dihedral4Y = DihedralGroup.sr (0 : ZMod 4) := rfl

/-- The generator `dihedral4X` has order `4`. -/
theorem orderOf_dihedral4X : orderOf dihedral4X = 4 := DihedralGroup.orderOf_r_one

/-- The generator `dihedral4Y` has order `2`. -/
theorem orderOf_dihedral4Y : orderOf dihedral4Y = 2 := DihedralGroup.orderOf_sr 0

/-- Defining dihedral commutation relation `y * x ^ i = x ^ (-i) * y` in `DihedralGroup 4`. -/
theorem dihedral4_rel (i : ℤ) :
    dihedral4Y * dihedral4X ^ i = dihedral4X ^ (-i) * dihedral4Y := by
  rw [dihedral4X_def, dihedral4Y_def, DihedralGroup.r_one_zpow, DihedralGroup.r_one_zpow,
    DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, Int.cast_neg, zero_add, sub_neg_eq_add,
    zero_add]

/-- Forward bijection `Fin 24 → Multiplicative (ZMod 3) × DihedralGroup 4`. -/
def zmod3DihedralOfFin24 (k : Fin 24) : Multiplicative (ZMod 3) × DihedralGroup 4 :=
  let q := k.val / 3
  (Multiplicative.ofAdd (k.val % 3 : ℕ),
    if q < 4 then DihedralGroup.r (q : ZMod 4) else DihedralGroup.sr ((q - 4 : ℕ) : ZMod 4))

/-- Inverse bijection `Multiplicative (ZMod 3) × DihedralGroup 4 → Fin 24`. -/
def zmod3DihedralToFin24 (g : Multiplicative (ZMod 3) × DihedralGroup 4) : Fin 24 :=
  let c : ZMod 3 := Multiplicative.toAdd g.1
  let q : Fin 8 := match g.2 with
    | DihedralGroup.r j => ⟨j.val, by have := j.val_lt; omega⟩
    | DihedralGroup.sr j => ⟨4 + j.val, by have := j.val_lt; omega⟩
  ⟨3 * q.val + c.val, by have := c.val_lt; have := q.isLt; omega⟩

/-- Explicit equivalence `Fin 24 ≃ Multiplicative (ZMod 3) × DihedralGroup 4`. -/
def zmod3DihedralEquiv : Fin 24 ≃ Multiplicative (ZMod 3) × DihedralGroup 4 where
  toFun := zmod3DihedralOfFin24
  invFun := zmod3DihedralToFin24
  left_inv k := by
    apply Fin.ext; dsimp only [zmod3DihedralToFin24, zmod3DihedralOfFin24]
    rw [toAdd_ofAdd, ZMod.val_cast_of_lt (Nat.mod_lt _ (by decide))]
    split_ifs with hq
    · dsimp only; rw [ZMod.val_cast_of_lt hq]; omega
    · dsimp only; rw [ZMod.val_cast_of_lt (by omega : k.val / 3 - 4 < 4)]; omega
  right_inv g := by
    rcases g with ⟨c, d⟩; dsimp only [zmod3DihedralOfFin24, zmod3DihedralToFin24]
    cases d with
    | r j =>
      have hc := (Multiplicative.toAdd c).val_lt; have hj := j.val_lt
      refine Prod.ext (Multiplicative.toAdd.injective ?_) ?_
      · simp [show (3 * j.val + (Multiplicative.toAdd c).val) % 3 =
          (Multiplicative.toAdd c).val by omega]
      · simp [show (3 * j.val + (Multiplicative.toAdd c).val) / 3 = j.val by omega, hj]
    | sr j =>
      have hc := (Multiplicative.toAdd c).val_lt; have hj := j.val_lt
      refine Prod.ext (Multiplicative.toAdd.injective ?_) ?_
      · simp [show (3 * (4 + j.val) + (Multiplicative.toAdd c).val) % 3 =
          (Multiplicative.toAdd c).val by omega]
      · simp [show (3 * (4 + j.val) + (Multiplicative.toAdd c).val) / 3 = 4 + j.val by omega]

/-- Cardinality of `Multiplicative (ZMod 3) × DihedralGroup 4` is `24`. -/
theorem fintypeCard_zmod3_dihedral4 :
    Fintype.card (Multiplicative (ZMod 3) × DihedralGroup 4) = 24 := by
  simpa using (Fintype.card_congr zmod3DihedralEquiv).symm

private def zmod3DihedralDiffFin24 (x y : Fin 24) : Fin 24 :=
  zmod3DihedralToFin24 (zmod3DihedralOfFin24 x * (zmod3DihedralOfFin24 y)⁻¹)

private lemma zmod3DihedralEquiv_diff (x y : Fin 24) :
    zmod3DihedralEquiv (zmod3DihedralDiffFin24 x y) =
      zmod3DihedralEquiv x * (zmod3DihedralEquiv y)⁻¹ := zmod3DihedralEquiv.apply_symm_apply _

/-- Block $B_1 = \{(0, x^2)\}$ in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock1 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  {(Multiplicative.ofAdd (0 : ZMod 3), dihedral4X ^ 2)}
/-- Block $B_2 = \{(2, x y)\}$ in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock2 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  {(Multiplicative.ofAdd (2 : ZMod 3), dihedral4X * dihedral4Y)}
/-- Block $B_3 = \{(2, x^3 y)\}$ in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock3 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  {(Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 3 * dihedral4Y)}
/-- Block $B_4 = \{(1, x^3), (2, x^3)\}$ in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock4 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  {(Multiplicative.ofAdd (1 : ZMod 3), dihedral4X ^ 3),
    (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 3)}
/-- Block $B_5 = \{(1, y), (2, x^2 y)\}$ in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock5 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  {(Multiplicative.ofAdd (1 : ZMod 3), dihedral4Y),
    (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 2 * dihedral4Y)}
/-- The five small blocks `[B₁, B₂, B₃, B₄, B₅]` in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralSmallBlocks : Fin 5 → Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  ![zmod3DihedralBlock1, zmod3DihedralBlock2, zmod3DihedralBlock3, zmod3DihedralBlock4,
    zmod3DihedralBlock5]
/-- Complement block $B_6$ of size 17 in $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlock6 : Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  Finset.univ \ Finset.univ.biUnion zmod3DihedralSmallBlocks
/-- The 6-block partition `[B₁, B₂, B₃, B₄, B₅, B₆]` of $\mathbb{Z}_3 \times D_8$. -/
def zmod3DihedralBlocks : Fin 6 → Finset (Multiplicative (ZMod 3) × DihedralGroup 4) :=
  Fin.snoc zmod3DihedralSmallBlocks zmod3DihedralBlock6

private def zmod3DihedralSmallIdx : Fin 5 → Finset (Fin 24) :=
  ![{6}, {23}, {17}, {10, 11}, {13, 20}]

private lemma zmod3DihedralSmallBlocks_eq_map (i : Fin 5) :
    zmod3DihedralSmallBlocks i = (zmod3DihedralSmallIdx i).map zmod3DihedralEquiv.toEmbedding := by
  fin_cases i <;>
    simp [zmod3DihedralSmallBlocks, zmod3DihedralSmallIdx, zmod3DihedralBlock1,
      zmod3DihedralBlock2, zmod3DihedralBlock3, zmod3DihedralBlock4, zmod3DihedralBlock5,
      show zmod3DihedralEquiv 6 = (Multiplicative.ofAdd (0 : ZMod 3), dihedral4X ^ 2) by decide,
      show zmod3DihedralEquiv 23 = (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X * dihedral4Y) by
        decide,
      show zmod3DihedralEquiv 17 =
        (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 3 * dihedral4Y) by decide,
      show zmod3DihedralEquiv 10 = (Multiplicative.ofAdd (1 : ZMod 3), dihedral4X ^ 3) by decide,
      show zmod3DihedralEquiv 11 = (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 3) by decide,
      show zmod3DihedralEquiv 13 = (Multiplicative.ofAdd (1 : ZMod 3), dihedral4Y) by decide,
      show zmod3DihedralEquiv 20 =
        (Multiplicative.ofAdd (2 : ZMod 3), dihedral4X ^ 2 * dihedral4Y) by decide]

/-- The 6-block partition `zmod3DihedralBlocks` of $\mathbb{Z}_3 \times D_8$ is a
`(24, [1, 1, 1, 2, 2, 17], 12)`-HPDF. -/
theorem isMulHPDF_zmod3_dihedral4 : IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 zmod3DihedralBlocks := by
  change IsMulHPDF ![1, 1, 1, 2, 2, 17] 12 (Fin.snoc zmod3DihedralSmallBlocks
    (Finset.univ \ Finset.univ.biUnion zmod3DihedralSmallBlocks))
  exact isMulHPDF_snoc_of_fin24 fintypeCard_zmod3_dihedral4 zmod3DihedralEquiv
    zmod3DihedralDiffFin24 zmod3DihedralEquiv_diff (by decide)
    zmod3DihedralSmallIdx zmod3DihedralSmallBlocks zmod3DihedralSmallBlocks_eq_map
    {6, 10, 11, 13, 17, 20, 23} (by decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    (by decide)

/-- `Finpartition` form of the `(24, [1^3, 2^2, 17], 12)`-HPDF in $\mathbb{Z}_3 \times D_8$. -/
theorem isMulHPDFOfSizes_zmod3_dihedral4 :
    IsMulHPDFOfSizes {1, 1, 1, 2, 2, 17} 12 isMulHPDF_zmod3_dihedral4.1.toFinpartition := by
  have h := isMulHPDF_zmod3_dihedral4.isMulHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![1, 1, 1, 2, 2, 17] : Multiset ℕ) = {1, 1, 1, 2, 2, 17} by decide] at h

/-! ### 4. Pairwise Non-Isomorphism of the Three Order-24 Groups -/

/-- Every element `g` of $SL(2, 3)$ with `g ^ 8 = 1` already satisfies `g ^ 4 = 1`. -/
theorem sl23_pow_four_eq_one_of_pow_eight (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (hg : g ^ 8 = 1) : g ^ 4 = 1 := by
  have hcheck : ∀ i : Fin 24, (sl23Equiv i).1 ^ 8 = 1 → (sl23Equiv i).1 ^ 4 = 1 := by decide
  rw [← sl23Equiv.apply_symm_apply g] at hg ⊢
  exact Subtype.ext (hcheck (sl23Equiv.symm g) (congrArg (fun M ↦ M.1) hg))

/-- Every element `g` of $\mathbb{Z}_3 \times D_8$ with `g ^ 8 = 1` satisfies `g ^ 4 = 1`. -/
theorem zmod3_dihedral4_pow_four_eq_one_of_pow_eight
    (g : Multiplicative (ZMod 3) × DihedralGroup 4) (hg : g ^ 8 = 1) : g ^ 4 = 1 := by
  rcases g with ⟨u, v⟩
  have hu3 : u ^ 3 = 1 := (by decide : ∀ x : Multiplicative (ZMod 3), x ^ 3 = 1) u
  have hu8 : u ^ 8 = 1 := congrArg Prod.fst hg
  have hu1 : u = 1 := calc u = (u ^ 3) ^ 3 * (u ^ 8)⁻¹ := by group
    _ = 1 := by rw [hu3, hu8, one_pow, inv_one, mul_one]
  have hv4 : v ^ 4 = 1 := by
    have hexp : Monoid.exponent (DihedralGroup 4) = 4 := by rw [DihedralGroup.exponent]; decide
    simpa [hexp] using Monoid.pow_exponent_eq_one v
  ext1 <;> simp [hu1, hv4]

/-- The unique non-identity involution in $SL(2, 3)$ is `-I`. -/
theorem sl23_unique_involution (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) : g = sl23Elem 2 0 0 2 (by decide) := by
  have hcheck : ∀ i : Fin 24,
      (sl23Equiv i).1 ≠ 1 → (sl23Equiv i).1 ^ 2 = 1 → (sl23Equiv i).1 = mat22 2 0 0 2 := by decide
  rw [← sl23Equiv.apply_symm_apply g] at hg1 hg2 ⊢
  exact Subtype.ext (hcheck (sl23Equiv.symm g) (fun h ↦ hg1 (Subtype.ext h))
    (congrArg (fun M ↦ M.1) hg2))

/-- $C_3 \rtimes C_8$ and $SL(2, 3)$ are non-isomorphic. -/
theorem splitMetacyclic24_not_mulEquiv_sl23 :
    IsEmpty (Semidirect24 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := ⟨fun e ↦ by
  have h4 := sl23_pow_four_eq_one_of_pow_eight (e semidirectA)
    (by rw [← map_pow, semidirectA_pow_eight, map_one])
  rw [← map_pow, ← map_one e] at h4; exact semidirectA_pow_four_ne_one (e.injective h4)⟩

/-- $C_3 \rtimes C_8$ and $\mathbb{Z}_3 \times D_8$ are non-isomorphic. -/
theorem splitMetacyclic24_not_mulEquiv_zmod3_dihedral4 :
    IsEmpty (Semidirect24 ≃* Multiplicative (ZMod 3) × DihedralGroup 4) := ⟨fun e ↦ by
  have h4 := zmod3_dihedral4_pow_four_eq_one_of_pow_eight (e semidirectA)
    (by rw [← map_pow, semidirectA_pow_eight, map_one])
  rw [← map_pow, ← map_one e] at h4; exact semidirectA_pow_four_ne_one (e.injective h4)⟩

/-- $SL(2, 3)$ and $\mathbb{Z}_3 \times D_8$ are non-isomorphic. -/
theorem sl23_not_mulEquiv_zmod3_dihedral4 :
    IsEmpty (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ≃*
      Multiplicative (ZMod 3) × DihedralGroup 4) := ⟨fun e ↦ by
  let x₁ : Multiplicative (ZMod 3) × DihedralGroup 4 := (1, DihedralGroup.r (2 : ZMod 4))
  let x₂ : Multiplicative (ZMod 3) × DihedralGroup 4 := (1, DihedralGroup.sr (0 : ZMod 4))
  have he₁ := sl23_unique_involution (e.symm x₁)
    (fun h ↦ (by decide : x₁ ≠ 1) (by simpa using congrArg e h))
    (by rw [← map_pow, (by decide : x₁ ^ 2 = 1), map_one])
  have he₂ := sl23_unique_involution (e.symm x₂)
    (fun h ↦ (by decide : x₂ ≠ 1) (by simpa using congrArg e h))
    (by rw [← map_pow, (by decide : x₂ ^ 2 = 1), map_one])
  exact (by decide : x₁ ≠ x₂) (e.symm.injective (he₁.trans he₂.symm))⟩

end Order24Examples

section Order40Example

/-! ### 5. Subsection 6.3: Cyclic `(40, [1, 3, 9, 27], 20)`-HPDF (`\label{40}`) and Erratum 3 -/

/-- The Singer `(40, 13, 4)`-difference set in `ZMod 40`. -/
def singerForty : Finset (ZMod 40) := {1, 2, 3, 5, 6, 9, 14, 15, 18, 20, 25, 27, 35}

/-- Definitional unfolding of `singerForty`. -/
lemma singerForty_def :
    singerForty = ({1, 2, 3, 5, 6, 9, 14, 15, 18, 20, 25, 27, 35} : Finset (ZMod 40)) := rfl

/-- `singerForty` is a `(40, 13, 4)`-difference set in `ZMod 40`. -/
theorem isDifferenceSet_singerForty : singerForty.IsDifferenceSet 40 13 4 := by
  rw [Finset.isDifferenceSet_iff, ZMod.card 40]; exact ⟨rfl, by decide, by decide⟩

/-- The complement `Finset.univ \ singerForty` is a `(40, 27, 18)`-difference set in `ZMod 40`. -/
theorem isDifferenceSet_compl_singerForty :
    (Finset.univ \ singerForty).IsDifferenceSet 40 27 18 := by
  simpa using isDifferenceSet_sdiff_univ isDifferenceSet_singerForty

/-- The 9-element subset `{1, 2, 3, 6, 9, 14, 18, 20, 27}` of `ZMod 40`. -/
def rdsForty : Finset (ZMod 40) := {1, 2, 3, 6, 9, 14, 18, 20, 27}

/-- Definitional unfolding of `rdsForty`. -/
lemma rdsForty_def : rdsForty = ({1, 2, 3, 6, 9, 14, 18, 20, 27} : Finset (ZMod 40)) := rfl

/-- `rdsForty` is a `(10, 4, 9, 2)`-relative difference set relative to `10 • ZMod 40`. -/
theorem isRelativeDifferenceSet_rdsForty :
    rdsForty.IsRelativeDifferenceSet 10 4 9 2 (AddSubgroup.zmultiples (10 : ZMod 40)) := by
  have hUcard : Nat.card (AddSubgroup.zmultiples (10 : ZMod 40)) = 4 := by
    rw [Nat.card_zmultiples, addOrderOf_eq_iff (by decide)]; decide
  refine ⟨by rw [ZMod.card 40], hUcard, by decide, fun g hg ↦ ?_⟩
  have hmem : ∀ x : ZMod 40,
      x ∈ AddSubgroup.zmultiples (10 : ZMod 40) ↔ x = 0 ∨ x = 10 ∨ x = 20 ∨ x = 30 := by
    intro x; rw [AddSubgroup.mem_zmultiples_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      rw [show k • (10 : ZMod 40) = (k % 4) • (10 : ZMod 40) from by
        calc k • (10 : ZMod 40) = (k / 4) • ((4 : ℤ) • (10 : ZMod 40)) + (k % 4) • (10 : ZMod 40)
              := by rw [← mul_smul, ← add_smul, Int.ediv_mul_add_emod]
          _ = (k % 4) • (10 : ZMod 40) := by
              rw [show (4 : ℤ) • (10 : ZMod 40) = 0 by decide, smul_zero, zero_add]]
      have h0 : 0 ≤ k % 4 := Int.emod_nonneg _ (by decide)
      have h4 : k % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
      interval_cases hm : k % 4 <;> decide
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  have hU : ∀ x : ZMod 40, x ≠ 0 → x ∈ ({10, 20, 30} : Finset (ZMod 40)) →
      Finset.addDiffCount rdsForty rdsForty x = 0 := by decide
  have hNU : ∀ x : ZMod 40, x ≠ 0 → x ∉ ({10, 20, 30} : Finset (ZMod 40)) →
      Finset.addDiffCount rdsForty rdsForty x = 2 := by decide
  refine ⟨fun hgU ↦ hU g hg ?_, fun hgNU ↦ hNU g hg ?_⟩
  · rcases (hmem g).mp hgU with rfl | h | h | h
    exacts [absurd rfl hg, by simp [h], by simp [h], by simp [h]]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hgNU ((hmem g).mpr (by simp [h])),
      fun h ↦ hgNU ((hmem g).mpr (by simp [h])), fun h ↦ hgNU ((hmem g).mpr (by simp [h]))⟩

/-- Non-membership witness in `singerForty`: `(13 : ZMod 40) ∉ singerForty`. -/
theorem thirteen_notMem_singerForty : (13 : ZMod 40) ∉ singerForty := by decide

/-- Membership witness in `singerForty`: `(35 : ZMod 40) ∈ singerForty`. -/
theorem thirtyFive_mem_singerForty : (35 : ZMod 40) ∈ singerForty := by decide

/-- Disjointness failure when replacing `{35}` with `{13}` against `univ \ singerForty`:
`{13}` overlaps `univ \ singerForty`, so the resulting blocks do not form an HPDF. -/
theorem not_isHPDF_zmod40_thirteen_compl_singerForty :
    ¬ IsHPDF ![1, 3, 9, 27] 20
      ![({13} : Finset (ZMod 40)), {5, 15, 25}, rdsForty, Finset.univ \ singerForty] := fun h ↦
  Finset.disjoint_left.mp (h.1.2.2.1 (by decide : (0 : Fin 4) ≠ 3)) (mem_singleton_self 13)
    (mem_sdiff.mpr ⟨mem_univ 13, thirteen_notMem_singerForty⟩)

private lemma isHPDF_zmod40_snoc_iff (a : ZMod 40) (ha1 : a ∉ ({5, 15, 25} : Finset (ZMod 40)))
    (ha2 : a ∉ rdsForty) (C : Finset (ZMod 40))
    (hC : Finset.univ.biUnion (![{a}, {5, 15, 25}, rdsForty] : Fin 3 → Finset (ZMod 40)) = C) :
    IsHPDF ![1, 3, 9, 27] 20 ![{a}, {5, 15, 25}, rdsForty, Finset.univ \ C] ↔
      ∀ g : ZMod 40, g ≠ 0 →
        ∑ i : Fin 3, Finset.addDiffCount (![{a}, {5, 15, 25}, rdsForty] i)
          (![{a}, {5, 15, 25}, rdsForty] i) g + Finset.addDiffCount C C g = 6 := by
  have hsz : ∀ i : Fin 3,
      #((![{a}, {5, 15, 25}, rdsForty] : Fin 3 → Finset (ZMod 40)) i) = ![1, 3, 9] i := by
    rintro ⟨_ | _ | _ | _, hi⟩
    exacts [by simp, by change #({5, 15, 25} : Finset (ZMod 40)) = 3; decide,
      by change #rdsForty = 9; decide, by omega]
  have hne : ∀ i : Fin 3,
      ((![{a}, {5, 15, 25}, rdsForty] : Fin 3 → Finset (ZMod 40)) i).Nonempty := by
    rintro ⟨_ | _ | _ | _, hi⟩
    exacts [by simp, by change ({5, 15, 25} : Finset (ZMod 40)).Nonempty; decide,
      by change rdsForty.Nonempty; decide, by omega]
  have hd : Pairwise fun i j : Fin 3 ↦
      Disjoint (![{a}, {5, 15, 25}, rdsForty] i) (![{a}, {5, 15, 25}, rdsForty] j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        disjoint_singleton_left, disjoint_singleton_right]
    all_goals first | exact absurd rfl hij | exact ha1 | exact ha2 | decide
  rw [show ![{a}, {5, 15, 25}, rdsForty, Finset.univ \ C] =
      Fin.snoc (![{a}, {5, 15, 25}, rdsForty] : Fin 3 → Finset (ZMod 40))
        (Finset.univ \ Finset.univ.biUnion ![{a}, {5, 15, 25}, rdsForty]) from by
          ext i x; fin_cases i <;> simp [hC],
    show ![1, 3, 9, 27] = Fin.snoc ![1, 3, 9] (2 * 20 - ∑ i : Fin 3, ![1, 3, 9] i) from by
      ext i; fin_cases i <;> decide,
    isHPDF_snoc_sdiff_iff (ZMod.card 40) hsz hne hd (by decide) (by decide), hC]
  exact forall₂_congr fun g _ ↦ by norm_num [Fin.sum_univ_three]

/-- Non-HPDF disproof even with recomputed complement: replacing `{35}` by `{13}` in
`ZMod 40` does not yield a `(40, [1, 3, 9, 27], 20)`-HPDF. -/
theorem not_isHPDF_zmod40_thirteen_sdiff :
    ¬ IsHPDF ![1, 3, 9, 27] 20
      ![({13} : Finset (ZMod 40)), {5, 15, 25}, rdsForty,
        Finset.univ \ ({13} ∪ {5, 15, 25} ∪ rdsForty)] := by
  rw [isHPDF_zmod40_snoc_iff 13 (by decide) (by decide) ({13} ∪ {5, 15, 25} ∪ rdsForty) (by
    ext x; simp [Fin.exists_fin_succ]; tauto)]
  decide

/-- Repaired cyclic `(40, [1, 3, 9, 27], 20)`-HPDF in `ZMod 40` using `{35}`. -/
theorem isHPDF_zmod40_thirtyFive :
    IsHPDF ![1, 3, 9, 27] 20
      ![({35} : Finset (ZMod 40)), {5, 15, 25}, rdsForty, Finset.univ \ singerForty] := by
  rw [isHPDF_zmod40_snoc_iff 35 (by decide) (by decide) singerForty (by
    ext x; simp [Fin.exists_fin_succ, rdsForty, singerForty]; tauto)]
  intro g hg
  have h1 : Finset.addDiffCount singerForty singerForty g = 4 := by
    rw [Finset.addDiffCount_eq_card_filter_sub]; exact isDifferenceSet_singerForty.2.2 g hg
  have h12 : Finset.addDiffCount ({5, 15, 25} : Finset (ZMod 40)) {5, 15, 25} g +
      Finset.addDiffCount rdsForty rdsForty g = 2 := by revert hg; revert g; decide
  have hB : ∑ i : Fin 3, Finset.addDiffCount (![({35} : Finset (ZMod 40)), {5, 15, 25}, rdsForty] i)
      (![({35} : Finset (ZMod 40)), {5, 15, 25}, rdsForty] i) g = 2 := by
    simpa [Fin.sum_univ_three, addDiffCount_singleton_self 35 g hg] using h12
  rw [h1, hB]

/-- `Finpartition` form of the cyclic `(40, [1, 3, 9, 27], 20)`-HPDF in `ZMod 40`. -/
theorem isHPDFOfSizes_zmod40_thirtyFive :
    IsHPDFOfSizes {1, 3, 9, 27} 20 isHPDF_zmod40_thirtyFive.1.toFinpartition := by
  have h := isHPDF_zmod40_thirtyFive.isHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![1, 3, 9, 27] : Multiset ℕ) = {1, 3, 9, 27} by decide] at h

end Order40Example

section PellAndOpenQuestions

/-! ### 6. Section 8: Pell Difference Sets, Erratum 4, and Open Questions -/

/-- A subset `D` of a finite multiplicative group `G` is a `(v, k, l)`-*Pell difference set* if
`D` is a `(v, k, l)`-difference set with `v = 2 * l`. -/
def IsMulPellDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (v k l : ℕ) (D : Finset G) : Prop := D.IsMulDifferenceSet v k l ∧ v = 2 * l
/-- Definitional unfolding of `IsMulPellDifferenceSet`. -/
lemma isMulPellDifferenceSet_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (v k l : ℕ) (D : Finset G) :
    IsMulPellDifferenceSet v k l D = (D.IsMulDifferenceSet v k l ∧ v = 2 * l) := rfl
/-- Characterization of `IsMulPellDifferenceSet`. -/
@[simp, grind =]
lemma isMulPellDifferenceSet_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} :
    IsMulPellDifferenceSet v k l D ↔ D.IsMulDifferenceSet v k l ∧ v = 2 * l := Iff.rfl

/-- A subset `D` of a finite additive group `G` is a `(v, k, l)`-*Pell difference set* if
`D` is a `(v, k, l)`-difference set with `v = 2 * l`. -/
def IsPellDifferenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (v k l : ℕ) (D : Finset G) : Prop := D.IsDifferenceSet v k l ∧ v = 2 * l
/-- Definitional unfolding of `IsPellDifferenceSet`. -/
lemma isPellDifferenceSet_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (v k l : ℕ) (D : Finset G) :
    IsPellDifferenceSet v k l D = (D.IsDifferenceSet v k l ∧ v = 2 * l) := rfl
/-- Characterization of `IsPellDifferenceSet`. -/
@[simp, grind =]
lemma isPellDifferenceSet_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} :
    IsPellDifferenceSet v k l D ↔ D.IsDifferenceSet v k l ∧ v = 2 * l := Iff.rfl

/-- Passing from `G` to `Multiplicative G` preserves and reflects Pell difference sets. -/
theorem isMulPellDifferenceSet_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} :
    IsMulPellDifferenceSet v k l (D.map Multiplicative.ofAdd.toEmbedding) ↔
      IsPellDifferenceSet v k l D := by
  simp only [isMulPellDifferenceSet_iff, isPellDifferenceSet_iff,
    Finset.isMulDifferenceSet_map_ofAdd_iff]
/-- Passing from `G` to `Additive G` preserves and reflects Pell difference sets. -/
theorem isPellDifferenceSet_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} :
    IsPellDifferenceSet v k l (D.map Additive.ofMul.toEmbedding) ↔
      IsMulPellDifferenceSet v k l D := by
  simp only [isPellDifferenceSet_iff, isMulPellDifferenceSet_iff,
    Finset.isDifferenceSet_map_ofMul_iff]
/-- Counting equation `k * (k - 1) = l * (2 * l - 1)` for a multiplicative Pell DS. -/
theorem IsMulPellDifferenceSet.mul_sub_one_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : IsMulPellDifferenceSet v k l D) :
    k * (k - 1) = l * (2 * l - 1) := by simpa [hD.2] using hD.1.mul_sub_one_eq
/-- Counting equation `k * (k - 1) = l * (2 * l - 1)` for an additive Pell difference set. -/
theorem IsPellDifferenceSet.mul_sub_one_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : IsPellDifferenceSet v k l D) :
    k * (k - 1) = l * (2 * l - 1) := by simpa [hD.2] using hD.1.mul_sub_one_eq

/-- Every multiplicative Pell `(v, k, l)`-difference set satisfies `0 < l`, `2 ≤ k`, and
`k < 2 * l`. -/
theorem IsMulPellDifferenceSet.bounds {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : IsMulPellDifferenceSet v k l D) :
    0 < l ∧ 2 ≤ k ∧ k < 2 * l := by
  have hvpos : 0 < v := hD.1.card_group ▸ Fintype.card_pos
  have hlpos : 0 < l := by have := hD.2; omega
  have hid := hD.mul_sub_one_eq
  have hk2 : 2 ≤ k := by
    by_contra hklt; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at hid <;> omega
  have hle : k ≤ 2 * l := by
    rw [← hD.2, ← hD.1.card_group, ← hD.1.card]; exact Finset.card_le_univ D
  refine ⟨hlpos, hk2, ?_⟩; by_contra hkge; have hkeq : k = 2 * l := by omega
  rw [hkeq] at hid; have : 0 < l * (2 * l - 1) := Nat.mul_pos hlpos (by omega); nlinarith

/-- Any multiplicative `(2 * l, k, l)`-Pell difference set `D` yields a
`(2 * l, [k, 1 ^ (2 * l - k)], l)`-HPDF consisting of `D` and the singletons outside `D`. -/
theorem IsMulPellDifferenceSet.exists_isMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : IsMulPellDifferenceSet v k l D) :
    k < 2 * l ∧ ∃ B : Fin (2 * l - k + 1) → Finset G,
      B 0 = D ∧ (∀ i : Fin (2 * l - k), ∃ g ∈ Finset.univ \ D, B i.succ = {g}) ∧
      IsMulHPDF (Fin.cons k fun _ : Fin (2 * l - k) ↦ 1) l B := by
  have ⟨_, hk2, hklt⟩ := hD.bounds
  have hcardC : #(Finset.univ \ D) = 2 * l - k := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, hD.1.card_group, hD.2, hD.1.card]
  let e : Fin (2 * l - k) ≃ ↥(Finset.univ \ D) := (Finset.equivFinOfCardEq hcardC).symm
  let B : Fin (2 * l - k + 1) → Finset G := Fin.cons D fun i ↦ {(e i).1}
  refine ⟨hklt, B, rfl, fun i ↦ ⟨(e i).1, (e i).2, rfl⟩, ⟨⟨?_, fun g hg ↦ ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro j; induction j using Fin.cases with | zero => simpa [B] using hD.1.card | succ => simp [B]
  · rw [Fin.sum_univ_succ]
    simp [B, show Finset.mulDiffCount D D g = l from hD.1.mulDiffCount_eq hg,
      fun i : Fin (2 * l - k) ↦ mulDiffCount_singleton_self (e i).1 g hg]
  · intro j; induction j using Fin.cases with
    | zero => rw [← Finset.card_pos]; simpa [B, hD.1.card] using by omega
    | succ => simp [B]
  · intro i j hij; induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [B] using disjoint_singleton_right.mpr (mem_sdiff.mp (e j).2).2
    | succ i => induction j using Fin.cases with
      | zero => simpa [B] using disjoint_singleton_left.mpr (mem_sdiff.mp (e i).2).2
      | succ j =>
        simpa [B] using disjoint_singleton.mpr fun h ↦
          hij (congrArg Fin.succ (e.injective (Subtype.ext h)))
  · ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact if hx : x ∈ D then ⟨0, by simpa [B] using hx⟩
      else ⟨(e.symm ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).succ, by simp [B]⟩
  · rw [hD.1.card_group, hD.2]

private lemma parts_cons_singleton_eq {G : Type*} [Fintype G] [DecidableEq G]
    {m : ℕ} {D : Finset G} {B : Fin (m + 1) → Finset G}
    (hB0 : B 0 = D) (hBsucc : ∀ i : Fin m, ∃ g ∈ Finset.univ \ D, B i.succ = {g})
    (huniv : Finset.univ.biUnion B = Finset.univ) :
    Finset.univ.image B = insert D ((Finset.univ \ D).image singleton) := by
  ext A; simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, hB0]
  refine ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨i, h⟩ ↦
      let ⟨g, hg, hBg⟩ := hBsucc i; Or.inr ⟨g, hg, h ▸ hBg.symm⟩, ?_⟩
  rintro (rfl | ⟨g, hg, rfl⟩); · exact Or.inl rfl
  rcases mem_biUnion.mp (huniv ▸ mem_univ g) with ⟨j, -, hj⟩
  induction j using Fin.cases with
  | zero => exact absurd (hB0 ▸ hj) (mem_sdiff.mp hg).2
  | succ i => obtain ⟨g', -, hBg'⟩ := hBsucc i; rw [hBg', mem_singleton] at hj
              exact Or.inr ⟨i, hj ▸ hBg'⟩

/-- `Finpartition` form of `IsMulPellDifferenceSet.exists_isMulHPDF`. -/
theorem IsMulPellDifferenceSet.exists_isMulHPDFOfSizes {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {v k l : ℕ} {D : Finset G} (hD : IsMulPellDifferenceSet v k l D) :
    ∃ P : Finpartition (Finset.univ : Finset G),
      IsMulHPDFOfSizes (k ::ₘ Multiset.replicate (2 * l - k) 1) l P ∧
      P.parts = insert D ((Finset.univ \ D).image singleton) := by
  obtain ⟨_, B, hB0, hBsucc, hB⟩ := hD.exists_isMulHPDF
  have hsz := hB.isMulHPDFOfSizes_toFinpartition
  rw [show (List.ofFn (Fin.cons k fun _ : Fin (2 * l - k) ↦ 1) : Multiset ℕ) =
    k ::ₘ Multiset.replicate (2 * l - k) 1 by rw [List.ofFn_cons, List.ofFn_const]; rfl] at hsz
  exact ⟨hB.1.toFinpartition, hsz,
    by rw [IsMulPDF.toFinpartition_parts]; exact parts_cons_singleton_eq hB0 hBsucc hB.1.2.2.2⟩

/-- Any additive `(2 * l, k, l)`-Pell difference set `D` yields a
`(2 * l, [k, 1 ^ (2 * l - k)], l)`-HPDF consisting of `D` and the singletons outside `D`. -/
theorem IsPellDifferenceSet.exists_isHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : IsPellDifferenceSet v k l D) :
    k < 2 * l ∧ ∃ B : Fin (2 * l - k + 1) → Finset G,
      B 0 = D ∧ (∀ i : Fin (2 * l - k), ∃ g ∈ Finset.univ \ D, B i.succ = {g}) ∧
      IsHPDF (Fin.cons k fun _ : Fin (2 * l - k) ↦ 1) l B := by
  obtain ⟨hklt, BM, hB0, hBsucc, hBM⟩ :=
    (isMulPellDifferenceSet_map_ofAdd_iff.mpr hD).exists_isMulHPDF
  let B : Fin (2 * l - k + 1) → Finset G := fun j ↦ (BM j).map Multiplicative.toAdd.toEmbedding
  have hBM_eq : (fun j ↦ (B j).map Multiplicative.ofAdd.toEmbedding) = BM := by ext j x; simp [B]
  refine ⟨hklt, B, by ext x; simp [B, hB0], fun i ↦ ?_, isMulHPDF_map_ofAdd_iff.mp (hBM_eq ▸ hBM)⟩
  obtain ⟨g, hg, hBg⟩ := hBsucc i
  exact ⟨Multiplicative.toAdd g, by simpa using hg, by ext x; simp [B, hBg]⟩

/-- `Finpartition` form of `IsPellDifferenceSet.exists_isHPDF`. -/
theorem IsPellDifferenceSet.exists_isHPDFOfSizes {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k l : ℕ} {D : Finset G} (hD : IsPellDifferenceSet v k l D) :
    ∃ P : Finpartition (Finset.univ : Finset G),
      IsHPDFOfSizes (k ::ₘ Multiset.replicate (2 * l - k) 1) l P ∧
      P.parts = insert D ((Finset.univ \ D).image singleton) := by
  obtain ⟨_, B, hB0, hBsucc, hB⟩ := hD.exists_isHPDF
  have hsz := hB.isHPDFOfSizes_toFinpartition
  rw [show (List.ofFn (Fin.cons k fun _ : Fin (2 * l - k) ↦ 1) : Multiset ℕ) =
    k ::ₘ Multiset.replicate (2 * l - k) 1 by rw [List.ofFn_cons, List.ofFn_const]; rfl] at hsz
  exact ⟨hB.1.toFinpartition, hsz,
    by rw [IsPDF.toFinpartition_parts]; exact parts_cons_singleton_eq hB0 hBsucc hB.1.2.2.2⟩

/-! #### Integer vs. Natural-Number Pell-Equation Squareness -/

/-- Counterexample to `IsSquare (k - λ)` over `ℤ`:
`k = -2`, `λ = 2` satisfies `k*(k-1) = λ*(2*λ-1) = 6`, yet `k - λ = -4` is not a square in `ℤ`. -/
theorem pell_int_counterexample :
    (-2 : ℤ) * (-2 - 1) = (2 : ℤ) * (2 * 2 - 1) ∧ ¬ IsSquare ((-2 : ℤ) - 2) :=
  ⟨by decide, fun ⟨r, hr⟩ ↦ by nlinarith⟩

private lemma abs_sub_eq_gcd_sq_of_pell_int {k l : ℤ} (h : k * (k - 1) = l * (2 * l - 1)) :
    |k - l| = (Int.gcd k l : ℤ) ^ 2 := by
  by_cases hl0 : l = 0
  · subst hl0; simp only [zero_mul, Int.gcd_zero_right, sub_zero] at h ⊢
    rcases mul_eq_zero.mp h with rfl | hk1; exacts [by simp, by rw [show k = 1 by omega]; norm_num]
  by_cases hk0 : k = 0
  · subst hk0; simp only [zero_mul] at h
    rcases mul_eq_zero.mp h.symm with rfl | h2l; exacts [absurd rfl hl0, by omega]
  let d : ℤ := (Int.gcd k l : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left l hk0)
  obtain ⟨e, he⟩ : d ∣ k := Int.gcd_dvd_left (a := k) (b := l)
  obtain ⟨f, hf⟩ : d ∣ l := Int.gcd_dvd_right (a := k) (b := l)
  have hcop_ef : IsCoprime e f := Int.isCoprime_iff_gcd_eq_one.mpr (by
    have hmul : d.natAbs * Int.gcd e f = Int.gcd (d * e) (d * f) := (Int.gcd_mul_left d e f).symm
    rw [← he, ← hf, Int.natAbs_natCast] at hmul
    exact Nat.mul_left_cancel (Int.gcd_pos_of_ne_zero_left l hk0) (by simpa using hmul))
  have hcancel_d : e * (d * e - 1) = f * (2 * (d * f) - 1) := mul_left_cancel₀ hd_pos.ne' <| by
    rw [show d * (e * (d * e - 1)) = (d * e) * (d * e - 1) by ring,
      show d * (f * (2 * (d * f) - 1)) = (d * f) * (2 * (d * f) - 1) by ring, ← he, ← hf, h]
  obtain ⟨g, hg⟩ : e ∣ 2 * d * f - 1 :=
    hcop_ef.dvd_of_dvd_mul_left ⟨d * e - 1, by linear_combination -hcancel_d⟩
  have hfg : d * e - 1 = f * g := mul_left_cancel₀ (a := e)
    (fun h0 ↦ hk0 (by rw [he, h0, mul_zero])) (by linear_combination hcancel_d + f * hg)
  have hcop_dg : IsCoprime d g := ⟨e, -f, by linear_combination hfg⟩
  have hcop_fe : IsCoprime (f - e) (e - 2 * f) := by
    rcases hcop_ef with ⟨a, b, hab⟩; exact ⟨-(2 * a + b), -(a + b), by linear_combination hab⟩
  have hcross : d * (e - 2 * f) = g * (f - e) := by linear_combination hfg - hg
  have hnat_eq : (f - e).natAbs = d.natAbs := Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (hcop_fe.dvd_of_dvd_mul_left ⟨g, by linear_combination hcross⟩))
    (Int.natAbs_dvd_natAbs.mpr (hcop_dg.dvd_of_dvd_mul_left ⟨e - 2 * f, hcross.symm⟩))
  have habs_fe : |f - e| = d := by
    rw [← Int.natCast_natAbs, hnat_eq, Int.natCast_natAbs, abs_of_pos hd_pos]
  calc |k - l| = |d * (-(f - e))| := by rw [he, hf]; ring_nf
    _ = d * |f - e| := by rw [abs_mul, abs_of_pos hd_pos, abs_neg]
    _ = d ^ 2 := by rw [habs_fe, sq]

private lemma nonneg_sub_iff_nonneg_of_pell_int {k l : ℤ} (h : k * (k - 1) = l * (2 * l - 1)) :
    0 ≤ k - l ↔ 0 ≤ k := by
  refine ⟨fun hkl ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hk; push Not at hk
    by_cases hkneg1 : k = -1
    · subst hkneg1; have h2 : l * (2 * l - 1) = 2 := by linear_combination -h
      have : -2 ≤ l := by nlinarith
      have : l ≤ 2 := by nlinarith
      interval_cases l <;> simp at h2
    by_cases hl0 : 0 ≤ l; · omega
    · nlinarith [show (-k) * (-k + 1) ≤ (-l) * (-l + 1) by nlinarith,
        show (-l) * (-l + 1) < (-l) * (2 * (-l) + 1) by nlinarith,
        show k * (k - 1) = (-k) * (-k + 1) by ring,
        show l * (2 * l - 1) = (-l) * (2 * (-l) + 1) by ring]
  · by_cases hk1 : k ≤ 1
    · have hl2 : l * (2 * l - 1) = 0 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> linear_combination -h
      rcases mul_eq_zero.mp hl2 with rfl | h2l <;> omega
    by_cases hl0 : l ≤ 0; · omega
    · by_contra hlt; nlinarith [show k * (k - 1) < l * (l - 1) by nlinarith,
        show l * (l - 1) < l * (2 * l - 1) by nlinarith]

/-- Integer Pell-equation squareness characterization: for all `k, l : ℤ` with
`k * (k - 1) = l * (2 * l - 1)`, `|k - l| = (Int.gcd k l : ℤ)^2`, `IsSquare |k - l|`, and
`IsSquare (k - l) ↔ 0 ≤ k`. -/
theorem pell_int_repaired (k l : ℤ) (h : k * (k - 1) = l * (2 * l - 1)) :
    |k - l| = (Int.gcd k l : ℤ) ^ 2 ∧ IsSquare |k - l| ∧ (IsSquare (k - l) ↔ 0 ≤ k) := by
  have habs := abs_sub_eq_gcd_sq_of_pell_int h
  have hsq : IsSquare |k - l| := ⟨Int.gcd k l, by rw [← sq, habs]⟩
  refine ⟨habs, hsq, ⟨fun ⟨r, hr⟩ ↦ (nonneg_sub_iff_nonneg_of_pell_int h).mp
    (hr ▸ mul_self_nonneg r), fun hk ↦ ?_⟩⟩
  rwa [abs_of_nonneg ((nonneg_sub_iff_nonneg_of_pell_int h).mpr hk)] at hsq

/-- Natural-number Pell-equation squareness: for all `k, l : ℕ`,
`k * (k - 1) = l * (2 * l - 1) → l ≤ k ∧ IsSquare (k - l)`. -/
theorem pell_nat_square_sub (k l : ℕ) (h : k * (k - 1) = l * (2 * l - 1)) :
    l ≤ k ∧ IsSquare (k - l) := by
  by_cases hk1 : k ≤ 1
  · have hk0 : k * (k - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> rfl
    rw [hk0] at h
    have hl0 : l = 0 := by
      by_contra hl; have : 0 < l * (2 * l - 1) := Nat.mul_pos (by omega) (by omega); omega
    subst hl0; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    exacts [⟨le_rfl, ⟨0, rfl⟩⟩, ⟨Nat.zero_le 1, ⟨1, rfl⟩⟩]
  have hl0 : l ≠ 0 := fun h0 ↦ by subst h0; simp at h; omega
  have hz : (k : ℤ) * ((k : ℤ) - 1) = (l : ℤ) * (2 * (l : ℤ) - 1) := by
    have h' := congrArg (Nat.cast (R := ℤ)) h
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ 2 * l)] at h'; exact h'
  rcases (pell_int_repaired (k : ℤ) (l : ℤ) hz).2.2.mpr (Int.natCast_nonneg k) with ⟨r, hr⟩
  have hle : l ≤ k := Int.ofNat_le.mp
    (by have : 0 ≤ (k : ℤ) - (l : ℤ) := hr ▸ mul_self_nonneg r; omega)
  exact ⟨hle, Int.isSquare_natCast_iff.mp ⟨r, by rw [Nat.cast_sub hle]; exact hr⟩⟩

/-! #### Trivial `(4, 3, 2)`-Pell DS and First Five Nontrivial Admissible Triples -/

/-- `{1, 2, 3} ⊆ ZMod 4` is the trivial `(4, 3, 2)`-Pell difference set. -/
theorem isPellDifferenceSet_zmod4 :
    IsPellDifferenceSet 4 3 2 ({1, 2, 3} : Finset (ZMod 4)) := by
  refine ⟨?_, rfl⟩; rw [Finset.isDifferenceSet_iff, ZMod.card 4]; exact ⟨rfl, by decide, by decide⟩

/-- The `(4, [3, 1], 2)`-HPDF in `ZMod 4` induced by the `(4, 3, 2)`-Pell difference set. -/
theorem isHPDF_of_pell_zmod4 :
    ∃ B : Fin 2 → Finset (ZMod 4), B 0 = {1, 2, 3} ∧ IsHPDF ![3, 1] 2 B := by
  obtain ⟨_, B, hB0, _, hB⟩ := isPellDifferenceSet_zmod4.exists_isHPDF
  rw [show Fin.cons 3 (fun _ : Fin (2 * 2 - 3) ↦ 1) = ![3, 1] by ext i; fin_cases i <;> rfl] at hB
  exact ⟨B, hB0, hB⟩

/-- Admissibility predicate for a nontrivial Pell parameter triple `(v, k, l)` with `v > 4`. -/
def IsAdmissiblePellTriple (v k l : ℕ) : Prop :=
  4 < v ∧ v = 2 * l ∧ k * (k - 1) = l * (2 * l - 1) ∧ l ≤ k ∧ IsSquare (k - l)
/-- Definitional unfolding of `IsAdmissiblePellTriple`. -/
lemma isAdmissiblePellTriple_def (v k l : ℕ) :
    IsAdmissiblePellTriple v k l =
      (4 < v ∧ v = 2 * l ∧ k * (k - 1) = l * (2 * l - 1) ∧ l ≤ k ∧ IsSquare (k - l)) := rfl
/-- Characterization of `IsAdmissiblePellTriple`. -/
@[simp, grind =]
lemma isAdmissiblePellTriple_iff {v k l : ℕ} :
    IsAdmissiblePellTriple v k l ↔
      4 < v ∧ v = 2 * l ∧ k * (k - 1) = l * (2 * l - 1) ∧ l ≤ k ∧ IsSquare (k - l) := Iff.rfl

/-- Verification of the first five nontrivial admissible Pell triples `(v, k, l)`. -/
theorem first_five_nontrivial_pell_triples :
    IsAdmissiblePellTriple 120 85 60 ∧ IsAdmissiblePellTriple 4060 2871 2030 ∧
    IsAdmissiblePellTriple 137904 97513 68952 ∧
    IsAdmissiblePellTriple 4684660 3312555 2342330 ∧
    IsAdmissiblePellTriple 159140520 112529341 79570260 :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨29, by norm_num⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨169, by norm_num⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨985, by norm_num⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨5741, by norm_num⟩⟩⟩

/-- Complement arithmetic for `(120, 85, 60)` and `(120, 35, 10)`: any `(120, 85, 60)`-Pell DS
has a `(120, 35, 10)`-DS complement. -/
theorem isDifferenceSet_compl_of_pell_120 {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} (hD : IsPellDifferenceSet 120 85 60 D) :
    120 - 85 = 35 ∧ 120 + 60 - 2 * 85 = 10 ∧ 35 * (35 - 1) = 10 * (120 - 1) ∧
      (Finset.univ \ D).IsDifferenceSet 120 35 10 :=
  ⟨by norm_num, by norm_num, by norm_num, by simpa using isDifferenceSet_sdiff_univ hD.1⟩

/-! #### Open Existence Problems -/

/-- Existence of a finite additive group admitting a Pell difference set of order `v > 4`. -/
def ExistsNonTrivialPellDS : Prop :=
  ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
    (v k l : ℕ) (D : Finset G), 4 < v ∧ IsPellDifferenceSet v k l D
/-- Definitional unfolding of `ExistsNonTrivialPellDS`. -/
lemma existsNonTrivialPellDS_def :
    ExistsNonTrivialPellDS =
      (∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
        (v k l : ℕ) (D : Finset G), 4 < v ∧ IsPellDifferenceSet v k l D) := rfl
/-- Characterization of `ExistsNonTrivialPellDS`. -/
lemma existsNonTrivialPellDS_iff :
    ExistsNonTrivialPellDS ↔
      ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
        (v k l : ℕ) (D : Finset G), 4 < v ∧ IsPellDifferenceSet v k l D := Iff.rfl

/-- Equivalence between additive and multiplicative forms of `ExistsNonTrivialPellDS`. -/
theorem existsNonTrivialPellDS_iff_mul :
    ExistsNonTrivialPellDS ↔
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
        (v k l : ℕ) (D : Finset G), 4 < v ∧ IsMulPellDifferenceSet v k l D :=
  ⟨fun ⟨G, _, _, _, v, k, l, D, hv, hD⟩ ↦ ⟨Multiplicative G, inferInstance, inferInstance,
    inferInstance, v, k, l, D.map Multiplicative.ofAdd.toEmbedding, hv,
    isMulPellDifferenceSet_map_ofAdd_iff.mpr hD⟩,
   fun ⟨G, _, _, _, v, k, l, D, hv, hD⟩ ↦ ⟨Additive G, inferInstance, inferInstance,
    inferInstance, v, k, l, D.map Additive.ofMul.toEmbedding, hv,
    isPellDifferenceSet_map_ofMul_iff.mpr hD⟩⟩

/-- Existence of an additive PDF with geometric-progression block sizes
`[q ^ 0, q ^ 1, ..., q ^ (2 * n - 1)]`. -/
def ExistsGeomProgressionPDF (q n : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
    (l : ℕ) (B : Fin (2 * n) → Finset G), IsPDF (fun i : Fin (2 * n) ↦ q ^ (i : ℕ)) l B
/-- Definitional unfolding of `ExistsGeomProgressionPDF`. -/
lemma existsGeomProgressionPDF_def (q n : ℕ) :
    ExistsGeomProgressionPDF q n =
      (∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
        (l : ℕ) (B : Fin (2 * n) → Finset G),
        IsPDF (fun i : Fin (2 * n) ↦ q ^ (i : ℕ)) l B) := rfl
/-- Characterization of `ExistsGeomProgressionPDF`. -/
lemma existsGeomProgressionPDF_iff {q n : ℕ} :
    ExistsGeomProgressionPDF q n ↔
      ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G)
        (l : ℕ) (B : Fin (2 * n) → Finset G),
        IsPDF (fun i : Fin (2 * n) ↦ q ^ (i : ℕ)) l B := Iff.rfl

/-- Total block-size sum `v = ∑ i ∈ range (2 * n), q ^ i` for geometric-progression PDFs. -/
def geomProgSum (q n : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * n), q ^ i
/-- Index parameter `λ = (q ^ (2 * n) - 1) / (q + 1)` for geometric-progression PDFs. -/
def geomProgLambda (q n : ℕ) : ℕ := (q ^ (2 * n) - 1) / (q + 1)
/-- Closed-form sum `geomProgSum q n = (q ^ (2 * n) - 1) / (q - 1)` for `q ≥ 2`. -/
theorem geomProgSum_eq_div {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    geomProgSum q n = (q ^ (2 * n) - 1) / (q - 1) := Nat.geomSum_eq hq (2 * n)

/-- Divisibility `(q + 1) ∣ (q ^ (2 * n) - 1)` for all `q, n : ℕ`. -/
theorem add_one_dvd_pow_two_mul_sub_one (q n : ℕ) : q + 1 ∣ q ^ (2 * n) - 1 := by
  have hdvd1 : q + 1 ∣ q ^ 2 - 1 := by
    by_cases hq : q = 0
    · subst hq; simp
    · refine ⟨q - 1, ?_⟩; zify [Nat.one_le_pow 2 q (by omega), Nat.one_le_of_lt (by omega : 0 < q)]
      ring
  rw [pow_mul]; exact hdvd1.trans (Nat.sub_one_dvd_pow_sub_one (q ^ 2) n)

/-- Admissibility identity for geometric-progression parameters in sum form, valid for all
`q ≥ 1` and `n : ℕ`. -/
theorem geomProg_mul_sub_one_eq_sum {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), q ^ i * (q ^ i - 1) =
      geomProgLambda q n * (geomProgSum q n - 1) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hge2; · simp [geomProgLambda, geomProgSum]
  rcases n with _ | n; · simp [geomProgLambda, geomProgSum]
  have hv_pos : 1 ≤ geomProgSum q (n + 1) := by
    rw [← pow_zero q, geomProgSum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.mul_pos (by decide) (Nat.succ_pos n)))
  have hadd : (∑ i ∈ Finset.range (2 * (n + 1)), q ^ i * (q ^ i - 1)) + geomProgSum q (n + 1) =
      ∑ i ∈ Finset.range (2 * (n + 1)), q ^ (2 * i) := by
    rw [geomProgSum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : q ^ i * (q ^ i - 1) = q ^ (2 * i) - q ^ i := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, two_mul]
    have : q ^ i ≤ q ^ (2 * i) := Nat.pow_le_pow_right hq (by omega); omega
  have hlam : (q + 1) * geomProgLambda q (n + 1) = q ^ (2 * (n + 1)) - 1 :=
    Nat.mul_div_cancel' (add_one_dvd_pow_two_mul_sub_one q (n + 1))
  have hlam_z : ((q : ℤ) + 1) * (geomProgLambda q (n + 1) : ℤ) =
      (q : ℤ) ^ (2 * (n + 1)) - 1 := by
    have hz := congrArg (Nat.cast (R := ℤ)) hlam
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by omega) : 1 ≤ q ^ (2 * (n + 1)))] at hz; exact hz
  zify [hv_pos]
  have hadd_z : (∑ i ∈ Finset.range (2 * (n + 1)), ((q : ℤ) ^ i * ((q ^ i - 1 : ℕ) : ℤ))) =
      (∑ i ∈ Finset.range (2 * (n + 1)), ((q : ℤ) ^ (2 * i))) - (geomProgSum q (n + 1) : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hadd
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at hz; linarith
  change _ = (geomProgLambda q (n + 1) : ℤ) * ((geomProgSum q (n + 1) : ℤ) - 1); rw [hadd_z]
  set S1 : ℤ := (geomProgSum q (n + 1) : ℤ); set L : ℤ := (geomProgLambda q (n + 1) : ℤ)
  set S2 : ℤ := ∑ i ∈ Finset.range (2 * (n + 1)), ((q : ℤ) ^ (2 * i))
  have hS1_z : ((q : ℤ) - 1) * S1 = (q : ℤ) ^ (2 * (n + 1)) - 1 := by
    simp only [S1, geomProgSum, Nat.cast_sum, Nat.cast_pow]
    linear_combination geom_sum_mul (q : ℤ) (2 * (n + 1))
  have hS2_z : ((q : ℤ) ^ 2 - 1) * S2 = ((q : ℤ) ^ (2 * (n + 1))) ^ 2 - 1 := by
    have hs := geom_sum_mul ((q : ℤ) ^ 2) (2 * (n + 1))
    simp_rw [← pow_mul] at hs
    rw [show 2 * (2 * (n + 1)) = (2 * (n + 1)) * 2 by ring, pow_mul] at hs
    change S2 * ((q : ℤ) ^ 2 - 1) = ((q : ℤ) ^ (2 * (n + 1))) ^ 2 - 1 at hs
    linear_combination hs
  have hkey : ((q : ℤ) - 1) * ((q : ℤ) + 1) * (S2 - S1) =
      ((q : ℤ) - 1) * ((q : ℤ) + 1) * (L * (S1 - 1)) := by
    linear_combination hS2_z - ((q : ℤ) + 1) * hS1_z - ((q : ℤ) + 1) * L * hS1_z -
      ((q : ℤ) ^ (2 * (n + 1)) - (q : ℤ)) * hlam_z
  exact mul_left_cancel₀ (by nlinarith : ((q : ℤ) - 1) * ((q : ℤ) + 1) ≠ 0) hkey

/-- Admissibility identity for geometric-progression parameters in closed division form for
`q ≥ 2`. -/
theorem geomProg_mul_sub_one_eq_div {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), q ^ i * (q ^ i - 1) =
      ((q ^ (2 * n) - 1) / (q + 1)) * ((q ^ (2 * n) - 1) / (q - 1) - 1) := by
  simpa [geomProgLambda, geomProgSum_eq_div hq n] using
    geomProg_mul_sub_one_eq_sum (by omega : 1 ≤ q) n

/-- Strict inequality for the shifted numerator expression:
`((q^(2*n) - 1) * (q^(2*n - 1) - q)) / (q^2 - 1)` is strictly smaller than `λ * (v - 1)` for all
`q ≥ 2`, `n ≥ 1` (e.g., `0` vs `6` at `q = 3, n = 1`). -/
theorem geomProg_printed_numerator_lt {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ((q ^ (2 * n) - 1) * (q ^ (2 * n - 1) - q)) / (q ^ 2 - 1) <
      geomProgLambda q n * (geomProgSum q n - 1) ∧
    ((3 ^ (2 * 1) - 1) * (3 ^ (2 * 1 - 1) - 3)) / (3 ^ 2 - 1) = 0 ∧
    geomProgLambda 3 1 * (geomProgSum 3 1 - 1) = 6 := by
  refine ⟨?_, by decide, by decide⟩
  have h1 : 1 ≤ geomProgSum q n := by
    rw [← pow_zero q, geomProgSum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hlam : (q + 1) * geomProgLambda q n = q ^ (2 * n) - 1 :=
    Nat.mul_div_cancel' (add_one_dvd_pow_two_mul_sub_one q n)
  have hsum : (q - 1) * geomProgSum q n = q ^ (2 * n) - 1 := by
    rw [geomProgSum_eq_div hq n]; exact Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q (2 * n))
  have hqle : q ≤ q ^ (2 * n) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ 2 * n by omega)
  have hsub : (q - 1) * (geomProgSum q n - 1) = q ^ (2 * n) - q := by
    have hmul : (q - 1) * (geomProgSum q n - 1) + (q - 1) = q ^ (2 * n) - 1 := by
      rw [← mul_add_one, Nat.sub_add_cancel h1, hsum]
    omega
  have hmul : (q ^ 2 - 1) * (geomProgLambda q n * (geomProgSum q n - 1)) =
      (q ^ (2 * n) - 1) * (q ^ (2 * n) - q) := by
    rw [← hlam, ← hsub]; zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt (by nlinarith)), mul_comm _ (q ^ 2 - 1), hmul]
  have h2 : q ^ (2 * n - 1) < q ^ (2 * n) := Nat.pow_lt_pow_right hq (by omega)
  have h3 : q ≤ q ^ (2 * n - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ 2 * n - 1 by omega)
  exact Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega)))

/-- For positive `q, n`, geometric-progression parameters satisfy `v = 2 * λ` if and only if
`q = 3`. -/
theorem geomProg_hadamard_iff {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    geomProgSum q n = 2 * geomProgLambda q n ↔ q = 3 := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hge2
  · exact ⟨fun h ↦ by simp [geomProgSum, geomProgLambda] at h; omega, fun h ↦ by omega⟩
  have hlam : (q + 1) * geomProgLambda q n = q ^ (2 * n) - 1 :=
    Nat.mul_div_cancel' (add_one_dvd_pow_two_mul_sub_one q n)
  have hv_mul : (q - 1) * geomProgSum q n = q ^ (2 * n) - 1 := by
    rw [geomProgSum_eq_div hge2 n]
    exact Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q (2 * n))
  have hpow_gt : 1 < q ^ (2 * n) := one_lt_pow₀ (by omega) (by omega)
  have hlam_pos : 0 < geomProgLambda q n := by
    by_contra h0; have hl0 : geomProgLambda q n = 0 := by omega
    rw [hl0, mul_zero] at hlam; omega
  refine ⟨fun hv2l ↦ ?_, fun hq3 ↦ ?_⟩
  · rw [hv2l] at hv_mul
    have hq_eq : (q - 1) * 2 = q + 1 := Nat.mul_right_cancel hlam_pos <| by
      calc (q - 1) * 2 * geomProgLambda q n = (q - 1) * (2 * geomProgLambda q n) := by ring
        _ = (q + 1) * geomProgLambda q n := hv_mul.trans hlam.symm
    omega
  · subst hq3
    have : 2 * geomProgSum 3 n = 4 * geomProgLambda 3 n := by
      calc 2 * geomProgSum 3 n = (3 - 1) * geomProgSum 3 n := by norm_num
        _ = (3 + 1) * geomProgLambda 3 n := hv_mul.trans hlam.symm
        _ = 4 * geomProgLambda 3 n := by norm_num
    omega

/-- Realization of `ExistsGeomProgressionPDF 1 n` for every `n ≥ 1` in `ZMod (2 * n)`. -/
theorem existsGeomProgressionPDF_one {n : ℕ} (hn : 1 ≤ n) : ExistsGeomProgressionPDF 1 n := by
  have hne : NeZero (2 * n) := ⟨by omega⟩
  let B : Fin (2 * n) → Finset (ZMod (2 * n)) := fun i ↦ {((i : ℕ) : ZMod (2 * n))}
  refine ⟨ZMod (2 * n), inferInstance, inferInstance, inferInstance, 0, B, ?_⟩
  rw [isPDF_iff, isDifferenceFamily_iff]
  refine ⟨⟨fun i ↦ by simp [B], fun g hg ↦ ?_⟩, fun i ↦ by simp [B], ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ ↦ addDiffCount_singleton_self ((i : ℕ) : ZMod (2 * n)) g hg
  · intro i j hij; simp only [B, disjoint_singleton]; intro hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt] at hval; exact hij (Fin.ext hval)
  · ext x; simp only [mem_biUnion, mem_univ, true_and, mem_singleton, B, iff_true]
    exact ⟨⟨x.val, ZMod.val_lt x⟩, (ZMod.natCast_zmod_val x).symm⟩

/-- Realization of `ExistsGeomProgressionPDF 3 1` in `ZMod 4`. -/
theorem existsGeomProgressionPDF_three_one : ExistsGeomProgressionPDF 3 1 := by
  refine ⟨ZMod 4, inferInstance, inferInstance, inferInstance, 2,
    ![({0} : Finset (ZMod 4)), Finset.univ \ {0}], ?_⟩
  rw [show (fun i : Fin (2 * 1) ↦ 3 ^ (i : ℕ)) = ![1, 3] by ext i; fin_cases i <;> rfl]
  exact isHPDF_zmod_four.1

/-- Realization of `ExistsGeomProgressionPDF 3 2` in `ZMod 40`. -/
theorem existsGeomProgressionPDF_three_two : ExistsGeomProgressionPDF 3 2 := by
  refine ⟨ZMod 40, inferInstance, inferInstance, inferInstance, 20,
    ![({35} : Finset (ZMod 40)), {5, 15, 25}, rdsForty, Finset.univ \ singerForty], ?_⟩
  rw [show (fun i : Fin (2 * 2) ↦ 3 ^ (i : ℕ)) = ![1, 3, 9, 27] by ext i; fin_cases i <;> decide]
  exact isHPDF_zmod40_thirtyFive.1

/-- Boundary impossibility for `ExistsGeomProgressionPDF q 0`: an additive group cannot be
empty. -/
theorem not_existsGeomProgressionPDF_zero_right (q : ℕ) : ¬ ExistsGeomProgressionPDF q 0 := by
  rintro ⟨G, _, _, _, l, B, hB⟩
  have hcard : Fintype.card G = 0 := by have hs := hB.sum_eq_card; simp at hs; exact hs.symm
  exact Fintype.card_pos.ne' hcard

/-- Boundary impossibility for `ExistsGeomProgressionPDF 0 n` (`1 ≤ n`): no block can have size
`0`. -/
theorem not_existsGeomProgressionPDF_zero_left {n : ℕ} (hn : 1 ≤ n) :
    ¬ ExistsGeomProgressionPDF 0 n := by
  rintro ⟨G, _, _, _, l, B, hB⟩
  have h1 : (1 : ℕ) < 2 * n := by omega
  exact (hB.2.1 ⟨1, h1⟩).ne_empty (Finset.card_eq_zero.mp (by simpa using hB.1.1 ⟨1, h1⟩))

end PellAndOpenQuestions

end Papers.arxiv_2307_09852
