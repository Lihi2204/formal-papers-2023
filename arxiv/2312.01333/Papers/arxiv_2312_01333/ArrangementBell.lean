module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palagorn Phansamdaeng and Pimpen Vejjajiva,
   "The finite sequences and the partitions whose members are finite of a set",
   arXiv:2312.01333 (v1), https://arxiv.org/abs/2312.01333v1. Original paper copyright (c) 2023
   Palagorn Phansamdaeng and Pimpen Vejjajiva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Arrangement Numbers, Bell Numbers, and Set-Theoretic Sequences and Partitions

Foundations and finite-set cardinal comparisons (with standard Lean axioms) for
Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The finite sequences and the partitions whose members
are finite of a set"* (`arXiv:2312.01333v1`), Sections 1–2:
1. **Arrangement vs. Bell numbers (`ℕ`, `Fintype`, `Finpartition`)**:
   `Papers.arxiv_2312_01333.arrangement`,
   `Papers.arxiv_2312_01333.arrangement_eq_sum_descFactorial`,
   `Papers.arxiv_2312_01333.card_sigma_embedding_eq_arrangement`,
   `Papers.arxiv_2312_01333.card_finpartition_univ_eq_bell`,
   `Papers.arxiv_2312_01333.bell_succ_le_succ_mul`,
   `Papers.arxiv_2312_01333.bell_lt_arrangement` (`n ≠ 0`),
   `Papers.arxiv_2312_01333.bell_zero_eq_arrangement_zero`, and
   `Papers.arxiv_2312_01333.card_finpartition_univ_lt_card_sigma_embedding`.
2. **Set-theoretic cardinal relations and sequence/partition constructors (`ZFSet`)**: explicit
   finite von Neumann ordinals `Papers.arxiv_2312_01333.zfOfNat`,
   `Papers.arxiv_2312_01333.CardEq`, `Papers.arxiv_2312_01333.CardLE`,
   `Papers.arxiv_2312_01333.CardLT`, constructive Tarski–Banach **Cantor–Bernstein theorem**
   `Papers.arxiv_2312_01333.CardEq.of_cardLE_antisymm`, finiteness and Dedekind-infiniteness
   predicates, image and composition combinators (`Papers.arxiv_2312_01333.zfImg`,
   `Papers.arxiv_2312_01333.cardEq_of_invOn`, `Papers.arxiv_2312_01333.cardLE_of_injOn`,
   `Papers.arxiv_2312_01333.cardLE_of_coe_embedding`), and constructors
   `Papers.arxiv_2312_01333.singletons`, `Papers.arxiv_2312_01333.finSubsets`,
   `Papers.arxiv_2312_01333.seqOfLen`, `Papers.arxiv_2312_01333.seq`,
   `Papers.arxiv_2312_01333.bddSeq`, `Papers.arxiv_2312_01333.injSeq`,
   `Papers.arxiv_2312_01333.seqRange`, `Papers.arxiv_2312_01333.IsSetPartition`,
   `Papers.arxiv_2312_01333.partBlock`, `Papers.arxiv_2312_01333.partSet`, and
   `Papers.arxiv_2312_01333.partFinSet`.
3. **Finite-set strict inequality $|\mathrm{Part}(A)| < |\mathrm{seq}^{1\text{-}1}(A)|$ (`ZFSet`)**:
   `Papers.arxiv_2312_01333.cardLT_zfOfNat_of_lt`,
   `Papers.arxiv_2312_01333.cardEq_partSet_zfOfNat`,
   `Papers.arxiv_2312_01333.cardEq_injSeq_zfOfNat`,
   `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_nat`,
   `Papers.arxiv_2312_01333.cardEq_partSet_injSeq_zero`, and
   `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_of_isFiniteSet`.

## Main declarations
* `Papers.arxiv_2312_01333.arrangement`,
  `Papers.arxiv_2312_01333.arrangement_eq_sum_descFactorial`,
  `Papers.arxiv_2312_01333.bell_succ_le_succ_mul`,
  `Papers.arxiv_2312_01333.bell_lt_arrangement`,
  `Papers.arxiv_2312_01333.bell_zero_eq_arrangement_zero`,
  `Papers.arxiv_2312_01333.card_sigma_embedding_eq_arrangement`,
  `Papers.arxiv_2312_01333.card_finpartition_univ_eq_bell`,
  `Papers.arxiv_2312_01333.card_finpartition_univ_lt_card_sigma_embedding`.
* `Papers.arxiv_2312_01333.zfOfNat`, `Papers.arxiv_2312_01333.zfOfNat_def`,
  `Papers.arxiv_2312_01333.zfOfNat_succ`, `Papers.arxiv_2312_01333.zfOfNatEquivFin`,
  `Papers.arxiv_2312_01333.CardEq`, `Papers.arxiv_2312_01333.CardLE`,
  `Papers.arxiv_2312_01333.CardLT`, `Papers.arxiv_2312_01333.CardEq.of_cardLE_antisymm`,
  `Papers.arxiv_2312_01333.cardLT_iff_cardLE_and_not_cardLE`,
  `Papers.arxiv_2312_01333.IsFiniteSet`, `Papers.arxiv_2312_01333.IsInfiniteSet`,
  `Papers.arxiv_2312_01333.IsDedekindInfinite`, `Papers.arxiv_2312_01333.IsDedekindFinite`.
* `Papers.arxiv_2312_01333.singletons`, `Papers.arxiv_2312_01333.finSubsets`,
  `Papers.arxiv_2312_01333.seqOfLen`, `Papers.arxiv_2312_01333.seq`,
  `Papers.arxiv_2312_01333.bddSeq`, `Papers.arxiv_2312_01333.injSeq`,
  `Papers.arxiv_2312_01333.seqRange`, `Papers.arxiv_2312_01333.IsSetPartition`,
  `Papers.arxiv_2312_01333.partBlock`, `Papers.arxiv_2312_01333.partSet`,
  `Papers.arxiv_2312_01333.partFinSet`, `Papers.arxiv_2312_01333.zfImg`,
  `Papers.arxiv_2312_01333.cardEq_of_invOn`, `Papers.arxiv_2312_01333.cardLE_of_injOn`,
  `Papers.arxiv_2312_01333.cardLE_of_coe_embedding`, `Papers.arxiv_2312_01333.CardEq.seq`,
  `Papers.arxiv_2312_01333.CardEq.bddSeq`, `Papers.arxiv_2312_01333.CardEq.injSeq`,
  `Papers.arxiv_2312_01333.CardEq.partSet`, `Papers.arxiv_2312_01333.CardEq.partFinSet`.
* `Papers.arxiv_2312_01333.cardLT_zfOfNat_of_lt`,
  `Papers.arxiv_2312_01333.cardEq_partSet_zfOfNat`,
  `Papers.arxiv_2312_01333.cardEq_injSeq_zfOfNat`,
  `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_nat`,
  `Papers.arxiv_2312_01333.cardEq_partSet_injSeq_zero`,
  `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_of_isFiniteSet`,
  `Papers.arxiv_2312_01333.cardLT_partFinSet_seq_of_isFiniteSet`.

## Source correspondence
* `main.tex`, Section 1 (lines 58–67) & Section 2 (lines 71–83):
  `Papers.arxiv_2312_01333.CardEq`, `Papers.arxiv_2312_01333.CardLE`,
  `Papers.arxiv_2312_01333.CardLT`, `Papers.arxiv_2312_01333.IsDedekindInfinite`,
  `Papers.arxiv_2312_01333.IsDedekindFinite`, `Papers.arxiv_2312_01333.finSubsets`,
  `Papers.arxiv_2312_01333.seq`, `Papers.arxiv_2312_01333.bddSeq`,
  `Papers.arxiv_2312_01333.injSeq`, `Papers.arxiv_2312_01333.seqRange`,
  `Papers.arxiv_2312_01333.partBlock`, `Papers.arxiv_2312_01333.partSet`,
  `Papers.arxiv_2312_01333.partFinSet`.
* `main.tex`, `\label{An>Bn}` (lines 90–100) & `\label{A>B}`
  (lines 102–104): `Papers.arxiv_2312_01333.bell_succ_le_succ_mul`,
  `Papers.arxiv_2312_01333.bell_lt_arrangement`,
  `Papers.arxiv_2312_01333.card_finpartition_univ_lt_card_sigma_embedding`,
  `Papers.arxiv_2312_01333.cardEq_partSet_zfOfNat`,
  `Papers.arxiv_2312_01333.cardEq_injSeq_zfOfNat`,
  `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_nat`,
  `Papers.arxiv_2312_01333.cardEq_partSet_injSeq_zero`,
  `Papers.arxiv_2312_01333.cardLT_partSet_injSeq_of_isFiniteSet`,
  `Papers.arxiv_2312_01333.cardLT_partFinSet_seq_of_isFiniteSet`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_01333

universe u

/-! ### 1. Finite Combinatorics of Arrangement Numbers and Bell Numbers -/

/-- The `n`th arrangement number, counting injective finite sequences in an `n`-element set. -/
def arrangement : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * arrangement n + 1

@[simp, grind =] theorem arrangement_zero : arrangement 0 = 1 := by rfl

@[simp, grind =] theorem arrangement_succ (n : ℕ) :
    arrangement (n + 1) = (n + 1) * arrangement n + 1 := by rfl

theorem arrangement_one : arrangement 1 = 2 := by rfl

theorem arrangement_two : arrangement 2 = 5 := by rfl

theorem arrangement_pos : ∀ n : ℕ, 0 < arrangement n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.succ_pos ((n + 1) * arrangement n)

/-- Explicit expansion of `arrangement n` as $\sum_{k=0}^{n} n^{\underline{k}}$. -/
theorem arrangement_eq_sum_descFactorial :
    ∀ n : ℕ, arrangement n = ∑ k ∈ Finset.range (n + 1), n.descFactorial k
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ', Nat.descFactorial_zero]
    simp_rw [Nat.succ_descFactorial_succ, ← Finset.mul_sum, ← arrangement_eq_sum_descFactorial,
      arrangement_succ]

/-- Multiplicative upper bound `(n + 1).bell ≤ (n + 1) * n.bell` on consecutive Bell numbers. -/
theorem bell_succ_le_succ_mul : ∀ n : ℕ, (n + 1).bell ≤ (n + 1) * n.bell
  | 0 => by simp
  | m + 1 => by
    rw [Nat.bell_succ (m + 1), ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hsum : ∑ j ∈ Finset.range (m + 1), (m + 1).choose (j + 1) * (m - j).bell ≤
        (m + 1) * (m + 1).bell := by
      rw [Nat.bell_succ m, ← Nat.range_succ_eq_Iic, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans_eq
        (Nat.add_one_mul_choose_eq m j).symm)
    exact (Nat.add_le_add_right hsum _).trans_eq (Nat.succ_mul (m + 1) (m + 1).bell).symm

/-- At `n = 0`, the Bell number and arrangement number coincide (`1 = 1`). -/
theorem bell_zero_eq_arrangement_zero : Nat.bell 0 = arrangement 0 := by simp

/-- For every nonzero natural number `n ≠ 0`, `n.bell < arrangement n`. -/
theorem bell_lt_arrangement {n : ℕ} (hn : n ≠ 0) : n.bell < arrangement n := by
  cases n with
  | zero => contradiction
  | succ m =>
    clear hn
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        (m + 2).bell ≤ (m + 2) * (m + 1).bell := bell_succ_le_succ_mul (m + 1)
        _ < (m + 2) * arrangement (m + 1) := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos (m + 1))
        _ < (m + 2) * arrangement (m + 1) + 1 := Nat.lt_succ_self _
        _ = arrangement (m + 2) := (arrangement_succ (m + 1)).symm

theorem bell_le_arrangement : ∀ n : ℕ, n.bell ≤ arrangement n
  | 0 => by simp
  | n + 1 => (bell_lt_arrangement (Nat.succ_ne_zero n)).le

/-- The number of injective finite sequences `Fin k ↪ α` on `α` equals
`arrangement (Fintype.card α)`. -/
theorem card_sigma_embedding_eq_arrangement {α : Type*} [Fintype α] :
    Fintype.card (Σ k : Fin (Fintype.card α + 1), Fin k ↪ α) = arrangement (Fintype.card α) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Fintype.card α).descFactorial k),
    arrangement_eq_sum_descFactorial]

/-- The number of injective finite sequences `Fin k ↪ Fin n` equals `arrangement n`. -/
theorem card_sigma_embedding_fin (n : ℕ) :
    Fintype.card (Σ k : Fin (n + 1), Fin k ↪ Fin n) = arrangement n := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ n.descFactorial k), arrangement_eq_sum_descFactorial]

/-- The number of finite set partitions of `Finset.univ` equals `(Fintype.card α).bell`. -/
theorem card_finpartition_univ_eq_bell {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (Finpartition (Finset.univ : Finset α)) = (Fintype.card α).bell := by
  rw [Finpartition.card_finpartition, Finset.card_univ]

/-- On any nonempty finite type `α`, there are strictly fewer set partitions than injective
finite sequences. -/
theorem card_finpartition_univ_lt_card_sigma_embedding
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Fintype.card (Finpartition (Finset.univ : Finset α)) <
      Fintype.card (Σ k : Fin (Fintype.card α + 1), Fin k ↪ α) := by
  rw [card_finpartition_univ_eq_bell, card_sigma_embedding_eq_arrangement]
  exact bell_lt_arrangement Fintype.card_ne_zero

/-! ### 2. Set-Theoretic Cardinal Comparisons and Constructive Cantor–Bernstein on `ZFSet.{u}` -/

open ZFSet

/-- Explicit embedding of natural numbers as finite von Neumann ordinals in `ZFSet.{u}`. -/
def zfOfNat (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

theorem zfOfNat_def (n : ℕ) : zfOfNat.{u} n = ZFSet.mk (PSet.ofNat n) := by rfl

theorem zfOfNat_eq_toZFSet (n : ℕ) : zfOfNat.{u} n = (n : Ordinal.{u}).toZFSet :=
  mk_ofNat_eq_toZFSet n

@[simp, grind =] theorem zfOfNat_zero : zfOfNat.{u} 0 = ∅ := by rfl

theorem zfOfNat_succ (n : ℕ) :
    zfOfNat.{u} (n + 1) = insert (zfOfNat.{u} n) (zfOfNat.{u} n) := by rfl

@[simp, grind =] theorem zfOfNat_inj {m n : ℕ} : zfOfNat.{u} m = zfOfNat.{u} n ↔ m = n := by
  rw [zfOfNat_eq_toZFSet, zfOfNat_eq_toZFSet, Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj]

@[simp] theorem zfOfNat_eq_empty_iff {n : ℕ} : zfOfNat.{u} n = ∅ ↔ n = 0 := by
  rw [← zfOfNat_zero, zfOfNat_inj]

@[simp, grind =] theorem zfOfNat_mem_zfOfNat_iff {m n : ℕ} :
    zfOfNat.{u} m ∈ zfOfNat.{u} n ↔ m < n := by
  rw [zfOfNat_eq_toZFSet, zfOfNat_eq_toZFSet, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

@[simp, grind =] theorem zfOfNat_subset_zfOfNat_iff {m n : ℕ} :
    zfOfNat.{u} m ⊆ zfOfNat.{u} n ↔ m ≤ n := by
  rw [zfOfNat_eq_toZFSet, zfOfNat_eq_toZFSet, Ordinal.toZFSet_subset_toZFSet_iff, Nat.cast_le]

theorem mem_zfOfNat_iff {n : ℕ} {x : ZFSet.{u}} :
    x ∈ zfOfNat.{u} n ↔ ∃ k < n, zfOfNat.{u} k = x := by
  rw [zfOfNat_eq_toZFSet, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨o, ho, hEq⟩ ↦ ?_, fun ⟨k, hk, hEq⟩ ↦
    ⟨k, Nat.cast_lt.mpr hk, (zfOfNat_eq_toZFSet k).symm.trans hEq⟩⟩
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ho.trans (Ordinal.natCast_lt_omega0 n))
  exact ⟨k, Nat.cast_lt.mp ho, (zfOfNat_eq_toZFSet k).trans hEq⟩

@[simp] theorem zfOfNat_mem_omega (n : ℕ) : zfOfNat.{u} n ∈ (omega : ZFSet.{u}) := by
  rw [zfOfNat_eq_toZFSet, omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 n

theorem mem_omega_iff {x : ZFSet.{u}} :
    x ∈ (omega : ZFSet.{u}) ↔ ∃ n : ℕ, zfOfNat.{u} n = x := by
  rw [omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨o, ho, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦
    ⟨n, Ordinal.natCast_lt_omega0 n, (zfOfNat_eq_toZFSet n).symm.trans hEq⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n, (zfOfNat_eq_toZFSet n).trans hEq⟩

theorem zfOfNat_subset_omega (n : ℕ) : zfOfNat.{u} n ⊆ omega := fun _ hx ↦ by
  obtain ⟨k, _, rfl⟩ := mem_zfOfNat_iff.mp hx
  exact zfOfNat_mem_omega k

theorem isFunc_dom_eq {X Y A B s : ZFSet.{u}} (hX : IsFunc X A s) (hY : IsFunc Y B s) : X = Y :=
  ext fun x ↦ ⟨fun hx ↦ let ⟨_, hw, _⟩ := hX.2 x hx; (pair_mem_prod.mp (hY.1 hw)).1,
    fun hx ↦ let ⟨_, hw, _⟩ := hY.2 x hx; (pair_mem_prod.mp (hX.1 hw)).1⟩

theorem isFunc_zfOfNat_unique {m n : ℕ} {A B s : ZFSet.{u}}
    (hm : IsFunc (zfOfNat.{u} m) A s) (hn : IsFunc (zfOfNat.{u} n) B s) : m = n :=
  zfOfNat_inj.mp (isFunc_dom_eq hm hn)

/-- Explicit set-theoretic equinumerosity (`|A| = |B|` in $\mathrm{ZF}$). -/
def CardEq (A B : ZFSet.{u}) : Prop := ∃ f : ZFSet.{u}, IsZFBijection A B f

theorem cardEq_def (A B : ZFSet.{u}) :
    CardEq A B = ∃ f : ZFSet.{u}, IsZFBijection A B f := by rfl

@[grind =] theorem cardEq_iff {A B : ZFSet.{u}} :
    CardEq A B ↔ ∃ f : ZFSet.{u}, IsZFBijection A B f := Iff.rfl

/-- Explicit set-theoretic cardinal inequality (`|A| ≤ |B|` in $\mathrm{ZF}$). -/
def CardLE (A B : ZFSet.{u}) : Prop := ∃ f : ZFSet.{u}, IsZFInjection A B f

theorem cardLE_def (A B : ZFSet.{u}) :
    CardLE A B = ∃ f : ZFSet.{u}, IsZFInjection A B f := by rfl

@[grind =] theorem cardLE_iff {A B : ZFSet.{u}} :
    CardLE A B ↔ ∃ f : ZFSet.{u}, IsZFInjection A B f := Iff.rfl

/-- Explicit strict set-theoretic cardinal inequality (`|A| < |B|` in $\mathrm{ZF}$). -/
def CardLT (A B : ZFSet.{u}) : Prop := CardLE A B ∧ ¬ CardEq A B

theorem cardLT_def (A B : ZFSet.{u}) : CardLT A B = (CardLE A B ∧ ¬ CardEq A B) := by rfl

@[grind =] theorem cardLT_iff {A B : ZFSet.{u}} : CardLT A B ↔ CardLE A B ∧ ¬ CardEq A B := Iff.rfl

theorem IsZFInjection.cardLE {A B f : ZFSet.{u}} (hf : IsZFInjection A B f) : CardLE A B :=
  ⟨f, hf⟩

theorem IsZFBijection.cardEq {A B f : ZFSet.{u}} (hf : IsZFBijection A B f) : CardEq A B :=
  ⟨f, hf⟩

theorem CardLT.cardLE {A B : ZFSet.{u}} (h : CardLT A B) : CardLE A B := h.1

theorem CardLT.not_cardEq {A B : ZFSet.{u}} (h : CardLT A B) : ¬ CardEq A B := h.2

private lemma subset_isZFInjection {A B : ZFSet.{u}} (hAB : A ⊆ B) :
    IsZFInjection A B ((prod A B).sep fun p ↦ ∃ a ∈ A, p = pair a a) := by
  refine isZFInjection_iff.mpr ⟨⟨sep_subset, fun a ha ↦
    ⟨a, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, hAB ha⟩, a, ha, rfl⟩, fun b hb ↦ ?_⟩⟩,
    fun a₁ _ a₂ _ b hp₁ hp₂ ↦ ?_⟩
  · obtain ⟨_, _, _, hEq⟩ := mem_sep.mp hb
    exact (pair_injective hEq).2.trans (pair_injective hEq).1.symm
  · obtain ⟨_, _, _, e₁⟩ := mem_sep.mp hp₁
    obtain ⟨_, _, _, e₂⟩ := mem_sep.mp hp₂
    exact (pair_injective e₁).1.trans
      ((pair_injective e₁).2.symm.trans ((pair_injective e₂).2.trans (pair_injective e₂).1.symm))

@[refl, simp] theorem CardEq.refl (A : ZFSet.{u}) : CardEq A A := by
  have hinj := isZFInjection_iff.mp (subset_isZFInjection (fun _ h ↦ h : A ⊆ A))
  exact ⟨_, isZFBijection_iff.mpr ⟨hinj.1, hinj.2,
    fun b hb ↦ ⟨b, hb, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hb, hb⟩, b, hb, rfl⟩⟩⟩⟩

@[symm] theorem CardEq.symm {A B : ZFSet.{u}} (h : CardEq A B) : CardEq B A :=
  let ⟨f, hf⟩ := h; ⟨zfInv B A f, zfInv_isZFBijection hf⟩

theorem cardEq_comm {A B : ZFSet.{u}} : CardEq A B ↔ CardEq B A := ⟨CardEq.symm, CardEq.symm⟩

@[trans] theorem CardEq.trans {A B C : ZFSet.{u}} (h₁ : CardEq A B) (h₂ : CardEq B C) :
    CardEq A C :=
  let ⟨f, hf⟩ := h₁; let ⟨g, hg⟩ := h₂; ⟨zfComp A C f g, zfComp_isZFBijection hf hg⟩

theorem CardEq.cardLE {A B : ZFSet.{u}} (h : CardEq A B) : CardLE A B :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isZFInjection⟩

@[refl, simp] theorem CardLE.refl (A : ZFSet.{u}) : CardLE A A := (CardEq.refl A).cardLE

@[trans] theorem CardLE.trans {A B C : ZFSet.{u}} (h₁ : CardLE A B) (h₂ : CardLE B C) :
    CardLE A C :=
  let ⟨f, hf⟩ := h₁; let ⟨g, hg⟩ := h₂; ⟨zfComp A C f g, zfComp_isZFInjection hf hg⟩

theorem CardLE.of_subset {A B : ZFSet.{u}} (h : A ⊆ B) : CardLE A B := ⟨_, subset_isZFInjection h⟩

@[simp] theorem empty_cardLE (A : ZFSet.{u}) : CardLE ∅ A := ⟨∅, isZFInjection_empty A⟩

@[simp] theorem cardLE_empty_iff {A : ZFSet.{u}} : CardLE A ∅ ↔ A = ∅ := by
  refine ⟨fun ⟨f, hf⟩ ↦ (eq_empty A).mpr fun a ha ↦ ?_, fun h ↦ by subst h; exact CardLE.refl ∅⟩
  obtain ⟨b, hp, _⟩ := (isZFInjection_iff.mp hf).1.2 a ha
  exact notMem_empty b (pair_mem_prod.mp ((isZFInjection_iff.mp hf).1.1 hp)).2

@[simp] theorem empty_cardEq_iff {A : ZFSet.{u}} : CardEq ∅ A ↔ A = ∅ := by
  refine ⟨fun ⟨f, hf⟩ ↦ (eq_empty A).mpr fun b hb ↦ ?_, fun h ↦ by subst h; exact CardEq.refl ∅⟩
  obtain ⟨a, ha, _⟩ := (isZFBijection_iff.mp hf).2.2 b hb
  exact notMem_empty a ha

@[simp] theorem cardEq_empty_iff {A : ZFSet.{u}} : CardEq A ∅ ↔ A = ∅ := by
  rw [cardEq_comm, empty_cardEq_iff]

theorem CardEq.cardLE_congr {A₁ A₂ B₁ B₂ : ZFSet.{u}}
    (hA : CardEq A₁ A₂) (hB : CardEq B₁ B₂) : CardLE A₁ B₁ ↔ CardLE A₂ B₂ :=
  ⟨fun h ↦ hA.symm.cardLE.trans (h.trans hB.cardLE),
    fun h ↦ hA.cardLE.trans (h.trans hB.symm.cardLE)⟩

theorem CardEq.cardLT_congr {A₁ A₂ B₁ B₂ : ZFSet.{u}}
    (hA : CardEq A₁ A₂) (hB : CardEq B₁ B₂) : CardLT A₁ B₁ ↔ CardLT A₂ B₂ := by
  rw [cardLT_iff, cardLT_iff, hA.cardLE_congr hB]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun h ↦ hA.symm.trans (h.trans hB), fun h ↦ hA.trans (h.trans hB.symm)⟩

/-- **Constructive Cantor–Bernstein Theorem** on `ZFSet.{u}`: if `CardLE A B` and `CardLE B A`,
then `CardEq A B`, proved explicitly via the Tarski–Banach fixed-point decomposition in
Zermelo–Fraenkel set theory (without `Cardinal.mk`). -/
theorem CardEq.of_cardLE_antisymm {A B : ZFSet.{u}} (hAB : CardLE A B) (hBA : CardLE B A) :
    CardEq A B := by
  obtain ⟨f, hf_raw⟩ := hAB
  obtain ⟨g, hg_raw⟩ := hBA
  obtain ⟨hf, hf_inj⟩ := isZFInjection_iff.mp hf_raw
  obtain ⟨hg, hg_inj⟩ := isZFInjection_iff.mp hg_raw
  let Φ : ZFSet.{u} → ZFSet.{u} := fun X ↦
    A.sep fun a ↦ ¬ ∃ b ∈ B, (¬ ∃ x ∈ X, pair x b ∈ f) ∧ pair b a ∈ g
  have hΦ_mono : ∀ {X Y : ZFSet.{u}}, X ⊆ Y → Φ X ⊆ Φ Y := fun hXY a ha ↦ by
    obtain ⟨haA, hn⟩ := mem_sep.mp ha
    exact mem_sep.mpr ⟨haA, fun ⟨b, hbB, hnY, hba⟩ ↦
      hn ⟨b, hbB, fun ⟨x, hxX, hxb⟩ ↦ hnY ⟨x, hXY hxX, hxb⟩, hba⟩⟩
  let ℱ : ZFSet.{u} := A.powerset.sep fun X ↦ X ⊆ Φ X
  let C : ZFSet.{u} := sUnion ℱ
  have hCA : C ⊆ A := fun a ha ↦ by
    obtain ⟨X, hX, haX⟩ := mem_sUnion.mp ha
    exact mem_powerset.mp (mem_sep.mp hX).1 haX
  have hC_sub : C ⊆ Φ C := fun a ha ↦ by
    obtain ⟨X, hX, haX⟩ := mem_sUnion.mp ha
    exact hΦ_mono (fun z hz ↦ mem_sUnion_of_mem hz hX) ((mem_sep.mp hX).2 haX)
  have hΦC_mem : Φ C ∈ ℱ := mem_sep.mpr ⟨mem_powerset.mpr sep_subset, hΦ_mono hC_sub⟩
  have hC_eq : Φ C = C := subset_antisymm (fun z hz ↦ mem_sUnion_of_mem hz hΦC_mem) hC_sub
  let D : ZFSet.{u} := B.sep fun b ↦ ∃ x ∈ C, pair x b ∈ f
  let h : ZFSet.{u} := (prod A B).sep fun p ↦
    (∃ a ∈ C, ∃ b ∈ B, p = pair a b ∧ pair a b ∈ f) ∨
      (∃ a ∈ A \ C, ∃ b ∈ B \ D, p = pair a b ∧ pair b a ∈ g)
  refine ⟨h, isZFBijection_iff.mpr ⟨⟨sep_subset, fun a haA ↦ ?_⟩, ?_, fun b hbB ↦ ?_⟩⟩
  · by_cases haC : a ∈ C
    · obtain ⟨b, hab, hb_uniq⟩ := hf.2 a haA
      have hbB := (pair_mem_prod.mp (hf.1 hab)).2
      refine ⟨b, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨haA, hbB⟩, Or.inl ⟨a, haC, b, hbB, rfl, hab⟩⟩,
        fun b' hb' ↦ ?_⟩
      rcases (mem_sep.mp hb').2 with ⟨a', _, b'', _, hpEq, hab'⟩ | ⟨a', ha'C, _, _, hpEq, _⟩
      · rw [← (pair_injective hpEq).1, ← (pair_injective hpEq).2] at hab'
        exact hb_uniq b' hab'
      · rw [← (pair_injective hpEq).1] at ha'C
        exact ((mem_sdiff.mp ha'C).2 haC).elim
    · have hex : ∃ b ∈ B, (¬ ∃ x ∈ C, pair x b ∈ f) ∧ pair b a ∈ g := by
        by_contra hn
        exact (hC_eq.symm ▸ haC : a ∉ Φ C) (mem_sep.mpr ⟨haA, hn⟩)
      obtain ⟨b, hbB, hbNotD, hba⟩ := hex
      have hbDiff : b ∈ B \ D := mem_sdiff.mpr ⟨hbB, fun hd ↦ hbNotD (mem_sep.mp hd).2⟩
      refine ⟨b, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨haA, hbB⟩,
        Or.inr ⟨a, mem_sdiff.mpr ⟨haA, haC⟩, b, hbDiff, rfl, hba⟩⟩, fun b' hb' ↦ ?_⟩
      rcases (mem_sep.mp hb').2 with ⟨a', ha'C, _, _, hpEq, _⟩ | ⟨a', _, b'', hb''D, hpEq, hb'a⟩
      · rw [← (pair_injective hpEq).1] at ha'C
        exact (haC ha'C).elim
      · rw [← (pair_injective hpEq).1, ← (pair_injective hpEq).2] at hb'a
        rw [← (pair_injective hpEq).2] at hb''D
        exact hg_inj b' (mem_sdiff.mp hb''D).1 b hbB a hb'a hba
  · intro a₁ ha₁ a₂ ha₂ b hp₁ hp₂
    rcases (mem_sep.mp hp₁).2 with ⟨a₁', ha₁C, b₁', hb₁B, e₁, f₁⟩ | ⟨a₁', _, b₁', hb₁D, e₁, g₁⟩ <;>
    rcases (mem_sep.mp hp₂).2 with ⟨a₂', ha₂C, b₂', _, e₂, f₂⟩ | ⟨a₂', _, b₂', hb₂D, e₂, g₂⟩
    · rw [← (pair_injective e₁).1, ← (pair_injective e₁).2] at f₁
      rw [← (pair_injective e₂).1, ← (pair_injective e₂).2] at f₂
      exact hf_inj a₁ ha₁ a₂ ha₂ b f₁ f₂
    · rw [← (pair_injective e₁).1] at ha₁C
      rw [← (pair_injective e₁).1, ← (pair_injective e₁).2] at f₁
      rw [← (pair_injective e₁).2] at hb₁B
      rw [← (pair_injective e₂).2] at hb₂D
      exact ((mem_sdiff.mp hb₂D).2 (mem_sep.mpr ⟨hb₁B, a₁, ha₁C, f₁⟩)).elim
    · rw [← (pair_injective e₁).2] at hb₁D
      rw [← (pair_injective e₂).1] at ha₂C
      rw [← (pair_injective e₂).1, ← (pair_injective e₂).2] at f₂
      exact ((mem_sdiff.mp hb₁D).2 (mem_sep.mpr ⟨(mem_sdiff.mp hb₁D).1, a₂, ha₂C, f₂⟩)).elim
    · rw [← (pair_injective e₁).1, ← (pair_injective e₁).2] at g₁
      rw [← (pair_injective e₁).2] at hb₁D
      rw [← (pair_injective e₂).1, ← (pair_injective e₂).2] at g₂
      exact (hg.2 b (mem_sdiff.mp hb₁D).1).unique g₁ g₂
  · by_cases hbD : b ∈ D
    · obtain ⟨_, a, haC, hab⟩ := mem_sep.mp hbD
      exact ⟨a, hCA haC,
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hCA haC, hbB⟩, Or.inl ⟨a, haC, b, hbB, rfl, hab⟩⟩⟩
    · obtain ⟨a, hba, _⟩ := hg.2 b hbB
      have haA := (pair_mem_prod.mp (hg.1 hba)).2
      have haNotC : a ∉ C := fun haC ↦ by
        rw [← hC_eq, mem_sep] at haC
        exact haC.2 ⟨b, hbB, fun hex ↦ hbD (mem_sep.mpr ⟨hbB, hex⟩), hba⟩
      exact ⟨a, haA, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨haA, hbB⟩,
        Or.inr ⟨a, mem_sdiff.mpr ⟨haA, haNotC⟩, b, mem_sdiff.mpr ⟨hbB, hbD⟩, rfl, hba⟩⟩⟩

/-- Cantor–Bernstein characterization of `CardLT`: `CardLT A B ↔ CardLE A B ∧ ¬ CardLE B A`. -/
theorem cardLT_iff_cardLE_and_not_cardLE {A B : ZFSet.{u}} :
    CardLT A B ↔ CardLE A B ∧ ¬ CardLE B A :=
  ⟨fun ⟨hAB, hnEq⟩ ↦ ⟨hAB, fun hBA ↦ hnEq (CardEq.of_cardLE_antisymm hAB hBA)⟩,
    fun ⟨hAB, hnBA⟩ ↦ ⟨hAB, fun hEq ↦ hnBA hEq.symm.cardLE⟩⟩

theorem CardLT.not_cardLE {A B : ZFSet.{u}} (h : CardLT A B) : ¬ CardLE B A :=
  (cardLT_iff_cardLE_and_not_cardLE.mp h).2

@[simp] theorem not_cardLT_self (A : ZFSet.{u}) : ¬ CardLT A A := fun h ↦ h.2 (CardEq.refl A)

theorem CardLT.asymm {A B : ZFSet.{u}} (h : CardLT A B) : ¬ CardLT B A := fun hBA ↦
  (cardLT_iff_cardLE_and_not_cardLE.mp h).2 hBA.1

theorem CardLT.trans_cardLE {A B C : ZFSet.{u}} (h₁ : CardLT A B) (h₂ : CardLE B C) :
    CardLT A C := by
  rw [cardLT_iff_cardLE_and_not_cardLE] at h₁ ⊢
  exact ⟨h₁.1.trans h₂, fun h ↦ h₁.2 (h₂.trans h)⟩

theorem CardLE.trans_cardLT {A B C : ZFSet.{u}} (h₁ : CardLE A B) (h₂ : CardLT B C) :
    CardLT A C := by
  rw [cardLT_iff_cardLE_and_not_cardLE] at h₂ ⊢
  exact ⟨h₁.trans h₂.1, fun h ↦ h₂.2 (h.trans h₁)⟩

theorem CardLT.trans {A B C : ZFSet.{u}} (h₁ : CardLT A B) (h₂ : CardLT B C) : CardLT A C :=
  h₁.trans_cardLE h₂.1

/-- A set `A : ZFSet.{u}` is *finite* (in $\mathrm{ZF}$) if `∃ n : ℕ, CardEq (zfOfNat n) A`. -/
def IsFiniteSet (A : ZFSet.{u}) : Prop := ∃ n : ℕ, CardEq (zfOfNat.{u} n) A

theorem isFiniteSet_def (A : ZFSet.{u}) :
    IsFiniteSet A = ∃ n : ℕ, CardEq (zfOfNat.{u} n) A := by rfl

@[grind =] theorem isFiniteSet_iff {A : ZFSet.{u}} :
    IsFiniteSet A ↔ ∃ n : ℕ, CardEq (zfOfNat.{u} n) A := Iff.rfl

/-- A set `A : ZFSet.{u}` is *infinite* (in $\mathrm{ZF}$) if it is not finite. -/
def IsInfiniteSet (A : ZFSet.{u}) : Prop := ¬ IsFiniteSet A

theorem isInfiniteSet_def (A : ZFSet.{u}) : IsInfiniteSet A = ¬ IsFiniteSet A := by rfl

@[grind =] theorem isInfiniteSet_iff {A : ZFSet.{u}} :
    IsInfiniteSet A ↔ ¬ IsFiniteSet A := Iff.rfl

/-- A set `A : ZFSet.{u}` is *Dedekind-infinite* (`ℵ₀ ≤ |A|`) if `CardLE omega A`. -/
def IsDedekindInfinite (A : ZFSet.{u}) : Prop := CardLE omega A

theorem isDedekindInfinite_def (A : ZFSet.{u}) :
    IsDedekindInfinite A = CardLE omega A := by rfl

@[grind =] theorem isDedekindInfinite_iff {A : ZFSet.{u}} :
    IsDedekindInfinite A ↔ CardLE omega A := Iff.rfl

/-- A set `A : ZFSet.{u}` is *Dedekind-finite* if it is not Dedekind-infinite. -/
def IsDedekindFinite (A : ZFSet.{u}) : Prop := ¬ IsDedekindInfinite A

theorem isDedekindFinite_def (A : ZFSet.{u}) :
    IsDedekindFinite A = ¬ IsDedekindInfinite A := by rfl

@[grind =] theorem isDedekindFinite_iff {A : ZFSet.{u}} :
    IsDedekindFinite A ↔ ¬ IsDedekindInfinite A := Iff.rfl

@[simp] theorem isFiniteSet_empty : IsFiniteSet (∅ : ZFSet.{u}) := ⟨0, CardEq.refl ∅⟩

@[simp] theorem isFiniteSet_zfOfNat (n : ℕ) : IsFiniteSet (zfOfNat.{u} n) := ⟨n, CardEq.refl _⟩

@[simp] theorem isDedekindInfinite_omega : IsDedekindInfinite (omega : ZFSet.{u}) := CardLE.refl _

theorem CardEq.isFiniteSet_iff {A B : ZFSet.{u}} (h : CardEq A B) :
    IsFiniteSet A ↔ IsFiniteSet B :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.trans h⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.trans h.symm⟩⟩

theorem CardEq.isInfiniteSet_iff {A B : ZFSet.{u}} (h : CardEq A B) :
    IsInfiniteSet A ↔ IsInfiniteSet B := not_congr h.isFiniteSet_iff

theorem CardEq.isDedekindInfinite_iff {A B : ZFSet.{u}} (h : CardEq A B) :
    IsDedekindInfinite A ↔ IsDedekindInfinite B := (CardEq.refl omega).cardLE_congr h

theorem CardEq.isDedekindFinite_iff {A B : ZFSet.{u}} (h : CardEq A B) :
    IsDedekindFinite A ↔ IsDedekindFinite B := not_congr h.isDedekindInfinite_iff

/-! ### 3. Set-Theoretic Sequence and Partition Constructors and Bijection Transport -/

/-- The set $[A]^1 = \{\{x\} \mid x \in A\}$ of all singleton subsets of `A`. -/
def singletons (A : ZFSet.{u}) : ZFSet.{u} := A.powerset.sep fun s ↦ ∃ x ∈ A, s = {x}

theorem singletons_def (A : ZFSet.{u}) :
    singletons A = A.powerset.sep (fun s ↦ ∃ x ∈ A, s = {x}) := by rfl

@[simp, grind =] theorem mem_singletons_iff {A s : ZFSet.{u}} :
    s ∈ singletons A ↔ ∃ x ∈ A, s = {x} := by
  rw [singletons_def, mem_sep, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨x, hx, rfl⟩ z hz
  exact mem_singleton.mp hz ▸ hx

theorem singleton_mem_singletons_iff {A x : ZFSet.{u}} : {x} ∈ singletons A ↔ x ∈ A := by
  simp

@[simp] theorem singletons_empty : singletons (∅ : ZFSet.{u}) = ∅ := by ext; simp

/-- The set $\mathrm{fin}(A)$ of all finite subsets of `A`. -/
def finSubsets (A : ZFSet.{u}) : ZFSet.{u} := A.powerset.sep IsFiniteSet

theorem finSubsets_def (A : ZFSet.{u}) : finSubsets A = A.powerset.sep IsFiniteSet := by rfl

@[simp, grind =] theorem mem_finSubsets_iff {A s : ZFSet.{u}} :
    s ∈ finSubsets A ↔ s ⊆ A ∧ IsFiniteSet s := by rw [finSubsets_def, mem_sep, mem_powerset]

/-- The set $A^n$ of sequences of length `n` in `A`. -/
def seqOfLen (n : ℕ) (A : ZFSet.{u}) : ZFSet.{u} :=
  (prod (zfOfNat.{u} n) A).powerset.sep (IsFunc (zfOfNat.{u} n) A)

theorem seqOfLen_def (n : ℕ) (A : ZFSet.{u}) :
    seqOfLen n A = (prod (zfOfNat.{u} n) A).powerset.sep (IsFunc (zfOfNat.{u} n) A) := by rfl

@[simp, grind =] theorem mem_seqOfLen_iff {n : ℕ} {A s : ZFSet.{u}} :
    s ∈ seqOfLen n A ↔ IsFunc (zfOfNat.{u} n) A s := by
  rw [seqOfLen_def, mem_sep, mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.1

@[simp] theorem seqOfLen_zero (A : ZFSet.{u}) : seqOfLen 0 A = {∅} := by
  ext s
  rw [mem_seqOfLen_iff, mem_singleton]
  refine ⟨fun ⟨hsub, _⟩ ↦ (eq_empty s).mpr fun p hp ↦ ?_, fun h ↦ by
    subst h; exact ⟨empty_subset _, fun _ hz ↦ (notMem_empty _ hz).elim⟩⟩
  obtain ⟨a, ha, _⟩ := mem_prod.mp (hsub hp)
  exact notMem_empty a ha

/-- The set $\mathrm{seq}(A) = \bigcup_{k < \omega} A^k$ of all finite sequences in `A`. -/
noncomputable def seq (A : ZFSet.{u}) : ZFSet.{u} :=
  sUnion (ZFSet.range fun k : ULift.{u} ℕ ↦ seqOfLen k.down A)

theorem seq_def (A : ZFSet.{u}) :
    seq A = sUnion (ZFSet.range fun k : ULift.{u} ℕ ↦ seqOfLen k.down A) := by rfl

@[simp, grind =] theorem mem_seq_iff {A s : ZFSet.{u}} :
    s ∈ seq A ↔ ∃ k : ℕ, IsFunc (zfOfNat.{u} k) A s := by
  rw [seq_def, mem_sUnion]
  simp only [mem_range, exists_exists_eq_and, mem_seqOfLen_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.down, hk⟩, fun ⟨k, hk⟩ ↦ ⟨ULift.up k, hk⟩⟩

theorem seqOfLen_subset_seq (n : ℕ) (A : ZFSet.{u}) : seqOfLen n A ⊆ seq A :=
  fun _ hs ↦ mem_seq_iff.mpr ⟨n, mem_seqOfLen_iff.mp hs⟩

/-- The set $\mathrm{seq}_{\le n}(A)$ of finite sequences in `A` of length at most `n`. -/
noncomputable def bddSeq (n : ℕ) (A : ZFSet.{u}) : ZFSet.{u} :=
  (seq A).sep fun s ↦ ∃ k ≤ n, IsFunc (zfOfNat.{u} k) A s

theorem bddSeq_def (n : ℕ) (A : ZFSet.{u}) :
    bddSeq n A = (seq A).sep (fun s ↦ ∃ k ≤ n, IsFunc (zfOfNat.{u} k) A s) := by rfl

@[simp, grind =] theorem mem_bddSeq_iff {n : ℕ} {A s : ZFSet.{u}} :
    s ∈ bddSeq n A ↔ ∃ k ≤ n, IsFunc (zfOfNat.{u} k) A s := by
  rw [bddSeq_def, mem_sep, mem_seq_iff, and_iff_right_iff_imp]
  exact fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩

theorem bddSeq_subset_seq (n : ℕ) (A : ZFSet.{u}) : bddSeq n A ⊆ seq A := sep_subset

theorem bddSeq_mono {m n : ℕ} (h : m ≤ n) (A : ZFSet.{u}) : bddSeq m A ⊆ bddSeq n A :=
  fun _ hs ↦ let ⟨k, hk, hf⟩ := mem_bddSeq_iff.mp hs; mem_bddSeq_iff.mpr ⟨k, hk.trans h, hf⟩

@[simp] theorem bddSeq_zero (A : ZFSet.{u}) : bddSeq 0 A = {∅} := by
  ext s
  simp only [mem_bddSeq_iff, Nat.le_zero, exists_eq_left, ← mem_seqOfLen_iff, seqOfLen_zero,
    mem_singleton]

/-- The set $\mathrm{seq}^{1\text{-}1}(A)$ of all injective finite sequences of elements in `A`. -/
noncomputable def injSeq (A : ZFSet.{u}) : ZFSet.{u} :=
  (seq A).sep fun s ↦ ∃ k : ℕ, IsZFInjection (zfOfNat.{u} k) A s

theorem injSeq_def (A : ZFSet.{u}) :
    injSeq A = (seq A).sep (fun s ↦ ∃ k : ℕ, IsZFInjection (zfOfNat.{u} k) A s) := by rfl

@[simp, grind =] theorem mem_injSeq_iff {A s : ZFSet.{u}} :
    s ∈ injSeq A ↔ ∃ k : ℕ, IsZFInjection (zfOfNat.{u} k) A s := by
  rw [injSeq_def, mem_sep, mem_seq_iff, and_iff_right_iff_imp]
  exact fun ⟨k, hk⟩ ↦ ⟨k, (isZFInjection_iff.mp hk).1⟩

theorem injSeq_subset_seq (A : ZFSet.{u}) : injSeq A ⊆ seq A := sep_subset

@[simp] theorem injSeq_empty : injSeq (∅ : ZFSet.{u}) = {∅} := by
  ext s
  rw [mem_injSeq_iff, mem_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨0, isZFInjection_empty ∅⟩⟩
  have hk0 : k = 0 := zfOfNat_eq_empty_iff.mp (cardLE_empty_iff.mp ⟨s, hk⟩)
  subst hk0
  exact mem_singleton.mp (seqOfLen_zero ∅ ▸ mem_seqOfLen_iff.mpr (isZFInjection_iff.mp hk).1)

/-- The range set $\underline{a} = \{y \mid \exists x,\, \langle x, y\rangle \in a\}$ of a
sequence graph `a`. -/
def seqRange (a : ZFSet.{u}) : ZFSet.{u} := (sUnion (sUnion a)).sep fun y ↦ ∃ x, pair x y ∈ a

theorem seqRange_def (a : ZFSet.{u}) :
    seqRange a = (sUnion (sUnion a)).sep (fun y ↦ ∃ x, pair x y ∈ a) := by rfl

@[simp, grind =] theorem mem_seqRange_iff {a y : ZFSet.{u}} :
    y ∈ seqRange a ↔ ∃ x, pair x y ∈ a := by
  rw [seqRange_def, mem_sep, and_iff_right_iff_imp]
  rintro ⟨x, hxy⟩
  exact mem_sUnion.mpr ⟨{x, y},
    mem_sUnion.mpr ⟨pair x y, hxy, mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩,
    mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩

@[simp] theorem seqRange_empty : seqRange (∅ : ZFSet.{u}) = ∅ := by ext; simp

theorem seqRange_subset_of_isFunc {X A a : ZFSet.{u}} (ha : IsFunc X A a) : seqRange a ⊆ A :=
  fun _ hy ↦ let ⟨_, hxy⟩ := mem_seqRange_iff.mp hy; (pair_mem_prod.mp (ha.1 hxy)).2

theorem seqRange_subset_of_mem_seq {A a : ZFSet.{u}} (ha : a ∈ seq A) : seqRange a ⊆ A :=
  let ⟨_, hf⟩ := mem_seq_iff.mp ha; seqRange_subset_of_isFunc hf

/-- `IsSetPartition A π` asserts that `π` is a set-theoretic partition of `A`. -/
def IsSetPartition (A π : ZFSet.{u}) : Prop :=
  (∀ P ∈ π, P ≠ ∅ ∧ P ⊆ A) ∧ sUnion π = A ∧
    ∀ P₁ ∈ π, ∀ P₂ ∈ π, ∀ x, x ∈ P₁ → x ∈ P₂ → P₁ = P₂

theorem isSetPartition_def (A π : ZFSet.{u}) :
    IsSetPartition A π = ((∀ P ∈ π, P ≠ ∅ ∧ P ⊆ A) ∧ sUnion π = A ∧
      ∀ P₁ ∈ π, ∀ P₂ ∈ π, ∀ x, x ∈ P₁ → x ∈ P₂ → P₁ = P₂) := by rfl

@[grind =] theorem isSetPartition_iff {A π : ZFSet.{u}} :
    IsSetPartition A π ↔ (∀ P ∈ π, P ≠ ∅ ∧ P ⊆ A) ∧ sUnion π = A ∧
      ∀ P₁ ∈ π, ∀ P₂ ∈ π, ∀ x, x ∈ P₁ → x ∈ P₂ → P₁ = P₂ := Iff.rfl

theorem IsSetPartition.ne_empty {A π P : ZFSet.{u}} (h : IsSetPartition A π) (hP : P ∈ π) :
    P ≠ ∅ := (h.1 P hP).1

theorem IsSetPartition.subset {A π P : ZFSet.{u}} (h : IsSetPartition A π) (hP : P ∈ π) :
    P ⊆ A := (h.1 P hP).2

theorem IsSetPartition.sUnion_eq {A π : ZFSet.{u}} (h : IsSetPartition A π) : sUnion π = A :=
  h.2.1

theorem IsSetPartition.eq_of_mem {A π P₁ P₂ x : ZFSet.{u}} (h : IsSetPartition A π)
    (h₁ : P₁ ∈ π) (h₂ : P₂ ∈ π) (hx₁ : x ∈ P₁) (hx₂ : x ∈ P₂) : P₁ = P₂ :=
  h.2.2 P₁ h₁ P₂ h₂ x hx₁ hx₂

theorem IsSetPartition.exists_mem {A π a : ZFSet.{u}} (h : IsSetPartition A π) (ha : a ∈ A) :
    ∃ P ∈ π, a ∈ P := mem_sUnion.mp (h.sUnion_eq.symm ▸ ha)

theorem IsSetPartition.subset_powerset {A π : ZFSet.{u}} (h : IsSetPartition A π) :
    π ⊆ A.powerset := fun _ hP ↦ mem_powerset.mpr (h.subset hP)

@[simp] theorem isSetPartition_empty_iff {π : ZFSet.{u}} : IsSetPartition ∅ π ↔ π = ∅ :=
  ⟨fun h ↦ (eq_empty π).mpr fun P hP ↦ h.ne_empty hP (subset_antisymm (h.subset hP)
    (empty_subset P)), fun h ↦ by subst h; exact ⟨fun _ hP ↦ (notMem_empty _ hP).elim, sUnion_empty,
      fun _ hP ↦ (notMem_empty _ hP).elim⟩⟩

/-- The unique block $[a]_\pi = \bigcup \{P \in \pi \mid a \in P\}$ of `π` containing `a`. -/
def partBlock (π a : ZFSet.{u}) : ZFSet.{u} := sUnion (π.sep fun P ↦ a ∈ P)

theorem partBlock_def (π a : ZFSet.{u}) :
    partBlock π a = sUnion (π.sep fun P ↦ a ∈ P) := by rfl

@[simp, grind =] theorem mem_partBlock_iff {π a x : ZFSet.{u}} :
    x ∈ partBlock π a ↔ ∃ P ∈ π, a ∈ P ∧ x ∈ P := by
  rw [partBlock_def, mem_sUnion]
  simp only [mem_sep]
  exact ⟨fun ⟨P, ⟨hP, ha⟩, hx⟩ ↦ ⟨P, hP, ha, hx⟩, fun ⟨P, hP, ha, hx⟩ ↦ ⟨P, ⟨hP, ha⟩, hx⟩⟩

theorem IsSetPartition.partBlock_eq_of_mem {A π P a : ZFSet.{u}} (h : IsSetPartition A π)
    (hP : P ∈ π) (ha : a ∈ P) : partBlock π a = P := by
  ext x
  rw [mem_partBlock_iff]
  exact ⟨fun ⟨Q, hQ, haQ, hxQ⟩ ↦ h.eq_of_mem hQ hP haQ ha ▸ hxQ, fun hx ↦ ⟨P, hP, ha, hx⟩⟩

theorem IsSetPartition.partBlock_mem {A π a : ZFSet.{u}} (h : IsSetPartition A π) (ha : a ∈ A) :
    partBlock π a ∈ π :=
  let ⟨_, hP, haP⟩ := h.exists_mem ha; h.partBlock_eq_of_mem hP haP ▸ hP

theorem IsSetPartition.mem_partBlock {A π a : ZFSet.{u}} (h : IsSetPartition A π) (ha : a ∈ A) :
    a ∈ partBlock π a :=
  let ⟨_, hP, haP⟩ := h.exists_mem ha; mem_partBlock_iff.mpr ⟨_, hP, haP, haP⟩

theorem IsSetPartition.partBlock_eq_iff {A π a b : ZFSet.{u}} (h : IsSetPartition A π)
    (ha : a ∈ A) (hb : b ∈ A) : partBlock π a = partBlock π b ↔ a ∈ partBlock π b :=
  ⟨fun hEq ↦ hEq ▸ h.mem_partBlock ha, fun hab ↦ h.partBlock_eq_of_mem (h.partBlock_mem hb) hab⟩

theorem IsSetPartition.partBlock_eq_empty_of_notMem {A π a : ZFSet.{u}} (h : IsSetPartition A π)
    (ha : a ∉ A) : partBlock π a = ∅ :=
  (eq_empty _).mpr fun _ hx ↦ let ⟨_, hP, haP, _⟩ := mem_partBlock_iff.mp hx; ha (h.subset hP haP)

/-- The set $\mathrm{Part}(A)$ of all partitions of `A`. -/
def partSet (A : ZFSet.{u}) : ZFSet.{u} := A.powerset.powerset.sep (IsSetPartition A)

theorem partSet_def (A : ZFSet.{u}) :
    partSet A = A.powerset.powerset.sep (IsSetPartition A) := by rfl

@[simp, grind =] theorem mem_partSet_iff {A π : ZFSet.{u}} :
    π ∈ partSet A ↔ IsSetPartition A π := by
  rw [partSet_def, mem_sep, mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.subset_powerset

@[simp] theorem partSet_empty : partSet (∅ : ZFSet.{u}) = {∅} := by ext; simp

/-- The set $\mathrm{Part}_{\mathrm{fin}}(A)$ of all partitions of `A` whose members are finite. -/
def partFinSet (A : ZFSet.{u}) : ZFSet.{u} := (partSet A).sep fun π ↦ ∀ P ∈ π, IsFiniteSet P

theorem partFinSet_def (A : ZFSet.{u}) :
    partFinSet A = (partSet A).sep (fun π ↦ ∀ P ∈ π, IsFiniteSet P) := by rfl

@[simp, grind =] theorem mem_partFinSet_iff {A π : ZFSet.{u}} :
    π ∈ partFinSet A ↔ IsSetPartition A π ∧ ∀ P ∈ π, IsFiniteSet P := by
  rw [partFinSet_def, mem_sep, mem_partSet_iff]

theorem partFinSet_subset_partSet (A : ZFSet.{u}) : partFinSet A ⊆ partSet A := sep_subset

@[simp] theorem partFinSet_empty : partFinSet (∅ : ZFSet.{u}) = {∅} := by
  ext π
  simp only [mem_partFinSet_iff, isSetPartition_empty_iff, mem_singleton, and_iff_left_iff_imp]
  rintro rfl _ hP
  exact (notMem_empty _ hP).elim

section BijectionTransport

/-- Construct `CardEq S T` from mutually inverse maps `F : S → T` and `G : T → S`. -/
theorem cardEq_of_invOn {S T : ZFSet.{u}} (F G : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ S, F x ∈ T) (hG : ∀ y ∈ T, G y ∈ S)
    (hGF : ∀ x ∈ S, G (F x) = x) (hFG : ∀ y ∈ T, F (G y) = y) : CardEq S T := by
  refine ⟨(prod S T).sep fun p ↦ ∃ x ∈ S, p = pair x (F x),
    isZFBijection_iff.mpr ⟨⟨sep_subset, fun x hx ↦
      ⟨F x, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, hF x hx⟩, x, hx, rfl⟩, fun y hy ↦ ?_⟩⟩,
      fun x₁ hx₁ x₂ hx₂ y hp₁ hp₂ ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨_, _, _, hEq⟩ := mem_sep.mp hy
    exact (pair_injective hEq).2.trans (congrArg F (pair_injective hEq).1.symm)
  · obtain ⟨_, _, _, e₁⟩ := mem_sep.mp hp₁
    obtain ⟨_, _, _, e₂⟩ := mem_sep.mp hp₂
    have h1 : y = F x₁ := (pair_injective e₁).2.trans (congrArg F (pair_injective e₁).1.symm)
    have h2 : y = F x₂ := (pair_injective e₂).2.trans (congrArg F (pair_injective e₂).1.symm)
    exact (hGF x₁ hx₁).symm.trans ((congrArg G (h1.symm.trans h2)).trans (hGF x₂ hx₂))
  · refine ⟨G y, hG y hy, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hG y hy, hy⟩, G y, hG y hy, ?_⟩⟩
    rw [hFG y hy]

/-- Construct `CardLE S T` from a map `F : S → T` that is injective on `S`. -/
theorem cardLE_of_injOn {S T : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u})
    (hF : ∀ x ∈ S, F x ∈ T)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, F x₁ = F x₂ → x₁ = x₂) : CardLE S T := by
  refine ⟨(prod S T).sep fun p ↦ ∃ x ∈ S, p = pair x (F x),
    isZFInjection_iff.mpr ⟨⟨sep_subset, fun x hx ↦
      ⟨F x, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, hF x hx⟩, x, hx, rfl⟩, fun y hy ↦ ?_⟩⟩,
      fun x₁ hx₁ x₂ hx₂ y hp₁ hp₂ ↦ ?_⟩⟩
  · obtain ⟨_, _, _, hEq⟩ := mem_sep.mp hy
    exact (pair_injective hEq).2.trans (congrArg F (pair_injective hEq).1.symm)
  · obtain ⟨_, _, _, e₁⟩ := mem_sep.mp hp₁
    obtain ⟨_, _, _, e₂⟩ := mem_sep.mp hp₂
    have h1 : y = F x₁ := (pair_injective e₁).2.trans (congrArg F (pair_injective e₁).1.symm)
    have h2 : y = F x₂ := (pair_injective e₂).2.trans (congrArg F (pair_injective e₂).1.symm)
    exact hinj x₁ hx₁ x₂ hx₂ (h1.symm.trans h2)

/-- Membership characterization of the relation composition `zfComp A C f g`. -/
theorem pair_mem_zfComp_iff {A C f g a c : ZFSet.{u}} :
    pair a c ∈ zfComp A C f g ↔ a ∈ A ∧ c ∈ C ∧ ∃ b, pair a b ∈ f ∧ pair b c ∈ g := by
  rw [zfComp_def, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨a', b, c', hEq, h1, h2⟩ ↦ ?_, fun ⟨b, h1, h2⟩ ↦ ⟨a, b, c, rfl, h1, h2⟩⟩
  rw [← (pair_injective hEq).1] at h1
  rw [← (pair_injective hEq).2] at h2
  exact ⟨b, h1, h2⟩

/-- Membership characterization of the converse graph `zfInv B A f`. -/
theorem pair_mem_zfInv_iff {B A f b a : ZFSet.{u}} :
    pair b a ∈ zfInv B A f ↔ b ∈ B ∧ a ∈ A ∧ pair a b ∈ f := by
  rw [zfInv_def, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨b', a', hEq, hab⟩ ↦ ?_, fun hab ↦ ⟨b, a, rfl, hab⟩⟩
  rwa [← (pair_injective hEq).1, ← (pair_injective hEq).2] at hab

/-- Involution of graph inversion on relations contained in `prod A B`. -/
theorem zfInv_zfInv {A B f : ZFSet.{u}} (hf : f ⊆ prod A B) :
    zfInv A B (zfInv B A f) = f := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hpf ↦ ?_⟩
  · rw [zfInv_def, mem_sep] at hp
    obtain ⟨_, a, b, rfl, hinv⟩ := hp
    exact (pair_mem_zfInv_iff.mp hinv).2.2
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (hf hpf)
    exact pair_mem_zfInv_iff.mpr ⟨ha, hb, pair_mem_zfInv_iff.mpr ⟨hb, ha, hpf⟩⟩

private lemma cardEq_of_bijection_op (K : ZFSet.{u} → ZFSet.{u})
    (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (hmap : ∀ {U V g}, IsZFBijection U V g → ∀ x ∈ K U, op V g x ∈ K V)
    (hcan : ∀ {U V g}, IsZFBijection U V g → ∀ x ∈ K U, op U (zfInv V U g) (op V g x) = x)
    {A B : ZFSet.{u}} (h : CardEq A B) : CardEq (K A) (K B) := by
  obtain ⟨f, hf⟩ := h
  exact cardEq_of_invOn (op B f) (op A (zfInv B A f)) (hmap hf) (hmap (zfInv_isZFBijection hf))
    (hcan hf) fun y hy ↦ by
      have h1 := hcan (zfInv_isZFBijection hf) y hy
      rwa [zfInv_zfInv (isZFBijection_iff.mp hf).1.1] at h1

/-- Image of a set `S` under a Kuratowski-pair graph `f` inside codomain `B`. -/
def zfImg (B f S : ZFSet.{u}) : ZFSet.{u} := B.sep fun b ↦ ∃ a ∈ S, pair a b ∈ f

theorem zfImg_def (B f S : ZFSet.{u}) :
    zfImg B f S = B.sep (fun b ↦ ∃ a ∈ S, pair a b ∈ f) := by rfl

@[simp, grind =] theorem mem_zfImg_iff {B f S b : ZFSet.{u}} :
    b ∈ zfImg B f S ↔ b ∈ B ∧ ∃ a ∈ S, pair a b ∈ f := by
  rw [zfImg_def, mem_sep]

theorem zfImg_subset {B f S : ZFSet.{u}} : zfImg B f S ⊆ B := by
  rw [zfImg_def]
  exact sep_subset

/-- Applying the inverse bijection image to `zfImg B f S` recovers `S ⊆ A`. -/
theorem zfImg_zfInv {A B f S : ZFSet.{u}} (hf : IsZFBijection A B f) (hS : S ⊆ A) :
    zfImg A (zfInv B A f) (zfImg B f S) = S := by
  obtain ⟨hfunc, hinj, _⟩ := isZFBijection_iff.mp hf
  ext a
  simp only [mem_zfImg_iff, pair_mem_zfInv_iff]
  refine ⟨fun ⟨haA, b, ⟨_, a', ha'S, ha'b⟩, _, _, hab⟩ ↦
    hinj a haA a' (hS ha'S) b hab ha'b ▸ ha'S, fun haS ↦ ?_⟩
  obtain ⟨b, hab, _⟩ := hfunc.2 a (hS haS)
  have hbB := (pair_mem_prod.mp (hfunc.1 hab)).2
  exact ⟨hS haS, b, ⟨hbB, a, haS, hab⟩, hbB, hS haS, hab⟩

/-- A set-theoretic bijection `IsZFBijection A B f` restricts to `CardEq S (zfImg B f S)`. -/
theorem zfImg_cardEq {A B f S : ZFSet.{u}} (hf : IsZFBijection A B f) (hS : S ⊆ A) :
    CardEq S (zfImg B f S) := by
  obtain ⟨hfunc, hinj, _⟩ := isZFBijection_iff.mp hf
  refine ⟨f.sep fun p ↦ p ∈ prod S (zfImg B f S),
    isZFBijection_iff.mpr ⟨⟨fun _ hp ↦ (mem_sep.mp hp).2, fun a haS ↦ ?_⟩,
      fun a₁ ha₁ a₂ ha₂ b hp₁ hp₂ ↦
        hinj a₁ (hS ha₁) a₂ (hS ha₂) b (mem_sep.mp hp₁).1 (mem_sep.mp hp₂).1,
      fun b hb ↦ ?_⟩⟩
  · obtain ⟨b, hab, hb_uniq⟩ := hfunc.2 a (hS haS)
    have hbImg := mem_zfImg_iff.mpr ⟨(pair_mem_prod.mp (hfunc.1 hab)).2, a, haS, hab⟩
    exact ⟨b, mem_sep.mpr ⟨hab, pair_mem_prod.mpr ⟨haS, hbImg⟩⟩,
      fun b' hb' ↦ hb_uniq b' (mem_sep.mp hb').1⟩
  · obtain ⟨_, a, haS, hab⟩ := mem_zfImg_iff.mp hb
    exact ⟨a, haS, mem_sep.mpr ⟨hab, pair_mem_prod.mpr ⟨haS, hb⟩⟩⟩

/-- Graph composition `zfComp X B s f` of two total functions is a total function. -/
theorem zfComp_isFunc {X A B s f : ZFSet.{u}} (hs : IsFunc X A s) (hf : IsFunc A B f) :
    IsFunc X B (zfComp X B s f) := by
  refine ⟨fun _ hp ↦ by rw [zfComp_def] at hp; exact (mem_sep.mp hp).1, fun x hx ↦ ?_⟩
  obtain ⟨a, hxa, ha_uniq⟩ := hs.2 x hx
  have haA := (pair_mem_prod.mp (hs.1 hxa)).2
  obtain ⟨b, hab, hb_uniq⟩ := hf.2 a haA
  have hbB := (pair_mem_prod.mp (hf.1 hab)).2
  refine ⟨b, pair_mem_zfComp_iff.mpr ⟨hx, hbB, a, hxa, hab⟩, fun b' hb' ↦ ?_⟩
  obtain ⟨_, _, a', hxa', ha'b'⟩ := pair_mem_zfComp_iff.mp hb'
  exact hb_uniq b' (ha_uniq a' hxa' ▸ ha'b')

/-- Composing a function `s : X → A` with a bijection `f : A ↔ B` and its inverse recovers `s`. -/
theorem zfComp_zfInv_cancel {X A B f s : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hs : IsFunc X A s) :
    zfComp X A (zfComp X B s f) (zfInv B A f) = s := by
  obtain ⟨hfunc, hinj, _⟩ := isZFBijection_iff.mp hf
  have hsub : zfComp X A (zfComp X B s f) (zfInv B A f) ⊆ prod X A := by
    intro _ hp; rw [zfComp_def] at hp; exact (mem_sep.mp hp).1
  ext p
  refine ⟨fun hp ↦ ?_, fun hps ↦ ?_⟩
  · obtain ⟨x, _, a', ha'A, rfl⟩ := mem_prod.mp (hsub hp)
    obtain ⟨_, _, b, hcomp, hinv⟩ := pair_mem_zfComp_iff.mp hp
    obtain ⟨_, _, a, hxs, hab⟩ := pair_mem_zfComp_iff.mp hcomp
    exact hinj a' ha'A a (pair_mem_prod.mp (hs.1 hxs)).2 b
      (pair_mem_zfInv_iff.mp hinv).2.2 hab ▸ hxs
  · obtain ⟨x, hxX, a, haA, rfl⟩ := mem_prod.mp (hs.1 hps)
    obtain ⟨b, hab, _⟩ := hfunc.2 a haA
    have hbB := (pair_mem_prod.mp (hfunc.1 hab)).2
    exact pair_mem_zfComp_iff.mpr ⟨hxX, haA, b,
      pair_mem_zfComp_iff.mpr ⟨hxX, hbB, a, hps, hab⟩, pair_mem_zfInv_iff.mpr ⟨hbB, haA, hab⟩⟩

private def pushSeq (B f s : ZFSet.{u}) : ZFSet.{u} :=
  (prod omega B).sep fun p ↦ ∃ x ∈ omega, ∃ a b, p = pair x b ∧ pair x a ∈ s ∧ pair a b ∈ f

private lemma pushSeq_eq_zfComp {n : ℕ} {A B f s : ZFSet.{u}}
    (hs : IsFunc (zfOfNat.{u} n) A s) :
    pushSeq B f s = zfComp (zfOfNat.{u} n) B s f := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨hpProd, x, _, a, b, rfl, hxs, hab⟩ := mem_sep.mp hp
    exact pair_mem_zfComp_iff.mpr
      ⟨(pair_mem_prod.mp (hs.1 hxs)).1, (pair_mem_prod.mp hpProd).2, a, hxs, hab⟩
  · rw [zfComp_def] at hp
    obtain ⟨x, hxn, b, hbB, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
    rw [← zfComp_def] at hp
    obtain ⟨_, _, a, hxs, hab⟩ := pair_mem_zfComp_iff.mp hp
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨zfOfNat_subset_omega n hxn, hbB⟩,
      x, zfOfNat_subset_omega n hxn, a, b, rfl, hxs, hab⟩

private lemma pushSeq_isFunc {k : ℕ} {A B f s : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hs : IsFunc (zfOfNat.{u} k) A s) :
    IsFunc (zfOfNat.{u} k) B (pushSeq B f s) := by
  rw [pushSeq_eq_zfComp hs]
  exact zfComp_isFunc hs (isZFBijection_iff.mp hf).1

private lemma pushSeq_cancel {k : ℕ} {A B f s : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hs : IsFunc (zfOfNat.{u} k) A s) :
    pushSeq A (zfInv B A f) (pushSeq B f s) = s := by
  rw [pushSeq_eq_zfComp (pushSeq_isFunc hf hs), pushSeq_eq_zfComp hs]
  exact zfComp_zfInv_cancel hf hs

/-- Equinumerosity `CardEq A B` transports `singletons A` to `singletons B`. -/
theorem CardEq.singletons {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (singletons A) (singletons B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.singletons zfImg
    (fun hg s hs ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_singletons_iff.mp hs
      obtain ⟨y, hxy, hy_uniq⟩ := (isZFBijection_iff.mp hg).1.2 x hx
      have hyV := (pair_mem_prod.mp ((isZFBijection_iff.mp hg).1.1 hxy)).2
      refine mem_singletons_iff.mpr ⟨y, hyV, ext fun z ↦ ?_⟩
      simp only [mem_zfImg_iff, mem_singleton]
      exact ⟨fun ⟨_, _, hx', hx'z⟩ ↦ hy_uniq z (hx' ▸ hx'z), fun hz ↦ ⟨hz ▸ hyV, x, rfl, hz ▸ hxy⟩⟩)
    (fun hg _ hs ↦ zfImg_zfInv hg
      (mem_powerset.mp (by rw [singletons_def] at hs; exact (mem_sep.mp hs).1))) h

/-- Equinumerosity `CardEq A B` transports `finSubsets A` to `finSubsets B`. -/
theorem CardEq.finSubsets {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (finSubsets A) (finSubsets B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.finSubsets zfImg
    (fun hg _ hs ↦ let ⟨hsU, hfin⟩ := mem_finSubsets_iff.mp hs
      mem_finSubsets_iff.mpr ⟨zfImg_subset, (zfImg_cardEq hg hsU).isFiniteSet_iff.mp hfin⟩)
    (fun hg _ hs ↦ zfImg_zfInv hg (mem_finSubsets_iff.mp hs).1) h

/-- Equinumerosity `CardEq A B` transports `seqOfLen n A` to `seqOfLen n B`. -/
theorem CardEq.seqOfLen (n : ℕ) {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (seqOfLen n A) (seqOfLen n B) :=
  cardEq_of_bijection_op (Papers.arxiv_2312_01333.seqOfLen n) pushSeq
    (fun hg _ hs ↦ mem_seqOfLen_iff.mpr (pushSeq_isFunc hg (mem_seqOfLen_iff.mp hs)))
    (fun hg _ hs ↦ pushSeq_cancel hg (mem_seqOfLen_iff.mp hs)) h

/-- Equinumerosity `CardEq A B` transports `seq A` to `seq B`. -/
theorem CardEq.seq {A B : ZFSet.{u}} (h : CardEq A B) : CardEq (seq A) (seq B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.seq pushSeq
    (fun hg _ hs ↦ let ⟨k, hk⟩ := mem_seq_iff.mp hs; mem_seq_iff.mpr ⟨k, pushSeq_isFunc hg hk⟩)
    (fun hg _ hs ↦ let ⟨_, hk⟩ := mem_seq_iff.mp hs; pushSeq_cancel hg hk) h

/-- Equinumerosity `CardEq A B` transports `bddSeq n A` to `bddSeq n B`. -/
theorem CardEq.bddSeq (n : ℕ) {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (bddSeq n A) (bddSeq n B) :=
  cardEq_of_bijection_op (Papers.arxiv_2312_01333.bddSeq n) pushSeq
    (fun hg _ hs ↦ let ⟨k, hkn, hk⟩ := mem_bddSeq_iff.mp hs
      mem_bddSeq_iff.mpr ⟨k, hkn, pushSeq_isFunc hg hk⟩)
    (fun hg _ hs ↦ let ⟨_, _, hk⟩ := mem_bddSeq_iff.mp hs; pushSeq_cancel hg hk) h

/-- Equinumerosity `CardEq A B` transports `injSeq A` to `injSeq B`. -/
theorem CardEq.injSeq {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (injSeq A) (injSeq B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.injSeq pushSeq
    (fun hg _ hs ↦ by
      obtain ⟨k, hk⟩ := mem_injSeq_iff.mp hs
      refine mem_injSeq_iff.mpr ⟨k, ?_⟩
      rw [pushSeq_eq_zfComp (isZFInjection_iff.mp hk).1]
      exact zfComp_isZFInjection hk hg.isZFInjection)
    (fun hg _ hs ↦ let ⟨_, hk⟩ := mem_injSeq_iff.mp hs
      pushSeq_cancel hg (isZFInjection_iff.mp hk).1) h

private def zfImgFamily (B f π : ZFSet.{u}) : ZFSet.{u} :=
  B.powerset.sep fun Q ↦ ∃ P ∈ π, Q = zfImg B f P

private lemma zfImgFamily_isSetPartition {A B f π : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hπ : IsSetPartition A π) :
    IsSetPartition B (zfImgFamily B f π) := by
  obtain ⟨hfunc, hinj, hsurj⟩ := isZFBijection_iff.mp hf
  refine ⟨fun Q hQ ↦ ?_, ext fun b ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ b hb₁ hb₂ ↦ ?_⟩
  · obtain ⟨_, P, hP, rfl⟩ := mem_sep.mp hQ
    refine ⟨fun h0 ↦ ?_, zfImg_subset⟩
    rcases eq_empty_or_nonempty P with rfl | ⟨a, haP⟩
    · exact hπ.ne_empty hP rfl
    · obtain ⟨b, hab, _⟩ := hfunc.2 a (hπ.subset hP haP)
      exact notMem_empty b
        (h0 ▸ mem_zfImg_iff.mpr ⟨(pair_mem_prod.mp (hfunc.1 hab)).2, a, haP, hab⟩)
  · rw [mem_sUnion]
    refine ⟨fun ⟨Q, hQ, hbQ⟩ ↦ mem_powerset.mp (mem_sep.mp hQ).1 hbQ, fun hbB ↦ ?_⟩
    obtain ⟨a, haA, hab⟩ := hsurj b hbB
    obtain ⟨P, hP, haP⟩ := hπ.exists_mem haA
    exact ⟨zfImg B f P, mem_sep.mpr ⟨mem_powerset.mpr zfImg_subset, P, hP, rfl⟩,
      mem_zfImg_iff.mpr ⟨hbB, a, haP, hab⟩⟩
  · obtain ⟨_, P₁, hP₁, rfl⟩ := mem_sep.mp hQ₁
    obtain ⟨_, P₂, hP₂, rfl⟩ := mem_sep.mp hQ₂
    obtain ⟨_, a₁, ha₁P, ha₁b⟩ := mem_zfImg_iff.mp hb₁
    obtain ⟨_, a₂, ha₂P, ha₂b⟩ := mem_zfImg_iff.mp hb₂
    rw [hπ.eq_of_mem hP₁ hP₂ ha₁P
      (hinj a₁ (hπ.subset hP₁ ha₁P) a₂ (hπ.subset hP₂ ha₂P) b ha₁b ha₂b ▸ ha₂P)]

private lemma zfImgFamily_zfInv {A B f π : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hπ : π ⊆ A.powerset) :
    zfImgFamily A (zfInv B A f) (zfImgFamily B f π) = π := by
  ext P
  simp only [zfImgFamily, mem_sep, mem_powerset]
  refine ⟨fun ⟨_, Q, ⟨_, P', hP', hQP⟩, hPQ⟩ ↦ ?_, fun hP ↦ ⟨mem_powerset.mp (hπ hP),
    zfImg B f P, ⟨zfImg_subset, P, hP, rfl⟩,
    (zfImg_zfInv hf (mem_powerset.mp (hπ hP))).symm⟩⟩
  rw [hPQ, hQP, zfImg_zfInv hf (mem_powerset.mp (hπ hP'))]
  exact hP'

/-- Equinumerosity `CardEq A B` transports `partSet A` to `partSet B`. -/
theorem CardEq.partSet {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (partSet A) (partSet B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.partSet zfImgFamily
    (fun hg _ hπ ↦ mem_partSet_iff.mpr (zfImgFamily_isSetPartition hg (mem_partSet_iff.mp hπ)))
    (fun hg _ hπ ↦ zfImgFamily_zfInv hg (mem_partSet_iff.mp hπ).subset_powerset) h

/-- Equinumerosity `CardEq A B` transports `partFinSet A` to `partFinSet B`. -/
theorem CardEq.partFinSet {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq (partFinSet A) (partFinSet B) :=
  cardEq_of_bijection_op Papers.arxiv_2312_01333.partFinSet zfImgFamily
    (fun hg _ hπ ↦ by
      obtain ⟨hpart, hfin⟩ := mem_partFinSet_iff.mp hπ
      refine mem_partFinSet_iff.mpr ⟨zfImgFamily_isSetPartition hg hpart, fun Q hQ ↦ ?_⟩
      obtain ⟨_, P, hP, rfl⟩ := mem_sep.mp hQ
      exact (zfImg_cardEq hg (hpart.subset hP)).isFiniteSet_iff.mp (hfin P hP))
    (fun hg _ hπ ↦ zfImgFamily_zfInv hg (mem_partFinSet_iff.mp hπ).1.subset_powerset) h

end BijectionTransport

/-! ### 4. Finite-Ordinal Bridges and Set-Theoretic Strict Inequalities on Finite Sets -/

/-- Canonical equivalence between the elements of `zfOfNat n` and `Fin n`. -/
noncomputable def zfOfNatEquivFin (n : ℕ) : {x : ZFSet.{u} // x ∈ zfOfNat.{u} n} ≃ Fin n :=
  (Equiv.ofBijective
    (fun i : Fin n ↦ (⟨zfOfNat.{u} i.1, zfOfNat_mem_zfOfNat_iff.mpr i.2⟩ :
      {x : ZFSet.{u} // x ∈ zfOfNat.{u} n}))
    ⟨fun _ _ h ↦ Fin.ext (zfOfNat_inj.mp (congrArg Subtype.val h)),
      fun ⟨_, hx⟩ ↦ let ⟨k, hk, hEq⟩ := mem_zfOfNat_iff.mp hx; ⟨⟨k, hk⟩, Subtype.ext hEq⟩⟩).symm

@[simp] theorem zfOfNatEquivFin_apply {n k : ℕ} {h : zfOfNat.{u} k ∈ zfOfNat.{u} n} :
    zfOfNatEquivFin n ⟨zfOfNat k, h⟩ = ⟨k, zfOfNat_mem_zfOfNat_iff.mp h⟩ :=
  (zfOfNatEquivFin n).eq_symm_apply.mp rfl

@[simp] theorem zfOfNatEquivFin_symm_apply {n : ℕ} (i : Fin n) :
    ((zfOfNatEquivFin.{u} n).symm i).1 = zfOfNat.{u} i.1 := by rfl

@[simp] theorem zfOfNat_zfOfNatEquivFin {n : ℕ} (x : {x : ZFSet.{u} // x ∈ zfOfNat.{u} n}) :
    zfOfNat.{u} (zfOfNatEquivFin n x).1 = x.1 :=
  congrArg Subtype.val ((zfOfNatEquivFin n).symm_apply_apply x)

theorem IsZFInjection.exists_pair_mem {A B f : ZFSet.{u}} (hf : IsZFInjection A B f)
    (x : {x : ZFSet.{u} // x ∈ A}) : ∃ y : {y : ZFSet.{u} // y ∈ B}, pair x.1 y.1 ∈ f :=
  let ⟨y, hp, _⟩ := (isZFInjection_iff.mp hf).1.2 x.1 x.2
  ⟨⟨y, (pair_mem_prod.mp ((isZFInjection_iff.mp hf).1.1 hp)).2⟩, hp⟩

/-- Every set-theoretic injection `IsZFInjection A B f` induces `{x // x ∈ A} ↪ {y // y ∈ B}`. -/
noncomputable def IsZFInjection.coeEmbedding {A B f : ZFSet.{u}} (hf : IsZFInjection A B f) :
    {x : ZFSet.{u} // x ∈ A} ↪ {y : ZFSet.{u} // y ∈ B} :=
  ⟨fun x ↦ Classical.choose (IsZFInjection.exists_pair_mem hf x), fun x₁ x₂ hEq ↦ Subtype.ext <|
    (isZFInjection_iff.mp hf).2 x₁.1 x₁.2 x₂.1 x₂.2
      (Classical.choose (IsZFInjection.exists_pair_mem hf x₁)).1
      (Classical.choose_spec (IsZFInjection.exists_pair_mem hf x₁))
      (congrArg Subtype.val hEq ▸ Classical.choose_spec (IsZFInjection.exists_pair_mem hf x₂))⟩

theorem IsZFInjection.pair_coeEmbedding_mem {A B f : ZFSet.{u}} (hf : IsZFInjection A B f)
    (x : {x : ZFSet.{u} // x ∈ A}) : pair x.1 (IsZFInjection.coeEmbedding hf x).1 ∈ f :=
  Classical.choose_spec (IsZFInjection.exists_pair_mem hf x)

theorem IsZFInjection.coeEmbedding_val_eq_of_pair_mem {A B f : ZFSet.{u}}
    (hf : IsZFInjection A B f) {x : {x : ZFSet.{u} // x ∈ A}} {y : ZFSet.{u}}
    (hxy : pair x.1 y ∈ f) : (IsZFInjection.coeEmbedding hf x).1 = y :=
  ((isZFInjection_iff.mp hf).1.2 x.1 x.2).unique (IsZFInjection.pair_coeEmbedding_mem hf x) hxy

/-- Every type-level injection `{x // x ∈ A} ↪ {y // y ∈ B}` induces `CardLE A B`. -/
theorem cardLE_of_coe_embedding {A B : ZFSet.{u}}
    (e : {x : ZFSet.{u} // x ∈ A} ↪ {y : ZFSet.{u} // y ∈ B}) : CardLE A B := by
  classical
  refine cardLE_of_injOn (fun x ↦ if hx : x ∈ A then (e ⟨x, hx⟩).1 else ∅)
    (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact (e ⟨x, hx⟩).2)
    fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_
  simp only [hx₁, hx₂, ↓reduceDIte] at hEq
  exact congrArg Subtype.val (e.injective (Subtype.ext hEq))

/-- Every type-level equivalence `{x // x ∈ A} ≃ {y // y ∈ B}` induces `CardEq A B`. -/
theorem cardEq_of_coe_equiv {A B : ZFSet.{u}}
    (e : {x : ZFSet.{u} // x ∈ A} ≃ {y : ZFSet.{u} // y ∈ B}) : CardEq A B := by
  classical
  exact cardEq_of_invOn (fun x ↦ if hx : x ∈ A then (e ⟨x, hx⟩).1 else ∅)
    (fun y ↦ if hy : y ∈ B then (e.symm ⟨y, hy⟩).1 else ∅)
    (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact (e ⟨x, hx⟩).2)
    (fun y hy ↦ by simp only [hy, ↓reduceDIte]; exact (e.symm ⟨y, hy⟩).2)
    (fun x hx ↦ by simp [hx, (e ⟨x, hx⟩).2]) (fun y hy ↦ by simp [hy, (e.symm ⟨y, hy⟩).2])

private lemma cardEq_zfOfNat_of_equiv_fintype {S : ZFSet.{u}} {β : Type*} [Fintype β]
    (e : {x : ZFSet.{u} // x ∈ S} ≃ β) : CardEq S (zfOfNat.{u} (Fintype.card β)) :=
  cardEq_of_coe_equiv (e.trans ((Fintype.equivFin β).trans (zfOfNatEquivFin (Fintype.card β)).symm))

/-- Pigeonhole strict cardinal inequality on finite von Neumann ordinals (`m < k`). -/
theorem cardLT_zfOfNat_of_lt {m k : ℕ} (h : m < k) :
    CardLT (zfOfNat.{u} m) (zfOfNat.{u} k) := by
  rw [cardLT_iff_cardLE_and_not_cardLE]
  refine ⟨CardLE.of_subset (zfOfNat_subset_zfOfNat_iff.mpr h.le), fun ⟨f, hf⟩ ↦ ?_⟩
  have hle := Fintype.card_le_of_embedding ((zfOfNatEquivFin k).symm.toEmbedding.trans
    ((IsZFInjection.coeEmbedding hf).trans (zfOfNatEquivFin m).toEmbedding))
  simp only [Fintype.card_fin] at hle
  exact Nat.not_le_of_gt h hle

@[simp, grind =] theorem cardLE_zfOfNat_iff {m n : ℕ} :
    CardLE (zfOfNat.{u} m) (zfOfNat.{u} n) ↔ m ≤ n :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦
      (cardLT_iff_cardLE_and_not_cardLE.mp (cardLT_zfOfNat_of_lt hgt)).2 h,
    fun h ↦ CardLE.of_subset (zfOfNat_subset_zfOfNat_iff.mpr h)⟩

@[simp, grind =] theorem cardEq_zfOfNat_iff {m n : ℕ} :
    CardEq (zfOfNat.{u} m) (zfOfNat.{u} n) ↔ m = n :=
  ⟨fun h ↦ le_antisymm (cardLE_zfOfNat_iff.mp h.cardLE) (cardLE_zfOfNat_iff.mp h.symm.cardLE),
    fun h ↦ h ▸ CardEq.refl _⟩

@[simp, grind =] theorem cardLT_zfOfNat_iff {m n : ℕ} :
    CardLT (zfOfNat.{u} m) (zfOfNat.{u} n) ↔ m < n := by
  rw [cardLT_iff_cardLE_and_not_cardLE, cardLE_zfOfNat_iff, cardLE_zfOfNat_iff, not_le]
  exact and_iff_right_of_imp le_of_lt

theorem IsDedekindInfinite.isInfiniteSet {A : ZFSet.{u}} (h : IsDedekindInfinite A) :
    IsInfiniteSet A := fun ⟨n, hn⟩ ↦
  Nat.not_succ_le_self n (cardLE_zfOfNat_iff.mp
    ((CardLE.of_subset (zfOfNat_subset_omega (n + 1))).trans (h.trans hn.symm.cardLE)))

@[simp] theorem not_isFiniteSet_omega : ¬ IsFiniteSet (omega : ZFSet.{u}) :=
  isInfiniteSet_iff.mp isDedekindInfinite_omega.isInfiniteSet

/-- Every subset of a finite set `B : ZFSet.{u}` is finite. -/
theorem IsFiniteSet.of_subset {A B : ZFSet.{u}} (hB : IsFiniteSet B) (hAB : A ⊆ B) :
    IsFiniteSet A := by
  classical
  obtain ⟨n, f, hf⟩ := hB
  let S := zfImg (zfOfNat.{u} n) (zfInv B (zfOfNat.{u} n) f) A
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ zfOfNat.{u} i.1 ∈ S
  have heq : CardEq S (zfOfNat.{u} (Fintype.card s)) := by
    refine cardEq_zfOfNat_of_equiv_fintype (β := s) ((Equiv.ofBijective (fun i : s ↦
      (⟨zfOfNat.{u} i.1.1, (Finset.mem_filter.mp i.2).2⟩ : {x // x ∈ S})) ⟨?_, ?_⟩).symm)
    · intro i₁ i₂ hEq
      exact Subtype.ext (Fin.ext (zfOfNat_inj.mp (congrArg Subtype.val hEq)))
    · rintro ⟨x, hxS⟩
      obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp (zfImg_subset hxS)
      exact ⟨⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩⟩, rfl⟩
  rw [Fintype.card_coe] at heq
  exact ⟨s.card, ((zfImg_cardEq (zfInv_isZFBijection hf) hAB).trans heq).symm⟩

/-- On any finite set `A`, every partition has finite blocks (`partFinSet A = partSet A`). -/
theorem partFinSet_eq_partSet_of_isFiniteSet {A : ZFSet.{u}} (hA : IsFiniteSet A) :
    partFinSet A = partSet A := by
  ext π
  rw [mem_partFinSet_iff, mem_partSet_iff, and_iff_left_iff_imp]
  exact fun hπ P hP ↦ hA.of_subset (hπ.subset hP)

private def ofFinsetFin (n : ℕ) (s : Finset (Fin n)) : ZFSet.{u} :=
  (zfOfNat.{u} n).sep fun x ↦ ∃ i ∈ s, zfOfNat.{u} i.1 = x

private lemma zfOfNat_mem_ofFinsetFin_iff {n : ℕ} {s : Finset (Fin n)} (i : Fin n) :
    zfOfNat.{u} i.1 ∈ ofFinsetFin n s ↔ i ∈ s := by
  simp only [ofFinsetFin, mem_sep, zfOfNat_mem_zfOfNat_iff, i.2, true_and, zfOfNat_inj]
  exact ⟨fun ⟨j, hj, hEq⟩ ↦ Fin.ext hEq ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma ofFinsetFin_injective (n : ℕ) : Function.Injective (ofFinsetFin.{u} n) :=
  fun _ _ hEq ↦ Finset.ext fun i ↦ by
    rw [← zfOfNat_mem_ofFinsetFin_iff, hEq, zfOfNat_mem_ofFinsetFin_iff]

/-- Set-theoretic Bell-number enumeration: `partSet (zfOfNat n)` is equinumerous to
`zfOfNat n.bell`. -/
theorem cardEq_partSet_zfOfNat (n : ℕ) :
    CardEq (partSet (zfOfNat.{u} n)) (zfOfNat.{u} n.bell) := by
  classical
  let toZF : Finpartition (Finset.univ : Finset (Fin n)) →
      {π : ZFSet.{u} // π ∈ partSet (zfOfNat.{u} n)} := fun P ↦
    ⟨(zfOfNat.{u} n).powerset.sep fun B ↦ ∃ C ∈ P.parts, ofFinsetFin n C = B, by
      rw [mem_partSet_iff]
      refine ⟨fun B hB ↦ ?_, ext fun x ↦ ?_, fun B₁ hB₁ B₂ hB₂ x hx₁ hx₂ ↦ ?_⟩
      · obtain ⟨_, C, hC, rfl⟩ := mem_sep.mp hB
        obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hC
        exact ⟨fun h0 ↦ notMem_empty (zfOfNat.{u} i.1)
          (h0 ▸ (zfOfNat_mem_ofFinsetFin_iff i).mpr hi), sep_subset⟩
      · rw [mem_sUnion]
        refine ⟨fun ⟨B, hB, hxB⟩ ↦ mem_powerset.mp (mem_sep.mp hB).1 hxB, fun hxn ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp hxn
        obtain ⟨C, hC, hiC⟩ := P.exists_mem (Finset.mem_univ (⟨k, hk⟩ : Fin n))
        exact ⟨ofFinsetFin n C, mem_sep.mpr ⟨mem_powerset.mpr sep_subset, C, hC, rfl⟩,
          (zfOfNat_mem_ofFinsetFin_iff ⟨k, hk⟩).mpr hiC⟩
      · obtain ⟨_, C₁, hC₁, rfl⟩ := mem_sep.mp hB₁
        obtain ⟨_, C₂, hC₂, rfl⟩ := mem_sep.mp hB₂
        obtain ⟨_, i₁, hi₁, rfl⟩ := mem_sep.mp hx₁
        rw [P.eq_of_mem_parts hC₁ hC₂ hi₁ ((zfOfNat_mem_ofFinsetFin_iff i₁).mp hx₂)]⟩
  have hbij : Function.Bijective toZF := by
    refine ⟨fun P₁ P₂ hEq ↦ Finpartition.ext (Finset.ext fun C ↦ ?_), fun ⟨π, hπ_mem⟩ ↦ ?_⟩
    · have hmem : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
          ofFinsetFin.{u} n C ∈ (toZF P).1 ↔ C ∈ P.parts := fun P ↦ by
        simp only [toZF, mem_sep, mem_powerset, ofFinsetFin, sep_subset, true_and]
        exact ⟨fun ⟨C', hC', heq⟩ ↦ ofFinsetFin_injective n heq ▸ hC', fun hC ↦ ⟨C, hC, rfl⟩⟩
      rw [← hmem P₁, congrArg Subtype.val hEq, hmem P₂]
    · have hπ := mem_partSet_iff.mp hπ_mem
      let toFin : ZFSet.{u} → Finset (Fin n) := fun B ↦
        Finset.univ.filter fun i : Fin n ↦ zfOfNat.{u} i.1 ∈ B
      have hround : ∀ {B : ZFSet.{u}}, B ⊆ zfOfNat.{u} n → ofFinsetFin n (toFin B) = B :=
        fun hB ↦ ext fun x ↦ by
          simp only [ofFinsetFin, toFin, mem_sep, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨_, _, hiB, hEq⟩ ↦ hEq ▸ hiB, fun hxB ↦ ⟨hB hxB, ?_⟩⟩
          obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp (hB hxB)
          exact ⟨⟨k, hk⟩, hxB, rfl⟩
      let parts : Finset (Finset (Fin n)) := Finset.univ.filter fun C ↦ ofFinsetFin.{u} n C ∈ π
      let P : Finpartition (Finset.univ : Finset (Fin n)) :=
        Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
          (fun i _ ↦ by
            obtain ⟨B, hB, hiB⟩ := hπ.exists_mem (zfOfNat_mem_zfOfNat_iff.mpr i.2)
            refine ⟨toFin B, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB⟩⟩, fun C ⟨hCp, hiC⟩ ↦ ?_⟩
            · rw [hround (hπ.subset hB)]; exact hB
            · exact ofFinsetFin_injective n ((hπ.eq_of_mem (Finset.mem_filter.mp hCp).2 hB
                ((zfOfNat_mem_ofFinsetFin_iff i).mpr hiC) hiB).trans (hround (hπ.subset hB)).symm))
          (fun h0 ↦ hπ.ne_empty (Finset.mem_filter.mp h0).2
            ((eq_empty _).mpr fun _ hx ↦ by simp [ofFinsetFin] at hx))
      refine ⟨P, Subtype.ext (ext fun B ↦ ?_)⟩
      simp only [toZF, P, Finpartition.ofExistsUnique_parts, parts, mem_sep, mem_powerset,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, hCπ, hEq⟩ ↦ hEq ▸ hCπ, fun hB ↦ ⟨hπ.subset hB, toFin B,
        by rw [hround (hπ.subset hB)]; exact hB, hround (hπ.subset hB)⟩⟩
  have hcard := cardEq_zfOfNat_of_equiv_fintype (Equiv.ofBijective toZF hbij).symm
  rwa [card_finpartition_univ_eq_bell, Fintype.card_fin] at hcard

private def embGraph (n k : ℕ) (f : Fin k ↪ Fin n) : ZFSet.{u} :=
  (prod (zfOfNat.{u} k) (zfOfNat.{u} n)).sep fun q ↦
    ∃ i : Fin k, q = pair (zfOfNat.{u} i.1) (zfOfNat.{u} (f i).1)

private lemma embGraph_isZFInjection (n k : ℕ) (f : Fin k ↪ Fin n) :
    IsZFInjection (zfOfNat.{u} k) (zfOfNat.{u} n) (embGraph n k f) := by
  refine isZFInjection_iff.mpr ⟨⟨sep_subset, fun x hx ↦ ?_⟩, fun a₁ _ a₂ _ b hp₁ hp₂ ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hx
    refine ⟨zfOfNat (f ⟨j, hj⟩).1,
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, zfOfNat_mem_zfOfNat_iff.mpr (f ⟨j, hj⟩).2⟩,
        ⟨j, hj⟩, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨_, i, hEq⟩ := mem_sep.mp hw
    have hiEq : (⟨j, hj⟩ : Fin k) = i := Fin.ext (zfOfNat_inj.mp (pair_injective hEq).1)
    exact (pair_injective hEq).2.trans (congrArg (fun t : Fin k ↦ zfOfNat.{u} (f t).1) hiEq.symm)
  · obtain ⟨_, i₁, e₁⟩ := mem_sep.mp hp₁
    obtain ⟨_, i₂, e₂⟩ := mem_sep.mp hp₂
    have hbEq : zfOfNat.{u} (f i₁).1 = zfOfNat.{u} (f i₂).1 :=
      (pair_injective e₁).2.symm.trans (pair_injective e₂).2
    have hiEq : i₁ = i₂ := f.injective (Fin.ext (zfOfNat_inj.mp hbEq))
    exact (pair_injective e₁).1.trans
      ((congrArg (fun t : Fin k ↦ zfOfNat.{u} t.1) hiEq).trans (pair_injective e₂).1.symm)

/-- Set-theoretic arrangement-number enumeration: `injSeq (zfOfNat n)` is equinumerous to
`zfOfNat (arrangement n)`. -/
theorem cardEq_injSeq_zfOfNat (n : ℕ) :
    CardEq (injSeq (zfOfNat.{u} n)) (zfOfNat.{u} (arrangement n)) := by
  classical
  let embToZF : (Σ k : Fin (n + 1), Fin k ↪ Fin n) →
      {s : ZFSet.{u} // s ∈ injSeq (zfOfNat.{u} n)} := fun p ↦
    ⟨embGraph n p.1.1 p.2, mem_injSeq_iff.mpr ⟨p.1.1, embGraph_isZFInjection n p.1.1 p.2⟩⟩
  have hbij : Function.Bijective embToZF := by
    refine ⟨fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ hEq ↦ ?_, fun ⟨s, hs_mem⟩ ↦ ?_⟩
    · have hval : embGraph.{u} n k₁.1 f₁ = embGraph.{u} n k₂.1 f₂ := congrArg Subtype.val hEq
      have hkEq : k₁ = k₂ := Fin.ext (isFunc_zfOfNat_unique
        (isZFInjection_iff.mp (embGraph_isZFInjection.{u} n k₁.1 f₁)).1
        (hval ▸ (isZFInjection_iff.mp (embGraph_isZFInjection.{u} n k₂.1 f₂)).1))
      subst hkEq
      refine Sigma.ext rfl (heq_of_eq (DFunLike.ext f₁ f₂ fun i ↦ ?_))
      have hm₁ : pair (zfOfNat.{u} i.1) (zfOfNat.{u} (f₁ i).1) ∈ embGraph n k₁.1 f₁ :=
        mem_sep.mpr ⟨pair_mem_prod.mpr
          ⟨zfOfNat_mem_zfOfNat_iff.mpr i.2, zfOfNat_mem_zfOfNat_iff.mpr (f₁ i).2⟩, i, rfl⟩
      rw [hval] at hm₁
      obtain ⟨_, i', heq⟩ := mem_sep.mp hm₁
      have hiEq : i = i' := Fin.ext (zfOfNat_inj.mp (pair_injective heq).1)
      exact Fin.ext (zfOfNat_inj.mp (hiEq ▸ (pair_injective heq).2))
    · obtain ⟨m, hmInj⟩ := mem_injSeq_iff.mp hs_mem
      have hmF := (isZFInjection_iff.mp hmInj).1
      let g : Fin m ↪ Fin n := (zfOfNatEquivFin m).symm.toEmbedding.trans
        ((IsZFInjection.coeEmbedding hmInj).trans (zfOfNatEquivFin n).toEmbedding)
      have hg_mem : ∀ i : Fin m, pair (zfOfNat.{u} i.1) (zfOfNat.{u} (g i).1) ∈ s := fun i ↦ by
        simpa [g] using IsZFInjection.pair_coeEmbedding_mem hmInj ((zfOfNatEquivFin m).symm i)
      have hmn : m ≤ n := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g
      refine ⟨⟨⟨m, Nat.lt_succ_of_le hmn⟩, g⟩, Subtype.ext (ext fun q ↦ ?_)⟩
      simp only [embToZF, embGraph, mem_sep]
      refine ⟨fun ⟨_, i, hqEq⟩ ↦ hqEq ▸ hg_mem i, fun hqs ↦ ?_⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hmF.1 hqs)
      obtain ⟨i, hi, rfl⟩ := mem_zfOfNat_iff.mp hx
      have hyEq := (hmF.2 (zfOfNat i) hx).unique hqs (hg_mem ⟨i, hi⟩)
      exact ⟨pair_mem_prod.mpr ⟨hx, hy⟩, ⟨i, hi⟩, by rw [hyEq]⟩
  have hcard := cardEq_zfOfNat_of_equiv_fintype (Equiv.ofBijective embToZF hbij).symm
  rwa [card_sigma_embedding_fin] at hcard

/-- For every nonzero natural number `n ≠ 0`, `|\mathrm{Part}(n)| < |\mathrm{seq}^{1\text{-}1}(n)|`
(`CardLT (partSet (zfOfNat n)) (injSeq (zfOfNat n))`). -/
theorem cardLT_partSet_injSeq_nat {n : ℕ} (hn : n ≠ 0) :
    CardLT (partSet (zfOfNat.{u} n)) (injSeq (zfOfNat.{u} n)) :=
  ((cardEq_partSet_zfOfNat n).cardLT_congr (cardEq_injSeq_zfOfNat n)).mpr
    (cardLT_zfOfNat_of_lt (bell_lt_arrangement hn))

/-- Sharpness at `n = 0`: `partSet (zfOfNat 0)` and `injSeq (zfOfNat 0)` are equinumerous
(both equal `{∅}` of cardinality `1`). -/
theorem cardEq_partSet_injSeq_zero :
    CardEq (partSet (zfOfNat.{u} 0)) (injSeq (zfOfNat.{u} 0)) :=
  (cardEq_partSet_zfOfNat 0).trans
    ((congrArg zfOfNat bell_zero_eq_arrangement_zero :
      zfOfNat.{u} (Nat.bell 0) = zfOfNat.{u} (arrangement 0)) ▸
      (cardEq_injSeq_zfOfNat 0).symm)

theorem not_cardLT_partSet_injSeq_zero :
    ¬ CardLT (partSet (zfOfNat.{u} 0)) (injSeq (zfOfNat.{u} 0)) :=
  fun h ↦ h.2 cardEq_partSet_injSeq_zero

/-- For any nonempty finite set `A : ZFSet.{u}`, `partSet A` has strictly smaller cardinality
than `injSeq A` (`|\mathrm{Part}(A)| < |\mathrm{seq}^{1\text{-}1}(A)|`). -/
theorem cardLT_partSet_injSeq_of_isFiniteSet {A : ZFSet.{u}}
    (hA : IsFiniteSet A) (hne : A ≠ ∅) : CardLT (partSet A) (injSeq A) := by
  obtain ⟨n, hnEq⟩ := hA
  have hn0 : n ≠ 0 := by rintro rfl; exact hne (empty_cardEq_iff.mp hnEq)
  exact ((hnEq.partSet).cardLT_congr hnEq.injSeq).mp (cardLT_partSet_injSeq_nat hn0)

/-- On any nonempty finite set `A : ZFSet.{u}`, `CardLT (partFinSet A) (seq A)`. -/
theorem cardLT_partFinSet_seq_of_isFiniteSet {A : ZFSet.{u}}
    (hA : IsFiniteSet A) (hne : A ≠ ∅) : CardLT (partFinSet A) (seq A) := by
  rw [partFinSet_eq_partSet_of_isFiniteSet hA]
  exact (cardLT_partSet_injSeq_of_isFiniteSet hA hne).trans_cardLE
    (CardLE.of_subset (injSeq_subset_seq A))

end Papers.arxiv_2312_01333
