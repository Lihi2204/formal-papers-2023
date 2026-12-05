module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Ćirić, Ivana Micić, Stefan
   Stanimirović, Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata",
   arXiv:2309.02750, https://arxiv.org/abs/2309.02750, DOI: https://doi.org/10.4204/EPTCS.386.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TauCeti.Algebra.Order.Quantale

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.GCongr

/-!
# Fuzzy Matrices, Residuals, and Quasi-Orders over Complete Residuated Lattices

This module formalizes Section 2 (Preliminaries) and the matrix-factorization preliminaries of
Section 3 of Miroslav Ćirić, Ivana Micić, Stefan Stanimirović, and Linh Anh Nguyen,
"Approximate State Reduction of Fuzzy Finite Automata" (`arXiv:2309.02750`).

We model a complete residuated lattice via Mathlib's canonical commutative unital quantale
hierarchy `[CommMonoid L] [CompleteLattice L] [IsQuantale L]` (with residuum given by
`Quantale.leftMulResiduation`), and establish equivalence with the paper's `(R1)`–`(R3)`
axiomatization. Working without assuming integrality (`1 = ⊤`) strictly generalizes the paper's
standing complete residuated lattices while keeping every matrix and residuation theorem valid.

## Main definitions

- `fuzzyMatMul`, `fuzzyVecMatMul`, `fuzzyMatVecMul`, `fuzzyDot`: fuzzy matrix/vector products
- `fuzzyOne`: the fuzzy identity matrix `I_n`
- `fuzzyRightRes`, `fuzzyLeftRes`, `fuzzyVecRightRes`, `fuzzyVecLeftRes`: matrix and vector
  residuals (equations `(1)`–`(2)` and `(4)`–`(5)`)
- `IsReflexive`, `IsTransitive`, `IsSymmetric`, `IsFuzzyQuasiOrder`, `IsFuzzyEquivalence`
- `distinctRowCount`, `distinctColCount`, `distinctRowReps`, `distinctColReps`,
  `rowRepIndex`, `rowSubmatrix`, `colSubmatrix`: canonical row/column factorization `Q = Q_c · Q_r`
- `HasFactorization`, `scheinRank`: `r`-factorizations and Schein's rank `ϱ(M)`
- `GodelLattice`: Gödel complete residuated lattice wrapper on any `Order.Frame`
- `FuzzyBool`: the two-element Boolean algebra `𝔹 = {0, 1}` as a complete residuated lattice

## Main results

- `isQuantale_of_residuation`: `(R1)`–`(R3)` implies `IsQuantale` with matching residuum
- `fuzzyMatMul_le_iff_le_rightRes`, `fuzzyMatMul_le_iff_le_leftRes`: matrix residuation `(3)`
- `fuzzyVecMatMul_le_iff_le_vecRightRes`, `fuzzyMatVecMul_le_iff_le_vecLeftRes`: vector
  residuation `(6)`
- `distinctRowReps_eq_distinctColReps`, `distinctRowCount_eq_distinctColCount`,
  `fuzzyMatMul_colSubmatrix_rowSubmatrix`: canonical factorization `Q = Q_c · Q_r` of fuzzy
  quasi-order matrices
- `distinctRowCount_anti_of_isFuzzyQuasiOrder`: larger fuzzy quasi-orders yield fewer distinct rows
- `scheinRank_le_distinctRowCount` and `scheinRank_eq_distinctRowCount_of_joinPrime_one`
-/

public section

namespace Papers.arxiv_2309_02750

open scoped Quantale

/-! ### Complete residuated lattices and quantales -/

section ResiduatedBridge

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- Any complete lattice with a commutative monoid multiplication admitting a residuum `imp`
satisfying `(R3)` (`a * b ≤ c ↔ a ≤ imp b c`) is a quantale in Mathlib's sense. -/
theorem isQuantale_of_residuation (imp : L → L → L)
    (hres : ∀ a b c : L, a * b ≤ c ↔ a ≤ imp b c) :
    IsQuantale L := by
  have hright : ∀ (s : Set L) (x : L), sSup s * x = ⨆ y ∈ s, y * x := by
    intro s x
    apply le_antisymm
    · rw [hres, sSup_le_iff]
      intro y hy
      rw [← hres]
      exact le_iSup₂_of_le y hy le_rfl
    · refine iSup₂_le fun y hy ↦ ?_
      rw [hres]
      exact (le_sSup hy).trans ((hres _ _ _).mp le_rfl)
  refine ⟨fun x s ↦ ?_, hright⟩
  rw [mul_comm, hright]
  exact iSup_congr fun y ↦ iSup_congr fun _ ↦ mul_comm y x

/-- When `(R3)` holds for `imp`, it coincides with `Quantale.leftMulResiduation`. -/
theorem residuum_eq_leftMulResiduation [IsQuantale L] (imp : L → L → L)
    (hres : ∀ a b c : L, a * b ≤ c ↔ a ≤ imp b c) (b c : L) :
    imp b c = b ⇨ₗ c :=
  le_antisymm
    (Quantale.leftMulResiduation_le_iff_mul_le.mpr ((hres _ _ _).mpr le_rfl))
    ((hres _ _ _).mp (Quantale.leftMulResiduation_le_iff_mul_le.mp le_rfl))

/-- In a commutative quantale, left and right multiplication residuations coincide. -/
theorem leftMulResiduation_eq_rightMulResiduation [IsQuantale L] (a b : L) :
    a ⇨ₗ b = a ⇨ᵣ b := by
  apply le_antisymm
  · rw [Quantale.rightMulResiduation_le_iff_mul_le, mul_comm]
    exact Quantale.leftMulResiduation_le_iff_mul_le.mp le_rfl
  · rw [Quantale.leftMulResiduation_le_iff_mul_le, mul_comm]
    exact Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl

end ResiduatedBridge

/-! ### Gödel complete residuated lattice wrapper and the two-element Boolean algebra `𝔹` -/

/-- The Gödel complete residuated lattice built on an arbitrary frame `α` (`⊗ = ⊓`, `1 = ⊤`),
packaged as a 1-field wrapper to keep typeclass instances local to this paper. -/
@[ext]
structure GodelLattice (α : Type*) where
  /-- The underlying element of the frame `α`. -/
  val : α
  deriving DecidableEq

namespace GodelLattice

/-- Equivalence between `GodelLattice α` and `α`. -/
@[expose, simps]
def equiv (α : Type*) : GodelLattice α ≃ α where
  toFun := GodelLattice.val
  invFun := GodelLattice.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype {α : Type*} [Fintype α] : Fintype (GodelLattice α) :=
  Fintype.ofEquiv α (equiv α).symm

instance instCompleteLattice {α : Type*} [CompleteLattice α] :
    CompleteLattice (GodelLattice α) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := GodelLattice.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val ⊔ b.val⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := ⟨a.val ⊓ b.val⟩
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤⟩
  le_top a := le_top (a := a.val)
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.val)
  sSup s := ⟨sSup (GodelLattice.val '' s)⟩
  isLUB_sSup s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact le_sSup ⟨a, ha, rfl⟩
    · intro b hb
      refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hb ha
  sInf s := ⟨sInf (GodelLattice.val '' s)⟩
  isGLB_sInf s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact sInf_le ⟨a, ha, rfl⟩
    · intro b hb
      refine le_sInf ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hb ha

@[simp]
theorem val_le_val {α : Type*} [CompleteLattice α] {a b : GodelLattice α} :
    a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp]
theorem val_top {α : Type*} [CompleteLattice α] : (⊤ : GodelLattice α).val = ⊤ := by rfl

@[simp]
theorem val_bot {α : Type*} [CompleteLattice α] : (⊥ : GodelLattice α).val = ⊥ := by rfl

@[simp]
theorem val_sup {α : Type*} [CompleteLattice α] (a b : GodelLattice α) :
    (a ⊔ b).val = a.val ⊔ b.val := by rfl

@[simp]
theorem val_inf {α : Type*} [CompleteLattice α] (a b : GodelLattice α) :
    (a ⊓ b).val = a.val ⊓ b.val := by rfl

@[simp]
theorem val_sSup {α : Type*} [CompleteLattice α] (s : Set (GodelLattice α)) :
    (sSup s).val = sSup (GodelLattice.val '' s) := by rfl

@[simp]
theorem val_sInf {α : Type*} [CompleteLattice α] (s : Set (GodelLattice α)) :
    (sInf s).val = sInf (GodelLattice.val '' s) := by rfl

@[simp]
theorem val_iSup {α : Type*} {ι : Sort*} [CompleteLattice α] (f : ι → GodelLattice α) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, val_sSup, ← Set.range_comp, iSup]
  rfl

@[simp]
theorem val_iInf {α : Type*} {ι : Sort*} [CompleteLattice α] (f : ι → GodelLattice α) :
    (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [iInf, val_sInf, ← Set.range_comp, iInf]
  rfl

instance instCommMonoid {α : Type*} [Order.Frame α] : CommMonoid (GodelLattice α) where
  mul a b := ⟨a.val ⊓ b.val⟩
  one := ⟨⊤⟩
  mul_assoc a b c := by ext; exact inf_assoc a.val b.val c.val
  one_mul a := by ext; exact top_inf_eq a.val
  mul_one a := by ext; exact inf_top_eq a.val
  mul_comm a b := by ext; exact inf_comm a.val b.val

@[simp]
theorem val_mul {α : Type*} [Order.Frame α] (a b : GodelLattice α) :
    (a * b).val = a.val ⊓ b.val := by rfl

@[simp]
theorem val_one {α : Type*} [Order.Frame α] : (1 : GodelLattice α).val = ⊤ := by rfl

/-- The Gödel structure is integral: the multiplicative identity equals `⊤`. -/
theorem one_eq_top {α : Type*} [Order.Frame α] : (1 : GodelLattice α) = ⊤ := by rfl

instance instIsQuantale {α : Type*} [Order.Frame α] : IsQuantale (GodelLattice α) where
  mul_sSup_distrib x s := by
    ext
    simp only [val_mul, val_sSup, val_iSup, inf_sSup_eq, Set.mem_image]
    apply le_antisymm
    · refine iSup₂_le fun y hy ↦ ?_
      rcases hy with ⟨z, hz, rfl⟩
      exact le_iSup₂_of_le z hz le_rfl
    · refine iSup₂_le fun z hz ↦ ?_
      exact le_iSup₂_of_le z.val ⟨z, hz, rfl⟩ le_rfl
  sSup_mul_distrib s x := by
    ext
    simp only [val_mul, val_sSup, val_iSup]
    rw [inf_comm, inf_sSup_eq]
    apply le_antisymm
    · refine iSup₂_le fun y hy ↦ ?_
      rcases hy with ⟨z, hz, rfl⟩
      rw [inf_comm]
      exact le_iSup₂_of_le z hz le_rfl
    · refine iSup₂_le fun z hz ↦ ?_
      rw [inf_comm]
      exact le_iSup₂_of_le z.val ⟨z, hz, rfl⟩ le_rfl

/-- Residuation in `GodelLattice α` coincides with Heyting implication in the frame `α`. -/
theorem residuum_eq_himp {α : Type*} [Order.Frame α] (a b : GodelLattice α) :
    a ⇨ₗ b = ⟨a.val ⇨ b.val⟩ := by
  apply le_antisymm
  · rw [val_le_val, le_himp_iff]
    exact Quantale.leftMulResiduation_le_iff_mul_le.mp (le_rfl : a ⇨ₗ b ≤ a ⇨ₗ b)
  · rw [Quantale.leftMulResiduation_le_iff_mul_le, val_le_val, val_mul]
    exact himp_inf_le

end GodelLattice

/-- The two-element Boolean algebra `𝔹 = {0, 1}` as a complete residuated lattice (used in
Example 4.5 of the paper). -/
@[ext]
structure FuzzyBool where
  /-- Underlying Boolean truth value (`false` for `0`, `true` for `1`). -/
  val : Bool
  deriving DecidableEq

namespace FuzzyBool

/-- Equivalence between `FuzzyBool` and `Bool`. -/
@[expose, simps]
def equivBool : FuzzyBool ≃ Bool where
  toFun := FuzzyBool.val
  invFun := FuzzyBool.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype FuzzyBool :=
  Fintype.ofEquiv Bool equivBool.symm

instance instNontrivial : Nontrivial FuzzyBool :=
  ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩⟩

noncomputable instance instCompleteLattice : CompleteLattice FuzzyBool where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := FuzzyBool.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val || b.val⟩
  le_sup_left a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  le_sup_right a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  sup_le a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> decide
  inf a b := ⟨a.val && b.val⟩
  inf_le_left a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  inf_le_right a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  le_inf a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> decide
  top := ⟨true⟩
  le_top a := by rcases a with ⟨_ | _⟩ <;> decide
  bot := ⟨false⟩
  bot_le a := by rcases a with ⟨_ | _⟩ <;> decide
  sSup s := by classical exact ⟨⟨true⟩ ∈ s⟩
  isLUB_sSup s := by
    classical
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases a with ⟨_ | _⟩
      · exact Bool.false_le _
      · change true ≤ decide (⟨true⟩ ∈ s)
        simp [ha]
    · intro b hb
      rcases b with ⟨_ | _⟩
      · change decide (⟨true⟩ ∈ s) ≤ false
        by_cases ht : ⟨true⟩ ∈ s
        · exact absurd (hb ht) (by decide)
        · simp [ht]
      · exact Bool.le_true _
  sInf s := by classical exact ⟨⟨false⟩ ∉ s⟩
  isGLB_sInf s := by
    classical
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases a with ⟨_ | _⟩
      · change decide (⟨false⟩ ∉ s) ≤ false
        simp [ha]
      · exact Bool.le_true _
    · intro b hb
      rcases b with ⟨_ | _⟩
      · exact Bool.false_le _
      · change true ≤ decide (⟨false⟩ ∉ s)
        by_cases hf : ⟨false⟩ ∈ s
        · exact absurd (hb hf) (by decide)
        · simp [hf]

instance instCommMonoid : CommMonoid FuzzyBool where
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

/-- Boolean residuation on `FuzzyBool`. -/
def imp (a b : FuzzyBool) : FuzzyBool := ⟨!a.val || b.val⟩

/-- Adjunction `(R3)` for `FuzzyBool`. -/
theorem mul_le_iff_le_imp (a b c : FuzzyBool) :
    a * b ≤ c ↔ a ≤ imp b c := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
    simp [imp, HMul.hMul, Mul.mul, LE.le]

instance instIsQuantale : IsQuantale FuzzyBool :=
  isQuantale_of_residuation imp mul_le_iff_le_imp

@[simp]
theorem val_le_val {a b : FuzzyBool} : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp]
theorem val_top : (⊤ : FuzzyBool).val = true := by rfl

@[simp]
theorem val_bot : (⊥ : FuzzyBool).val = false := by rfl

@[simp]
theorem val_one : (1 : FuzzyBool).val = true := by rfl

@[simp]
theorem val_sup (a b : FuzzyBool) : (a ⊔ b).val = (a.val || b.val) := by rfl

@[simp]
theorem val_inf (a b : FuzzyBool) : (a ⊓ b).val = (a.val && b.val) := by rfl

@[simp]
theorem val_mul (a b : FuzzyBool) : (a * b).val = (a.val && b.val) := by rfl

/-- Integrality `1 = ⊤` for `FuzzyBool`. -/
theorem one_eq_top : (1 : FuzzyBool) = ⊤ := by rfl

/-- Residuation on `FuzzyBool` equals Boolean implication. -/
theorem residuum_eq_imp (a b : FuzzyBool) : a ⇨ₗ b = ⟨!a.val || b.val⟩ :=
  (residuum_eq_leftMulResiduation imp mul_le_iff_le_imp a b).symm

/-- `iSup` on `FuzzyBool` equals `true` iff some element is `true`. -/
theorem val_iSup_eq_true {ι : Sort*} (f : ι → FuzzyBool) :
    (⨆ i, f i).val = true ↔ ∃ i, (f i).val = true := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hle : (⨆ i, f i) ≤ ⟨false⟩ := iSup_le fun i ↦ by
      have hi : (f i).val = false := Bool.eq_false_iff.mpr (hall i)
      exact (val_le_val.mpr (by rw [hi]))
    have : (⨆ i, f i).val ≤ false := val_le_val.mp hle
    rw [h] at this
    exact absurd this (by decide)
  · rintro ⟨i, hi⟩
    have hle : f i ≤ ⨆ j, f j := le_iSup f i
    have hv : (f i).val ≤ (⨆ j, f j).val := val_le_val.mp hle
    rw [hi] at hv
    cases h : (⨆ j, f j).val
    · rw [h] at hv; exact absurd hv (by decide)
    · rfl

/-- `iInf` on `FuzzyBool` equals `true` iff all elements are `true`. -/
theorem val_iInf_eq_true {ι : Sort*} (f : ι → FuzzyBool) :
    (⨅ i, f i).val = true ↔ ∀ i, (f i).val = true := by
  constructor
  · intro h i
    have hle : (⨅ j, f j) ≤ f i := iInf_le f i
    have hv : (⨅ j, f j).val ≤ (f i).val := val_le_val.mp hle
    rw [h] at hv
    cases hfi : (f i).val
    · rw [hfi] at hv; exact absurd hv (by decide)
    · rfl
  · intro h
    have hge : (⟨true⟩ : FuzzyBool) ≤ ⨅ i, f i := le_iInf fun i ↦
      val_le_val.mpr (by rw [h i])
    have hv : true ≤ (⨅ i, f i).val := val_le_val.mp hge
    cases hval : (⨅ i, f i).val
    · rw [hval] at hv; exact absurd hv (by decide)
    · rfl

/-- Join-primality of `1` in `FuzzyBool`. -/
theorem joinPrime_one (a b : FuzzyBool) (h : a ⊔ b = 1) : a = 1 ∨ b = 1 := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · exfalso
    have : (⟨false⟩ : FuzzyBool).val = (1 : FuzzyBool).val := congrArg FuzzyBool.val h
    exact absurd this (by decide)
  · right; rfl
  · left; rfl
  · left; rfl

end FuzzyBool

/-! ### Transpose and basic matrix/vector operations -/

section Transpose

variable {L m n : Type*}

/-- Transpose `Mᵀ` of a fuzzy matrix. -/
def fuzzyTranspose (M : m → n → L) : n → m → L :=
  fun j i ↦ M i j

/-- Entry evaluation for matrix transpose. -/
theorem fuzzyTranspose_apply (M : m → n → L) (j : n) (i : m) :
    fuzzyTranspose M j i = M i j := by rfl

/-- Double transpose is the identity. -/
@[simp]
theorem fuzzyTranspose_transpose (M : m → n → L) :
    fuzzyTranspose (fuzzyTranspose M) = M := by rfl

/-- Monotonicity of matrix transpose. -/
@[gcongr]
theorem fuzzyTranspose_mono [Preorder L] {M N : m → n → L} (h : M ≤ N) :
    fuzzyTranspose M ≤ fuzzyTranspose N := fun j i ↦ h i j

/-- Transpose preserves the entrywise order equivalence. -/
theorem fuzzyTranspose_le_iff [Preorder L] {M N : m → n → L} :
    fuzzyTranspose M ≤ fuzzyTranspose N ↔ M ≤ N :=
  ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

/-- Transpose distributes over binary infimum. -/
theorem fuzzyTranspose_inf [SemilatticeInf L] (M N : m → n → L) :
    fuzzyTranspose (M ⊓ N) = fuzzyTranspose M ⊓ fuzzyTranspose N := by rfl

/-- Transpose distributes over indexed infimum. -/
theorem fuzzyTranspose_iInf [CompleteLattice L] {ι : Sort*} (f : ι → m → n → L) :
    fuzzyTranspose (⨅ i, f i) = ⨅ i, fuzzyTranspose (f i) := by
  funext j i
  simp only [fuzzyTranspose_apply, iInf_apply]

end Transpose

section FuzzyMulDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]
variable {m n p : Type*}

/-- Matrix product `M · N` of fuzzy matrices over a complete residuated lattice. -/
def fuzzyMatMul (M : m → n → L) (N : n → p → L) : m → p → L :=
  fun i j ↦ ⨆ s, M i s * N s j

/-- Vector-matrix product `α · M` of a fuzzy row vector and a fuzzy matrix. -/
def fuzzyVecMatMul (α : m → L) (M : m → n → L) : n → L :=
  fun j ↦ ⨆ s, α s * M s j

/-- Matrix-vector product `M · β` of a fuzzy matrix and a fuzzy column vector. -/
def fuzzyMatVecMul (M : m → n → L) (β : n → L) : m → L :=
  fun i ↦ ⨆ s, M i s * β s

/-- Scalar (dot) product `α · β` of two fuzzy vectors. -/
def fuzzyDot (α β : n → L) : L :=
  ⨆ s, α s * β s

/-- Identity fuzzy matrix `I_n`. -/
def fuzzyOne [DecidableEq n] : n → n → L :=
  fun i j ↦ if i = j then 1 else ⊥

/-- Entry evaluation of fuzzy matrix product. -/
theorem fuzzyMatMul_apply (M : m → n → L) (N : n → p → L) (i : m) (j : p) :
    fuzzyMatMul M N i j = ⨆ s, M i s * N s j := by rfl

/-- Entry evaluation of fuzzy vector-matrix product. -/
theorem fuzzyVecMatMul_apply (α : m → L) (M : m → n → L) (j : n) :
    fuzzyVecMatMul α M j = ⨆ s, α s * M s j := by rfl

/-- Entry evaluation of fuzzy matrix-vector product. -/
theorem fuzzyMatVecMul_apply (M : m → n → L) (β : n → L) (i : m) :
    fuzzyMatVecMul M β i = ⨆ s, M i s * β s := by rfl

/-- Evaluation of fuzzy dot product. -/
theorem fuzzyDot_apply (α β : n → L) :
    fuzzyDot α β = ⨆ s, α s * β s := by rfl

/-- Entry evaluation of the identity fuzzy matrix. -/
theorem fuzzyOne_apply [DecidableEq n] (i j : n) :
    (fuzzyOne : n → n → L) i j = if i = j then 1 else ⊥ := by rfl

/-- Commutativity of the fuzzy dot product. -/
theorem fuzzyDot_comm (α β : n → L) : fuzzyDot α β = fuzzyDot β α := by
  simp only [fuzzyDot_apply, mul_comm]

/-- Transpose reverses fuzzy matrix multiplication: `(M · N)ᵀ = Nᵀ · Mᵀ`. -/
theorem fuzzyTranspose_fuzzyMatMul (M : m → n → L) (N : n → p → L) :
    fuzzyTranspose (fuzzyMatMul M N) = fuzzyMatMul (fuzzyTranspose N) (fuzzyTranspose M) := by
  funext j i
  simp only [fuzzyTranspose_apply, fuzzyMatMul_apply, mul_comm]

/-- Transpose relates vector-matrix and matrix-vector products: `α · M = Mᵀ · α`. -/
theorem fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose (α : m → L) (M : m → n → L) :
    fuzzyVecMatMul α M = fuzzyMatVecMul (fuzzyTranspose M) α := by
  funext j
  simp only [fuzzyVecMatMul_apply, fuzzyMatVecMul_apply, fuzzyTranspose_apply, mul_comm]

/-- Transpose relates matrix-vector and vector-matrix products: `M · β = β · Mᵀ`. -/
theorem fuzzyMatVecMul_eq_fuzzyVecMatMul_transpose (M : m → n → L) (β : n → L) :
    fuzzyMatVecMul M β = fuzzyVecMatMul β (fuzzyTranspose M) := by
  funext i
  simp only [fuzzyMatVecMul_apply, fuzzyVecMatMul_apply, fuzzyTranspose_apply, mul_comm]

end FuzzyMulDefs

section FuzzyMulLaws

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
variable {m n p q : Type*}

/-- Associativity of fuzzy matrix multiplication. -/
theorem fuzzyMatMul_assoc (K : m → n → L) (M : n → p → L) (N : p → q → L) :
    fuzzyMatMul (fuzzyMatMul K M) N = fuzzyMatMul K (fuzzyMatMul M N) := by
  funext i l
  simp only [fuzzyMatMul_apply, Quantale.iSup_mul_distrib, Quantale.mul_iSup_distrib, mul_assoc]
  exact iSup_comm

/-- Mixed associativity `(α · M) · N = α · (M · N)`. -/
theorem fuzzyVecMatMul_assoc (α : m → L) (M : m → n → L) (N : n → p → L) :
    fuzzyVecMatMul (fuzzyVecMatMul α M) N = fuzzyVecMatMul α (fuzzyMatMul M N) := by
  funext j
  simp only [fuzzyVecMatMul_apply, fuzzyMatMul_apply, Quantale.iSup_mul_distrib,
    Quantale.mul_iSup_distrib, mul_assoc]
  exact iSup_comm

/-- Mixed associativity `M · (N · β) = (M · N) · β`. -/
theorem fuzzyMatVecMul_assoc (M : m → n → L) (N : n → p → L) (β : p → L) :
    fuzzyMatVecMul M (fuzzyMatVecMul N β) = fuzzyMatVecMul (fuzzyMatMul M N) β := by
  funext i
  simp only [fuzzyMatVecMul_apply, fuzzyMatMul_apply, Quantale.mul_iSup_distrib,
    Quantale.iSup_mul_distrib, mul_assoc]
  exact iSup_comm

/-- Mixed associativity `(α · M) · β = α · (M · β)`. -/
theorem fuzzyDot_fuzzyVecMatMul (α : m → L) (M : m → n → L) (β : n → L) :
    fuzzyDot (fuzzyVecMatMul α M) β = fuzzyDot α (fuzzyMatVecMul M β) := by
  simp only [fuzzyDot_apply, fuzzyVecMatMul_apply, fuzzyMatVecMul_apply,
    Quantale.iSup_mul_distrib, Quantale.mul_iSup_distrib, mul_assoc]
  exact iSup_comm

/-- Left identity law `I · M = M`. -/
@[simp]
theorem fuzzyOne_fuzzyMatMul [DecidableEq m] (M : m → n → L) :
    fuzzyMatMul fuzzyOne M = M := by
  funext i j
  simp only [fuzzyMatMul_apply, fuzzyOne_apply]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    by_cases h : i = s
    · subst h; simp
    · simp [h]
  · exact le_iSup_of_le i (by simp)

/-- Right identity law `M · I = M`. -/
@[simp]
theorem fuzzyMatMul_fuzzyOne [DecidableEq n] (M : m → n → L) :
    fuzzyMatMul M fuzzyOne = M := by
  funext i j
  simp only [fuzzyMatMul_apply, fuzzyOne_apply]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    by_cases h : s = j
    · subst h; simp
    · simp [h]
  · exact le_iSup_of_le j (by simp)

/-- Left identity law `I · β = β`. -/
@[simp]
theorem fuzzyOne_fuzzyMatVecMul [DecidableEq n] (β : n → L) :
    fuzzyMatVecMul fuzzyOne β = β := by
  funext i
  simp only [fuzzyMatVecMul_apply, fuzzyOne_apply]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    by_cases h : i = s
    · subst h; simp
    · simp [h]
  · exact le_iSup_of_le i (by simp)

/-- Right identity law `α · I = α`. -/
@[simp]
theorem fuzzyVecMatMul_fuzzyOne [DecidableEq n] (α : n → L) :
    fuzzyVecMatMul α fuzzyOne = α := by
  funext j
  simp only [fuzzyVecMatMul_apply, fuzzyOne_apply]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    by_cases h : s = j
    · subst h; simp
    · simp [h]
  · exact le_iSup_of_le j (by simp)

/-- Monotonicity of fuzzy matrix multiplication. -/
@[gcongr]
theorem fuzzyMatMul_mono {M₁ M₂ : m → n → L} {N₁ N₂ : n → p → L}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    fuzzyMatMul M₁ N₁ ≤ fuzzyMatMul M₂ N₂ := fun i j ↦
  iSup_mono fun s ↦ mul_le_mul' (hM i s) (hN s j)

/-- Monotonicity of vector-matrix multiplication. -/
@[gcongr]
theorem fuzzyVecMatMul_mono {α₁ α₂ : m → L} {M₁ M₂ : m → n → L}
    (hα : α₁ ≤ α₂) (hM : M₁ ≤ M₂) :
    fuzzyVecMatMul α₁ M₁ ≤ fuzzyVecMatMul α₂ M₂ := fun j ↦
  iSup_mono fun s ↦ mul_le_mul' (hα s) (hM s j)

/-- Monotonicity of matrix-vector multiplication. -/
@[gcongr]
theorem fuzzyMatVecMul_mono {M₁ M₂ : m → n → L} {β₁ β₂ : n → L}
    (hM : M₁ ≤ M₂) (hβ : β₁ ≤ β₂) :
    fuzzyMatVecMul M₁ β₁ ≤ fuzzyMatVecMul M₂ β₂ := fun i ↦
  iSup_mono fun s ↦ mul_le_mul' (hM i s) (hβ s)

/-- Monotonicity of fuzzy dot product. -/
@[gcongr]
theorem fuzzyDot_mono {α₁ α₂ β₁ β₂ : n → L} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    fuzzyDot α₁ β₁ ≤ fuzzyDot α₂ β₂ :=
  iSup_mono fun s ↦ mul_le_mul' (hα s) (hβ s)

end FuzzyMulLaws

/-! ### Matrix and vector residuals (equations `(1)`–`(6)`) -/

section ResidualDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]
variable {m n p : Type*}

/-- Right residual `M \ N` of `N` by `M` (equation `(1)`). -/
def fuzzyRightRes (M : m → n → L) (N : m → p → L) : n → p → L :=
  fun j k ↦ ⨅ i, M i j ⇨ₗ N i k

/-- Left residual `N / M` of `N` by `M` (equation `(2)`). -/
def fuzzyLeftRes (N : m → p → L) (M : n → p → L) : m → n → L :=
  fun i j ↦ ⨅ k, M j k ⇨ₗ N i k

/-- Right residual `α \ β` of fuzzy vectors (equation `(4)`). -/
def fuzzyVecRightRes (α : m → L) (β : n → L) : m → n → L :=
  fun i j ↦ α i ⇨ₗ β j

/-- Left residual `β / α` of fuzzy vectors (equation `(5)`). -/
def fuzzyVecLeftRes (β : m → L) (α : n → L) : m → n → L :=
  fun j i ↦ α i ⇨ₗ β j

/-- Entry evaluation of right matrix residual. -/
theorem fuzzyRightRes_apply (M : m → n → L) (N : m → p → L) (j : n) (k : p) :
    fuzzyRightRes M N j k = ⨅ i, M i j ⇨ₗ N i k := by rfl

/-- Entry evaluation of left matrix residual. -/
theorem fuzzyLeftRes_apply (N : m → p → L) (M : n → p → L) (i : m) (j : n) :
    fuzzyLeftRes N M i j = ⨅ k, M j k ⇨ₗ N i k := by rfl

/-- Entry evaluation of vector right residual. -/
theorem fuzzyVecRightRes_apply (α : m → L) (β : n → L) (i : m) (j : n) :
    fuzzyVecRightRes α β i j = α i ⇨ₗ β j := by rfl

/-- Entry evaluation of vector left residual. -/
theorem fuzzyVecLeftRes_apply (β : m → L) (α : n → L) (j : m) (i : n) :
    fuzzyVecLeftRes β α j i = α i ⇨ₗ β j := by rfl

/-- Transpose duality between right and left matrix residuals: `(M \ N)ᵀ = Nᵀ / Mᵀ`. -/
theorem fuzzyTranspose_rightRes (M : m → n → L) (N : m → p → L) :
    fuzzyTranspose (fuzzyRightRes M N) =
      fuzzyLeftRes (fuzzyTranspose N) (fuzzyTranspose M) := by rfl

/-- Transpose duality between left and right matrix residuals: `(N / M)ᵀ = Mᵀ \ Nᵀ`. -/
theorem fuzzyTranspose_leftRes (N : m → p → L) (M : n → p → L) :
    fuzzyTranspose (fuzzyLeftRes N M) =
      fuzzyRightRes (fuzzyTranspose M) (fuzzyTranspose N) := by rfl

/-- Transpose duality for vector residuals: `(α \ β)ᵀ = β / α`. -/
theorem fuzzyTranspose_vecRightRes (α : m → L) (β : n → L) :
    fuzzyTranspose (fuzzyVecRightRes α β) = fuzzyVecLeftRes β α := by rfl

/-- Transpose duality for vector residuals: `(β / α)ᵀ = α \ β`. -/
theorem fuzzyTranspose_vecLeftRes (β : m → L) (α : n → L) :
    fuzzyTranspose (fuzzyVecLeftRes β α) = fuzzyVecRightRes α β := by rfl

end ResidualDefs

section ResidualLaws

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
variable {m n p : Type*}

/-- Residuation property for right matrix residual: `K · M ≤ N ↔ M ≤ K \ N` (equation `(3)`). -/
theorem fuzzyMatMul_le_iff_le_rightRes {K : m → n → L} {M : n → p → L} {N : m → p → L} :
    fuzzyMatMul K M ≤ N ↔ M ≤ fuzzyRightRes K N := by
  constructor
  · intro h j k
    rw [fuzzyRightRes_apply]
    refine le_iInf fun i ↦ ?_
    rw [Quantale.leftMulResiduation_le_iff_mul_le, mul_comm]
    exact (le_iSup_of_le j le_rfl).trans (h i k)
  · intro h i k
    rw [fuzzyMatMul_apply]
    refine iSup_le fun j ↦ ?_
    rw [mul_comm, ← Quantale.leftMulResiduation_le_iff_mul_le]
    exact (h j k).trans (iInf_le _ i)

/-- Residuation property for left matrix residual: `K · M ≤ N ↔ K ≤ N / M` (equation `(3)`). -/
theorem fuzzyMatMul_le_iff_le_leftRes {K : m → n → L} {M : n → p → L} {N : m → p → L} :
    fuzzyMatMul K M ≤ N ↔ K ≤ fuzzyLeftRes N M := by
  constructor
  · intro h i j
    rw [fuzzyLeftRes_apply]
    refine le_iInf fun k ↦ ?_
    rw [Quantale.leftMulResiduation_le_iff_mul_le]
    exact (le_iSup_of_le j le_rfl).trans (h i k)
  · intro h i k
    rw [fuzzyMatMul_apply]
    refine iSup_le fun j ↦ ?_
    rw [← Quantale.leftMulResiduation_le_iff_mul_le]
    exact (h i j).trans (iInf_le _ k)

/-- Residuation property for vector right residual: `α · M ≤ β ↔ M ≤ α \ β` (equation `(6)`). -/
theorem fuzzyVecMatMul_le_iff_le_vecRightRes {α : m → L} {M : m → n → L} {β : n → L} :
    fuzzyVecMatMul α M ≤ β ↔ M ≤ fuzzyVecRightRes α β := by
  constructor
  · intro h i j
    rw [fuzzyVecRightRes_apply, Quantale.leftMulResiduation_le_iff_mul_le, mul_comm]
    exact (le_iSup_of_le i le_rfl).trans (h j)
  · intro h j
    rw [fuzzyVecMatMul_apply]
    refine iSup_le fun i ↦ ?_
    rw [mul_comm, ← Quantale.leftMulResiduation_le_iff_mul_le]
    exact h i j

/-- Residuation property for vector left residual: `M · α ≤ β ↔ M ≤ β / α` (equation `(6)`). -/
theorem fuzzyMatVecMul_le_iff_le_vecLeftRes {M : m → n → L} {α : n → L} {β : m → L} :
    fuzzyMatVecMul M α ≤ β ↔ M ≤ fuzzyVecLeftRes β α := by
  constructor
  · intro h j i
    rw [fuzzyVecLeftRes_apply, Quantale.leftMulResiduation_le_iff_mul_le]
    exact (le_iSup_of_le i le_rfl).trans (h j)
  · intro h j
    rw [fuzzyMatVecMul_apply]
    refine iSup_le fun i ↦ ?_
    rw [← Quantale.leftMulResiduation_le_iff_mul_le]
    exact h j i

/-- Cancellation law `K · (K \ N) ≤ N`. -/
theorem fuzzyMatMul_rightRes_le (K : m → n → L) (N : m → p → L) :
    fuzzyMatMul K (fuzzyRightRes K N) ≤ N :=
  fuzzyMatMul_le_iff_le_rightRes.mpr le_rfl

/-- Cancellation law `(N / M) · M ≤ N`. -/
theorem fuzzyLeftRes_fuzzyMatMul_le (N : m → p → L) (M : n → p → L) :
    fuzzyMatMul (fuzzyLeftRes N M) M ≤ N :=
  fuzzyMatMul_le_iff_le_leftRes.mpr le_rfl

/-- Cancellation law `α · (α \ β) ≤ β`. -/
theorem fuzzyVecMatMul_vecRightRes_le (α : m → L) (β : n → L) :
    fuzzyVecMatMul α (fuzzyVecRightRes α β) ≤ β :=
  fuzzyVecMatMul_le_iff_le_vecRightRes.mpr le_rfl

/-- Cancellation law `(β / α) · α ≤ β`. -/
theorem fuzzyVecLeftRes_fuzzyMatVecMul_le (β : m → L) (α : n → L) :
    fuzzyMatVecMul (fuzzyVecLeftRes β α) α ≤ β :=
  fuzzyMatVecMul_le_iff_le_vecLeftRes.mpr le_rfl

end ResidualLaws

/-! ### Reflexivity, transitivity, symmetry, and fuzzy quasi-orders -/

section QuasiOrderDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]
variable {n : Type*}

/-- A square fuzzy matrix `M` is reflexive if `1 ≤ M i i` for all `i` (equivalently `I ≤ M`). -/
def IsReflexive (M : n → n → L) : Prop :=
  ∀ i, 1 ≤ M i i

/-- A square fuzzy matrix `M` is transitive if `M · M ≤ M`. -/
def IsTransitive (M : n → n → L) : Prop :=
  fuzzyMatMul M M ≤ M

/-- A square fuzzy matrix `M` is symmetric if `M i j = M j i` for all `i, j`. -/
def IsSymmetric (M : n → n → L) : Prop :=
  ∀ i j, M i j = M j i

/-- A fuzzy quasi-order matrix is a reflexive and transitive fuzzy matrix. -/
def IsFuzzyQuasiOrder (M : n → n → L) : Prop :=
  IsReflexive M ∧ IsTransitive M

/-- Characterization of fuzzy quasi-order matrices. -/
theorem isFuzzyQuasiOrder_iff {M : n → n → L} :
    IsFuzzyQuasiOrder M ↔ IsReflexive M ∧ IsTransitive M := Iff.rfl

/-- Reflexivity of a fuzzy quasi-order matrix. -/
theorem IsFuzzyQuasiOrder.isReflexive {M : n → n → L} (hM : IsFuzzyQuasiOrder M) :
    IsReflexive M := hM.1

/-- Transitivity of a fuzzy quasi-order matrix. -/
theorem IsFuzzyQuasiOrder.isTransitive {M : n → n → L} (hM : IsFuzzyQuasiOrder M) :
    IsTransitive M := hM.2

/-- A fuzzy equivalence matrix is a symmetric fuzzy quasi-order matrix. -/
def IsFuzzyEquivalence (M : n → n → L) : Prop :=
  IsFuzzyQuasiOrder M ∧ IsSymmetric M

/-- Characterization of fuzzy equivalence matrices. -/
theorem isFuzzyEquivalence_iff {M : n → n → L} :
    IsFuzzyEquivalence M ↔ IsFuzzyQuasiOrder M ∧ IsSymmetric M := Iff.rfl

/-- Reflexivity is equivalent to `I ≤ M`. -/
theorem isReflexive_iff_fuzzyOne_le [DecidableEq n] {M : n → n → L} :
    IsReflexive M ↔ fuzzyOne ≤ M := by
  constructor
  · intro h i j
    rw [fuzzyOne_apply]
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [hij]
  · intro h i
    have hi := h i i
    rw [fuzzyOne_apply] at hi
    simpa using hi

/-- Entrywise characterization of transitivity. -/
theorem isTransitive_iff {M : n → n → L} :
    IsTransitive M ↔ ∀ i s j, M i s * M s j ≤ M i j := by
  constructor
  · intro h i s j
    exact (le_iSup_of_le s le_rfl).trans (h i j)
  · intro h i j
    rw [fuzzyMatMul_apply]
    exact iSup_le fun s ↦ h i s j

/-- Transpose preserves fuzzy quasi-orders. -/
theorem isFuzzyQuasiOrder_transpose_iff {Q : n → n → L} :
    IsFuzzyQuasiOrder (fuzzyTranspose Q) ↔ IsFuzzyQuasiOrder Q := by
  constructor
  · rintro ⟨hrefl, htrans⟩
    refine ⟨hrefl, ?_⟩
    change fuzzyMatMul Q Q ≤ Q
    rw [← fuzzyTranspose_le_iff, fuzzyTranspose_fuzzyMatMul]
    exact htrans
  · rintro ⟨hrefl, htrans⟩
    refine ⟨hrefl, ?_⟩
    change fuzzyMatMul (fuzzyTranspose Q) (fuzzyTranspose Q) ≤ fuzzyTranspose Q
    rw [← fuzzyTranspose_fuzzyMatMul]
    exact fuzzyTranspose_mono htrans

end QuasiOrderDefs

section QuasiOrderLaws

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
variable {m n p : Type*}

/-- A reflexive matrix satisfies `N ≤ M · N`. -/
theorem le_fuzzyMatMul_of_isReflexive {M : n → n → L} (hM : IsReflexive M) (N : n → p → L) :
    N ≤ fuzzyMatMul M N := fun i j ↦ by
  rw [fuzzyMatMul_apply]
  calc N i j = 1 * N i j := (one_mul _).symm
    _ ≤ M i i * N i j := mul_le_mul_left (hM i) _
    _ ≤ ⨆ s, M i s * N s j := le_iSup_of_le i le_rfl

/-- A reflexive matrix satisfies `N ≤ N · M`. -/
theorem le_fuzzyMatMul_right_of_isReflexive {M : n → n → L} (hM : IsReflexive M)
    (N : m → n → L) :
    N ≤ fuzzyMatMul N M := fun i j ↦ by
  rw [fuzzyMatMul_apply]
  calc N i j = N i j * 1 := (mul_one _).symm
    _ ≤ N i j * M j j := mul_le_mul_right (hM j) _
    _ ≤ ⨆ s, N i s * M s j := le_iSup_of_le j le_rfl

/-- A reflexive matrix satisfies `β ≤ M · β`. -/
theorem le_fuzzyMatVecMul_of_isReflexive {M : n → n → L} (hM : IsReflexive M) (β : n → L) :
    β ≤ fuzzyMatVecMul M β := fun i ↦ by
  rw [fuzzyMatVecMul_apply]
  calc β i = 1 * β i := (one_mul _).symm
    _ ≤ M i i * β i := mul_le_mul_left (hM i) _
    _ ≤ ⨆ s, M i s * β s := le_iSup_of_le i le_rfl

/-- A reflexive matrix satisfies `α ≤ α · M`. -/
theorem le_fuzzyVecMatMul_of_isReflexive {M : n → n → L} (hM : IsReflexive M) (α : n → L) :
    α ≤ fuzzyVecMatMul α M := fun j ↦ by
  rw [fuzzyVecMatMul_apply]
  calc α j = α j * 1 := (mul_one _).symm
    _ ≤ α j * M j j := mul_le_mul_right (hM j) _
    _ ≤ ⨆ s, α s * M s j := le_iSup_of_le j le_rfl

/-- Every fuzzy quasi-order matrix is idempotent: `Q · Q = Q`. -/
theorem IsFuzzyQuasiOrder.mul_self {Q : n → n → L} (hQ : IsFuzzyQuasiOrder Q) :
    fuzzyMatMul Q Q = Q :=
  le_antisymm hQ.2 (le_fuzzyMatMul_of_isReflexive hQ.1 Q)

/-- The infimum of any family of fuzzy quasi-order matrices is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_iInf {ι : Sort*} {f : ι → n → n → L}
    (hf : ∀ i, IsFuzzyQuasiOrder (f i)) :
    IsFuzzyQuasiOrder (⨅ i, f i) := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · simp only [iInf_apply]
    exact le_iInf fun i ↦ (hf i).1 a
  · intro a b
    simp only [fuzzyMatMul_apply, iInf_apply]
    refine le_iInf fun i ↦ iSup_le fun s ↦ ?_
    exact (mul_le_mul' (iInf_le (fun j ↦ f j a s) i) (iInf_le (fun j ↦ f j s b) i)).trans
      ((isTransitive_iff.mp (hf i).2) a s b)

/-- The meet of two fuzzy quasi-order matrices is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_inf {P Q : n → n → L}
    (hP : IsFuzzyQuasiOrder P) (hQ : IsFuzzyQuasiOrder Q) :
    IsFuzzyQuasiOrder (P ⊓ Q) := by
  refine ⟨fun a ↦ le_inf (hP.1 a) (hQ.1 a), ?_⟩
  exact le_inf
    ((fuzzyMatMul_mono inf_le_left inf_le_left).trans hP.2)
    ((fuzzyMatMul_mono inf_le_right inf_le_right).trans hQ.2)

/-- For any vector `α`, the left residual `α / α` is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_vecLeftRes_self (α : n → L) :
    IsFuzzyQuasiOrder (fuzzyVecLeftRes α α) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [fuzzyVecLeftRes_apply, Quantale.leftMulResiduation_le_iff_mul_le, one_mul]
  · change fuzzyMatMul (fuzzyVecLeftRes α α) (fuzzyVecLeftRes α α) ≤ fuzzyVecLeftRes α α
    rw [← fuzzyMatVecMul_le_iff_le_vecLeftRes, ← fuzzyMatVecMul_assoc]
    exact (fuzzyMatVecMul_mono le_rfl (fuzzyVecLeftRes_fuzzyMatVecMul_le α α)).trans
      (fuzzyVecLeftRes_fuzzyMatVecMul_le α α)

/-- For any vector `α`, the right residual `α \ α` is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_vecRightRes_self (α : n → L) :
    IsFuzzyQuasiOrder (fuzzyVecRightRes α α) := by
  rw [← isFuzzyQuasiOrder_transpose_iff, fuzzyTranspose_vecRightRes]
  exact isFuzzyQuasiOrder_vecLeftRes_self α

/-- If `Q` is a fuzzy quasi-order matrix, then `(δ · Q) / δ` is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_leftRes_mul (δ : n → n → L) {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    IsFuzzyQuasiOrder (fuzzyLeftRes (fuzzyMatMul δ Q) δ) := by
  set M := fuzzyLeftRes (fuzzyMatMul δ Q) δ
  have hMδ : fuzzyMatMul M δ ≤ fuzzyMatMul δ Q := fuzzyLeftRes_fuzzyMatMul_le _ _
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [M]
    rw [fuzzyLeftRes_apply]
    refine le_iInf fun k ↦ ?_
    rw [Quantale.leftMulResiduation_le_iff_mul_le, one_mul]
    exact le_fuzzyMatMul_right_of_isReflexive hQ.1 δ i k
  · change fuzzyMatMul M M ≤ M
    rw [← fuzzyMatMul_le_iff_le_leftRes, fuzzyMatMul_assoc]
    calc fuzzyMatMul M (fuzzyMatMul M δ)
        ≤ fuzzyMatMul M (fuzzyMatMul δ Q) := fuzzyMatMul_mono le_rfl hMδ
      _ = fuzzyMatMul (fuzzyMatMul M δ) Q := (fuzzyMatMul_assoc M δ Q).symm
      _ ≤ fuzzyMatMul (fuzzyMatMul δ Q) Q := fuzzyMatMul_mono hMδ le_rfl
      _ = fuzzyMatMul δ (fuzzyMatMul Q Q) := fuzzyMatMul_assoc δ Q Q
      _ = fuzzyMatMul δ Q := by rw [hQ.mul_self]

/-- If `Q` is a fuzzy quasi-order matrix, then `δ \ (Q · δ)` is a fuzzy quasi-order matrix. -/
theorem isFuzzyQuasiOrder_rightRes_mul (δ : n → n → L) {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    IsFuzzyQuasiOrder (fuzzyRightRes δ (fuzzyMatMul Q δ)) := by
  rw [← isFuzzyQuasiOrder_transpose_iff, fuzzyTranspose_rightRes, fuzzyTranspose_fuzzyMatMul]
  exact isFuzzyQuasiOrder_leftRes_mul (fuzzyTranspose δ)
    (isFuzzyQuasiOrder_transpose_iff.mpr hQ)

/-- Two states have the same row in a fuzzy quasi-order matrix `Q` iff `1 ≤ Q i j` and
`1 ≤ Q j i`. -/
theorem IsFuzzyQuasiOrder.row_eq_iff {Q : n → n → L} (hQ : IsFuzzyQuasiOrder Q) (i j : n) :
    Q i = Q j ↔ 1 ≤ Q i j ∧ 1 ≤ Q j i := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]; exact hQ.1 j
    · rw [← h]; exact hQ.1 i
  · rintro ⟨hij, hji⟩
    funext k
    apply le_antisymm
    · calc Q i k = 1 * Q i k := (one_mul _).symm
        _ ≤ Q j i * Q i k := mul_le_mul_left hji _
        _ ≤ Q j k := isTransitive_iff.mp hQ.2 j i k
    · calc Q j k = 1 * Q j k := (one_mul _).symm
        _ ≤ Q i j * Q j k := mul_le_mul_left hij _
        _ ≤ Q i k := isTransitive_iff.mp hQ.2 i j k

/-- In a fuzzy quasi-order matrix `Q`, two indices have equal rows iff they have equal columns. -/
theorem IsFuzzyQuasiOrder.row_eq_iff_col_eq {Q : n → n → L} (hQ : IsFuzzyQuasiOrder Q) (i j : n) :
    Q i = Q j ↔ fuzzyTranspose Q i = fuzzyTranspose Q j := by
  rw [hQ.row_eq_iff, (isFuzzyQuasiOrder_transpose_iff.mpr hQ).row_eq_iff]
  exact and_comm

end QuasiOrderLaws

/-! ### Row/column counts, canonical representatives, and factorization `Q = Q_c · Q_r` -/

section DistinctRows

variable {L m n : Type*}

/-- The number `d(Q)` of distinct row vectors of a fuzzy matrix `Q`. -/
noncomputable def distinctRowCount (Q : m → n → L) : ℕ :=
  (Set.range Q).ncard

/-- The number of distinct column vectors of a fuzzy matrix `Q`. -/
noncomputable def distinctColCount (Q : m → n → L) : ℕ :=
  distinctRowCount (fuzzyTranspose Q)

/-- Computable formula for `distinctRowCount` when row equality is decidable. -/
theorem distinctRowCount_eq_card_image [Fintype m] [DecidableEq (n → L)] (Q : m → n → L) :
    distinctRowCount Q = (Finset.univ.image Q).card := by
  rw [distinctRowCount, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
    Set.ncard_coe_finset]

/-- The number of distinct rows does not exceed the number of states. -/
theorem distinctRowCount_le_card [Fintype m] (Q : m → n → L) :
    distinctRowCount Q ≤ Fintype.card m := by
  classical
  rw [distinctRowCount_eq_card_image]
  simpa using Finset.card_image_le (s := (Finset.univ : Finset m)) (f := Q)

/-- The finset of smallest indices of all pairwise distinct rows of `Q`. -/
noncomputable def distinctRowReps [Fintype m] [LinearOrder m] (Q : m → n → L) : Finset m := by
  classical exact Finset.univ.filter fun i ↦ ∀ j : m, Q j = Q i → i ≤ j

/-- The finset of smallest indices of all pairwise distinct columns of `Q`. -/
noncomputable def distinctColReps [Fintype n] [LinearOrder n] (Q : m → n → L) : Finset n :=
  distinctRowReps (fuzzyTranspose Q)

/-- Membership in `distinctRowReps Q`. -/
theorem mem_distinctRowReps [Fintype m] [LinearOrder m] {Q : m → n → L} {i : m} :
    i ∈ distinctRowReps Q ↔ ∀ j : m, Q j = Q i → i ≤ j := by
  classical
  simp [distinctRowReps]

/-- Every row of `Q` is represented by a unique index in `distinctRowReps Q`. -/
theorem exists_rep_row_eq [Fintype m] [LinearOrder m] (Q : m → n → L) (i : m) :
    ∃ r ∈ distinctRowReps Q, Q r = Q i := by
  classical
  let s : Finset m := Finset.univ.filter fun j ↦ Q j = Q i
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  refine ⟨s.min' hs, mem_distinctRowReps.mpr fun j hj ↦ ?_, ?_⟩
  · have hmin : Q (s.min' hs) = Q i := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    exact Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.trans hmin⟩)
  · exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2

/-- The cardinality of `distinctRowReps Q` equals `distinctRowCount Q`. -/
theorem card_distinctRowReps [Fintype m] [LinearOrder m] (Q : m → n → L) :
    (distinctRowReps Q).card = distinctRowCount Q := by
  classical
  rw [distinctRowCount_eq_card_image]
  refine Finset.card_bij (fun i _ ↦ Q i) ?_ ?_ ?_
  · intro i _; exact Finset.mem_image_of_mem Q (Finset.mem_univ i)
  · intro i₁ hi₁ i₂ hi₂ heq
    exact le_antisymm
      (mem_distinctRowReps.mp hi₁ i₂ heq.symm)
      (mem_distinctRowReps.mp hi₂ i₁ heq)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    rcases exists_rep_row_eq Q i with ⟨r, hr, hQr⟩
    exact ⟨r, hr, hQr⟩

/-- Strictly increasing enumeration `i_1 < ... < i_k` of the smallest indices of distinct rows of
`Q`. -/
noncomputable def rowRepIndex [Fintype m] [LinearOrder m] (Q : m → n → L) :
    Fin (distinctRowCount Q) ↪o m :=
  (distinctRowReps Q).orderEmbOfFin (card_distinctRowReps Q)

/-- The `k × n` matrix `Q_r` formed by the rows `i_1, ..., i_k` of `Q`. -/
noncomputable def rowSubmatrix [Fintype m] [LinearOrder m] (Q : m → n → L) :
    Fin (distinctRowCount Q) → n → L :=
  fun t j ↦ Q (rowRepIndex Q t) j

/-- The `n × k` matrix `Q_c` formed by the columns `i_1, ..., i_k` of `Q`. -/
noncomputable def colSubmatrix [Fintype n] [LinearOrder n] (Q : n → n → L) :
    n → Fin (distinctRowCount Q) → L :=
  fun i t ↦ Q i (rowRepIndex Q t)

/-- Every state index `i` has a canonical representative index `t : Fin (distinctRowCount Q)` with
the same row in `Q`. -/
theorem exists_rowRepIndex_eq [Fintype m] [LinearOrder m] (Q : m → n → L) (i : m) :
    ∃ t : Fin (distinctRowCount Q), Q (rowRepIndex Q t) = Q i := by
  rcases exists_rep_row_eq Q i with ⟨r, hr, hQr⟩
  have hmem : r ∈ Set.range (rowRepIndex Q) := by
    rw [rowRepIndex, Finset.range_orderEmbOfFin]
    exact hr
  rcases hmem with ⟨t, rfl⟩
  exact ⟨t, hQr⟩

end DistinctRows

section Factorization

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
variable {m n : Type*}

/-- Larger fuzzy quasi-orders have at most as many distinct rows (`Q ≤ Q' → d(Q') ≤ d(Q)`). -/
theorem distinctRowCount_anti_of_isFuzzyQuasiOrder [Finite n] {Q Q' : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) (hQ' : IsFuzzyQuasiOrder Q') (hle : Q ≤ Q') :
    distinctRowCount Q' ≤ distinctRowCount Q := by
  classical
  let := Fintype.ofFinite n
  rw [distinctRowCount_eq_card_image, distinctRowCount_eq_card_image]
  have hfac : ∀ i j : n, Q i = Q j → Q' i = Q' j := by
    intro i j hij
    rw [hQ.row_eq_iff] at hij
    rw [hQ'.row_eq_iff]
    exact ⟨hij.1.trans (hle i j), hij.2.trans (hle j i)⟩
  let g : (n → L) → (n → L) := fun r ↦
    if h : ∃ i : n, Q i = r then Q' h.choose else r
  have hsub : Finset.univ.image Q' ⊆ (Finset.univ.image Q).image g := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    refine Finset.mem_image.mpr ⟨Q i, Finset.mem_image_of_mem Q (Finset.mem_univ i), ?_⟩
    have hex : ∃ j : n, Q j = Q i := ⟨i, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hfac hex.choose i hex.choose_spec
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- For a fuzzy quasi-order matrix `Q`, the smallest indices of distinct rows coincide with the
smallest indices of distinct columns (Section 3, citing `[ICST.15, SCI.14]`). -/
theorem distinctRowReps_eq_distinctColReps [Fintype n] [LinearOrder n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    distinctRowReps Q = distinctColReps Q := by
  ext i
  simp only [distinctColReps, mem_distinctRowReps]
  exact ⟨fun h j hj ↦ h j ((hQ.row_eq_iff_col_eq j i).mpr hj),
    fun h j hj ↦ h j ((hQ.row_eq_iff_col_eq j i).mp hj)⟩

/-- Every fuzzy quasi-order matrix has the same number of distinct rows and distinct columns. -/
theorem distinctRowCount_eq_distinctColCount [Finite n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    distinctRowCount Q = distinctColCount Q := by
  classical
  let := Fintype.ofFinite n
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let : LinearOrder n := LinearOrder.lift' e e.injective
  rw [distinctColCount, ← card_distinctRowReps Q, ← card_distinctRowReps (fuzzyTranspose Q)]
  exact congrArg Finset.card (distinctRowReps_eq_distinctColReps hQ)

/-- Transposing a fuzzy quasi-order matrix preserves its number of distinct rows. -/
theorem distinctRowCount_fuzzyTranspose [Finite n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    distinctRowCount (fuzzyTranspose Q) = distinctRowCount Q :=
  (distinctRowCount_eq_distinctColCount hQ).symm

/-- Canonical factorization `Q = Q_c · Q_r` for any fuzzy quasi-order matrix `Q` (Section 3,
citing `[SCB.18, Theorem 4.1]`). -/
theorem fuzzyMatMul_colSubmatrix_rowSubmatrix [Fintype n] [LinearOrder n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    fuzzyMatMul (colSubmatrix Q) (rowSubmatrix Q) = Q := by
  funext i j
  apply le_antisymm
  · rw [fuzzyMatMul_apply]
    refine iSup_le fun t ↦ ?_
    exact isTransitive_iff.mp hQ.2 i (rowRepIndex Q t) j
  · rcases exists_rowRepIndex_eq Q i with ⟨t, ht⟩
    have hcol : fuzzyTranspose Q (rowRepIndex Q t) = fuzzyTranspose Q i :=
      (hQ.row_eq_iff_col_eq _ _).mp ht
    have hdiag : 1 ≤ Q i (rowRepIndex Q t) := by
      have : Q i (rowRepIndex Q t) = Q i i := congr_fun hcol i
      rw [this]
      exact hQ.1 i
    have hrow : Q (rowRepIndex Q t) j = Q i j := congr_fun ht j
    rw [fuzzyMatMul_apply]
    calc Q i j = 1 * Q i j := (one_mul _).symm
      _ ≤ Q i (rowRepIndex Q t) * Q (rowRepIndex Q t) j := by
        rw [hrow]; exact mul_le_mul_left hdiag _
      _ ≤ ⨆ s, colSubmatrix Q i s * rowSubmatrix Q s j :=
        le_iSup_of_le t le_rfl

/-- `M` admits an `r`-factorization if `M = M_L · M_R` for matrices of sizes `m × r` and `r × n`. -/
def HasFactorization (M : m → n → L) (r : ℕ) : Prop :=
  ∃ (M_L : m → Fin r → L) (M_R : Fin r → n → L), M = fuzzyMatMul M_L M_R

/-- Schein's rank (factor rank) `ϱ(M)` of a fuzzy matrix `M`. -/
noncomputable def scheinRank (M : m → n → L) : ℕ :=
  sInf {r : ℕ | HasFactorization M r}

/-- Every fuzzy matrix on a finite row set `m` admits a `|m|`-factorization. -/
theorem hasFactorization_card [Fintype m] (M : m → n → L) :
    HasFactorization M (Fintype.card m) := by
  classical
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  refine ⟨fun i t ↦ if e i = t then 1 else ⊥, fun t j ↦ M (e.symm t) j, ?_⟩
  funext i j
  rw [fuzzyMatMul_apply]
  apply le_antisymm
  · exact le_iSup_of_le (e i) (by simp)
  · refine iSup_le fun t ↦ ?_
    by_cases h : e i = t
    · subst h; simp
    · simp [h]

/-- For every fuzzy quasi-order matrix `Q`, `Q = Q_c · Q_r` is a `d(Q)`-factorization. -/
theorem hasFactorization_distinctRowCount [Finite n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    HasFactorization Q (distinctRowCount Q) := by
  classical
  let := Fintype.ofFinite n
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let : LinearOrder n := LinearOrder.lift' e e.injective
  exact ⟨colSubmatrix Q, rowSubmatrix Q, (fuzzyMatMul_colSubmatrix_rowSubmatrix hQ).symm⟩

/-- For every fuzzy quasi-order matrix `Q`, Schein's rank satisfies `ϱ(Q) ≤ d(Q)` (Section 2). -/
theorem scheinRank_le_distinctRowCount [Finite n] {Q : n → n → L}
    (hQ : IsFuzzyQuasiOrder Q) :
    scheinRank Q ≤ distinctRowCount Q :=
  Nat.sInf_le (hasFactorization_distinctRowCount hQ)

/-- If `1 = ⊤`, `L` is nontrivial, and `a ⊔ b = 1 → a = 1 ∨ b = 1`, then every fuzzy quasi-order
matrix `Q` satisfies `ϱ(Q) = d(Q)` (Section 2, citing `[SCB.18]`). -/
theorem scheinRank_eq_distinctRowCount_of_joinPrime_one [Finite n] [Nontrivial L]
    (h1top : (1 : L) = ⊤) (hprime : ∀ a b : L, a ⊔ b = 1 → a = 1 ∨ b = 1)
    {Q : n → n → L} (hQ : IsFuzzyQuasiOrder Q) :
    scheinRank Q = distinctRowCount Q := by
  classical
  let := Fintype.ofFinite n
  apply le_antisymm (scheinRank_le_distinctRowCount hQ)
  have hne : {r : ℕ | HasFactorization Q r}.Nonempty := ⟨distinctRowCount Q,
    hasFactorization_distinctRowCount hQ⟩
  refine le_csInf hne ?_
  rintro r ⟨M_L, M_R, hfac⟩
  have hiSup_eq_one : ∀ (f : Fin r → L), (⨆ t, f t) = 1 → ∃ t, f t = 1 := by
    intro f hf
    have hfin : (Finset.univ.sup f) = 1 := by
      simpa [Finset.sup_eq_iSup] using hf
    have hbot_ne_one : (⊥ : L) ≠ 1 := by
      rw [h1top]; exact bot_ne_top
    have : ∀ (s : Finset (Fin r)), s.sup f = 1 → ∃ t ∈ s, f t = 1 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro h; exact absurd h hbot_ne_one
      · intro a s _ ih hs
        rw [Finset.sup_insert] at hs
        rcases hprime _ _ hs with ha | hs'
        · exact ⟨a, Finset.mem_insert_self a s, ha⟩
        · rcases ih hs' with ⟨t, ht, hft⟩
          exact ⟨t, Finset.mem_insert_of_mem ht, hft⟩
    rcases this Finset.univ hfin with ⟨t, -, hft⟩
    exact ⟨t, hft⟩
  have hmul_eq_one : ∀ a b : L, a * b = 1 → a = 1 ∧ b = 1 := by
    intro a b hab
    have ha : a ≤ 1 := h1top ▸ le_top
    have hb : b ≤ 1 := h1top ▸ le_top
    refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
    · calc (1 : L) = a * b := hab.symm
        _ ≤ a * 1 := mul_le_mul_right hb a
        _ = a := mul_one a
    · calc (1 : L) = a * b := hab.symm
        _ ≤ 1 * b := mul_le_mul_left ha b
        _ = b := one_mul b
  have hex : ∀ i : n, ∃ t : Fin r, M_L i t = 1 ∧ M_R t i = 1 := by
    intro i
    have hdiag : (⨆ t : Fin r, M_L i t * M_R t i) = 1 := by
      have hle1 : (⨆ t : Fin r, M_L i t * M_R t i) ≤ 1 := h1top ▸ le_top
      have hge1 : 1 ≤ (⨆ t : Fin r, M_L i t * M_R t i) := by
        have := congr_fun (congr_fun hfac i) i
        rw [fuzzyMatMul_apply] at this
        rw [← this]
        exact hQ.1 i
      exact le_antisymm hle1 hge1
    rcases hiSup_eq_one _ hdiag with ⟨t, ht⟩
    exact ⟨t, hmul_eq_one _ _ ht⟩
  choose pick hL hR using hex
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let : LinearOrder n := LinearOrder.lift' e e.injective
  rw [← card_distinctRowReps Q]
  have hinj : Set.InjOn pick (distinctRowReps Q) := by
    intro i hi j hj hp
    have hij : 1 ≤ Q i j := by
      have h := congr_fun (congr_fun hfac i) j
      rw [h, fuzzyMatMul_apply]
      calc (1 : L) = M_L i (pick i) * M_R (pick j) j := by rw [hL i, hR j, one_mul]
        _ = M_L i (pick i) * M_R (pick i) j := by rw [hp]
        _ ≤ ⨆ t, M_L i t * M_R t j := le_iSup_of_le (pick i) le_rfl
    have hji : 1 ≤ Q j i := by
      have h := congr_fun (congr_fun hfac j) i
      rw [h, fuzzyMatMul_apply]
      calc (1 : L) = M_L j (pick j) * M_R (pick i) i := by rw [hL j, hR i, one_mul]
        _ = M_L j (pick j) * M_R (pick j) i := by rw [← hp]
        _ ≤ ⨆ t, M_L j t * M_R t i := le_iSup_of_le (pick j) le_rfl
    have hrow : Q i = Q j := (hQ.row_eq_iff i j).mpr ⟨hij, hji⟩
    exact le_antisymm
      (mem_distinctRowReps.mp hi j hrow.symm)
      (mem_distinctRowReps.mp hj i hrow)
  have hcard := Finset.card_le_card_of_injOn pick (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hcard

end Factorization

end Papers.arxiv_2309_02750
