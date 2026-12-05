module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Lingas, Mia Persson, "$(\min,+)$
   Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences",
   arXiv:2309.01136, https://arxiv.org/abs/2309.01136, DOI:
   https://doi.org/10.1016/j.tcs.2025.115158. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_01136/README.md.
-/

public import PaperLib.Order.Monotone.SubsequenceDecomposition
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Monotonicity Remarks for `arXiv:2309.01136`

This module defines the $(\min,+)$ and Boolean matrix products and vector convolutions, extreme
(minimum and maximum) witnesses, characteristic Boolean vectors and matrices, monotone/uniform/
sorted-group subsequence decompositions, and proves Remarks 1, 2, 4, and 5 of Lingas and Persson,
"$(\min,+)$ Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences"
(`arXiv:2309.01136`, Sections 2–4).

## Main definitions

* `semiringConv`, `intMinPlusMatMul`, `intMinPlusConv`, `boolMatMul`, `boolConv`: semiring,
  $(\min,+)$, and Boolean matrix products and vector convolutions.
* `IsMinMatWitnessMatrix`, `IsMaxMatWitnessMatrix`, `IsMinConvWitnessVec`,
  `IsMaxConvWitnessVec`: minimum and maximum witness specifications.
* `IsUniformOn`, `IsCovering`, `IsNonDecrDecomp`, `IsNonIncrDecomp`, `IsMonotoneDecomp`,
  `IsUniformDecomp`, `IsSortedGroupDecomp`, `HasDistinctValueBound`, `monCount`: subsequence
  decomposition predicates.

## Main results

* `toTropMatrix_mul_eq_intMinPlusMatMul`, `semiringConv_toTropVec_eq_intMinPlusConv`: bridges to
  Mathlib's `MinTropical (WithTop ℤ)` semiring.
* `intMinPlusMatMul_transpose`, `intMinPlusConv_comm`: transpose and commutativity identities.
* `remark1_nondecr`, `remark1_nonincr` (Remark 1).
* `remark2_nondecr`, `remark2_nonincr` (Remark 2).
* `remark4_nondecr_nonincr`, `remark4_nonincr_nondecr` (Remark 4).
* `remark5_sorted_groups` (Remark 5).
-/

public section

namespace Papers.arxiv_2309_01136

open PaperLib
open scoped Matrix

/-! ### Semiring, (min,+), and Boolean Matrix Products and Convolutions -/

/-- General semiring convolution of two `n`-dimensional vectors `a, b : Fin n → U`,
defined at index `k : Fin (2 * n - 1)` by
`⊕_{l ∈ [max(k - n + 1, 0), min(k, n - 1)]} a l ⊙ b (k - l)`. -/
def semiringConv {U : Type*} [AddCommMonoid U] [Mul U] {n : ℕ}
    (a b : Fin n → U) (k : Fin (2 * n - 1)) : U :=
  ∑ l : Fin n, if h : l.1 ≤ k.1 ∧ k.1 - l.1 < n then a l * b ⟨k.1 - l.1, h.2⟩ else 0

/-- The valid index set `{l : Fin n | l ≤ k ∧ k - l < n}` for coordinate `k` of an
`n`-dimensional vector convolution. -/
def convIndexSet (n : ℕ) (k : Fin (2 * n - 1)) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n => l.1 ≤ k.1 ∧ k.1 - l.1 < n

/-- Membership characterization for `convIndexSet`. -/
theorem mem_convIndexSet_iff {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} :
    l ∈ convIndexSet n k ↔ l.1 ≤ k.1 ∧ k.1 - l.1 < n := by
  simp [convIndexSet]

/-- Every convolution index set `convIndexSet n k` is nonempty (witnessed by `min k (n - 1)`). -/
theorem convIndexSet_nonempty {n : ℕ} (k : Fin (2 * n - 1)) :
    (convIndexSet n k).Nonempty := by
  have hk : k.1 < 2 * n - 1 := k.2
  have hn : 0 < n := by omega
  refine ⟨⟨if k.1 < n then k.1 else n - 1, by split_ifs <;> omega⟩, ?_⟩
  rw [mem_convIndexSet_iff]
  dsimp only
  split_ifs <;> omega

/-- The mate index `k - l` as an element of `Fin n` for `l ∈ convIndexSet n k`. -/
def convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} (hl : l ∈ convIndexSet n k) : Fin n :=
  ⟨k.1 - l.1, (mem_convIndexSet_iff.mp hl).2⟩

/-- Value characterization of `convMate`. -/
theorem val_convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} (hl : l ∈ convIndexSet n k) :
    (convMate hl).1 = k.1 - l.1 := by rfl

/-- Sum of an index and its convolution mate equals `k`. -/
theorem val_add_val_convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n}
    (hl : l ∈ convIndexSet n k) : l.1 + (convMate hl).1 = k.1 := by
  have h := (mem_convIndexSet_iff.mp hl).1
  rw [val_convMate]
  omega

/-- The mate index satisfies `convMate hl ∈ convIndexSet n k` with mate `l`. -/
theorem convMate_mem {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} (hl : l ∈ convIndexSet n k) :
    convMate hl ∈ convIndexSet n k := by
  rw [mem_convIndexSet_iff]
  have h := mem_convIndexSet_iff.mp hl
  simp only [convMate]
  omega

/-- Applying `convMate` twice recovers the original index `l`. -/
@[simp]
theorem convMate_convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n}
    (hl : l ∈ convIndexSet n k) : convMate (convMate_mem hl) = l := by
  have h := mem_convIndexSet_iff.mp hl
  apply Fin.ext
  simp only [convMate]
  omega

/-- Order-reversing property of `convMate`: `l₁ ≤ l₂ ↔ convMate hl₂ ≤ convMate hl₁`. -/
theorem convMate_le_convMate_iff {n : ℕ} {k : Fin (2 * n - 1)} {l₁ l₂ : Fin n}
    (hl₁ : l₁ ∈ convIndexSet n k) (hl₂ : l₂ ∈ convIndexSet n k) :
    convMate hl₂ ≤ convMate hl₁ ↔ l₁ ≤ l₂ := by
  have h₁ := mem_convIndexSet_iff.mp hl₁
  have h₂ := mem_convIndexSet_iff.mp hl₂
  simp only [Fin.le_def, convMate]
  omega

/-- The integer $(\min,+)$ matrix product of two `n × n` integer matrices (`0 < n`),
defined entrywise by `c_{i,j} = min_{k : Fin n} (A i k + B k j)`. -/
def intMinPlusMatMul {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k => A i k + B k j

/-- Entrywise lower bound for `intMinPlusMatMul`. -/
theorem intMinPlusMatMul_le {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i j k : Fin n) : intMinPlusMatMul hn A B i j ≤ A i k + B k j := by
  rw [intMinPlusMatMul, Matrix.of_apply]
  exact Finset.inf'_le (f := fun k => A i k + B k j) (Finset.mem_univ k)

/-- Every entry of `intMinPlusMatMul` is attained at some index `k : Fin n`. -/
theorem exists_eq_intMinPlusMatMul {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : ∃ k : Fin n, A i k + B k j = intMinPlusMatMul hn A B i j := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun k => A i k + B k j)
  exact ⟨k, hk.symm⟩

/-- Characterization of `intMinPlusMatMul` by lower bounds. -/
theorem le_intMinPlusMatMul_iff {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (x : ℤ) :
    x ≤ intMinPlusMatMul hn A B i j ↔ ∀ k : Fin n, x ≤ A i k + B k j := by
  simp [intMinPlusMatMul]

/-- Transpose identity `(A ⋆ B)ᵀ = Bᵀ ⋆ Aᵀ` for the integer $(\min,+)$ matrix product
(used in the proof of Theorem 2, `main.tex:726`). -/
theorem intMinPlusMatMul_transpose {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (intMinPlusMatMul hn A B)ᵀ = intMinPlusMatMul hn Bᵀ Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, intMinPlusMatMul, Matrix.of_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro k _
    have h := Finset.inf'_le (f := fun k => A j k + B k i) (Finset.mem_univ k)
    linarith
  · rw [Finset.le_inf'_iff]
    intro k _
    have h := Finset.inf'_le (f := fun k => B k i + A j k) (Finset.mem_univ k)
    linarith

/-- Embed an integer matrix into `MinTropical (WithTop ℤ)`. -/
def toTropMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i j => MinTropical.trop (A i j : WithTop ℤ)

/-- Bridge between `intMinPlusMatMul` and Mathlib's `Matrix.mul` over `MinTropical (WithTop ℤ)`. -/
theorem toTropMatrix_mul_eq_intMinPlusMatMul {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (toTropMatrix A * toTropMatrix B) i j =
      MinTropical.trop (intMinPlusMatMul hn A B i j : WithTop ℤ) := by
  rw [Matrix.mul_apply]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      ∑ k ∈ s, toTropMatrix A i k * toTropMatrix B k j =
        MinTropical.trop ((s.inf' hs fun k => A i k + B k j : ℤ) : WithTop ℤ) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.sum_singleton, Finset.inf'_singleton, toTropMatrix, Matrix.of_apply]
      rw [← MinTropical.trop_add, ← WithTop.coe_add]
    | cons a t hat ht ih =>
      rw [Finset.sum_cons, Finset.inf'_cons ht, ih]
      simp only [toTropMatrix, Matrix.of_apply]
      rw [← MinTropical.trop_add, ← WithTop.coe_add, WithTop.coe_min]
      rfl
  exact hsum Finset.univ hne

/-- The integer $(\min,+)$ vector convolution of `a, b : Fin n → ℤ`, defined at coordinate
`k : Fin (2 * n - 1)` by `c_k = min_{l ∈ convIndexSet n k} (a l + b (k - l))`. -/
def intMinPlusConv {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1)) : ℤ :=
  (convIndexSet n k).attach.inf' (Finset.Nonempty.attach (convIndexSet_nonempty k)) fun l =>
    a l.1 + b (convMate l.2)

/-- Entrywise lower bound for `intMinPlusConv`. -/
theorem intMinPlusConv_le {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1))
    {l : Fin n} (hl : l ∈ convIndexSet n k) :
    intMinPlusConv a b k ≤ a l + b (convMate hl) := by
  rw [intMinPlusConv]
  exact Finset.inf'_le (s := (convIndexSet n k).attach)
    (f := fun p : {x // x ∈ convIndexSet n k} => a p.1 + b (convMate p.2))
    (Finset.mem_attach _ ⟨l, hl⟩)

/-- Every coordinate of `intMinPlusConv` is attained at some valid index `l ∈ convIndexSet n k`. -/
theorem exists_eq_intMinPlusConv {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1)) :
    ∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l + b (convMate hl) = intMinPlusConv a b k := by
  obtain ⟨⟨l, hl⟩, -, h⟩ := Finset.exists_mem_eq_inf'
    (Finset.Nonempty.attach (convIndexSet_nonempty k))
    (fun p : {x // x ∈ convIndexSet n k} => a p.1 + b (convMate p.2))
  exact ⟨l, hl, h.symm⟩

/-- Characterization of `intMinPlusConv` by lower bounds. -/
theorem le_intMinPlusConv_iff {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1)) (x : ℤ) :
    x ≤ intMinPlusConv a b k ↔ ∀ (l : Fin n) (hl : l ∈ convIndexSet n k),
      x ≤ a l + b (convMate hl) := by
  simp only [intMinPlusConv, Finset.le_inf'_iff, Finset.mem_attach, Subtype.forall,
    forall_true_left]

/-- Commutativity `a ⋆ b = b ⋆ a` of the integer $(\min,+)$ vector convolution
(used in the proof of Theorem 5, `main.tex:1163`). -/
theorem intMinPlusConv_comm {n : ℕ} (a b : Fin n → ℤ) :
    intMinPlusConv a b = intMinPlusConv b a := by
  funext k
  refine le_antisymm ?_ ?_
  · rw [le_intMinPlusConv_iff]
    intro l hl
    have h := intMinPlusConv_le a b k (convMate_mem hl)
    rw [convMate_convMate] at h
    linarith
  · rw [le_intMinPlusConv_iff]
    intro l hl
    have h := intMinPlusConv_le b a k (convMate_mem hl)
    rw [convMate_convMate] at h
    linarith

/-- Embed an integer vector into `MinTropical (WithTop ℤ)`. -/
def toTropVec {n : ℕ} (a : Fin n → ℤ) : Fin n → MinTropical (WithTop ℤ) :=
  fun i => MinTropical.trop (a i : WithTop ℤ)

/-- Bridge between `intMinPlusConv` and `semiringConv` over `MinTropical (WithTop ℤ)`. -/
theorem semiringConv_toTropVec_eq_intMinPlusConv {n : ℕ} (a b : Fin n → ℤ)
    (k : Fin (2 * n - 1)) :
    semiringConv (toTropVec a) (toTropVec b) k =
      MinTropical.trop (intMinPlusConv a b k : WithTop ℤ) := by
  classical
  have hfilter : semiringConv (toTropVec a) (toTropVec b) k =
      ∑ l ∈ convIndexSet n k,
        if hl : l ∈ convIndexSet n k then toTropVec a l * toTropVec b (convMate hl) else 0 := by
    rw [semiringConv, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun l : Fin n => l ∈ convIndexSet n k)]
    have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n => l ∉ convIndexSet n k),
        (if h : l.1 ≤ k.1 ∧ k.1 - l.1 < n then toTropVec a l * toTropVec b ⟨k.1 - l.1, h.2⟩
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hnot : l ∉ convIndexSet n k := (Finset.mem_filter.mp hl).2
      rw [mem_convIndexSet_iff] at hnot
      simp [hnot]
    rw [hzero, add_zero]
    have hset : Finset.univ.filter (fun l : Fin n => l ∈ convIndexSet n k) = convIndexSet n k := by
      ext l
      simp
    rw [hset]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hcond : l.1 ≤ k.1 ∧ k.1 - l.1 < n := mem_convIndexSet_iff.mp hl
    simp [hl, hcond, convMate]
  rw [hfilter, ← Finset.sum_attach (convIndexSet n k)]
  have hsum : ∀ (s : Finset {x : Fin n // x ∈ convIndexSet n k}) (hs : s.Nonempty),
      ∑ p ∈ s, toTropVec a p.1 * toTropVec b (convMate p.2) =
        MinTropical.trop ((s.inf' hs fun p => a p.1 + b (convMate p.2) : ℤ) : WithTop ℤ) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton p =>
      simp only [Finset.sum_singleton, Finset.inf'_singleton, toTropVec]
      rw [← MinTropical.trop_add, ← WithTop.coe_add]
    | cons p t hpt ht ih =>
      rw [Finset.sum_cons, Finset.inf'_cons ht, ih]
      simp only [toTropVec]
      rw [← MinTropical.trop_add, ← WithTop.coe_add, WithTop.coe_min]
      rfl
  have hEq : ∑ p ∈ (convIndexSet n k).attach,
      (if hl : p.1 ∈ convIndexSet n k then toTropVec a p.1 * toTropVec b (convMate hl) else 0) =
      ∑ p ∈ (convIndexSet n k).attach, toTropVec a p.1 * toTropVec b (convMate p.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [p.2]
  rw [hEq]
  exact hsum _ (Finset.Nonempty.attach (convIndexSet_nonempty k))

/-- Boolean matrix product of two `n × n` Boolean matrices (`(A ⋆ B) i j ↔ ∃ k, A i k ∧ B k j`). -/
def boolMatMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j => decide (∃ k : Fin n, A i k = true ∧ B k j = true)

/-- Characterization of `boolMatMul`. -/
theorem boolMatMul_eq_true_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) :
    boolMatMul A B i j = true ↔ ∃ k : Fin n, A i k = true ∧ B k j = true := by
  simp [boolMatMul]

/-- Boolean vector convolution of two `n`-dimensional Boolean vectors. -/
def boolConv {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) : Bool :=
  decide (∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true)

/-- Characterization of `boolConv`. -/
theorem boolConv_eq_true_iff {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    boolConv a b k = true ↔
      ∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true := by
  simp [boolConv]

/-- Ring-cast formula for `semiringConv` on integer vectors. -/
theorem intCast_semiringConv {R : Type*} [Ring R] {n : ℕ} (p q : Fin n → ℤ)
    (k : Fin (2 * n - 1)) :
    ((semiringConv p q k : ℤ) : R) =
      ∑ l : Fin n,
        if h : l.1 ≤ k.1 ∧ k.1 - l.1 < n then (p l : R) * (q ⟨k.1 - l.1, h.2⟩ : R) else 0 := by
  rw [semiringConv, Int.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- `semiringConv` of `{0, 1}` indicator vectors counts the number of Boolean convolution
witnesses at coordinate `k`. -/
theorem semiringConv_boolIndicator {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    semiringConv (fun l => if a l then (1 : ℤ) else 0)
      (fun l => if b l then (1 : ℤ) else 0) k =
      ((Finset.univ.filter fun l : Fin n =>
        ∃ hl : l ∈ convIndexSet n k, a l = true ∧ b (convMate hl) = true).card : ℤ) := by
  rw [semiringConv, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.1 ≤ k.1 ∧ k.1 - l.1 < n
  · have hmem : l ∈ convIndexSet n k := mem_convIndexSet_iff.mpr hl
    have hbeq : b ⟨k.1 - l.1, hl.2⟩ = b (convMate hmem) := rfl
    by_cases hal : a l = true
    · by_cases hbl : b (convMate hmem) = true
      · simp [hl, hbeq, hal, hbl, hmem]
      · have hbf : b (convMate hmem) = false := Bool.eq_false_iff.mpr hbl
        simp [hl, hbeq, hal, hbf]
    · have haf : a l = false := Bool.eq_false_iff.mpr hal
      simp [hl, haf]
  · have hnot : l ∉ convIndexSet n k := fun hm => hl (mem_convIndexSet_iff.mp hm)
    simp [hl, hnot]

/-! ### Extreme Witnesses for Boolean Matrix Product and Boolean Vector Convolution -/

/-- Index `k` is a witness for entry `(i, j)` of the Boolean matrix product of `A` and `B`. -/
@[expose] def IsMatWitness {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) (i j k : Fin n) : Prop :=
  A i k = true ∧ B k j = true

/-- Characterization of `IsMatWitness`. -/
theorem isMatWitness_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) (i j k : Fin n) :
    IsMatWitness A B i j k ↔ A i k = true ∧ B k j = true := by rfl

/-- Index `k` is the minimum witness for entry `(i, j)` of the Boolean matrix product. -/
@[expose] def IsMinMatWitness {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) (i j k : Fin n) : Prop :=
  IsMatWitness A B i j k ∧ ∀ k' : Fin n, IsMatWitness A B i j k' → k ≤ k'

/-- Index `k` is the maximum witness for entry `(i, j)` of the Boolean matrix product. -/
@[expose] def IsMaxMatWitness {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) (i j k : Fin n) : Prop :=
  IsMatWitness A B i j k ∧ ∀ k' : Fin n, IsMatWitness A B i j k' → k' ≤ k

/-- Matrix `W` solves the minimum witness problem for Boolean matrix product `A`, `B`. -/
@[expose] def IsMinMatWitnessMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool)
    (W : Matrix (Fin n) (Fin n) (Option (Fin n))) : Prop :=
  ∀ i j : Fin n,
    (W i j = none ↔ ∀ k : Fin n, ¬IsMatWitness A B i j k) ∧
    (∀ k : Fin n, W i j = some k → IsMinMatWitness A B i j k)

/-- Matrix `W` solves the maximum witness problem for Boolean matrix product `A`, `B`. -/
@[expose] def IsMaxMatWitnessMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool)
    (W : Matrix (Fin n) (Fin n) (Option (Fin n))) : Prop :=
  ∀ i j : Fin n,
    (W i j = none ↔ ∀ k : Fin n, ¬IsMatWitness A B i j k) ∧
    (∀ k : Fin n, W i j = some k → IsMaxMatWitness A B i j k)

/-- Index `l ∈ convIndexSet n k` is a witness for coordinate `k` of the Boolean convolution. -/
@[expose] def IsConvWitness {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) (l : Fin n) : Prop :=
  ∃ hl : l ∈ convIndexSet n k, a l = true ∧ b (convMate hl) = true

/-- Index `l` is the minimum witness for coordinate `k` of the Boolean convolution. -/
@[expose] def IsMinConvWitness {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) (l : Fin n) :
    Prop :=
  IsConvWitness a b k l ∧ ∀ l' : Fin n, IsConvWitness a b k l' → l ≤ l'

/-- Index `l` is the maximum witness for coordinate `k` of the Boolean convolution. -/
@[expose] def IsMaxConvWitness {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) (l : Fin n) :
    Prop :=
  IsConvWitness a b k l ∧ ∀ l' : Fin n, IsConvWitness a b k l' → l' ≤ l

/-- Vector `w` solves the minimum witness problem for Boolean convolution `a`, `b`. -/
@[expose] def IsMinConvWitnessVec {n : ℕ} (a b : Fin n → Bool)
    (w : Fin (2 * n - 1) → Option (Fin n)) : Prop :=
  ∀ k : Fin (2 * n - 1),
    (w k = none ↔ ∀ l : Fin n, ¬IsConvWitness a b k l) ∧
    (∀ l : Fin n, w k = some l → IsMinConvWitness a b k l)

/-- Vector `w` solves the maximum witness problem for Boolean convolution `a`, `b`. -/
@[expose] def IsMaxConvWitnessVec {n : ℕ} (a b : Fin n → Bool)
    (w : Fin (2 * n - 1) → Option (Fin n)) : Prop :=
  ∀ k : Fin (2 * n - 1),
    (w k = none ↔ ∀ l : Fin n, ¬IsConvWitness a b k l) ∧
    (∀ l : Fin n, w k = some l → IsMaxConvWitness a b k l)

/-- If a witness exists for `(i, j)`, then a minimum witness matrix returns `some k`. -/
theorem IsMinMatWitnessMatrix.some_of_witness {n : ℕ} {A B : Matrix (Fin n) (Fin n) Bool}
    {W : Matrix (Fin n) (Fin n) (Option (Fin n))} (hW : IsMinMatWitnessMatrix A B W)
    {i j k₀ : Fin n} (hw : IsMatWitness A B i j k₀) :
    ∃ k : Fin n, W i j = some k ∧ IsMinMatWitness A B i j k := by
  cases h : W i j with
  | none =>
    exact ((hW i j).1.mp h k₀ hw).elim
  | some k =>
    exact ⟨k, rfl, (hW i j).2 k h⟩

/-- If a witness exists for `(i, j)`, then a maximum witness matrix returns `some k`. -/
theorem IsMaxMatWitnessMatrix.some_of_witness {n : ℕ} {A B : Matrix (Fin n) (Fin n) Bool}
    {W : Matrix (Fin n) (Fin n) (Option (Fin n))} (hW : IsMaxMatWitnessMatrix A B W)
    {i j k₀ : Fin n} (hw : IsMatWitness A B i j k₀) :
    ∃ k : Fin n, W i j = some k ∧ IsMaxMatWitness A B i j k := by
  cases h : W i j with
  | none =>
    exact ((hW i j).1.mp h k₀ hw).elim
  | some k =>
    exact ⟨k, rfl, (hW i j).2 k h⟩

/-- If a convolution witness exists for `k`, then a minimum witness vector returns `some l`. -/
theorem IsMinConvWitnessVec.some_of_witness {n : ℕ} {a b : Fin n → Bool}
    {w : Fin (2 * n - 1) → Option (Fin n)} (hw : IsMinConvWitnessVec a b w)
    {k : Fin (2 * n - 1)} {l₀ : Fin n} (hl : IsConvWitness a b k l₀) :
    ∃ l : Fin n, w k = some l ∧ IsMinConvWitness a b k l := by
  cases h : w k with
  | none =>
    exact ((hw k).1.mp h l₀ hl).elim
  | some l =>
    exact ⟨l, rfl, (hw k).2 l h⟩

/-- If a convolution witness exists for `k`, then a maximum witness vector returns `some l`. -/
theorem IsMaxConvWitnessVec.some_of_witness {n : ℕ} {a b : Fin n → Bool}
    {w : Fin (2 * n - 1) → Option (Fin n)} (hw : IsMaxConvWitnessVec a b w)
    {k : Fin (2 * n - 1)} {l₀ : Fin n} (hl : IsConvWitness a b k l₀) :
    ∃ l : Fin n, w k = some l ∧ IsMaxConvWitness a b k l := by
  cases h : w k with
  | none =>
    exact ((hw k).1.mp h l₀ hl).elim
  | some l =>
    exact ⟨l, rfl, (hw k).2 l h⟩

/-! ### Characteristic Boolean Vectors, Matrices, and Subsequence Decompositions -/

/-- Characteristic Boolean vector `char(S)` of an index subset `S : Finset (Fin n)`. -/
def charVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun k => decide (k ∈ S)

@[simp]
theorem charVec_eq_true_iff {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    charVec S k = true ↔ k ∈ S := by
  simp [charVec]

/-- Boolean matrix `A^o` whose `i`-th row is `char(D i o)`. -/
def charMatrixRows {n m : ℕ} (D : Fin n → Fin m → Finset (Fin n)) (o : Fin m) :
    Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i k => charVec (D i o) k

/-- Entrywise characterization of `charMatrixRows`. -/
@[simp]
theorem charMatrixRows_apply {n m : ℕ} (D : Fin n → Fin m → Finset (Fin n)) (o : Fin m)
    (i k : Fin n) : charMatrixRows D o i k = charVec (D i o) k := by
  simp [charMatrixRows]

/-- Boolean matrix `B^r` whose `j`-th column is `char(E j r)`. -/
def charMatrixCols {n m : ℕ} (E : Fin n → Fin m → Finset (Fin n)) (r : Fin m) :
    Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun k j => charVec (E j r) k

/-- Entrywise characterization of `charMatrixCols`. -/
@[simp]
theorem charMatrixCols_apply {n m : ℕ} (E : Fin n → Fin m → Finset (Fin n)) (r : Fin m)
    (k j : Fin n) : charMatrixCols E r k j = charVec (E j r) k := by
  simp [charMatrixCols]

/-- Witness characterization for `charMatrixRows` and `charMatrixCols`. -/
theorem isMatWitness_charMatrix_iff {n m_a m_b : ℕ}
    (Da : Fin n → Fin m_a → Finset (Fin n)) (Db : Fin n → Fin m_b → Finset (Fin n))
    (o : Fin m_a) (r : Fin m_b) (i j k : Fin n) :
    IsMatWitness (charMatrixRows Da o) (charMatrixCols Db r) i j k ↔
      k ∈ Da i o ∧ k ∈ Db j r := by
  simp [isMatWitness_iff]

/-- Equivalence of `IsMatWitness` between `charMatrixRows`/`charMatrixCols` and the single-row/
single-column matrices used in Remarks 1 and 2. -/
theorem isMatWitness_charMatrix_single_iff {n m_a m_b : ℕ}
    (Da : Fin n → Fin m_a → Finset (Fin n)) (Db : Fin n → Fin m_b → Finset (Fin n))
    (o : Fin m_a) (r : Fin m_b) (i j k : Fin n) :
    IsMatWitness (Matrix.of fun _ c => charVec (Da i o) c)
      (Matrix.of fun r' _ => charVec (Db j r) r') i j k ↔
    IsMatWitness (charMatrixRows Da o) (charMatrixCols Db r) i j k := by
  simp [isMatWitness_iff]

/-- A subsequence `S` of `f : Fin n → α` is uniform if `f` is constant on `S`. -/
@[expose] def IsUniformOn {α : Type*} {n : ℕ} (f : Fin n → α) (S : Finset (Fin n)) : Prop :=
  ∀ ⦃i : Fin n⦄, i ∈ S → ∀ ⦃j : Fin n⦄, j ∈ S → f i = f j

/-- A uniform subsequence is non-decreasing. -/
theorem IsUniformOn.monotoneOn {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α}
    {S : Finset (Fin n)} (h : IsUniformOn f S) : MonotoneOn f S := by
  intro i hi j hj _
  rw [h hi hj]

/-- A uniform subsequence is non-increasing. -/
theorem IsUniformOn.antitoneOn {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α}
    {S : Finset (Fin n)} (h : IsUniformOn f S) : AntitoneOn f S := by
  intro i hi j hj _
  rw [h hi hj]

/-- A family of index subsets `D : Fin m → Finset (Fin n)` covers `[n]`. -/
@[expose] def IsCovering {n m : ℕ} (D : Fin m → Finset (Fin n)) : Prop :=
  ∀ k : Fin n, ∃ o : Fin m, k ∈ D o

/-- Decomposition of `f` into `m` non-decreasing subsequences. -/
@[expose] def IsNonDecrDecomp {n m : ℕ} (f : Fin n → ℤ) (D : Fin m → Finset (Fin n)) : Prop :=
  IsCovering D ∧ ∀ o : Fin m, MonotoneOn f (D o)

/-- Decomposition of `f` into `m` non-increasing subsequences. -/
@[expose] def IsNonIncrDecomp {n m : ℕ} (f : Fin n → ℤ) (D : Fin m → Finset (Fin n)) : Prop :=
  IsCovering D ∧ ∀ o : Fin m, AntitoneOn f (D o)

/-- Decomposition of `f` into `m` monotone (each non-decreasing or non-increasing) subsequences. -/
@[expose] def IsMonotoneDecomp {n m : ℕ} (f : Fin n → ℤ) (D : Fin m → Finset (Fin n)) : Prop :=
  PaperLib.Order.IsMonotoneCover f D

/-- Decomposition of `f` into `m` uniform subsequences. -/
@[expose] def IsUniformDecomp {n m : ℕ} (f : Fin n → ℤ) (D : Fin m → Finset (Fin n)) : Prop :=
  IsCovering D ∧ ∀ o : Fin m, IsUniformOn f (D o)

/-- Partition of `a : Fin n → ℤ` into `g` sorted groups of size at most `ℓ`
(every element in `G i` is `≤` every element in `G j` for `i < j`). -/
@[expose] def IsSortedGroupDecomp {n g : ℕ} (a : Fin n → ℤ) (G : Fin g → Finset (Fin n))
    (ℓ : ℕ) : Prop :=
  IsCovering G ∧
  (∀ i : Fin g, (G i).card ≤ ℓ) ∧
  (∀ ⦃i j : Fin g⦄, i < j → ∀ ⦃p q : Fin n⦄, p ∈ G i → q ∈ G j → a p ≤ a q)

/-- Entries of `f : Fin n → ℤ` range over at most `c` distinct integers. -/
@[expose] def HasDistinctValueBound {n : ℕ} (f : Fin n → ℤ) (c : ℕ) : Prop :=
  (Finset.univ.image f).card ≤ c

/-- Minimum number `mon(f)` of monotone subsequences covering `f`. -/
noncomputable abbrev monCount {n : ℕ} (f : Fin n → ℤ) : ℕ :=
  PaperLib.Order.monotoneDecompNumber f

/-- Any sequence whose values range over at most `c` distinct integers decomposes into `c`
uniform subsequences (allowing empty subsequences). -/
theorem exists_uniformDecomp_of_distinctValueBound {n c : ℕ} {f : Fin n → ℤ}
    (h : HasDistinctValueBound f c) :
    ∃ D : Fin c → Finset (Fin n), IsUniformDecomp f D := by
  classical
  let vals := Finset.univ.image f
  have hcard : vals.card ≤ c := h
  let enum := vals.equivFin
  refine ⟨fun o =>
    if ho : o.1 < vals.card then
      Finset.univ.filter fun k : Fin n => f k = (enum.symm ⟨o.1, ho⟩).1
    else ∅,
    ⟨fun k => ?_, fun o => ?_⟩⟩
  · have hmem : f k ∈ vals := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    let idx := enum ⟨f k, hmem⟩
    refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hcard⟩, ?_⟩
    simp only [idx.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsymm : enum.symm ⟨idx.1, idx.2⟩ = ⟨f k, hmem⟩ := enum.symm_apply_apply _
    exact (congrArg Subtype.val hsymm).symm
  · intro i hi j hj
    by_cases ho : o.1 < vals.card
    · simp only [ho, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hi.trans hj.symm
    · simp [ho] at hi

/-! ### Remarks 1, 2, 4, and 5 of `arXiv:2309.01136` -/

/-- **Remark 1 (non-decreasing case)** (`\label{rem: second}`, `main.tex:515-528`):
if `a'` (on row `i` of `A`) and `b'` (on column `j` of `B`) are non-decreasing and share a
common index, then the minimum of `A i k + B k j` over `k ∈ a' ∩ b'` is attained at the
minimum index `k`. -/
theorem remark1_nondecr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    {Sa Sb : Finset (Fin n)} (hA : MonotoneOn (fun k => A i k) Sa)
    (hB : MonotoneOn (fun k => B k j) Sb) {k₀ : Fin n}
    (hk₀ : IsMinMatWitness (Matrix.of fun _ c => charVec Sa c)
      (Matrix.of fun r _ => charVec Sb r) i j k₀) :
    ∀ k : Fin n, k ∈ Sa → k ∈ Sb → A i k₀ + B k₀ j ≤ A i k + B k j := by
  intro k hkA hkB
  have hk₀_mem : k₀ ∈ Sa ∧ k₀ ∈ Sb := by
    simpa [IsMatWitness] using hk₀.1
  have hle : k₀ ≤ k := hk₀.2 k (by simpa [IsMatWitness] using ⟨hkA, hkB⟩)
  exact add_le_add (hA hk₀_mem.1 hkA hle) (hB hk₀_mem.2 hkB hle)

/-- **Remark 1 (non-increasing case)** (`\label{rem: second}`, `main.tex:515-528`):
if `a'` and `b'` are non-increasing and share a common index, then the minimum of
`A i k + B k j` over `k ∈ a' ∩ b'` is attained at the maximum index `k`. -/
theorem remark1_nonincr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    {Sa Sb : Finset (Fin n)} (hA : AntitoneOn (fun k => A i k) Sa)
    (hB : AntitoneOn (fun k => B k j) Sb) {k₀ : Fin n}
    (hk₀ : IsMaxMatWitness (Matrix.of fun _ c => charVec Sa c)
      (Matrix.of fun r _ => charVec Sb r) i j k₀) :
    ∀ k : Fin n, k ∈ Sa → k ∈ Sb → A i k₀ + B k₀ j ≤ A i k + B k j := by
  intro k hkA hkB
  have hk₀_mem : k₀ ∈ Sa ∧ k₀ ∈ Sb := by
    simpa [IsMatWitness] using hk₀.1
  have hle : k ≤ k₀ := hk₀.2 k (by simpa [IsMatWitness] using ⟨hkA, hkB⟩)
  exact add_le_add (hA hkA hk₀_mem.1 hle) (hB hkB hk₀_mem.2 hle)

/-- **Remark 2 (non-decreasing case)** (`\label{rem: third}`, `main.tex:690-702`):
if `a'` is non-decreasing and `b'` is uniform, then the minimum of `A i k + B k j` over
`k ∈ a' ∩ b'` is attained at the minimum index `k`. -/
theorem remark2_nondecr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    {Sa Sb : Finset (Fin n)} (hA : MonotoneOn (fun k => A i k) Sa)
    (hB : IsUniformOn (fun k => B k j) Sb) {k₀ : Fin n}
    (hk₀ : IsMinMatWitness (Matrix.of fun _ c => charVec Sa c)
      (Matrix.of fun r _ => charVec Sb r) i j k₀) :
    ∀ k : Fin n, k ∈ Sa → k ∈ Sb → A i k₀ + B k₀ j ≤ A i k + B k j :=
  remark1_nondecr A B i j hA hB.monotoneOn hk₀

/-- **Remark 2 (non-increasing case)** (`\label{rem: third}`, `main.tex:690-702`):
if `a'` is non-increasing and `b'` is uniform, then the minimum of `A i k + B k j` over
`k ∈ a' ∩ b'` is attained at the maximum index `k`. -/
theorem remark2_nonincr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    {Sa Sb : Finset (Fin n)} (hA : AntitoneOn (fun k => A i k) Sa)
    (hB : IsUniformOn (fun k => B k j) Sb) {k₀ : Fin n}
    (hk₀ : IsMaxMatWitness (Matrix.of fun _ c => charVec Sa c)
      (Matrix.of fun r _ => charVec Sb r) i j k₀) :
    ∀ k : Fin n, k ∈ Sa → k ∈ Sb → A i k₀ + B k₀ j ≤ A i k + B k j :=
  remark1_nonincr A B i j hA hB.antitoneOn hk₀

/-- **Remark 4 (non-decreasing / non-increasing case)** (`\label{rem: first}`, `main.tex:875-888`):
if `a'` is non-decreasing and `b'` is non-increasing, then for any `k`, the minimum of
`a l + b (k - l)` over valid pairs `a_l ∈ a'`, `b_{k-l} ∈ b'` is attained at the minimum index `l`
(which maximizes `k - l`). -/
theorem remark4_nondecr_nonincr {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1))
    {Sa Sb : Finset (Fin n)} (ha : MonotoneOn a Sa) (hb : AntitoneOn b Sb) {l₀ : Fin n}
    (hl₀ : IsMinConvWitness (charVec Sa) (charVec Sb) k l₀) :
    ∀ (l : Fin n) (hl : l ∈ convIndexSet n k), l ∈ Sa → convMate hl ∈ Sb →
      ∃ hl₀_mem : l₀ ∈ convIndexSet n k,
        a l₀ + b (convMate hl₀_mem) ≤ a l + b (convMate hl) := by
  intro l hl hlA hlB
  obtain ⟨hl₀_mem, hmem0⟩ := hl₀.1
  refine ⟨hl₀_mem, ?_⟩
  have h0A : l₀ ∈ Sa := by simpa using hmem0.1
  have h0B : convMate hl₀_mem ∈ Sb := by simpa using hmem0.2
  have hle : l₀ ≤ l := hl₀.2 l ⟨hl, by simpa using ⟨hlA, hlB⟩⟩
  have hmate_le : convMate hl ≤ convMate hl₀_mem := (convMate_le_convMate_iff hl₀_mem hl).mpr hle
  exact add_le_add (ha h0A hlA hle) (hb hlB h0B hmate_le)

/-- **Remark 4 (non-increasing / non-decreasing case)** (`\label{rem: first}`, `main.tex:875-888`):
if `a'` is non-increasing and `b'` is non-decreasing, then for any `k`, the minimum of
`a l + b (k - l)` over valid pairs `a_l ∈ a'`, `b_{k-l} ∈ b'` is attained at the maximum index `l`
(which minimizes `k - l`). -/
theorem remark4_nonincr_nondecr {n : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1))
    {Sa Sb : Finset (Fin n)} (ha : AntitoneOn a Sa) (hb : MonotoneOn b Sb) {l₀ : Fin n}
    (hl₀ : IsMaxConvWitness (charVec Sa) (charVec Sb) k l₀) :
    ∀ (l : Fin n) (hl : l ∈ convIndexSet n k), l ∈ Sa → convMate hl ∈ Sb →
      ∃ hl₀_mem : l₀ ∈ convIndexSet n k,
        a l₀ + b (convMate hl₀_mem) ≤ a l + b (convMate hl) := by
  intro l hl hlA hlB
  obtain ⟨hl₀_mem, hmem0⟩ := hl₀.1
  refine ⟨hl₀_mem, ?_⟩
  have h0A : l₀ ∈ Sa := by simpa using hmem0.1
  have h0B : convMate hl₀_mem ∈ Sb := by simpa using hmem0.2
  have hle : l ≤ l₀ := hl₀.2 l ⟨hl, by simpa using ⟨hlA, hlB⟩⟩
  have hmate_le : convMate hl₀_mem ≤ convMate hl := (convMate_le_convMate_iff hl hl₀_mem).mpr hle
  exact add_le_add (ha hlA h0A hle) (hb h0B hlB hmate_le)

/-- **Remark 5** (`\label{rem: 4}`, `main.tex:1137-1149`):
if `a` is partitioned into sorted groups `G` and `Sb` is a uniform subsequence of `b`, then for
every `k`, if `m` is the minimum group index for which `G m` contains a valid mate in `Sb`, then
the minimum of `a q + b (k - q)` over all `q` with `b (k - q) ∈ Sb` equals the minimum restricted
to `q ∈ G m` with `b (k - q) ∈ Sb`. -/
theorem remark5_sorted_groups {n g : ℕ} (a b : Fin n → ℤ) (k : Fin (2 * n - 1))
    {G : Fin g → Finset (Fin n)} {ℓ : ℕ} (hG : IsSortedGroupDecomp a G ℓ)
    {Sb : Finset (Fin n)} (hSb : IsUniformOn b Sb)
    {m : Fin g} (hm_wit : ∃ (q : Fin n) (hq : q ∈ convIndexSet n k), q ∈ G m ∧ convMate hq ∈ Sb)
    (hm_min : ∀ i : Fin g,
      (∃ (q : Fin n) (hq : q ∈ convIndexSet n k), q ∈ G i ∧ convMate hq ∈ Sb) → m ≤ i)
    {q₀ : Fin n} (hq₀ : q₀ ∈ convIndexSet n k) (_hq₀G : q₀ ∈ G m) (_hq₀B : convMate hq₀ ∈ Sb)
    (hq₀_min : ∀ (q : Fin n) (hq : q ∈ convIndexSet n k), q ∈ G m → convMate hq ∈ Sb →
      a q₀ + b (convMate hq₀) ≤ a q + b (convMate hq)) :
    ∀ (q : Fin n) (hq : q ∈ convIndexSet n k), convMate hq ∈ Sb →
      a q₀ + b (convMate hq₀) ≤ a q + b (convMate hq) := by
  intro q hq hqB
  obtain ⟨i, hqG⟩ := hG.1 q
  have hmi : m ≤ i := hm_min i ⟨q, hq, hqG, hqB⟩
  rcases eq_or_lt_of_le hmi with rfl | hlt
  · exact hq₀_min q hq hqG hqB
  · obtain ⟨q₁, hq₁, hq₁G, hq₁B⟩ := hm_wit
    have ha_le : a q₁ ≤ a q := hG.2.2 hlt hq₁G hqG
    have hb_eq : b (convMate hq₁) = b (convMate hq) := hSb hq₁B hqB
    have h1 := hq₀_min q₁ hq₁ hq₁G hq₁B
    linarith

end Papers.arxiv_2309_01136
