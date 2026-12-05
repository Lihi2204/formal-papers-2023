module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.HomogeneousInitial
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Data.Finset.Sum
public import Mathlib.RingTheory.Ideal.Colon
public import Papers.arxiv_2305_18587.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial Ideal, Stanley–Reisner Complex, and Lemma 3.1 for LSS Ideals of Trees

Binary ideal operations `idealColonOrAdd`, iterated `x`- and `y`-variable operations `iterXOp` and
`iterYOp`, path/edge families `edgesF`, `pathsF`, `pathsStarF`, the initial ideal
`ascendingInitialIdeal` and Stanley–Reisner complex `lssSimplicialComplex`, Lemma 3.1
(`lemma_3_1`), and the explicit combinatorial description of `Δ(T, ℓ)`
(`mem_lssSimplicialComplex_iff` and `treeInitialComplex`), all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_18587

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
  · left; exact Fin.ext (Nat.lt_one_iff.mp h)
  · right; exact Fin.ext h

/-! ### 1. Binary Ideal Operations, Prefix/Suffix Sets, and Variable Ideals -/

section IdealOperations

/-- The binary ideal operation `J ⊙_i u`: colon `J : (u)` when `i = 0` and sum `J + (u)` when
`i = 1`. -/
noncomputable def idealColonOrAdd {R : Type*} [CommRing R] (J : Ideal R) (i : Fin 2) (u : R) :
    Ideal R :=
  if i = 0 then J.colon (Ideal.span {u}) else J ⊔ Ideal.span {u}

/-- Definitional equation for `idealColonOrAdd`. -/
theorem idealColonOrAdd_def {R : Type*} [CommRing R] (J : Ideal R) (i : Fin 2) (u : R) :
    idealColonOrAdd J i u = if i = 0 then J.colon (Ideal.span {u}) else J ⊔ Ideal.span {u} := by
  rfl

/-- `idealColonOrAdd` at `0` is the colon ideal `J.colon (Ideal.span {u})`. -/
@[simp, grind =]
theorem idealColonOrAdd_zero {R : Type*} [CommRing R] (J : Ideal R) (u : R) :
    idealColonOrAdd J 0 u = J.colon (Ideal.span {u}) := by
  rw [idealColonOrAdd_def]; simp

/-- `idealColonOrAdd` at `1` is the ideal sum `J ⊔ Ideal.span {u}`. -/
@[simp, grind =]
theorem idealColonOrAdd_one {R : Type*} [CommRing R] (J : Ideal R) (u : R) :
    idealColonOrAdd J 1 u = J ⊔ Ideal.span {u} := by
  rw [idealColonOrAdd_def]; simp

/-- Applying `idealColonOrAdd` to the unit ideal `⊤` yields `⊤`. -/
@[simp, grind =]
theorem idealColonOrAdd_top {R : Type*} [CommRing R] (i : Fin 2) (u : R) :
    idealColonOrAdd (⊤ : Ideal R) i u = ⊤ := by
  rw [idealColonOrAdd_def]; split_ifs <;> simp

/-- `idealColonOrAdd` always contains the original ideal `J`. -/
theorem le_idealColonOrAdd {R : Type*} [CommRing R] (J : Ideal R) (i : Fin 2) (u : R) :
    J ≤ idealColonOrAdd J i u := by
  rw [idealColonOrAdd_def]; split_ifs
  · exact Ideal.le_colon
  · exact le_sup_left

/-- Iterated `x`-variable operation `J_{k, f}` applying `xVar 0, ..., xVar (min k n - 1)`. -/
noncomputable def iterXOp {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (f : Fin n → Fin 2) :
    ℕ → Ideal (MvPolynomial (Fin n ⊕ Fin n) K)
  | 0 => J
  | k + 1 =>
    if hk : k < n then idealColonOrAdd (iterXOp J f k) (f ⟨k, hk⟩) (xVar ⟨k, hk⟩)
    else iterXOp J f k

/-- Base case of `iterXOp` at `0`. -/
@[simp, grind =]
theorem iterXOp_zero {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (f : Fin n → Fin 2) :
    iterXOp J f 0 = J := by rfl

/-- Step recurrence of `iterXOp` for `k < n`. -/
theorem iterXOp_succ {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (f : Fin n → Fin 2) {k : ℕ} (hk : k < n) :
    iterXOp J f (k + 1) = idealColonOrAdd (iterXOp J f k) (f ⟨k, hk⟩) (xVar ⟨k, hk⟩) := by
  change (if h : k < n then idealColonOrAdd (iterXOp J f k) (f ⟨k, h⟩) (xVar ⟨k, h⟩)
    else iterXOp J f k) = _
  split_ifs; rfl

/-- Step invariance of `iterXOp` beyond `n`. -/
theorem iterXOp_succ_of_le {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (f : Fin n → Fin 2) {k : ℕ} (hk : n ≤ k) :
    iterXOp J f (k + 1) = iterXOp J f k := by
  change (if h : k < n then idealColonOrAdd (iterXOp J f k) (f ⟨k, h⟩) (xVar ⟨k, h⟩)
    else iterXOp J f k) = _
  split_ifs with h
  · exact absurd h (Nat.not_lt_of_ge hk)
  · rfl

/-- Applying `iterXOp` to `⊤` yields `⊤`. -/
@[simp, grind =]
theorem iterXOp_top {n : ℕ} {K : Type*} [CommRing K] (f : Fin n → Fin 2) (k : ℕ) :
    iterXOp (⊤ : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) f k = ⊤ := by
  induction k with
  | zero => exact iterXOp_zero _ _
  | succ k ih =>
    by_cases hk : k < n
    · rw [iterXOp_succ _ _ hk, ih, idealColonOrAdd_top]
    · rw [iterXOp_succ_of_le _ _ (Nat.le_of_not_lt hk), ih]

/-- `iterXOp` is monotone in the step count `k`. -/
theorem iterXOp_mono {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (f : Fin n → Fin 2) {a b : ℕ} (hab : a ≤ b) :
    iterXOp J f a ≤ iterXOp J f b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hm : m < n
    · rw [iterXOp_succ _ _ hm]; exact le_idealColonOrAdd _ _ _
    · rw [iterXOp_succ_of_le _ _ (Nat.le_of_not_lt hm)]

/-- Iterated `y`-variable operation `J^{m, g}` applying `m` steps downward from `yVar (n - 1)` to
`yVar (n - m)` (for `m ≤ n`). -/
noncomputable def iterYOp {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (g : Fin n → Fin 2) :
    ℕ → Ideal (MvPolynomial (Fin n ⊕ Fin n) K)
  | 0 => J
  | m + 1 =>
    if hm : m < n then
      idealColonOrAdd (iterYOp J g m) (g ⟨n - 1 - m, by omega⟩) (yVar ⟨n - 1 - m, by omega⟩)
    else iterYOp J g m

/-- Base case of `iterYOp` at `0`. -/
@[simp, grind =]
theorem iterYOp_zero {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (g : Fin n → Fin 2) :
    iterYOp J g 0 = J := by rfl

/-- Step recurrence of `iterYOp` for `m < n`. -/
theorem iterYOp_succ {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (g : Fin n → Fin 2) {m : ℕ} (hm : m < n) :
    iterYOp J g (m + 1) =
      idealColonOrAdd (iterYOp J g m) (g ⟨n - 1 - m, by omega⟩) (yVar ⟨n - 1 - m, by omega⟩) := by
  change (if h : m < n then
    idealColonOrAdd (iterYOp J g m) (g ⟨n - 1 - m, by omega⟩) (yVar ⟨n - 1 - m, by omega⟩)
    else iterYOp J g m) = _
  split_ifs; rfl

/-- Step invariance of `iterYOp` beyond `n`. -/
theorem iterYOp_succ_of_le {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (g : Fin n → Fin 2) {m : ℕ} (hm : n ≤ m) :
    iterYOp J g (m + 1) = iterYOp J g m := by
  change (if h : m < n then
    idealColonOrAdd (iterYOp J g m) (g ⟨n - 1 - m, by omega⟩) (yVar ⟨n - 1 - m, by omega⟩)
    else iterYOp J g m) = _
  split_ifs with h
  · exact absurd h (Nat.not_lt_of_ge hm)
  · rfl

/-- Applying `iterYOp` to `⊤` yields `⊤`. -/
@[simp, grind =]
theorem iterYOp_top {n : ℕ} {K : Type*} [CommRing K] (g : Fin n → Fin 2) (m : ℕ) :
    iterYOp (⊤ : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) g m = ⊤ := by
  induction m with
  | zero => exact iterYOp_zero _ _
  | succ m ih =>
    by_cases hm : m < n
    · rw [iterYOp_succ _ _ hm, ih, idealColonOrAdd_top]
    · rw [iterYOp_succ_of_le _ _ (Nat.le_of_not_lt hm), ih]

/-- `iterYOp` is monotone in the step count `m`. -/
theorem iterYOp_mono {n : ℕ} {K : Type*} [CommRing K]
    (J : Ideal (MvPolynomial (Fin n ⊕ Fin n) K)) (g : Fin n → Fin 2) {a b : ℕ} (hab : a ≤ b) :
    iterYOp J g a ≤ iterYOp J g b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hm : m < n
    · rw [iterYOp_succ _ _ hm]; exact le_idealColonOrAdd _ _ _
    · rw [iterYOp_succ_of_le _ _ (Nat.le_of_not_lt hm)]

/-- Prefix zero-fiber `A_{k, f} = {i : Fin n | i.val < k ∧ f i = 0}`. -/
def prefixZeroSet {n : ℕ} (f : Fin n → Fin 2) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.val < k ∧ f i = 0

/-- Definitional equation for `prefixZeroSet`. -/
theorem prefixZeroSet_def {n : ℕ} (f : Fin n → Fin 2) (k : ℕ) :
    prefixZeroSet f k = Finset.univ.filter fun i ↦ i.val < k ∧ f i = 0 := by rfl

/-- Membership characterization for `prefixZeroSet`. -/
@[simp, grind =]
theorem mem_prefixZeroSet {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} {i : Fin n} :
    i ∈ prefixZeroSet f k ↔ i.val < k ∧ f i = 0 := by
  simp [prefixZeroSet_def]

/-- `prefixZeroSet f 0` is empty. -/
@[simp, grind =]
theorem prefixZeroSet_zero {n : ℕ} (f : Fin n → Fin 2) : prefixZeroSet f 0 = ∅ := by
  ext i; simp

/-- At `k = n`, `prefixZeroSet f n` is `{i | f i = 0}`. -/
theorem prefixZeroSet_n {n : ℕ} (f : Fin n → Fin 2) :
    prefixZeroSet f n = Finset.univ.filter fun i ↦ f i = 0 := by
  ext i; simp [i.isLt]

/-- Prefix one-fiber `B_{k, f} = {i : Fin n | i.val < k ∧ f i = 1}`. -/
def prefixOneSet {n : ℕ} (f : Fin n → Fin 2) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.val < k ∧ f i = 1

/-- Definitional equation for `prefixOneSet`. -/
theorem prefixOneSet_def {n : ℕ} (f : Fin n → Fin 2) (k : ℕ) :
    prefixOneSet f k = Finset.univ.filter fun i ↦ i.val < k ∧ f i = 1 := by rfl

/-- Membership characterization for `prefixOneSet`. -/
@[simp, grind =]
theorem mem_prefixOneSet {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} {i : Fin n} :
    i ∈ prefixOneSet f k ↔ i.val < k ∧ f i = 1 := by
  simp [prefixOneSet_def]

/-- `prefixOneSet f 0` is empty. -/
@[simp, grind =]
theorem prefixOneSet_zero {n : ℕ} (f : Fin n → Fin 2) : prefixOneSet f 0 = ∅ := by
  ext i; simp

/-- At `k = n`, `prefixOneSet f n` is `{i | f i = 1}`. -/
theorem prefixOneSet_n {n : ℕ} (f : Fin n → Fin 2) :
    prefixOneSet f n = Finset.univ.filter fun i ↦ f i = 1 := by
  ext i; simp [i.isLt]

/-- `prefixZeroSet` and `prefixOneSet` are disjoint. -/
theorem disjoint_prefixZeroSet_prefixOneSet {n : ℕ} (f : Fin n → Fin 2) (k : ℕ) :
    Disjoint (prefixZeroSet f k) (prefixOneSet f k) := by
  rw [Finset.disjoint_left]; intro i h0 h1
  rw [mem_prefixZeroSet] at h0; rw [mem_prefixOneSet] at h1
  exact absurd (h0.2.symm.trans h1.2) (by decide)

/-- `(prefixZeroSet f n)ᶜ = prefixOneSet f n`. -/
theorem compl_prefixZeroSet {n : ℕ} (f : Fin n → Fin 2) :
    (prefixZeroSet f n)ᶜ = prefixOneSet f n := by
  ext i; simp only [Finset.mem_compl, mem_prefixZeroSet, mem_prefixOneSet, i.isLt, true_and]
  rcases fin_two_cases (f i) with h | h <;> simp [h]

/-- `prefixZeroSet` update when `f ⟨k, hk⟩ = 0`. -/
theorem prefixZeroSet_succ_of_eq_zero {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} (hk : k < n)
    (hf : f ⟨k, hk⟩ = 0) :
    prefixZeroSet f (k + 1) = insert ⟨k, hk⟩ (prefixZeroSet f k) := by
  ext i; simp only [mem_prefixZeroSet, Finset.mem_insert]
  constructor
  · rintro ⟨hik, hfi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
    · exact Or.inr ⟨hlt, hfi⟩
    · exact Or.inl (Fin.ext heq)
  · rintro (rfl | ⟨hlt, hfi⟩)
    · exact ⟨Nat.lt_succ_self _, hf⟩
    · exact ⟨Nat.lt_succ_of_lt hlt, hfi⟩

/-- `prefixOneSet` update when `f ⟨k, hk⟩ = 0`. -/
theorem prefixOneSet_succ_of_eq_zero {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} (hk : k < n)
    (hf : f ⟨k, hk⟩ = 0) : prefixOneSet f (k + 1) = prefixOneSet f k := by
  ext i; simp only [mem_prefixOneSet]
  refine ⟨fun ⟨hik, hfi⟩ ↦ ⟨?_, hfi⟩, fun ⟨hik, hfi⟩ ↦ ⟨Nat.lt_succ_of_lt hik, hfi⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
  · exact hlt
  · have : i = ⟨k, hk⟩ := Fin.ext heq; rw [this, hf] at hfi; exact absurd hfi (by decide)

/-- `prefixZeroSet` update when `f ⟨k, hk⟩ ≠ 0` (i.e. `= 1`). -/
theorem prefixZeroSet_succ_of_ne_zero {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} (hk : k < n)
    (hf : f ⟨k, hk⟩ ≠ 0) : prefixZeroSet f (k + 1) = prefixZeroSet f k := by
  ext i; simp only [mem_prefixZeroSet]
  refine ⟨fun ⟨hik, hfi⟩ ↦ ⟨?_, hfi⟩, fun ⟨hik, hfi⟩ ↦ ⟨Nat.lt_succ_of_lt hik, hfi⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
  · exact hlt
  · have : i = ⟨k, hk⟩ := Fin.ext heq; exact absurd (this ▸ hfi) hf

/-- `prefixOneSet` update when `f ⟨k, hk⟩ ≠ 0` (i.e. `= 1`). -/
theorem prefixOneSet_succ_of_ne_zero {n : ℕ} {f : Fin n → Fin 2} {k : ℕ} (hk : k < n)
    (hf : f ⟨k, hk⟩ ≠ 0) :
    prefixOneSet f (k + 1) = insert ⟨k, hk⟩ (prefixOneSet f k) := by
  have hf1 : f ⟨k, hk⟩ = 1 := (fin_two_cases (f ⟨k, hk⟩)).resolve_left hf
  ext i; simp only [mem_prefixOneSet, Finset.mem_insert]
  constructor
  · rintro ⟨hik, hfi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
    · exact Or.inr ⟨hlt, hfi⟩
    · exact Or.inl (Fin.ext heq)
  · rintro (rfl | ⟨hlt, hfi⟩)
    · exact ⟨Nat.lt_succ_self _, hf1⟩
    · exact ⟨Nat.lt_succ_of_lt hlt, hfi⟩

/-- Suffix zero-fiber `A'_{m, g} = {i : Fin n | n - m ≤ i.val ∧ g i = 0}`. -/
def suffixZeroSet {n : ℕ} (g : Fin n → Fin 2) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ n - m ≤ i.val ∧ g i = 0

/-- Definitional equation for `suffixZeroSet`. -/
theorem suffixZeroSet_def {n : ℕ} (g : Fin n → Fin 2) (m : ℕ) :
    suffixZeroSet g m = Finset.univ.filter fun i ↦ n - m ≤ i.val ∧ g i = 0 := by rfl

/-- Membership characterization for `suffixZeroSet`. -/
@[simp, grind =]
theorem mem_suffixZeroSet {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} {i : Fin n} :
    i ∈ suffixZeroSet g m ↔ n - m ≤ i.val ∧ g i = 0 := by
  simp [suffixZeroSet_def]

/-- `suffixZeroSet g 0` is empty. -/
@[simp, grind =]
theorem suffixZeroSet_zero {n : ℕ} (g : Fin n → Fin 2) : suffixZeroSet g 0 = ∅ := by
  ext i; simp only [mem_suffixZeroSet, Nat.sub_zero, Finset.notMem_empty, iff_false, not_and]
  intro h; exact absurd h (not_le_of_gt i.isLt)

/-- At `m = n`, `suffixZeroSet g n` is `{i | g i = 0}`. -/
theorem suffixZeroSet_n {n : ℕ} (g : Fin n → Fin 2) :
    suffixZeroSet g n = Finset.univ.filter fun i ↦ g i = 0 := by
  ext i; simp

/-- Suffix one-fiber `B'_{m, g} = {i : Fin n | n - m ≤ i.val ∧ g i = 1}`. -/
def suffixOneSet {n : ℕ} (g : Fin n → Fin 2) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ n - m ≤ i.val ∧ g i = 1

/-- Definitional equation for `suffixOneSet`. -/
theorem suffixOneSet_def {n : ℕ} (g : Fin n → Fin 2) (m : ℕ) :
    suffixOneSet g m = Finset.univ.filter fun i ↦ n - m ≤ i.val ∧ g i = 1 := by rfl

/-- Membership characterization for `suffixOneSet`. -/
@[simp, grind =]
theorem mem_suffixOneSet {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} {i : Fin n} :
    i ∈ suffixOneSet g m ↔ n - m ≤ i.val ∧ g i = 1 := by
  simp [suffixOneSet_def]

/-- `suffixOneSet g 0` is empty. -/
@[simp, grind =]
theorem suffixOneSet_zero {n : ℕ} (g : Fin n → Fin 2) : suffixOneSet g 0 = ∅ := by
  ext i; simp only [mem_suffixOneSet, Nat.sub_zero, Finset.notMem_empty, iff_false, not_and]
  intro h; exact absurd h (not_le_of_gt i.isLt)

/-- At `m = n`, `suffixOneSet g n` is `{i | g i = 1}`. -/
theorem suffixOneSet_n {n : ℕ} (g : Fin n → Fin 2) :
    suffixOneSet g n = Finset.univ.filter fun i ↦ g i = 1 := by
  ext i; simp

/-- `suffixZeroSet` and `suffixOneSet` are disjoint. -/
theorem disjoint_suffixZeroSet_suffixOneSet {n : ℕ} (g : Fin n → Fin 2) (m : ℕ) :
    Disjoint (suffixZeroSet g m) (suffixOneSet g m) := by
  rw [Finset.disjoint_left]; intro i h0 h1
  rw [mem_suffixZeroSet] at h0; rw [mem_suffixOneSet] at h1
  exact absurd (h0.2.symm.trans h1.2) (by decide)

/-- `(suffixZeroSet g n)ᶜ = suffixOneSet g n`. -/
theorem compl_suffixZeroSet {n : ℕ} (g : Fin n → Fin 2) :
    (suffixZeroSet g n)ᶜ = suffixOneSet g n := by
  ext i; simp only [Finset.mem_compl, mem_suffixZeroSet, mem_suffixOneSet, Nat.sub_self,
    Nat.zero_le, true_and]
  rcases fin_two_cases (g i) with h | h <;> simp [h]

/-- `suffixZeroSet` update when `g ⟨n - 1 - m, _⟩ = 0`. -/
theorem suffixZeroSet_succ_of_eq_zero {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} (hm : m < n)
    (hg : g ⟨n - 1 - m, by omega⟩ = 0) :
    suffixZeroSet g (m + 1) = insert ⟨n - 1 - m, by omega⟩ (suffixZeroSet g m) := by
  ext i; simp only [mem_suffixZeroSet, Finset.mem_insert]
  constructor
  · rintro ⟨him, hgi⟩
    by_cases heq : i.val = n - 1 - m
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr ⟨by omega, hgi⟩
  · rintro (rfl | ⟨him, hgi⟩)
    · exact ⟨by simp; omega, hg⟩
    · exact ⟨by omega, hgi⟩

/-- `suffixOneSet` update when `g ⟨n - 1 - m, _⟩ = 0`. -/
theorem suffixOneSet_succ_of_eq_zero {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} (hm : m < n)
    (hg : g ⟨n - 1 - m, by omega⟩ = 0) : suffixOneSet g (m + 1) = suffixOneSet g m := by
  ext i; simp only [mem_suffixOneSet]
  refine ⟨fun ⟨him, hgi⟩ ↦ ⟨?_, hgi⟩, fun ⟨him, hgi⟩ ↦ ⟨by omega, hgi⟩⟩
  by_cases heq : i.val = n - 1 - m
  · have : i = ⟨n - 1 - m, by omega⟩ := Fin.ext heq
    rw [this, hg] at hgi; exact absurd hgi (by decide)
  · omega

/-- `suffixZeroSet` update when `g ⟨n - 1 - m, _⟩ ≠ 0`. -/
theorem suffixZeroSet_succ_of_ne_zero {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} (hm : m < n)
    (hg : g ⟨n - 1 - m, by omega⟩ ≠ 0) : suffixZeroSet g (m + 1) = suffixZeroSet g m := by
  ext i; simp only [mem_suffixZeroSet]
  refine ⟨fun ⟨him, hgi⟩ ↦ ⟨?_, hgi⟩, fun ⟨him, hgi⟩ ↦ ⟨by omega, hgi⟩⟩
  by_cases heq : i.val = n - 1 - m
  · have : i = ⟨n - 1 - m, by omega⟩ := Fin.ext heq
    exact absurd (this ▸ hgi) hg
  · omega

/-- `suffixOneSet` update when `g ⟨n - 1 - m, _⟩ ≠ 0`. -/
theorem suffixOneSet_succ_of_ne_zero {n : ℕ} {g : Fin n → Fin 2} {m : ℕ} (hm : m < n)
    (hg : g ⟨n - 1 - m, by omega⟩ ≠ 0) :
    suffixOneSet g (m + 1) = insert ⟨n - 1 - m, by omega⟩ (suffixOneSet g m) := by
  have hg1 : g ⟨n - 1 - m, by omega⟩ = 1 :=
    (fin_two_cases (g ⟨n - 1 - m, by omega⟩)).resolve_left hg
  ext i; simp only [mem_suffixOneSet, Finset.mem_insert]
  constructor
  · rintro ⟨him, hgi⟩
    by_cases heq : i.val = n - 1 - m
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr ⟨by omega, hgi⟩
  · rintro (rfl | ⟨him, hgi⟩)
    · exact ⟨by simp; omega, hg1⟩
    · exact ⟨by omega, hgi⟩

/-- The `x`-variable ideal `(x_v : v ∈ A)` in `MvPolynomial (V ⊕ V) K`. -/
noncomputable def xIdeal {V K : Type*} [CommRing K] (A : Finset V) :
    Ideal (MvPolynomial (V ⊕ V) K) :=
  Ideal.span (xVar '' (A : Set V))

/-- Definitional equation for `xIdeal`. -/
theorem xIdeal_def {V K : Type*} [CommRing K] (A : Finset V) :
    (xIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span (xVar '' (A : Set V)) := by rfl

/-- `xIdeal ∅ = ⊥`. -/
@[simp, grind =]
theorem xIdeal_empty {V K : Type*} [CommRing K] :
    (xIdeal (∅ : Finset V) : Ideal (MvPolynomial (V ⊕ V) K)) = ⊥ := by
  rw [xIdeal_def, Finset.coe_empty, Set.image_empty, Ideal.span_empty]

/-- `xIdeal {v} = Ideal.span {xVar v}`. -/
@[simp, grind =]
theorem xIdeal_singleton {V K : Type*} [CommRing K] (v : V) :
    (xIdeal ({v} : Finset V) : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span {xVar v} := by
  rw [xIdeal_def, Finset.coe_singleton, Set.image_singleton]

/-- `xIdeal` sends finset unions to ideal suprema. -/
@[simp, grind =]
theorem xIdeal_union {V K : Type*} [CommRing K] [DecidableEq V] (A B : Finset V) :
    (xIdeal (A ∪ B) : Ideal (MvPolynomial (V ⊕ V) K)) = xIdeal A ⊔ xIdeal B := by
  rw [xIdeal_def, xIdeal_def, xIdeal_def, Finset.coe_union, Set.image_union, Ideal.span_union]

/-- `xIdeal (insert v A) = Ideal.span {xVar v} ⊔ xIdeal A`. -/
theorem xIdeal_insert {V K : Type*} [CommRing K] [DecidableEq V] (v : V) (A : Finset V) :
    (xIdeal (insert v A) : Ideal (MvPolynomial (V ⊕ V) K)) =
      Ideal.span {xVar v} ⊔ xIdeal A := by
  rw [← Finset.singleton_union, xIdeal_union, xIdeal_singleton]

/-- `xIdeal` is monotone in `A`. -/
theorem xIdeal_mono {V K : Type*} [CommRing K] {A B : Finset V} (hAB : A ⊆ B) :
    (xIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) ≤ xIdeal B :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hAB))

/-- `xVar v ∈ xIdeal A` whenever `v ∈ A`. -/
theorem xVar_mem_xIdeal {V K : Type*} [CommRing K] {A : Finset V} {v : V} (hv : v ∈ A) :
    (xVar v : MvPolynomial (V ⊕ V) K) ∈ xIdeal A := by
  rw [xIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩

/-- The `y`-variable ideal `(y_v : v ∈ A)` in `MvPolynomial (V ⊕ V) K`. -/
noncomputable def yIdeal {V K : Type*} [CommRing K] (A : Finset V) :
    Ideal (MvPolynomial (V ⊕ V) K) :=
  Ideal.span (yVar '' (A : Set V))

/-- Definitional equation for `yIdeal`. -/
theorem yIdeal_def {V K : Type*} [CommRing K] (A : Finset V) :
    (yIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span (yVar '' (A : Set V)) := by rfl

/-- `yIdeal ∅ = ⊥`. -/
@[simp, grind =]
theorem yIdeal_empty {V K : Type*} [CommRing K] :
    (yIdeal (∅ : Finset V) : Ideal (MvPolynomial (V ⊕ V) K)) = ⊥ := by
  rw [yIdeal_def, Finset.coe_empty, Set.image_empty, Ideal.span_empty]

/-- `yIdeal {v} = Ideal.span {yVar v}`. -/
@[simp, grind =]
theorem yIdeal_singleton {V K : Type*} [CommRing K] (v : V) :
    (yIdeal ({v} : Finset V) : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span {yVar v} := by
  rw [yIdeal_def, Finset.coe_singleton, Set.image_singleton]

/-- `yIdeal` sends finset unions to ideal suprema. -/
@[simp, grind =]
theorem yIdeal_union {V K : Type*} [CommRing K] [DecidableEq V] (A B : Finset V) :
    (yIdeal (A ∪ B) : Ideal (MvPolynomial (V ⊕ V) K)) = yIdeal A ⊔ yIdeal B := by
  rw [yIdeal_def, yIdeal_def, yIdeal_def, Finset.coe_union, Set.image_union, Ideal.span_union]

/-- `yIdeal (insert v A) = Ideal.span {yVar v} ⊔ yIdeal A`. -/
theorem yIdeal_insert {V K : Type*} [CommRing K] [DecidableEq V] (v : V) (A : Finset V) :
    (yIdeal (insert v A) : Ideal (MvPolynomial (V ⊕ V) K)) =
      Ideal.span {yVar v} ⊔ yIdeal A := by
  rw [← Finset.singleton_union, yIdeal_union, yIdeal_singleton]

/-- `yIdeal` is monotone in `A`. -/
theorem yIdeal_mono {V K : Type*} [CommRing K] {A B : Finset V} (hAB : A ⊆ B) :
    (yIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) ≤ yIdeal B :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hAB))

/-- `yVar v ∈ yIdeal A` whenever `v ∈ A`. -/
theorem yVar_mem_yIdeal {V K : Type*} [CommRing K] {A : Finset V} {v : V} (hv : v ∈ A) :
    (yVar v : MvPolynomial (V ⊕ V) K) ∈ yIdeal A := by
  rw [yIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩

/-- The principal ideal `(y_A)^\vee = (∏_{v ∈ A} y_v)` in `MvPolynomial (V ⊕ V) K`. -/
noncomputable def yProdIdeal {V K : Type*} [CommRing K] (A : Finset V) :
    Ideal (MvPolynomial (V ⊕ V) K) :=
  Ideal.span {∏ v ∈ A, yVar v}

/-- Definitional equation for `yProdIdeal`. -/
theorem yProdIdeal_def {V K : Type*} [CommRing K] (A : Finset V) :
    (yProdIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span {∏ v ∈ A, yVar v} := by rfl

/-- `yProdIdeal ∅ = ⊤`. -/
@[simp, grind =]
theorem yProdIdeal_empty {V K : Type*} [CommRing K] :
    (yProdIdeal (∅ : Finset V) : Ideal (MvPolynomial (V ⊕ V) K)) = ⊤ := by
  rw [yProdIdeal_def, Finset.prod_empty, Ideal.span_singleton_one]

/-- If `v ∈ A`, then `yProdIdeal A ≤ Ideal.span {yVar v}`. -/
theorem yProdIdeal_le_span_yVar {V K : Type*} [CommRing K] {A : Finset V} {v : V} (hv : v ∈ A) :
    (yProdIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) ≤ Ideal.span {yVar v} := by
  classical
  rw [yProdIdeal_def, Ideal.span_singleton_le_iff_mem, ← Finset.mul_prod_erase A yVar hv]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- If `A ⊆ B`, then `yProdIdeal B ≤ yProdIdeal A`. -/
theorem yProdIdeal_anti {V K : Type*} [CommRing K] {A B : Finset V} (hAB : A ⊆ B) :
    (yProdIdeal B : Ideal (MvPolynomial (V ⊕ V) K)) ≤ yProdIdeal A := by
  classical
  rw [yProdIdeal_def, yProdIdeal_def, Ideal.span_singleton_le_iff_mem,
    ← Finset.prod_sdiff hAB]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- If `A` meets `B` (`(A ∩ B).Nonempty`), then `yProdIdeal A ≤ yIdeal B`. -/
theorem yProdIdeal_le_yIdeal_of_mem {V K : Type*} [CommRing K] {A B : Finset V} {v : V}
    (hvA : v ∈ A) (hvB : v ∈ B) :
    (yProdIdeal A : Ideal (MvPolynomial (V ⊕ V) K)) ≤ yIdeal B :=
  (yProdIdeal_le_span_yVar hvA).trans
    ((Ideal.span_singleton_le_iff_mem _).mpr (yVar_mem_yIdeal hvB))

/-- The neighborhood `x`-ideal `(x_{N_T(A)})^*`: equals `xIdeal N_T(A)` when `A` is independent
in `T`, and `⊤` otherwise. -/
noncomputable def xNeighborStarIdeal {V : Type*} [Fintype V] (T : SimpleGraph V) (K : Type*)
    [CommRing K] [DecidableRel T.Adj] (A : Finset V) : Ideal (MvPolynomial (V ⊕ V) K) :=
  if ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v then
    xIdeal (Finset.univ.filter fun w ↦ ∃ a ∈ A, T.Adj a w)
  else ⊤

private lemma isIndepSet_coe_iff_forall {V : Type*} (T : SimpleGraph V) (A : Finset V) :
    T.IsIndepSet (A : Set V) ↔ ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v := by
  refine ⟨fun h u hu v hv hadj ↦ ?_, fun h u hu v hv _ ↦ h u hu v hv⟩
  exact h (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (T.ne_of_adj hadj) hadj

/-- Definitional equation for `xNeighborStarIdeal`. -/
theorem xNeighborStarIdeal_def {V : Type*} [Fintype V] (T : SimpleGraph V) (K : Type*)
    [CommRing K] [DecidableRel T.Adj] (A : Finset V) :
    xNeighborStarIdeal T K A =
      if ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v then
        xIdeal (Finset.univ.filter fun w ↦ ∃ a ∈ A, T.Adj a w)
      else ⊤ := by rfl

/-- When `A` is independent in `T`, `xNeighborStarIdeal T K A` equals `xIdeal N_T(A)`. -/
@[simp]
theorem xNeighborStarIdeal_of_isIndepSet {V : Type*} [Fintype V] (T : SimpleGraph V) (K : Type*)
    [CommRing K] [DecidableRel T.Adj] {A : Finset V} (hA : T.IsIndepSet (A : Set V)) :
    xNeighborStarIdeal T K A = xIdeal (Finset.univ.filter fun w ↦ ∃ a ∈ A, T.Adj a w) := by
  rw [xNeighborStarIdeal_def, ite_eq_left_iff.mpr]
  exact fun h ↦ absurd ((isIndepSet_coe_iff_forall T A).mp hA) h

/-- When `A` is not independent in `T`, `xNeighborStarIdeal T K A = ⊤`. -/
@[simp]
theorem xNeighborStarIdeal_of_not_isIndepSet {V : Type*} [Fintype V] (T : SimpleGraph V)
    (K : Type*) [CommRing K] [DecidableRel T.Adj] {A : Finset V}
    (hA : ¬ T.IsIndepSet (A : Set V)) : xNeighborStarIdeal T K A = ⊤ := by
  rw [xNeighborStarIdeal_def, ite_eq_right_iff.mpr]
  exact fun h ↦ absurd ((isIndepSet_coe_iff_forall T A).mpr h) hA

/-- `xNeighborStarIdeal T K ∅ = ⊥`. -/
@[grind =]
theorem xNeighborStarIdeal_empty {V : Type*} [Fintype V] (T : SimpleGraph V) (K : Type*)
    [CommRing K] [DecidableRel T.Adj] : xNeighborStarIdeal T K ∅ = ⊥ := by
  rw [xNeighborStarIdeal_of_isIndepSet T K (by simp [SimpleGraph.IsIndepSet])]
  simp

end IdealOperations

/-! ### 2. Edge and Path Families `edgesF`, `pathsF`, `pathsStarF` -/

section EdgeAndPathFamilies

/-- The edge family `Edge_f(T)` of pairs `{u, v}` (`T.Adj u v`, `u < v`) such that `u` or `v` is
adjacent to some `a` with `f a = 0` and `a < u`, `a < v`. -/
def edgesF {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (f : Fin n → Fin 2) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    T.Adj p.1 p.2 ∧ p.1 < p.2 ∧
      ∃ a : Fin n, f a = 0 ∧ a < p.1 ∧ a < p.2 ∧ (T.Adj p.1 a ∨ T.Adj p.2 a)).image
    fun p ↦ ({p.1, p.2} : Finset (Fin n))

/-- Definitional equation for `edgesF`. -/
theorem edgesF_def {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (f : Fin n → Fin 2) :
    edgesF T f =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        T.Adj p.1 p.2 ∧ p.1 < p.2 ∧
          ∃ a : Fin n, f a = 0 ∧ a < p.1 ∧ a < p.2 ∧ (T.Adj p.1 a ∨ T.Adj p.2 a)).image
        fun p ↦ ({p.1, p.2} : Finset (Fin n)) := by rfl

/-- Membership characterization for `edgesF`. -/
@[simp, grind =]
theorem mem_edgesF_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {f : Fin n → Fin 2} {S : Finset (Fin n)} :
    S ∈ edgesF T f ↔ ∃ u v : Fin n, T.Adj u v ∧ u < v ∧
      (∃ a : Fin n, f a = 0 ∧ a < u ∧ a < v ∧ (T.Adj u a ∨ T.Adj v a)) ∧ S = {u, v} := by
  simp only [edgesF_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨u, v, h, heq⟩ ↦ ⟨u, v, h.1, h.2.1, h.2.2, heq.symm⟩,
    fun ⟨u, v, hadj, huv, ha, hS⟩ ↦ ⟨u, v, ⟨hadj, huv, ha⟩, hS.symm⟩⟩

/-- Every set in `edgesF T f` is nonempty. -/
theorem nonempty_of_mem_edgesF {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {f : Fin n → Fin 2} {S : Finset (Fin n)} (hS : S ∈ edgesF T f) : S.Nonempty := by
  obtain ⟨u, _, _, _, _, rfl⟩ := mem_edgesF_iff.mp hS
  exact ⟨u, Finset.mem_insert_self u _⟩

/-- Minimum-labeled vertex of a walk `P : G.Walk u v`. -/
def walkMinVertex {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) : V :=
  P.support.foldl min u

/-- Definitional equation for `walkMinVertex`. -/
theorem walkMinVertex_def {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) : walkMinVertex P = P.support.foldl min u := by rfl

private lemma foldl_min_mem {V : Type*} [LinearOrder V] (a : V) (l : List V) :
    l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b ls ih =>
    have hmem := ih (min a b)
    rw [List.foldl_cons]
    rcases min_choice a b with h | h
    · rw [h] at hmem ⊢
      rcases List.mem_cons.mp hmem with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)
    · rw [h] at hmem ⊢; exact List.mem_cons_of_mem _ hmem

private lemma foldl_min_le {V : Type*} [LinearOrder V] (a : V) (l : List V) :
    l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b ls ih =>
    obtain ⟨h1, h2⟩ := ih (min a b)
    exact ⟨h1.trans (min_le_left a b), fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h1.trans (min_le_right a x)
      · exact h2 x hmem⟩

/-- `walkMinVertex P` belongs to `P.support`. -/
theorem walkMinVertex_mem_support {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) : walkMinVertex P ∈ P.support := by
  rw [walkMinVertex_def]
  rcases List.mem_cons.mp (foldl_min_mem u P.support) with h | h
  · rw [h]; exact P.start_mem_support
  · exact h

/-- `walkMinVertex P` is `≤` every vertex of `P.support`. -/
theorem walkMinVertex_le {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {w : V} (hw : w ∈ P.support) : walkMinVertex P ≤ w := by
  rw [walkMinVertex_def]; exact (foldl_min_le u P.support).2 w hw

/-- Any lower bound on `P.support` is `≤ walkMinVertex P`. -/
theorem le_walkMinVertex {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {x : V} (hx : ∀ w ∈ P.support, x ≤ w) : x ≤ walkMinVertex P :=
  hx (walkMinVertex P) (walkMinVertex_mem_support P)

/-- Uniqueness characterization of `walkMinVertex P`. -/
theorem eq_walkMinVertex_iff {V : Type*} [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {x : V} :
    x = walkMinVertex P ↔ x ∈ P.support ∧ ∀ w ∈ P.support, x ≤ w :=
  ⟨fun h ↦ h ▸ ⟨walkMinVertex_mem_support P, fun _ hw ↦ walkMinVertex_le P hw⟩,
    fun ⟨hx, hle⟩ ↦ le_antisymm (hle _ (walkMinVertex_mem_support P)) (walkMinVertex_le P hx)⟩

/-- Predicate characterizing paths `P ∈ Path'_f(T)` (`main.tex:493–498`). -/
def IsPathsPrimeF {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) {u v : Fin n}
    (P : T.Walk u v) : Prop :=
  P.IsPath ∧ u < v ∧
    f (walkMinVertex P) = 1 ∧
    walkMinVertex P ≠ u ∧ walkMinVertex P ≠ v ∧
    (∀ w ∈ endX P, f w = 0) ∧
    (∀ i : ℕ, 2 < i → i + 2 < P.length → f (P.getVert i) = 1)

/-- Definitional equation for `IsPathsPrimeF`. -/
theorem isPathsPrimeF_def {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) {u v : Fin n}
    (P : T.Walk u v) :
    IsPathsPrimeF T f P =
      (P.IsPath ∧ u < v ∧
        f (walkMinVertex P) = 1 ∧
        walkMinVertex P ≠ u ∧ walkMinVertex P ≠ v ∧
        (∀ w ∈ endX P, f w = 0) ∧
        (∀ i : ℕ, 2 < i → i + 2 < P.length → f (P.getVert i) = 1)) := by rfl

/-- Characterization of `IsPathsPrimeF`. -/
@[grind =]
theorem isPathsPrimeF_iff {n : ℕ} {T : SimpleGraph (Fin n)} {f : Fin n → Fin 2} {u v : Fin n}
    {P : T.Walk u v} :
    IsPathsPrimeF T f P ↔
      P.IsPath ∧ u < v ∧
        f (walkMinVertex P) = 1 ∧
        walkMinVertex P ≠ u ∧ walkMinVertex P ≠ v ∧
        (∀ w ∈ endX P, f w = 0) ∧
        (∀ i : ℕ, 2 < i → i + 2 < P.length → f (P.getVert i) = 1) := by
  rw [isPathsPrimeF_def]

/-- For any `P` satisfying `IsPathsPrimeF T f P`, `P.support.toFinset \ endX P` is nonempty (it
contains `walkMinVertex P`). -/
theorem IsPathsPrimeF.nonempty_sdiff_endX {n : ℕ} {T : SimpleGraph (Fin n)} {f : Fin n → Fin 2}
    {u v : Fin n} {P : T.Walk u v} (hP : IsPathsPrimeF T f P) :
    (P.support.toFinset \ endX P).Nonempty := by
  refine ⟨walkMinVertex P, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
    (walkMinVertex_mem_support P), fun hmem ↦ ?_⟩⟩
  by_cases hodd : Odd P.length
  · rw [endX_of_odd hodd, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hP.2.2.2.1 h
    · exact hP.2.2.2.2.1 h
  · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd), Finset.mem_singleton] at hmem
    exact hP.2.2.2.1 hmem

/-- The path-derived vertex-set family `Path_f(T)` (`main.tex:502`). -/
def pathsF {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) : Set (Finset (Fin n)) :=
  {S | ∃ (u v : Fin n) (P : T.Walk u v), IsPathsPrimeF T f P ∧ S = P.support.toFinset \ endX P}

/-- Definitional equation for `pathsF`. -/
theorem pathsF_def {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) :
    pathsF T f = {S | ∃ (u v : Fin n) (P : T.Walk u v),
      IsPathsPrimeF T f P ∧ S = P.support.toFinset \ endX P} := by rfl

/-- Membership characterization for `pathsF`. -/
@[simp, grind =]
theorem mem_pathsF_iff {n : ℕ} {T : SimpleGraph (Fin n)} {f : Fin n → Fin 2}
    {S : Finset (Fin n)} :
    S ∈ pathsF T f ↔ ∃ (u v : Fin n) (P : T.Walk u v),
      IsPathsPrimeF T f P ∧ S = P.support.toFinset \ endX P := by
  rw [pathsF_def, Set.mem_ofPred_eq]

/-- `pathsF T f` is finite. -/
theorem pathsF_finite {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) :
    (pathsF T f).Finite := Set.toFinite _

/-- The combined edge-and-path family `Path^*_f(T) = Edge_f(T) ∪ Path_f(T)` (`main.tex:500`). -/
def pathsStarF {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (f : Fin n → Fin 2) :
    Set (Finset (Fin n)) :=
  ↑(edgesF T f) ∪ pathsF T f

/-- Definitional equation for `pathsStarF`. -/
theorem pathsStarF_def {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (f : Fin n → Fin 2) : pathsStarF T f = ↑(edgesF T f) ∪ pathsF T f := by rfl

/-- Membership characterization for `pathsStarF`. -/
@[simp, grind =]
theorem mem_pathsStarF_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {f : Fin n → Fin 2} {S : Finset (Fin n)} :
    S ∈ pathsStarF T f ↔ S ∈ edgesF T f ∨ S ∈ pathsF T f := by
  rw [pathsStarF_def]; rfl

/-- `pathsStarF T f` is finite. -/
theorem pathsStarF_finite {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (f : Fin n → Fin 2) : (pathsStarF T f).Finite := Set.toFinite _

/-- Every set in `pathsStarF T f` is nonempty. -/
theorem nonempty_of_mem_pathsStarF {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {f : Fin n → Fin 2} {S : Finset (Fin n)} (hS : S ∈ pathsStarF T f) : S.Nonempty := by
  rcases mem_pathsStarF_iff.mp hS with h | h
  · exact nonempty_of_mem_edgesF h
  · obtain ⟨_, _, _, hP, rfl⟩ := mem_pathsF_iff.mp h; exact hP.nonempty_sdiff_endX

/-- Set-indexed family `Path^*_A(T) := Path^*_{1_{A^c}}(T)` (`main.tex:568`). -/
def pathsStarOfSet {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (A : Finset (Fin n)) :
    Set (Finset (Fin n)) :=
  pathsStarF T (fun i ↦ if i ∈ A then 0 else 1)

/-- Definitional equation for `pathsStarOfSet`. -/
theorem pathsStarOfSet_def {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (A : Finset (Fin n)) :
    pathsStarOfSet T A = pathsStarF T (fun i ↦ if i ∈ A then 0 else 1) := by rfl

/-- Membership characterization for `pathsStarOfSet`. -/
@[simp, grind =]
theorem mem_pathsStarOfSet_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {A S : Finset (Fin n)} :
    S ∈ pathsStarOfSet T A ↔ S ∈ pathsStarF T (fun i ↦ if i ∈ A then 0 else 1) := by
  rw [pathsStarOfSet_def]

/-- Any `f : Fin n → Fin 2` has `pathsStarF T f = pathsStarOfSet T (prefixZeroSet f n)`. -/
theorem pathsStarF_eq_pathsStarOfSet {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (f : Fin n → Fin 2) : pathsStarF T f = pathsStarOfSet T (prefixZeroSet f n) := by
  rw [pathsStarOfSet_def]
  congr 1; ext i; simp only [mem_prefixZeroSet, i.isLt, true_and]
  rcases fin_two_cases (f i) with h | h <;> simp [h]

end EdgeAndPathFamilies

/-! ### 3. Initial Ideal, Pair-Sum Bijection, and Stanley–Reisner Complex -/

section InitialIdealAndComplex

/-- Maps a finset `S : Finset (V ⊕ V)` to the pair `(S.toLeft, S.toRight)`. -/
def sumFinsetToPair {V : Type*} (S : Finset (V ⊕ V)) : Finset V × Finset V :=
  (S.toLeft, S.toRight)

/-- Definitional equation for `sumFinsetToPair`. -/
theorem sumFinsetToPair_def {V : Type*} (S : Finset (V ⊕ V)) :
    sumFinsetToPair S = (S.toLeft, S.toRight) := by rfl

/-- Maps a pair `(A, A')` of vertex finsets to `A.disjSum A' : Finset (V ⊕ V)`. -/
def pairToSumFinset {V : Type*} (A A' : Finset V) : Finset (V ⊕ V) :=
  A.disjSum A'

/-- Definitional equation for `pairToSumFinset`. -/
theorem pairToSumFinset_def {V : Type*} (A A' : Finset V) :
    pairToSumFinset A A' = A.disjSum A' := by rfl

/-- Left inverse: `sumFinsetToPair (pairToSumFinset A A') = (A, A')`. -/
@[simp, grind =]
theorem sumFinsetToPair_pairToSumFinset {V : Type*} (A A' : Finset V) :
    sumFinsetToPair (pairToSumFinset A A') = (A, A') := by
  simp [sumFinsetToPair_def, pairToSumFinset_def]

/-- Right inverse: `pairToSumFinset (sumFinsetToPair S).1 (sumFinsetToPair S).2 = S`. -/
@[simp, grind =]
theorem pairToSumFinset_sumFinsetToPair {V : Type*} (S : Finset (V ⊕ V)) :
    pairToSumFinset (sumFinsetToPair S).1 (sumFinsetToPair S).2 = S := by
  simp [sumFinsetToPair_def, pairToSumFinset_def, Finset.toLeft_disjSum_toRight]

/-- Cardinality of `pairToSumFinset A A'` equals `A.card + A'.card`. -/
@[simp, grind =]
theorem card_pairToSumFinset {V : Type*} (A A' : Finset V) :
    (pairToSumFinset A A').card = A.card + A'.card := by
  simp [pairToSumFinset_def]

/-- `Sum.inl a ∈ pairToSumFinset A A' ↔ a ∈ A`. -/
@[simp, grind =]
theorem mem_pairToSumFinset_inl {V : Type*} {A A' : Finset V} {a : V} :
    Sum.inl a ∈ pairToSumFinset A A' ↔ a ∈ A := by
  simp [pairToSumFinset_def]

/-- `Sum.inr b ∈ pairToSumFinset A A' ↔ b ∈ A'`. -/
@[simp, grind =]
theorem mem_pairToSumFinset_inr {V : Type*} {A A' : Finset V} {b : V} :
    Sum.inr b ∈ pairToSumFinset A A' ↔ b ∈ A' := by
  simp [pairToSumFinset_def]

/-- Injectivity of `pairToSumFinset`. -/
@[simp]
theorem pairToSumFinset_inj {V : Type*} {A₁ A₂ A'₁ A'₂ : Finset V} :
    pairToSumFinset A₁ A'₁ = pairToSumFinset A₂ A'₂ ↔ A₁ = A₂ ∧ A'₁ = A'₂ := by
  simp [pairToSumFinset_def]

/-- `pairToSumFinset A A' ⊆ pairToSumFinset B B' ↔ A ⊆ B ∧ A' ⊆ B'`. -/
theorem pairToSumFinset_subset_iff {V : Type*} {A₁ A₂ A'₁ A'₂ : Finset V} :
    pairToSumFinset A₁ A'₁ ⊆ pairToSumFinset A₂ A'₂ ↔ A₁ ⊆ A₂ ∧ A'₁ ⊆ A'₂ := by
  simp [pairToSumFinset_def, Finset.disjSum_subset]

/-- Monomial identity:
`squarefreeMonomial K (pairToSumFinset A A') = (∏ v ∈ A, xVar v) * ∏ v ∈ A', yVar v`. -/
theorem squarefreeMonomial_pairToSumFinset {V : Type*} (K : Type*) [CommRing K]
    (A A' : Finset V) :
    MvPolynomial.squarefreeMonomial K (pairToSumFinset A A') =
      (∏ v ∈ A, xVar v) * ∏ v ∈ A', yVar v := by
  rw [pairToSumFinset_def, ← Finset.map_inl_disjUnion_map_inr,
    MvPolynomial.squarefreeMonomial_disjUnion]
  simp only [MvPolynomial.squarefreeMonomial_def, Finset.prod_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, xVar_apply, yVar_apply]

/-- Initial ideal generated by leading terms of `ascendingTreeGroebnerSet T K`. -/
noncomputable def ascendingInitialIdeal {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*)
    [CommRing K] : Ideal (MvPolynomial (Fin n ⊕ Fin n) K) :=
  Ideal.span ((lssOrder (Fin n)).leadingTerm '' ascendingTreeGroebnerSet T K)

/-- Definitional equation for `ascendingInitialIdeal`. -/
theorem ascendingInitialIdeal_def {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*) [CommRing K] :
    ascendingInitialIdeal T K =
      Ideal.span ((lssOrder (Fin n)).leadingTerm '' ascendingTreeGroebnerSet T K) := by rfl

private def pathMonomialSupports {n : ℕ} (T : SimpleGraph (Fin n)) :
    Set (Finset (Fin n ⊕ Fin n)) :=
  {S | ∃ (u v : Fin n) (P : T.Walk u v), P.IsPath ∧ u < v ∧
    S = pairToSumFinset (endX P) (P.support.toFinset \ endX P)}

private lemma ascendingInitialIdeal_eq_span_squarefreeMonomial {n : ℕ}
    (T : SimpleGraph (Fin n)) (K : Type*) [CommRing K] :
    ascendingInitialIdeal T K =
      Ideal.span (MvPolynomial.squarefreeMonomial K '' pathMonomialSupports T) := by
  rw [ascendingInitialIdeal_def]
  congr 1; ext p
  simp only [Set.mem_image, mem_ascendingTreeGroebnerSet_iff, pathMonomialSupports,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨u, v, P, hP, huv, ⟨hodd, rfl⟩ | ⟨heven, rfl⟩⟩, rfl⟩
    · refine ⟨_, ⟨u, v, P, hP, huv, rfl⟩, ?_⟩
      rw [squarefreeMonomial_pairToSumFinset, ← gStar_of_odd T K hodd,
        leadingTerm_gStar T K huv P]
    · refine ⟨_, ⟨u, v, P, hP, huv, rfl⟩, ?_⟩
      rw [squarefreeMonomial_pairToSumFinset, ← gStar_of_even T K heven,
        leadingTerm_gStar T K huv P]
  · rintro ⟨_, ⟨u, v, P, hP, huv, rfl⟩, rfl⟩
    rw [squarefreeMonomial_pairToSumFinset, ← leadingTerm_gStar T K huv P]
    by_cases hodd : Odd P.length
    · exact ⟨gOddPath T K P, ⟨u, v, P, hP, huv, Or.inl ⟨hodd, rfl⟩⟩,
        by rw [gStar_of_odd T K hodd]⟩
    · exact ⟨gEvenPath T K P ∅,
        ⟨u, v, P, hP, huv, Or.inr ⟨Nat.not_odd_iff_even.mp hodd, rfl⟩⟩,
        by rw [gStar_of_even T K (Nat.not_odd_iff_even.mp hodd)]⟩

/-- `ascendingInitialIdeal T K` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_ascendingInitialIdeal {n : ℕ} (T : SimpleGraph (Fin n))
    (K : Type*) [CommRing K] :
    MvPolynomial.IsSquarefreeMonomialIdeal (ascendingInitialIdeal T K) := by
  rw [ascendingInitialIdeal_eq_span_squarefreeMonomial]
  exact MvPolynomial.isSquarefreeMonomialIdeal_span_image _

/-- The Stanley–Reisner complex `Δ(T, ℓ)` associated to `ascendingInitialIdeal T K`. -/
noncomputable def lssSimplicialComplex {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*)
    [CommRing K] : LowerSet (Finset (Fin n ⊕ Fin n)) :=
  (MvPolynomial.stanleyReisnerComplex (ascendingInitialIdeal T K)).ofSetLowerSet

/-- Definitional equation for `lssSimplicialComplex`. -/
theorem lssSimplicialComplex_def {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*) [CommRing K] :
    lssSimplicialComplex T K =
      (MvPolynomial.stanleyReisnerComplex (ascendingInitialIdeal T K)).ofSetLowerSet := by rfl

/-- Membership characterization for `lssSimplicialComplex`: `S ∈ lssSimplicialComplex T K` iff
`squarefreeMonomial K S ∉ ascendingInitialIdeal T K`. -/
@[simp, grind =]
theorem mem_lssSimplicialComplex_iff_notMem {n : ℕ} {T : SimpleGraph (Fin n)} {K : Type*}
    [CommRing K] {S : Finset (Fin n ⊕ Fin n)} :
    S ∈ lssSimplicialComplex T K ↔
      MvPolynomial.squarefreeMonomial K S ∉ ascendingInitialIdeal T K := by
  rw [lssSimplicialComplex_def, LowerSet.mem_ofSetLowerSet,
    MvPolynomial.coe_mem_stanleyReisnerComplex_iff]

/-- The Stanley–Reisner ideal of `lssSimplicialComplex T K` equals `ascendingInitialIdeal T K`. -/
theorem stanleyReisnerIdeal_lssSimplicialComplex_eq {n : ℕ} (T : SimpleGraph (Fin n))
    (K : Type*) [CommRing K] :
    MvPolynomial.stanleyReisnerIdeal K (lssSimplicialComplex T K).toSetLowerSet =
      ascendingInitialIdeal T K := by
  rw [lssSimplicialComplex_def, MvPolynomial.toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex]
  exact MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp
    (isSquarefreeMonomialIdeal_ascendingInitialIdeal T K)

end InitialIdealAndComplex

/-! ### 4. Iterated Ideal Operations, Lemma 3.1, and Initial Complex -/

section IteratedOpsAndLemma31

private lemma image_squarefreeMonomial_eq {ι R : Type*} [CommRing R] (𝒮 : Set (Finset ι)) :
    MvPolynomial.squarefreeMonomial R '' 𝒮 =
      (fun d ↦ MvPolynomial.monomial d (1 : R)) ''
        ((fun S : Finset ι ↦ S.sum fun i ↦ Finsupp.single i 1) '' 𝒮) := by
  ext q; simp [Set.mem_image, MvPolynomial.squarefreeMonomial_eq_monomial]

private lemma squarefreeMonomial_mem_span_iff {ι R : Type*} [CommRing R] [Nontrivial R]
    (𝒮 : Set (Finset ι)) (σ : Finset ι) :
    MvPolynomial.squarefreeMonomial R σ ∈
        Ideal.span (MvPolynomial.squarefreeMonomial R '' 𝒮) ↔ ∃ τ ∈ 𝒮, τ ⊆ σ := by
  classical
  refine ⟨fun hmem ↦ ?_, fun ⟨τ, hτ, hsub⟩ ↦ (MvPolynomial.squarefreeMonomial_dvd_of_subset R
    hsub).elim fun q hq ↦ hq ▸ Ideal.mul_mem_right q _ (Ideal.subset_span ⟨τ, hτ, rfl⟩)⟩
  rw [image_squarefreeMonomial_eq, MvPolynomial.squarefreeMonomial_eq_monomial,
    MvPolynomial.mem_ideal_span_monomial_image] at hmem
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hle⟩ := hmem (σ.sum fun i ↦ Finsupp.single i 1) (by simp)
  exact ⟨τ, hτ, by simpa only [MvPolynomial.support_finset_sum_single_one, Finset.coe_subset]
    using MvPolynomial.finset_sum_single_one_le_iff.mp hle⟩

private lemma colon_span_squarefreeMonomial {ι R : Type*} [CommRing R] [DecidableEq ι]
    (𝒮 : Set (Finset ι)) (v : ι) :
    (Ideal.span (MvPolynomial.squarefreeMonomial R '' 𝒮)).colon
        (Ideal.span {(MvPolynomial.X v : MvPolynomial ι R)}) =
      Ideal.span (MvPolynomial.squarefreeMonomial R '' ((fun S ↦ S.erase v) '' 𝒮)) := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [Ideal.mem_colon_span_singleton, image_squarefreeMonomial_eq,
      MvPolynomial.mem_ideal_span_monomial_image] at hp
    rw [p.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
    obtain ⟨_, ⟨S, hS, rfl⟩, hSle⟩ := hp (m + Finsupp.single v 1)
      (by simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X] using hm)
    have hle : ((S.erase v).sum fun i ↦ Finsupp.single i 1) ≤ m :=
      MvPolynomial.finset_sum_single_one_le_iff.mpr fun i hi ↦ by
        obtain ⟨hiv, hiS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
        have hmi := Finsupp.mem_support_iff.mp
          (MvPolynomial.finset_sum_single_one_le_iff.mp hSle (Finset.mem_coe.mpr hiS))
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        exact fun h0 ↦ by simp [Finsupp.add_apply, h0, hiv.symm] at hmi
    obtain ⟨d, hdm⟩ := le_iff_exists_add.mp hle
    rw [hdm, add_comm, ← mul_one (p.coeff _), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.squarefreeMonomial_eq_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨S.erase v, ⟨S, hS, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_colon_span_singleton]; dsimp only
    by_cases hv : v ∈ S
    · rw [mul_comm, ← MvPolynomial.squarefreeMonomial_insert R (Finset.notMem_erase v S),
        Finset.insert_erase hv]; exact Ideal.subset_span ⟨S, hS, rfl⟩
    · rw [Finset.erase_eq_of_notMem hv]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨S, hS, rfl⟩)

private lemma xIdeal_eq_span_squarefreeMonomial {V K : Type*} [CommRing K] (B : Finset V) :
    (xIdeal B : Ideal (MvPolynomial (V ⊕ V) K)) = Ideal.span (MvPolynomial.squarefreeMonomial K ''
      ((fun b ↦ ({Sum.inl b} : Finset (V ⊕ V))) '' (B : Set V))) := by
  rw [xIdeal_def, Set.image_image]; congr 1; ext p
  simp [MvPolynomial.squarefreeMonomial_singleton, xVar_apply]

private lemma yIdeal_eq_span_squarefreeMonomial {V K : Type*} [CommRing K] (B' : Finset V) :
    (yIdeal B' : Ideal (MvPolynomial (V ⊕ V) K)) =
      Ideal.span (MvPolynomial.squarefreeMonomial K ''
        ((fun b ↦ ({Sum.inr b} : Finset (V ⊕ V))) '' (B' : Set V))) := by
  rw [yIdeal_def, Set.image_image]; congr 1; ext p
  simp [MvPolynomial.squarefreeMonomial_singleton, yVar_apply]

private lemma iSup_yProdIdeal_eq_span_squarefreeMonomial {V K : Type*} [CommRing K]
    (ℱ : Set (Finset V)) (t : Finset V → Finset V) :
    (⨆ S ∈ ℱ, (yProdIdeal (t S) : Ideal (MvPolynomial (V ⊕ V) K))) =
      Ideal.span (MvPolynomial.squarefreeMonomial K ''
        ((fun S ↦ pairToSumFinset ∅ (t S)) '' ℱ)) := by
  have heq : ∀ S, (yProdIdeal (t S) : Ideal (MvPolynomial (V ⊕ V) K)) =
      Ideal.span {MvPolynomial.squarefreeMonomial K (pairToSumFinset ∅ (t S))} := fun S ↦ by
    rw [yProdIdeal_def, squarefreeMonomial_pairToSumFinset, Finset.prod_empty, one_mul]
  simp_rw [heq]; refine le_antisymm (iSup₂_le fun S hS ↦ Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨_, ⟨S, hS, rfl⟩, rfl⟩)))
    (Ideal.span_le.mpr ?_)
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  exact le_iSup₂ (f := fun S _ ↦ Ideal.span
    {MvPolynomial.squarefreeMonomial K (pairToSumFinset ∅ (t S))}) S hS (Ideal.subset_span rfl)

private def iterXSupports {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin 2) (k : ℕ) :
    Set (Finset (Fin n ⊕ Fin n)) :=
  ((fun b ↦ ({Sum.inl b} : Finset (Fin n ⊕ Fin n))) '' (prefixOneSet f k : Set (Fin n))) ∪
    {S | ∃ (u v : Fin n) (P : T.Walk u v), P.IsPath ∧ u < v ∧
      S = pairToSumFinset (endX P \ prefixZeroSet f k) (P.support.toFinset \ endX P)}

private lemma iterXOp_ascendingInitialIdeal_aux {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*)
    [CommRing K] (f : Fin n → Fin 2) :
    ∀ k ≤ n, iterXOp (ascendingInitialIdeal T K) f k =
      Ideal.span (MvPolynomial.squarefreeMonomial K '' iterXSupports T f k) := by
  intro k hk; induction k with
  | zero =>
    rw [iterXOp_zero, ascendingInitialIdeal_eq_span_squarefreeMonomial]
    congr 2; ext S; simp [iterXSupports, pathMonomialSupports]
  | succ k ih =>
    have hkn : k < n := hk; let v : Fin n := ⟨k, hkn⟩
    rw [iterXOp_succ _ _ hkn, ih (Nat.le_of_lt hkn)]
    by_cases hfv : f v = 0
    · rw [hfv, idealColonOrAdd_zero, xVar_apply, colon_span_squarefreeMonomial]; congr 2
      rw [iterXSupports, Set.image_union, iterXSupports, prefixOneSet_succ_of_eq_zero hkn hfv,
        prefixZeroSet_succ_of_eq_zero hkn hfv]; congr 1
      · rw [Set.image_image]; refine Set.image_congr fun b hb ↦ ?_
        have hbv : b ≠ v := fun h ↦ absurd
          ((h ▸ mem_prefixOneSet.mp (Finset.mem_coe.mp hb)).2.symm.trans hfv) (by decide)
        exact Finset.erase_eq_of_notMem <| Finset.notMem_singleton.mpr fun h ↦
          hbv (Sum.inl.inj h.symm)
      · ext S; simp only [Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, ⟨u, w, P, hP, huw, hS⟩, he⟩ ↦ ⟨u, w, P, hP, huw, ?_⟩,
          fun ⟨u, w, P, hP, huw, hS⟩ ↦ ⟨_, ⟨u, w, P, hP, huw, rfl⟩, ?_⟩⟩
        · rw [← he, hS, Finset.sdiff_insert]; ext (x | x) <;> simp [Finset.mem_erase]
        · rw [hS, Finset.sdiff_insert]; ext (x | x) <;> simp [Finset.mem_erase]
    · have hfv1 : f v = 1 := (fin_two_cases (f v)).resolve_left hfv
      rw [hfv1, idealColonOrAdd_one, xVar_apply, ← MvPolynomial.squarefreeMonomial_singleton,
        ← Set.image_singleton, ← Ideal.span_union, ← Set.image_union, Set.union_comm,
        Set.singleton_union]; congr 2
      ext S; simp only [iterXSupports, prefixOneSet_succ_of_ne_zero hkn hfv,
        prefixZeroSet_succ_of_ne_zero hkn hfv, Finset.coe_insert, Set.image_insert_eq,
        Set.mem_insert_iff, Set.mem_union]; tauto

/-- Explicit formula for `iterXOp (ascendingInitialIdeal T K) f n`. -/
theorem iterXOp_ascendingInitialIdeal_eq {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*)
    [CommRing K] (f : Fin n → Fin 2) :
    iterXOp (ascendingInitialIdeal T K) f n =
      xIdeal (prefixOneSet f n) ⊔
        ⨆ S ∈ {S : Finset (Fin n) | ∃ (u v : Fin n) (P : T.Walk u v),
          P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧
          S = P.support.toFinset \ endX P}, yProdIdeal S := by
  let ℱ : Set (Finset (Fin n)) := {S | ∃ (u v : Fin n) (P : T.Walk u v),
    P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧ S = P.support.toFinset \ endX P}
  change _ = xIdeal (prefixOneSet f n) ⊔ ⨆ S ∈ ℱ, yProdIdeal S
  rw [iterXOp_ascendingInitialIdeal_aux T K f n le_rfl]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨_, (⟨b, hb, rfl⟩ | ⟨u, v, P, hP, huv, rfl⟩), rfl⟩
    · rw [SetLike.mem_coe, MvPolynomial.squarefreeMonomial_singleton, ← xVar_apply]
      exact Ideal.mem_sup_left (xVar_mem_xIdeal hb)
    · by_cases hend : endX P ⊆ prefixZeroSet f n
      · rw [Finset.sdiff_eq_empty_iff_subset.mpr hend, SetLike.mem_coe,
          squarefreeMonomial_pairToSumFinset, Finset.prod_empty, one_mul]
        exact Ideal.mem_sup_right ((le_iSup₂ (f := fun S (_ : S ∈ ℱ) ↦ (yProdIdeal S : Ideal _))
          _ ⟨u, v, P, hP, huv, hend, rfl⟩) (by rw [yProdIdeal_def]; exact Ideal.subset_span rfl))
      · obtain ⟨b, hb_end, hb_nmem⟩ := Finset.not_subset.mp hend
        rw [SetLike.mem_coe, squarefreeMonomial_pairToSumFinset,
          ← Finset.mul_prod_erase _ _ (Finset.mem_sdiff.mpr ⟨hb_end, hb_nmem⟩), mul_assoc]
        exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _
          (xVar_mem_xIdeal (compl_prefixZeroSet f ▸ Finset.mem_compl.mpr hb_nmem)))
  · rw [xIdeal_eq_span_squarefreeMonomial, iSup_yProdIdeal_eq_span_squarefreeMonomial ℱ
      (fun S ↦ S), ← Ideal.span_union, ← Set.image_union]
    refine Ideal.span_mono (Set.image_mono ?_)
    rintro _ (⟨b, hb, rfl⟩ | ⟨_, ⟨u, v, P, hP, huv, hend, rfl⟩, rfl⟩)
    exacts [Or.inl ⟨b, hb, rfl⟩,
      Or.inr ⟨u, v, P, hP, huv, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hend]⟩]

private def iterYSupports {n : ℕ} (T : SimpleGraph (Fin n)) (f g : Fin n → Fin 2) (m : ℕ) :
    Set (Finset (Fin n ⊕ Fin n)) :=
  ((fun b ↦ ({Sum.inl b} : Finset (Fin n ⊕ Fin n))) '' (prefixOneSet f n : Set (Fin n))) ∪
  (((fun b ↦ ({Sum.inr b} : Finset (Fin n ⊕ Fin n))) '' (suffixOneSet g m : Set (Fin n))) ∪
    ((fun S ↦ pairToSumFinset ∅ (S \ suffixZeroSet g m)) ''
      {S : Finset (Fin n) | ∃ (u v : Fin n) (P : T.Walk u v),
        P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧ S = P.support.toFinset \ endX P}))

private lemma iterYOp_iterXOp_ascendingInitialIdeal_aux {n : ℕ} (T : SimpleGraph (Fin n))
    (K : Type*) [CommRing K] (f g : Fin n → Fin 2) :
    ∀ m ≤ n, iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g m =
      Ideal.span (MvPolynomial.squarefreeMonomial K '' iterYSupports T f g m) := by
  intro m hm; induction m with
  | zero =>
    rw [iterYOp_zero, iterXOp_ascendingInitialIdeal_eq, xIdeal_eq_span_squarefreeMonomial,
      iSup_yProdIdeal_eq_span_squarefreeMonomial _ (fun S ↦ S), ← Ideal.span_union,
      ← Set.image_union]; congr 2; ext S; simp [iterYSupports]
  | succ m ih =>
    have hmn : m < n := hm; let v : Fin n := ⟨n - 1 - m, by omega⟩
    rw [iterYOp_succ _ _ hmn, ih (Nat.le_of_lt hmn)]
    by_cases hgv : g v = 0
    · rw [hgv, idealColonOrAdd_zero, yVar_apply, colon_span_squarefreeMonomial]; congr 2
      rw [iterYSupports, Set.image_union, Set.image_union, iterYSupports,
        suffixOneSet_succ_of_eq_zero hmn hgv, suffixZeroSet_succ_of_eq_zero hmn hgv]; congr 1
      · rw [Set.image_image]; exact Set.image_congr fun b _ ↦ Finset.erase_eq_of_notMem (by simp)
      · congr 1
        · rw [Set.image_image]; refine Set.image_congr fun b hb ↦ ?_
          have hbv : b ≠ v := fun h ↦ absurd
            ((h ▸ mem_suffixOneSet.mp (Finset.mem_coe.mp hb)).2.symm.trans hgv) (by decide)
          exact Finset.erase_eq_of_notMem <| Finset.notMem_singleton.mpr fun h ↦
            hbv (Sum.inr.inj h.symm)
        · rw [Set.image_image]; refine Set.image_congr fun S _ ↦ ?_
          rw [Finset.sdiff_insert]; ext (x | x) <;> simp [Finset.mem_erase]
    · have hgv1 : g v = 1 := (fin_two_cases (g v)).resolve_left hgv
      rw [hgv1, idealColonOrAdd_one, yVar_apply, ← MvPolynomial.squarefreeMonomial_singleton,
        ← Set.image_singleton, ← Ideal.span_union, ← Set.image_union, Set.union_comm,
        Set.singleton_union]; congr 2
      ext S; simp only [iterYSupports, suffixOneSet_succ_of_ne_zero hmn hgv,
        suffixZeroSet_succ_of_ne_zero hmn hgv, Finset.coe_insert, Set.image_insert_eq,
        Set.mem_insert_iff, Set.mem_union]; tauto

/-- Explicit formula for `iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g n`. -/
theorem iterYOp_iterXOp_ascendingInitialIdeal_eq {n : ℕ} (T : SimpleGraph (Fin n)) (K : Type*)
    [CommRing K] (f g : Fin n → Fin 2) :
    iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g n =
      xIdeal (prefixOneSet f n) ⊔ yIdeal (suffixOneSet g n) ⊔
        ⨆ S ∈ {S : Finset (Fin n) | ∃ (u v : Fin n) (P : T.Walk u v),
          P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧
          S = P.support.toFinset \ endX P}, yProdIdeal (S \ suffixZeroSet g n) := by
  rw [iterYOp_iterXOp_ascendingInitialIdeal_aux T K f g n le_rfl,
    xIdeal_eq_span_squarefreeMonomial, yIdeal_eq_span_squarefreeMonomial,
    iSup_yProdIdeal_eq_span_squarefreeMonomial _ (fun S ↦ S \ suffixZeroSet g n),
    sup_assoc, ← Ideal.span_union, ← Ideal.span_union, ← Set.image_union, ← Set.image_union]; rfl

private lemma two_step_path_support_sdiff {n : ℕ} {T : SimpleGraph (Fin n)} {f : Fin n → Fin 2}
    {a x y : Fin n} (ha0 : f a = 0) (hax : a < x) (hay : a < y) (hxy : x ≠ y)
    (hadj1 : T.Adj a x) (hadj2 : T.Adj x y) :
    ∃ (u v : Fin n) (P : T.Walk u v), P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧
      ({x, y} : Finset (Fin n)) = P.support.toFinset \ endX P := by
  let P : T.Walk a y := .cons hadj1 (.cons hadj2 .nil)
  have hend : endX P = {a} := endX_of_even ⟨1, rfl⟩
  exact ⟨a, y, P, (SimpleGraph.Walk.isPath_def _).mpr (by simp [P, hax.ne, hay.ne, hxy]), hay,
    hend ▸ Finset.singleton_subset_iff.mpr (mem_prefixZeroSet.mpr ⟨a.isLt, ha0⟩), by
      rw [hend]; simp [P, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem
        (show a ∉ ({x, y} : Finset (Fin n)) by simp [hax.ne, hay.ne])]⟩

private lemma pathsStarF_subset_pathYSupports {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] {f : Fin n → Fin 2} {S : Finset (Fin n)} (hS : S ∈ pathsStarF T f) :
    ∃ (u v : Fin n) (P : T.Walk u v), P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧
      S = P.support.toFinset \ endX P := by
  rcases mem_pathsStarF_iff.mp hS with hE | hP
  · obtain ⟨u, v, hadj, huv, ⟨a, ha0, hau, hav, hua | hva⟩, rfl⟩ := mem_edgesF_iff.mp hE
    exacts [two_step_path_support_sdiff ha0 hau hav (ne_of_lt huv) hua.symm hadj,
      by simpa [Finset.pair_comm] using
        two_step_path_support_sdiff ha0 hav hau (ne_of_gt huv) hva.symm hadj.symm]
  · obtain ⟨u, v, P, hPr, rfl⟩ := mem_pathsF_iff.mp hP
    exact ⟨u, v, P, hPr.1, hPr.2.1,
      fun w hw ↦ mem_prefixZeroSet.mpr ⟨w.isLt, hPr.2.2.2.2.2.1 w hw⟩, rfl⟩

private lemma walkMinVertex_eq_of_unimodal {n : ℕ} {T : SimpleGraph (Fin n)} {u v : Fin n}
    {P : T.Walk u v} {k : ℕ} (hdec : ∀ i < k, P.getVert (i + 1) < P.getVert i)
    (hinc : ∀ i, k ≤ i → i < P.length → P.getVert i < P.getVert (i + 1)) :
    P.getVert k = walkMinVertex P := by
  refine (eq_walkMinVertex_iff P).mpr ⟨P.getVert_mem_support k, fun w hw ↦ ?_⟩
  obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rcases le_total j k with hjk | hkj
  · have hle : ∀ d, j + d ≤ k → P.getVert (j + d) ≤ P.getVert j := Nat.rec (fun _ ↦ le_rfl)
      fun d ih hd ↦ (hdec (j + d) (by omega)).le.trans (ih (by omega))
    simpa [Nat.add_sub_of_le hjk] using hle (k - j) (by omega)
  · have hle : ∀ d, k + d ≤ P.length → P.getVert k ≤ P.getVert (k + d) := Nat.rec
      (fun _ ↦ le_rfl) fun d ih hd ↦ (ih (by omega)).trans (hinc (k + d) (by omega) (by omega)).le
    simpa [Nat.add_sub_of_le hkj] using hle (j - k) (by omega)

private lemma getVert_mem_sdiff_endX {n : ℕ} {T : SimpleGraph (Fin n)} {u v : Fin n}
    {P : T.Walk u v} (hP : P.IsPath) {i : ℕ} (hi : i ≤ P.length) (hi0 : 0 < i)
    (hiL : i < P.length ∨ Even P.length) : P.getVert i ∈ P.support.toFinset \ endX P := by
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (P.getVert_mem_support i), fun hmem ↦ ?_⟩
  have hne_u : P.getVert i ≠ u := fun h ↦ by have := (hP.getVert_eq_start_iff hi).mp h; omega
  by_cases hodd : Odd P.length
  · have hilt : i < P.length := hiL.resolve_right (Nat.not_even_iff_odd.mpr hodd)
    rw [endX_of_odd hodd, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim hne_u fun h ↦ by have := (hP.getVert_eq_end_iff hi).mp h; omega
  · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd), Finset.mem_singleton] at hmem
    exact hne_u hmem

private lemma exists_edgeF_of_adj {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {f : Fin n → Fin 2} {S : Finset (Fin n)} {a x y : Fin n} (ha : f a = 0)
    (hax : a < x) (hxy : x < y) (hadj_ax : T.Adj a x) (hadj_xy : T.Adj x y)
    (hxS : x ∈ S) (hyS : y ∈ S) : ∃ E ∈ pathsStarF T f, E ⊆ S :=
  ⟨{x, y}, mem_pathsStarF_iff.mpr (Or.inl (mem_edgesF_iff.mpr
    ⟨x, y, hadj_xy, hxy, ⟨a, ha, hax, hax.trans hxy, Or.inl hadj_ax.symm⟩, rfl⟩)),
    Finset.insert_subset_iff.mpr ⟨hxS, Finset.singleton_subset_iff.mpr hyS⟩⟩

/-- Every path `P : T.Walk u v` (`u < v`) whose `x`-endpoints lie in an independent set
`prefixZeroSet f n` contains an element `E ∈ pathsStarF T f` inside `P.support.toFinset \ endX P`.
-/
theorem exists_pathsStarF_subset_of_isIndepSet {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n)))
    {f : Fin n → Fin 2} (hIndep : T.IsIndepSet (prefixZeroSet f n : Set (Fin n)))
    {u v : Fin n} {P : T.Walk u v} (hP : P.IsPath) (huv : u < v)
    (hend : endX P ⊆ prefixZeroSet f n) :
    ∃ E ∈ pathsStarF T f, E ⊆ P.support.toFinset \ endX P := by
  have huA : u ∈ prefixZeroSet f n := hend <| by
    rcases Nat.even_or_odd P.length with h | h <;> simp [endX_of_even, endX_of_odd, h]
  have hfu : f u = 0 := (mem_prefixZeroSet.mp huA).2
  have hlen2 : 2 ≤ P.length := by
    by_contra! hlt; rcases (by omega : P.length = 0 ∨ P.length = 1) with h0 | h1
    · exact (ne_of_lt huv) (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    · exact (isIndepSet_coe_iff_forall T _).mp hIndep u huA v
        (hend (by rw [endX_of_odd (h1 ▸ odd_one)]; simp)) (by
          simpa [P.getVert_zero, h1 ▸ P.getVert_length] using
            P.adj_getVert_succ (i := 0) (by omega))
  obtain ⟨k, hkL, hdec, hinc⟩ := hℓ.unimodal_getVert hP
  simp only [Equiv.refl_apply] at hdec hinc
  have hmin : P.getVert k = walkMinVertex P := walkMinVertex_eq_of_unimodal hdec hinc
  have hk_lt_L : k < P.length := lt_of_le_of_ne hkL fun heq ↦
    not_lt_of_ge (by simpa [← hmin, heq] using walkMinVertex_le P P.start_mem_support) huv
  have hR : ∀ {i}, k ≤ i → i + 2 ≤ P.length → (i + 2 < P.length ∨ Even P.length) →
      f (P.getVert i) = 0 → ∃ E ∈ pathsStarF T f, E ⊆ P.support.toFinset \ endX P :=
    fun hki hi2 hiend hfi ↦ exists_edgeF_of_adj hfi (hinc _ hki (by omega))
      (hinc _ (by omega) (by omega)) (P.adj_getVert_succ (by omega))
      (P.adj_getVert_succ (by omega)) (getVert_mem_sdiff_endX hP (by omega) (by omega)
        (Or.inl (by omega))) (getVert_mem_sdiff_endX hP hi2 (by omega) hiend)
  have hL : ∀ {i}, 2 < i → i ≤ k → f (P.getVert i) = 0 →
      ∃ E ∈ pathsStarF T f, E ⊆ P.support.toFinset \ endX P := by
    intro i hi2 hik hfi; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
    exact exists_edgeF_of_adj hfi (hdec _ (by omega)) (hdec _ (by omega))
      (P.adj_getVert_succ (by omega)).symm (P.adj_getVert_succ (by omega)).symm
      (getVert_mem_sdiff_endX hP (by omega) (by omega) (Or.inl (by omega)))
      (getVert_mem_sdiff_endX hP (by omega) (by omega) (Or.inl (by omega)))
  by_cases hfk : f (P.getVert k) = 0
  · if hk2 : 2 < k then exact hL hk2 le_rfl hfk
    else if hkR : k + 2 < P.length ∨ (k + 2 = P.length ∧ Even P.length) then
      exact hR le_rfl (by omega) (hkR.elim Or.inl fun h ↦ Or.inr h.2) hfk
    else
      have hkA : P.getVert k ∈ prefixZeroSet f n := mem_prefixZeroSet.mpr ⟨Fin.isLt _, hfk⟩
      have hk0 : k ≠ 0 := fun h ↦ hkR (Or.inr ⟨by omega, (by omega : P.length = 2) ▸ even_two⟩)
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact absurd (by simpa [P.getVert_zero] using P.adj_getVert_succ (i := 0) (by omega))
          ((isIndepSet_coe_iff_forall T _).mp hIndep u huA _ hkA)
      · have hL3 : P.length = 3 := by_contra fun _ ↦
          hkR (Or.inr ⟨by omega, (by omega : P.length = 4) ▸ (by decide : Even 4)⟩)
        exact absurd (by simpa [hL3 ▸ P.getVert_length] using
          P.adj_getVert_succ (i := 2) (by omega)) ((isIndepSet_coe_iff_forall T _).mp hIndep _
          hkA v (hend (by rw [endX_of_odd (hL3 ▸ (by decide : Odd 3))]; simp)))
  · have hfk1 : f (P.getVert k) = 1 := (fin_two_cases (f (P.getVert k))).resolve_left hfk
    by_cases hcond4 : ∀ i : ℕ, 2 < i → i + 2 < P.length → f (P.getVert i) = 1
    · refine ⟨P.support.toFinset \ endX P, mem_pathsStarF_iff.mpr (Or.inr (mem_pathsF_iff.mpr
        ⟨u, v, P, isPathsPrimeF_iff.mpr ⟨hP, huv, hmin ▸ hfk1, fun hmu ↦ by
          rw [← hmu, ← hmin] at hfu; exact absurd (hfu.symm.trans hfk1) (by decide),
          ne_of_lt ((walkMinVertex_le P P.start_mem_support).trans_lt huv),
          fun w hw ↦ (mem_prefixZeroSet.mp (hend hw)).2, hcond4⟩, rfl⟩)), Finset.Subset.rfl⟩
    · push Not at hcond4; obtain ⟨i, hi2, hiL, hfi_ne⟩ := hcond4
      have hfi0 : f (P.getVert i) = 0 := (fin_two_cases (f (P.getVert i))).resolve_right hfi_ne
      rcases lt_or_gt_of_ne (fun h : i = k ↦
          absurd (by rw [h, hfk1] at hfi0; exact hfi0) (by decide)) with hilt | hklt
      exacts [hL hi2 hilt.le hfi0, hR hklt.le (by omega) (Or.inl hiL) hfi0]

/-- Set-indexed version of `exists_pathsStarF_subset_of_isIndepSet` for `pathsStarOfSet T A`. -/
theorem exists_pathsStarOfSet_subset_of_isIndepSet {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n)))
    {A : Finset (Fin n)} (hIndep : T.IsIndepSet (A : Set (Fin n)))
    {u v : Fin n} {P : T.Walk u v} (hP : P.IsPath) (huv : u < v) (hend : endX P ⊆ A) :
    ∃ E ∈ pathsStarOfSet T A, E ⊆ P.support.toFinset \ endX P := by
  have hpref : prefixZeroSet (fun i ↦ if i ∈ A then (0 : Fin 2) else 1) n = A := by
    ext i; simp only [mem_prefixZeroSet, i.isLt, true_and]; by_cases hi : i ∈ A <;> simp [hi]
  rw [pathsStarOfSet_def]
  rw [← hpref] at hIndep hend
  exact exists_pathsStarF_subset_of_isIndepSet hℓ hIndep hP huv hend

private lemma xNeighborStarIdeal_le_xIdeal_of_isIndepSet {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (K : Type*) [CommRing K] {f : Fin n → Fin 2}
    (hIndep : T.IsIndepSet (prefixZeroSet f n : Set (Fin n))) :
    xNeighborStarIdeal T K (prefixZeroSet f n) ≤ xIdeal (prefixOneSet f n) := by
  rw [xNeighborStarIdeal_of_isIndepSet T K hIndep]; refine xIdeal_mono fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rw [← compl_prefixZeroSet, Finset.mem_compl]; intro hwA; obtain ⟨a, ha, hadj⟩ := hw
  exact (isIndepSet_coe_iff_forall T _).mp hIndep a ha w hwA hadj

/-- Lemma 3.1 (`main.tex:511`): explicit generator description of `(I_{n, f})^{n, g}`. -/
theorem lemma_3_1 {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (K : Type*)
    [CommRing K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) (f g : Fin n → Fin 2) :
    iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g n =
      xIdeal (prefixOneSet f n) ⊔ xNeighborStarIdeal T K (prefixZeroSet f n) ⊔
        yIdeal (suffixOneSet g n) ⊔ ⨆ S ∈ pathsStarF T f, yProdIdeal (S \ suffixZeroSet g n) := by
  by_cases hIndep : T.IsIndepSet (prefixZeroSet f n : Set (Fin n))
  · rw [sup_eq_left.mpr (xNeighborStarIdeal_le_xIdeal_of_isIndepSet K hIndep),
      iterYOp_iterXOp_ascendingInitialIdeal_eq]
    congr 1; refine le_antisymm (iSup₂_le fun S ⟨u, v, P, hP, huv, hend, hS⟩ ↦ ?_)
      (iSup₂_le fun S hS ↦ le_iSup₂ (f := fun S _ ↦ yProdIdeal (S \ suffixZeroSet g n)) S
        (pathsStarF_subset_pathYSupports hS))
    obtain ⟨E, hE, hES⟩ := exists_pathsStarF_subset_of_isIndepSet hℓ hIndep hP huv hend
    exact hS ▸ (yProdIdeal_anti (Finset.sdiff_subset_sdiff hES Finset.Subset.rfl)).trans
      (le_iSup₂ (f := fun E _ ↦ yProdIdeal (E \ suffixZeroSet g n)) E hE)
  · let ℱ : Set (Finset (Fin n)) := {S | ∃ (u v : Fin n) (P : T.Walk u v),
      P.IsPath ∧ u < v ∧ endX P ⊆ prefixZeroSet f n ∧ S = P.support.toFinset \ endX P}
    rw [xNeighborStarIdeal_of_not_isIndepSet T K hIndep, sup_top_eq, top_sup_eq, top_sup_eq,
      iterYOp_iterXOp_ascendingInitialIdeal_eq]
    change _ ⊔ _ ⊔ ⨆ S ∈ ℱ, yProdIdeal (S \ suffixZeroSet g n) = ⊤
    rw [isIndepSet_coe_iff_forall] at hIndep; push Not at hIndep
    obtain ⟨a₁, ha₁, a₂, ha₂, hadj⟩ := hIndep; have hne : a₁ ≠ a₂ := T.ne_of_adj hadj
    wlog hlt : a₁ < a₂ generalizing a₁ a₂
    · exact this a₂ ha₂ a₁ ha₁ hadj.symm hne.symm ((lt_or_gt_of_ne hne).resolve_left hlt)
    let P : T.Walk a₁ a₂ := .cons hadj .nil
    have hle := le_iSup₂ (f := fun S (_ : S ∈ ℱ) ↦ (yProdIdeal (S \ suffixZeroSet g n) :
      Ideal (MvPolynomial (Fin n ⊕ Fin n) K))) ∅ ⟨a₁, a₂, P, (SimpleGraph.Walk.isPath_def _).mpr
        (by simp [P, ne_of_lt hlt]), hlt,
        (by rw [endX_of_odd (by simp [P] : Odd P.length)]; simp [Finset.insert_subset_iff,
          ha₁, ha₂]), (by rw [endX_of_odd (by simp [P] : Odd P.length)]; ext w; simp [P])⟩
    rw [Finset.empty_sdiff, yProdIdeal_empty] at hle; exact top_le_iff.mp (le_sup_of_le_right hle)

private lemma xIdeal_sup_yIdeal_ne_top {V K : Type*} [CommRing K] [Nontrivial K]
    (B B' : Finset V) : xIdeal B ⊔ yIdeal B' ≠ (⊤ : Ideal (MvPolynomial (V ⊕ V) K)) := by
  intro htop
  have hker : xIdeal B ⊔ yIdeal B' ≤ RingHom.ker (MvPolynomial.eval (0 : V ⊕ V → K)) := sup_le
    (by rw [xIdeal_def, Ideal.span_le]; rintro _ ⟨b, _, rfl⟩; simp [xVar_apply])
    (by rw [yIdeal_def, Ideal.span_le]; rintro _ ⟨b, _, rfl⟩; simp [yVar_apply])
  have h1 : (1 : MvPolynomial (V ⊕ V) K) ∈ RingHom.ker (MvPolynomial.eval (0 : V ⊕ V → K)) :=
    hker (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1

/-- Collapse of `(I_{n, f})^{n, g}` to `(x_{B_{n, f}}) + (y_{B'_{n, g}})` (`main.tex:563`). -/
theorem iterYOp_iterXOp_eq_xIdeal_sup_yIdeal {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (K : Type*) [CommRing K]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) {f g : Fin n → Fin 2}
    (hIndep : T.IsIndepSet (prefixZeroSet f n : Set (Fin n)))
    (hNotSub : ∀ S ∈ pathsStarF T f, ¬ S ⊆ suffixZeroSet g n) :
    iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g n =
      xIdeal (prefixOneSet f n) ⊔ yIdeal (suffixOneSet g n) := by
  rw [lemma_3_1 K hℓ f g, sup_eq_left.mpr (xNeighborStarIdeal_le_xIdeal_of_isIndepSet K hIndep)]
  refine sup_eq_left.mpr ((iSup₂_le fun S hS ↦ ?_).trans le_sup_right)
  obtain ⟨w, hwS, hwA'⟩ := Finset.not_subset.mp (hNotSub S hS)
  exact yProdIdeal_le_yIdeal_of_mem (Finset.mem_sdiff.mpr ⟨hwS, hwA'⟩)
    (compl_suffixZeroSet g ▸ Finset.mem_compl.mpr hwA')

/-- Non-top criterion for `(I_{n, f})^{n, g}` (`main.tex:562`). -/
theorem iterYOp_iterXOp_ne_top_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [CommRing K] [Nontrivial K]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) (f g : Fin n → Fin 2) :
    iterYOp (iterXOp (ascendingInitialIdeal T K) f n) g n ≠ ⊤ ↔
      T.IsIndepSet (prefixZeroSet f n : Set (Fin n)) ∧
        ∀ S ∈ pathsStarF T f, ¬ S ⊆ suffixZeroSet g n := by
  refine ⟨fun hne ↦ ?_, fun ⟨hIndep, hNotSub⟩ ↦
    iterYOp_iterXOp_eq_xIdeal_sup_yIdeal K hℓ hIndep hNotSub ▸ xIdeal_sup_yIdeal_ne_top _ _⟩
  rw [lemma_3_1 K hℓ f g] at hne
  refine ⟨by_contra fun hnot ↦ hne
    (by rw [xNeighborStarIdeal_of_not_isIndepSet T K hnot]; simp), fun S hS hsub ↦ hne <| by
    have hle := le_iSup₂ (f := fun E (_ : E ∈ pathsStarF T f) ↦
      (yProdIdeal (E \ suffixZeroSet g n) : Ideal (MvPolynomial (Fin n ⊕ Fin n) K))) S hS
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, yProdIdeal_empty] at hle
    exact top_le_iff.mp (le_sup_of_le_right hle)⟩

private lemma prefixZeroSet_indicator {n : ℕ} (A : Finset (Fin n)) :
    prefixZeroSet (fun i ↦ if i ∈ A then 0 else 1) n = A := by
  ext i; simp only [mem_prefixZeroSet, i.isLt, true_and]; by_cases hi : i ∈ A <;> simp [hi]

private lemma suffixZeroSet_indicator {n : ℕ} (A' : Finset (Fin n)) :
    suffixZeroSet (fun i ↦ if i ∈ A' then 0 else 1) n = A' := by
  ext i; simp only [mem_suffixZeroSet, Nat.sub_self, Nat.zero_le, true_and]
  by_cases hi : i ∈ A' <;> simp [hi]

private lemma pairToSumFinset_notMem_ascendingInitialIdeal_iff {n : ℕ} {T : SimpleGraph (Fin n)}
    {K : Type*} [CommRing K] [Nontrivial K] (A A' : Finset (Fin n)) :
    MvPolynomial.squarefreeMonomial K (pairToSumFinset A A') ∉ ascendingInitialIdeal T K ↔
      iterYOp (iterXOp (ascendingInitialIdeal T K) (fun i ↦ if i ∈ A then 0 else 1) n)
        (fun i ↦ if i ∈ A' then 0 else 1) n ≠ ⊤ := by
  refine Iff.not ?_
  conv_lhs => rw [ascendingInitialIdeal_eq_span_squarefreeMonomial,
    squarefreeMonomial_mem_span_iff]
  conv_rhs => rw [iterYOp_iterXOp_ascendingInitialIdeal_aux T K _ _ n le_rfl,
    Ideal.eq_top_iff_one, ← MvPolynomial.squarefreeMonomial_empty K,
    squarefreeMonomial_mem_span_iff]
  simp only [Finset.subset_empty, exists_eq_right, iterYSupports, Set.mem_union, Set.mem_image,
    Finset.mem_coe, Set.mem_ofPred_eq, pathMonomialSupports, prefixZeroSet_indicator,
    suffixZeroSet_indicator]
  constructor
  · rintro ⟨_, ⟨u, v, P, hP, huv, rfl⟩, hsub⟩
    obtain ⟨h1, h2⟩ := pairToSumFinset_subset_iff.mp hsub
    exact Or.inr (Or.inr ⟨P.support.toFinset \ endX P, ⟨u, v, P, hP, huv, h1, rfl⟩, by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr h2]; ext (x | x) <;> simp⟩)
  · rintro (⟨b, _, h⟩ | ⟨b, _, h⟩ | ⟨_, ⟨u, v, P, hP, huv, hend, rfl⟩, h⟩)
    exacts [absurd (Finset.ext_iff.mp h (Sum.inl b)) (by simp),
      absurd (Finset.ext_iff.mp h (Sum.inr b)) (by simp),
      ⟨_, ⟨u, v, P, hP, huv, rfl⟩, pairToSumFinset_subset_iff.mpr ⟨hend, fun w hw ↦
        by_contra fun hwA' ↦ absurd (Finset.ext_iff.mp h (Sum.inr w)) (by simp [hw, hwA'])⟩⟩]

/-- Ordered pairs `(A, A')` in `lssSimplicialComplex T K` (`main.tex:568`). -/
theorem pairToSumFinset_mem_lssSimplicialComplex_iff {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] {K : Type*} [CommRing K] [Nontrivial K]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) (A A' : Finset (Fin n)) :
    pairToSumFinset A A' ∈ lssSimplicialComplex T K ↔
      T.IsIndepSet (A : Set (Fin n)) ∧ ∀ P ∈ pathsStarOfSet T A, ¬ P ⊆ A' := by
  rw [mem_lssSimplicialComplex_iff_notMem, pairToSumFinset_notMem_ascendingInitialIdeal_iff A A',
    iterYOp_iterXOp_ne_top_iff K hℓ, prefixZeroSet_indicator, suffixZeroSet_indicator,
    ← pathsStarOfSet_def]

/-- Explicit characterization of all faces `S ∈ lssSimplicialComplex T K` (`main.tex:568`). -/
theorem mem_lssSimplicialComplex_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {K : Type*} [CommRing K] [Nontrivial K]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) (S : Finset (Fin n ⊕ Fin n)) :
    S ∈ lssSimplicialComplex T K ↔ T.IsIndepSet (S.toLeft : Set (Fin n)) ∧
      ∀ P ∈ pathsStarOfSet T S.toLeft, ¬ P ⊆ S.toRight := by
  conv_lhs => rw [← pairToSumFinset_sumFinsetToPair S]
  exact pairToSumFinset_mem_lssSimplicialComplex_iff hℓ S.toLeft S.toRight

/-- The explicit combinatorial simplicial complex `Δ(T, ℓ)` of `main.tex:568`. -/
def treeInitialComplex {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    LowerSet (Finset (Fin n ⊕ Fin n)) where
  carrier := {S | T.IsIndepSet (S.toLeft : Set (Fin n)) ∧
    ∀ P ∈ pathsStarOfSet T S.toLeft, ¬ P ⊆ S.toRight}
  lower' _ _ hle h₂ := (mem_lssSimplicialComplex_iff (K := ℤ) hℓ _).mp
    ((lssSimplicialComplex T ℤ).lower hle ((mem_lssSimplicialComplex_iff (K := ℤ) hℓ _).mpr h₂))

/-- Membership characterization for `treeInitialComplex`. -/
@[simp, grind =]
theorem mem_treeInitialComplex_iff {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))} {S : Finset (Fin n ⊕ Fin n)} :
    S ∈ treeInitialComplex T hℓ ↔ T.IsIndepSet (S.toLeft : Set (Fin n)) ∧
      ∀ P ∈ pathsStarOfSet T S.toLeft, ¬ P ⊆ S.toRight := Iff.rfl

/-- `lssSimplicialComplex T K` equals `treeInitialComplex T hℓ` for nontrivial `K`. -/
theorem lssSimplicialComplex_eq_treeInitialComplex {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (K : Type*) [CommRing K] [Nontrivial K]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    lssSimplicialComplex T K = treeInitialComplex T hℓ :=
  SetLike.ext fun S ↦ (mem_lssSimplicialComplex_iff hℓ S).trans (mem_treeInitialComplex_iff.symm)

end IteratedOpsAndLemma31

end Papers.arxiv_2305_18587
