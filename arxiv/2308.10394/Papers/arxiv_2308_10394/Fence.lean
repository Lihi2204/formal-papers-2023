module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Cover
public import Mathlib.Order.Max
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The $2n$-Element Fence Poset and Its Rigidity

This module defines the $2n$-element fence poset `Fence n` on `Fin n` indices
($\ell_0 < u_0 > \ell_1 < u_1 > \dots > \ell_{n-1} < u_{n-1}$), establishes its cardinality
`2 * n`, characterizes its minimal/maximal elements and covering relations, and proves its
automorphism rigidity (`Aut(Fence n) = {1}`). All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_10394

/-- Elements of the $2n$-element fence poset, partitioned into minimal elements `lower i` and
maximal elements `upper i` indexed by `Fin n`. -/
inductive Fence (n : ℕ) : Type
  | lower (i : Fin n) : Fence n
  | upper (i : Fin n) : Fence n
  deriving DecidableEq, Repr

/-- Whether an element of `Fence n` is a lower element. -/
def Fence.isLower {n : ℕ} : Fence n → Bool
  | .lower _ => true
  | .upper _ => false

/-- Whether an element of `Fence n` is an upper element. -/
def Fence.isUpper {n : ℕ} : Fence n → Bool
  | .lower _ => false
  | .upper _ => true

/-- Underlying `Fin n` index of an element of `Fence n`. -/
def Fence.idx {n : ℕ} : Fence n → Fin n
  | .lower i => i
  | .upper i => i

@[simp] theorem Fence.isLower_lower {n : ℕ} (i : Fin n) :
    (Fence.lower i).isLower = true := by simp [Fence.isLower]

@[simp] theorem Fence.isLower_upper {n : ℕ} (i : Fin n) :
    (Fence.upper i).isLower = false := by simp [Fence.isLower]

@[simp] theorem Fence.isUpper_lower {n : ℕ} (i : Fin n) :
    (Fence.lower i).isUpper = false := by simp [Fence.isUpper]

@[simp] theorem Fence.isUpper_upper {n : ℕ} (i : Fin n) :
    (Fence.upper i).isUpper = true := by simp [Fence.isUpper]

@[simp] theorem Fence.idx_lower {n : ℕ} (i : Fin n) :
    (Fence.lower i).idx = i := by simp [Fence.idx]

@[simp] theorem Fence.idx_upper {n : ℕ} (i : Fin n) :
    (Fence.upper i).idx = i := by simp [Fence.idx]

theorem Fence.eq_lower_or_upper {n : ℕ} (x : Fence n) :
    (∃ i, x = .lower i) ∨ (∃ i, x = .upper i) := by
  cases x with
  | lower i => exact Or.inl ⟨i, rfl⟩
  | upper i => exact Or.inr ⟨i, rfl⟩

/-- Order relation on `Fence n`: `lower i ≤ upper j` iff `i = j` or `i = j + 1`. -/
def Fence.le {n : ℕ} : Fence n → Fence n → Prop
  | .lower i, .lower j => i = j
  | .upper i, .upper j => i = j
  | .lower i, .upper j => i.val = j.val ∨ i.val = j.val + 1
  | .upper _, .lower _ => False

/-- Partial order on `Fence n` defined by $\ell_0 < u_0 > \ell_1 < u_1 > \dots > \ell_{n-1} <
u_{n-1}$. -/
instance instPartialOrderFence (n : ℕ) : PartialOrder (Fence n) where
  le := Fence.le
  le_refl x := by cases x <;> simp [Fence.le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [Fence.le]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [Fence.le]

@[simp]
theorem fence_lower_le_lower_iff {n : ℕ} (i j : Fin n) :
    Fence.lower i ≤ Fence.lower j ↔ i = j := by
  simp [LE.le, Fence.le]

@[simp]
theorem fence_upper_le_upper_iff {n : ℕ} (i j : Fin n) :
    Fence.upper i ≤ Fence.upper j ↔ i = j := by
  simp [LE.le, Fence.le]

@[simp]
theorem fence_lower_le_upper_iff {n : ℕ} (i j : Fin n) :
    Fence.lower i ≤ Fence.upper j ↔ i.val = j.val ∨ i.val = j.val + 1 := by
  simp [LE.le, Fence.le]

@[simp]
theorem not_fence_upper_le_lower {n : ℕ} (i j : Fin n) :
    ¬ Fence.upper i ≤ Fence.lower j := by
  simp [LE.le, Fence.le]

/-- Decidability of `≤` on `Fence n`. -/
instance instDecidableLEFence (n : ℕ) : DecidableRel ((· ≤ ·) : Fence n → Fence n → Prop)
  | .lower i, .lower j => decidable_of_iff (i = j) (fence_lower_le_lower_iff i j).symm
  | .upper i, .upper j => decidable_of_iff (i = j) (fence_upper_le_upper_iff i j).symm
  | .lower i, .upper j =>
      decidable_of_iff (i.val = j.val ∨ i.val = j.val + 1) (fence_lower_le_upper_iff i j).symm
  | .upper i, .lower j => isFalse (not_fence_upper_le_lower i j)

/-- Characterization of `≤` in `Fence n`. -/
theorem fence_le_iff {n : ℕ} (x y : Fence n) :
    x ≤ y ↔
      x = y ∨ ∃ i j : Fin n, x = .lower i ∧ y = .upper j ∧ (i.val = j.val ∨ i.val = j.val + 1) :=
  by
  cases x <;> cases y <;> simp

@[simp]
theorem fence_lower_lt_upper_iff {n : ℕ} (i j : Fin n) :
    Fence.lower i < Fence.upper j ↔ i.val = j.val ∨ i.val = j.val + 1 := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem not_fence_upper_lt {n : ℕ} (i : Fin n) (x : Fence n) :
    ¬ Fence.upper i < x := by
  cases x with
  | lower j => simp [lt_iff_le_not_ge]
  | upper j =>
    intro h
    obtain ⟨hle, hnot⟩ := h
    have hij : i = j := (fence_upper_le_upper_iff i j).mp hle
    subst hij
    exact hnot hle

@[simp]
theorem not_fence_lt_lower {n : ℕ} (x : Fence n) (i : Fin n) :
    ¬ x < Fence.lower i := by
  cases x with
  | lower j =>
    intro h
    obtain ⟨hle, hnot⟩ := h
    have hji : j = i := (fence_lower_le_lower_iff j i).mp hle
    subst hji
    exact hnot hle
  | upper j => simp [lt_iff_le_not_ge]

theorem not_fence_lower_lt_lower {n : ℕ} (i j : Fin n) :
    ¬ Fence.lower i < Fence.lower j :=
  not_fence_lt_lower (.lower i) j

theorem not_fence_upper_lt_upper {n : ℕ} (i j : Fin n) :
    ¬ Fence.upper i < Fence.upper j :=
  not_fence_upper_lt i (.upper j)

theorem fence_upper_le_iff {n : ℕ} (i : Fin n) (y : Fence n) :
    Fence.upper i ≤ y ↔ y = .upper i := by
  cases y <;> simp [eq_comm]

theorem fence_le_lower_iff {n : ℕ} (x : Fence n) (j : Fin n) :
    x ≤ Fence.lower j ↔ x = .lower j := by
  cases x <;> simp

/-- Characterization of `<` in `Fence n`. -/
theorem fence_lt_iff {n : ℕ} (x y : Fence n) :
    x < y ↔ ∃ i j : Fin n, x = .lower i ∧ y = .upper j ∧ (i.val = j.val ∨ i.val = j.val + 1) :=
  by
  cases x <;> cases y <;> simp

/-- Equivalence between `Fence n` and the disjoint sum `Fin n ⊕ Fin n`. -/
def fenceEquivSum (n : ℕ) : Fence n ≃ Fin n ⊕ Fin n where
  toFun
    | .lower i => Sum.inl i
    | .upper i => Sum.inr i
  invFun
    | Sum.inl i => .lower i
    | Sum.inr i => .upper i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem fenceEquivSum_lower {n : ℕ} (i : Fin n) :
    fenceEquivSum n (.lower i) = Sum.inl i := by simp [fenceEquivSum]

@[simp] theorem fenceEquivSum_upper {n : ℕ} (i : Fin n) :
    fenceEquivSum n (.upper i) = Sum.inr i := by simp [fenceEquivSum]

@[simp] theorem fenceEquivSum_symm_inl {n : ℕ} (i : Fin n) :
    (fenceEquivSum n).symm (Sum.inl i) = .lower i := by simp [fenceEquivSum]

@[simp] theorem fenceEquivSum_symm_inr {n : ℕ} (i : Fin n) :
    (fenceEquivSum n).symm (Sum.inr i) = .upper i := by simp [fenceEquivSum]

/-- Finite type structure on `Fence n`. -/
instance instFintypeFence (n : ℕ) : Fintype (Fence n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n) (fenceEquivSum n).symm

@[simp]
theorem fintype_card_fence (n : ℕ) : Fintype.card (Fence n) = 2 * n := by
  rw [Fintype.card_congr (fenceEquivSum n), Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_fence (n : ℕ) : Nat.card (Fence n) = 2 * n := by simp

@[simp]
theorem isMin_fence_iff {n : ℕ} (x : Fence n) :
    IsMin x ↔ ∃ i, x = .lower i := by
  rw [isMin_iff_forall_not_lt]
  cases x with
  | lower i =>
    simp
  | upper i =>
    constructor
    · intro h
      exfalso
      exact h (.lower i) (by simp)
    · rintro ⟨j, hj⟩
      cases hj

@[simp]
theorem isMax_fence_iff {n : ℕ} (x : Fence n) :
    IsMax x ↔ ∃ i, x = .upper i := by
  rw [isMax_iff_forall_not_lt]
  cases x with
  | lower i =>
    constructor
    · intro h
      exfalso
      exact h (.upper i) (by simp)
    · rintro ⟨j, hj⟩
      cases hj
  | upper i =>
    simp

theorem isMin_fence_lower {n : ℕ} (i : Fin n) : IsMin (Fence.lower i) := by simp

theorem not_isMin_fence_upper {n : ℕ} (i : Fin n) : ¬ IsMin (Fence.upper i) := by simp

theorem isMax_fence_upper {n : ℕ} (i : Fin n) : IsMax (Fence.upper i) := by simp

theorem not_isMax_fence_lower {n : ℕ} (i : Fin n) : ¬ IsMax (Fence.lower i) := by simp

theorem fence_lower_le_iff {n : ℕ} (i : Fin n) (y : Fence n) :
    Fence.lower i ≤ y ↔
      y = .lower i ∨ ∃ j : Fin n, y = .upper j ∧ (i.val = j.val ∨ i.val = j.val + 1) := by
  cases y with
  | lower j => simp [eq_comm]
  | upper j => simp

theorem fence_le_upper_iff {n : ℕ} (x : Fence n) (j : Fin n) :
    x ≤ Fence.upper j ↔
      x = .upper j ∨ ∃ i : Fin n, x = .lower i ∧ (i.val = j.val ∨ i.val = j.val + 1) := by
  cases x with
  | lower i => simp
  | upper i => simp

/-- Every strict inequality in `Fence n` is a covering relation (height-1 poset). -/
@[simp]
theorem fence_covBy_iff {n : ℕ} (x y : Fence n) : x ⋖ y ↔ x < y := by
  constructor
  · exact CovBy.lt
  · intro hxy
    refine ⟨hxy, ?_⟩
    intro z hxz hzy
    rw [fence_lt_iff] at hxz hzy
    rcases hxz with ⟨_, j, _, rfl, _⟩
    rcases hzy with ⟨_, _, hcontra, _, _⟩
    cases hcontra

theorem fence_lower_lt_iff {n : ℕ} (i : Fin n) (y : Fence n) :
    Fence.lower i < y ↔ ∃ j : Fin n, y = .upper j ∧ (i.val = j.val ∨ i.val = j.val + 1) := by
  cases y with
  | lower j => simp
  | upper j => simp

theorem fence_lt_upper_iff {n : ℕ} (x : Fence n) (j : Fin n) :
    x < Fence.upper j ↔ ∃ i : Fin n, x = .lower i ∧ (i.val = j.val ∨ i.val = j.val + 1) := by
  cases x with
  | lower i => simp
  | upper i => simp

theorem fence_lower_zero_lt_iff {n : ℕ} (h0 : 0 < n) (y : Fence n) :
    Fence.lower ⟨0, h0⟩ < y ↔ y = .upper ⟨0, h0⟩ := by
  rw [fence_lower_lt_iff]
  constructor
  · rintro ⟨j, rfl, hj | hj⟩
    · congr 1
      exact Fin.ext hj.symm
    · simp at hj
  · rintro rfl
    exact ⟨⟨0, h0⟩, rfl, Or.inl rfl⟩

theorem fence_lower_succ_lt_iff {n k : ℕ} (hk : k + 1 < n) (y : Fence n) :
    Fence.lower ⟨k + 1, hk⟩ < y ↔
      y = .upper ⟨k, Nat.lt_of_succ_lt hk⟩ ∨ y = .upper ⟨k + 1, hk⟩ := by
  rw [fence_lower_lt_iff]
  constructor
  · rintro ⟨j, rfl, hj | hj⟩
    · right
      congr 1
      exact Fin.ext hj.symm
    · left
      congr 1
      exact Fin.ext (Nat.succ.inj hj).symm
  · rintro (rfl | rfl)
    · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, rfl, Or.inr rfl⟩
    · exact ⟨⟨k + 1, hk⟩, rfl, Or.inl rfl⟩

theorem fence_lt_upper_iff_of_add_one_lt {n k : ℕ} (hk : k + 1 < n) (x : Fence n) :
    x < Fence.upper ⟨k, Nat.lt_of_succ_lt hk⟩ ↔
      x = .lower ⟨k, Nat.lt_of_succ_lt hk⟩ ∨ x = .lower ⟨k + 1, hk⟩ := by
  rw [fence_lt_upper_iff]
  constructor
  · rintro ⟨i, rfl, hi | hi⟩
    · left
      congr 1
      exact Fin.ext hi
    · right
      congr 1
      exact Fin.ext hi
  · rintro (rfl | rfl)
    · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, rfl, Or.inl rfl⟩
    · exact ⟨⟨k + 1, hk⟩, rfl, Or.inr rfl⟩

private theorem fence_orderIso_isMin_iff {n : ℕ} (e : Fence n ≃o Fence n) (x : Fence n) :
    IsMin (e x) ↔ IsMin x := by
  simp only [isMin_iff_forall_not_lt]
  constructor
  · intro h y hy
    exact h (e y) (e.lt_iff_lt.mpr hy)
  · intro h y hy
    have hlt : e.symm y < x := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact hy
    exact h (e.symm y) hlt

private theorem fence_orderIso_fix_at {n : ℕ} (e : Fence n ≃o Fence n) :
    ∀ k : ℕ, ∀ hk : k < n,
      e (.lower ⟨k, hk⟩) = .lower ⟨k, hk⟩ ∧ e (.upper ⟨k, hk⟩) = .upper ⟨k, hk⟩
  | 0, h0 => by
    have hmin : IsMin (e (.lower ⟨0, h0⟩)) :=
      (fence_orderIso_isMin_iff e (.lower ⟨0, h0⟩)).mpr (isMin_fence_lower ⟨0, h0⟩)
    rw [isMin_fence_iff] at hmin
    obtain ⟨i, hi⟩ := hmin
    have hi0 : i.val = 0 := by
      by_contra hne
      have hipos : 0 < i.val := Nat.pos_of_ne_zero hne
      have him1 : i.val - 1 < n := Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt
      let y₁ : Fence n := .upper ⟨i.val - 1, him1⟩
      let y₂ : Fence n := .upper i
      have hy₁ : Fence.lower i < y₁ := by
        dsimp [y₁]
        rw [fence_lower_lt_upper_iff]
        right
        dsimp
        omega
      have hy₂ : Fence.lower i < y₂ := by
        dsimp [y₂]
        rw [fence_lower_lt_upper_iff]
        left
        rfl
      have hlt₁ : Fence.lower ⟨0, h0⟩ < e.symm y₁ := by
        rw [← e.lt_iff_lt, e.apply_symm_apply, hi]
        exact hy₁
      have hlt₂ : Fence.lower ⟨0, h0⟩ < e.symm y₂ := by
        rw [← e.lt_iff_lt, e.apply_symm_apply, hi]
        exact hy₂
      rw [fence_lower_zero_lt_iff h0] at hlt₁ hlt₂
      have heq : y₁ = y₂ := e.symm.injective (hlt₁.trans hlt₂.symm)
      have hval : i.val - 1 = i.val := congrArg Fin.val (Fence.upper.inj heq)
      omega
    have hlow : e (.lower ⟨0, h0⟩) = .lower ⟨0, h0⟩ := by
      rw [hi]
      congr 1
      exact Fin.ext hi0
    refine ⟨hlow, ?_⟩
    have hlt : Fence.lower ⟨0, h0⟩ < e (.upper ⟨0, h0⟩) := by
      rw [← hlow, e.lt_iff_lt]
      simp
    exact (fence_lower_zero_lt_iff h0 _).mp hlt
  | k + 1, hk1 => by
    have hk : k < n := Nat.lt_of_succ_lt hk1
    obtain ⟨ih_low, ih_upp⟩ := fence_orderIso_fix_at e k hk
    have hlow_lt : e (.lower ⟨k + 1, hk1⟩) < .upper ⟨k, hk⟩ := by
      rw [← ih_upp, e.lt_iff_lt]
      simp
    rw [fence_lt_upper_iff_of_add_one_lt hk1] at hlow_lt
    have hlow : e (.lower ⟨k + 1, hk1⟩) = .lower ⟨k + 1, hk1⟩ := by
      rcases hlow_lt with h | h
      · exfalso
        have hinj : Fence.lower ⟨k + 1, hk1⟩ = Fence.lower ⟨k, hk⟩ :=
          e.injective (h.trans ih_low.symm)
        have hval : k + 1 = k := congrArg Fin.val (Fence.lower.inj hinj)
        omega
      · exact h
    refine ⟨hlow, ?_⟩
    have hupp_lt : Fence.lower ⟨k + 1, hk1⟩ < e (.upper ⟨k + 1, hk1⟩) := by
      rw [← hlow, e.lt_iff_lt]
      simp
    rw [fence_lower_succ_lt_iff hk1] at hupp_lt
    rcases hupp_lt with h | h
    · exfalso
      have hinj : Fence.upper ⟨k + 1, hk1⟩ = Fence.upper ⟨k, hk⟩ :=
        e.injective (h.trans ih_upp.symm)
      have hval : k + 1 = k := congrArg Fin.val (Fence.upper.inj hinj)
      omega
    · exact h

/-- Every order automorphism of `Fence n` fixes every element (rigidity of the fence). -/
@[simp]
theorem fence_orderIso_apply {n : ℕ} (e : Fence n ≃o Fence n) (x : Fence n) : e x = x := by
  cases x with
  | lower i => exact (fence_orderIso_fix_at e i.val i.isLt).1
  | upper i => exact (fence_orderIso_fix_at e i.val i.isLt).2

/-- The automorphism group of `Fence n` is trivial. -/
theorem fence_orderIso_eq_one {n : ℕ} (e : Fence n ≃o Fence n) : e = 1 := by
  ext x
  exact fence_orderIso_apply e x

/-- `Fence n ≃o Fence n` has a unique element (the identity). -/
instance instUniqueOrderIsoFence (n : ℕ) : Unique (Fence n ≃o Fence n) where
  default := 1
  uniq := fence_orderIso_eq_one

end Papers.arxiv_2308_10394
