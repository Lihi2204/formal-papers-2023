module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Image

/-!
# Nested Interval Systems and Complete Binary Trees

This module formalizes the height function $h(\ell)$, the nested interval systems
$\mathcal{N}_\ell$, and the complete binary trees $B_p$ of depth $p$ from Sections 2–3 of
Defrain–Raymond (`arXiv:2304.09679`).

## Main declarations

- `Papers.arxiv_2304_09679.intervalHeight`: recursive height $h(\ell) = 5 \cdot 2^{\ell - 1} - 2$.
- `Papers.arxiv_2304_09679.shiftIntervals`, `Papers.arxiv_2304_09679.nestedIntervals`:
  the nested interval system $\mathcal{N}_\ell$.
- `Papers.arxiv_2304_09679.nestedIntervals_bounds`,
  `Papers.arxiv_2304_09679.nestedIntervals_distinct_endpoints`,
  `Papers.arxiv_2304_09679.nestedIntervals_rank_form`,
  `Papers.arxiv_2304_09679.nestedIntervals_noncrossing`:
  structural properties of $\mathcal{N}_\ell$.
- `Papers.arxiv_2304_09679.BinNode`, `Papers.arxiv_2304_09679.completeBinaryTree`,
  `Papers.arxiv_2304_09679.card_binNode`:
  complete binary tree of depth $p$, ancestor order, and order $2^p - 1$.

## Source correspondence

- `\label{rem:bintree}`: `Papers.arxiv_2304_09679.card_binNode`,
  `Papers.arxiv_2304_09679.completeBinaryTree_isTree`.
- `\label{eq:rec}`, `\label{eq:exp}`: `Papers.arxiv_2304_09679.intervalHeight`,
  `Papers.arxiv_2304_09679.intervalHeight_eq`.
- `\label{rem:nestint}`: `Papers.arxiv_2304_09679.nestedIntervals_bounds`,
  `Papers.arxiv_2304_09679.nestedIntervals_distinct_endpoints`,
  `Papers.arxiv_2304_09679.nestedIntervals_rank_form`,
  `Papers.arxiv_2304_09679.nestedIntervals_noncrossing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### 1. Height Recurrence and Nested Interval Systems -/

/-- Recursive height function $h(\ell)$ with $h(1) = 3$ and $h(\ell) = 2 + 2 h(\ell - 1)$ for
$\ell \ge 2$ (returning `0` at `0`). -/
def intervalHeight : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | l + 2 => 2 + 2 * intervalHeight (l + 1)

/-- Definitional value `intervalHeight 1 = 3`. -/
@[simp]
theorem intervalHeight_one : intervalHeight 1 = 3 := by
  dsimp [intervalHeight]

/-- Recurrence relation for `intervalHeight` at `l ≥ 1`. -/
theorem intervalHeight_succ {l : ℕ} (hl : 1 ≤ l) :
    intervalHeight (l + 1) = 2 + 2 * intervalHeight l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  dsimp [intervalHeight]

/-- Explicit closed form $h(\ell) = 5 \cdot 2^{\ell - 1} - 2$ for $\ell \ge 1$. -/
theorem intervalHeight_eq {l : ℕ} (hl : 1 ≤ l) :
    intervalHeight l = 5 * 2 ^ (l - 1) - 2 := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [intervalHeight_succ hk, ih]
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [this, pow_succ']
    simp only [Nat.add_sub_cancel]
    rw [hpow_eq]
    omega

/-- For every $\ell \ge 1$, $h(\ell) \ge 3$. -/
theorem three_le_intervalHeight {l : ℕ} (hl : 1 ≤ l) : 3 ≤ intervalHeight l := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [intervalHeight_succ hk]
    omega

/-- `intervalHeight` is strictly monotone on $\ell \ge 1$. -/
theorem intervalHeight_strictMono : ∀ {a b : ℕ}, 1 ≤ a → a < b →
    intervalHeight a < intervalHeight b := by
  intro a b ha hab
  induction b with
  | zero => omega
  | succ k ih =>
    rw [intervalHeight_succ (by omega)]
    have hk3 : 3 ≤ intervalHeight k := three_le_intervalHeight (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · have := ih hlt; omega
    · omega

/-- `intervalHeight` is monotone on $\ell \ge 1$. -/
theorem intervalHeight_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    intervalHeight a ≤ intervalHeight b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (intervalHeight_strictMono ha hlt).le

/-- `intervalHeight` is injective on $\ell \ge 1$. -/
theorem intervalHeight_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : intervalHeight a = intervalHeight b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd heq (intervalHeight_strictMono ha hlt).ne
  · rfl
  · exact absurd heq.symm (intervalHeight_strictMono hb hgt).ne

/-- Shift every pair in a finset `X` of integer intervals by `k` in both coordinates (`X ⊕ k`). -/
def shiftIntervals (X : Finset (ℕ × ℕ)) (k : ℕ) : Finset (ℕ × ℕ) :=
  X.image fun p ↦ (p.1 + k, p.2 + k)

/-- Definitional expansion of `shiftIntervals`. -/
theorem shiftIntervals_def (X : Finset (ℕ × ℕ)) (k : ℕ) :
    shiftIntervals X k = X.image fun p ↦ (p.1 + k, p.2 + k) := by
  dsimp [shiftIntervals]

/-- Membership characterization for `shiftIntervals`. -/
@[simp]
theorem mem_shiftIntervals {X : Finset (ℕ × ℕ)} {k i j : ℕ} :
    (i, j) ∈ shiftIntervals X k ↔ ∃ a b, (a, b) ∈ X ∧ a + k = i ∧ b + k = j := by
  simp [shiftIntervals]

/-- Nested interval system $\mathcal{N}_\ell$ of depth $\ell$ (empty at `0`). -/
def nestedIntervals : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | 1 => {(1, 3)}
  | l + 2 =>
    insert (1, intervalHeight (l + 2))
      (shiftIntervals (nestedIntervals (l + 1)) 1 ∪
        shiftIntervals (nestedIntervals (l + 1)) (intervalHeight (l + 1) + 1))

/-- Base value $\mathcal{N}_1 = \{(1, 3)\}$. -/
@[simp]
theorem nestedIntervals_one : nestedIntervals 1 = {(1, 3)} := by
  dsimp [nestedIntervals]

/-- Recursive decomposition of $\mathcal{N}_{\ell+1}$ for $\ell \ge 1$. -/
theorem nestedIntervals_succ {l : ℕ} (hl : 1 ≤ l) :
    nestedIntervals (l + 1) =
      insert (1, intervalHeight (l + 1))
        (shiftIntervals (nestedIntervals l) 1 ∪
          shiftIntervals (nestedIntervals l) (intervalHeight l + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  dsimp [nestedIntervals]

/-- Every interval `(1, h(l))` belongs to $\mathcal{N}_l$ for $l \ge 1$. -/
theorem top_mem_nestedIntervals {l : ℕ} (hl : 1 ≤ l) :
    (1, intervalHeight l) ∈ nestedIntervals l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  cases m with
  | zero => simp
  | succ k =>
    rw [nestedIntervals_succ (by omega)]
    exact Finset.mem_insert_self _ _

/-- Every interval `(i, j) ∈ \mathcal{N}_l` satisfies `1 ≤ i`, `i + 2 ≤ j`, and `j ≤ h(l)`. -/
theorem nestedIntervals_bounds : ∀ {l i j : ℕ}, (i, j) ∈ nestedIntervals l →
    1 ≤ i ∧ i + 2 ≤ j ∧ j ≤ intervalHeight l := by
  intro l
  induction l with
  | zero => simp [nestedIntervals]
  | succ k ih =>
    intro i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, nestedIntervals_one, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩
      simp
    · rw [nestedIntervals_succ hk] at hij
      rcases Finset.mem_insert.mp hij with htop | hsub
      · rcases Prod.ext_iff.mp htop with ⟨rfl, rfl⟩
        have h3 := three_le_intervalHeight (l := k + 1) (by omega)
        omega
      · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at hsub
        rw [intervalHeight_succ hk]
        rcases hsub with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
        · obtain ⟨ha, hab2, hb⟩ := ih hab
          omega
        · obtain ⟨ha, hab2, hb⟩ := ih hab
          omega

/-- Every interval `(i, j) ∈ \mathcal{N}_l` has the form `(i, i + h(a) - 1)` for some
`a ∈ {1, ..., l}`. -/
theorem nestedIntervals_rank_form : ∀ {l i j : ℕ}, (i, j) ∈ nestedIntervals l →
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ l ∧ j = i + intervalHeight a - 1 := by
  intro l
  induction l with
  | zero => simp [nestedIntervals]
  | succ k ih =>
    intro i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, nestedIntervals_one, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩
      exact ⟨1, le_rfl, le_rfl, by simp⟩
    · rw [nestedIntervals_succ hk] at hij
      rcases Finset.mem_insert.mp hij with htop | hsub
      · rcases Prod.ext_iff.mp htop with ⟨rfl, rfl⟩
        exact ⟨k + 1, by omega, le_rfl, by omega⟩
      · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at hsub
        rcases hsub with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
        · obtain ⟨r, hr1, hrk, hbeq⟩ := ih hab
          have := nestedIntervals_bounds hab
          refine ⟨r, hr1, by omega, ?_⟩
          have hr3 := three_le_intervalHeight hr1
          omega
        · obtain ⟨r, hr1, hrk, hbeq⟩ := ih hab
          have := nestedIntervals_bounds hab
          refine ⟨r, hr1, by omega, ?_⟩
          have hr3 := three_le_intervalHeight hr1
          omega

/-- Rank `a ∈ {1, ..., l}` of an interval `(i, j) ∈ \mathcal{N}_l` is uniquely determined. -/
theorem rank_unique_of_mem_nestedIntervals {i j a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hja : j = i + intervalHeight a - 1) (hjb : j = i + intervalHeight b - 1) :
    a = b := by
  have ha3 := three_le_intervalHeight ha
  have hb3 := three_le_intervalHeight hb
  exact intervalHeight_inj ha hb (by omega)

/-- Endpoint uniqueness and disjointness of endpoints for intervals in $\mathcal{N}_l$:
no two distinct intervals share a left endpoint or right endpoint, and no left endpoint equals any
right endpoint. -/
theorem nestedIntervals_distinct_endpoints : ∀ {l i₁ j₁ i₂ j₂ : ℕ},
    (i₁, j₁) ∈ nestedIntervals l → (i₂, j₂) ∈ nestedIntervals l →
    i₁ ≠ j₂ ∧ (i₁ = i₂ → j₁ = j₂) ∧ (j₁ = j₂ → i₁ = i₂) := by
  intro l
  induction l with
  | zero => simp [nestedIntervals]
  | succ k ih =>
    intro i₁ j₁ i₂ j₂ h₁ h₂
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, nestedIntervals_one, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      exact ⟨by decide, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [nestedIntervals_succ hk] at h₁ h₂
      have hk3 := three_le_intervalHeight hk
      have hhk : intervalHeight (k + 1) = 2 + 2 * intervalHeight k := intervalHeight_succ hk
      have hbranch : ∀ {i j},
          (i, j) ∈ shiftIntervals (nestedIntervals k) 1 ∪
            shiftIntervals (nestedIntervals k) (intervalHeight k + 1) →
          2 ≤ i ∧ i + 2 ≤ j ∧ j ≤ 2 * intervalHeight k + 1 := by
        intro i j hij
        rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at hij
        rcases hij with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ <;>
          obtain ⟨ha1, hab2, hbk⟩ := nestedIntervals_bounds hab <;> omega
      rcases Finset.mem_insert.mp h₁ with h1top | h1sub <;>
        rcases Finset.mem_insert.mp h₂ with h2top | h2sub
      · rcases Prod.ext_iff.mp h1top with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp h2top with ⟨rfl, rfl⟩
        exact ⟨by omega, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rcases Prod.ext_iff.mp h1top with ⟨rfl, rfl⟩
        obtain ⟨hi2, hij2, hj2⟩ := hbranch h2sub
        exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
      · rcases Prod.ext_iff.mp h2top with ⟨rfl, rfl⟩
        obtain ⟨hi1, hij1, hj1⟩ := hbranch h1sub
        exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at h1sub h2sub
        rcases h1sub with ⟨a₁, b₁, h₁', rfl, rfl⟩ | ⟨a₁, b₁, h₁', rfl, rfl⟩ <;>
          rcases h2sub with ⟨a₂, b₂, h₂', rfl, rfl⟩ | ⟨a₂, b₂, h₂', rfl, rfl⟩
        · obtain ⟨hne, hL, hR⟩ := ih h₁' h₂'
          refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
          · have := hL (by omega); omega
          · have := hR (by omega); omega
        · obtain ⟨ha1, _, hb1⟩ := nestedIntervals_bounds h₁'
          obtain ⟨ha2, _, hb2⟩ := nestedIntervals_bounds h₂'
          exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        · obtain ⟨ha1, _, hb1⟩ := nestedIntervals_bounds h₁'
          obtain ⟨ha2, _, hb2⟩ := nestedIntervals_bounds h₂'
          exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        · obtain ⟨hne, hL, hR⟩ := ih h₁' h₂'
          refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
          · have := hL (by omega); omega
          · have := hR (by omega); omega

/-- Intervals in $\mathcal{N}_l$ do not cross: there are no
$(i_1, j_1), (i_2, j_2) \in \mathcal{N}_l$ with $i_1 < i_2 < j_1 < j_2$. -/
theorem nestedIntervals_noncrossing : ∀ {l i₁ j₁ i₂ j₂ : ℕ},
    (i₁, j₁) ∈ nestedIntervals l → (i₂, j₂) ∈ nestedIntervals l →
    ¬ (i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂) := by
  intro l
  induction l with
  | zero => simp [nestedIntervals]
  | succ k ih =>
    intro i₁ j₁ i₂ j₂ h₁ h₂ ⟨hi, hij, hj⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, nestedIntervals_one, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      omega
    · rw [nestedIntervals_succ hk] at h₁ h₂
      have hhk : intervalHeight (k + 1) = 2 + 2 * intervalHeight k := intervalHeight_succ hk
      rcases Finset.mem_insert.mp h₁ with h1top | h1sub <;>
        rcases Finset.mem_insert.mp h₂ with h2top | h2sub
      · rcases Prod.ext_iff.mp h1top with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp h2top with ⟨rfl, rfl⟩
        omega
      · rcases Prod.ext_iff.mp h1top with ⟨rfl, rfl⟩
        rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at h2sub
        rcases h2sub with ⟨a₂, b₂, h₂', rfl, rfl⟩ | ⟨a₂, b₂, h₂', rfl, rfl⟩ <;>
          obtain ⟨ha2, _, hb2⟩ := nestedIntervals_bounds h₂' <;> omega
      · rcases Prod.ext_iff.mp h2top with ⟨rfl, rfl⟩
        rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at h1sub
        rcases h1sub with ⟨a₁, b₁, h₁', rfl, rfl⟩ | ⟨a₁, b₁, h₁', rfl, rfl⟩ <;>
          obtain ⟨ha1, _, hb1⟩ := nestedIntervals_bounds h₁' <;> omega
      · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at h1sub h2sub
        rcases h1sub with ⟨a₁, b₁, h₁', rfl, rfl⟩ | ⟨a₁, b₁, h₁', rfl, rfl⟩ <;>
          rcases h2sub with ⟨a₂, b₂, h₂', rfl, rfl⟩ | ⟨a₂, b₂, h₂', rfl, rfl⟩
        · exact ih h₁' h₂' ⟨by omega, by omega, by omega⟩
        · obtain ⟨ha1, _, hb1⟩ := nestedIntervals_bounds h₁'
          obtain ⟨ha2, _, hb2⟩ := nestedIntervals_bounds h₂'
          omega
        · obtain ⟨ha1, _, hb1⟩ := nestedIntervals_bounds h₁'
          obtain ⟨ha2, _, hb2⟩ := nestedIntervals_bounds h₂'
          omega
        · exact ih h₁' h₂' ⟨by omega, by omega, by omega⟩

/-- If an interval `(i, j) ∈ \mathcal{N}_l` has rank `a ≥ 2` (so `j = i + h(a) - 1`), then its
two child intervals `(i + 1, i + h(a - 1))` and `(i + h(a - 1) + 1, j - 1)` also belong to
`\mathcal{N}_l`. -/
theorem nestedIntervals_children : ∀ {l i j a : ℕ},
    (i, j) ∈ nestedIntervals l → 2 ≤ a → j = i + intervalHeight a - 1 →
    (i + 1, i + intervalHeight (a - 1)) ∈ nestedIntervals l ∧
      (i + intervalHeight (a - 1) + 1, j - 1) ∈ nestedIntervals l := by
  intro l
  induction l with
  | zero => simp [nestedIntervals]
  | succ k ih =>
    intro i j a hij ha2 hjeq
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, nestedIntervals_one, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩
      have ha3 : 3 ≤ intervalHeight a := three_le_intervalHeight (by omega)
      have ha_eq : intervalHeight a = 3 := by omega
      have h1 : a = 1 := intervalHeight_inj (by omega) le_rfl ha_eq
      omega
    · rw [nestedIntervals_succ hk] at hij ⊢
      rcases Finset.mem_insert.mp hij with htop | hsub
      · rcases Prod.ext_iff.mp htop with ⟨rfl, rfl⟩
        have heq_ak : a = k + 1 := intervalHeight_inj (b := k + 1) (by omega) (by omega) (by
          have ha3 := three_le_intervalHeight (l := a) (by omega)
          have hk3 := three_le_intervalHeight (l := k + 1) (by omega)
          omega)
        subst heq_ak
        simp only [Nat.add_sub_cancel]
        have htop_k := top_mem_nestedIntervals hk
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)⟩
        · exact mem_shiftIntervals.mpr ⟨1, intervalHeight k, htop_k, rfl, by omega⟩
        · rw [intervalHeight_succ hk]
          exact mem_shiftIntervals.mpr ⟨1, intervalHeight k, htop_k, by omega, by omega⟩
      · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at hsub
        rcases hsub with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
        · have hyb := nestedIntervals_bounds hxy
          have ha3 := three_le_intervalHeight (l := a) (by omega)
          obtain ⟨hc1, hc2⟩ := ih hxy ha2 (by omega)
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_),
            Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)⟩
          · exact mem_shiftIntervals.mpr ⟨x + 1, x + intervalHeight (a - 1), hc1,
              by omega, by omega⟩
          · exact mem_shiftIntervals.mpr ⟨x + intervalHeight (a - 1) + 1, y - 1, hc2,
              by omega, by omega⟩
        · have hyb := nestedIntervals_bounds hxy
          have ha3 := three_le_intervalHeight (l := a) (by omega)
          obtain ⟨hc1, hc2⟩ := ih hxy ha2 (by omega)
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)⟩
          · exact mem_shiftIntervals.mpr ⟨x + 1, x + intervalHeight (a - 1), hc1,
              by omega, by omega⟩
          · exact mem_shiftIntervals.mpr ⟨x + intervalHeight (a - 1) + 1, y - 1, hc2,
              by omega, by omega⟩

/-- Every interval `(i, j) ∈ \mathcal{N}_l` of rank `a < l` is strictly contained in an interval
`(i', j') ∈ \mathcal{N}_l` of rank `a + 1`. -/
theorem nestedIntervals_parent_of_lt : ∀ {l i j a : ℕ},
    (i, j) ∈ nestedIntervals l → 1 ≤ a → a < l → j = i + intervalHeight a - 1 →
    ∃ i' j', (i', j') ∈ nestedIntervals l ∧
      i' < i ∧ j < j' ∧ j' = i' + intervalHeight (a + 1) - 1 := by
  intro l
  induction l with
  | zero => intro _ _ _ _ _ hal; omega
  | succ k ih =>
    intro i j a hij ha1 hak hjeq
    have hk : 1 ≤ k := by omega
    rw [nestedIntervals_succ hk] at hij
    rcases Finset.mem_insert.mp hij with htop | hsub
    · rcases Prod.ext_iff.mp htop with ⟨rfl, rfl⟩
      have ha3 := three_le_intervalHeight ha1
      have hk3 := three_le_intervalHeight (l := k + 1) (by omega)
      have heq := intervalHeight_inj (b := k + 1) ha1 (by omega) (by omega)
      omega
    · rw [Finset.mem_union, mem_shiftIntervals, mem_shiftIntervals] at hsub
      rcases hsub with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
      · obtain ⟨r, hr1, hrk, hry⟩ := nestedIntervals_rank_form hxy
        have hyb := nestedIntervals_bounds hxy
        have ha_eq : a = r := rank_unique_of_mem_nestedIntervals ha1 hr1 (by omega) hry
        rcases eq_or_lt_of_le hrk with hrk_eq | hlt
        · have hak_eq : a = k := ha_eq.trans hrk_eq
          have hk3 := three_le_intervalHeight hk
          have hy_eq : x = 1 ∧ y = intervalHeight k := by
            rw [hrk_eq] at hry
            omega
          refine ⟨1, intervalHeight (k + 1), top_mem_nestedIntervals (by omega),
            by omega, ?_, ?_⟩
          · rw [intervalHeight_succ hk]; omega
          · rw [hak_eq]; omega
        · obtain ⟨x', y', hxy', hx', hy', hrank'⟩ := ih hxy hr1 hlt hry
          have hy'b := nestedIntervals_bounds hxy'
          rw [nestedIntervals_succ hk]
          refine ⟨x' + 1, y' + 1, Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_),
            by omega, by omega, ?_⟩
          · exact mem_shiftIntervals.mpr ⟨x', y', hxy', rfl, rfl⟩
          · have hr3 := three_le_intervalHeight (l := r + 1) (by omega)
            rw [ha_eq]; omega
      · obtain ⟨r, hr1, hrk, hry⟩ := nestedIntervals_rank_form hxy
        have hyb := nestedIntervals_bounds hxy
        have ha_eq : a = r := rank_unique_of_mem_nestedIntervals ha1 hr1 (by omega) hry
        rcases eq_or_lt_of_le hrk with hrk_eq | hlt
        · have hak_eq : a = k := ha_eq.trans hrk_eq
          have hk3 := three_le_intervalHeight hk
          have hy_eq : x = 1 ∧ y = intervalHeight k := by
            rw [hrk_eq] at hry
            omega
          refine ⟨1, intervalHeight (k + 1), top_mem_nestedIntervals (by omega),
            by omega, ?_, ?_⟩
          · rw [intervalHeight_succ hk]; omega
          · rw [hak_eq]; omega
        · obtain ⟨x', y', hxy', hx', hy', hrank'⟩ := ih hxy hr1 hlt hry
          have hy'b := nestedIntervals_bounds hxy'
          rw [nestedIntervals_succ hk]
          refine ⟨x' + (intervalHeight k + 1), y' + (intervalHeight k + 1),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_),
            by omega, by omega, ?_⟩
          · exact mem_shiftIntervals.mpr ⟨x', y', hxy', rfl, rfl⟩
          · have hr3 := three_le_intervalHeight (l := r + 1) (by omega)
            rw [ha_eq]; omega

/-! ### 2. Complete Binary Trees of Depth `p` -/

/-- Vertices of the complete binary tree of depth `p`: binary words `bits : List Bool` of length
`< p`, where `[]` is the root and `b :: bs` is a child of `bs`. -/
@[ext]
structure BinNode (p : ℕ) : Type where
  /-- Binary path from the root (`[]` is the root; `b :: bs` is child `b` of `bs`). -/
  bits : List Bool
  /-- Depth bound ensuring `depth = bits.length + 1 ≤ p`. -/
  length_lt : bits.length < p
  deriving DecidableEq

/-- Root of the complete binary tree of depth `p ≥ 1`. -/
def BinNode.root {p : ℕ} (hp : 1 ≤ p) : BinNode p :=
  ⟨[], hp⟩

/-- Root predicate `s.isRoot ↔ s.bits = []`. -/
def BinNode.isRoot {p : ℕ} (s : BinNode p) : Bool :=
  s.bits.isEmpty

/-- `isRoot` characterization. -/
@[simp]
theorem BinNode.isRoot_eq_true {p : ℕ} (s : BinNode p) :
    s.isRoot = true ↔ s.bits = [] := by
  simp [BinNode.isRoot]

/-- `isRoot` false characterization. -/
@[simp]
theorem BinNode.isRoot_eq_false {p : ℕ} (s : BinNode p) :
    s.isRoot = false ↔ s.bits ≠ [] := by
  cases h : s.bits <;> simp [BinNode.isRoot, h]

/-- Depth of a node `s : BinNode p`, with the root at depth `1`. -/
def BinNode.depth {p : ℕ} (s : BinNode p) : ℕ :=
  s.bits.length + 1

/-- Definitional equality for `BinNode.depth`. -/
theorem BinNode.depth_def {p : ℕ} (s : BinNode p) : s.depth = s.bits.length + 1 := by
  dsimp [BinNode.depth]

/-- Bounds `1 ≤ s.depth ≤ p` for every `s : BinNode p`. -/
theorem BinNode.depth_bounds {p : ℕ} (s : BinNode p) : 1 ≤ s.depth ∧ s.depth ≤ p :=
  ⟨Nat.succ_pos _, s.length_lt⟩

/-- `s.depth = 1` if and only if `s.bits = []`. -/
@[simp]
theorem BinNode.depth_eq_one_iff {p : ℕ} (s : BinNode p) : s.depth = 1 ↔ s.bits = [] := by
  simp [BinNode.depth]

/-- `BinNode.root hp` has depth `1`. -/
@[simp]
theorem BinNode.depth_root {p : ℕ} (hp : 1 ≤ p) : (BinNode.root hp).depth = 1 := by
  simp [BinNode.depth, BinNode.root]

/-- Ancestor relation `s ≼ t` (`s` lies on the path from `t` to the root). -/
def BinNode.Anc {p : ℕ} (s t : BinNode p) : Prop :=
  s.bits <:+ t.bits

/-- Decidability of `BinNode.Anc`. -/
instance instDecidableRelBinNodeAnc (p : ℕ) : DecidableRel (@BinNode.Anc p) :=
  fun s t ↦ inferInstanceAs (Decidable (s.bits <:+ t.bits))

/-- Definitional expansion of `BinNode.Anc`. -/
theorem BinNode.anc_def {p : ℕ} (s t : BinNode p) : s.Anc t = (s.bits <:+ t.bits) := by
  dsimp [BinNode.Anc]

/-- Reflexivity of `BinNode.Anc`. -/
@[simp]
theorem BinNode.anc_refl {p : ℕ} (s : BinNode p) : s.Anc s :=
  List.suffix_rfl

/-- Antisymmetry of `BinNode.Anc`. -/
theorem BinNode.anc_antisymm {p : ℕ} {s t : BinNode p} (hst : s.Anc t) (hts : t.Anc s) :
    s = t :=
  BinNode.ext (List.IsSuffix.eq_of_length hst (Nat.le_antisymm hst.length_le hts.length_le))

/-- Transitivity of `BinNode.Anc`. -/
theorem BinNode.anc_trans {p : ℕ} {s t u : BinNode p} (hst : s.Anc t) (htu : t.Anc u) :
    s.Anc u :=
  hst.trans htu

/-- Ancestors have depth at most that of their descendants. -/
theorem BinNode.depth_le_of_anc {p : ℕ} {s t : BinNode p} (h : s.Anc t) :
    s.depth ≤ t.depth :=
  Nat.add_le_add_right h.length_le 1

/-- Strict ancestors have strictly smaller depth. -/
theorem BinNode.depth_lt_of_anc_ne {p : ℕ} {s t : BinNode p} (h : s.Anc t) (hne : s ≠ t) :
    s.depth < t.depth := by
  rcases eq_or_lt_of_le (BinNode.depth_le_of_anc h) with heq | hlt
  · exact absurd
      (BinNode.ext (List.IsSuffix.eq_of_length h (by simp [BinNode.depth] at heq; omega))) hne
  · exact hlt

/-- Every node `s : BinNode p` has `BinNode.root hp` as an ancestor. -/
theorem BinNode.root_anc {p : ℕ} (hp : 1 ≤ p) (s : BinNode p) : (BinNode.root hp).Anc s := by
  exact List.nil_suffix

/-- `PartialOrder` instance on `BinNode p` given by the ancestor relation. -/
local instance instPartialOrderBinNode (p : ℕ) : PartialOrder (BinNode p) where
  le := BinNode.Anc
  le_refl := BinNode.anc_refl
  le_trans _ _ _ := BinNode.anc_trans
  le_antisymm _ _ := BinNode.anc_antisymm

/-- Two ancestors of the same node `u` are comparable in `BinNode.Anc`. -/
theorem BinNode.anc_total_of_anc {p : ℕ} {s t u : BinNode p}
    (hsu : s.Anc u) (htu : t.Anc u) : s.Anc t ∨ t.Anc s := by
  rcases hsu with ⟨a, ha⟩
  rcases htu with ⟨b, hb⟩
  have hlen : a.length + s.bits.length = b.length + t.bits.length := by
    simpa [List.length_append] using congrArg List.length (ha.trans hb.symm)
  rcases le_total s.bits.length t.bits.length with hst | hts
  · left
    have hba : b.length ≤ a.length := by omega
    have hdrop := congrArg (List.drop b.length) (ha.trans hb.symm)
    rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
      List.drop_append_of_le_length hba] at hdrop
    exact ⟨a.drop b.length, hdrop⟩
  · right
    have hab : a.length ≤ b.length := by omega
    have hdrop := congrArg (List.drop a.length) (hb.trans ha.symm)
    rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
      List.drop_append_of_le_length hab] at hdrop
    exact ⟨b.drop a.length, hdrop⟩

/-- Two ancestors of `u` having the same depth must be equal. -/
theorem BinNode.eq_of_anc_of_depth_eq {p : ℕ} {s t u : BinNode p}
    (hsu : s.Anc u) (htu : t.Anc u) (hd : s.depth = t.depth) : s = t := by
  rcases BinNode.anc_total_of_anc hsu htu with h | h
  · exact BinNode.ext (List.IsSuffix.eq_of_length h (by simp [BinNode.depth] at hd; omega))
  · exact (BinNode.ext (List.IsSuffix.eq_of_length h (by simp [BinNode.depth] at hd; omega))).symm

/-- The unique ancestor of `t : BinNode p` at depth `d` (`1 ≤ d ≤ t.depth`). -/
def BinNode.ancAtDepth {p : ℕ} (t : BinNode p) (d : ℕ) (_hd : d ≤ t.depth) : BinNode p :=
  ⟨t.bits.drop (t.depth - d), by
    have := t.length_lt
    simp only [List.length_drop]
    omega⟩

/-- `t.ancAtDepth d hd` is an ancestor of `t`. -/
theorem BinNode.ancAtDepth_anc {p : ℕ} (t : BinNode p) (d : ℕ) (_hd : d ≤ t.depth) :
    (t.ancAtDepth d _hd).Anc t :=
  List.drop_suffix _ _

/-- `t.ancAtDepth d hd` has depth `d` whenever `1 ≤ d ≤ t.depth`. -/
theorem BinNode.depth_ancAtDepth {p : ℕ} (t : BinNode p) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ t.depth) : (t.ancAtDepth d hd).depth = d := by
  simp only [BinNode.ancAtDepth, BinNode.depth, List.length_drop] at hd ⊢
  omega

/-- Parent of a non-root node `s : BinNode p`. -/
def BinNode.parent {p : ℕ} (s : BinNode p) (hs : s.bits ≠ []) : BinNode p :=
  ⟨s.bits.tail, by
    cases h : s.bits with
    | nil => exact (hs h).elim
    | cons _ _ => have := s.length_lt; simp_all; omega⟩

/-- Parent depth is `s.depth - 1`. -/
theorem BinNode.depth_parent {p : ℕ} (s : BinNode p) (hs : s.bits ≠ []) :
    (s.parent hs).depth = s.depth - 1 := by
  cases h : s.bits with
  | nil => exact (hs h).elim
  | cons _ _ => simp [BinNode.parent, BinNode.depth, h]

/-- `s.parent hs` is an ancestor of `s`. -/
theorem BinNode.parent_anc {p : ℕ} (s : BinNode p) (hs : s.bits ≠ []) :
    (s.parent hs).Anc s := by
  cases h : s.bits with
  | nil => exact (hs h).elim
  | cons a t => exact ⟨[a], by simp [BinNode.parent, h]⟩

/-- Child `b : Bool` of a non-leaf node `s : BinNode p` (`s.depth < p`). -/
def BinNode.child {p : ℕ} (s : BinNode p) (b : Bool) (hs : s.depth < p) : BinNode p :=
  ⟨b :: s.bits, by
    rw [List.length_cons]
    exact hs⟩

/-- Child depth is `s.depth + 1`. -/
@[simp]
theorem BinNode.depth_child {p : ℕ} (s : BinNode p) (b : Bool) (hs : s.depth < p) :
    (s.child b hs).depth = s.depth + 1 := by
  simp [BinNode.depth, BinNode.child]

/-- `s` is an ancestor of `s.child b hs`. -/
theorem BinNode.anc_child {p : ℕ} (s : BinNode p) (b : Bool) (hs : s.depth < p) :
    s.Anc (s.child b hs) :=
  ⟨[b], rfl⟩

/-- If `s` is a strict ancestor of `t` (`s.Anc t ∧ s ≠ t`), then some child of `s` is an ancestor
of `t`. -/
theorem BinNode.exists_child_anc_of_strict_anc {p : ℕ} {s t : BinNode p}
    (hst : s.Anc t) (hne : s ≠ t) :
    ∃ (b : Bool) (hs : s.depth < p), (s.child b hs).Anc t := by
  have hlt : s.depth < t.depth := BinNode.depth_lt_of_anc_ne hst hne
  have hs : s.depth < p := hlt.trans_le t.depth_bounds.2
  rcases hst with ⟨pref, hpref⟩
  have hne_nil : pref ≠ [] := by
    intro h
    rw [h, List.nil_append] at hpref
    exact hne (BinNode.ext hpref)
  let b := pref.getLast hne_nil
  refine ⟨b, hs, ⟨pref.dropLast, ?_⟩⟩
  change pref.dropLast ++ b :: s.bits = t.bits
  rw [show b :: s.bits = [b] ++ s.bits from rfl, ← List.append_assoc,
    List.dropLast_append_getLast hne_nil, hpref]

/-- Complete binary tree graph of depth `p` on `BinNode p`: two nodes are adjacent iff one
prepends a single `Bool` bit to the other. -/
def completeBinaryTree (p : ℕ) : SimpleGraph (BinNode p) where
  Adj s t := (∃ b : Bool, s.bits = b :: t.bits) ∨ (∃ b : Bool, t.bits = b :: s.bits)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;> exact absurd (congrArg List.length hb) (by simp)⟩

/-- Definitional expansion of `completeBinaryTree`. -/
theorem completeBinaryTree_def (p : ℕ) :
    completeBinaryTree p =
      { Adj := fun s t ↦ (∃ b : Bool, s.bits = b :: t.bits) ∨ (∃ b : Bool, t.bits = b :: s.bits)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
            exact absurd (congrArg List.length hb) (by simp)⟩ } := by
  dsimp [completeBinaryTree]

/-- Adjacency characterization of `completeBinaryTree p`. -/
@[simp]
theorem completeBinaryTree_adj {p : ℕ} (s t : BinNode p) :
    (completeBinaryTree p).Adj s t ↔
      (∃ b : Bool, s.bits = b :: t.bits) ∨ (∃ b : Bool, t.bits = b :: s.bits) :=
  Iff.rfl

private lemma completeBinaryTree_eq_tail_of_length_le {p : ℕ} {w x : BinNode p}
    (hadj : (completeBinaryTree p).Adj w x) (hlen : x.bits.length ≤ w.bits.length) :
    x.bits = w.bits.tail := by
  rcases hadj with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb]; rfl
  · have h : x.bits.length = w.bits.length + 1 := by simp [hb]
    omega

private lemma completeBinaryTree_reachable_root {p : ℕ} (hp : 1 ≤ p) (s : BinNode p) :
    (completeBinaryTree p).Reachable s (BinNode.root hp) := by
  obtain ⟨k, hk⟩ : ∃ k, s.bits.length = k := ⟨s.bits.length, rfl⟩
  induction k generalizing s with
  | zero =>
    have hnil : s.bits = [] := List.length_eq_zero_iff.mp hk
    rw [show s = BinNode.root hp from BinNode.ext hnil]
  | succ m ih =>
    have hsne : s.bits ≠ [] := fun h ↦ by simp [h] at hk
    obtain ⟨b, t, hcons⟩ := List.exists_cons_of_ne_nil hsne
    have hadj : (completeBinaryTree p).Adj s (s.parent hsne) := by
      rw [completeBinaryTree_adj]
      left
      refine ⟨b, ?_⟩
      simp [BinNode.parent, hcons]
    have hlen : (s.parent hsne).bits.length = m := by
      simp [BinNode.parent, hcons] at hk ⊢; omega
    exact hadj.reachable.trans (ih (s.parent hsne) hlen)

/-- `completeBinaryTree p` is a tree for every `p ≥ 1`. -/
theorem completeBinaryTree_isTree {p : ℕ} (hp : 1 ≤ p) :
    (completeBinaryTree p).IsTree := by
  have : Nonempty (BinNode p) := ⟨BinNode.root hp⟩
  refine ⟨⟨fun s t ↦ (completeBinaryTree_reachable_root hp s).trans
    (completeBinaryTree_reachable_root hp t).symm⟩, ?_⟩
  intro s c hc
  obtain ⟨w, hw_mem, hw_max⟩ :=
    c.support.toFinset.exists_max_image (fun x : BinNode p ↦ x.bits.length) ⟨s, by simp⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hsnd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support _)
  have hsnd_eq : c'.snd.bits = w.bits.tail :=
    completeBinaryTree_eq_tail_of_length_le (c'.adj_snd hc'.not_nil)
      (hw_max _ (List.mem_toFinset.mpr hsnd_mem))
  have hpen_eq : c'.penultimate.bits = w.bits.tail :=
    completeBinaryTree_eq_tail_of_length_le (c'.adj_penultimate hc'.not_nil).symm
      (hw_max _ (List.mem_toFinset.mpr hpen_mem))
  exact hc'.snd_ne_penultimate (BinNode.ext (hsnd_eq.trans hpen_eq.symm))

/-- Decomposition of `BinNode (p + 1)` into the root `none` and two copies of `BinNode p` via
appending a root-branch bit at the tail of `List Bool`. -/
def binNodeSuccEquiv (p : ℕ) : BinNode (p + 1) ≃ Option (BinNode p ⊕ BinNode p) where
  toFun s :=
    if h : s.bits = [] then none
    else
      let b := s.bits.getLast h
      let t : BinNode p := ⟨s.bits.dropLast, by
        have := s.length_lt
        simp only [List.length_dropLast]
        have : 1 ≤ s.bits.length := List.length_pos_iff.mpr h
        omega⟩
      some (if b then .inr t else .inl t)
  invFun
    | none => ⟨[], Nat.succ_pos p⟩
    | some (.inl t) => ⟨t.bits ++ [false], by
        rw [List.length_append, List.length_singleton]
        exact Nat.add_lt_add_right t.length_lt 1⟩
    | some (.inr t) => ⟨t.bits ++ [true], by
        rw [List.length_append, List.length_singleton]
        exact Nat.add_lt_add_right t.length_lt 1⟩
  left_inv s := by
    dsimp
    split_ifs with h hb
    · exact BinNode.ext h.symm
    · exact BinNode.ext (by
        have hdrop := List.dropLast_append_getLast h
        simpa [hb] using hdrop)
    · have hfalse : s.bits.getLast h = false := Bool.eq_false_iff.mpr hb
      exact BinNode.ext (by
        have hdrop := List.dropLast_append_getLast h
        simpa [hfalse] using hdrop)
  right_inv x := by
    rcases x with _ | (t | t)
    · simp
    · have hne : t.bits ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
      simp [hne]
    · have hne : t.bits ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
      simp [hne]

/-- `binNodeSuccEquiv` inverse at `none`. -/
@[simp]
theorem binNodeSuccEquiv_symm_none (p : ℕ) :
    (binNodeSuccEquiv p).symm none = ⟨[], Nat.succ_pos p⟩ := by
  dsimp [binNodeSuccEquiv]

/-- `binNodeSuccEquiv` inverse at `some (.inl t)`. -/
@[simp]
theorem binNodeSuccEquiv_symm_inl {p : ℕ} (t : BinNode p) :
    (binNodeSuccEquiv p).symm (some (.inl t)) = ⟨t.bits ++ [false], by
      rw [List.length_append, List.length_singleton]
      exact Nat.add_lt_add_right t.length_lt 1⟩ := by
  dsimp [binNodeSuccEquiv]

/-- `binNodeSuccEquiv` inverse at `some (.inr t)`. -/
@[simp]
theorem binNodeSuccEquiv_symm_inr {p : ℕ} (t : BinNode p) :
    (binNodeSuccEquiv p).symm (some (.inr t)) = ⟨t.bits ++ [true], by
      rw [List.length_append, List.length_singleton]
      exact Nat.add_lt_add_right t.length_lt 1⟩ := by
  dsimp [binNodeSuccEquiv]

/-- `Fintype` instance on `BinNode p`. -/
instance instFintypeBinNode : ∀ p : ℕ, Fintype (BinNode p)
  | 0 => @Fintype.ofIsEmpty _ ⟨fun s ↦ Nat.not_lt_zero _ s.length_lt⟩
  | p + 1 =>
    let _ := instFintypeBinNode p
    Fintype.ofEquiv (Option (BinNode p ⊕ BinNode p)) (binNodeSuccEquiv p).symm

/-- The complete binary tree of depth `p` has `2 ^ p - 1` vertices (`rem:bintree`). -/
theorem card_binNode (p : ℕ) : Fintype.card (BinNode p) = 2 ^ p - 1 := by
  induction p with
  | zero =>
    have : IsEmpty (BinNode 0) := ⟨fun s ↦ Nat.not_lt_zero _ s.length_lt⟩
    simp [Fintype.card_eq_zero]
  | succ k ih =>
    have hcard : Fintype.card (BinNode (k + 1)) =
        Fintype.card (Option (BinNode k ⊕ BinNode k)) :=
      Fintype.card_congr (binNodeSuccEquiv k)
    rw [hcard, Fintype.card_option, Fintype.card_sum, ih]
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Any walk in a graph whose vertex projection to `BinNode p` maps adjacent vertices to
`Anc`-comparable nodes and stays at depth `≥ d` must keep a constant depth-`d` ancestor along the
entire walk. -/
theorem walk_ancAtDepth_eq_of_depth_ge {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (π : V → BinNode p)
    (hcomp : ∀ ⦃u v : V⦄, G.Adj u v → (π u).Anc (π v) ∨ (π v).Anc (π u))
    {d : ℕ} (hd1 : 1 ≤ d) {u v : V} (q : G.Walk u v)
    (hq : ∀ w ∈ q.support, d ≤ (π w).depth)
    (hu : d ≤ (π u).depth) (hv : d ≤ (π v).depth) :
    (π u).ancAtDepth d hu = (π v).ancAtDepth d hv := by
  induction q with
  | nil => rfl
  | @cons a b c hadj q' ih =>
    have hb : d ≤ (π b).depth := hq b (by simp)
    have hbc := ih (fun w hw ↦ hq w (List.mem_cons_of_mem a hw)) hb hv
    rw [← hbc]
    rcases hcomp hadj with hab | hba
    · exact BinNode.eq_of_anc_of_depth_eq
        ((BinNode.ancAtDepth_anc (π a) d hu).trans hab)
        (BinNode.ancAtDepth_anc (π b) d hb)
        ((BinNode.depth_ancAtDepth (π a) hd1 hu).trans
          (BinNode.depth_ancAtDepth (π b) hd1 hb).symm)
    · exact BinNode.eq_of_anc_of_depth_eq
        (BinNode.ancAtDepth_anc (π a) d hu)
        ((BinNode.ancAtDepth_anc (π b) d hb).trans hba)
        ((BinNode.depth_ancAtDepth (π a) hd1 hu).trans
          (BinNode.depth_ancAtDepth (π b) hd1 hb).symm)

end Papers.arxiv_2304_09679
