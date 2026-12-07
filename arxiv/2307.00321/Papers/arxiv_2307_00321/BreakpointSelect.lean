module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v2), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2307_00321.Common

/-!
# Order-Statistic Breakpoint Root Solver and Verified Linear-Time Arithmetic Complexity

Provides the algebraic 1D breakpoint solver underlying Equation (6) in Section 3.2 of
Pasechnyuk–Persiianov–Dvurechensky–Gasnikov (`arXiv:2307.00321v2`), together with an explicitly
operation-counted linear-time median-of-medians (BFPRT) breakpoint algorithm (`fastOrderStatRoot`)
proved identical to `orderStatRoot` and requiring at most `O(m)` elementary `+`, `-`, `*`, `≤`
operations and at most `1` division `/` (no built-in transcendental or sorting primitives).

## Main declarations

* `Papers.arxiv_2307_00321.OpCounts`, `Papers.arxiv_2307_00321.OpVal`: arithmetic operation
  counter (`adds`, `muls`, `cmps`, `divs`) and writer monad tracking elementary real operations.
* `Papers.arxiv_2307_00321.hingeSum`, `Papers.arxiv_2307_00321.orderStatIdx`,
  `Papers.arxiv_2307_00321.orderStatRoot`, `Papers.arxiv_2307_00321.hingeSum_orderStatRoot`:
  order-statistic breakpoint index and closed-form root solving `∑ x ∈ xs, max 0 (-x - λ) = T`.
* `Papers.arxiv_2307_00321.momSelect`, `Papers.arxiv_2307_00321.fastOrderStatRoot`:
  verified median-of-medians pivot selection and linear-time breakpoint root finder, proved equal
  to `orderStatRoot` (`fastOrderStatRoot_val_eq`) with explicit linear operation bounds
  (`cost_fastOrderStatRoot`).

## Source correspondence

* Section 3.2 (Equations (4)–(6), Proposition 1):
  `hingeSum`, `orderStatIdx`, `orderStatRoot`, `hingeSum_orderStatRoot`, `fastOrderStatRoot`,
  `fastOrderStatRoot_val_eq`, `cost_fastOrderStatRoot`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators
namespace Papers.arxiv_2307_00321

/-! ### Explicit arithmetic operation counter monad -/

section OpCounter

/-- Counts of elementary real arithmetic operations: additions/subtractions (`adds`),
multiplications (`muls`), order comparisons `≤` (`cmps`), and divisions (`divs`). -/
@[ext]
structure OpCounts where
  /-- Number of additions, subtractions, and negations. -/ adds : ℕ := 0
  /-- Number of multiplications. -/ muls : ℕ := 0
  /-- Number of order comparisons `≤`. -/ cmps : ℕ := 0
  /-- Number of divisions. -/ divs : ℕ := 0
  deriving DecidableEq

instance : Zero OpCounts where zero := ⟨0, 0, 0, 0⟩
instance : Add OpCounts where
  add c₁ c₂ := ⟨c₁.adds + c₂.adds, c₁.muls + c₂.muls, c₁.cmps + c₂.cmps, c₁.divs + c₂.divs⟩
@[simp] theorem opCounts_zero_adds : (0 : OpCounts).adds = 0 := rfl
@[simp] theorem opCounts_zero_muls : (0 : OpCounts).muls = 0 := rfl
@[simp] theorem opCounts_zero_cmps : (0 : OpCounts).cmps = 0 := rfl
@[simp] theorem opCounts_zero_divs : (0 : OpCounts).divs = 0 := rfl
@[simp] theorem opCounts_add_adds (c₁ c₂ : OpCounts) : (c₁ + c₂).adds = c₁.adds + c₂.adds := rfl
@[simp] theorem opCounts_add_muls (c₁ c₂ : OpCounts) : (c₁ + c₂).muls = c₁.muls + c₂.muls := rfl
@[simp] theorem opCounts_add_cmps (c₁ c₂ : OpCounts) : (c₁ + c₂).cmps = c₁.cmps + c₂.cmps := rfl
@[simp] theorem opCounts_add_divs (c₁ c₂ : OpCounts) : (c₁ + c₂).divs = c₁.divs + c₂.divs := rfl

/-- Value paired with exact elementary operation counts. -/
structure OpVal (α : Type*) where
  /-- Computed output value. -/ val : α
  /-- Exact operation counts incurred to produce `val`. -/ cost : OpCounts

instance : Monad OpVal where
  pure x := ⟨x, 0⟩
  bind m f := let r := f m.val; ⟨r.val, m.cost + r.cost⟩
@[simp] theorem opVal_pure_val {α : Type*} (x : α) : (pure x : OpVal α).val = x := rfl
@[simp] theorem opVal_pure_cost {α : Type*} (x : α) : (pure x : OpVal α).cost = 0 := rfl
@[simp] theorem opVal_bind_val.{u} {α β : Type u} (m : OpVal α) (f : α → OpVal β) :
    (m >>= f).val = (f m.val).val := rfl
@[simp] theorem opVal_bind_cost.{u} {α β : Type u} (m : OpVal α) (f : α → OpVal β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl
@[simp] theorem opVal_map_val.{u} {α β : Type u} (f : α → β) (m : OpVal α) :
    (f <$> m).val = f m.val := rfl
@[simp] theorem opVal_map_cost.{u} {α β : Type u} (f : α → β) (m : OpVal α) :
    (f <$> m).cost = m.cost := by
  change (m >>= fun a ↦ pure (f a)).cost = m.cost; simp; cases m.cost; rfl

/-- Counted addition `x + y`. -/
@[expose] def opAdd (x y : ℝ) : OpVal ℝ := ⟨x + y, { adds := 1 }⟩
/-- Counted subtraction `x - y`. -/
@[expose] def opSub (x y : ℝ) : OpVal ℝ := ⟨x - y, { adds := 1 }⟩
/-- Counted unary negation `-x`. -/
@[expose] def opNeg (x : ℝ) : OpVal ℝ := ⟨-x, { adds := 1 }⟩
/-- Counted multiplication `x * y`. -/
@[expose] def opMul (x y : ℝ) : OpVal ℝ := ⟨x * y, { muls := 1 }⟩
/-- Counted division `x / y`. -/
@[expose] def opDiv (x y : ℝ) : OpVal ℝ := ⟨x / y, { divs := 1 }⟩
/-- Counted comparison `x ≤ y`. -/
@[expose] def opLe (x y : ℝ) : OpVal Bool := ⟨decide (x ≤ y), { cmps := 1 }⟩
@[simp] theorem opAdd_val (x y : ℝ) : (opAdd x y).val = x + y := rfl
@[simp] theorem opAdd_cost (x y : ℝ) : (opAdd x y).cost = { adds := 1 } := rfl
@[simp] theorem opSub_val (x y : ℝ) : (opSub x y).val = x - y := rfl
@[simp] theorem opSub_cost (x y : ℝ) : (opSub x y).cost = { adds := 1 } := rfl
@[simp] theorem opNeg_val (x : ℝ) : (opNeg x).val = -x := rfl
@[simp] theorem opNeg_cost (x : ℝ) : (opNeg x).cost = { adds := 1 } := rfl
@[simp] theorem opMul_val (x y : ℝ) : (opMul x y).val = x * y := rfl
@[simp] theorem opMul_cost (x y : ℝ) : (opMul x y).cost = { muls := 1 } := rfl
@[simp] theorem opDiv_val (x y : ℝ) : (opDiv x y).val = x / y := rfl
@[simp] theorem opDiv_cost (x y : ℝ) : (opDiv x y).cost = { divs := 1 } := rfl
@[simp] theorem opLe_val (x y : ℝ) : (opLe x y).val = decide (x ≤ y) := rfl
@[simp] theorem opLe_cost (x y : ℝ) : (opLe x y).cost = { cmps := 1 } := rfl

/-- Counted sum of a list of reals. -/
def opListSum : List ℝ → OpVal ℝ
  | [] => pure 0
  | x :: xs => do let s ← opListSum xs; opAdd x s

theorem opListSum_val (xs : List ℝ) : (opListSum xs).val = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [opListSum, ih, opAdd]

theorem opListSum_cost (xs : List ℝ) :
    (opListSum xs).cost = ⟨xs.length, 0, 0, 0⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [opListSum, opVal_bind_cost, ih, opAdd, List.length_cons]
    ext <;> simp

end OpCounter

/-! ### Insertion sort with counted comparisons -/

section InsertSort

/-- Insert `x` into a sorted list using counted `≤` comparisons. -/
def opInsert (x : ℝ) : List ℝ → OpVal (List ℝ)
  | [] => pure [x]
  | y :: ys => do
    if ← opLe x y then pure (x :: y :: ys)
    else return y :: (← opInsert x ys)

/-- Insertion sort on `List ℝ` using counted `≤` comparisons and zero arithmetic ops. -/
def opInsertSort : List ℝ → OpVal (List ℝ)
  | [] => pure []
  | x :: xs => do opInsert x (← opInsertSort xs)

private lemma mem_opInsert {x z : ℝ} {ys : List ℝ} :
    z ∈ (opInsert x ys).val ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [opInsert]
  | cons y ys ih =>
    simp only [opInsert, opVal_bind_val, opLe]
    split_ifs <;> simp [ih]; tauto

private lemma perm_opInsert (x : ℝ) (ys : List ℝ) :
    (opInsert x ys).val.Perm (x :: ys) := by
  induction ys with
  | nil => simp [opInsert]
  | cons y ys ih =>
    simp only [opInsert, opVal_bind_val, opLe]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma pairwise_opInsert (x : ℝ) {ys : List ℝ} (hys : ys.Pairwise (· ≤ ·)) :
    (opInsert x ys).val.Pairwise (· ≤ ·) := by
  induction ys with
  | nil => simp [opInsert]
  | cons y ys ih =>
    simp only [opInsert, opVal_bind_val, opLe]
    split_ifs with hxy
    · have hle : x ≤ y := of_decide_eq_true hxy
      refine List.pairwise_cons.2 ⟨?_, hys⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hzs
      · exact hle
      · exact hle.trans (List.rel_of_pairwise_cons hys hzs)
    · have hlt : y < x := lt_of_not_ge (by simpa using hxy)
      have hys' := hys.of_cons
      refine List.pairwise_cons.2 ⟨?_, ih hys'⟩
      intro z hz
      rcases mem_opInsert.1 hz with rfl | hzs
      · exact hlt.le
      · exact List.rel_of_pairwise_cons hys hzs

private lemma cost_opInsert (x : ℝ) (ys : List ℝ) :
    (opInsert x ys).cost.adds = 0 ∧ (opInsert x ys).cost.muls = 0 ∧
      (opInsert x ys).cost.divs = 0 ∧ (opInsert x ys).cost.cmps ≤ ys.length := by
  induction ys with
  | nil => simp [opInsert]
  | cons y ys ih =>
    simp only [opInsert, opVal_bind_cost, opLe, List.length_cons]
    split_ifs
    · simp
    · simp [opCounts_add_adds, opCounts_add_muls, opCounts_add_divs, opCounts_add_cmps]
      omega

theorem perm_opInsertSort (xs : List ℝ) : (opInsertSort xs).val.Perm xs := by
  induction xs with
  | nil => simp [opInsertSort]
  | cons x xs ih =>
    simp only [opInsertSort, opVal_bind_val]
    exact (perm_opInsert x _).trans (ih.cons x)

theorem pairwise_opInsertSort (xs : List ℝ) : (opInsertSort xs).val.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [opInsertSort]
  | cons x xs ih =>
    simp only [opInsertSort, opVal_bind_val]
    exact pairwise_opInsert x ih

theorem length_opInsertSort (xs : List ℝ) : (opInsertSort xs).val.length = xs.length :=
  (perm_opInsertSort xs).length_eq

theorem eq_of_perm_opInsertSort {s xs : List ℝ} (hp : s.Perm xs) (hs : s.Pairwise (· ≤ ·)) :
    s = (opInsertSort xs).val := by
  have hp' : s.Perm (opInsertSort xs).val := hp.trans (perm_opInsertSort xs).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs
    (pairwise_opInsertSort xs) hp'

theorem cost_opInsertSort (xs : List ℝ) :
    (opInsertSort xs).cost.adds = 0 ∧ (opInsertSort xs).cost.muls = 0 ∧
      (opInsertSort xs).cost.divs = 0 ∧ (opInsertSort xs).cost.cmps ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [opInsertSort]
  | cons x xs ih =>
    simp only [opInsertSort, opVal_bind_cost, List.length_cons, opCounts_add_adds,
      opCounts_add_muls, opCounts_add_divs, opCounts_add_cmps]
    have hc := cost_opInsert x (opInsertSort xs).val
    rw [length_opInsertSort] at hc
    refine ⟨by omega, by omega, by omega, ?_⟩
    nlinarith

end InsertSort

/-! ### Piecewise-linear hinge sum and order-statistic root (Equation (6)) -/

section Breakpoint

/-- Piecewise-linear breakpoint objective `S(t; xs) = ∑ x ∈ xs, max 0 (t - x)`.
For `xs = [C i j + μ j]`, `hingeSum xs (-λ) = f_i(λ)` in Equation (4). -/
def hingeSum (xs : List ℝ) (t : ℝ) : ℝ :=
  (xs.map fun x ↦ max 0 (t - x)).sum

theorem hingeSum_def (xs : List ℝ) (t : ℝ) :
    hingeSum xs t = (xs.map fun x ↦ max 0 (t - x)).sum := by
  unfold hingeSum; rfl

theorem hingeSum_nonneg (xs : List ℝ) (t : ℝ) : 0 ≤ hingeSum xs t := by
  unfold hingeSum
  exact List.sum_nonneg fun _ hy ↦ by
    rcases List.mem_map.1 hy with ⟨_, _, rfl⟩
    exact le_max_left _ _

private lemma single_le_hingeSum {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) (t : ℝ) :
    max 0 (t - x) ≤ hingeSum xs t := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [hingeSum, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact le_add_of_nonneg_right (hingeSum_nonneg ys t)
    · linarith [le_max_left (0 : ℝ) (t - y), ih hmem]

theorem hingeSum_perm {xs ys : List ℝ} (h : xs.Perm ys) (t : ℝ) :
    hingeSum xs t = hingeSum ys t :=
  (h.map _).sum_eq

theorem hingeSum_mono (xs : List ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    hingeSum xs t₁ ≤ hingeSum xs t₂ := by
  unfold hingeSum
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (max_le_max_left 0 (sub_le_sub_right ht x)) ih

private lemma hingeSum_cons_eq_of_le (s : List ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ s.length)
    (hs : s.Pairwise (· ≤ ·)) {t : ℝ}
    (hlo : s.getD (r - 1) 0 ≤ t)
    (hhi : r = s.length ∨ t ≤ s.getD r 0) :
    hingeSum s t = (r : ℝ) * t - (s.take r).sum := by
  have htake : ∀ x ∈ s.take r, x ≤ t := fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx
    have hklen : k < r := by
      have := List.length_take_le r s
      omega
    have hk1 : k ≤ r - 1 := by omega
    have hrm : r - 1 < s.length := by omega
    have hk_le : s[k] ≤ s[r - 1] := by
      rcases eq_or_lt_of_le hk1 with h | h
      · simp [h]
      · exact List.pairwise_iff_getElem.1 hs k (r - 1) (by omega) hrm h
    have hget : s.getD (r - 1) 0 = s[r - 1] := by simp [List.getD, hrm]
    have hxk : x = s[k] := by
      rw [← hkx]
      exact List.getElem_take
    linarith
  have hdrop : ∀ y ∈ s.drop r, t ≤ y := fun y hy ↦ by
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.1 hy
    rcases hhi with rfl | hhi'
    · have : (s.drop s.length) = [] := List.drop_length
      simp [this] at hy
    · have hlen : r < s.length := by
        have := List.length_drop (i := r) (l := s)
        omega
      have hklen : r + k < s.length := by
        have := List.length_drop (i := r) (l := s)
        omega
      have hle : s[r] ≤ s[r + k] := by
        rcases eq_or_lt_of_le (Nat.le_add_right r k) with h | h
        · simp [← h]
        · exact List.pairwise_iff_getElem.1 hs r (r + k) hlen hklen h
      have hget : s.getD r 0 = s[r] := by simp [List.getD, hlen]
      have hyk : y = s[r + k] := by
        rw [← hky]
        exact List.getElem_drop
      linarith
  have hsplit : s = s.take r ++ s.drop r := (List.take_append_drop r s).symm
  have hsum1 : ((s.take r).map fun x ↦ max 0 (t - x)).sum =
      (r : ℝ) * t - (s.take r).sum := by
    have hlen : (s.take r).length = r := List.length_take_of_le hr2
    calc ((s.take r).map fun x ↦ max 0 (t - x)).sum
        = ((s.take r).map fun x ↦ t - x).sum := by
          congr 1; exact List.map_congr_left fun x hx ↦ max_eq_right (sub_nonneg.2 (htake x hx))
      _ = ((s.take r).length : ℝ) * t - (s.take r).sum := by
          clear htake hdrop hsplit hlo hhi hr1 hr2 hs
          induction (s.take r) with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
      _ = (r : ℝ) * t - (s.take r).sum := by rw [hlen]
  have hsum2 : ((s.drop r).map fun x ↦ max 0 (t - x)).sum = 0 := by
    calc ((s.drop r).map fun x ↦ max 0 (t - x)).sum
        = ((s.drop r).map fun _ ↦ (0 : ℝ)).sum := by
          congr 1; exact List.map_congr_left fun y hy ↦ max_eq_left (sub_nonpos.2 (hdrop y hy))
      _ = 0 := by simp
  unfold hingeSum
  conv_lhs => rw [hsplit, List.map_append, List.sum_append]
  rw [hsum1, hsum2, add_zero]

private lemma hingeSum_at_sorted (s : List ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ s.length)
    (hs : s.Pairwise (· ≤ ·)) :
    hingeSum s (s.getD (r - 1) 0) = (r : ℝ) * s.getD (r - 1) 0 - (s.take r).sum := by
  refine hingeSum_cons_eq_of_le s hr1 hr2 hs le_rfl ?_
  rcases eq_or_lt_of_le hr2 with rfl | hlt
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hrm : r - 1 < s.length := by omega
    simp only [List.getD, hrm, hlt, List.getElem?_eq_getElem, Option.getD_some]
    exact List.pairwise_iff_getElem.1 hs (r - 1) r hrm hlt (by omega)

/-- Largest breakpoint index `l ∈ {1, ..., s.length}` with `hingeSum s (s[l - 1]) ≤ T`. -/
def orderStatIdx (xs : List ℝ) (T : ℝ) : ℕ :=
  let s := (opInsertSort xs).val
  ((Finset.Icc 1 s.length).filter (fun r ↦ hingeSum s (s.getD (r - 1) 0) ≤ T)).sup id

/-- Closed-form order-statistic solution (Equation (6), `main.tex:174-179`):
`λ = -(T + ∑_{j=1}^l x_{(j)}) / l`. -/
def orderStatRoot (xs : List ℝ) (T : ℝ) : ℝ :=
  let s := (opInsertSort xs).val
  let l := orderStatIdx xs T
  if l = 0 then 0 else -(T + (s.take l).sum) / (l : ℝ)

theorem orderStatIdx_mem (xs : List ℝ) {T : ℝ} (hxs : xs ≠ []) (hT : 0 ≤ T) :
    1 ≤ orderStatIdx xs T ∧ orderStatIdx xs T ≤ xs.length := by
  set s := (opInsertSort xs).val
  have hlen : s.length = xs.length := length_opInsertSort xs
  have hpos : 0 < s.length := hlen ▸ List.length_pos_of_ne_nil hxs
  set F := (Finset.Icc 1 s.length).filter (fun r ↦ hingeSum s (s.getD (r - 1) 0) ≤ T)
  have h1mem : 1 ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hpos⟩, ?_⟩
    rw [hingeSum_at_sorted s le_rfl hpos (pairwise_opInsertSort xs)]
    simp only [Nat.sub_self, Nat.cast_one, one_mul, List.take_one]
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨x, l, hs⟩
    simp [hs, List.getD, hT]
  have hne : F.Nonempty := ⟨1, h1mem⟩
  have hmem : F.sup id ∈ F := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F hne id
    rw [hmax]
    exact hm
  have hIcc := (Finset.mem_filter.1 hmem).1
  rw [Finset.mem_Icc, hlen] at hIcc
  exact hIcc

theorem hingeSum_orderStatRoot (xs : List ℝ) {T : ℝ} (hxs : xs ≠ []) (hT : 0 ≤ T) :
    hingeSum xs (-orderStatRoot xs T) = T := by
  set s := (opInsertSort xs).val
  set l := orderStatIdx xs T
  have hlen : s.length = xs.length := length_opInsertSort xs
  have hs : s.Pairwise (· ≤ ·) := pairwise_opInsertSort xs
  obtain ⟨hl1, hllen⟩ := orderStatIdx_mem xs hxs hT
  have hlne : l ≠ 0 := by omega
  have hls : l ≤ s.length := hlen ▸ hllen
  set F := (Finset.Icc 1 s.length).filter (fun r ↦ hingeSum s (s.getD (r - 1) 0) ≤ T)
  have h1mem : 1 ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hls.trans' hl1⟩, ?_⟩
    rw [hingeSum_at_sorted s le_rfl (hls.trans' hl1) hs]
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (hls.trans' hl1)) with
      ⟨x, rest, hse⟩
    simp [hse, List.getD, hT]
  have hlmem : l ∈ F := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F ⟨1, h1mem⟩ id
    change F.sup id ∈ F
    rw [hmax]
    exact hm
  have hl_le : hingeSum s (s.getD (l - 1) 0) ≤ T := (Finset.mem_filter.1 hlmem).2
  rw [hingeSum_at_sorted s hl1 hls hs] at hl_le
  set t : ℝ := -orderStatRoot xs T
  have ht_eq : t = (T + (s.take l).sum) / (l : ℝ) := by
    simp only [t, orderStatRoot, l, s, hlne, ↓reduceIte]
    ring
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.2 hl1
  have hlo : s.getD (l - 1) 0 ≤ t := by
    rw [ht_eq, le_div_iff₀ hlpos]
    linarith
  have hhi : l = s.length ∨ t ≤ s.getD l 0 := by
    rcases eq_or_lt_of_le hls with heq | hlt
    · exact Or.inl heq
    · refine Or.inr ?_
      have hnot : l + 1 ∉ F := fun h ↦ by
        have hle := Finset.le_sup (f := id) h
        change l + 1 ≤ l at hle
        omega
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hnot
      push Not at hnot
      have hgt : T < hingeSum s (s.getD l 0) := hnot ⟨by omega, hlt⟩
      have htake1 : (s.take (l + 1)).sum = (s.take l).sum + s.getD l 0 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        simp [List.getD, hlt]
      have hhs1 := hingeSum_at_sorted s (by omega) hlt hs
      simp only [Nat.succ_sub_one, htake1, Nat.cast_succ] at hhs1
      rw [ht_eq, div_le_iff₀ hlpos]
      linarith
  rw [hingeSum_perm (perm_opInsertSort xs).symm, hingeSum_cons_eq_of_le s hl1 hls hs hlo hhi,
    ht_eq, mul_div_cancel₀ _ hlpos.ne']
  ring

private lemma hingeSum_strictMono_of_pos (xs : List ℝ) {t₁ t₂ : ℝ}
    (h1 : 0 < hingeSum xs t₁) (ht : t₁ < t₂) :
    hingeSum xs t₁ < hingeSum xs t₂ := by
  have hex : ∃ x ∈ xs, x < t₁ := by
    by_contra h
    push Not at h
    have h0 : hingeSum xs t₁ = 0 := by
      unfold hingeSum
      have hm : xs.map (fun x ↦ max 0 (t₁ - x)) = xs.map (fun _ ↦ (0 : ℝ)) :=
        List.map_congr_left fun x hx ↦ max_eq_left (sub_nonpos.2 (h x hx))
      simp [hm]
    linarith
  obtain ⟨x₀, hx₀, hx₀lt⟩ := hex
  clear h1
  induction xs with
  | nil => simp at hx₀
  | cons x xs ih =>
    simp only [hingeSum, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.1 hx₀ with rfl | hx₀'
    · have hlt : max 0 (t₁ - x₀) < max 0 (t₂ - x₀) := by
        rw [max_eq_right (sub_nonneg.2 hx₀lt.le),
          max_eq_right (sub_nonneg.2 (hx₀lt.le.trans ht.le))]
        linarith
      exact add_lt_add_of_lt_of_le hlt (hingeSum_mono xs ht.le)
    · have hle : max 0 (t₁ - x) ≤ max 0 (t₂ - x) :=
        max_le_max_left 0 (sub_le_sub_right ht.le x)
      exact add_lt_add_of_le_of_lt hle (ih hx₀')

theorem eq_orderStatRoot_of_hingeSum_eq (xs : List ℝ) {T lam : ℝ} (hxs : xs ≠ [])
    (hT : 0 < T) (h : hingeSum xs (-lam) = T) :
    lam = orderStatRoot xs T := by
  have hroot := hingeSum_orderStatRoot xs hxs hT.le
  set r := orderStatRoot xs T
  rcases lt_trichotomy (-lam) (-r) with hlt | heq | hgt
  · have hstrict := hingeSum_strictMono_of_pos xs (h ▸ hT) hlt
    linarith
  · linarith
  · have hstrict := hingeSum_strictMono_of_pos xs (hroot ▸ hT) hgt
    linarith

theorem orderStatRoot_zero_eq (xs : List ℝ) (hxs : xs ≠ []) :
    orderStatRoot xs 0 = -(opInsertSort xs).val.getD 0 0 := by
  set s := (opInsertSort xs).val
  have hlen : s.length = xs.length := length_opInsertSort xs
  have hpos : 0 < s.length := hlen ▸ List.length_pos_of_ne_nil hxs
  have hhs := hingeSum_orderStatRoot xs hxs le_rfl
  rw [hingeSum_perm (perm_opInsertSort xs).symm] at hhs
  set t : ℝ := -orderStatRoot xs 0
  have ht_le : t ≤ s.getD 0 0 := by
    by_contra hlt
    push Not at hlt
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨x0, rest, hs0⟩
    have hx0 : s.getD 0 0 = x0 := by simp [hs0, List.getD]
    have hsum_pos : 0 < hingeSum s t := by
      rw [hs0, hingeSum, List.map_cons, List.sum_cons]
      have hp1 : 0 < max 0 (t - x0) := lt_max_of_lt_right (by linarith)
      have hp2 : 0 ≤ hingeSum rest t := hingeSum_nonneg rest t
      exact add_pos_of_pos_of_nonneg hp1 hp2
    linarith
  set l := orderStatIdx xs 0
  obtain ⟨hl1, hllen⟩ := orderStatIdx_mem xs hxs le_rfl
  have hlne : l ≠ 0 := by omega
  have ht_def : t = (s.take l).sum / (l : ℝ) := by
    simp only [t, orderStatRoot, l, s, hlne, ↓reduceIte, zero_add]
    ring
  have hs0_le : ∀ x ∈ s, s.getD 0 0 ≤ x := fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx
    rw [← hkx]
    rcases eq_zero_or_pos k with rfl | hk0
    · simp [List.getD, hpos]
    · simp only [List.getD, hpos, List.getElem?_eq_getElem, Option.getD_some]
      exact List.pairwise_iff_getElem.1 (pairwise_opInsertSort xs) 0 k hpos hk hk0
  have hsum_ge : (l : ℝ) * s.getD 0 0 ≤ (s.take l).sum := by
    have h1 : ∀ x ∈ s.take l, s.getD 0 0 ≤ x := fun x hx ↦ hs0_le x (List.mem_of_mem_take hx)
    have hmap : ((s.take l).length : ℝ) * s.getD 0 0 ≤ (s.take l).sum := by
      clear hs0_le ht_le hhs hpos hlen t hlne hl1 hllen ht_def
      generalize s.take l = tl at h1 ⊢
      induction tl with
      | nil => simp
      | cons a m ih =>
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha : s.getD 0 0 ≤ a := h1 a List.mem_cons_self
        have hm := ih fun x hx ↦ h1 x (List.mem_cons_of_mem a hx)
        linarith
    rwa [List.length_take_of_le (hlen ▸ hllen)] at hmap
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.2 hl1
  have hs0_le_t : s.getD 0 0 ≤ t := by
    rw [ht_def, le_div_iff₀ hlpos]
    linarith
  have hteq : t = s.getD 0 0 := le_antisymm ht_le hs0_le_t
  linarith
end Breakpoint

/-! ### Linear-time median-of-medians pivot selection and breakpoint solver (Proposition 1) -/

section FastBreakpoint
/-- Group a list into full 5-element chunks, dropping a short trailing remainder. -/
def chunks5 : List ℝ → List (List ℝ)
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunks5 rest
  | _ => []
theorem length_chunks5 (xs : List ℝ) : (chunks5 xs).length = xs.length / 5 := by
  match xs with
  | a :: b :: c :: d :: e :: rest =>
    rw [chunks5, List.length_cons, length_chunks5 rest]; simp [List.length_cons]; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [chunks5]
theorem mem_chunks5_length {xs c : List ℝ} (hc : c ∈ chunks5 xs) : c.length = 5 := by
  match xs with
  | a :: b :: c' :: d :: e :: rest =>
    simp only [chunks5, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · rfl
    · exact mem_chunks5_length hrest
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [chunks5] at hc
private lemma mem_chunks5_mem {xs c : List ℝ} (hc : c ∈ chunks5 xs) {y : ℝ} (hy : y ∈ c) :
    y ∈ xs := by
  match xs with
  | a :: b :: c' :: d :: e :: rest =>
    simp only [chunks5, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · simp only [List.mem_cons] at hy ⊢; tauto
    · simp only [List.mem_cons]; right; right; right; right; right
      exact mem_chunks5_mem hrest hy
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [chunks5] at hc
private lemma chunks5_countP_le (P : ℝ → Bool) (xs : List ℝ) :
    ((chunks5 xs).map (List.countP P)).sum ≤ xs.countP P := by
  match xs with
  | a :: b :: c :: d :: e :: rest =>
    simp only [chunks5, List.map_cons, List.sum_cons, List.countP_cons]
    have ih := chunks5_countP_le P rest
    cases P a <;> cases P b <;> cases P c <;> cases P d <;> cases P e <;> simp <;> omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [chunks5]
/-- Compute sorted medians of 5-element chunks using counted `opInsertSort`. -/
def chunkMedians : List (List ℝ) → OpVal (List ℝ)
  | [] => pure []
  | c :: cs => do
    let s ← opInsertSort c
    let ms ← chunkMedians cs
    return s.getD 2 0 :: ms

private lemma length_chunkMedians (cs : List (List ℝ)) :
    (chunkMedians cs).val.length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [chunkMedians, ih]

private lemma mem_chunkMedians {cs : List (List ℝ)} (hc5 : ∀ c ∈ cs, c.length = 5)
    {p : ℝ} (hp : p ∈ (chunkMedians cs).val) :
    ∃ c ∈ cs, p ∈ c := by
  induction cs with
  | nil => simp [chunkMedians] at hp
  | cons c cs ih =>
    simp only [chunkMedians, opVal_bind_val, opVal_pure_val, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · refine ⟨c, by simp, ?_⟩
      have hlen : (opInsertSort c).val.length = 5 := by
        rw [length_opInsertSort]; exact hc5 c (by simp)
      have h2 : 2 < (opInsertSort c).val.length := by omega
      have hget : (opInsertSort c).val.getD 2 0 ∈ (opInsertSort c).val := by
        simp [List.getD, h2]
      exact (perm_opInsertSort c).subset hget
    · obtain ⟨c', hc', hpc'⟩ := ih (fun x hx ↦ hc5 x (by simp [hx])) hrest
      exact ⟨c', by simp [hc'], hpc'⟩

private lemma cost_chunkMedians (cs : List (List ℝ)) (hc5 : ∀ c ∈ cs, c.length = 5) :
    (chunkMedians cs).cost.adds = 0 ∧ (chunkMedians cs).cost.muls = 0 ∧
      (chunkMedians cs).cost.divs = 0 ∧ (chunkMedians cs).cost.cmps ≤ 25 * cs.length := by
  induction cs with
  | nil => simp [chunkMedians]
  | cons c cs ih =>
    simp only [chunkMedians, opVal_bind_cost, opVal_pure_cost, List.length_cons,
      opCounts_add_adds, opCounts_add_muls, opCounts_add_divs, opCounts_add_cmps,
      opCounts_zero_adds, opCounts_zero_muls, opCounts_zero_divs, opCounts_zero_cmps, add_zero]
    have hc := cost_opInsertSort c
    have hcl := hc5 c (by simp)
    have ih' := ih (fun x hx ↦ hc5 x (by simp [hx]))
    rw [hcl] at hc
    omega

/-- Counted three-way partition of `xs` around `p` into `(lt, eq, gt)` using at most
`2 * xs.length` order comparisons and zero arithmetic operations. -/
def opPartition (p : ℝ) : List ℝ → OpVal (List ℝ × List ℝ × List ℝ)
  | [] => pure ([], [], [])
  | x :: xs => do
    let (lt, eq, gt) ← opPartition p xs
    if ← opLe x p then
      if ← opLe p x then pure (lt, x :: eq, gt) else pure (x :: lt, eq, gt)
    else pure (lt, eq, x :: gt)

theorem opPartition_val (p : ℝ) (xs : List ℝ) :
    (opPartition p xs).val =
      (xs.filter (fun x ↦ decide (x < p)), xs.filter (fun x ↦ decide (x = p)),
        xs.filter (fun x ↦ decide (p < x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [opPartition, opVal_bind_val, ih, opLe, List.filter_cons]
    by_cases hxp : x ≤ p <;> by_cases hpx : p ≤ x
    · have heq : x = p := le_antisymm hxp hpx
      simp [heq]
    · have hlt : x < p := lt_of_le_not_ge hxp hpx
      simp [hlt.le, hpx, hlt, hlt.ne, not_lt.2 hlt.le]
    · have hgt : p < x := lt_of_not_ge hxp
      simp [hxp, hgt, hgt.ne', not_lt.2 hgt.le]
    · exact absurd (le_total x p) (by tauto)

theorem cost_opPartition (p : ℝ) (xs : List ℝ) :
    (opPartition p xs).cost.adds = 0 ∧ (opPartition p xs).cost.muls = 0 ∧
      (opPartition p xs).cost.divs = 0 ∧ (opPartition p xs).cost.cmps ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [opPartition]
  | cons x xs ih =>
    simp only [opPartition, opVal_bind_cost, opLe, List.length_cons]
    by_cases h1 : x ≤ p <;> by_cases h2 : p ≤ x <;> simp [h1, h2] <;> omega

private lemma countP_le_of_chunk {c : List ℝ} (hc5 : c.length = 5) (p : ℝ) :
    (decide ((opInsertSort c).val.getD 2 0 ≤ p) → 3 ≤ c.countP (fun x ↦ decide (x ≤ p))) ∧
      (decide (p ≤ (opInsertSort c).val.getD 2 0) → 3 ≤ c.countP (fun x ↦ decide (p ≤ x))) := by
  set s := (opInsertSort c).val
  have hlen : s.length = 5 := (length_opInsertSort c).trans hc5
  have hpw : List.Pairwise (· ≤ ·) s := pairwise_opInsertSort c
  have hperm := perm_opInsertSort c
  rcases hs_eq : s with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    (rw [hs_eq] at hlen hpw; simp only [List.length_cons, List.length_nil] at hlen; try omega)
  change (decide (x2 ≤ p) → 3 ≤ c.countP (fun x ↦ decide (x ≤ p))) ∧
    (decide (p ≤ x2) → 3 ≤ c.countP (fun x ↦ decide (p ≤ x)))
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    IsEmpty.forall_iff, imp_true_iff, and_true] at hpw
  constructor <;> intro hmp
  · have hmp' : x2 ≤ p := of_decide_eq_true hmp
    rw [← hperm.countP_eq]; change 3 ≤ s.countP _; rw [hs_eq]
    have h0 : x0 ≤ p := hpw.1.2.1.trans hmp'; have h1 : x1 ≤ p := hpw.2.1.1.trans hmp'
    simp [List.countP_cons, h0, h1, hmp']
  · have hmp' : p ≤ x2 := of_decide_eq_true hmp
    rw [← hperm.countP_eq]; change 3 ≤ s.countP _; rw [hs_eq]
    have h3 : p ≤ x3 := hmp'.trans hpw.2.2.1.1; have h4 : p ≤ x4 := hmp'.trans hpw.2.2.1.2
    simp [List.countP_cons, hmp', h3, h4]; omega

/-- Verified linear-time BFPRT median-of-medians selection algorithm. -/
def momSelect (k : ℕ) (xs : List ℝ) : OpVal ℝ :=
  if h50 : xs.length < 50 then do
    let s ← opInsertSort xs
    pure (s.getD k 0)
  else
    match hms : chunkMedians (chunks5 xs) with
    | ⟨ms, cms⟩ =>
      have hms_lt : ms.length < xs.length := by
        have hval : (chunkMedians (chunks5 xs)).val = ms := by simp [hms]
        rw [← hval, length_chunkMedians, length_chunks5]
        omega
      { val := 0, cost := cms } >>= fun _ ↦ do
        let p ← momSelect (ms.length / 2) ms
        let (lt, eq, gt) ← opPartition p xs
        if hlt : k < lt.length then
          if hlt_len : lt.length < xs.length then momSelect k lt else pure p
        else if heq : k < lt.length + eq.length then pure p
        else if hgt_len : gt.length < xs.length then momSelect (k - lt.length - eq.length) gt
        else pure p
termination_by xs.length

private lemma countP_le_sorted_getD (xs : List ℝ) {k : ℕ} (hk : k < xs.length) :
    k + 1 ≤ xs.countP (fun x ↦ decide (x ≤ (opInsertSort xs).val.getD k 0)) ∧
      xs.length - k ≤ xs.countP (fun x ↦ decide ((opInsertSort xs).val.getD k 0 ≤ x)) := by
  set s := (opInsertSort xs).val
  have hlen : s.length = xs.length := length_opInsertSort xs
  have hpw := pairwise_opInsertSort xs
  have hperm := perm_opInsertSort xs
  rw [← hperm.countP_eq, ← hperm.countP_eq]
  set p := s.getD k 0
  have hks : k < s.length := hlen ▸ hk
  have hget : p = s[k]'hks := by simp [p, hks]
  have hpw_get := List.pairwise_iff_getElem.1 hpw
  have hcount_take : ∀ m (hm : m ≤ s.length),
      (∀ i (hi : i < m), s[i]'(hi.trans_le hm) ≤ p) →
      m ≤ s.countP (fun x ↦ decide (x ≤ p)) := fun m hm hle ↦ by
    have hs_eq : s = s.take m ++ s.drop m := (List.take_append_drop m s).symm
    have htm : (s.take m).countP (fun x ↦ decide (x ≤ p)) = m := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.2]
      · exact List.length_take_of_le hm
      · intro x hx
        obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
        have him : i < m := by have := List.length_take_le m s; omega
        have hx' : x = s[i]'(him.trans_le hm) := by rw [← hix]; exact List.getElem_take
        exact decide_eq_true (hx' ▸ hle i him)
    calc m = (s.take m).countP (fun x ↦ decide (x ≤ p)) := htm.symm
      _ ≤ (s.take m ++ s.drop m).countP (fun x ↦ decide (x ≤ p)) := by
          rw [List.countP_append]; omega
      _ = s.countP (fun x ↦ decide (x ≤ p)) := by rw [← hs_eq]
  have hcount_drop : ∀ m (hm : m ≤ s.length),
      (∀ i (hi : m ≤ i) (hi2 : i < s.length), p ≤ s[i]'hi2) →
      s.length - m ≤ s.countP (fun x ↦ decide (p ≤ x)) := fun m hm hge ↦ by
    have hs_eq : s = s.take m ++ s.drop m := (List.take_append_drop m s).symm
    have hdm : (s.drop m).countP (fun x ↦ decide (p ≤ x)) = s.length - m := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.2]
      · exact List.length_drop
      · intro x hx
        obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
        have him : m + i < s.length := by have := List.length_drop (i := m) (l := s); omega
        have hx' : x = s[m + i]'him := by rw [← hix]; exact List.getElem_drop
        exact decide_eq_true (hx' ▸ hge (m + i) (by omega) him)
    calc s.length - m = (s.drop m).countP (fun x ↦ decide (p ≤ x)) := hdm.symm
      _ ≤ (s.take m ++ s.drop m).countP (fun x ↦ decide (p ≤ x)) := by
          rw [List.countP_append]; omega
      _ = s.countP (fun x ↦ decide (p ≤ x)) := by rw [← hs_eq]
  constructor
  · refine hcount_take (k + 1) (by omega) fun i hi ↦ ?_
    rw [hget]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with rfl | hlt
    · exact le_rfl
    · have his : i < s.length := by omega
      exact hpw_get i k his hks hlt
  · rw [← hlen]
    refine hcount_drop k (by omega) fun i hi1 hi2 ↦ ?_
    rw [hget]
    rcases eq_or_lt_of_le hi1 with rfl | hlt
    · exact le_rfl
    · exact hpw_get k i hks hi2 hlt

private lemma opPartition_filter_lengths (p : ℝ) (xs : List ℝ) :
    let (lt, eq, gt) := (opPartition p xs).val
    lt.Perm (xs.filter (fun x ↦ decide (x < p))) ∧
      eq.Perm (xs.filter (fun x ↦ decide (x = p))) ∧
      gt.Perm (xs.filter (fun x ↦ decide (p < x))) ∧
      lt.length + xs.countP (fun x ↦ decide (p ≤ x)) = xs.length ∧
      gt.length + xs.countP (fun x ↦ decide (x ≤ p)) = xs.length := by
  rw [opPartition_val]
  refine ⟨List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, ?_, ?_⟩
  · rw [← List.countP_eq_length_filter]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases h : x < p
      · have hn : ¬(p ≤ x) := not_le.2 h
        simp [h, hn]; omega
      · have hp : p ≤ x := le_of_not_gt h
        simp [h, hp]; omega
  · rw [← List.countP_eq_length_filter]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases h : p < x
      · have hn : ¬(x ≤ p) := not_le.2 h
        simp [h, hn]; omega
      · have hp : x ≤ p := le_of_not_gt h
        simp [h, hp]; omega

private lemma three_mul_chunkMedians_countP_le (cs : List (List ℝ))
    (hc5 : ∀ c ∈ cs, c.length = 5) (p : ℝ) :
    3 * (chunkMedians cs).val.countP (fun m ↦ decide (m ≤ p)) ≤
      (cs.map (List.countP (fun x ↦ decide (x ≤ p)))).sum ∧
    3 * (chunkMedians cs).val.countP (fun m ↦ decide (p ≤ m)) ≤
      (cs.map (List.countP (fun x ↦ decide (p ≤ x)))).sum := by
  induction cs with
  | nil => simp [chunkMedians]
  | cons c cs ih =>
    have ih' := ih (fun x hx ↦ hc5 x (by simp [hx]))
    have hc := countP_le_of_chunk (hc5 c (by simp)) p
    simp only [chunkMedians, opVal_bind_val, opVal_pure_val, List.countP_cons,
      List.map_cons, List.sum_cons]
    split_ifs
    · have := hc.1 ‹_›; have := hc.2 ‹_›; omega
    · have := hc.1 ‹_›; omega
    · have := hc.2 ‹_›; omega
    · omega

private lemma perm_filter_three_way (xs : List ℝ) (p : ℝ) :
    (xs.filter (fun x ↦ decide (x < p)) ++
      xs.filter (fun x ↦ decide (x = p)) ++
      xs.filter (fun x ↦ decide (p < x))).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · have hne : ¬(x = p) := hlt.ne
      have hngt : ¬(p < x) := not_lt.2 hlt.le
      simp only [hlt, decide_true, hne, decide_false, hngt, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons x
    · have hnlt : ¬(x < x) := lt_irrefl x
      simp only [hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      have hm := List.perm_middle (l₁ := xs.filter (fun y ↦ decide (y < x)))
        (l₂ := xs.filter (fun y ↦ decide (y = x)) ++ xs.filter (fun y ↦ decide (x < y))) (a := x)
      have hm' : (xs.filter (fun y ↦ decide (y < x)) ++
          (x :: xs.filter (fun y ↦ decide (y = x))) ++
          xs.filter (fun y ↦ decide (x < y))).Perm
          (x :: (xs.filter (fun y ↦ decide (y < x)) ++
            xs.filter (fun y ↦ decide (y = x)) ++ xs.filter (fun y ↦ decide (x < y)))) := by
        simp [List.append_assoc]
      exact hm'.trans (ih.cons x)
    · have hnlt : ¬(x < p) := not_lt.2 hgt.le
      have hne : ¬(x = p) := hgt.ne'
      simp only [hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, hne, hgt, decide_true]
      have hm := List.perm_middle (l₁ := xs.filter (fun y ↦ decide (y < p)) ++
        xs.filter (fun y ↦ decide (y = p))) (l₂ := xs.filter (fun y ↦ decide (p < y))) (a := x)
      have hm' : (xs.filter (fun y ↦ decide (y < p)) ++
          xs.filter (fun y ↦ decide (y = p)) ++
          (x :: xs.filter (fun y ↦ decide (p < y)))).Perm
          (x :: (xs.filter (fun y ↦ decide (y < p)) ++
            xs.filter (fun y ↦ decide (y = p)) ++ xs.filter (fun y ↦ decide (p < y)))) := by
        simpa [List.append_assoc] using hm
      exact hm'.trans (ih.cons x)

private lemma mem_chunkMedians_of_chunks5 {xs : List ℝ} {p : ℝ}
    (hp : p ∈ (chunkMedians (chunks5 xs)).val) : p ∈ xs := by
  obtain ⟨c, hc, hpc⟩ := mem_chunkMedians (fun _ hc' ↦ mem_chunks5_length hc') hp
  exact mem_chunks5_mem hc hpc

private lemma getD_eq_getElem (l : List ℝ) (k : ℕ) (hk : k < l.length) : l.getD k 0 = l[k] := by
  induction l generalizing k with
  | nil => cases hk
  | cons _ t ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.1 hk)

/-- Correctness, median-of-medians split ratio, and linear comparison complexity
(`cmps ≤ 200 * n`) of `momSelect`. -/
theorem momSelect_spec :
    ∀ (n : ℕ) (xs : List ℝ) (k : ℕ), xs.length = n →
      (k < n → (momSelect k xs).val = (opInsertSort xs).val.getD k 0) ∧
      (k < n → (momSelect k xs).val ∈ xs) ∧
      (momSelect k xs).cost.adds = 0 ∧
      (momSelect k xs).cost.muls = 0 ∧
      (momSelect k xs).cost.divs = 0 ∧
      (momSelect k xs).cost.cmps ≤ 200 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs k hlen
    subst hlen
    by_cases h50 : xs.length < 50
    · rw [momSelect.eq_def]
      simp only [h50, ↓reduceDIte, opVal_bind_val, opVal_pure_val, opVal_bind_cost,
        opVal_pure_cost]
      have hcost := cost_opInsertSort xs
      refine ⟨fun _ ↦ by simp, fun hk ↦ ?_, hcost.1, hcost.2.1, hcost.2.2.1, ?_⟩
      · have hlen' : (opInsertSort xs).val.length = xs.length := length_opInsertSort xs
        have hk' : k < (opInsertSort xs).val.length := by omega
        exact (perm_opInsertSort xs).subset (by simp [List.getD, hk'])
      · have hsq : xs.length * xs.length ≤ 200 * xs.length := by nlinarith
        exact hcost.2.2.2.trans hsq
    · have h50' : 50 ≤ xs.length := Nat.le_of_not_lt h50
      set cs := chunks5 xs
      set ms := (chunkMedians cs).val
      have hc5 : ∀ c ∈ cs, c.length = 5 := fun _ hc ↦ mem_chunks5_length hc
      have hms_len : ms.length = xs.length / 5 :=
        (length_chunkMedians cs).trans (length_chunks5 xs)
      have hms_lt : ms.length < xs.length := by omega
      have hms_mid : ms.length / 2 < ms.length := by omega
      have ih_ms := ih ms.length hms_lt ms (ms.length / 2) rfl
      set p := (momSelect (ms.length / 2) ms).val
      have hp_eq : p = (opInsertSort ms).val.getD (ms.length / 2) 0 := ih_ms.1 hms_mid
      have hp_mem_ms : p ∈ ms := ih_ms.2.1 hms_mid
      have hp_mem_xs : p ∈ xs := mem_chunkMedians_of_chunks5 hp_mem_ms
      set part := (opPartition p xs).val
      set lt := part.1
      set eq := part.2.1
      set gt := part.2.2
      have hpart := opPartition_filter_lengths p xs
      change lt.Perm (xs.filter (fun x ↦ decide (x < p))) ∧
        eq.Perm (xs.filter (fun x ↦ decide (x = p))) ∧
        gt.Perm (xs.filter (fun x ↦ decide (p < x))) ∧
        lt.length + xs.countP (fun x ↦ decide (p ≤ x)) = xs.length ∧
        gt.length + xs.countP (fun x ↦ decide (x ≤ p)) = xs.length at hpart
      obtain ⟨hplt, hpeq, hpgt, hlt_cnt, hgt_cnt⟩ := hpart
      have hm_cnt := countP_le_sorted_getD ms hms_mid
      rw [← hp_eq] at hm_cnt
      have hc_cnt := three_mul_chunkMedians_countP_le cs hc5 p
      change 3 * ms.countP (fun m ↦ decide (m ≤ p)) ≤
          (cs.map (List.countP (fun x ↦ decide (x ≤ p)))).sum ∧
        3 * ms.countP (fun m ↦ decide (p ≤ m)) ≤
          (cs.map (List.countP (fun x ↦ decide (p ≤ x)))).sum at hc_cnt
      have hcs_le : (cs.map (List.countP (fun x ↦ decide (x ≤ p)))).sum ≤
          xs.countP (fun x ↦ decide (x ≤ p)) := chunks5_countP_le (fun x ↦ decide (x ≤ p)) xs
      have hcs_ge : (cs.map (List.countP (fun x ↦ decide (p ≤ x)))).sum ≤
          xs.countP (fun x ↦ decide (p ≤ x)) := chunks5_countP_le (fun x ↦ decide (p ≤ x)) xs
      have hcnt_le : 3 * (ms.length / 2 + 1) ≤ xs.countP (fun x ↦ decide (x ≤ p)) := by
        have h1 := hm_cnt.1; have h2 := hc_cnt.1; omega
      have hcnt_ge : 3 * (ms.length - ms.length / 2) ≤ xs.countP (fun x ↦ decide (p ≤ x)) := by
        have h1 := hm_cnt.2; have h2 := hc_cnt.2; omega
      have heq_pos : 1 ≤ eq.length := by
        rw [hpeq.length_eq, ← List.countP_eq_length_filter]
        exact List.countP_pos_iff.2 ⟨p, hp_mem_xs, by simp⟩
      have hsum_len : lt.length + eq.length + gt.length = xs.length := by
        have hp3 := perm_filter_three_way xs p
        have hperm_all : (lt ++ eq ++ gt).Perm xs :=
          ((hplt.append hpeq).append hpgt).trans hp3
        simpa [List.length_append, add_assoc] using hperm_all.length_eq
      have hlt_lt : lt.length < xs.length := by omega
      have hgt_lt : gt.length < xs.length := by omega
      have hcs_cost := cost_chunkMedians cs hc5
      have hpart_cost := cost_opPartition p xs
      have hms_cost := ih_ms.2.2
      have hk_perm : (k < xs.length → (momSelect k xs).val = (opInsertSort xs).val.getD k 0) ∧
          (k < xs.length → (momSelect k xs).val ∈ xs) := by
        have hlt' : (opInsertSort lt).val.Perm lt := perm_opInsertSort lt
        have heq' : (opInsertSort eq).val.Perm eq := perm_opInsertSort eq
        have hgt' : (opInsertSort gt).val.Perm gt := perm_opInsertSort gt
        have hs'_perm : ((opInsertSort lt).val ++ (opInsertSort eq).val ++
            (opInsertSort gt).val).Perm xs :=
          ((hlt'.append heq').append hgt').trans (((hplt.append hpeq).append hpgt).trans
            (perm_filter_three_way xs p))
        have hlt_val : ∀ x ∈ (opInsertSort lt).val, x < p := fun x hx ↦ by
          have := (hplt.subset (hlt'.subset hx))
          exact of_decide_eq_true (List.mem_filter.1 this).2
        have heq_val : ∀ x ∈ (opInsertSort eq).val, x = p := fun x hx ↦ by
          have := (hpeq.subset (heq'.subset hx))
          exact of_decide_eq_true (List.mem_filter.1 this).2
        have hgt_val : ∀ x ∈ (opInsertSort gt).val, p < x := fun x hx ↦ by
          have := (hpgt.subset (hgt'.subset hx))
          exact of_decide_eq_true (List.mem_filter.1 this).2
        have hs'_pw : ((opInsertSort lt).val ++ (opInsertSort eq).val ++
            (opInsertSort gt).val).Pairwise (· ≤ ·) := by
          refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨pairwise_opInsertSort lt,
            pairwise_opInsertSort eq, fun x hx y hy ↦ (hlt_val x hx).le.trans (heq_val y hy).ge⟩,
            pairwise_opInsertSort gt, fun x hx y hy ↦ ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact ((hlt_val x hx).trans (hgt_val y hy)).le
          · exact (heq_val x hx) ▸ (hgt_val y hy).le
        have hs_eq : (opInsertSort xs).val =
            (opInsertSort lt).val ++ (opInsertSort eq).val ++ (opInsertSort gt).val :=
          (eq_of_perm_opInsertSort hs'_perm hs'_pw).symm
        have hlen_lt' : (opInsertSort lt).val.length = lt.length := length_opInsertSort lt
        have hlen_eq' : (opInsertSort eq).val.length = eq.length := length_opInsertSort eq
        have hlen_gt' : (opInsertSort gt).val.length = gt.length := length_opInsertSort gt
        rw [momSelect.eq_def]
        simp only [h50, ↓reduceDIte, opVal_bind_val]
        change (k < xs.length → (if hlt : k < lt.length then
            if hlt_len : lt.length < xs.length then momSelect k lt else pure p
          else if heq : k < lt.length + eq.length then pure p
          else if hgt_len : gt.length < xs.length then
            momSelect (k - lt.length - eq.length) gt else pure p).val = _) ∧
          (k < xs.length → (if hlt : k < lt.length then
            if hlt_len : lt.length < xs.length then momSelect k lt else pure p
          else if heq : k < lt.length + eq.length then pure p
          else if hgt_len : gt.length < xs.length then
            momSelect (k - lt.length - eq.length) gt else pure p).val ∈ xs)
        constructor <;> intro hk
        · by_cases hlt : k < lt.length
          · simp only [hlt, ↓reduceDIte, hlt_lt]
            have ih_lt := ih lt.length hlt_lt lt k rfl
            rw [ih_lt.1 hlt, hs_eq]
            have hkl : k < (opInsertSort lt).val.length := hlen_lt' ▸ hlt
            have hk12 : k < ((opInsertSort lt).val ++ (opInsertSort eq).val).length := by
              simp [hlen_lt', hlen_eq']; omega
            have hk_all : k < ((opInsertSort lt).val ++ (opInsertSort eq).val ++
                (opInsertSort gt).val).length := by
              simp [hlen_lt', hlen_eq', hlen_gt']; omega
            rw [getD_eq_getElem _ _ hkl, getD_eq_getElem _ _ hk_all,
              List.getElem_append_left hk12, List.getElem_append_left hkl]
          · by_cases heq : k < lt.length + eq.length
            · simp only [hlt, ↓reduceDIte, heq]
              have hk' : k - (opInsertSort lt).val.length < (opInsertSort eq).val.length := by
                rw [hlen_lt', hlen_eq']; omega
              have hmem : ((opInsertSort lt).val ++ (opInsertSort eq).val ++
                  (opInsertSort gt).val)[k]'(by
                    simp [hlen_lt', hlen_eq', hlen_gt']; omega) = p := by
                rw [List.getElem_append_left (by simp [hlen_lt', hlen_eq']; omega),
                  List.getElem_append_right (by omega)]
                exact heq_val _ (List.getElem_mem hk')
              rw [hs_eq]
              have hlen_all : k < ((opInsertSort lt).val ++ (opInsertSort eq).val ++
                  (opInsertSort gt).val).length := by
                simp [hlen_lt', hlen_eq', hlen_gt']; omega
              rw [getD_eq_getElem _ _ hlen_all, hmem]; rfl
            · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
              have hgt_k : k - lt.length - eq.length < gt.length := by omega
              have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
              rw [ih_gt.1 hgt_k, hs_eq]
              have hk1 : ¬(k < ((opInsertSort lt).val ++ (opInsertSort eq).val).length) := by
                simp [hlen_lt', hlen_eq']; omega
              have hk_sum : k < ((opInsertSort lt).val ++ (opInsertSort eq).val ++
                  (opInsertSort gt).val).length := by
                simp [hlen_lt', hlen_eq', hlen_gt']; omega
              have hget_gt : ((opInsertSort lt).val ++ (opInsertSort eq).val ++
                  (opInsertSort gt).val)[k]'hk_sum =
                  (opInsertSort gt).val[k - lt.length - eq.length]'(by omega) := by
                rw [List.getElem_append_right (by simpa [hlen_lt', hlen_eq'] using hk1)]
                simp [hlen_lt', hlen_eq', Nat.sub_sub]
              rw [getD_eq_getElem _ _ (hlen_gt' ▸ hgt_k), getD_eq_getElem _ _ hk_sum, hget_gt]
        · by_cases hlt : k < lt.length
          · simp only [hlt, ↓reduceDIte, hlt_lt]
            have ih_lt := ih lt.length hlt_lt lt k rfl
            exact (List.mem_filter.1 (hplt.subset (ih_lt.2.1 hlt))).1
          · by_cases heq : k < lt.length + eq.length
            · simp only [hlt, ↓reduceDIte, heq]
              exact hp_mem_xs
            · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
              have hgt_k : k - lt.length - eq.length < gt.length := by omega
              have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
              exact (List.mem_filter.1 (hpgt.subset (ih_gt.2.1 hgt_k))).1
      refine ⟨hk_perm.1, hk_perm.2, ?_, ?_, ?_, ?_⟩
      · rw [momSelect.eq_def]
        simp only [h50, ↓reduceDIte, opVal_bind_cost, opCounts_add_adds]
        change (chunkMedians cs).cost.adds + ((momSelect (ms.length / 2) ms).cost.adds +
            ((opPartition p xs).cost.adds +
            (if hlt : k < lt.length then
              if hlt_len : lt.length < xs.length then momSelect k lt else pure p
            else if heq : k < lt.length + eq.length then pure p
            else if hgt_len : gt.length < xs.length then
              momSelect (k - lt.length - eq.length) gt
            else pure p).cost.adds)) = 0
        by_cases hlt : k < lt.length
        · simp only [hlt, ↓reduceDIte, hlt_lt]
          have ih_lt := ih lt.length hlt_lt lt k rfl
          rw [hcs_cost.1, hms_cost.1, hpart_cost.1, ih_lt.2.2.1]
        · by_cases heq : k < lt.length + eq.length
          · simp [hlt, heq, hcs_cost.1, hms_cost.1, hpart_cost.1]
          · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
            have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
            rw [hcs_cost.1, hms_cost.1, hpart_cost.1, ih_gt.2.2.1]
      · rw [momSelect.eq_def]
        simp only [h50, ↓reduceDIte, opVal_bind_cost, opCounts_add_muls]
        change (chunkMedians cs).cost.muls + ((momSelect (ms.length / 2) ms).cost.muls +
            ((opPartition p xs).cost.muls +
            (if hlt : k < lt.length then
              if hlt_len : lt.length < xs.length then momSelect k lt else pure p
            else if heq : k < lt.length + eq.length then pure p
            else if hgt_len : gt.length < xs.length then
              momSelect (k - lt.length - eq.length) gt
            else pure p).cost.muls)) = 0
        by_cases hlt : k < lt.length
        · simp only [hlt, ↓reduceDIte, hlt_lt]
          have ih_lt := ih lt.length hlt_lt lt k rfl
          rw [hcs_cost.2.1, hms_cost.2.1, hpart_cost.2.1, ih_lt.2.2.2.1]
        · by_cases heq : k < lt.length + eq.length
          · simp [hlt, heq, hcs_cost.2.1, hms_cost.2.1, hpart_cost.2.1]
          · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
            have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
            rw [hcs_cost.2.1, hms_cost.2.1, hpart_cost.2.1, ih_gt.2.2.2.1]
      · rw [momSelect.eq_def]
        simp only [h50, ↓reduceDIte, opVal_bind_cost, opCounts_add_divs]
        change (chunkMedians cs).cost.divs + ((momSelect (ms.length / 2) ms).cost.divs +
            ((opPartition p xs).cost.divs +
            (if hlt : k < lt.length then
              if hlt_len : lt.length < xs.length then momSelect k lt else pure p
            else if heq : k < lt.length + eq.length then pure p
            else if hgt_len : gt.length < xs.length then
              momSelect (k - lt.length - eq.length) gt
            else pure p).cost.divs)) = 0
        by_cases hlt : k < lt.length
        · simp only [hlt, ↓reduceDIte, hlt_lt]
          have ih_lt := ih lt.length hlt_lt lt k rfl
          rw [hcs_cost.2.2.1, hms_cost.2.2.1, hpart_cost.2.2.1, ih_lt.2.2.2.2.1]
        · by_cases heq : k < lt.length + eq.length
          · simp [hlt, heq, hcs_cost.2.2.1, hms_cost.2.2.1, hpart_cost.2.2.1]
          · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
            have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
            rw [hcs_cost.2.2.1, hms_cost.2.2.1, hpart_cost.2.2.1, ih_gt.2.2.2.2.1]
      · rw [momSelect.eq_def]
        simp only [h50, ↓reduceDIte, opVal_bind_cost, opCounts_add_cmps]
        change (chunkMedians cs).cost.cmps + ((momSelect (ms.length / 2) ms).cost.cmps +
            ((opPartition p xs).cost.cmps +
            (if hlt : k < lt.length then
              if hlt_len : lt.length < xs.length then momSelect k lt else pure p
            else if heq : k < lt.length + eq.length then pure p
            else if hgt_len : gt.length < xs.length then
              momSelect (k - lt.length - eq.length) gt
            else pure p).cost.cmps)) ≤ 200 * xs.length
        have hcs_len : cs.length = xs.length / 5 := length_chunks5 xs
        have hbase : (chunkMedians cs).cost.cmps + (momSelect (ms.length / 2) ms).cost.cmps +
            (opPartition p xs).cost.cmps ≤
            25 * (xs.length / 5) + 200 * ms.length + 2 * xs.length := by omega
        by_cases hlt : k < lt.length
        · simp only [hlt, ↓reduceDIte, hlt_lt]
          have ih_lt := ih lt.length hlt_lt lt k rfl
          have hcmps_lt := ih_lt.2.2.2.2.2
          omega
        · by_cases heq : k < lt.length + eq.length
          · simp only [hlt, ↓reduceDIte, heq]
            have hpure_cmps : (pure p : OpVal ℝ).cost.cmps = 0 := rfl
            omega
          · simp only [hlt, ↓reduceDIte, heq, hgt_lt]
            have ih_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
            have hcmps_gt := ih_gt.2.2.2.2.2
            omega

private lemma opPartition_median_lengths {xs : List ℝ} (hxs : xs ≠ []) :
    let p := (momSelect (xs.length / 2) xs).val
    let (lt, eq, gt) := (opPartition p xs).val
    p ∈ xs ∧ 1 ≤ eq.length ∧ lt.length ≤ xs.length / 2 ∧ gt.length ≤ xs.length / 2 := by
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hxs
  have hk : xs.length / 2 < xs.length := by omega
  have hspec := momSelect_spec xs.length xs (xs.length / 2) rfl
  set p := (momSelect (xs.length / 2) xs).val
  have hp_eq : p = (opInsertSort xs).val.getD (xs.length / 2) 0 := hspec.1 hk
  have hp_mem : p ∈ xs := hspec.2.1 hk
  obtain ⟨_, hpeq, _, hlt_cnt, hgt_cnt⟩ := opPartition_filter_lengths p xs
  have hcnt := countP_le_sorted_getD xs hk
  rw [← hp_eq] at hcnt
  have heq_pos : 1 ≤ (opPartition p xs).val.2.1.length := by
    rw [hpeq.length_eq, ← List.countP_eq_length_filter]
    exact List.countP_pos_iff.2 ⟨p, hp_mem, by simp⟩
  refine ⟨hp_mem, heq_pos, by omega, by omega⟩

/-- Recursive median-of-medians breakpoint search accumulating active elements strictly below the
current candidate pivot. When `T ≥ 0` and `rem ≠ []`, returns `orderStatRoot xs T` in
`O(rem.length)` elementary operations and at most `1` division. -/
def fastBreakpointRec (T : ℝ) (accCnt : ℕ) (accSum : ℝ) (rem : List ℝ) : OpVal ℝ :=
  if _hrem : rem = [] then
    if _hcnt : accCnt = 0 then pure 0
    else do
      let num ← opAdd T accSum
      let r ← opDiv num (accCnt : ℝ)
      opNeg r
  else do
    let p ← momSelect (rem.length / 2) rem
    let (lt, eq, gt) ← opPartition p rem
    let ltSum ← opListSum lt
    let eqSum ← opListSum eq
    let cntL := accCnt + lt.length
    let sumL ← opAdd accSum ltSum
    let prod ← opMul (cntL : ℝ) p
    let hval ← opSub prod sumL
    if ← opLe hval T then
      let accCnt' := cntL + eq.length
      let accSum' ← opAdd sumL eqSum
      if _hgt : gt.length < rem.length then
        fastBreakpointRec T accCnt' accSum' gt
      else do
        let num ← opAdd T accSum'
        let r ← opDiv num (accCnt' : ℝ)
        opNeg r
    else
      if _hlt : lt.length < rem.length then
        fastBreakpointRec T accCnt accSum lt
      else
        if _hcnt : accCnt = 0 then pure 0
        else do
          let num ← opAdd T accSum
          let r ← opDiv num (accCnt : ℝ)
          opNeg r
termination_by rem.length

/-- Linear-time counted breakpoint root solver matching `orderStatRoot` for Equation (6). -/
def fastOrderStatRoot (xs : List ℝ) (T : ℝ) : OpVal ℝ :=
  if xs = [] then pure 0 else fastBreakpointRec T 0 0 xs

private def BreakpointInv (xs : List ℝ) (T : ℝ) (accCnt : ℕ) (accSum : ℝ)
    (rem : List ℝ) : Prop :=
  let tStar := -orderStatRoot xs T
  ∃ L U : List ℝ,
    xs.Perm (L ++ rem ++ U) ∧
    L.length = accCnt ∧
    L.sum = accSum ∧
    (∀ y ∈ L, ∀ x ∈ rem, y < x) ∧
    (∀ x ∈ rem, ∀ u ∈ U, x < u) ∧
    (∀ y ∈ L, y ≤ tStar) ∧
    (∀ u ∈ U, tStar < u)

private lemma hingeSum_eq_acc_of_inv {xs : List ℝ} {T accSum p : ℝ} {accCnt : ℕ}
    {rem : List ℝ} (hinv : BreakpointInv xs T accCnt accSum rem) (hp_mem : p ∈ rem) :
    hingeSum xs p =
      ((accCnt + (opPartition p rem).val.1.length : ℕ) : ℝ) * p -
        (accSum + (opPartition p rem).val.1.sum) := by
  obtain ⟨L, U, hperm, hLlen, hLsum, hLrem, hremU, _, _⟩ := hinv
  obtain ⟨hplt, hpeq, hpgt, _, _⟩ := opPartition_filter_lengths p rem
  set lt := (opPartition p rem).val.1
  set eq := (opPartition p rem).val.2.1
  set gt := (opPartition p rem).val.2.2
  have hperm_rem : rem.Perm (lt ++ eq ++ gt) :=
    ((hplt.append hpeq).append hpgt).trans (perm_filter_three_way rem p) |>.symm
  have hperm_xs : xs.Perm (L ++ lt ++ eq ++ gt ++ U) :=
    hperm.trans (by
      simpa [List.append_assoc] using
        (List.Perm.refl L).append (hperm_rem.append (List.Perm.refl U)))
  have hhinge := hingeSum_perm hperm_xs p
  have hsum_map : ∀ (l : List ℝ) (_h : ∀ z ∈ l, z ≤ p),
      (l.map fun z ↦ max 0 (p - z)).sum = (l.length : ℝ) * p - l.sum := fun l h ↦ by
    clear * - h
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hz := h z (by simp)
      rw [max_eq_right (sub_nonneg.2 hz), ih fun w hw ↦ h w (by simp [hw])]
      ring
  have hsum_zero : ∀ (l : List ℝ) (_h : ∀ z ∈ l, p ≤ z),
      (l.map fun z ↦ max 0 (p - z)).sum = 0 := fun l h ↦ by
    clear * - h
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hz := h z (by simp)
      rw [max_eq_left (sub_nonpos.2 hz), ih fun w hw ↦ h w (by simp [hw]), zero_add]
  have hL_le : ∀ z ∈ L, z ≤ p := fun z hz ↦ (hLrem z hz p hp_mem).le
  have hlt_le : ∀ z ∈ lt, z ≤ p := fun z hz ↦
    (of_decide_eq_true (List.mem_filter.1 (hplt.subset hz)).2).le
  have heq_ge : ∀ z ∈ eq, p ≤ z := fun z hz ↦
    (of_decide_eq_true (List.mem_filter.1 (hpeq.subset hz)).2).ge
  have hgt_ge : ∀ z ∈ gt, p ≤ z := fun z hz ↦
    (of_decide_eq_true (List.mem_filter.1 (hpgt.subset hz)).2).le
  have hU_ge : ∀ z ∈ U, p ≤ z := fun z hz ↦ (hremU p hp_mem z hz).le
  unfold hingeSum at hhinge ⊢
  simp only [List.map_append, List.sum_append] at hhinge
  rw [hsum_map L hL_le, hsum_map lt hlt_le, hsum_zero eq heq_ge, hsum_zero gt hgt_ge,
    hsum_zero U hU_ge, hLlen, hLsum] at hhinge
  rw [hhinge, Nat.cast_add]
  ring

private lemma root_eq_div_of_empty {xs : List ℝ} {T accSum : ℝ} {accCnt : ℕ}
    (hxs : xs ≠ []) (hT : 0 ≤ T) (hcnt : accCnt ≠ 0)
    (hinv : BreakpointInv xs T accCnt accSum []) :
    -((T + accSum) / (accCnt : ℝ)) = orderStatRoot xs T := by
  obtain ⟨L, U, hperm, hLlen, hLsum, _, _, hLt, hUt⟩ := hinv
  have hhs := hingeSum_orderStatRoot xs hxs hT
  rw [hingeSum_perm hperm] at hhs
  have hsumL : (L.map fun z ↦ max 0 (-orderStatRoot xs T - z)).sum =
      (L.length : ℝ) * (-orderStatRoot xs T) - L.sum := by
    clear * - hLt
    induction L with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hz := hLt z (by simp)
      rw [max_eq_right (sub_nonneg.2 hz), ih fun w hw ↦ hLt w (by simp [hw])]
      ring
  have hsumU : (U.map fun z ↦ max 0 (-orderStatRoot xs T - z)).sum = 0 := by
    clear * - hUt
    induction U with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hz := (hUt z (by simp)).le
      rw [max_eq_left (sub_nonpos.2 hz), ih fun w hw ↦ hUt w (by simp [hw]), zero_add]
  unfold hingeSum at hhs
  simp only [List.append_nil, List.map_append, List.sum_append, hsumL, hsumU, hLlen, hLsum,
    add_zero] at hhs
  have hpos : (0 : ℝ) < accCnt := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcnt)
  field_simp [hpos.ne']
  linarith

private lemma fastBreakpointRec_spec (xs : List ℝ) {T : ℝ} (hxs : xs ≠ []) (hT : 0 ≤ T) :
    ∀ (m : ℕ) (rem : List ℝ) (accCnt : ℕ) (accSum : ℝ),
      rem.length = m → BreakpointInv xs T accCnt accSum rem →
      (rem = [] → accCnt ≠ 0) →
      (fastBreakpointRec T accCnt accSum rem).val = orderStatRoot xs T ∧
      (fastBreakpointRec T accCnt accSum rem).cost.adds ≤ 6 * m + 3 ∧
      (fastBreakpointRec T accCnt accSum rem).cost.muls ≤ 2 * m + 1 ∧
      (fastBreakpointRec T accCnt accSum rem).cost.cmps ≤ 410 * m + 2 ∧
      (fastBreakpointRec T accCnt accSum rem).cost.divs ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rem accCnt accSum hlen hinv hne0
    subst hlen
    by_cases hrem : rem = []
    · have hcnt : accCnt ≠ 0 := hne0 hrem
      subst hrem
      rw [fastBreakpointRec.eq_def]
      simp only [↓reduceDIte, hcnt, opVal_bind_val, opVal_bind_cost, opAdd, opDiv, opNeg]
      refine ⟨root_eq_div_of_empty hxs hT hcnt hinv, ?_, ?_, ?_, ?_⟩ <;> simp
    · have hmed := opPartition_median_lengths hrem
      set p := (momSelect (rem.length / 2) rem).val
      set part := (opPartition p rem).val
      set lt := part.1
      set eq := part.2.1
      set gt := part.2.2
      change p ∈ rem ∧ 1 ≤ eq.length ∧ lt.length ≤ rem.length / 2 ∧
        gt.length ≤ rem.length / 2 at hmed
      obtain ⟨hp_mem, heq_pos, hlt_half, hgt_half⟩ := hmed
      have hrem_pos : 0 < rem.length := List.length_pos_of_ne_nil hrem
      have hp_lt_sum : lt.length + eq.length + gt.length = rem.length := by
        obtain ⟨hplt, hpeq, hpgt, _, _⟩ := opPartition_filter_lengths p rem
        have hperm := ((hplt.append hpeq).append hpgt).trans (perm_filter_three_way rem p)
        simpa [lt, eq, gt, part, List.length_append, add_assoc] using hperm.length_eq
      have hlt_lt : lt.length < rem.length := by omega
      have hgt_lt : gt.length < rem.length := by omega
      have hhinge := hingeSum_eq_acc_of_inv hinv hp_mem
      change hingeSum xs p = ((accCnt + lt.length : ℕ) : ℝ) * p - (accSum + lt.sum) at hhinge
      have hcost_mom := (momSelect_spec rem.length rem (rem.length / 2) rfl).2.2
      have hcost_part := cost_opPartition p rem
      have hcost_lts := opListSum_cost lt
      have hcost_eqs := opListSum_cost eq
      have hval_lts : (opListSum lt).val = lt.sum := opListSum_val lt
      have hval_eqs : (opListSum eq).val = eq.sum := opListSum_val eq
      obtain ⟨L, U, hperm, hLlen, hLsum, hLrem, hremU, hLt, hUt⟩ := hinv
      obtain ⟨hplt, hpeq, hpgt, _, _⟩ := opPartition_filter_lengths p rem
      have hperm_rem : rem.Perm (lt ++ eq ++ gt) :=
        ((hplt.append hpeq).append hpgt).trans (perm_filter_three_way rem p) |>.symm
      set hval : ℝ := ((accCnt + lt.length : ℕ) : ℝ) * p - (accSum + lt.sum)
      rw [fastBreakpointRec.eq_def]
      simp only [hrem, ↓reduceDIte, opVal_bind_val, opVal_bind_cost, opAdd, opMul, opSub, opLe]
      have hcond : decide (((accCnt + (opPartition p rem).val.1.length : ℕ) : ℝ) * p -
          (accSum + (opListSum (opPartition p rem).val.1).val) ≤ T) = decide (hval ≤ T) := by
        rw [show (opPartition p rem).val.1 = lt from rfl, hval_lts]
      rw [hcond]
      by_cases hh : hval ≤ T
      · have hp_le_tStar : p ≤ -orderStatRoot xs T := by
          by_contra hlt_t
          push Not at hlt_t
          have hhs := hingeSum_orderStatRoot xs hxs hT
          rcases eq_or_lt_of_le hT with rfl | hTpos
          · have hmin := orderStatRoot_zero_eq xs hxs
            set t0 := -orderStatRoot xs 0
            have ht0_eq : t0 = (opInsertSort xs).val.getD 0 0 := by linarith
            have h0lt : 0 < (opInsertSort xs).val.length := by
              rw [length_opInsertSort]; exact List.length_pos_of_ne_nil hxs
            have hget0 : (opInsertSort xs).val.getD 0 0 = (opInsertSort xs).val[0]'h0lt := by
              simp [List.getD, h0lt]
            have ht0_get : t0 = (opInsertSort xs).val[0]'h0lt := ht0_eq.trans hget0
            have ht0_mem : t0 ∈ xs :=
              (perm_opInsertSort xs).subset (ht0_get ▸ List.getElem_mem h0lt)
            have hle_sum : max 0 (p - t0) ≤ hingeSum xs p := single_le_hingeSum ht0_mem p
            have hlt_sub : 0 < p - t0 := sub_pos.2 hlt_t
            have hle_max : p - t0 ≤ max 0 (p - t0) := le_max_right _ _
            linarith
          · have hstrict := hingeSum_strictMono_of_pos xs (hhs.symm ▸ hTpos) hlt_t
            linarith
        have hinv_gt : BreakpointInv xs T (accCnt + lt.length + eq.length)
            (accSum + lt.sum + eq.sum) gt := by
          refine ⟨L ++ lt ++ eq, U, ?_, ?_, ?_, ?_, ?_, ?_, hUt⟩
          · refine hperm.trans ?_
            have := (List.Perm.refl L).append (hperm_rem.append (List.Perm.refl U))
            simpa [List.append_assoc] using this
          · simp only [List.length_append, hLlen, add_assoc]
          · simp [List.sum_append, hLsum, add_assoc]
          · intro y hy x hx
            have hxp : p < x := of_decide_eq_true (List.mem_filter.1 (hpgt.subset hx)).2
            rcases List.mem_append.1 hy with hy1 | hy_eq
            · rcases List.mem_append.1 hy1 with hyL | hy_lt
              · exact (hLrem y hyL p hp_mem).trans hxp
              · exact (of_decide_eq_true (List.mem_filter.1 (hplt.subset hy_lt)).2).trans hxp
            · have hyp : y = p := of_decide_eq_true (List.mem_filter.1 (hpeq.subset hy_eq)).2
              exact hyp ▸ hxp
          · intro x hx u hu
            exact hremU x (hperm_rem.symm.subset (List.mem_append_right (lt ++ eq) hx)) u hu
          · intro y hy
            rcases List.mem_append.1 hy with hy1 | hy_eq
            · rcases List.mem_append.1 hy1 with hyL | hy_lt
              · exact hLt y hyL
              · exact (of_decide_eq_true (List.mem_filter.1 (hplt.subset hy_lt)).2).le.trans
                  hp_le_tStar
            · exact (of_decide_eq_true (List.mem_filter.1 (hpeq.subset hy_eq)).2) ▸ hp_le_tStar
        have hgt_ne0 : gt = [] → accCnt + lt.length + eq.length ≠ 0 := fun _ ↦ by omega
        have ih_gt := ih gt.length hgt_lt gt (accCnt + lt.length + eq.length)
          (accSum + lt.sum + eq.sum) rfl hinv_gt hgt_ne0
        have hgt_lt' :
            (opPartition (momSelect (rem.length / 2) rem).val rem).val.2.2.length < rem.length :=
          hgt_lt
        simp only [decide_eq_true hh, ↓reduceIte, hgt_lt', ↓reduceDIte, opVal_bind_val,
          opVal_bind_cost]
        have heq_rec : fastBreakpointRec T (accCnt + lt.length + eq.length)
            (accSum + (opListSum lt).val + (opListSum eq).val) gt =
            fastBreakpointRec T (accCnt + lt.length + eq.length) (accSum + lt.sum + eq.sum) gt := by
          rw [hval_lts, hval_eqs]
        rw [heq_rec]
        set cTot : OpCounts := (momSelect (rem.length / 2) rem).cost + ((opPartition p rem).cost +
          ((opListSum lt).cost + ((opListSum eq).cost + ({ adds := 1 } + ({ muls := 1 } +
            ({ adds := 1 } + ({ cmps := 1 } + ({ adds := 1 } +
              (fastBreakpointRec T (accCnt + lt.length + eq.length)
                (accSum + lt.sum + eq.sum) gt).cost))))))))
        change _ ∧ cTot.adds ≤ _ ∧ cTot.muls ≤ _ ∧ cTot.cmps ≤ _ ∧ cTot.divs ≤ _
        refine ⟨ih_gt.1, ?_, ?_, ?_, ?_⟩ <;> simp only [cTot, opCounts_add_adds, opCounts_add_muls,
          opCounts_add_cmps, opCounts_add_divs, hcost_lts, hcost_eqs]
        · have h1 := ih_gt.2.1; omega
        · have h2 := ih_gt.2.2.1; omega
        · have h3 := ih_gt.2.2.2.1; omega
        · have h4 := ih_gt.2.2.2.2; omega
      · have hh' : ¬(hval ≤ T) := hh
        have hTlt : T < hval := lt_of_not_ge hh'
        have htStar_lt : -orderStatRoot xs T < p := by
          by_contra hle
          push Not at hle
          have hhs := hingeSum_orderStatRoot xs hxs hT
          have hmono := hingeSum_mono xs hle
          linarith
        have hinv_lt : BreakpointInv xs T accCnt accSum lt := by
          refine ⟨L, eq ++ gt ++ U, ?_, hLlen, hLsum, ?_, ?_, hLt, ?_⟩
          · refine hperm.trans ?_
            simpa [List.append_assoc] using
              (List.Perm.refl L).append (hperm_rem.append (List.Perm.refl U))
          · intro y hy x hx
            exact hLrem y hy x (hperm_rem.symm.subset
              (List.mem_append_left _ (List.mem_append_left _ hx)))
          · intro x hx u hu
            have hxp : x < p := of_decide_eq_true (List.mem_filter.1 (hplt.subset hx)).2
            rcases List.mem_append.1 hu with hu1 | huU
            · rcases List.mem_append.1 hu1 with hu_eq | hu_gt
              · exact hxp.trans_eq
                  (of_decide_eq_true (List.mem_filter.1 (hpeq.subset hu_eq)).2).symm
              · exact hxp.trans (of_decide_eq_true (List.mem_filter.1 (hpgt.subset hu_gt)).2)
            · exact hremU x (hperm_rem.symm.subset
                (List.mem_append_left _ (List.mem_append_left _ hx))) u huU
          · intro u hu
            rcases List.mem_append.1 hu with hu1 | huU
            · rcases List.mem_append.1 hu1 with hu_eq | hu_gt
              · exact htStar_lt.trans_eq
                  (of_decide_eq_true (List.mem_filter.1 (hpeq.subset hu_eq)).2).symm
              · exact htStar_lt.trans (of_decide_eq_true (List.mem_filter.1 (hpgt.subset hu_gt)).2)
            · exact hUt u huU
        have hlt_ne0 : lt = [] → accCnt ≠ 0 := fun hlt0 hcnt0 ↦ by
          have hLnil : L = [] := List.length_eq_zero_iff.1 (hLlen.trans hcnt0)
          have hLsum0 : accSum = 0 := by rw [← hLsum, hLnil, List.sum_nil]
          have h0 : hval = 0 := by simp [hval, hlt0, hcnt0, hLsum0]
          linarith
        have ih_lt := ih lt.length hlt_lt lt accCnt accSum rfl hinv_lt hlt_ne0
        have hlt_lt' :
            (opPartition (momSelect (rem.length / 2) rem).val rem).val.1.length < rem.length :=
          hlt_lt
        simp only [decide_eq_false hh', hlt_lt', ↓reduceDIte]
        set cTot : OpCounts := (momSelect (rem.length / 2) rem).cost + ((opPartition p rem).cost +
          ((opListSum lt).cost + ((opListSum eq).cost + ({ adds := 1 } + ({ muls := 1 } +
            ({ adds := 1 } + ({ cmps := 1 } + (fastBreakpointRec T accCnt accSum lt).cost)))))))
        change _ ∧ cTot.adds ≤ _ ∧ cTot.muls ≤ _ ∧ cTot.cmps ≤ _ ∧ cTot.divs ≤ _
        refine ⟨ih_lt.1, ?_, ?_, ?_, ?_⟩ <;> simp only [cTot, opCounts_add_adds, opCounts_add_muls,
          opCounts_add_cmps, opCounts_add_divs, hcost_lts, hcost_eqs]
        · have h1 := ih_lt.2.1; omega
        · have h2 := ih_lt.2.2.1; omega
        · have h3 := ih_lt.2.2.2.1; omega
        · have h4 := ih_lt.2.2.2.2; omega

private lemma breakpointInv_init (xs : List ℝ) (T : ℝ) : BreakpointInv xs T 0 0 xs :=
  ⟨[], [], by simp, rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- **Correctness of `fastOrderStatRoot`**: agrees identically with `orderStatRoot xs T` for all
nonempty lists `xs` and nonnegative targets `T ≥ 0`. -/
theorem fastOrderStatRoot_val_eq (xs : List ℝ) {T : ℝ} (hxs : xs ≠ []) (hT : 0 ≤ T) :
    (fastOrderStatRoot xs T).val = orderStatRoot xs T := by
  unfold fastOrderStatRoot
  simp [hxs, (fastBreakpointRec_spec xs hxs hT xs.length xs 0 0 rfl (breakpointInv_init xs T)
    (fun h ↦ absurd h hxs)).1]

/-- **Linear-time arithmetic complexity of `fastOrderStatRoot`**: at most `O(xs.length)` additions,
multiplications, and comparisons, and at most `1` division (zero built-ins). -/
theorem cost_fastOrderStatRoot (xs : List ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (fastOrderStatRoot xs T).cost.adds ≤ 6 * xs.length + 3 ∧
    (fastOrderStatRoot xs T).cost.muls ≤ 2 * xs.length + 1 ∧
    (fastOrderStatRoot xs T).cost.cmps ≤ 410 * xs.length + 2 ∧
    (fastOrderStatRoot xs T).cost.divs ≤ 1 := by
  by_cases hxs : xs = []
  · unfold fastOrderStatRoot; simp [hxs]
  · unfold fastOrderStatRoot
    simp [hxs, (fastBreakpointRec_spec xs hxs hT xs.length xs 0 0 rfl (breakpointInv_init xs T)
      (fun h ↦ absurd h hxs)).2]
end FastBreakpoint
end Papers.arxiv_2307_00321
