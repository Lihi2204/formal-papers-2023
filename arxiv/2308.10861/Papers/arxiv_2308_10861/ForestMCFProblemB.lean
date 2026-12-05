module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10861.ForestMCF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Incremental MCF Flow Restoration for Problem B (`arXiv:2308.10861`, Section 3.2)

Formalizes the `O(m + n)` flow-restoration procedures for **Problem B** (`main.tex:460-488, 537`)
when a right-hand subtree is inserted into or deleted from the forest `F_h[w]`, proves exact
feasibility and optimality under leaf insertion (`restoreInsertLeaf_isMinCost`) and leaf deletion
(`restoreDeleteLeaf_isMinCost`), and provides a compiling witness
`problemB_case2a_requires_increment` documenting the prose sign typo at `main.tex:484`.

## Main definitions

* `appendCol`, `appendWeight`, `restoreInsertLeaf`: Problem B Case 1 (leaf insertion).
* `deleteCol`, `deleteWeight`, `restoreDeleteLeaf`: Problem B Case 2 (leaf deletion, with
  corrected increment on `(i, θ)` in Case 2a).

## Main results

* `restoreInsertLeaf_isMinCost`, `restoreDeleteLeaf_isMinCost`: exact minimum-cost optimality.
* `problemB_case2a_requires_increment`: compiling witness for the `main.tex:484` prose typo.
-/

public section

namespace Papers.arxiv_2308_10861

open Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Problem B, Case 1: Leaf Insertion (`main.tex:464-475`) -/

/-- Append a new right-hand column `dNew` to cost matrix `d`. -/
@[expose] def appendCol {m n : ℕ} (d : Fin m → Fin n → ℕ) (dNew : Fin m → ℕ) :
    Fin m → Fin (n + 1) → ℕ :=
  fun i j => if h : j.1 < n then d i ⟨j.1, h⟩ else dNew i

/-- Append a new right-hand weight `wNew` to right weights `wR`. -/
@[expose] def appendWeight {n : ℕ} (wR : Fin n → ℕ) (wNew : ℕ) : Fin (n + 1) → ℕ :=
  fun j => if h : j.1 < n then wR ⟨j.1, h⟩ else wNew

theorem appendCol_apply {m n : ℕ} (d : Fin m → Fin n → ℕ) (dNew : Fin m → ℕ)
    (i : Fin m) (j : Fin (n + 1)) :
    appendCol d dNew i j = if h : j.1 < n then d i ⟨j.1, h⟩ else dNew i := rfl

theorem appendWeight_apply {n : ℕ} (wR : Fin n → ℕ) (wNew : ℕ) (j : Fin (n + 1)) :
    appendWeight wR wNew j = if h : j.1 < n then wR ⟨j.1, h⟩ else wNew := rfl

theorem appendCol_castSucc {m n : ℕ} (d : Fin m → Fin n → ℕ) (dNew : Fin m → ℕ)
    (i : Fin m) (j : Fin n) : appendCol d dNew i j.castSucc = d i j := by
  simp [appendCol, j.2]

theorem appendCol_last {m n : ℕ} (d : Fin m → Fin n → ℕ) (dNew : Fin m → ℕ)
    (i : Fin m) : appendCol d dNew i (Fin.last n) = dNew i := by
  simp [appendCol]

theorem appendWeight_castSucc {n : ℕ} (wR : Fin n → ℕ) (wNew : ℕ) (j : Fin n) :
    appendWeight wR wNew j.castSucc = wR j := by
  simp [appendWeight, j.2]

theorem appendWeight_last {n : ℕ} (wR : Fin n → ℕ) (wNew : ℕ) :
    appendWeight wR wNew (Fin.last n) = wNew := by
  simp [appendWeight]

/-- Choose the left vertex `i` with `f (.left i) .theta = 1` minimizing `dNew i` (`main.tex:472`).
-/
@[expose] def pickMinSatLeft {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (dNew : Fin m → ℕ) (hnm : n < m) : Fin m :=
  let cands := (List.finRange m).filter fun i => decide (f (.left i) .theta = 1)
  match cands with
  | [] => ⟨0, by omega⟩
  | a :: rest => rest.foldl (fun best i => if dNew i < dNew best then i else best) a

private theorem pickMinSatLeft_sat {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (dNew : Fin m → ℕ) (hnm : n < m) :
    f (.left (pickMinSatLeft f dNew hnm)) .theta = 1 := by
  have hsum := (forestFlow_theta_balance f).1
  simp only [hnm, ↓reduceIte] at hsum
  have hex : ∃ i : Fin m, f (.left i) .theta = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin m, f (.left i) .theta = 0 := Finset.sum_eq_zero fun i _ => by
      have hle := forestFlow_left_theta_le f i
      simp only [hnm, ↓reduceIte] at hle
      have := hall i; omega
    omega
  unfold pickMinSatLeft
  set cands := (List.finRange m).filter fun i => decide (f (.left i) .theta = 1)
  have hmem_all : ∀ i ∈ cands, f (.left i) .theta = 1 := fun i hi => by
    have := (List.mem_filter.mp hi).2
    simpa only [decide_eq_true_eq] using this
  cases hc : cands with
  | nil =>
    obtain ⟨i₀, hi₀⟩ := hex
    have hmem : i₀ ∈ cands := List.mem_filter.mpr ⟨List.mem_finRange i₀, by simp [hi₀]⟩
    rw [hc] at hmem; simp at hmem
  | cons a rest =>
    dsimp only
    have hinv : ∀ (l : List (Fin m)) (acc : Fin m),
        f (.left acc) .theta = 1 → (∀ x ∈ l, f (.left x) .theta = 1) →
        f (.left (l.foldl (fun best i => if dNew i < dNew best then i else best) acc)) .theta =
          1 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hxs
        simp only [List.foldl_cons]
        split_ifs
        · exact ih x (hxs x List.mem_cons_self) (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        · exact ih acc hacc (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    exact hinv rest a (hmem_all a (hc ▸ List.mem_cons_self))
      (fun y hy => hmem_all y (hc ▸ List.mem_cons_of_mem a hy))

/-- **Problem B, Case 1** (`main.tex:464-475`): restore a feasible flow in `O(m)` time when a new
right-hand child `n_k` is inserted into the forest `F_h[w]`. -/
@[expose] def restoreInsertLeaf {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (dNew : Fin m → ℕ) (wNew : ℕ) (f : (forestCostNetwork d wL wR).Flow) :
    (forestCostNetwork (appendCol d dNew) wL (appendWeight wR wNew)).Flow :=
  if hnm : n < m then
    let i₀ := pickMinSatLeft f dNew hnm
    { toFun := fun u v =>
        match u, v with
        | .src, .left _ => 1
        | .src, .theta => 0
        | .left i, .right j =>
          if h : j.1 < n then f (.left i) (.right ⟨j.1, h⟩)
          else if i = i₀ then 1 else 0
        | .left i, .theta => if i = i₀ then 0 else f (.left i) .theta
        | .theta, .right _ => 0
        | .right _, .snk => 1
        | .theta, .snk => m - (n + 1)
        | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | src =>
          cases v <;> simp only [forestCostNetwork_cap] <;>
            first | exact le_rfl | exact Nat.zero_le _
        | snk => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | left i =>
          cases v with
          | right j =>
            simp only [forestCostNetwork_cap]
            by_cases hj : j.1 < n
            · simp only [hj, ↓reduceDIte]
              exact forestFlow_le_one_left_right f i ⟨j.1, hj⟩
            · simp only [hj, ↓reduceDIte]
              by_cases hi : i = i₀ <;> simp [hi]
          | theta =>
            simp only [forestCostNetwork_cap]
            by_cases hi : i = i₀
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              by_cases hlt : n + 1 < m
              · simp only [hlt, ↓reduceIte]
                have hle := forestFlow_left_theta_le f i
                simp only [hnm, ↓reduceIte] at hle; exact hle
              · have hm_eq : m = n + 1 := by omega
                have hsum := (forestFlow_theta_balance f).1
                simp only [hnm, ↓reduceIte] at hsum
                have hsat : f (.left i₀) .theta = 1 := pickMinSatLeft_sat f dNew hnm
                have h0 : f (.left i) .theta = 0 := by
                  have h2le : f (.left i) .theta + f (.left i₀) .theta ≤
                      ∑ k : Fin m, f (.left k) .theta := by
                    have hs := Finset.sum_le_sum_of_subset (f := fun k => f (.left k) .theta)
                      (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
                    rwa [Finset.sum_pair hi] at hs
                  omega
                simp [h0]
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | right _ => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | theta =>
          cases v with
          | right _ => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | snk => simp only [forestCostNetwork_cap]; split_ifs <;> omega
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
      balance_eq := fun v => by
        have hsat : f (.left i₀) .theta = 1 := pickMinSatLeft_sat f dNew hnm
        cases v with
        | src =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, sub_zero]
          omega
        | snk =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, zero_sub]
          omega
        | left i =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_castSucc, Fin.val_castSucc,
            Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]
          have hL := forestFlow_left_sum f i
          by_cases hi : i = i₀
          · subst hi
            have h0 : ∑ j : Fin n, (f (.left i₀) (.right j) : ℤ) = 0 := by
              have : ∑ j : Fin n, f (.left i₀) (.right j) = 0 := by omega
              exact_mod_cast this
            simp only [↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_add]
            rw [h0]; ring
          · simp only [hi, ↓reduceIte, Nat.cast_zero, add_zero]
            have : ((f (.left i) .theta + ∑ j : Fin n, f (.left i) (.right j) : ℕ) : ℤ) = 1 := by
              omega
            simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mpr this
        | right j =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          by_cases hj : j.1 < n
          · simp only [hj, ↓reduceDIte]
            have hR := forestFlow_right_sum f ⟨j.1, hj⟩
            have hth0 : f .theta (.right ⟨j.1, hj⟩) = 0 :=
              forestFlow_theta_right_zero_of_le f (by omega) ⟨j.1, hj⟩
            have : ((∑ i : Fin m, f (.left i) (.right ⟨j.1, hj⟩) : ℕ) : ℤ) = 1 := by omega
            simpa [Nat.cast_sum] using sub_eq_zero.mpr this.symm
          · simp only [hj, ↓reduceDIte]
            have h1 : ∑ i : Fin m, ((if i = i₀ then 1 else 0 : ℕ) : ℤ) = 1 := by
              rw [Finset.sum_eq_single i₀] <;> simp
            rw [h1, sub_self]
        | theta =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero,
            Finset.sum_const_zero,
            add_zero, zero_add]
          have hsum := (forestFlow_theta_balance f).1
          simp only [hnm, ↓reduceIte] at hsum
          have hnew : ∑ i : Fin m, ((if i = i₀ then 0 else f (.left i) .theta : ℕ) : ℤ) =
              ((m - (n + 1) : ℕ) : ℤ) := by
            have hs1 := Finset.add_sum_erase Finset.univ (fun i => f (.left i) .theta)
              (Finset.mem_univ i₀)
            have hs2 := Finset.add_sum_erase Finset.univ
              (fun i => if i = i₀ then 0 else f (.left i) .theta) (Finset.mem_univ i₀)
            have heq : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then 0 else f (.left i) .theta) =
                ∑ i ∈ Finset.univ.erase i₀, f (.left i) .theta :=
              Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
            simp only [↓reduceIte, zero_add] at hs2
            rw [heq] at hs2
            have hnat : ∑ i : Fin m, (if i = i₀ then 0 else f (.left i) .theta) = m - (n + 1) := by
              omega
            exact_mod_cast hnat
          rw [hnew, sub_self] }
  else
    { toFun := fun u v =>
        match u, v with
        | .src, .left _ => 1
        | .src, .theta => n + 1 - m
        | .left i, .right j => if h : j.1 < n then f (.left i) (.right ⟨j.1, h⟩) else 0
        | .left _, .theta => 0
        | .theta, .right j => if h : j.1 < n then f .theta (.right ⟨j.1, h⟩) else 1
        | .right _, .snk => 1
        | .theta, .snk => 0
        | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | src =>
          cases v with
          | theta => simp only [forestCostNetwork_cap]; split_ifs <;> omega
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | snk => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | left i =>
          cases v with
          | right j =>
            simp only [forestCostNetwork_cap]
            by_cases hj : j.1 < n
            · simp only [hj, ↓reduceDIte]
              exact forestFlow_le_one_left_right f i ⟨j.1, hj⟩
            · simp [hj]
          | theta => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | right _ => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | theta =>
          cases v with
          | right j =>
            simp only [forestCostNetwork_cap, show m < n + 1 by omega, ↓reduceIte]
            by_cases hj : j.1 < n
            · simp only [hj, ↓reduceDIte]
              have hle := forestFlow_theta_right_le f ⟨j.1, hj⟩
              by_cases hmn : m < n <;> simp only [hmn, ↓reduceIte] at hle <;> omega
            · simp [hj]
          | snk => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
      balance_eq := fun v => by
        cases v with
        | src =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, sub_zero]
          omega
        | snk =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, zero_sub]
          omega
        | left i =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_castSucc, Fin.val_castSucc,
            Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]
          have hL := forestFlow_left_sum f i
          have hth0 : f (.left i) .theta = 0 := forestFlow_left_theta_zero_of_le f (by omega) i
          have : ((∑ j : Fin n, f (.left i) (.right j) : ℕ) : ℤ) = 1 := by omega
          simpa [Nat.cast_sum] using sub_eq_zero.mpr this
        | right j =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          by_cases hj : j.1 < n
          · simp only [hj, ↓reduceDIte]
            have hR := forestFlow_right_sum f ⟨j.1, hj⟩
            have : ((f .theta (.right ⟨j.1, hj⟩) +
                ∑ i : Fin m, f (.left i) (.right ⟨j.1, hj⟩) : ℕ) : ℤ) = 1 := by omega
            simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mpr this.symm
          · simp [hj]
        | theta =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_castSucc, Fin.val_castSucc,
            Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]
          have hsum := (forestFlow_theta_balance f).2
          have : ((∑ j : Fin n, f .theta (.right j) : ℕ) : ℤ) + 1 = ((n + 1 - m : ℕ) : ℤ) := by
            split_ifs at hsum <;> omega
          simpa [Nat.cast_sum] using sub_eq_zero.mpr this }

/-- Exact cost of `restoreInsertLeaf` when inserting a leaf (`wNew = 1`, `dNew i = wL i - 1`). -/
theorem totalCost_restoreInsertLeaf_leaf {m n : ℕ}
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (hwL : ∀ i, 1 ≤ wL i) (f : (forestCostNetwork d wL wR).Flow) :
    (restoreInsertLeaf (fun i => wL i - 1) 1 f).totalCost =
      if n < m then f.totalCost - 1 else f.totalCost + 1 := by
  by_cases hnm : n < m
  · simp only [hnm, ↓reduceIte]
    rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
    simp only [restoreInsertLeaf, hnm, ↓reduceDIte, Fin.sum_univ_castSucc, appendCol_castSucc,
      appendCol_last, appendWeight_castSucc, appendWeight_last, Fin.val_castSucc, Fin.is_lt,
      Fin.eta, Fin.val_last, lt_self_iff_false]
    set i₀ := pickMinSatLeft f (fun i => wL i - 1) hnm
    have hsat : f (.left i₀) .theta = 1 := pickMinSatLeft_sat f (fun i => wL i - 1) hnm
    have hR0 : ∀ j : Fin n, f .theta (.right j) = 0 :=
      forestFlow_theta_right_zero_of_le f (by omega)
    have h1 : ∑ i : Fin m, ((if i = i₀ then 1 else 0 : ℕ) : ℤ) * ((wL i - 1 : ℕ) : ℤ) =
        (wL i₀ : ℤ) - 1 := by
      rw [Finset.sum_eq_single i₀]
      · have := hwL i₀; simp only [↓reduceIte, Nat.cast_one, one_mul]; omega
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have h2 : ∑ i : Fin m, ((if i = i₀ then 0 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ) =
        (∑ i : Fin m, (f (.left i) .theta : ℤ) * (wL i : ℤ)) - (wL i₀ : ℤ) := by
      have hs1 := Finset.add_sum_erase Finset.univ
        (fun i => (f (.left i) .theta : ℤ) * (wL i : ℤ)) (Finset.mem_univ i₀)
      have hs2 := Finset.add_sum_erase Finset.univ
        (fun i => ((if i = i₀ then 0 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ))
        (Finset.mem_univ i₀)
      have heq : ∑ i ∈ Finset.univ.erase i₀,
          ((if i = i₀ then 0 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ) =
          ∑ i ∈ Finset.univ.erase i₀, (f (.left i) .theta : ℤ) * (wL i : ℤ) :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add] at hs2
      rw [heq] at hs2
      rw [hsat, Nat.cast_one, one_mul] at hs1
      linarith
    simp only [Finset.sum_add_distrib, h1, h2, hR0, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    ring
  · simp only [hnm, ↓reduceIte]
    rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
    simp only [restoreInsertLeaf, hnm, ↓reduceDIte, Fin.sum_univ_castSucc, appendCol_castSucc,
      appendCol_last, appendWeight_castSucc, appendWeight_last, Fin.val_castSucc, Fin.is_lt,
      Fin.eta, Fin.val_last, lt_self_iff_false, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
      one_mul]
    have hL0 : ∀ i : Fin m, f (.left i) .theta = 0 :=
      forestFlow_left_theta_zero_of_le f (by omega)
    simp [hL0]
    ring

/-- **Optimality of Problem B, Case 1 (Leaf Insertion)**: when inserting a leaf (`wNew = 1`,
`dNew i = wL i - 1` with `1 ≤ wL i` and `d i j + 2 ≤ wL i + wR j`), `restoreInsertLeaf` produces an
exact minimum-cost flow directly in `O(m)` time. -/
theorem restoreInsertLeaf_isMinCost {m n : ℕ}
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (hwL : ∀ i, 1 ≤ wL i) (hle : ∀ i j, d i j + 2 ≤ wL i + wR j)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost) :
    (restoreInsertLeaf (fun i => wL i - 1) 1 f).IsMinCost := by
  have hle' : ∀ i (j : Fin (n + 1)),
      appendCol d (fun i => wL i - 1) i j ≤ wL i + appendWeight wR 1 j := by
    intro i j
    by_cases hj : j.1 < n
    · simp only [appendCol, appendWeight, hj, ↓reduceDIte]
      have := hle i ⟨j.1, hj⟩; omega
    · simp only [appendCol, appendWeight, hj, ↓reduceDIte]; have := hwL i; omega
  rw [isMinCost_iff_totalCost_eq_minForestMappingCost hle']
  have hf_eq : f.totalCost = (minForestMappingCost d wL wR : ℤ) :=
    (isMinCost_iff_totalCost_eq_minForestMappingCost (fun i j => by have := hle i j; omega) f).mp hf
  have hcost_f := totalCost_restoreInsertLeaf_leaf hwL f
  apply le_antisymm
  · obtain ⟨M', hM'⟩ := exists_minForestMapping (appendCol d (fun i => wL i - 1)) wL
      (appendWeight wR 1)
    obtain ⟨M₁, hcard₁, hle₁⟩ := ForestMapping.exists_maxCard_le_cost _ _ _ hle' M'
    have hopt₁ : M₁.cost (appendCol d (fun i => wL i - 1)) wL (appendWeight wR 1) =
        minForestMappingCost (appendCol d (fun i => wL i - 1)) wL (appendWeight wR 1) :=
      le_antisymm (hle₁.trans (le_of_eq hM')) (minForestMappingCost_le _ _ _ M₁)
    rw [← hopt₁, hcost_f]
    let g1 := ofForestMapping (appendCol d (fun i => wL i - 1)) wL (appendWeight wR 1) M₁ hcard₁
    have hg1 : g1.totalCost =
        (M₁.cost (appendCol d (fun i => wL i - 1)) wL (appendWeight wR 1) : ℤ) :=
      totalCost_ofForestMapping _ _ _ M₁ hcard₁
    rw [← hg1]
    by_cases hnm : n < m
    · simp only [hnm, ↓reduceIte]
      have hRsum := forestFlow_right_sum g1 (Fin.last n)
      have hth0 : g1 .theta (.right (Fin.last n)) = 0 :=
        forestFlow_theta_right_zero_of_le g1 (by omega) (Fin.last n)
      have hpos : ∃ i' : Fin m, g1 (.left i') (.right (Fin.last n)) = 1 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin m, g1 (.left i) (.right (Fin.last n)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have := forestFlow_le_one_left_right g1 i (Fin.last n)
            have := hall i; omega
        omega
      obtain ⟨i', hi'⟩ := hpos
      let M₀ : ForestMapping m n :=
        ⟨Finset.univ.filter fun p : Fin m × Fin n => (p.1, p.2.castSucc) ∈ M₁.pairs, by
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          simpa using M₁.one_to_one (a.1, a.2.castSucc) ha (b.1, b.2.castSucc) hb⟩
      have hM₀_cost : (M₀.cost d wL wR : ℤ) = g1.totalCost + 1 := by
        rw [hg1]
        have hi'_mem : (i', Fin.last n) ∈ M₁.pairs := by
          simpa [g1, ofForestMapping_left_right] using hi'
        have hp_img : M₀.pairs.image (fun p : Fin m × Fin n => (p.1, p.2.castSucc)) =
            M₁.pairs.erase (i', Fin.last n) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, Finset.mem_erase, M₀, Finset.mem_filter, Finset.mem_univ,
            true_and, Prod.exists, Prod.mk.injEq]
          constructor
          · rintro ⟨i₁, j₁, hmem, rfl, rfl⟩
            exact ⟨fun h => Fin.castSucc_ne_last j₁ (congrArg Prod.snd h), hmem⟩
          · rintro ⟨hne, hmem⟩
            cases j using Fin.lastCases with
            | last =>
              have hi_eq := (M₁.one_to_one (i, Fin.last n) hmem (i', Fin.last n) hi'_mem).mpr rfl
              exact absurd (Prod.ext hi_eq rfl) hne
            | cast j₁ => exact ⟨i, j₁, hmem, rfl, rfl⟩
        have hsumP : (∑ p ∈ M₀.pairs, d p.1 p.2) + (wL i' - 1) =
            ∑ p ∈ M₁.pairs, appendCol d (fun i => wL i - 1) p.1 p.2 := by
          have h1 : ∑ p ∈ M₀.pairs, d p.1 p.2 =
              ∑ p ∈ M₁.pairs.erase (i', Fin.last n),
                appendCol d (fun i => wL i - 1) p.1 p.2 := by
            rw [← hp_img, Finset.sum_image (fun a _ b _ h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (Fin.castSucc_injective n h.2))]
            exact Finset.sum_congr rfl fun p _ => (appendCol_castSucc d _ p.1 p.2).symm
          rw [h1, ← appendCol_last d (fun i => wL i - 1) i']
          exact Finset.sum_erase_add _ _ hi'_mem
        have hL_eq : M₀.unmatchedLeft = insert i' M₁.unmatchedLeft := by
          ext i
          simp only [ForestMapping.mem_unmatchedLeft_iff, Finset.mem_insert, M₀,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            by_cases hi : i = i'
            · exact Or.inl hi
            · refine Or.inr fun j hj => ?_
              cases j using Fin.lastCases with
              | last =>
                exact hi ((M₁.one_to_one (i, Fin.last n) hj (i', Fin.last n) hi'_mem).mpr rfl)
              | cast j₁ => exact h j₁ hj
          · rintro (rfl | hi) j hj
            · exact Fin.castSucc_ne_last j
                ((M₁.one_to_one (i, j.castSucc) hj (i, Fin.last n) hi'_mem).mp rfl)
            · exact hi j.castSucc hj
        have hi'_not : i' ∉ M₁.unmatchedLeft :=
          fun h => (M₁.mem_unmatchedLeft_iff i').mp h (Fin.last n) hi'_mem
        have hR_empty : M₀.unmatchedRight = ∅ ∧ M₁.unmatchedRight = ∅ := by
          have hR1 : M₁.unmatchedRight.card = 0 := by
            have := M₁.card_pairs_add_unmatchedRight; omega
          have hR1e := Finset.card_eq_zero.mp hR1
          refine ⟨?_, hR1e⟩
          ext j
          simp only [ForestMapping.mem_unmatchedRight_iff, Finset.notMem_empty, iff_false, M₀,
            Finset.mem_filter, Finset.mem_univ, true_and]
          push Not
          have hjnot : j.castSucc ∉ M₁.unmatchedRight := by rw [hR1e]; simp
          rw [ForestMapping.mem_unmatchedRight_iff] at hjnot; push Not at hjnot
          exact hjnot
        simp only [ForestMapping.cost_eq, hL_eq, Finset.sum_insert hi'_not, hR_empty.1, hR_empty.2,
          Finset.sum_empty, add_zero]
        have := hwL i'
        omega
      have hmin := minForestMappingCost_le d wL wR M₀
      omega
    · simp only [hnm, ↓reduceIte]
      by_cases hlast : Fin.last n ∈ M₁.unmatchedRight
      · let M₀ : ForestMapping m n :=
          ⟨Finset.univ.filter fun p : Fin m × Fin n => (p.1, p.2.castSucc) ∈ M₁.pairs, by
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            simpa using M₁.one_to_one (a.1, a.2.castSucc) ha (b.1, b.2.castSucc) hb⟩
        have hM₀_cost : (M₀.cost d wL wR : ℤ) + 1 = g1.totalCost := by
          rw [hg1]
          have hp_img : M₀.pairs.image (fun p : Fin m × Fin n => (p.1, p.2.castSucc)) =
              M₁.pairs := by
            ext ⟨i, j⟩
            simp only [Finset.mem_image, M₀, Finset.mem_filter, Finset.mem_univ, true_and,
              Prod.exists, Prod.mk.injEq]
            constructor
            · rintro ⟨i₁, j₁, hmem, rfl, rfl⟩; exact hmem
            · intro hmem
              cases j using Fin.lastCases with
              | last => exact absurd hmem ((M₁.mem_unmatchedRight_iff _).mp hlast i)
              | cast j₁ => exact ⟨i, j₁, hmem, rfl, rfl⟩
          have hsumP : ∑ p ∈ M₀.pairs, d p.1 p.2 =
              ∑ p ∈ M₁.pairs, appendCol d (fun i => wL i - 1) p.1 p.2 := by
            rw [← hp_img, Finset.sum_image (fun a _ b _ h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (Fin.castSucc_injective n h.2))]
            exact Finset.sum_congr rfl fun p _ => (appendCol_castSucc d _ p.1 p.2).symm
          have hL_eq : M₀.unmatchedLeft = M₁.unmatchedLeft := by
            ext i
            simp only [ForestMapping.mem_unmatchedLeft_iff, M₀, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · intro h j
              cases j using Fin.lastCases with
              | last => exact (M₁.mem_unmatchedRight_iff _).mp hlast i
              | cast j₁ => exact h j₁
            · intro h j; exact h j.castSucc
          have hR_img : M₀.unmatchedRight.image Fin.castSucc =
              M₁.unmatchedRight.erase (Fin.last n) := by
            ext j
            simp only [Finset.mem_image, Finset.mem_erase, ForestMapping.mem_unmatchedRight_iff,
              M₀, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j₁, hj₁, rfl⟩; exact ⟨Fin.castSucc_ne_last j₁, hj₁⟩
            · rintro ⟨hne, hj⟩
              cases j using Fin.lastCases with
              | last => exact absurd rfl hne
              | cast j₁ => exact ⟨j₁, hj, rfl⟩
          have hsumR : (∑ j ∈ M₀.unmatchedRight, wR j) + 1 =
              ∑ j ∈ M₁.unmatchedRight, appendWeight wR 1 j := by
            have h1 : ∑ j ∈ M₀.unmatchedRight, wR j =
                ∑ j ∈ M₁.unmatchedRight.erase (Fin.last n), appendWeight wR 1 j := by
              rw [← hR_img, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
              exact Finset.sum_congr rfl fun j _ => (appendWeight_castSucc wR 1 j).symm
            have h2 := Finset.sum_erase_add M₁.unmatchedRight (fun j => appendWeight wR 1 j) hlast
            rw [appendWeight_last] at h2
            omega
          simp only [ForestMapping.cost_eq, hsumP, hL_eq]
          omega
        have hmin := minForestMappingCost_le d wL wR M₀
        omega
      · rw [ForestMapping.mem_unmatchedRight_iff] at hlast; push Not at hlast
        obtain ⟨i', hi'⟩ := hlast
        have hRpos : 0 < M₁.unmatchedRight.card := by
          have := M₁.card_pairs_add_unmatchedRight; omega
        obtain ⟨j'₁, hj'₁⟩ := Finset.card_pos.mp hRpos
        have hj'_ne : j'₁ ≠ Fin.last n := fun heq =>
          (M₁.mem_unmatchedRight_iff j'₁).mp hj'₁ i' (heq ▸ hi')
        obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j'.castSucc = j'₁ := by
          cases j'₁ using Fin.lastCases with
          | last => exact absurd rfl hj'_ne
          | cast j' => exact ⟨j', rfl⟩
        let basePairs : Finset (Fin m × Fin n) :=
          Finset.univ.filter fun p : Fin m × Fin n => (p.1, p.2.castSucc) ∈ M₁.pairs
        let M₀ : ForestMapping m n :=
          ⟨insert (i', j') basePairs, by
            rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb
            rw [Finset.mem_insert] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · cases ha; cases hb; exact ⟨fun _ => rfl, fun _ => rfl⟩
            · cases ha
              simp only [basePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              constructor
              · intro h1; dsimp only at h1
                exact absurd ((M₁.one_to_one (i', b2.castSucc) (h1 ▸ hb)
                  (i', Fin.last n) hi').mp rfl) (Fin.castSucc_ne_last b2)
              · intro h2; dsimp only at h2
                exact absurd (h2 ▸ hb) ((M₁.mem_unmatchedRight_iff _).mp hj'₁ b1)
            · cases hb
              simp only [basePairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              constructor
              · intro h1; dsimp only at h1
                exact absurd ((M₁.one_to_one (i', a2.castSucc) (h1.symm ▸ ha)
                  (i', Fin.last n) hi').mp rfl) (Fin.castSucc_ne_last a2)
              · intro h2; dsimp only at h2
                exact absurd (h2.symm ▸ ha) ((M₁.mem_unmatchedRight_iff _).mp hj'₁ a1)
            · simp only [basePairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              simpa using M₁.one_to_one (a1, a2.castSucc) ha (b1, b2.castSucc) hb⟩
        have hnotmem : (i', j') ∉ basePairs := by
          simp only [basePairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (M₁.mem_unmatchedRight_iff _).mp hj'₁ i'
        have hbp_img : basePairs.image (fun p : Fin m × Fin n => (p.1, p.2.castSucc)) =
            M₁.pairs.erase (i', Fin.last n) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, Finset.mem_erase, basePairs, Finset.mem_filter,
            Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
          constructor
          · rintro ⟨i₁, j₁, hmem, rfl, rfl⟩
            exact ⟨fun h => Fin.castSucc_ne_last j₁ (congrArg Prod.snd h), hmem⟩
          · rintro ⟨hne, hmem⟩
            cases j using Fin.lastCases with
            | last =>
              have hi_eq := (M₁.one_to_one (i, Fin.last n) hmem (i', Fin.last n) hi').mpr rfl
              exact absurd (Prod.ext hi_eq rfl) hne
            | cast j₁ => exact ⟨i, j₁, hmem, rfl, rfl⟩
        have hsumP : (∑ p ∈ M₀.pairs, d p.1 p.2) + (wL i' - 1) =
            (∑ p ∈ M₁.pairs, appendCol d (fun i => wL i - 1) p.1 p.2) + d i' j' := by
          change (∑ p ∈ insert (i', j') basePairs, d p.1 p.2) + (wL i' - 1) = _
          rw [Finset.sum_insert hnotmem]
          dsimp only
          have h1 : ∑ p ∈ basePairs, d p.1 p.2 =
              ∑ p ∈ M₁.pairs.erase (i', Fin.last n),
                appendCol d (fun i => wL i - 1) p.1 p.2 := by
            rw [← hbp_img, Finset.sum_image (fun a _ b _ h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (Fin.castSucc_injective n h.2))]
            exact Finset.sum_congr rfl fun p _ => (appendCol_castSucc d _ p.1 p.2).symm
          have h2 := Finset.sum_erase_add M₁.pairs
            (fun p => appendCol d (fun i => wL i - 1) p.1 p.2) hi'
          dsimp only at h2
          rw [appendCol_last] at h2
          omega
        have hL_empty : M₀.unmatchedLeft = ∅ ∧ M₁.unmatchedLeft = ∅ := by
          have hL1 : M₁.unmatchedLeft.card = 0 := by
            have := M₁.card_pairs_add_unmatchedLeft; omega
          have hL1e := Finset.card_eq_zero.mp hL1
          refine ⟨?_, hL1e⟩
          ext i
          simp only [ForestMapping.mem_unmatchedLeft_iff, Finset.notMem_empty, iff_false]
          push Not
          by_cases hi : i = i'
          · exact ⟨j', hi ▸ Finset.mem_insert_self _ _⟩
          · have hinot : i ∉ M₁.unmatchedLeft := by rw [hL1e]; simp
            rw [ForestMapping.mem_unmatchedLeft_iff] at hinot; push Not at hinot
            obtain ⟨j, hj⟩ := hinot
            cases j using Fin.lastCases with
            | last =>
              exact absurd ((M₁.one_to_one (i, Fin.last n) hj (i', Fin.last n) hi').mpr rfl) hi
            | cast j₁ =>
              exact ⟨j₁, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
        have hR_img : M₀.unmatchedRight.image Fin.castSucc =
            M₁.unmatchedRight.erase j'.castSucc := by
          ext j
          simp only [Finset.mem_image, Finset.mem_erase, ForestMapping.mem_unmatchedRight_iff,
            M₀, Finset.mem_insert, basePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq, not_or]
          constructor
          · rintro ⟨j₁, hj₁, rfl⟩
            refine ⟨fun h => (hj₁ i').1 ⟨rfl, Fin.castSucc_injective n h⟩, fun i => (hj₁ i).2⟩
          · rintro ⟨hne, hj⟩
            cases j using Fin.lastCases with
            | last => exact absurd hi' (hj i')
            | cast j₁ =>
              refine ⟨j₁, fun i => ⟨fun ⟨_, h2⟩ => hne (congrArg Fin.castSucc h2), hj i⟩, rfl⟩
        have hsumR : (∑ j ∈ M₀.unmatchedRight, wR j) + wR j' =
            ∑ j ∈ M₁.unmatchedRight, appendWeight wR 1 j := by
          have h1 : ∑ j ∈ M₀.unmatchedRight, wR j =
              ∑ j ∈ M₁.unmatchedRight.erase j'.castSucc, appendWeight wR 1 j := by
            rw [← hR_img, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
            exact Finset.sum_congr rfl fun j _ => (appendWeight_castSucc wR 1 j).symm
          rw [h1, ← appendWeight_castSucc wR 1 j']
          exact Finset.sum_erase_add _ _ hj'₁
        have hM₀_le : (M₀.cost d wL wR : ℤ) + 1 ≤ g1.totalCost := by
          rw [hg1]
          simp only [ForestMapping.cost_eq, hL_empty.1, hL_empty.2, Finset.sum_empty, add_zero]
          have := hwL i'
          have := hle i' j'
          omega
        have hmin := minForestMappingCost_le d wL wR M₀
        omega
  · rw [totalCost_eq_toForestMapping_cost]
    exact Int.ofNat_le.mpr (minForestMappingCost_le _ _ _ _)

/-! ### 2. Problem B, Case 2: Leaf Deletion (`main.tex:478-487`) -/

/-- Delete right-hand column `j₀` from cost matrix `d`. -/
@[expose] def deleteCol {m n : ℕ} (d : Fin m → Fin (n + 1) → ℕ) (j₀ : Fin (n + 1)) :
    Fin m → Fin n → ℕ :=
  fun i k => d i (j₀.succAbove k)

theorem deleteCol_apply {m n : ℕ} (d : Fin m → Fin (n + 1) → ℕ) (j₀ : Fin (n + 1))
    (i : Fin m) (k : Fin n) : deleteCol d j₀ i k = d i (j₀.succAbove k) := rfl

/-- Delete right-hand weight at index `j₀`. -/
@[expose] def deleteWeight {n : ℕ} (wR : Fin (n + 1) → ℕ) (j₀ : Fin (n + 1)) : Fin n → ℕ :=
  fun k => wR (j₀.succAbove k)

theorem deleteWeight_apply {n : ℕ} (wR : Fin (n + 1) → ℕ) (j₀ : Fin (n + 1)) (k : Fin n) :
    deleteWeight wR j₀ k = wR (j₀.succAbove k) := rfl

/-- Find the unique left vertex `i` matched to `j₀` when `f .theta (.right j₀) = 0`. -/
@[expose] def findMatchedLeft {m n : ℕ} {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ}
    {wR : Fin (n + 1) → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j₀ : Fin (n + 1))
    (hm : 0 < m) : Fin m :=
  match (List.finRange m).find? fun i => decide (f (.left i) (.right j₀) = 1) with
  | some i => i
  | none => ⟨0, hm⟩

private theorem findMatchedLeft_spec {m n : ℕ} {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ}
    {wR : Fin (n + 1) → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j₀ : Fin (n + 1))
    (hm : 0 < m) (hth0 : f .theta (.right j₀) = 0) :
    f (.left (findMatchedLeft f j₀ hm)) (.right j₀) = 1 := by
  have hsum := forestFlow_right_sum f j₀
  have hex : ∃ i : Fin m, f (.left i) (.right j₀) = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin m, f (.left i) (.right j₀) = 0 := Finset.sum_eq_zero fun i _ => by
      have := forestFlow_le_one_left_right f i j₀
      have := hall i; omega
    omega
  unfold findMatchedLeft
  cases h : (List.finRange m).find? (fun i => decide (f (.left i) (.right j₀) = 1)) with
  | some i => simpa only [decide_eq_true_eq] using List.find?_some h
  | none =>
    obtain ⟨i₀, hi₀⟩ := hex
    have hnone := List.find?_eq_none.mp h i₀ (List.mem_finRange i₀)
    simp [hi₀] at hnone

/-- Pick the right vertex `k : Fin n` (corresponding to `j₀.succAbove k ≠ j₀`) with
`f .theta (.right (j₀.succAbove k)) = 1` minimizing `d i₀ (j₀.succAbove k)` (`main.tex:486`). -/
@[expose] def pickMinSatRight {m n : ℕ} {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ}
    {wR : Fin (n + 1) → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j₀ : Fin (n + 1))
    (i₀ : Fin m) (hn : 0 < n) : Fin n :=
  let cands := (List.finRange n).filter fun k =>
    decide (f .theta (.right (j₀.succAbove k)) = 1)
  match cands with
  | [] => ⟨0, hn⟩
  | a :: rest =>
    rest.foldl (fun best k =>
      if d i₀ (j₀.succAbove k) < d i₀ (j₀.succAbove best) then k else best) a

private theorem pickMinSatRight_sat {m n : ℕ} {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ}
    {wR : Fin (n + 1) → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j₀ : Fin (n + 1))
    (i₀ : Fin m) (hmn : m < n + 1) (hth0 : f .theta (.right j₀) = 0) (hn : 0 < n) :
    f .theta (.right (j₀.succAbove (pickMinSatRight f j₀ i₀ hn))) = 1 := by
  have hsum := (forestFlow_theta_balance f).2
  simp only [hmn, ↓reduceIte] at hsum
  rw [Fin.sum_univ_succAbove _ j₀, hth0, zero_add] at hsum
  have hex : ∃ k : Fin n, f .theta (.right (j₀.succAbove k)) = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin n, f .theta (.right (j₀.succAbove k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hle := forestFlow_theta_right_le f (j₀.succAbove k)
        simp only [hmn, ↓reduceIte] at hle
        have := hall k; omega
    omega
  unfold pickMinSatRight
  set cands := (List.finRange n).filter fun k => decide (f .theta (.right (j₀.succAbove k)) = 1)
  have hmem_all : ∀ k ∈ cands, f .theta (.right (j₀.succAbove k)) = 1 := fun k hk => by
    have := (List.mem_filter.mp hk).2
    simpa only [decide_eq_true_eq] using this
  cases hc : cands with
  | nil =>
    obtain ⟨k₀, hk₀⟩ := hex
    have hmem : k₀ ∈ cands := List.mem_filter.mpr ⟨List.mem_finRange k₀, by simp [hk₀]⟩
    rw [hc] at hmem; simp at hmem
  | cons a rest =>
    dsimp only
    have hinv : ∀ (l : List (Fin n)) (acc : Fin n),
        f .theta (.right (j₀.succAbove acc)) = 1 →
        (∀ x ∈ l, f .theta (.right (j₀.succAbove x)) = 1) →
        f .theta (.right (j₀.succAbove (l.foldl
          (fun best k => if d i₀ (j₀.succAbove k) < d i₀ (j₀.succAbove best) then k else best)
          acc))) = 1 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hxs
        simp only [List.foldl_cons]
        split_ifs
        · exact ih x (hxs x List.mem_cons_self) (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        · exact ih acc hacc (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    exact hinv rest a (hmem_all a (hc ▸ List.mem_cons_self))
      (fun y hy => hmem_all y (hc ▸ List.mem_cons_of_mem a hy))

/-- **Problem B, Case 2** (`main.tex:478-487`): restore a feasible flow in `O(m + n)` time when a
right-hand child `j₀` is deleted from `F_h[w]`. In Case 2a (`n + 1 ≤ m`), the flow on `(i₀, θ)` is
**incremented** from `0` to `1` (correcting the prose sign typo in `main.tex:484`). -/
@[expose] def restoreDeleteLeaf {m n : ℕ} {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ}
    {wR : Fin (n + 1) → ℕ} (j₀ : Fin (n + 1)) (f : (forestCostNetwork d wL wR).Flow) :
    (forestCostNetwork (deleteCol d j₀) wL (deleteWeight wR j₀)).Flow :=
  if hge : n + 1 ≤ m then
    let i₀ := findMatchedLeft f j₀ (by omega)
    { toFun := fun u v =>
        match u, v with
        | .src, .left _ => 1
        | .src, .theta => 0
        | .left i, .right k => f (.left i) (.right (j₀.succAbove k))
        | .left i, .theta => if i = i₀ then 1 else f (.left i) .theta
        | .theta, .right _ => 0
        | .right _, .snk => 1
        | .theta, .snk => m - n
        | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | src =>
          cases v <;> simp only [forestCostNetwork_cap] <;>
            first | exact le_rfl | exact Nat.zero_le _
        | snk => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | left i =>
          cases v with
          | right k =>
            simp only [forestCostNetwork_cap]
            exact forestFlow_le_one_left_right f i (j₀.succAbove k)
          | theta =>
            simp only [forestCostNetwork_cap, show n < m by omega, ↓reduceIte]
            by_cases hi : i = i₀
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              have hle := forestFlow_left_theta_le f i
              by_cases hnm : n + 1 < m <;> simp only [hnm, ↓reduceIte] at hle <;> omega
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | right _ => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | theta =>
          cases v with
          | right _ => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | snk => simp only [forestCostNetwork_cap, show n < m by omega, ↓reduceIte]; exact le_rfl
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
      balance_eq := fun v => by
        have hth0 : f .theta (.right j₀) = 0 :=
          forestFlow_theta_right_zero_of_le f (by omega) j₀
        have hi₀ : f (.left i₀) (.right j₀) = 1 := findMatchedLeft_spec f j₀ (by omega) hth0
        have hi₀_other_r : ∀ k : Fin n, f (.left i₀) (.right (j₀.succAbove k)) = 0 := fun k => by
          have hL := forestFlow_left_sum f i₀
          rw [Fin.sum_univ_succAbove _ j₀] at hL
          have hge_k : f (.left i₀) (.right (j₀.succAbove k)) ≤
              ∑ r : Fin n, f (.left i₀) (.right (j₀.succAbove r)) :=
            Finset.single_le_sum (f := fun r => f (.left i₀) (.right (j₀.succAbove r)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        have hi₀_th : f (.left i₀) .theta = 0 := by
          have hL := forestFlow_left_sum f i₀
          rw [Fin.sum_univ_succAbove _ j₀] at hL; omega
        cases v with
        | src =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, sub_zero]
          omega
        | snk =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, zero_sub]
          omega
        | left i =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          by_cases hi : i = i₀
          · subst hi; simp [hi₀_other_r]
          · have hj0_0 : f (.left i) (.right j₀) = 0 := by
              have hR := forestFlow_right_sum f j₀
              have h2le : f (.left i) (.right j₀) + f (.left i₀) (.right j₀) ≤
                  ∑ r : Fin m, f (.left r) (.right j₀) := by
                have hs := Finset.sum_le_sum_of_subset (f := fun r => f (.left r) (.right j₀))
                  (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
                rwa [Finset.sum_pair hi] at hs
              omega
            have hL := forestFlow_left_sum f i
            rw [Fin.sum_univ_succAbove _ j₀, hj0_0, zero_add] at hL
            simp only [hi, ↓reduceIte]
            have : ((f (.left i) .theta +
                ∑ k : Fin n, f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) = 1 := by omega
            simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mpr this
        | right k =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          have hR := forestFlow_right_sum f (j₀.succAbove k)
          have hthk : f .theta (.right (j₀.succAbove k)) = 0 :=
            forestFlow_theta_right_zero_of_le f (by omega) (j₀.succAbove k)
          have : ((∑ i : Fin m, f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) = 1 := by omega
          simpa [Nat.cast_sum] using sub_eq_zero.mpr this.symm
        | theta =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero,
            Finset.sum_const_zero,
            add_zero, zero_add]
          have hsum := (forestFlow_theta_balance f).1
          have hnew : ∑ i : Fin m, ((if i = i₀ then 1 else f (.left i) .theta : ℕ) : ℤ) =
              ((m - n : ℕ) : ℤ) := by
            have hs1 := Finset.add_sum_erase Finset.univ (fun i => f (.left i) .theta)
              (Finset.mem_univ i₀)
            have hs2 := Finset.add_sum_erase Finset.univ
              (fun i => if i = i₀ then 1 else f (.left i) .theta) (Finset.mem_univ i₀)
            have heq : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then 1 else f (.left i) .theta) =
                ∑ i ∈ Finset.univ.erase i₀, f (.left i) .theta :=
              Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
            simp only [↓reduceIte] at hs2
            rw [heq] at hs2
            have hnat : ∑ i : Fin m, (if i = i₀ then 1 else f (.left i) .theta) = m - n := by
              split_ifs at hsum <;> omega
            exact_mod_cast hnat
          rw [hnew, sub_self] }
  else if hth : f .theta (.right j₀) = 1 then
    { toFun := fun u v =>
        match u, v with
        | .src, .left _ => 1
        | .src, .theta => n - m
        | .left i, .right k => f (.left i) (.right (j₀.succAbove k))
        | .left _, .theta => 0
        | .theta, .right k => f .theta (.right (j₀.succAbove k))
        | .right _, .snk => 1
        | .theta, .snk => 0
        | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | src =>
          cases v with
          | theta => simp only [forestCostNetwork_cap]; split_ifs <;> omega
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | snk => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | left i =>
          cases v with
          | right k =>
            simp only [forestCostNetwork_cap]
            exact forestFlow_le_one_left_right f i (j₀.succAbove k)
          | theta => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | right _ => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | theta =>
          cases v with
          | right k =>
            simp only [forestCostNetwork_cap]
            by_cases hlt : m < n
            · simp only [hlt, ↓reduceIte]
              have hle := forestFlow_theta_right_le f (j₀.succAbove k)
              simp only [show m < n + 1 by omega, ↓reduceIte] at hle; exact hle
            · have hmn : m = n := by omega
              have hsum := (forestFlow_theta_balance f).2
              simp only [show m < n + 1 by omega, ↓reduceIte] at hsum
              rw [Fin.sum_univ_succAbove _ j₀, hth] at hsum
              have h0 : f .theta (.right (j₀.succAbove k)) = 0 := by
                have hle : f .theta (.right (j₀.succAbove k)) ≤
                    ∑ r : Fin n, f .theta (.right (j₀.succAbove r)) :=
                  Finset.single_le_sum (f := fun r => f .theta (.right (j₀.succAbove r)))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
                omega
              simp [h0]
          | snk => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
      balance_eq := fun v => by
        cases v with
        | src =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, sub_zero]
          omega
        | snk =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, zero_sub]
          omega
        | left i =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          have hL := forestFlow_left_sum f i
          have hthL : f (.left i) .theta = 0 := forestFlow_left_theta_zero_of_le f (by omega) i
          have hj0_0 : f (.left i) (.right j₀) = 0 := by
            have hR := forestFlow_right_sum f j₀
            have hle : f (.left i) (.right j₀) ≤ ∑ r : Fin m, f (.left r) (.right j₀) :=
              Finset.single_le_sum (f := fun r => f (.left r) (.right j₀))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          rw [Fin.sum_univ_succAbove _ j₀, hj0_0, zero_add] at hL
          have : ((∑ k : Fin n, f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) = 1 := by omega
          simpa [Nat.cast_sum] using sub_eq_zero.mpr this
        | right k =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          have hR := forestFlow_right_sum f (j₀.succAbove k)
          have : ((f .theta (.right (j₀.succAbove k)) +
              ∑ i : Fin m, f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) = 1 := by omega
          simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mpr this.symm
        | theta =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero,
            Finset.sum_const_zero,
            add_zero, zero_add]
          have hsum := (forestFlow_theta_balance f).2
          simp only [show m < n + 1 by omega, ↓reduceIte] at hsum
          rw [Fin.sum_univ_succAbove _ j₀, hth] at hsum
          have : ((∑ k : Fin n, f .theta (.right (j₀.succAbove k)) : ℕ) : ℤ) =
              ((n - m : ℕ) : ℤ) := by omega
          simpa [Nat.cast_sum] using sub_eq_zero.mpr this }
  else
    have hth0 : f .theta (.right j₀) = 0 := by
      have hle := forestFlow_theta_right_le f j₀
      simp only [show m < n + 1 by omega, ↓reduceIte] at hle; omega
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hR := forestFlow_right_sum f j₀
      subst hm0; simp [hth0] at hR
    have hn_pos : 0 < n := by omega
    let i₀ := findMatchedLeft f j₀ hm_pos
    let k₀ := pickMinSatRight f j₀ i₀ hn_pos
    { toFun := fun u v =>
        match u, v with
        | .src, .left _ => 1
        | .src, .theta => n - m
        | .left i, .right k =>
          if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k))
        | .left _, .theta => 0
        | .theta, .right k => if k = k₀ then 0 else f .theta (.right (j₀.succAbove k))
        | .right _, .snk => 1
        | .theta, .snk => 0
        | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | src =>
          cases v with
          | theta => simp only [forestCostNetwork_cap]; split_ifs <;> omega
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | snk => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | left i =>
          cases v with
          | right k =>
            simp only [forestCostNetwork_cap]
            by_cases hik : i = i₀ ∧ k = k₀
            · simp [hik]
            · simp only [hik, ↓reduceIte]
              exact forestFlow_le_one_left_right f i (j₀.succAbove k)
          | theta => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
        | right _ => cases v <;> simp only [forestCostNetwork_cap] <;> exact le_rfl
        | theta =>
          cases v with
          | right k =>
            simp only [forestCostNetwork_cap]
            by_cases hk : k = k₀
            · simp [hk]
            · simp only [hk, ↓reduceIte]
              by_cases hlt : m < n
              · simp only [hlt, ↓reduceIte]
                have hle := forestFlow_theta_right_le f (j₀.succAbove k)
                simp only [show m < n + 1 by omega, ↓reduceIte] at hle; exact hle
              · have hmn : m = n := by omega
                have hsum := (forestFlow_theta_balance f).2
                simp only [show m < n + 1 by omega, ↓reduceIte] at hsum
                rw [Fin.sum_univ_succAbove _ j₀, hth0, zero_add] at hsum
                have hsat : f .theta (.right (j₀.succAbove k₀)) = 1 :=
                  pickMinSatRight_sat f j₀ i₀ (by omega) hth0 hn_pos
                have h0 : f .theta (.right (j₀.succAbove k)) = 0 := by
                  have h2le : f .theta (.right (j₀.succAbove k)) +
                      f .theta (.right (j₀.succAbove k₀)) ≤
                      ∑ r : Fin n, f .theta (.right (j₀.succAbove r)) := by
                    have hs := Finset.sum_le_sum_of_subset
                      (f := fun r => f .theta (.right (j₀.succAbove r)))
                      (Finset.subset_univ ({k, k₀} : Finset (Fin n)))
                    rwa [Finset.sum_pair hk] at hs
                  omega
                simp [h0]
          | snk => simp only [forestCostNetwork_cap]; exact Nat.zero_le _
          | _ => simp only [forestCostNetwork_cap]; exact le_rfl
      balance_eq := fun v => by
        have hi₀ : f (.left i₀) (.right j₀) = 1 := findMatchedLeft_spec f j₀ hm_pos hth0
        have hk₀ : f .theta (.right (j₀.succAbove k₀)) = 1 :=
          pickMinSatRight_sat f j₀ i₀ (by omega) hth0 hn_pos
        have hi₀_other_r : ∀ k : Fin n, f (.left i₀) (.right (j₀.succAbove k)) = 0 := fun k => by
          have hL := forestFlow_left_sum f i₀
          rw [Fin.sum_univ_succAbove _ j₀] at hL
          have hge_k : f (.left i₀) (.right (j₀.succAbove k)) ≤
              ∑ r : Fin n, f (.left i₀) (.right (j₀.succAbove r)) :=
            Finset.single_le_sum (f := fun r => f (.left i₀) (.right (j₀.succAbove r)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        have hk₀_other_l : ∀ i : Fin m, f (.left i) (.right (j₀.succAbove k₀)) = 0 := fun i => by
          have hR := forestFlow_right_sum f (j₀.succAbove k₀)
          have hge_i : f (.left i) (.right (j₀.succAbove k₀)) ≤
              ∑ r : Fin m, f (.left r) (.right (j₀.succAbove k₀)) :=
            Finset.single_le_sum (f := fun r => f (.left r) (.right (j₀.succAbove k₀)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        cases v with
        | src =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, sub_zero]
          omega
        | snk =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, add_zero, zero_add, zero_sub]
          omega
        | left i =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          by_cases hi : i = i₀
          · subst hi
            have h1 : ∑ k : Fin n,
                ((if i₀ = i₀ ∧ k = k₀ then 1 else f (.left i₀) (.right (j₀.succAbove k)) : ℕ) : ℤ) =
                1 := by
              rw [Finset.sum_eq_single k₀]
              · simp
              · intro k _ hk; simp [hk, hi₀_other_r k]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            rw [h1, sub_self]
          · have hj0_0 : f (.left i) (.right j₀) = 0 := by
              have hR := forestFlow_right_sum f j₀
              have h2le : f (.left i) (.right j₀) + f (.left i₀) (.right j₀) ≤
                  ∑ r : Fin m, f (.left r) (.right j₀) := by
                have hs := Finset.sum_le_sum_of_subset (f := fun r => f (.left r) (.right j₀))
                  (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
                rwa [Finset.sum_pair hi] at hs
              omega
            have hL := forestFlow_left_sum f i
            have hthL : f (.left i) .theta = 0 := forestFlow_left_theta_zero_of_le f (by omega) i
            rw [Fin.sum_univ_succAbove _ j₀, hj0_0, zero_add] at hL
            have hsum_eq : ∑ k : Fin n,
                ((if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) =
                1 := by
              have : ∑ k : Fin n,
                  (if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k))) = 1 := by
                simp only [hi, false_and, ↓reduceIte]; omega
              exact_mod_cast this
            rw [hsum_eq, sub_self]
        | right k =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero, Nat.cast_one,
            Finset.sum_const_zero, add_zero, zero_add]
          by_cases hk : k = k₀
          · subst hk
            simp only [↓reduceIte, Nat.cast_zero, zero_add, and_true]
            have h1 : ∑ i : Fin m,
                ((if i = i₀ then 1 else f (.left i) (.right (j₀.succAbove k₀)) : ℕ) : ℤ) =
                1 := by
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro i _ hi; simp [hi, hk₀_other_l i]
              · intro h; exact absurd (Finset.mem_univ i₀) h
            rw [h1, sub_self]
          · simp only [hk, and_false, ↓reduceIte]
            have hR := forestFlow_right_sum f (j₀.succAbove k)
            have : ((f .theta (.right (j₀.succAbove k)) +
                ∑ i : Fin m, f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) = 1 := by omega
            simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mpr this.symm
        | theta =>
          simp only [sum_forestNode, forestCostNetwork_balance, Nat.cast_zero,
            Finset.sum_const_zero,
            add_zero, zero_add]
          have hsum := (forestFlow_theta_balance f).2
          simp only [show m < n + 1 by omega, ↓reduceIte] at hsum
          rw [Fin.sum_univ_succAbove _ j₀, hth0, zero_add] at hsum
          have hs1 := Finset.add_sum_erase Finset.univ
            (fun k => f .theta (.right (j₀.succAbove k))) (Finset.mem_univ k₀)
          have hs2 := Finset.add_sum_erase Finset.univ
            (fun k => if k = k₀ then 0 else f .theta (.right (j₀.succAbove k))) (Finset.mem_univ k₀)
          have heq : ∑ k ∈ Finset.univ.erase k₀,
              (if k = k₀ then 0 else f .theta (.right (j₀.succAbove k))) =
              ∑ k ∈ Finset.univ.erase k₀, f .theta (.right (j₀.succAbove k)) :=
            Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
          simp only [↓reduceIte, zero_add] at hs2
          rw [heq] at hs2
          have hnat : ∑ k : Fin n, (if k = k₀ then 0 else f .theta (.right (j₀.succAbove k))) =
              n - m := by omega
          have hcast : ∑ k : Fin n,
              ((if k = k₀ then 0 else f .theta (.right (j₀.succAbove k)) : ℕ) : ℤ) =
              ((n - m : ℕ) : ℤ) := by exact_mod_cast hnat
          rw [hcast, sub_self] }

/-- **Optimality of Problem B, Case 2 (Leaf Deletion)**: when deleting a leaf at `j₀` (`wR j₀ = 1`,
`d i j₀ = wL i - 1` with `1 ≤ wL i` and `d i j + 2 ≤ wL i + wR j`), `restoreDeleteLeaf` produces an
exact minimum-cost flow directly in `O(m + n)` time. -/
theorem restoreDeleteLeaf_isMinCost {m n : ℕ}
    {d : Fin m → Fin (n + 1) → ℕ} {wL : Fin m → ℕ} {wR : Fin (n + 1) → ℕ}
    (j₀ : Fin (n + 1)) (hwR0 : wR j₀ = 1) (hd0 : ∀ i, d i j₀ = wL i - 1)
    (hwL : ∀ i, 1 ≤ wL i) (hle : ∀ i j, d i j + 2 ≤ wL i + wR j)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost) :
    (restoreDeleteLeaf j₀ f).IsMinCost := by
  intro g
  let eR : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun j =>
        if h : j = j₀ then Fin.last n
        else (Fin.exists_succAbove_eq h).choose.castSucc
      invFun := fun j =>
        if h : j.1 < n then j₀.succAbove ⟨j.1, h⟩ else j₀
      left_inv := fun j => by
        by_cases h : j = j₀
        · simp [h]
        · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta]
          exact (Fin.exists_succAbove_eq h).choose_spec
      right_inv := fun j => by
        by_cases h : j.1 < n
        · simp only [h, ↓reduceDIte, Fin.succAbove_ne, ↓reduceDIte]
          have hspec := (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ ⟨j.1, h⟩)).choose_spec
          have heq := Fin.succAbove_right_injective hspec
          rw [heq]; exact Fin.ext rfl
        · have hj : j = Fin.last n := Fin.ext (by
            have := j.2; simp only [Fin.val_last]; omega)
          simp [hj] }
  have hcost_ext : f.totalCost ≤
      if n + 1 ≤ m then g.totalCost - 1 else g.totalCost + 1 := by
    let gIns := restoreInsertLeaf (fun i => wL i - 1) 1 g
    have hgIns_cost : gIns.totalCost = if n < m then g.totalCost - 1 else g.totalCost + 1 :=
      totalCost_restoreInsertLeaf_leaf hwL g
    have hM := minForestMappingCost_congr_equiv (Equiv.refl (Fin m)) eR
      (appendCol (deleteCol d j₀) (fun i => wL i - 1)) wL (appendWeight (deleteWeight wR j₀) 1)
    have hEqD : (fun i j => appendCol (deleteCol d j₀) (fun i => wL i - 1) i (eR j)) = d := by
      funext i j
      by_cases hj : j = j₀
      · subst hj
        have he : eR j = Fin.last n := by simp [eR]
        rw [he, appendCol_last, hd0 i]
      · have he : eR j = (Fin.exists_succAbove_eq hj).choose.castSucc := by simp [eR, hj]
        rw [he, appendCol_castSucc, deleteCol, (Fin.exists_succAbove_eq hj).choose_spec]
    have hEqW : (fun j => appendWeight (deleteWeight wR j₀) 1 (eR j)) = wR := by
      funext j
      by_cases hj : j = j₀
      · subst hj
        have he : eR j = Fin.last n := by simp [eR]
        rw [he, appendWeight_last, hwR0]
      · have he : eR j = (Fin.exists_succAbove_eq hj).choose.castSucc := by simp [eR, hj]
        rw [he, appendWeight_castSucc, deleteWeight, (Fin.exists_succAbove_eq hj).choose_spec]
    simp only [Equiv.refl_apply, hEqD, hEqW] at hM
    have hf_min := (isMinCost_iff_totalCost_eq_minForestMappingCost
      (fun i j => by have := hle i j; omega) f).mp hf
    have hg_ge : (minForestMappingCost (appendCol (deleteCol d j₀) (fun i => wL i - 1)) wL
        (appendWeight (deleteWeight wR j₀) 1) : ℤ) ≤ gIns.totalCost := by
      rw [totalCost_eq_toForestMapping_cost]
      exact Int.ofNat_le.mpr (minForestMappingCost_le _ _ _ _)
    rw [← hM, ← hf_min] at hg_ge
    by_cases hge : n + 1 ≤ m
    · have hnm : n < m := by omega
      simp only [hge, ↓reduceIte]
      simp only [hnm, ↓reduceIte] at hgIns_cost
      omega
    · have hnm : ¬ n < m := by omega
      simp only [hge, ↓reduceIte]
      simp only [hnm, ↓reduceIte] at hgIns_cost
      omega
  by_cases hge : n + 1 ≤ m
  · simp only [hge, ↓reduceIte] at hcost_ext
    have hdel : (restoreDeleteLeaf j₀ f).totalCost = f.totalCost + 1 := by
      rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
      simp only [restoreDeleteLeaf, hge, ↓reduceDIte, deleteCol, deleteWeight]
      have hth0 : f .theta (.right j₀) = 0 := forestFlow_theta_right_zero_of_le f (by omega) j₀
      have hR0 : ∀ j : Fin (n + 1), f .theta (.right j) = 0 :=
        forestFlow_theta_right_zero_of_le f (by omega)
      set i₀ := findMatchedLeft f j₀ (by omega)
      have hi₀ : f (.left i₀) (.right j₀) = 1 := findMatchedLeft_spec f j₀ (by omega) hth0
      have hi₀_th : f (.left i₀) .theta = 0 := by
        have hL := forestFlow_left_sum f i₀
        rw [Fin.sum_univ_succAbove _ j₀] at hL; omega
      have hother_j0 : ∀ i : Fin m, i ≠ i₀ → f (.left i) (.right j₀) = 0 := fun i hi => by
        have hR := forestFlow_right_sum f j₀
        have h2le : f (.left i) (.right j₀) + f (.left i₀) (.right j₀) ≤
            ∑ r : Fin m, f (.left r) (.right j₀) := by
          have hs := Finset.sum_le_sum_of_subset (f := fun r => f (.left r) (.right j₀))
            (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
          rwa [Finset.sum_pair hi] at hs
        omega
      have hP : ∑ i : Fin m, ∑ j : Fin (n + 1), (f (.left i) (.right j) : ℤ) * (d i j : ℤ) =
          (∑ i : Fin m, ∑ k : Fin n,
            (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ)) +
          ((wL i₀ : ℤ) - 1) := by
        have hsplit : ∀ i : Fin m,
            ∑ j : Fin (n + 1), (f (.left i) (.right j) : ℤ) * (d i j : ℤ) =
            (f (.left i) (.right j₀) : ℤ) * (d i j₀ : ℤ) +
            ∑ k : Fin n, (f (.left i) (.right (j₀.succAbove k)) : ℤ) *
              (d i (j₀.succAbove k) : ℤ) :=
          fun i => Fin.sum_univ_succAbove _ j₀
        simp only [hsplit, Finset.sum_add_distrib]
        have hj0_sum : ∑ i : Fin m, (f (.left i) (.right j₀) : ℤ) * (d i j₀ : ℤ) =
            (wL i₀ : ℤ) - 1 := by
          rw [Finset.sum_eq_single i₀]
          · rw [hi₀, hd0 i₀]; have := hwL i₀; omega
          · intro i _ hi; simp [hother_j0 i hi]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        linarith
      have hL : ∑ i : Fin m, ((if i = i₀ then 1 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ) =
          (∑ i : Fin m, (f (.left i) .theta : ℤ) * (wL i : ℤ)) + (wL i₀ : ℤ) := by
        have hs1 := Finset.add_sum_erase Finset.univ
          (fun i => (f (.left i) .theta : ℤ) * (wL i : ℤ)) (Finset.mem_univ i₀)
        have hs2 := Finset.add_sum_erase Finset.univ
          (fun i => ((if i = i₀ then 1 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ))
          (Finset.mem_univ i₀)
        have heq : ∑ i ∈ Finset.univ.erase i₀,
            ((if i = i₀ then 1 else f (.left i) .theta : ℕ) : ℤ) * (wL i : ℤ) =
            ∑ i ∈ Finset.univ.erase i₀, (f (.left i) .theta : ℤ) * (wL i : ℤ) :=
          Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        simp only [↓reduceIte, Nat.cast_one, one_mul] at hs2
        rw [heq] at hs2
        rw [hi₀_th, Nat.cast_zero, zero_mul, zero_add] at hs1
        linarith
      simp only [hP, hL, hR0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      ring
    omega
  · simp only [hge, ↓reduceIte] at hcost_ext
    have hdel : (restoreDeleteLeaf j₀ f).totalCost ≤ f.totalCost - 1 := by
      by_cases hth : f .theta (.right j₀) = 1
      · rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
        simp only [restoreDeleteLeaf, hge, hth, ↓reduceDIte, deleteCol, deleteWeight]
        have hL0 : ∀ i : Fin m, f (.left i) .theta = 0 :=
          forestFlow_left_theta_zero_of_le f (by omega)
        have hj0_0 : ∀ i : Fin m, f (.left i) (.right j₀) = 0 := fun i => by
          have hR := forestFlow_right_sum f j₀
          have hle_i : f (.left i) (.right j₀) ≤ ∑ r : Fin m, f (.left r) (.right j₀) :=
            Finset.single_le_sum (f := fun r => f (.left r) (.right j₀))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hP : ∑ i : Fin m, ∑ j : Fin (n + 1), (f (.left i) (.right j) : ℤ) * (d i j : ℤ) =
            ∑ i : Fin m, ∑ k : Fin n,
              (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_succAbove _ j₀, hj0_0 i]; simp
        have hR : ∑ j : Fin (n + 1), (f .theta (.right j) : ℤ) * (wR j : ℤ) =
            1 + ∑ k : Fin n, (f .theta (.right (j₀.succAbove k)) : ℤ) *
              (wR (j₀.succAbove k) : ℤ) := by
          rw [Fin.sum_univ_succAbove _ j₀, hth, hwR0]; simp
        simp only [hP, hR, hL0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        omega
      · rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
        simp only [restoreDeleteLeaf, hge, hth, ↓reduceDIte, deleteCol, deleteWeight]
        have hth0 : f .theta (.right j₀) = 0 := by
          have hle := forestFlow_theta_right_le f j₀
          simp only [show m < n + 1 by omega, ↓reduceIte] at hle; omega
        have hm_pos : 0 < m := by
          by_contra h0; have hm0 : m = 0 := by omega
          have hR := forestFlow_right_sum f j₀; subst hm0; simp [hth0] at hR
        have hn_pos : 0 < n := by omega
        set i₀ := findMatchedLeft f j₀ hm_pos
        set k₀ := pickMinSatRight f j₀ i₀ hn_pos
        have hi₀ : f (.left i₀) (.right j₀) = 1 := findMatchedLeft_spec f j₀ hm_pos hth0
        have hk₀ : f .theta (.right (j₀.succAbove k₀)) = 1 :=
          pickMinSatRight_sat f j₀ i₀ (by omega) hth0 hn_pos
        have hL0 : ∀ i : Fin m, f (.left i) .theta = 0 :=
          forestFlow_left_theta_zero_of_le f (by omega)
        have hother_j0 : ∀ i : Fin m, i ≠ i₀ → f (.left i) (.right j₀) = 0 := fun i hi => by
          have hR := forestFlow_right_sum f j₀
          have h2le : f (.left i) (.right j₀) + f (.left i₀) (.right j₀) ≤
              ∑ r : Fin m, f (.left r) (.right j₀) := by
            have hs := Finset.sum_le_sum_of_subset (f := fun r => f (.left r) (.right j₀))
              (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
            rwa [Finset.sum_pair hi] at hs
          omega
        have hk₀_zero : f (.left i₀) (.right (j₀.succAbove k₀)) = 0 := by
          have hR := forestFlow_right_sum f (j₀.succAbove k₀)
          have hle_i : f (.left i₀) (.right (j₀.succAbove k₀)) ≤
              ∑ r : Fin m, f (.left r) (.right (j₀.succAbove k₀)) :=
            Finset.single_le_sum (f := fun r => f (.left r) (.right (j₀.succAbove k₀)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        have hP_old : ∑ i : Fin m, ∑ j : Fin (n + 1), (f (.left i) (.right j) : ℤ) * (d i j : ℤ) =
            (∑ i : Fin m, ∑ k : Fin n,
              (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ)) +
            ((wL i₀ : ℤ) - 1) := by
          have hsplit : ∀ i : Fin m,
              ∑ j : Fin (n + 1), (f (.left i) (.right j) : ℤ) * (d i j : ℤ) =
              (f (.left i) (.right j₀) : ℤ) * (d i j₀ : ℤ) +
              ∑ k : Fin n, (f (.left i) (.right (j₀.succAbove k)) : ℤ) *
                (d i (j₀.succAbove k) : ℤ) :=
            fun i => Fin.sum_univ_succAbove _ j₀
          simp only [hsplit, Finset.sum_add_distrib]
          have hj0_sum : ∑ i : Fin m, (f (.left i) (.right j₀) : ℤ) * (d i j₀ : ℤ) =
              (wL i₀ : ℤ) - 1 := by
            rw [Finset.sum_eq_single i₀]
            · rw [hi₀, hd0 i₀]; have := hwL i₀; omega
            · intro i _ hi; simp [hother_j0 i hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          linarith
        have hP_new :
            ∑ i : Fin m, ∑ k : Fin n,
              ((if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) *
                (d i (j₀.succAbove k) : ℤ) =
            (∑ i : Fin m, ∑ k : Fin n,
              (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ)) +
            (d i₀ (j₀.succAbove k₀) : ℤ) := by
          have hs1 := Finset.add_sum_erase Finset.univ
            (fun i => ∑ k : Fin n,
              ((if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) *
                (d i (j₀.succAbove k) : ℤ)) (Finset.mem_univ i₀)
          have hs2 := Finset.add_sum_erase Finset.univ
            (fun i => ∑ k : Fin n,
              (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ))
            (Finset.mem_univ i₀)
          have heq_i : ∑ i ∈ Finset.univ.erase i₀, ∑ k : Fin n,
              ((if i = i₀ ∧ k = k₀ then 1 else f (.left i) (.right (j₀.succAbove k)) : ℕ) : ℤ) *
                (d i (j₀.succAbove k) : ℤ) =
              ∑ i ∈ Finset.univ.erase i₀, ∑ k : Fin n,
                (f (.left i) (.right (j₀.succAbove k)) : ℤ) * (d i (j₀.succAbove k) : ℤ) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => by
              simp [(Finset.mem_erase.mp hi).1]
          have heq_k : ∑ k : Fin n,
              ((if i₀ = i₀ ∧ k = k₀ then 1 else f (.left i₀) (.right (j₀.succAbove k)) : ℕ) : ℤ) *
                (d i₀ (j₀.succAbove k) : ℤ) =
              (∑ k : Fin n, (f (.left i₀) (.right (j₀.succAbove k)) : ℤ) *
                (d i₀ (j₀.succAbove k) : ℤ)) + (d i₀ (j₀.succAbove k₀) : ℤ) := by
            simp only [true_and]
            have hk1 := Finset.add_sum_erase Finset.univ
              (fun k => ((if k = k₀ then 1 else
                f (.left i₀) (.right (j₀.succAbove k)) : ℕ) : ℤ) * (d i₀ (j₀.succAbove k) : ℤ))
              (Finset.mem_univ k₀)
            have hk2 := Finset.add_sum_erase Finset.univ
              (fun k => (f (.left i₀) (.right (j₀.succAbove k)) : ℤ) *
                (d i₀ (j₀.succAbove k) : ℤ))
              (Finset.mem_univ k₀)
            have hrest : ∑ k ∈ Finset.univ.erase k₀,
                ((if k = k₀ then 1 else
                  f (.left i₀) (.right (j₀.succAbove k)) : ℕ) : ℤ) * (d i₀ (j₀.succAbove k) : ℤ) =
                ∑ k ∈ Finset.univ.erase k₀,
                  (f (.left i₀) (.right (j₀.succAbove k)) : ℤ) * (d i₀ (j₀.succAbove k) : ℤ) :=
              Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
            simp only [↓reduceIte, Nat.cast_one, one_mul] at hk1
            rw [hrest] at hk1
            rw [hk₀_zero, Nat.cast_zero, zero_mul, zero_add] at hk2
            linarith
          rw [heq_i, heq_k] at hs1
          linarith
        have hR_new : ∑ k : Fin n,
            ((if k = k₀ then 0 else f .theta (.right (j₀.succAbove k)) : ℕ) : ℤ) *
              (wR (j₀.succAbove k) : ℤ) =
            (∑ j : Fin (n + 1), (f .theta (.right j) : ℤ) * (wR j : ℤ)) -
            (wR (j₀.succAbove k₀) : ℤ) := by
          rw [Fin.sum_univ_succAbove _ j₀, hth0, Nat.cast_zero, zero_mul, zero_add]
          have hk1 := Finset.add_sum_erase Finset.univ
            (fun k => ((if k = k₀ then 0 else f .theta (.right (j₀.succAbove k)) : ℕ) : ℤ) *
              (wR (j₀.succAbove k) : ℤ)) (Finset.mem_univ k₀)
          have hk2 := Finset.add_sum_erase Finset.univ
            (fun k => (f .theta (.right (j₀.succAbove k)) : ℤ) * (wR (j₀.succAbove k) : ℤ))
            (Finset.mem_univ k₀)
          have hrest : ∑ k ∈ Finset.univ.erase k₀,
              ((if k = k₀ then 0 else f .theta (.right (j₀.succAbove k)) : ℕ) : ℤ) *
                (wR (j₀.succAbove k) : ℤ) =
              ∑ k ∈ Finset.univ.erase k₀,
                (f .theta (.right (j₀.succAbove k)) : ℤ) * (wR (j₀.succAbove k) : ℤ) :=
            Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
          simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add] at hk1
          rw [hrest] at hk1
          rw [hk₀, Nat.cast_one, one_mul] at hk2
          linarith
        have hbound := hle i₀ (j₀.succAbove k₀)
        simp only [hP_old, hP_new, hR_new, hL0, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero]
        omega
    omega

/-- **Compiling Witness for `main.tex:484` Sign Typo (Problem B, Case 2, bullet 1)**:
when `m = 2, n = 0` (`n + 1 = 1 ≤ m`) and the unique right leaf `j₀ = 0` is deleted from a flow
routing `(.left 0, .right 0) = 1` and `(.left 0, .theta) = 0`, EVERY feasible flow `f'` on the
post-deletion network MUST satisfy `f' (.left 0) .theta = 1` (incrementing, not decrementing, the
flow on `(i, θ)`). -/
theorem problemB_case2a_requires_increment :
    let d : Fin 2 → Fin 1 → ℕ := fun _ _ => 0
    let wL : Fin 2 → ℕ := fun _ => 1
    let wR : Fin 1 → ℕ := fun _ => 1
    ∀ (f' : (forestCostNetwork (deleteCol d 0) wL (deleteWeight wR 0)).Flow),
      f' (.left 0) .theta = 1 ∧ f' (.left 1) .theta = 1 := by
  intro d wL wR f'
  have h0 := forestFlow_left_sum f' 0
  have h1 := forestFlow_left_sum f' 1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0 h1
  exact ⟨h0, h1⟩

end Papers.arxiv_2308_10861
