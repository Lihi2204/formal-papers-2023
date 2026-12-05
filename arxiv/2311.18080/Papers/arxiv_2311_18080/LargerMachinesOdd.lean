module

/-
Source paper attribution (CC BY 4.0):
  Title: Variations on Keeler's Theorem
  Authors: Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Copyright (c) 2023 Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Source: https://arxiv.org/abs/2311.18080
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
    provided without warranties.
  Modifications: Adapted and formalized in Lean 4 for Formal Papers;
    no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2311_18080.Basic

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Section 3.1: Mind Swapping Machines of Odd Sizes

This module formalizes Section 3.1 (Lemmas 3.2–3.4 and Theorem 3.5) and shared cycle-cancellation
infrastructure for Section 3 of *Variations on Keeler's Theorem* (`arXiv:2311.18080`).

## Main declarations

* `largerMachineOutsiders`: outsider count $d(m)$ in Theorem 1.2 / Theorem 3.1.
* `formPerm_append_comm` and `formPerm_cancel_mid`: cyclic rotation and shared-prefix cancellation
  identities for `List.formPerm`.
* `three_cycle_lemma`: Lemma 3.2 (`\label{three-cycle-lemma}`, `keeler.tex` lines 774–781).
* `mCycleSubgroup_normal`: Lemma 3.3 (`\label{H_m_normal_lemma}`, `keeler.tex` lines 792–794).
* `mCycleSubgroup_eq_alternating_iff_odd`: Lemma 3.4 (`\label{H_m_A_n_odd}`,
  `keeler.tex` lines 807–809).
* `odd_thm`: Theorem 3.5 (`\label{odd_thm}`, `keeler.tex` lines 827–836).
-/

public section

open scoped List

namespace Papers.arxiv_2311_18080

section OutsiderCount

/-- Number of outsiders $d$ required in Theorem 1.2 / Theorem 3.1 (`\label{main-n-theorem}`):
$m - 2$ when $m$ is odd, and $3(m/2 - 1)$ when $m$ is even. -/
@[expose]
def largerMachineOutsiders (m : ℕ) : ℕ :=
  if m % 2 = 1 then m - 2 else 3 * (m / 2 - 1)

/-- Unfolding lemma for `largerMachineOutsiders`. -/
theorem largerMachineOutsiders_def (m : ℕ) :
    largerMachineOutsiders m = if m % 2 = 1 then m - 2 else 3 * (m / 2 - 1) :=
  rfl

/-- For odd $m$, `largerMachineOutsiders m = m - 2`. -/
@[simp]
theorem largerMachineOutsiders_of_odd {m : ℕ} (hm : Odd m) :
    largerMachineOutsiders m = m - 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [largerMachineOutsiders, hmod]

/-- For even $m$, `largerMachineOutsiders m = 3 * (m / 2 - 1)`. -/
@[simp]
theorem largerMachineOutsiders_of_even {m : ℕ} (hm : Even m) :
    largerMachineOutsiders m = 3 * (m / 2 - 1) := by
  obtain ⟨k, rfl⟩ := hm
  have hmod : (k + k) % 2 = 0 := by omega
  simp [largerMachineOutsiders, hmod]

end OutsiderCount

section FormPermCancellation

private theorem formPerm_append_singleton_gen {α : Type*} [DecidableEq α]
    {a : α} {rest : List α} {b : α}
    (hnodup : ((a :: rest) ++ [b]).Nodup) :
    ((a :: rest) ++ [b]).formPerm = Equiv.swap a b * (a :: rest).formPerm := by
  induction rest generalizing a with
  | nil =>
    simp [Equiv.swap_comm]
  | cons c tail ih =>
    have hnodup' : ((c :: tail) ++ [b]).Nodup := (List.nodup_cons.mp hnodup).2
    have hmem_head : a ∉ (c :: tail) ++ [b] := (List.nodup_cons.mp hnodup).1
    have hac : a ≠ c := fun h => hmem_head (by simp [h])
    have hab : a ≠ b := fun h => hmem_head (by simp [h])
    have hcb : c ≠ b := by
      have hm := (List.nodup_cons.mp hnodup').1
      exact fun h => hm (by simp [h])
    simp only [List.cons_append] at ih ⊢
    rw [List.formPerm_cons_cons, ih hnodup', List.formPerm_cons_cons, ← mul_assoc, ← mul_assoc]
    congr 1
    clear hnodup hnodup' hmem_head ih tail
    ext z
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    grind

/-- Cyclic rotation invariance for `List.formPerm (l₁ ++ l₂)` when `(l₁ ++ l₂).Nodup`. -/
theorem formPerm_append_comm {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    (l₁ ++ l₂).formPerm = (l₂ ++ l₁).formPerm :=
  List.formPerm_eq_of_isRotated h List.isRotated_append

/-- Master telescopic cancellation lemma for cycle products sharing an anchor `a` and a reversed
intermediate block `u`. -/
theorem formPerm_cancel_mid {α : Type*} [DecidableEq α]
    {a : α} {u p q : List α} (hp : p ≠ [])
    (hnodup_p : (a :: (u ++ p)).Nodup)
    (hnodup_q : (a :: (q ++ u)).Nodup) :
    (a :: (u.reverse ++ p)).formPerm * ((a :: q) ++ u).formPerm =
      (a :: p).formPerm * (a :: q).formPerm := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton us x ih =>
    have hnodup_p_us : (a :: (us ++ p)).Nodup := by
      refine hnodup_p.sublist ?_
      simp only [List.cons_sublist_cons, List.append_assoc]
      exact ((List.nil_sublist [x]).append_right p).append_left us
    have hnodup_q_us : (a :: (q ++ us)).Nodup := by
      refine hnodup_q.sublist ?_
      simp only [List.cons_sublist_cons, ← List.append_assoc]
      exact List.sublist_append_left (q ++ us) [x]
    have hnodup_left_rot : ((us.reverse ++ p) ++ [a, x]).Nodup := by
      have hperm : ((us.reverse ++ p) ++ [a, x]) ~ (a :: ((us ++ [x]) ++ p)) := by
        calc
          ((us.reverse ++ p) ++ [a, x]) ~ ([a, x] ++ (us.reverse ++ p)) := List.perm_append_comm
          _ = a :: x :: (us.reverse ++ p) := rfl
          _ ~ a :: ((us ++ [x]).reverse ++ p) := by simp
          _ ~ a :: ((us ++ [x]) ++ p) :=
            List.Perm.cons a (List.reverse_perm (us ++ [x]) |>.append_right p)
      exact hperm.symm.nodup_iff.mp hnodup_p
    have hnodup_left : (a :: x :: (us.reverse ++ p)).Nodup :=
      List.perm_append_comm.symm.nodup_iff.mpr hnodup_left_rot
    have hleft :
        (a :: ((us ++ [x]).reverse ++ p)).formPerm =
          (a :: (us.reverse ++ p)).formPerm * Equiv.swap a x := by
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      have hrot1 : (a :: x :: (us.reverse ++ p)).formPerm =
          ((us.reverse ++ p) ++ [a, x]).formPerm := by
        simpa using formPerm_append_comm (l₁ := [a, x]) (l₂ := us.reverse ++ p) hnodup_left
      have hnodup_mid : ((us.reverse ++ p) ++ [a]).Nodup :=
        hnodup_left_rot.sublist (by simp)
      have hrot2 : ((us.reverse ++ p) ++ [a]).formPerm =
          (a :: (us.reverse ++ p)).formPerm :=
        formPerm_append_comm (l₁ := us.reverse ++ p) (l₂ := [a]) hnodup_mid
      rw [hrot1, List.formPerm_append_pair, hrot2]
    have hnodup_right : (((a :: q) ++ us) ++ [x]).Nodup := by
      simpa [List.cons_append, List.append_assoc] using hnodup_q
    have hright :
        ((a :: q) ++ (us ++ [x])).formPerm =
          Equiv.swap a x * ((a :: q) ++ us).formPerm := by
      rw [← List.append_assoc]
      exact formPerm_append_singleton_gen hnodup_right
    have _ := hp
    rw [hleft, hright, mul_assoc, ← mul_assoc (Equiv.swap a x), Equiv.swap_mul_self, one_mul]
    exact ih hnodup_p_us hnodup_q_us

end FormPermCancellation

section Lemmas32To34

/-- Core list identity for Lemma 3.2 (`\label{three-cycle-lemma}`):
$(a_1\; a_3\; xs)(a_3\; a_2\; xs^{\mathrm{rev}}) = (a_1\; a_2\; a_3)^{-1}$. -/
theorem formPerm_three_cycle_inv_with_outsiders {α : Type*} [DecidableEq α]
    {a₁ a₂ a₃ : α} {xs : List α}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hxs : xs.Nodup) (hdisj : ∀ x ∈ xs, x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ a₃) :
    (a₁ :: a₃ :: xs).formPerm * (a₃ :: a₂ :: xs.reverse).formPerm =
      ([a₁, a₂, a₃] : List α).formPerm⁻¹ := by
  have hnodup_left : ([a₁] ++ (a₃ :: xs)).Nodup := by
    rw [List.singleton_append, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hxs⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨ha₁₃, fun hx => (hdisj a₁ hx).1 rfl⟩
    · exact fun hx => (hdisj a₃ hx).2.2 rfl
  have hrot : (a₁ :: a₃ :: xs).formPerm = (a₃ :: (xs ++ [a₁])).formPerm := by
    simpa using formPerm_append_comm (l₁ := [a₁]) (l₂ := a₃ :: xs) hnodup_left
  have hnodup_p : (a₃ :: (xs.reverse ++ [a₁])).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_reverse.mpr hxs, List.nodup_singleton _, ?_⟩
    · simp only [List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
      exact ⟨fun hx => (hdisj a₃ hx).2.2 rfl, ha₁₃.symm⟩
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_reverse] at hx
      rw [List.mem_singleton] at hy
      subst hy
      exact (hdisj x hx).1 rfl
  have hnodup_q : (a₃ :: ([a₂] ++ xs.reverse)).Nodup := by
    rw [List.singleton_append, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_reverse.mpr hxs⟩
    · simp only [List.mem_cons, List.mem_reverse, not_or]
      exact ⟨ha₂₃.symm, fun hx => (hdisj a₃ hx).2.2 rfl⟩
    · intro hx
      exact (hdisj a₂ (List.mem_reverse.mp hx)).2.1 rfl
  have hcancel := formPerm_cancel_mid (a := a₃) (u := xs.reverse) (p := [a₁]) (q := [a₂])
    (by simp) hnodup_p hnodup_q
  simp only [List.reverse_reverse] at hcancel
  rw [hrot]
  have hrhs : (a₃ :: a₂ :: xs.reverse) = ((a₃ :: [a₂]) ++ xs.reverse) := rfl
  rw [hrhs, hcancel]
  have hrev3 : ([a₁, a₂, a₃] : List α).reverse = [a₃, a₂, a₁] := rfl
  rw [← formPerm_reverse_eq_inv, hrev3]
  simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one]
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- Explicit two-element list of $m$-cycles inverting a 3-cycle `[a₁, a₂, a₃].formPerm` using a
given list `xs` of $m - 2$ outsiders. -/
@[expose]
def invThreeCycleList {n d : ℕ} (xs : List (Fin (n + d))) (a₁ a₂ a₃ : Fin n) :
    List (Equiv.Perm (Fin (n + d))) :=
  [(Fin.castAdd d a₁ :: Fin.castAdd d a₃ :: xs).formPerm,
    (Fin.castAdd d a₃ :: Fin.castAdd d a₂ :: xs.reverse).formPerm]

private theorem invThreeCycleList_props {n d m : ℕ} {xs : List (Fin (n + d))}
    (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2) (hm : 3 ≤ m)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j)
    {a₁ a₂ a₃ : Fin n} (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) :
    (invThreeCycleList xs a₁ a₂ a₃).prod = embedPerm n d ([a₁, a₂, a₃] : List (Fin n)).formPerm⁻¹ ∧
      (∀ μ ∈ invThreeCycleList xs a₁ a₂ a₃,
        μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
      ((invThreeCycleList xs a₁ a₂ a₃).map Equiv.Perm.support) =
        [{Fin.castAdd d a₁, Fin.castAdd d a₃} ∪ xs.toFinset,
          {Fin.castAdd d a₃, Fin.castAdd d a₂} ∪ xs.toFinset] := by
  have hcast_ne : ∀ b : Fin n, ∀ x ∈ xs, x ≠ Fin.castAdd d b := by
    intro b x hx h
    obtain ⟨j, rfl⟩ := hxs_out x hx
    have hval := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have ha₁₂' : Fin.castAdd d a₁ ≠ Fin.castAdd d a₂ := (Fin.castAdd_injective n d).ne ha₁₂
  have ha₁₃' : Fin.castAdd d a₁ ≠ Fin.castAdd d a₃ := (Fin.castAdd_injective n d).ne ha₁₃
  have ha₂₃' : Fin.castAdd d a₂ ≠ Fin.castAdd d a₃ := (Fin.castAdd_injective n d).ne ha₂₃
  have hn1 : (Fin.castAdd d a₁ :: Fin.castAdd d a₃ :: xs).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, fun h => hcast_ne a₃ _ h rfl, hxs_nodup⟩
    simp only [List.mem_cons, not_or]
    exact ⟨ha₁₃', fun h => hcast_ne a₁ _ h rfl⟩
  have hn2 : (Fin.castAdd d a₃ :: Fin.castAdd d a₂ :: xs.reverse).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, fun h => hcast_ne a₂ _ (List.mem_reverse.mp h) rfl,
      List.nodup_reverse.mpr hxs_nodup⟩
    simp only [List.mem_cons, List.mem_reverse, not_or]
    exact ⟨ha₂₃'.symm, fun h => hcast_ne a₃ _ h rfl⟩
  have hxs_nonempty : xs ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hxs_len
    omega
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil xs hxs_nonempty
  obtain ⟨j₀, rfl⟩ := hxs_out x₀ hx₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [invThreeCycleList, List.prod_cons, List.prod_nil, mul_one]
    rw [formPerm_three_cycle_inv_with_outsiders ha₁₂' ha₁₃' ha₂₃' hxs_nodup
      (fun x hx => ⟨hcast_ne a₁ x hx, hcast_ne a₂ x hx, hcast_ne a₃ x hx⟩)]
    rw [map_inv, embedPerm_formPerm]
    rfl
  · intro μ hμ
    simp only [invThreeCycleList, List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl
    · refine ⟨isCycle_formPerm_of_nodup hn1 (by simp), ?_, ?_⟩
      · rw [card_support_formPerm hn1 (by simp)]
        simp [hxs_len]
        omega
      · rw [notMem_range_embedPerm_iff]
        refine ⟨j₀, ?_⟩
        rw [← Equiv.Perm.mem_support, support_formPerm_eq_toFinset hn1 (by simp),
          List.mem_toFinset]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx₀)
    · refine ⟨isCycle_formPerm_of_nodup hn2 (by simp), ?_, ?_⟩
      · rw [card_support_formPerm hn2 (by simp)]
        simp [hxs_len]
        omega
      · rw [notMem_range_embedPerm_iff]
        refine ⟨j₀, ?_⟩
        rw [← Equiv.Perm.mem_support, support_formPerm_eq_toFinset hn2 (by simp),
          List.mem_toFinset]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr hx₀))
  · simp only [invThreeCycleList, List.map_cons, List.map_nil]
    rw [support_formPerm_eq_toFinset hn1 (by simp), support_formPerm_eq_toFinset hn2 (by simp)]
    congr 1
    · ext z
      simp
    · congr 1
      ext z
      simp

/-- Lemma 3.2 (`\label{three-cycle-lemma}`, `keeler.tex` lines 774–781): for $m \ge 3$, $n \ge m$,
and any $3$-cycle $\tau \in S_n$, there exist $\mu_1, \mu_2 \in S_{n+(m-2)} \setminus S_n$ such
that $\tau^{-1} = \mu_1 \mu_2$ and $\mu_1, \mu_2$ are $m$-cycles permuting distinct $m$-element
sets. -/
theorem three_cycle_lemma {m n : ℕ} (hm : 3 ≤ m) (_hn : m ≤ n)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsThreeCycle) :
    ∃ μ₁ μ₂ : Equiv.Perm (Fin (n + (m - 2))),
      μ₁ ∉ (embedPerm n (m - 2)).range ∧
        μ₂ ∉ (embedPerm n (m - 2)).range ∧
        embedPerm n (m - 2) τ⁻¹ = μ₁ * μ₂ ∧
        μ₁.IsCycle ∧ μ₂.IsCycle ∧
        μ₁.support.card = m ∧ μ₂.support.card = m ∧
        μ₁.support ≠ μ₂.support := by
  have hcyc : τ.IsCycle := hτ.isCycle
  obtain ⟨x, hx⟩ := hcyc.nonempty_support
  let l := τ.toList x
  have hl_nodup : l.Nodup := Equiv.Perm.nodup_toList τ x
  have hl_len : l.length = 3 := by
    rw [Equiv.Perm.length_toList, hcyc.cycleOf_eq (Equiv.Perm.mem_support.mp hx)]
    exact hτ.card_support
  have hl_fp : l.formPerm = τ := by
    rw [Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq (Equiv.Perm.mem_support.mp hx)]
  rcases l with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩
  · simp at hl_len
  · simp at hl_len
  · simp at hl_len
  · let xs : List (Fin (n + (m - 2))) := List.ofFn (Fin.natAdd n)
    have hxs_nodup : xs.Nodup :=
      List.nodup_ofFn.mpr (Fin.natAdd_injective (m - 2) n)
    have hxs_len : xs.length = m - 2 := List.length_ofFn
    have hxs_out : ∀ y ∈ xs, ∃ j : Fin (m - 2), y = Fin.natAdd n j := by
      intro y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact ⟨j, rfl⟩
    have ha₁₂ : a₁ ≠ a₂ := fun h => (List.nodup_cons.mp hl_nodup).1 (by simp [h])
    have ha₁₃ : a₁ ≠ a₃ := fun h => (List.nodup_cons.mp hl_nodup).1 (by simp [h])
    have ha₂₃ : a₂ ≠ a₃ :=
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp hl_nodup).2).1 (by simp [h])
    obtain ⟨hprod, hmem, hsupp⟩ :=
      invThreeCycleList_props hxs_nodup hxs_len hm hxs_out ha₁₂ ha₁₃ ha₂₃
    let μ₁ := (Fin.castAdd (m - 2) a₁ :: Fin.castAdd (m - 2) a₃ :: xs).formPerm
    let μ₂ := (Fin.castAdd (m - 2) a₃ :: Fin.castAdd (m - 2) a₂ :: xs.reverse).formPerm
    have h1 := hmem μ₁ (by simp [invThreeCycleList, μ₁])
    have h2 := hmem μ₂ (by simp [invThreeCycleList, μ₂])
    refine ⟨μ₁, μ₂, h1.2.2, h2.2.2, ?_, h1.1, h2.1, h1.2.1, h2.2.1, ?_⟩
    · rw [← hl_fp]
      simpa [invThreeCycleList, μ₁, μ₂] using hprod.symm
    · intro hsup_eq
      have h1_mem : Fin.castAdd (m - 2) a₁ ∈ μ₁.support := by
        have hmap := congrArg (fun L => L.head?) hsupp
        simp only [invThreeCycleList, List.map_cons, List.head?_cons, Option.some.injEq] at hmap
        change Fin.castAdd (m - 2) a₁ ∈
          ((Fin.castAdd (m - 2) a₁ :: Fin.castAdd (m - 2) a₃ :: xs).formPerm).support
        rw [hmap]
        simp
      rw [hsup_eq] at h1_mem
      have h2_eq : μ₂.support =
          {Fin.castAdd (m - 2) a₃, Fin.castAdd (m - 2) a₂} ∪ xs.toFinset := by
        have hmap := congrArg (fun L => L.tail.head?) hsupp
        simpa [invThreeCycleList, μ₂] using hmap
      rw [h2_eq] at h1_mem
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset] at h1_mem
      rcases h1_mem with (h | h) | hx_mem
      · exact ha₁₃ (Fin.castAdd_injective n (m - 2) h)
      · exact ha₁₂ (Fin.castAdd_injective n (m - 2) h)
      · obtain ⟨j, hj⟩ := hxs_out _ hx_mem
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
  · simp at hl_len

/-- Lemma 3.3 (`\label{H_m_normal_lemma}`, `keeler.tex` lines 792–794): $H_m \le S_n$ is a normal
subgroup. -/
instance mCycleSubgroup_normal_inst (n m : ℕ) : (mCycleSubgroup n m).Normal := by
  constructor
  intro x hx g
  rw [mCycleSubgroup_def] at hx ⊢
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro τ ⟨hcyc, hcard⟩
    refine Subgroup.subset_closure ⟨hcyc.conj, ?_⟩
    rw [Equiv.Perm.support_conj]
    simpa using hcard
  · simp
  · intro a b _ _ ha hb
    have hconj : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [hconj]
    exact Subgroup.mul_mem _ ha hb
  · intro a _ ha
    have hconj : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [hconj]
    exact Subgroup.inv_mem _ ha

/-- Lemma 3.3 (`\label{H_m_normal_lemma}`, explicit theorem statement): for $m \ge 3$ and $n \ge m$,
$H_m \le S_n$ is normal in $S_n$. -/
theorem mCycleSubgroup_normal {m n : ℕ} (_hm : 3 ≤ m) (_hn : m ≤ n) :
    (mCycleSubgroup n m).Normal :=
  inferInstance

/-- Existence of an $m$-cycle in `Equiv.Perm (Fin n)` whenever $2 \le m \le n$. -/
theorem exists_mCycle_in_fin {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ τ : Equiv.Perm (Fin n), τ.IsCycle ∧ τ.support.card = m := by
  let l : List (Fin n) := List.ofFn (fun i : Fin m => ⟨i.val, by omega⟩)
  have hl_nodup : l.Nodup := by
    refine List.nodup_ofFn.mpr ?_
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  have hl_len : l.length = m := List.length_ofFn
  refine ⟨l.formPerm, isCycle_formPerm_of_nodup hl_nodup (by omega), ?_⟩
  rw [card_support_formPerm hl_nodup (by omega), hl_len]

/-- Lemma 3.4 (`\label{H_m_A_n_odd}`, `keeler.tex` lines 807–809): for $3 \le m \le n$,
$H_m = A_n$ if and only if $m$ is odd. -/
theorem mCycleSubgroup_eq_alternating_iff_odd {m n : ℕ} (hm : 3 ≤ m) (hn : m ≤ n) :
    mCycleSubgroup n m = alternatingGroup (Fin n) ↔ Odd m := by
  have hneg_sq : (-1 : ℤˣ) ^ 2 = 1 := by decide
  constructor
  · intro heq
    by_contra hnot_odd
    have heven : Even m := Nat.not_odd_iff_even.mp hnot_odd
    obtain ⟨τ, hcyc, hcard⟩ := exists_mCycle_in_fin (by omega) hn
    have hmem : τ ∈ alternatingGroup (Fin n) := heq ▸ mem_mCycleSubgroup_of_isCycle_card hcyc hcard
    rw [Equiv.Perm.mem_alternatingGroup, hcyc.sign, hcard] at hmem
    obtain ⟨k, rfl⟩ := heven
    have hpow : (-1 : ℤˣ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, hneg_sq, one_pow]
    rw [hpow] at hmem
    revert hmem
    decide
  · intro hodd
    by_cases hm3 : m = 3
    · subst hm3
      rw [mCycleSubgroup_def, alternating_eq_closure_three_cycles]
      congr 1
      ext τ
      exact isThreeCycle_iff_isCycle_card.symm
    · have hm5 : 5 ≤ m := by
        obtain ⟨k, rfl⟩ := hodd
        omega
      have hn5 : 5 ≤ n := by omega
      have hle : mCycleSubgroup n m ≤ alternatingGroup (Fin n) := by
        rw [mCycleSubgroup_le]
        intro τ hcyc hcard
        rw [Equiv.Perm.mem_alternatingGroup, hcyc.sign, hcard]
        obtain ⟨k, rfl⟩ := hodd
        rw [pow_add, pow_mul, hneg_sq, one_pow, one_mul]
        decide
      obtain ⟨τ, hcyc, hcard⟩ := exists_mCycle_in_fin (by omega) hn
      have hτ_ne : τ ≠ 1 := hcyc.ne_one
      have hnt : Nontrivial (mCycleSubgroup n m) :=
        ⟨⟨⟨τ, mem_mCycleSubgroup_of_isCycle_card hcyc hcard⟩, ⟨1, Subgroup.one_mem _⟩,
          fun h => hτ_ne (congrArg Subtype.val h)⟩⟩
      have hne_top : mCycleSubgroup n m ≠ ⊤ := by
        intro htop
        have hidx : (alternatingGroup (Fin n)).index = 2 := alternating_index_eq_two (by omega)
        have htop_le : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≤ alternatingGroup (Fin n) :=
          htop ▸ hle
        have heq_top : alternatingGroup (Fin n) = ⊤ := top_unique htop_le
        rw [heq_top, Subgroup.index_top] at hidx
        cases hidx
      exact normal_subgroup_eq_alternating hn5 hne_top

end Lemmas32To34

section OddAndEvenDecompositions

/-- Decomposes an odd-length cycle list $[a_1, a_2, \dots, a_{2q+1}]$ ($q \ge 1$) into overlapping
triples $[(a_1, a_2, a_3), (a_3, a_4, a_5), \dots, (a_{2q-1}, a_{2q}, a_{2q+1})]$
(`keeler.tex` line 844). -/
@[expose]
def oddListTriples {α : Type*} : List α → List (α × α × α)
  | [a₁, a₂, a₃] => [(a₁, a₂, a₃)]
  | a₁ :: a₂ :: a₃ :: rest => (a₁, a₂, a₃) :: oddListTriples (a₃ :: rest)
  | _ => []

/-- List of $m$-cycles in $S_{n+d} \setminus S_n$ inverting an odd-length cycle list `l`
(`keeler.tex` line 850). -/
@[expose]
def invOddCycleList {n d : ℕ} (xs : List (Fin (n + d))) (l : List (Fin n)) :
    List (Equiv.Perm (Fin (n + d))) :=
  (oddListTriples l).reverse.flatMap (fun t => invThreeCycleList xs t.1 t.2.1 t.2.2)

/-- Properties of `invOddCycleList xs l`: nonempty product equal to `l.formPerm⁻¹`, distinct
$m$-element supports, and support decomposition into two elements of `l` plus `xs`. -/
theorem invOddCycleList_props {n d m : ℕ} {xs : List (Fin (n + d))}
    (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2) (hm : 3 ≤ m)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j) :
    ∀ {l : List (Fin n)}, l.Nodup → Odd l.length → 3 ≤ l.length →
      let L := invOddCycleList xs l
      L ≠ [] ∧
        L.prod = embedPerm n d l.formPerm⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
        (∀ μ ∈ L, ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧
          μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset)
  | [a₁, a₂, a₃], hl, _, _ => by
    have ha₁₂ : a₁ ≠ a₂ := fun h => (List.nodup_cons.mp hl).1 (by simp [h])
    have ha₁₃ : a₁ ≠ a₃ := fun h => (List.nodup_cons.mp hl).1 (by simp [h])
    have ha₂₃ : a₂ ≠ a₃ :=
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 (by simp [h])
    obtain ⟨hprod, hmem, hsupp⟩ :=
      invThreeCycleList_props hxs_nodup hxs_len hm hxs_out ha₁₂ ha₁₃ ha₂₃
    have hL_eq : invOddCycleList xs [a₁, a₂, a₃] = invThreeCycleList xs a₁ a₂ a₃ := by
      simp [invOddCycleList, oddListTriples]
    dsimp only
    rw [hL_eq]
    refine ⟨by simp [invThreeCycleList], hprod, ?_, hmem, ?_⟩
    · rw [hsupp, List.nodup_cons, List.mem_singleton]
      refine ⟨?_, List.nodup_singleton _⟩
      intro heq
      have hmem1 : Fin.castAdd d a₁ ∈
          ({Fin.castAdd d a₁, Fin.castAdd d a₃} ∪ xs.toFinset : Finset (Fin (n + d))) := by simp
      rw [heq] at hmem1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset] at hmem1
      rcases hmem1 with (h | h) | hx
      · exact ha₁₃ (Fin.castAdd_injective n d h)
      · exact ha₁₂ (Fin.castAdd_injective n d h)
      · obtain ⟨j, hj⟩ := hxs_out _ hx
        have hv := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
    · intro μ hμ
      simp only [invThreeCycleList, List.mem_cons, List.not_mem_nil, or_false] at hμ
      rcases hμ with rfl | rfl
      · refine ⟨a₁, by simp, a₃, by simp, ha₁₃, ?_⟩
        have hm1 := congrArg List.head? hsupp
        simpa [invThreeCycleList] using hm1
      · refine ⟨a₃, by simp, a₂, by simp, ha₂₃.symm, ?_⟩
        have hm2 := congrArg (fun s => s.tail.head?) hsupp
        simpa [invThreeCycleList] using hm2
  | a₁ :: a₂ :: a₃ :: a₄ :: rest, hl, hodd, _ => by
    have hodd' : Odd (a₃ :: a₄ :: rest).length := by
      simp only [List.length_cons] at hodd ⊢
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k - 1, by omega⟩
    have hlen' : 3 ≤ (a₃ :: a₄ :: rest).length := by
      rcases rest with _ | ⟨a₅, _⟩
      · simp only [List.length_cons, List.length_nil] at hodd
        obtain ⟨k, hk⟩ := hodd
        omega
      · simp
    have ha₁_not : a₁ ∉ a₂ :: a₃ :: a₄ :: rest := (List.nodup_cons.mp hl).1
    have hl2 : (a₂ :: a₃ :: a₄ :: rest).Nodup := (List.nodup_cons.mp hl).2
    have ha₂_not : a₂ ∉ a₃ :: a₄ :: rest := (List.nodup_cons.mp hl2).1
    have hl_tail : (a₃ :: a₄ :: rest).Nodup := (List.nodup_cons.mp hl2).2
    have ha₁₂ : a₁ ≠ a₂ := fun h => ha₁_not (by simp [h])
    have ha₁₃ : a₁ ≠ a₃ := fun h => ha₁_not (by simp [h])
    have ha₂₃ : a₂ ≠ a₃ := fun h => ha₂_not (by simp [h])
    obtain ⟨hne_tail, hprod_tail, hnodup_tail, hmem_tail, hpair_tail⟩ :=
      invOddCycleList_props hxs_nodup hxs_len hm hxs_out hl_tail hodd' hlen'
    obtain ⟨hprod_head, hmem_head, hsupp_head⟩ :=
      invThreeCycleList_props hxs_nodup hxs_len hm hxs_out ha₁₂ ha₁₃ ha₂₃
    have hL_eq :
        invOddCycleList xs (a₁ :: a₂ :: a₃ :: a₄ :: rest) =
          invOddCycleList xs (a₃ :: a₄ :: rest) ++ invThreeCycleList xs a₁ a₂ a₃ := by
      simp [invOddCycleList, oddListTriples]
    dsimp only
    rw [hL_eq]
    refine ⟨by simp [hne_tail], ?_, ?_, ?_, ?_⟩
    · rw [List.prod_append, hprod_tail, hprod_head, ← map_mul, ← mul_inv_rev]
      congr 2
    · rw [List.map_append, List.nodup_append]
      have hhead_nodup : ((invThreeCycleList xs a₁ a₂ a₃).map Equiv.Perm.support).Nodup := by
        rw [hsupp_head, List.nodup_cons, List.mem_singleton]
        refine ⟨?_, List.nodup_singleton _⟩
        intro heq
        have hm1 : Fin.castAdd d a₁ ∈
            ({Fin.castAdd d a₁, Fin.castAdd d a₃} ∪ xs.toFinset : Finset (Fin (n + d))) := by simp
        rw [heq] at hm1
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset] at hm1
        rcases hm1 with (h | h) | hx
        · exact ha₁₃ (Fin.castAdd_injective n d h)
        · exact ha₁₂ (Fin.castAdd_injective n d h)
        · obtain ⟨j, hj⟩ := hxs_out _ hx
          have hv := congrArg Fin.val hj
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
      refine ⟨hnodup_tail, hhead_nodup, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨u, hu, v, hv, _, huv_eq⟩ := hpair_tail μ₁ hμ₁
      rw [hsupp_head] at hS₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS₂
      rcases hS₂ with hEq | hEq
      · have hm1 : Fin.castAdd d a₁ ∈ μ₁.support := hEq ▸ by simp
        rw [huv_eq] at hm1
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset] at hm1
        rcases hm1 with (h | h) | hx
        · exact ha₁_not (List.mem_cons_of_mem a₂ (Fin.castAdd_injective n d h ▸ hu))
        · exact ha₁_not (List.mem_cons_of_mem a₂ (Fin.castAdd_injective n d h ▸ hv))
        · obtain ⟨j, hj⟩ := hxs_out _ hx
          have hv' := congrArg Fin.val hj
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv'
          omega
      · have hm2 : Fin.castAdd d a₂ ∈ μ₁.support := hEq ▸ by simp
        rw [huv_eq] at hm2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset] at hm2
        rcases hm2 with (h | h) | hx
        · exact ha₂_not (Fin.castAdd_injective n d h ▸ hu)
        · exact ha₂_not (Fin.castAdd_injective n d h ▸ hv)
        · obtain ⟨j, hj⟩ := hxs_out _ hx
          have hv' := congrArg Fin.val hj
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv'
          omega
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact hmem_tail μ h1
      · exact hmem_head μ h2
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨u, hu, v, hv, huv, heq⟩ := hpair_tail μ h1
        exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),
          v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), huv, heq⟩
      · simp only [invThreeCycleList, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · refine ⟨a₁, by simp, a₃, by simp, ha₁₃, ?_⟩
          simpa [invThreeCycleList] using congrArg List.head? hsupp_head
        · refine ⟨a₃, by simp, a₂, by simp, ha₂₃.symm, ?_⟩
          simpa [invThreeCycleList] using congrArg (fun s => s.tail.head?) hsupp_head
  | [], _, _, hlen => by simp at hlen
  | [_], _, _, hlen => by simp at hlen
  | [_, _], _, _, hlen => by simp at hlen

/-- Four $m$-cycles inverting a product of two disjoint transpositions $(u_1\; u_2)(v_1\; v_2)$
(`keeler.tex` lines 869–875). -/
@[expose]
def invDoubleSwapList {n d : ℕ} (xs : List (Fin (n + d))) (u₁ u₂ v₁ v₂ : Fin n) :
    List (Equiv.Perm (Fin (n + d))) :=
  invThreeCycleList xs u₂ v₁ v₂ ++ invThreeCycleList xs u₁ u₂ v₁

private theorem double_swap_inv_eq_two_threeCycles {α : Type*} [DecidableEq α]
    {u₁ u₂ v₁ v₂ : α} (hu₁₂ : u₁ ≠ u₂) (hu₁v₁ : u₁ ≠ v₁) (hu₁v₂ : u₁ ≠ v₂)
    (hu₂v₁ : u₂ ≠ v₁) (hu₂v₂ : u₂ ≠ v₂) (hv₁₂ : v₁ ≠ v₂) :
    (Equiv.swap u₁ u₂ * Equiv.swap v₁ v₂)⁻¹ =
      ([u₂, v₁, v₂] : List α).formPerm⁻¹ * ([u₁, u₂, v₁] : List α).formPerm⁻¹ := by
  have hr1 : ([u₂, v₁, v₂] : List α).reverse = [v₂, v₁, u₂] := rfl
  have hr2 : ([u₁, u₂, v₁] : List α).reverse = [v₁, u₂, u₁] := rfl
  rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, ← formPerm_reverse_eq_inv,
    ← formPerm_reverse_eq_inv, hr1, hr2]
  simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one]
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- Decomposes a list `l` of length at least `2` as `init ++ [u₁, u₂]`. -/
theorem exists_append_pair_of_two_le {α : Type*} {l : List α} (hlen : 2 ≤ l.length) :
    ∃ (init : List α) (u₁ u₂ : α), l = init ++ [u₁, u₂] := by
  rcases hrev : l.reverse with _ | ⟨u₂, _ | ⟨u₁, rinit⟩⟩
  · have hnil : l = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    simp at hlen
  · have h1 := congrArg List.length hrev
    simp at h1
    omega
  · refine ⟨rinit.reverse, u₁, u₂, ?_⟩
    have := congrArg List.reverse hrev
    simpa [List.append_assoc] using this

/-- Inverts a pair of disjoint even-length cycles `l₁, l₂` using $m$-cycles with `xs`
(`keeler.tex` lines 860–877). -/
@[expose]
def invEvenCyclePairList {n d : ℕ} (xs : List (Fin (n + d))) (l₁ l₂ : List (Fin n)) :
    List (Equiv.Perm (Fin (n + d))) :=
  match l₁.reverse, l₂.reverse with
  | u₂ :: u₁ :: rinit₁, v₂ :: v₁ :: rinit₂ =>
      invDoubleSwapList xs u₁ u₂ v₁ v₂ ++
        (if rinit₂ = [] then [] else invOddCycleList xs (rinit₂.reverse ++ [v₁])) ++
        (if rinit₁ = [] then [] else invOddCycleList xs (rinit₁.reverse ++ [u₁]))
  | _, _ => []

private theorem invEvenCyclePairList_props {n d m : ℕ} {xs : List (Fin (n + d))}
    (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2) (hm : 3 ≤ m)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j)
    {l₁ l₂ : List (Fin n)} (hnodup₁₂ : (l₁ ++ l₂).Nodup)
    (heven₁ : Even l₁.length) (hlen₁ : 2 ≤ l₁.length)
    (heven₂ : Even l₂.length) (hlen₂ : 2 ≤ l₂.length) :
    let L := invEvenCyclePairList xs l₁ l₂
    L ≠ [] ∧
      L.prod = embedPerm n d (l₁.formPerm * l₂.formPerm)⁻¹ ∧
      (L.map Equiv.Perm.support).Nodup ∧
      (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
      (∀ μ ∈ L, ∃ u ∈ l₁ ++ l₂, ∃ v ∈ l₁ ++ l₂, u ≠ v ∧
        μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset) := by
  obtain ⟨init₁, u₁, u₂, rfl⟩ := exists_append_pair_of_two_le hlen₁
  obtain ⟨init₂, v₁, v₂, rfl⟩ := exists_append_pair_of_two_le hlen₂
  have hrev₁ : (init₁ ++ [u₁, u₂]).reverse = u₂ :: u₁ :: init₁.reverse := by simp
  have hrev₂ : (init₂ ++ [v₁, v₂]).reverse = v₂ :: v₁ :: init₂.reverse := by simp
  have hL_unfold :
      invEvenCyclePairList xs (init₁ ++ [u₁, u₂]) (init₂ ++ [v₁, v₂]) =
        invDoubleSwapList xs u₁ u₂ v₁ v₂ ++
          (if init₂.reverse = [] then [] else invOddCycleList xs (init₂ ++ [v₁])) ++
          (if init₁.reverse = [] then [] else invOddCycleList xs (init₁ ++ [u₁])) := by
    simp [invEvenCyclePairList]
  rw [List.nodup_append] at hnodup₁₂
  rcases hnodup₁₂ with ⟨hn₁, hn₂, hdisj₁₂⟩
  have hu₁_mem : u₁ ∈ init₁ ++ [u₁, u₂] := by simp
  have hu₂_mem : u₂ ∈ init₁ ++ [u₁, u₂] := by simp
  have hv₁_mem : v₁ ∈ init₂ ++ [v₁, v₂] := by simp
  have hv₂_mem : v₂ ∈ init₂ ++ [v₁, v₂] := by simp
  have hu₁₂ : u₁ ≠ u₂ := by
    rw [List.nodup_append] at hn₁
    exact (List.nodup_cons.mp hn₁.2.1).1 ∘ List.mem_singleton.mpr
  have hv₁₂ : v₁ ≠ v₂ := by
    rw [List.nodup_append] at hn₂
    exact (List.nodup_cons.mp hn₂.2.1).1 ∘ List.mem_singleton.mpr
  have hu₁v₁ : u₁ ≠ v₁ := hdisj₁₂ u₁ hu₁_mem v₁ hv₁_mem
  have hu₁v₂ : u₁ ≠ v₂ := hdisj₁₂ u₁ hu₁_mem v₂ hv₂_mem
  have hu₂v₁ : u₂ ≠ v₁ := hdisj₁₂ u₂ hu₂_mem v₁ hv₁_mem
  have hu₂v₂ : u₂ ≠ v₂ := hdisj₁₂ u₂ hu₂_mem v₂ hv₂_mem
  have hu₂_not_init₁ : u₂ ∉ init₁ ++ [u₁] := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · exact (List.nodup_append.mp hn₁).2.2 u₂ hm0 u₂ (by simp) rfl
    · exact hu₁₂ (List.mem_singleton.mp hm1).symm
  have hv₂_not_init₂ : v₂ ∉ init₂ ++ [v₁] := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · exact (List.nodup_append.mp hn₂).2.2 v₂ hm0 v₂ (by simp) rfl
    · exact hv₁₂ (List.mem_singleton.mp hm1).symm
  obtain ⟨hpA, hmA, hsA⟩ :=
    invThreeCycleList_props hxs_nodup hxs_len hm hxs_out hu₂v₁ hu₂v₂ hv₁₂
  obtain ⟨hpB, hmB, hsB⟩ :=
    invThreeCycleList_props hxs_nodup hxs_len hm hxs_out hu₁₂ hu₁v₁ hu₂v₁
  have hdbl_prod :
      (invDoubleSwapList xs u₁ u₂ v₁ v₂).prod =
        embedPerm n d (Equiv.swap u₁ u₂ * Equiv.swap v₁ v₂)⁻¹ := by
    rw [invDoubleSwapList, List.prod_append, hpA, hpB, ← map_mul,
      double_swap_inv_eq_two_threeCycles hu₁₂ hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ hv₁₂]
  have hdbl_supp :
      (invDoubleSwapList xs u₁ u₂ v₁ v₂).map Equiv.Perm.support =
        [{Fin.castAdd d u₂, Fin.castAdd d v₂} ∪ xs.toFinset,
          {Fin.castAdd d v₂, Fin.castAdd d v₁} ∪ xs.toFinset,
          {Fin.castAdd d u₁, Fin.castAdd d v₁} ∪ xs.toFinset,
          {Fin.castAdd d v₁, Fin.castAdd d u₂} ∪ xs.toFinset] := by
    rw [invDoubleSwapList, List.map_append, hsA, hsB]
    rfl
  have set_pair_eq_iff :
      ∀ {a b c e : Fin n},
        ({Fin.castAdd d a, Fin.castAdd d b} ∪ xs.toFinset : Finset (Fin (n + d))) =
          {Fin.castAdd d c, Fin.castAdd d e} ∪ xs.toFinset →
          (a = c ∨ a = e) ∧ (b = c ∨ b = e) := by
    intro a b c e heq
    have ha : Fin.castAdd d a ∈
        ({Fin.castAdd d c, Fin.castAdd d e} ∪ xs.toFinset : Finset (Fin (n + d))) :=
      heq ▸ by simp
    have hb : Fin.castAdd d b ∈
        ({Fin.castAdd d c, Fin.castAdd d e} ∪ xs.toFinset : Finset (Fin (n + d))) :=
      heq ▸ by simp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset] at ha hb
    have no_xs : ∀ w : Fin n, Fin.castAdd d w ∉ xs := by
      intro w hw
      obtain ⟨j, hj⟩ := hxs_out _ hw
      have hv := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    refine ⟨?_, ?_⟩
    · rcases ha with (h | h) | hx
      · exact Or.inl (Fin.castAdd_injective n d h)
      · exact Or.inr (Fin.castAdd_injective n d h)
      · exact (no_xs a hx).elim
    · rcases hb with (h | h) | hx
      · exact Or.inl (Fin.castAdd_injective n d h)
      · exact Or.inr (Fin.castAdd_injective n d h)
      · exact (no_xs b hx).elim
  have hdbl_nodup : ((invDoubleSwapList xs u₁ u₂ v₁ v₂).map Equiv.Perm.support).Nodup := by
    rw [hdbl_supp]
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        rcases (set_pair_eq_iff h).1 with h1 | h1
        · exact hu₂v₂ h1
        · exact hu₂v₁ h1
      · intro h
        rcases (set_pair_eq_iff h).2 with h1 | h1
        · exact hu₁v₂ h1.symm
        · exact hv₁₂ h1.symm
      · intro h
        rcases (set_pair_eq_iff h).2 with h1 | h1
        · exact hv₁₂ h1.symm
        · exact hu₂v₂ h1.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_⟩
      · intro h
        rcases (set_pair_eq_iff h).1 with h1 | h1
        · exact hu₁v₂ h1.symm
        · exact hv₁₂ h1.symm
      · intro h
        rcases (set_pair_eq_iff h).1 with h1 | h1
        · exact hv₁₂ h1.symm
        · exact hu₂v₂ h1.symm
    · simp only [List.mem_singleton]
      intro h
      rcases (set_pair_eq_iff h).1 with h1 | h1
      · exact hu₁v₁ h1
      · exact hu₁₂ h1
  have hpart₂ :
      let L₂ := if init₂.reverse = [] then [] else invOddCycleList xs (init₂ ++ [v₁])
      L₂.prod = embedPerm n d (init₂ ++ [v₁]).formPerm⁻¹ ∧
        (L₂.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L₂, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
        (∀ μ ∈ L₂, ∃ u ∈ init₂ ++ [v₁], ∃ v ∈ init₂ ++ [v₁], u ≠ v ∧
          μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset) := by
    dsimp only
    split_ifs with hnil₂
    · have hinit₂ : init₂ = [] := List.reverse_eq_nil_iff.mp hnil₂
      subst hinit₂
      simp
    · have hinit₂_ne : init₂ ≠ [] := fun h => hnil₂ (by simp [h])
      have hlen_odd₂ : 3 ≤ (init₂ ++ [v₁]).length := by
        rcases init₂ with _ | ⟨b₁, _ | ⟨b₂, rest₂⟩⟩
        · exact (hinit₂_ne rfl).elim
        · simp only [List.singleton_append, List.length_cons, List.length_nil] at heven₂
          obtain ⟨k, hk⟩ := heven₂
          omega
        · simp
      have hodd₂ : Odd (init₂ ++ [v₁]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at heven₂ ⊢
        obtain ⟨k, hk⟩ := heven₂
        exact ⟨k - 1, by omega⟩
      have hnodup_sub₂ : (init₂ ++ [v₁]).Nodup := hn₂.sublist (by simp)
      obtain ⟨_, hp₂, hnd₂, hm₂, hpr₂⟩ :=
        invOddCycleList_props hxs_nodup hxs_len hm hxs_out hnodup_sub₂ hodd₂ hlen_odd₂
      exact ⟨hp₂, hnd₂, hm₂, hpr₂⟩
  have hpart₁ :
      let L₁ := if init₁.reverse = [] then [] else invOddCycleList xs (init₁ ++ [u₁])
      L₁.prod = embedPerm n d (init₁ ++ [u₁]).formPerm⁻¹ ∧
        (L₁.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L₁, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
        (∀ μ ∈ L₁, ∃ u ∈ init₁ ++ [u₁], ∃ v ∈ init₁ ++ [u₁], u ≠ v ∧
          μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset) := by
    dsimp only
    split_ifs with hnil₁
    · have hinit₁ : init₁ = [] := List.reverse_eq_nil_iff.mp hnil₁
      subst hinit₁
      simp
    · have hinit₁_ne : init₁ ≠ [] := fun h => hnil₁ (by simp [h])
      have hlen_odd₁ : 3 ≤ (init₁ ++ [u₁]).length := by
        rcases init₁ with _ | ⟨a₁, _ | ⟨a₂, rest₁⟩⟩
        · exact (hinit₁_ne rfl).elim
        · simp only [List.singleton_append, List.length_cons, List.length_nil] at heven₁
          obtain ⟨k, hk⟩ := heven₁
          omega
        · simp
      have hodd₁ : Odd (init₁ ++ [u₁]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at heven₁ ⊢
        obtain ⟨k, hk⟩ := heven₁
        exact ⟨k - 1, by omega⟩
      have hnodup_sub₁ : (init₁ ++ [u₁]).Nodup := hn₁.sublist (by simp)
      obtain ⟨_, hp₁, hnd₁, hm₁, hpr₁⟩ :=
        invOddCycleList_props hxs_nodup hxs_len hm hxs_out hnodup_sub₁ hodd₁ hlen_odd₁
      exact ⟨hp₁, hnd₁, hm₁, hpr₁⟩
  dsimp only
  rw [hL_unfold]
  refine ⟨by simp [invDoubleSwapList, invThreeCycleList], ?_, ?_, ?_, ?_⟩
  · rw [List.prod_append, List.prod_append, hdbl_prod, hpart₂.1, hpart₁.1, ← map_mul, ← map_mul]
    congr 1
    have hdisj_mid : Equiv.Perm.Disjoint (Equiv.swap u₁ u₂) (init₂ ++ [v₁]).formPerm := by
      intro z
      by_cases hzu : z = u₁ ∨ z = u₂
      · right
        apply List.formPerm_apply_of_notMem
        intro hz
        have hz2 : z ∈ init₂ ++ [v₁, v₂] := by
          rcases List.mem_append.mp hz with h | h
          · exact List.mem_append_left _ h
          · simp [List.mem_singleton.mp h]
        rcases hzu with hzu | hzu
        · exact hdisj₁₂ u₁ hu₁_mem u₁ (hzu ▸ hz2) rfl
        · exact hdisj₁₂ u₂ hu₂_mem u₂ (hzu ▸ hz2) rfl
      · left
        push Not at hzu
        exact Equiv.swap_apply_of_ne_of_ne hzu.1 hzu.2
    have hmul₁₂ :
        (init₁ ++ [u₁, u₂]).formPerm * (init₂ ++ [v₁, v₂]).formPerm =
          (init₁ ++ [u₁]).formPerm * (init₂ ++ [v₁]).formPerm *
            (Equiv.swap u₁ u₂ * Equiv.swap v₁ v₂) := by
      rw [List.formPerm_append_pair, List.formPerm_append_pair]
      calc
        (init₁ ++ [u₁]).formPerm * Equiv.swap u₁ u₂ *
            ((init₂ ++ [v₁]).formPerm * Equiv.swap v₁ v₂)
          = (init₁ ++ [u₁]).formPerm *
              (Equiv.swap u₁ u₂ * (init₂ ++ [v₁]).formPerm) *
              Equiv.swap v₁ v₂ := by group
        _ = (init₁ ++ [u₁]).formPerm * (init₂ ++ [v₁]).formPerm *
              (Equiv.swap u₁ u₂ * Equiv.swap v₁ v₂) := by
            rw [hdisj_mid.commute.eq]
            group
    rw [hmul₁₂]
    group
  · rw [List.map_append, List.map_append, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hdbl_nodup, hpart₂.2.1, ?_⟩, hpart₁.2.1, ?_⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₂, hμ₂, rfl⟩ := List.mem_map.mp hS₂
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hw_eq⟩ := hpart₂.2.2.2 μ₂ hμ₂
      rw [hdbl_supp] at hS₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS₁
      have hw₁_l₂ : w₁ ∈ init₂ ++ [v₁, v₂] := by
        rcases List.mem_append.mp hw₁ with h | h
        · exact List.mem_append_left _ h
        · simp [List.mem_singleton.mp h]
      have hw₂_l₂ : w₂ ∈ init₂ ++ [v₁, v₂] := by
        rcases List.mem_append.mp hw₂ with h | h
        · exact List.mem_append_left _ h
        · simp [List.mem_singleton.mp h]
      rcases hS₁ with hEq | hEq | hEq | hEq
      · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).1 with h1 | h1
        · exact hdisj₁₂ u₂ hu₂_mem w₁ hw₁_l₂ h1
        · exact hdisj₁₂ u₂ hu₂_mem w₂ hw₂_l₂ h1
      · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).1 with h1 | h1
        · exact hv₂_not_init₂ (h1 ▸ hw₁)
        · exact hv₂_not_init₂ (h1 ▸ hw₂)
      · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).1 with h1 | h1
        · exact hdisj₁₂ u₁ hu₁_mem w₁ hw₁_l₂ h1
        · exact hdisj₁₂ u₁ hu₁_mem w₂ hw₂_l₂ h1
      · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).2 with h1 | h1
        · exact hdisj₁₂ u₂ hu₂_mem w₁ hw₁_l₂ h1
        · exact hdisj₁₂ u₂ hu₂_mem w₂ hw₂_l₂ h1
    · intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₂
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hw_eq⟩ := hpart₁.2.2.2 μ₁ hμ₁
      have hw₁_l₁ : w₁ ∈ init₁ ++ [u₁, u₂] := by
        rcases List.mem_append.mp hw₁ with h | h
        · exact List.mem_append_left _ h
        · simp [List.mem_singleton.mp h]
      have hw₂_l₁ : w₂ ∈ init₁ ++ [u₁, u₂] := by
        rcases List.mem_append.mp hw₂ with h | h
        · exact List.mem_append_left _ h
        · simp [List.mem_singleton.mp h]
      rcases List.mem_append.mp hS₁ with hDbl | hL2
      · rw [hdbl_supp] at hDbl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hDbl
        rcases hDbl with hEq | hEq | hEq | hEq
        · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).2 with h1 | h1
          · exact hdisj₁₂ w₁ hw₁_l₁ v₂ hv₂_mem h1.symm
          · exact hdisj₁₂ w₂ hw₂_l₁ v₂ hv₂_mem h1.symm
        · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).1 with h1 | h1
          · exact hdisj₁₂ w₁ hw₁_l₁ v₂ hv₂_mem h1.symm
          · exact hdisj₁₂ w₂ hw₂_l₁ v₂ hv₂_mem h1.symm
        · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).2 with h1 | h1
          · exact hdisj₁₂ w₁ hw₁_l₁ v₁ hv₁_mem h1.symm
          · exact hdisj₁₂ w₂ hw₂_l₁ v₁ hv₁_mem h1.symm
        · rcases (set_pair_eq_iff (hEq.symm.trans hw_eq)).1 with h1 | h1
          · exact hdisj₁₂ w₁ hw₁_l₁ v₁ hv₁_mem h1.symm
          · exact hdisj₁₂ w₂ hw₂_l₁ v₁ hv₁_mem h1.symm
      · obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hL2
        obtain ⟨z₁, hz₁, _, _, _, hz_eq⟩ := hpart₂.2.2.2 μ₂ hμ₂
        have hz₁_l₂ : z₁ ∈ init₂ ++ [v₁, v₂] := by
          rcases List.mem_append.mp hz₁ with h | h
          · exact List.mem_append_left _ h
          · simp [List.mem_singleton.mp h]
        rcases (set_pair_eq_iff (hz_eq.symm.trans (hμ_eq.trans hw_eq))).1 with h1 | h1
        · exact hdisj₁₂ w₁ hw₁_l₁ z₁ hz₁_l₂ h1.symm
        · exact hdisj₁₂ w₂ hw₂_l₁ z₁ hz₁_l₂ h1.symm
  · intro μ hμ
    rcases List.mem_append.mp hμ with h12 | h1
    · rcases List.mem_append.mp h12 with hD | h2
      · rcases List.mem_append.mp hD with hA | hB
        · exact hmA μ hA
        · exact hmB μ hB
      · exact hpart₂.2.2.1 μ h2
    · exact hpart₁.2.2.1 μ h1
  · intro μ hμ
    rcases List.mem_append.mp hμ with h12 | h1
    · rcases List.mem_append.mp h12 with hD | h2
      · simp only [invDoubleSwapList, invThreeCycleList, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hD
        rcases hD with (rfl | rfl) | (rfl | rfl)
        · refine ⟨u₂, by simp, v₂, by simp, hu₂v₂, ?_⟩
          simpa [invThreeCycleList] using congrArg List.head? hsA
        · refine ⟨v₂, by simp, v₁, by simp, hv₁₂.symm, ?_⟩
          simpa [invThreeCycleList] using congrArg (fun s => s.tail.head?) hsA
        · refine ⟨u₁, by simp, v₁, by simp, hu₁v₁, ?_⟩
          simpa [invThreeCycleList] using congrArg List.head? hsB
        · refine ⟨v₁, by simp, u₂, by simp, hu₂v₁.symm, ?_⟩
          simpa [invThreeCycleList] using congrArg (fun s => s.tail.head?) hsB
      · obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_eq⟩ := hpart₂.2.2.2 μ h2
        have hw₁' : w₁ ∈ (init₁ ++ [u₁, u₂]) ++ (init₂ ++ [v₁, v₂]) := by
          rcases List.mem_append.mp hw₁ with h | h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
          · simp [List.mem_singleton.mp h]
        have hw₂' : w₂ ∈ (init₁ ++ [u₁, u₂]) ++ (init₂ ++ [v₁, v₂]) := by
          rcases List.mem_append.mp hw₂ with h | h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
          · simp [List.mem_singleton.mp h]
        exact ⟨w₁, hw₁', w₂, hw₂', hw_ne, hw_eq⟩
    · obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_eq⟩ := hpart₁.2.2.2 μ h1
      have hw₁' : w₁ ∈ (init₁ ++ [u₁, u₂]) ++ (init₂ ++ [v₁, v₂]) := by
        rcases List.mem_append.mp hw₁ with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · simp [List.mem_singleton.mp h]
      have hw₂' : w₂ ∈ (init₁ ++ [u₁, u₂]) ++ (init₂ ++ [v₁, v₂]) := by
        rcases List.mem_append.mp hw₂ with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · simp [List.mem_singleton.mp h]
      exact ⟨w₁, hw₁', w₂, hw₂', hw_ne, hw_eq⟩

/-- Nonempty $m$-cycle factorization of `1` in $S_{n+d} \setminus S_n$ for all $3 \le m \le n$
with $m - 2 \le d$: uses $r = 3$ cycles for $m = 3$ and $r = 6$ cycles on $\{0, 1, 2, 3\}$ for
$n \ge 4$. -/
theorem exists_id_mCycle_factorization {m n d : ℕ} (hm : 3 ≤ m) (hn : m ≤ n)
    {xs : List (Fin (n + d))} (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j) :
    ∃ L : List (Equiv.Perm (Fin (n + d))),
      L ≠ [] ∧
        L.prod = 1 ∧
        (L.map Equiv.Perm.support).Nodup ∧
        ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range := by
  by_cases hm3 : m = 3
  · subst hm3
    rcases xs with _ | ⟨x₀, _ | _⟩
    · simp at hxs_len
    · obtain ⟨j₀, rfl⟩ := hxs_out x₀ (List.mem_singleton_self _)
      let a₀ : Fin n := ⟨0, by omega⟩
      let a₁ : Fin n := ⟨1, by omega⟩
      let a₂ : Fin n := ⟨2, by omega⟩
      let c₁ : Equiv.Perm (Fin (n + d)) :=
        [Fin.castAdd d a₀, Fin.castAdd d a₁, Fin.natAdd n j₀].formPerm
      let c₂ : Equiv.Perm (Fin (n + d)) :=
        [Fin.castAdd d a₀, Fin.natAdd n j₀, Fin.castAdd d a₂].formPerm
      let c₃ : Equiv.Perm (Fin (n + d)) :=
        [Fin.castAdd d a₁, Fin.castAdd d a₂, Fin.natAdd n j₀].formPerm
      have h01 : Fin.castAdd d a₀ ≠ Fin.castAdd d a₁ := by
        intro h; have := congrArg Fin.val h; simp [a₀, a₁] at this
      have h02 : Fin.castAdd d a₀ ≠ Fin.castAdd d a₂ := by
        intro h; have := congrArg Fin.val h; simp [a₀, a₂] at this
      have h12 : Fin.castAdd d a₁ ≠ Fin.castAdd d a₂ := by
        intro h; have := congrArg Fin.val h; simp [a₁, a₂] at this
      have h0x : Fin.castAdd d a₀ ≠ Fin.natAdd n j₀ := by
        intro h; have := congrArg Fin.val h; simp [a₀] at this; omega
      have h1x : Fin.castAdd d a₁ ≠ Fin.natAdd n j₀ := by
        intro h; have := congrArg Fin.val h; simp [a₁] at this; omega
      have h2x : Fin.castAdd d a₂ ≠ Fin.natAdd n j₀ := by
        intro h; have := congrArg Fin.val h; simp [a₂] at this; omega
      refine ⟨[c₁, c₂, c₃], by simp, ?_, ?_, ?_⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one, c₁, c₂, c₃, List.formPerm_cons_cons,
          List.formPerm_singleton]
        ext z
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
        grind
      · have hs1 : c₁.support = {Fin.castAdd d a₀, Fin.castAdd d a₁, Fin.natAdd n j₀} :=
          support_formPerm_three h01 h0x h1x
        have hs2 : c₂.support = {Fin.castAdd d a₀, Fin.natAdd n j₀, Fin.castAdd d a₂} :=
          support_formPerm_three h0x h02 h2x.symm
        have hs3 : c₃.support = {Fin.castAdd d a₁, Fin.castAdd d a₂, Fin.natAdd n j₀} :=
          support_formPerm_three h12 h1x h2x
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hs1, hs2, hs3,
          List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨?_, ?_⟩
          · intro h
            have hm1 : Fin.castAdd d a₁ ∈
                ({Fin.castAdd d a₀, Fin.natAdd n j₀, Fin.castAdd d a₂} : Finset (Fin (n + d))) :=
              h ▸ by simp
            simp [h01.symm, h1x, h12] at hm1
          · intro h
            have hm0 : Fin.castAdd d a₀ ∈
                ({Fin.castAdd d a₁, Fin.castAdd d a₂, Fin.natAdd n j₀} : Finset (Fin (n + d))) :=
              h ▸ by simp
            simp [h01, h02, h0x] at hm0
        · simp only [List.mem_singleton]
          intro h
          have hm0 : Fin.castAdd d a₀ ∈
              ({Fin.castAdd d a₁, Fin.castAdd d a₂, Fin.natAdd n j₀} : Finset (Fin (n + d))) :=
            h ▸ by simp
          simp [h01, h02, h0x] at hm0
      · intro μ hμ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
        rcases hμ with rfl | rfl | rfl
        · have h3 := isThreeCycle_formPerm_three h01 h0x h1x
          refine ⟨h3.isCycle, h3.card_support, ?_⟩
          rw [notMem_range_embedPerm_iff]
          refine ⟨j₀, ?_⟩
          rw [← Equiv.Perm.mem_support, support_formPerm_three h01 h0x h1x]
          simp
        · have h3 := isThreeCycle_formPerm_three h0x h02 h2x.symm
          refine ⟨h3.isCycle, h3.card_support, ?_⟩
          rw [notMem_range_embedPerm_iff]
          refine ⟨j₀, ?_⟩
          rw [← Equiv.Perm.mem_support, support_formPerm_three h0x h02 h2x.symm]
          simp
        · have h3 := isThreeCycle_formPerm_three h12 h1x h2x
          refine ⟨h3.isCycle, h3.card_support, ?_⟩
          rw [notMem_range_embedPerm_iff]
          refine ⟨j₀, ?_⟩
          rw [← Equiv.Perm.mem_support, support_formPerm_three h12 h1x h2x]
          simp
    · simp at hxs_len
  · have hn4 : 4 ≤ n := by omega
    let b₀ : Fin n := ⟨0, by omega⟩
    let b₁ : Fin n := ⟨1, by omega⟩
    let b₂ : Fin n := ⟨2, by omega⟩
    let b₃ : Fin n := ⟨3, by omega⟩
    have hb01 : b₀ ≠ b₁ := Fin.ne_of_val_ne (by simp [b₀, b₁])
    have hb02 : b₀ ≠ b₂ := Fin.ne_of_val_ne (by simp [b₀, b₂])
    have hb03 : b₀ ≠ b₃ := Fin.ne_of_val_ne (by simp [b₀, b₃])
    have hb12 : b₁ ≠ b₂ := Fin.ne_of_val_ne (by simp [b₁, b₂])
    have hb13 : b₁ ≠ b₃ := Fin.ne_of_val_ne (by simp [b₁, b₃])
    have hb23 : b₂ ≠ b₃ := Fin.ne_of_val_ne (by simp [b₂, b₃])
    obtain ⟨hp1, hm1, hs1⟩ := invThreeCycleList_props hxs_nodup hxs_len hm hxs_out hb01 hb02 hb12
    obtain ⟨hp2, hm2, hs2⟩ := invThreeCycleList_props hxs_nodup hxs_len hm hxs_out hb02 hb03 hb23
    obtain ⟨hp3, hm3', hs3⟩ :=
      invThreeCycleList_props hxs_nodup hxs_len hm hxs_out hb03 hb01 hb13.symm
    let L := invThreeCycleList xs b₀ b₁ b₂ ++ invThreeCycleList xs b₀ b₂ b₃ ++
      invThreeCycleList xs b₀ b₃ b₁
    refine ⟨L, by simp [L, invThreeCycleList], ?_, ?_, ?_⟩
    · rw [List.prod_append, List.prod_append, hp1, hp2, hp3, ← map_mul, ← map_mul]
      suffices h1 : ([b₀, b₁, b₂] : List (Fin n)).formPerm⁻¹ *
          ([b₀, b₂, b₃] : List (Fin n)).formPerm⁻¹ *
          ([b₀, b₃, b₁] : List (Fin n)).formPerm⁻¹ = 1 by
        rw [h1, map_one]
      have hr1 : ([b₀, b₁, b₂] : List (Fin n)).reverse = [b₂, b₁, b₀] := rfl
      have hr2 : ([b₀, b₂, b₃] : List (Fin n)).reverse = [b₃, b₂, b₀] := rfl
      have hr3 : ([b₀, b₃, b₁] : List (Fin n)).reverse = [b₁, b₃, b₀] := rfl
      rw [← formPerm_reverse_eq_inv, ← formPerm_reverse_eq_inv, ← formPerm_reverse_eq_inv,
        hr1, hr2, hr3]
      simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one]
      ext z
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
      grind
    · have hmap : L.map Equiv.Perm.support =
          [{Fin.castAdd d b₀, Fin.castAdd d b₂} ∪ xs.toFinset,
            {Fin.castAdd d b₂, Fin.castAdd d b₁} ∪ xs.toFinset,
            {Fin.castAdd d b₀, Fin.castAdd d b₃} ∪ xs.toFinset,
            {Fin.castAdd d b₃, Fin.castAdd d b₂} ∪ xs.toFinset,
            {Fin.castAdd d b₀, Fin.castAdd d b₁} ∪ xs.toFinset,
            {Fin.castAdd d b₁, Fin.castAdd d b₃} ∪ xs.toFinset] := by
        simp only [L, List.map_append, hs1, hs2, hs3]
        rfl
      rw [hmap]
      have pair_inj : ∀ {u v w y : Fin n},
          ({Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset : Finset (Fin (n + d))) =
            {Fin.castAdd d w, Fin.castAdd d y} ∪ xs.toFinset →
            (u = w ∨ u = y) ∧ (v = w ∨ v = y) := by
        intro u v w y heq
        have hu : Fin.castAdd d u ∈
            ({Fin.castAdd d w, Fin.castAdd d y} ∪ xs.toFinset : Finset (Fin (n + d))) :=
          heq ▸ by simp
        have hv : Fin.castAdd d v ∈
            ({Fin.castAdd d w, Fin.castAdd d y} ∪ xs.toFinset : Finset (Fin (n + d))) :=
          heq ▸ by simp
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset] at hu hv
        have no_xs : ∀ q : Fin n, Fin.castAdd d q ∉ xs := by
          intro q hq
          obtain ⟨j, hj⟩ := hxs_out _ hq
          have hv' := congrArg Fin.val hj
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv'
          omega
        refine ⟨?_, ?_⟩
        · rcases hu with (h | h) | hx
          · exact Or.inl (Fin.castAdd_injective n d h)
          · exact Or.inr (Fin.castAdd_injective n d h)
          · exact (no_xs u hx).elim
        · rcases hv with (h | h) | hx
          · exact Or.inl (Fin.castAdd_injective n d h)
          · exact Or.inr (Fin.castAdd_injective n d h)
          · exact (no_xs v hx).elim
      have ne_pair : ∀ (u v w y : Fin n),
          ¬((u.val = w.val ∨ u.val = y.val) ∧ (v.val = w.val ∨ v.val = y.val)) →
          ({Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset : Finset (Fin (n + d))) ≠
            {Fin.castAdd d w, Fin.castAdd d y} ∪ xs.toFinset := by
        intro u v w y hval heq
        obtain ⟨h1, h2⟩ := pair_inj heq
        exact hval ⟨h1.imp (congrArg Fin.val) (congrArg Fin.val),
          h2.imp (congrArg Fin.val) (congrArg Fin.val)⟩
      rw [List.nodup_iff_pairwise_ne]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨ne_pair b₀ b₂ b₂ b₁ (by simp [b₀, b₁, b₂]),
        ne_pair b₀ b₂ b₀ b₃ (by simp [b₀, b₂, b₃]),
        ne_pair b₀ b₂ b₃ b₂ (by simp [b₀, b₂, b₃]),
        ne_pair b₀ b₂ b₀ b₁ (by simp [b₀, b₁, b₂]),
        ne_pair b₀ b₂ b₁ b₃ (by simp [b₀, b₁, b₂, b₃])⟩,
        ⟨ne_pair b₂ b₁ b₀ b₃ (by simp [b₀, b₁, b₂, b₃]),
        ne_pair b₂ b₁ b₃ b₂ (by simp [b₁, b₂, b₃]),
        ne_pair b₂ b₁ b₀ b₁ (by simp [b₀, b₁, b₂]),
        ne_pair b₂ b₁ b₁ b₃ (by simp [b₁, b₂, b₃])⟩,
        ⟨ne_pair b₀ b₃ b₃ b₂ (by simp [b₀, b₂, b₃]),
        ne_pair b₀ b₃ b₀ b₁ (by simp [b₀, b₁, b₃]),
        ne_pair b₀ b₃ b₁ b₃ (by simp [b₀, b₁, b₃])⟩,
        ⟨ne_pair b₃ b₂ b₀ b₁ (by simp [b₀, b₁, b₂, b₃]),
        ne_pair b₃ b₂ b₁ b₃ (by simp [b₁, b₂, b₃])⟩,
        ⟨ne_pair b₀ b₁ b₁ b₃ (by simp [b₀, b₁, b₃]), fun _ h => False.elim h⟩⟩
    · intro μ hμ
      simp only [L, List.mem_append] at hμ
      rcases hμ with (h1 | h2) | h3
      · exact hm1 μ h1
      · exact hm2 μ h2
      · exact hm3' μ h3

private theorem prod_commute_perm {G : Type*} [Group G] {l₁ l₂ : List G}
    (hp : l₁ ~ l₂) (hcomm : l₁.Pairwise Commute) :
    l₁.prod = l₂.prod :=
  hp.prod_eq' hcomm

private theorem support_pair_disjoint_of_ne {n d : ℕ} {xs : List (Fin (n + d))}
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j)
    {A B : List (Fin n)} (hne : ∀ a ∈ B, ∀ b ∈ A, a ≠ b)
    {μ₁ μ₂ : Equiv.Perm (Fin (n + d))} (hEq : μ₂.support = μ₁.support)
    {u₁ v₁ : Fin n} (hu₁ : u₁ ∈ A)
    (hsu₁ : μ₁.support = {Fin.castAdd d u₁, Fin.castAdd d v₁} ∪ xs.toFinset)
    {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ B) (hw₂ : w₂ ∈ B)
    (hsw₁ : μ₂.support = {Fin.castAdd d w₁, Fin.castAdd d w₂} ∪ xs.toFinset) : False := by
  have hu₁_in : Fin.castAdd d u₁ ∈
      ({Fin.castAdd d w₁, Fin.castAdd d w₂} ∪ xs.toFinset : Finset (Fin (n + d))) := by
    rw [← hsw₁, hEq, hsu₁]
    simp
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    List.mem_toFinset] at hu₁_in
  rcases hu₁_in with (h | h) | hx
  · exact hne w₁ hw₁ u₁ hu₁ (Fin.castAdd_injective n d h).symm
  · exact hne w₂ hw₂ u₁ hu₁ (Fin.castAdd_injective n d h).symm
  · obtain ⟨j, hj⟩ := hxs_out _ hx
    have hv := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega

private theorem invEvenCyclePairsAll {n d m : ℕ} {xs : List (Fin (n + d))}
    (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2) (hm : 3 ≤ m)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j) :
    ∀ {evens : List (List (Fin n))},
      evens.flatten.Nodup →
      Even evens.length →
      (∀ l ∈ evens, Even l.length ∧ 2 ≤ l.length) →
      ∃ L : List (Equiv.Perm (Fin (n + d))),
        (evens ≠ [] → L ≠ []) ∧
          L.prod = embedPerm n d (evens.map List.formPerm).prod⁻¹ ∧
          (L.map Equiv.Perm.support).Nodup ∧
          (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
          (∀ μ ∈ L, ∃ u ∈ evens.flatten, ∃ v ∈ evens.flatten, u ≠ v ∧
            μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset)
  | [], _, _, _ => ⟨[], fun h => (h rfl).elim, by simp, by simp, by simp, by simp⟩
  | [_], _, hev, _ => by
    simp only [List.length_singleton] at hev
    obtain ⟨k, hk⟩ := hev
    omega
  | l₁ :: l₂ :: rest, hflat, hev, hall => by
    have hflat_split : ((l₁ ++ l₂) ++ rest.flatten).Nodup := by
      simpa [List.flatten_cons, List.append_assoc] using hflat
    rw [List.nodup_append] at hflat_split
    have hev_rest : Even rest.length := by
      simp only [List.length_cons] at hev
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 1, by omega⟩
    have hl₁ := hall l₁ (by simp)
    have hl₂ := hall l₂ (by simp)
    have hall_rest : ∀ l ∈ rest, Even l.length ∧ 2 ≤ l.length :=
      fun l hl => hall l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
    obtain ⟨L_pair_ne, L_pair_prod, L_pair_nd, L_pair_mem, L_pair_supp⟩ :=
      invEvenCyclePairList_props hxs_nodup hxs_len hm hxs_out hflat_split.1
        hl₁.1 hl₁.2 hl₂.1 hl₂.2
    obtain ⟨L_rest, _, L_rest_prod, L_rest_nd, L_rest_mem, L_rest_supp⟩ :=
      invEvenCyclePairsAll hxs_nodup hxs_len hm hxs_out hflat_split.2.1 hev_rest hall_rest
    refine ⟨L_rest ++ invEvenCyclePairList xs l₁ l₂, fun _ => by simp [L_pair_ne], ?_, ?_, ?_, ?_⟩
    · rw [List.prod_append, L_rest_prod, L_pair_prod, ← map_mul]
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, mul_inv_rev]
    · rw [List.map_append, List.nodup_append]
      refine ⟨L_rest_nd, L_pair_nd, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hS₂
      obtain ⟨u₁, hu₁, _, _, _, hsu₁⟩ := L_rest_supp μ₁ hμ₁
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hsw₁⟩ := L_pair_supp μ₂ hμ₂
      exact support_pair_disjoint_of_ne hxs_out hflat_split.2.2 hμ_eq hu₁ hsu₁ hw₁ hw₂ hsw₁
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact L_rest_mem μ h1
      · exact L_pair_mem μ h2
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨u, hu, v, hv, huv, heq⟩ := L_rest_supp μ h1
        exact ⟨u, by simp [hu], v, by simp [hv], huv, heq⟩
      · obtain ⟨u, hu, v, hv, huv, heq⟩ := L_pair_supp μ h2
        rcases List.mem_append.mp hu with hu1 | hu2
        · rcases List.mem_append.mp hv with hv1 | hv2
          · exact ⟨u, by simp [hu1], v, by simp [hv1], huv, heq⟩
          · exact ⟨u, by simp [hu1], v, by simp [hv2], huv, heq⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · exact ⟨u, by simp [hu2], v, by simp [hv1], huv, heq⟩
          · exact ⟨u, by simp [hu2], v, by simp [hv2], huv, heq⟩

private theorem invOddCyclesAll {n d m : ℕ} {xs : List (Fin (n + d))}
    (hxs_nodup : xs.Nodup) (hxs_len : xs.length = m - 2) (hm : 3 ≤ m)
    (hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j) :
    ∀ {odds : List (List (Fin n))},
      odds.flatten.Nodup →
      (∀ l ∈ odds, Odd l.length ∧ 3 ≤ l.length) →
      ∃ L : List (Equiv.Perm (Fin (n + d))),
        (odds ≠ [] → L ≠ []) ∧
          L.prod = embedPerm n d (odds.map List.formPerm).prod⁻¹ ∧
          (L.map Equiv.Perm.support).Nodup ∧
          (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
          (∀ μ ∈ L, ∃ u ∈ odds.flatten, ∃ v ∈ odds.flatten, u ≠ v ∧
            μ.support = {Fin.castAdd d u, Fin.castAdd d v} ∪ xs.toFinset)
  | [], _, _ => ⟨[], fun h => (h rfl).elim, by simp, by simp, by simp, by simp⟩
  | l :: rest, hflat, hall => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    have hl := hall l (by simp)
    have hall_rest : ∀ l' ∈ rest, Odd l'.length ∧ 3 ≤ l'.length :=
      fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')
    obtain ⟨Lh_ne, Lh_prod, Lh_nd, Lh_mem, Lh_supp⟩ :=
      invOddCycleList_props hxs_nodup hxs_len hm hxs_out hflat.1 hl.1 hl.2
    obtain ⟨Lr, _, Lr_prod, Lr_nd, Lr_mem, Lr_supp⟩ :=
      invOddCyclesAll hxs_nodup hxs_len hm hxs_out hflat.2.1 hall_rest
    refine ⟨Lr ++ invOddCycleList xs l, fun _ => by simp [Lh_ne], ?_, ?_, ?_, ?_⟩
    · rw [List.prod_append, Lr_prod, Lh_prod, ← map_mul, List.map_cons, List.prod_cons,
        mul_inv_rev]
    · rw [List.map_append, List.nodup_append]
      refine ⟨Lr_nd, Lh_nd, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hS₂
      obtain ⟨u₁, hu₁, _, _, _, hsu₁⟩ := Lr_supp μ₁ hμ₁
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hsw₁⟩ := Lh_supp μ₂ hμ₂
      exact support_pair_disjoint_of_ne hxs_out hflat.2.2 hμ_eq hu₁ hsu₁ hw₁ hw₂ hsw₁
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact Lr_mem μ h1
      · exact Lh_mem μ h2
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨u, hu, v, hv, huv, heq⟩ := Lr_supp μ h1
        exact ⟨u, by simp [hu], v, by simp [hv], huv, heq⟩
      · obtain ⟨u, hu, v, hv, huv, heq⟩ := Lh_supp μ h2
        exact ⟨u, by simp [hu], v, by simp [hv], huv, heq⟩

/-- Theorem 3.5 (`\label{odd_thm}`, `keeler.tex` lines 827–836): for odd $m \ge 3$, $n \ge m$,
and $\sigma \in H_m$, there exists a nonempty list $L = [\mu_1, \dots, \mu_r]$ ($r \ge 1$) of
$m$-cycles in $S_{n+(m-2)} \setminus S_n$ permuting pairwise distinct $m$-element sets whose
product equals $\sigma^{-1}$. -/
theorem odd_thm {m n : ℕ} (hm_odd : Odd m) (hm : 3 ≤ m) (hn : m ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ mCycleSubgroup n m) :
    ∃ L : List (Equiv.Perm (Fin (n + (m - 2)))),
      L ≠ [] ∧
        L.prod = embedPerm n (m - 2) σ⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n (m - 2)).range := by
  let xs : List (Fin (n + (m - 2))) := List.ofFn (Fin.natAdd n)
  have hxs_nodup : xs.Nodup :=
    List.nodup_ofFn.mpr (Fin.natAdd_injective (m - 2) n)
  have hxs_len : xs.length = m - 2 := List.length_ofFn
  have hxs_out : ∀ y ∈ xs, ∃ j : Fin (m - 2), y = Fin.natAdd n j := by
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨j, rfl⟩
  by_cases hσ1 : σ = 1
  · subst hσ1
    obtain ⟨L, hne, hprod, hnd, hmem⟩ :=
      exists_id_mCycle_factorization hm hn hxs_nodup hxs_len hxs_out
    refine ⟨L, hne, ?_, hnd, hmem⟩
    simp [hprod]
  · have hHm_eq : mCycleSubgroup n m = alternatingGroup (Fin n) :=
      (mCycleSubgroup_eq_alternating_iff_odd hm hn).mpr hm_odd
    have hσA : σ ∈ alternatingGroup (Fin n) := hHm_eq ▸ hσ
    obtain ⟨p, hp⟩ := perm_exists_isCycleNotation σ
    have hp_ne : p ≠ [] := fun hnil => hσ1 ((Equiv.Perm.isCycleNotation_nil_iff.mp (hnil ▸ hp)))
    let odds := p.filter (fun l => l.length % 2 == 1)
    let evens := p.filter (fun l => !(l.length % 2 == 1))
    have hperm_oe : p ~ odds ++ evens := by
      simpa [odds, evens] using
        (List.filter_append_perm (fun l : List (Fin n) => l.length % 2 == 1) p).symm
    have hcomm_p : (p.map List.formPerm).Pairwise Commute :=
      hp.pairwise_disjoint.imp fun hd => hd.commute
    have hprod_oe : σ = (odds.map List.formPerm).prod * (evens.map List.formPerm).prod := by
      rw [← hp.prod_map_formPerm,
        prod_commute_perm (hperm_oe.map List.formPerm) hcomm_p,
        List.map_append, List.prod_append]
    have hflat_oe : (odds.flatten ++ evens.flatten).Nodup := by
      rw [← List.flatten_append]
      obtain ⟨hn_p, hd_p⟩ := List.nodup_flatten.mp hp.nodup_flatten
      refine List.nodup_flatten.mpr ⟨fun l hl => hn_p l (hperm_oe.symm.subset hl), ?_⟩
      exact (hperm_oe.pairwise_iff fun h => h.symm).mp hd_p
    rw [List.nodup_append] at hflat_oe
    have hodds_props : ∀ l ∈ odds, Odd l.length ∧ 3 ≤ l.length := by
      intro l hl
      simp only [odds, List.mem_filter, beq_iff_eq] at hl
      have h2 := hp.two_le_length l hl.1
      exact ⟨Nat.odd_iff.mpr hl.2, by omega⟩
    have hevens_props : ∀ l ∈ evens, Even l.length ∧ 2 ≤ l.length := by
      intro l hl
      simp only [evens, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hl
      have h2 := hp.two_le_length l hl.1
      exact ⟨Nat.even_iff.mpr (by omega), h2⟩
    have hevens_len_even : Even evens.length := by
      have hneg_sq : (-1 : ℤˣ) ^ 2 = 1 := by decide
      have hsign_σ : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσA
      rw [hprod_oe, map_mul] at hsign_σ
      have hsign_odds : (odds.map List.formPerm).prod.sign = 1 := by
        rw [map_list_prod]
        suffices ∀ x ∈ (odds.map List.formPerm).map Equiv.Perm.sign, x = (1 : ℤˣ) by
          exact List.prod_eq_one this
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := hx
        have hln := hp.nodup (List.mem_of_mem_filter hl)
        have hl2 := hp.two_le_length l (List.mem_of_mem_filter hl)
        rw [sign_formPerm_of_nodup hln hl2]
        obtain ⟨k, hk⟩ := (hodds_props l hl).1
        rw [hk, pow_add, pow_mul, hneg_sq, one_pow, one_mul]
        decide
      have hsign_evens : (evens.map List.formPerm).prod.sign = (-1 : ℤˣ) ^ evens.length := by
        rw [map_list_prod]
        have hmap_neg : (evens.map List.formPerm).map Equiv.Perm.sign =
            List.replicate evens.length (-1 : ℤˣ) := by
          rw [List.map_map]
          refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
          intro x hx
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
          have hln := hp.nodup (List.mem_of_mem_filter hl)
          have hl2 := hp.two_le_length l (List.mem_of_mem_filter hl)
          rw [Function.comp_apply, sign_formPerm_of_nodup hln hl2]
          obtain ⟨k, hk⟩ := (hevens_props l hl).1
          rw [hk, ← two_mul, pow_mul, hneg_sq, one_pow]
        rw [hmap_neg, List.prod_replicate]
      rw [hsign_odds, one_mul, hsign_evens] at hsign_σ
      by_contra hnot_even
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot_even
      rw [hk, pow_add, pow_mul, hneg_sq, one_pow, one_mul] at hsign_σ
      revert hsign_σ
      decide
    obtain ⟨Lo, Lo_ne, Lo_prod, Lo_nd, Lo_mem, Lo_supp⟩ :=
      invOddCyclesAll hxs_nodup hxs_len hm hxs_out hflat_oe.1 hodds_props
    obtain ⟨Le, Le_ne, Le_prod, Le_nd, Le_mem, Le_supp⟩ :=
      invEvenCyclePairsAll hxs_nodup hxs_len hm hxs_out hflat_oe.2.1 hevens_len_even hevens_props
    refine ⟨Le ++ Lo, ?_, ?_, ?_, ?_⟩
    · intro hnil
      rw [List.append_eq_nil_iff] at hnil
      by_cases hodds_nil : odds = []
      · have hevens_ne : evens ≠ [] := by
          intro hev_nil
          rw [hodds_nil, hev_nil, List.append_nil] at hperm_oe
          exact hp_ne (List.Perm.eq_nil hperm_oe)
        exact Le_ne hevens_ne hnil.1
      · exact Lo_ne hodds_nil hnil.2
    · rw [List.prod_append, Le_prod, Lo_prod, ← map_mul, hprod_oe, mul_inv_rev]
    · rw [List.map_append, List.nodup_append]
      refine ⟨Le_nd, Lo_nd, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hS₂
      obtain ⟨u₁, hu₁, _, _, _, hsu₁⟩ := Le_supp μ₁ hμ₁
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hsw₁⟩ := Lo_supp μ₂ hμ₂
      exact support_pair_disjoint_of_ne hxs_out hflat_oe.2.2 hμ_eq hu₁ hsu₁ hw₁ hw₂ hsw₁
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact Le_mem μ h1
      · exact Lo_mem μ h2

end OddAndEvenDecompositions

end Papers.arxiv_2311_18080

end
