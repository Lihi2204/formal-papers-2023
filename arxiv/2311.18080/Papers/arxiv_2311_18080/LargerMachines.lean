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

public import Papers.arxiv_2311_18080.LargerMachinesOdd

/-!
# Section 3.2 and Main $m$-Machine Theorem: Machines of Even and Arbitrary Sizes

This module completes Section 3 (Subsection 3.2: even $m \ge 4$) and proves the unified
Theorem 1.2 / Theorem 3.1 (`\label{main-n-theorem}`) of *Variations on Keeler's Theorem*
(`arXiv:2311.18080`).

## Main declarations

* `mCycleSubgroup_eq_top_of_even`: Lemma 3.6 (`keeler.tex` lines 882–884).
* `formPerm_even_fix_swap_identity`, `even_fix_transposition`: Lemma 3.7
  (`\label{even-fix-transpostion}`, `keeler.tex` lines 899–912).
* `even_thm`: Theorem 3.8 (`keeler.tex` lines 930–940).
* `example_even_three_and_four_cycle`: Example 3.9 (`keeler.tex` lines 948–956).
* `main_n_theorem`: Theorem 1.2 and Theorem 3.1 (`\label{main-n-theorem}`,
  `keeler.tex` lines 456–469 and 753–767).
* `witness_main_n_theorem_odd`, `witness_main_n_theorem_even`: concrete non-vacuity witnesses.
-/

public section

open scoped List

namespace Papers.arxiv_2311_18080

section EvenMachineSection32

/-- Lemma 3.6 (`keeler.tex` lines 882–884): for even $m \ge 2$ and $n \ge m$, $H_m = S_n$. -/
theorem mCycleSubgroup_eq_top_of_even {m n : ℕ} (hm : 2 ≤ m) (heven : Even m) (hn : m ≤ n) :
    mCycleSubgroup n m = ⊤ := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [mCycleSubgroup_def]
    have hset : {τ : Equiv.Perm (Fin n) | τ.IsCycle ∧ τ.support.card = 2} =
        {τ : Equiv.Perm (Fin n) | τ.IsSwap} := by
      ext τ
      exact isSwap_iff_isCycle_card.symm
    rw [hset]
    exact Equiv.Perm.closure_isSwap
  · by_cases hn5 : 5 ≤ n
    · obtain ⟨τ, hcyc, hcard⟩ := exists_mCycle_in_fin hm hn
      have hnt : Nontrivial (mCycleSubgroup n m) :=
        ⟨⟨⟨τ, mem_mCycleSubgroup_of_isCycle_card hcyc hcard⟩, ⟨1, Subgroup.one_mem _⟩,
          fun h => hcyc.ne_one (congrArg Subtype.val h)⟩⟩
      rcases normal_subgroup_eq_alternating_or_top hn5 (H := mCycleSubgroup n m) with hA | htop
      · exfalso
        have hmemA : τ ∈ alternatingGroup (Fin n) :=
          hA ▸ mem_mCycleSubgroup_of_isCycle_card hcyc hcard
        rw [Equiv.Perm.mem_alternatingGroup, hcyc.sign, hcard] at hmemA
        obtain ⟨k, rfl⟩ := heven
        have hpow : (-1 : ℤˣ) ^ (k + k) = 1 := by
          have hneg : (-1 : ℤˣ) ^ 2 = 1 := by decide
          rw [← two_mul, pow_mul, hneg, one_pow]
        rw [hpow] at hmemA
        revert hmemA
        decide
      · exact htop
    · have hm4_n4 : m = 4 ∧ n = 4 := by
        obtain ⟨k, rfl⟩ := heven
        omega
      rcases hm4_n4 with ⟨rfl, rfl⟩
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      intro σ hσ
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      have hex : ∃ a₁ a₂ : Fin 4,
          ([x, y, a₁, a₂] : List (Fin 4)).Nodup ∧
            Equiv.swap x y =
              ([x, y, a₁, a₂] : List (Fin 4)).formPerm *
                (([y, a₁, x, a₂] : List (Fin 4)).formPerm *
                  ([y, x, a₁, a₂] : List (Fin 4)).formPerm) := by
        revert x y hxy
        decide
      obtain ⟨a₁, a₂, hnod, hprod4⟩ := hex
      have h4_mem : ∀ l : List (Fin 4), l.Nodup → l.length = 4 →
          l.formPerm ∈ mCycleSubgroup 4 4 := by
        intro l hln hll
        exact mem_mCycleSubgroup_of_isCycle_card
          (isCycle_formPerm_of_nodup hln (by omega))
          (by rw [card_support_formPerm hln (by omega), hll])
      have hnA : ([y, a₁, x, a₂] : List (Fin 4)).Nodup := by
        have hp : ([y, a₁, x, a₂] : List (Fin 4)) ~ [x, y, a₁, a₂] :=
          (List.Perm.cons y (List.Perm.swap x a₁ [a₂])).trans (List.Perm.swap x y [a₁, a₂])
        exact hp.nodup_iff.mpr hnod
      have hnB : ([y, x, a₁, a₂] : List (Fin 4)).Nodup := by
        have hp : ([y, x, a₁, a₂] : List (Fin 4)) ~ [x, y, a₁, a₂] :=
          List.Perm.swap x y [a₁, a₂]
        exact hp.nodup_iff.mpr hnod
      rw [hprod4]
      exact Subgroup.mul_mem _ (h4_mem _ hnod rfl)
        (Subgroup.mul_mem _ (h4_mem _ hnA rfl) (h4_mem _ hnB rfl))

/-- Core algebraic identity of Lemma 3.7 (`\label{even-fix-transpostion}`, `keeler.tex` line 927):
$(a_1\; z^{\mathrm{rev}}\; y^{\mathrm{rev}}\; a_2)(a_1\; w^{\mathrm{rev}}\; a_2\; z)
(w\; a_1\; y\; a_2) = (a_1\; a_2)$. -/
theorem formPerm_even_fix_swap_identity {α : Type*} [DecidableEq α]
    {a₁ a₂ : α} {w y z : List α}
    (hnodup : ([a₁, a₂] ++ w ++ y ++ z).Nodup) :
    (a₁ :: (z.reverse ++ y.reverse ++ [a₂])).formPerm *
      (a₁ :: (w.reverse ++ [a₂] ++ z)).formPerm *
      (w ++ [a₁] ++ y ++ [a₂]).formPerm = Equiv.swap a₁ a₂ := by
  have hn_a12_wy : ([a₁, a₂] ++ w ++ y).Nodup :=
    hnodup.sublist (List.sublist_append_left ([a₁, a₂] ++ w ++ y) z)
  have hn_a12_wz : ([a₁, a₂] ++ w ++ z).Nodup := by
    have hs : ([a₁, a₂] ++ w ++ z).Sublist ([a₁, a₂] ++ w ++ y ++ z) := by
      simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (((List.nil_sublist y).append_right z).append_left w))
    exact hnodup.sublist hs
  have hn_a12_yz : ([a₁, a₂] ++ y ++ z).Nodup := by
    have hs : ([a₁, a₂] ++ y ++ z).Sublist ([a₁, a₂] ++ w ++ y ++ z) := by
      simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        ((List.nil_sublist w).append_right (y ++ z)))
    exact hnodup.sublist hs
  have hn_a12_y : ([a₁, a₂] ++ y).Nodup :=
    hn_a12_yz.sublist (List.sublist_append_left ([a₁, a₂] ++ y) z)
  have hn_m3 : (w ++ ([a₁] ++ y ++ [a₂])).Nodup := by
    have hp : (w ++ ([a₁] ++ y ++ [a₂])) ~ ([a₁, a₂] ++ w ++ y) := by
      calc
        w ++ ([a₁] ++ y ++ [a₂]) = w ++ (a₁ :: (y ++ [a₂])) := by simp
        _ ~ (a₁ :: (y ++ [a₂])) ++ w := List.perm_append_comm
        _ = a₁ :: (y ++ ([a₂] ++ w)) := by simp
        _ ~ a₁ :: (([a₂] ++ w) ++ y) := List.Perm.cons a₁ List.perm_append_comm
        _ = [a₁, a₂] ++ w ++ y := by simp
    exact hp.nodup_iff.mpr hn_a12_wy
  have hrot_m3 : (w ++ [a₁] ++ y ++ [a₂]).formPerm = ((a₁ :: (y ++ [a₂])) ++ w).formPerm := by
    simpa [List.append_assoc] using formPerm_append_comm (l₁ := w) (l₂ := [a₁] ++ y ++ [a₂]) hn_m3
  have hn_w_p : (a₁ :: (w ++ ([a₂] ++ z))).Nodup := by
    have hp : (a₁ :: (w ++ ([a₂] ++ z))) ~ ([a₁, a₂] ++ w ++ z) := by
      calc
        a₁ :: (w ++ ([a₂] ++ z)) = a₁ :: ((w ++ [a₂]) ++ z) := by simp
        _ ~ a₁ :: (([a₂] ++ w) ++ z) := List.Perm.cons a₁ (List.perm_append_comm.append_right z)
        _ = [a₁, a₂] ++ w ++ z := by simp
    exact hp.nodup_iff.mpr hn_a12_wz
  have hn_w_q : (a₁ :: ((y ++ [a₂]) ++ w)).Nodup := by
    have hp : (a₁ :: ((y ++ [a₂]) ++ w)) ~ ([a₁, a₂] ++ w ++ y) := by
      calc
        a₁ :: ((y ++ [a₂]) ++ w) = a₁ :: (y ++ ([a₂] ++ w)) := by simp
        _ ~ a₁ :: (([a₂] ++ w) ++ y) := List.Perm.cons a₁ List.perm_append_comm
        _ = [a₁, a₂] ++ w ++ y := by simp
    exact hp.nodup_iff.mpr hn_a12_wy
  have hstep1 :
      (a₁ :: (w.reverse ++ [a₂] ++ z)).formPerm * (w ++ [a₁] ++ y ++ [a₂]).formPerm =
        (a₁ :: ([a₂] ++ z)).formPerm * (a₁ :: (y ++ [a₂])).formPerm := by
    rw [hrot_m3]
    simpa [List.append_assoc] using
      formPerm_cancel_mid (a := a₁) (u := w) (p := [a₂] ++ z) (q := y ++ [a₂])
        (by simp) hn_w_p hn_w_q
  have hn_z_p : (a₁ :: (z ++ (y.reverse ++ [a₂]))).Nodup := by
    have hp : (a₁ :: (z ++ (y.reverse ++ [a₂]))) ~ ([a₁, a₂] ++ y ++ z) := by
      calc
        a₁ :: (z ++ (y.reverse ++ [a₂])) ~ a₁ :: ((y.reverse ++ [a₂]) ++ z) :=
          List.Perm.cons a₁ List.perm_append_comm
        _ ~ a₁ :: ((y ++ [a₂]) ++ z) :=
          List.Perm.cons a₁ (((List.reverse_perm y).append_right [a₂]).append_right z)
        _ ~ a₁ :: (([a₂] ++ y) ++ z) :=
          List.Perm.cons a₁ (List.perm_append_comm.append_right z)
        _ = [a₁, a₂] ++ y ++ z := by simp
    exact hp.nodup_iff.mpr hn_a12_yz
  have hn_z_q : (a₁ :: ([a₂] ++ z)).Nodup := by
    have hs : (a₁ :: ([a₂] ++ z)).Sublist ([a₁, a₂] ++ y ++ z) := by
      simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ ((List.nil_sublist y).append_right z))
    exact hn_a12_yz.sublist hs
  have hstep2 :
      (a₁ :: (z.reverse ++ y.reverse ++ [a₂])).formPerm * (a₁ :: ([a₂] ++ z)).formPerm =
        (a₁ :: (y.reverse ++ [a₂])).formPerm * ([a₁, a₂] : List α).formPerm := by
    simpa [List.append_assoc] using
      formPerm_cancel_mid (a := a₁) (u := z) (p := y.reverse ++ [a₂]) (q := [a₂])
        (by simp) hn_z_p hn_z_q
  rw [mul_assoc, hstep1, ← mul_assoc, hstep2]
  have hn_yrev : ((a₁ :: y.reverse) ++ [a₂]).Nodup := by
    have hp : ((a₁ :: y.reverse) ++ [a₂]) ~ ([a₁, a₂] ++ y) := by
      calc
        (a₁ :: y.reverse) ++ [a₂] = a₁ :: (y.reverse ++ [a₂]) := rfl
        _ ~ a₁ :: ([a₂] ++ y.reverse) := List.Perm.cons a₁ List.perm_append_comm
        _ ~ a₁ :: ([a₂] ++ y) := List.Perm.cons a₁ (List.Perm.cons a₂ (List.reverse_perm y))
        _ = [a₁, a₂] ++ y := rfl
    exact hp.nodup_iff.mpr hn_a12_y
  have hn_y : ((a₁ :: y) ++ [a₂]).Nodup := by
    have hp : ((a₁ :: y) ++ [a₂]) ~ ([a₁, a₂] ++ y) := by
      calc
        (a₁ :: y) ++ [a₂] = a₁ :: (y ++ [a₂]) := rfl
        _ ~ a₁ :: ([a₂] ++ y) := List.Perm.cons a₁ List.perm_append_comm
        _ = [a₁, a₂] ++ y := rfl
    exact hp.nodup_iff.mpr hn_a12_y
  have hrot_yrev : (a₁ :: (y.reverse ++ [a₂])).formPerm =
      Equiv.swap a₂ a₁ * (a₁ :: y).formPerm⁻¹ := by
    have hr1 : ((a₁ :: y.reverse) ++ [a₂]).formPerm = (a₂ :: a₁ :: y.reverse).formPerm :=
      formPerm_append_comm (l₁ := a₁ :: y.reverse) (l₂ := [a₂]) hn_yrev
    have hn_inner : ([a₁] ++ y.reverse).Nodup := hn_yrev.sublist (by simp)
    have hr2 : (a₁ :: y.reverse).formPerm = (a₁ :: y).formPerm⁻¹ := by
      have hrc : ([a₁] ++ y.reverse).formPerm = (y.reverse ++ [a₁]).formPerm :=
        formPerm_append_comm (l₁ := [a₁]) (l₂ := y.reverse) hn_inner
      simpa [← formPerm_reverse_eq_inv] using hrc
    calc
      (a₁ :: (y.reverse ++ [a₂])).formPerm
        = ((a₁ :: y.reverse) ++ [a₂]).formPerm := rfl
      _ = (a₂ :: a₁ :: y.reverse).formPerm := hr1
      _ = Equiv.swap a₂ a₁ * (a₁ :: y.reverse).formPerm := List.formPerm_cons_cons _ _ _
      _ = Equiv.swap a₂ a₁ * (a₁ :: y).formPerm⁻¹ := by rw [hr2]
  have hrot_y : (a₁ :: (y ++ [a₂])).formPerm =
      Equiv.swap a₂ a₁ * (a₁ :: y).formPerm := by
    have hr1 : ((a₁ :: y) ++ [a₂]).formPerm = (a₂ :: a₁ :: y).formPerm :=
      formPerm_append_comm (l₁ := a₁ :: y) (l₂ := [a₂]) hn_y
    calc
      (a₁ :: (y ++ [a₂])).formPerm = ((a₁ :: y) ++ [a₂]).formPerm := rfl
      _ = (a₂ :: a₁ :: y).formPerm := hr1
      _ = Equiv.swap a₂ a₁ * (a₁ :: y).formPerm := List.formPerm_cons_cons _ _ _
  rw [hrot_yrev, hrot_y]
  simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
    Equiv.swap_comm a₂ a₁, mul_assoc, Equiv.swap_mul_self_mul, inv_mul_cancel]

/-- First outsider block $[w]$ of size $m/2 - 1$ inside `Fin (n + 3 * (m / 2 - 1))`
(`keeler.tex` lines 916–922). -/
@[expose]
def evenOutsiderW (n m : ℕ) : List (Fin (n + 3 * (m / 2 - 1))) :=
  List.ofFn (fun i : Fin (m / 2 - 1) => Fin.natAdd n ⟨i.val, by omega⟩)

/-- Second outsider block $[y]$ of size $m/2 - 1$ inside `Fin (n + 3 * (m / 2 - 1))`. -/
@[expose]
def evenOutsiderY (n m : ℕ) : List (Fin (n + 3 * (m / 2 - 1))) :=
  List.ofFn (fun i : Fin (m / 2 - 1) => Fin.natAdd n ⟨(m / 2 - 1) + i.val, by omega⟩)

/-- Third outsider block $[z]$ of size $m/2 - 1$ inside `Fin (n + 3 * (m / 2 - 1))`. -/
@[expose]
def evenOutsiderZ (n m : ℕ) : List (Fin (n + 3 * (m / 2 - 1))) :=
  List.ofFn (fun i : Fin (m / 2 - 1) => Fin.natAdd n ⟨2 * (m / 2 - 1) + i.val, by omega⟩)

/-- Three $m$-cycles inverting a transposition `(a₁ a₂)` in $S_{n+3(m/2-1)} \setminus S_n$
(`keeler.tex` Lemma 3.7, line 927). -/
@[expose]
def evenFixSwapList (n m : ℕ) (a₁ a₂ : Fin n) :
    List (Equiv.Perm (Fin (n + 3 * (m / 2 - 1)))) :=
  let d := 3 * (m / 2 - 1)
  let w := evenOutsiderW n m
  let y := evenOutsiderY n m
  let z := evenOutsiderZ n m
  [(Fin.castAdd d a₁ :: (z.reverse ++ y.reverse ++ [Fin.castAdd d a₂])).formPerm,
    (Fin.castAdd d a₁ :: (w.reverse ++ [Fin.castAdd d a₂] ++ z)).formPerm,
    (w ++ [Fin.castAdd d a₁] ++ y ++ [Fin.castAdd d a₂]).formPerm]

private theorem evenOutsider_blocks_props (n : ℕ) {m : ℕ} (hm4 : 4 ≤ m) :
    let d := 3 * (m / 2 - 1)
    let w := evenOutsiderW n m
    let y := evenOutsiderY n m
    let z := evenOutsiderZ n m
    w.length = m / 2 - 1 ∧
      y.length = m / 2 - 1 ∧
      z.length = m / 2 - 1 ∧
      (w ++ y ++ z).Nodup ∧
      (∀ x ∈ w ++ y ++ z, ∃ j : Fin d, x = Fin.natAdd n j) := by
  have _ := hm4
  dsimp only
  refine ⟨List.length_ofFn, List.length_ofFn, List.length_ofFn, ?_, ?_⟩
  · have hval_inj :
        ((evenOutsiderW n m ++ evenOutsiderY n m ++ evenOutsiderZ n m).map Fin.val).Nodup := by
      rw [List.map_append, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · simp only [evenOutsiderW, List.map_ofFn]
          refine List.nodup_ofFn.mpr fun i j hij => Fin.ext ?_
          simpa [Function.comp_apply] using hij
        · simp only [evenOutsiderY, List.map_ofFn]
          refine List.nodup_ofFn.mpr fun i j hij => Fin.ext ?_
          simp only [Function.comp_apply, Fin.val_natAdd] at hij
          omega
        · intro u hu v hv huv
          simp only [evenOutsiderW, evenOutsiderY, List.mem_map, List.mem_ofFn] at hu hv
          obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hu
          obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hv
          simp only [Fin.val_natAdd] at huv
          omega
      · simp only [evenOutsiderZ, List.map_ofFn]
        refine List.nodup_ofFn.mpr fun i j hij => Fin.ext ?_
        simp only [Function.comp_apply, Fin.val_natAdd] at hij
        omega
      · intro u hu v hv huv
        simp only [evenOutsiderZ, List.mem_map, List.mem_ofFn] at hv
        obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hv
        rcases List.mem_append.mp hu with huW | huY
        · simp only [evenOutsiderW, List.mem_map, List.mem_ofFn] at huW
          obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := huW
          simp only [Fin.val_natAdd] at huv
          omega
        · simp only [evenOutsiderY, List.mem_map, List.mem_ofFn] at huY
          obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := huY
          simp only [Fin.val_natAdd] at huv
          omega
    exact List.Nodup.of_map Fin.val hval_inj
  · intro x hx
    rcases List.mem_append.mp hx with hwy | hz
    · rcases List.mem_append.mp hwy with hw | hy
      · simp only [evenOutsiderW, List.mem_ofFn] at hw
        obtain ⟨i, rfl⟩ := hw
        exact ⟨⟨i.val, by omega⟩, rfl⟩
      · simp only [evenOutsiderY, List.mem_ofFn] at hy
        obtain ⟨i, rfl⟩ := hy
        exact ⟨⟨(m / 2 - 1) + i.val, by omega⟩, rfl⟩
    · simp only [evenOutsiderZ, List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact ⟨⟨2 * (m / 2 - 1) + i.val, by omega⟩, rfl⟩

private theorem evenFixSwapList_props {n m : ℕ} (heven : Even m) (hm4 : 4 ≤ m)
    {a₁ a₂ : Fin n} (ha₁₂ : a₁ ≠ a₂) :
    let d := 3 * (m / 2 - 1)
    let w := evenOutsiderW n m
    let y := evenOutsiderY n m
    let z := evenOutsiderZ n m
    let L := evenFixSwapList n m a₁ a₂
    L.prod = embedPerm n d (Equiv.swap a₁ a₂)⁻¹ ∧
      (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
      L.map Equiv.Perm.support =
        [{Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ y.toFinset ∪ z.toFinset,
          {Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ w.toFinset ∪ z.toFinset,
          {Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ w.toFinset ∪ y.toFinset] ∧
      (L.map Equiv.Perm.support).Nodup := by
  obtain ⟨hw_len, hy_len, hz_len, hwyz_nodup, hwyz_out⟩ := evenOutsider_blocks_props n hm4
  set d := 3 * (m / 2 - 1)
  set w := evenOutsiderW n m
  set y := evenOutsiderY n m
  set z := evenOutsiderZ n m
  have hm_eq : 2 * (m / 2 - 1) + 2 = m := by
    obtain ⟨k, rfl⟩ := heven
    omega
  have hall_nodup : ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y ++ z).Nodup := by
    have h12 : ([Fin.castAdd d a₁, Fin.castAdd d a₂] : List (Fin (n + d))).Nodup := by
      simp [(Fin.castAdd_injective n d).ne ha₁₂]
    rw [List.append_assoc, List.append_assoc, List.nodup_append]
    refine ⟨h12, by simpa [List.append_assoc] using hwyz_nodup, ?_⟩
    intro u hu v hv huv
    subst huv
    have hv' : u ∈ w ++ y ++ z := by simpa [List.append_assoc] using hv
    obtain ⟨j, hj⟩ := hwyz_out u hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have hval := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  let l₁ := Fin.castAdd d a₁ :: (z.reverse ++ y.reverse ++ [Fin.castAdd d a₂])
  let l₂ := Fin.castAdd d a₁ :: (w.reverse ++ [Fin.castAdd d a₂] ++ z)
  let l₃ := w ++ [Fin.castAdd d a₁] ++ y ++ [Fin.castAdd d a₂]
  have hn1 : l₁.Nodup := by
    have hp : l₁ ~ ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ y ++ z) := by
      calc
        l₁ = Fin.castAdd d a₁ :: ((z.reverse ++ y.reverse) ++ [Fin.castAdd d a₂]) := by
          simp [l₁, List.append_assoc]
        _ ~ Fin.castAdd d a₁ :: ([Fin.castAdd d a₂] ++ (z.reverse ++ y.reverse)) :=
          List.Perm.cons _ List.perm_append_comm
        _ ~ Fin.castAdd d a₁ :: ([Fin.castAdd d a₂] ++ (y.reverse ++ z.reverse)) :=
          List.Perm.cons _ (List.perm_append_comm.append_left [Fin.castAdd d a₂])
        _ ~ Fin.castAdd d a₁ :: ([Fin.castAdd d a₂] ++ (y ++ z)) :=
          List.Perm.cons _
            (((List.reverse_perm y).append (List.reverse_perm z)).append_left [Fin.castAdd d a₂])
        _ = [Fin.castAdd d a₁, Fin.castAdd d a₂] ++ y ++ z := by simp
    refine hp.nodup_iff.mpr ?_
    have hs : ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ y ++ z).Sublist
        ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y ++ z) := by
      simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        ((List.nil_sublist w).append_right (y ++ z)))
    exact hall_nodup.sublist hs
  have hn2 : l₂.Nodup := by
    have hp : l₂ ~ ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ z) := by
      calc
        l₂ = Fin.castAdd d a₁ :: ((w.reverse ++ [Fin.castAdd d a₂]) ++ z) := rfl
        _ ~ Fin.castAdd d a₁ :: (([Fin.castAdd d a₂] ++ w.reverse) ++ z) :=
          List.Perm.cons _ (List.perm_append_comm.append_right z)
        _ ~ Fin.castAdd d a₁ :: (([Fin.castAdd d a₂] ++ w) ++ z) :=
          List.Perm.cons _ (((List.reverse_perm w).append_left [Fin.castAdd d a₂]).append_right z)
        _ = [Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ z := by simp
    refine hp.nodup_iff.mpr ?_
    have hs : ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ z).Sublist
        ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y ++ z) := by
      simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (((List.nil_sublist y).append_right z).append_left w))
    exact hall_nodup.sublist hs
  have hn3 : l₃.Nodup := by
    have hp : l₃ ~ ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y) := by
      calc
        l₃ = (w ++ ([Fin.castAdd d a₁] ++ y)) ++ [Fin.castAdd d a₂] := by
          simp [l₃, List.append_assoc]
        _ ~ [Fin.castAdd d a₂] ++ (w ++ ([Fin.castAdd d a₁] ++ y)) := List.perm_append_comm
        _ = [Fin.castAdd d a₂] ++ ((w ++ [Fin.castAdd d a₁]) ++ y) := by simp [List.append_assoc]
        _ ~ [Fin.castAdd d a₂] ++ (([Fin.castAdd d a₁] ++ w) ++ y) :=
          (List.perm_append_comm.append_right y).append_left [Fin.castAdd d a₂]
        _ ~ ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y) := by
          simp only [List.cons_append, List.nil_append]
          exact List.Perm.swap _ _ _
    refine hp.nodup_iff.mpr ?_
    exact hall_nodup.sublist
      (List.sublist_append_left ([Fin.castAdd d a₁, Fin.castAdd d a₂] ++ w ++ y) z)
  have hlen1 : l₁.length = m := by simp [l₁, hy_len, hz_len]; omega
  have hlen2 : l₂.length = m := by simp [l₂, hw_len, hz_len]; omega
  have hlen3 : l₃.length = m := by simp [l₃, hw_len, hy_len]; omega
  let i₀ : Fin (m / 2 - 1) := ⟨0, by omega⟩
  let w₀ : Fin (n + d) := Fin.natAdd n ⟨0, by omega⟩
  let y₀ : Fin (n + d) := Fin.natAdd n ⟨m / 2 - 1, by omega⟩
  let z₀ : Fin (n + d) := Fin.natAdd n ⟨2 * (m / 2 - 1), by omega⟩
  have hw₀_mem : w₀ ∈ w := List.mem_ofFn.mpr ⟨i₀, rfl⟩
  have hy₀_mem : y₀ ∈ y := by
    refine List.mem_ofFn.mpr ⟨i₀, ?_⟩
    ext
    simp [i₀, y₀]
  have hz₀_mem : z₀ ∈ z := by
    refine List.mem_ofFn.mpr ⟨i₀, ?_⟩
    ext
    simp [i₀, z₀]
  have hsupp_eq :
      (evenFixSwapList n m a₁ a₂).map Equiv.Perm.support =
        [{Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ y.toFinset ∪ z.toFinset,
          {Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ w.toFinset ∪ z.toFinset,
          {Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ w.toFinset ∪ y.toFinset] := by
    change [l₁.formPerm.support, l₂.formPerm.support, l₃.formPerm.support] = _
    rw [support_formPerm_eq_toFinset hn1 (by omega),
      support_formPerm_eq_toFinset hn2 (by omega),
      support_formPerm_eq_toFinset hn3 (by omega)]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · ext u; simp [l₁]; tauto
    · ext u; simp [l₂]
    · ext u; simp [l₃]
  refine ⟨?_, ?_, hsupp_eq, ?_⟩
  · change l₁.formPerm * (l₂.formPerm * (l₃.formPerm * 1)) = _
    rw [mul_one, ← mul_assoc, formPerm_even_fix_swap_identity hall_nodup,
      Equiv.swap_inv, embedPerm_swap]
  · intro μ hμ
    change μ ∈ [l₁.formPerm, l₂.formPerm, l₃.formPerm] at hμ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl | rfl
    · refine ⟨isCycle_formPerm_of_nodup hn1 (by omega), ?_, ?_⟩
      · rw [card_support_formPerm hn1 (by omega), hlen1]
      · rw [notMem_range_embedPerm_iff]
        refine ⟨⟨2 * (m / 2 - 1), by omega⟩, ?_⟩
        rw [← Equiv.Perm.mem_support, support_formPerm_eq_toFinset hn1 (by omega),
          List.mem_toFinset]
        change z₀ ∈ l₁
        simp [l₁, hz₀_mem]
    · refine ⟨isCycle_formPerm_of_nodup hn2 (by omega), ?_, ?_⟩
      · rw [card_support_formPerm hn2 (by omega), hlen2]
      · rw [notMem_range_embedPerm_iff]
        refine ⟨⟨2 * (m / 2 - 1), by omega⟩, ?_⟩
        rw [← Equiv.Perm.mem_support, support_formPerm_eq_toFinset hn2 (by omega),
          List.mem_toFinset]
        change z₀ ∈ l₂
        simp [l₂, hz₀_mem]
    · refine ⟨isCycle_formPerm_of_nodup hn3 (by omega), ?_, ?_⟩
      · rw [card_support_formPerm hn3 (by omega), hlen3]
      · rw [notMem_range_embedPerm_iff]
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← Equiv.Perm.mem_support, support_formPerm_eq_toFinset hn3 (by omega),
          List.mem_toFinset]
        change w₀ ∈ l₃
        simp [l₃, hw₀_mem]
  · rw [hsupp_eq, List.nodup_cons, List.nodup_cons]
    have hw₀_not_S1 :
        w₀ ∉ ({Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ y.toFinset ∪ z.toFinset :
          Finset (Fin (n + d))) := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        y, z, evenOutsiderY, evenOutsiderZ, List.mem_ofFn]
      rintro (((h | h) | ⟨i, hi⟩) | ⟨i, hi⟩)
      · have hv := congrArg Fin.val h; simp [w₀] at hv; omega
      · have hv := congrArg Fin.val h; simp [w₀] at hv; omega
      · have hv := congrArg Fin.val hi; simp [w₀] at hv; omega
      · have hv := congrArg Fin.val hi; simp [w₀] at hv; omega
    have hy₀_not_S2 :
        y₀ ∉ ({Fin.castAdd d a₁, Fin.castAdd d a₂} ∪ w.toFinset ∪ z.toFinset :
          Finset (Fin (n + d))) := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        w, z, evenOutsiderW, evenOutsiderZ, List.mem_ofFn]
      rintro (((h | h) | ⟨i, hi⟩) | ⟨i, hi⟩)
      · have hv := congrArg Fin.val h; simp [y₀] at hv; omega
      · have hv := congrArg Fin.val h; simp [y₀] at hv; omega
      · have hv := congrArg Fin.val hi; simp [y₀] at hv; omega
      · have hv := congrArg Fin.val hi; simp [y₀] at hv; omega
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => hw₀_not_S1 (h ▸ by simp [hw₀_mem]),
        fun h => hw₀_not_S1 (h ▸ by simp [hw₀_mem])⟩
    · simp only [List.mem_singleton]
      exact fun h => hy₀_not_S2 (h ▸ by simp [hy₀_mem])

/-- Lemma 3.7 (`\label{even-fix-transpostion}`, `keeler.tex` lines 899–912): for even $m \ge 4$,
$n \ge m$, and any transposition $\sigma \in S_n$, there exist $\mu_1, \mu_2, \mu_3 \in
S_{n+3(m/2-1)} \setminus S_n$ such that $\sigma^{-1} = \mu_1 \mu_2 \mu_3$ and $\mu_1, \mu_2, \mu_3$
are $m$-cycles permuting pairwise distinct $m$-element sets. -/
theorem even_fix_transposition {m n : ℕ} (heven : Even m) (hm4 : 4 ≤ m) (_hn : m ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.IsSwap) :
    ∃ μ₁ μ₂ μ₃ : Equiv.Perm (Fin (n + 3 * (m / 2 - 1))),
      μ₁ ∉ (embedPerm n (3 * (m / 2 - 1))).range ∧
        μ₂ ∉ (embedPerm n (3 * (m / 2 - 1))).range ∧
        μ₃ ∉ (embedPerm n (3 * (m / 2 - 1))).range ∧
        embedPerm n (3 * (m / 2 - 1)) σ⁻¹ = μ₁ * μ₂ * μ₃ ∧
        μ₁.IsCycle ∧ μ₂.IsCycle ∧ μ₃.IsCycle ∧
        μ₁.support.card = m ∧ μ₂.support.card = m ∧ μ₃.support.card = m ∧
        [μ₁.support, μ₂.support, μ₃.support].Nodup := by
  obtain ⟨a₁, a₂, ha₁₂, rfl⟩ := hσ
  obtain ⟨hprod, hmem, _, hnodup⟩ := evenFixSwapList_props heven hm4 ha₁₂
  rcases hL : evenFixSwapList n m a₁ a₂ with _ | ⟨μ₁, _ | ⟨μ₂, _ | ⟨μ₃, _ | _⟩⟩⟩
  · simp [evenFixSwapList] at hL
  · simp [evenFixSwapList] at hL
  · simp [evenFixSwapList] at hL
  · rw [hL] at hprod hmem hnodup
    have h1 := hmem μ₁ (by simp)
    have h2 := hmem μ₂ (by simp)
    have h3 := hmem μ₃ (by simp)
    refine ⟨μ₁, μ₂, μ₃, h1.2.2, h2.2.2, h3.2.2, ?_, h1.1, h2.1, h3.1,
      h1.2.1, h2.2.1, h3.2.1, ?_⟩
    · simpa [mul_assoc] using hprod.symm
    · simpa using hnodup
  · simp [evenFixSwapList] at hL

/-- Inverts any single cycle list `l` ($\ge 2$) when $m \ge 4$ is even (`keeler.tex` Theorem 3.8
proof, lines 942–946). -/
@[expose]
def invAnyCycleEvenM (n m : ℕ) (l : List (Fin n)) :
    List (Equiv.Perm (Fin (n + 3 * (m / 2 - 1)))) :=
  let xs := evenOutsiderW n m ++ evenOutsiderY n m
  if l.length % 2 = 1 then
    invOddCycleList xs l
  else
    match l.reverse with
    | u₂ :: u₁ :: rinit =>
        evenFixSwapList n m u₁ u₂ ++
          (if rinit = [] then [] else invOddCycleList xs (rinit.reverse ++ [u₁]))
    | _ => []

private theorem invAnyCycleEvenM_props {n m : ℕ} (heven : Even m) (hm4 : 4 ≤ m)
    {l : List (Fin n)} (hl_nodup : l.Nodup) (hl_len : 2 ≤ l.length) :
    let d := 3 * (m / 2 - 1)
    let L := invAnyCycleEvenM n m l
    L ≠ [] ∧
      L.prod = embedPerm n d l.formPerm⁻¹ ∧
      (L.map Equiv.Perm.support).Nodup ∧
      (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
      (∀ μ ∈ L, ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧
        ∀ q : Fin n, Fin.castAdd d q ∈ μ.support ↔ q = u ∨ q = v) := by
  obtain ⟨hw_len, hy_len, _, hwyz_nodup, hwyz_out⟩ := evenOutsider_blocks_props n hm4
  set d := 3 * (m / 2 - 1)
  let xs := evenOutsiderW n m ++ evenOutsiderY n m
  have hxs_nodup : xs.Nodup :=
    hwyz_nodup.sublist (List.sublist_append_left xs (evenOutsiderZ n m))
  have hxs_len : xs.length = m - 2 := by
    rw [List.length_append, hw_len, hy_len]
    obtain ⟨k, rfl⟩ := heven
    omega
  have hxs_out : ∀ x ∈ xs, ∃ j : Fin d, x = Fin.natAdd n j :=
    fun x hx => hwyz_out x (List.mem_append_left _ hx)
  have no_cast_in_out : ∀ (q : Fin n) (x : Fin (n + d)),
      x ∈ evenOutsiderW n m ++ evenOutsiderY n m ++ evenOutsiderZ n m →
      Fin.castAdd d q ≠ x := by
    intro q x hx heq
    obtain ⟨j, rfl⟩ := hwyz_out x hx
    have hv := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  dsimp only [invAnyCycleEvenM]
  split_ifs with hodd_mod
  · have hodd : Odd l.length := Nat.odd_iff.mpr hodd_mod
    have hlen3 : 3 ≤ l.length := by omega
    obtain ⟨hne, hprod, hnd, hmem, hsupp⟩ :=
      invOddCycleList_props hxs_nodup hxs_len (by omega) hxs_out hl_nodup hodd hlen3
    refine ⟨hne, hprod, hnd, hmem, ?_⟩
    intro μ hμ
    obtain ⟨u, hu, v, hv, huv, heq⟩ := hsupp μ hμ
    refine ⟨u, hu, v, hv, huv, fun q => ?_⟩
    rw [heq]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      Fin.castAdd_inj]
    constructor
    · rintro (hq | hqx)
      · exact hq
      · exact (no_cast_in_out q _ (List.mem_append_left _ hqx) rfl).elim
    · exact Or.inl
  · have heven_l : Even l.length := Nat.even_iff.mpr (by omega)
    obtain ⟨init, u₁, u₂, rfl⟩ := exists_append_pair_of_two_le hl_len
    have hu₁_mem : u₁ ∈ init ++ [u₁, u₂] := by simp
    have hu₂_mem : u₂ ∈ init ++ [u₁, u₂] := by simp
    have hu₁₂ : u₁ ≠ u₂ := by
      rw [List.nodup_append] at hl_nodup
      exact (List.nodup_cons.mp hl_nodup.2.1).1 ∘ List.mem_singleton.mpr
    have hu₂_not_init : u₂ ∉ init ++ [u₁] := by
      intro hm
      rcases List.mem_append.mp hm with hm0 | hm1
      · exact (List.nodup_append.mp hl_nodup).2.2 u₂ hm0 u₂ (by simp) rfl
      · exact hu₁₂ (List.mem_singleton.mp hm1).symm
    obtain ⟨hsw_prod, hsw_mem, hsw_supp, hsw_nd⟩ := evenFixSwapList_props heven hm4 hu₁₂
    have hsw_cast : ∀ μ ∈ evenFixSwapList n m u₁ u₂,
        ∀ q : Fin n, Fin.castAdd d q ∈ μ.support ↔ q = u₁ ∨ q = u₂ := by
      intro μ hμ q
      have hμ_supp : μ.support ∈ (evenFixSwapList n m u₁ u₂).map Equiv.Perm.support :=
        List.mem_map_of_mem hμ
      rw [hsw_supp] at hμ_supp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ_supp
      rcases hμ_supp with heq | heq | heq
      · rw [heq]
        simp only [d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          Fin.castAdd_inj]
        refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
        rintro ((hq | hqy) | hqz)
        · exact hq
        · exact (no_cast_in_out q _
            (List.mem_append_left _ (List.mem_append_right _ hqy)) rfl).elim
        · exact (no_cast_in_out q _ (List.mem_append_right _ hqz) rfl).elim
      · rw [heq]
        simp only [d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          Fin.castAdd_inj]
        refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
        rintro ((hq | hqw) | hqz)
        · exact hq
        · exact (no_cast_in_out q _
            (List.mem_append_left _ (List.mem_append_left _ hqw)) rfl).elim
        · exact (no_cast_in_out q _ (List.mem_append_right _ hqz) rfl).elim
      · rw [heq]
        simp only [d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          Fin.castAdd_inj]
        refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
        rintro ((hq | hqw) | hqy)
        · exact hq
        · exact (no_cast_in_out q _
            (List.mem_append_left _ (List.mem_append_left _ hqw)) rfl).elim
        · exact (no_cast_in_out q _
            (List.mem_append_left _ (List.mem_append_right _ hqy)) rfl).elim
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.reverse_reverse]
    split_ifs with hnil
    · have hinit : init = [] := List.reverse_eq_nil_iff.mp hnil
      subst hinit
      simp only [List.append_nil, List.nil_append]
      refine ⟨by simp [evenFixSwapList], ?_, hsw_nd, hsw_mem, ?_⟩
      · simpa [List.formPerm_cons_cons] using hsw_prod
      · intro μ hμ
        exact ⟨u₁, by simp, u₂, by simp, hu₁₂, hsw_cast μ hμ⟩
    · have hinit_ne : init ≠ [] := fun h => hnil (by simp [h])
      have hlen_odd : 3 ≤ (init ++ [u₁]).length := by
        rcases init with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
        · exact (hinit_ne rfl).elim
        · simp only [List.singleton_append, List.length_cons, List.length_nil] at heven_l
          obtain ⟨k, hk⟩ := heven_l
          omega
        · simp
      have hodd_init : Odd (init ++ [u₁]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at heven_l ⊢
        obtain ⟨k, hk⟩ := heven_l
        exact ⟨k - 1, by omega⟩
      have hnod_init : (init ++ [u₁]).Nodup := hl_nodup.sublist (by simp)
      obtain ⟨_, hp_init, hnd_init, hm_init, hs_init⟩ :=
        invOddCycleList_props hxs_nodup hxs_len (by omega) hxs_out hnod_init hodd_init hlen_odd
      refine ⟨by simp [evenFixSwapList], ?_, ?_, ?_, ?_⟩
      · rw [List.prod_append, hsw_prod, hp_init, ← map_mul, List.formPerm_append_pair, mul_inv_rev]
      · rw [List.map_append, List.nodup_append]
        refine ⟨hsw_nd, hnd_init, ?_⟩
        intro S₁ hS₁ S₂ hS₂ heq
        subst heq
        obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
        obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hS₂
        obtain ⟨w₁, hw₁, w₂, hw₂, _, hw_eq⟩ := hs_init μ₂ hμ₂
        have hu₂_in : Fin.castAdd d u₂ ∈ μ₂.support := by
          rw [hμ_eq, hsw_cast μ₁ hμ₁ u₂]
          exact Or.inr rfl
        rw [hw_eq] at hu₂_in
        simp only [d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          Fin.castAdd_inj] at hu₂_in
        rcases hu₂_in with (rfl | rfl) | hqx
        · exact hu₂_not_init hw₁
        · exact hu₂_not_init hw₂
        · exact (no_cast_in_out u₂ _ (List.mem_append_left _ hqx) rfl).elim
      · intro μ hμ
        rcases List.mem_append.mp hμ with h1 | h2
        · exact hsw_mem μ h1
        · exact hm_init μ h2
      · intro μ hμ
        rcases List.mem_append.mp hμ with h1 | h2
        · exact ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂, hsw_cast μ h1⟩
        · obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_eq⟩ := hs_init μ h2
          have hw₁' : w₁ ∈ init ++ [u₁, u₂] := by
            rcases List.mem_append.mp hw₁ with h | h
            · exact List.mem_append_left _ h
            · simp [List.mem_singleton.mp h]
          have hw₂' : w₂ ∈ init ++ [u₁, u₂] := by
            rcases List.mem_append.mp hw₂ with h | h
            · exact List.mem_append_left _ h
            · simp [List.mem_singleton.mp h]
          refine ⟨w₁, hw₁', w₂, hw₂', hw_ne, fun q => ?_⟩
          rw [hw_eq]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
            Fin.castAdd_inj]
          refine ⟨?_, Or.inl⟩
          rintro (hq | hqx)
          · exact hq
          · exact (no_cast_in_out q _ (List.mem_append_left _ hqx) rfl).elim

private theorem invCycleNotationEvenM {n m : ℕ} (heven : Even m) (hm4 : 4 ≤ m) :
    ∀ {p : List (List (Fin n))},
      p.flatten.Nodup →
      (∀ l ∈ p, 2 ≤ l.length) →
      let d := 3 * (m / 2 - 1)
      let L := p.reverse.flatMap (invAnyCycleEvenM n m)
      (p ≠ [] → L ≠ []) ∧
        L.prod = embedPerm n d (p.map List.formPerm).prod⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧ μ ∉ (embedPerm n d).range) ∧
        (∀ μ ∈ L, ∃ u ∈ p.flatten, ∃ v ∈ p.flatten, u ≠ v ∧
          ∀ q : Fin n, Fin.castAdd d q ∈ μ.support ↔ q = u ∨ q = v)
  | [], _, _ => ⟨fun h => (h rfl).elim, by simp, by simp, by simp, by simp⟩
  | l :: qs, hflat, hall => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    have hl2 := hall l (by simp)
    have hqs2 : ∀ l' ∈ qs, 2 ≤ l'.length := fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')
    obtain ⟨Lh_ne, Lh_prod, Lh_nd, Lh_mem, Lh_cast⟩ :=
      invAnyCycleEvenM_props heven hm4 hflat.1 hl2
    obtain ⟨_, Lq_prod, Lq_nd, Lq_mem, Lq_cast⟩ :=
      invCycleNotationEvenM heven hm4 hflat.2.1 hqs2
    dsimp only
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
    refine ⟨fun _ => by simp [Lh_ne], ?_, ?_, ?_, ?_⟩
    · rw [List.prod_append, Lq_prod, Lh_prod, ← map_mul, List.map_cons, List.prod_cons,
        mul_inv_rev]
    · rw [List.map_append, List.nodup_append]
      refine ⟨Lq_nd, Lh_nd, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hμ_eq⟩ := List.mem_map.mp hS₂
      obtain ⟨u₁, hu₁, _, _, _, hcast₁⟩ := Lq_cast μ₁ hμ₁
      obtain ⟨w₁, hw₁, w₂, hw₂, _, hcast₂⟩ := Lh_cast μ₂ hμ₂
      have hu₁_mem : Fin.castAdd (3 * (m / 2 - 1)) u₁ ∈ μ₂.support := by
        rw [hμ_eq, hcast₁ u₁]
        exact Or.inl rfl
      rcases (hcast₂ u₁).mp hu₁_mem with rfl | rfl
      · exact hflat.2.2 u₁ hw₁ u₁ hu₁ rfl
      · exact hflat.2.2 u₁ hw₂ u₁ hu₁ rfl
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact Lq_mem μ h1
      · exact Lh_mem μ h2
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨u, hu, v, hv, huv, hc⟩ := Lq_cast μ h1
        exact ⟨u, by simp [hu], v, by simp [hv], huv, hc⟩
      · obtain ⟨u, hu, v, hv, huv, hc⟩ := Lh_cast μ h2
        exact ⟨u, by simp [hu], v, by simp [hv], huv, hc⟩

/-- Theorem 3.8 (`keeler.tex` lines 930–940): for even $m \ge 4$, $n \ge m$, and any
$\sigma \in H_m = S_n$, there exists a nonempty list $L = [\mu_1, \dots, \mu_r]$ of $m$-cycles
in $S_{n+3(m/2-1)} \setminus S_n$ permuting pairwise distinct $m$-element sets whose product
equals $\sigma^{-1}$. -/
theorem even_thm {m n : ℕ} (heven : Even m) (hm4 : 4 ≤ m) (hn : m ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (Equiv.Perm (Fin (n + 3 * (m / 2 - 1)))),
      L ≠ [] ∧
        L.prod = embedPerm n (3 * (m / 2 - 1)) σ⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧
          μ ∉ (embedPerm n (3 * (m / 2 - 1))).range := by
  by_cases hσ1 : σ = 1
  · subst hσ1
    obtain ⟨hw_len, hy_len, _, hwyz_nodup, hwyz_out⟩ := evenOutsider_blocks_props n hm4
    let xs := evenOutsiderW n m ++ evenOutsiderY n m
    have hxs_nodup : xs.Nodup :=
      hwyz_nodup.sublist (List.sublist_append_left xs (evenOutsiderZ n m))
    have hxs_len : xs.length = m - 2 := by
      rw [List.length_append, hw_len, hy_len]
      obtain ⟨k, rfl⟩ := heven
      omega
    have hxs_out : ∀ x ∈ xs, ∃ j : Fin (3 * (m / 2 - 1)), x = Fin.natAdd n j :=
      fun x hx => hwyz_out x (List.mem_append_left _ hx)
    obtain ⟨L, hne, hprod, hnd, hmem⟩ :=
      exists_id_mCycle_factorization (by omega) hn hxs_nodup hxs_len hxs_out
    refine ⟨L, hne, ?_, hnd, hmem⟩
    simp [hprod]
  · obtain ⟨p, hp⟩ := perm_exists_isCycleNotation σ
    have hp_ne : p ≠ [] := fun hnil => hσ1 (Equiv.Perm.isCycleNotation_nil_iff.mp (hnil ▸ hp))
    obtain ⟨hne, hprod, hnd, hmem, _⟩ :=
      invCycleNotationEvenM heven hm4 hp.nodup_flatten hp.two_le_length
    refine ⟨p.reverse.flatMap (invAnyCycleEvenM n m), hne hp_ne, ?_, hnd, hmem⟩
    simpa [hp.prod_map_formPerm] using hprod

/-- Example 3.9 (`keeler.tex` lines 948–956): concrete instantiation for $m = 4$, $n = 7$, and
$\sigma = (a_1\; a_2\; a_3)(a_4\; a_5\; a_6\; a_7) \in S_7$ using $3(4/2 - 1) = 3$ outsiders
$w = 7, y = 8, z = 9$ in `Fin 10`. -/
theorem example_even_three_and_four_cycle :
    let σ : Equiv.Perm (Fin 7) :=
      ([0, 1, 2] : List (Fin 7)).formPerm * ([3, 4, 5, 6] : List (Fin 7)).formPerm
    let L : List (Equiv.Perm (Fin 10)) :=
      [([5, 9, 8, 6] : List (Fin 10)).formPerm,
        ([5, 7, 6, 9] : List (Fin 10)).formPerm,
        ([7, 5, 8, 6] : List (Fin 10)).formPerm,
        ([3, 5, 7, 8] : List (Fin 10)).formPerm,
        ([5, 4, 8, 7] : List (Fin 10)).formPerm,
        ([0, 2, 7, 8] : List (Fin 10)).formPerm,
        ([2, 1, 8, 7] : List (Fin 10)).formPerm]
    L.prod = embedPerm 7 3 σ⁻¹ ∧
      (L.map Equiv.Perm.support).Nodup ∧
      ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = 4 ∧ μ ∉ (embedPerm 7 3).range := by
  dsimp only
  refine ⟨?_, by decide, ?_⟩
  · rw [mul_inv_rev, ← formPerm_reverse_eq_inv, ← formPerm_reverse_eq_inv,
      map_mul, embedPerm_formPerm, embedPerm_formPerm]
    decide
  · intro μ hμ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨1, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩
    · refine ⟨isCycle_formPerm_of_nodup (by decide) (by decide), by decide, ?_⟩
      rw [notMem_range_embedPerm_iff]; exact ⟨0, by decide⟩

end EvenMachineSection32

section MainNTheorem

/-- Theorem 1.2 and Theorem 3.1 (`\label{main-n-theorem}`, `keeler.tex` lines 456–469 and
753–767): let $m, n \in \mathbb{N}$ with $m \ge 3$ and $n \ge m$, and let $H_m \le S_n$ be the
subgroup generated by all $m$-cycles. For every $\sigma \in H_m$, there exists a nonempty list
$L = [\mu_1, \dots, \mu_r]$ of $m$-cycles in $S_{n+d} \setminus S_n$ (with
$d = \text{largerMachineOutsiders } m$, i.e., $m - 2$ when $m$ is odd and $3(m/2 - 1)$ when $m$
is even) permuting pairwise distinct $m$-element sets such that $\sigma^{-1} = \mu_1 \cdots \mu_r$.
-/
theorem main_n_theorem {m n : ℕ} (hm : 3 ≤ m) (hn : m ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ mCycleSubgroup n m) :
    ∃ L : List (Equiv.Perm (Fin (n + largerMachineOutsiders m))),
      L ≠ [] ∧
        L.prod = embedPerm n (largerMachineOutsiders m) σ⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = m ∧
          μ ∉ (embedPerm n (largerMachineOutsiders m)).range := by
  rcases Nat.even_or_odd m with heven | hodd
  · have hm4 : 4 ≤ m := by
      obtain ⟨k, rfl⟩ := heven
      omega
    have hd : largerMachineOutsiders m = 3 * (m / 2 - 1) := largerMachineOutsiders_of_even heven
    rw [hd]
    exact even_thm heven hm4 hn σ
  · have hd : largerMachineOutsiders m = m - 2 := largerMachineOutsiders_of_odd hodd
    rw [hd]
    exact odd_thm hodd hm hn hσ

/-- Concrete non-vacuity witness for `main_n_theorem` in the odd case ($m = 5, n = 6$). -/
theorem witness_main_n_theorem_odd :
    let σ : Equiv.Perm (Fin 6) := ([0, 1, 2, 3, 4] : List (Fin 6)).formPerm
    σ ∈ mCycleSubgroup 6 5 ∧
      ∃ L : List (Equiv.Perm (Fin (6 + largerMachineOutsiders 5))),
        L ≠ [] ∧
          L.prod = embedPerm 6 (largerMachineOutsiders 5) σ⁻¹ ∧
          (L.map Equiv.Perm.support).Nodup ∧
          ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = 5 ∧
            μ ∉ (embedPerm 6 (largerMachineOutsiders 5)).range := by
  intro σ
  have hcyc : σ.IsCycle := isCycle_formPerm_of_nodup (by decide) (by decide)
  have hcard : σ.support.card = 5 := by decide
  have hmem : σ ∈ mCycleSubgroup 6 5 := mem_mCycleSubgroup_of_isCycle_card hcyc hcard
  exact ⟨hmem, main_n_theorem (by omega) (by omega) hmem⟩

/-- Concrete non-vacuity witness for `main_n_theorem` in the even case ($m = 4, n = 5$). -/
theorem witness_main_n_theorem_even :
    let σ : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    σ ∈ mCycleSubgroup 5 4 ∧
      ∃ L : List (Equiv.Perm (Fin (5 + largerMachineOutsiders 4))),
        L ≠ [] ∧
          L.prod = embedPerm 5 (largerMachineOutsiders 4) σ⁻¹ ∧
          (L.map Equiv.Perm.support).Nodup ∧
          ∀ μ ∈ L, μ.IsCycle ∧ μ.support.card = 4 ∧
            μ ∉ (embedPerm 5 (largerMachineOutsiders 4)).range := by
  intro σ
  have hcyc : σ.IsCycle := isCycle_formPerm_of_nodup (by decide) (by decide)
  have hcard : σ.support.card = 4 := by decide
  have hmem : σ ∈ mCycleSubgroup 5 4 := mem_mCycleSubgroup_of_isCycle_card hcyc hcard
  exact ⟨hmem, main_n_theorem (by omega) (by omega) hmem⟩

end MainNTheorem

end Papers.arxiv_2311_18080

end
